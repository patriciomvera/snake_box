import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s2477944 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 9445602264933327044768) (lf 59930565189677)) (node (node (lf 46732801187861) (lf 11275395112) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766697) (lf 8855446076609772716176) (lf 132507192074417)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 68725987057693) (lf 17114718431)) (node (node (lf 7084274890716363292816) (lf 136352327729216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 1876069) (lf 3326241))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 1053944578930204834) (lf 1044953874766045380) (lf 130307900350669)) (node (node (lf 7822230220957683957892) (lf 10200743953) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782372) (lf 1777753) (lf 24831246386)) (node (node (lf 12684861595) (lf 17047027752) (lf 12684861595) (lf 12684861595)) (lf 136901614280873) (lf 139103322218701) (lf 141304224751841)) (node (node (lf 95119098552483) (lf 15436775508) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 15973810407) (lf 3391797))) (node (node (node (lf 1679517) (lf 3187075) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 13758980293) (lf 1957999)) (node (node (lf 18143619768329) (lf 14630469649) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680295) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 34638576050203) (lf 123710025195679) (lf 3416479)) (node (node (lf 96218610196643) (lf 128657893703776) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 132506789404841) (lf 3440961))) (node (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 12819226791) (lf 62128917192781) (lf 9372026984762366017710)) (node (node (lf 6789122479188201341064) (lf 2080785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 14967070923) (lf 208915598770236)) (node (node (lf 53328528777241) (lf 123157785346106) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 141302345490653) (lf 3244303)) (node (node (lf 57727649128487) (lf 131957099724906) (lf 57727649128487) (lf 57727649128487)) (lf 106115691323553) (lf 8855486620552901755048) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3506533) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 125908377215173) (lf 62129722662989)) (node (node (lf 86321931657363) (lf 12886007872) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 186922882998292) (lf 141303419347177)) (node (node (lf 981886983818403986) (lf 102265856147496) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974297) (lf 123709890978005) (lf 1153061708313116862)) (node (node (lf 11208532131) (lf 14631370842) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 195720049893412) (lf 3162407))) (node (node (node (lf 237585) (lf 3391859) (lf 237585) (lf 237585)) (lf 7315267629) (lf 1044953874766045320) (lf 139104396091621)) (node (node (lf 3691241495) (lf 12080021521) (lf 3691241495) (lf 3691241495)) (lf 103916265447589) (lf 8120967257) (lf 2039929)) (node (node (lf 14832378013) (lf 13423247412) (lf 14832378013) (lf 14832378013)) (lf 136902151184537) (lf 8265136760400524181660) (lf 141304224555201)) (node (node (lf 125905692565667) (lf 138552693194836) (lf 125905692565667) (lf 125905692565667)) (lf 106115691372703) (lf 15973802150) (lf 3522869))) (node (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (lf 3288719399) (lf 15906513101) (lf 140203907735787)) (node (node (lf 84628054252200188107210772) (lf 15301640209) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 93696104730989123407757334) (lf 136903761928345) (lf 2072795)) (node (node (lf 10671579287) (lf 123157516910646) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 1008928926708908190) (lf 3547567)) (node (node (lf 127005338443943) (lf 17047486560) (lf 127005338443943) (lf 127005338443943)) (lf 96716463925156082222497824) (lf 136905372803301) (lf 3440973))) (node (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 123709085573325) (lf 1974385)) (node (node (lf 7969822190145161576584) (lf 100065759117336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023607) (lf 53332555817045) (lf 1711436585126035516)) (node (node (lf 87046200935750735069642768) (lf 131953878499386) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 123710025179297) (lf 3227925)) (node (node (lf 89464347826477860678582308) (lf 136355548954736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557171361) (lf 1925227) (lf 3391835)))) (node (node (node (node (lf 1351813) (lf 3457387) (lf 1351813) (lf 1351813)) (lf 58827831877675) (lf 1026937276696404100) (lf 68726792429645)) (node (node (lf 117108525670547) (lf 15033491552) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 120960776315076) (lf 132506789224625)) (node (node (lf 2214830101) (lf 119858042454056) (lf 2214830101) (lf 2214830101)) (lf 136902151184567) (lf 121510733455565) (lf 141304359002305)) (node (node (lf 1351717) (lf 15705112682) (lf 1351717) (lf 1351717)) (lf 35738356244535) (lf 128108474179749) (lf 3457321))) (node (node (node (lf 1207006484530167824) (lf 3252619) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 90673421238059478307651620) (lf 128656686547147) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 12482723857) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 53332287332377) (lf 13872496543862660726840)) (node (node (lf 8117414157133615939732) (lf 125356405981236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150418326558640242840) (lf 1826911) (lf 141303419248833)) (node (node (lf 125906229469349) (lf 15436824666) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309487) (lf 66527500738601) (lf 3506487))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 8707854109071898132676) (lf 140203907735759)) (node (node (lf 88520954929301) (lf 15704342545) (lf 88520954929301) (lf 88520954929301)) (lf 104465954168998) (lf 1117012018828214424) (lf 2089147)) (node (node (lf 14966579351) (lf 131953610063926) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 1843297) (lf 3178765)) (node (node (lf 127005875298467) (lf 136354743648356) (lf 127005875298467) (lf 127005875298467)) (lf 11806208974138999439392) (lf 136904835899561) (lf 3375445))) (node (node (node (lf 10134659219) (lf 15704563818) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 1270046982769180699) (lf 116558433779736) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 35737953542185) (lf 68725718605909) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 13423345728) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 141302345474257) (lf 3408153)) (node (node (lf 89464347826477860678565896) (lf 17047683192) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728417) (lf 15906726059) (lf 3162463)))) (node (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 128107132035269) (lf 139104396091627)) (node (node (lf 117110136316053) (lf 16107233392) (lf 117110136316053) (lf 117110136316053)) (lf 33538661834789) (lf 120960574849172) (lf 9445818464107209818288)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 139103053766813) (lf 141304358904033)) (node (node (lf 55528894341157) (lf 2080968) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 1062977070777794724) (lf 3522861))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 7315529805) (lf 9298240007368016167084)) (node (node (lf 819742003801809030) (lf 1638417) (lf 819742003801809030) (lf 819742003801809030)) (lf 103366241058964) (lf 136904298930389) (lf 140754200363224)) (node (node (lf 4228128799) (lf 136351522422836) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 6376087583) (lf 9482770504547611443392)) (node (node (lf 8412526040113556504708) (lf 138553095848026) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 128108608659657) (lf 3277117))) (node (node (node (lf 1433759) (lf 10201636888) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 16040714443) (lf 131407411994799)) (node (node (lf 119309428007063) (lf 16643981329) (lf 119309428007063) (lf 119309428007063)) (lf 104465886920854) (lf 1558297154291458074) (lf 1144052859522465978)) (node (node (lf 35736342749209) (lf 105565599039546) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 12986944728738600517664) (lf 3293453)) (node (node (lf 8486322024707295297670) (lf 16108011632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 132506789159081) (lf 3490133))) (node (node (node (lf 1220629) (lf 2080901) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 132506252353737) (lf 132507192107217)) (node (node (lf 120407194837147) (lf 15436283928) (lf 120407194837147) (lf 120407194837147)) (lf 66524279119913) (lf 53332555767885) (lf 17249067247)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 9445746397716005191840) (lf 3162395)) (node (lf 128104447402149) (lf 7121298999747529801888) (lf 62129722712165) (lf 3440993))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 128104447385737) (lf 9445602263833815416992) (lf 68726792478797)) (node (node (lf 1243022086335823893) (lf 12080701492) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 132503030833321) (lf 1744981) (lf 141303419363537)) (node (node (lf 837756402579759250) (lf 17046896664) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 68725718556749) (lf 17114718399)) (node (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 195720318353509) (lf 3178789))) (node (node (node (lf 6198790635083801870468) (lf 3506545) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1417261) (lf 972891882211803272) (lf 130307900350637)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6510288981) (lf 991351)) (node (node (lf 14832345243) (lf 100067638165556) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 139103322218653) (lf 141304224751809)) (node (node (lf 99517145063587) (lf 128657088397396) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 130857454854310) (lf 3424565))) (node (node (node (lf 1679533) (lf 3375485) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 15906480331) (lf 62129856929839)) (node (node (lf 31338296188951) (lf 14630920282) (lf 31338296188951) (lf 31338296188951)) (lf 93696104730989123407855654) (lf 136904298930377) (lf 1153058409375531192)) (node (node (lf 10805829783) (lf 13423263798) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051498) (lf 140202833862863) (lf 3449251)) (node (node (lf 100616656707747) (lf 131956428636256) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 136904835915977) (lf 3473729))) (node (node (node (lf 270353) (lf 12885991488) (lf 270353) (lf 270353)) (lf 16040452263) (lf 1513262256791060496) (lf 8855513644349823500462)) (node (node (lf 7969714099905612644488) (lf 2080913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136309) (lf 14967070875) (lf 208915598639164)) (node (node (lf 53330676293661) (lf 125356808634426) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 123710025212065) (lf 3260687)) (node (node (lf 57728185999399) (lf 136355146301546) (lf 57728185999399) (lf 57728185999399)) (lf 141300197744817) (lf 9150634525732254580904) (lf 3490135)))) (node (node (node (node (lf 89070240841860) (lf 3539301) (lf 89070240841860) (lf 89070240841860)) (lf 8560118005452542083208) (lf 125908377247941) (lf 62129722662957)) (node (node (lf 99516071190675) (lf 1638535) (lf 99516071190675) (lf 99516071190675)) (lf 8855234388183685070992) (lf 121510599237829) (lf 132507057856689)) (node (node (lf 1286173) (lf 105564391079976) (lf 1286173) (lf 1286173)) (lf 136901614297269) (lf 123709890977997) (lf 141304359002361)) (node (node (lf 11476967587) (lf 15034024032) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 195720318328868) (lf 3227943))) (node (node (node (lf 368657) (lf 3424627) (lf 368657) (lf 368657)) (lf 4094009381) (lf 8560262142083443753096) (lf 132507057823949)) (node (node (lf 1252030385236410391) (lf 12080783412) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 103916265447573) (lf 6510288921) (lf 1693419988264484952)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 9298167940976811278492) (lf 141303956250849)) (node (node (lf 125906229436579) (lf 17047388244) (lf 125906229436579) (lf 125906229436579)) (lf 140200686117047) (lf 1908841) (lf 3359031))) (node (node (node (lf 148437157003280) (lf 3473789) (lf 148437157003280) (lf 148437157003280)) (lf 4228259887) (lf 14832738501) (lf 140203907735783)) (node (node (lf 84628054252196339615170568) (lf 15302008932) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091751) (lf 1117015867454554312) (lf 2072763)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 1144037465621479582) (lf 3383707)) (node (node (lf 127005875314855) (lf 15436906596) (lf 127005875314855) (lf 127005875314855)) (lf 11806208975238779568176) (lf 132506789388489) (lf 3178833))) (node (node (node (lf 1319057) (lf 15033475168) (lf 1319057) (lf 1319057)) (lf 35737416622121) (lf 132505178595533) (lf 13577312605488510992464)) (node (node (lf 7969822190145161560200) (lf 102264782405656) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772715033) (lf 68725987057755) (lf 17249050861)) (node (node (lf 87046201075363972919820304) (lf 136351925076026) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 95507501207548606221221916) (lf 123710025113761) (lf 3277077)) (node (node (lf 89464347790445215167578120) (lf 138554572243056) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728441) (lf 199018987487339) (lf 3440987)))) (node (node (node (node (lf 1613957) (lf 3342701) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 1026937276964839556) (lf 68726792429613)) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 990910679573102740) (lf 9445818464107210014928)) (node (node (lf 4093911069) (lf 123156577386536) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 139103053766869) (lf 141304358969585)) (node (node (lf 29140078370853) (lf 16107765872) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 130307497435301) (lf 3522857))) (node (node (node (lf 1286289) (lf 3375481) (lf 1286289) (lf 1286289)) (lf 11879686315) (lf 128657491869899) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 12483436602) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 66526426865689) (lf 1693419987324829752)) (node (node (lf 1302559) (lf 15436513332) (lf 1302559) (lf 1302559)) (lf 9150449853405433495704) (lf 6510338139) (lf 9482770506747171700960)) (node (node (lf 125906229502117) (lf 128657491050586) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 66528037642281) (lf 3522871))) (node (node (node (lf 1302663) (lf 1106053) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 14027448523) (lf 140203907735727)) (node (node (lf 101715094462613) (lf 15704662122) (lf 101715094462613) (lf 101715094462613)) (lf 104465954168982) (lf 1117015867454455960) (lf 1925339)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 53332689952801) (lf 3195149)) (node (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 106115691421881) (lf 128108474212521) (lf 3391829))) (node (node (node (lf 10403094675) (lf 16107217008) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 123709085556937) (lf 13577312605488242360368)) (node (node (lf 1270064574955225115) (lf 119856968712216) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 35737953542169) (lf 51133398294557) (lf 141304224653501)) (node (node (lf 106113677910169) (lf 116561118134336) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 123709890896033) (lf 3424537)) (node (node (lf 97318121824421) (lf 17047715964) (lf 97318121824421) (lf 97318121824421)) (lf 106115288670369) (lf 131407411765419) (lf 3318163)))) (node (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 128107668906181) (lf 132507057873101)) (node (node (lf 117110136348821) (lf 16644104312) (lf 117110136348821) (lf 117110136348821)) (lf 33538661834773) (lf 990910679573102740) (lf 9445818464106941382832)) (node (node (lf 6241624093) (lf 131952670539816) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 123709890928845) (lf 141304358904001)) (node (node (lf 1315079681447624741) (lf 119860995244116) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 34638576148527) (lf 127558718357668) (lf 3211569))) (node (node (node (lf 1417349) (lf 3473785) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 7315628109) (lf 8855504637150434525356)) (node (node (lf 819742003734659206) (lf 1638545) (lf 819742003734659206) (lf 819742003734659206)) (lf 846777897163456660) (lf 123709622493337) (lf 140754200363192)) (node (node (lf 6375612447) (lf 138550545711156) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 1576312652513886238) (lf 9482761497348356702400)) (node (node (lf 1368103) (lf 17047437402) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 128108608659625) (lf 3350935))) (node (node (node (lf 1695903) (lf 11275378728) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 16040845519) (lf 140203773452495)) (node (node (lf 119307817394325) (lf 16644186232) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 190221686366234) (lf 2072701)) (node (node (lf 53328528793625) (lf 13423296570) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 12986944728738332016672) (lf 3326221)) (node (node (lf 1384489) (lf 16644882552) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 136904835670185) (lf 3539285))) (node (node (node (lf 29139004497941) (lf 1105937) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 8265082710607389065360) (lf 132507192107185)) (node (node (lf 102814874558611) (lf 128653061865496) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 68725987057749) (lf 17249067231)) (node (node (lf 123705863938201) (lf 15436611648) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 9445746397716005126304) (lf 3178785)) (node (lf 128104984289447) (lf 9445602264933595545776) (lf 68727060930667) (lf 3490145))))) (node (node (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 117111747322053) (lf 68726792478765)) (node (node (lf 1243039678521868309) (lf 12214919222) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 132504104607917) (lf 186923151458389) (lf 141303419363505)) (node (node (lf 981871590655615122) (lf 98967321215016) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 68725718556701) (lf 17114587327)) (node (node (lf 8265006124671624773776) (lf 17047224384) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971885) (lf 1603340847951945764) (lf 3227941))) (node (node (node (lf 7379382255801213173892) (lf 3539313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703019) (lf 1044949476249731208) (lf 139104127639757)) (node (node (lf 2080579607) (lf 11274616849) (lf 2080579607) (lf 2080579607)) (lf 11363446580124630417428) (lf 8120901717) (lf 8121147447)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 106115288604825) (lf 139103053717709) (lf 141304224686305)) (node (node (lf 125905424130211) (lf 131955623329876) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117051) (lf 130857454854310) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 3391869) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 14027432133) (lf 201218077835310)) (node (node (lf 84626873552489231146975240) (lf 15033171985) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 93696104730989123407855638) (lf 123709622395033) (lf 2089213)) (node (node (lf 12819112095) (lf 116560447045686) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051482) (lf 140202833862815) (lf 3482023)) (node (node (lf 127004935774371) (lf 136354475212896) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 136904835915945) (lf 3522881))) (node (node (node (lf 401425) (lf 1638533) (lf 401425) (lf 401425)) (lf 16040583343) (lf 1513271052884082704) (lf 9372026984762365821102)) (node (node (lf 7969822190145161576596) (lf 92369177608216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558569) (lf 999920078253801626) (lf 1711436585126035516)) (node (node (lf 53330676293657) (lf 15436562490) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 123710025179345) (lf 3326223)) (node (node (lf 57727112241161) (lf 138554169589866) (lf 57727112241161) (lf 57727112241161)) (lf 141300197744801) (lf 9150666052579047833768) (lf 3539287)))) (node (node (node (node (lf 1122437) (lf 3359083) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 954875284611965060) (lf 68727060930637)) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497320592) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 2214830107) (lf 13423149096) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 139103322218715) (lf 141304359002353)) (node (node (lf 11476983971) (lf 15302459492) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 130307766132933) (lf 3408169))) (node (node (node (lf 630801) (lf 3506547) (lf 630801) (lf 630801)) (lf 7315234853) (lf 120410416455883) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 12214255633) (lf 87421443301523) (lf 87421443301523)) (lf 101716973625493) (lf 8120901657) (lf 1693419988264484920)) (node (node (lf 14832345237) (lf 119858847760436) (lf 14832345237) (lf 14832345237)) (lf 7084382990303170461848) (lf 9298154428528259072156) (lf 141303956250817)) (node (node (lf 99517413531813) (lf 123159932829786) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117039) (lf 66528037642341) (lf 3408183))) (node (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 15906480325) (lf 132507192058063)) (node (node (lf 84628054252200188107210760) (lf 1884177) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 101717107859607) (lf 1008925627771322520) (lf 2089195)) (node (node (lf 14966579355) (lf 15436529718) (lf 14966579355) (lf 14966579355)) (lf 35738222026797) (lf 1144037465621381278) (lf 3211529)) (node (node (lf 100617059360931) (lf 128658162139236) (lf 100617059360931) (lf 100617059360931)) (lf 11806208975238779568160) (lf 132506789388457) (lf 3211601))) (node (node (node (lf 1450129) (lf 15301910628) (lf 1450129) (lf 1450129)) (lf 62125695688745) (lf 123709085573321) (lf 13577312605488510992432)) (node (node (lf 50031738724379) (lf 105563317338136) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136297) (lf 53332555816989) (lf 17249050845)) (node (node (lf 88521357631641) (lf 138550948364346) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187765) (lf 141302345474265) (lf 3162391)) (node (node (lf 89464347826474012186542088) (lf 17047617648) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557105825) (lf 199018853261354) (lf 3490139)))) (node (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (lf 1342130966160048171) (lf 8412670172896167501956) (lf 110016382146554406048989228)) (node (node (lf 99516339658901) (lf 1884295) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 120960776315028) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 125355600674856) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 121510733455517) (lf 141304358969569)) (node (node (lf 55528357437477) (lf 16644636792) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244511) (lf 129757943210180) (lf 3162411))) (node (node (node (lf 1417361) (lf 3408249) (lf 1417361) (lf 1417361)) (lf 11611234469) (lf 1679437) (lf 139104127590573)) (node (node (lf 711652314142883974) (lf 12885426193) (lf 711652314142883974) (lf 711652314142883974)) (lf 103366442524820) (lf 66526963769369) (lf 141303956185273)) (node (node (lf 2214846491) (lf 128654940913716) (lf 2214846491) (lf 2214846491)) (lf 9150449853405299277976) (lf 53332690034719) (lf 9482770506747171700928)) (node (node (lf 6641602578041397330052) (lf 131956025983066) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866551) (lf 132506789404901) (lf 3359035))) (node (node (node (lf 1433735) (lf 1089553) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 14966989007) (lf 140203773485287)) (node (node (lf 119307280507029) (lf 16107044881) (lf 119307280507029) (lf 119307280507029)) (lf 101167352037526) (lf 1794139) (lf 1925307)) (node (node (lf 8191210140627843104918) (lf 138550679928886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 53332287299617) (lf 3244301)) (node (node (lf 6715398561535624495238) (lf 17047519332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421873) (lf 136905372803273) (lf 3424597))) (node (node (node (lf 10403111059) (lf 16644087928) (lf 10403111059) (lf 10403111059)) (lf 62126769446953) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 87421711769747) (lf 123155503644696) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023605) (lf 68725718605901) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 119859653066816) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 9445746397716005191888) (lf 3490073)) (node (lf 101716168335525) (lf 141300197695649) (lf 1071986469458493610) (lf 3375457)))) (node (node (node (node (lf 145137145610249) (lf 3441009) (lf 145137145610249) (lf 145137145610249)) (lf 1053937981860438178) (lf 119310502109321) (lf 132507057873069)) (node (node (lf 6641530511650192507012) (lf 16912539772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 29140480991253) (lf 778263) (lf 9445818463007429755056)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 136902151184565) (lf 139103322218709) (lf 141304358772929)) (node (node (lf 1315106069726691365) (lf 123159530176596) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 34638576148511) (lf 129757741613220) (lf 3309873))) (node (node (node (lf 1679493) (lf 3506553) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 1495254456089575501) (lf 9298240007368015970476)) (node (node (lf 1253401) (lf 14227767313) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 136903762026697) (lf 140754200232120)) (node (node (lf 4228112407) (lf 17047126068) (lf 4228112407) (lf 4228112407)) (lf 33539064487963) (lf 123710025195727) (lf 3219847)) (node (node (lf 30239724216359) (lf 125359358771296) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751548590) (lf 136905372803303) (lf 3375425))) (node (node (node (lf 1695919) (lf 12080685108) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 1071978771065200842) (lf 140203773452463)) (node (node (lf 101715094446217) (lf 16912449553) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558581) (lf 190221820583962) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 116560715481146) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 12986944727638820388896) (lf 3162383)) (node (node (lf 26940786663461) (lf 16913318012) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 9150666052579048063176) (lf 3359063))) (node (node (node (lf 46731190542357) (lf 1187975) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 8855378520966094717072) (lf 141303419363561)) (node (node (lf 120407060603027) (lf 131951596797976) (lf 120407060603027) (lf 120407060603027)) (lf 35737953443865) (lf 53332555767837) (lf 17249067199)) (node (node (lf 123708011454621) (lf 128655746220096) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 9445746397715736690848) (lf 3211553)) (node (lf 128105521160359) (lf 9445602264933595545760) (lf 62129722712109) (lf 3514795))))) (node (node (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 125907840344261) (lf 68727060930661)) (node (node (lf 1243039680132513813) (lf 12483354682) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 132504104607913) (lf 1531274456747122708) (lf 132507191877809)) (node (node (lf 981886983952629915) (lf 100066832859176) (lf 981886983952629915) (lf 981886983952629915)) (lf 101717107974313) (lf 105180088500219139439820828) (lf 140203773386943)) (node (node (lf 8265006124671490523280) (lf 14228717652) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 1603340847951945764) (lf 3309861))) (node (node (node (lf 7379454313395251101828) (lf 3359091) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288703013) (lf 1044953874296242312) (lf 139104127639725)) (node (node (lf 3691192343) (lf 11275477032) (lf 3691192343) (lf 3691192343)) (lf 11363464596172608667668) (lf 5973385241) (lf 974903)) (node (node (lf 12684894365) (lf 105565196386356) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 139103053717661) (lf 141304224686273)) (node (node (lf 99517413499043) (lf 136353669906516) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 15571148966) (lf 3506485))) (node (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (lf 1433647) (lf 14832771277) (lf 132507192090855)) (node (node (lf 84628054144109948558278664) (lf 15033573472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 93696104703966975552176150) (lf 136904298930329) (lf 2072811)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1144037465621479630) (lf 3514795)) (node (node (lf 100617059377319) (lf 138553498501216) (lf 100617059377319) (lf 100617059377319)) (lf 35738356260897) (lf 128108608430249) (lf 3547567))) (node (node (node (lf 663569) (lf 14228168788) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 114912858317001) (lf 9372022478413690945710)) (node (node (lf 7969822186296669536392) (lf 98966247473176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 87045020344130017658339344) (lf 128655343566906) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 141302345490649) (lf 3178773)) (node (node (lf 89462576903014139050622984) (lf 17047568490) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557171377) (lf 9150666052578913616040) (lf 3359067)))) (node (node (node (node (lf 1220741) (lf 3391851) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 1026932878649892996) (lf 68727060930605)) (node (node (lf 99516339626131) (lf 14630838362) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 106115288719513) (lf 123709890977949) (lf 141304359002337)) (node (node (lf 93469629776035) (lf 1884360) (lf 93469629776035) (lf 93469629776035)) (lf 1564735) (lf 130307766132901) (lf 3424553))) (node (node (node (lf 630813) (lf 3539315) (lf 630813) (lf 630813)) (lf 7315365933) (lf 129206509478091) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 12215001142) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 66526963769429) (lf 1693419988264353848)) (node (node (lf 14832607389) (lf 123157382692916) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433594024) (lf 9298167940976408625308) (lf 141303956119745)) (node (node (lf 125905692598437) (lf 125358956118106) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117023) (lf 62129454227497) (lf 3424567))) (node (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 15906611405) (lf 132507192058031)) (node (node (lf 84628054252200188107194376) (lf 1884305) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015642742935) (lf 1117015867454554264) (lf 2089179)) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (lf 35738222026781) (lf 1144036915530023070) (lf 3227913)) (node (node (lf 127005338427555) (lf 131956697071716) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 136904835899593) (lf 3342673))) (node (node (node (lf 1712273) (lf 1884293) (lf 1712273) (lf 1712273)) (lf 62126769446959) (lf 132505178595529) (lf 111225344864161882050265136)) (node (node (lf 50031738740763) (lf 13423018008) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 51133398294605) (lf 16980484285)) (node (node (lf 106113677910173) (lf 17047175226) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 123709890961569) (lf 3375385)) (node (node (lf 89464347826477860678582280) (lf 138555109113976) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197728433) (lf 16040960235) (lf 3277149)))) (node (node (node (node (lf 1237127) (lf 3309935) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 119311039013061) (lf 132507057873125)) (node (node (lf 117108525703317) (lf 15704580202) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579221) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 15436415016) (lf 4093878293) (lf 4093878293)) (lf 136901614297241) (lf 139103053766861) (lf 141304358969537)) (node (node (lf 55528894308389) (lf 16913072252) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 129757943210148) (lf 3440941))) (node (node (node (lf 1679505) (lf 3424633) (lf 1679505) (lf 1679505)) (lf 12684992683) (lf 6241787981) (lf 9298240007368016167116)) (node (node (lf 819738705199775878) (lf 12886089792) (lf 819738705199775878) (lf 819738705199775878)) (lf 101167217803412) (lf 123709622493385) (lf 136904835801273)) (node (node (lf 2214846487) (lf 131953475846196) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 6510338079) (lf 9482770506746634698944)) (node (node (lf 8412490009117514285188) (lf 136354072559706) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833775) (lf 136904835916005) (lf 3391803))) (node (node (node (lf 1695879) (lf 1187973) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 16040730831) (lf 131407411994831)) (node (node (lf 119307817394327) (lf 16107315312) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 190221820592219) (lf 1794235)) (node (node (lf 1318945) (lf 17047142454) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 12986944728738600517712) (lf 3260685)) (node (node (lf 8486285992611741450374) (lf 15705358442) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421857) (lf 136905372803241) (lf 3473749))) (node (node (node (lf 84672462880915) (lf 16912523388) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 141303419363565)) (node (node (lf 102815008792731) (lf 125354526933016) (lf 102815008792731) (lf 102815008792731)) (lf 31339638497305) (lf 68725718605853) (lf 1153060608667254972)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 8302034753247350751392) (lf 3522841)) (node (lf 92919941079177) (lf 141300197630113) (lf 1941613) (lf 3408225)))) (node (node (node (node (lf 145138219352073) (lf 3457393) (lf 145138219352073) (lf 145138219352073)) (lf 1053944579064430763) (lf 128106595131529) (lf 139104127639781)) (node (node (lf 7822122132367603810436) (lf 2080903) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 33538930286613) (lf 1540295950055702550) (lf 974899)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 101716973658265) (lf 123709890928797) (lf 141304224751857)) (node (node (lf 1315106070263595045) (lf 125358553464916) (lf 1315106070263595045) (lf 1315106070263595045)) (lf 106115691405495) (lf 131407277777063) (lf 3375413))) (node (node (node (lf 1417373) (lf 3539321) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 14027432139) (lf 9298226494919463764140)) (node (node (lf 18143619768341) (lf 14228267092) (lf 18143619768341) (lf 18143619768341)) (lf 31339772796951) (lf 119311307448473) (lf 136904768684216)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 140202833862875) (lf 3350935)) (node (node (lf 161631296618535) (lf 15436873824) (lf 161631296618535) (lf 161631296618535)) (lf 9371810785588751548574) (lf 132506789404873) (lf 3408193))) (node (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 1712209) (lf 9372026984762366017742)) (node (node (lf 119307280490633) (lf 16912621692) (lf 119307280490633) (lf 119307280490633)) (lf 31339772813353) (lf 14967087323) (lf 208915598770268)) (node (node (lf 35736342732825) (lf 119859250413626) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 123710025212121) (lf 3211535)) (node (node (lf 22542605918217) (lf 2080998) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 9150666052579048063144) (lf 3408215))) (node (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607919) (lf 8855446076609906966672) (lf 132507192074449)) (node (node (lf 102815008776339) (lf 136349643374616) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 68725987057741) (lf 141304358887615)) (node (node (lf 123708011454617) (lf 131954281152576) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 9445746396616225063072) (lf 3277089)) (node (lf 101716705222821) (lf 9445602264933595480224) (lf 68726792478821) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p2477944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c5f64bf98fba1d2c3fa855897ef05942ac4bf580d601a4026887d016a02ec18480ea97e7127c5f8caf510651f4e24387d30e8220d43574bef8fba1d2c3e8848497db029c24f4beb885222ea5f4c7d10d4e029c3a587dd093d2f7e5ef82a297cf09d43364be589f61b7a5f1c5d511752f86250848497bf2bd43cf4bdd8d8a237a5edc7d109112f663518b4f969e1aaa3a1c7430faa121a5ebc3210d752f564248743100a162a581cb030b092d7e036806905b60bbc5af4bd3947616125e8c1d10b512f3e0e885a6979b1f443e2c74b0fce135a3d0c2a70f421d045b147498e921f125e5c8010b152f265dc858100de01a401b8857117612f45e3c41308492f1626488ba9787170c45d4bc1814e2efe14982c4977b17144674a1b943620125ddc30b05652ee645d8bb78b86233a5dac1cb119d2ece182840297631b144714baf8c96233a5d6c4bf11752eae2998ba991862e9e36788e2974b0e441624ba38d92153a5d0c5bd0e3e1aea5cfc7ab10a21dba5cec4bd11752e6e2ff86e097330a4c3504b9786920aca5cac5f9172716b42c1475f8ebe012a52bc06f00da00dc01a864b14ae18fc34b4b918456089c1e84b8f851e0b125c6c321041d2e2e036806b05ea0b8c5a288b697130d2c1e64b8785ea0a441a582a094af01bc036870d14ad2e162e388ba97070a742444b8189d212125bfc5c70b412df62fc858296f7072c16c4b798d622dde4198b758e96209c35047518ea200c25b9c6a30d612dc64678b29115e0b8c5584b6f8b7e22ea5b6c2fb15592dae4578b69914e2d9e59488ce96cb0bd45b08b3c96c720d45564b61952e2ab250eca1d106d2d7e10681cb115d2d764518b5b80fe121a5acc5c70606229a5abc2fb0d5d20363a5880d14852d5641a87410fa62d4e03f848896a32cc446d4b4f906a1d043e98488969b12dc45d4b4b91462d2626288ba968f17fc36f4b43968612125a2cb3f115d2d0e3e98741106a1aaa5a0c83d14fa121a59fc3ab08012cf61b086e2967701fc1514b398bf62cde36f8b3590922cce3a187d5090914be2978b31898622ea597ca6f0b092cb622084129657062416682b696530c34593c1cb04192a0e1c18a82964b112422285949647193c0e785a296430c341684b1f889e0114291863e963b112c2064b1b8896104a58cc993121a16bc4c64b178c9e1a6a58ac59b10d92c4e1478291127e1b444ab45178a32145a588c74b101a17aa587c65108de1a6a586c32502fe03a2585c4c50af92c261bf82b4960f192c2d04af18b7e168a3d4c7a915e21ab2582c2f515592c0e51d86aa960314cc2ac4aff8812126a57eca7310692bee0dd85a295f30c8c35e4af786461aea3f0c8390fc12bd642887dc8edb1db4420877a95e70c645574a8986322a22578c749107d1fc642087f095df0db4159476586320a1c1fc473f80961cfc3b24aed8a661362575c7d3108e1fda574c30b0d7d2b9e31580448f271d243c9478f90721e3a572cadd0dc52b8e204859495c318bc34e4ac38c5e2b0a56fc3ab15192b7650d87a295b7286c3ea4ad9873e0b4a56bc1cb0b452b56562878c95a7098402f4ad18e861fe23a3c7d90dc61d1c4264acf8b7a1ae2566c30b0d792b2e56387be95930c7435e4ac7908e1e82562c84710052b0e31880449583033c41e87758ffa1dd255fc5d50d712af6204859a957710142484ab98f5621443de4ab78e8620da3bcc8410ef12ad641b88390f812ace2ed8a7095631a943574aaf850e1002556c6a30d5d2aae157859c9553102c0224aa786160b4a3c8c3510dc51d163a28790954b1a843cf8851104d2a8e3258694954318d40224a9f8b8a2a7619386ba9537062c10e4a998dc62a5e41a8a95908e2112549c72f0d712a4618e86ba951f289c3cf4a8d860a0b4a545c71b080129a6534879095130a1c2014a878c82168a542c7490f512a0e1c08044950320d442387a1054929fe18382d494fb1d1c3ec4a7b8e461af2403c80710421f5a53cc2a514ef1f6453ac7fd0f4d29ce42387d294e30c8435f4a6f946a1e92536c83710722072535c4eb0dc529a6410883a94cf20c43c54a6586221aea3dac74b0f69298e18886bc94c310242154a5f8b6e1ae252ec4bd0d71296e18e872d0d7529561828a5494b316e42d34a578c961a6a51cca390f4129561bf840294a70c2c16a4a518e561ae2527c29106ae0a82526c715098e1af2525c09309292926205848d05720df41bd8044948f166c2cb844d0c5a0112522c59b0b2e11342064a438bfe17aa520c5eb147f210c51ec851101928ee4018a39908e20d251bc079090d28d63a288069467029c1624a318b8626fa515ca2b0fb928be41a8a2d8e821f4c2424a2b8e961f4228bc51700891d7e3af875380621cf639e8752945307144df4a2790a21eaa512c5ad0b09189e41a87411006160a312c6270c4a0112511c60714430d843704a1f8ebe012a50ec6df14371d0c4244a19862603a250bc1cb0b4d28562d686ac9427068c15b4a118d461ab2507c099092d28364fa86ae941706c42cd49ff93fe27f2502c2f5128127fe4ff8a05036228264a08a0785fe241a502c9ff05da0ba40d8890a940712844fa849108122806254898a93ff0b6c15989fd93f6250417a892293f70b8c174892693f3276c4e585ad13b127de25489bc93eb27d425284a9133927d64d384a31389) (q (ReplayFast.packedGroup 6 0x15da650c1b115dd327e0a0811d030532762738bbe9937174435d4c998bb61b0264bc73108f21a6a64ac66d0dc2324e54a881a9923101c2ca4ae78bee19d231cc62d15cd18de31b80430c71323e0e582d0991b16bc5f34c8b8d4e255a644c6a7127d321e0e882d8877f010401f863a877b0efc02c83bc990b21243fc85010dc6044c2ac4c83868e1b5412f821c9903149c292804498ff1484291804498fb0fac1ec82d098f7054c1e04c798e261ae263bc4a3090931d615b82b30256027a639c3a901620b4a638c6cf0dae25ba637c9bb18db1b444af4c6b92ce0d444be4a45948a004c2cd4c69889211ea633c29307220b0a632c5d717ad20a641486a098c706942cb4ad380322b4a630c27d0ca61a6a62fc00f0026125a62ec291051e24fa603c6a717332e646038bec98b726dc62cc4bd1311315e007812b1585315600780130931314e2528b4298a31b3c52a4c4385220a82403c485100e1622620c3b505b12fae1478a32978709d433a452f8a5e233a530c4bd14c12e7626184288fab20e43ea452f978614bc5f54a1b8dbe286c2c2452f988200cc01b8b9d0a5d201641c880498831b2452a477390721dca61cc7170d7930061478b3d05ba30025c5c38f1715300642487af05891ece3e387b2975f0c941fc4a5589be01bc0358033006e29545d785290a5a30044714baf97622eba5f5c06f17d5309640f87c2975f295426f806f00d600cc01b852b0afa310c61c88cb14aa00cc01b852b09be01bc035857d18822ebc46b85ad11be139c30386df109220e441b82db00d2312435584ad1176228c61280ea975f1cc439588b7175e236a5f5c06917d5313e037806d0bee17fc34b864711a5310626f806f14aa01ac01980370a5615f446f8c391196139c6248c4111b630d446b871911c5313661d86de989707142d14c498d46310e46d8c418e2a238a5d7c2f5175d29862e78a60987b16e44674a6180de01a45304c339866233a40fc821103d30e652a806f00d2233c5f58c338b7222ea5d7cbaf11553006387857c94eb06c42dd859a8fb31f6453a82a294ab30045a88c010ada00cc01b84e7186622fc2968a550942300a61bc5cb0d391d863b0804a98672d346004c2b943a1aaa5a5c5b50b2929565a5830105de0bec45b88af14aa22aa5a2cb45116d30060198037176214aa5fac83517c7211c3f484d695a305942ac8ad10d652d7e1818b5f114d1fee3fe87fa977f17ec36f4bad8bf216125c5c0a30589158605380c889bf137c2b0882711b52dae035806906461304616482780de01a45dc88bb097a10a23eec1910b091d2e0b28bf917d91d062fb85968e0f1c5c036806b07560c442004561986e01b40358827116e158438388af07560c1437d84008e0f137c38388d7104e22dc2b087411716228c5b588330e961f742988bec96d71a8c0368069177e1aac17783030b562daa5c5c561104e22dc26f806b00d2026418d8bad01d51d060358069094212b44518099063603aa2b0cc3709ce30e44558561106a1d0442288df115630f45b3c3570dc5158641388b70d461c1c46b8c3709be01b40348bbf05b60b8c17c8b8b115e229c2b088c709521aac2d58b66977f1a8c0378069155a285435684a1119616ac61948278d461c1c46b84df104e21143a0883517c622ac17a8a15177d2f8e41388450e8220d43518c3709be14c42738be30a7e231c2548bfd155a22ec45184bf175d2f8e41388450e8220d461c88df0d461c1c46b84df09ce00dc019852b0abe2ebc61a8bbf8d5a232c2d58bbf11752ebe1748301180222bc45180af01322fd2413cc3911be30dc273879118791c1e61b86fb187230dc26f84e70e0e22dc41388db17c62e7435c482791be2ebc4134bbf80de01a4204842b094212fc55683011145209e037806d0d361a642fb8a1d0b561a8c35682ff104d1eae57a87f48e0f237c037806d00d6310c4578c2b0f561004201870706921a6c34c85f70dca21143a08835177e2f8c46d4bbf8b561a9c35682ed104f22ec2ec88a68f571a9c036806b05b60c7418d88db1146209c25680a70dc62ab41a4883307fe1d2c1c783a50f562efc4594c2b988622bc46f806f00da01ac01a80331156310438383a50d361a64459838b0bee0d5c20186e7104e236c35b8c2a988301b40358035006631041ff4c4791a6192434c482790861d2c4134c458952231a621c06d00d600d401983ab08020ffc1828c418da20e2a413c6a3104e1a8461fc293187b1b444594c3b8f8a210a61cc4df00a20134289851d0a9130de26f8051009a1534284854e986b28543038a1c9867298445d4c318dc6065c617c84f150a0a82616c09901d530ae5f186b8985315643718c27952a1fda612c48f0845308e14782a098431e3c3fc4c1f86660ada5fec4b517f9307619780990665306e0cb8588983312bc3554c178b7a1a6a60ac5f70b052fde2588bf6982701fc15247af90721eba608ca7d0909303e259807f181b2d043584c0b89660c043574a5580da01ac52a4c09980a2ab23d8c7e30ffa1ec2603c7df108e20a25e3c06f00d200dc42b8bc6976b22bc5da820c980b128c5174c03945e2ab226fc051009a00dc01984df0a5a1b142a74c0180d601a416d830101d2228a5ffc303114e2d7c4674b4580da01ac16d82ef16892ff618081650d5e1564568cad1106d2fee1a486e297db) (ReplayFast.packedGroup 6 0x1b1436689a91372271c49d891f13a627942748533032e277432589eb0b5e17e42c287c51001360e09b810d01e135f66a689bb135635f44e48d8189d22f342424d7f862e1aea6bcc93d135635e44dd4d7d894627226bdc3290d7935e66a6876d139135de18882d28edb13a46bb40ab826e03b40b3876d015535de1488d758ec635ce3f584d69ae3059c6b7c7570efd35b6362896c9aaf0be46ab4d6b96ee1aba6b4c6c51275359e36289c69acb1b1448f4d638a6624b26b0c99d1abf14cc4cd4d5d94ee121a6adc6a309d22d0a6acc5b109d22fd460c4d578d5e355641a8d5385221f9a6a8cd5105fe0bd44824d5192160be44934d4f9a9e0bb417c89229a9f2414171890691170d2c4454d4d939214cc4dd4d4b85260b0a6a4c9c509d626da6a3c39106a20f2a6a2c6af0d5a27dc2d884a91225350e230875e9a83105c20d86969a7f2a5c5cd4d3d81360df415a4d3b9a76241c18188e89a770bbc17688e49a73253c2ff894a9a6f272427589ba9a6b27542d889209a6718e4022840b0b3934c60e785a89a5f16fc2d04ad18b622b42696c6a30d5534ae01e80390a563152694c9c109d626ca693cd231a4b279c2ff89d49a47160c4ea4d2193ce27544c28351173527364e689e10bfe273a2a5c011001e0ada2a3c54b00b6151a68fc05700a6153268ec1510169346e3d882c69a3326544c584b511dd3426202842299ff342467f4d1782a202ea68ac5af0b662742689c069004d3446688890705ce2392688c2fd05ca23a24e6c5fb0c0e2732687c4ab0ab1343647980a7128d342625484ad11e921f643e8d090dbd342e24b812d092134263708357125e13ac4964d0781320392682c4a910a1340e3f684eb10a1224e00488929a032d9c36f8607126133fe4e284ab11fd227e49784a9127122761ab8607112a2b74370489b8082040a44cc0190b5121fe0c5887e912f16cc5084895832e293a449c09311230adc15a823f036d21f643e86de911f12f4446c5c30d7d222e148888985e2065c150488787220b941e54885897a220e2e786be9103059417e83d090ff08d40da487d92c213ac4af487b851e33ba005c873001521de433888090d3218c43f485790be21f2429c87710f521464358850908f21d4423484190f2210241cc871107120c64328830905f2174417482d90b220b2415c86f105520a64368828902b216c40a47fd90c21ff23f6c8690fd9017e42b805e8fd3215c3f447bb90aa1eea00ac00d0029009e0068026804700340114025801a009200ec0610039007e030801e80bf214c02f4007800e017a002c00500bd002e44c800a91032234005487f9112002a43ec885001521ee44e800a90a3224400548479136002a420c89f001520e644b800a9063222c005482f9106002a416c87f001520ae44a800a9053224c00548159102002a3fec88700151fb6447800a8fd321f400547bb90f6002a02ac0550015014e029800a803300640054015802a002a02bc0570015005e00b800a80631eec01847818f761e02025c81500951d5e40a87568f0b20c43c2476990621da23a7c8310e9d1e5642087948f1321043c4476390721d8a3f3c84710511f8e42387e88f6f211c3db47c790a21f9a118c7c704611dde3e387768f931ff43f647998ffa1f8a350c82f0d411e5e41686a08ec720ac350443d8f9210f2118c79904611d6e3cb823080971d8c02540318eb600c23aac75500611d5e3ab80309493004c5244a0d941a2712607c2fb181d280e3548a0299fb174454e4c73861e31ca582c4a9160933ee1748ab084f3019413c416780c6059a0b5c06302d505a6031816888c7019c231446580ce1192650c319194131a60378c68963b004c58e4b1b80262c6a208c0130821009e00a8026890301bc240447b80de11ea23fc06f08fd11f6037847c813b003c04e409f801e027a050c00f01410a2e036828a851301b4144418180d60602011c0150045061e0358186804b0054012418380d6060a05ac017016902e600b80b8816f005c05b41d58032075205dc01701751036009840c851b01b4146418580d606120ecc01903b1075e00c81d68827004c209440f8026103a20ac013082906e600881b8836f00440db41b5802206d264fc06b193d33e6220843099ef31c46374b2d80262cb267ac5d10d7d33ce57d82c899e312b45f64cef83361612676c4a10a662fb44c384c911e133ae310859699d3059417983cc99cf00840744ce582fe15fa671c57b0aea05fc2684ce182f2100a66fc45b08aa1a6a66ec69508ae1a72410c02108512046410881099b7212c410881114853366224842499af21143574cd583ee109241bc839094220dc3574cd383e6169a668c02101d5333e0dd85a6999b06bc10747a390721e8a407c847101d332e2038598908b211441a4cc988ee15ea30ec61b0c3a0112663c5430e1133162808cc386d21b8a127c251049e0b0a03dc07b06d20a8a3f9c11905451d6601887f30eb133062fd86e0997f13ac4cd4cbd8d2a112434d479b82fa0ffa39ec4eb177d09de13b80310e7a1e6a65dc24b04920b0a65cc46708491e2e418878b037d32de2ed86ba996b1324360477b8ef61d76420875d009532ce01080e0996313ac36f4caf8d5632b641a8803908e200c2c44cab8cae1682654c6d11355211642388450dc1329e26486be994b19042d04ca388e6))) (q (ReplayFast.packedGroup 6 0xd2c73889210e462614178834b05220a8c03c89c908c21c7c4f685551356398448180270f3f2dd43de4027924209d401345559cce1fba230c9210e46261438f89ed04ea0bc41a588e108c227540cb888b0b5e1e943cf8ac7103e1d1457a87bf03e207a4443888107a236c41e581bb12ae058c1c782d70146127c2aa8675003a1824305874f8e9e1d52230c9210e46261438f89ed04ea0d2c7388723130a11844d5871f13da2484178834b05220a8c730890300f209d45ba87bd004f37b4013446192421c8c4c2871f13da09d41a58e7108c212844908723130a1c7c4f6827505e20d2c14882a300f2009c6ec87bc804f2484471888107a236c4481815701d63994013446192421c8c4c2871f13da09d41a584611ce32b1c3df88811b62240c737ce65133111864908723130a1c7c4f6827505e20d2c4708291054601e43f784e70a2626ec23081631cde0f443a487fe88c30bc46d4827506961f143fa87bd0aae15641e5846102ba0e4c3af4e6b939227c44f984dd1cd61c9c4c2829116ee2c12737c16302321562736c197100539ae49089ed13e216cc17c8d550d5939a636489ba9ccf144c6a6477b8ef605a2732c4c91105398e447898a95bb2b745b34e6185ee2cea72fcadd0545397620484969cb709c4307866c9cb313ac5b34d4380ce350a72bc8050b09395644e89ca9b9f0bcc6e74e519ca2265a729c0b305a52236264888c9ca3170c2d04e4f8f8e1fd26ccc34b1b31393620484269c9712f47024e4989f637e454b8b669c8f13f47004e458b6a18a42cb40ed89da03b26b7c5590aae04dc0b384611add390e1a58ce89c8316cc71fcb770d5903b607684d89c7b1dec0b34e3b83a616a271cc1cd05a138de08f8073013938c67188aac9c6b1edc3df4e338d9235321aac29106a938c641e87fb1ad938be53e848886ab0d543f94dcf8522373a26ec4dd127938b625a86ae9c5710e43af4e2986a2389e0b283cc9c4b22ac0028007105d388627d8484997f13ec65f40bf8ab202fc24f4e03825203aa26ece03124226ac26e82df05f20bdc4ab89f11b1e240a26ece0309ba24843d489f11356367c7104e23827e287a710cdf313311ea64d5829106ae1ea44ea8e2110921e8c55b82a30d5e01e425087c9092d38861ab87a913aa26ac5b384e71c422a1441f86af094238144cc4e2186ae26ac3d489d505220a8c03c87ef8f921262283c5070eae1fba70fc4c10d79387625486aa9c37001c40a4e19800e211a70bc4b516ad385642687fb0ab1384e2e48a649c230a1434e4e0f89fe1d7a705c7571c15383620485989c171dac0424e09881222e2703c7a70eea032a702c4090921380e26e8dfb1391380604084869bff1d8c4244dfd89f62d9c6ec88429bf713ec5b388490faa31da6fcc4af0d5d37de4cb85c313b937d60c6821a9be735e44ef4dcf8696373a6f8c4c91ba937be4c2839112ad37b626489989bd71f642434de996ea20042c24de78fce1f7a6f2c06100ca07c26f1c4af0d5e20d45398de1943e36dc2424ddf96ea20026c8c85f10b236446eec4c910c9376e3cf8dd985222dd26ebc2a30f4e29f46da4dd58b9e1ae26e9c4c91af137460cb85af0b09373e03f8ce90f2b2b2c15142158f2a08526e6c0a90589372e1a5815d0799372604082a29b8f051c1ff4dc5800a00626e1c6230b3937062da85968f53065c2d887a9188536fe5628dbd832e161a26ec4dd1b771b244f94db98c8e16826dbc4fd09f21d4a6d4c2911b5129e603f8a791b6b12c45ad4db3919a1d7a6d8c881110e240c18b89569b5f166c2ca8241036936b6592847a9b5709d41e54da986a6369e0c982a09afb09d444044dd89ba35f26d2caeb0909368e5bb86aa9b432dd43e84d9d831229126a2c98b0946261a26ec4dd1a8a367435c8d9f897a26626cec5b713bd366e6b386b89b3309d417883ca9b2f16dc2e7898e8d870ca43614d958b6e16826a2c93d052227c44e4892105f212a46b547c9881226623b6c5b50b41137626e89d48a8f16f44e544dd8a8e0cdc3b687c91a8a24f219fc33f09b935161488b75106627c46a289209b2716ac2d04d4585f235123e4cd4d0f9226ea552c5bd0d751f263e484a1154a24a46bc8932954b272425589210522364c4c28aa51115364e6bd89029b231af4188831711d91f264f987c91266361449447c985222dd43cb88010f3e1e643e489211b22139c26b4d91911626140cb8d7b12060bdc5f68c4312ae0d2418886f70d7617dc2d585849b1f130418b86bc9b1b028c1694d7b898235ea6c5c43b0ea1361e36389e69b0b12f46bcc5c30d7135b603380630ab5359e25e898a8edb36146bc876d1ad9356618b84c90d7933b6264895a8edb33b43b64d57937a14cc4d74ced9ace14cc6c448c39186001400387ec8edb33b44fa876d13a224546ab89308edb27d43b6890f1256355c4d3476d9b0e1db448289391ab224b23b6c76d1222355c4db4d87922627146ab892e99db33b46c3899f094626f26c3c4a11b0e243c4ce892b09560a4447886bd06522dd44b9879f1115361e25084a3131628c435c4ced99da267c4de89311b0e26ba6c0c4e9182133b66c0890f133a266c495829116ea1e5c3cf8799111625cc1d5894517da23c41948ced0d7936066c08d898d8a26e26c0cd811acd361e2748291182330443cb4d799af225ba6c2cd7d0e12) (q (ReplayFast.packedGroup 6 0x20b45ef8eef10ed20de00080030fda0554417885310d634ac681886709460fa442c832907fa055c304403d816e217c0018001007a0f4e3628852807b000c00083d3105e20dc435803d05c60b8443a8ed110b100f641b886b0db63b8438483a510c2000c00083d3105e0a3c01c803d0d9e1fb476d88471e5621640bf8f391e3215e2795c28f1e56219c25983e89e57317c789c4b710c93b6e00080030fda1b6c1d288611da220b478984a11db53c4e01c8013001e00f424b86bd0a5a0f742bc4edb89720fa44334ed18652293241bcee1000600041e9882f1d663c4c41b4eb385b60b8c16f887510b63b6c35d48378aa21b6c7708709074a2184001800107a620bc14787b910ea1b3c3f68d2b10ce128c759807f1da221623dcc5510006000435280d90f7221dc424883718bd3b86001800107a620bc38e87110e2e1c6c429884700161a947988ddf0d5a20d454a87b91dbf1b443fe4e498152127a3dcc86b000600047248b6710ee139c62a43d3801e004415b82b91dbe0f4c384436b8eae1ee41b54edf801e004415b83eb0571377e2d58013002216b458a41098b5e377a05bcedf075e00e400180010d8a1b4437c86cf0e02214c08487ed1dc234ac68180b687d301fc7594155801e004479540d9801e00443528f311bf2392441a885d152a2fec15c40b78002000c433886b10be003c00686a7094614cc06c83e902aa028c05b849f01d61e6416d8329107a37e442343e9801e000c000801102e620b476a885d056e0fa415c40d98002000c433886b10be003c00880d902e620b42678ed51e59036601d80390002055405b80d90a960e2c1fe4ee18d9e00e400086d102121c0437c86c51dbe0ebc02d803d02ee055405b8ee11e7314b425d8c5e9dc315ec2bc84c501b211f434384009dbf3b8476f4f378692335a770c00100063b8276fc00300023b7a79ac00f00223cce1bf82b89e630b6c1718f2f8a962172796c85d1e570c7415b4f2984b20a2a6e5c3951b953c9e17d8e929e4b003c006817f098a038a791c4a5090d3c8625f88649e3f10dc2424f1d9e3a0f3408a8111090d3c7608d8117090d3c6e29985569e3313144324f1786ae335a78ac1c7074e0b5a76bc01300223b5a789c0030002139c27d8c5510ed3c4628984989e1f038c786c0a710593c2e2d88de9832e37a2784c17f08013c0e00680111e053c1e2d8819717a72f4c3564f05894a211a781c287041d3c066ff86e29dff1cbc5644efd8b4e193c0ea4efb807600340088ef98416083c12a828c9def0cac35e4ef584ea07a2779c5ab00060004397872b10c6002c3038a2110de21242e28ef18f522052703ce070549221e13a88869ddf12e462f4bdf894e01fc5ef8bec9ddb1a9c5194eeb9da61af2774c0eb01ce050c0c24ee7802600342134ee5894605945ad8ee395d61562770c65d10553b7e02f865b10553b7625e88649db7176c4324ed98bb61afa76bc5f70c0e16744364ed589462fb45158db49da30ca47684ed389862192768cddd0d79188e1818aac8c43188c31080449d9f0c8c766c09905693b2e020803f0c7d3b261c2838700891a863d986a09d8f129c03f87d909113b1623c84289d8706c42cb4ec184ea16cc3394ebf991a3af6562881a9bbf377c5d644dd88c613743e6415f86ca057c1e84e6f8dc21b7c1b28363086e39ba0a3c14703013aee185830919fd3ae66ef85829d6f06c4311862105660adc095804490a3231c003800510a13ad618582d09d670d5c2788dea9d630c6c5774eaf858a09341634ead83960c541054e138e5a384a554c495092e04bc5544eab8042109a2c7c58f0b221142754c4e7090d3a9e2d886ac9d4b001c00b4ea38c8e168a750c00f0026126a74fc5d5132d3a7625c8a629697102c5a54e9b88ee15fa74cc07101393a5e14286989d2b05fc1fe4e93896601fc5ab8e9194720a8a747c4a5093d3a362d689149d171294355474183221d02744c7770fc93a1e3038e85909237464028dd09d0729a40f74e8184de0f2a73fc17f0af12cee1798b3a9cfb142424a4e7b8b5e2eb273cc5790afe115423e4bad832e2eb273bc72f1bab130c6ea4e7580f21222739c06700ca19ca550c6331541137e6f28197119109e626f82789ce3003c00988670a3a126a26fc06b00de137c2bf427980d601bc2be41f18a3a125200ec01d03db07c40f6824904f139be23180310f9d39ae22f857e9ccf01fc25384889cc312944d24e2385f20bc44c04dfb8b721682013c027127937b62de86be9b630d6455ec60f0dc11fbe27d8c76817f1f543f087fb017e121a3decc270dbd1e9617e8165079d182e220840e89bb1d4c0cac1950b0911862dc8ae2804f1374490802706ae11844f8860b05e2261439689ed0f4a27542d786070dc221243d4c8051b791e96490846113e2182c17b890305b639ba305c92108c227c430589d5113a22544f68a850e5a213c5b38d210da634da305c92108c227c44e4860b150a213c5b384e709f626ac72589988c1727243058dfb1355182e5278191124211844f885531331182670a8b668aa7173c55e446193920be472487a8804f248447089c909ba27cc73587230e3e26144f6834b05e209d4230802713aa065c44585af0f4a2b1c40f87450f7e07a41e883cb049a058c2a986750c12182c2aac7531c45009e4e489210e46261438f89ed04ea) (ReplayFast.packedGroup 6 0x3004695885f0d4e029c58a82c50f5e1f041e481651a2d2c5601e88630006000403d885d001e004415b8321102a33cc005827505720d2460086b71a56217c00982930ffa3cc442983cb0f7e2a543708607162933ce43c8001000620ac6008cf31a2f3b4c4354cf390be34ac600800f002201ec42e82b70d6e192c0008003064620b40538d1719e61f0415c8349007a389c4314cf38d4e1ebc6794c0198021a9c42f4c01980221e279cc60717253cc6007801106f20ae2600c0010006217c60082931dbd0b2641680a705913c3e2578a2e9803000c0008f0f18013c8600080031e1f217c01e8f2510c530066958c009bc7129c5f64d2b80f6217416d854a980301ec42e803d10c6003c0018001002230043d787b30f8220fc6958875056e0ae419083230692205441683cd079609d40b2887310d61cac567882a9a57003c008807b10ba0adc00180010d5e1ab4695885b063e3736256882c9803217c0018001058a30043e08ab71b9a211c03d885d001e000c0008011056e378c42c831f102a1ab4695c5b11a5621b26f1c0a710bd373642f82c500f6217400780030002004415b83231e19369e27886e298bf1c7c5674c0589f63012600c85f058a028c03d885d007a218c007800d0006000400882b906920f340ab8f0e86bb13c4243432f8e562b3a03dc8790002000c03d8ede844f0d746d3413386ba0a8411383ca80f701ec42c8003000204cc43b8f210002000c0998c5f10ed04ce42f803d10c60e44353813310d601ec42c828f001e003400180011b9a1b1442984fb18021e7c051832f17113736099886b007a218c03d88591b9a2c146ee88749b9b01ec42c8ddd007a218c42f82dd069620d45638c430d4e0e444198a271b9a0a3c41f8749026621ac42a80030002211c1e582271976378a796c4fb16793c662e085a29ddf1efc770ca95167904ce43c86c510f2000c00088530266345e01e886310be000c00083911dbd04ce01e886306c204cc43c8715000201ec42c84c710be1a9c14782dd001e00343cf83cd02ae038c0518d171802139c2bc413380f6216478c81329b9b1a9c14782dd073237326e4c35f1b91078613481bb001a00442d581e10412216a715caad156a0f32197c15701c504ce14a803d00f62164715832f0006000442381db1dc2219c252885f0d4e01ec42c828f007a218c16e8855001e00340008aad106620fc51387491e5a3bbc07180a301763abc16381330f161d82777c03d10c6217c001800102ae3bbc5c4c2dd07222e22796c03d10c6217c16e8ee110ce1294556883f0e9220cc513807b10b2003c00680030002214c1b08f2d01c6055c79283cc9e5b217c353828f007a218c16e80030002028c1628f2587221ff436888789e27189c5564ee180f621640018001090612ec38288531d42139c01e886310be1a9c14784f89c57003c006800101ce03ac5efc14301752d5e2e286be89f337fc59e407b90be01ec43584f90002000c01e886305ba0a3c5ef88470d4a38ac4298b5710ee383e2738e0e9c570004001803d10c6217c16e8bdf108e01ec43584f909ce38ac749c34b1ddd38ae352828f0006000474988771c1f3c4c7504b5786c23a4a27cc00300022f7c42384ad007a218c42f88790002000c5ef88470d8a214c59e8a9719f501ee000800300f6214c42f8bdf108e12d43528b5710662bd470784f910cd383e001800114661fb42998cf080f7000c0008bdf108e12d442f86a5007a218c5ab883f0e9220f43fd8835158e2a540b2828f05ba21541b0807b054233a45c883970732383c0b284b510aa1ba4715855c97bf217c147803d10c60b74001800117be21ac3b788531dc2375e1b0807f09f6375a3b7c6c510f113e642f80a709561a9c01e886302ca0a3c16e885500fe03243b8876f14e62b1c5138af516b60a8c1628eaf093e13e427e835d0aa92f7e42f828f007a218c16e80030002029c796872102aa01fc2538f2517be1f64151853109ce1e9c4188775098603240ab85789e4b00f479288629e5b3b4c01e88630002000c429836110be0a3c16e8013001e3cb427387d9092e21da3ecc07f094e1f645ad4f2d807a218c1b0885f014e0a3c16e8013001e126c433807f094e2f7c15185310f4e1dd4064815710f21c542bc4f2b8d7a1ae42e8832c9e4b000c00083611e230d2c4298eef8d961ff2770c8771db73b7462f4ed18e5a17543604eb39cbe1b82738c1d50b5138be009801110de166c2dc88649a57004c00885ab0b35346e41a828f0fcd2af61b38abc98ab1b2c4294a8f9c5e1e5a519c013001e3c4241bc83514e601fc25984888f73128462f47058002000c43b84bb1ce1157e28e8c5484431f9c3d68a3282ab000c0008877097239c206cc5030dbd02de54782a2807b21e401e870510be000c00080b7007a1b140aa88471e621a94298803b001e004436886cd0d9e218411082930abe217415b82b906360f9c41680d90a86151402f8267014e33c40dd8d1a81b30004001885310d634ac68180d910cd157e36888610d9e217c0018001007a1b140aa88471e62214c2af886b1a061ee22afc6d10d8a2184000800310a60d5c42f8293007a05544238f310a62345c2af886717be216479288648abf004c00784990abe317a0aac0010006214c298803b00721c5c0aa86d1105e21841c586cf051e0d5c75988371da2)))) (q (q (ReplayFast.packedGroup 6 0x364441a8ac70da2152c4308895105d157e3518cf28793000c00088151c5e21b42a5882f1e421754005889d1dbd0ac60008003007200f443c83ab0561017e00180010ede214a01dc143080100e643288630006000401c88470076017c0058efb102a0564717886d0b5a1acc41d881f00260034212845f1d8219042d0886e80bf21d44308863000600042a5882f06960a4401c88471c5e21b42af886702b200f44188bfd0792364416982d1106a2b1c44582a310b601fc0e3805f10b10f2643c83c900792ff601d8013001a11bc212487590ca157c4338003000200e4423815910aa20cc57a803b0006000442386a3066e004c007800d084a109c23c84cf10ea21ac07080a319e633da3f6c4710d250f4e0b280c880bf02c402f403b8022003c713803b10e6000c00088310b7e20aa01dc1590006000401c88470b561acc41d8745106a2b1c5628e2f10da218c01e8669007620542ef819704ea2eb444581e910721ff40dd82d107660ec402f86570b5100ee3348003000220ac01e803b001a004460f40398006000401c886b07a6214c3908eea87a700e443580030002152c41788631c5e21b43f6872b1de6002c77d83d30b5e20523f6c0391dd621aa1e9ce2f10da000c0008607144621bc4248d8b1de100e62a8803910f2000c000854b105e00f42af886710c6056403f81650fda0b4c05180c90ee229cc1e98a3389f636d23f6c03d071e0ed46e78860807321646ee8039001e003477447058ab2309c59e455f9db61c14000800310c6157c42980030002211c0ac8aad106a2a5400180010a9620bc7078b3c8abf157c382c0010006211c382882d0a9620bc4318013001e21ac0b28d170d4638ac4298a330fda14cc5fe8ea189ce1262715c159007a0d84715838f05a5345e435854b1a2d36460ac8e2f10da00f435985b110de323c42d4d17814638bc4368003000220bc43181590d462ab441a8833152a2bd468b47059c5e21b400180010a9620bc431800f001a1c1425d886b160a1a8c41a8833152a2bd443a80e10146345e67987ed1466214c1b08b9b0da620e2679c533093d21d601e803901ae06140a282d28e0b000c000854b105e120c43181590072003c00680eb01ce3a840a184e7030a2ab438288351dc2214a0f0cb3d10a505660f08849156e056443a8ead1a2e3b5c6794d179a2e3642756c00300020b6c0f08849156e056443a854b1d5a20ba6c8c00300020b6c2a5882f007a00e4007800d10c60bc442d8f0d0076003400882050416175c6004cf399e6216a0f0c00300020b6c0f088750a9620bc43c8d911d5b20b417b8eac9b2300f400180011e3a21a438b82bd017a3642790c7170d753c76001800105b6152c41782f11d5b3ab442d4f0d859e03840738145098e0612781c7230d7533ce000800305b633ca76bc2db007a000c000854b105e0af417882f710d221e438b8d909d5b0004001882b1b1700f400680110b8a3ab20acc2db007a00ec006801110de3b5c0ac885b0396081410582570b82362c14641599dae00f4001800105fe05644344ed7807a38bc436886f05b6000c0008c8f102a3b4e2d88d2c9c4f0adc42e4d8b807a21bc43c8d2b8756323a679c03d0563323c41541e180060004158887310560b6c01e800d0022078443182ff10b617040e5820a83c30b6c0f0885b0b823c0a158ce2f10da0b6c01e800f00060004008866910de33cc6958c8f102a0be41584d2b8cd233cc68bc159007933ce16d803d00760034008886305fe216c60fc1cb191e300410242b190ba3cd415888530692181c3704c0184ae0a3242fc849156e21562528aac87930edc1dc805e859309840eb426b84c6075a126c6e104932a543df41e185b60be47974159875621e203dc24d04920f2a01ec001000620ac01e886d19e621cc00980110b6a166a01ec00300020f244238cf310e63c8442f86a518021284695807b10ba00f4431800d00221abc419883f144e1d2468b83cb04d220c40ac85d91da6083c0dd831f0591056601e88631a563c8442f800300020f2442386a518021284357883f0e92345c1e6883107960784114883514e6215440a8c1f04d6219c713815910b21314435815d0ec2000c00083c9108e217c3528c01094234ac357883514e600f44318f21107e1d2468b83cd03c20f2c1148831102a09ac60f88671c4e056403d8769010612220accc01094200f4431885502b21d746c584849c4f217c00180010792211c3528c01094234ac357883f0e9220d45398f21007a3c7443141e18002000c4188d2b007a218c790885f0792211c3528c0109421abc41f87491a2e0f2c1348835158a33cc4398e2703760784769881503ba161260fc3c9180201ec42e803d001e004425f8c1e9da7003400885d90411389e42f800300020f2442386a51802128469586af1066289c790807b10ba352c3fe8cd71e62214a6efc4650ab9345e03d885d001e004458a4cf3800600041e4884710be30042508cf310a61a94695807b10ba003c00882b91dae3cda679c00300020f24423803d10c63c8442f86a518021284695807b10ba003c0088f311bbe0adc15c88610d660d241498833107e289c3a482c5079609d442d831f1e192c561a482b8879300f4431885f00060004792803d10c6000c000807b10ba003c00882b706422054679800b04ea0c8c41682b90692) (q (ReplayFast.packedGroup 6 0x83c1068189037109e613c88e28a7f2d645af427984f201ac5a8806f0a7e22fc45d84b70df615da455c079054602644554b9d897630b25a6c361051e0a8a13cc53f117e2d3413c4b518a7e22fc2848a5496930d94598c5050dc514fe29f88e28e1f01ac034803301d603a403880a08a7f2cc438788df00de01ac5a884e70a7e2d242bb4b5b84de347a5a8cb5b16a21c5446d871d116e1c6446b8b31189212145a18a730b5616cc41a88cf114e33ec79288ae96b72d4438a84a511b52d465988b4904f12d16037806d0c96305a598cb9d04f22cc43518b509663238c5ce88a3094e2d6c59888db18162d145564ba98b6e1aea5adcb9d106a2d6c298806f00d615ec2738a731146129c2424b5b90662bd441a88e3173a228c253806f00d62fb424f88af01462d6c628857a96b72a5453988e31146129c38788df0a7e2d6c4558adf0da23cea598cb31173b1c3c46f8b9d09e22ea27a8c6cf11853d3e03f82a697ff0c346474b6980da01a42d585b316d12ede0d582b8973b3d3c62488a3094e22ec5ce85ab0d562edc46d4b9d9146129c037806917fe2e7446d4bff97fe2ab27a7c8a3094e28ba615c6070b5a30aa7a6c4f109092e8e1a886e08e1f2e8c38788e29e931b244614ba380de01ac7a4857b0d8a01440268ba29e9716ec50b4f498a1a29527a3c5ad0bf22c0e3518b029e8b0adc0388bfc9e87022c0704f4180de01a420484249e7f17fc2c24f3d8c0e235a79dc8b70f2222ca29fc04f009a014427d84f1118e14fc4614f318c0e3cc42c14f378b8610a279ac4fb177d311e037806d0bee17fc6234f31946a212c36f4f2f8fbe2fb2598cb3104f13c96036806903960c4c1064f1d81d603a403880ba9e1b026424a4a9b873e0c1401f8f05023e04941a383f90daa094c54d82b29e0b0c1415a4efb86a224fa779c2870d293bc62eb8eeb862a1aea773c5f90bd53b7e16a82c905a538d671a83429d930adc159812b1d913b761598edb86ea0ddc0224ed7856e0acc2cb859b02561134764c24300893ade2e28a709d5b0c8419180229d4b129c5ad4e9d84ca0f0c02d86649d27113c0978044823b139436b8141023a040a736c6f71c5f1264715c5930571389e23c84b70ae9383e2e08ddd8392168a6e6c717153d37164578007000a215a6d1c727050e1a726c8c4790e6215fa409c5bf1b71185601888130c2934ce0088a1495d7128c0408d3315d6121a416c8a3000e00144164d8b851e0b741614d3382c613f42ac4d1f84e61d7a68bc6550b4100060008ec8990300047524aa180022a82310c0010c4131fe0008eb6955300045544c758002371262ac0011a650156000805480a7000402940178002005a02bc00100ad006600080189133000444c4c418002320231cc0010c7130d60008c7e8c3b000430e4bfd800231d258fc001163d2b0e0008ac29507000454145178002145a523c001148d011600080448c4b00043124add80fe12245398b6290f3103c24c4873895a34b2438c6a31b45038e25f80e2851b08ec146486f8002347a436c5b30b5a20540d8882890d708d410d4863895e121a42ec2930fcd1ff61bf83dd0ff9216e09283fe90b304a40c1482f8d8a21023fec12505691ee640285828dd30ad415c8321036d03261b086e8814b029424f813b0191152e186839f191d0f260008019002e0a3c148885718821ff202fc3ab061a0b5a01ec5d50a9500362618d788007175c3604001807a000c000800d00be21741e4830b0612373442343c980be3cba0acc72f1d39017e00680030002017c782805f001a128c435800d09420564717886d0006000435f86bd0e423bcc429415980be003401e800300020c5c253882c82ab1a8c61a405f8002000c43b87b9001900e656e8a4e801b000c000803d0072003442c8317108e38bc4368309105e0c4c40a819702b20552006c00d00be21e2006c00d10ba00040018039007a056418588471c5e21b4183881503c316c478941558b62004e65686b2801b000400183c910de05640068ab710e600040018877106212f42e18ee6801b216c006800100060f2443b80bd10c61b1c429400f829202d2006c00100060f2443b80bd10b6218c4298e931c5e21b443887c10002000c1e48877017a216c431885310de0564006800b001e211c4338011906a2b145ca400f800600046c58155102a35f4435400d8002000c1e48877017a216c431885310de003476e8c5e801b21243e0800100060f2443b80bd078a0a5401e886f00720564009800f001a004419a81cb0b82082413483d102ca21ac0f0849890eb19e42bd4863878a0a54437803910c621d45aac849144121d60ac800300022adc76d8873955a211a433c5ad0d65218e717886d007a000c00086070bfe21cc41c864710c621962e08ad690c70cd4430c5bd1b71216e0ac8003000200e401e88690622211c717886d061a20542d888378d6639b441a43c99c5e21b401c8159007a000c00083c910d20c441868847102a16c441b86b2879301fc717886d02b2000c00083c9032e2d4c3ed8a8511160a9c3fe836118a91dbe390854b89861ae21e4c85b16aa000c000803d00720c54423815910a90786001800109ce14740f042b1814a14e424f405f9c5e21b400180010d9a1b1443885ff10a500e601c81591c5e21b401e80030002219402f887907560ac440a83c9108e) (ReplayFast.packedGroup 6 0x17dc52b88bf095e2f7441a8a73174d2f76028804f009a00dc7128b2f85f22ab252bc8bb020e2b8c46547e9906a2b1c621406f8812126201bc06f14ae236c59788a7006e0bfc45b4037820e232c3f481ab11a600da3f4c7e914ae236c0378b2f114e0c0c45182ed115e0b6c0358069015e3d0a01bc06f05b6041c4658035006e0acc2cb837f1af62f7431e4b2f80de0b6c45d8107119601b403481b10ba6083a52bc8cf020e232c45d806f05b62cbc45385cf111a1aec45182fd189e22da037c107119622ec03788b714ae173c18e86bb189f1c5c4714a57820e232c45d8c3d14ad311614982c698670c141d582d094af238c46d8107119600d401b8a570b2a35ec5ee86c50c79295e03788b7020e232c45d8409117e1b1446f8ba715fa295a5f4c34900f20ad2037c06f17572ec446f48d789d23d22469c1071866232a037c06f115e235c46d86a511a6041c46588bb0d5e20d45398c3d174f209c2fb88bb020e232c2ca8ba7081222fa46bc06f115e234c08388cb1176298445f88d71cca228c5d888df17562fa45d348d784f2231c19188a302ca041c46588bb14c222fc4698bb111be2e9c53987f71eb1234e45d8107119609e44638c4511b6298425188be80df22ec08388cb00de128462288db0616220a037c107119622ec13c88c71ebe236c03784091762237c41385f70b2a16ac2e985cb0d66229c46b8835107e09d47428a950e92234c36a88b306a21e444408c4f114501be08388cb117630f47af8279117601bc0348f650612133c2144f65917e236c556883514e620cc57a86a300d601a47b28bab1d1e028c73a80e09ecb236c45f8279118e2ab441e87fb114605947ac4f5f820e232c45d8279118e29842e7830b117e1aec73288a302ca3d643fc87d5174e237c38588e29eb700240d58bfc9eb309e4463804f009a01445d5855909f613a47a488de975709e45d588c698470b746114f5183aa169a79ec5cd1d853a162fd88269c5b06242d34bdd820e232c2fb861f17b93746004809c9af7041c46585f70c522f72617cbfd1e8a002476f4bdd904e237a5b4c4af156e2ab2558c8490dbd02fe42480bf10992a2e2e48a5a94af09e446384af00da01ac3598ab1115e238c1828b6907562a2c46b4827904e1f544248a56979309e425188c6978b217c36f4bbd86ae3aca5dcc07f05c20a8a5d6c351110d209e41388bf174f09e43f788c6806700cc0508e2c965f041c46585d100da01a45974b8d81322dae18f82b6968b0d846174b2f83622e3252ac3570dc1280e0d883190565209e08388cb104e16ac7a088ba904f209c46d8ba704f2231c027804d00a2230c52a84eb0dbe212455b8d2d020e232c13c8a0294af1b7c13c88c711c6013c026805109d63d42455c0790eea033a387c5b70d7d14be38b8d7a820f013c026805111c6041c4518a57175a14bc38988d70e1e2dac7128b2f109222ac52b8bc9020e228c1958bbd0d7d2cbe028804f009a041c4518a570e1e2dac71288e30a5e1c5c45b870b11be2eb4510470f8e1e295c5e4810711460c8c5dc86be8e1f238c52b852f0e16237c13c88c7117e13ec38988d717921c5c45b8bad020e228c027804d00a2389438780c906562124455cdd1114d14be52b88e3168a0144027804d178a38945d888df175a295c297810711462f245ee8d8f1af61ae435e88af092a22dc2d582db06560a3c1b088a71156065c5974bdd9762237c46b8a5717920144027804d178a38945d68107114609e446388bf0e1e13ec194832b116e229c74280c897932f2452b4b45968a233a5e2ca57020e228c5e28af8975b238c79e8bad17b93cf652b88e30e161c4c79e88de9e6f0d445d18249110d38b60358069009a02ec0704e1d85be065c6de8a6f1885295e47186c514ad37362548cf296df062c0db4a5796de237c3038a5711b61a8c3138a571c3a236a627c279118e139c27d88bf013212625b7c8d711be233c5b788db0d46313c46d8a570c4e387252bc8db11c616042d585ad119e235c6dc8a5696ab026415c47a98f522d52623c1c305a130fe3558bf119e52f1e18f84bf01323342083c107119d2eb64718607188e235a29fc009178d041e05e88bb020e14fc5d6827900de01a42678422978f06245fe4bad8b0200dc209453f9176170c0838581178d041e45d88e304f2231c027804d00a23cdc46d84b51ebe234c61f853f1eb607440e588a70b62041c7128bad146a20ec3594bad832e238c037806d175a161446b85f70c9616fc34b410791c6160402680330fd2224c04982cd0da21b3c0838076987f3cdc46d8f5911c622bc3538dcd014e38b44198a27187e0b1a716c8e31b9a1a9c13c8e2d118d3d8e14782c69ec32b142c24f5f8d9a238a79bcf3711752d163898b449eb33d6445d4f5d87562c827adc2db06060c044538d2b116d3d660dd853f9eb2236c29f8279118e238c57888d71eb2236c4338835158a238c57888d70b5219545ca88d290cf12d44334dcd85ce0bac17788b7114e373446d4f598b86169a578c64b15e12e160368069170a2ca2622c2791889313e62788ce9eaf0c6c7664f37897a01bc0348f369eab13046f64229845208bc1e84e1d84f238744634f538bfe2e6c2c28f3b869206441594d1f89d62d1a628c189036d312617f8ea6982f09e40134b5f845616125acc06d00d2083c0c4820c96a3))) (q (ReplayFast.packedGroup 6 0xadc15a88910b1e04ca7cccab50d653e5e4ef8921127a29d44ea4f9592e625744a289a10a96243a7c9c25505153e461878ad88f07025415a41dd83960b520cec4f109b504ce1be837b008901ee1b0807b07960a8409981dd037e1e0c0ce4af795ee2be426485e095970f2c56582a09f1f0c5c18a80229f1b176c25e83150d7d3e2e1838ec89f133e2447682e911d13e2618082ef12813e1e47d830112f9051e2bf81470ae93e1625e85d518f13e0e0e58f5c9f0339ec5378894846f08dc10f4f7f8b863c0a7bec1a50b351e9613a87a49ef7068c1594f798046108a087c391021d086610c800686df0dc41b78044983b0acc60e82b89eef0e7c1684f759266268448b88f9178e263a7b9c9cb0b62245a7b8c9d30b62247a749c9c509d226da019c0331d253ab60198eac9d9300cc7644edd80663b7276bc0331dad00060198000954300cc55046218066188263fc03318fd2aa60198aa898ab00cc62a40078066001a002c033000931060198c408c7300cc31c4c35806630d230ec0330c39315e0198c56963f00cc58f4ac380662b0a541c0331505145e0198516949300cc5244a478066291a011c033004500960198024808b00cc0224625806618927b7cb7710a93db62df864d0b493dae01985150a2201127b4c1271d993d9e3628e689ecb08fc0dc48898d3e22227afc241057138660198e189eb3116c5e84f498066310431e4f43806606c4761859b089a3b22087c2e9021d1a962bc857d088e11f2087c6a5021e1ab276dc0331db53d0611f812f07113c96121824105753c6e1248ba29e2b025418d82b49e1f13ec5a34f078722043a43ac67710e9386e0198e1a9d1f06c415b4e8584c6075271ec0090826010c0dc4e0f8d4632ba6fac495093212dc2074dd78066146c28f804497a716b45e94a778066102470285950b36342c22782410089000e193872d000505260a48a76830304940c04d7b9a5e24a26b7c5fb126935762da85a299b713c436f4c818b72168a469c5d911a531d617789228f130d446d347838f121e0a627c36304e60f2a10ac17f0af9043e41f87491066289c41a87b7152a0d441498791174636c46a58345068610ec08785fb0ea201ec10a4c438b4224ca5f9c5d90d391ac65f986b0987b0ebc1d68e24982f0a142014beb85262dda57ecafd0d612f7601986950d260a1423b8c3515061bda5e4c1750af92ed60568052976309941684bab82a2054c1694b21838e2c825d3c1c504152e960e985a2971713ec66d8b46970b0a4c5a54b71924a0a4c4914b5d89463c6a5acc2dd17492d2e6ff86de95a7258c0cb890895a325a4303896294ef01d40814a6185ce0e447144a578066001464048e3997e267427889ac87a701fc17983d2816f02dc77648df8066001c002885291b7109c21484450825235e010820e91a7008410648cf84c60136019804c917f32fc36f48b385fe22fa330c2e11165197e32f805d0cc1137603384dc919735b46b748c78c0e325245fc4b515a10fa614883e891770be478348b780c638f2459c6a717d522be1798dd6914f129c158422785e2089a451c62b1695188e256862290d7193c70748698d463a3a413c30d1e291ee612d8df48e0f062c43542798066001c002882a820f1ee4424406d8066001c0028868801f01d4007406b8caa16a2028c033000a001c44c404f80662b4a026c00718e900ce45d8107119630f40194037836a1672019c033175500d63bb87da806700cc028804f009a00dc7128107119609e4463882706c217dc52b8597117e064427d8035115e308c3d38a7d1792121201ac8270bee295c45f81071196165c0c88035114601ac46d8bdd114e3c94467406b9176041c4658069862e399201ac03300a2013c02680371c4a0d8413c88c705e601fc1538a77146500ce45b806b11b60144027804d006e3894019803511460b8403688ae806b00cc16d8107119622ec0358e6511b500ce028804f009a00dc7128107119622ec03588db14c222fc2e788b704f2231c0198311065222bc451828f096201fc01a88df104e13ec2fb859703223574609403580d6236c45b8033062222bc35380690d9622cc3628037182d00ce0348107119622ec03588db0b9e22dc38380331e06237a019c051009e013401b8e25115e0a3c08388cb1176298445f85cf006a209c5d385f70fb6165c5428191036a304c004803311451c1e45b806b11b601b638388e280d322dc5c28107119622ec03588db14c222fc45b832700da173c034820f03220144027804d006e389413c88c7115e2d641478a9f0e46399446f88a30d5f13ec53c406b9176041c46588d3114e174c0358f41117d01ae08388cb1176234c45385d300a2013c02680371c4a01b40348bb504f2231c45b88d3114e2dc446f8051009e013446b8bb104f2231c08388cb1176174c2578051009e013401b8e2500da01a435286af106a20cc5398a2700d60644107832516b901ae5638051009e013401b8e25051e22ec036806b18860a9415088a300f20d241928cb317160fe25acc107119622ec2e9806d00d2013c1068b5903b12dc613c88c709f63c3c13c88c7095e041c46588bb0ba60144027804d006e3894036806916e12ed616d82e317692ec64578b85970a233a469c8d317622f7446f4c4394e60144027804d006e389413c8db5118d2f7613c88c7104e) (q (ReplayFast.packedGroup 6 0xd1210fc05d0775047636b86c9059239c410f86cf1a4204741f283c31d3a098450284810cbe12e439785a90d7a0c9c1ef84190bc1197e4cc841b00aa292c83f44819ce20f9483b83c287cb39c41d383e50cbe27ec1f2901d0622125430589990bb61204437460b8b86266222ecad312490f96738845d02b20f9420d84bb0bce182c272867d1f9e17721f2ce710cfe33e422983e488bb39c42d5845d20660c444fd867f092a33e430580570bb612060388ede88bb0e9c738901d0b86182c272867f113601342cf845d088a120233fc67f09c9047669086cf1ce240dc398811d0786099412b86990832416282ec95705c624f233fc1030929047681b8d210d9e39c41d3811d0cbf14f47e4411d8592348481b8159074e1cc43678e710b56389c30584e5020639f42509083023a276c32f86aa823b1cc433f857b023a0f84002864d20b919fe33f847100a141461828890a06f1b3c2d590330b7a277a81ac6a30bfe335a80ec5ab206539c602d9060940b1b3c164805d00b233e42728103092a27ee20d89989137130435b82d50cfb01d405a465f906a2b14839458f863e0ad2271c5c51ce110562e1827885931b5c16444118822254c16e8980882327ec50242c98d9241c420a8b2d043e1b3c80e814b09c6104420d841f0b1e117416485d50b86197a164c4e30d9e052c1e083c3020616ac164865f0b3e19f416a8075023a420233ec3df2065163e002889b08250b2636783c1078616fc2ec82c9206a117433e857520a20c142c7503594ae199c81a82d4a03b1b3c8388b2d043e16ac272815307860f0481b84110836407281bc6cf02a60f041e184150b5640dc002804f14ae3f1c2088877108e0b5420d86a307be4224828c6cf0b7e4142845c7270d312df64f18b7d13d142264f8908714763a2a843c9d5210b279c4f68b9513e1420e35189f0a0ff27c4834d06912790f7e1ef907e820701cc081501993ea40644f7508180ea02d408180eaa0ff0f742bf507d93a627945be89eaa0f72734370507980b241de02e854c9a431b2436785ab1a4241ca83ac6a3135230644e350518bb24142839cd2713e5105620c8445082941c613082650b524122837c11d0aed41b6020804307114166222840e843f087c82c906182a6052c83084e4a0d709d44bc50698d4627544f389ed12ae0b8c69950678d9e2662832c9cd13a627942fc89eaa0c73e243564c49924231244c250618da633e282cc6cf20b1417e1a88cc0a0b3001c1329059000d41763988698a0b712944d550599a62277a690c6c9146a212c6388d2113e5415e5d18984a09f054c0a584e4a0730ee41db8006843f1b5c81c86cf043e106c02d805d0786016c00484950206413c4ef5055a08a026c0d38044a09f2f447ac845909c9040e08f8102843f1b5c367904f0b22016c02e83c3043e277a829ca01132941464ed86a3004e259210fc05d00b6002436981d1031e3d6410f803f0206139422c8bd0a09f016c36b805d0d9e0f0c004840f0082110408184e51eb2277a826c02712dd38761ab8e1ca09716e4824c6cf13bd0f962ba83e50aed411e03c89a12076276c2528b4ea083039c0748125014140e636b903900b6017436783c32082277a822c13320870c1415950418b22017436985b903a210340c78043043d40fe2da89dea07b009c638503b8d46276a81cc6d700ba016c2d5841108361b3c1e183c12072407636786d30d92298c39789f3203a40aa810d021133d40e636b805b165a00242098041020616ac36786d30d92139481bc53d206540d61ef83db0d3140ce4f889f3204a1a8c81486aaa0631aac4ed4caf8d46065c65748bb8d4622ea7bdc3211ef540be19082b2a03340644f4502d906a29cc815c9c90fde26aa80cc9e3134e40644e25029906a409e5628d2693ef27dc4e85025939212a44f8502389f626fa810c4fb1379407e15982b9063e027a80ec7d7146a349a80dd01b11e212ac4ce501b8946129c47a501989f62ce280bc6a71299405651086df12e613ec4bb50138d461a9c4a95011882e1114206500f80d609e2806c5f70dbd402e2de8b06a0130104021838aa00f1cc410a4df98b962b8a1cec6a31bf10e6e1cd839d143d40160d8831905753f260038fc89d371cc474d5003888a112c2bf500184f63ffe1d384009ffb0a1c2e0820c9ff7011409987829ff3068c5d34b0b88f22c2a7fbc5c10b413fd625b8fea9fe706945224ff1835a0aea39dc7090d8a1cea7f7c5bb0b453fb613081d49fd716e453b4ebf9cf617e475f4fe9922616cc4e140f18ef203c27f3c4e91b693f961ab8cc09fc72a5c5d14fe184f608127efc65b0b493f7605882d69e33192c78c4fdb896623ba7ecc36107993f5e0b289c89fab233c2d34fd38b76169a7e8c6070dbd3f3e18681dc9f9b072c2e085a69f97095c34c48ab915620f27e4c00510813f1e1d4804f060a0e9c52b82d49f8b196432b8a569f8719343278a569f831a6c349823d05113efe3c287549f7b2a5c6d34fbb8c961c6c3844fb9860e323a7dbc27519293ed618381dc998f074c026865b198d3ece32888ce9f630d3c6a14faf86fa060a7d6c5b3122d3e6625a85b31f321e927d5ca9514d53ea6096809e9f4f0114205849097fb2ff404f803f036d3e9611c828a9f4712ec6eb84949f4306ac15b4f9f83a63e761db82d09f37196c32e8a568b1f) (ReplayFast.packedGroup 6 0x19441dd8708a21325e45d189629e1f423c8749021221217fc5d189731e1e25da8c8c17d0af5463e1928400a13b4274370513f807e44fa8c6c0791e45462e4bb879112c14626465849ea30f04dc0b45185896a12cc4ce46ad8c4e1ab28c1c97b05ea24ca8c0c80f1dcd3c967928f6a9fc312a44df41c183823f825c7c2e3171d45fe0928127056945f625f8f0c9b8f054c6e34f798ad205fc7bc517b8c620e0437b51798012027a8bbc961052224ba8bac06700c615728b9c375083145c636f8a5521d145be3988a88a2db2d9c499516b96e22dd28b4c32502fe100a8b3c9650f2225ea8b2c06300ca0f3a8b1c0071051386e0028e1aa2c310ec2c14b3186d22cc25b7c23516dd2c2e0bf8b0aa2bf1c9437b515d832e3cfa8adc80f14853f6e7ed8986a2b33f1c169515788ee01128aacf8b20da43728a9c2ff060223928a8c09309313ede1a88fb698ff06c463f859ca29f02bc00b4e719ce224a28a6c92b05c6251289fc09b227d452e17c830311cd452628490eea28f250c176890ca28b163404e5143901e17aa8a0c98709f6262a1d8c3b30762001a89fcf6b093144f618d8ffa9c33001470c50b38a1642ca89dc3670dc544e624884990132134a1c6c23f071944de2c1898ca26b26041b08938a19731cc86551338ae60ffa898c35112dd44be4978ec711e944b64c384af131544ae2608f0ca2530c741595127929213ec4a25109a2122702892c3070569448e176894494132824890c2e905da242a88fc45508b61a6288ec9cb223717fc4eb50c18ca61c6c8605119802e006416d82e305ae215a88bc5ff1319445622d85a8842f085c0c750c3a186247a6dfcdbf1069444e1478b7499c71cc46714b5396a6240a87dd0fb134944461b08cc0a21f059447c409d8dae0272886c36d1ead442e4bc85ff12f9442627d89a2813b1b3c04e860b2091441e0e982d0a20b314483682b29c3b181c70e51039396245c4bd888b12653cde3038f36a20325ec1c8894ca1ff12144d050fda046268287dc9eb09f6270a811d02313b943e6371909d124a2cf44ac4fbfa13a3efc49250f78162295a87ac6e30dbe31ac2fd89690f2225fa879c2ff12f5034e16880d305b143c625688eea1df12ec7865073822a0f42502c00720e502763678a05013943b615b83e7057135be6b78936a1d7009c4b04def9bde25ba874c96d12c213ec4ae50e792de27cc4c283e5174543962b583fea1c7025c24a50e1812e3e8a86fc93d05ea261286ec3070565436e7d18332a1b320d45398d8aa1af2fb447c50d597da23ba869c8f1121e35f44b950bf933a24bc5a988f4a14b42944d384a711fd03ce3bc80f29f7f0d844ac485b8256216a04ec6c90139066e7df819aa0d725fc1c88950969f42fc4a24119969e04645a14d31a0d6245244cc29312a501460288d3111313a4674886aca19b01c400b50bf872225ca844c29312992e565ca89c0813b1b4c04e507f85c60bec474501d83420812569c9a912762d4c480467f8342063a2f3c96916ce24da2efc60714a9138651d8896813b027436789990b8e277a20cc1ad05650fd652a892e823b12944d0409da19a047436790890bce106420d85df09c2407485f8e7d013a16a4837867f20fe0b64168807101a6347204ec5df0bce02742a0853d15a6074c83f409d8832106c33f90c90aee33e439a817d07ea01740bf809d001201c416981d489c3179c84484050832106c2ef901d217e39f404d8093008a13842cf906f0cfe14f4332825f00aa069c0c7506f88b233e2270c4190836226483781a709c243242bb873507ea0fc415950898b56420c84489aaa0df2264698906f0a8214f400350d182ee3642867c39112a92dc662e8b70839b0b4c1688017039a295a866c6cf20ce16fc4ef50cb94ae0b4a5efc0eb11262f7c07350c9883610642ba50c790ba43164a58d390b0519fe2728577028219fa861c1971275430613f8698a17f142458d508fa1361b8c5a38c6a96fb0c7415a425d84ba095c12246ab8d562df44cf89a7134a2e544d14b7d8d56423c6298b7ca17b252c1718930a177053c52b50b9929e17ec4a850b7953234b285ac9c9135624f44c28ee5120542ce2878044a16326a463b89c6a15f2d9c856c937177e24d2855c31b0565425602d9094a0670c1c15b411d8d9e04743e49032a1532efc4b350a7814e23aa802c13320090476819811d20962c7257ecafd09093e661808f98842b1c7410a50a5895a129447850a386120ada850c4a51671427e1a88972a0671b4c819509d86ae0d44493509b92c61e444bc509182660ad27e5c2651f9540ce36790332136170c4ef5033a1221b3c08e85ab0a261424819509b823a4266225840ea12f06442c4509580ba0f0a849c4a9138d424658d811ca1170a14845508f933e2d0c4e846ab901228d453e883b0d5612144d3411d8da60472846c5b904f1420676d82b8a0ef0ba43565073800a20c2838c94b05de23da6c5d02b13e501ee03d8d8a9fcb25ac4f189ef13d23f9449c5061a10627c482e86aca07f1b3c81f5037934633044d2489b92de226c4f94e7185c6250a690c4a510ed2b4e3328050823b1b3c08e8a0593be16e44cc49fb894a261a44dc9e713da3f9449e486f82660ae233ecd510d59197e2fd89908bc3023c03b448192ce17ec4b443e593ce17ec4f643df86a225c2164c2910696))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c44650d3933a434c4d252b98e5a299295bc8ef00fe24a295acb23000d4ace94e92b188b61682957c54125394ab612c82550b45097e12d825f0b454aae49e89570cc2240a938d27113a54aa64f68921191a2752953c8050b160a743b1522da45a26aa952ce2d0b2d4a8e4d484a3138d4a86194888c9b5726146d589209fab1c8c54f46658b4e1684131866480a33f54028529f862a323a94ec5a7119e168294dc4590b414a6600c85a6949b0c8c526529794e62b4a94ac46d0aed4a4e4a08de311d94a4612081b8a51f04942014443a51a1654221804497730a3c5dc528d8b3609042ca4d01865633d22f3cd010bcd4a2e4f692898c0e2752935c27f074e49aa943c8d10ebd4a16464875ea507113c31e528185c2304a93fc3270e5a175c35d527d83b2083213ec27d038e083293dc69d0d26096414452798bfe24d293bc429084e111423f527592c226744bb88f5125e0d2c59d51a3a3462772939c3151db1326e18a8c9aa4e3279449d898313d63afc48f526f93b2245c2fc8c8ca3b3476449b526d8a32145c5509206a4d710041fd8127030543f672f86e297cb26844df84a3139627644ee90fd0c0e121c56d8be4a4d30ca473252678e263192124c2491101435e3e88af521ad49961d980b3154d498e04580ad00ed49863158c90a4bf010401f863ca4bb13ec3a5525b807e06cc52352598ba247d292bcedb1dba0ad40d98095008949562ce809d0b2d494e79689f2a4a30d846be426f872e09bc1e7524f92aa01a44cb524d933201a44ab524b851e1d8a744c66d184a0f420b0c1610ab10f4e25183d31d12127a924c26f0cd9491e26491dd8bb64772921c4fb2485329e2ea8ca6a48b1f548155243a46e2cf2441c4c31105490653987eea47f174c7a1523d836247f491dc20f041609540ec4cb7864232da91cc8f712961ec65f687b123612fee5398a9517f628da91bc8490faa1fba91ac1b11e8932661938c98a467261459d8902a4631a6c634cc690d2948be56d86de9da30ca42648ed0a45b3a94481522b92062fb44ab52298656326a775c5db1dd5489e2ea84c918f14896224847ea4470a040d788d6a44313140ba8578a43f101c022521d898a11e441042c9872a0b22570c47515c102de14780b695fb1a8c57e4f1586fa3c5254dc3771535373e2ed84c91b9d462625191889cdf019c7374a8f8d462a3a3d4c5b10f5142fe80d90bea4371a8c71f4f0b8d463c2a7bcc56b1ef1073618281cc981b1a8c606467d8d4619f2831c6a320c531263518c489d231a8c7484afd894a2bf27b7c6a320990466351811897a71a8c5e94aeb8d463dba27ec4fd15d53c5e3518f1699af1a8c66b47d38d461f4a5a1c6a31685314e3518c52a0ef1a8c83b43d389620f4a5aec4e916b92f763988bdca43316fc5834bbd85222ef25acc28f16b134ce3518d3298571a8c6154f278d463c9a607c6a3181d2e3e3518b8ea11718c48455001861a40027a4c44f1e913a2e3518e8a9d4f1a8c7534e178d46385a60cc6a31831302e3518c0a942b1a8c50a4db7878a36da8bdc72722f5466e38d919a96430e9c5904411852a104290bc305161148562478b1c8067090c01948d7864a235a909c06300ca0f42908c537241f05742ac520d9bfe43e2905d1df0d7d332e8a78ede8de71bcc6658000a1af435c4a6520992e623c48d889448d430a4c35091b0a40f06bc2cb51cfa39e24f2902c69d19ba11ea6edcddb0545476e8ed89aaa40747f40d8820f041609ec0ec51db930a24f44f9896f1392476c48152018e5e2a428ffc1b121b947f60d58ed6a3f7112c2ca51f980d2263a8fbcb6715b63a9205bc07f05c202da8fac1b106423b5a6e7c32b0d8136de8f182e711cd09ce1a582910946059403f82f31b9e2cec6f5839507262b1c3df83d1143e09cc6db51f38f2620928f8c1ab148947be1918e64a3db350c2ae51eb865639925a7cb4f128a25cc47882e7133a25cc4a288f11c5247a655c91b08d871cbc26386c29d8f0a4c1ab82e11d8d479e18586baa3630a4c17391b0a3cb130c4c751e385ba0b8447651e1933e24ac4d2889d121d477e264898e824301cc15a82b720da048208fc23f008901ce039811f013d477619586be946f28dc15a51db852222ba8e6d0f915b628ca8d5c91b12d224dc4bf91ab05e20a448e651d9926217e449a51d79636108a8eac74921a5474e16f82f711d1410652b80052081474642186e6a39f26ac3ec8902a39b26943ec88fc98730c7461c51cb8a1212e424851c9a19a22428e3c23904760ae28b1c00522c52f7e04c832309822f7a8e2c189003107367e381cc9ea72b1454a8f52a38717544c751c1847208fc1ff4c0d894a30328dfc477026546f616f893899270d445f38c930dc946ee05382eb058d28f651e8818a3730eb41d78e18a36f13ec5a551b58c6a06a42ce51b3836240ca10fc05b043d048611f8121008946c61c88eeca35f1a8c3f351ad835a43728d5c97f069624da857c05b00b2198a2f9c5f3031d31fe18c8c7ea15342bc85485e6a35323244e7896312f2043c4a551a7828a053c074509ba1361b7c3718ad10c0e0d444bf51a58632068c15d5091863242428d1c9d9139643f47e851a1875a0ebc46f519f85020fe28cec969174625fa8cdc653075a1c228ccc1210711465e17c8894a32b12944d45103a20625928c9c05b00ba) (q (ReplayFast.packedGroup 6 0x4eac42487e11fbe4e8461589b719e627129d0c9b519e6270a7efc9af19e626f2420cf9b0b411bfe81885c7064a00847fc80d7274221040f9840307f21bfc2d048419fbe2102818c32501aa40c415a53afa5ca27ba818c9df0d9e008419280d5274a035c25f84c509921284051834906fe4ebc81882870e362c3c4698af3075e013a818d03b13f240c29d7c6cf207616ac818d031275b20d44198a9515ea4eac4e38cf313714eae47186e2a75340ec99c9030a74f02bc6238016a74b46cc2e99202a747238c27489b8a743017402c827b041a013c1fc539f864a00846688429084e05e4222939d82663fc4022539b802e02ec543c1a30386082a420cbb514ad1d1e19280210b8e3fe442092bb064a171c7a189d5004202b458482b5212227cc1a48a8703923f242338429098a12fc4e489ab205613ec3a34a8793e627c42e38ffd041a27b413486070b5a2a1c64a40ad815a05cc6594299958a3cfc54a8b9b05321f9a9ccc5b90b294e5e95d89dea72b115c22d857ca3db266425e84091a153da695686969b5b026c19184c11ed203aa12cd1cf0b2a017412c8dad0d25473e2ca8cdd0d3a36b620b8dac97232e445ab90489b9349144244b91862a0c9c5c886d71bde2614190893d12ae26ac195890312de0d2c05b4b91864224f44d5831512ae0a3c1958327130a0b6c4dd8b9113924af44f9836109e2473a5c8c6b9127a0a3c4c28903135615440b288af09d23f9c25889f3216a29e43ed8a730e3e14d454287490fee27b46e4826f172247b28fac5db23e94e462a8939113754e4e4c285510d961b5c67b89f327233534275874aa71f26142a886d7135626ec6a6938d89d21d2a9c5c36104ea3bbc1e55389878a0a5487c53878d9e257a5dec96b177a24e29c2c7251c4d4e0e09c813705894e061778aaca6ff0c7c91f537d8b764bb29bdc4a512e54de69588664a6ef25044769375852608829b9c9711f6e24329b8c2e711fd4dbe11e824307fd4db60d9859694ff295c0268a7ea6d720d442a477b8b763b0a09ac5af26d5043609a810d0ef54dae2fd8582a6d3206c33a4b778d462dda9b3c50f21664d960d78a46907300140038838a6c7242c18188eca6c309b43ae40d98c1a03629afce6f17852e4e5628b92a6bb12944d146ad8d461ab29adcdff17454d664248ab71d15463e0b9918ea6af12846bc8d44a6ab4aec4c953539ba6264a5a7cb4f20362cda8f0d1e112b947a62e28bd6a19f25b486791e884431a9c11046a1929225dc47a86a70d4145b68b689dc9e33071478c530592d2258c4b690e9185548f603c8cb2831b06340ea41d991ae06240ec46ab934227644fa89dd137e1aac98289d713ea263c79a8849156e2ab44a682db05da0bbc48b923d11f14cde83289f925c61b7a982d3050cd24cda355c4fb0cd21a8c4fc86aa980b3014556535192a20b8c49b4e3585c638d2993c28f264d4d3e11a821ca69b06c418f82b29c6b0a3c575421386960a441c982131c6a36629a5c1cb1fdd4bde05892f684e317f4138866ca693001400392990b7228129a3c8351a594d162d9890ca62305944774e8d9a2a27a498889ce9a2b3454746891ca67b264c99e8994a6870a4c8dbc6a7236d4d064ae84af12c14cfe4b08949072225da99ec5ad131948f6010923ca6770ba44bc5339906a2a548d15337906a2a544df89d913ba3cd44eb4e49948e06bc02245378a6e3922503c2e9140d4cd62db929c94ff389453f8e1a90630014003804d185620c452c9162a667170c4ad53319bfa2592997cba312b94cb61fd840106de04cc121812707154cae55b8d2c969f25745a789a8a06b269c4d1899f206a26a2994c6a712a14c9e3538762a64b0c2c7cf532385262baa986ca3526194c867b98a10a63f11bc214531d88de1a5a98dc1cb1fbd3aae25f8eaaa6333544556531795e209e298ac6391bf14c4e189802104f94c462d8891aa61f247c303891a9a63273c4de88f7122a34c44408978a61b20ec5084f5f80663d7a83fc41113fa24e27bec5d31ef931d683f8c7511cd4c2e2dc928c99cf0c9467353098356167251fc5eb147e41ea983c16505ce1582982caad12660b8c4a6415b82b6350a6eec5c71bb94c0e2d6862714294c0649b85ad12614bfe0118424a5fb0fac1f88f1ca5f7171c1034dc38366370a97cc4e722714bde18482d29cff12ec73f4ccd8502333297ac283035a083a979c30111f14bc60d48596a5df026415d52ed863e3d0a975cf8915594ba64f585ad13a54b9e14083f903ea0912972c9eb13ca3d1c4e95109a0ca2a5440792e520f631ac5219108a5cb27ac4f28ee713a50fd61fa8960a5c72a5c6964baf82e62eba970c9e313a217fc4f752df8b62243296ec3611d214b6e0e48feea5b3013c2d251e9938e255448f896d23d2240296bc88b14de39ea51ecbe7147a3b9a96ac39123d347a43d252d38e262a92064c28f06c20322968c89d12154b3e25e8426a59b3e3c2134e539ca6014a965c2f111c9397e2608d008193397c0644f258b5e3cc2507c08d092d02762608f0d01320c8c79284c10646283c04e86be9e5f2a5479752c9897a2aca963d1e914c13bde2608ef6a58b0b1455c8fd89c533bb455c8e28a5873e144c751038f46440a960c4bd0bb61ae252ec5cf14b935de1d58d76a57f19646ee52bd8e421ae25fecbfd11214a4e9498972a577) (ReplayFast.packedGroup 6 0x13ac26b47958f2a2e2255cc9ed130a272449e895712de37bc5ac8ab91675106620c804497cb029c35384ab19e5283e2608a0e81930b740644bc789724af25d9c1b300892ebe3148df8973f3dbc4f84b3b930a0d2c7218dab248e240a596c1970b5e181c72b4b1b8f461f5417980bd13562cec03f8291054e25bc36b89bb1fce27242618b2d1242065c4ea85cf16352cb626186d7137626ac2ed8b1ba57a27cc55fc4f12459211e3968abe82c313b40b0482791c626e44e384e913511d1e33084ab173e4c1a37fc5c50d751aae24380791121153676780990dea000424ec4050935104e2e28a1687ef13244c941c1a53610c20dcc1510a91036e911921e815b01145508c9081430084192884100ea0a1c7fe88d7009a05cc056803f048208d411f81af25ce100c8d3814f097e03840508e3d084a1a0c69740ad804201d414383251ffa235c0e280db008a471419280890159036e02184750372101c2124075864a008403a882701b6171c4208ff90a9a01140e082871ffa0fdc026817301c2022c20943f788ea32e4326844d0d2d070606d85c70b42008406d85c7064a21040e0808b015a001432d874683830704413854d008a036c19280210b8e3fe442083f7098a132425086ab080e015c24e46ab8382209c2a6804501b60c9401085c71ff221041fb84c50992128453a8cb9093b014c24e86cf1f91153606d85c71635036e06d81c1904e0fdc25f81c1011615320e0c3251611036e1fb84c9097e13142508075064a008406d8079274a32cc0ab86ab0dfe0a1c46981c105691bfe010832501b601e49d283f7099227e426284bf1342276c4df933918311aae2d585d9209240143558d2d107a1fec37f882b935226e42748b008dff238c2ac853313611aae80289e9134e26dc4f789d10c0e3a4c2998e151961127642988471052002c6818c2a8383036c03c81c103e601d41928cb3104e4e7401093a507ee12fc26484c509420f5c1f88a8d03b2098c65e89f92751070603a832519660aec1f688d681b701d4192802101b6055c070808b038206c42e991fd0032082a0e0c07500420c9406d815701c2022c1fb84bf098a2f9419282870bb22fe446940dba6fe0fdc41580db0116209c37f81c100ba12fc26284c9094201d41928021093a1aac10681d911ae062456f82af08261ccc5d9482b904e1bfc0e0805d07ee12fc26284c9094201d41928021274a32cc24e86ab03b22a341eb82b4904f01d4192809502f232ca37fc325247e01d4010832502e6038402c83f7097e131426484a1093a1aac46b81d9055e0ea45d746ab850e2f920ecc3250042076410641c187ee12fc26284c9094201d419280210382022c00293a5273a09ec41386ab093b1764824849c8d57083446786ab08ea1a5c22684248d5712744ed86d30d5507060108325038220aa24ed00513f22f1c6968835165a29cc8188d5e88270c94143801911a50fde03a83250042039c586841319ce01e404c81570dfe0fdc5f8904909392fc603a8021064a039c04c85c726fa236a24ec49d0852109c93b844525ea011224ec5d30bb2176c24e43f797e20fdc5f8904897f3471446b4bf1882600842e3842908ce011458dc1ad0502235a1fbc05d00ea339c0b9832500422c6c2ed92731b9e4bf41fb8f7b24f92c6e37f807519ce055c010832501ce026403c8b0d20762fc458d92ed09392c6e010931e893b40ec4fa900513f22f1c24e8b1a97e327d42d585d30bb22c6c8028bc7093b34b424e8b2c978f27d44d389b71d2640c42998ee2965b20d441e8a730ff640c42ac88e3135107060d181c1000d1bfe03a8021064a039c0458099082615365e3882e8a931524367854c88270c9404a80d182f2334203ac6ff165a176c2d58413208e034420986ff165a176c81d90490bb2174c2d5807501460c94668921702ae05fc58dcbf1135227d44cf89a716362692209c0750825034603a80d10827026424b917d08964242068c6ff165a176c81d90490bb2174c2d5807501460c9401084131e3a055c0bf80d113ea2c248028bf1134e30fc4cd4bf193ea40145f889b71d2614cc5fc8cf297e334b44198af5106a29cc67987ef1371108e5f8886888272cb437f8075064a00840b98cd1012a01e40a7841302a2176c2e98423203d40c69d18486a03f16ac4d089f517b2276a802c9c51386271c4de8b1b91c630aa211c47308462c6c2bb4bc783460dfc80f4b2d8dfe01d41928021165a02c40b99203178e236a596c075273e0c94010808b27351bfe03a83250042171c7fc90cd273d104e099919f008901d619280212062171c7fc8bb500420c9481885c710821bfc06a80d7097e13142648a5700ea04cc2098cd30575104e09985c71082295c7ef8b090826100c212846f0e6501d681885c7004201d465c4841839209ec106407581aa40c47ef86ff0b8e0c940108ff901ae12fc26284c9089a112c00b80ad015e01d458482b5165a420c2e384a106920db4420820d03920f0c20087331f863502420c0a3050e09ec4208a57256213927efcfdf20091bfe81885c7097e035426284c90942028c19286cf1f06404c37f82bb11ae0d241bf8133050e21047efc40714e921069d68fdf13a627ac4f785ad1a591bfe26490311f06404c25f84c5094206440d886ff06920dfc36785c7014621041d781511f761b349d78fdf91c6))) (q (ReplayFast.packedGroup 6 0xa3c21382a5032e42348b14c1b800e00148be809909ce147424b88df08120554414447f983637140368e19000e001425288771a0a281440a8a7f001621b4250828f142220d454a847f105234840f88a2311bd348603c8e9125ba3c4260dc06d1c3212b44168007000a129443b8a05102a21b42508d2106260c2470d8e25142220d45628a95183611fe003800508fe381446f84e716793c6e2048c1b983620a2690ce19095a20b40038005094a21dc40a886d0942005452b804d01d2039c16b815701320e3c7128a11107e1d241e68fd91e2120562508007000a005452b82db102a01b417a83011c4a20b407380991a41205600380051e362054586c4a1000e001400a8a571a0a12b4586882c9e370b6c2508007000a005452b8303105a03a40bf8d0494ff38642508f1b04f121b613c85ab00a3001402841cd955a073453f806c839b34b413c85ab05b6001c002801514ae01340e688151ffa082c005886d1c4a0b8c0ee8856839b001c0028b2f05da38940e688569e37001c0028015140a341423c85bf085129fe0038005155a33ec17f82f514fe215a23fc40900a6015c02a801508fe12dc846842688ff2ebc02b805300aa11fc319846104f111fe02b805300aa102400a847f211a109277ec4b70a3a3812771cee30d793bee19086829dc71afc2eb87369497054452580b48847108c42a4e93825e14b2222c445089615ea651c51b19453a16174839c90f321e44d54ba1a4622e847e04c698bc24ab43278c688d431a0c18586a09a8f3c6c6a34e7d9b2a395e74285a69c7b255c4d58903130a25bc25387b09c530c5467a4c998e5e130c64c4a999532284270ac5b116e628ec79f4ded863245ca69cc8c10d9e238269bc5331a23255c36789468a57112c295479f897239f200cc68306460c2c00c8b17020216f452d8d1112ee26f44e4894911ea1e7c70a88429a231b6c341832306420c2c58b85bd14b6402c48189570956035419b939281ab255c4b7829301a92e8623d80430511224e01f852a8fdf2f9447b4683a5a61a0c4d58ba125a627cc2de8a5b0032224c4c2896f0f2221243ea85bd14b62c5c00c8ded17421a0c44987ef0942271c4ce8b352315224e44992d3162e31ee36b8d4c91272e8444992bb132e1a0c2de92d300322c5c52d89c9135634e463b86d70fa21f144dd4893a5a62c5c4e485bd14b64b4c4c2801925a62e846f684a113e6224c2ac816512052ff67b68a5691272c5c6f68683099a040496980190fee2a544ea8b471026279a341d2d3111e26620e9c977129223d48d8896081ab37bc4e4898512ae27cc481896f1a2238a200cc6830616040406a81d3112616f400c85a68ddf34dc4f9401983a200620e9c683061616f47dc81cb029707740a78fc30b490356341830b17424b4c2de8b170202296c3778a17104e1b5c1858ae918f6035416a8aa717fa074c0a583c098f70c2c15b8e2d11212ff641386d706160b5455381d303a20f0493180188ddf2c5c341830b1742209c36b92d30b7a040452d8a170dde16f458b84e70d060c2c5d088270dae296c0908a1702021394369929b17fa0b540e0804322092ff618581010b7a218495a81d1029e3ad2430c89100e22ff2377c30b20f231ec75a8aa703a24722341c68306422e8493389f30b7a1a0c53886ef0982040458b83211742209c36b90e916b20a4c9338c8b14b621846ff8f0e96b3449c4aa46ef8d06499c4ab8b170d06499c1908ba113921bbc4f984eb0dae26ea377cb170d06499c37789c890f313ec4f946ef8b7a0c845d0926714b626144f98903258e25ba341c4e7162e16f45ac86ef0d0631e47c2899710f2262a70aca27236236ae368896090f31b3c35488788d0736ac4cc8ded1d5a2b3c2de85a10d0610a26d5cd9f16b1317e898898490f313ac62d46ef820216f452d8ba118be1c7c25e8879070a0aac377800124f6111424c48798e3e1bdc561862f013621e25accb170d421b3c36288268f3f462c5a386d513811a86350890325762662350c6a10dae1b2c58b88270b7a296c6a680bd0f3e36ac4c1897525261f845ac4dab817a406c3a589568f3f2c5c4e446a1962e16f452d89992576406c35086c91742353416d89030f3e357e4bb89490f6225823cfc9031a9a406c6f7879f12ba24fc4ac938d12bd1e7e80d93771a9a1ec44ab46a18b7a296c4cc92bb0d421e7c48146a18b7a296c58b899925761a844b0479f991627cc4c2895712de2984149879e9a7326144b7902b15b61e42692c9411df6255258bc5bd162e1682681cd3912a9324669289f2987f26bc4dc85ff13652d3e23b927a962f192c2de872b0d72130c4cc4441930a255c48187b112dd04062de8101035637043b686770d72110426184b9148911063b6864b0b7a04048fe830b035637043148a470bee0c8c52d91ed203627cc4e489571356240c9c784fb169d08c64c184f112e508461088230820316f492c810123ce11022f0d2ad162d110677e876c820316f494c9259187e016408085e101663d42080cc3f00b21c4c38f85bd2532496492d8639008a16542208db90b4e075493281010db130fe3b6864d26691b961a886e497f30ddc1a345e181ea17825f8c035019d05b6058816d012a0382080c0b302022a9c03b904f011e112c0224795851e0d2c3ca4b89838e3d720a0c127028206125acc7eb1677) (q (ReplayFast.packedGroup 6 0x16bc0f44e3389820c8c04c80e694f70ca453d433b92421b2c4b789030d920cea63dc05b00ba0f0219dc98504ea05942588551137635342ac87f70ffe1f8c3a484d911020cec3d24ab987a626623a3c4e913750f4e1e989ab247238cc49e83d313563e344ab85db097a1ae4391898505ba1c7c645876f0656240c05386cb15710f4e2ed8e33127a1dbc4e48e69062a0cac19389571206261403f8c8b0e8e029c6f78c7b07a539a636485db0ede35347348f03130938ce1908e330dfe277a719c3211c6626ac91cc88f13bd38ce3908e330642120c391923913bd39a61e289df09061bfc4468721139248e485a84e91cd148e644686cb1c7a176c7da8fb90396053c1e082650b4948c61c7929ea43f171468b521d925a25d44d68ee511e502460488052a4070a3c940519199b63df656d835c830745fc0c1467f89d630ec65846598e6246421e4c4091ef9099e0d083c90cfd086625688fc839f00140e782190cb2099a878d0f1132947b68f690a509423fac4ca4fa79bae3e9a8f6d0a509423fac87851a78b2e16540d9840b0089469604d851f0929462e12081b6a2e716ec7a14fdb9fb62652848d091135d458e2e285ef0b4145460a88f1ca263195c32c800499a7080466950798b4207e42d44e9d87460012312d33d1a590efe0228529050245a202ac319077e0dfc58482b3011601521dfc37f0be20c642fb86eb077e2c24159808f00e218945618fcf0d8a1b2c83c8e9d2262334c1fd5131828a425494e4e9d88060ff40f98e9d0b450efe1bf83bf234a014a1dfc6eb06fe17c404f81250d8e44c454485bb077d44c61bf83190d8e0ad47a1809f077e45fc5445079a0f206c40c885ab0b8e26547ed8b0313a9449e48182ef12ad44864a384e9129144164a882ef11f942462d689b4a11b2c0c4c650798b8a413a2f8c3190832113422791510be20dfc02a82b2a09f1c8c5485047935e26cc7a389b48be31064226844f22a229d418c8053038a068c0c790470be218da823c5c1050e081a820cfc71f71407e15a900f8566024c02ac1a300a7014c02a4419863234f4099841880ab015c02a8004a00b43c46964ffd906a2a543dcc6df13e510fe32380430c361a5c21f87b89ff3128425284ad1356240c6eb90e29f9320d47e1c4f114593dee2e08db88f731b543dc85f49edf13c44d54f5d86de0e8c1ff47b98f723a8a7a8c17f098a339a515d22d145648aa78dc9ab09e226ea788c9a709e226da327c64f0c9a0012762c57b0af211e42684437886e2f0a756c96512f625348d888f89c4b1c5c5324e1b937a16bc4894e19935e16bc4884de793a616bc48f4705936a24dc47e89c313d612ac299816509d61c126e7c99f0b5a26926e2c233051535e62488495080a342604d804491b7236c4ac86d11309341625b8e0491b734144bf88db1af2285455689791a1225ea6bcc9411a430a4c5bb4d059a0a250435189850da221744ac4d0989424dec7f589709a0b236c41a885512e6284455685ab094212b425488ed12e225dc53b89791d4e4874485405f898a008402f4c1b8c523cf253fc18903a9295e04c8a05897607c246dc8db130927f67b5917c91b7250489089fd1f12236c2d5897b25da25e42d68b0712fd236e36889590d8a250489089fd1f120b6c4c182930d9a25f436789750d462dd440087d111b60adc5c6807912e64dec1ae48db832206c479f897891872614367897490db0edc1dc931b0009215e1928aae90a712a42ac48518ba23c8241cc5d315c520c639786c0905f173c442840914ba3ab421585711c9520a62568aac902b228445288d91b9e22e213cc3b9000908ae4bc923912c5038e226849080a30c2c15a404d8616255a008c8fb129e12ac3a5400b8c0e32c2003c98d0bf22642002c00522c64d2413c4005800e001413c804d1f9201ac41c822b001621b453f8e1900a2038c0088b72845708ac7e447bb8b624572036c4b71d8901460288e1b14fe386452b8007009a001417f806d05b60bb446d88568457013498b8a0480a309e41158050879308cc1044015802a3f22115c5c7140907362748a78802b013436788c3002a2144003800504f20734005822b105e214a115ca7f1c32038c2758830839b0a1c578871b0b82192c918405f88f21764214401594fe386435180e3000e001452b804d1f92017c6e28c1b002a38941e482e310da2de200ac007000a002c0268015052a20bc18c88df102a082c13c8a7f1c32038c00380050016073441a8a950d9e230c0ed87bb009a01ac2dd8839106241ec414811b09ea3d1c115819a902b29fc70c80e3000e00140268191036220a47a388149837306c2ec8a0498370a1c7e4804d0e3a001c0028015041a082418c8a0508f2109434e859325212c3614385d9192d29fe5028007000a09e42e1929891b70eac16b4877851e379a20ac4bd108d038e50280e3000e001420a88770d6a4a6413c487781c612846bc8278882b038c20a888f04f120b63d787c1079d105607184a1000e001400a88770946129c428882d082a41045268fc8882b038c502841501c6001c0028877094e20b418b832b002a128450288db1cfa09e240ad00f107111fe2398d0881c7386440a8007000a29fc005886d0942005452b8a051a0a12942568877105a306c712847f14222c340bf88351c3603a40718ac5158e0c3c03c8dc51e36) (ReplayFast.packedGroup 6 0x36762db8d7f1b393cbe1d283fc9b3b297c91485b71be2130473e8d9d0b4d1b0626485c30d8101ee368807a98630d841478c3087ef26944da89eb138613ac516407b87ee1c2c4f5871712fe25a436789b50e2a270c2758f2f05222cf4424884f0f461ebc3a48fa9139e1c3c16d831726522544835807a9f531b3c4da870b13d61c5c4bf8715138613ac4b48f2f167a21243d187d51116246c0e08c7713493cbe9aa893695cb2b941504b45968a2cf20a9c15325391c16382897e9d8f02647744d37897a49f2509c5d714a1048603990488127024c029407380e604843678d9e8f3f193c2d245679a6e2522090c12100e6171435c8b57062a0c9c75b81c10d921b3c2b389f30e6e1934367879f0a62284c67cc985127a32445104a139206255c4e484ab1e5d1e7e367879f09ce1b5c50990f88f3f125471b8cf88acf048403985c51d6e07043cf91cb0a1238dc8378566942737bc374c8490f5e4aaa2b3c4e525624aba0e0c4c106562d5a039d04900e60cac4469066824317142d0409fa542419a039c0732092171436786d70d92285c4d5893d12de240c4f98ec712ad01ce82485c50d9e3bec9bc8121013e01cc2728fa91425027e82485c50382010404f8a1280e704840398a1282430c848248eb70b8a2f5c77d86cf0dae1b2437485670ada1cbc09084e525361992374c009205e41243648efb20ca1b3c36b92530dd201c47da91e2a4a71b2436790491df617145eb87370dae0f647dc906523c7322c4e4896f12ae27cc43c8b84a05f0c848248eb70b8a2f5c77d86cf0d92010c0d6902f026608ec39b820f0986009219dc33b1391216620183fb028a21628e7d1f11cad44be897899c9427014c1908a12811b023402951c398b6266a88cc32b0dfd1eae2ad87ab17d93a1e7438a229fe717447f9501191c63df459e4adb920626149298adb1b69390e72188ed2596239a721ce4305ee0bcc4854e43924e0bf44824d999c8636644724db792e625dc6da88ec8e8f1d1c4d54d5f9b6e478c4934d1d85a60b446af8d1c9c7b02d41318d5f8012075a62bc52115052a7662b84028e3f010c01f852922f506f60de8916839b07342de91c28917357c47a41cd8e3e1ae40e684bd04b1073638f86b9039a132412c41cd839a09663628998839b1b140e686a113bd073638f803d0d760b6c36586c90d8a09642458f67127a27544e480b3120624840e689aa891700f454e8ef1091507360cb81cc97332424148890480ef01dc0294a8b9d722632245cd4d1c790f9e1d783fe816725bc148893c802f02cc00b42598b921c7c35c9011094244642e486290b2e165438f86c90d8a1b2c54586bb03fe0964188832907ce2dc437b84e709162c7420b8d4d191623e4608895d17322512808d1190b9218a42cb82390b2a1c7c25c8c350dee1aec0ff83e7202249ea88cc6290b921c7c34e85950d72473c25c90109c73098c12a869484b3473c12c8596947b16bc2fc8a3c9acb05fc3988402985f01649354a4b8b964982343c1430305158e1d582d10ac64bd43848fbb0ca2233c0eb8177031210048228c2f0d0e146c2bd456387562b7c13f919b1ffe38e41fd856b0ad2049c2b190c1149618e48c58f448c1309fc1d68400815f4e7c48282fb05c60bd435193ab122202bc484802712261a8c2548d65015714cc275860916ce212442187e10f8e33cc05584d8815f353c6a8839f05b6241417d88e5015e245c88c82d0a7574e7c36786a3004e1b5c48453a58d2e0fbc34953a3923217fc48a511983a24462057c0af05a536366c68cf2a73f24146a882db1a9e0bec9cf871d124108ce1fc93a5007e08cc1a386d718e63e440578104a73f23940bf939f274610041fe93a3275308ec9d2cf9305a14e7e472817f1ffe4e7c9d284bb1bae0a14201840100660ea40028471223e15f29d2c8e502fe4e7c60b93a5008600fc29686cf12414e9660b93a307fa04bc1c586d11241305e60b8c34a7470eac490539f82fe3ffc639800508e215ec2a18920982f0e0460b539b8dee0f5488f4fff84fe3ffa9c9c17f0e4e0c6c1bf84031e2a0a145618c35271d4e460bf84c50afd457e28e915e9f630e4c1ca834d1f61395e72b85a08e9714cc3a5415b8ab2056c2ab40fb81f6014a9c7c37f271b1ca437b47cd8f9a118a6b1cd630d9e24f277cc32103621dec107823d1df1380e04a8e029df306c477c5311a62225c2045c08b00a54df63d78eaca6ef00344cc536da51e14cc4da528f8d9e27b27bfc31d1efd39de34189ca959f0dfc561868b251e0ad220bc5c91b824e64567800d082e473c34985a719a608e473b81b484b3096411c82889517306c3148a8b0e3e172435c925b2692473c12c8288a673025499c53498e4a30d493d86f708ee000299cc30905694c5e0459316811f023c02946358c6a4db297ac54325e94cd62e491e6a6371c5435c53178356014a97ec3fd0806095c14552f58a8a001267cc49119f21392973c291235d052e0e585c10296323a7eec3131fb94b7625c8a50a55b3e344cc529993324a0625e8a76a4fb1afc35e85d50e6d47162559390810f021c0674e77801247142cf8596945728ac4e48e77133128ae4cc86c9137614cc25184e909061c8c2e7926915222994515893ca4cf05140a182d8a4cb130c39b52639092496655b8a109e9f0d847a75239812e04bc24a4e6984ea)))) (q (q (ReplayFast.packedGroup 6 0x1c5452f43f192ca4f5c1f8938783823c9695d80ba87e34ebc1f88321270e259458b896d1e4a12e4417895a9e4b24244b4896321d23c929c3c3f1063a25649eb893f11d625848748ecf8e964e1a1f8d3cb12c90616185888f038213046c78099205e3b3c68980e7047e36b461680b1008a0fc40c2872120d94f5e4b2830b2795294e18581d105a2294c9eac14f01694ebe362896ea1d343a49d7871512dd4ebe4b293af21d14f4e25e895aa1d325bc4b090e912ba2594367895f09d625b438593cea7a31c8c9e7cd8512b54f3619393cb911e256a9e1c189036943a624193c30aa213a487493c98d92257a9e3c95b0b86130c9e2d31b12dd00d6244803501954f0e4b2933312c2256c26192bd12da13c49c353c18d9e25ba9dfc5cf15c529462e48a50a77b46cc8fe8092a7771c4c77853b988ba480a05fc53309e202fc0054b01894213244758165160129ee2648a7aa76f130435f53b582fe0c3c20053b38bb231829d7c00d12b52e4e5c98834a70f4e1c4b74faf850e1c6c1d58adf0c322bcc0a18fae8c330eac18683fa802b0a1c23c85d9161a1a7430c86290c622b0c58f865902fa116c6e383ff04ca00529d0c50318054d5e17a8a15152e288a8ccc00b12d13ca603f87d2980b12bc6024e93814633ca66ccb73106a2b142d88588970b252c2d68950842718848d3419d93b627a44f886c513de1b344f185fb19b21b3c2d59357170a27a44f886c513de1b344f185fb19b21b3c78886df10861f1c4d389b726ae24744ca9199127247dc47f819d09ae1b3c4db85310a66271438e84c502fe15e42be847308da14b474991b9007e1c2479483fe833b0d5c8fb85fb0dbe213c3a488430f8e23644c08e2304ea084c1e8819d09ae14cc086519993d224744f886c513de1b344f18cd90d9e3c444d39199214a2ce28ccd3a113e21b1436685ab13d227bc4f185fb19b21b3c78886df109e1d2442487d5134e26dc9ab8337276626045d68953061247f476b93af229e06cc15a919900ed4ece9d089f10d8a1b342d5899519b227a418d91fd1dae06cc89e840727324a0c18d89950d8a27bc36689e30bf61b3c78886df10921f544d389b7275e0ad4099844927622714299867ea7631c749c853af80f2022c852835c99b34e844f886c50d9a16ac9ab833719b23f944ca840915c64a342cd928303564eb60498498a75717c47614cd993b633644a993a113e21b3c4db85ab275627147fa8994a75721243f08be5132a23fc25f8a7699b34e844f886c50d9a16ac9d5899514ee102457184bf251a18f40118cd8a7573d2c9d0c9e913e21b144f786cd13c617ec36785ab26ae4cf44fc8d15170a4e8436789e90d8a27bc36689e30bf64d5c19b82930d4e2d2c3b184e71a92212425b8ba31fca12444c0840508312e167888a1712a6404c5c253a1942e254a9cfc1b3080e44f29c5c1f1012e2a847d392f101194e1600b805300ed4de60d58092a6af25ac36889f0a6ab12ec9a0c08d09292fc65f88486947f17a451f5031890640c2962c28f25893c3e36d8f0e8f5712ac3d55305a6824c12312c6a90c494d4e178938a8f2b0b743ca5275a2ee49d27a7c2f31e9d2e463678b90a60f12ac98345378d4e14da082d35713e903d628e938480a703d402940ff81fe014a044c08900a500260048104816b002405a4ef585fa3bd2907c911040f13c44874205834a081410385d300492bfe274920e89df13bc5a1451f812e147c57f4a19804228625a2c9bb12ae26ac4c284f1051e0b745a25339937214cc4e3532980f61c12965c5d125014afe03d88fca53301e41ae522f8da626ec30f85f70b9e4a644f989ab09e201a4917922c9cf305f473c4887929a245c4bd888712c94abe4e3898302ca240294dc71714c54a3e5f38970a4fb173c25e84090046109a3a5c4ab0e95063e0d5818ea4d723ac47e8fb711c9472e20191cb07f9498643c89c8a4a71b3c9298dd325421cda929c6cf13e148a695f807081fb03f402951e3a3fa023c15a506f8b662482655c4e718071294601478182fe13142bb40719956001202bc78106f60b4456f82551f264bd47dc8c4703e61c2436690af119e015c03882b68f030b441fd8255056607cc7d24465889e0ff41fd8129047a01120b3c6a30b622de2055c993097e269403d89e909520f1435180bd015620d4419883d14e62bd43fd906f12a214dc4f686cf136a14cc2748b5d1e46214c78f84650222059c3c087cea0df0c3c03d89e90d4612a4055883315ea478c051906ea3c7154494793a0a0df0b4c1d589ec815702ac4c984bf134a01ec4f484a918322ab42d582db20de25448f1807506fe246c99c82b30b62273c0d980aca3c724dc4c9807b13d212a4597891b097e2ab48378951134a30642d58a1713b102ae4c984bf00f627a42548551078a1a8c05e89eb13da1b3c4da83f70a661f7c41a849f155a028c16d906f12a22b7c56c80ab126d472e12b8fa4a0df01ec4f482ed05c6246c03a8936a0d716ec02a8ec29c67044c08d885297bf17c43bd411f823e27b2507c5790afe150c23e411f8d9e26d205dc0990646344c6d680bb17be102c766811f056d02ee7198323098230b40a18a0f017540be04c90a2815702ac4b4407b80f627627d4c6cf0e2a26d427589c298630b9461846f188c210243788aa1012e126a03dc9ed00f64d4a6f4c28f1bd1) (q (ReplayFast.packedGroup 6 0x7740a780050c9e377234ac69519ba199a681c30b0d0534062d591e697e301fc5f84c31996a263a3f6c7310c9e1fb46184ced875e3eea618c64f000a09fc34a447b888e11ea2ffc64f0d2d151e30285ff2509115616d8547186211549d18d011b1a4b841768d031cee3a7c6768a8c9d3f419473b854708aa4e8c6c692e105da340c6188d0118e6193c2fb8fc71d3e2f846744e9f986211549d18d8d25c20bb46818d011cee3f1c832854718e6193c2fb83e319d216fc98e4e77a23a1152734c4c51b21363622a8c310a8e36348324e3998e6105a680c4550a8e30c483293a31a020be49708d8d9da233a688b8990954b1cb455244559862151c832891f08aa24ec17c8ce888ab247c618854720ca115468182ed19d333a497044559862419422a871b192133b616888df83a2453a22ac45519210e9e1d383a90009115683282db0a8e30c467492e10d4617dc36783ab15be30fc63982d10146115446f805d0ca2075c2a18b2b138e424c03c809919e626a43ef8a732061237e46788df0e121824860856b037111567cf8455000933a6768899698630b6c8328c31123e260c17f82f125c224ec34189dc98630b6c83293a3186225e417f82f125c239dc6804c31a7460b6c83285ff12fa0bfc17892e11a021a0c4eb454799da4e8c61882fd221633b461893a306064b8416d90650e5a2a9488d8ced274630c418192e120ca33a4681872d0a8e2992680d279126133b66748d03123e240418192e105ee24ec83282fd13061cb474f91e699d333a448f82eb120133a69d182eb186323ec2ff88f6960f1cc409983fd07f605f414280448a874bd43844455a0ca192c38d8c311f76274c368896d0d9e30fc2fb8be1160e150c22a911f222a17042de89c720a63a5c628891f25c232246818f5919d20a4449d90ed219a2b7a674c6a302ce1e5c16d87991b19322614982ed02cd30c6832871b0c9617dc8d0899717c316fc2378692978f357471c8a7e967f129467d4b018e3a2cfa1f3c17707cd2b463168df8911316ec82447f3851e0b8c1b487f31531215e0bf873110ad201e1b08da68d570a149b7869c88bb12b466b44178c9e1682153c83514e6399a052c96512b6170c052893f07e243a420b86ab12da2b4436f884d0ff64f044af82a712c225bc4038e250d7e2c044ac42a7854e1aac4b690e9082e0fc456886df10921e8c4b280a5127e256c3c588eb0b862574261800d0e5e49cc5748959124a11747a746ab92ca256c41886ab279120c6390800c8d5725843558807854e25744b280a5127e256c3c588eb0962105c4b183f112d243a4185831508ba24242d788068d57258426a8965014a24fc4ad878b11d6170c35d8f030e1625646a686aa8f170c5c44646ab882e25944ad85c3014a24fc153895d21d202f425881651dca156449287f90616294c3ea8a170d55105e3c593d70f16256c052893f00d223ac4b285c314ca2564364841712bd1e2e4ad896512de1e2c38a800c8f1725944ad85c3014a24fc4b78e2512b21b3c4af896d00d223ac153895d12c212c43c58ae9124a01fc808478b92ca256c2e180a5127e25bc71289590d9e257c4b682a712ba43a458092410fed105e052893f054e2574874896523ce003449289610a663b920efc19115c903261888830814b25949998417014a222454840a5854e257406488eb094e429c15e8c8921d222c44928b7100fe0b8475287d10fb6289c57a8777150a3d8c75780cb014a480c3b081df0f15222620b871712dd105e4ac80c911d643a44b28ecf278e2582064c9650192249495d895a819333b4064896d27ae1ae2064c2bd07e225a4874841712c62b444448959144603244248c89254d22261f8841715a21b0c1538961051e46dc4ae441792ca105c950895a882f0a54153895d21d23efc37188490faa2f8415390e9052a3efc37188490faa25744ac8d0112124ebc63b896087e325942de83f118f225ba1f8c417054e256c87484c911d6130c4b0895d12ca16f41f8895914b624946da87db150a4ae493f93b9127d105e153895b21d2132447584c312c225744b285bd07e2256452d89251b6a1f54424872d039a25b420b85f722e10fc64b081cd12da0a9c4ae90e912ca0f1400c91cd12490b7e9858dd6854f259415385b727a629dc4ad42a792ca0a9c2e282df09724f1216fd3cb07e222244b68fbf054e249416f88eb12b243a44b09389109e1d24674895b1f1a24fc6f786cf0e96257a444c965054e17149e5895905be23ac8748bc712c23b3c49f8315054e25949e98b56854f0fc422e82df121224944b188eb279625641798965054e06ec44487931cd24f3c4b4871312dd22261f88909124a258c405884f111207344b48e7b0d8e259a153c2a7109e4f64444d3cb12b20fc449290e9271225b2153c3f1124a0b7c47593cb12b20bcc8748965150a4f644b68c311f7e25a415388890b7a3a8c4b385ff0dce4a9c42453cb92ca4f444b293cd12ca4f2c16f802312b64f7e2db93dd897a3932549c4b915254f2e9e58969082a256a9e5c965279a258c1f8890908ba16bc4b6860721d2286a16fc96505be0c5c9e54c319d0e25b216fc965038224241f8892521d224fc5b882df12b64a844ac93d912da30c47df896327b72b940c88552a7b325944ad8d8527af1c2c4b746f19b0a130437853afa1d22594618896312de) (ReplayFast.packedGroup 6 0x221c47c8165095614cc2ac87f7152a1b948d0c6d112c9221e8d08887248e263a8d0cde912660c8c9054887922e1c144bd89df043e1b3c89d8361167a3a1c42789cb0e9247e43688886a2e314c426b513b937e13ac4d8511d967a444469447059bd227b488e86c50d9e26d410f89c3257e01ec38284ab0a661b440528e25180e254288ec9ed0d9e26d410f89c31bd21b144f584eb257e446c4bf8165223a2ba425085330ab22f8e5f187f6a23b37a44f6911b12fe1b144f586cf136a087c4e184eb257e1d2c4a8511b863a3c82885c9a509d246aa798c09320a13b1e04988909bd337a436290e89bd3442c88d89971bd2087c88e85b7223616ac4c9898913163cc44c64de9a2362662564c72f12ae12e45648c8b1bd224f26d6c323098236b4763511d931e446e2e1911b13b1347610f831107561c5c3848d1d05a601740dc511b8b9e170c4ee85ab13be272c367821f136226fc798c4eb1e61442e36790e98c16277a860c5b70b2942ee03c834900a1429e2c08d351ef6277a67dc3c51a5a33ec62485ad13be255c7e689ec9e6f171c5934e1d87560c3c0bf93b527520ff26bbc37f23960aca683c31b1a0d357e4f686cf13da087c14a86db26512aa615b81b315520ad25f4c53311852e9620485cf259d2c5e6208385188206cc15c8c41091e46d40494acd89d644ea01bc0430c6600da531c8e71246249c53191b1124a1b4449e4a6394c624e447389230f6620fc49384ad19f5298e19689331246249c47389290b86223c35f86bb12561284261892f1ac624f492e870b127529360d782088e2b27cc4c289d513da3a1c49044e393e627544ab893d1c3a27b2135c9f3130a27544ab8f371241087e38a821f04d64c6c2e78a5f131d0cbe13290ba84d709ac1978715043e2b344a1826b065e087c77f8971065e293438a86d1014a087c13586bd05b623bc1c8937484d71c54368821f065e3bfc566931b0d7a0c8401e85c3149a09ac16d84e30dff1b144ee44e3814a44044bd84e313b215963038ba289c70d44424884f0f5e1d244ec83cb04ea241c27188e4865f0cbc4c786c50d9a0cbc3688d77043e4c6c2ea87150d7a0b6c052826b126627644eb89dd1f02245a197c6cd04d6087c38a8b17065e159453186c5174a24d44f286ff13c12e9638a821f0aca298c35e82db001a0cbc1358b170da202945d2892712fe3e044c14ba58da2029486092d71325159638a8565001a250a2b2c565162f087c98d85c50e2a003448647d785b61af22b2c715214e1b1435386cd04d6087c98d832f0b56159237fce8712f915968328de884d71c544e5800d131908860bb8004843f1b148f287150aca47a436880a504d60e3c25c84c7043e0eac37f88f1128a243c14982eb04411bfe38a91e504d6087c1d683af000a196c2b2831d075647a437f8079174a0ada37fd1e50aca2c5c261871523d21bfc58c86cd094212243eb8a3520fa1bfc25091e50d9a130c38a856523d21b3c4c484890faa2124135821f075a0ebc002865b063a0eac58b906509e21b9c1a482b3174b29fc2d4421fa3ca159458b84c30e2a47a437f86cd0da212e426384a10d9e087c1858a53112201e44b889891632261c24487d70faa28d4424907d0f120292271c2931dd9087e13586d123ca2e94271821f0776013c35bc65d0b51138e13580590d6e479438a856523d2131c25c84e30e0616a453f82b3056e04ac8bc44e38e06138a5d2c7030b411bfe8f28565098612e438a8ba90b6e0c2c8744565a3ca1b44052826b0986131c25c84a10aca0eac1db83b9000a196c3628ad71c861b3c5d289968acb1b448f2826b071e130c26387150aca250c5b886ff153e357c11046ff84420bac17089048acb130c26388ee84d71b44261898f04d6442c05284b90986131c25087150d9e15945f486ff174a243488bd1d311ce0bac4914be9814a12843678be8a22b017402c929c8acb09ac88580a50972130c26384a10d9e15945f4c2db174b2624494898707d223ba545cba50a85159638a86bb05a23e7c88a426b84d61a9c25c84c3098e1c548f291e91286479c1858aa714a616dc430426b897202942b2910b04d61f7c54a86cf0942130c36689910bf62e8c5398987131225c4278835d063a2fa4373426b8e2a128425c84c704d6130c4a18a8b10ba0292545c7ad15150a2e0bb83fd08020dec145426b9d6a479c1858aa701463d1424f81f9031214c44308709175209aa545d10b0aca029436684c3098e1c544c8898f11de17ec5458943264a3ad48f391158b3e150a545c98f052646c44b8831d15222ea42d58a8aa217130c876c6c5132d43a68f491ce8acb130c4c991e50e2a192c2a187090b7a15942f050c18e2a429e00689289aef130c2ed931a95af171456b46818b7a1cb41888c2f075635dc1688d1d03ae1c2405a86810075414e4a18f8512ad40c618f8ec6a023022c7e3d14f01cd38ce1848ecc867b023407340f18a6613ac41a8833107a2a5457a87fb0dc608bc3f186a30952127c719885322ea1f9c26c81370ea20cf40784bf38e620a1c5f94fb39bae389a5f9c47917e5330e27b8cc29ec7375c73f4f5986320a1c1d58b211602150c16881771f653b3e76789cd13953b3e4e6911a9d3f1b5c0524ced8a8a33b273bc4f1168533a63268d2e939b33a436d89cd243232426eec64f25b136360e58f6d191e))) (q (q (ReplayFast.packedGroup 6 0x266406483610d3e498459e88491636240c926828f0fc91a7e0e689f30d3e255c147876e8d3f221420484bd0b9e4b3206ac9df01aa24f434f86af039a27cc49089d5032e1c546488bd519f11c564cc85c31b721abe02686c70d3e035438a893c8d3f26642e1892113aa035449e819701921a7c7688a7b186227b44f992610b5e181c50d469f9242275406a893d032e266406489c912060bdc2558831039a10544f989ab0d5e28cc34f80b3051e1f4436b895715ea26ec1888e9315b120c6481804d0d8e01344f6892101aa24f417b89d513e6227444140d593aa266406489df0b8603547bf831d14b627cc44789ed0c0e49846e486de81ab26644ef85c30192035468191e7009a1b1c39b40d593be03244cc92bb08821b5c36480d48883240c4ab8985139235348e284410d9627ca0d4c1a9008920be04c8aa88e5f0294395c35721f90fc60e689f3135629cc54a8a330f2224f41f886d71376369c85d835c89c72d9c49e40c981922662135c47704d5032606489de84d7146c0a340c9898603243978a5e819300f426185c3257a09ac27180c90e29138e49089d504d60a5401e89ed0b5e130c2e192bd0e56138c052426b807a27b426185c3257a013449e920115d209ac441472f924200f44f6872f130a09d402684c30b864af44f9870f05b620bc49e8ae912ae20c42fb8d4711071b5405248318b86165c0d58e7c905f1cbc4c2803d009a130c2e192bd13e620bc034922f12064efc2cb89ab03223d3c3d38a7d1ccd20be26185c3257a27cc397898506c21c3c16d8921007a27b413a89570e560a3c0528def1a8e1d04565472b807a1b54026403d8e5600f2404c05d00b2153a3f2c4c914a23b4426485cf18f2261403487e5100324f408089de8fcb173c63c8361139207343b788790dc61f94424476f8ede139c725476f86c20b749ed42df8b9e29da0acc6a924a64122090c98b1ba626fa026c9ed13ce04844248805009a24f416f86c913320f4c4908e7b13aa173c3b781588c171cbc67e42df8c16013449e8121109220144f389ed13320b7c64c872f1242375473d89d485bf266416f804d127a27cc0908849130a0d8458d890310021c54993924c9003182c261804d127a0484400884885bf182c026893d0242212425c899905be200693987e485bf12e440087150812392c16f89de90031cbc6f9460b8c1626623f2c9571916492a305c04d127a0484421860b12421f947c68c8b2226255a3f2c9f31b920482305c04d127a279c4f6812110921f544028e7b13aa0cec93089ab139227cc3058737146637c4481460ba4d248b219dca5d0f6649a439b404d8242212c40889e713da1b940268ee713a901364cc91ef009a120c25e882f0c161eca026c9df135647bc48185cf024221243ea804d06763dfc9008d8a8677048442487e113ce0cec57491e70986056439b433b92ae26ec4f684a71bc6353426192bd13e613c459c404da3de240c09088490f5e1b5c19d82db063a0c2c0268def1dda255a19dcdbb024221243ea88832055056619d860a8243056440489ab024212e477f87e5259226623f2c80113e626144f687e513ce27542fc86e52552456c40d41598fca20044f989e713aa27b42fc88091356048425c893d222226140ac872f0d7216ac35e832715922482400c9e713da1f944ea85f9101226ac0908801127a12e439086b90b561af436582db009a02940f880790b06202c54282a3054a0d2c0cb8985064e2482400c1210e4220244d584b915f220244d5812109721c843f28eff0a3a277c8d28491106241640a347e5901226ac09084b90fca1c8440047e5901226ac09084b913ce27b44f987e5127a44444c2872f1003297c4ef47e5901226ac09084b9105e2662391c32119e9048640489ab0c161c8c09089990f6729744428737064e49f2090c9e713da202430589f30bf6272437289d5001626ec09089210b5e160c40688008e472664404860b13561c8c52e85cf18621cda391c8091356279c30589f313aa2d1c273912b19f24a844ef46f18382277a305c9df1356182c36489e70dca1c8c55c89ed12421bc44c28999097a3fac57489d51d7e24f2378c9ed124226144e48d4d0f6624f475f89d51332223c378832c8f671b2c79284408e471b243918a6518622a7c54886b912ae240c490893d1a9a1284147922b0fca1ecc2d381bb110d20264f391b721d246ec8e6833b93be266437289ed13ce120c4e48747101227541e9833b145636d40348c8b0d9641326dac9c90e8e353485a4809939226641e98921067624f473d8ebf1012261453e8a7b1b6a240a19dc3d3209e4aec19d51cd939227b479a89f2a37746dc4e489e713da3cd46dd51b7a36e27cc8dd8998809b0294149804d016546ee41889dea36f279c4f685fb0db61b7c27889bb20921b5c8738de98e5e4dda436c86d253d1b9637286411bd216828dac6d1014920ae4e3878b120212ac99c89a9104e20ac77287f90ffe24ec3ea8749090e01e402883491afa247c8d5c86d1f7136ee3678dba8883240c2558440a2db12f47f5513b862e4eda618c329276d221e4ab8c8b23751c1638586b88dcb277c37f89df043e26fc3678de90db644ec4d886e50da2446c71280a5129a45b442487e10e0a2f9447c470593be37a43728717065230c2372c97b0e0a277c10f89bf0d9e44ec4eb89b10bf6) (ReplayFast.packedGroup 6 0x1b5c4b7850d127a0d5c27181df0d9e1b244f9851709ce294454c85b313d9138e367893d1356138c4f8451186a22a62271ca331309077e36786c913e6145c27390490b6e16d42dd89f113da14a449088970a1a20d454a86d709c5027e36789df0d9e255c28b84e7013e261439789f1152227240f485b513fe27cc288893d153e0a3c1b089ab0a2a077c5234a9f980a27ca548c6cf0a1226ac04f872f14cb27c428b8caa946712945b2472f8d9e00e42e8872f26ce0132397c6cf0072174493689f30e5e139c5198a6514f73dac28a936494671b3c026c6d300991cbe36780390ba249b428691e902021cda04fc6cf013e1b24288803923ea2662288c6cf13e214344e4851713e614a42da925b1ed626ac816839c8a1b145c27386cf21661434284850f036627cc4d592550bee1b4c31c804d178a27c204fc72f0b6a2944367872f145627c449e809f1206145c2738511230a26ac03f87b2945749fc01c47b38fa627c2288c72f0b6a1b3c7b585110a2a2b44142862d148e48140d7872d210628ca397c6cf013e240c49e8a2b0e5e144c7b585290f6600e42e88327004a3332397c6cf127a255c147809f120628ac28b84e7135601fc36486cf13e614a436b872e9457145c27386cf0a1228ac6f489f094571b3c4d5851989663ca204fc6cf013e00e44f89083124229ec4f685b320c220d454a8a910a5214645158aa127322662548c6cf127a139c26a850d13e62d9c67b4a7b813e40fc5198a51a1661424398928d050a18b434e8479163928ce367903c813f1b3c2dd809f0a263dac28a8509038228ca04fc6cf013e27c44d585bb0a2e49b44f99067244642cc60289c88a2f1b3c528893d14b60b6c28b86d314f627c40269049175249fc33b898515ae0b744ab4a7b8d9e294449e8a5b20ba29b67a589de8a2f1b3c528893d14b6139c92a81af0a2e42cc7b589f314cb1b3c36b8dc909c5296e01c892105f227c2528c2db0d9e29b453281b30362145c85980390a5240fc5288a5b006647ea532ca65057529b616d86cf14da27c401c90490d061dec8b1804c94db1b3c53681ab03622484181808b120529b616d82b314cb00cc92a4a5b94a23b6c01981331e824952528c2db056928ce0d78a470a5128ae8a289ff8a2e1b3c28989ab09ce49b431a8039124224f44f882f91805218e14d8862906301e475447c998ee26aa3b7c4bf1a0d14a64f680c30a5220d44f989ed158a3ce44f8452993e216b441840c393aa030c2fb89990a5227544f989ed03d227c44e489ab24c21dbc42490d918320e742d585b305b6277c4908f4309c6152c82e476f93922adc3b789fe8ddf29cc72340c393aa27b44e487c90dde030c4d589f313e228744ffcc19073a16cc4ef892114ea3d2c82e40c393e2272425489c913da27c44f989ff137632c44248ab7133221343fd87e113aa1bbc3e48aad1a5a277c2d9846126163e5c061804505f628ac68540c3937627c435189c9089226646a6902519e615645568d2d018616ac2108a2b897e240a4ffc9d50dde1f244f989f11392286c4ff89990a221b7c2488849097e2adc48186231c2e3e5a50dc529133127fe3e486d3133218f498589de8ddf27543e4926109ce266437789f313aa412c2cd86d7092212fc24c89f113fe076c9bc8b9e93ff240c24884a11f2e0bec78b8c70910f34b4423ca6d0ce91f2642387c924c1211e4f98ab10edf1f2492241e9930a07a44cc876f204a211c4ea8887081226ac9308b350f71221e4f989f11392221c41a8a95174632c467b4887955a0bd417f8f96908f27b43b79025130a27c45c98cfa8edf07a44f6902513e6181c4ea85f7133227c44e4876f135649845a185ab0b66248476190df18111dbe4f9860713aa17dc294c46113bd0d368fe808a83d307a44cc42118dee39b404d8aa083d31dbc14a86cb12de261439c89f113da272436489bb108e275436389e7110e26ac3a384af143600040f48529021604b44ef82111c562d0c3bd906e8423277c4ea82110bee4e62108c4af13aa277c7cb85b90b660bfc13a88970b3620ec41e883f0322207c3fd8be717861f943218d43069a08420f4c00113aa221c4d58295130a1bdc2fb81e90b663e5c49085931f160ae44ff80790fa507a66968835107629cc40f8745090e01e415a82b905b606440d8892104ea2f9c0f489df0c8206ec6404a1b93aa18cc203939913bd221e2048b170932026c5508aab0ded211e4f889ed0b5a1b1c8428a35107620c68128d2c900312bc6ad47e58a6a2bfa3b7c6cb127a02cc4f8898513922ddc5824715881e125a357c6ef0dc627ca34fd10721ee0b4a271c4e312dd0cee11f812b008905663038c4c81ab101c21540c9a3ce499457440398d3e013436380d51332173c34f804d0d5e165c0c880c9067624844f992610e2a24f40ac890305ee00e44414159809a0cec4f985cf0b2e0644034815924d22d1238ac9990d3e013436993970192266406a869f009a0cec4d589c9120612c42e786af0b2a101c2cb81b3008a06ac04789f324c212143ea88490dc60d245be805108811abe064899901aa1a7c026833b139217dc30f86d313e6372445f433b8b9e0cec30f8ae28d3f035440081cd13e603544cc80c91392248434f8985108e384c76884a1097a255c8e9890313564984147807f1daa37ac6a683571d3d1a7e0e689f301aa)) (q (ReplayFast.packedGroup 6 0xe141c392130f822adc75386b3119216ac05688b895cf2bfc450830315de2aec5568835152a00ac01680490052011c94382b90692335c66085f715ce3b3a57fcaef15fe22d417f8aad107e1d2458a921295ff0c6c15b4af99a7e34b2577caef05b61e5415b4aef8f2a1aa40328aef0b5616cc2d888d5119222e48f68ed70b2e292c18d83090bee18a484088b5115a23746a388b095df2aec57788dd05720d241bf88b5242649643e04aef805600b40248029008e4a1c5088835152a0ae41a48b9b0dc2330446485f715cf370446a4adb9d9e160a3d9c06500ce1eca568c0a7019929a65348a109563019403385b31562225c0c8883b0b2e207c5734acb8dae2302564cccf03d5211e4238896957f0be42d98897157e20ec0dd881f0b4619047394abf80ca018417c85b31d06225a55dc6cd11c12ae617c8ea68adb065c032806103ce0bc417c82f7116a23642b688a0956316cc44b8a6994d23792515c1bb1d45284e41d8ea68f73170c45c4795895a129445e809911411bc62dc88b88baf16a47e282d48a57429c261c5ad13d912e69b0866c88831abc17c883514210fc618d8d6487a7272425789aa81930c64577404d808a375c55d40038006266426180c9007232644c283d313e601341b089ab07e226ec6d388491636477448140c98072000c4cc8c99130a0f4c4f9804d01923e344f6895725960a3c4ea8607144221246458762809b00e44cc800309860132064c0030972284c01c40038072032400189df0b8a2d5c35c832715721cda1f8d0490b8a2e42026c93d1d6e277a001c0c9139200e40e680030bae01344d58b9124c21ee456d84411279013601c86f10099027619580991d9a3c3404e8497247214aa026c0390192013475b90490f2901364e480390192000c4c2890302ca24f4515804d092a01e41f88c70945700e448192ad12ae07344f980c9000626148e289c88f73073401c80c900060cac77147958072175c064800308832ba422043f180724ab43ca89568193367c25089c9007226ac4cc85db09920f4c48192610f72261456d893d0d4241242208d4d01922fdc1f887f68d431a8439b91e88f73266425087b913aa28ac01c83d324c227cc4d589ed0c0e2cda3dcc03913320f4c4f987b923ea24f23dcc9990942272436d84bd099226ac930890323ee2b6c916896f0fa21f5436b8af5109235343dc922b1c260f9636a83e4955718e431690e0955312dc6c84a9f81c203942628d1290eb05fc6b2847119ba1a6c66f803310e92a4614387312769005e00b80048d5f01cc35790831aa51abe9738a950d5e1b6c0398295066e1b347f24a7b8e3a1974380865b000a05dc2bd844508f92996303899e94a304bc22b857a8d5f4b9c54a8a550bee299452885e91d9e0d5c37184e7013e1b3c0398ac71e221abc38c82db14f6254c17088ff02fe39fc545c60925e929ee38c83ab14f6276a532ca9514aa17dc0398a6525ce1b347678a8b153e2a4432589da953f2a5403992e714aa1b3476785f7158e1abe3578a4e9523388c48e886513b52a2e0398ac706ae254c61186af83221aba53dc64b0b6a2a2a532c073052246bc4c04a5f88e24a72528c07305221b348d789e2913717347794741861e0eac8cd87090ca2432a357cdc113b5182e7a589b0813f1b3c0398a9506ae0a4437191af1a9101ce039809f152a2954263c6cd1d9d01ce2638073013e2a541ab86db13aa00e452a86af0c0e27b42eb92dc898f01cc54a8357098e26ec6d389aa898f01cc54a86db043e209c5b343559e9a26aa039c09f152a1b3c824807306aa2752039c6cf007201cc2e28db886ab177c4f6409f8e821b3c1aa8a5100722b1c54a83570db60a4414a8337098e12e426089c91206027c4ab92c7130a49fc369889a898f00e44d59261098e182c9194741952a2d9c52f835706aa1d0410f86a90db6316c4134153a562054a52fc35706aa1d0410f86db14a2209c2758d6694a32a545b34741952a29cc36d89bb0d5e12e42638abf13550d5654a83551c5200e4367821f0e82172452889c31cb226d2528c355152a0d5c71480390dc6087c3678a508e832b1c54a874086ab2b1c54a83550e831afc16d8a550e82293a1aaca9506ae17242e885b700724124371821f06aa3ea4528ccc10d9a34a21aac5b720921b6c2e88039043e2a541ab8a510b921b8c413848314aa10ec4ff8ac705220a5435e8f2b05b6357c05e82a306aa2af47054a518522294401c871714be405c3f34a51864e33d250dc295222e241c17088e493ff2a5497388d911c234e410f8e5911891ece30388868e5f1704779456d9da222e228bc9ab1f8627ca271c043007e14b20efd2630dbd01363678039009a41243698072813f1b3c9568038809b1b3c04f86c903be00e464d8e290ada013436786d7057a384c28b893d249a138a28bc1012091138e01c8295255a476a0efc1df0d9e142453289aa83bf138c36486cf13e2077c28b84e7139214a453d86cf135612bc1ce883514e61b3c286c4851355138e36785170d9227cc4f884e3139214343978835152a027c27386e3069227fc4d586d7139227c425786a313e625bc8268791130a0c1415a80790f6527fe36784e30a1a286a397c39d143626aa286c6c90d9e14a44e489f113e6145c2738639201a14544248b691355138e3678509124227c436489f309ce) (ReplayFast.packedGroup 6 0x2c9c7b6802489bf137c45682e305de0ba445488a1116a16be00688a50ac701d445c44df89be0194033856311420bec18088a9116a16bc36188d50ada19cc995881c8de318cc9c746c3801a22940248047005a00a401586c31b66193482046c3801a229458688b88d071c741d58b890a85158e26f856311aa15b4337cd2d1076207c73985af8c82003445288cd039616a22b6c00d114a16b44648f4b1199158e16d856311520bd445a800d114a0124023802d005200ac143873110ae0e9c43a85c11b65158e00688a50092011c01680290056158c45c856d0b8e36ca2b6c021150e022a2b1c00d114a22e485181a3098a00847e345478132151a26fc00d114a137c45a830105ea228445484a50f2a22f42a3cb8d035a3e8a26fc4a105b6003445284ad094a228445e88b900ea00840bf8f51115203ac1718097115a43340e184df08fe011226fc28120390bae60b8d9083df0dfc82141eb907a1fec8ba41e7860a158c3a092f502fe3ffa006c047009200ac014802d001a36ca0dac06100c622f427484b117e101a61b09212807b2eec0288eb5154e0624866400d805600b40248029008e2aec943806500ce00340c88069250a00f446c85b1036a23542fc8a25158a4da20dac02b005a011c024802900d24a1401e88d90b6200340c881b511520be417584de836b06d446e8069007a23640068191005600b4023804900524a142d88a6905da0bfc18188ad116a228490b86c9272601e404c87951182231445e8d2d03c713a45a041b5805600b40238049005201a4942803d11b216c4006819115764a1c03280611e7e202c3c98de503d60b6c17682ff037622b445a82d10756238201ecabb005600b40238049005201a4942800d03224a1c0da81e30b5e235445c803d039a231446e854703ce073446e872d003222d40f788a883cf361418e88bc83c700ac01680490052011c943806500ce37943c6878f158a207479f88dd039a235437285f90cdd06d63dc82db005600b40238049005201a4942800d03222aec94386bb036a1e3456281e31e7e237438588e083c70b6c0ed85af11aa22e4341872d194e390a0dac2db005600b40238049005201a494281b50b5e078c46a856d0d0622a20dac00d032201940308ac880d322e40068069018a34ba063d1c1036901a62dc819103b601940308067018e23646ca85a704c606ec8b68a7f117a00e47128069043e22d44508d39118a0bf45ae8c2103cd031e46a85b90b66019403085a70b4206ec32081eb23e639ca062c64b11c10036015802d009200a40238abb250e0314454800d11b2031c46e86f10d862322378c2f9032e16c43dd8ad51bc91b0e015802d009200a40238abb250e003446c80c511520be406388dd0d8623542da8dc10b3617dc45c8409117a215441a8a9513fe22c436f84f115951b0e03280670b6617ec42340c7818a22a400688d905f200ac01680490052011c55d92870f7a16ac36188d50de2031a3decabf11aa1b0e17c802b005a012401480471c8a4a140cb85b11bca0bae401878c818f0124023802d005200ac94284df15aa39ea006c0c711ba0bac4628721001a22e2175c0c711ba073446a8abb0d92230406288a9005600b40248029008e4a1c175881d104620143fd8e7b119216dc29988e11ada1284382424d8e1600e2063c0c50f722aec454802b005a01240148047250e031c0f788b5049a231418e88bd00ca019c36192850f7a235437286711d7a39ea3dec41511711b0e454824d118a2aec015802d009200a40239287018e0c7445e83d99c12166a126c02b005a0124014804715764a1c06381ef116a0194033824d11aa1b94338881d100a1f5473d88c90b6e1b0c54988a11cce22f218ec4a309f61ef48ba424d807a22e20f7c36105e2093490940c78092011c01680290bee151c2db8596818b2aec0f788d9018a0adc15c82db063a0c8c1a488b51142484c1ec87c311ba207c00c82eb11a903160f788d900f22ac445080c709420f64062831d0f721afa062cabb11ba006446a82eb104a1d2440e877300c2018c45a82fd018a484c1a48bbb014e22b21ecc1ef11b22aec0e686cb07b2235445888b505d60bf4412874922ca2c741c88bbb11590f661bf9128818f07bc46c8abb018e0bac46a81cd00322372175c02b005a01240148047250e19a43728ae6818f2ac4450807903de2364015802d009200a40238abb250e0184031881d10361dcc54a80cf018e0b6c17582fd01460acc45688b5151a0d241bf83d911ba2ea45cd928495cf019403386711ce617dc2fc85ab0b2e2322558c1ef11b20c8c44688b883df00ac0168047009200a455892850b622aec0f788dd15ce2bbc9438ed315f220d441e834914e61dd4159807900c2018c16d80cf1142026445e835d1a712ac60f788dd15ce01e4577802b005a0124014804715764a1c030806315fe3b5c16d8aad156220f446a8775148e033c04a88a095ff019403385ab0b6a23542fd8886858316c45b941ef96362b9c03c8aef005600b40248029008e0194030806315fe4a142d88ed3107620f441f87450eea1d240f780cf11422c74159831b061222d44569165058221c258ec34906fe484c45a4b1b85b60bfc159837f11692bfe03c806100c62ab441e8775019e228404a8aa10de2165a573caef15fe22841818ae711ba3ccc15c88b50692)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef660c8ed30b561dbe2d9894b078225422b6c5af05da0dfc4aa837b0692186c4a486a30ede27f40518947095215b4679415989e2056230dc5af05da186c4ab47b981323d5c1bd8fa28c3716bc17684c505d625540bf807506361b3c38e87b312a216cc3dc82150af211cc0998f570c351ee638e831b02fe4bd41d683fd069204cc23993b109ce146c371935912891ece38e817f15162c2a3d5c8351d15100e201823d25f9186e27192fc8b5f01d448385af121e129430d42eb82fe01d418d872905d635da30dc0750c36247c03a875f8d8a248230dc7ab00ea1d7c48a861b120e16bc3dc87b3106a34b42d6891b00ea42ac0c48af112411ece03a89070d461ecc36b885d12111ee603a89168f67243c7e189108f57186c18d879381160ad23afc61b06361d3e1598671a62e0ad230dc075120e16bc1b689090526186c099807506fe247c1a4831b0ce2212455b8d2d0b5647f472b89168ce3101c48786e309f6483c489904b08e61314210461b80ea0dfc48f81330692243c48a86711232186c6968835152a1b84371930f09ce13ec48986c382fe39a230dc9150b5616b47b9891b0c8e11d430d93a48ce324543518dff173516be03a831b0d4612fc04c910d1eae2c2448483490266247c14984050926139c780456d9f561f7a2b1cdc70af90fbe90286f7050a31021ecc28518690f06525925b22790c7638e81e71c390c5618c88890b9a06c41be8a4684cb38340d78c4083d70a7c37141b58b7e1782067c4a5128903161e082651c7501a64ae896d1b4e257a033cd63125d01962ec8ef280c726d40e689b6809305cc5da8ce6808f0fbc106820f038a3d92016c9c71372260c4aa874b120100ae30389bc803f00343a7801e80531d7c006c02b005200b40238049001a36ca030c2dd2589003600688a500c223642e2806300ce238410f88c500ca237438591190d76228418a88ad0b5e1eaa032c0c5116a238403088d9043e231469c84eb00d24b4c032406980c2236400688a505b60c844548eef00d1019646a8d3900c22364470821f118a13ac06288b5001a22942e28065019e22f445c886d115a1d2c18e88a10c0e47ac46440cf818a22d4470806111b2087c4628d39001a22940e088a10e962b5c456406580c2236410f88c5001a22940328049008e00b401480670056190432a92870bf619c441187fb22ea12845ab40c591c2018446c87171172018446c800d114a17145eb88a911c2087c4628d3910da4b0440a88ad05c206d2030c7b9005600b402380490052018494280cf0b5a235445c800d114a031445a873107ce2382062c6c311ba00ac0168047009200a40309285019e22e42d688d508f216ac3c988ad03d6019406288e10e321b4434988b10bee351a062c02b005a011c024802900c24a1406785ad11aa031446641fd896601fc54740cf805600b402380490052018494281eb142220d456280cf03fa1b2c56d88dc83fb1e4c45686a310ba22c2067c02b005a011c02480291b66033c46a800d1ef62292067c1eb005600b40238049005201849428a111076207c03280670cea17e430388d10d8e2372030c049008e00b4014802b1b6622e400688a5019e1dec45481eb00c2018c23088bd03fa22842598b6d00fe2b020fec793115a003445280cf0ef622a414788c1037607ac35187b313fe2314419883f144e1d2416380a31ea222d463380690f79033e46081bb0f2622b40f586a3001a229406788a9051e22e40fe8aad106620f441f8a270eea1d2416380a30f66200c46288a11ea222d4034856c83fb22e446684a1094a234a067c6a9001a22940248047005a00a401581fd116a033c45c807523da36ca067c00d114a158c0f5800d114a01840318aad107a1dd445c88cd019e01e47ef41fd918206ec3c988ad03d61a8c032806303fa22c41c8882d18cd07f600688a5036207ac354806100c607f445e88cd0b7629d4976844d114247b484088ab181507f600688a50092011c0168029005607f42268a751b6507f600688a50362230476e81fd07b12ac63148a8322bd230646088b8952711c40024a878a363a6a534c4bb2715289658b84990816000415c49ff83d62ab442a84a111a73fac45e48c1801a229433788cc87cf176423c8c6125ea2c345f982870ca200140bb83e7006615ea423c287108d22260d882b2910f0084192817f1ea23c740a8814f1ec60a048c7401597e600543178a82908f0c94469482581462e3a401c793115a07ac030806315a11f0e1928e948f7b237436588b08f7323143d9c4a90b5e07ac7184795861a052a3c9c8b90092011c0168029005636cc00688a50f1b072c337c5c70b4d16be2998d3889bf0c1c2e993bc83d7137c46284a903d622d417488ad05ea22a426f88c50d4600344528049008e00b4031802900ce00ac69c85330ab61fe43f08cf301463ed46d941eb83d615b636188dc83d716bc46a84df118a07ac45482e3115a15b4254866e83d7003445285af11aa137c46284a90f1a23240d882db056604cc0f585ab1dad07ae3c688c9001a2294032806703d6221c46085fb111233ac468478d8b5a1eca2d7c5af11520bec45082e3115a0034452828705b60124023802d005200ac45c80211e6e36ca361c6c511c1158e2b188a083d713ac0f58d2c8b5f0034452828705b616bc45082ef115a23340e590410b82) (q (ReplayFast.packedGroup 6 0xe6400d86e3157a331427f80288037000c10f89ad02ca0a3c16e85c90e1626e41b08713136a212442787730f461ebc3a480cd18460b1c92883d1003606440dd891104d2174410448af915e266c52e840913112976457899b0b92000c38989b5043e26b438589b9136216dc860913b0bee23cc51082f302ca213c3a492511fb248c448848af8b92000c38589b9043e490c4d6425583621744190820b041e095477c828d177648ea3ecc1651851172600187d912ea29740e689b919ee087c4d68ae711e6172463c86a9258e251c55d892d052222bc8e14a5d94ba2b9e6ce89b094bb1b144dc8cf70fb225d410f89ad11e62974963894694bb087c4d687d912ea059467b86c513720d444da86cd136617ec3728c9b122209d417e8a5d1d1234044964a5d935a1b1467b89b9013e1efc92847d99312000c67e8a5d1be2173c479911b1c4a24b44a38a1b0d8a0a3c4cd821f1372209c3ec8ad786ae46d256ac05d00b215221f7cbaf07dd2b462da8db8959731fc2058418806f010420580371593374424c416181da393c0b04ac195064e321f7c6290e4e228c2da8a8315620fba55fc63122bd0b7e25e82de90a30c9c4284abb8e264cd20c0c181028a050c1694a8b89820c8c4174819931214cc4c547c58f8a20622a6d2c9097a07342a68af684cb174c2938aa104c91bd604c8c410dea2a2a449c04311252a2e18f8ff0949b024c24a47ef8fde252a51bc2af0931287e56186f718820a1442c405586fe015437b8525083127fe04c831f1d1d1666205859893fb08f452649f7859a01da4e6c1b11d6e0c8453a848d056d253e18393bc91c32ecc82243b78c961db213cc3b704f12376019849891b306c42e98e0c91ab172c70648d3812e04c2468c4bf092523369bc859c919311342c99044918b24a452a895a869b0c1c2e9834c8b3318ac2cc40c983460322460c4ad11f122f625688f69173278c49a82e3129d22de38d83ab0e1122d630286030ea122c64e289f10a661b3c4db4331824a025c19892fc915b353c48e91bd12a522ae0d58eb081e7058c0ae80f30ea112e64d691c512e9003600684b88c2b003430a48a9801a35c2086c00d0219066e006819a914b00346f04277801a09da139c00d04e522660068b5a86d700341b5439b801a0e6a087c00d021d20b60068f068aab00342aa4507801a141a40ac00d143d1d8600687608ebb00343ae473f801a1cfa025c00d00951d5e00687568eb300343ac4031801a00c23aac00d0ea91d4e00687528ea300343a847c984823b223dccbe912ed1ece20284508f0718e48d3476793f634b23a3c9cd03be1b2696f898c8c13281c2884571898a4bfa2b6c2d527aa0b4229bcdd71a1237d2201cdd7096e35e21fbc89912d50bae81c82d084bb171c91441bd952e0e72089c71b0c1101a63c18044805f0bac362856d0ae20bac3dc86cf00ea0c6c05e8295078a1aa403489f5104e2ab441a8a7304ba1b4420183f7071e0eb41d780050f92003433486a913ea2ab441e87fb10662bd451386a31a9606ec7b689bf0a6e06f43ae87cb0d9200bc0898dde8d9300343ae8767155a20f43fd88b7010615643e98d6087ef1b3c20183490e3620f43fd8835104e1aa44fa83fd07f6055c0b9827f000a194438485310ab21b2212ec6a913ea2ab441a8a730d9e0f141fb825d0da21f22129c2531b89097641a88270d5227d412e8a2d1ac10976201883d0ff620cc57a8835152a209c35489f504ba36c41ad86a3093e232c364ca2d1339100e41a8a95104e1b8c12ec83514e6209c85840698d9e1ee403a831b0d4605fc262871d0f661b243de825d106a0d2454a885d00d1097636792fd2396100c1fe84e304ba4bd42bc46c986da3cba28bc6a9155a3a9c4fb42eb8a2e0bac4fe837b1ead0bae28b82eb0ada1b2238fcecf0dbd1b2636489ab24c2300a28bc2eb0ae215b435487470f7227d44dd871f0a2e2d8a38fc07512421c7c365913d12de292c64489d48f93257c4ae8b8112c11ee625f80991eae1ee4099474785d615b403a87c906f63d5c3a347c985d615b403a88150e8f1ef441a8a7313921d1c3e44815897e026489e87b9880a125a175c56d102a0bac3dc882c914326d427889a4905b26ec4f989ab104713c460148158ae215b436b91491356200e991896e8f7b2154508876f921e16cc4d245718c36251c2b8876f0ada205450888350fc645c22b8c803098a1ef44aa831b0ede15b440a8a9906923d5c0bf80751046138c2b8821512ad15c623c857125f9208e40184c502fe15e438e8956902b200c3de89550c36251c27887b91289200e3de880309ce45f45ac48038f7a25542b6876f15320d24401476f80ea241c2d585b10edd200e3de89550ada3d5c4a48945073a20d42578fc31a211ef61bf856d06361b244a38b091eae01e44a285af12920bae26282ea8b5f13a425787d28adb16bc176856d097e200c40a8d108c371b3c4ab456d8b5e0bb430d831b0ada3d5c40a89470f7a20d436482ed129229cc4a284af16b228da40acf570b5e0bb44a2861b129213a4257831b0f7a20d45398fc3090e255403c8b088f7b16bc176861b1292251425787bc8adb16bc176861b12920d24099837f06f625544018099080a27f42b685670926251c0ab84e714d6309c42948038b5e0bb41bf89550c360d244a4894516b212bc3718849156e) (ReplayFast.packedGroup 6 0xec64bf82e912a1099e18d92ee81a3025c068412f93aa279c69989ec81cf12b448140d3803a1b14046cefd1331007635489f5140212a400e89bd09423fac4df401d8952007407381db025e1aa444f82f9011a065c7f48588811b13844e1401d8d5227d404680d304ce139c50084a1003a1024685863884cf149c56140d38d5204bc44f80e705f212a44fa8a011bf226f42d88197195a145a00ec0e70d5204bc44f84a9137a065c2d8866905f233fc05e90931532077c28b836906ce0d84308883b0eb21d4c3a2879d0e9a0072046c6a919fe27d4133808d0d5233fc4fa809700f2039c097889f095228040698949051e0ec498a89bc87630be40cb8a811d4d0e660cb833c81a71aa409780e703b612a467f8a010d4626fc0e880d31eda2bc41d890ea84cf039c354812f113e12a44fa8a010942124c20489bd046b065c2d882f90b1228d450940e789421aa44fa84a91226039c67f826714020e642548a010d5227d44898cff046a3aaa068c32501a10e66202831fa1c6011216ec313229e0b52133c4a114021aa44fa84a91226039c67f8021092a02344898a2904ce08d61cc8912834334cc4e140e789521aa44fa8cff01ce0c941898949034208d45008265137a04bc44f828f12ee0b6c3518b75106641dc50a85ab138626fc141863105ba409211ac6a911261b3c81241a18d5204bc44f84a919fe039c1898949051e0c944bb84e713ea1a8c62084f92125039e3548cff1402008425489f509420c7c0738045080a111c1cc842a81cf129c2508a010d5227d467f812f113e12a425889bf13860a0401086a30b8e3fac79b884111ae083421389bd129208d40d082410376123c14782e30092039c00280a3058e10a43d6845308ae2b142fa8b948963129c3548cff1402008425085d91fc24c7c05044a78d5233fc5008021094227d418f8ee9091e12a421383998b8e26fa18fc09702523342097c4a90d5233fc4fa8a01094204bc4898021063e01d41cc917c825f1aa44fa8cff1402076c09786a913ea33fc500917d0d5233fc4fa80990942125c27384a90d5233fc500802f03b628244fa8099081210144de85b1094e424c00082b903220cf2253c9bd0b62145c54c883506922b1484b82b888cf008418f83999c0640c219eccad14210b763868aa2825f12847868ebb105e026476690a31122125c09781a7080a011213bc0b11431092601083130492011410681c3229e0cf2106c20b04720832124c40508ce10aa114c3630452335a104c5bf0c9606d47e04105805e262206fc6072605006e0018d8900061b3400d406384921b8200dc105136a006c4d786070006087c03189ad01be24444d986e5041224b413b897504ea2f9c64a881d10360d2440287731ea63cfc191830b032223cc4a382b900f24c1a13bc1050dca26cc00d89af0006087c4d682771716266a13bc003041224b462c8c38841304144d989b5003626bc30380df122239ec51a884b14aa33da082c0df12220414496827712ea0bc41044277820a24b406f891104ee23cc17b8209820a24b40e689b900c6000c06f8911003626bc3668cf713662254537915c820b26c40e680191371018e06f801b0d5238644da8063136226e408280191259041600d80df1c3226d40018911135e262438985ab1362489c47992d305b63e1410f81050d52018c413899b137226b40cb820914f21b447128c5c84ef3b444c4415f8dca28f206fc0030d8a057c06f83c7104d057e16e84b102be09dc496415f894e15444d88413128e057c0e6872d0e2612e44dc415f9362104c25389b50732251c353828f0aa2000c385921f137237fc88e40df82be266c06f84b1a582262206fc0df0e26000a06fc0df04de26e216ec8f306560b7206fc0df094f26b41e3c21f0005037e0af899b01be0e664ba832705b9037e2a8801b1362037c4258811135e1b6c1e28737243e26cc3728a4285bb1aa44c48c5b1db109de9648988844f1b34372415f82be23cc923898882bf057c4968227137226c48f4826f8e16000a113c9b102be24b400182270036487c12acb350e3d089e2508ab31311057e253815e841301fc4ba874310922cf20afc9890bb6057c4dc8209064e3c0a104c15f13720a5405e89751d4a1f443ed8a270eee2a1410489471dd61c2c3908d4d24390826179807f0ac219841e38bb882bf3a943ea884901be49fc59e897481bf006c4d78fd11369006e2e4801b12ea021638b8002807b32ec13b401b8d52006c49689890b9e47bc0428023007a316c726403d8006087c4d6899b0b921c2c4dc92411312000c10f89ad003624b48f788f3133612c42e4870b104e021448882fd0e2626d413a816513721efc3fb8d7d02be1e942ae921106920d8c1c78d4304de00f44a34085803624b44c491ef0b9e000c2e48713078a2acc19081b125923d6c12a841d0b3501867f981b10e46095401280df16d5006e00d8003010a21243ea821f135a018463b899a80c31724001870b13720d844578947010a21243d18c230322154c4c4401b810a21243d1801b11e622bc4a3828f0b92000c38589b9043e26b427f882709f6140472f8911044e0182042c5c900061c2c4dc8361043e1b8c51088270bee4efc4c440618eae1dac16e87a3010a2d3200dc8af128e1724001870b13720d8438989b5043e26b405e81651a1a1a9c2558061072e))) (q (ReplayFast.packedGroup 6 0x138412a807b0022263c768897a89c30044499815900061b3c270801a88af095400880030d9e006c0ac845709c225ec934898e89f321246428abd2311138625184e088af00444994255802224cc12a848320360cb4008806100061b3c00d815921ae3f9a12ac8f9002300442e884832036000c0ac84fb0d9a0952008c00308ae000c2db84f9223604042e8848320360184196815909f612143e88a730faa2bd43fb8849252618c479a80108cc306ac72b44f980061744030832d02b213ec27c86610faa21245b391b48cc3120c80d8e2089c30d8427045d18ba2374c00185d10b8619fa2e8c0030da2029436686610ba2367433fc6f90b4119860ac832d0b6e3b3c9a189428ba30184767815900061b3c33f801a865b198400186fb00060cb42e88061062e1b3c00d815909f6120c3668ba91d9e30ec45f4661865a174418b80030cc2196c340c2790d3d19862e88317065a000c36880a50d020eac3308ba90d82104c3668d7f25a61b9476785ab26e601ea330c0030d020eac368832d00c21b3c00d815909f61c4c61d86608d03000c368832d0ba2056427d84830e121c4c38b86610f1621246a28b328cc343d422b909a8ba30cb4001815909f6120c34086610ba21b44343c6cd21e9174600c85d08d030c4494d84cd0b863c82330c15909f6018400186cf1876006a2e8c6d121f10cb62e891df065a000c2e884a100c2056427d8483099a114c4bd910f1851114e38b8eeb08a50cb60018661065a2b5c499432d86920c2c196897b07561c5c1fe868715bd19868ef85d089c313ec27045d18ba2000c94d832d12f518c695f8bf712fd174600186cf003601840ac84fb0ba118465f18bf68ba330ec6d345c9a29e3e422c4c88914ea101c09944f991ce248c92087df1bc5056600189bf131605642e78d17138212e44e185fb0d9e006c24188e300c23132270cb351b4d05662a9801b0972270c4de806102b112e625c89be89b731e400144b9a01627220b4c16900961dfa230ca5306163b1a018c46300621f3a213c4bd1db100b64f9802d13b903763cb8a7d18ed00b64cb802d257612e438b87131bee491c68b846101ba109a0c6c25b031903764cb802d257612e438b871301ba1182016c4b90e2e260c38989eb1bee265c10f84db005a4b2425e8ae90da2433a016c21f132e37dc25c87130e2e4abc4c189eb0d9e209c415802c89b7136c32a8e5089b7087c36784db104e006c49d8901138e13844aa86a710ee2f92270c997111e12e438b87131bee21b47c793df08c1136e10f89c7120212ac367933909721c5c95789830e2627ac6fb89970ab200b43fc886d10561e3c48f8023174a274c2308de72186195457d8ef4897337dc4cb821f138e1b3c6c2882713524ce426d8901097225548f3893b1dca38944c144db9ba6265a25ccdf7043e271c367801b0e963b544c1911b1275114e68e86cd07561c5c10f8452894f06240eb44618dca49c2213c6cf1352087c413893b249e0a3c95186a7182103762308409110a2e9425e930b004603749418492844f089c4828fb7124d089e357881b084d043650487bc80e70114099812d0569018625c84f900e610742fd86e500c2000c36788e314822efa039c10d00050186001807300c21b3c61c84bd103101ce2a98d4d00e60436805851680e7154c6a680670da202941ab84b909f2107411385fb14823302030c7b900e6154c6a6801b0e260184270841d021a207442484a709d6136c6ab8e1b0c0e4d7a26dc4db0aa6006c253853909ee13d408688490f821ee403084e100e63534389841d04ea019c1b082f1223a2af41e587510eba0e4c44144db8aa6129c47180611516008c5d28818894f12c42a980731a9a1c4c20e810d1092129c5df84f908ae26fa253cfd11aad115e32a8d94821b154c6a686cd02190e5e20f8492821b01cc2a98d4d0e26107403084e10f721b9427c85fb021a355c1cb8c8c883b4db44e1410d8aa6006c08684e711c613ac725898a872f450c40d410d89f212c403084e10f722efc28b8275109e1d2442187c70faa154c00d898b083a02f495d878b1cca019c2b382db06c24d4c1e88397021a136a20ec55300c2365c01193dd1ac2406c242406180c2145a196c3512369018619680730aa6353490f84f90e261b943dc86db00c206c4832858923690186196832100e6154c6a6921f09f21c4c37286db00c241945cb8a3e80c317145388ef90b36273420e8060865b01cc2a98d4d243e13e438986e50f721b6c99480670bf6290488e42618b8a21b2039c4a708ae14c403985c90aa6353436891930d76174438485170032168c19682611ba62e822e8cd4d0c96145a2e4c4570b9212c46cd45c988ae479c2a98d4d11c61b4487c88490f4635fc258927480e701cc2a9c6cf000501ce6a691b5094e3bc46328457066e1aec19584b1125e074c03987ac89c312c448944a78aa617a437284a7014a13843dc8a41174516261a88a3e8aa713e4293c6cd0005145e25889be89f312c44e044e18962270c2fd89c109731b4c3668d4c896314cc254c0030d9e006a22bc00308ae1b3c299801a88af115c253c6d7091f1b446a6445788ae353482485c31315115e3dc80a506a226fc36785ab0b7a17142db89c31226355c13a8227118d114e6ac83111c4a3bac34082d105a642bc71e4447875e463a213d28f1219) (q (ReplayFast.packedGroup 6 0x1bc1e4809102c216e40a98a77097e102405c8a7515c64c2c0958f4900de38dc22180ad09ca1b6410ec7031bf5058605c85b915c61024985812b1e9201bc1e480910b7229dc25f8409017229d4571930b02563d24037807903b612f42508ff50b3606442fb8581008a02b474c843516f62dc406186cf0c4608744f7893b1202271c4b689b9267231d43d080a71c0e05841a9801e843b0874424887c843b1f8455b821d18ea26dc4e28be511fd08765568bbc83ff0ff40ff83fe82df139c7fe882b0dd21b7a095c0b90b7210242cd8ae30eda3f4c33c8cd48247193c6fd40d3825600cc03740b98b7210242cd80b90312296205cc16f01a616e47fa8a77097a12fc2048daf15c618e404d849900660ad4199881d024644fc30b86292616084c03b86d901720e8c5fc416f81a60edc2dc8ae301a6185c31c862908124c2c449816f1b5e026c89f84990db2048c1098bf905960ecc3278d5c8427097c10e416f8b722b8c069863914ee12fc25e84090b3606ac0e88b23066a35747b68005074e05bc33b867b10b623741ff40d38b7210249858ae304262a84620849901221b145e785b914ee12f45718213154210249858c410932026c4568633097e166c0c882a514c61b2c5b880d2854b026c19d86eb0661084e2dc8a77097e008c25e8ff508124c2c2cd8ae30b4a06ac44a86cd04261ccc04d8499006604a409182b500ee0a941668fed1f260ffc19948958b7210242cd81ab26162b8c7a493ac8b4b16e453b84bf00461024985859b15c64f0c6d782a51e92497c56442a58b723fd42048ae30b4a195c912842481a701e44f882a501a628e498c48938b72169c204930b0b72166c57181cb03a24f0c04988dd05690b3e16785a6911b19046fd488386323d0a0d2c1a50b762e9a43bc6470d2d1cde2488495080a02440224711a75627fc7c44705944a12342ce443f850e10fc20c46b5850e0fec5448ef3028a193a311c4a104e6254c36789470d9a250c25f84b711d2252430d884310662db449186b512aa13ac65886230e3e17dc46c89068d6b23a4139895316da248c9758aad129a1c4402a8d3a8c37186c36289548c37252436789470f8e159c59d432b8c862052139c94d06562514008827286570cac4a18d850e2e255a195c3c70c360cac139c95504e61b1401c432b84e60cac0118011128a1ad42db93dd12851ad600889450db60cac4a188770e6e361230dc1cd12aa0044829894484e70cac474894d078e25242b384ab04e625440e68efb24fe2554491894106c2059461484eb0c36006a139c6b512aa250c1398705258109ce4a686b512aa09cc49191e90e0b1c2c4ab4273928a253435a89551faa25041e3856712920cac4748ee522421b5c139893e8d6b19a435a89430022251436d83c70656109c960832710ee1cda35ac011128a25342e2928112850cae35a888309820cac35f46b592861c1435a888d12991c16382894291072534441888d1285220e4a1894500222554449870b0e0b374c4a6432b8656241c191892306522504382895511062544743894b128645b44a6470589821c144ab4893865600e2441c1cd12aa00444a284c118f2255a43bc94111d2087c4a481650d9e251c2758011128a252c7c28951001621343fd85671a1d20ae4f789552702240240ec64b1aba3fb40ea8ad51f751fc632588648f9f18a472285b503664d223e6c5b51b82192c5e3473f85b63d0c29dd15326c50d961b284f50ea50d964cd85030ea5003e00783468497337c002424786ca1d74123883f0e9210ec30284f10a0a1d5c3bf80111e221fc42fd88a10dba32fc36d882709ce3c6c29d871925ea108c33f83cd04960f4233fc157230e02f4762436586ca141445a43658cfe266a09cc2ff197e16cc44b8275107620fc40f8749086e094409c83cb189e1b743a987cd178504e617f8275112e20fc3a482510b6620ec40f8437197e04e472d80311d8109461b29072827316cc17f88971076207c21b8275107e1d2441a8a95197e094409c881d07a110de306843684a3094417f88971076207c2d98cbf0e7e1d743e787510c1e118c5e1481d8dba4d7a40dc17f06120db41cf83fd0e6208ca40cc6d513ad0b7e16f86ff9342004437f42df85be263a3c7c0610ab11dde299885283cf3d640f34773851e3aba3b5c533167506be2e58409096e11e43a1842b035e008a3a6caa1012e125a3a1c4b70e5b375c702472393ba26fc6588849156e385a390c24926260012389c095148d1c361928ce08df70c1423b8471074e2c1a360d08b18690c7e0bf851d09762a1c8bd831e8cff13dc45a45d180222682270c86122b1115e0218b4e865b05d405880e884ab104c4c74159a22e286c4824011878e004205fd2bf11ca2cb447b40118906095480d80bf02b20cb400880610c62138212ac457017e056400186cf00360cb400882550ba20184318901709f60c8c2648e652136212442684a30faa1f843fd867e817f09540018c39017e132422b40bf84aa000c61c84a122360564367801b065a00442e889d9202e120c26685cf11f202fc4e5467f99e6121c2ac80a300f2055c07246318da2000a2e8c0030da20954001845700c2175488d8483244e406c008832d02b2138605284fb26fa21243c88941180e23b222bc011131d095600880030d9e006c0ac845704aa48dc00589ca84ab) (ReplayFast.packedGroup 6 0x1eac1a984df04ba266c305897505b6151c20c851b149a03240d181c3056602d45658205031e09ec11b40b586a61e8400d89b709be09744cd860b12ea10643d5851b149a0b6c0d182b306921b844248ab70a8e23cc05a909110e51eae26f825d05ae266a3d0c0b5136a0d4c26f825d1336182c4ba86070bf626bc56589b2816b0d4c26f825d1336182c4ba82db003626dc37488f305de0c0c4a38911016a0b5e25b8988816b106428d86fb0dd21cc474d857502ee1e841eb8a4d038602d416b42af855e12523d0c419050e0fec1d380e3223d1ba60bf84bb150e04cc7ab460b803626dc17f83011222097e2a388f284bb0d4c00d89b704ba251c17482ef04bd097600d89b7069a09744d786e906060cea1a6c01b094a26da12ec60b069a257c26f8353003626dc374830304ba26d439881e713751dce586898884bb24442c08295003626dc33485ad185634b42818505106a2a546d889b11f72066c1d4904704ba2622374c60b09be0d4c47986e9063a26ea374c8f30c161dcc1a9460b89be0d4c16d801b136e25d417f8301122223cc252860b0f5626ba305d1b300f23d0c2d58bd8869b137c1a982db003626dc374860b135e06c465082b712ea0ba4180894711e60d344c4460b86a6137c374801b136e182c479830105de25d44a3854b1361182e1a984df0dd2182c1a984df0dd21e844ba87ab827226d402f89888f430d4c26f86e90ee701d44c446e9803626dc488830305fe0bb447989751036251a26fc6e9135e0d4c26f801b136e244418182ff05da251c3b0899b0db6209c4d684af0b622d0a3b0c97511e6026481790510e9f062461989ba8dd3006c4db84df12220bfc4ba830311e626b41a982db0e9e0d241e087610dd2266a3b0c4af09f642da1e0c91100360f044db474f86a6006c4db84df12220c0c47982db0e9d137e1a984df0c17251c3b0898889bf137c30589ae89bf0d4c16d801b136e160426f9091131226c43b08d8d128d1d8600d89b705d20bbc4ba807511e5137e4d6801b09be266c4db84af1a5a20d436d88271459137e4c4835300360b6c4db85ef11e60bbc4a384df136a36344d844df803626dc1a985ef11e60bbc4a384df135e26b425a8669212234b43038835158a2a5437083490fba43722f7c07508cf12fc233917c86a7006c4db892d05ea0be417182fb122223cc1a985ef128e25d44c482770b8e26c213bc4bf01a209dc3908021049249da390c4bf0bb21c8213bc17304ed17be1a9801b136e0bec47982e3128e0be448882f512ea0b6c0bf87610bde202438e90008ec326c40e58989097605fc01085c701a2328c10680448bdf4bd44dd43539336006c4db82e3128e0be448882f512ea1a8c1a989ad1362152c6fe895e86a7006c4db84a505f623cc171894705f2244417a897505b61d842f7883506a634b22f7c2db003626dc17a897505f2244417189470d5e257c1cf85ee8ec3006c4db8a91050e1cc41cf83a712be21d435785ab0f551c4e1438d64852f1a8c3ea8763052e3c8a1e0c5ab0b6626d41e089888dd320bc25f89888887006c4db86e912220bfc42a84428dd3006c4db86790e262154396899b0c5a1ba2389c01b136e0bd41748301125a251c47981b10e2646ca396c01b136e2ab442a84a1003a266c39689888dd7496c93d46e99bf2262233cc5cb1311037e00d89b705d2006c06f89b68c3f174c53b45ef991e26c22d2d2f50cba26c21d1c01b136e16cc1d18910859b006c4db829116ee0b32283c01b003a26da166c2cd003626dc17a8a150a0d0b3616689ba8a0f21544d7844393622624198c0c313350b364da8337059a0cc44d683b58e324bd44c48479036a26c2166c9b5066e0ed41668157003626dc17a8aad09420cc44d687190afa10de23c8988876b0d2c19b801b136e0bd421b8a110b561b144dc86af0f7e0f4413483b4886f20d43578d88876b006c4db82f5059a2c1455689ad094212b438c898911e611e4587869b0ca64bd45e48004874719a400d89b706a7182c848433b8c162442166c2cd12bd0cc64af801b136e2c14166c8350d5e0b2e4dc82a58d8a26ea116c22d0eb21e1c0cf425f91e604144ba4139803626dc2d68e8b106a29cc252848304be04e4242425f803626dc30385ad1d1620d454a8ba312be24441528361125a097c4dd42a5803626dc4228e8a84bf0ed41838c8f037d0946367801b136e094441a8d2d14220bd4180892d11e6151c252899a84a30d443678a951982084e36689b283ff0d4400d89b70b6609d417f8a99142204e441a883b107e120c54a881f0e9236c421b82510a0d06fe4ef86cf136105be4d786cf13a902a635180a9058a04fc2114035818626ac4ab8903014e24f403f800313e212cc1478c7521062f6c5138af525560b1c3b9922b027e1d8453381bf006a07945ec412b864a022407040d383763f4a061c5b915c610242fb859b14ee128425e84bf017229d41e480c30c3e1884095809100de034c1c7816f0caa41e2069c12b0b722b8c05c80c30c42034c30b861f081229d453b84bf097a12847fa859b0bee084c39983c9012201bc094816f03fe1b546f742138186054e32a8dfa8257030c05c85b915c617bc9a540c381720f2420485b914ee12f47fa930b15c616040958f4900de054c04886d1015a030a0b0c213068d054e05c85b915c61024985812b1e92)))) (q (q (ReplayFast.packedGroup 6 0x1e941e6891106924d2c86e8191208d04ee41f87491076207c06f89ad003626dc166892d0c82196c32e8279000a3ee497b891111e63b047cc8fb11af904e60c88bd281bf0b2c00d89b704a204ec35180b5042625d42528aad01be0e044a340df9376094410989750276037c4d7801b136e04e42d9833a827307fc09d40df8272037c4a3413d827a04fc434413b803626dc1288483042625d44da82cb016a0d344d789bb0da21b344af89b306a2110c2528835107e335c54a87490f2204ec1e68395048d04ee4da82cb042625d400d8251069a26bc2218835152a2d2424189bb0da2257c4db87910e321b344d980b506a2129466b860506ca1df4273883315ea07242a8867f10d204ec123434d9376006c4db8213059602d41a68aad106a2a542c089750da21b344af83c19d9e2e8a1a6c34d04a309444c443bf9db6102c51b859c874b12ec184882e84af0ae415a81b121b509464d8825104ae16fc50b83a4876b0c4c0a543a584ae07244cd80f5137202d42df801b018626bc4db89110b123a9c41a8ac51b720e8656d89ae84af266c061801b136e26d484889bb1ece26e40ffc1ff18d909464cd80c3135e084c4ba894704a216fc12b425193360e844a389b5018626bc109825112e90e864cd81c908f226ec38c864b0d263ecc11e869a841311e438c820884af26d4128c0df059507264dd83b5039226c20ffc21312ea154412881ff122107264dd81c925ea095c71d41c9842625d44da89471ece26e400d89b70d460ba44dd92f504ae07241c0c82d19ed0dc623c85cb0d35095e2d289ba842726ec10985a504ad084e4d889bb0e3a0dc44da8257003626dc109892d0cb6197432a80051ece33dc4d9817713720a4435783570bf602d4759883519ae01e450a84a1135e15e43528e5d09c61cb21b9c30f0d3d0dc612b89b10c9626ea1a9c73119922b0212bc25713620d4c4da83730e6216d421b869284af095c1a989b50e620dc41b9863902fa0ffc34585a113610dce4d7898906e60d4c4da8731042624b423c8b0d1222065c1c08835078217dc7b04381842624b400d8ab9136d0dce1a989b5003626dc2d883a486e30d4c4da843706e626e405a8353136a1cc400d89b7042624b41c085f700660e844d7863902fa0dc42bf895f09423c5a1d0c353136a0e841d2c77312210e861a989b506e626e405a8731003626dc109892d0b62065c7b0883516e61284256857f02fe23ca1c0c34906a626d41b989b9016a1cc400d89b7042624b434986990b560a1c1f689111532139c2bf84a10cf232bc4d7437386a626d41b989af0c5219e45ee437384ae0d4c4da83810e620dcc1d283a10ad61a3c1ff43a586e60d4c4da873104ae006c4db8213125a1b0437b85f7158605f41fe83ff0afe0b6c14384a112220b042d88dbe86e70d4c4da8731003626dc109892d06920dcc541895f0a4211dc31793a50d3216ac14383ed122215fc17c819709421fa45b943818e620e04541852108ee18bc2bd83ed0d310e06398838107422b0c347879a874311dc3988bdd15821a4489943818e621b0437b865915850d4e4dd801b136e0a944dc8257042624b438e8543039220d49738c6c8393006c4db80b50cd20f6c44b89b10392244212bc01b136e084c496825706a60b8c17c82fb1372251c48888f30e520e9c1c083e307410e06394851d0a4630d42908381077d0e869c8898884af095c4dd42c387423a7212bc257071e084c49683ab074a0ebc1d692f518ba257c00289470e3a006c4db8213125a1a8c97387ad106a2e3c16181bb07c60f6c34d85ab16e612848038d0c87b7006c4db89b5112e284448889b11fde424212bc25707b626ec1d7800507c711b44c443db85960f8412b83e3042624b400d89b713760e9497a895f0afa1abc2508b6287ab251c00d83d5136d084e10989b087ab33c447942138de2084c4da87311376079c16580b5003626dc366864b19da1d3c3b0827f25ea150c90c83db07aa0f84159857b14fe139c6ae87468ec3084c4da89bb19da1d3c32587310d3616fc4c4474f8e6211c423b80050266466c1d6827f21c91bc64dd8213136a1cc414389b10c9633b42e08a5f0d35182e525812307522c1a2c4c01b136e16c44c489b1018626ba23fc28706320fea1fcc0fb02c10f0634985bf1361084e10989ba84bb19a400d89b704ba4242109c21319ed0b5e9c1816a842719a438e8213060a0eac6198057080205dc66389b084270b2c10989af003626dc05a89b104ba284441a801b136e251c12fc293235d097600d89b70b6624444c4823786321622109c2cb0426006c4db80b51a6508160228c350de1063e18283c5016a006c4db8d3d031e081447987611eae20bc1e088e1069212fc20592f9153108164c48305040a0adc0498305017a15b40e889b0840b006c4db80b5031e26b425a8aad106a2a541028f05069204cc37184051d4108163a7809283070c141d383f90306050c8ac418f860a063c7668f050566081482a8092840b0b5c28d8305149a06242b6418f860a063c011813305ae11fc4c4418f86f6375c099817f013212ec6168493080a344a05ac01b136e0b6c1a984df04ba266c3058975016a244418182ed11e6251c0bf8099097620bc8178c2d1e0a08fc6288d130266375c63e8473272102d61a984df04ba266c00d89b7016a251c177825e816b) (q (ReplayFast.packedGroup 6 0xa4c3538d74824302dc1e380072036154c00d80510962261c2748da504a1040636280f2800f4aec4b8826f1b3a44640e6807b257602dc2a9801b00a21b1c58c84b10dca261c2748007121a1f145f34039816e0f1c3508038816f154c293801b0c62040435480b70d4e03cc139830b02422ea437c8d94824318c40808d030dca0c2c4478261014a01442588b190d8a00b483284eb12e249ac1a88330820306149c340b780a202dc25084ab1d6e23b447d88e511de0c5c06192bf024223da05bc101016e104c23040b78202006c02884b10c620294139822b02be3bec05b86e50381057e318810100a212c411582730036029418b86e5038223b447d815f257d07065f287b10fbe25f48c0897e8203006c02884b1139a02e4080827321aa006c02884b10d521f843fc80f30d8a00b42758250820304042db805109621aa48f381c1154e028c19dccf30fbe03cc36282470059070631886fd18f619920afc8e5024319a40af40b7a59223ba028c003078e048419d830b04e607044e18631014a25dc05b891300a202f40e987af0f822eb4165433b816e00e431880a5078e25dc497834b016e014405e81c11386244c17e802306760d0c5d2898a868718c48bb912e867718c4052892f137a4b5c36689c0862f073400c802c83830f1c25c4121800604841e38e63017504861e38051017a2674008802d0e161aec35e8a31099902de1e389bf078e01444bb8631014a000c090870b04c247a4139933f125e0d2c05b899d2582262a090c3c70006171402880bd0c6200b40308121277631e4250848a82430f1c01680610006487c4e08051017a18c44e185fb04c2074c24587ad09422a5475b83f480a3000c028870b078e048447a40bb878e26fa028c3c711ea25dc31880a5005a00444ce84c10382244c19d87bf137e014449782f1017609cc18b8f550e1e4afc44e89bc8177244c008899d098218c40528bad138616f426d4051a576014405d41c1878e23d40168011133a07044df4051a27613041e386311b5a02648178d1300a23d041cb433b878e23d4008899d098225dc31880a5152a1abc49783231b5a2a2c35f8d13137a17542b292be866312ac3ec42cd84ea18c405286a911020d4407982cb8d8a00b2152c6d3003509760c5934e84a34c442ac418d831a3fb41a340e3889e038a123c7e3167508a6061898a844b32c4370892f06c225da0e4c87f071a0d1a09fc5d1005904ee36b801a820b02944b540f3800627c206fcb77155902d63219248813f0b5429f8ede810f2adc00fc01d1559006e4dd813f18de021c4a38f67137202d400f89af020a24b400d89b701be26b404f897506a20724479809913fe04ec4888aad19ae1624079843b0c11072625a8a61156a2ab209dc4a11cba2622079c293072220d441f87b70e920d0c1a283cd07960894079401f803e021e165801b136e037c4d6899b095e02d44718c08803f006c4db809f12ea3d9c4dc80b5003e244475385b1106a2b140438105125a04ec00d89b71ece26e405a801f122216c454c84e722fa262209dc01b136e037c4d6809f12ea3d9c4dc80b5003e2444753883f0e9216c409d8105125a16044dd88f3096a072485b8cd71afa220427385f7187e26d41348649131229346a093ac8393027c4ba8f671372006c4db80b5003e24447538835158a16c4043c351010e257a00fc01f136101ae04c858e803f3d9c4dc8105137601ac00f8946810f3d9c4dc85810daa0e8200fc1db016a24b4241801b136e160406f89ad013e25d44c485ef11e612d40b28aad106a20f441f8a950eea1d24530822912be1b5438f850109fe1d5400f8769010d04ee2c089bb003626dc09d85892122244478c89b0827716047b3813b187e26e431381c8820b027c4ba82cd19ed027e00d89b7020a24b415289b9016a027c55688350d5e33da109c36d05720ad418c81b6820b041409d89b2820b3d9c4d8810500d626ea082c01b136e037c00e89b9016a2ab441a89b1135a262408280c32482266a082c213136209744da8105003626dc06f801d137202d4556883315ea20d454a85e90b5626bc38f85b11736209c4888349063217c435a871b1a9a0f52109c213128e04fc4dd42138596006c4db81c9106a1a8c109885d12bd084e15e801b136e262401788f301be07244198af5091e33c20ffc60506b2335a082c01b020a26da0e4c01b136e02d4508418f860a0b4209fc06b136104ee36689ba813f037c283406b99ee037c36289b9003626dc00e80b5155a20d404f892d00d62a5409d406b80361b144dc80b500d614c44db83ab151a2ffc051818f0846266a035c0df027e1b1403581cb1222037c4d6801b136e072441a8a11073a16244cd41c981be26e403581cb0da2257c4d68a95013e24b409d83ab031e1b347dd899b13663cd44da413b937225d45d186cd136630fc2fd83b7136901ae368895f027626d432586c5116e35744dc8975135e02d41a881c9106a2a545cd806b1365072606f801b136e141c556413b8da2257c00d89b7027625d43628c33137224b405a86af106a0e8c508413b81be04ec09fc4df1b1104ee09f806b027504fe06f89ad003626dc50a8989073a0cc44d7413b8da2257c06f801b059a24b41e28669107e1d2409d873b071e04fc479830905aa2f448a7413f81be26b400d89b7059a24b433484b502ca) (ReplayFast.packedGroup 6 0x47b21cbc003173d0e5600190348723000c99b438d800634521c0c00325c10d9600191b8869b000c89a4345800644e21a1c00319c50d0600184108677000c80c43358006420a199c0031fc90cc600190868653000c852432780063072191c00320250c86001903a862f000c81243118006388a185c003113d0bc60018d1885cf000c67f42df8006132a166c00306650b2e0018334857b000c39a427380062472137c00313890986001898084ab000c39c42518006133a126c00313c508ae0018952844f000c4f4422580061cca10fc00313dd084600184d2839b000c4fa41c1800613420ccc0031419064e00189a6830b000c49c4165800623fa0afc0030bc9056e00185dc82b3000c4e8413f8006178a094c00313f1048649d84eb125d03b60498a4d2132125a05fc9bf13ba13ac8b340bb974632c44b040b98bb2208205bc0031f12254c9b88980814b000c4ca409d80061b3c00d88b113de352426b40859d9e089203dc00313b5018e239842480c300842ec83130d9e11e426292f5065a15f42ba842b0252112c390852c807312fc726402d803e03ca00cc37f00232c5c108400790b21bda001c0030072001c04e8986800f001c0018717002209cc6ac800706223c842e18452802301ec00380030e2e087c01c80190bb6170c2ea80850d8a30e457b802d094200440308062810b00e4001807b003217542ed80070e2e02943628084814b0af40ac84c90fad021631880a5005900660038717010a0062052c01123c10216003832919690066003911b043e006203dc007000600e493485cf000e087c88d8e2504e60066165901b0c620294008806111e224ac00c8bec80c718c40528c0711e100e601c8063078e262a031c007017602146c24039800e00e403184bd2536000a031c121007200b44c78003000e0c44552899309621b3c00d8e2509d616dc4c68c3b001500e600380390a5e000a01cc2730d5200e40318101097a001c20a802304e61a9c31880a5052600b45d280030d9e006c61c84eb1bfe179a031c2730d4e12c4354806311de029c833833b003500e60038327084e018c47780a700720146833801a80731a9c67987df152a000c003927f064e109c4c98851131a002c16540198d5e1f7a003c003000e18c400c86cf00a209cc00d8b710d4e1b1401684eb2419006601c80190dfe277a00cc03900f600644c3409d80220b2a00cc4a909aa00e41e386a900320404413401980720f1c3c5901b09aa170c04e801900a218c405286a9016e26944b98d6111e20d2c0b2855901e61ffc43691d4816f1e2c01c81c1005a09bc3c580390b8602747758631078e406c00380510032442c25880b7179a36da05bc051096218c405286a9000e390c1a58ee509fa239413a8b330f821fac3fc8d991b9613645ae80f307260d0468b8d4311f617f40c9875a813b00e4003892b00f70044090802c807300e47c68254807300640038631014a00e404e8d8f00f625ec001870b005a24cc48b82df05e2395204ec03912f600e400389330072245c01180390032263c5d288f913b2014431880a50696001c6be91030f8100e60018019000e01441e38631014a1b3c00d80390f16361405c8e430e1600b49948fbf00c213ac2f38843109e1f1c3a480ed1a6202749688926813b18c40528019000e179c42787491f7e014404e89051afa239a04ec3c7000e18c47df8019014a179c42787491a6221343fd88491c8601441488ae5017e36640cc84ab0726056a01cc0390b6e1b342d586c500321b9431880a50d9e001c1e3802d26524194113403980a244ec04e870b00c600e204ed13b0d72128436280398d9e006c02883c7005a01842758251048e1fda00cc0192016000a00cc0032586073409f4007800e00e4191809d039a329c01680190ba1027601c8323000e057c732809d0a9a02da04ec039000e057c92383231cca2bdc0c2801104de00b200cc039078e36b42608d1300320272101c6cf003500e601c815e80c712ac4774039800e00e42e7822b00c60c2c8f3888520920934101422b8072173c0038321259232dc44481b120921bcc101406384e600e400380510c6202944bd88f9122e018c96a89d880c70734016801124fa268201cc0070c6202944bd88f9007209cc88082e70c624dd40524039800e23e44bd8051078e00e496490491342145c00d84e90c2100e61858007139625ec01c8051078e18c40528917045600b40088ecf06a2018c4d082751a6e3e144ec422b800e245c01c89d712f601440e686e513b249bc61282cc830b001c4d04039800e061482480390d8e080e1e3802d104e07061e380110c6202944b98791109a1fec02888f102ca406c3c74185830a001c01c86c700a20f1c016806100061b3c00d84eb1ae618c49be418582be0f1c18586cd0d8e34da0afc007131d00e61e386310646000c01c8dad276e130404c8a8b1c3e1c2c05b8d1304060aec8368714816f02642608323276e0f1c6d68631083e3b3415b8f41093500e600180070dfd006677b86f52255001e1e38631014a02dc2a98007005a209c008801912e60d443c88849109e1ebc3a48987257600e48698261241104863628002800f02dc1e38007203601442588631014a04842e1815f11e225cc3d8827304de479a0afc1210aa6006c02884e90b8618c405284b10d5203cc38591e704e6))) (q (ReplayFast.packedGroup 6 0x1b341858dfb0eda264c32f8996861717dc8328ecf0a2e265a125d0651d9e33a44cb41ff89e21b7481b41af849a17ec11341219266019c4978121126e1b4449287190c9603744938929041216fc23c86c50fe21a4c34d893b082a248c2fb82691a8d048633481af126207fc3628929127624cc06e81850406030c090892b04961b3442f90ac849716ec50b841483ff1b140ff866912761b346b741ff835e24c40c289050b6603746a88933124e24a42dc88971076207c6528be6835f061406e892700ce16b40ff81af142a20d441d8a95103e092c4828bc30d8a39bc49d424b835e076c0ff80dd124e06141018d69142a20d454a8ac50b5a055437084f509ee0d8c3ac878719dd07fe2c086690d9a4762033c0dd030a154417a81ff00ce080a0ffc1850aa2092a0dcc6a31b9906be06e84430309050e0a185072629050e0d787430c5a2352090c93b09ce13c40908d051255048e2528d2d09e2287206ec1230616048c0a181b9030a24bc0ff8929126634b426680c31256248c10180dd0da224921d6ccb9000903760c2829309d21a8c06e41b983fe048c0c281b904970c2c55641b9837224a438d8143030a0b6c63a8413050e00842ec8b0f11ae2d4461e823f07f506e649485cb03fe050c091818503720c2c5568c750826092c143865303b1092e2e5871b02860b6c209828711362c3c65e8629187a4cb20dcc9290b961c6c0ff8123030a192c0618ce9125630f442a81b90e11050e09184d7126e06140ff801d1a5a2ab42d581b905b6048c26b89370cb21c6c1d581850a4e466c8a5800505a624140a18aae83ff080c09180678d8a24ec4978067048d048e0c286a30406048c1d586cd126a092c49b86c512761b446b78933124a2ffc2b5890511ce16cc8a58a1103be192441984f509ee07fc57a875305620cac588424b8e3a048c1d5892912662bc46768cc684430c341438b2104421002091c12304961c74494893308f206d497a8fba8497092c49b8185040624cc26686cd0d8a24a449a893b018624ac27890a08247061461e866518ea1a240918933099a196c6fd8928824716ac1d692f5187a0ebc38e86cd0ca211c434d869307c20a142bd8b1f1252048c4994665875a4bd4332424b830a1a2433f92f518ea092c332cc3d0d1624a2125c689030a19fc97a841318ea1c74332824b1d160a047b1892a8d1711b426282148d13199450881848cff104c38e83ad04f6092a324c185095a239c324856a89af0614101801d00ce19fc41a86c50fc6048426b467f830a34b42d585b31266285c482467985620036195800c8ccb20cc0c286a30da245aa125c2db1e1231d20dcc18505ea2b5416d871b037231d42098287088e092a0dcc3ab0cb206e4169465987561c6c0c2820300ba194432c85430a621b1400e892f1276091c69685ab1885091e12388348cb3194445b464989422c846398005003a05fc38e93950d05190e6ff8da685cb281c11582e504e518c60c981cd1b0209ba308c2911bb510e633684390ce518261838d8c8c0b05ec28785768bfb210c52a4057860a015a2eec5c10bb9179e3258a7a84670e7c11945db807e176a2f2c4c120f917462dd85d08a9f151c2f7416d861205b226ac4d50a9d14b626a86d888671354296400989aa002207ec4d50865006e07e801a8a2b145400d40f981f2006a289c513003515062a0801a8a7b14f400d450f8a1e006a285c50b00351426284801a885b10b400d45e38d122b3a1c8c6db0721177618c86b487d712fc443404787d6011a145c059051508ce18782328bb73fe407945d580ba31a22e8c94f0e21092625f82488b9f1cc443a45c5866e179a2e1c5bf1c7109ae020826a8b7b010473c45b78e4e4e6a2d2d3050209163e972821e8b1346a40ac404d896e01322b8c5cd1c9110862b884208ad71c7470e455383ce3eba2a6c729182d036e2e980da8143171c050453fa0ea087a297cc4901e50dce1d3837281a312fc068452b8b7e4c7a294c5c72355149e38d87408a430c1c91f43e78e360f9a0f3c71903cd147e18291588a2f19345f0446580661192283c4bf0a3d005639480148a030c1c7a144ff896e328a27ec5d32445139618c939c89c7192c6ae44df917a05621d8c3b1044d136e460807a819f033c11544d98a5603ca269cb85045513466e78192899f424c10f44cda6020612265d37b04c113268c1807a89834ba410f44bda32a087a25cce71014912c685e8158895745340c944a9a0ba03ca24dd0df01e5123e7c3824c89173dc410f44619a6a03ca229c8db04c102be057827284fb0084262832d04f910ee327886484fb072c010827c85eb354420a82db08860bd417d88ed12f610ec4b8820d8042171c106443b882a354422182f512f6219421d864e889f139400d44439aa2105416d89270602239c2278443125200848c1827d8b8e0774106827d17f9113e6a884150396460a221d183082a0bd418088e70162354416d81dc8877354420a82db05ea0bec47680b103ba25ea106c1cb1e6e08346008c8e80c31764989871900c110de49d821f05ea260a213d12d0c49095e4a682ef11f1000e0018256883f000c45c4415800641fa209c003115910460018e8c87ef000c45841e9800607a21f1c0030a510f6e00183f6833b000c0ce43d580063b121e5c00326790f1e00190f08747000c7ed43a18006) (q (ReplayFast.packedGroup 6 0x12e4050807a825b1c9c1eb909507861bdc23d8fca81d30ccc16d84150826012425c827b01e60d94074826f0406087c25584f1044e061405e83c506460fdc0e6812d06ba0a7c3718c29152a055c3ef841e825b1f4453987d515ea1fdc27c40e9840600840bf84c50e3a33440748f1d025a10cc2a2847304290d9613d80f3097201242098415097e187c1b2871d07d50d9613d80f306660d92023c4bf01a2171c010817f008d0cce36284a8834b12ec801849082571b3419940db82fe13140d240a18142016c06d40479ea23c740a8814f09fe01141f58047233d01960958064875b147425d849108162b020c4c0490826105416d8189075a0a1c21284b882f30a1c561872702f1109601085d916a209041074049809231d43298184875b12a41d681890d8a18da20fc4e90946127c24380a324790eb636684a886cb09bc1018049030a0a3c11384b1043e002c421832316e90b860bf82e10c6d09ee13d804885c31ca40ec863b089210920f1cc19095e078a0d2c02119a2339c0d290cc831301240c4827b85c60f220f5c13b1249062625486c5082a06241b2841305b607ac143862b0e364cb20f5c41503120d94024818505c205942fb841305b607ac13d826e85a3197496d427b843e080c2758049030a0a3c1918b4a83d705fc38e840108ca09ec00292f5244215ec224847c8313062425441d98502090c8b441898092048417180a500920484171807b0cb637ea0bcc3830e19012602484b881d303a48a8857880930124254412b908e1764143826303b2193405040db8bb20a1c02e846f0bfe0762024c22b18ea104c010841505b6012414385d9108e1c6c2238b0f041e233c65e804f03123bcc9968629252101261158c75009200741158c750092252410186c512aa13ac20a812b02f205cc9a8841300420b6c61584b109fa174c06d8045129a21041d6412b8d8a080c1158049129204ac9a8841312aa13ac0f582d10962007461541eb9292080c4aa84eb00f208ac9a88923095612bc24387d510922d9c5df893f0daa107a095c049129208ac491841305b6334465984a1097e028c255856709d206e409587df12aa29cc54a81eb090d012602484130cde2532024c413082a1314115842908da0b6c0bf845f000a25340e2804888bf008422f442998ea10a4209445f80b23c72214c4c5004225342e38428884b1ca461a857e825708ac63a86a30956104c20a82db18a612142d587d114e62bd43fb849f10a6155c051815708be12e40108cb3084a04ac3938287153a368a095c22b18ea104c010841505b6134c09581a512990f26090893c8257008409580da875f030c4ef4265852a0be4057406f87920ebc132806f1072024455043af8ba629dc31183af096e0f8a311c5d30812282a1d7c203018604844ee8623075e030c01c89d709b6276447c8aad0bf620d43918a95193a3412311c0c3007201ec090845985f623e201cc5d3004200e2168c5d30c4629da0fdc6d112d907e62509341078d07ce79e84790b961baa0c0c47100ba1c9437b86c50d9600041c28c7b0302115c144813f223e116434c418188e2017418382d105a607cc34a911f03f206020f9c30708e207ec0f9867f030340cc2bd857501ae060235dc4790d321a4c11d85d905111ae632580f2856f0adc0c0857b1756135235ac38505521ad42e08c510ada06da35aca1726911ace02e84710c9a1a64349823b0b820a22354c30924ad1a9e10180f28d4b04ec08246a1894e16721ffc7310d3a33742b983fe8d23142c287804488b3432422c84508d1f05dc327468b8e6215ec1a183ed186d0ffe1d383fe87b31cc423c85cb14961a741ec8ac08d13128467283c68cff11c422d86928ccb1cc42a0817707a9197e238853d0af5196623c927a81f303e4227465385c20592324c101043d18b6525925b1ff5167e15a82b903620b32047c07b011e056407983b701e606bc362821e825705e40954507880e135e09991e311c1062e6e085b525e2062c95a804501ee0d1a1fcc5b5088a15c463183f884bb228c12e84cd8b6a37047168e5684bb0dbc6e085b5073e4454952825d068e03fc225c64f0ed911162dd92068887030c05243e1814a0ebe061807a87031b44082430b91561e4a06ac47501a9058e2058a3718a9027e8668ad880e707bc0d981b10356485c182837f0dda2c5c0398007089643342ca809f05aa16d47c9415d85ee0592014c16302ba00a213cc6cb0209092e0c2834106222194139408f81e616043628380802f1b1436680170cb6092c6fd808f21da06ee32f8992811f196c3b640178d9a1b1400b90651d9e48644cb403b8e32150a00bc5f70242005c32e8005007616e49cc84070b2e06ac047403b824209e400b865d000a4bdc1d086f90e0217dc7dc83b70d9a1b1418586d1040608b401d818f05a2499c6968835152a265c87a84e709d6262c2bd86a508fa07042228499055a167201dd2f7074219747dc85f70376167c2cb81911f4a0ebc182803b15bd0ebe116873f0d66265c41d8745075d08b69a28992802f048413c8fb9076e1b34362830b0da22f4471d85a90b4200140dd85ab0b724bdc1d08d2d106a20ec3a2801715be265c54a8581040643d427a84f7045a0ebe4c985fb12fa246477a88fa811f06cc047430b843e0e041db81ae811f0114047938484f309e438186fd0d8a) (ReplayFast.packedGroup 6 0xb961839172822b18940fa8d2c8023004417482e4802325142578948800303cc0008011039a04547b382f3000200444d589c9062e34b455685ab05ea14040c0431789d228ba179c0f305e600040088985135627244ea83310a5e3a1418b4331802226ac00089c9095e20d45398b811ecd0c4653986a306210c5e018895686231f9c244829d1c1d0656300819485fb25dc17f83eb10ca244a167c2cf01490bce00081e885cb25cc25789768003000407942c99a5e0292138cac514e61f9c5c1858a80633f344ef4001802226ac25289df00620004365896f130a09c449e801113561c9431482c91c8a16d40c88b870f4e29f42428a1709ce1bdc11f8659133109c6018800104e2277a000c9df13aa00444d58985059200c47e68461030224842528b73106a2b145398ac70d9625bc445893d182a266439284790b7e1a7422b93490002471c41886f685bb13cc70042c9822a03ca138cc1b0f9d08366458aad12ae2fac4b7411985b601247a182e4822b00444c289ab12ae0ba43658802821725cc4a08e35124d02b61748956806326641648115006203cc17a8521030100c607986c713be279c08c80111356215441d881f106a29cc25289ed130a045416489990aa216e410685210c6a248405685b3021637ec3208ec104e200c2106c0b315d504660088985022a0b244cc86d513da277c4f389ab10aa20ec40f883514e612942a885b90b4219047a589210b663b04138811900633c7c018413d841a1ef208ac2c91332045402480b726fe0b9208ac0f3066a004436589ab12ae25bc5f5885482230d3c1e88111022a303209bc13d026e0f3a167c26105e60d0418882cf02c90a7e21c829e859f083413942c98d8e004407989ab13da27542d6820b1d150ade35182e918cd0abe2a08004853f00c4339421988c6226433a40c59f723ed40a780c4826f14e409b842281df03bc164413f87263a0207acdd912d100a6014855d0ab613b43a9829e80231b1436580110166126c07a80f3062e037a092c5c1189503d6362813f024a08647b384bb0e4a147407a84790afe05ec0ba8ac309aa457c02e845b0d750866079801105ea04fc09280110d9624a450280971586457c1a48079066a18444ad4125827e2664392851d096e0492106c313041907c610c8a1509be2ab209fc0f3133212dc0f88efd00221b2c03c893d130a126c4ea80b312de04fc0974219926e23f410c8b6c851b16343a64255845a19f2107c3c71ad5049623c81470afe049424a413f89b204fa100d2eb20c6137c2d68218827f0d2c74840118d8a00440008525027e056c4cc413f8d8a04fa0fac4110a5204a209fc9851ece07d400882e706f20d24080813f155a20d441982010fc61a8c4b789c90a660cfc5ba4201907e1d244818fd7079907de0fb898483eb00440fa899883ef255c48191b112dd07d61c3838500990046363801083a72f94475406b93964c342c340118d8a096408081d3013209540358b550022064400e81f683a707d4620851309ce09641008255002204040e991ad041d074e173851309ce040409f86cb155a20cc51381d3130a240c3a5895683eb096410082550022040409f82e70d960ad424a84990572106c0c881f5224a07de4ea84611c1d07d617382cd155a07d441985a703ed095628e84b70929083e4e4898513aa240c4908533116500460088baf04a90806100820f04b207a44ef85bf179e024a107c20105ce04049758201107a1dd44198a2700f21b2c0e9845312064c1c4ab420184b23bf4100420b906a2b1419842018a3a096425b8d79157e04fc097810083ef289c75641dd93aa255c4b78c891241071e2d586c9142e263a0c3c5ab0796253c116415b8132056a0b1c62f0a6d0506477830112e104fe16d83d705fa050429d813f02c6071c0ee8041030e0a5424181f683bb323c0ee85c7059d07de29d81db1eea0c044bd41c78a4a08440e18a4c828304fc1eb82db205e026471981c70346453c03b814101c207dc16e41c785fa1b140c0c98505fe24820adc40511a104fe52b8181027e14740b1804300820bf429d804d02b606440d882af04020f2c25083011c1e25e20adc1630082010c16d83d705fa14ec0268025030204fc60f815b0c661c147d3415b804a056c107820b038e0a32100c1630082010c02688ee830304fc28e82fd07ae0b6c71982b30d8e0644247853b0362068c52684a103020c0447e8f4711ed06064bf8f4712f1058e17e83d705b6000471982b50566026c02281ad0a7504fe28e82db0e4a04fc00082b50dee026c561413f8a3a43bc36286c71ece1c941eb82db0082010c23b862f009a1bdc0b1813f056e1acc0c0413f8e4a1bdc36286b5030204fc3338263176104fe3498699040204fa107c02502b6083a17ec26107ae0294209827305fa059481780991c6612fc11f800118821272209c2db07ae02942098c4122fa10540e18092882b0ad424c84050001070e0e1856c88270e148d643c3878625c21f5c3f70f720ba42b343d7816e0b942a78971014a0f0e174894285cb0b94504826086cb05fc25d8a86868f324451089f2866707442b6429f8a6a20520d0c9c1034226f213dc59d242a0ae210ac37f1ead00261b68347001204ea0c4c09b0ef616ec53a840b008a024c0e289fc82af13c45a540e9a2fe18e2024c27b0826105407481890092))))) (q (q (q (ReplayFast.packedGroup 6 0x14748af917b02c501ce018801900aa00049c9837f000e063c03982db1a760c0c159812d271e462c2f18bcf11f1063e3628007124101ce00c8031000201549c986c50d9601cc273812d12de0ca41608167052628bc4a2412d8a4600049c98007031e485c18286fb074e45e48e486c10c9a3b7a039c055003200c40009393271e17dc19481e0806300c400c812d00aa07bc039800700020c7c17084df03c62dca0f7c0010a3a001c36481dd096e43420f1c07312621b2c6aa896280e7078c003812d0002006402a831f05c2008c3658073173223943f384ad106a2dcc2d5806d0d9101ce00380010032015418f82e1032e16c40008019063e1b2c03988eb095a3362039c00100320c7c28e829100e62b0c0be8aa9078e059a039c197000214748bd87290dee2b041a4838308ee0a840268ac70d1201ca0f1c6c5127904b6096810083bb16ac20b8f72825b001c0ee812d0ebd077636289d4825b001c1e48265025a1b144d5412d8b620f24252883680e720d41604065852212cc5bc401980e604b4000806500321c9c02a83e080cb1b14079812d000201cc1bf8065000e1b143658f5713aa27244ab892112de240c25a8c8882f30734242412d8d8a03cc362805500e604b4032800713be39142da8660825b0004032807301661b2c00381dc8167406c017912c80e71b14079805500e600040bc81cd0d8a02cc365806516e23d9c6c089aa8167015403980010e4e18a40328007137e1f344e44073803a01943658b710d8a0124003833113a9019600083410e4e01941bf81ef060a02cc0398001031e0e9c0528ce900f502ce1a0806500020c140f7837f0e4e02cc039c62903561bdc3c9807281670d0400080651ece0c1405986c5242e01e4003812d03c626620c7c001060a07bc1bf8727000e063c1fd828518a1078e0008305000e16fc2e18ce9179e1382096cf73137e078c4d040b380020dfc3938f571a7a287a032c34100020194059812d07de01ea096cf67016606143658105052218c2059c6cb000e02cc090812c81670d040328001016605e636283ef13bd02ce0038265068201940bc80010d963d9c12c8e4503221b1405989ab09d229e448182798b86266212cc6c513bd05e600086cb000e244c497917705f226fc1f78e45133a06444c585c3217e23d43ed8a85182504b6013892480cb1b2c01886c5000e00744ea893d14b624840598166806306140ac8279000e09cc0cb86c7011e37645e54007800e00563628334800f0d040008007002a0962003c34100620194362800680cb1b14080801d00620d047b380010e4e27244ab893d0a660a3c3cb8799245605e4032899880630d043628030800f0004393837f06322a2423f87fd0d960514561812d00020a1c39385d915c2019454180068683015408041c782ee0ea420040e7851e4adc547408d80aa0292037c4b7085501563628f6700de24841a0805507a627b42d980e7135501be0468001038e01ba1a0c08d042b0ebc4cc408d800201bc02a89c913da27542d6808d242e01e410a89ab03c63d9a10ac00103de06441bf89c91c66240c25a8f471b0d039e6ad89c8811b3d9c4f689d50b5a01544e4821500aa27244f6808d01ce01ba046c95713aa240c893886710662bd45f2406f80de01541a0406f80de29b4046406f927a255c147804900aa27b4351834f00de3904490434f851e1a8c1e98d6a806b00d44cc406f8d8e0234037899886831b2c1cb421593560f4c6ad420b874e1a7a102c30f034b3e4446f8f76821323c417d892a81cf0854000405580aa1284073834120b5039e02a905b13aa27b402a86a31b0e1b2c0d2892101ce082c49e80b30211039e0d2892100021ca4365896f1b0e27544f686a312ae0a4c073817f040a0d3a073c0e700a906963638055094206940734205840a00021a0c0010e52147477e84910b7a102c1a042e1a29602ba0d2c51d00021ca40bf82e1034a2b02105c51d00020dfc0f783051c664e3c69e8241009a0f1a102c31b1aed015602a89de838f0dfc501405580aa1b2c4f686a3040a3d2c49081c70b6624f40598a5b16f1081600080550d9625bc4f68957040a01246908b730b6624844cc803501b70c9406d420580aa1b2c4b78957052627b43518205124216cc1768b78840b41ac00041c780021ca41bf81ef060a06cc8e5817d040901564ef8055011b1b1c4f689d50b5a1a8c4f385f90d9602cc75c405580aa0004394837f1332023490b81ef060a1e348e5817d02fe45e4011918b271e15bc2b991d6811b266400086a3005e1b2c4f6896f12ae275489382930b5a2de202ac08d13be071c02a86cb0d4627b4105878d1242361c05989d5069f042449e420b879634b4363820a838f0154000851d271e07bc2fb81910482100c0e3908c86832a8456042f38822273c48d858314760b0202ac08d00aa1b2c351812905e601245b88b7885e7000402a81290d960dfc7ab896f21120bcc16d901f1a75015600087290d96015400c896f00921a8c55688331bb224f2146c001075a12ec1468a688033006400040558d8e41a400086c70e520dfc02a8f571a7604ba198c167124100a6274834106960a44198802886831f9407787b50fe900a609f8d43114a00a43ea843c867f14d49c18558866302041af8dea853b0a745ec4317955a0c4441a42f396ee2dca000c6c50001) (q (ReplayFast.packedGroup 6 0x80c38e81210d46001c0e5817905b6012413282fb0d9a1b441d5906503c613c4080817f276a40041fe828125ea150c1c581ef94a2198a0f1c00102f20124050812104ca0b6c1d58c4705f6240402a914f1ea1072e050812102f2071e16d80491a5609920bcc0a10da21b3410181210d46001c08584f102aa42a407a884282170004260810a8143001c050893d139604a4096c4a502110286050898d014224f400383cb13f60422050c93d00e6004c4ea407380921e341324013894a24f40038013021238d42694013800e2ab441a81e102121abc20885ad0a9625a2003c0010026087c0c9800704de13ec0c2807304c22cf442487d502f101ce00980a50026064c003807b030a01cc1398795045602840b28001043e09bc27d83f71da902863ca81c7014101ce0ac81970002087c13784fb02b2204c0478bd50e3d004e03982f50092004c4948265131e00c60188025039610ec1d48fdc80e7004c4c68007002644b403986cd00aa04b40a5c98f01bf192c7fb40739332004e00982f500920b6c1e4826505f61764143814b00e61c6c1d58619188e3d9446b88f880e7004c16d8049079209940a589de8027001c0e68013125601cc36689aa8027000400386690792004c4e99021137a0e742578835152a1bbc371871f0dbe0d9c2f493a10c29004e00381cd000e0f243518aad106a004c10186cd0fce1b4406f4013800e004c5568835152a0f240f1804f137e3cb44bd41e3800e004c5568835152a0f240f081e32029078600089f28027001c00981cd00022ab441a8a7320461212009c007039a16fc00383c90d46004c10186cd0c961c6c36880df0fce07f441a82c1073a244c47a81c71de5037e000829122ee25b42d78ecf0536335a009c0df155a20d41e486a305220a3c00981e104e2078e4098ece83c300044b6854b12a9004e1e48461062d001e003801300f507761488380838f0a1c192842481030da4282808121f9004e0038013134107060908291031f1b444b14101820223aa085c001142220d425e83108027001c4e58007131e004c0858007046a131423c80b9122d042e0098007065223e417d8adc821321c414e8e0e809f00044ee40139266001e0038013009e039c052410186ae37648e8404f81e6004e003801301ce261c003801301ce01544fd81210202192c368820309e22d94084896312f21abc676883516e616ac0ee85a3050e0c9442b85cf009d0426090820309e22d9407381010d9a04b42e0897119da0a1c19285cf2539039e38c864b0d9a16fc2628479036a1a6c34992f5047a2c7c2ba40139356129408580e70202004c08482a482c738d44ab410b80260004409899681cf1294009800701ce20d4000893b1f860a92009c4a5127a040400941099f922ab2080c10105e9004e4ea80131d9e24f40038109025a058c7678cd706920d8408583250e25058e0e580370876335c7ee83b31f7d04b676786c91e250426003805f1d9e2ab466b883506c22b1454a871f09ce1b0c4be87bb1215004e49e80070002004c21b8101809200dc13240138002004c02f8996811b0c4c04640138002274c24590c30025039e4988aad1da60b6c48289290092023600a827c800f0004003820302421b343688329011a087c0c98165011e0414278807f06ae3df4373408d800e0ca43668121011a0424039408d8406192c36886cd024202342788b6502021fc45b881fd11d223b458680e68203023476782e1020223dc47588e505223c2a080c4f107d2303c4b185b112110236000890112da01fc1488a8e80e700044d48ecf1e2e018e654895c800f001c07940558002265a003c007127a26ac194804915ba38d44744007800e03cc02a80631026261a031c05500c60ca417a8aad106a29cc5a940638c8e35ea02ac00105ea0ca449e805512e626a41b0839480ab0ca417a8aad106a2a5453980551d9e288473388ec80ab000419482f5155a4a5c41a4019800225e44e98ecf1441001e0038185006e006432382c8806f1cc4143830d038e10ea00cc001049a064c0b28159043e1cc401180a50b7e11e400c869b0d260a1431f844d00c5006639883290c82193c1d48177003215041ea86ab0d21006603f835d101a1f42003c00710262662003c001065200640128031132e001c3648d2d106a2b1401b899f121e45744d140378d9234b441a8311131900c614385c11651006600083350652005417080070032267c48789a31352065c70a4019802a0b8400a8329003200c448a88f7054e2cba018c329155a09c441a401980020ca476789d3091620dc48f400780020ca449d89311d9e001a00ac5bf0e620a1c0e5830d038e1e7a003c2e103c22412000c01506820004003837f003200c431483d9271e30d40d9827a800f000400c803100aa3bf40038ab10119001e00c803100aa0a3428e8007006d01561a086c501e60064000803100aa18a41ec8007099a263a02ac00700620064000862907b21ca402a817f061e31cc7ff854d13f600141a985b70cfe14c416985ab014624a413286b080ab00c400c80010c520f64365895b00620064000862907b2015462b8c35050a0ffc2d583a3000e0b845b988331bb224a202ac0310032000431483d91ece1b1439486f7158211dc0e0868b1d3605dc1f6911f09a900c6080801900620154362812d00e62752096c00106fe) (ReplayFast.packedGroup 6 0xc400e8aad106a20cc54a8a27127a3dec4ab86af12de0dbc67b8cb10bee318c04883f901f60e3c412807686f32d944c2436983f61abc4ae436792ca1abc41a801e86bf20d435789648257001c04e802102560d7c190836706fe0c843f8832286cf1c641b3435f866a04ae01081850c920274095836906be1b4408286af0f5a0de41bfc20901490de636881050c9609842e087f104562bec6334369804204ac04e8719000e01ec1b3c06306cd088638c83ab0442194434143678e620d9a050c2270c0e02821b3c04701490d7e010807a813b008413786490256080c27586cd013a1c7a1a9c2030016027642187c7013904ae01080f2800300040954061800201821a7c0010a590d1e0008436817f000405f409d800202720e4c00103910d0600083e2867b000422a433b80023d02118c00104610cc60008d24863f000443c43178002133a189c0010b490c46000858e861b000488442f98002497a171c00109790b4e00091a2858300048aa42bd800214fa153c00106750a860009064853b0004873429b80022b4a14cc00120d90a5e0009008851b0004245428380023b2a13dc0010c7909c600082bc84b300044f2422580020892124c00112a908d60008982843f000449d41fd800224020fdc001135107c600089ea83d700044e341cb80020e2a0e0c0010711065e000863e831f00044e9416f800218da080c001123d03d6000896c804300644e58001003203d4080820313ba26fc27586cd004103d600c80070202048400089dd01ea04a4508812d906a1abc8d040f58002277436687191d9e04b44bd8361144203d466b884909422adc50885ab131e11e49d992f51f6615f41418b0f000a05d426d412d825a000436689d713ba245c3dd880b150a465c8d0412d87ce263a05cc479094202e426d41098c262d7c37041018032277a07acecf1ee61a8c99088bb106a0a6448c40638b82192c67682870d3621ac5494047896e16fc23c8063025a375c121823d0d36193c0bb85628033011c3668001008e080c07a89d3003226f42758021810e1c7a00cc0470d9a000407a89d3008e048435181c11d9e04044e7810902de20d40108dff003105be00089d30d5e063a084c00113a60e3448a8441031d040600089d30da2258c78b898d01ce137a07ac04702421a8c07a85ad142a20d40cb80f5008e05bc08080010caa2dfc4cb41018002285441a8ac5020103d608480f503e2011a07ac109008e048435181cb0b5607ac0fd86d112d203d42fe41fb9a2e3b3a0f5c047021207ac35186cd0da23b3c3f88b711bfe231437083e71f7d07c604382030d9a3b3c65886d107e907ae02381eb0822486436441eb8212011c0e5c1210d46284441a81978d5e0a6436686d112cd0426000804702421a8c4f58109099e2ab44198dd903f505e6325871b0e5d042600086a30da225b46ec8833155a12b44cb80e71201011e000893d008e27cc4ea85ad0c0e055450a8835158a2a54370836922c200044f98a15106a1abc4b78a95157a20cc513883b103e2b142d686a305324d5c4c286071b7a24842a58957051e00f6084803d0cd904263ac8817049e1912080c6690bc9034630684f503bd011e06889ed127a1a8c0238fcd003e346c4ab4047800227544f98047127a248423081971d4e20d456281010b0903464cc8001000e011c28489ed13e603447bd805f021204ec76789031f7e1172068c001000e011c28489d513da27cc49e892100c6261408087a8804328440f885ab00420f2a023c001039624f435189f313da3dec7e68ecf12ae0a3c0688047130a37fc1a340d1800227cc0bc89c8808f24f47e68957051e1a8c00089f31ef63b3c00389990212139c5a54021800e0c940688f510042011c42080b1049200120e5c1cb13a9078e2758bf51559072e49e8461073224820bcccb1010f021c424416f8002122c861833c825b1cc42df806308f238446eb406f8b7e11e4037410995521a3c5864101854a3b3a031c5bf096e1b0c86880230c9e14ac64b827f0009004e23c85bf0d25001e0098007033a018a050c1071445018e000801302b2087c00382270c0e064c0c281070002087c3038cdb0002087c2ef86a48027004c4d080131396001c0098063014204a408484af137d004e000800700c6004c495899f13522694268935702020be41718f95039a1abc9a341018002004c4d4899f1256001c4d28063133a055450a84eb106a1abc09d85a48027000400380630026274c81089bd126212bc5b2897902020124132854b0b4a171414b8848820300044e99021137a0e7441a8a950e3e1b344ea40138002001c03180a10202004c17a804904ca152c2d286af106a01cc2134013800204040038063014204b41018013039a042455685ad106a43ec770897e825b13c40aa89c3095e3f241ce41018002001c03184c1138e200410183e28143000449d892f126e13ec2578c2a80c702844d080a1133e24ac00389a500c601cc4c34063800226a44958a15106a1abc03140a181420404498800112f2274c0b7810b89e228ca080c0a1000e0404101812105ea042c09684f10b5a25fc7308b648203001c08084c30259040605082f5000224ec00389370c0e02840aa8a1509e220d454a909d03d5028600380a10202272c00089d3040613c409086cd0da242a44248ab7038e2152080c0010142))) (q (ReplayFast.packedGroup 6 0x1ea013c2910e55006601b803501ba071c01b8019006a009c36880dd0d46001c02d81f101ea01cc0fd88551a4209247a5856b020207f42d9806480e701cc02dc037003200d401386d101ba1b341018007025603fc02d8835155a1ef406d89fa80b7001c54a805b09e242a207fc329155a085441a835700b603fc475412b806e006401a86d101ba001c061812b045a0c7c508412b806a037401380370032030c38e86a305a23d2c97a8b13041e3d8c090c1d9088901ce01b8091003100d60f08037006a24f40398998815f14f42368780806b00d449e8903105220d453980af1cce26aa057c0370332006201ac93d006a00dc00389ed124216cc220896f040a255c4cc800713da00d44908897106a2b1c2d987f3051e2a5455e8833144e20ec40f80370032009c2a886a3018626ac05780a9102a093c06c4035927a048401b8019120620a441a86af12de152c01a4121806e006401380db1331009e01b8121009200640138249043e01540618e3503f504860138055004e087c01b8073006e001c01381eb00323d2c061801d0f7a07ec41a8a7303c22e04101408599621b7c278899c804f009c06e81210256012400e8084825700dc01380dd075604ac5ff82648257009c00e812101ba02160038aad106a1abc4c98dab04062ab441a8a95107a1fec4198af50d5e1f8c0424121804e03741018007006e04ac0248019018600745568835106620f454a87e30d5e048457a87fb010a252471a899c8257009c06e8203000e00dc7c182650032030c3de801d106a20cc41e8a950fc61abc57a87fb024236ac042ccc309d60212090cfc31349019e0038992806f013c01b800700ce0b6c024893304ca0bec47c817f13be1c7436683ab16021b443e1900105024bd42a181ef0395019e03381138da2277a06cc81504da0a7a057cabd01b22cc43a94067926600e6033803906be025a01cc02112ca1abc41a8aad10aa128401c4097912e245a047c4b70c3d00de01b804e810b2af4658860d0ea21de43518aed19e6360c3bb4037804e037401b8459004e037401b82e7025a2ab201bc04f004e1b4401b802701ba0994101801d02ed00de02789bf004e03741018037009202f41e284eb00ce00745568835106620f454a8af50ff6330c5668533119606e2033c00713b100e64d0861f131d00de1928027040603741d58c470b92013c00e8007006e263c4df86a300724cc44d04037825234b441a8a950d5e00c64b1919912c1009e1a08007806202140338027010a00c40248037015e001c019d14b02ba0612003c0310092021401380370e620b6c1b9817f000e3ffc02384bb06ca344c075832d012e193c002804508e20a1474b857f00663592013c0850062009c033c2f50d72092a013c0310092021416d8795015e009c324818504de0bdc0b2806704061b3436883ab0a4e13ac126808f020a0d5c373869f10924ac440285ab0b6a45740ac406781e6009e042803100921e54132892f00ce00c404280490f2a099417086a305b6009c0d28924810b00c4264808513be048401880490442044c057826502b9021601884c9010a00c44ef81210256099403d412b8062012416d871b07561b44143861908020a5c0938570810b277c09086cd040600c409582f5068e02140ee884906421d8a095c07b0256263a0c5c2870e36149c223911f0a9104ae018804913be0484132800705f623e42ec8276806300c409583b700f600c409583b703150876325871908f208740da8542845325c44a1895b0d5e1eb415b418b809e00c4101818b070908565b181e3952a369c02d41c989d626720bbc177155906a629981e28227149c187817f02264bd20c5c04f025608a401881210da20d9a0bbc8350d5e2584044c533048d00c619a893d0352085401889571356078414780f3094a13c46084031870e04ac018838d01123d2c16585b5179e105c1d98e5281ff13c428c4089871a00c41c3812b133216d47a58ce9082e02c41d98c8705b21a7c07f89f70112072452340c781e60e0c49e405b86d224aa018c21502560e1c018805b0e62112c1d48177006e16d42d381d1018e291202dc12b00620e1c398844b02ee097456883a900b616d45258f5d06de0a1402280f702c207440c5867b19010976095838706e608540d48329053609741c7810485370ca410f80f505360a446d0425d84ba208c495438f830a05941f4819286e7112c02d8372871b04ac1c381a915a20d3a12ec25d155a3f244ae4387870e01ea085c10b13550e2e2788b6487132ab441a8fc313410e1e4c7804f006204ac0d48143070b208c4d0438383c225bc4d586af26d506a6079813b13be00c409581e1127a25bc35788351052215448181a913550c7e18f88348353228c28484bb155612546e09355012e06a21bcc9fb15590c7e357895a84bb1abc5b142298286263a018c33501e627240188215039a078418f83791279085610a812a8333030c4cc4031806207ac12e8229133a07347e48198845300c4095822913bd0dfe45a875109ea1b7a12ec03103d624bc00e8aad106a1abc09d8960806300c40f0409181860152018c091006204ac4ef801d155a20d454a8ad106fe04ec65885f704b90dfe09589df0062009c061895a806300c4048c1cd155a20d45398a9513560c7c49e86e310c61f9a018c12b13be16d445180c30ae2) (q (ReplayFast.packedGroup 6 0x80c0178adf01460074556883315ea157c4df406980d2012c4ef8203264220d454a80b901ae01f206acc3301aa2b7a06bc001040600bc6198adf01aa131c04240d58002026459590508173426c01884eb138625dc2b289bc80d301a44c7402b8056270a03ec98d1326002c4c5407387564e9c56f40698002012c4ef820300ea17bc9bf81290626284441a8a95213613c405c404b8096013a032c0650071012e4c7807d00d2012c03989df0406050c194896512f6268455683511f7903364ac8beb128101a64c789df00e6012c03e80690406050c4bd894d13422cfc2528fc880d31c64034898e80fb012c4ef8203003a01f455640bf93be080c4df89a1037a02fa065ce77134102e64b9899d09d61e42044c001061240bc0d58cca80d3000426284790b960c240f98a4b24b603a47648069067615fa03ec835152a02fa025c00100e6277c10186a3078a0c540448965131e02e406a855103ce050c19488f9122e25344d08293014e1f9c3b887ad0fbe3abc16388a7009607943bf80cb019a01f40b540d580e6263c05c89df040623e44df84b5035102e60008037005d022603989df0112263c1018143134213c457e408993be080c4df80891421028649f81d312c101ce4ef86cd1d9e01cc05080d51ee6263c4b2897b06a202e466b40d580e6277c3668ecf12ca25ec7f18a1081a72e8c11840c7800202648178e33047e3e8a050c0011d9e277c10180811ee6263c4b2897b137e0d4466b84af096a268423388f881033b3c50881df106a13ac54a897707822582039c00113be1b3476782030d4602040398f73131e01d42a9896513422534149815680e700044ef86cd1d9e080c3518965018e079c4a682930fce20d44c7807316e502064ef86cd0406272c4eb80811ee6263c05083e7137e2d8468f40818002277c36689cb12ca3b3c1018081122e031c37481e7129a0a4c26d8166818f26fc27581de8103277c4b286a3010202844a68beb16e50286000801d0dd20f9c1e3409d800e258c048c10906d502060008adf0756079c38d855315e6062c20c80d701c501fe00084f1231a3c12039c02f09b5019600083051a7a4c5202dc06500b601cc019c001081616440194073800214249d64065800214240be837d0136006e0988bb70035016e3c180008093000418291fd202100e62e5803704a2008c06a80010b960c1426b403780020c142e5862c806b0004182803f06fa45fc8ff92fc8067024c43740298526486a013c001096e2932010c001035a068c6eb8a4c800f0a54000c021000206140138033000e0b3a013c001004219241a680f3040600dc0c98185004e08ac14783230c85009e01080f30da200d401080f30406001c113864900020d3413081850066041414886af0f7e04fc01b81931b4e13c404088491086009c3d187b500fe03bc7a5827304ea36a41e880290aa205a2014c0210326061432481050d5e1fdc3df80f30406001c113800104c21b3413781af039a00a201bc021006a110c0194035804203cc00382270c9200041308185006605643038a231096204401a86cd049a17ac3208d92806b00843248001030a05641308007014100861e48035006e07ec0108e350491008601a803703f6000417a800710aa20fc3a4883315ea20d453982e303e208d401081e104060b745c08073020209d409b80390da203d201cc855107e1d241a58291027e0f447938168806f00d400082f500420244019403580020bd43518007006e0d8401c8049006a016c0328835155a033c14786cd26ba37fc660406584062a5488888070d9a268a02dc163135500d601a811e80930124368800105ea00840cc80328093000417a80210066030c01c80070092016c41a825501a608a201cc0370072019404e86d1021502760328039006e0d8400082f50066001c10a81e301fe27ec41a813c80e73d2c01940658066000417a802101860194033c6d113310196024800105ea008401980c3000e016c41a8f4b04a9016e01b8a950d5e44444b786cd12cd012600082f5004200cc0618066807300e4101813b00020bd406340398066000417a8021000e030c01c8f4b045900e600082f50276080c50888350d5e25ba01bc00105ea0084019800712fe25c40618973006e08c442a8835152a26145df86cd12f900de00088c2806700cc03d4035934a39841c54033809e277c000893305ea1b4401c4019938217ec4e14001800e006402d8049000200d401b8f8304e615ac01940018032029401b86d10032001c0328037006a030c0c9826f0c9248dc0004065803209bc00382270c9205641a9803680b700640c28649000e00dc101803500b61b3438e81af03ba1b44082835700ca01cc0c984f10dce21243d18a4f0546064403f8165013a16ec09085970b36113413d409d8032001c01b805b00e6064c0c286cd03ba1924368810506ae06bc10184f10dce21243d182a300fe05942b583230ec501ce00c80350886019600c8649030a00dc01a86d1020a1b340ee824d000e06bc11381591f0209cc03283cb1f060c8c75c4065806e006400380350c921b4408286cd049a089c0c281591f0209cc0ee81af0f1a0c8c0ce8eb880b700dc10180070032089c324826f09d60194126805b0326073459c4065806e00d432a809d003237ec052405b806a0064221809c806f006407940358032) (ReplayFast.packedGroup 6 0x5401c801b0162034e5568835152a0282058c6a30996033c058816a803700040148479002a00e4025816500a613140b185f701a618e40bd80950a1e176c66b83490035034e06980e482c717dc30b81630002187404a817b0c2e17dc1de801f0c0a143c2a0853d0afe1a340e7918b01a62c5466b40d3899605ac0b38ba2810f3dbc0be406d952a3b3c04380d3211d014e00a804b00da007c014801502ca204c025803908f216fc262805302e23b3c0b1816882e3496c00041699d9e0394265817102d6139c230851081cb3b3c0ba4053800200a4262801f002a0594409804b007211e42df81771496370402281ab02d2014c27380e502fb2ab441a8a73152a1214371909f12b9039635184cb019e05ac1498dff0f21014e000817b011615dc0be82890d2e193c5da805301ca0aa4098417d80ba016426a416982d218120bbcecf02ee058e7b7816282ef3b3c348817102eb317c66b4171803e132c06781690aee05d4327869704d2351c0b5c4a512b905a62a0853d0c9e3da400241658052017c03740f9846213c4997406f802a012c036c329155a20cc513803903ed012e0008039002a00a400f80c3009603e4036828302ca008c166806f080a1f240cb41658002056c120824316a9056e0008dd702b60112036c01f0052005401c804b01f2030c76785bf00da053623c85bf0186059434b864f029a05a4273816282d3000401381a702d22d520a6c00102ea12dc6eb815b0aee01140a688d302d30d2437081679092275455b852e82cb000404c91c71f4503e600084790b7e03e443b8403047608e419340f9800212dc8d2861c8097007c01480c3002a00e402580f8824b049401340f99d9e1a8c4ab896f130a02c6149935a8097000423c85bf0c8e312c01380931bae471c7af887680730004014801f0b7e00e40588329155a20d4539804b15a2496c525841719d2011421883550d22150407c404b802a007c014803901620ca402540b18002007c01485bf098a0c2420b8bcf02ea02c404580e482c711840ef4039811a16fc01c806d804601b20a3c4b708f2389c0a3857f02e21352046c609000100e600080c30b7e023401c4015803e486400a415d87363bb200ac001003e00a400a802f0e62011c1948aad106a29cc54a815d02c617dc36f84e71ede00042df925b149601140be8731008e199432f864f000a09fc1b84163800216fc92d8a4b008a04cc8f1817d0e62011c3f68dc103560ab4029813109ce14320aec001003e00a400a802f0e62011c1948aad106a2a540ae8ecf0e3e335c273834902c6008c0b28f6f0cc905962df864f0fda325c141827f050a0114002844d1971058e0008b0d0d1e45ba0aec731008e191c15280130bee02867b786de808f000402385f117e50056014801f002a0004182860a802b1cc400a80470b860ca44098ecf19ae0d2400085bf060a2f3c2e188610566147c8c58516810f00044b3890912c616c47a94029803e00a410186cd010e00740a883b71d9d021e05080290d9a080c00f80c31d9e021a0a8caad01e32a5c04240a1800200a4078802f04061a8c00e8aad106a20cc57a861b10ba0282078c007003e00a410185bf002e02cc043c087017702ec6588976816700043258adf116e05449594029805200748168aac805300a400f80c3003a012e5568835152a204c767905712dd00e604c8309179e2242014c001003e00a401c80b3041900e60258f4b0071012e00085c304a216fc1828bcf142e008c29584e08053000400f85bf018600a4017801d155a20d44198a95101e289c4b789030096029c1498eed01e23b3c4f386e1067217b2078caad1066289c3518a2b1889012e00f89570053000406185bf003a00a41a4813319ae11d42fb8ecf0c8e4e92014c0010b8616fc5e780c3142e410c67481b70472060a00fc04f131e00a44ef8203003e0ca4556883514e63d3401489a0803f0004025801f01e200a44ef820326fe1ef441a8a95134213c48b3413f934a39847e1401f803e00a44ef820306520e22090c0010e3a0c141d58c3315be00d402b8f4511c22c040d884a7080e098c7bc8708803f277c00f808f131d03c6014804b13be080c0948121142220d454a909b09e208c44ae899f0aca269204bc85d1289023e000802f00ea0c72014c98f027e012c014801f011e10240788097106a2a54682800109ce375c6e190f48287000425d80991c66124c14c840e827f012c0148129142220d454a89d912ca272c2b2897a827b23b42b288f6825b000418381c28257000438e803511c2010c0264029931e00044ef804b003e0484095802f011e12dc01180290b563932014c9df003e048402580290257000438e803511c2010c026898e81d7000425d8099063605fc07585471a250486025812913be007c090802992ca00a44a64121800204a438e830507561b3402b83fb069201a65088a9720f5007e02789bf13be080c27580690096007c41a8a950d0d042e39e899081e3012c4ec4069937e007c41a89df0216277c101806900962a54658801d155a20cc57a811f0c1a03c208fc41d12a233c447e410b8002080c56f80a3003a2ab44198af5037103fe54a82d281b7000456f80a3137e02fe0dc820280d3013c4c780db00d202fc077c001013212fc72e40e99cee2692071c001063647f406ed14f15bd036e4c7800113be)))) (q (q (ReplayFast.packedGroup 6 0xf2c066cecf03be13ac0d0409d80de012c006801f01621b2404e8b73106a2b1476780cc810f0d2404390c6819b1b2489b40b1800217c40bc40af88320002054cecf152a0052053d02914210016000873106360fc40bf827f050a197c1fe8005029e15040708343012a455a050d12d02a10276000801d0dd20f1a043c0010d92410c042c19113223cfc4c640819d9e1c7c370811b12c6458404e40718aca267a029c053155901be006899880db00042f890411642106432b8043085e17d4383821b205e04b202eccdb130d014e41a8a7306a9012e00686cd133100ee00085c1087d00e627881c88057103c1a24023801a256a00ac6e100270f7c4ad400d803e004c00680150186008c101815300561ef441a8a9521ea13c411889a312ba417c4d2402b8002007c00a80230406030c00686a305ca1dec9bf85f70742335c5568349106a03342cf8a73152a2e8c03c835d12b9008e00f80150186004c006802b0f7a008c01c402b8002008c00a8013001a007c9bf83a100722ab2011c01f002a030c009800d054a008c3de8835152a3dbc4d5817d09961e240b5402380020a9400f8015018600349bf83a1010d0056009800d002a080c011802b09a213c40148a97213500ae011804b00563b3c00a82030026003403481df066213c401d82308047012c0158ecf0026003401184110d5a1622011c001009600ac00f8015002600342e3854f0046080425b8835152a426c2738a4d18961904186404b800200ac00a82030026003400f81f50a52284403488350692012c1848e3300d9012e0008013001a00ac767801503ea284441a8a95233a20cc57a883b103e080c0ef84f5003e01a408d8c6b0a521a8c0258ba306b204f4485837f0ea612b433c404b8002004c006802b1d9e00540fa8a11106a2a548ce883b103e007c10180810aa214a44ac935f121100ee4ae810f134900ae3668015802600340158015005200e641a8a95053900ae0068013002a00a441a8a950072426a014caad1422129426840158002003400a80130052153c2088589142220d454a89ed0c0e1b84198896f021e2612014c00d002a004c1008833144e07da00ac0150052004c006801f0f1a10445088835152a3dbc84d40298026003400f878d0822284441a8a95053a007c009800d0f1a10445088835152a426c27380150172009c0e884b71076207c138802913da16a432091310cd6499c735402980264a2a00dd0ef00010056009800d003e1e342088a11106a2a54152829c801b000400d801f0026005406185b9046e00a401783a11a2e080c3518aad106a20ec4198a95103e2bd40158cd70dbe13dc27884f512ba269447889a3121e0d64158837f0b661d4c006402b800217dc33085968053001c0008017060a0eac7cf8ed71f4a080c3de8835152a1b8404283490e3a0fea00dc001003e004c00a801b005e00a41948203155a20d454a86cd0e3e13c4268894510e20a4c4ae40298002001c00f8013002a006c0178203078a1a8c0148411142220d45628a9500561b3420180690e3e088c27b84f5218e0daa018c56111ed00ae508883315ea289c41a8a950062047c6d880d10056077c65884f7129223d43a9829302b900ae01586070fdd00a6000801f002a006c011840300861062011c20300261a8c00e8aad106a20cc54a861b10ba00c200dc0010a5230cc0e8830523922b7a00ac001003e006c2fb8023002a030c014802f007500a6000801f002a030c011801b0bee004c464802900770e84069402980024c2c11b85b9018644f43de8b25106a108454a8084802b0004011801b0bee005401780290652034a014c001002a00bc011801b0026007c2f8805c802b007c009801b004617dc3c6841103be13c44d580150075008e000801b0bee004c00f8029054a05bc11b8023005e0ca45568cd7106a20ec4198a95103e289c36f811b068215444b7892113ce27b44d5895706b216cc28182930ea602a419580d8804700040b782370b720be42fb830511922f3c47087bd106a2a5437083491e0a1e4c86680231972147a014c01b0026007c06182a502dd006e029801b1356200c4ab401b8002007c182804b003e004c014805300360ca45568835158a3b3c3c682f313aa248409a89e680a700a400f80c3002604ba014c01b00260a94014832900a627b449089ab0b6639da029c00100262ab441a8a95003e08dc4f69289014100a615280290036004c00f80c300a601762088a1110662bd45138835152a1a8c4b789d513da240c4ab815501a2029c1498cf109ee3abc1628db10aa9014e00f8053000212dc2e384190a3610142398a4d004211440e285f31895014e00983408053000400f801b060a1e3401d82a50052012e2dc8507273100a60098411005227b201dc001003e1e3418280c306663cc200dc0010026007c017831b00ea31cc10580150076014c2088ecf0036012a029c0010b724e649cf859680970004017801f0636082c009807508223b3c0ef84e7015e0d0201dc05d003e004c89880710f7a37ec2d58835054a04fc014d28900373dbc0ef401580020c6c639807501863d5c817841106920dec62885d700d1004e000801f0b7e00a423c801500361b343258719041208740da80130d3614a407392f5007608f47d983bb028a2c7c1ea401b803601ba01ccf6f0549006e02985f70096) (q (ReplayFast.packedGroup 6 0xb6c03680cd01da344c073800102fe2e72076c0011eae3c541bd815b068101b6006806d01da449a036c9df0f1a0154000806d019a277c17280ed06521e34312883514e62b141e58d2706aa0a92076c00100ea2662036c00113be3f3c17280e7019a003416d80e11a7a106403681c30086146c15090cd009a07e415a903307960d240c8831101d7211469640e7819a0d02070c5470001033600680cd01c202aa072cf7b0e3d03864cc8001019a0034017912681bf0404176824881b31934235869681a7092417781fc819b277c00680cd030200042e08fb91f6a31ec0a78ddc819f27ec69688351f86261a066c9df001a1e5413c805c8117022c00040c182020c0c0fe40b5819e0ba426540ad846a0ba412440ab815a2612054d0f3122d027625284cb010f0bfc4874085846a0bfc080408181524d1a037d2f312f5001600086e904fe0a140378691000a46fc1a1406f8a7a0aba02ec9210606240a02dc94505de23c2023c8f90606245a018c00100ea263a00fc94905de23d200cc913060623d200acf83007900360068055002a003401880f5003e054c061825903f60b8c90c80190002001c1018aad10662bd441a8a7303e22e0441f87491076207c1728017008e040411a85b304ea04dc05a811109de1d743e58218806300340c7805b03e2285441a80f5003e0054018825f0491016e00680f5003e005401882490526015435187e7106a2ab418b84ad01ce07f2018c03100a9011e7c18046806300040c7852902023a9c0188834808f00041018adf007a028c0dc81ea8063001c0008ac50a520a3400b8583031d00669918248802b00340f040138e62011a006c019001a01bc101805b00260de441a8a9500b21b340dd40138002016c009800d003e00c402e801480a30144000407f85620caa02ec0070002016c00f806f0026003435185f7002e1dec36690b9045a12041498e3e80b7007c03783b70025016607c86de802b003400c801480a302645db93548063212455b8a11155a08b44ff83a080330064018800d06f220d454a806f04061b340dd805c806700042dd8882804720d454a8a731356369c1a4807e8033000400c801f006617dc006803100262f7c116805907422dcc41a8a9503be1b842738349004601e47174023800200340188013003e2f7c116805100320164011803d07422dcc41a8a95006617dc37081df09ee13d402d883d0eea20cc5138551078a1a8c4a1895b06b20a4c3ab877f05ae158202dc00d11dd008e00080330bee004c00c8059003e0e84006803117be08b45b98833144e20d454a80510d46077c37084f709ea016c01183590101016e00083051a7a18841a740338002016c00680310026007c5ef822d003201641d08b73106a2a540ef86e109ce0d24037803d010a2edc0198e56810b000438e809b234e021420585e7091a16440228a0f05660f741f98543048a096c35b4085919a000201ec0010e3a00f2040c7531206255c1cd8bc080b7000400380130032016400f83a1001a00c45ef822d16e620d4351806f0d9a005c240885d21710166000831b097620ba028c00d00a100ce0008499092a16445244019800200340188013003e2f7c1168a11106a2a54040805b0002020400680310026007c5ef822d142220d454a80590002001c04e8081001a00c4009801f17be08b4508883d0ff620cc513883b0e8a20d454a83c50b021a8c00b86cd217200642758a6b069208bc06080330356099c1d0895b06b60a4c3aa833f0f0a067c299808480670004018801f001a004c5ef809d0d9a08b45088835152a020400c80870066028424b80ab04210306306860313c1021611787590f3a156404288a913223abc06085fb03da246a055c10b015502860498000813b00c41a040878002004c00f8bdf0b2e469c0d5837d01363c1472b40858aae350c4c940818062080c1a040318002007c00680130b6a00c48f8804b133100c6000801f001a004c56885b502e2228c0188133008a026c5db804b069d016e2fb80599962262a025c00100b216d438d84e30166012a024c0591a2616d416f804880b300042da88828097075402c85d50e9e1782018c001114604cc2da8171008a026c5db805b0a2a0ad424a831b0421004e009800d0796021a009c013001a1b24018804b0109004e018804b1d9e0034040801313f6335a043c03100960034042ca11015220d2040c001003e01bc78c803100963b3c006801319ae1284076403180020034025806f006202041e5809d0406021c1828084813b000410183cb063202160008ecf00d2077c1a484f10566269409c899e81030004018806f0406012c767800d003e037c364808103ce008c4fd8b73106a2b145398a95013a13c424486e700f20d2404282b8813b267c4878c891289021e00686c900de080c0258ecf0d4628440ef895b106a13c404b40819d9e028201ec305075630cc1458cc68063003404e83cb009600f407583c716e620d45628a9500620f143518069010e020201ec00d013a0f2c037820300960332018c001001a02741e583c500de080c025801f03b60c64069855101d63e0c20c83c7086a2dcc41a8ac5218a000400683cb00963b3c1e38b73106a2b1441e87751066289c41d881f152a1a8c03481df01020d2408d835905260ad43ab80790efe0b5c01e8f53006100f601e89e081a7) (ReplayFast.packedGroup 6 0x12ec0a192f5252900ae00c8023040602e400e92e2803f003400c8011010a008c366801f013a00ac36480368057003400c8011003e021c01186cd067a2824042820305b6048c2d58f73082e33a41dc869e803f0004006801100461b3419e80191412021410182db0d4602648178e33018e22440d38c51069202ec16a82eb1092007405186510fc203ac679849f05fa3dca008c01f0022003400c83c28023003400c801f015a008c101802b01ea0ec42c486070022038402c8849156e02d469640118002003400c80ad0046080c2f78011006100ae000800d0032007c056802304061a8c366805f1d9e17bc05d884910861f543f08b750046080c006801907d60044351849f057e25245c08944803f000400f8547006a27ec01980550032189441a8a950796008c10180e912b6426c0158230806700d401940378032020201ac001004614a402780010032008c00f80610a5204a42a38203006a34b40748835152a426c02c84f114c900d600f80010a8e008c294811c80571e24038401f8032008c101801f006a00ac2138835152a02e402a4035803e00ce01187f1131d00ae000801f003240bc7198299067600aa00fc001004614a402780010046007410185ef00721b3400c8f0f10921f5429490fe803300040118203001a0b6c00f8033018234ec1d58c33006e006438e81e7002a015c01a840107f60d241bd803f045a057c8fe81d704c61c242b48fa713f603b427890b6807f04ac0904019806e008c00f800d006634ec16d803f0032012c178822d1a5a20cc57a80488033000400682db0046007c01982030182006427580ed203601245fd87de80970034019801f05b6008c69d8037007e03e4061801d00921e6441e80e680930004006801f006600640118d3b15be028c05f403f800230cc38d8c2f00ca00fc7ad804b03ad00fe0008c331a7a238431c88a308161a8201bc0010046007c00680331a760eac06082db007e1b2401b871d0d9a079c02b833d07f60d241e380ea807f0004011801f001a00cc69d83ab01820b6c01b871d0d9a079c02b833d082210041fd812706920dec075804d065100de006801f0066008c69d80c10032000410184eb15be028c366871f10921f840dc40338002007c0118203001a00cc01f80df15be0c7405181eb03721e6441e8055020200dc07781f10b660af201fc001003e00340668001000e016c019801f0046080c18e801d009200fc1168031002e057c071403f800200cc01f802318e62b7c20380631f3637ea031c049003e018c036cfad13b1018e000801f00460c74019801d0406016c01c800d05b600c485b85f706924c243c940498002007c011831d0066016c01b8049131d016e0008033003e008c00682db013203bc7d0914701ba0002019c001003e008c101800d00b6037c56f831d0066028c0f581fb05c613a45f781b880b7000400f8023001a016c18e808f228d016e000805b003e008c101800d00c600bc02086c9225a39da031c0010046016c00f801d00c6025c08a8835152a035a031c023003a016c00f8203001a1b3419e8063016616ac0184063803a008c101801f1ee600c202dc001003e008c019802f228e0032019c0d50001007e006806d00fa007c0198256803f008c101800d00da01f4069801f00b613c48388063220a0ca461540638046024c38e800d00fa01b4031825681270004006807d00da41c4011820301a6007c02d84f1203630ac88286cd0e360a1c767871f006221242d587d504ae0d740bc864b00f20a0c65e84e480fb000403a8055000201d4011801f00fa024c0678202816313c46294093800206c403a85ab148901f6000807500aa000403a807d0796007c011800d05b6024c04b86cd13f60a8406d80010e3a45a466982b2812f008c101912d0072264c615898c8127000403a807d0796007c036802304061a8c4ad89fb1a5a20d404b84f10d9a0e4203ec00100ea052c011403181e234b200fc00100da003400f85d113fe095a00fc00100da008c00682db006202c403e80d3220a41c430385ad003e10640218403078e01ca03ec001004600c4058807501c201541e5801d1a5a20d454a802300fa080a00fc00d01a6008c101801f003a13ac615403180da0034018825680e700040758f3b160501b60008023001a0b6c56f806d00e648d40118f83009e000403680730652008c7c1855302520eac6968835152a03fc38e86cd00ae41ec1a4861880e70004011800d05b60eac6238073012646ca039c0231f06013c000802300da003416d8d3d00023e0c2a981290832010c1d580730e3a01343668057078e0a8430c80db869203aa039c129003a34b44198af501b501b60008023001a0b6c0394023801a008c0368180810f021c4b940c592fe0bfc48d406d80da031207ac3b109a616b499d40c5801a008c055406d8002008c06289de80bb47fc1608299081a1672011c00d00da008c02e40ed921e0c0c47840e79f5a34b2011c00100da003401180cd805e451a020d123121d008e0f080f5007e0104076806d019a003416d89df041631cc073817f0206042c087822d00461d9a087c4690b72101c210410b8a1614f4216844e8207040c0a48a9e807f0004470803f227903e647e8303123503d603680cd082203b40f089d5135627b43038e8b024620d4152902681db01b4006805d001a))) (q (q (ReplayFast.packedGroup 6 0x7a003c01b000e076c0018023005a23e44e584ad00e5008e00180b720c6077c41a8ac5152a1b8408d89cb22c2007e08480830b09006e0068041005e026405d80850145005e64f805e800f00d476740038006001600686d103c1000e002801f0022000c2d580070072005c00d8081021a20d454a813f0dbe16cc103401b802e00e400380030022001400f84d101ea13c450e8028802f000c2d58051017e007c002800d0046006c00b80ab01223d2c2248593084208b201cc007000616ac00880bf000a007c00685f7002e010c04081190b2a165c086822d080e00fc01c883500de022c022813f02f603ec2d981311956243a021c01f05421b349454017800616ac02880bf003e0014006801b1e96005c2ca84070459006e011841104fa0f2a003c003017e007c070841101de08b2001c011017e15440028003000e006c062812312e6251483b883510762a5440f86e10692010c4cf80b326be243a021c011000a000c00d812312e6001c4a282e903be13dc06280d120ee20d454a86e106c61d543c2883b103e2b1405f8551008613745e14043a0ee20d454a86e106c62b14174887b2435006e0038003017e00140708a0903be139c00d40078006004400686d1015a048c4d540038022014405f8005003e00342fb806b0bf618343078007017a021c5048a11106a2a54001804b0d9a268c9ae81ff0085012e0028a090022183c30689ab1ede1294021c04b1b4d000e02c8003008600fc03a40038006375c058400780a2007c006800707c901ae00f800d0da227b2028c1bf018e032403680c1017e00140068059097601ac04d8a0903be139c0288493081601ba035c0c900da030400280ad14124c8441a8a950dc20d2405a819100d503260df80bf01c2031e03680c102462682036c01f00da04a2062c01f1cc203a2060c00d018217ec40c40c1803e2762056c0c7017d01b64c780ad00d902f6006801f0daa0a82025c0bd0fa6045c3aa8769009502fe00686d1003e00140f440019e7a000205dd00f000102e60c48000802f1aa40004007800e005a05acb55000102ce9a6800081630efc00040ada6fe0002055ced7000102a652680008147084c000409d8bba0002001c0030001026e1d280008133032400040979e0a000204ac5290001024e29080008123495c000408fa0860002044c5f10001021e3bd8000810b37b40004083800e066a040d2ed000101f6003836a80ef40cc0004075a1020002038cf5b000101be76d800080cb34f4000406399420002030ca750001017e3b2800080bb0c14000405b8136000202cc0990001015e155800080ab0ae4000404f856a0002025c007010501261ba800080830db4000403f8366000201cc1ab000100de0d880008067068c000402f86320002016c3070001008e1848000803f007c368800c803f266400f800d13be000401185cb26fe05c45258edb008a02545db80fb031a3db40168c81065e01da016c0011db6320c64040238002292c354401f83c2266400f8011005a1184011402d93be000404c801f000a00b4504802f0036375c7af88131d9e0532016c011005e007c006802d00663dcc08e80ca806700048178e33047e0ddc0ad402d805a0002017c01f000a00344ea852f139220d43f1876b027500b62df841707664bda00fc1e11332017c00f4023816226aa00fc999000200440028467003e26ac1e980ab1f9200b200fc3b513bd006641a8ac5226d00265568a970e3d0016000800d06da0c6c1858001001a0064368801f000a206c01140058002003400280190da2007c1128009004700bc02a401f80020064006801f103600bc4cc401f8002001400c800d221a0894004802f228e264c4c6914102a90026000831b06da0e7c54d823307f605cc12980090f250066000807500aa00040028075001a4434654801113f613c41e58b42800b003436881e10002003401986d1003244341b680371a261b24011801f10360fc40208e77000900de000800d00661b44886802f0b86206c7b9801d005604ea01ac6d5001900ce000800d00ea019a00fd12d0061006600c8055000200bc2e1804e8033000400680190da2443400f86c9004600c6008802b9cee26aa011c001001a44344fd401f8002003400c910d078a00bc2e1881b1ee6007436a8007142220d45628a95001a0cdc767871f19ae40848b0811b01210066000800d221a0c6c1b680750e2601548968aad106a2a548a080e5131d004609d800d801a00640088141000200340088019004602dc29d852900dd004600380190046080c006801f14120214018808709e2027401980c500223eb400b8b3500b10046000800d003e006401882db0046004404e8203010a021c27890b700560d2433840338046004401983b7131d00ce0068019003e282401182db006633a43404033801a006400f80a88063001c000800d0032007c0428a090022008c16d808901de20bc8178e33002e344c25081b306920704075816d0896061a00fc001003200449bf800d003e0f0a015c0010046080c278800d05b642dc6968349106a0aec5399298803f000400c801103624dfc4ff805c8023000400c8023040600340088a09010a007c015808709e2426c4248ab7013a0452015c0010022007c208800d00322824042802305b602648178e331122069c628833b03823e74175917f0056) (ReplayFast.packedGroup 5 0x3c00d800d15a2001c2d581711496105c0378045076603dc5e781608027003400d800f0186019a007c00d0da200042308006801314ec00f4001801a1b440008009001a00dc00d808700c2113403a807900060e840318f4b25d620d4539813b06ba26aa004c00d006e006c0438061089a01d400180c3004a02e2000c001000e130c4ea4001801a1b44006800900c6006c04380031e960e84975883514e600dc3158075000200a44d54009801a1b4400d8003001e0ca400b8011005600740468971130e004c2788301001100760018329016e3dbc0044017801a00bc0078ca90082000c1948011006a3b3c8c88079009d003e0018017001e00744b8802b00260c041e38008803b003c00b801b0006003404680b700560024250801d004e008c6eb802100aa02840e282168047009c00d800d015200cc0e28022804f005c00d8003001a01bc024840504d6146c01084930e6e049402b81c50d0a4bea007c011133213ac27380170036000c006802b139211e401381250066071432680fd042e051c33b87b3001e0112015cf7b0035005e00d803b002d00a600183291ce9007e5568835001a3f0c09d401b82260032003c00d0da2001c0f04019801a0104001805d012e01c404f40078032277c003801100060e84015401993be06640034013800623ba000c0370b9a00042cc8639001f016c03a4007801a1b440f0800d0da2000c00c80070006003419b80351d9e004400d8013078a003c69d8a1103be01a44ea883509ee13d403e8ac5152a0422009c01b002200d476780070006003419b86a30a7628440ef8069106a20ec41984f709ea2b1440f8af500260d8c3a989211206279c4f68be7095a01fa007c003001a010402e808f073e2b645b7800e8037004401a8ecf000e000c0ed802d003e02dc10081df106a2b1454a801a803f00d476781db0022000c006802f010a019400f804d005100b6001802d025a028403b804f069203ac25080210039007e00383408027242c4bc801f12f9001e01a80130006001c29d80a68053401441a8ac5152a1c7c00dc01b13a9008e02a821700b60132003c0350006001c8149004800f00d47678013000e000c0469063106a2b146914019865200346548e770275004e0018013065200c2009c007006a3b3c0118013000600648024023800e00d400b8ecf078a003419b801d1a5a03ac41a8ac5152a1c7c08d8011196213d449089d51382007e0ca807c802f003402080030b8202640578085050e022406c809d05861cc400b8160800f001c01a8ecf1396007c3139320803f000c0234007800e277c1018003003e0ca473b401f800e268200dc4f709ea)) (q (ReplayFast.packedGroup 3 0xc8c368800c802b000400b8159020e00440008003000e002c13081590aca0e02005c001002e05640058849100a160c000800f0339002e00780010022000c0048007000a0564005826f002a1b440ce83db0646000400b8eb902b1005e0098003001e00040d740138d9a001a008c00f0002089a007c001000a03cc32582c8801b0004001810507b637fc1e0400980021a9a003c00101e50016000807a80071924000c0050036000c000800f0742001c00480030002003c00d8013003234ec0088007801a004c000876f000d00461d0801e801b003436880170022004c00180011a76006c00783a100a5005e00686d11332) (ReplayFast.packedGroup 2 0x4052800f0002067400386d1002e001400080030012002c0618105001a0f6c0c9832302ad003600b80030026001c007800500120004008800d0016030c0c984f1012609cc6498261007a0a9a006c005111a002e0078013000e0004002800b04c2005420883cb012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477944 : (runProg 6 (evenMask 217) (s2477944,get4 s2477944 0) p2477944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h63 h64 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477944 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1638,Z2760⟩,⟨⟨Z440,Z3946,Z440,Z440⟩,Z1200,Z2063,Z2892⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1394,Z2345,(R u125 Z3251 125)⟩,⟨⟨Z786,Z4099,Z786,Z786⟩,Z1522,Z2541,Z3475⟩⟩,⟨⟨⟨Z187,Z3830,Z187,Z187⟩,(R Z1055 u69 69),(R Z1846 u99 99),Z2785⟩,⟨⟨Z472,Z3979,Z472,Z472⟩,(R Z1291 u58 58),Z2223,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u61 61)⟩,⟨⟨(R u70 Z667 70),(R Z4047 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1416,Z2369,Z3302⟩,⟨⟨Z872,(R Z4117 u51 51),Z872,Z872⟩,Z1562,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3866,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2806⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,Z1333,Z2265,(R Z3103 u123 123)⟩,⟨⟨(R u71 Z714 71),Z4064,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1442,Z2412,Z3331⟩,⟨⟨Z925,Z4142,Z925,Z925⟩,Z1584,Z2680,Z3616⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),Z2025,Z2854⟩,⟨⟨Z574,(R Z4013 u63 63),Z574,Z574⟩,Z1378,(R u125 Z2316 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z752,Z4082,Z752,Z752⟩,Z1494,Z2464,Z3385⟩,⟨⟨Z958,Z4158,Z958,Z958⟩,Z1621,Z2696,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3782,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,Z1733,Z2765⟩,⟨⟨Z448,Z3954,Z448,Z448⟩,Z1210,(R (R (R Z2141 u34 34) u41 41) u58 58),Z2896⟩,⟨⟨(R Z631 u69 69),Z4034,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1404,Z2356,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z821 65),(R Z4104 u36 36),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3498⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3835,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),(R Z1850 u99 99),Z2790⟩,⟨⟨(R u43 Z493 43),Z3983,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1306,(R u43 Z2229 43),Z3052⟩,⟨⟨(R u70 Z674 70),(R Z4051 u36 36),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1420,Z2377,Z3306⟩,⟨⟨Z878,Z4121,Z878,Z878⟩,Z1566,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3876,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2834⟩,⟨⟨Z550,Z4001,Z550,Z550⟩,Z1347,Z2269,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z723 71),Z4069,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R Z2430 u107 107),Z3339⟩,⟨⟨Z931,(R Z4146 u63 63),Z931,Z931⟩,Z1608,Z2684,Z3674⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z2039,Z2859⟩,⟨⟨Z578,Z4017,Z578,Z578⟩,Z1382,Z2330,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z761,Z4086,Z761,Z761⟩,Z1500,Z2468,Z3415⟩,⟨⟨Z973,Z4162,Z973,Z973⟩,Z1625,Z2700,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1013,(R Z1743 u97 97),Z2770⟩,⟨⟨Z454,Z3964,Z454,Z454⟩,(R u57 Z1223 57),(R (R Z2164 u105 105) u122 122),Z2904⟩,⟨⟨(R u6 Z644 6),Z4039,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1408,Z2360,Z3294⟩,⟨⟨Z845,(R Z4108 u36 36),Z845,Z845⟩,Z1535,Z2583,Z3512⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3854,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,Z1079,(R (R Z1901 u69 69) u97 97),Z2794⟩,⟨⟨Z506,Z3987,Z506,Z506⟩,(R Z1316 u89 89),Z2236,(R Z3076 u58 58)⟩,⟨⟨Z682,Z4056,Z682,Z682⟩,Z1425,Z2382,Z3310⟩,⟨⟨Z886,(R Z4134 u51 51),Z886,Z886⟩,Z1571,Z2662,Z3578⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),Z1952,Z2840⟩,⟨⟨Z554,Z4005,Z554,Z554⟩,(R (R Z1370 u89 89) u123 123),(R Z2273 u107 107),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u71 Z730 71),Z4073,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2435,Z3372⟩,⟨⟨Z939,Z4150,Z939,Z939⟩,(R Z1613 u64 64),Z2688,Z3707⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3930,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1176,Z2045,(R Z2883 u64 64)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4021,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1386,Z2335,Z3198⟩,⟨⟨Z769,(R Z4090 u36 36),Z769,Z769⟩,Z1510,Z2475,Z3433⟩,⟨⟨Z977,(R Z4166 u63 63),Z977,Z977⟩,Z1629,(R u125 Z2735 125),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1043,Z1837,Z2781⟩,⟨⟨Z463,Z3972,Z463,Z463⟩,Z1274,(R (R Z2168 u105 105) u122 122),Z2909⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,Z2365,Z3298⟩,⟨⟨Z863,(R (R Z4112 u36 36) u63 63),Z863,Z863⟩,Z1540,(R Z2590 u113 113),Z3534⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3861,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u6 Z1921 6),Z2801⟩,⟨⟨(R Z525 u107 107),(R Z3991 u36 36),(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1320 u89 89) u122 122),Z2261,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4060,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,(R u43 Z2395 43),Z3315⟩,⟨⟨Z896,Z4138,Z896,Z896⟩,Z1579,Z2676,Z3602⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3904,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u71 Z2000 71),Z2845⟩,⟨⟨Z563,Z4009,Z563,Z563⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2299 u41 41) u61 61),(R u125 Z3155 125)⟩,⟨⟨Z745,Z4077,Z745,Z745⟩,Z1490,(R Z2458 u64 64),Z3378⟩,⟨⟨Z950,(R Z4154 u51 51),Z950,Z950⟩,Z1617,Z2692,Z3713⟩⟩,⟨⟨⟨Z421,(R Z3938 u63 63),Z421,Z421⟩,Z1187,Z2054,Z2888⟩,⟨⟨Z610,(R Z4026 u51 51),Z610,Z610⟩,Z1390,Z2340,(R u125 Z3239 125)⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,Z1514,Z2484,Z3441⟩,⟨Z981,Z1634,Z2754,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,Z1639,Z2761⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3948,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1202,Z2117,Z2893⟩,⟨⟨(R Z627 u69 69),(R Z4031 u63 63),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2346,(R u125 Z3252 125)⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,Z1523,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3488⟩⟩,⟨⟨⟨Z188,Z3831,Z188,Z188⟩,Z1057,(R Z1847 u99 99),Z2786⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,(R Z1292 u58 58),(R u43 Z2224 43),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R u70 Z668 70),Z4048,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,Z2371,Z3303⟩,⟨⟨Z873,Z4118,Z873,Z873⟩,Z1563,(R (R Z2642 u113 113) u123 123),Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3873,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2810⟩,⟨⟨Z533,Z3998,Z533,Z533⟩,Z1344,Z2266,(R Z3104 u122 122)⟩,⟨⟨(R u71 Z717 71),(R Z4065 u36 36),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1450 u61 61),Z2416,Z3333⟩,⟨⟨Z926,Z4143,Z926,Z926⟩,Z1586,Z2681,Z3617⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3914,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R (R Z2033 u36 36) u39 39),Z2855⟩,⟨⟨Z575,(R Z4014 u63 63),Z575,Z575⟩,Z1379,(R u125 Z2318 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z755,Z4083,Z755,Z755⟩,Z1496,Z2465,Z3386⟩,⟨⟨Z960,Z4159,Z960,Z960⟩,Z1622,Z2697,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3783,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1001,Z1736,Z2766⟩,⟨⟨Z450,(R Z3956 u36 36),Z450,Z450⟩,Z1212,Z2154,Z2898⟩,⟨⟨Z633,Z4035,Z633,Z633⟩,Z1405,Z2357,Z3291⟩,⟨⟨(R u65 Z824 65),(R Z4105 u36 36),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3501⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3837,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),Z1851,Z2791⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3984,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1307,(R u43 Z2230 43),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,Z2379,Z3307⟩,⟨⟨Z880,(R Z4122 u63 63),Z880,Z880⟩,Z1567,Z2647,Z3572⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3877,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1118 7),(R u70 Z1949 70),Z2837⟩,⟨⟨Z551,Z4002,Z551,Z551⟩,Z1353,(R Z2270 u107 107),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z726 71),Z4070,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R Z2431 u107 107),Z3341⟩,⟨⟨Z933,(R Z4147 u51 51),Z933,Z933⟩,(R Z1609 u64 64),Z2685,Z3689⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3924,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1168,Z2040,(R Z2880 u64 64)⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,Z1383,Z2332,(R u125 Z3186 125)⟩,⟨⟨Z763,Z4087,Z763,Z763⟩,Z1502,Z2470,Z3417⟩,⟨⟨Z974,Z4163,Z974,Z974⟩,Z1626,(R (R (R Z2721 u37 37) u49 49) u61 61),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,(R Z1744 u97 97),Z2771⟩,⟨⟨Z457,Z3966,Z457,Z457⟩,(R u57 Z1229 57),(R Z2165 u105 105),Z2906⟩,⟨⟨(R u6 Z647 6),Z4040,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2361,Z3295⟩,⟨⟨Z856,(R Z4109 u36 36),Z856,Z856⟩,Z1536,Z2586,Z3515⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3858,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1086 70),(R (R Z1904 u69 69) u97 97),Z2796⟩,⟨⟨Z512,Z3988,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),Z2239,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z686,(R Z4057 u51 51),Z686,Z686⟩,Z1426,(R u43 Z2383 43),Z3311⟩,⟨⟨Z889,Z4135,Z889,Z889⟩,Z1572,Z2665,Z3579⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3898,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u71 Z1988 71),Z2841⟩,⟨⟨Z556,Z4006,Z556,Z556⟩,(R (R Z1371 u89 89) u123 123),(R Z2274 u107 107),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u71 Z732 71),Z4074,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2444,Z3373⟩,⟨⟨Z942,Z4151,Z942,Z942⟩,Z1614,Z2689,Z3708⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3932,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1178,Z2048,(R Z2884 u64 64)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4023,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1387,Z2336,Z3199⟩,⟨⟨Z771,Z4091,Z771,Z771⟩,Z1511,Z2476,Z3434⟩,⟨⟨Z978,(R Z4167 u63 63),Z978,Z978⟩,Z1630,Z2742,Z3756⟩⟩⟩,⟨⟨⟨⟨Z141,Z3827,Z141,Z141⟩,(R Z1051 u69 69),Z1839,Z2782⟩,⟨⟨Z466,Z3974,Z466,Z466⟩,Z1275,(R Z2169 u122 122),Z2910⟩,⟨⟨(R u6 Z653 6),Z4044,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,Z2366,Z3299⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z4114,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1545,(R (R Z2591 u113 113) u122 122),Z3546⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3862,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u6 Z1925 6),Z2802⟩,⟨⟨(R Z526 u107 107),(R Z3992 u36 36),(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1321 u122 122),Z2262,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4061,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R (R Z2406 u39 39) u63 63),Z3316⟩,⟨⟨Z898,(R Z4139 u63 63),Z898,Z898⟩,Z1581,Z2677,Z3613⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3906,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z2849⟩,⟨⟨Z566,Z4010,Z566,Z566⟩,Z1375,(R (R (R Z2301 u37 37) u41 41) u61 61),Z3158⟩,⟨⟨Z746,(R Z4078 u36 36),Z746,Z746⟩,Z1491,(R Z2460 u64 64),Z3380⟩,⟨⟨Z951,(R Z4155 u51 51),Z951,Z951⟩,Z1618,Z2693,Z3715⟩⟩,⟨⟨⟨Z433,Z3941,Z433,Z433⟩,Z1194,Z2059,Z2889⟩,⟨⟨Z612,Z4027,Z612,Z612⟩,Z1391,Z2341,(R u125 Z3240 125)⟩,⟨⟨Z778,(R Z4096 u51 51),Z778,Z778⟩,Z1518,Z2485,Z3469⟩,⟨Z984,Z1635,Z2755,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,Z1730,Z2762⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3950,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1204,(R (R (R Z2138 u34 34) u41 41) u58 58),Z2894⟩,⟨⟨(R Z628 u69 69),Z4032,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,Z2348,(R u125 Z3253 125)⟩,⟨⟨Z789,(R Z4101 u63 63),Z789,Z789⟩,Z1525,(R (R Z2563 u49 49) u58 58),Z3491⟩⟩,⟨⟨⟨Z189,Z3832,Z189,Z189⟩,(R u6 Z1060 6),(R Z1848 u99 99),Z2787⟩,⟨⟨(R u43 Z481 43),Z3981,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1293 u58 58),(R u43 Z2226 43),(R u57 Z3003 57)⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1418,Z2372,Z3304⟩,⟨⟨Z875,Z4119,Z875,Z875⟩,Z1564,(R (R Z2643 u99 99) u113 113),Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3874,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u70 Z1944 70),(R (R (R Z2832 u39 39) u51 51) u63 63)⟩,⟨⟨Z548,Z3999,Z548,Z548⟩,Z1345,Z2267,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R u71 Z720 71),Z4066,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1451 u61 61),Z2418,Z3335⟩,⟨⟨Z928,Z4144,Z928,Z928⟩,Z1587,Z2682,Z3619⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3916 u36 36),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R (R Z2034 u36 36) u39 39),Z2856⟩,⟨⟨Z576,Z4015,Z576,Z576⟩,Z1380,(R Z2324 u105 105),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z758,(R Z4084 u51 51),Z758,Z758⟩,Z1497,Z2466,Z3390⟩,⟨⟨Z961,Z4160,Z961,Z961⟩,Z1623,Z2698,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3801,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,(R Z1741 u97 97),Z2767⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,Z1213,Z2158,Z2900⟩,⟨⟨(R u6 Z635 6),(R Z4036 u36 36),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,Z2358,Z3292⟩,⟨⟨(R u65 Z830 65),(R Z4106 u36 36),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,Z2579,Z3509⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3840,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),Z1880,Z2792⟩,⟨⟨Z501,Z3985,Z501,Z501⟩,Z1309,(R u43 Z2233 43),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4054,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1422,Z2380,Z3308⟩,⟨⟨Z882,Z4132,Z882,Z882⟩,Z1569,Z2658,Z3574⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3878,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u70 Z1950 70),Z2838⟩,⟨⟨Z552,(R Z4003 u51 51),Z552,Z552⟩,Z1356,(R Z2271 u107 107),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u71 Z727 71),(R Z4071 u51 51),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1483,(R Z2433 u107 107),Z3352⟩,⟨⟨Z935,Z4148,Z935,Z935⟩,(R Z1610 u64 64),Z2686,Z3690⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3926,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1170,Z2042,(R Z2881 u64 64)⟩,⟨⟨Z590,Z4019,Z590,Z590⟩,Z1384,Z2333,(R u125 Z3187 125)⟩,⟨⟨Z766,Z4088,Z766,Z766⟩,Z1508,Z2473,Z3422⟩,⟨⟨Z975,(R Z4164 u63 63),Z975,Z975⟩,Z1627,(R (R (R Z2725 u37 37) u49 49) u61 61),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1027 u5 5) u17 17),Z1745,Z2776⟩,⟨⟨Z459,(R Z3968 u51 51),Z459,Z459⟩,Z1269,(R (R Z2166 u105 105) u122 122),Z2907⟩,⟨⟨(R u6 Z648 6),Z4041,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2362,Z3296⟩,⟨⟨Z858,(R Z4110 u36 36),Z858,Z858⟩,Z1537,(R (R Z2588 u113 113) u122 122),Z3517⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3859,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1089 70),Z1905,Z2797⟩,⟨⟨(R Z522 u107 107),Z3989,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R Z1318 u89 89) u122 122),Z2242,Z3096⟩,⟨⟨(R u7 Z688 7),Z4058,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1427,Z2386,Z3312⟩,⟨⟨Z892,Z4136,Z892,Z892⟩,Z1573,Z2674,Z3589⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3901,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u71 Z1993 71),Z2843⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,(R (R Z1372 u89 89) u123 123),Z2276,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z735,Z4075,Z735,Z735⟩,Z1487,Z2453,Z3375⟩,⟨⟨Z945,(R Z4152 u63 63),Z945,Z945⟩,Z1615,Z2690,Z3710⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3934,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1181,Z2049,(R Z2885 u64 64)⟩,⟨⟨Z607,Z4024,Z607,Z607⟩,Z1388,Z2337,Z3200⟩,⟨⟨Z772,Z4093,Z772,Z772⟩,Z1512,Z2482,Z3437⟩,⟨Z979,Z1632,(R Z2749 u113 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3828,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R Z1053 u69 69),Z1840,Z2783⟩,⟨⟨Z468,Z3976,Z468,Z468⟩,Z1277,(R u43 (R u35 Z2188 35) 43),Z2911⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1414,Z2367,Z3300⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4115,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1546,(R (R Z2592 u113 113) u122 122),Z3550⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3863,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R (R Z1926 u34 34) u37 37),Z2803⟩,⟨⟨Z527,Z3993,Z527,Z527⟩,Z1322,Z2263,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z703 7),(R Z4062 u63 63),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1434,Z2410,Z3320⟩,⟨⟨Z903,Z4140,Z903,Z903⟩,Z1582,Z2678,Z3614⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3908,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R Z2005 u99 99),Z2850⟩,⟨⟨Z567,Z4011,Z567,Z567⟩,Z1376,(R (R (R Z2302 u37 37) u41 41) u61 61),Z3178⟩,⟨⟨Z749,Z4079,Z749,Z749⟩,Z1492,(R Z2461 u64 64),Z3382⟩,⟨⟨Z952,(R Z4156 u51 51),Z952,Z952⟩,Z1619,Z2694,Z3716⟩⟩,⟨⟨⟨Z434,Z3942,Z434,Z434⟩,Z1196,Z2060,Z2890⟩,⟨⟨Z613,Z4028,Z613,Z613⟩,Z1392,Z2342,(R u125 Z3241 125)⟩,⟨⟨Z781,Z4097,Z781,Z781⟩,Z1519,Z2486,Z3470⟩,⟨Z986,Z1636,Z2757,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,Z1731,Z2764⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3952,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1207,(R (R Z2140 u41 41) u58 58),Z2895⟩,⟨⟨(R Z630 u69 69),Z4033,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1403,Z2351,Z3257⟩,⟨⟨Z791,(R Z4102 u36 36),Z791,Z791⟩,Z1526,(R (R Z2564 u34 34) u49 49),Z3495⟩⟩,⟨⟨⟨Z190,Z3833,Z190,Z190⟩,(R u6 Z1069 6),(R Z1849 u99 99),Z2788⟩,⟨⟨(R u43 Z484 43),Z3982,(R u43 Z484 43),(R u43 Z484 43)⟩,(R Z1295 u58 58),(R u43 Z2227 43),(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨(R u70 Z673 70),Z4050,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,Z2374,Z3305⟩,⟨⟨Z876,Z4120,Z876,Z876⟩,Z1565,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3569⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3875,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u70 Z1946 70),Z2833⟩,⟨⟨Z549,Z4000,Z549,Z549⟩,Z1346,Z2268,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1475 u89 89),(R Z2429 u107 107),Z3337⟩,⟨⟨Z929,Z4145,Z929,Z929⟩,Z1590,Z2683,Z3620⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3918,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,Z2038,Z2858⟩,⟨⟨Z577,Z4016,Z577,Z577⟩,Z1381,Z2329,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z760,Z4085,Z760,Z760⟩,Z1499,Z2467,Z3412⟩,⟨⟨Z972,(R Z4161 u63 63),Z972,Z972⟩,Z1624,Z2699,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3803,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,(R Z1742 u97 97),Z2768⟩,⟨⟨Z453,Z3962,Z453,Z453⟩,(R u57 Z1220 57),Z2161,Z2901⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1407,Z2359,Z3293⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R (R Z4107 u36 36) u51 51),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1534,Z2580,Z3510⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3841,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1881,Z2793⟩,⟨⟨Z503,Z3986,Z503,Z503⟩,Z1312,Z2235,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4055,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1423,Z2381,Z3309⟩,⟨⟨Z884,Z4133,Z884,Z884⟩,Z1570,Z2660,Z3575⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3879,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),Z2839⟩,⟨⟨Z553,(R Z4004 u51 51),Z553,Z553⟩,Z1365,(R Z2272 u107 107),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u71 Z729 71),Z4072,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1484,(R Z2434 u107 107),Z3353⟩,⟨⟨Z937,Z4149,Z937,Z937⟩,(R Z1612 u64 64),Z2687,Z3696⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3928 u51 51),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1172,Z2043,Z2882⟩,⟨⟨Z596,(R Z4020 u36 36),Z596,Z596⟩,Z1385,Z2334,(R u125 Z3193 125)⟩,⟨⟨Z768,(R Z4089 u63 63),Z768,Z768⟩,Z1509,Z2474,Z3432⟩,⟨⟨Z976,Z4165,Z976,Z976⟩,Z1628,(R u125 Z2728 125),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,Z1836,Z2780⟩,⟨⟨Z460,Z3970,Z460,Z460⟩,Z1272,(R (R Z2167 u105 105) u122 122),Z2908⟩,⟨⟨(R u6 Z650 6),(R Z4042 u51 51),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1411,Z2363,Z3297⟩,⟨⟨Z860,(R Z4111 u36 36),Z860,Z860⟩,Z1539,(R (R Z2589 u113 113) u122 122),Z3530⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3860,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1091 70),(R u6 Z1920 6),Z2800⟩,⟨⟨(R Z524 u107 107),Z3990,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1319 u89 89) u122 122),Z2260,Z3098⟩,⟨⟨(R u7 Z691 7),Z4059,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,(R u43 Z2389 43),Z3314⟩,⟨⟨Z894,Z4137,Z894,Z894⟩,Z1578,Z2675,Z3591⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3902,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u71 Z1994 71),Z2844⟩,⟨⟨Z560,Z4008,Z560,Z560⟩,(R Z1373 u123 123),(R (R (R Z2297 u37 37) u41 41) u61 61),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z739,(R Z4076 u63 63),Z739,Z739⟩,Z1488,(R Z2456 u64 64),Z3376⟩,⟨⟨Z947,(R Z4153 u51 51),Z947,Z947⟩,Z1616,Z2691,Z3712⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3936,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1184,Z2051,Z2887⟩,⟨⟨Z609,Z4025,Z609,Z609⟩,Z1389,Z2339,(R Z3210 u122 122)⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,Z1513,Z2483,Z3439⟩,⟨Z980,Z1633,Z2753,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3829,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,(R Z1054 u69 69),Z1841,Z2784⟩,⟨⟨Z469,(R Z3978 u63 63),Z469,Z469⟩,Z1281,(R u43 (R Z2193 u41 41) 43),(R u57 Z2922 57)⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1415,Z2368,Z3301⟩,⟨⟨(R (R Z870 u2 2) u17 17),Z4116,(R (R Z870 u2 2) u17 17),(R (R Z870 u2 2) u17 17)⟩,Z1561,Z2627,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3864,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2804⟩,⟨⟨Z528,Z3994,Z528,Z528⟩,Z1325,Z2264,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z4063,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,Z2411,Z3328⟩,⟨⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R Z4141 u51 51),(R (R (R Z921 u3 3) u17 17) u51 51),(R (R (R Z921 u3 3) u17 17) u51 51)⟩,Z1583,Z2679,Z3615⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z2011,Z2853⟩,⟨⟨Z568,Z4012,Z568,Z568⟩,Z1377,(R u125 Z2305 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z751,Z4081,Z751,Z751⟩,Z1493,Z2462,Z3384⟩,⟨⟨Z954,(R (R Z4157 u51 51) u63 63),Z954,Z954⟩,Z1620,Z2695,Z3718⟩⟩,⟨⟨⟨Z437,Z3944,Z437,Z437⟩,Z1198,Z2061,Z2891⟩,⟨⟨Z618,Z4029,Z618,Z618⟩,Z1393,Z2343,Z3246⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,Z1520,Z2487,Z3472⟩,⟨Z988,Z1637,Z2758,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477944 ok2477944)
