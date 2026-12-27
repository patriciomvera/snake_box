import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792364093) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 15436283928) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691421857) (lf 136903761928345)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 17047224384) (lf 12550856883) (lf 12550856883)) (lf 179225227747394) (lf 140202699579599)) (node (node (lf 84628054252200188107210760) (lf 3473749) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772715033) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 12885991488) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 119311307530389) (lf 1135037413930401964))) (node (node (node (lf 172037) (lf 141304358756543) (lf 172037) (lf 172037)) (node (lf 128105521225897) (lf 136350717116456) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 999920078253867210)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 138552693194836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 8486466157489704943750) (lf 17248788641)) (node (node (lf 7969714099905612644488) (lf 3514795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974297) (lf 15906480325) (lf 57731139051561)) (node (node (lf 10805813401) (lf 16644087928) (lf 10805813401) (lf 10805813401)) (lf 68723570810909) (lf 103367511432038939215151126) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 17249067201) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094009381) (lf 102266795671606) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 14832853205)) (node (node (lf 7822230218758660702340) (lf 3424567) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846776247694688404) (lf 15705342052) (lf 846776247694688404) (lf 846776247694688404)) (lf 128107132035271) (lf 15369789635)) (node (node (lf 120407194820755) (lf 3375481) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 14027432137) (lf 1117020816129425576)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 999917878962077846) (lf 7852564533))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 105564995944592) (lf 119859250413626) (lf 105564995944592) (lf 105564995944592)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 118209782145171) (lf 3547567) (lf 118209782145171) (lf 118209782145171)) (lf 105015642841239) (lf 1663051) (lf 107598678076773038304280612)) (node (node (lf 10805813403) (lf 3383707) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 14430134419) (lf 7315693613)) (node (node (lf 125906229436579) (lf 15302008932) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 119311441764505) (lf 141303956185273)))) (node (node (node (node (lf 1204357) (lf 114852675792889672121417788) (lf 1204357) (lf 1204357)) (node (lf 10920940896786378424328) (lf 17046896664) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 106115691323553) (lf 104576584825608357357961290)) (node (node (lf 10403111059) (lf 3408153) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 125357748158536) (lf 12550824083) (lf 12550824083)) (lf 127007083520195) (lf 14967087313)) (node (node (lf 101715094462613) (lf 3408215) (lf 101715094462613) (lf 101715094462613)) (lf 35737953542169) (lf 7315529805) (lf 127008828350631)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 121510599237829) (lf 974965))) (node (node (node (lf 1220741) (lf 140754602934462) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 102266661453876) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 990912328639266970)) (node (node (lf 83418980840616371454885892) (lf 3424553) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740197) (lf 15436791894) (lf 101716973740197) (lf 101716973740197)) (lf 57729259970569) (lf 17248690337)) (node (node (lf 7969822190145161560200) (lf 3457381) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184567) (lf 14027448519) (lf 66527500509225)) (node (node (lf 1335331) (lf 2080901) (lf 1335331) (lf 1335331)) (lf 106115557187765) (lf 122610110882003) (lf 1859795))) (node (node (node (lf 630829) (lf 17249018049) (lf 630829) (lf 630829)) (node (lf 11611234469) (lf 117659958689846) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 3211577) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396146674501828630) (lf 1917158) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 119311039013061) (lf 15504007331)) (node (node (lf 981871590655615122) (lf 3473785) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405433594008) (lf 6107603027) (lf 130307900334283)) (node (node (lf 55528894275619) (lf 16912539772) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 66526426882133) (lf 7986667575))) (node (node (node (lf 1695903) (lf 3211529) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 125908377182403) (lf 14967070927)) (node (node (lf 7896026205551489900678) (lf 3162439) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 855785096552530070) (lf 129206509478091) (lf 107598678076773038304034852)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 1744981) (lf 68726792429613)) (node (node (lf 125906229502117) (lf 16912621692) (lf 125906229502117) (lf 125906229502117)) (lf 864796144299327646) (lf 136903762043081) (lf 140754200363192)))) (node (node (node (node (lf 1335431) (lf 141304224653501) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 105564391079976) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728441) (lf 122610379350219)) (node (node (lf 14161240211) (lf 3522841) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 118211393151171) (lf 17248805081)) (node (node (lf 101715094462601) (lf 3539287) (lf 101715094462601) (lf 101715094462601)) (lf 66524279119897) (lf 14027432139) (lf 127558852591782)) (node (node (lf 158331889221656) (lf 14630821978) (lf 158331889221656) (lf 158331889221656)) (lf 68723570860077) (lf 990910679573217476) (lf 958515))) (node (node (node (lf 1237127) (lf 70926889590849) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 117659824472116) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 117108525670547) (lf 3375413) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447589) (lf 17047404630) (lf 103916265447589) (lf 103916265447589)) (lf 99135754527523827993837576) (lf 1153043565163184288)) (node (node (lf 1270046982634954770) (lf 3285391) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 106115288703145) (lf 14966972615) (lf 136904835915977)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 119311441649815) (lf 8389599349))) (node (node (node (lf 1679505) (lf 3195139) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 15704965174) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 3522875) (lf 87421443301523) (lf 87421443301523)) (node (lf 1396180759429439510) (lf 16644915320) (lf 1396180759429439510) (lf 1396180759429439510)) (lf 128106595131529) (lf 1876069)) (node (node (lf 4093878299) (lf 3187075) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 5839151171) (lf 129758144512202)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 66526426882073) (lf 70926621139001))) (node (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 3691405347) (lf 116561118134336) (lf 3691405347) (lf 3691405347)) (lf 125908377247941) (lf 17114587351)) (node (node (lf 13745439023113) (lf 3457353) (lf 13745439023113) (lf 13745439023113)) (lf 1515577) (lf 129206509461699) (lf 130307766132933)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 8412526040113757855876) (lf 100065759117336) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1581121) (lf 16711885013) (lf 1153058409375531192)))) (node (node (node (node (lf 1597603) (lf 140754468831420) (lf 1597603) (lf 1597603)) (node (lf 128105521160359) (lf 119858042454056) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695649) (lf 122610245066955)) (node (node (lf 46730922074131) (lf 3178785) (lf 46730922074131) (lf 46730922074131)) (node (lf 33538661720085) (lf 125358553464916) (lf 33538661720085) (lf 33538661720085)) (lf 7896134315035445444742) (lf 17248805025)) (node (node (lf 101715631349909) (lf 3342685) (lf 101715631349909) (lf 101715631349909)) (lf 66524279021593) (lf 14027432133) (lf 7047258185)) (node (node (lf 106113677910169) (lf 1884293) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 990909030104334484) (lf 974899))) (node (node (node (lf 40134926082057) (lf 17249067261) (lf 40134926082057) (lf 40134926082057)) (node (lf 128654404575394) (lf 15704948788) (lf 128654404575394) (lf 128654404575394)) (lf 14161584323) (lf 68725718556749)) (node (node (lf 117110136316053) (lf 3506485) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 136354072559706) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 119310502125765) (lf 6778806339)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 184723389907016) (lf 136904835899561)) (node (node (lf 12013854883) (lf 13422878792) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 122609976533143) (lf 8389566565))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 105565599039546) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 16980353229)) (node (node (lf 118208171548823) (lf 3408193) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 17047683192) (lf 105015777091751) (lf 105015777091751)) (lf 8560226109437932765320) (lf 55531981545509)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (lf 11585104750433446281242) (lf 14295916739) (lf 129207784521898)) (node (node (lf 99517145063587) (lf 13422960712) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 66526426767385) (lf 113643491687329514818043960))) (node (node (node (lf 1812111379) (lf 3358995) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 15436611648) (lf 12282405043) (lf 12282405043)) (lf 8412670172895966150788) (lf 122610245099727)) (node (node (lf 48932092846103) (lf 3342673) (lf 48932092846103) (lf 48932092846103)) (lf 66524279136309) (lf 1053955576194228418) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 12214902838) (lf 10805829783) (lf 10805829783)) (lf 855787295844221082) (lf 102762974708232082422267924) (lf 139104127590573)) (node (node (lf 127005875298467) (lf 116558433779736) (lf 127005875298467) (lf 127005875298467)) (lf 1441222253865304096) (lf 136903762026649) (lf 1702428837122097210))))) (node (node (node (node (node (lf 548883) (lf 114852675792889672658419804) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 15704719384) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 9150562459341049888920)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (lf 179226167271490) (lf 140202699579551)) (node (node (lf 84628054252200188107194376) (lf 3490133) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136297) (lf 5167996997) (lf 128108608643271)) (node (node (lf 14966579355) (lf 13422362629) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 121510330785989) (lf 9298226494919463764140))) (node (node (node (lf 303109) (lf 17181958366) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 138549740404776) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 8191345281055680184474)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 17047388244) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1646665) (lf 17248755921)) (node (node (lf 7969822190145161576596) (lf 3375461) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614297269) (lf 15906611405) (lf 8121032777)) (node (node (lf 12953329821) (lf 16912449541) (lf 12953329821) (lf 12953329821)) (lf 95507501207548606221221916) (lf 103367511405016791359471638) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 17249050873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315234853) (lf 105565330604086) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 14832853197)) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 846777897163456660) (lf 136354743648356) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107668906183) (lf 15369789603)) (node (node (lf 120409073901723) (lf 3408249) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 941365585509941392) (lf 1049465172316979368)) (node (node (lf 1351717) (lf 1884295) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 999917328870719638) (lf 7852433461))) (node (node (node (lf 1695889) (lf 3547567) (lf 1695889) (lf 1695889)) (node (lf 105564995911824) (lf 125356808634426) (lf 105564995911824) (lf 105564995911824)) (lf 125907571876035) (lf 1826911)) (node (node (lf 118209782210711) (lf 3178821) (lf 118209782210711) (lf 118209782210711)) (lf 100617327796375) (lf 181424519471170) (lf 107598382910851810972958756)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 14698569923) (lf 8389501005)) (node (node (lf 99517413531813) (lf 1884305) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866551) (lf 14564384969) (lf 141303956054201)))) (node (node (node (node (lf 1335429) (lf 114852565098911132447113276) (lf 1335429) (lf 1335429)) (node (lf 1333122668064743432) (lf 98967321215016) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 141300197744817) (lf 104576584825608357357961242)) (node (node (lf 12013723795) (lf 3424537) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 15436677192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118211393167559) (lf 17248805085)) (node (node (lf 119307280507029) (lf 3424599) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023605) (lf 6241755205) (lf 127558852821190)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 121510599237781) (lf 1007733))) (node (node (node (lf 1351813) (lf 17114579134) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 105565196386356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 999919527894007962)) (node (node (lf 99516071190675) (lf 3457321) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 15705227350) (lf 101716973740181) (lf 101716973740181)) (lf 48933703852041) (lf 1153043565163249872)) (node (node (lf 1269787) (lf 3506533) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 14966989007) (lf 136904835916005)) (node (node (lf 3422855203) (lf 1187975) (lf 3422855203) (lf 3422855203)) (lf 106115557187757) (lf 119311441748167) (lf 1859763))) (node (node (node (lf 1207006484530167812) (lf 1157564759124410560) (lf 1207006484530167812) (lf 1207006484530167812)) (node (lf 12684992683) (lf 119858981978166) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 139103053766869)) (node (node (lf 47832447000599) (lf 3359035) (lf 47832447000599) (lf 47832447000599)) (node (lf 1396180759429439538) (lf 16644882552) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 981886983952629915) (lf 3506553) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150418326558640242840) (lf 5704933443) (lf 130307900334251)) (node (node (lf 29140078370853) (lf 2080903) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 48934106603545) (lf 2039929))) (node (node (node (lf 113260302041222) (lf 3227913) (lf 113260302041222) (lf 113260302041222)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 117111747322053) (lf 17114587355)) (node (node (lf 7896026205551422750854) (lf 3211591) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828762948696850582) (lf 129206375243971) (lf 130307766132963)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 51132995625029) (lf 13429788191944442740780)) (node (node (lf 6641602578041397330052) (lf 2080913) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019871287689374) (lf 119311441666201) (lf 140754200232120)))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 109962437656616) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 122610379350171)) (node (node (lf 7748434236364146507923) (lf 3162395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 17047289928) (lf 29140480991253) (lf 29140480991253)) (lf 127007486173379) (lf 14967054497)) (node (node (lf 119307280507017) (lf 3359067) (lf 119307280507017) (lf 119307280507017)) (lf 35737953443865) (lf 13758980293) (lf 127008761233574)) (node (node (lf 158333969637404) (lf 15301640197) (lf 158333969637404) (lf 158333969637404)) (lf 68723570860061) (lf 8117540287063797563540) (lf 1007735))) (node (node (node (lf 1368199) (lf 8658067521) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 119858847760436) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 51133398294557)) (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (lf 99135754527527676485877768) (lf 1153043564894748832)) (node (node (lf 1270064574820999186) (lf 3457393) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 106115288703129) (lf 999913480378728646) (lf 136904835915945)) (node (node (lf 12013838499) (lf 12214919222) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 122609976631495) (lf 8121131109))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (node (lf 15906250925) (lf 136351656640566) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 14832804045)) (node (node (lf 100615582834835) (lf 3277117) (lf 100615582834835) (lf 100615582834835)) (node (lf 1396180759362289686) (lf 16913350780) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 128107668971721) (lf 57731139264549)) (node (node (lf 6241361947) (lf 3219847) (lf 6241361947) (lf 6241361947)) (lf 67624059232283) (lf 5839151123) (lf 129758144512170)) (node (node (lf 88253503491431971867082756) (lf 12215001142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 66526426865737) (lf 113643749955258445950943320))) (node (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 3691405331) (lf 117660629778496) (lf 3691405331) (lf 3691405331)) (lf 7822338331541218279556) (lf 14967038111)) (node (node (lf 18143619768329) (lf 3490121) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558581) (lf 129207314800843) (lf 130307766132901)) (node (node (lf 14832607389) (lf 12080021509) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 102762974726248130400632900) (lf 139104127639757)) (node (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 70922862567457) (lf 14564368537) (lf 8389615707)))) (node (node (node (node (lf 873787397950718084) (lf 140754468700348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402121) (lf 125355600674856) (lf 128104447402121) (lf 128104447402121)) (lf 141300197630113) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 3211553) (lf 46732801122323) (lf 46732801122323)) (node (lf 93089501971846011145191444) (lf 15436775508) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8486430125394151096454) (lf 17248788697)) (node (node (lf 119307280490633) (lf 3162463) (lf 119307280490633) (lf 119307280490633)) (lf 94298575369917379513745432) (lf 14832771277) (lf 7047258153)) (node (node (lf 10805829785) (lf 1916933) (lf 10805829785) (lf 10805829785)) (lf 68723839311917) (lf 990910679573102740) (lf 1007715))) (node (node (node (lf 1188972293469052932) (lf 141304359002305) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128655344107691) (lf 136351522422836) (lf 128655344107691) (lf 128655344107691)) (lf 15235326147) (lf 68725718556701)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163571364) (lf 138553095848026) (lf 846777897163571364) (lf 846777897163571364)) (lf 128106595147973) (lf 6778806307)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 114912858317001) (lf 128108474212521)) (node (node (lf 15235080355) (lf 14228185172) (lf 15235080355) (lf 15235080355)) (lf 106115557138605) (lf 999917878962176198) (lf 8389566549))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (node (lf 8707709976289488486564) (lf 109963645616186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 16980353181)) (node (node (lf 118209782161559) (lf 3440961) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091735) (lf 17047715964) (lf 105015777091735) (lf 105015777091735)) (lf 8560262138234951729288) (lf 59930430971973)) (node (node (lf 4093878293) (lf 3441021) (lf 4093878293) (lf 4093878293)) (lf 1414197357230645274) (lf 14295916691) (lf 1941613)) (node (node (lf 125905424130211) (lf 14228267092) (lf 125905424130211) (lf 125905424130211)) (lf 106115691372703) (lf 14564384981) (lf 113643749955258445145505848))) (node (node (node (lf 3422724115) (lf 3391763) (lf 3422724115) (lf 3422724115)) (node (lf 12550840499) (lf 15705047104) (lf 12550840499) (lf 12550840499)) (lf 8412670172896167501956) (lf 140202699612375)) (node (node (lf 18143619751945) (lf 3375445) (lf 18143619751945) (lf 18143619751945)) (lf 35737953558569) (lf 1053962173398221003) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 12482723845) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 102762974726246480931749908) (lf 1135037413930598604)) (node (node (lf 819747502366670982) (lf 117657945423896) (lf 819747502366670982) (lf 819747502366670982)) (lf 1441222253865271328) (lf 16711885001) (lf 2072701))))) (node (node (node (node (node (lf 548899) (lf 114852675792889672658419772) (lf 548899) (lf 548899)) (node (lf 1333096278779002888) (lf 136349643374616) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 106115691389089) (lf 1794139)) (node (node (lf 12013707411) (lf 3211543) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 88520954929301) (lf 3539285) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136281) (lf 5436448837) (lf 128108608643239)) (node (node (lf 12819095703) (lf 13422862408) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 121510330785941) (lf 1135037413527748780))) (node (node (node (lf 565253) (lf 17181958334) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 17047027752) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 999920078253867162)) (node (node (lf 83417800140907063963435012) (lf 3375401) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593222676) (lf 119861129461846) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 40136939708425) (lf 14564335777)) (node (node (lf 7969822186296669536392) (lf 3391845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719529) (lf 8707854109071898132676) (lf 8121032745)) (node (node (lf 12953329817) (lf 16912523388) (lf 12953329817) (lf 12953329817)) (lf 95509714830349899919622172) (lf 103367511432038939215052822) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 141304224751809) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315365933) (lf 109963377180726) (lf 7315365933) (lf 7315365933)) (lf 8338874188302428700867) (lf 16980353243)) (node (node (lf 7822230220957885309060) (lf 3506487) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1499191) (lf 138553766936676) (lf 1499191) (lf 1499191)) (lf 119310502125705) (lf 15772475619)) (node (node (lf 120409073868947) (lf 3424633) (lf 120409073868947) (lf 120409073868947)) (lf 7084382990303170461848) (lf 1728595) (lf 1117020816129196200)) (node (node (lf 29139809902627) (lf 1917063) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 1777753) (lf 8121147479))) (node (node (node (lf 1302663) (lf 3383707) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 15436562490) (lf 1466419) (lf 1466419)) (lf 117111747289283) (lf 23488880730)) (node (node (lf 6715326495144419672198) (lf 3227973) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015642742935) (lf 113813212455107) (lf 107598678058756990325784612)) (node (node (lf 12684861595) (lf 1106053) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 14698569875) (lf 8389500973)) (node (node (lf 125905692598437) (lf 1917073) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 16711885015) (lf 136904835801273)))) (node (node (node (node (lf 1597573) (lf 114852675792886373586534460) (lf 1597573) (lf 1597573)) (node (lf 10920940896786378424328) (lf 100066832859176) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 141300197744801) (lf 104576584816600607743361050)) (node (node (lf 14161207443) (lf 3473689) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 15705112648) (lf 1482805) (lf 1482805)) (lf 127007486189767) (lf 14967087265)) (node (node (lf 88520954929289) (lf 3473751) (lf 88520954929289) (lf 88520954929289)) (lf 31339638497305) (lf 7315497029) (lf 127558852821158)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 119311307415701) (lf 958563))) (node (node (node (lf 1613957) (lf 2105473) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 109963242962996) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 1810525)) (node (node (lf 117108257235091) (lf 3506473) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996995733) (lf 136353804124246) (lf 103915996995733) (lf 103915996995733)) (lf 99135754527527676485877828) (lf 999920078052524192)) (node (node (lf 50031738724379) (lf 3539301) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297257) (lf 13893198023) (lf 128108608659657)) (node (node (lf 6644080675) (lf 10201653272) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 119311441748119) (lf 1728691))) (node (node (node (lf 1286289) (lf 3162371) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 125356540198966) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 121510733455517)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437512781245968695318) (lf 16913318012) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 114912455598217) (lf 15772442787)) (node (node (lf 1286173) (lf 3539321) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 5704933395) (lf 130307900137643)) (node (node (lf 55528357437477) (lf 10201735192) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 66526426882121) (lf 70926621139049))) (node (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 17047175226) (lf 3557187603) (lf 3557187603)) (lf 125907840344261) (lf 14967070879)) (node (node (lf 1253401) (lf 3342663) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 129207314784459) (lf 128108474425541)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 46734814781461) (lf 139104127639781)) (node (node (lf 8412490009117514285188) (lf 92369177608216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019871287656606) (lf 136903762043033) (lf 136904768684216)))) (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 128104984289447) (lf 116559507521576) (lf 128104984289447) (lf 128104984289447)) (lf 106115288670369) (lf 121510733439179)) (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 117661971955796) (lf 33538930286629) (lf 33538930286629)) (lf 127008023044291) (lf 17248805073)) (node (node (lf 119309428007063) (lf 3391835) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 14832738507) (lf 1908841)) (node (node (lf 106113677910173) (lf 15301910628) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 990910679573217428) (lf 974947))) (node (node (node (lf 1630343) (lf 8658034753) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 125356405981236) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 68725718605901)) (node (node (lf 99516339658901) (lf 3424565) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 15436824666) (lf 101716973625493) (lf 101716973625493)) (lf 99135754527527676485861384) (lf 1153042465383121056)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 1712209) (lf 128108608430249)) (node (node (lf 15235063971) (lf 12483354682) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 122609976631447) (lf 8121131093))) (node (node (node (lf 1417349) (lf 3227907) (lf 1417349) (lf 1417349)) (node (lf 12684992677) (lf 138550679928886) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 16980353237)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091763) (lf 2081002) (lf 105015777091763) (lf 105015777091763)) (lf 8560262142083443769540) (lf 59930162520133)) (node (node (lf 2214830101) (lf 3375485) (lf 2214830101) (lf 2214830101)) (lf 1414163272303001626) (lf 14430150867) (lf 129758144315562)) (node (node (lf 88255274378863047984037892) (lf 12483436602) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 48933972287513) (lf 113643749955258445950943288))) (node (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 3959840803) (lf 119859653066816) (lf 3959840803) (lf 3959840803)) (lf 8412634141899923931268) (lf 17114587343)) (node (node (lf 31338296188951) (lf 3162443) (lf 31338296188951) (lf 31338296188951)) (lf 31339772813353) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 8117414157133615939732) (lf 12080685108) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 7010609527555859234970) (lf 102762089264516544363790356) (lf 139104127639725)) (node (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 1441222253865304120) (lf 136903762026697) (lf 8389615675)))) (node (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 15436415016) (lf 128104984289445) (lf 128104984289445)) (lf 7121298999747529801888) (lf 122610245001371)) (node (node (lf 29139004497941) (lf 3244321) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337380) (lf 15705210964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8486466154191170060422) (lf 17248788689)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 15906513101) (lf 66527500738633)) (node (node (lf 12953329823) (lf 1917061) (lf 12953329823) (lf 12953329823)) (lf 68723839311901) (lf 1761367) (lf 1007699))) (node (node (node (lf 1188989886728839172) (lf 17249067257) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 128655344099490) (lf 138550545711156) (lf 128655344099490) (lf 128655344099490)) (lf 13624729795) (lf 12839352759550854397980)) (node (node (lf 6641530511650192507012) (lf 3359031) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846777897163571348) (lf 17047437402) (lf 846777897163571348) (lf 846777897163571348)) (lf 110514274869385) (lf 15504023779)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (lf 106115288604825) (lf 14027448525) (lf 136904835670185)) (node (node (lf 12013887651) (lf 14362402902) (lf 12013887651) (lf 12013887651)) (lf 106115557138589) (lf 999917878962176150) (lf 8389566517))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 97926681079912863791333380) (lf 139103053717709)) (node (node (lf 100615985488019) (lf 3473729) (lf 100615985488019) (lf 100615985488019)) (lf 101717107859607) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 6241361941) (lf 3473789) (lf 6241361941) (lf 6241361941)) (lf 11585104750433446281242) (lf 14698602707) (lf 8389501029)) (node (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117047) (lf 119311441764553) (lf 113643749955257345633878072))) (node (node (node (lf 1812127763) (lf 3490067) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 136352327729216) (lf 12148170915) (lf 12148170915)) (lf 1630279) (lf 140202699612367)) (node (node (lf 84628054252200188107210772) (lf 3391829) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 1053962173263995074) (lf 1044961022799544484)) (node (node (lf 14966595743) (lf 12483338298) (lf 14966595743) (lf 14966595743)) (lf 846779546229620890) (lf 102762974726248130400518164) (lf 1135037413930598572)) (node (node (lf 1035920284480454790) (lf 119856968712216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 11806492703664571351072) (lf 14564270233) (lf 68727732019293))))) (node (node (node (node (node (lf 1161964990027153412) (lf 114852675792889672658288700) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1333122668064743460) (lf 138548666662936) (lf 1333122668064743460) (lf 1333122668064743460)) (lf 141300197744825) (lf 52233044189211)) (node (node (lf 14161191059) (lf 3375385) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (lf 118210990497987) (lf 14967087321)) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542185) (lf 6241787981) (lf 128108608413863)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 117112149942421) (lf 1657395038865129552))) (node (node (node (lf 1122437) (lf 140754602934462) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 100067638165556) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 999920078253801626)) (node (node (lf 83418980732527781374738436) (lf 3408169) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447603) (lf 125358687682646) (lf 103916265447603) (lf 103916265447603)) (lf 44535120437257) (lf 17248755873)) (node (node (lf 7969822190145161576584) (lf 3424613) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288719513) (lf 14027448523) (lf 7047028777)) (node (node (lf 7084274890716363292816) (lf 2080773) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714816837451367415836) (lf 103367511432038389123694614) (lf 111830139851395718072385586))) (node (node (node (lf 237573) (lf 17249050817) (lf 237573) (lf 237573)) (node (lf 11879686315) (lf 116560447045686) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 14832853149)) (node (node (lf 1237015) (lf 3522871) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 17047519332) (lf 65424767508503) (lf 65424767508503)) (lf 128106595147913) (lf 15504007363)) (node (node (lf 837756402579759250) (lf 3449251) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433594024) (lf 5839167571) (lf 1117020815994978472)) (node (node (lf 55528088969251) (lf 16644104312) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 48934106603593) (lf 8121147447))) (node (node (node (lf 1695879) (lf 3178761) (lf 1695879) (lf 1695879)) (node (lf 3691421747) (lf 15704997946) (lf 3691421747) (lf 3691421747)) (lf 125907840311491) (lf 14967070935)) (node (node (lf 7895918115861830975622) (lf 3342661) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855785096552530086) (lf 120410416455883) (lf 107598678076771388835266596)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 8043744303020015894674) (lf 68726792429645)) (node (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 14564384921) (lf 140754200363224)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 122610379350227)) (node (node (lf 12013756563) (lf 3490073) (lf 12013756563) (lf 12013756563)) (node (lf 33538661834789) (lf 136352864600136) (lf 33538661834789) (lf 33538661834789)) (lf 127008023060679) (lf 14967054545)) (node (node (lf 101715631349911) (lf 3490135) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119913) (lf 7315628109) (lf 1044962122311188646)) (node (node (lf 35736342732825) (lf 14630469637) (lf 35736342732825) (lf 35736342732825)) (lf 68723570860085) (lf 121510330671253) (lf 958547))) (node (node (node (lf 1122439) (lf 8658067577) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 116560312827956) (lf 102815948431523) (lf 102815948431523)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 99516339626131) (lf 3522857) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 138552827412566) (lf 99517816152213) (lf 99517816152213)) (lf 99135164195684672269221896) (lf 1153043565163249824)) (node (node (lf 50031738707987) (lf 3309933) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297241) (lf 14966972619) (lf 128108608659625)) (node (node (lf 11208532131) (lf 11275395112) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 122610110881991) (lf 15168323762))) (node (node (node (lf 1417361) (lf 3187075) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 15436529718) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 139103053766861)) (node (node (lf 1252047979033059346) (lf 3440955) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 11437512781245968695318) (lf 2080998) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 128107668906181) (lf 8634112179769926238370)) (node (node (lf 1946378261) (lf 3162491) (lf 1946378261) (lf 1946378261)) (lf 9150449853405299277976) (lf 6107619411) (lf 129207851638955)) (node (node (lf 55528894308389) (lf 11275477032) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 48934106505241) (lf 70926621139033))) (node (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (lf 125908377215173) (lf 14967038159)) (node (node (lf 18143619768341) (lf 3408201) (lf 18143619768341) (lf 18143619768341)) (lf 855784546461073558) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 51133264076821) (lf 130307900350669)) (node (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196298398) (lf 14564368585) (lf 1153058409375531192)))) (node (node (node (node (lf 1597587) (lf 140754468831452) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 117659019165736) (lf 101716168335497) (lf 101716168335497)) (lf 141300197695665) (lf 121510733373595)) (node (node (lf 29138736029715) (lf 3277083) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339638464533) (lf 119860995244116) (lf 31339638464533) (lf 31339638464533)) (lf 127008023109831) (lf 14966988961)) (node (node (lf 88520954912905) (lf 3277149) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 15906480331) (lf 8121032805)) (node (node (lf 10805829789) (lf 1884165) (lf 10805829789) (lf 10805829789)) (lf 35738221977629) (lf 972894631594852500) (lf 974931))) (node (node (node (lf 1122313) (lf 141304359002361) (lf 1122313) (lf 1122313)) (node (lf 102266125508770) (lf 15436513332) (lf 102266125508770) (lf 102266125508770)) (lf 13624713411) (lf 68725718605853)) (node (node (lf 117108525703317) (lf 3473717) (lf 117108525703317) (lf 117108525703317)) (node (lf 103915996881045) (lf 15705260122) (lf 103915996881045) (lf 103915996881045)) (lf 114912455614661) (lf 1859683)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 5436448841) (lf 136904835899593)) (node (node (lf 11476983971) (lf 12886007872) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 118211661586583) (lf 8121131061))) (node (node (node (lf 1679493) (lf 3260675) (lf 1679493) (lf 1679493)) (node (lf 15906218149) (lf 17047142454) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 14832803997)) (node (node (lf 100615985504407) (lf 3375425) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (lf 7969930299079227113608) (lf 59930162520101)) (node (node (lf 4093911069) (lf 3391869) (lf 4093911069) (lf 4093911069)) (lf 1414197357230645298) (lf 14698586323) (lf 1062978719843958954)) (node (node (lf 88255274414894044026257412) (lf 12886089792) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 106115691405471) (lf 66526426865689) (lf 113643749955258445950812216))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 3959840787) (lf 125357211287616) (lf 3959840787) (lf 3959840787)) (lf 8412670170696942895236) (lf 17114587295)) (node (node (lf 48930482233367) (lf 3342667) (lf 48930482233367) (lf 48930482233367)) (lf 31339772813337) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 10805829787) (lf 12214255621) (lf 10805829787) (lf 10805829787)) (lf 855787295844221098) (lf 102762974726248130400632852) (lf 139104127590605)) (node (node (lf 127005875314855) (lf 109961363914776) (lf 127005875314855) (lf 127005875314855)) (lf 11806492703664571351072) (lf 119311307448473) (lf 8255135803)))) (node (node (node (node (lf 73733) (lf 1153060608667254972) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 15704850472) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 120410684874907)) (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 136353669906516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8486466157489772093574) (lf 14832771233)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974313) (lf 14832738501) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 16643981317) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 103367511432038939215151174) (lf 1007667))) (node (node (node (lf 110512261243017) (lf 141304358969537) (lf 110512261243017) (lf 110512261243017)) (node (lf 1417261) (lf 17047126068) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 12839492372788972978204)) (node (node (lf 7822122132367603810436) (lf 3408183) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 828761849185206420) (lf 15436906596) (lf 828761849185206420) (lf 828761849185206420)) (lf 119311039013063) (lf 15772459235)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 14027448521) (lf 1117020816129425608)) (node (node (lf 15235113123) (lf 14630838362) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 972895731106496662) (lf 7852564565))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318323159184) (lf 117660227125306) (lf 97318323159184) (lf 97318323159184)) (lf 112713432342723) (lf 139103053717661)) (node (node (lf 118208171532435) (lf 3522881) (lf 118208171532435) (lf 118208171532435)) (lf 105015642841255) (lf 8560262142083443753096) (lf 107598678076773038304280644)) (node (node (lf 6241624093) (lf 3539325) (lf 6241624093) (lf 6241624093)) (lf 1414197357163462682) (lf 14430134467) (lf 7315693645)) (node (node (lf 125905692565667) (lf 14630920282) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 136903762043093) (lf 141303956185305))) (node (node (node (lf 82814444134824463330082835) (lf 3195157) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 84628054252196339615170568) (lf 3424597) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023607) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 12885426181) (lf 10671579287) (lf 10671579287)) (lf 855786745484361882) (lf 119311307530437) (lf 1067481769849749676)) (node (node (lf 1035927981128999046) (lf 125354526933016) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 106115691421881) (lf 16711884953) (lf 68727731888189))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e447e885b114e311e1048c4592de310e0fb89969883210c4b3896307ce01ac61fc675104530966118afb019625dc07b80f512ce258c3e289a707c60f9c4bd806b187230944d14c3d928a217461dc8db07e930e633a8c379072208a61ac47100bd30ce011801f0e4a2e8e1028ba30fb9308e57d812b01ea03dc06589771846269a618c5470af130be13c832305d130a61c488069847308c5eb8c28985b22dc1048c2b90be22aa5ebc967003a1ecc3da87b70f62264c4c389731346195441c881b102e0f141e38bd69847308c614c99f184f20f44124c238f8a308c4124c2590621f5c4a2885d11b6307a611c82d10721f5c4d1894510ba236c60f897b05020de4610c38107e9307e1c483f4983b13cc3154c1b9076209260cc4650b21305e3bc805e982b1ccc19f87e8982725bc0fb8c11864a0bb2607c4950b85303633d882a9817201c604c943180f25644ab4c058d7a1cac3854c038bca2fee42487e695f7262c57d899f018e2fea600c5df0fd52e06012802117012ffe13482a097f706344b389a717f6265a5fec5df0fcd2fee2f2883d0ce21acc2e086af0a52123c28d854297ef0a8445c886112062fda5fcc72b0fd92fde2bc8bec97eb0cd43f44bf38aaa16fa5f8cb1511612eae1ec8b0c95f7262c07b80f5018e011c0008afb12ee033c4428853112a04c44cb8bab0f661ed43db8993130e25cc35e855517bf09e43d74bab975625bc5f2879717be269a5f7c279063a0ba25efc0250046008400f8be9130e15e447e885b114e08125d5c025004600840fb8bc112e609a415088b910c2240c5ef879717552fb65f4898697d70c941ee82ec97d315542ed86710b792f7e011802103ee2f044b982a11166216c4a18bdf12fe0c945c382ec97cf178c4c14be192ce258c00e87b30f6a1edc3d88993130e25cc4d18279063e2f040f381f305760afc1e283c70166017c00d84710eee1b0437f4afb95f625bc3e38be110ca22f4165879117cb1c945f1c023003e08243ec8ba3974622aa5f0c023003e22945ecc72504112bee3e3804700022bec3c887a504de04c4449884f1132064c5ef80250042250c5e3c85b11fa2eae2bc8bab130d2bee3e38967003a0b2c45e886512822f6438a8bc7132e2f7c4bf8afb0f661ed43db87b11326261c4b989a30d7a079c19883bf0df60b0c3bb87790176017a57dc01d12c607d457d87d7105a269c4b3896317c21a04341806a97c3259c4b185c3092e01ac1ef8828978f2f644cb8bc70e2e264a5efc9a717bb19c441a87d70f6a261c2aa8bdb8bb616f25ecc18d12ce00745ba87dd0fb225cc41687b30f6a1ec44c989871346079c41a897f077e0cc421382c304ba02ec40c8bd78eee017a5e6c55717992f5642d89430fad2f4e1c1835697a313d43154bcf8962260a5e6c6410c492f0e3db8bc297970a845e4c86311752f1e38a86bd0e192f161e0805e9787250c4ac88b305412f0613c831f05d52efe4308902977b11f42df4bbb8af22ee6494893512012ede41f89a6976b240c5d9c92111712ec64ac88fc975f0ce43f64bad968622da5d5c5550bb616f433889a697531d744c94ba78cf6170a409c963003a1ecc3da87b11326261c4d181e70aaa177423788130df92e964788ba3926a25225d0c83d134d2d7e40d837d1032196c2918b5e973f0a145cec28300350a9619487e885370a6c3c882a4973704c43fb8132973321944654b9792ce258c1f0806a972b09a4011802105420a6c3e187bd0706261c4d1897f0bbe21145c9c3290fd52e462478b7e971f11bc26f4b8d8e561f9a5c5c76d10312e262fa87e6970f0f744d34b85891e1c3a5c1c31d16f12e062a4857896ff15542ee85be96fb1cb43874b7b9082178c33886b296a72d4c4594b79877e109a5bbc27906460baa5bac7b70fb12dce134838f05392dc628f805e96df1efc22b86e496db20f42ff87ea96b714545ad4b6b8aaa177c2de4b698dfa1bec290847296cf08d43ac4b658f6a1f4a5b1c6c900352d8627a823500352d7e126805e96bb145c3144b5b8a2e205a1b4c7ad06d218925acc3e500d52d5e36187ae96ab24945a9c95912852d460e186fe969f0f945a6c68310552d2e2ad87ae96930de40c48624968f05143124b4587ae0de25a1c85f12512d0606582cc966b16842bb8b35120d23a642788e909012cfe31085230ea12cf61b687ae967719fc33e806a96731b143d74b378f521d4259ac86511f52c6e00381d116352cce2b2856300352cc6327805e965f0ee45884b2d850e0a2400d4b2b8ea61d6412c851700bd2ca643288bd05952c9e366875290df012c429886e964b213c04d884d909a001a591c6cb09ea1d5a590c6cb0d9a006a58fc09b01462c760038b1b809621344a8886c96330b2c58bc941162b258445e4b138e2e1b82588c7750ee6017a587c4f30cfa1882586c27b07520de2585c7b705392c263d58af2960f1d74582c39910092c0e24785ba9603200c57fc85d12b52bf621d84370ea11f763ee87890fb52bee2af856100352be60fa870e95ef036c2df4af5891e1c2a579c1f70e1d0b8e171871290271eac36086c3003602cc16088130b292bc63d987170fa92bbe17f8a4e95db079c37e4aeb8616290a574ca4315cf0c545064ae5948a17345244ae395c2290c1858a2695c30be417f8a2a95bf2b2c38b8abe95bb1f4c3d987b51531) (q (ReplayFast.packedGroup 6 0x225442988850002033c4c580f5040a1e743cd878b004a008c01082f106020bdc17e896f12e625fc5db88a50fd2177c2f487150e72261c4c1899317762dba102c021003e040c3cf87931652221a07cc0c718ed011e07a80c7008e032c4bb8c91040a03e44cf47db88de1be207cc7db12fe328c3ed897f0256008400f81031112216c4598b8712e62e5407c897b0702329664a89a699470c44650cb8712e5327e1ee8bee8fb71f1409580230042007c18b81031112223c42d88611166252c3ed89a7193a1c944b78be1193603dc4b98831172a03e415089a312f60e041328b5e993b2f5c3ec4c9b84f2259c4b18be1063e03dc174883118830f9c62089a28fb71f1441687db0fae2f8464bc72512dd319e57f88b4840b011c065897701ea3244063820505e2269c621897f07ba30bc1768973061a3112621c309062625cc4b78c4316ed318e57f88fe8dd325cc1868c628dc71b8c3c686e8840b03b40118021003e040c445888d10ba217c46d88ab18ce311c4b980f90702269c64b897f06520f7420f820505d92e5e1ea8b96993307dc3864c478046007c5bb83230fd21c546234c9782560e0464a897b07120e0c4d18c5112e5325614083e306f131466288c4898cf319c649cbb712fd32462e285d10b9e267c4c18ba118af1f9c3988996858f1b9464288a6808f262c163804718ad323e4bf8b87970e2fba62bc9a712ce258c41283e700d62ffe3408822972b008c01087b717fd011e5ca8047058e03d40638c57191b0c64188896f12e6310c5e04c578042007c081888b10ba236c6338c5712fd322e3928c8992de31c60fb8bc0972b011c4c580c718e103e60118021003e040c14d88131111011e4cf804700020b1c16280cf110a214c44a8131131603d406380f9172a0bc45d08c338bca1faa5cac021003e040c444888b10b6217445988db172a25cc6178c330bca314a619cb87105a25fc1fb8389134620dc4d340f9933e011c00082c7058a033c4428853112a04c406385c501f230cc643c32910921faa619c5c5133e262c4bf8c3318a625cc5ca82690706320e4588c7d90ca232c1ab457d90262362163c98b12ee15f4163897e98c3123c4cb48a5866a1faa409c95911650b1e07a8813058e22925c0c579170215144c78c018cce16f2163c0c7004a008c010801f0f121e5c3cc82c70f8e265c4cf89a718c2040c444885b116623f4150857912e6261c19a8c0098c317145f48c7c914b204c07a812b114a320c180830512de31844cf4c8592b22492641c021003e040c4438865117a0b2c133826f12e625ec5d589a6914b204c06385c501f22294638899e914b008c00f87eb0fce0cd419f871512e625bc133820905962c54452481390261f1c5db899e902720b407a8021003e204c4d3883b107e268c4cf830518ba040c640c94b18ff24844474813818e269c41f8813133d15f64c580c70afa31de4c58c7718f531f64c385d5130619c46394c7b934e31e63388822989b22ac62683fa98ef30cc4c54c7588de1bf2619cc33134d31ce24785c098e3204c4d34c6f88d61642636c8bd12c2235a635c85d1289224e4a888929867204c41e899e97db25144a388da979f1cf45d748138bae2fb22bec97705fa03d40638021003e040c443888911162234447886510b6217442f8861117a23f446d88f1129630cc40989a318ce31a44cf89a7004a008400f857d05961e243cb8579179e265a2bec96712c6009401087910f4a09bc2be4c698f8e20c462e4c67905a0fea5acc7c718b9204e4bb812b10262d644d34c5b83120fb25acc0250042007c5ac87890f2e1f1c2bc8997133e2f3e4c385df0aaa16fc3f3847d091e1c545e74b5992ce258c01280210596316c3c887a504de267c2bec57912f6261c5ac868116d515d62ba878f0af9316e01280210ce22f5c5f48987170215e42be898f0a8a18b43124c33911e21844a5888b10ba236c61989a318b6306c4d34c5b905a04ac62d83f698bb1ec43eb4c5b87020e641c4897312f6316613d837898673164409c9a7105a20dc4cf87c70fba1f5c61987150e461edc4b78983102625ca60dc671104d2bee3db87d681eb2bec06580f518b52cee5c3896712c6306c4d187f30fea263c4bd89a718ba2cec4134c1b9836269a5cdc04700022e6a632c023003e1fa438a820918c725bc630cc15132d08163f482150409317e192820498bb0a04174841106f1316e4bf8977170e25fc62b8c59904a269a62bc841134d31563fa897b07c6269a620cc3900d5309641a80f697cb0c7c5f2896e984720e44d34205840a25ba5cbc28105d103de3e287d681eb0fc457d80cb12ee03dc07a818d01da031c6118c251882267c5d08b9713461eec3de898712e617c4629c3230fd52e5e4b38c5112e61f043e18993130e17c432a87e70d5e1ad439b852b0a862e5c02d805d0eee0f2440f4c5192c6007413c8b7706461fac3f485f1130e1efc4c9872b0e7207f400a81af05760afc1e380be988320d46198be112dd30966118afb019625dc07b80f5018e008c0108c25133e31044d18ba1189225cc628839905353146011801f116622e442d8861114e240c62589870be2313e3f587e7065a1c54104896e989300940118021003e2ddc1918c48989b217c46e4c4b804a00846184c419882269a5afc967003a2d7a624c7eb0fd217c438a89870a8e) (ReplayFast.packedGroup 6 0x1c2a436c86d0095327633186b096032c044a24c9b845607dc4e94c978a8e02842bb4c938e6a0c644e74c918e3a115c36f4c8f862e32364f5884113ad213e5dd86de909b213c4264c8b98f6274a644c94b177e15da63dc3dd084931de1cc8831100d3196050829e98c32eb43704c5f8f321e2405081cf061a0a8247ac95111e90f3621b851308f10f2e1e680590795315e2ab862498ab022c0724c51864a313e0fb822a978b0f0c5e24c4b8a3a146437c4c49864a0b9a623c8171032196c5e24c458a3e11ca621c5fb0bca2a12620c51f08f12fce037807313ba17943594be797ce1ddc3bc8bf298471c54015802d130a1c84609c999180326545fbc6bd0df92fce328805f0786206a5f3c81710320f043284b31861a00e408146518ca22cc25f2c3dd104d2f8e19e81a5024d2f861df82bc97bb12343854bd78f52165a5eac5e117e52f1e346812097371eac3894b958f6a2e5245dc8bb17361f525dbc4630df92e865aa87d2972b17246254b8784ba08b25afc1f305d5260e39187d291e324d4478496f8cde258e24585c0925307e4175490b88de166a465c7dd115b2ec44a148ab84aa017a454c33b0fd1223e362870a911b2ec42ba46e98bda1fb21adc94712150d4e4b0890681f30cec3f54001818e1ba44cf8353019625dc6468353019625dc374899f01f2031c011802100021e2c3cf89a706b625cc15088b310b6250c07b882d106a25fc42fc3dd10490d6e4d3878b0f8a259c4b1888d18aa3102000c353019625dc374899f01f2031c000897f134e0f745f789730f6e0d6c07b86e7905a20921adc3dd17de25cc3db80230042007c4a1894910b6217c45988ab0542099462f82e880031ba44cf892906a6032c4bb86e9133e03e400080c7134e20d43e2802300421f5c4a0894310ca216c46588b3124a0d6c446897305420a6c5ca82650f460e041cc897b134620e4373435b92ce258c1f383e312f601ac33a88231072268c1c4835a911b09e45f282e8895f1afc3d7435393161ba44cf80f9018e0d4c188888d12ee12bc4bf89a707ba223c4168c1a911f1edc0128023004222a43cb87990542265c45988b910b621844a189030fba15e44c3888f182522a63db8bd50f6e00940118021116623f45ca82a112f61e945cb8579064a261c4b7888f17c512be18887b7134e22a441a84ae9153009401180210f2e1e645fb44af86221edc0118021003e2e1c3eb81031286063442d88b3095e0a6c41c839913452236374899f06221edc011802104ce0a844588865117a1ba44cf88878f8e0b2a1a9c88712ee0d4c4bf80c719410d4e443897713161ba44cf80f9018e008c00f8317111a1e243da8be1130e25bc4478353193a269a447c72916bd2236374899f062e262c443897712e603e406380250042007c44789a7111a040c0c6867117d212bc4c38997106a2f743ee87970af223f442d88ef115a1c8c5f385c0911b20d4446488f8dd2267c18b898b110e25dc4b980f9018e20b44d3867117d2261c4cb888f19161f72447c0250042250c4a4885b10be23f44788579115a15142e1488d804a0084444888f170e216c430879711fa252c2bc89970fba261c5c889830e523222443c88d115112be5f489870ce20094010801f1286252442d885f11fa23c425788869737218c4a64b87911e21844a58bdc9237254448d44af8bc615e42ba89830a8a18b42e186b108fa14d42574b5f930631845bf48ad804a007c23e848f115a260a457c27b07520aea446c6e901f2031c44688ae92532f5c4d348af9846268a446c82d133e0c144c580250042007c3d88b591286252442d885f11fa23c444685db0bc61a444c389830af215142e1847d115b1c8c258488d933e0c144168b591286216c47e87b11316269c443cbe9110e261a374c8af019625dc063888d115a310c4bf86e9018e22bc0658977111a310c64748f3871e0d62456c8ad16ee324c1898c44915b25cc1848c92911b03e406388af019625dc5d0888d115a25fc479897306521fa449487c113261cac4cb492986522e5c4bd82690046008415088b310b6229c63248f3915e032c4bb80c701f22e844468c8f115b03b401180210be2261c45689730f86312c480890310be218449488b905360a841c08399070609943d189a312f61b9e4b38025004600745af88191036059c3ad852300be1b9c3bc8992915b31444d187bb189122364bb888d170e06346298973004a008c010801f0fd61f9c62b832d0e2a260c4b7820d114e22b442d8861116623f4479829b096a0e6429a89a30d6a18b432a8575130d2e1e5c9897e911b007c0108103111a217c45589770046313a5c0c55d18012cee3d28578915f2e84454cc7b1315225621a849a91170c8c3f64887804a00845c040f9992203e2429c3bf10350d4e4a6820910c622ba102c947115103d60c483ea808f319c4034001818e008c010801f025603d4023878b0f261e7c00080cb12ee2cec4bf820506a6267c18b81031112223c42d88611166252c15087d912e6269c64d8c9686a704ac59d897f188604ac59d897f0f3e1e2c0118021003e040c444888b111a216c42e885f1166236c45582a112e6311c41683f707020d4c652897a840b3244000c0471736225442988850f3a1e2c07a80c7004a008400f80011316033c07c8205133e0c140818bc71111081607c80471736))) (q (q (ReplayFast.packedGroup 6 0x23f42cf8cd10ae611f404a84470242135c4e689d919da028422b89d313a2278c4f08ce584f2328e35e87ae966b01bc03682f1062e049c4e648618d16276c4ee8cdd13ce17243e287b51926198c316807100de01440268ce5139a34044f5866b191619843ec8d0313a2028459a8cd10196240c4e9886107ba22e42118381075e328c14f4d0380e201bc1df842706621c944e74d018b921ed42a389411286219442d890711fa33b466889d30142274464f89ea991701c403782f1060a322a672c5c90f8a1ed42a3807300de01b4093812106660cf4178809513a2273c66888fb11fa219442d89071286167c5ba847d0e2a1ca46724cdd8d1633743f54cff8cd627aa66ecc9313ba276c331862d00de01b4026896905e21a2c66e89d119fe2734090832f0686025406189d3139e005c13387e713b61f0c4ee807300da018c4d5805112d233a44f08479039e0a8445c8861120633442e389d90e62128426b4cff99ba27443e182f10a8e172c0508cd111f623f4432885b120e229c67689d3065a273c67a87e699f3278c39589e099ef073c14d4cf58e2a278c398872b13b22784678c03919df073c1064ced8f9233b266ec54718a633c419d89d3139a032c2e585a1120e219447d87e719c2276467489e10f7e3372674c72b13c5338639889e29927031c4ed89dd0a8e198c316807300de01b43458c9313a21f0c67089e70f8a17242d08b35120e02540508865139a23ec4a081290ae60bc42238b750e2a137c39189d899c3276c31686630d16324c03089ab19c203a44f587eb05b62092670c9d100de01b4026896919c2034c19780c30251338606389db13ba151c039806f00da01844d5805112d2274c07587c904ce005c040812905e20b3c4628861121e16842d385c708fa276426e873708f2135a649c06f00da01844d58ce11926279c62980e9067604a2649c0c713ba151c039806f00da01844d587b50f8a17242d0890710ca23ec4a08573088e324c074812905e20cdc6744c93888e27742e487c50f6a338c13f801701a627346778c9313b2115c4f082bf03ce273c18c8cf8992727743e2807300da018c4d584df09ae1c542508c930fb133be039806d05e20c7c674c7d9139e1c5439484df13b1338e037806d00c226ac07380eb064204a2670c0c713ba01844d58095010203ac62989e70b922cd62a387b50f8a2cd266fc9db13ba151c331862d00e601bc036806300c226ac028804d12d2183c330868519c220e43438cef19be206467b8cf5018e02340758ce3003610fc21c84d713b2171c67480f90642279c09487c5012a2cd2674c9db0b8e151c037806d13a233a409482f106560cbc4e789e70e521f145ba85a119f70d4c4a04cf5903233dc4ed806f00da33d42e485cb13ce273409080f919d133de3d689db009a25a43da87c30f7e279c4e889e10fce03e437982c1010e02fa67ac9db0f5a33d4178807300de01b44d5896919ee27340908095010e33a4668801b01f20cdc67888fd087e10e44f389cf10b6135c4a189d919f31ca43ec4cf793b61eb467a8cf919a2025405089d10582209467882f110321eb4331804f19ee241c487886510c2248c4a088c519f6274c06582cd0f4633fc137823906fa275267fc1c30eb6013c4b4876d13c207b4370833919fb1c5c4f34cfb85e2314c18f89e7139e1c943ec4cf993b61eb467a866311f62194483882519f233dc0508cf113a133e64818861117223ec432890705e2198c67b87990f8a1f2467889e713a6274419483e3053e275c1c189d499ef1ea44ed85470b42167c065847d13a60b6438989e299eb01c4037806d0fd6109c09389e713ae27343da87c50b920c5c67a8cd111fa216c4a188350fad33d604a80a1057a274266fc60f00a20134343866100c2018c34288390c5a337c4124cf38f86325a678c7c50f92279c19189d299df01840268091029133b606585a099cb13744ec4ce380c226ac04680e699bf276c4ee85470cc601bc0368ce3139a337c4f387b50f8a1724675809519d2334415988fb024e21940638ce499d701bc03680611356048409482db19d5337e037806d00c226ac3f58cdf065e33a40908ceb811a03aa674c04d12d2021c0614ce3809e01342e58ce313ce1fac66f83ff13a20f243e180a107c633444e988fb19cf1f24065886519cb241c2d04ce38b960e043da87c519c6275c1ee83bf13a6274418280cb04ce02842d08cd799ae0a7a671c7c50f6a172c18b88350fae25044a1894510ca216c42e890711fa236c2d08cd101de0fda670c019002a183c338856699bf1fac1ff8061076a314c1f44cdd88ae15ca66dc66b0d6133662a38572989f01c4036832d189d335e1a988b099ab15940a34cd386721fa2668c5470aed2e865d086e0993701c403682f1060a326a667cb550dc133360fc8712999707e43874cc98c8a206a589c7b31625237e27c862a90c7218c46f4cc798c6202a662c0cb1399330e0658cc184de0b3257fcaff124d32fe1918279057532f622a86de99772d044e94cb98a96153458e4cb7962e0b3265ac27d04fe006a659c04d12d20aec161827f017d32c64b38099013e2c72252c5a3094a03fa428c95310a132be06585a2995b099c1664cab80e201bc18582f91916275a654c09d053d30c60508c30994f0e0c1fb4ca5861609a41c18b0a994709a44ea4ca18e6a) (ReplayFast.packedGroup 6 0x1b45c74933926a24ca69fc27b0f5d34ee3da87230ba634c65b28d2f915a15ca59acb3513a1349e41c86b299f309fc3d74cf58aaa16ea5d9c6bd03ce1cbc37e490392062ecc14f4ce1802a00642b34cdd859a2c5447d4cc58e5e1be25bcc2f119562de44e84c9b93d61a6c0df882299172c043e94b83862e0c1418889d713a62e0c4e84be59916275a599c7290fb92bee1888afa965b0c6464d89ce964320dc411485b90762f92342c85d07c6274c1ec89d7105a06fc316806300a201344f4868513be19843f9869b107a279c3e382ff0f6234ac4f08b211286216c4ab880318ee27943ad89d10d7e1d4413d8d3a96431f54693872313c627744ec88df8aaa2c0a342c9e910ba0f8c4e983d913ae20b441e89e70f8e0bfc3d888df120e255c42d894315e21a144f149078f561ea40df862d135625a44f28b210d7e05144f0862b0eba1d3c406838106f9237e4d5896911be18545998b6713c9237e0df89ab12d21ebc596836f0c5613d44f24861802e051446f485d837e20aa342c6bd13c106fe34581bf13a6241c13c885d13ce0c8c662868510c234bc027804d18a6162c15e83cf124b0f8c4124907837e274c34289d1120e27541f1868b1049241e69789e9198a275c3de81bf13a621744f3886119ba18b4614895710b6229c2f8868b0fce1fac178832f065a273467a89ce837f1a2c42e89e710c206fc2f887e690cb219445e82cc837f18b44308d2f13d2337442e89e7198a275c6a089ab009e25a438a8cf913a234fc1c0838913aa09ec4838ce110b6249469889df0aae184c3d7837d0d6e06fc11c86bf16422784059875d0582070c3704d319a821fcc69888030eba2782670cce110ba279c68b89dd10c2198c4848d46920f338442e89e71a2e2774430866312aa21944838d478be2190407c89df139a153c6764d3f9a8e273c17d8d451a7d352e2a287ae9a7f3504406875d1a7d33e638a839904ce0bcc6a389cf19f20a74459c8b310b6352645382069a8f1ccc4f14cf9839e33e2670c62d10c234bc4f48cdd10ba279c66289d71a8217143f387eb05e233844e680f913a20e6432089df0fe6201c6a2c95710b6350e46c83f499c3345c4ee885d13ce173c6704d418f7234fe4f08d318be233a43f34cc58d0a21744f38d2f13d2218441f8cc50f7a27442f888a4998b1a1442e89e718a2274c41f8cdd1a5e27a468b89dd10c218b469f83d913aa1fd41378cc51a6e201c4e88381066a350a662c95510ca22f469887c905e20d0466282cc9a7f1a1442e89e71a6b20fc4124ce38eb61bea628c83f00e201bc1ee83290849217666e8d2f13d21a1468b89dd10c218b403089ab0f62338c4eb8d351a7e35044e68c51128a21744ad8d4713a6327c07380891a89351e4308d1713ba337469789e90f62338c4eb8d351a7e35044e68c511282219448388bd0f8a198c676830501961e941664d4580e201bc1ee831d161a10744ea83810fea201a628c7c500e201b469387d3060a0c6438a89d318a2273a6a1c07100de107441084269a8334d467189d710c201bc03680b906661a1c0944d3f80de01b42e285d1139a02e419981289a6b274467189d70d0a18b469789e919ba1ec469a894310b6255c69b89d507b22184038806f0c821a2c4ef84230fe634f61c088069a6f1fd41c788069a6b34bc4f487b11a2e277466e868510c2349c178868b1955314662889e29a4f1f14039806d01ee2bc43ea85c50b9a278438a8d2699c734bc4f487b11a2e27743e28cdd10c234dc4ab885b128634d44e8830b01ee2bc46714d358d0a19ac69b895710b6250c69789e90f62345c4ee87c519ba218431689df0fe61a1c59a80f71a56338e3ea85cd13c21c5469a89d8966b0bfc18b8b3513a6273406980b919c534de69789e90f623374430862d00c6014461489d51a6e200c63b875b0eba27444f089e504f61afc69c87511a7713dc2ac87ae9a7318443a84d378d0a34bc4f487f30cd6277a614c7f5185134d6039806d08de137c2e285f701ee0c5c4e64cdd9a5e27a466e8d33905e279a66ec82d10c23374698c5f10fd5337669789e910c217c466e4d2f8caa218266ecd1713ba33743e48d2e99bb20b443087e71a2e2774331864113be3374697c9d3065234b266ec82d19ba34b641989d699bb0bc4452834113a2273466e8ce199c2276266ec0cb04ce153c2e78cdd0b411a1668b886100c6018432086849a571ec45788d298eba2c02693cb8f13b134964af8bc90539348e037806d05e20be418289d1139a1784690c0b902512e761c489d496c72d8c24a8b9d0f5d31ee038806f107631ea689cd1309b92ef60638bbc9a3f099c14e4d19812a346268ec06f00da0bc417f831713a6273406d85e1024d346e1a380b906993466223859690c3218468bc67113d534563ad86de9a27123c4f14d11891e1cc42f484dc9a1f17a43f64d0d81420a82460c9471181342e3df81cf053a2eb45b74d0981b60c9c0934d078f6a175c0508c890fb13416362875096f301c403782f105fe2de44eb4d038f6a175c18b87d6970701c40378b829a03013c4b481b303d5337e0658ced19bb0b3c649c90f1242231208ac11d022a024a612c0a1064627425b1c9ab12d21b1c5b1486199be276c4ee85470cc618b4039806f00da1a1c6498cdd10c2279c4eb87b50f8a172459a8c251282250c432885b120e)) (q (ReplayFast.packedGroup 6 0x313e3998c4e988300b46204c5580623152250c0350941126601a8498893b00d424e449f806a127a24dc035093511de0168476808b00bc022454380e6150a05ec0290179030601480c0817f00a405f40c38052030a12fc07104bd098e0388262834f01bc0d34041805e0102021c02f0085039601880e481cf00c407340e9806203a20ffc03303fd07ee01981fa81d700c40754473805a11ca062c02901890986038826083e300ac0f84201806608020fec03303f911e6016847888eb00b423a447b805a11ea0f7c02b03dd07b601581ec83d700ac0f54deb805237aa483c513120d0f3601683cc9c4b1ce43f64e238ba233b2710c7a304e2074c3704e1f848e098270ec2811b89386e35f876f0df5386602e83d29bbf377c1ec8aa29c2f00fc0934e1589e61882709c4f30ead384629d84d69c1f125c3894e0d89e61d42705c4f31a09382627985329c07380c3eb4e07807e04a245ac947116938163b787510a261be2701c957128538060c183789bff153c54a4dfd84660dda6fdc4970a6537e612682389bef19d4414491d8742201a43ac04b123a21d26fac54f0b3d37ce3d086de9be305c43564def8eb61bfa2d2c2670f92032c17b82cf192616926b5cd6b059d214642880069bdb18b431048e5927e23926efcddf104a2a8a6f5c08302c6030a6f4c4890e15379e0dc81b706ed379611c83769bc711f43854de1819627e26efc8411545255e4ac89571009377612483769bb715043564dd9846a0dda6ebc4870b752f8e01f8be29bab1ce43f44dd38eba20123f7c73d0fdd374624885ba9b9f13c42224dcd8a9e2a5a6e5c1e7115d37261bf837702ca2caa3bec76d0ea51dee3bd805d0ef9371e37086e30d72116a6e2c1f705cd370e52b87c9156137063e287c7149136fe0fc82ee9b7b016c02c877e9b77155c325881b18ae36e6310825902ca2d6c02f4db7830a06245b54ccb8d92332a6dac0cb0b9e168a6d9c7930f3e1f5c6d8cb53161536be32f865d00bd36b632c865b00bd36ae208840305cd36a602d805d0791369e15f82bb02de02fa6d2c3db01ae0ba26d1ca67071229ea5b4cb691b4300b437e4b35877e2cd26cfc26f0595367613287ae927324e43d34d9b806601aa6ccc029005a165a6cbc3e7104d36562ae86249b2709441e44d9184d2099c5204d8f8f861f0454c4d8d8aaa177c2ca4d29830a170a67ec1650c512d865d6829c920f10dc27c48fd805200b42cc48bd9a8227a46bf89e7105e33f44f589451a8227a46bf89e713c21ecc5b187c5037e013c4b489ab00a218b43c2864113b6151c2e48b651a52250c4a0879f0fea25644b089d513ca23f44ab88bd120e15dc3a98751105602541b683710c2a2d841ec83e30126275c4e980c705fe0b3267ec9e11afe33f2694c7b31a521f4a6c5c75d10053626134829c98f720ec1788b7918f6274a6c3c57317721b926c2c3e305dd360e1338b409b030ad437e4d7f837e35ec4f54d7d8f761d7422b880318c615ca47fc94711fd35ee41e88229af30a043d74927928e249a6bbc33513ad35d636289e49ae70fdc63682cc97e7099c6a382f31ae12d8e5b189e7037e353c5f94b6396c6277246fc5dd11bd35c64ad88c1059935be05982bc918f23844634d6d8d7e1be26b5c0c70b8535a60638cac9acf1d3c1bf4d2380c2013464dc08f028d2e7e4b489ab173d2d8e64d8b62971f005c24a80e50b852d8e4f18b8f037e25142ae85bd01c216ec4b489ab16c534763c28752971f35044f4882f0f622e3c4a2855d037e274c3e38d1d13c616ec24789d91ace1f4c3ea85d31a46276a6b3c55d0b7612544e9894112c222f44f286c51ace0be465a89d09acf27940638d6713a532d64b489ab196a1eba6b3c7c7059a099459c4d57867a107268ec9450aba06fc2de4d1388ae27825c7c7231a2627624a2c1bf00e601bc0268051193625145c78660928b19544a24b35876a0fa24a2cc9b037e01cc03786b31aa206fc0398c9b00de1acc6ab894513ba34746464945966a278464d81bf00e601bc3598d570e2e27a441687b90c5a277c3f9875d1006256c4a3894505e201b46a987d30ba2273409480b913a20c2c6464d65908227aa6abc1bf00e6326c03786b3166a27846ab8d4f19f9358e09089cc9aaf06fc0398c9b00de1acc41689df13d21fcc59a89e10c5a355c4ee8d531a9e34ac4f34d6198d61f726abc555037e01cc64d806f0d66355c6a84d5f83ea1c326abc1bf00e6326c03786b3105a2cd44f089e90f7218b46ab87c70b7616f44f589d313c6123c420868501b627644eb89d5139a17646aecc2918121f726abc07300de1acc41689df0fe634aa59acc9b037e01cc037804d00a218b46a089e90cc21acc4168b351aae27ac41e88410d0a279c4eb89d50f62353468e8c291ab730243ea4d598e561c326abc9eb037e15542de85bb0f1201cc03786b3105a27a4316883d10821a144f389d713aa1f1c68e8d4d1852274c4f1895b01b6123c4a389cd13b225146aac5d90fb92cd60df8073193601bc35989dd166a354e3e28d5193ce353e41e89ea966b06fc0398c9b00de01340288d410d6620b433089e90c5a27ac41e88410d0a279c4eb89d50f623534614895b128e25143ea830b1669353638a8723126a27626a3c3990f7a201a689c07300da1c546894d41993606fc039806f171f349c4f5493580e6) (ReplayFast.packedGroup 6 0x6010801f000203fa785c0db02493c2645c8c7f01fd3c1e23785909e0b071458e4f0388d21642780cb530fad3bfe63e89548a9b153404d85769dfb206c40c87790ca13bee35d86b910a1033e03e80ce9df31afc37d4ef7836e08da76fc6011dbd3bd62a38ab09de70a0c142894e9de3036c77846798aba3bbc0fc85c30cf23b4a778c5eb091e16fa777c1f9092e3b4a776c12b0c493bae22b87210ae61e845b7454b8862244a226c54b089a15ca774c5730d6e3b9e22386fe9dcb115c3714ee38bd23a32770c4570ae93b7e39b87e69dbb26344b68ec786823b1a1c5c38b0396362276dc6cd1db308c43a94ed78a8e168276ac0a3053d3b4e009800f00653b4601c820a9d9f01e40994ecd8d7e1dc437f4ecb807212d245dc1cf0e3e22ec6c44ec9839e1b8a72ec8b518d60a7c3eb80950b8a16526dcc81b102e36e43124dbb9622206267ec64b1036205c12c855711fa36ec67e876d0eee017c0b2816f0c521664297890699fb192c40d881704b2155c47e8dbb19fa05bc02f8b5b0c52020c72e4cfd84b2155c32588fd0b2a16642fa852108ea017c21b8cfc991332243eb4ec78bda1faa762c76d15a915b615087a10ada1b92761c7250fa93b065d682a09d7f06c437f4ebd8e562fda75dc54b0a9a213275cc72915113ade2aa85e11d6b036c2de4eb3812a0e0c14f4eb183861bea757c1c30e013ab637e86f904ae07aa755c0db05d13a9e3b68ea71b5e205a754ce9f0fcd3a9e3bc86bf10323a9612587529d4715e4150844703862fda750c1fb003206bc5b44e9f8e562b3a74ec30707e93a6e2ac846908893a6635e86f890af215c4414e978bf23a5619787ea9d2704bc58e4e918bf23a2a747c9a913d62b546238a809d1b1cc43f34c4791d2197c32e8b11188d277e4ef8013001e004448a4e8b86821faa003c6bb000d23b63fb8abc91d3205c40d83c31621238e22e88e911c51206316875b102d001e240800711d93a2622c85729d0f3a1c18a830b14153a1e508830f14553a167428303061e289a742ca0b05f228324dfc383137d3a0e340868300253a06295853109b939fe11a8dc89cfb02ec1de82bc9cf739ec506831913e139ee182830313d939e60c181489cef0c6473ac039041939ce563871f144939c623886fe9cdf14bc736c7591cd726cc11b4e698fea299a733cdc10fa53996298852f0889398e01a80310b7d398629884a09cbf1fcc55b4e5d8306051a6d0c02b1b41396e0158029057d39663668e5784fa1eba72ac7f514d9394e2ac86cb0f5d39460c380e69c9f11ac26b4e4d88c2135a725c18701d53926363870a9c8f1c6c3928ac29c8b0af4161827d03d9011603680449c87390c50682fd13d9390e18982fb13e139063ae8ac09c7f0024005828a9c7b27f40658a4a9c77165c0b88590969709fc5a54e3981c20ba271bc7f30fea298271ac0b9024538ce21b846518d9272600a827f139138c6386871309861d1a717c38f0fea1d744e58c67100938b6145803100660bb2715c05b028d38a601580290585388601a80330e2531b63a889b30f092e3e5298951036e0b9a4d8c1b11361272e0e78b72939302cc4e3c2bf057a09540f649c58aae13d4276861108ea16424e1c5f513831cc43f649bf84d20c1c4dec1cf053926ee17d83f4937313d422249b78bea26d639b87ec93671d441268758936309240f549af98da0fd24d6cafd0d7e11c427b87509357099c71049a58abe2e3a4c8c833160d006e4c6801a92cb26244d54961930225824acc97912b1254e4d2895292a326844a8494f9352253a4a3c99d128d24fe4c2893e927b25d449e493b92da24ea49cc999127124de4ca8936926325c4498492192fa248248ac991122901ae4b4806a91ab25a446a402f804e00ba022c0270089010601380408087009c021406b92ca01aa009c01300d50046008806a801f003c035401b937a006a4d5c9bb003525864db801a92b326cc00d49539392006a4a8c9c70035253e4e5801a928f271400d493f9372006a49ec9b1003524ee4d6801a9273270c00d49379382006a498c9af003524864da801a922b26fc00d48d59356006a032c065003500d601a801a806700cc00d402f805e006a033c067003500c6018801a80972354025400791aa001a42cc93110b1215e498885690ab24fc42a48a1927e2282440c93f110121ae49f886a90ff254c43f47f992a21fe23d3c9470f4d244e4ac893880ff256403f490f92b22452466c959119921ee4b0887a90e7258443948e192c2244a468c8e111a12246470889090ef248443b487d9242243a3fcc94f0ff11e9e49d87a690f724dc3d34879927a1e9a03fc87b00fd21de43e807e90e721e403f404b90ee012a438c87100952166439804a800f2164003485790ae001a42ac855000d2d9e3668b669c431e447104d0b8e42342a698c7b51a61361e3df8d869a5720bc6954d078622341a5c7c013171d21862b28860960f1ee45834e058d7e38126dac7c91b6932463df8c9098ef1ef463b4dbf850636fa6d2c3271b4934de3de8d3699570bc46554c6985fe31a25b9c7bd16e5029e01080a68153008405441d78046075a0e9c02303a5075601181d488bb009422e445b804a116a01dc01f007500f600f803c814b00840524d0f8e6e343a713c335115d387e0388e1e9b970cc46e54895806a2252622c02d1889)))) (q (q (q (ReplayFast.packedGroup 6 0x210c67788fd103626241c090330fd21fac2ff85fb1276261467e895904f20a0449e83c9202a0c3481cc971206b305449c50158f8600340058009202a3fa267ec81b058a40d44ba827b19fa26a281ac2c52006260417e83810f5a23f44c48265206a335a819c84319de206c1c088170eb61eb447e8989131a0994006800b00120bc4153893d0f8640e44bc90330cc640ac4ca8cd712da17fc1a187e712621c540e7829d133222dc7468b43130a115c7644cd78f86151c2e580a119ae33b281ec1cf0e363f6c61d5039854e0154029828106520f22677c843001a002c0048cef127e17ec746893899df19544c4898d10860024006800b207240ac4ca87bf05e2151c31682650b8e115c2b988fb162a33bc3f385ff0d0e24ec4d4882705aa25e481dc7c9168133be4c686551312171c0049039205626543168029004e1f9481d86630d1a33bc4b6832f1c96048281dcd7b1351361e3df857312022d0c36f8d870eb6073c40c82a712e940e642187eb0d0e40ca677c5470f7e115c2b98901185623ec1a98715001a002c0048ced133225643998279126224f401c830d19dd40de4ac827912e9337e2a78cdea06b198c819cb21135140c61ec883f104d40be006800b001224e2815c7ab005a00340058009005640aa816c9952057404437e50298eba3b22813c73d0fd9409602a805304f60cec1e78e28a047028c810c45908a22c7280fc3e5203b19fc415501b8f5600b4006800b001200ac614892104f624f41cc90171019406641f89a8a02f1d6c3ae86ff1329405622b9013932a40463958938a01f00340058009201b1cc449c500b87b22092804c52f0c51401e006800b001238fc1538b6d19fa24ea802c18107d1400e0058009077e0ebc14550018f5a177c6cc4cfd906e38fc4bc8265001a002c0048e290fd60efc2e2898105fa2c8433189690ce2006a4b4c969001a002c00487c901960b34462887d19da3b5c2a7896519fa24527ffc1a70d2605ec4134ffd8f620c6407b4f7b8bb63dea7fdc7710ede017a7fcc33b1fef02e415e478380b601643c14b058f7a2c127fac43f0a5212827f9c3c5078e017a5b8c819102e0f141e38b709157206440b86fb02e622aa7f8c3b7077236bc02f8521102d3fbe67e864b1036205c1db83b90a42017a7f6cbb10af13db62a385cb1ed93fae331859e9fd3151c2e580a1120615e27f3c24d06f93f961bc824b06fd3f8e0bb86ac9bf337e41be4fe183ce1bea7efc7b907320c1c0e78fda9fbb2014401839d0736141c29c4fdb924e22d43708f938f460a724e2c5571f1619047918625138a18a2207c655102e206c12c8f9300be147435586b5081e05f60be81a69f2705ac0b78f929fb30f8c1bb487990f21b7a7ebc1e70ee21dbc15d82bf02de017a7eac6bb04d61e9a58dc1c916353f4e3dc839f0ed220127e8c6bb04d6244a7e7c32305cd2ed63e1838f0c620a7c5da85769f9b0ccc4574fcb8d0220aa7e4c83f1d8d3f1e4208c1a9f8b05fc0724fc38d8e3f0636489468aa3154423f85a29f7f07dc19682289f7b025c136829e986b16542cb817318693eee39d803f09b53ee637986f50a4939b63d58e6c9f6f1c7c3ea4f5388d63d4a7dac011002600c27d9c1a5025122ee18788ba9f6300a4016859a9f5f16fc29888949f5b17642e78aac9f5717c45c94fa98a92182a7d3c08101793e960d284209f4719543208aba9f430a7c2b787d69f3f175c0508afb1f3b2d4c14f4f9b8b923b5a7ccc71714353e5e0d681d486b70d6c2d14ce38386338a748c8491d213e56128825e91a323444af4c65861231927c9c8430caa166c35a86af0a5614643f384cb0a853e466c685970ca63e3e25d8f8d886a11d27c5c5570c8216527c4c43d1f0f14b424c4f858d5e1ad429585429ef32ed42bc48e991d2196c7bc4ed38ce619bc7694879968621e27c1c06f00e62d8c3584c178eee305a7c0c1a5064e108247cc6bf0eda00ac01686fe837f06fc47c4f7f805200b44c486550b3506fe0378073037e1ad27bec6551ef715542ca4d09834a179c6844f7991d236ec1e08dac91f301bc03986b28a7314e402588f8964b2c944364f7788b21d7c7644f758d7a3c7a7b9c62f0ae53dc6187830714f93dbe1c183f49edb02842bc4f6b8bde19042ab8f069607178c5814f6987223d9e3b288049e5f3cbc3a94f65886e3d8e28984749e2b1cb478a4bd78bea1cdc2378bd70df93d866cf8a569ebf30ac103486b90d621c27aece9f0df53d6e4d887529dcf070c7734f598a9215ca7abc1cf040d3d5604a85989ea715542ee85909ea31af43a24f4f8bc216527a6c7a90dfd3d2e2ab864b0b293d2630089b49e8f301c45f4f458df61bfc39b84729e870c346324c6798ce0a7a7a0c46f0b2d3cfe2a8859e9e7b151c2cf4f3b8e622bd24e0c60113813ce6142828312c13a761c18e9c9e6f17d47834f358a5a13e2792cf250c413cce37f8f3193621d5a797c9b10df53cb62b282850f5d3cae1418f298d9a1eba793c03909613c960c18628911f2afc4478ac09e47058c04180bc9e43233446c4f1f8e5a2bd278ec76d10393c6e0e282a099531db437f438d84d20e346544f1987220d5a78bc9d1001e004c008893c9e2b1af43ed4f1388de2fda099c5550b2d01f603e81329e2318f442c89169e1f00444984f0d8022254257fcaff1009154e03b85530b41) (ReplayFast.packedGroup 6 0x210433588270c4a0f7c0a350358fea40dc006800b001226f44a8882f0f620bc48268943180e20141c0838f20694136005800d001240bc4b082f1137a254441787b11b4200a4013904f12b209e4823893d0fa60c44826504f80160034004902f12c20bc44de8951105e1ec46d08029004e1f1c18287d3209b25b42e28fb2a09709e44d49049907641225dec00d001600244de89510f5a00b401485c50bae2ef2824ce3f1049411e0058009001a09e449e89bd12a20c3c4b8831112da40bc4b082f10f8a26a44cc801b1c7e07dc06d82eca08b20ac4d45043801a002c00489bd12a21eb401680291b32166432085c50c5a195448a89530f6220bc81b8b590fe62c026d0c00d001600244de89510f561c5438b8da0a00f00340058009137a25443d687ab005a00a40158af1200e26542e286fd0b2e1c544c487b50fa941062f385bca06f1eac80bc02d0056405a81ace2912e92c2e0e88395161540be006800b001226f44a8830b05fe40da5dec59712c90b56006800b0012208c412866303120b5471f8979066601ac49d8681177a263236acc070daa200a815c57105411b565d889130daa15ca803c00d001600244de89510f561f5c3ee87b30e2a36866d089949c7f0f641ee8e3ea0031edc38f81cf199f333c3ea4e238cee01aa6b9d033003533be0148027025204940c680c71ae52ef6006800b001226f44a887c704ca1eb4016802901960c1416688c510fa388c7cd854f12ca24543208598937b26f44ba8cef001a002c0048bbd12c2361e2f288a5909222925dec9bd12ea09e45de8e2904f6014c02a83f1079e401c4d44bbd99de179482087e10e2a26f44ba827912f209ec4be8335130200340058009067224c419d893b054e0bc46779001131209943d68999171a1cc44ca89850f7e175401c84572056254c40d862d0c8a24542a48d870ae61e5447d8901162a23c41668bbd096140ae1c487f51066307c4cc88d9171a301c6e989949d831ae435d884c937b0024005800d137a254c76088371351409602a802700564066130822ca023198c42d89a89ef3115c3e18b6f05421e847bc500d920615d27e4c5ed1dbb0d0c3f54ec199de31e44d44b6186ce1d4a4dec00d001600244de900d207e33bc80089892022265422b90251f9226f438a87c30b3a0994006800b00121fac5b0839912c23b7419f80a10baa24c480c81cf10023b043714b6199de40044c49011132a115c7e489bd0e2a1f0c132800d001600243ae902f0e6624c40e78b611d9140464de800d0016002480850258bca33ba80cc7c3001a002c00484570aea24145e482a1039e40927e4d02b05e233bc006800b00121fac80c896d206625e417989611f9226a2819c029004e3c2a80cc00d00160024184901912c140ae4de8cef001a002c00485ed12760c34812c97120371ccc49c49bd99de26f41789028937b33bc0168027001a002c00489bd0bd2136c80ac48f127126f63d58da1132a33bc8008989130a115c4de88b711722d0c5df9015203625c481290298bca1fb2812ccef200226243d6800d001600241a1832d127617542ba862d0c62245433386250bca3f142de501b8f5636844ca8cef200226244c28457184640a280ac985137a22d44ad88b716861eac6d0899519de40044c484570f860994006800b003a0024050809b014625b42f687e70fda20b41a08343130224c41cc901b18463b2468586390ed2404e35c86bb163926f63d58da1132a33bc80089890f860994006800b0012404c050896d0bda1fb41a08343130224c41cc89bca02733bc80089890f860994006800b00120a7c1cc8c0312c133be8158cef1329403e35887df0d5933be0058009001a403c49e90351312404c49d8cef12a61eec819898d04ca40548128fe908ae24fc2fd9041a07e1f9a812d0150012002c0068cef12a61d74807893d206a2624809893b01421eec8198265073225844cc8849182a1f9c49885fb039e1c6c4c282a108ae22dc5a18ec8a02b0024005800d19de254c807893d206a2624809893b014226342e587bb2066099480a838f12420a044bc80cb13321ccc3988931130a073c01c8f099e120a8280ac00d001600247f48457201b403449f5013801200a401385ff202a0cbc81f9013031a048472580eb030a40e2809c5ff207e1f9c80a800b00120034807893d19de254c1a0898107320d0c498903513121eec819826510660ff446d88b5053a073c809500f99de00a4013900f12da17fc812833b1f65403e81a8989201e40fe41e89a8a06b1eb42f88d98a01f09944c6827912f2032c3e4903304f625f481f82cd118a21f445f8bb1001a002c0048cef12a61fd42a385cb0b4611f482087e72026172c006800b001240d4807893ea0831eac3f2870b133140fe004800b001a33bc4a9827b12fa1fd413c89792066263413287e90fd617142f885fb1312261481f88fb202640d63dd85470e2a1f24006800b003a002422b89990e6624c43ae88790d721aec81a86e3039a15e466c809f013218e458e503f84f225e406587c904ca219281cc827135140d606587c910ca248a819c00900160034677805500a60bc4819897504f609e47148979079e212445285ff12760c0481c503385e233f44b6901596da26a267ec00900160034184830d12c225c4424903499df263413287ad00aa014c006800b0012)) (q (ReplayFast.packedGroup 6 0x240c4d08cb7053a0d0c49881cf2059412e014802700120494094817901d532de45a895b1066201a594c7330fd9240e3d483990f7a00b4015883118ee256c45a8c6b0f4e0a743ea87150da6412a343c97904ce0ffc4c082f3001a002c004890312a21f1c594862d0d0e254c80d896519be26342e88979165218b4004800d00160ffc4c082f304ce240c4a887c70d0e254c80d896519be26340658cdd196e2bea66fc02d0052176c2aa85928d0f0024006800b07fe26044bc82f312062544594862d19ba337c1c086871035337e3db87c704ce00a4006800b00123e7c4b28fb11ef6171466f4cdd906a2602594c00d0016002448189510f6e25e43e383ff04ce26041798cdd131202842eb904d122a15242bb8b2911f54136004800b001a0ffc4c0890312a220d4004800b001a0ffc4c0897905e6099c48189510f8e33744c4901b12a619142eb80a10f6e03b46818f9f1912250c1c085450a8e2ec400d86670c4a3f14826893f0bc62e02826cee1132a3c744ce501b8f6e20c41cc8f9e99bb00340058009120625444bc87c704ce0ffc4c082f3005a00a466e891520ce155c32089530b2620c42e285db19bf2bec4c6894110cb032c4324cdd92f200340058009120625443e3826707fe2604179901b13523374338898d0ba2337a80dc663135233764bc800d0016002448189510f8e0ffc4c08c3712a620c43f98bf3018e032c5f4801a99af177c831490392f2099c1ff898105e600340058009203626343e480cb20ba210c83087c30142172c66e8cd712060a7c25286630c5a22e449f8c7f0bf603f40c686ae99bb406c4c6905d20c2172c05087c312f2032c3e4826707fe2604179907919ba4132252c5470b9602843e184a4a0bb25e480d898d01961f2413383ff13020bcc006800b0012254c3de839920ba17142f885fb131226140508547094b3fa414f88b111720d4c63f84a4a0bb0ffc4c08009001600344a983990f7a25e480d898d01961f2413382f300524174316890312ca3e2c48a87f317e60ffc83ec8331301240e05085cb1206325a82ec3ff13020e643de89792036263406587c904ce0bcc01680290b362624050905ca0f71fac3f38739068941e6006800b00120e041cc89531086206a80dc5e501da40fc80d507790661d744064ee18baa3b8280dc3ff051a003400580090fd61f9c80d834487ff0ffc4d44f79839e1c847bc50758f7a319c402507383f61c32838c1fb0e25414e016802b0e2a414a837c52d0e2541b63b38ec90a16200a835c07902613d9e1cf8f66a0d30cf47d94cfb99f6168a833c02d0052192c683c5570b310e9605085d70f6e0074683857902be142c1d288d390b2234a7bfc009001a002c4b285f31efd41963978bf6a0c715546cc5061801a002c00489650be23dfa82fc639100541761668bf197e20a7a7d9c029004e3eca82cc5ff1f650ffe1ff905920b721044124e238cea388a82cc3df209319d403543ff92f20ffc41149bd8a9241221ffc00b001200341ff893d105a20ec41f895312a21ef43e389bd18261f544a08b15001a002c004883f12a2415e3e3905584ce0b2a1ffc2d5005200ac15f82c120aa0ffc41443a390b2234c1d1505585aa00a401582bf08220b02609c715005a00ac38b8c12a0a72fdc4cc5051807a03fa825c6fd132941260508bb4a08f34f41605039905e1ec43ea900790f62502714c3d9075e0dda6d0c2d5005200ac1df82c0978f17142e98f7e937b0b5417882f911fb396c4ba42e187520dda16ac2d5001a002c00489bd12a20b844d4883512c209e447e42d5801a002c00489bd12a20b844d4883512c220b416a882491fb412447e4bbd907626a2170c009001a002c714895911fa0a0413c805500a60b846d0881b20960f22170d05113120024006800b1c5225644de89510052009c5de896d05c217142e4801b01b62f1c80342e185c2368647e8687907226a2170c009001a002c47e8645122a38a44ac8279127a36844a1828112fa1fdc1328bbd12da23341708bd313010b860148027064e069408f812905c21a1c81c4da1801a002c00489bd12a238a44ac8279127a1edc6d087dd208e1f4a5ded051131200340058009137a2544714895904f224f43db88fd1b420c445de80a10fba22b4826505191fa1eb401680290caa1662826c00d001600243168645122a410e2a4857699a31ed4668415787f6055c1fa50418a0a141c66c5037a05e0fdc0ac815519a140be0af815b19a1401e3d69040a00717ac2de4e299c52401a1b3c367046d38fe41d88189c530b1447e800d001600244de895105e240bc17c896112ea400c71442d591fa38fc80182d51c51401e132800d001600244de89510f8e2c6480348fd801a002c00489bd12a2254c41788fd124209ec49e828112f20be43e390071286301c81b87b10f5a410c3f989a9122a19ac826898107322034316862506de20aa821c009001a002c4a988fd12420a044bc827b127a26f44a882f92086262441787c7200e250c60390370f622c1440189610c62245482689a8a09f064c081504d87b2210481ac66b104d23f6006800b001226f44a8882f1b421eb481a88fd12b631ac3ee90070b8a2ef43e387c5135225b44ac801b0ce23ad247ec7f506a240dc006800b001226f44a8882f0f621eb40298803100a18b41c488fd12c2262431889151352) (ReplayFast.packedGroup 6 0x24e215cc8f9132a1efc178805705aa00a4006800b001200ac4cc909f211e3714498830f0571423e847909f85e2015c02a80270056260418a8971213b07dc6d0c26104450ae64ba8da10572254c1c083a90eba411c4be509b83ee24e284cc75b0ea101ae0a1806b212f19f441550958cd620aa849c71321230b942e1508f9dae015a834ced712c1419606d85e7170136661f1882a91fb172407b48f9801a002c00488fd1b32254447c9045905e254a75ec3e700d5388e02b800d0016002441a89611352388c42d4d99801a002c0048d989cf3069c35948fd801a002400588fd1342366649c802d00563af25e3c05705aa00a40158323057d23f602b802d001a002c004802b1b3224c447e89990d7a1bfc3ad8e79208a2f1c4a987b113520f741f1898112fa1fd4831c3f5100a414e60388d8978f411473c8999005600b45fb872d130a003400580091b3224c447e905300ae2f1c3ee894d10c626a41ee83f5130123e647c899ca08b405c4d44e7980560034005800900ae0b540148381058224f44a388f912a60e641c7896112420f542578379208a014c004861b1cf1411e3fa880491fb0b54178830f11f93666006800b0012366449c4f4d833a1ab276bc3dd1351374e2e2898d0ba241a44b64d99805a00ac8324ca98d7e32a2611cc930b45304e7ee878691871d741ff468788922c721ffc7b508ae32443d0857880af00340058009118625441ff8981106a015c2e290630d0e25d416a80290056304c16087dd070230f2600c79f059525e6006800b00123d32461c00d0016002402b88c30bca006a461c00d00160024343897505aa00a401582bf067224c419d893b00ae418c4bc87c90196300416688c3185617ec4c28c231da130061ff8981001a002c004868712ea0b54014802b057e0b041c080570fca418c4bc802d0f3e1e441378921211a254c41983f511b2301c40289990eba300264ec039117e230c4628bb111e231fc43e8cd91d96040476b862d0a6a25a60c68c9c80af015c4bc87c713420024006800b0f92006c4d48815907a31e202bc68712ea0ffc4c08979001a002c004896904de24848468953106626a4004800b001a1a1c4ba897912d209bc490908d12a6418c1ff8053208e18b47d889890c62366448a866b211e0e046e98951102a253443180569ba720f407c88270d5e0f940d340578f220024005800d0d0e25d44bc826f124242344a9879f100a1d6c335906307fe260401680570056374c1fb8995031a1bfc35687a90d7e188429384f8a11f1a1c4ba82d5005200ac1604dd38012002c006868712ea25e41378921211a254c3c8879f1ba5423616a80290056422e1da82c0a113032c168504792d21e443cf868712ea0b54014802b1b32411a841c38105813666831868712ea0ffc4c082d5005200ac4af88631b31405e711882a9e9b1d7480b89470d7e26524b4d06307fe2604006800b00123d344b4883312a525a6343897505aa00a401590631e9a0b041da800d0012002c15f908313420cec49d882d12f241844d48b210cc619c44c685cb12d142162e58ceca107418c7a683ff19b9418e343897505aa0bc472d4f4d8d0e25d41ff898105aa00a401590851182236c6cccc2105812056343897505aa00b4014800d0016002401582c120c61ec43d987b512a626544b28fb11b3220547a6506385aa00a4015868712ea0afc1ff8981001a002c00487d70faa420c4b88337127617448315085859625e2841c71f20a62652831cd031207240c00d504d8f76412e31887f3100d40b62a486310aed3e86133904c9c970e540e5829c99df250458a905497e7250458a8d9e82671784099488590de2212481d06312c91a366a28d468d0f0ffc4c0800d001600244818953106626a4004800d00161a3400d867112f21a1c3e38d7b13411a1e004800d00161a3400d83ff1302240c4a983990d0e25b42f3897904ce0bcc5f987f3122a2e0406389af05992fce4bc826707fe2604179800900160034481895307321a1c4b6868d0036179c67789a90ce21ef472580c7021e0b345f988bf118e18b4409894d1f621abc4c4883d1f422542725c3990bce00a4013800d001600240908be9170206344c4891507ee18c446c8c071a8d240e4d48009001a002c346801b0dd719c461b468da05a26a441e88230d0e25b4816800d001216742ff904b068626a4842883d0fce240c16a802d0052009c3358e4b0ace048484187af0d1a1a5c730881709ae1bac3a15085a05a26a441e800d001600244a990850fe62454843c66b104542161ff898110660ffc4c08399205a26a441e800d00160024343896d0b3a17fc82583431262240c4c4854712f21f2413382f30052009c84283f7031a04840638e4b17e618b43575085873226243e1800d00ae00ac46d88d9116a1e9c603829d0d6e2c140e7875b1e8a2652841c2d5001a002c0048b39128d420611c837c9e0b072c7824ed58f860e5c76a507f81ee41e65f683f6994f0bcc653505d831a0fda816c3ff001a002c0048951130220d4816504d85e60b2a816c3ff130225e41798903131217243e180f712822c543e4905492071a1c4b6800d001600242b485f31efe254c7d88641122a1fcc2a789031b3132de36987d492071a1c4b6859d20963ec431683ff13020e643de89790f92099c179802d001a002c004802b0f52))) (q (q (ReplayFast.packedGroup 6 0x1fcc3fa89a9122a24841f1806b19290076004800d001623e44ca87c100ae2c9415c896106520c944a889310e3e073c3ee8943190a204c00e829d1b121e8c49086e10eb61d74005800d001225844a983af0749007615c800d00160024592805712c20ca44a888f9132a0c94498871f0fba25246158943102632140e7810312ca1f0400e8bbb0542027404b8bbd0f421b84372850d085e21c44728e7708b52ef61c082b9001a002c0048b2500ae2584194895111f2265419289310e3e1f744a1890f190a2ef44a98cdf13521d6c71f4cdf80120034005895320ce245447c8995039e25843e08057003a3b24370879b0d761ae442a88710a16140c8088608977b0ae4006800b00122c9402b832912a223e44ca832512621c7c3ee8943180e32140e787c1003a25e4370879b0d761ae48368b1c97770e0415c800d00160024592805712c20ca44a888f9132a0c94498871f0fba250c64281cf0f821e8c370875b0eba0e96005800d001225845de8952820723e44ca87c1164a0ae402b800d00160024050810312c20ca4192895112621c7c0e787dd128632145d8881318be0a8414d87a30f4a09a43708577048a20041d24103814223e44ca82b9001a002c0048103213e22dc4098c2b1286337c82889308e431f043908457177633c2081c0a111f2265415c8103039e392c453905191f226540e782b9202b1c6c1034ed58e6200b4013848f0bd2136a725c8f9132a1f0400e8bb110260a8414d87a5072e15e422c90148207266459282b900ae0034005800912e20cb44a88cdf1286252c63f810299bf0034005800900ae2c941968951057223e476b8994820725c405088f9132a1f040168027001a002c0048bb11026040c1508ed50392337c22c845708a224fc82887350036123c8474cdf9762321447c89950f8215e472587a10e2e1b7a081c0a111f2265400e87a50af2116422b845119be219c436803d031e040a828c01d10da21bc42688690192414284fc39503a20a6a73cc1cd040d3986029802d004e003426f84d70fc2128473080691cf1426e34d8624a0d30e0c4ba82d5005200ac841501588a2337c4364f7981c60bba592cb251352210459289a910be015a7abc3dd1f8d33c60e78f790f462dba66fc01d04da09ac4264bbd977a2062592c2d5005200ac66f8985164a41a266fc00d0016002467889511eae0ae447c89950e2e1f744a4893312820d4c66f898900ae0b544d49015131a1f142a3909b08fa168c063899905d2123475e509b801a002c00488f9132a1c5c016802709b2136c29a87870eb6251c84d8ebd0d46209284dc05700aa002c295852710561d541f18236a02b00b40139015211f178c26d5015801a002c00490149d7b3af402b4b259eae0034005800919e2254466f898913020ae447c899500ae009c015871d0fba250c6428bb110262c944b8909b04513d5e01582d500523d5c834c2bf12e93bae3df8c910f362012725c813176223e44ca87bf003a15e42ba87a51d76143c76a886c964b23e44ca81cf0f7e007422b8b6f1dd63b243d087a30d761ae428785791daa392c5924f5785720034005800919e2254438a87dd129230ac47c899520d23d5c4985069801a002c004893900ae0154013802b213933c647c899519be26243df82b9001a002c0048e5b127a41a44a988430fd61fa42ff85fb0bca1c5449d8985131a028422b85470af224046158cf0a0d3337c4c482b91352002c004800d1cb624f447c89950f7e20f4492897d1c5e423a492c92500ad337e4d48cfd19bd33c64cc8fbf19e224c267ec5f1107a1faa66fc8f9132a002c004800d1cb624f44c082b912a233f466f862d0caa19044a989150fe631dc4ad8c6b1daf1c5c3ee4cfd801a0024005895119fa23e44ca8e5b127a1f044c082b9131a03dc4a18c071dae254c83489a911f2265402b83e312fa1fd44c850698012015c16a89a905d24126728882a9daf0034005800912a233f402b82d51a6a0ba46d0ce51186e26a269ac05713520f9c8248c3699fb17cc47c8995001600240068e5b127a1f042b489810572015c8198fb1131a18b407b8f7f0c82250c4a98915180e1fcc63b42b9801a002c00482f10572259467e89511cb624f469a830b130134d6006800b001224e4178800d0016002415c896519fa254472d893d061e25c402b82d5213d33f6178800d0016002472d893d19fa1a8602b8029004e3a5c2fc81290d423ec215cc2b912b631ac83489a1214e36848528d349b43015c76b8da0a143428402b50a78016002400682f10572256c63590691342396c67e893ca14317b48194da18016002400682f11cb624f402b8029004e26041838971214e3682847d0a112e1368602a80270056368269ad08f12e10ae615c89a11a6a26a267eccfd127534d602b800b001a0024854896107ba34d2854c00b001200341788e5b127a0c1c8518970a14f0b942ff8124a11f0034004800b05aa0bc484750a585e2002c004800d1cb624f418389611a6a26a272dc2d51cb5428e00680090016428649c8fbf80ae009c01587331f7d41a6178805700aa009c015899920d225c40fb822321420982834d0a300ae00340058009062a41a2851c05711f226544cc82f105aa003400580091b8a0ba4498871f06322d944b687c501b6006a850c05705aa266484fc9a907ba3712847c0571b8a) (ReplayFast.packedGroup 6 0x3e062ef85909eff148c0b9805e9ebf09ec7fb4f3f93520f1c40d4cbd8f721d9c65e4f0b93a60044007801312b13bf60c380e49ddf2b6c76ac83115013b4e1658a549d7b09fc362827d177609e413d8e6d0a2e10dc21e871303f62ecc3c24367878e0afc13c8367102226a403089eb166a20921b3c27d0d8a0d9c3a943ff8ba60ffa753c02500461b8a74ac0b30176052273fc5572012315a728c08d1ca1398e4e680110026003c49d4e618f5a0b9c175818501cd396e26f8ff509b5392e3c68f929c7f209c72882ee9c5b133c6224e23809e01341ee83e3079116a63ac87af0886021c2c086190b52159a710c2bf1ba7021c5924dc990722662081c1d10f66040a6ddce5311a92dc62158f3e801300245b84db980123fba6d8c0091fe136be0048ff29b5b00247694da780123ed260bc009182d36860048ffa9ae700246dd4c478012311a69ac0091fad22ae00488aa986b002461a440f8012103a66ec0091b71336e0048efc99af00247774679801219e25f3c0091d4d2f1e0048e7e80cb00240324031801200c25e2c0091c59019e0048066806700240194bbd8012398a01ac00900692eee0048e20972700246d74b2f801236b2595c0091b912c960048da6964300245f34b1b80122f12328c0090ca1017e004805e9623002459549a980122c424d0c009165d2666039806f19b526563b689e4931b148423a498580121eb44c2436784960d9a4c4c25104c125d600487ab006600d44ba49858bbe398a4c0c165028d25f6238859892f3092411b49758e2a1c3c49c49719226250c3ec496d9206251a4b4c3bf02da206a492c1670291245617c87c704ce36c43ea4903801200cc01a86a1127123e613d8e6c91d30af4160833903d91a863628712805b002401646979072205a1e8c3991019015e22c84511635014e2d0896901f900b642388e8805307340e38b1c804f0c941ea8e1c803b072413582a08017032c07e40099352002c004801d105a00b44d0800d8bf63a32005c057001200a42ce801d105a00b44d085fb0fd63a545c98e610a7e3af4412400980a600240168bba8013261400e8053001a002c00480271c4625421d2c8ad0af1009e00e882d00ae009c4b682d58bfe3a52013c00b001200345e3893d11f226540148547004e02848518931061a1c8202ac0a10e41014e00e8009001600344a9907d1352015c01689a10652396c02b83dd0052167400e882d05aa0154029800905d224941e884211f0205e40734029801a002c004801b00ae0074416802d134217945c98029130100b600e800d001600244178e2312a500ae07182e8804f007402b800d001600242e2802712da00ac4a8802d003640cc1938cdc805b0034005800900562544013896d003a17247bf90448057009c4b685c5003a20b474a8056804f171400e882d00ae00340058009004e26242e585d7003626840148b9312c100a6006800b001200744198953135219c45904027803a20b402b800d001600240158953004e26847d5907c804f0024005800d0056254c00e80570ba220c400d89611eae26a200ec057001a002c004801d0b8a009c4ba802906460c844a8893b0bae17444814029804e396c4ba4027803a1714006800b001200b41788027134200a44b686a11312245449f8fb313020c1c4b8873d204900a6014898d004e268402b800d0016002418485cb12c2259415cc8491f5500a601389a105e21714006800b0012335c8508989127624541868309127e25c44b088490fdd009e17885c500ae00a4013800d00160024185830f062225844b8896d1e16374a016c01d0b8a015c0168029004e0034005800905720e944a885d30bae172449f896d0036036c0908999091e170434b84d6874b00742e283a512f924562e28057001a002c00485d50b8e35cc4b643a58572007402b800d00160024197893b0baa172c49f801b1daa24e215cc8f9132a1f0400e85c500ae0034005800912ca3ec4316802b12a6190448a87f30572200c4ad8979134225f4194832d074a26024bed03f0fd525e6004800b001a00744b2802b12a617147d88641122a1fcc31688f9132a015c69589a90f8a266400d86711d6e237c49d85d913090ae600e8009001a002c4b289790057171432a8fb0803b0024006800b11f2265402b8b25003a25b4190893d065624c40e7832f12a20ae45de401d964a015c00e8975063a2604015908d12fa41a415c800d00160024191895111f2265418f89310e3e33c661e87dc99bf41e43ee402b803a25d416a80290056420c66f497992f2254a66fc009001600344a982b9164a015c00e89750646254447c8995063e24c438f87dd1286301c3d9875d00ae00340058009100a1fd44d4892107c6405a035c8050f361b8200ec01d19be01ac4c04cdf91f226540e88057164a0ae4006800b00120ca4192895112622ef638f87dd133b3d7c4a441039fa60e7c6d9401d803a01ae4ce8009001a002c035895300ae0b545de81031a6a0bba081c00900160034076810300d6254c1f8828d13322c9402b81f720c20d3a5dec009001a002c081896505aa2664076806b12a61b143d785551b412eee83089a088b705fc073406b92f2116c4ad806a88b725e46358999057223e44ca800d0016002476b89a11f7e0e96498871b1fbd01ae02a8053051a0fc43fd83d300ae00340058009160a)) (q (ReplayFast.packedGroup 6 0x1f1c4e989eb1082275c5ef87231e2e1f7405083991f392cd641685d7054e27a43dd863106d21f1c4e989eb1082275c39187dd1286301c6148d9913a90da62a486310bae1eec6758c5d1912250c4a480a1176230ac4e88573088e1be437f87150386079c73a89ce809b2bcc1c0878d139a175c5b189dd054e27a43dd856900e601bc0308063105a2cd41b48b79009a31744a18bb1180e204c825880713be18ec31c86670d5a178c4ec8b8313a227742ae8b6319d6279431084f519692e0e2eb8967163a42b2026c2a7009e01343e389d313d619c44208d99079d2de64168381054e27a4675804f009a20144ad89eb18d621043ee83d30e2a1c9485a436996c6277415389e919d6018403183688f1b27342eb8b6313ba0a9c4f487bb0ad233ac03080630f1a0e045798b3516ae0da63f987f513be2754333855d06d21eba5abc82d0eb60a9c4f48ceb1c0620143e3895b13a6278c63587dd0e2a1c948594b35939a0bc41888319062e0c144e889cf13ae274c0f3840304f238e4592478d8f1a2bce49a89ea8f1b2d8c4ee807300de1e344ec89238bc6345c356478d939a1d6c0278051054e1e0441685690b52175c5b189dd13d21eec675806100c61c8c3ee894317621e3478b80a1205a277c333855d0c4a188427a87af011e348c14388d48f1b27342eb8723105a15a42d487dd1286301c15389e90f7633ac026878d1aca275c49187af04f627544cac7f507122012491c7ad0ac202fc160478d8bae1c8c41687dd129230ac0e181e71cee273a2d4c9cd05e20c4418c89d1139e079c659456787360fd2153c2a7107227aa1b3c4f50c410a9e15389ea85bf08dc3ac42a79a82206c49a806100c635046e489df0a9e01cc03786b10ce20a9c4f381bf19d6278c1b382df16f22e0c63d8cab13a627344eb89d10be60c5413c89cf0f5e07dc5e080d30e2610fc2b342df93c21c5c3d987c50cc617143ec8941162a0d4c2cf847d13ca33ac02788250d421e3471183e303f20b6416f81f71dee07b42d482be8f1b018403189d3166a0b2c1338f168b4b1cbc5794367932a42da153d0b700e601bc6a086b10cc606fc2e285e50be217ec2ff89cd13d6372440d836713c60e044ec8ceb0b4a1e344f0872b054e1fa23c6c9db13ba151c3ad8ceb00c21b443df84570e321b7c412892b184a2cd45df8c4f04f215e43d7809519c2271a2d2c9db13ba151c4ec875b00c2018c78b87c3014216944f084570e32213a2d2c9db00c6018478b87c313ba33ac39587e905e2169437e8b69088e10e46ce8fe88b4b1cac4ed806300c23c5c05089dd0a8e070c37b85a50536313c4588ce713a50d9e4ec89dd0eb60d9c4ca89e08b4b33ac7568d0119c22d5a153c2b1054e1bf45b484390f5d0d9e3ca878d13b6151c4e685c50da2115c4f289e3104a1c641b38923125630941a98bbf0fd2167c67685790e6611f44e980950d42388c13c81f9138d0d9e4e68ceb00c21b8c0e185a5139e3b244e88b35064609e41b38dd30f5d16962e28ceb00c2018c3998c4f0e16274c59a847d0b4a3c5a612c547124624ac1a98bbf19da15e461289d2a16f27ac6a08696a16b3f844e750b39932273a858c71d08ae2d52857c2bf01022c92856c3111f3e028459d44418882126a855c441094142a641c881aa14f308440e50a585de08641744b558f661f4c5aa86e4a14705141be50a193ae30a44ea508f80c2018c318866b13bd41e63ae90790dbd42363188802a10710ec23c507d828a18a283ccb431f0725744014d75887611d26a6c43b131933be2f281be99d735d44f1493593ba19c47c148bd96323b0a342c9eb19de27a43d88ceb0f961674162906d126a0fc41a389cf05e227ac3e2807300de018403181bf1d86250c4a68c0710c6307c4ea86850d5a19ac4ef87f3117a201c31889da99d727ac3e5859d058a41b449a83f11a9a0d1a45ec06f00da018405c81210b2a0234075485d8aae1eba342c27b117a1af434287af10ba203c67582b50df535361c0807300de06fc41c89e9071227546a686850d59353613d81bf00de01b4030804d104219ac1bc8149015602240904cef907206fa49ac06300c21674162906d066e3c5c3e282f11a9a24d43db8cef0fa9358e58c87d49a9b20b40df493580c601842ce82c520da0cdc78b826705e201bc0368935018e048404a8d6313b61c5c6a689e09ac71edc2e488fd12862ec44098d630542111c36e81c317ee2782836c06f00da018483449358f8a01cc036806100c60bc419b8f170f6e1c5c39189e113b224d426e89db08fa17242a38cfb11f901c6038806d03ee0cac1154f1b8f6e09ac78d4d6380de01b42a38579012a02846b150698252049c04080eaa0cf02e42ca506183ea089a828c6e50f460a82822c441087a1d4281fc76f0ea140ce1ea902502c62c32812c31d0579405e13d8279148640461c48a4087870f0c4d44f6395fa3d8a804c1fd05d53fee0b88c451feb005c05f4f219e420d5a7f9c2350ead3efe15f82bb02de3efa7f8c27b05763fbe1d883b300bd3f5e13e86c3057e0aec37d86fd02de14847dfc25900bd25d638a89e30d7e1bec37e8d3504fa09fc391897508c62a2a7dac287051225627d9c733175d3ec640188070ec60e4c4364fab86720cec0204b1d889215c414d829f048606ac1368b1c99e7172c6794f818aaa3e027c9c6c30dfd) (ReplayFast.packedGroup 6 0x251602689db054e27a441681bf0be234ca49ac04d13b619044a2404d809a27aa491c7bb073a1b5631d88068d0b1eec31c84530ae50da619787ec80e30bfc168404d93c60da441686d5054e27a43dd804d126a354c41e89e700de01c43168073211e1ab42fe89d90e461f4c4a6886312820d4c4a18c07190a18c431c863b0a8e21044eb80ed19d6259c4158685123619942cf847d0e16248c42c889f03220fe41fd838905fe27541f189d292470e6c3b28eeb07ea278418a872f139d1a1615389e912ce2264436819107360fe2038c369009a24d46a986d5107a279c42089d7105a0a9c4f4892317ca278c34289d3184a273c03887350e5e344c4ec4c258d0a274c2a387bb00de01b439283150fa632244a0809506a6048409480c705ba27942d1847d0d411a162a3859d0f7601bc0368061058a31a417f868520da25046448353012a04844f280c701d6168c00a847d0d4208640fd4be5809a24d449183691aa61b5441e89e71082275c41680ed054e27a43dd89670d2217f44ec872308a61f4c4a1894d1762301c4318c2913aa20ac1f189d305fe40dc1fa8b6387f60e6c4ccc859113e064249ac9dd0bce1382491c6d506d220f44f3884113ae20b402682a713d21eec2a38d5319b234c45d887150e4a250c4f189cf18d201c44e946d586d220f44f385c50b921386039806f13ba2d8c215c6710d590da602682a713d21eec0df89350b8a17fc2fe854713ce27643e28369105e1c8c3e989e51286301c48782a713d233ac03080631046198c33589df0fe6182440184e121310da615389e900e601bc316908f0d61013615389e906d234cc1b4882d037e01344e682a713d201cc0378d7f0bf61ac44ec842b13d5168644880fe8857198c41685470b961eec847842b13a633b44848bb10ae6325c22b89d113c2278c39587e9106635da215cc511a590da602689cd054e27a43dd807300de01840318369037e27ac21587930f8a1f244f389e313a635fc2fd8c510d6226644ec89d70cc6423c4ef85a111f623fc470895b1f52412c614812b070232544ea45a18a8e172c612442b93d60da44e6804d0b960a9c4f487bb085616844f38d0317ca03da2d0c9eb06d206fc0268547139a172c15389e90f7601cc037806100c635fc2fd86b113322764331908f13be1fcc36a890919da16844f189d3018e248c4ad88ff184b15cc64b845713a227841918bc18e561fa2491cc5113ae351c61489d113aa0f8c61746d58fe6151c2e587bb19d62ec460385731006111c22b875b13c233a437c442b86d201cc0378bc10cc61ac46bf82a713d21eec1b489eb1286301c5e0866300e601bc358862d184a274c0268547176227342e5857312820d4c64b89d1187a168c2158577013e2c540df859d0ad2259c4f3860309460c14491880710061434122804b1962239c13886d508b9309641383dd184930f606380cb187a274a5e0c94106a6250c6038bb113d60da40268547139a172c15389e90f7601cc0378ced0b42274c0638bc10d6218b464b89d1187b209c64f8c2587c642825e0c90f180e2ec44f589cd009a172c15389e90f760184031866b211e277c64b87f31f52412c4e8812b0702327c64a90a0965b1f4c38a8b2c97070fb40db837e86d335444e68c8f054e27a41b486390c6218ec0268547139a172c3dd896701ee25041a98b8313a633b45e08c8d0736247e025891f0cc92f066468c3d01ed2e0e02682a713d21eec4e685cb01ee35944eb894d10c60da43188b8313d52e761cd87651c052e0e030806313be19ac15389e910560fd41f18b9c96f3028414d4b47864a37125a0c565168d2cd60f082c092471e7c5a04369809a354c4e682a713d20184031836913be248c3cf87f513d627543358841107a275c4f383171a06250458a882b07c632ea491c04d1aa6273449189eb108220f44eb8d0313cd2cb607b8b2d13c52c763938af380720c4c1064923809a151c4e685cb054e27a43dd8ceb12ce250c4a489411762301c61583530aee15cc64b88071006027c223850d13a209143ad875d0096278447386ff0df2070c0f38715139e27ac6a98841107a275c4f383131cee083422e80f10856168a1b4c04d1aa6151c4e685cb054e27a43dd89670fe627ac420883d13ae279c4618d03062e27844a18c891762301c4878099013e15cc825880318521434122875b009621641b488e7112e1174098842d0c19230e3ae8717191516a622386f8809b277402689e71a9e33ba026c9cd009a27842d4831713ae27ac42089348f1b1d7484645a993ba345c2eb8af30b5220b45b189dd00e601bc35685e313b21c743ee8943190a2ec460389eb105a175c15389e90f7621044eb875d1186324440288030d721aec1cd8639196116a64168b6313ba0a9c4f4807300de018403187930f361fcc62e89df1286199c64286ad0bc61d7464889d8809b2d8c4ee89cd0ad20a9c4f48ceb00c2018c02685a915e61e343c9879f0fe6277c4f589e50cce1574310884109ea275c65a901b1e2d1e365b189dd00e601bc49189cd0ad201342d4878d13b201840318af313ba345c59a89df13d62bcc4ee855d16f220b468b8b63054e27a4675884113ae189458e89d10f5e09ec6914b1d8bae31744a18813180e2ec43dd8967073242b463b8b0508a618ec58e4b79905a175c15389e90f7633ac03080630f32))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc3864b858e6a2e12868c0e105dd433e14482871279433600b80e6a07b05fc81e50cb82d2069a864c72d0e19431e09e837ca18b08cc3a950c3891616ea860c1f900cd42fe1828a2690af215c05250bd945a173451850bb90e222844d582caa1730694359506ba0d6183285bc8ad0fb142d606f8064a167061404950b18a8e171c6be50ad81a20192850c5430d5542660fa8228a11f17942dd508d8e1a1c2c2988d1ea0f328a41378a26a0ef145427c506d85e60b32828c18507d1412e315862102ce051a81fc75d14c540f60448146a05b06147fec04d1ff9406e0e78cbaa00306144154ffd801e369e0268da69fd303540618128918b14843a8487d87be0f9453f838314d5014e1338547019602842e582f7207622fc4628bb118fe21f42bb862d00a52fc65f8903a9fbf12847edc4db09ba146423c4fd98eb61d447204fd5807e08b27e8c0e30b792e763d88b9c9f8b1f0c7e24fc38f823f0a461c7b911852ed62a48bb49f3f0c447cf4f9b8d963e6a7a1c2f71e8538e61428e389f9f01340b1805e973b20bc5ce4fc58bae42b27e1c3072079279e3e089e69f6f1f048284fa98f7241e2461c82f11852e863d98ba08053008c01440578046015a701c7b11c052ed61348bb49f3f1f0c7cf4f198fea3c62644c7b519113e6e272903e939b1efc4e64f7d8ba642c24dec26913793dde18b901a9ed31f047ed48bb8f6622ea7b3c7c31fd13d561879000965b10ec5964e2f8f8238ba6d9c7b71b6530f64198c3c9a1b1f0c6864f438f92360a75fc7bd1ecd24563db891487a31ef41e84e9b8f7241da73bc7c11fa939d638d8f769c671fd47b44e238f823f426f9c5d11ff9374e3e18f42800f10cc0034dc98e5239da5acc7f516b133462e48cd09b771eec81648fd8f6a23f200ec7c10039366e3e28f9a8a9b1f0c2a649bf8f8226fa6c4c6cd1fe535fe2ed8f7c9aef0a047ec4d4d8d823a6a028c52d00a11bbe3778d4c92f306c44bc4d7181123f126b2c6c51f85354e0268011001e004c49c4bdd97ba34ca6a8c7331931353e39a8c9888b7022422d4d418e6a1c32699c04d001e004c0088bba9a5b28840fb8aca9a470cbc1958a170f8a288268fc04d1b35345e07e8d1391222412680c32f1e9133fe1d7881a99df0c741ee82e699d709e461082bc99d300540f08b2499cf1ef41cc8cbb85e6347a65ac2870f5d32ce2aa87ae9963110c27b4cab85020f8c1734c9784f2036c19082ea991f005405e4c2d8f8600e46168d0c991b0f644154c8b802e051a63dc1c30df931463fa838f20e9313e05082f7053d30f61c489ba86e70dcc3ac4c2f8172309619b82be974f12643854b9f873234925acc7bd071e20125abc33105752d4614487ae93d7090410349e9840a082a4f3c2f5039e3b245d68d8893cb06c40f649e3876a2072469ce79074f234c1d349e1846a1d4a4efcc011005276e05c82c093b315745d3406b8732073c7ef895b00d62c145a1879312921f524e6cbb1190a27324ebc1f305cd275619b85f70172381a4e8c01513a1274e41d885293a306bc59249cd9be615ca4a2c2671ae124d64a488d592661e1a2d3cc850dbd138600b80bc854f204c14d41bf84f23f3a039c38103860aea037c1af03d901b618a806080c71d8443640618f663eda028c43d0935013e2b087ae809b06fc6a889eb13a20a9c4f487b100de24d4039804d13b6013c4ec85ef0d5a198c0df894519d601b403080631082138433589d713be278c3f9854f13a611f402884df0e2a1f544a18941180e204c1a9859f0b4e174406389cd0242025405c8f1707322644582829b13c21d6c5a8405180de24d4039804d13b6013c4ec85ef0d5a19ac1538ceb00c60144237846111a9274e037893500e601344ed804f13b217bc356866b054e33ac036806300a2135c726846f11ab13dc63689e4809f06fc4a282a713d2309446a89d50fea0e2461789e70f62278c4e889eb09c2173407b8b571c06250c409804e93a31f1427089ea935b05641fb404f96b2274c6128c2f13ce278c15389e90f6223544ea8389126a01344ed8ceb00e601bc3ae89e513c2013c35689ad0dfe070c6c489d1169609e40f08dba935b33ac2bf8469173e1eba027c04d13b633ac02780630cd61d4c4d68ebf046d2d666128c2f13ce278c15389e90f6223544ea8389128a01344ed806f00da1f1c1378c1f11b622d44608c6b059a2d6406385c50bb227340908095053e02e44e84c2f9a9e06fa4f1c04d13b601bc03682f1062e0c2c4e689d113bb17cc69048d593ca01344ed88d5184a06fc4a282a713d227ac41e89e70f621c8c2708d530b9a1f4c4f18943102630ba270c04d13b627742ed84e091ab018c02885570ab6156427b8b6711a9278e59c89e2985f0a9c4f487b107e224d402689db19d6018403187ad04ca0a0413d82870512274c78b8ae111aa0e645968f55053d309664681be965b11a471949cf846e1d4a4b3c015028d06fe49a807300de1ac467f804d13b606fc2ed89dd0be2279c3e282a713d21ec42f789d90be62734039806f126a1ac433185c5128a018403189df0a9e2cb43918949128230ac1a98ced13a6278c4b381f7139e2f9618c8ed092cf01344ed81bf0bb601cc03789350d62018c03085f3139a17144ee89df0a9e198c15389e90be2279c3d889450f8a2cb44a083530b3e11f44f18ceb0e25) (q (ReplayFast.packedGroup 6 0x204c5a1894315e21e548a886e083e315540f88b930782095c8b5881883e315544ce855b0ab2006c0d785830f5a07c440d916b90762ac20f8ca3103862a9c38b838104aa24540f88a4918920f74558499d8aaa156c2ac801b03ba2e4c4ce8a7313a62ac24cec5550ab6156400d81d9142e07745c981af0b062a9c38b87cb0f520c54558899d0fba171455490a91b5e0adc2cd870d08d61d1a4cec1c3133945a64678356a2af455c6e081f91551455e45d8a1703ea2aa28a7c7ad03ba0f14160514b85e20c5c15f80b913f532de63588b504d20c2c6528cb70f4d160e2aa855b0ab2006c2c181df1726455c8a545838aaa453c8ab87a9103a160c37f51678e261c343968498a29f15548ab8555229e05cc8a55165928645564668356a29f15543d48c170dfe160c8a5c6971561429e0fc81f30e8941262aa855b0ab2006c3d987b7154e28c40f08e71a0920f141e38e70a0931eb41608e290b0a3d7e60b881c9aef15542ad855900363d7c6bb87b10f661edc5578aa714620ed40f08e29182e45827afc555105a20d44178a73155e195467f4e298f5a02ec1604d778aaa453c5539049129a218c4a08b151286301c7af855b0ab2006c2ab8aa50f5a45547148aaf0fe6429c8a5875b100a0e048b28d770ede2aaa6bbc05f0f0208d41bb837d1aee0f640b18a491b8229cc1608fa11461459602c822f06ee0df41f28148a297156c2aa85592296006a8acc3ad0756017a8a5c7a913c22aaa853c1c3035e06c40ed81e1142e28c439290a714e60f641bb837f07020eb40a4891502fe0bbc52450a787320fd2714d1550aaa453c5539049129a218c7af855b0ab2006c3d6914b1c5229cc8ac81df1726455c8535159a2b245828b1c72d17b945863d486ff08e2160c8afc81d22bb0ee48adc3b700bd45662aa91578eda2aaa3bec7a90ef931d62aa87a918e945562aa8ab098eb1c543918c749ce31ea402f8c171ce1453e2aa914f1561454e3d48b670ea6268412c85170f0945463ad87531555453e2aa914b0f5a453c5578e2914e641244a688631ebe30842ad87ad0aae2494854514fa29641244a18c07190a1f2c2aa855b0ab2006c2ab8aa50f5a1fcc38b875d100a200c1c0862d06fa0ddc6bb81810292058c1ec8a73132228c416082bd038607641a686e30be64536223859aa29715542ad8559003608d45554d1b8576346c16050498aaa1ea4824871515521c342aa8aa90e2a156c2ac801b0f5206bc0fa8a170e3e1ca45538c7598ea2a128a4c7a9228f07e438650499ebe15542ad855900361f546e08ab115520f8c6df81f9228a3ff406b9048a28b1ea441591438a621c4a89fc675105541261f190489ebf155489f8a4905f23d7c518513f85e215542ad855900361eb489f8a31061e0c2c50b8a7303e645061ea82e6a27f0bc42aa855b0ab2006c3d6913f05d60b9c73083d5017229cc8938315142d44fe17881af03e622bc89eca17062a29ca7afc2f105fe0c1453989fb07523d7a667c7b3199d44ee12083f4a27308bc1bb51378f721ef451a513586e208da899c2f1057e3a121e1cabf0e3e2872026c04d07853dfe0268f7e9f5701347d54fbf809a3efa7f8c04d1fe13cfe0268f3e9faf01347eb402d809a00b2004c04d001136e60268db89b6301346d84daf809a36ba6d6c04d1b59305e0268c169b4301346d04d73809a35ca623c04d188d34d60268d34915701344554c35809a30d2207c04d081d33760268cdc99b7013466d4cd7809a335a33cc04d0cf12f9e0268be6978f01345e34011809a0042007c04d001d004e02680129d0701347414b93809a2e4a597c04d165d2cae0268b2a964301345904b1b809a2c6a328c04d0ca10106026804080870134021405f809a017a588c04d162126a602689a8934301344d05131848a0e8a492c37d06ee0604492512f8a8e1ed480388fca25b1234388512b809a347c0078013002200d43885129809a1934324805ea24f1eb42ac855b224b0afc0ec8030a24702e40b5816d1fee1eb42ca5121862e17443ee511f8b922d920f7c25503dd44760268223170a010a88dc37f223305940a4511786123ef288ac04d1b5e2064889c25705813c3602680131e19444629085230b31443e02681e71fc21bf42908fbe9307174c4c1510b85fe442a886c6af0d66146c2a1510b90661ec43e38bf30fa93fbe0268feea2130954883c173079d441612c82570585440e82989949c8b02d41998e4490ff21fc44d5101809a1cc426c84d50c02010287fce0b1a6543f63e38bf318d143ee02689a90ea53c3e2dd85c30bd603924bac04d00263c3a07bc5c50f621f2c53c90fb155203dc3e282f1062a0c2c3e98a1d146e2b7c0f38975159143ee53c85c50bc6179c5458a010e460c5c3ee50f983ce2c9287bc55d0c56276431090f582ce40f2879d0f10b7a15542b080bea1e302040724e0183123802877c5950b3217bc23a50ed809a194c32b805ea1d70a1400a8b77064602044e350e98c9218a2873d0e50aca158c4a750e595b61fcc55e50df809a436c86f865b1351333e38b8ccea1c701340078013120543863668750a1bf013440c83b521b60f146d7851521bb1d443aa86cd046d01de03b82cca1b7013479f88169ddf3bbc56b50d9809a11bc78386f90dfa38ec291825700bd435e296843d09ed435602684ed00be191c09b8624a1a7) (ReplayFast.packedGroup 6 0xf744c44ceb8e46042c50085d9018e0c648cf83dd05b629e441a8ba31aaa02544a6886319d5467e338882aa30b04340709185231a1c4c8cec4971ff9466e02f84710b21465e02d8169232d46661e7805b02d605cc8cbc5430d59463636486c70061461608680e105ca3f2c6d34c8180b207b25d1c31900721f7464080fe92c70c6401c8ba28d53093c12f44e58e2a09e438e8729154e285c35e831f221d08463628aaa821b042c3e28aa901ce023413c8b391555042e13c87c50f960c848c2918d0422258c27280d701b6369c354806703f21b2438682e70e261c541ee848d0a5214c45398a85021a042c62682bf03b21d1a8c7c5f31abb43b42ca4d27905a208a626c1e1057d042e3e28a5f0f1202e40858105152a174c3598d270d5a20b4557862d1ab91aa627280d70422258c6d38493231a258c27280d70d8e1c4c1728211227e369a272c9630422463419082790f8a327c17582e922f207e41f380331a3e1b1c2498cdf09ca19d435448cb83e21eba354ca1714e61aa48c988228d530c5438587150bfa04940918835006e0634626820a89cb46344b1832104f20bac10881f900660ba41f38d1f092645e427284430cea208c29986a90a7e1a8c022812689cb1f148c68963064209e4175821103f200cc17483e71a3e124c66f86c7230a13947378aaa89cb1f1405c918d12c60c8413c82eb042207e401982e907ce347c2498cdf016a025464f8a7322f21b1c385918f0bfa17143e28a95142e0c5438a87cb09ca1e5c3c48445088e15e441a88caa31f46344b18279064245e417582e907ce08440fc80331a3e124c66f80b9231e02d4363870b0f96049c8c884e50a661aa441144e5886e139402f8747232b07a47df86fea323458c29f8533079a135a8c7c7c50d8e124c385804509a211142788aaa99bf3a0c2af85c292c708448c6832104f21f145548eab192e036c1ee83e71aa61a0475b8a9b231e157c01981f3035e287415f82bb0702337c022811b12c5337e53c83150f8a2aa434085e70b82049c245818d10462a2c41685d30e52337a8c7c7c51552463419082791d560f9c6a986810d27179c75a4211a31a0c8413c87c5002a034c05582eb05d20f9c68f869315524024340918f04220afa349c32104f2034c17582e9231a0f9c055801503ee46443d489c722c601148c98125023e1a4c4115193808a0494353811ea32302ac069827906420bac0fb801504f233944e3518f824a047c3538822a31b461419082790f8a2ac45678eab192e036c0fb81f9231200cc2b080ab1de2024c0228181023e19e41f5918b833e052a8c4cacf0f8a2ac406d84952315461619082790f8a46145588acf1d56325c06d81f907c2335c8c4894f2317157c8c35189992e0c8413c8eab07c2335c06d8561230f179c2df5185864209e41f18cab05d2035c68f86751b31460e2ed8dc0a1ab19b486a518184fe09f44a7517f84a6097a8bec327172d33ee2e4854719f6447a8bdc0b5057945e60fb82eaa2ef17f413c8c9701b636944b78d1ea2eb18c4306517380d2017c0a484f304c61dec12d5171877a0eec02f516da2da18928b7c55718ae45b6310813d09da017a8b5c66b1af502461db87ad10320934492809106f945a63d491578eb226cc77b51518ac6453e2b289388afb0fd42be829ca297177c67a50a98caa42a2883c8391835412639e85f5065a1fb27c3c7c7149d3c5618f82791f7d38fe6bb89f505fe27c26bbc317060a290a6adca03062e29ea0bec6b502fa1aaa6a2c819102e19746d74113849608ea086c2f1196e0bac7fe87130926006c073852905ce0f74655882314e60bc441e8839155a0c2c18a8a31142e07640e08e1f0446044c08681070d5a0b0c1259106996f1eac14282831a661c4c249801a98fb076c37e4c7583b20aea2c1c1e10dfd07c62aa81f115610f0637f8587058107c60f885550ab6156400d8841078107c62aa8d7714be07c45578a7318ea442c524858310621ec463e8d5b196d31f62aa8dc118fa32da63ac5550ab6156400d87170e4a2a9c50b81db18e932de2aa855b0ab2006c55481f903e22abc53988311aee297c1c487b10aae2a943fb87a9100a1d6c3ae8aab154e1d443508f151f0d31f62aa81f1155e29cc41885831aee297c1c48d44933b123400845838aaa156c2ac801b06160c545188a1703b231f20f8c55503e220b42c18c47106a29ca46bc6550d2d160e2aa8aaa8783208c41281890cea00420f8c55503e229cc558883b188e2aaa0f8c555156207c42aa8583154e1c5c8248557154a35dc52f87f70ab6156400d83c1146231f44ce8dc1155207e446b87dd196e02e42c28e61056642a265bc5c50f5a453c1608b931b5e166c290869691af253443188d698fb15543d6914a933b15548248583154e1c5c3ea894d10c630846bb855503e215642ad8a5f0aae2a943fb90490b062a9c1e08a310f5a38a41608585103a26a455548d78aaa156c2ac801b0f5a1ea40e083f5070238a41608585103a09344d4823a8783006c2a2826907060f0465b916887830c2c38b838322ae09a43d687a91b822aa41e081cf18fa235c4a087dd0b8a26741f383f70022063438985310a52349a4cec2e71a4620e471f43c1870609a46418ca483e315542c18aa70e2e41246bb8a5f0ab6156400d87a9038606c44ce8a3103e229cc1858ca5116e))) (q (q (ReplayFast.packedGroup 6 0x14ac726418f8f8a2ac408680db14120384567918d018e1f443e7804f147e1e5c41a882f15022b6c6bf8aa30142063c563872115262b54163c48f0d41063e416804f147e2b3c4d387c515622c846bc8abd14da01fc549848f16f901fe05087d10f9e1e643cb8789007203fc4448bb1102615dc2bc838d07163c6c317844910da2134097807e821b2b3c3e28ab1021a1eac77984950b861c4c1418dac821b080c56787c51562013c3e5810d185a063c1a782eb03f236b4607894e831f2b3c3e28ab1031e07e43648dbf07b635820c7c10d159e1f14558894f092a170c163818e84131e543c4844708d20822163c7c515620f6c4424209958e073c1638208985b2b3c89f8bdb864e0bac8c491b6821b2b3c3e28ab1002a024c08685e70b7a16fc0c191b2821b005456787c51562043486881810a0b003c8d9866f2395043602787c515622b3c50480170fa21f3c3e68a3f0f321e5c08685c3091e1c1c3848a9317b62a8c0508c2d0e4205460e18b69158d043600a8dac819f097c213404f8f8a04345588acf009e033c0a88505031246ca282c5b90a09054608687c51562013c0a8902d830e2d363378ffc910b19bc0094151821a1f1455880cf02a2013c282c279031f36b41774151821a013c0c48151031e347a240c6c515a9063e3e2866f1561054608680cf159e1f1455887130e221ea436386bd129e038463891cd0b7d042e0078013129d033e0868acf03f2013c3e28ab104f2472424b85b905de062400840a98e2a1ca4665848f1525013e0868acf0f8a2ac40279093092e123c549818f144a1ca40868acf0f8a2ac4849848f1526042c504804f092e2d340c78a25007206a48e18a81062e176423e8481134e1f1c3cc87930fba250c4a4894d119a30ac4788863015212c425991cf0a0a40b41f08a6d06be0d5c0678151110940b656787c51562220e24b8010831f40b463840a9862e17643ee894d10c6252c63f894911e230ac4d38ab1051a00e45d184b10966040404a84470a0a063c8e7886d10b2220c0548099154607c48e8c5db0b2d02a642684490151473e89d820c969b042c0868a09009e1f145588acf2126125c8e18a81062e123c54985d9092a12044a780e118e228943948b4d0fb9424e027810d159e1f1455891cb239e253c3639092a39f04348e48acea39b1f2c2f18746a127157c84951cb81c215842e151c983f21b2438951c781c223be8c687128903013c0868acf0f8a2ac42408a2503ee31c4070918d106a2a0470791c2890304343e28ab1159e013c085848111de125c8e1913e91df1af44779092a38b0b9438948ef84f215542b0855f129e33a418e913e890304343e28ab1159e09e424088ef23731ea42b091b891df170c070918d0f5d12060868ac723821f3c3e6882d021628242408aa30caa23ba8e1c3db238523be3e2810d0216282441687cd0f9e2ac456791c1158e120455181f1091e1254477898d1a8923be2ed859089032b3c3e28ab1091e2a4c01c847d0f2e1e543c48457096223bc6428bb1192212042b94bdb83e22f6a8e1cd1f04f20c747fe82eaa38320bc56d51bf892e46ee00891b2a36f07e44a7404f821a2b3c3e28ab104f2013c8db80e1231a46ec3d751bd813200a28ddc0e1231a46e62af8ccd129d46de6df85c3236b15842af894e809f09e424a91b505de36fc384804f129d46d624b91a581c63ff289fc83515013c660eb8e4f914221c25a6c9490072245e615820a8c7b0f9c5a6462387ce19dc41544e589ea1d42086c10d0cee04341f3882a82a709e418f8dc4821b042c13c87c50f321e243c9810d193e44fc1f1862313f6262c5548a7314be46ac63883170cea010450b8d27186e2abc1c490c107ea236460388cd1852265478c83590a1e054c42c89170c7a123454284e51aa918f631e87150e3e4694385463d8cea1f746aa85c50bae2a1454a863d0a7e393472781f10c0a14cc59c84fca1830e243cc879322c9188e89f83e3021a327c08586712182188a8d9c495092e003c01a51b183f21b246b0ce0f0021188e5f48671140229e45328d5315360c5c2eb862313b22ad46b091af986e2b3277fc16b034d35863cc879310620e2477f904c8c472fa454d8671091614b45458c37159a20c41c486230aba2ad4826895b0e463582311c671186e2b344188be9153619c41c48d4307121e643c48793180e2334614904d06b218b455a812b0c4546b61c082bca357004c0078011003543068d4849719be170c3d4856121821c4a8d4d12b1a661c0c3d485c29bef37dc68f513f84f20434177913f1a3d469e3408d1ea34b1af455351a199ae170a8c2c6811ff943e63928a1c9ddb30a41ac862d1dd937460b880be99d71d74648410da30a043408580e119d617142f185db233e010c5458a01018e09e43e583dd05b60b9453c8dd1143a468c87c873e9ba320d439183171aaa25344318949185600e45d1820d07ea02540e18381058533ae8c2810d0ce2042c07082790f9633ac7fe848b0a7e16ec67a855f00ce467c16d8b2519d207643a0804109b933ae8c2810b021a1f2c545804323421cfc7fe867101c209e48d28ceb143a0c7c17381f30062157c6e851a587ba0b6c17291a319d628728d1c22b0452093c13051a18216010c8c28a8b021a19c407082791ffa33ac50e831f03ce0aec8578cf50922019c0f982e70446) (ReplayFast.packedGroup 6 0x2a8c54985d30fba0fce4a688631edd0e2e56787c5156246e403f418f959e1f14558807f236a02760fc87a90b6e1c4a03fcacf0f8a2ac403f809d01c6063c66b8d1f0cde16ea0c7c09d159e1f1455880e3233a1f145588acf238e02720a8c011129d04561cc83f6813b1f14558807f0b7a2b3c2df84951de602741778189237d027656787c5156201fc2de81f91b5901fe0278a3f013a2a04185807f159e1f1455887cb0b8a063c24a848f0b6216bc7798a930716289439487dd1286204c1f981f919ae1c24383894f09060ba41a785e1022a04fc53689bf02a23292241c4951de61e643c481cb030229b4759809287e7171451f8a810616123c5498a250e521f744a68863092a3bcc2d785b105de072c74e8a6c87172b3c3e28ab1031e125477985af0b62013c51f809d15020c2c03f81f705de072c536838307ea0e0c3cc87931e41072e24b83e12351063e0278a3f00fe2b3c3e28ab1031e031c06d80e1141246340e58a2505c707dc38941cb8b8a1f1455881cb15261ca45d180a10bb62a8a0e5c7c50bc62ac20c7c5c5009e28fc04e8a81061601fc56787c51562072c563818f152617ac5c88a0915460b8c5128e7318be2d4c3ee42e38e6a0b8a0c7cacf0b8a072c563818f144a07dc3508ad485c707dc388418f80fe1c740c741cb8f8a2ac42f38acf05c6289435e87c5156217140278a3f013a2a04185807f0e4a1f744a48c2b03963c7c54942e38d7a1692104c72f0e1d072e5048ed11449063e0278a3f039e0c3c3e28ab10f2a1f744b189431412321406d8bd516de2a8a060c49707b646ea04ec07f009e28fc56787c51562030404e801501c20a145c887cd15262894391830f031e11f48d98da507b6282417785d91aaa00e438487071292258c47881cf09622b1c2238eac831f1f1455880e1031d02760608acf0f8a2ac404e8ef3092a063c3e28ab1159e3bcc24a87ab05c502763e28ab10182082404e818f8bb616fa04ec209009e28fc3e28ab1159e03040c78a09062201fc4d380c701c60fcc4a7842911de07dc68f8a2500820e2c3928a930bb22e8c6aa803912c6027404b8949038a072c426885111e221b44758537090612ca1f9cacf041207e44778ace8413013c51f87c515622b3c060818f14120c4403f847d092e1254247894f152607e436485d90e461f744a488f1041231241778a25018e16c401c8ba31a3212c2104c3db1a65063e06d8bd5064e063a060c07f159e1f145588aa3018208241f98ef3092a168450480db230d16861408a6d154601fc0278a3f0f321e5c3c483110142175c2d08a250e4a1f744a18bb1102615dc6e9862d07020e3c56d8847103516862eb804f147e028418887c515622b3c77984950f561e5c3c481f7170a2c2454987150e5e3554563894308ae3fb21f9c3f1159e1f1455885a101b6038c8c68a0907e628940fb8e0f1b4d0fce39283f28b430fc456787cd144a1c941f98bdb14110fce0278a3f061e2b3c4d387c515621e643cb87890142175c3ee894312962ec44098c7f0aee15e46e98c5f1a1a142c0af824110e221bc472889b07e62a4c282c19316610fce56384a3091e1cb422e8ccb0852253a104c07f009e28fc56789a70f8a2ac43cc87970f1201d407082850f9a289418787250412282402080a10bae1f744a18bb1102615dc2bc8dd318be343478d850b02be111c1208ac710da21342248a93091e178c39684da8413038414287cd0126005c00a8ef1064e45f46d2804507e6047c33c918a831f12547798929129d030603f8acf0f8a2ac40278505108e2b6c0c780c101b6179c2de85bf0cde19cc8dd418f9bd602545518a3f01c20a1410487cd1412031451283110bae05c439287dd12862ec46dd8abd0cce189203fcacf0f8a2ac4027882d00fe063c41a8a810a0b168400a80e1050a08243e680c500b205a40b7825f08460f6c28245a18182030c06d8ef10bce069402d81710b4216f23e6c32522f11c861ea837884130a140708ef1064e34248bc8044831f44fc56787c51562063c06d8ef117aa0c9c6848495008a3bcc8bc418f8f8a2ac42ed807f105a2b3c027818f041207dc19287211de60fcc5a382eb002a061405e801102d205c433786ae8e43005c24a80bd0b76016c0b481710b4319bc2a186b487e73bcc17580e1129d082656784811412013c3e28ab1159e20b40c78a93144a00e42ed87d10f9a28fc3e5882f15b619542c883f30e1a07e41048dad129e03842de43f38e8e1bc42388b1b103d063e5c888df01c62d3203fc7c5156201fc6bf91c080ff2b3c03f8a250f8a2ac40c78ef307e6253c07085a087e73bcc5518acf0d920fcc563872f19310fce56787c5156207dc3648b8515261f443e787cd105a013c51f87990f2e1e543c484570e42031c06d80e3141202842bc8901120a2d0c4488bc90dca03f414f81c3031a0e041f981c115020c94013842704ba3ff411d8885892e1a82390cacf0b4345e4192913e831f2b3c0fb87c51562043636384950e2501fe3e887cf0f9a013c51f8acf0f8a2ac408680c701b6038c070918d1412063c0fc8d1f19ae253c3908ac7110a2a8c050807f0f2e1e2422384630af22a4c48280390b4101fe101804f147e2b3c4d38ead088a1cb42778a93157a01fc6bc8a6c910b11a48e847218f2a1e240e78d49190a1b94223844509e22b521c5c8df0bba)) (q (ReplayFast.packedGroup 6 0x24ac5268beb141a25dc06c89f1069a2e8c67480a1144d25de5228723148620d42e98a0d062a1f744a68863129230ac4a18c07176224ac61d8a570f2e1e4c4bb8da71872295431886851246159c1038c771e3124ae3e3804f1906291c2e987231876370452b8671148620d43cb878908ae317c4958b43177e25242bc87dd012a0bc418583151c7e289c50685e70b761eb42af82bf03b22562641c04f1b821f1c52b8671230633d262fc04f1b821f1c52b86710f2a32443ae8c49986e295261dc04f1b821f1c52b8671148620d47c38795002a158461d85c30b763c2c06a85e3230630e44f88e3f148a291c52a87231aaa250c6428c490e261c2c0fd872f19d62932624c7c7009e3e1c3628a509877158406f85c2985b1b1457a4c0f8386081a5f5c6bd0e5e076c5b44bdb84fe09f433c4bd583e22f162f090669737078c1614b7d8b7616f424b80d91ff92d360968358961302e409949058e261c4435e874691df1af4397870c825b04b474948eb906a0c541fa414b82ca052a468c683234d1b9e46f8b910d06461231ec6c90d8e2562171cbb10ae5084635e91628153034c1a7407f850a0a0c4b6404f8f8a02a41088a1700fe1b9c0278a310c4618f43cc87931046366461b884114be2abc1718a7290b71af439690d88c7b19d48d54211842201fc2b7c6710ade00548e5882b07ce46ca2b7c82b07ce46c48d9856f00ce1b1c8e287ce8adf369c8d444a9871e2d64468835884231f14554807f0952013c51b80a9143a0c3c1088acd105e0e6461d804f146e08445668399105e02a450e87250c7a18b418787c515521e643c488b518d60a7c3ee80950ade3dec54d42e3871e3c8474e42118c7a08440278a370152287418787c5155201fc3cc878910b629e4392883505c60f8c53283831d3a236c45a8c6b053e1f7404a856f1afe2a6a171c21105c522460a18d528c7b084403f863d1122232e4178acc9123216c41a8a788c7b084403f91af0422013c51b80a9143a0c3c03f87931046210453c83990d1908463e28aa90c7a01fa054c07f0f8a02a455482110c7b1a0c31e421184220b8e415807e842302a43e28aa905c62a6c2ed80a90f8a2aa41718a9b1d6e28040f8807f07ce354c4448a8b0bb2010c1ee8a7907c629940278a37062208442de80e105b60b9449c8c39159a20c486087dd0e2a1c74448822891131774861421185c602a454d87c5155201fc1088e830bb633d2108c0a900fe1f145548491042216be1f38012842302a43e28aa9086a005c1718a9b03e2013c03f82110db616bc41546db8b2e38ec05e42119d063ada054c07f0f8a02a410882850506006c36d8493111246aa2d0c6910b412226311807e8db707dc5cd82108b671cd42448b088b431a2c2c842118f8a01fc05482110b41169639a912c8b4301fc17180a90f8a232c54a40a983ee168405491b103ee16942d0c1f709671eac1c5c285050619e438942e380fe1f14027838b146228dc17181f7015246c42d942e3809e0e2c3e28a31146e0a14141893d092a0b8a1c5c07f009e1f141c582f106160c4425985a10fa229ca2d0c1f70b4227d406d82eb05c6125479c45a183ee32ac1ee8c491c720a0c1718495178912ce1c5830b00fe1f1455484a99eae29e21c5c07f07161f1455484b301b628042eb80c701c618f42d08acd014203843cc87970f121e4c7ab8a7910620e6414f90751172204c3ad8bbf18fe250c2bb85791b7603fc3ee862d088e1b6c55a871509522afc2ae862115161c042f181db0b7610f4018463d8d02354a2d0cc3700fd12ce1c5807f0f8a2aa42d08a8b0ba612cc2b08671239616f402885e7140230dc6cc8acd14ca26f455a86210d36208a259c38b09661f14554863d00fd12ce1c5807f0f321e243c9888912720a0c0f98beb05de0bac53c83e3065629945008383096522460ed8abe91131f141c58aa900fe1f3e009849119bd16863e2838b155201fc3e785a112720a0c0f980a900221a0424585e30b8116863e2838b155201fc2b085a10d06178c2de45a1801e122c2d047cf8f8a2aa403f848719bd0e2e0fb838b0e6a1f143e782110e191f3e39a81f7091e1c421c5c07f0f8a1f3c41686e7104a07dc1f391b123661c4c1f391b1236616843d5838a8dcf20b437383e7187e46aa3e7c1f700fe1f143cc87890f9e2a142e9888914e6224447583e705de05fc06b89fb014223ba475c7cf0f8a2a14448888914e6174c0fb820300fe1e643c488eb05de0b9c69189fb01ce028404488ef8e461f744a18813053e0e041c18c9514bd23ae3e2888914e607dc03f83e314be0e0c10885d30e1a1c5467848918f8a222453985d303ee01fc3cc87890502297c1c187230fba250c409829f014227ec1958cb707ce035c176488980fe1f461ee905a8f9f07dc03f85b3050602a48d84709814229645da8a7e8b6716cc14282e30cf3125401a42e38f560b8a2d9c1f700fe169605491b30b420e2c38945a1a3961a04007438b8f5207dc05491b3231a19c42e1418f8bae174c4fb40a987ce3de203fc04f0f8a1e643c4879315622b3c51f807f0f5a15548da8aa303f2063c17582ef05e20e2c2d980c103962a045368383015228941958a0909670284241cc83053d02a60278a3f0f8a2ac4567807f236a07e43d6818f05de0e2c0608a810b66072c536848f05d60bc42aa80a9106a) (ReplayFast.packedGroup 6 0x447c5575191951a174c54e518b8996146423d518980b601741e74da7897610d423b400b8016369c8be8010a30f29dc1cc8a34a30b077412d5183a3061ec43de8a3aa3072b5c3db8a3ca2fb06240c08c568dcb1ecc37251739c822b4a8b1c3e50021441e71f87d4a11728940368a809b4f002c84584cb099e369c00850d194d229747cf89f2a18f3a143ea50c38f621eec54f50c19caa2b6a849c9951501397672e8ac50f7e2a82845c01908e6144c008907f8312060431345e187ce0042005c00b15aa1b34706423b82c6051a005c23b0aae002c03480150cfa2c3c3108e7f09ce14b4095814702c6059440e85e11fdb133c2ca4f8784d223ca4f3c38f13cd17862ab801908ea1b0c2ca85c50bc233347c387df10453e1e38a87af04ca09f41418823105a2b4c7c38acb1ccf1ec47334f879cd2250c4668a3711e62992666c71303721eba2f0c9d9196617841418c548477002c0348019088e1c5466686c30dea08ec273852d09e6149c2978f4508e6133c268872d0e762b3c78086ab0d5a1a5c4168841031a0fa414187af0a8a3e1c7f68a9d1dde2b4c5548acb0f763a1c88f85c9129a218c83f8a59022a28a283fca7b071241fa7f6c2bb05820c848654f8787d20a0c089816b0382069c17282d9024a025454e8eef15960e947bcc5c915510e965b287b507493c86092812702d2030a780c55d0b7508ee0058ccd00d23c041f7823b159d2c6e58d881c9e3f45c478dc31d05753c6652f854714b908ee14186f50d860064705872d03f211cc0e0805d04753c0600580690032005433e8ed7028e016c23984bb099614ca777c04f159533360058069079a005400c847900b6051c76b83ef08ee12ec31487a9199a2b3a76bc67d0c4d3b563e98eb38f621ecc5624e9386663fda3c4c7891ddd3a0e74387dc9ce707fc0e04dd38e5a2b3a005c00b1ba613cc56a4dd38016374a6f5c6c90f5d374e6c48ad4836b0aec1608337017d002e143801907c619f46e9800b036a1b0c39b86f50e561ce43d781ff0aae070423983710a26189a0dac67d1ba6002c1ec8287002a37ac73f855706e20d9409e86210f5e139c0da8d750e7a45ca6f5c0190cfa0f346f54e5d8f721eec54c4df3949e1f245544dd39ba6139c8af4dd38c4e0d9440e400b850e374c361885d1ba619f441186f50d8619f41ec83e3050e1c5441687af0aba397426784cb0e5a1cec23686ad03fe06340e08363045e017c0b481a1058237cc5668e4d15961ef474387d51296253463f8863022a29c453989f51486175c050800a9be7289c51589ef146228f451d8a0b06060fec5f68df29cbb1bd43618287003211cc28985190c4e14cc1b8849d0e0e0702726c04f14a61f245564dd38cfa00646e98deb8c42155c23c84770a3212ec2994dd3850e13cc1e685570f5e1b245644dc18aae11e439b915f1095369e336817b0d5913262648d618a3211ca6a4c1f11e0d348e3508d529a333fbc8634cf1830a05fc1bf4ceb82fe02240754cdf959a18c455a4cb78252389402243678ac60d9a641c1e706620b0a63bc6730cde042e008810a98bf013c417875d1741312613d908a909f1efc4274b218ea22b524bbc5571cfe241c31447c7a3020b02077c64b15b20be43db855700d6013c1c08e5d11b61e5c238846f16362a4c5408723194e1f544a1894110262c5414f906d012a03bc7c587c58be628223cbc7b7009e16642c880950b8a3c0414f406b905a20d44178a8116422b6a027c04f0f8e01aa3c4ced515b116de02f917122f516c60ec90988b57147c8b840df8bde216a035cdc114ae037c0358a470b5640045f445ab9b82295c7c380df00d6291c78584970f8a07c42e18cf50bc2315459c8a5081bf1a043418f0a80d715a452b8dc11f0e1e5c3c9806b091e125c24a8a451e16174c2d883e507be05ec5208a43106a037c2b0855d0b5619e4525910d107229541c48631209a35f44af8a4d10c62fac4758a0c81bf37047c3806b092e3c2c52b85b107be290c41a83e51482060406f848f148a174c39187890b7a179c71f87dd1286301c2db8c488f1b1ebc13e827f006916de3c68c288b6320ac52b40df9b823e1c03584971e16295c0c280df220e295206fcdc11f0e01ac24b8f0b01b227c406f84950b6216dc5de817f030a031c2478a450ba61c8c52b87970f261f2c417878d1afa29344bb8ba3141a30ee0fa88ee92ef27c42b480950142289c13e81e117d63134160834d082220a24acc841104524ae3d582be8f1b18b431886251495082635e81f50411044635e870b0e261cbc0fd406b9b82295c088806a8c7b0f7c415411190560f7c785884117fd01ae2b48a571b823e1c5218c3b106a01ac2f185e7148a27c471f87231256355452689491856044466f895917d63b4450641119b82178c52287230bce38fc521883513e235544a18c0714ae16b40728d71030a441c52a81111496426c4134111948620d47c387930c62413463b8a2714a2405c59c406b9f0e30ec31e8a43106a15a452b8dc10f1216ec2e087ad0abe15740188a4b12ee317c52687170f1a03646d3919118721c4c0838111007e29540d79133057e28343ae806b144d1e36521883514ae37043c4879313e238fc07285d71dae06144a19107180e1e3452a4c5f9f0e3dd46e04977987600c40d480c7148620d42b48dc11f0e1f2c52287230ba6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c344b2831512b149063d78e5904fe019291fc23d16361bb4005855d0f5e24c491e8589225216f40c2808b1c2600c2498c01709ea24c291ecc451c5a12ec780523b8c8e017a91cc94317623364554423d847a48de3358ad4a46b2a842a38aaea38b09f413f8bbc847b002c11e80170ac64712919d20315b540365348a3b071e4032918c2c105760c8405f500d953e29a45108a05147602841868269201948be0b88173058108f611e8ad49a4701a41f74401863e47aa11ec00b08022c6c2ab86ed1a4608f2916d171190508f62ab8b3d001644a458d86f50dda1ebc1f488230816100c12d81bd0479100658d86f50dda002c38a8c451c5a12ec265872d0e761004567522b8f6e1ed45174f1994ba3c646984405880a101c3594f1f84f23c7a914c5d70b9227ea200c645080144ce2a28d31153925663da90b719b1100628f8f451e023bbc31684470c8e100404a922912b215142b280bf226642e642090b8a2672b4c8da8eef1b4644ca4accb3d12b20fa2914c095236a18b422383dd1a4615143d68565018602fc19082bb070244ce8999225a462488e417883314f944ce8998aa1155e2b5c910c5c91a6144ce861880712b6257c47f88630af62a7c50a88eb14e1100628f8f010c8e017c8da862d088e48942008ad324561eb456890c31dde44cc3ea922912860e045d882c124462aa42e4922088033bbc41686b3245e10140d284010586482c916882f15422abc52a8a3d00a6281a917d22f246329fc41a8ad6a45f20bc568522b967a46d4777844715a6430c1f488410d6610140d2840908020b0c12d823d037a48ac916ca9f155a294c51d8053140948ae8618eef2266431c91489431762488c55485d10b9227e2914c8072432256a912cd230aca18549125227864247aa912c9470a661782691cd2321c61eba911c7b115523364910ca39071e297290ec38914e12c6e58d800b243a0624320851f1882420c00c8e6f0025487600586412439384e11880110d9a384a8f6c27923d9487e1c78389145548761e68c41002e158c4984e439d0e390c53e521b94c630a453b521998d61f545655217a2e20af28e0c013002247028e2c43712612c6e58d86410015438e141828500cd3ace7598ac30f722b5a691cb3d120e003c498c9310c552cf60348181120e18aa58dc00b079a310456a80171262158c3158189139f19f4009493182ce06040a3400ba38a24c458d86ed0016155c59e875280172c6c498800b1a46438c0c49213139e118c4a749cf926247148ed89cea1c7348c8e2893100160d9c5a0894e9a472c6c3768931238a348c4e787530c320db42574d2392620f948e2800b06ce2d040338d22966f3fbc1604b1b96362cdc8be893121c6484c8e2800b242e3d944e74b1b966e45f487191c50cf619f48f38b1aa1c72cdc00591c512622d041b3806722fa348a7b1c2ff0fa92cde49891c5079a273e3a887550f520dc43144931926245f48e28b370dda002c23489cf1cde003c691c0351637347c69149cf98ae38540a38059139d24c68e28b370dda002c4988e6f0312003c009866b129d24c68e28b370dda002c38a83671cfe133c25d84cb0e7611b439b8fed1c2a2594018893112a21704027801b1ec6172478e881716360e046d7882d12c23a0c5f6cbed11d538562b28e15001d3fb60c080650aca18927b1c96512a62484498895100361eec2e4882f0fa6253443186ad0d560634206896107120c541fb4e7fa3b61d42715c4f302152cde00591c5166e45f42ab8f63002e003c73f823b1fda38aa7b1c00b238a2cdc8be8f630aae438c90bc461129d438e7b28629028e016c6ba87509ec7002c8e28b3722fa155c58790e29c573d8c7158474a42b155c31086251eca08ec7f650dd8f6e1ecc51a4b37879a41fc59b91cd0c4239bc8418e2b80ba437259bc3cd1c562cdc3145213801e14bc83e5211929e41f62b2907ca41f46e456c91ef0fa948362a38aaaa417482c55087c31479482e3de87bb145d12a613484a8a38b471456a52098cd2004c00791ab240f17244b252018cd234ca8fec5cd0b922a0a8fdd201154546de8db8adaa3b7144c21b8472a38b476c00586ed23fa47128efd171058147168fd91c523bd48165348a3b04d20d62901c8331501480654985c7156147fe3da87b1154125ae13c90af05d50006000896aa3fb158c2b28946a3f701a4483907ea3f309a41c18358a3ef401431251df8f5e1894310808f23e9476e8ef91db07b22b528edd1db23be002c4bb814523ea45f48fb83ed239e004c4a351f787c62b528fac907086e019a8efd1df15a947ce33c85bea3e319a408551eb84f20afa89bd13723d547a62ed91e8a3df295c17c8a3ea3db0c744e351eb958a1f0451e51e98b7a33d47fe80e1092200d28f3c4bb23cb10d424c51dfa3b6002c4bb818123be471633e91c4a3c70e647e151e1866e0af28efd1db12ee060411d85570c42144c21b8fed08e9476e00591daa3bb1ccc83851db95aa0f3483f91cf23894766418911e95d72bac52982f314f92bae5708aeaa3af29c417f8a46a3ab447c2e98a84a3a709e45f051d18e622b3a8e7c67d0c4247362b1856500cd471600991c1801e251a715c013001e38ac23c51bb8f7e1ed456151b9809e2b628dbc82f15b108ee041823aa36b39a456951af811235c411d8128a34f3904402519d9542) (ReplayFast.packedGroup 6 0x205c40e8845193636a48e88474993703bc4f39289218a205c3ef881d1b5e144c9488557248e3d2a4f3d28906c203bc948928f0e621ccc7b284750a3e4a5494987e5088e1c544f38f6500b6147c64d855700160ba481e90e8a52b1cc47b2847500b6147c64d87330aae4a4c2c687e51bd6271a949c557248e16524f3cac714da2b6c5128a3f13ce295a948c0ef251211dc398928f86c22b3a944c0ef06c23a7a81ace591271279e3ae89e686c3002c1b080ee9e730b0415d833b017d326e3d686291e4a326a1b0c83d206903be077864501de3ce41b0872d25113ce693491b71e714a3672a88069e733ce4565528b8f5a471279cd26901de0d8479c92898c82311279cce2d0c5a111c38a84bb08de3c0479c4d379a6e28fa943ce55100e487c5364f399dde3ce287fc7d5062a43fa79ccf391545499e90f926714514a1606b8ffca26720bc89950ff942e447c50a40efa4d203bc56a4e7f8aba199c31040ef86c249a487f8dd30dda207473f84711b5e03ba779c07f0f5d03be2ab8a6d147e09a40778ef314ad49fe173810905dd27ee4fd8fad0ba22a1293ec5f320cd49d668f8ffd05d93b2e298849a974b2e947654089811200c2932c7070b8543fe93490ff15a93bd677a8aa2a48b19b49328626a29f2b643d88adaa1ff0d84376914f21fe0d84376914f0e5a39fc2389244a4cb05dc358514fa4d249d41b086ed229e39fc2ab84711c1a4994922c557248949de05b8594a29f49dc1b084cb099e49a493a86ed24e2453c93992658f5e003c8c0927ca29f49dc26584cf24e20d842378565229e0044279866924ca189a93bd26924ea2b3438a927715b130460188033182149d693f926906c21bb493a8e7ea50728fc1858a80a50309e418f82baa4ff49a46e98360a4fb0044145527ba4d22b3a93bd27714d949e68c7834ca4ef2a048858a56a4eb155c77952458cda49143124f018cce3c02939c4f30cd21882938c66d1e9949be415926d8cfa00444a35229a4522ab454f85cb140948a69148a950ba227e2935c3fd14f149a60059094a4cf0e6452c5265828e016c0b08473099e132c3565263a18647fc56b50d1a1a228a2930ce4f03a549761d2815d1a61496e1378a529f3b1edc7ce87d4a40302040184a038f662a621b7cc3114050d861b0836f0f52155c9004fe386620afa1b7c36f24b619b491c8625099e132c7f1525b86c249748f8836106de48e43108625099e132c279925b0d59497e17c831113e149761b7866b161e48e431284cf09961ab40bb925b82c2101292cc67f1aa5495e0a08064a4a720ac3628e0b249b19fc6995201879a1d421b0c3610aae310423c847723160f3402d84cf24a615943d487412402189c7f1814686c30d84926525583c60aea10fc2bd043e0b021b0cad506c2147c929847486c3495459e8360a4ab11dc929c735159149369268ad4a4a309f46f552018cda4802927c66d0cd20042926c747099e49341b7836112ee165433f823aa49b31041e68b3d0c41492e56387b315b10d564668354a4932b0c3e08a3a91e729b456d8a3f1caa23ca922c1370282491402f40a985de0b9c0548030a48f188491f8628a48b3b6c032524384760b0283ccd9120f149060e78a0ca47f060c11d49fb93f617344fb4ae195c22bac513523d8bb62e0291ccf6508ea147c3105221839e28f2862c64b18812cf633e867f23811016007814686df190462043618c4248540348906847b368c403400b847a0dbc0054263866a0af2005c405047a002c28f826306c21bb437a8f45218a44a21b0c2630016147c202823d1f1e11d42658731159e0f941b08d5284c7002c28f8405047a2cf437686f50e723d142ab912904c63a7a59ec00b0a3e101423a873115911016202823d06df158c57e8b3d087610dc1b78ad4a43319a4299436f8ac6273c1b75207953a2aac78c8ad0a26720d453f436f8c560dbc3d750c784661d5a59ec189167940363d78289050e2ef2737c6ed0f5d10160058641080938265578a3d14aa3d0c50343618cfa3822131c3d904c60d843d74b378cf63c0258dc27b166d10160058c41188a1cb4567800b1882311439d872d099612ec26886f50dda38b411e851f0e2a101458d86471be7431402f4b1b87c637cc1ec826307ca147c31684470cd6191c02f83610f5e159430a80eb16360d1c79081a70d6620b42998ad122c646ac903913296373fbc7f882c104b60d3408c822f0d66006c4a88965105a3c621b0c36d06c2096a202c67b247908f60058b1b0dda08f473784049de73bcc3d74e6f803224c473781890025101600586410016101458d8dd318893ce65588f198a8e4882716c5891c5930760178222880b08f458d86ed0dea002c28f8d39126210143208f44880b08f458d86f50dda002c28f862d088e1c5491f89310c8e1904322805f188a38b426884cb0e5a1cec77784050a8a159430a8757046225944a8801b12a617244178d30880b3bbc02f840524163ce460e818502f60f7c3598347105a049c7218acd2432256c78c900d2452297469b8a2ea01b29a469b8a3a9e333bbc721921912b640348638f19247230a45384f3987ce3ce470987af21c60a148d589650b922542202cbdf24820fa485c9171080a0aec161827f017d307670987af0516326c60e800e9263158c4984f3987ce0f743d790e305060a1479c91ab12ea)) (q (ReplayFast.packedGroup 6 0xdbe077855724f6006c05491290c5605145a8843b0d8a3f02077c0ef0152147c7c7801b0c5a111c38a83cd210611ec23c84cf0ac616ec8db91b90c8e017c863920681df006c054800b0dda359c2ab912908d203bc1b7861702a21276119849c86df359c93d846901de155c376801b0c5605141b78e6e9acf49ec39680a90a3e24e42394d398b76179c4d24bc794fa0e6451d4b51a18e2b5257ec0ef127310dc21d8b208c232c6c13d824916a1183e1c48a6c82a318ac0a88fe5051247d224ed1290eae185c0a8849d1fc90d8612587568037184433f867d0152147c1b0801b002611e200dc0a90a3e006c30883610cfe19f437686f500263d121b0c6110cfa19fc00d80a90a3e183c1b0873115f90d86308860f015244a433f867d0016184c28f893900260d8249ccfe502a20a2457e846112712bf600984748c1f02a4894800b0036184c307872b1cde11a407781511b81280e6c78a2f0f7e28d2308c0a90a3e280c30890831a722b52308c0a922522b54054861115fa1d5411980ee940702a430886ed1641256613c9230803748dc57e801a92a346ec5018a9e803702a400580ef0036147c307895108f211cc737872d05122f1a4a8c613225205447f28289128d0546143822f06fd006e054800b01de38b40a886110c1e18b422387151ace37643d582890502433c7da875712a22ef40328e4d05f208cc00d912912ca48244ac4dd98c26183c1bf8e6f046644a462049cf8cfa19fc00940a98152273c21b85630c4126064c0924295d319a43368012939f02a421b85631e4a273c054843715d1345e89f8ad895d310ec5744bcb903a11948ad4b519fde0dda574c3af15a924f6574893b85fe0c0c508461d8b9a29ca1d7c5631e4a3834009436b925a099c17a8bca815324f41d780a901de002c5a88d670c3a24ec1b5461d875e002c077893d16a2359c30e893b9a2e24ea30ec93d0ea224f41d7800b01de2d446b3861d06f2370614489389acf362430e89e69a2f1eac30e8d6696c30a1c6ec436b86d6144c1b5861d13ce2d841bf823300be05bc49c8d1724250dae314836b0ead279e14389e69a2f061c0494c318cfe484a5a8c93d075e02a40778b5122d92f1e143893896a308cc5a087530d9a24e24a9ce870fa924f61d78ac8927741f449c43af81de002c1d78e0b12760a1c11a801102860dfa49dc3af127603bc36280a916a2253a49dc00b24a513461438bc6893b0a244a743af81de002c1d78977028605149378ad4875f0ebc05480ef079a41f4792862124da2b521d7c0a901de1bb41d78977028a0dbc3d74419845e07021d7c72d0152476c91b862086df0a1c5dd40a981de155c054836f08320f341d78d8922a110662ab80a90f521cdc8ed8751075f02a42ab8ac906df1cac39884768187488451140a98186155c0548da7079a462c94480ee818702a42ab8da7079a462c077800b0aca1eb43d48bbb218a486469940a98aca1ea40618bbb018603bc2ab80a9099e476c0058d89075e2b52061d15101de02a426785570992476c949855723b61272054c5650aba155c3d6854502a2002c223871509a21cbc396804508e6016c06180a906de25444b2893d006624fc01889530036013c2e38ddc86df054426880a92306155c39684730a32476c39786f50aca15743d680ef0016111c38a8d89075e46e48db929323e2491433486ad0d5624ec0c681a508320ddc914836f14422a7c5568a3b140a2e3c17a8c310142032c68b436f8fa6250c5d88a9d14720dbc555493b8f5a1ea477743afa03a37046f39145002102a62ab81510aca1cb4239805b01861cbc2ae87ad0a8a03bc00584470e2a205c40e882d075e3d2c4a88965127a00cc49f8031003602a402785c7074a0d1c050919312753d2e077881d0aae1cb4239851923b61bd43d687a9252649143348eef8c4e0dac0e08707243137063d68dc089a313448a8855723b603bc94984730a3212762ae849d25293706934837f0c3620aa268c55701de11b48af855d1dde15942a284470e2a3704268895112ca254c00d80950b9220bc1d244d18e7613442ae8eef0aca1eb42a281510016111c38a8dc112a2259449e80330062254c00d85c91bbb0bbc41783a5014224ec09081a5068e3c826e0c46d0016425492784cb0f5a03bc00586ad0d56370420981a31e95279e11a837e82a303bc005827b13ce054428f858f22523fbc6ee8b1a993709ec1d48e9282a3279c2ab8c9b099e03bc2c6913924723d94792907d02a144e637a847116353d2e89c805e9937002c07789e70aae16547a580b319363d9491c8f2502a319ac33481509937155c2ca80b3017609ec2358c9a9e9702cc05d827b08e2326e7f7805f19360dda4f3c0ef0016279c28f8c41188a3fbc62c81451e954a5690c8010a5134a4c94a50c58d92050c1bf81b70e25279e862800b251203bc00589e720fa494c6c4894ea18b03bc00589e7252643146d3918b252b48646a95293828619b43134f799ef22a6a934c36b10563b5c9345291948e1eec52a528f95b61eec5515289a12a2b52922c6ed1a6547c642586ab248a47c2934c67f0021474654585cd1551431607786ed0016279c9348b209e971bd413d846d1fde2c6c1bb8c591f9e326e119822f128d279e13d8513079a3fbc37a837718b22c6c0a28fcf046608bc8fa40ef81de0d8494489e7218a) (ReplayFast.packedGroup 6 0x14487a50b780d2016c32184e719a933762e490b719a12b862ab864b19b9059657081648c9f1ddc327881682cb2b2c465816486ab39fc1aa90f58c4243d431542cf81960c04167416582ca2b2a02bc0a300ad41fe1ef8d8ea06b188c6c74fb58ef2077c37f4f1583d21bfa739c1e70801385653d82ff14a1365603483e8828f01a400b84ef028e18aa59bc31713dd05960b28ae1986e2b3a4b0c50b240d240e00889029243253443192948997078c94044c3961e354a0b2c1651591102e2f380e482cb2b3c26581650986102c56644c38d7e3ed495f86f31b421dc4323813704320d9c31387ad0aca1d343118e7300c9102e56784cb0d7e05943a2840b25ba498c7da804f0e2a208c42092bf25aa347c3ad86f30c8e0d9c2618ae10f5a15947e0898105e2189c3ea874d128607046038921132a2582570c3670f5e189404790348987013c4a98943129a301c4319047141e28a452c84a9873223aa205c4f325ae2d4426143558d362e020b2c165159908665a890d50c4105960b285650f5a2b3c26586bf1f6a4b6c39d8b5106ce4b749318355009e1c54205882b257e4b543ad86f30ede150c25487d3128625046038b15166e188c83f80650e9a070410c8fc1208e41e457082cb14812cde95f876f166e3c541f444a98b8a063c0d086ac82cb2b3c26586bf1f6a4b6c39d8b5106ce4b749318355093612a4310862509da435411d854300be36540b0816510821ab42e286030e2a4afc59b86f3243d2cde02787d31286301c95f875b25bd12a65a883670aba39fc2e18b3721aa1ebc04580310bce0a0c07243559f6a013c38a806924e613cc95f8e150f5a157441186270eb61bcc420812b130212a4535919d147a29fc134894307060d52254c04f25c2486c25492aaa5c3250c60392dfa08e299296ecfb51ed61d142ab92db22523bbc683862109da3f3a96dc1e51d9934d62458b36983b0cc469a440b904620ac1ef840b080e4afc68f8011001e1bcc60e52d983c2019296bc4f313654b566d092be9fcb13cc63644cb8996208c56744cb959a2b3c42084cb1d661c540278abf153629e4532910b0eba2654527895b18d63f9468190651401429693a80d704f24292969cb1104960f3a968ca6314ee442c52652cfa59a3ff409352cd82f60614093521b809e297488f8a5e9b17362c90d52cb8662076416152178662485a90ac15b0745132e39f85ef179a190490a81770d5a132c57e52158c824852960c25d0839485690a92c0898714fc03485331dae335426181610d59164e11d859289531fd425452c980b6148c66a52c787ca488403252c58a2a18aa961cc571a0e060411d52c198ae08ec68352bf8d7e1d4c4bc86fea2df13cc8b752bd871245563fa9154a5772a842e48aae926f00440098936a43f0cdc1615047a43e411a1d7c6cb09ea0eba95cc3df0cfe20a24dcc56313713fb633f8feca56f03540185135904244d43154b2384664ac4591894e80af026c02b52b58f4a3432959ca29062227ca958c2331bb94abe0a28066a55b07cc111425184aa094411152ab945e447c51852a994f20c2c51b52a7908e3322952c81d23c202d44d4516f936645ba8e2c5c9156116ae2f58b090b5611848e245ab9612419c2d58e9292332a642eb89fe8c7f012c48c863ea5470be465652a1846a070294fc6cd03814a760b4816b0579375e6eb91c4a53727cc4fa8c29140d419e2fb906688330a1c20c5299850e0df266ac62119aa189a153c2a7128515b664288130ada244a94bc015017d22364468942a49f0cc40f1822290d321a49274c11864a275c71c8c10a52b0e0c18583f493af0a0c4eb5209a2b24822944ccbd0f421a1293dc2930af149be2e38578997315d42b980a3197149b61d881e304f60aea934ca6f0ba629c2929c06709f136565a886ab0d6206840b08d950c05139636584e4a49f00ec25a5245867a069421352438d9613d44d950b394ca30a453c4f4b827a2d447a5816b0d6137661448dd92166003a91dcd1909da1d5a68cc27b1a32017a268c6cd09a148de6c48b61246313b48ac5221851237628b7d12922dd4616118918492eb003c4ba52199b5e2072904c37906ee04f48f849b98d9626e2903c50f0dbd47d68b8827907aa40cc1bb91f18466017a8e7c94d10c6250c603839d135a201a36ac3a10da92bf62ab85ef15f9279612489e4a32b18ec81788068ecf11643b386dea2b705dc0b081a6a2a303842438034831f063c4fc85d9150545168e182e8a27301748ca50cf94b6174c52e50c59e2a462494050a3862a0c5c4f65095941a23ac52150838c7618e44364d3583ce1afc69a86fea03b034c0184fe59536447c5544fc18de61dbc7df40a98aba02a45ef4fb58de249ea7a5d16d0c4e1eb43a6837c9e1b0eac12683768e430a043904eefa252315a23cc479239d39be1db86509c5b0f840084ddd8512428a6ecc14516823f945a84dc18d56104c35645b7866616da6c7c00f1e19359e1408fb496a3190c91d4afd8c82164249cc7d30fba1ec45118319140d12760f48b1a8153472c054447989de019a1b7c4ef002503be91792308153170c00dc6c10d8600c2005c01b001620ac93d80ef0e6202a428f872b127211d2077c01b001620ac07741518ac6004c0a1862a81df02a43228afd0152006c00580ef0aae44a41b784370c2e3f940a887ab0939))) (q (q (ReplayFast.packedGroup 6 0x1565518a93147e28945048055158d4e0e2448e48a70310f4385537f8cf21c2a9bec52d0e154dee0a18d32a64745ac56751aba6164c8a8b6c33b16d9421602e864322d93c5e6788ffc9cc714fc35649758a8e42124b2c6c10d86019a49fc7a90ea524de7318975126e46ac49f89651e2e151c02a5331868206949985379834605d293ac3d5065249d29bbc6bf046636843ab53758bfe3b743a187e6a6e74dac37c851700bd4dc62798b66989f099c627536f96a245b29b6cf7f06f94dae37e82570df14da68a9837ca6cf099c1798c66a6cb4d8c0a1922113ce01929b1c06926654d860f482c09cdf0d0c7124cff908619146648e6f19fe0ee48ae851d16b61ac435592930bfe069a9afc75d158d4d7602d80590f094d6e01a80310b854d6617b8d0ca68f036c1979346996b1b0c65a401b8b7a16ec06a8487003632d45de4f29850e3ca29abc04b11ce1172374c3430dd14d5619d86e8a04f0cb48135353943a1c9c5454dd5865a375283bc62b20ee18929a8c4db08763f6a9a7c2f305f6282a9a6c81d0a4a45725afc0db16bd4d2e290847aa693061c7fe53479a3e0baa633cc67100d4cd627991cd0c5109ce1398854a58f02ac0688092a2c7458c9638d52a2c700448b193349bbb27940f682551bb94d161d98b1096bb1e149738b5ca687016c02c8780a6831afc13d81e125414cfe19d933aa67b1ce419c910ea67709ec7f78ff1057a07a405a805e9a331dbc68c4d858dfe002c37d4d679a3e004c7fe8f0b1ace361289ac759239a44d299cc67f07ca209a66dcc0707a1193e41b8cdb0c9e4572737c8171cde206299bc3e5266b050c4f392c78cfe4ccc96346018c024bc639e92f0a66713d40a853318bfe41a2676c7391fc1324e6768c9325ed1fbe19f87eea65f3b14563532d95023194504532b8eda4c6c4bc8752a65319f492c532798c6200a679ccf314114c965048ced14ad2596007801312c924fe0078013002224fa991c30913e1259600889649fab09740f28fd4989f1f0c62753218bfa066c357531f88da017a98ec7c310da21c442688a101360a7c151830703a9497605185769f6338cc7d840538f86014a207c843081d2fc61338bf09cc315747304cdd8f6a337269cc55f1a71475602791d4974717645d149638e52258a722c3bd1c893db63e18f6ca2eb15248ba49838f6a260a4b4c3b312d143fe41e88230d8a19d441281891a6542ee75390ba993b172c64e4cb98f8632e22b6c7c10ad93ec63fa8fb09bb305146ec40538f92014a6e3cea71b8d26be17989aea14b0cdc8524f4b80b23d2a734c04f21fd08f6734823ca1fb0bfc87e5039809e40e2207c5f1081d26ae75389aa97e31f0c5f84cdd809e33728cec04f2339254e02789529273013c49c4d39892a34e2077c27901dd420613d9080a35f05fc8d75107809e441a845c04f21153e760278f9ca3d3013c92e51d5a3aa2d928d4c55523d133363648ccc97471ca45d149638bb2258a667c04f199d465e7fe91a8874b013c1d25153846a454a7a4c171232d32de7a48cb6a22b017488a4e4580b23912897c04f225d2e760278b9c96ab013c5aa4ba1809e2e827e2c04f1f89380e0278e029bf309ec6fc4c89809e322269dc04f1a7534c60278d3098cb1f0c63247678f721d9a36ac7bd0da9184602e86109e33013c78c4f63809e3d8a8ecc04f23b13b560278ed480ab175402a4cfb809e33ea5f5c01917d5317e38b8c5ea2eb1fcc8ba52a39066159a4c1c04f130503de41780f6a1ef19ec87b4c5184d23142836c26720d9230e02788c29efb013c7be4f77809e3dda45dc04f11753d560278f549d87013c7614f9f809e3e7a695c04f1a552b760278adc9baf1eb46eb45ab8aaa16aa927c04f254518f633b863ca42709749274c3198622d0288fd213168124c649883669f0f1fd47c348898aaa2222864c6bd21912f562ce8bd4a1d3013c88f50338aae43a24b4c27920650186027806080db013c036440d881a25a263cc84118f1340e0278d0295f7013c57d4b75809e2dd262ec04f18b91f6602787d88faf013c3eb4b65809e2d923eac04f0fa91f4e02787d295e3013c578530b87e24c2a7dac6c31f69474e3358c3695d70a345754ffb863a474a4fdc7cb13f531de3388c76989b09f46264e518b1e3fea2dac5b51ca13dfe12c8f7e9fab0cf47ea531b8eda3be2983c6bf0eda1be498386faa6332a5453889f925ee291a8a8c5e90b7a45442dd531788ae296a6f0cde115294c567eb81e726270804114531183ce4a027ebc1e11fad2fc605082f717e14c362ff930c86d317fc1b4530f838632ea986c3430fe14c2e97982fd13dd4c260f08b68a60f476c982c9790ead4c0e19d8f48a6031afc5ef52ff9b2a20aa97ec3431e914bee42485ff06821fc297cc3230fd14bde13782fd20754bd60bc81a680ab0c3402a52f385e60bdc4fa4e6184f215942b18e61243e2c9205fc08302c602fa978c3430fd94bbe03483eaa5db0c345044165959e35ec0b252eb85ea0c344f849af935e3e82974c8490bfe06941a0910d00d241a2973c5230f09395e3618e56a5cb155c32085f10b214b8e29385110a8533a613e8ce881d303a404952e1a402271a96fc45715254b76419899499ab016c02e84ed0c86086466a52ab830a0faa49bc00f126d487e0d78032a40f157490385bca437005c07252078b76) (ReplayFast.packedGroup 6 0x155c8378641161e18842768543179a130c0bb86ad0be60d9c91c8d06898700d483786410aae130a766c1e91d9945be3ad8fe09a0f155c3128f231a0d36c65328db1149d311e41d8c46a2530c8417450f592822c5482b508d8d86077c37d507d982e017c40e82550df541be01a8ac8a0db02e4161504ba2e24d82819c95b18d61f5a6dcc337221d36c653c90fd159919ee51b838f1599164e3918a8a86df36c440d40bda65200d605e80351b7219ec2c9864110561b142ab8b0f0c4a4b0c0c0836f2719164e01a80bd0cf620ac6dc89310aae48e4320923d179a176c0c285929b731b1433d916f169e465a6abc67b092e4bfc8e5904a967b41b452a40bd8aae00d4320866b179a2c3c1b3882b0302126468f86a0806b155c59e8035017a19040a88621199b1af49be89070df24d0c9b94ae19c7e1f5a4e7c723151125de4a187d6928f1c6456148618e2e2b12413c6c70d92019238fce871f3900d632080bd06de2cf401a436f8de2002a05ec6410179054641c8ae0817b155c59e86211eca00d641381510aae2cf401a86bd196a19042ab87af0512189423c937a806b02f401a8747167a155c3208bcd0c422d040a18d6506de251c00881f520dd19f6143896c8c9f1af42348cb50cfa1eba05ec0bd0aae19043278bcc8cfb0a249c5464f8c422d040a1912b26fa1b2423c461b8332355a27cc71d0e3e284a145c3991f3900d601a85f5211a1cc40a3c83d0fcd02f633e867f225500d68468557006a19ec5b5914b092e125405e8147167220ac04589851b6e00420a3d0f509f241dc02d903c817b423433d914b092a125c2ef855727120a2c4308bbc806b423401a8557028e02f4145861b0d8a20ac97f893109321c2c66691dc8c3702f484686c50cfa4932145d08d02a3155c59c86c51e520a249748bbb139e4cca05ec147211a00d42ab8cfd02a21af439587af017a0a2c234861b25fe2e9a30dc67d174d0a2e2ab936b0dfa44a415481b30b32021414540bd8aae423435e87af0e564e243278d3f05124e2c234936b0df23ab48948e6f0b324d0c05e4151a5ca33f484685571b7205449cc8e492471054667e92e51b720544846867d0cfe479438590331aea25dc02d840482a34b947b28cfd211a155c6dc861b24721b1c9b481508c3733f49728db90aae42349c48f650cfa4794819907d0c3536e63f0800b1b721dea30dc70b0d8e186a819c6490c9635d43bd800b0e1540c60598d64939310f47244827a58620aa16bc9c91ac9051e2ab908d24a633f4197832d0646051c35e872b1e5a40c49c5414799fa42342ab92e51eca4e840a3867d0cfe0b5c02d840520650b5e4e78474828f3d949cc92390d8e051c2d787af104e0b5c3f0870ea743155c84682c51af21b1c91c867d0cfe359a929c2831bd5412e929904aa34707dc8d1525386de4e5c929539f88b60bba9cec39926cd4e6621a9238a7234d4c3c34e6f8bf239ba974c55725d14cc604a862d0b294ba633e84f322de18ac36592aea5631afc86c508d907a423293ac957117d49667b2875524433d943778758a11b43ac846516b867249b2846d259104540c62348ead0fca1b6a41fc73d0fcd00d641f908d206243ac009800f1a3e00448b580350d4145ae84691c0a203025407f4b898e6e2e22633c7bd18cd40c6846883f206243ac0085031907e40c4875c67d104540c6846800f211a155c875867d00ce13bc818904aa1d7354c846c83f257130565b48ead03d6017423949c190861f9a49bc75b0df245ca30dc0330e21051e315862102ce051a240c33b138103a68b5802f805e1204991402f818a19b407480c5211a186c2ae85650ac61eb49918669109243ac93a8011182a1cac398802f266224dc71383a913ca0df2846cad5211a4dc4008508da64603148468d330e66450c6bc81faa1d719a49c64ddd9dea015267fc5310e152e0e5638719152503a6062866d264603a4699468f960a2a0230ac68f0d2a1f9a074c0c52646450c07480690f5a473430d81f9170503a69cc9323018a14c43858d7923b9031699186150d8a1af436486c70f561ea467f8849182a43ac99180692562019c0a29221168237741ea86471882389c880804525d203140744cffa646185436287a919fe43ae4308d6499ff33fc99186150d8a1af436486c70f5201a4033814524422d0431583ed0a5a4e74399870521d64e429cec71105b21fa434d87eca7372ac451f8a571e8628229c8cadb24662b1c51f91731502478c51252b1892e423a880c53f2201185630a92b115a94da6249870a99e72a8c6798ab0a5634dc427992d7239a2d44310515392be434e4319392a10b07d4869461595aa42140089323210a18549c4872b046a0a1c9b44615a64642149588235050e13449c6814306fa05ec2ae801916ce1c2c38691530c2a12640d78bf70bf64d8e25b86aca563421411a828726464dbc02c938d02862c441be5085a6464e4499193630e5633fc84292b1001e2eec27a8c6ca6c74c8c9c69323271e4ac69b7805904664d8c0328b11256121860a288611681386602d8e18a7334dc456a53978a5a47229cac22f06f94b16249844490c34b14430536982864da29c9c3f515014e462b1856517754e3e2b1856527154e3668f870ca71700cc01a870ea20312348805389850e37aa9adc01300224d6a9c3cee515194e1651a82671499)) (q (ReplayFast.packedGroup 6 0x290c5208a47148a0e244c18943129a301c95e8863132a41e484a875d17662932205c82d1082041c1af866b105624c42ae8cd500162c0c239840b14e229bc4c18943180e11e43ad875d257e29da23cca590fea19ac41588030c5a47da205c55d0d8a367417f835f009e19fc005866b0aba2c0c1af82ff009e433c58c8c6887a31c8c885435f8cd615745818839108220b4027800b14aa29fc5508a6b15220bfc13783d1130501f6054882d108220e40059263020e1b14205807d1492290c5208a4707120d7c4a1894d180e4af4431899520f242543ad875d12fe29321afc841105a23f487489830e2a1c5c23c407d801602a441688411072498c083866b08161b143028c0d14e629645388d3505e22b8c71f893b06be43a44a08b1500fa1d6c3ae8a7712ff1cbc7f0435f8d8a20ac38a8723271a29bc828817b0bfa385a03ec7f512fe013c8748943180e2334841880511260e4c137835f00fa0b4a69aca73009e2fcc47e4c0d80160bfc606879f04de29744bd8a5f0b9223f45ce8943128225348e78c07162a218c22693ac9837226c9d54c0d85fe013c6068c1b0cfe297a60dc2ff009e2c6447e4c0d85fe013c0058a5d0cff4af49d1440b809e29545578a7f154229ac17f826f080b23f41e8c941162a3b4a083c66b226a458a054cad1015243ac054866b020e157460d93a526b5041e98c810701522aac8e08a670cfe4ae4528800b153a172487e8a7a86bb27cc6278a28828319ac776410781524ce487591c081ef23f455440a9a6321fec335882d1082041c2ae840502560d748da8a671b4605048cb935b181a0f4483285c50d3603dc6ad8e7f1286380c29688cd22e63e1c0548a388283299c53d855d0cd6002c5818d5723224d6c87e93a502fe050452889d91b7e19e21aec4050aba19ac0a2814326b60d7456443d18cd634d4903435d892e3f2c1f1840a820f002c98c90c307a22aac564882d0ff646d40058a9d108229ec6d1835d14ce172487e8a51020e0c549998a1e86bb2b048d387171e15041e533899b108229ec0058a9d0b9243f46d187fb236a20b430288fd1c06250c4a69173180e204c46688631246420c449835d14a2210453d800b020e3b3e4758a1e86bb368c53387fb236a28e4134829f1d9e0d72796ca11063227d2785cc0923b1277e2e687d290af01a433586bd25fe2f7c13c8f2d239a07849cb8ed688f30bfc1788f0b15c638fc5738a45149a066c01f85fd17663f5c093812908c648021e8c3d1159111363b1905e87a3002c9d3901f0cd636640348841105a002c98c90c3153a266c5288aab14f638542a38c69128625044a68bb1180e2c54431903707a218b42268211275e1a14546444d8ff6013c8b989de87a331a44a18bb1129a218c81b8941162a301c2a38069223e11e40d493a9019603349d787630c72113464483d110ad4ebe634894d10c64a8c4a08b15275b21bc44d93a901964eae0c883faa753013c16853a7953a1724555501fa03e470298cd1d315a503be3118a6b00161af49998a23062a3b0c4a688631d3a23ac51e838104f22f7c2b291cd272e07840778ed6880b15743358625080a1a6c2dd4d978d7a1e32205c55d0cd6276420585ba8cff19fc6cb50f78d8a20ac69983e709e6382c9648fe499a71ccc6694f39a45e3ce26f0c43d09310b2617982c898472a5452e8a471bc24c643e48c229aaf01a42ae84971aae139c87b4c0d9b2a3032801c0d920054e962ae8185030210144ec535b801e4d6a9d1c26f117e0b2a841ce3321063ec29d0c1b703f53b5e4c08ed69a6720ac36283e71a654cae35f932aa7330bfc6cf4d67858a0f8c84b93651acd44d641586c507ca208c69984f326e24b5c89a512f85f244ba9c4c87110aa0334166537b815639ca9b9ca791aa6340c1f3912914014da65ef86fd03c247329b0c6c9138d09261248238a66f079c19b82baa25f099c897512984f244a2083c1e7020d4cce0fb88eea253035c89445a583ee1692083c27918e207dc2009281063e42bc083898904454ca648989430fa54ba6391872514254b0e04a8c489abf1b246af4e4788ae0e924e7ce471f3228824a3c9cf128e2a3a929ca8f08ae2b0a787c0171e1d3bb660388cd07123bb24e7c717139d3c3e2438f0ea49b0bfc53b4ae785fe2b9a91ec86f070a0fd28b3c6bd22cd4596137916496a70a745a987d6a473265452e5033861640cc6a351e592b631ac3e9517d95161c7455f512d87063e7a85fc8c1059511de21d8476a0ef1b145ee4c31968642fa5e6c3c30fa9240e0fb912c880b41dc315400b8016155c3358641179a2c3c481813b1862050420249038016155c335864106ce2c3c481917d1055444e3ae8a22a17f25243ea4f6b9efe444a63ecaeb15c628ea57ec73b18f9054692f90bf13dd00d6042896c801700d42ab86410cd617bc5e68f6b02a218843bd8afd120e002c034853f0a5a1aac35684dd108205840d381171f152bf657e8034a3bb1cb435e936aa0ef14b421e9076a32f0604415506f867a385a7c9c1e11f2519ee33d8a649a0f1edc15044bd897a089a448d2191b5e444a261c4890889086602084d8817b4cdc6c740359a0e41bc05e864106ce2f3401a855711220594261821902821dc48468064912302f483786410aae2c3c5e680351121341e2ab906f0c8202f41b38bcd098605040328e59017a) (ReplayFast.packedGroup 6 0x6d44ac920103c6087402f841d08be470c2428e10961b17f419e81a51c0d16c63f988c2897717f419e80b9224e165c90b851f20cd12862fe833d0942275405c91270332165c83380eb0a3e09fc90b44a18bfa0cf401f84a1034a41a2250c0d10e7a1cec38a80650bfa031c19e803f00d206140cc81871c0e02d46c7805d0b6211f425d84c12156128421e8019161a2cbc85c8c41a36e2a6c56c8cfb15612c360c28d8f00ba33ac2928c410ef62c3416f4c4193a626a456a45b1830a363c2d8920108be150426b45b1830a363c0c3873b0032102220dc5490a8e2a92204c54109ae310435641b583b209f41df81b481a301942fe833d007e102403480d901ae066498a89d501a200647ef40d1881217f419e81991c0e00fc03280b501a2136c03480d901ae4c4c85582af1cb61eba204c0650bfa0cf401f85b11c0e359c7fe848b1d0212146a9801501a60804115841b081220a456745b180ca17f419e803f017202ac05a81050b62480406884db090a3ff22d8c0191fae00446a9848b1fb50346900845f22e2017c12e8d7a80cb17f419e803f0e6a16c40328ffd091a359c26d80b901564804231935119322bd407540658e6a0cf401f85b10bfa03440c2819900ca381c24480b509ba136c28c8d8fa2e24b0402f4d7b8456107417282009acf0cf401f8e0709ba136c0cf85191aaf45c45cd805e9aa700c407581d903e608a2649c01701d52f5e188826d012e341a347c5f10fce20b4424868e929f1af439686f890132e843cd880286b302ec1ac85f508de2f5c71d81e10c0d0d6605d80591aae17c41ac82c103c243b440446078ab2181a404c59b0b2a11a4303c55b129d0d666a98a091ace2a046ab85f11af6295c17e8a930176016402d83811b5e3fbc0b98c3515b629b472a8d8d0f5215142ac855b0aae09bc5588acf129e2af481d85cf0e562e340f088bf192620b437d8c07119a1d6c1ac8607101135ee05d8323111647ac15e86f502e6166a6abc0bb00b2355a6b3c0bb00b20cd473e8d578f5a460423490ed0b31354e73780451a6b02ec19d85f9224604a2699c549157933564218819102e303632c8dae97030d0c5944b0f8b7a03649ad4ae385922ca499142c9865a0cfc571802f15020ce451f8a5704ce2a8c1a18a0914da0e0c63288b117e22ac458a8b81018e0b22571c339147e2a8c3e1832d14ae0d0c50480a1067e2a0455e89c115b643941cc863124664d9a4ecc27b057a3fc405d825700bd24ee3b98ad492631db498386bf0ea21d4c21e805123b61cbc37f81b1136219e42b0878c910f1eb4781468d873220cc346485794822d6451341b983721eac386467f8d7e368437f81e90ea2145402f466b90b628b223cc717158d0fa60058ace82cb1af4397870a820f29cc2e48a70817b2a8c96f8ac68153494c54f407d95aa002e3358d7b00fa2b2c054807d017a041c534800b23a6498c56b866b104620b44208a7d02ca257c431882b00d20fa436290f726664b5c5108b511d3a215c51d40bd8cd6208c03e903501790d5617e8a04817b01f405e8aca828305bc96940bd817a2104335882b200a41440a0855d21362e020a0c07d107202f4534884114fa2b5c52980a904de4af446c8c3d144222fc335882b200a24c43628d8f155a393497b8a0502821c340fa8fa1271e2eec51d827f258d050603e8aad015220e405e866b105624c456b8a690fea20b40058a9f0e6a1cbc5478499158642c4350862d03ea3fb205ec07d017a02a203ec07d210d03be0f486fa80fb02a403e84f3020e0d54005883924c6210441680ef028229645388a79020e01a4335909707d21b1487b8e0b26664b5c108875b25d22d448ea88571286301c82343558cd615741aa4165932a30a43ad862d1c1a1ea45874141815201f4083866b105a210441c800b24c603bc23c816500d2425c1f490b709e6299454d8aa90fea172433f8269146e05047f28abf0f5237b4461467f80162a6c2e48547015201f40838a650fea19ac0b2884100d2425c1f490b71072498c416804f0cfe4aa40a08fe515be3b5435b90068cff23f4254d2bd128511e608380690cd6425c1f4800b0d8a43dc705933325ae08443ad92e916a239a442b8943129a301c4318995141e12a451440ef820e20b441c884100d2425c1f48a7f01de2b320a0c1070cd6425c49890e309e601a435f93011c1a4b5c9b485650dee2d4476b40ef820e19ac07790f6820f13cc3358b67239a4dbc3159243255d01f6054807d028219ac6998841020e29e20a0c66b1a66157433f80e326b5041e33580a900fa20e4083800b24c621044168141110e19ac699816500162a6c6a98aa90a8e27644a1893b180e09a44ca8a370eb61d7455f86bf08f1276647e9373255124ee4cb83890fea013c4a1894d180e244c43189951c66113449186b70eb61d744378abf113611e451b92a91eee064493548878cd620e46998acc88f34c042b1856525b21bea0a0cd3314c9041e3358d6680fb002c41c9263015201f4527884114f2002c41688411072041c23c867f018e157402782ff159a221c3fa826f059a050445f4887820e299233fc66b170227642f1869b06ce126a23cca4f14f211e41378a6488f32a6c17f80f70817250458a888686bf250c47e407d815220b442088390016498c083866b105624c403e855d16063354239835f0816)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c9c54fab80163eac3a98751046e017486b4fab80161dbc3b890d705bd1b6e3d684690db53cde31e883d187f30fc0074ee18812305c32d83b91035245e39389169b2321243f84d818e6e26dc2378b891f56137c34e8f370b361ea46c04d158ba23172627c6bf0eda205c37c8c438a3e22aa41fc83f005a210c803838117c6364462788b9177e22c458a88b7168602843e0828d1a2a296c5378a451dc24bdc62189c09a2b210c38c8d1498cb17944e04c4f98ca313c5214ee1962a03b438a8d15148a4bdc62187eb068a1ccc5454d1588ae3b842ea862d0af2205c3d08d14907f210c2fd802d107e03b414683450fd540461f3800ea00f206c32d8d72a00b1a5c3a987550cb21b2c27b4ffd9b2a20927f6c5210b213f963628ace805f210c0174f398e1a2b3a492c18107d923a605d89a88c9716442ca85211f9d00be1da881b11d22494005864b005d23a61da88191036148c7f2827b002a23a46b9805f1bf2020c88a48e980b205c44744925876a206440d85231fca09ec492824d1726017c79c8171036223a27f2c27b076a206440d8b8b182e1de40b3922f03c242027efd17f084d3f6e41c8697181a2062799c76d0d7e3cca774cbb11dd2244a7e5c25304c13ebe0278fa09eef10b42714be397c610227b4c9a910393c863188d3a97c726845f14013816e0684090400f8022004c007896c9e1719542ca44c78b8a17342634ef58bde19547834eed80b208cc87d4c738bc631ca76ec5f31e05376e3298dda9daf123c7248fda9da709e48874ecb9da629ac1378a549d1f16e43854cbb84f209f462a86791975307e8818c1e9d1b1aac359816d034d39a60f885949caf0cb471247ef909217ec3f74c0b98161f521b0cf7f02e61b2c1b044379efe05cc36586ff06c3147c21b836100bd385e2ac84690b323dfc37f4e11866249b26f6c3af2421000e001807909c645d25dec7f314ae002c52548878aaa2d2c72b87af177a11a433f88869b9b1d748f149c98be23e2a413ca6d01d22af2033c9c900ce4df45d340678d92209c033912a8c1f183c5404da79dea002c6b34d9d9486404452a4d679ace106c54a4d8f9b7615e46bdca9108ae2b12427c457109d359e20d8dcc9aa729fc3188a709a8b19cc2f285bc912b272c44a806921e10dbe32a836e9977061c2dd48458aaa16fc2dd818710892e0e143939496eb495402f49cb8bbe15547d78b6a908b43c40728595002e197423a40818aaa165c36d8081002e2dac76585be88ab20d4578434b94120bdc13382c50f820a3445a8927144a0d141a581cf07e2343414e82a115460e0404a809702b61c6c56a8455108a101c56d89cb0eba29b47648b61088e181c2cb44558e36073c3e089a71d1e2b3c56d8e8d073e1d745498ec90dc211548094b3b958e1f0414684a318d623fc49389a7154602f459d8ad90e3a174c3ec91ef062228245ba8579052e028c04d86e51dca3b04031c75f00c52dd65518ef50a92419455e4b3b9a8a128c05e8aa3158e1f0447f8927134e2e0c59d8adb25121d7436f86e30f421aec35c81d1163e15e259dcaa3158e2b5425180bd0f8222d4421802d15022dd459d82d50bfe295c3f38cbb039e28946a8c733159d351625189271aa22e0c6a28ada9aa32a8c2ea8a09094647ec2e28ac7116a210c6208ec716ea2a026a2caa30baa28242e284a3017a2b1c3ae8acf1d922e045124c418f82210c16a8ec71dba295c540901b14492dd66358ac715460fc45ba8ad917ff0e041cc838315b629b456a8843090a2f8e40d8775165d2dd6146871d0ba64a0c5ba4b3b916a23fc504932d0142175459d4b0d81b63c824acc5f1138119f60f4805e8c2b0a2433e453b839e1c6c3ae8f688a5722d447f830901da2a8c3e18c4f18ca028452b87a504d20a6c53681c3005e2af42fd852b144a01040e78ac70e6e270456d863119e615ec22384df0dfa18543d486c322a114ae2fd9026898f07c42c844a1898e0112242c8430813206440b83b7165d100e7bf8d44879b1b146a841b58f722652082caa31dea15e2032c5fd00c9034e3d587ad08890346055896c80cb2f8c08280d101a6036406a806507d217f4295814901b60cf401f81b51ffa0fbc24583a904f60df4119823500be00c422f8e10836b3ff42458681090a2ffc6eb855f080631d401840d18bfa0344069873b0b56036406a833d007e06d4204918b1b4e0f347fe866f0a65121634085ba836b17f429580d301b616ac03280d107d21cec01f8019090e157c0da84a1090a135a295c33d016a12ee0cf8e068943462c22285110a4e13ea0dac0d30abe121c06c80db0bfa00fc21d8f0f09ae14ac7fe410581a6036406a85fd067a00fc0da8409090e135c082853b1ff904162fe833d020a381c0cf8d56820b0cf405a81051b1d1026945803103b23ff424584d70a7645c415d41b581a6036c06a80650bfa0cf401f81b5020a067c2048019090b117c100921300bd10269459124836b034c2d580d10e76369c06c85fd067a00fc70380b51b1e117c7fe866f0811034e03280d10e7a0fa438a85fd067a00fc25080d701a609e425d8b0d012a02d408281b5188225642238485236e2a6c56c8ab10b92106c1d24c418a7e3ff24acc03f067a17f406884a101a609e425d8b0d016a04140da873d0e2a019406384d708fa3104242d0b907ba19d485241b5877e) (q (ReplayFast.packedGroup 6 0x24961be892506ed40061f2800e9e1b0de4786816700bd3fee2f88dd10b2a3c0c7d6c0b112d93d36133935896830d9c5a0896c9e43173476a41bf86463f5c0f381bf04f2402444580e70b5a2f7a631cc631b7506fe13c8323201206140fe81be9e2700e4189820a8d0f1eec2a485d51b7615cc342809f01321a1a5e8c56317a13a9e11a92989d1f013c9944e6d8ab615644b687a908de2bf2710c6731e9927ee363849512750dd602e822f1fde0dd249dc5bf1d1e16ea42dc9fb155a28142e78a8e9077039441d8a0510b6156c2ac855512da3eb40f08a8f0e5a3c4a42dc83b140a03942e2885b151e24ec7d6483b81ca171441d872d13f6155449d4dd1a1da466a0bcc1790d5920ee07285c51076216c49d89fa9b831bec37c81e908e2017a694c0bb0cae165249dc6bd19462d2c49d483b8ab615642aa896d13f6078478940e5a45220ec0c78d291b82039450485d7154503960c7883b245234a43d4855f0ac225b433880e518e537062b0855f12da1ea463b8c7315b2039638981f9200203926dec673001d34a6914883b0b8a16fc81685ba9a4719bc0074cc7801e07ec8a14cbb8ea213a40074c4784ae07b22c0c72f0b0124ee65d893a93731eb471048f98d8a406c350483ba452123c0c7c18f140a2a7c2ea8a8e8b8f1c5c559458b8d8a0b7a206c6c50a2e435c38543ef95b64a3c40142af855e2a7c8fe8e7f15290abe15791fd0ba639fc54242af951e171c73f8aac84373a9c4c940d39c6e2012055cdbb0c62331a019c331107602ac019896d04fa31d2019c033107610fc06982af167108560c3906881a700cc21e801911f22d5a019c83b0156013403283ef081a36849a586c506620854109871303ea00cc27880d30575085641d80ab012a013403283ef081a36849a586c506621c2c38987150e6607d410d8033042a003c96689b907be17148db85e71ace162c56b8aa11af60e925bac3d706ed20ee19883ef081a355c28b91051075084e109870a90770cc4965883b0579214e1eb800e90771b1413d82de8b172b6455e8aa3152602f4790440d80b601641de80b519061e121f7c331077e214c206877313521dd40cf80b50b6e0b0c9658ffb04f609fc4b68b751076203c0ba858b07dd2dd62c584268c37251c56e421384261c4a206c40d16e9085610a861b001d1c4633c87130e22347a5c3c4930e252dd64298b7515a9087610e842696eb0efc4e9852316ea05c46418dbc96eb017c12e924490a70efc198884716ea09fc5f082bb015e095c02f852310a52dd642383bf06622dd41618c83057a4b2c13d885312da148c6ab816d084e36f42c5c21d0b152dd6423804d1ba2214a060c1f718e2054c06091c693b328241828a5692771eb413e91f291d315942b1896c8f0709fc9bf4711831234a22c5c6c5270239b22c0c6bd221d103641d8ad4809b01341698523081a274c49d440d809a0b4c29085230f062ecc28e8331081a162c00c81f503b21b2415f877b167216042aa870d0e261cd424c91431b81131626287108f0702cc2ad85988b1701341698521176625b42ac8b390ef5107e8e18152881b013419882bd057602cc0ec896d009a156436387ae85a70cc473e917116e9013619887ab04fa09fc026938b081a0b4c20f84690a421e0c6ab80b9055e276220fc2d3009a10345d9877a85a70134206827f04fa1eac9c5833105a62ecc6de841f0efe355c12b80b90b15107e291841e8b172e1c3bf42d3866211a42908dbd0efe355c12b80b913b1013619887350e5e0b4c290858b009a36f46ab80b91ca2274c56a404d91d201322c5c7350e5e148423a8b2d0ef50b4e169805d0a46107c3978ebd0ef5107e423885285a71cbc39a827f04f209ec13e833122e20b4c3bd8dbd0efe25b46ab825d0172010c909870701a6162c20f807d09f5107e6918847083d162e3d687ab001620ec27d8e6510450b4e8b8872f0e661cd438a827f04fa0cc43ad804d017602e44d4805f00863acc12e92130e0e00cc4dc80d309e2003c2c5863d0f5a16442ed8279237246dc3d685910b8a099456c87d312822c545588a0914ae032c169458b8c5a162c0ce863d083a46dc0c48cf5188e2b646f4c9fb0fa5311e8728943180e200c56d440d809a0abc13e80bb135202e405986c506624e2c206805f170f09741168de900852766290846100be010c5c3440d80ba3af2026c6c5081a311c026911113b1311e3d6855b0ab23f8c0ec938a93b30cc4882922d0f09013619891050eda01343b98b9317c20b0c96589d90f5a09fc4b689790b3211849104bbb83021072206c331220a10345dd8c47135201343b98b931ff60b0c0ba89d9043a0fbe20e818107dd10360ce8331001e2eec4d4804d081a2f840b092cb18b209fc4b684f11cd92eee3978331220a1b1497387851d7a14847f1859903b2156c2ac8bba8a2314443a84f479b3e3d1c4ca5103826e18a287ec631154543ee0d285fd20dd43de5518a25141228fc02a830d256943ae55190e38c622af2861c5070f0d42965328a79149e4bdc500509b958a1c6c51150978d021a0c00750878e2e2a62462c24704bd10ee21d88c4a1030c8475550678176017a783c5ef1e0d417e05d817ca0a306bc0fd50358172409e2f98f0aa03f2a040058a7492070f9c481800ea0373bdc3ac5013866e00fc39d81e71b723f5c98a8bf704fe) (ReplayFast.packedGroup 6 0x20542aa8545159e1cac02a409d80d20674339910c81170dfc88c8376805f31dc0178815159d00be01785e516f21ea404587ed210a0d12045c8150aaa1514395873300a900be40a8b79005e146c04e816d011638b204ecb79013a36fa0b6cb7903f217943d692ef02da1f8404e82ea82db05b40bd910c8a3700bc8a48b7885b71ea4386402f805e210c5008815105a2b342aa8aa314f215742aa90e5146e181c2a28cdf0142351c4ad88ff0aee1754545402f8bca157c3f5832d0cfe0b6c2e080e3005e05b68868f95034d00be2f287eb05e21f9c38a88150aaa15742af87ad0f5200bc35586af0a6a149c29e915b1dfe069c3a1847310360de4498870919be2a8a017c5e50fd60bc43f388150aaa15742af87ad0f5231140b681a70d66146c3a1802f0cc105b631687150cb605b40b381730d660de429a85270e861c24498ca7113ea29bc2ea85de8e13181c9198adb250e257449987090ea21d6c9c847098c0e48cc56d928712b608149a186ff038628045458af3143919fe24d852900d23a3216dc5c105b61faa2efca7113ea28ac3848a74855300445bc427f8bc2022e24b91c8805f1cac564917f011600bc4218436805f022c15486bf005e00243f087df126233a45bc84af17be16ec2df827f1df9022e154872b0eda177c2aa84af01163e040408e3b0cfd022e39586bf08d2272c0458985037a1d4a154c76d22fe4c6c79885df0aaa1fb425782a91e513cc635f876d0df24c6c98391db005e3cc28dac0951ce5466e98592f314552e160fa8b84a3171254724517f8e723192207c5f1081e1faa8baca190a922852422c5bb0b7e21140c390f10b2d024e049896c86bb29041ae8a5ca1430f7c21140dd94da09a451f403181ba00c280cca670fee2ada699cd331545310e62188169f2b443402d816d2141274e51289d3214628445018e7a93a7274c41a8a1093a728944f681a5105a0bc44178a23077e274c40c842704a62cba786c5231efe3c326aec00b144927b650583111d0e3a1417889ed10822892123c281083a097c123837693db27b40d28d5d084a39767ca84209abb0f745124cd5852e15e2501c82d10bd25460d285fd0d6922a607a83eb0d5a01a42a1481f877e211c40f46079aba1ed430387c31476498c4a88e6f15b1181e3038e5d140622a442188369153181c6ae87bf158120de86d90071efe3352303c8a9241635743e188372032181c21b50199aba1f0c4548a389e8b002c51f48379aba1f0c454883724161ce46278a38906f35743e188a92416181e41b8a3e886f181c21b48a99e8a22a439b85fb028e4a3a454d17523161af445481e717662da46dac4351c91245e669804310924062454cf45115220f494748a99aba1eec7a28a2323162a448bf8aaf22ea1e3c97c87e911524a4460282f1140e11f46da8039122e24328c5cd5d0f763d1456650198d7a0ce40f3897f045a094c80c517fa2ea45fc8c0c5e5028d45fe7a2928ea2eb3d146ae87bb0e562b328b1c3130072245a80cc1e72031447e24a8d968f1b12543c6509f80321b0c98450518df2119c02f4f45908639bc0048ad49e7309f413f896c9e672fb43ee4e6f9cde0f141e38c1717153cbe4758a149cdf20e43bc4b8b965e1a5a004c76d21b62e2c00481730cfd35765ac87cb12a247fc9158e6f078a0f1c5978c171ab939be5ac87cb12a247fc3bc883915451de640c881b0ef22cba6b0c0af12d9357634b8aa297eb12dc6b04b5ba036208a19dc33b0bfe2fe25acca9f16b22a7246dcc3d217e236a5accaa321fe2a6a374c84917e910de35f876d1716205c0b9805f04aa10dc7a2468f8e661ba2303c773102e2d6c28f8f328163181c53682690da21f9c41680b1144a1a3c3ad932f1b421dc456d87bd071e2d644ad88b51aba025405b92ed053d1a3e058868e9b1b212458e8a808d1f0a3479440b18c0e1afc2b4868f0df21bec238846903ca076c02f896d0162447c2ca468f8fce20b453686d10eb64cbc3b88adb16b21a3c4ad477d8bea4ac2347c8c1116a2b6c737868f0be23892347ca6d071e1ef4134828d05e20cb414f8095273643b46c6460794da1afc2ab85550c0e23b4558877d1cde076c504931b0df61bf43ad857f0d1e1fb472b895b067e295c46092f715011df6536855711da09a435f828d144a1df456d87bd071e3ca43ad8f2f0dfa070c347895b116a0a74178830d0fda17e4504468f8d1e2b6a797c75b071e155c476857f0fce1fb441682f11092454c3474f298d7e3cba3bed31b13621df2144c28d158e0a2484f8607195a101c9978ada880f0a3484f85570c0e32b455e82f10d7e1fcc36d8329080e15fc37e90511e7132b611a893e8db72a041cc875b2406454c5824289851a0bc45638e6f065a0cfc5048cad1e5212bc144896d0be21b6a656ca8114ae1afc2ab85550c0e2ac46e181db01964c6c37d8adb21ca1d6c3de8399240649d4656509f8d7e3ca42578ead051211a44b64397a1aa3c9200ec7bf213e0a8400e829b04da0e5c81042d590860b528a8cb791945214603483ec889f2144227886ea26b09ec1be512b92b631ac3ea51278f52157c2ae91258ea61d6428b84f696f315842af896c88230e645bc44078fce1fb4203841116c1448e1928b96a23f195c551473d8e7a210c2fd87e6a22b31c49558152a2231f8c164502d986e406e33a8677001d))) (q (q (ReplayFast.packedGroup 6 0x37549868acf028e3cdc61381bf0bf62c346ca89310a8620cc029ca3d15422abc52a8053140d27a63f287390afe46042f282c9205115fe2bf87e50e7205a43b88da10cae17c445685950c96051c0b78ea70e9915fe3f287390d7e156c2ac896d03b61bf42bf81470fca1ce435f855b0ab225b40ed86fd0afe38940b486d1147e26de144874c8efb1ce4736877c8beb05ac0b08ea6880f02546dd40b183722af43b68adb21ca1d6c39b89e9136e17d420380b093d334045048adb0f7a2a8c31889e924662a0440183990a56256a4f4c7371a021ef419482a51a1e20b49938cf2930302842ea8dba8fcb1f94567468d860e1a32479c95f012a218c82e8cb6916f27a44ad47e582d236843b7883d1e6e309c40a87e519fa195c2f88b89068a068433a481587ce30fa3f2c1bf1e6e20f46d08ffd0fca17fc76f901b1f291f960b481bf1e6e20f40dc876d0eb641ec2f287e482d306e43b88da10eda1d6c56781690f5a09e413d827d1e6e45b440a87e5115b195c7fd47e594f222dc56688330c0e12844564169959e05a40dfc83d184e0f9461f4169959e36843b781bf0e6e1bcc7e087e50fc248bc33a816b02d20b0245bc95b1182215e8528aa885bf07840e041bf916e215c19a81bf0d7e2b3c3d781b90ee21dbc41e81471ffa17c484f8cb105bd22de56785fb028d22b671b880290af2b3c41e87e88d672d2c729896c837f1afc3d7933d0ee21dbc1918fc11f7e3f5c804808d037e25b499f844305bd1a6635687e30d61159613d8235124912de6c68a088943337c54d43cb94da2a8c5048a25147e0c340508c50872f003c157cb51072d06f64c38b95115a43a20dcc00b018a2b3a0cbcfd71ac20af209dce8724ce380a062c13b037a13cc00881bd09e606e409d801900ce1dc45a880c5001636843b7876d0eb61afc0cb866d21aa1eb42ae916703ea06bc0fc82af16d22fdc38584b709721ab2157d1b9236e1c5439685430d621ab442585c50c0616dc56d8ad920f2399c74289431282301c58a82cb10ad06f60dc8607027600543b6800b00ce46dc3b88b51018a36843b786bf1cfe1d644bc8ef7037a0f2c03486690c4e04ac7e7816113021c4c38688ef042211f4294871509422b6455182af0d621ab43e98ab11096180c4a18cfb119a031c08f832720f223ca1e5c01922cd06e609d877116a236842ab92730372440c00841b98ee22d442ab927302764354008413b8ee22d440dc877116a236842b2813b010b189493986b280cf1dc45a880c51b421db435f8067002e159409d862524e6199c991872b19f22e9c3d7800d010a212434c83cb02e9019e3b88b5100ce06e64b68ae906cd019e03380c50d7e4c8c39581b90f5e187c8b4870c80cf1dc45a88da10d7e22dc2ae93230e561bac31384f300ce356460285fb035e00445fb819726c522de3b88b510c5249cc86a800e8e9b02c451f40c58dd60312269c36d0eb113263928a14897f185425740c59b4204f468c89e71d4e05cc31384f31c5a002c3b687711dde03143b79159109605ac1c091b70c0e2f443a6875b0d7e3d2c3578543097e171426484d30bfa2bf438586fd1c862b340e188b715b236cc51f48b79c0628ec53e8a5304ce22da68ccda1027a2f443b88b411c7225b40b885651bb11d366d0813d0ee21dbc7f78d191d4e1d3471d862b17a215944b64e3b9b4204f43b78fef1d4e09ec7008e3b001d346635f8d19247538ee13d91cd095d38e65a091cd09e618ac0b3814500be3e6c4b64d2f8b92151c69788fc9adf06942fe86ac92df178c4b74829a03620a22b5c7a10f3a200c2b586de91f31b144d988f89acb082408841bb8f560bac0dd9008977301344bf46758d5e1ad433a85428eeb2e4c3ba8231127d2e7e05c9226965b3d94596898d0ea12bde1d488af084f1aa421349a192520edc4d08b93102d24a640d865f1ae51c4605b859a8cf32ee476445b987b2108206ac0d52319011e023829c865f359438180d50b7d0a165cf8d4683130cbc06d81890f5a24a45bc4189865e17b475a8af7092e16e40c482850f564d1a2dcce390b710a162f68af7092e3ad40c4934705060a1438845b98cf216e46df4d2583124e32619c83d18652e0656387b915b52db60058ada95ff1b8c3dc8afe96871eac6b78d64961b466c4f88a270612290a4c2c5f9170122de5828399235634923c1c7ab04fa1e0a384c32d16511bae33486b38cda003a347c16f04aa0adc1e4467f827625b2300ce5f15a505b63009374805f00bc5bc87ad065e19fc5af8044812300bc048868f06862db4567409182da1acc375802f008a19fc52b86eb144a1bac540870904ce00bc2f688430fd60bc4632871516f206a42aa855d159e2a8c54989a701221cac59d80bd158e233c0e78c411a1622dc3cd86b916862b5473a86e317c61d8453691f9025a2af2048c3810706206c5368091165d1c263758a3e8d6705b43598815147d1ace359881514491ace01780450cfe15542ae8709148e290c5258a550c620c1c359470985ea1554303855d0abe1ea43848815246643945518abd15022b6c31883990a36351c563895b0e562da445a930e8e1315542ae8ab5153629e45668cdf0d671fcc346467f8bda15542b0832f161914ee42891268a370c1c4c883990a76256a0b6c02f013b21247634055813a003a017c5e5005e21243f5833f1806) (ReplayFast.packedGroup 6 0x150e1789233226e373456d926722a64d7c823410f8122179476f87e71dae1af449d84970a86043c3458b0e821f17943f686bd012224ec24b8dbd0bca16f408786989dbf1cac76bc83d159d3b1e02f90ed0d5614642c84877819a21da750ca4b0c62291a6f1c7b90eba4b7264ecc9d207532063d789c71372021c6408ff49853378c2d145439896150a21bc31307e91096318883318510026004843688433a84386425f833a108421283bb04bd1a1e3188686907b20f45ad48898cde222274bc6731fa13a2e1908ff6923b18dc48e4971809e153c2e689709d0b152422b8e718c6234c2733d1c901c20b94363871281ab2be42df80d50e152be63d48af916f131a61ed800e90d309e48a2417f90d205fc00a4869811205fc00b48678b9231a2284c5db092e16ea25ac19d2141018e436806303a21b8a227c0490a1e141c2278ec910d100ee22b871d0ba61e845aa8c91039e07440e48ebb10ce21b428785090aea12d4050803a9cc31f4c60486d49cbf173452f4e438be6166a71dc399209938e636c902a8a9b33442b9854d204536464208b5a86530ca46c84e2590923b8a69ace6d21b12fee2f88bfa93871bec6e081e903c222b22fcc4270585104e19189c304f226142fc8e97173e3fe402282551a6a348402f8413108646225bbc32304f207e41738b7701cf06140734ded9cb202ca6f3c5f1114a15547c08d2902fa376628c8c0a9b9b299453690ff14cd344e393878683d706bc0f54ccf9e721eba064c5690c0e032404c85791a2603fa60dc5ff10923a2a3edc48f1e011cde39b87da92f73b4c7398fd712531b0405944039252100c86d456d839215b4711440f834a0c9c212416d881e05b441fc07d2031103e53590c1001638da0b6ca6d107200b40b642f390de306a0b6c00b1c6e29ac52c8dcd0eb61db44d4814d104619c452f816d106a29a487f8a6482db002c71b8a6b102a290453190070702437c5148fc3141e0bcc53490ff02da27cc207883f14b90bce179879f0f3625ec38b8af1199e250c4a0894d03a2321458a88632076493c1fb80cd0322113c44d4dcda00e002c5c5824b187240126d6c79d0f361e2c4b084591a6134be2e48a5e9a233ce41604bcf96f2325c6d686928bd317a45e780411dc63444398848f1dae1a548a54d2783ca2cba68cce7103c2052204fc09f19110e563b0839503a2392c5894d0f86161154604899099fb06dc3a94cfb94c2002c5364cf9807e0cac3d2c735234515b63ce87a10f4a15b240ac8390f832054414444f8f823bec37086df0392113a67ac7171499337e36386c9240111063818440996f36846e04cb190822542631c1e908da16da61fcf0b0caa02dc2d98c171ba242340564c338be61654613c5b30159302e2a185290cde33d2382c70503f205243d74bd18f924e223e7d3530f9d011e3de8046974f002c6f64b8f8f76420a38fc28d0e3d2c8e0058b22971305247fd461b8f96186a5afc7b11815041630381049697060c8cb4b258f6240ca145c83105152bce3de939c95c73ce4970435d8ba60d72456c149115927ee3da8d2e88230c2420849e980162b8a4dac8331b9911363dd844c92db157c787496585062d7a16fc27d05bd0dd61438374927f157c4fd49318aae3982468c279210116ce2ac8f028ab716cc03f406b801601aa0a4c559029102ce059896c827304e44b6413f827e25b2070c0e112d902b6056896c828b05144b6408f811e25b2043c08712d905262ad896c8107020c4b6408d811a25b203ac07512d9005e00b8148802b00540a440e7802a039a075c01501d51f3e50e8a0115162bcc53c45ed8bda288a028c8d104f201443e7890ba34a0ba242fca2312c62a423e7c3e71a3d01460458ce904f201a4028848b2396084459281e703f90146017805101c225945ef45ed95e62a422b0ca19015f18c450a4051811601a46748279005e0ba43e78c9f0b8646841f18051201209e40f382bb19d225b473980af1cde0f3c862824b0eaa2b22241cc632099022e13c802f2102036c64b83e70f9e347c46885bd0b5a46842f6808b03fa4dec4b6408ba14e3f5a017c7a90f5a15542b08b790abe022c17582e9243e1784468802f137216b461984828b5b122c2f585c0805f2de43d6808b05d60ba42f0802f0ac2157c90f8b790aaa1ea42d645b59b4224fa2d6c96f0907429c5b4402f9a1e00ba045cb790ac21eb400580e301160f8c65581b72236379a045c08b16f2155406d8ce90b6a151424192b313e628a452e85d7014216b46938c888b5b155452e800b14c2036c2da8631186e29aa241c0e301b616d44158b790aaa0f748d88a0109062a6c51b800b04d20c4461b9133225a177a241c5d71535022e2d68b790aaa036c674885f01c6181c2af85610f5a002c55c8a05153e28ec04580a114d21fdc1348f5714fa0c241c184828117002c16283e3171e022a42fc9b5005d1a0e2eb80a107490aa62e085bf0d061a04154457f831a1ab2038c04f00e10d762a4862f08a634c2142c76d159906fe416885f236d051e05b86571215014e0298ace81a7181c55e8a5715462a04318826705e60a12029c9310eb61db40dc81690fca15fc4f486070e721dbc0a3883d1e6e309c0df85fb0bfe37546ca90790a86014c71b926701a6256c4aa88b517320d5c1ae49318eda06e40b487e50afe27a439c876f105a)) (q (ReplayFast.packedGroup 6 0x11dc9a5875086b71fec3688acf15aa00343628b2c86531fec3688ad51caa439407485570c8249cc9728f652526003a006c00d159d0bd613d86b309a202c4144c181002902c613d86b3046a2c44753400d8bf600340588b8c801b2b5436285fb0e62270456d800d05120ca40408e5521ca0a041ba4289801a17ec39889c115b6295c144871b1b9a2fec97d8e25071e2a8c5048bf11561003656385fb0e62270456d875d15aa1b1451f800d09021ba42f4888b105a282416a8dcd04f634fc1ba82f50d6608d49a2892485eb2af4872854514ae2ac40658dc315b62a8c2e586310e160fbc23e835b12b502c64248a81105a2b5436285fb0e62270456d8bf905e202c451f888b1b02181c17a875b0ede307c6e68fef0aca41ca17acaa30c0e295c9818a09129e111c602847d091e2ac46e18da70196172c2d1890912222ec4463857325ee18c441340b190922a0456a86c50bf61cc44e08adb05ea34040588a09129e1cdc37d84471546070c20888b9177e3cec7b68ab085eb17ec39889c115b6212454083990f7a2fe4178882d15aa1b1452b828904ce373460f8ce30af90a2656a86c50bf61cc44e08adb144a295c17a892d105a212438d86d117f20a2407490e501a6070c36d86fa8e372a0456d87bd144a2b1c04081cf0eba1c6c3cd8c6119cd23b641e88ed21ca05b442189a0925b003476b492986ee0f84007410f92522af45518a3f11fe128c59d810f13022822494caa30bca28fc45a932301d21f6c6e680dd15260e3c59d810f0e56300c99648cf8dda22942fd80bc912b11f4657481b8baa206a441c90302a5217637e81af1d59213e05982bc859f2ac452b8dc3059d206e050884e8f1b1ea45bc88830e151c0e5cb845b0e411bb62f888a48d6b1bb42cb42b9857246da345c84317c51a1e3958e988cd719ac31286290a5e003a335c1431691197e3d685908b433a5c6918eb6881f0f7419381a51cba103a2a8c3bf084e0aea2a1c72906321f6229dc4a30ba6186a28cc3331c69126e2209224890b09440f48c350b2e0af423fc4691e71094615f82510585089e3d887b30f6e29fc53b8227145511063fd883d246503c623f84310aa203c4258437590ba03a21a2c615194509463d58e171e71089e113820197260f1410042279a32089c60b80bb078e166437b84691a21089e128822705521bfc15b881c85531b0c49442519a321664113c4712431080632f8b93182e07a410082c10f563ce4111c4690dfd08065c981e90cbe305c2c786ff1f6a24a20bfc761162501b651b8a3f144e282c515934f13de080451d822300da089c51e9183106205fc1288a311286301c02782a91452499c660904d018e2fa451742a9945627bc1008a3b0446089c51e9183144e282c9a7806d106205fc1288a310ce22534431894317620aa40638344855320c44f78a27269e25cc51c86c5169e003c4d285671c1e125c30a81fb055232cc0d485e3145e1a1c5164345a75228ea128c04f2111089e8168a3e80db080451d8a2b106a289c4f782011476089c51888c7129a28ac9a78a0b00da340c51a8a2f0aaa1c947418d550b8a19aa113c8c7129a28ac50585d10e4a20d474142239e8a28ca100c83d147d05fe4f78a2b1a0628bc0368a35144e3d8c57087290ba228b40f880de813b079411340558aaa02442f2809d00aa05fc34586530cae2dac8a58fa71f1a165a0bfc09d0aaa02447c08f7b02fe10d423a805b191e48044e58d45236505fe2aa817e81032b6c5408ac70a36289202ac55502fe17943f58bfd0aaa020402a832d1d2e46fc3a140818aaa17947c840558bca2ff42aa809100aa3e3c44a805b00ba125c6de8ec680ab17943f58bfd013a02440408733092e01541a2409d8aaa02442f2809d17fa1fac6f38c530672194c3a182010e061e32100c5550bca423c2df867321e2486c23a8596813b155404e817f98ee423a04ec83d159e179404e8555127e3ce40bf8f7b1bd602ca0bfc5e5127e2ebc44588430aaa34a44528091107a1904345865321da2dac23a817f0b2e02cc8798db706ea0b546e6409d8bca155404880430fc202742d085970b2243b41008e9704461d0c284800e844709e492a825103e646a2100d2e50ca6435c2f285551a5243b4421883d0fc220b4452804321e601a422084850e86282424d916b03c600646e68201044614647e58e1f0ea9146652b917315b62a045c082fd183d12162aa878c813b02447c786530a3231dc2f285551a5222945b592f5201d0246048883d013a03e619d8ace813b024404e883d01f23b5c56a8189831220f436284099a7e2de411a853b09a103e641e80f9159d0cbe4b28bce81f337342f2809101f2210c9aa809d107a1ccc0c482d595b62a045638a57144a378c8298c3c81231794048810f0a861c5449d88430fd64dd419786b50bca210c3f582f11f920b54048809d107a2a045638a93147e28940e78aa31676233c2428ee5125a2f2462089bf070229b48038cc908124d2c806881b092a148c2dd84450cde13ea242c83d14ae099c4d38a8110861d6c3b0875f090a37341c188171a1619143cd86bb0d722d3455e46b5908617946bf865502321ad46ec8f80927720f42a1809d1aa224ea4dacd230d2524ee087883d15b62a045638a3f136a28922a1c83d0bca02440878c0318ca1fb42a18acf15aa24fc34cc6c52019) (ReplayFast.packedGroup 6 0x120e178800b09060aec3d5848586b63612241cf7f1b0a120635e83e888ef295c1818a24888336bc15d82c105e2025444687d6885b050c5a244218f5a2cd45bc441388161f5a1b5c36b0ae21b8a1e5c5f70a310dd613c8f1a86d7070c04a82c306620ccc51291bd1411077e0ef8b2286b706e456a434b926a1f4a1a0c6f926d61e0219ad0bb14ad0ca639683e88647025464442758d7609d443d4313989e2b52186cbb1139a1d7c65c42f590b221c444b8855085a41aa171d28505d10b5632081430cda315a15ccd3714d903a687280e921810a963188a9c84c71afc15a8d611b421bea07cc54108da137a064d3831e7103162ac85950b2202dc4d48bca812302e424240819676256a006c75b101500260068a93144a2b540408ac70d7e002456d809110922a0406485c50bca17c42ff87e30d221a6c3ef8da70c0e2a8c5048acf22c6240407c80c519d21be422391db0ae618c455e88e90c4103e65588a3f0e1a3db4223885c81932b540408ac70d7e0034064801901f2098c15287e50ede1cac239885d1ab10a9613180f915aa020456386bf001a2b3c39586870df6476c4d8875484c72b5404080f9159e050651f8ac70e5626dc5fc40f981922b540408ac70d7e03140f08f5c8193024456a8081158e1afc06480c5028203e447484e5199d05060a48359138637443f081e9090a1bfc23480b281f32af456a8081158e00240648adb154634cc3188e9f1546181c062809115aa020456386bf001a2a4c51286f90df6111c0e180f9141212dc2ea82e3114d03160488849150220b456a8081158e002456d800d152628943ad87e51b42031419d835921ca2af45048607154618c48b18f8281932b540408ac70d7e003406487e51b421dc439588ad182a36d475640c9812221245408a25147e0c1c56a8081158e002456d86bf0192050413182b9054a2af407482d513910ae656a8081158e1afc0048091144a21245408a3f060e03240a0826315b60ae416a90e50d190b560748641075e02b215cc68d21ca3e2c074426395b621245408a3f07321ef441690c101ba098c37d8d850fc22af41528d4711e6319a152c62d0c622a8c0a48469053b02b42ca4263838615f20a0c081158e1a1c56740c995aa0204563800915b602444248a81147e0e645128307105a1afc0068a931412032437f81c31b1a30ac46e83f48193282456a8081158e002456d809110922a0451f8399105a003454980c9021e052423484be821f2a8c07480a10baa120c55e40c9888e2b540408ac700122b6c0488849150228fc1cc8a25060e20b40068a931b9a430406e80c91546476c0508f670baa2ed46338ab1157a18b473f40c995aa02045638e9f0e9902460408ac7012217c4754409181022b1c04885e51d5102460068a931546024450485d515aa020456386bf144a2ac46d380c91502043c52b8dc3159e032c3959163121a30a2087cab115262a8c5048ad50d7e2894567872b25f21c348b18a3f10ba24042238f6c8193020456380c91d3e0a92064c00d15aa020456386bf159e1cac210409181022b1c2ff8ea88013210c5f3800881032b540068a93144a1c9c0408adb10861a2c01688371b9a2a0451f81cf060e22cc4df40818da200345498a250e4e1d7404084410122361c0648055144a28fc0e786d115262a8c87b8bad1dc903265128081088202446c38a3f039e17943ae87b9001a2a4c39380451d220d046438aa320b2295c772809506d5024604084410eba1b440068a93144a1c9c02280910bfe3a441a080bd23f6416404a88a5020a19e451f40918102110441686d10122032413d83351c4e0ea41318af713ca44d40ce80bf1d2a0d6c97240c995aa0244558800d152628242e78a2500720204220882d0eba0ca43dc87fb0da228fc6ee81cf061a17c415c835b138a295c13380cb0fd60d2c4ad80c907023c2404a859b0b2e43b432b87ad029208cc5c1828906ed032614e880b117218b463f91010b350246558800d141202042208a250ff61b446e68091147e377406e81cf061a0ae45b98a571b8621944584091959e0204220800d15262824512882d0f721b4456a86c50dda233c551814115621c9c52b8dc304de0c040658c9c810300345498a250e4e1d7419487b90da22b544d3810f1b9a0bd455180bd01222ac46d391fb216218ec3188639157a4c8c362808114120f2c01c814114ae370c137830110f2032435c86bb109a00a4436839115fd0506191827916ee3202040c6d10ff600345498a250e4e1d74194810f05ea1ee40488aa3156242c43188abd26462b5436280bd1b9a306c540808105aa0e2451f8aff038632fc0a0922681230034048800d1b9a2a4c512872714120f2c01c8d8715024b7418988b685eb17c40878dcd001a2a4c51287270eba0ca43dc87fb0da20bd4540808105aa4b7451f888b12b61d0c10284131e26282217ac5f1021e373451288a5190e3a4451f92eb1c5d043e0068a930eba0ca456a8375159e1b140878ab103122b543fd86d125ca11dc13d82f50d66016c02c82351a3911de2f887b90ff61b4456a8a3f010221246438e910fd6295c1a5895b100a200c1c0862d0b3616447918ea70291062655180e921c642c2087c6d1152601542f2875d0f722b5455180e91a662af431888031afa256c2ea810f141222940c4437595aa00343688f6506b6)))) (q (q (q (ReplayFast.packedGroup 6 0x43e0748279063a043c939839704ae0eec15d410f863a09e40048ad903722b1c38b875b01a602043d887fb0f52155c474855d126236945518ab121d2250c603880507020aec12b81af0f0a0b9c56784ed2592450c63440e980122b640dc8ac70e2e1fec0698a6d0f6228fc1c784311176250c51287d5241e0c445049065156243a47908aa31526155c87d92732509034e040800915b2034c0dc8ac701d21eac3d6828104f618548f784f5021e18b41b98628821f00246958ad881d3034c07487a90d961b343a4874b028a4db431440e981a603a4474810f1e1a48245a084ed0c522ba40a2410f81d223a406987fb07ae042c279875906c60dc40f240e996ce13cc42984d081a7034c91b8d8907ae38aa069c14111d203a45a88615028a1ad4918866a81031fec72a8ad521ca05a404080e90c2a034c6c486b502822d42040c7fb1caa2b54872810f01024dc408540818ff6439456a8e55021e439c0c48f7f010106263fd90e721ca2b540dc8e550312490c574936e83cb06e45ae823306f9062630a814506fa09345ae4169a1ca191c09e83ad1d4e439c304414187562c8a087c66d07ae4d92074c6cb09ea0ebc8638b5081a713b48ac805f085a384c5914081a4e6003a033c331115d015602f90ed18dd014e2eb80a11911002602985fb00ce00243f78a810e7a2b6c02a839924662a8c3458abd209a256c29592f11411019e00480530fde2a0439e8adb00aa0a342fd904915aa48cc3be8ac70eba4bc40338b0512b6230456786c51e764e6a033c00900a61cf456d8ad51caa4394320855724e60b5400740558012014c2fd867880a70024040873915aa1afc0298a3f19da05a419d891680a702040338ad50d7e212402a80090e724444416814101d22b6c0878a090bfe0da43458b2901a6014c758410f80ce2124540808102822b6c1cc828d00aa002439c9111205247ec558882d15462a4c0508309021e29b406e89bd18a23d9c55e875b088e1a1c99140678102019c5e08ace80cf02040048dd514ae1ce49868a0900aa019c2f28ab10196370c0a08adb15462a4c1788339067e28fc5408267073212920a0c0090e72210c189408180aa2a8c00480bd159e1ccc04082f106720d0c164833f065a28fc50485e51502295c1338ab117fe3d9a040c009159e1ccc04088430fd1020602a8009159e1ccc0c48081028228fa0c4c0091a66369c2f289e881032b6c02a80e9158e1d740408a0900122b3c56a83cd14ae1ccc3038a931f66334c37485e5105a2a045588dc305fa06247a38a6c828301545518a9315b603a4563875d010228242ea8009159e2b541e68a570e321ccc05e860716760bdc40d80a112b61e542bc899111f62a0458a884900ce17946c18ab081030024567873300aa2a4c2ff930d25f63ecc4168a81147e0204582406789ca002202ac1e510922a044218adb00ce2b5447685f100121a345d787ed147e01544c889b7158d015600485f10d1a1fb41968a57175e28fc0f288491502210c56d8ad50282256c45a8ce703863be400485f10d1a1fb45d78a3f05e20cb452b826712b6230402a8dc3059507962f885030011050656781410da20154558806711da1d6c2f88009130a1ccc3848b291f662fec4ac8a0914ae370c1788a3f150248cc56d80cb128a2c120a0c5f1158e2b546d0805306b20502033c6db158e07940338ad483cb002432081e50afa2b520f2c1db03ca2e2236dd2e50aae1904368807d1eca49cc792800e8d6b36245d3468d9aa20022345d3230e6627a233cca3f1f662b3a30bc55706ce188479c84ed05a51826314866b09ea18522f4c5e30fb5150e2ec8ba50a85022604485c28b97047c09185fd008915f635f8d848aeb18f400745658eba2a622a5cab9106229d228cd333156910be1218e4f085d140e6a887e689cb0b243f8448399fe3492240c7a90d6910c61c7826922a910be36b8f96801b11bc2f785970b361ea4316800d0dfd0dfe217854a86b7017402c8660800f10c43048f3d0a06001c471432996f23bc215cc1fd192d077e8958802838b394c059406b801601ac0e280091baa1a6c72b41c5801601ac0e2800b0c822a8c0ef8b5103ca191456c832915b601ac240862d236e0ae4223835b0e010ae600589fb1562419450485d718ba250c5d88c070aea46d415c41df8016289456c864515b60dfc53690c103be28fc1c791b70016191456d84810c5a1c945af41df8016077c567437f801601ac0e2cad50502191c5a893770466185c27981c48653002c3228adb00d6120431683e90e561cbc56c914f236e28947618b510c8e077c4a18c0706b60ae456a828126ee08cc7058617038b003c1f0837e80d7002c567800b14ae01ac24189a70c5a1b442408a8115b22d4411f864515b61e243208aa303be28fc2728a25038a2a4c194839906b63dd455885c913f62c942238eaf1b6507161cc82670ba62ccc3948b2512860a2c48a879d1762204c05181c50d0a34ec224931c890b174c54944838d7a002c241800880d701ac0efc6bd00162d440f4848480d7002c51f84e500122b643db8a250d7a1c94035920f1286301c005862d16a2191456d82b907562b540dc81df1b09139600586bd09072d4456a81e503723612240c48106b7002c1ad44818016120c51f84b7090236140f28b50896f0024512830f15b1120e24181e916a1) (ReplayFast.packedGroup 6 0x46dc26c845f267615468728abd15b62a8c56386311a55117e4a18ab1180e1f2c8db90e50c0e013c4d38abd15b62a8c5368631209a11344fd8e331a5609bc1c9837f26ad02062fe81a50f961bac22f9171254e46dc0d286eb0bfa117c8b892a715b6020456a44d98c0e13647618a1689b3181c47e84c90fa90ab62d882ac899b40bc89842ad855a406c52b42ad8bfa136452a8bbd066615442fd811b099a2d7c1c08609034a0194156835b0c2e42e452b46178d3a033a156c5fd034a0ab435746098be23a4a266c5fd034a136452a83330c5a16c45258631148e02e42f880eb1a42166c2668d6e8bf701943928a0c8aa320bc52a43bf877e019419981a50bf5136626c802d0aa22b2222fc5410c861ab21e5c5fd034a0ccc15d82bd03d2078406885b716f21b0422f84870a82111428a86ac81d706942d580b91d260f2c1dd81871926463c075808c8b63002c52b411b82360c0c6c88a568aa33ce4244806504fa1eac83842ad9082295a066cf390f5a17dc066411b82363ce40328333034a17f42a882ad0246289463c863d192515462fe85f100ca15440d283330c2e16c442385fb9fbe20622f8cf390f5a033605c80cc8b6301940d28333144a32c4420857586b6033a2a8c0650a7e15d4512411b80ca17c450a811b0b8a172450b81a50aa2158451244e5834a1abc2728d228ac3210433886ae8aa3046c03285f1142a13640d285c9142e0ccc512800b16f621041ad854122e2033a26cc1a500ca0ccc4238550823701944e985f1142a0ccc2fd811b0b6215845118be10576391404a81dd00be18245b28943176213643288f69143d136603284d90a3a148c42389508c1301947cc4561823617c40328a1b1aba15822d8c065023617c4199860917c2288c6ae80651436158650c85610b61185e0328d5c8c130254032811b13a617ec2f883330576311c6ae8a1b09b22ec44a1871715b913668ba8a19142a181c6dd8577144618b440f411b80ca274c2fd833305760af40f081e901a216dc50e84630d821cb42448c4b09aa046c26c45ff8d821dbc27593048bf717c42fd917100ca0ef42ff8da1143d17fe236894f143917ee03283bf14460ea450787f5070228543038a1b1f322d944a18c07222620122f8c065066617dc05c8c9b1d260afc8b8846b0b2e166c3d485230a2a4c1450f41979e72065a2f4c3b52151156e481855b05cd17963388b0318e62de407191b08bab123c39a8af91605162e3388b028afb1cd424785eb01a9103e420840e8a5719bc349450386562592272c67326411296588823525a5120605c89d5033a00fc19b819b1e7209e46498124885b02e42cb84810b361eb437f8f6b21d909ce1388272881b291c2e48a4887af09e40fb831f18e21c3466f82bc879b2974535904d14c105b60b68e370fee2aea1cbd1fd150a174c54a43738e2a1be456f436b80d224a449243698eb210343a943678dfa10d45b44359a12e2df201ec7b90c723a2200fc01f10d600f21a1c75b06950cfe2f98c3e867708042cc847108d236bc68843399072310c4a7432d85521662192c73b03ce0aec3d58bb71e710c4e8ae90a885fb18c466c42c9867a3e92126c24d0c9503e60d283250bfa1cec87d803f1c0e3f5406b80f900be05c4007853f1d0235ba157d0af0b7607645bc42ab863e1cec4bd419d836e06720f2c73b1da506de61781d90291067605c8c2f03c6463a0cac07f08c2197a0c4c281228105a613c8cee821702842ea8b3081a711842c840cd88c2165a042c7af16f210fc24c852d1366162a040cfe5019a021404083af01a629b40048ad90f6205a451f84311286042c0c48ac70e2e483c03f8e0d18d22d1c567418983b63612085c081010a042a0b4c081010a05a4085c8e91c1a0ebc0854169819a021404080d3031205a4008418983b20ebc79c833100122b6433681890c2e0eec55182af0a8a15744dc8d851fc62ac403280950b9202f44a383a4831307645ab40cd819a0fa20c1c1c318bd05a61d78f3909e649cc33486270f5242dc11d930523bd0336042800915b2034c5368a250e4a050451f808102d20332085c10b24ae19b431241698d8a1d4427687531c160ebc79c87af11d2186476d8011036206dc02f81691b0a38c43898f49098249c2066c00915b2034c5368a250e4a050451f86c5010a1d44276875301020ebc79c8183158e279478f8a57019a1eba0c1c75109da45c43a983af0df603bc0d8805f1ac219fc9bc416980be45c409b819502e903be35f80ee82831ec4218830f01d3250c3ea4081810203a2095c2792049043e79c82d281d301ac563862d00122b6446186411546172407440858102002456c87b10eb606e456380850c5a200c4ad8c6b0e2e230c3208aa321d203a62e98ab1152617a41f4408583722b1c0698a6d021e295c0748085019b09bc0048ad90e2e181404087b1134e15142ab88e90aba2a8c0d48ab121d217244a189411d1e301c1a986b9171e246c42680cd0cca366a074c0d314da043c52b826f01d2002456c81b9158e1c5c3ad80810f62269c09581410a8a155c474855d154606a455890e90b92250c4a588c31d1e3214603863b0c721ae44028b8f070221341b58876828349cc1cb80d301d2016412b83bb028205a40c18c8b0f8d060e0c183670f8d05a692382ab0e921eba0a0c2530776441411d819d1775)) (q (ReplayFast.packedGroup 6 0x15dc3ff863b0c7210c45308c07051a263c4178ebf15f621bc4a5889b18fe07547a68411053609ac7508a75070211242288a8715660a3c00f904e851f0f543fd80ed0406128439686bd1d5a1bf46658dbf1362123c22d837a83ab1b6c55c8a970bae20bc0508607176215dc31d898f0c72301c18888130ffe3afc43888a10af2013c147800508a20dfc0ea826710f23a8453a87d115790a3e05085d7176215dc31d8639180e0c4440987ff105e3afc43888e5114221bc44d886d051e0a7c7de81ab10990a3e2eb8afb129631fc050831110262ec42bb87ff0c7618e42bc804f07320a3c4898e39035a117428281d484d70c440508d0d17ae0a6c135884d073e21b23ffc79f0ffe0a7a456c43105f20d7a453c39d135922963b190c290f320c430383151d86253443189491266250c603872507ea4a8c0ab83fb10021ffc3c385071116261c43c488b90620c54761894912661c944a6886307ea20043c385070ffe0fec0ab92a31286301c318898f10f3304c437889b10620c547618949185621de3928be5032115862f381a50ac121ae0d2832107520f5412342f794a628145348a9f157228ec17b89bc90cb079c769910f0dfa3ce423184350086392498a485d8c1624aa424cc17016e1c6a423d15d1e3a349c98d48438a062de241bc5dd1a91209e9be8de0904b1b2436380d126c120867e5822c903f0094010857a8b5302fc753414f967220ac13f8b78826316a42b9407980f2053c0984325864a2ecc2369170903715243dd8bb1180e243c3428573100e11240ad887110da215447a8002903310c46a1481791f622c47514379827e0de2317c4590c5e33622d8c1f30b61203e73990089017002c362870d0e16123424493a1224907f60d781fc8fe30f8c26847ef8032124c08847c9927a13622afc6c10abe34fa13ec27d16690b463e482d08fdb0ccc83644918922373a3f5d0dd249112ee05b84ba8fd320445ad4585807e4182153c71b012a1edc3d485850dfe205c40e81c3105a0e0415387d48fcf02548a647e5861e073c5e180608fc71ea42ca44bb867a12ea3f0c1490b291f7e195824fa03a0baa114c229049e08aa3edc62d13f51f2e8038ab6894b1b3425247b98f721d74831449ba1ca05b41ec83e507c6126c41e8ab889372aec53a849b14961e2c17f87cb0faa1c8c55a8211150d1f2e52582ff0f3e1e4c58c42e184f60b82298c823104a0f6483f852f0a6223e23e3d0db181a35ca090c19b215a0482352c6a30d4a109a215cc1d08e20b4a141c17d034e10ac42541c59cb20712073c28301cd137e23784db09be14a48558e5b21b11ef680888210a651dae43a892f0ed51e760a485988f03406c415477d8aaa3d3a3a6c6bf196d1d2e0ec84008e9309e47454743866e2e6a39ec3e3273e325239cc14901661652399c6c50eb1024605c873301211cde05c8ce506421cce62681488e63203c93b89a88e571c64779471b8b36165c5c98fb50291130e36384c2836f1eb40db4719a2920522384c4951a991bb605c833703ce0942375cd5f02911ba62de8f491f4d1b6e41e8008813b094c04e42dd80fe0b7404946b5863e25ea33ec67d1e3d1a5637f8f510e011a3605d82a91e2a017a2c1c7a90b060522345c5c50c0e080468c85910b2a11c405d8daf1ebd1a2634786fe8d0f1c8c5164679830e3152328c5f70b35192e3e58a1b139e3cca31ec6cd0ead186629086f71e3d182e36086c301a1019e0ec80668c1328042e88aa88bf727fc2e88aa68be3399400745e182be3c421e1c3c303bd16e67208802842f048c0908217068d16c611a929e8b57497c5a9457591d205143144551a56e16f227cc1e11f990c06118805e8487115c5b786df04864982168c0cb06020b42272c4f91d72286a266ca990ba62a2210cc5fd0431117e41a8a7a81cf0bac07382e687df43b483390ee87d343b47bd43cda4b629a21e5c5e105cd0efe3ac852f22490d6e39a9076855b3fd49004007800e31e408dc0070bd60ab43ed83bf0b56046c7ba8550855b0fa400383bf0b56046c1ad9171055a0f341e583ef108215421f7c3bf034a17ac2d58065066615d427243cd8bd61a2434a84e4879717ac6eb83ca855b001c0d282ac86b7001c0d28541055b2dec56740cf9e72033a097d17b00bd020606892b70245001e1df811b055a02041ad8006819f034415e400780160fbc6b3860700ca0ccc251804f034a17f4420845f09b2033c0b6894312820e048b88c07121e0d4c2a083cd217232c413786630c5a244c4038abb155e268c95d8aa10c1627ec097800686b702041f78065066620b40d285fd019e45c42a0901b2171033e00580cf06b6406c357445f875216e21f7c5f7017218248b8846b0ca6166a075c5f70c110206156811b00ca128c2fe8081077e16c428085410bf620b42668d6f07de17c407543ef851a0fc426c845f06a22b6c87584d91286301c5d8860721ca0fba266c5fb105a0efc2d8850101024394156811b00ca0a341f884a30c5a194c30384d91286117c5d88c0706a22b6c1f7c80710060fbc30b84cd0991185e3928a16899b17245ca84cc87df439430389a715b62a8c55883ef16be172426645fb877e16c42a0805d01020694156811b00ca0ccc25187cb12a2194c8db80cf09b20ea422f43bf908e0efa2d8c5fd22e2182404082ad0236019425183330f96) (ReplayFast.packedGroup 6 0x19418d8aa51ace2a1c46484570e3a3c648f487d304d6250c3b4839112ad0f7e3fd82f90ad208a417886db157229d418a8317143227f42ef8aa51ace17241ef81d515650f7e0f38e73218a217404a86ff1da6111c38a83a485f308a417886db15721e6c1ef8ab303ce372c53a82ff062e292c4fe885d05f23b4a1efc2290f361b6c55c83df13fa0c5c1828a750fea292a1efc2290f361b6c55c87b1115e292c17f84bb14ea2a1c1ef871d0fa6250c3ae81e5190a3b92457c2290f360bc419788af03aa29d2457c2290f361fd60138ab48f371b6c55c8a1906320c5418189fd14ea21ac52545a182d22af225dc6db15720bfc1828a7500ca27f217cc72f1569060e71b879b04520bc436d8ab91b9622bc0c18ab2845328cc3fa86db15720c444fe82f914960c3c50c830b14ea0bc44588228852b0a544024229928622dc45386db15721ec455a85a1154a1b6c55c81f7045222e454342298be6069401f87350976376c114805e91731c8c4ef48b7a0362af22d0c5f30aaa16823fac6db15720c444fe82f914960c3c50c87f51167140c5bc8c770d251fd654b86db15722a942e482f914960c3c50c87b1114e22cc4a187f50fa522ce17886db15720c2c53a830f14320be452588b1886229841ea8e1d1569229e36d882f157121f639d81e710ba3b4c809484da4fa27f241ec6db15721ecc38b882f1ec6263c8858a6105fe013c41e8399146609ec3d98717105e3d8c4a08b1505fe013c4268c011a55213602787b30e2e20bc17f8f63107a0e6c1ce83990702250458a8943190a0b141f8875d05961e8c13886e112c249840e182031a3621e241ec941162a250c603875d1802201240bd177000d203639d86bf1a69202636d8ab912420e0c13486db15720c2c3db8af10fae1f547618ab3156a1c8c50c8a8701be2a5c2e48f9f154a15f44fe47f58a32171a2efc6db15720bc418a82ff14320cbc52545538b9220c431c830b13f631742868cdb128512e62ea8a8687bf1b6c55c85d30bae2a1c00389fc83cb1d7436d8ab90e2e1ed4642882f180e15ac5d881c30ad2263c2e986851dd6115c1ff8c91070209042b991e9012a0a6435d86b91466498401482c310f2026453a833313f9075636d8ab9106a1d743da8717154a43a44a18c07132a29845d885c907be106c01e894106a61fec2b4804f03aa0c5443c8d2b1912336440490e508a200a46cc86630aa5075636d8ab9106a1d743da8717154a43a44a18c07132a298450c81d5073228cc0f28abc83ab286436d8ab90f6a43a44a18c07132a29842b4880d100a43ac0f28a33061607521efc63b205e3a6a15fc6db15721ec40f382bf012a15e42238bb31569079613d83e3063e3714107402f80161b6c55c87b1106a442c525802f12861f4c3ea82f106160c5c51989fd04f206741978a970b922a92017c00b0db62ae43d888351762301c21889951bc628cc55b875b03d6079c18f86bf0dfe39cc5ef81e5088e02542c38545005e0e5c2bc8a9685ef0e243fa86db157220bc3d8898f0e4a0c545af87d510f2250c4a4894d0ad2301c49988631c66229410bc8a71e21083e567800b156907ae559800b158d054606f86070e5a2a8c7ba8da714ae282451f80a100122b642eb826702a2205c0c2cb152735047e14392a0806b1af4396848301be2bd4477870b042207d4244818502f60f7c01a87ad010e083c0f592fd007e047a107c48901be1cb435e8aed03ce3f845fa84b905823dfc35640358e5a1af438584891b2e23bc39686bd0e1608440c2817b07be037c57a81eb007e4bf424481f50e5a1af43d78035023f047c10b820f09722fda0f5c70b08fa120c61b83df161a0f946d3800b107a39349148c230bbe07ac51e8aaf140e295443e8bf083d72c3483c860724ce0bdc41890d10fae250c6038431209a28ca06fc0df08de47743968bf71cda21340f590c890cb0b94386484d88de05240f08bf68fff0cc443247fd83b61cbc84c4179830e05e2282c1490b2216542358fad00bd0486056812089a7346419d858d05521bfa0daca510be606d21b4cf390d6506d636d8a530bde291439189f10db6294c1b485ef0bb636446bb8a43148a283452786c5106a35544a18b5b0d2220ac0da872f0e161bac6af88270f5e134c7d541b596b620e452a8c070d8a290c52681b51bc61d4c5208bbd046a05244c88449144d06d66038a4d0d8a290c00585c50db6294c3ad81b516b620b441c869114aa4d744158bbd1322380c1f28a27202e02c400a86b2836b1d6c60386db14a62904282857714aa20c40da45779072195479f45059482289c218902d14a90da61b48a4d0406171436d8a530e4a17bc52285050eda29543d8882f0fa6252461585f313e239ec768450586d229342f786db14a6080c2e285f311ae27c473d8a55105e31744a48c2b149e291435f820300161b6c6c88d0514861d4c58e93a10386241434a847121ad0da62f786db04061b443a38a4f00161b1471893a106d112862d985950b2202b405b84710d8641f224dc279167111263628d3e873f0bc471f8ed3053f428c796428f9aba2862135c26b0c6a18c44c3886e84d7263c54b863910dd07563fd86db1572439413581d50b8d09ae3fd8a970f361ff4872860710261ffc2b88c850dbe2acc0eac49b0f01007e30386db15722a5c2eb80a1176215e422383111026))) (q (q (ReplayFast.packedGroup 6 0x7563da86e1192244ec29c40fb861a1b6c55c802f154a17243da832514ea20d408a85c70fa6253443189491856250c5d88ab3003e2aec4c7903703aa18b459789fb19a208fc228886f11360c4c50c83fb0322026407d802904190c4e4a18bb1005e1b6c55c8aa50c5a334404a801f157601245198b2f078a19644a08b15009e0afc0f192811636292c71e8cc114c10c3636d8ab9005e2a942e487b5064a29d441a81150b8e1f4c4a18bb1003e2aec0248a33062a0c5c50c89fd0fd20afe3168b2f19a20f1404a874283ab007c3f48aba83071bfc22383a4822b0124519801f157601c67378abc8093007c55d86db15720c9453a8835101229840248ab30e723b82024c049064a29d436d8ab9061600bc3da8835154a172447e894317622534431903710263214404801f0836013c4c7839510da18fc2a687f91c4501260388a4b064a29d436d8ab9061600bc3da8835154a172447e8943176225344319037129223c4642841b009e263c0248501022a2acc2e38dad1cea1d7c22c8e2314320c3434183a50dbe2ad404d86b71932113c39a8a86822b1b6c55c832514ea20d44048a61003e2aec8ae87390ef101c61928a750db62ae4185802f106a2a942bb88fc803f1b6c55c802f154a172420d832514ea20d43da8569131e060c62e8943129a2ec44319037254601c45198553003e266408a407189761b6c55c802f0f6a013c0c1832514ea2a942e4883518ba0c4c5258bf314c2253443189491856250c5d8827b00e2286444588eb19a20e0404a8c0f058101c636d8ab9005e013c0c1832514ea2a942e4883518ba0c4c5258bf314c209ec4a08b1512862ec40ea8ab308360afc19b8e3d00e112ee55e86db157200bc1928a750626075455988b70e4a1c8c50c8ab5150e00d44154313957a00bc1928a7503aa2acc36d8ab906261c9425d4313916e1fd20eac1d5107a292a17cc8430d25085e1d282930dc900be10b8abb064a29d40178a33152e0be436d854b15721edc2828a870e461f541898a4b0aef250458a8fae8627085c55d832514ea00bc51986db0a9620245308abd116e366210bc02f14662a5c55e88b7064a29d436d8ab90caa235c8548839106a202453083130772147435586b10be63ffa017c32514ea1b6c55c8835152e2af42828a870db62ae4391821714c200bc55d88d70aee2ada10bc21715662a5c55e88b7064a29d42f4884d1575085e55a8a9705f22af47378abb0db62ae432b832514ea22bc5ce8505150e1c8c0178a6104f61a2c4a68863131e1af46518cb30292078438c872f042e0b0468d80b903f21cf210bc3811fde2d7c28082168e3305240f086bd04f61bac38c86fd1a3611c47f748af952e2af42828a870db62ae43918e6f157600bc530827b0b9a07c46518ab48d172a1c36d8ab90e462bc43ee87d515661ec43458aba8caf2a5c55e8657156622bc41fc8d7215215dc1da883e915f2af445b832514ea2aec0b6884d907a366452546578f162a5c17c8abd0a0a2a1c36d8ab91cde05b4300827b0e461f544a48c2b115e368432b83b30176213416048af8d7e2a5c45786530cae37ca457c6bf04f62a5c3ce884d0dfe0b0423880bb1be521362828a87152e0c9453a81c303ce078450c8149163a21323cecfef08e21bfc0f082b70f390be61928a750db62ae418582f8914f17cc1908090902f016c2f980b70b36031423a47e185820af413e81e7029249e2282c7e11569034e0a480d30a091f863f08a9701be1b6c55c85c7116e2af461b8abb0feb00bc6cc8a608fc32a5c3f0832514ea037c5598a4b107a2aec7d187e98d2e2af23f0ca4b01be2acc1928a75107a2aec55e879b8fd242a239cc839157919ce0a480d30e7100be1928a75005e0bdc50c42f985f228ca2efc1cf20291686193828105c5144628e851081d310c407443259b222af2181c095174509ae19883248453237c5c88f7b0ce643c20c1c6db15720bc411488a704d62a5c17c8a750306286418c830313fa292c0d280b90be602445cf82791a4204ac12a806f008a45c48768dab0a8225420c1c229114e09ac54b82f914ea1b6c55c818314960c144fe842b817206743d6918f07761d0a0c1c22904f2229c1358a9705f229d416981830ca614640f985a0830708a4453826b152e0be453a86db15721ec44c785c50bb617cc2f78183154a27f454388b9060a250c5258c0704f20b4c280842b100620142f083910fea2982215c229114e09ac54b82f914ea1d74559842b156d14660a48c190e710f7e0ec82b70fc10be636d8ab9062a0bfc18b8a19149627f413c819c84d71b6c55c826b14960c144fe822905fe29d40038a870e46260c4a18c8505f22acc0f2c4570eba079437142f98db62ae41358a4b05fe29d418289fd0452001c1818a190ad20bc40f3885d156a09d639783670e1509ae11486db15720f7c13a826b15660be418c84bb8a322862197c0451a110be64fe822907be09d41358ab30a320cbc1ef42758db62ae42e485d30bae2a94543881713f909ae1ef87fb05f205b453082290db62ae4135831914320a3436d8ab90f62013c4c787170eba230c3e986390c76250c4a08c85180e38cc2b58ab504ea054c93083db156e3b941ad8a8684d70f7c4fe826b065f103c55e426b93fa0f7c1f882c50ff60be40b68a610ad208a414682f10db62ae43d88203065e) (ReplayFast.packedGroup 6 0x1ae035807d0c0105b622385a682cf18541bc406b80d6439480d806b02ce20ac87241678db601ac0b690e5003e1fcc6cc8a5515ae0f6453f82ff02ce2b143cf879310462c6436d882d003e1fcc5788ad682cf01ac0b986bf0ea205b4872828507ca003c296801f0fe606e46cc816702222b32142c06b0f0243920dcc06b203643920b9c06b21ca364403590e5003e1fcc0dc828502da0b540b943af969e46cc08842d58db60a2456b87230e4a2a4451180350f0105ce03590e502da0a2436d801f0fe62b5c9128a5502e629fa0dcc06b02da43940dc828987c61e0212ccb4f001d06e6035801f0fe6295412c90e520b61b6c035801f0fe6295456b88610371096636d806b003e1fcc56b886102da43941ec81b994fe48940b9c79f0f261e2c17f8b191ec5059e035801902da08d436683bf224a2d9c29390e509a20f640b38ea70a0a2c440b58173003e1fcc08e85171fde28f41c08a7f0fe229543c989ae82cf1b6c035801f0fe605b487287f114aa2b5c26883d914fe0bfc5b38019046a1b34892852d0a4e0efc08e879f0f261e2c14481670bea05cc0dc82851aca22f451141b980d64d741444173905a1ac2035c00b218201ac0a181730c2a051411a86cd0eb22cac27988531c5a0fb20b9d2430ac613d4365800b218201ac09e805f167e002c860806b027a017c2b186cb0286184c1d785210be101ae035856309ea18a49218b5080d7002c860861500d60df41198ea711d22d44335406b801643042ba85af0db6002c8608b6d0aea1e240048381147e01ac5b384a5023a1014279817303722ef416a8ac703861c5c48a406b801643042ba8e1900d64cd45a088e90c2a096402f816f2692024a12cc00b046609647f2875280d71b6c474800b218215d43c485ad070218543cf83d31efe01ac11980950eaa024c2798f168aeb45642768b670c8615d22d6c00b001243042df91ef250610141d58b510b5916fe00590c1075216be1d88fef076613b42528b510ae910165b389e709e638b216ac00b2182279c08f8d1f18b60b54202862480d7002c004806b147e2b1c38b8f9c880b1b6c63e800b0f121e7c3c9855d0b5e2b5c5508405155d16be36d8c7d0f3e1e4c5de800915462ac45408b1910cd16b647493350c52214c27684f50c2a48222bbc6db15a1089e36d8a7d044e181a26fc5f709bd156e38a933303ee29dc38e855b14dd15362a68b37145515361858afb13e9152e005801e890f3ce46eb84870cf22dfa291c5bb0cf216fa213c7ab104909263658750836306c4124421d843a109a219c27310e106b63d3860d035a10cc42a45078a463fb2282c2351efe2c9a1e9c17307a5047e366811e89770a0459c433b8f6e1f5a177cdcd14d100260048ad881a72e4c06942dd86162c2a0e5c27905d62744804413f8b320cec23886f72431047636689e080f7036c1408eb50b8612540e58eab05de36fc08e82dd027e335a03bc07b00ed12e62ee8f40865b1ea410084710659113e36186bd0c164074190880e88932fb43ea444191a2404406d86810b59106e3d086d90749102e0638cc0871702e48f04343887a0442111c6c104450c9636281f71c1e31a41c58b46862725b495b430d84f612ba17bc3a904f60b0415e833103d9022636686cb0e9e14bc296808922690afe18e827905cd09d66568b78849f425c6cc404993522044714402f849e1b1c5c385ae803f1b6c55c832514ea22dc41a801f146620245308abd1b321b6c55c832514ea20d400f8a331496099c024802f0f6a0c2c0a7c40b0fa900ee41a87b506161f544a488f11286204c5d88c85072a00ea07dc1f922a100ee2e9845700761a0c1d28d3b0136113c31f401f81f6007c55a40fb829e292c36d8ab9005e1ed41928a7501f6286418a88351d8625344318a61157a0bdc4dd8abb070209d200fc01f156d09d641c87ca803f22dc00f8abb186e2af200fc27b003e053c52580fb143200bc2b4832514ea1b6c55c8879107a2acc25791510a8a08d47ba832514ea012436d8ab901f6286418a802f0f6a20d476189491856082c3628a870ba634ec25383430ea5053e36d8ab9005e1ed41928a7501f6286418a88351d86250c603801f0ad222dc13a8abb05ee21e45308ab7156a09e40a781e521ca34f213ac8151579079613c86c508922de40fc82351c1e24a208ac233165d03ee55a801f005e15a445b85d5150e03ec55d811515661af45d9872f12fe14848c58472822b1b6c55c832514ea20d401789831286321402481e481f71b6c55c832514ea20d4017801f116e175454385d30f6a03ec5598457156e0454316865b165e196469d87c703c6151434d8441041b2f6c2dd4115956e1ce486d40fb805e007c45b85d50ad201c60f386bd04e9012600f88b70db62ae43928723143212e455a401f809228cc00f8abb01f601c455940fb81f61b6c55c802f154a17241928a75106a1ed438b875f08b21f4c78c89490a0e235207dc0491466007c55d86db157200bc55285c9064a29d441a87b5022a171c3e98943176203ec10682ff062a0c5c5258a1913fa09e415f8ab70ee636bc952420d8db62ae40178aa50b921ed41928a75106a04542e387d3041a286418980fb009228cc00f8abb156e1ce479f420d8db62ae40178aa50b921ed41928a75106a04542e387d3129a218c00f8abb11d60e0455b8739200d)) (q (ReplayFast.packedGroup 6 0x12ac10541d38aea364451588350052222c5788941162a250c603813b0f6628dc027820305ce289c0e98671233e175451685d3145e2fa428480c72002330451441d382763644515857512e6152c518854f0b9a172451781d30f3628f20e9c83515e2250c6038c850e2e1ecc02787f311e6201431a86370736012c43a88e71146371c0e989ab0d76244a173ca370aea01fc0fb87f105ce0cac4f785d90ba228b42f28a308fe3364451583e30fe1222e51b8d91145615d417887b51d0e0c5c03f8dc513de222c25990bc805304ec2ba87170f6636445158835146e1f4c4a18c0700520bc43da8e8700fe07dc6e28cab0fe340445148c39132a28f2014c02900e90966284825882771d748168a3c80eb152c2ba8d91145620d438b87b30fa6250c603902d00d628f44798b9d1bc61d7431a86371452250458a8943190a15d438b804f203642ec6cc8a268053152c2ba8d91145620d438b87b30fa6250458a8949185624cc0278203202a082c4888a39205a01ac51e890d11e61d74452813b0f4618dc01482cb00ea1fc451349119b2228ac35c902d121b15d441a87170f661f4c4a489331286301c642897300d628f43ae87870dbe129c3e14329891e332c19445b38c0e037c3cf44bf8bb616ec25f85b3087a198487647018e761c02484c5c916ca18c458049058c0e235c32c42fb95ce171c17d85f4884f1af421349038d92451a422c71d1c8d0abe2f18c77001e122c1574227844e29e22e7c555108903c62e780f0910f1afc443479b8f36235a216c5f30859091e1ea82468d07152434144878bba121a448c05d112104fe68c813e889f1b0422745098cde1422330c05926ed18163028660802b181400a40178c0a005a314c60519c113f630284fc89f7181427d44f78c0a13da27fc60509fd007e314801e8c43188400f46258c4a007a480d257003d05160a2801e8cff19fc00f44ef89de007a324c649003d1936326801e826f04dc00f413d827a007a0a1c143003d187e30f801e8cdb19b400f46698cd2007a333c667003d191e323801e8c8b191400f46438c86007a320c641003d13ce279801e89cf139c00f44f589ea007a276c4ed003d23a6474801e8abb157400f45578aae007a47dc6070fa520ce41987fb00d62c1a403c7fb00d6201a479c7fb00d634aa1aac7a306a91f0e4198c1285eb008417a43c38f620f0a078c79501e1006e2f5801a8f7320cc3dc47bb8f7646523c7c7c31cc115ae3c7856a848f0c9c123401d804a0072341c6831b1d23b632d8d8a890f0334243473d85021cf20efc7b103bd217e42f85be872b0c2c1ca48e38d7e3eaa46ec6c5197523566d884a48f7f4b441f64379a12a171a11ec65b047908062e9837880ab17bc02a413f840204fa394c72917c918be3df862e8fbf008458f454380fe1f7a240c5fd09011356394854286d72dd41b5421984321352212c7bb084914ee2b4853a91a3008c78248cf804a4082465c02324c1231e4188b2485170c2c14548bda33a16fa45bd08b001120de63b91a8889f3ce422745b18b3a20da01ac88b00690a1e14385b08b4331a42d044918d961242458c6bd1771220e39a8882885f008c21748af850224a225ac841096914262aa850890d30c7443442d78d7a0b5a281c503179d051e2fb814691171cd4481487d863e3b4a21dc513087521e62f78dda90cf0cc46ab40138be6004a2acc5591db91b0e3618afc89670cac25944b98aaa12e2430c33710f917ee2fd83ec90b719747a946098c12129230bc6170b59103620685c681df1dc407748558e2e00223bac77502910b7e36182de909b1b245c2484b99ea171a0dec1bd0be106fe0df87409087421c5ac483d8d7a25fa083c1070bd120ee43085be904f4aec2df482591961292411ce150aed205686782ee901f47bc0044809a32215da3fcd1d109491fd694180088fd7356c2bb47e995ca171a3f0c9ed0be91f2e5ca85f08ab7118c7dd4227844e20b45ad913e844f0bc43da8e8714560c444fa9283096629cc0fb82270ab632ac52c87c714de277c4a18431102a29fa259c0db09651f1e01f87a48c4f189c00f44b383ee12cc8bc462b8c56007a36dc6db0fc11ed636d8c7c8f3f1b6c3f546958db61a52298c6db0a610a0e36d8282879b1b6c1e647938db6345a1b9c6db06e506fe36d81be8f171b6c42d40e58db603920c7c6db031d1e2636d883a81531b6c054474f8db6251a3a3c6db139d1d1636d8bc68e831b6c912473f8db62baa39cc6db1d651c6636d91b68dcb1b6c8dc469b8db64812345c6db24951a0e36d91ba8d031b6c91446798db64342335c6db1a35196e36d92228cb31b6c8c146578db63932309c6db214d183636d8d2c8c071b6c7b8434d8db60d321a7c6db069d180636d884a8beb1b6c51045f18db6267a2f4c6db14f90d2636d8348868f1b6c1a345c78db6294a2dfc6db15ad16be36d8a8e8b5b1b6c55645a78db6180a2bac6db1475158e36d8a048a0b1b6c3a244a58db62b2a202c6db0e7d0fb636d8ac285d31b6c3a3414b8db61d02070c6db15bd002e2aa8e5900160c7c13c8e5301c237b404982e9057a06040a543d3904e1c2a1dfd09716f2424441543798e3a115c69843558d721aec5e842d58862250a142c6db1c7e294c1aa8a7c83732d3c08e800f16f2425c278852d256e170a0b9c5491a6101f636084390dfd) (ReplayFast.packedGroup 6 0x13cc429485f8d7a331241bc5e7103520d60ed81f5023d1bde2f38c7716f21bdc2a848299b12003c474866d0c41198627986611b121de20b3c6c5023a1d4427984f509da214c007915902cd1ef636287bc8ab706942fe855a904313b402f481b98ee2c3a3f9c0ad01251f863f087f2901f1b7c37186bb0482232a3fec7fd101d0a566428c07052a1b8a337c66f092e22142dd81f516f1202e6428bb119aa3b923fecd910f69156e01f8e0720de1ff490084890ab5200647486248fe7003c06c87f18bd641ba3f0c03f0e7614fc2fe8e071d0237c23dec4f30ea11e6e02f813d0c491de622188e90e6f13cc389c6690c411c1e6e880b707d10eb61d583ad1ba11bde2f3893e8d2f13b43104215824e0854357430f851a0c3c3f0469581be2b2226fc73b01be00fc26f43438c8a0d0a33ac5690c0e18b48218644853b171414e878a8bdb051431245b386424cea27dc05d00b21812255c0190d8e12545bc84448887190c323805e887f005c04143e7887a3cd21e0c2bd0582079c1a642b986423f5c15c43bf8a2a13ea1a1c8e90c41065e236846322e2065c33e433f8aae35e219cc2bd057602fc0d841af8292458400c81af03b60d3c046431396f23ad42de900306250b7e2ae8ca284ff088c05941d7802e005406841b1836244d203dc55d0cce01ea0e9c621247e007a0dfc6c90d8e02b20ddc5f718dd06a6364900c82d700bc3ad8029212e40b48b981d302d60be419080db192e0ae40dd8cfc82d740b48b990970fa206fc03580e10a963664311903f03521d741f68a7713fe2a641c4816a83a700bc56641a98aaa3cac41b41138f16229c1cb402f822600bc61c9010822700bc41c8828805f2d6c0d482890eb600a43c081d704fe044c8b9832107ce40441ee82790a96339441e8737042218a401782e52326021c221849300fa1ef40f4868f0a7a04ba089c1d704fe0f9c1ee882d05121d6c2a5917319ca1e2410881d3107a11f419c81130e1a29fc2df8a07155e288c54887152242252461588f10bda3b9c79341138eb620f43c482790aee1ec419c870d0e2a24e44a1894d180e218c11e863110020cfc0a482df03c2044c1e0433f9e5e354a046c0e7011a0baa19cc43f04f20b640fc87070292021c49b847323120af20e9c78919ca09e4389870b03ee0b6438a87050c0e26e40e181d30aee1f4c173c943180e0a9411e427fa022125c13f83bf0e2509ce36486c704f20c8480e9179084d075e35e917283a7217c50341a980521d6c36287531a0a09e4311901b0f02003c6cc852d272e08dc4bc871304960b6415d416b862e18c45af413b8eba29dc1f690a30c9501d61c488010bd2230c53b4029946e00a451c813b0c4601d43ad8d0509e2003a03ac13b205a01d46c8857514161c940b5865912a6250c60387f10f0104ee09d902d147a28e40148019146e1d6c3ae8d05068628d209dc0751b22289c816806b0aea282c392816b0cb2254c4a08b151286301c51e8e87005210a4515804f12e6152c0d481de80eb05ac51b80290d8e10a46c88a2b0aea013c4b9854b00ea1c4c385816503ee1c5480d879f146a1ed45138c370faa04ec0358a3d128625040ef8c07162a06a631a8637100a0e6c4388273059501d60b58a3700521b1c6c88575009e12242498495145a28c45ad88390cb228f445c8943180e01d464c87b5144e2fcc51490010f0101d62ba8029146e12245168495146217341018d9114561cbc3838a3500ea378c17887b5195628a20b5cd91145620d42ba4029946e36445158575009e25cc2a58835005228d40b581d300d628f40eb8a2d05ce250c4a0894d17622c544318a3903524ccc0b288ef0f6a289c0fa92a30596238c1388345029228bc318881b1b750b9e2ba8d91145620d40148a3502d6074c0eb8a2d0e4619643ea888b0fa5075e51b8035806a1e020e9c16b005228d451b883903a600d441441d3946e00a451a816b0e5e1af464c85751b2228dc0148a3502d61cbc41c86bd1dc21de46d488ab1efe305c0b781d3145e28ac41a8a2d1306250458a8a29009e1ed46cf8a2683a71cbc35e80df0dd60cfc39585990692010c37b882082d705ac3ad890502d61d6c5058d910aea3a1c0148a35145620d451b854b1d86250c60381d301be1cb451781d7147a28e4212880b051228a20ebc72d0d7a0ce20e9c16b0eb600a451a81d310721de446b86971716311412a869483a715d46c88a2b106a282c7438ec3129a218c0b5875b146e00a451a86bd0a9628f451c8d050ea626c40e984f70a261a520e9c52d0d4223ac9d0828924cd06a651b85750b8a174c2e685d9145e28c40f8835913dd05ae6c88a2b141615d43928e87005228d441a81d3094605ac7618c09035105ae41a86070cb2235c854865510720b9c60b877702d61f742e28674835300a451a81d31b2228ac50585750e4a3a1c41a8a3712e6152c7618949126630ac3c3853705ce01ac51e8803100a18c431b9267073628bc43a86151946228c0a481a903ae081a173c94d10c620e4610877883a715d450587251b223a1c51b86bd145620d4027854b145a16cc06f872d1d8628bc4a1894912821524603893306a61e1c7ba870b095628c423e8c370b923faa014c5751b2228ac41a87b30e2e04ec014888b15e2250c4a48c07126630ac0e9878705ce40b4255c97300d63f7451e42e79416))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bd406f846f028e305c3d48373054d06ee2f986550092409c0dd8591012a02dc02f84611ed2095405683811b263e7438a80e10b0a1d1a1e2c9a103761cc48af407780ee00221a4cf651aea1d5a03bc06d0be601243fe865515aa01dc78e8381069241e451f8a930e463e7404a859504131c6c223820886931db40c2811d029101de56a806d01da1b9402487fd0ad21e7c3a787d51282253458a8863147e2a0452b8267069229b41c18ca71f3a05540c8887f00ed0d262f98655102e3da44d483811f3a02542ca859b0fc605247b28ff28677362405641858b22128423886f122bd01b600481850bde01243fe865500da35fc2d8809515aa034c83c8a3f15022b1c0beca6d10aa05f2196d15d0c2a1dfc7f3881c80db06142f780490ffa2b541968ef501be11bc40686bf0eda0dcc153806c865b2b540c285ef00921ff432a879f03de250458a8a3f158e069c42a80d30b2a0a6e2cd844707ed034e791829b02de0edc64780d285373da4753805901a507be57091070e2e17ea0c2c0090caa2b540c285551afe176c2c881ef1e3a1afc3b6847102de3a9402f41ef8aaa164404a804300920d243fe879f0e9e441c4a18813065a0e040b784e1191e11d40f78da90d321014989806d0e3e0a6c133924127090cb62aa8591103a263421a85ce838b05f4536418580921ff43c5808d030a25020bec3831f39023619d86870fb90126024882d0806117c2bb4049809236bc32e832d011a12f40e2817c8567367c52141c58d123f6a0bec0491b5e197404684bd01720cb42f986890b361f8c7b28b20811b40b4046413f8e8e220c070408d82fa09e40248daf0cba0f1c1e281c510b611ac2f78055027e14642cd87a91ca61dcc1598cfd01190716256817d038a2b52256c0491b5e1974196874f07022444256878b0fba434c4a6417d89fe01246d7865d065a0f1c1da8381122212b441c8fdb107e100c28e813f14ce05f40da874f0b8a45943ee44ff80920ed46d7865d065a244427f885b15022b1c3458a57034e215458b8f6289ff012456a8daf0ee6197419683b5122212b43a788ef0f161f741c5c941162a069e5408a0914ae29b497b8ab0827f36bc32e83c7078a11ac2f780550a8214642ab817d0032204429284ff0a5e01a40d38878809342a432a86ef0092033405c82c103860e2c09f85f7122212b440e859b0eb6111c49540498caa0122243c487196501268548048924313dc3ac49058f662afa024c9211ed202ec40e875b1e3a100c3778911095a17bc785859b0ce6012448284470e96070c495c747158e1ece3d98c310dc524369cb8732920b1eb40a489051c510dae1178b8306d60052377c6550ddd1cae1f280168ddf248478e881d0e9e3da405d8911095a35fc344878b0fba252461586ef04f20b0415e81c3063e0ba462380190d9a1cac3e746ef92423c7440e86891ed202ec02c890d029216643778d3f125308dc92c4921a1522b5248bc1a70eef376463b86ac89df13bc3894689817217cc81a89170b3512f605c84bc838b09e42aa81c51afd0cb66d783b51a321ddc238832d0d12166248bc439131924462bb840310720022486c0191e723da405d82c1120b0af40ec834c91df15542ed85910a323d9487048d787a63412455ce531bda0b023e2d0310f5d1dd62aa8bc48e1f27dc18b8a6e8d1f09e46e2917920621cd4432465194120c5c54044d395020c5451244bd88d61942256c7c5095a195445583b5097a2e7c05c85f30fc6166c2898521260a3f6c56a44bd91560ed432a87c500ba016c3ba84bd095a0bc414f84b100aa134c0e1868f03ce0f7c46b85990e9e171418b84470a26148453b8b550fd61adc98244d38f8a016c02e82f1095a12f414f84b100aa010c455909d0e1e1ddc2698dd08e1f262438748d7897a0bc4256829f09621fac24d8a00915719543e2805b095a1d247b487ea8f8b12f4256827905e236bc3a482bd057602ec02f81e3053d1dd681687928e1f010c202822c8b3f09e425887ae897b40b400444b18aaa05240db80e783e6039a256c28505f606dc81a42fb85f624f42f443f78bde19540a487a900122b54104802d158e1e4c5788943190a070440e875b1d922b3c51281f51a8107064098793150200240a487ad0f520e041fb80950b3611ac8ae8a6d194a26fc0e18a25159e07d439a81c10e1e387c25e43f7851a00247ce829b19ee037413381c3144a0a1c52b4209851a2b5401687f500121db41048a930bde11bc153420995aa1dd478e8381051a00b43fa80090f6e1e4c3ea894d10c625041a9894911e22a040a481f10a8a013c2e68209095a12c42cf85a30a6a198c1fb818d01e61f143564209851a1fd400487b70f261f544a68863150211f4567820911d62892053c1f901cd01de03b80a68eff1dfc02f8b930b2a05bc40e48858d8a2212261c46109851456279862089fb145427e409d817620f43978bb308e211a402f80b303ea0272451c631264e1a0a427cf3918ea02ca3d5c7ab0d9a1b2c427488ba60a074c16147f19d261eb493e46778f5a31d40a4460589da1d5a2b0c3a90f7a214c007814318b1092627a8248842b152c01f81a50bfa21047038561042a41a40b886050cee150485c45618bfa069470387f10ac1203640686948fe305c42f5437d8f561b2c0a2837c8bd717ac01f8fe90fe12216276875090eb) (ReplayFast.packedGroup 6 0x2a8c5498983129a218c4a18bb1035e152469d862d1e3a278c1c08a3f11d63f145128a0917d61cbc37b4063811e2b5401d86bf0eda012455187931526260c4a188130e462a042238ca90df2070c031850503ce4b6c0ed8a3f165e2de46528f1d14da0e046bc891514ad018e2238ca90386012455184530eda1b444c1894d10c62524615893312862ec43918a81134e1fec031885f14da134c51288eb17b2055c1c284a70ed61e1a047c03b0f262b545678ab100922a8c5498983129a218c3918a81011e4c1c536872f144a23ac74e8381147e3c743168b2f1e32111c766408f8092369c3b68aa31526260c4a6886312862ec454080631a7618b478e89e307021fd41fa40638d7e1db40248aa30ba62a042238ca910be289447583811e3a05bc7ad403b959e2b54031803b14da01245638aa30f262a4c4c1894d10c6250458a85d3150206a452b808f0a92211404a81bb252a28fa0ddc6c509362de40fc874b05d21c3201dc0490f262a045498ac71546369c100862d0ba6260c4a18bb1017a041404a872323d21b14536894d10c6250458a81a914ae00ec94a8a3f21b609e424d88910c5208dc04287530e16204410f82e880772b1c5498723134e1fec01d8a3f093623a40fc874b05d20b6a0d4c04f2731018e3c98ad51526012456380bd035206ec56780491546260c4a6886312862ec464285d30e462a044d386070d8a07041048549108a47a40f28a3f0fea018c04d8ec11efa0a641fa41e5876a07920ddcacf15262b1c0248aa31b4e080431685d31306250c5d880bd020a025439191e9156206a44a688631026321454089a70c0e06fc10481bb147e1fd41ca8f6d05e506ee14083b513c6312415e81bb063e311a0d4c0491546260c4a08b151502295c0d48acf1502295c17f804f0d8a102482a8a3e83532b1c55185d30e46181c6d3820123d22b3c17f898312920d444a6886312822c546158943176232142e98723134e013c3fd81bf04120fd4165826711a606a20dfc1c5037d062e1018504811f199c322855d031618947958b3909ea023a0dfc6c51dda06fa104c54908b23dca0f9cabf111e1a840fb82e883833bb40e281bf8c8a06fc27684f522ba017c0a3813d1d4d06fe5b38342835f1db43308645032a20a4276915c83531e8c133827112c2090a0cac6451039027e319809e8317199c322817d8aba18820b7cb2f0cea07a4961414ba52e02fc6fc414791d217b2024d02d0f26012208bc72f10be1bac32740dd8d7e1d4c68288d71f121cbc35089b12742088c03f870481a714b408840c58a9e2aa205bc02905e21ff4183860d195502b627a84c2811b16ec2de849503524ada036c6cb09d61d42024d02d00da01242aa85db1d2e26d4024806d0bb6155474b808d1112003a046c06d009235fc2ed85551d2e432c32a87770b210126046804901be2b3a024c00900921e7c05685570a8a023437280b7147e2a043fa8ac701ba29b4578871707061fdc4a1891310260fdc36c8e4a816f02b404685ef0caa012405b8a3f0fea2b1c57887171286070456a40b7815a052432a806d011a17bc02480b7147e2b1c38b8ad501a60a6a05bc2f101ce3a1a056c009009201b404680ad0bde3c2c04a8ef5147e2a043fa8ac701ba05f2056c6550bde1644230846b1e163bd40ca915d103a03141e280b7015a06fc196877f02de0dac12b82530a7e19a431086ad07ce046408b84dd255a052a062c59108c211ac0698f2306590236004818b011a17cc0a380c5009228fc54087f515260374536872307063e7404a8208831702342f981470292031403686550092062c74392e9147e2b543b68f1d1b120a9c289915c831705243d4832b03e6076c8b0841904c221243788224830b4ba474189530b9a1edc516408d828e031403680490f1602344a68863030a1eb40248ec5035d051e062806d0caa051c0c585f30ab2409c250859100fe02b4238861324fe0fac0cd88a88317051c024878b011a25344318185947e2a0494a8a6c811b15340464147818a19540a385f30309051e03680c50caa012456a876d1e3a0edc8ae83b908e237440c58598818b01b40248147018a1eb40a48227147e2a045638a6d070622ec512832b03e6275c17580d707d5089e0a487a90caa2b5411a81bb102e2c42062c1470be6195402490270b2202dc0628ad513523da46d483c904960d22062c655028e17cc2c88f65204e0dbc56a8731018a0cea0dfc1bf1af107163368669001d05be40e824d115d051e3a780490f3e1e2c6f489431026051c0b7855703e228fc4d38a810fea2a4c5638a0901ba29b416e838d07061fdc652911712e23b0436b886d0a6e0d2a0b7c14715aa012432a81c51b5205bc2cc90ef003235d47b28e6b24b105be0248147038a36a40b784e108ea089a0e2cad5028e19547b4805b00b2071404a859921de006449441c5828e1d3c0248a3f15021fd406e81c4844f051c32a8049147e2a043fa80dd14da0e0c3cb414795aa01b40a387a9029208d40dd83b9162106ee11a88af121a2b3a0c5c9a10caa1a9c3518691103a0ee48ae8f230b1a3e9c9a684e9001e0f840c5414795aa01b425d8ace80ef0c2c113406da05a002403b806d0be601243fe8655147e2a0452b8267028e2b1c56a885508aa250c0dd81c183820fdc7b484470e2106ee0a385f30caa0f140dd41478be6)) (q (ReplayFast.packedGroup 6 0x20b438c865b00af14c42bb401d805a00ec01e83ed0b7e1d745ac85750e7206ec2a586311006256c47f88b500ae1d1c3a78d910bd20a9c2b18cf90afa171c2d6865719ce1b4c00e4057805a00ec39c803d07da16fc3ae8b590376152c318880312b6249c2ba83950f2a1e647d486e100ae41d46c88744872b00b401d803d0b7e0fb42ba875d0e722d640dd854b0c62200c4ad88c10aee364436285e90a3617d418590550b8d0c2e016803b0b7e152c3188d4f0ade16bc85885ac854f18c42a480a108221b742bd4217841a15da0ddc03d0011023e2a58aa2807b00f454c802d00762a845178d0f14e23644551403d805a023c01e8ac5146a461c03b8abf005a00ec53b8ac50e8207ac3188b5f118e1d1c39185d70b920c2a01ec08f007a085c2a5802900ee06ea10bc03b146e0edc6878a80807b00b40478739054e00a403b803d007600b42a585490e82013c39c883b14fe1f544a18941190a204c58a8395042e174c4138a910ce217946398d6914a90a9e016808f0e7228fc13b803d8e2e00ec01680770e8200f42e98d0f11e629bc0838d5300d50a5625d88e916c208d44868e2c837709b41db408f9b22023a081c02d15a5023e5678ac7005a040c51f871907721ff41878027054e00b401d874f0e7247544a1808f086240fc98b8294811f00b401d874f23aa250c1cb804f0e722a446bd9235101621140478e230ebe1d840dd43b9805a040c3a78a3f0e321ce413b84850079040e51f831102062b1a185c30b154d0c463fe830f0622353c0fb86c90d8e150c5044103820601ac13b826d8c6223ca081d1c5147e00b439c871904ee1c5c01ec7d712862ec44098c07020600f4642802104d900f63d1803c84db00ec3eb8943009e15b4136403d8f421aec35c803d0fbe095c68340ab807602aa051c03b074218ec0518c6682bb00ec1d08b5f02ba3e721dbc02d159909de0168ada811f00ec047426d80762d944a18c071fa632143c7876710da3aec747826d119e09dc5aa407f8f7a092424c807f239223a459c41c18c4213d40a3406b8cce070201dc06b005b00ec6c8802c876b0b2c52843a58a9e2aaa0cfc333033e02d409441b38fda3a4c0d98c46871b415c52b437386e60e0e63482e286e71b144f28753121a311a0cac55d0cce06521b7c55d0d8a1ebc79c878309ea125417484ab099e148a1b5c5550f890d0e27a862a8677157427a904508890ce66b8862a815b155c056432d8e6a30b2185c9ff0afa2a22183c33d0ab50b763928a0e805b00ec0168ad485b705643a742a7896e0c442598a08854315246ff429b8bb6155474b8509001d0a6628485db0aaa237c3744261823a0c4a111c2751af1085e3eb89431762088c642804f04c2388c747826d119e085a13bc293074909c69c282cb149909863d187d71286204c5d8804f04120b7471186b90fbe0a8412bc6d30835094e6ca81fb003213da126c27b069a0ce2028c31f03ce014464b896a849709e418f858080c71afc682883d0ea64e8435090c9087a476c0318f8883ab25344318941162a25244998943190a1c5c3c382ff009e0b2c3d181d4807740b401d42438c3604fc5b2422b802a10fa113c9630149008e48188e88043009401080231f6e25ca112c7cb1315088e2a4863324b9087e17887fd221e0bea105c1430cda18920e3c2ff148a1c745264115953628dc7cf8a0081e7410429c404999f2136201dc04900762b540798dd3265503ce56a8acf00921afc3b6811500761cb44a7931b08da211c7ad404980122a0402480f3062e071c26988b31411071e02481bf85fe295a024c03b01e601240bf8ace82df157433385ba809305bc536804900762b5407981590f26181c3ea8941162a013c7b0416f82de2b3a0d7c53f09b905be563804900762b5407981590f26181c3ea8949185605bc0d78a3f0bbe28920bfc48f23922de463b8b0282b31c5461680e081e700ec0048a8101e6134c18b82ff1412295c67c8ace81e705fc5638ad514da002402487930e2e2ac455185c911f6250458a8a81007606fc0798ace82ab0e1c1fe815502b23372079c7fb0d8a353c51280090e2e2ac455185c911f6250c40989bf147e09e44a68863129230ac5d889411b4e269c303820b07ea081c81b83fb1cf20e040e181c705760b0419080951412041466e80f308a21164467863f025a09dc43941bf94da002454081a914ad05fe540800915aa05fc3fa84d3062e0bfc13d83b51412295c94092a503c62cba0bfc0490f262b1c5408ad50076002438b8ab11546172447d894d10c625044a48c2b12862ec4372860702fe295c567835100121c5c2e489a70ff61b140df8d4f04122894103903711d639e40e783a682ff2c545d88c850012269c56783510b921fec0df820905960fd40ab8fa10f460e9c120817e841b1b146a742019c3e08ac11681e31ded07962f483090e7e180c2b18cf90be9076e286850f19b107062ae8b0283771ae43ef41af98ee175200ec5470bd223fc45a87a704ce171c67c856301420c247b686dd003900ee01d8008822b278c08a8752832b189428a8143001d05ce3d6820c82df1b140f28408811f32145d8891324f62dba031cf391f26454201dc08f15aa00ec02487931502018c5678aa31526260c4a688630e46174c0b9838111d628940b7872f260d05ce3b68f1d032a18b40b9416f8eda) (ReplayFast.packedGroup 6 0x138c27f46938e5e15f45f586f68bd7179c07c855d02de125c40d44a78bce14242aa881a867f28fc07c80210652150419f84a71412014c55144a7853603e219fc0f900420ca4999854107e2145403592e90faa250c4a58c0718fe0cfc14c818f00022a4c253869b0a4a226c512810b8326042a253c0f900420ca455182998cce190414c8f7a867f2824194d33306520cba19ec6bd067d0ca6396832881f30edc41780f90ffa1f4456742158aba199c34940f9946e013c28a8acf0fa2293c13380f91632045207cc0c301f22b3c3e88a4f07b2210410785eb0a2a129c2c987511536014c500833d0429129e10182671552153c3ea8395094e05744a18941180e2c5431f838105923d0c500463f922a10bc13845eb81f22b3c1ec8fc680a715240294559850215542574525895611342ac886e81f328dc28a85eb01f2030c28a8a65155210c44a187d711fa171429287f881f3145407c85eb8e6204567618a1c81f3030c28a80f920f2299431f843112861f5c3ea85c50b2620342f5811481f3030c28a8a650c7e09a421889430fae1f542e2859301f2203408a47518bde20322f5c33d034a1f842f545dd8bba203234bc55d0d2d1d2e613877c8e8313fc39fc37f09c514964068a9a8a23192423884ed0a2214920ddc1bb0fd21c6c21888bf03511cf628a89770e73301c82686e48e63250c2188a6480a718c4029471f80120d7c51f46e58dca28ba38dce5f14b500ae1f0802a8e232ac43888aa28e332aa454d87118b9218c430e46f18eb6077a377c3b7153629e450086310bae18721afc27714da2a8c558843106bd1ba64f388e88dcb100c2188a5c8dbb155c36cc6410daf082c39b800e8dab4694891403b80763ba2016c02d0076228a27dc02d09f5085601682148da700ec48e4075807601d2363c03b121106b601d81ac8d7700b49ae43c380760f0a353c03b0f7116e601d85b8850700b414141df8076077a1bfc03b06fd0bd601d82f4801b00ec00646a380761eea1a0c02d06811a6e01d878e8d3300ec3e1468b805a4422344c03b12e11a1e01d8afe808f00ec0234683805a2cb233dc03b1d1d19d601d8b5e8cbb00b46a94659805a1a0a32ac02d1af519160168d9c8c7f00b433d444d80761132319c03b225d187601d88c68c2b00b446a461380762bca300c02d199917b6016883a8bcb00b49a145df805a4b9a2eac02d2535173e01688268b7f00ec4764585805a4b4a2b6c02d1179156e01687408ab300ec36a454d805a43122a3c02d1271150e01687388a8300b438c453980761a6a298c02d22e514be01d91a68a3b00b476a451b805a462228ac02d0cb1144e01691988a1f00b484d44ff807641aa270c03b216113760168ebc899f00ec49144c380762e7225bc02d1d9512b601d88c2895700ec75f44a7807640e2250c03b1ced126601d8e02892700ec7ee446b80762c1222fc02d18d9116601d87a688a700ec43d4449807635f221fc02d134510f60168600883700b452a4411805a16fa204c02d14fd10160168a06880700b455043f7805a2a421f3c02d155d0d5e01d8356879f00b41e743c9805a1e121e3c02d15890f16016877a874300ec40142718076201212cc02d144507ce0168a6a818700840618abe82b321d400f40c38042030c0ac8028839f00ec6038431100a20c452c4159805a00ec0278739159a038441287d51a1e250453c8b1510821f0482a8a4e824300ec3b4880504821b82061cacf004300b40108719007b00b46c88740804300b40108ac5007a013c00e8739018636443629187039e07cc3ea87d70e2a1d3c0ac85c50bf6357c385835b007e122409041f3807600b45628d91230e1b14014801d0e72250c4a08c0708622c544028a631fb20dc412c8f8903e609c20e7c02d14ee1ce43a384491435030e5608021805a00ec01e80290a96007439c871715e2250c6428c07102600840618d0f0eba23cc1ca84311d7e2474402862d070221b45788941162a250c4098c850e2e013c6c88a5904b2073c508832b20aa290a195c1f719560cac39e437186b60f943c041cf839e3d5476487a31d82111c3f28bd7012a390c4fa436da12e35aa061c02d15e2250458a8949185600f4014804f003a030c0818d9114fe0f141d0836d17d215bc0638b3c86db00b4548847d0d8a25041a98b1512862334014854b009e2abc7c4854f0b9a1d646fa85a30cc6031c41583c714d63664800836d16ce0dc4704849302921fca1e3c03b04d22f4a1d0c02d0d8a353c1d043c5805a1a840fb83a1a0aa2952061c02d1446030c80a403d805a00ec00e8739147e2b6c56387170eba23cc57889431292301c49988050742430c01d802d15b62bc44a1843114da301c75f8941162a204c64289a70e2e013c479862d1a1e2a043ae886d007a289401383b9a0aa295a01ec9a7039e3b247aa84470f463b043f28bd700790e5601d87630c6a077a153c93f0c2a31dc00785bd216a08d467842978416085e3de800e8377187453740578b9a2a2201eca09012a390a00ec03d094a00b401e85bf003a1ff402b87191406196a02bc01d0ffa00f402b8747042e1d3a02bc01d007a0a5c0dd884100ad0a5e016803b0ffa00f41f685bf0eba2d642ba87390bd21d1430181e510660c242fa85af0152256c2b18aff124e23fc25982970dbe16b43d0926e803b00b401e85bf003a))) (q (q (ReplayFast.packedGroup 6 0x30c06f80f70732156c28a87d512862534603886308d61d6c06e81171d9d03e603d802100ee030c00680df0092156c28a814f128606ec3eb407b804201dc061804901ee0e64006855b0aaa03e403d8141048e328c1a2826501f905062aa802100ee030c00680df009203dc1cc855b1526295c2ed872304ce19d49988f9c81fb1fbc2348709077e1e5a07cc00d004201dc06180df009203dc02780f90e46291452d8431117e3e8207cc0f70092008403b90790732156c33a82911f3903a65498a5707a229b203dc02100ee030c0a0800c809303dc03d80fd01d201241448710809303a407e807b01ee0e640108077001a156c39e873901f20e5c4a1804881d303f400680f70732008403b80c30d7a156c06f80e905122a4c55885cd09321d6c56a84bb13c20522074c02100ee030c00680df01fa156c28a80e9029e250c9998184829f008403b80c3001a037c07b83990a2a10c40e7875b01ba299a07ec07b01ee0e6401080770186003407e814f266605767ba92e8829f0034010855b0cea18c42b78aa281fb008403b80c3001a156c28a80df01fa250c0ae87d481fb10c407e82890ab22b5207ec00d0ade29b203dc54b00f603f43928a2481fb003401080772666030a03dc0fd00f6152c07b8399004201dc006855b0a2a1f5433a89430c5a301c235875b029e2b5410b829702860f84374414f8042156c03b871e80f7152c0108077018601ec392814f144901ee07e854b001a03dc1cc802100ee030c027855b0a2a1f544a18c07086211ac3ad818b0502053c03d834f0056085c56a418b8aba0034010855b14ce085459c82650cf103f601080770186003406f80fd02bb4ccc97440fd801a008403b80c3067a152c2ad851501fa1f5207bc02100ee030c006855b01ee1c943918a1114de037c538818b1486057402989f50afa29cc4568a5915020dc453d418b804201dc061800d035203da069cd050f0204740699000829f4ccc00640f7804201dc0c580f714861454010855b029d03de010855b00ee14543ea8943086203da0d4c725266628420c5c02104ce290c13480f781ee29620aec021203d03de01082891501003625283b7001a0744010823f0f6a2b3c51b854b0ab614541cc8a9b0dde38ec318895b0cea187463587150b26171408a80f7007e05745328b4f001e122c0d7415d804208fc5678a37149e07442ad854b001a2a6c71d895b118206a2006c3b7004208fc3da80c303a228dc2ad85150732293c133800d0e2a164c392846f143a1a542ee880d09be1afc2e28c7b0b5500365678a37047e293c13381d1073200843da80c30a96156c28a8f63072a19d448a828b02ba250c31681c3012a301c2358f7b001a1d6c5648aa915161afc34486fb031618fa148c62d012a3dea123c5550ce212fa11fc4a5076e08fc0e88acf146e152c38c8acf146e074411f802100ee152c2ad851515361bbc71d895b18d6045433882f8847f0edc5678021146e01dc06182890ab61454532843112861f5408a87510b2507460108a78832713d431040219b2200820c4c3dd168d05461d58dfc804300840044147829230ca0a0c55d0c82176c14c8cb50e95042e321876f09da198441441018aba199c22186970f3500866c8802081f3145434087d70e7a250c1c786e500a627ca074ca8514be1c8c074402184ee150407c8515020200843fe8a3f15620c441878a93004e22e407ec2d514d903c6334853f1add025e11f81d121da0a8c3f386e2804304042a080f9009e0fc401086d10536062451f8a09134e2ac451285d11a2a1c940a089431282252c5368bb1180e0d4c63f84ab012e2a8c67980530a4a3db4050869b089a18b444d804b0216064c4738a9301fa11740a880c708522dc41ea8dbf0cc6051a04bc541147e04045588189141234544a18c070956252c63f894106a625244788c2b05362894392814114da17444d380f900420fc428a80df1526135419f86d310de226c0c98b311b92025c14988d101e21a220c4ca3f054e0a6c0808541009e14544d38ab1144a153c76187250282250c1ca8bb1180e243c25586d30096216447b889703122a8c2e486311b7641344fd84ff05221cfa0c4c5410a2a0a6c5128ec30e4a250458a814114da03e4010804f077217cc0d28327048e06241d681f902910a9e51f829b01f215045128725028229b4153830714ad0cfe36e8ad4860f150428a829b144a43d476142a7864e06945cb85a1048e06248ac81f90c86407447484ee853728fc14d80f9020215045048ab11a2a250c4a08431162a29b4013939a853728fc07c810100420c1c9998541009e14545498a571562099c58c88b8820304043fe829b061e28fa14dc0f926660a6c00e4101947e0e34253833f01f200842a083f10a2a28240a889a71526295c02987230bb2099c55187d5072a05742ed85551286252c6038c7f095621bc44d8193054e289401c8100854f150419f84a7071a28240298aa30bb603e401085550a2a054454987230faa250c2188a6d0a121cbc1538ad4820304040638c770b790e3651f85150a8203e4253829900d6063c3eb8941162a0cfc1c644d58ec614dc0ef850b09a9129e51f80f900423dd42f5833f0a82013c28a89a71526295c39182670faa0e540ae8943180e243c21884ab0096216447b8897094e2a8c2a486310ba634c43a08c8889c7) (ReplayFast.packedGroup 6 0x38c32d81cf0f62152c08a8943180e08fc3188549209a08f42ea8381095e175c1918420847f025c54d4225801a073c43080e30cb6025c3d88acf0a9604544a18c07153606b631890b281c700340e780970f622b3c2a580e3035a164c0c787d912862ec4603882f18f2369c54d86311b7641342b983a1012a0e04223875b190614146b68ac8835b038c0e786d1012e1ec4567854b009e128c112882f18f21a0462e89431762301c0518a651c662a6c318844d009206b2112c00d04f20c740b48c9f215e079c0fe40e3801a2b3c42081cf012e1ec42a58333034a038c2c9882f0faa250c6038c79072e369c54d86311912413404a8381190617e20ddcde3153105e63188a9a81c700340038065081d025e3d88acf0376196c0e782250b261f544a18941180e2c54071809710ae00342ed8be90aaa34a46e8805d1816079411e862d02f20a0a0f2c8870019025e07181bb044a2a2c04b81e51551025e00681cf0dda06ec32d87b1044a164c3ea8943180e1dd404b823e81c700340dd865b0f6208942c987d5129230ac4a18c07039e2b3c45380e3048e28045458ed11439091e00681e71ce607242a6827e81c7003445382790aaa038c257823f8c5a08f2071c00d0bb62fa42aa80e30b2234a448b4225839e06ec32d87b10ea211bc08a8943180e0894532800d08de3c1c2c1875b1286301c3d892dd14f10896006862d21da3b3411e41e58b9a18520e8c00d0be602e43a4927d0b36146c21c8474839f1ec40dd865b01c21f544a18c0714ca2afc6f18a788393003418f80e68377364456741af8f621f54604852e835b21c44728bb1149e2a6c13785490ae60dfc22e41a9801a11bc05c85f71e82166c0a485831efe09f2098c5490261066e00687b117aa2c24316851f0b7235d4341418b888200320c2ca5f0f62296452e88310d8d053e3d881df132a19720a0c96f1a3d04b654d81298bae280208bc55d0d7e026a07ec00d0c6204ac04a8dbb19a2175c55880a11411025e00685550bb634a43a680f7012e141207cc00d034a0ccc2f3812681ef0034238805d0d7e1dbc05b858300a9037600684f51115034e034866912ce189a066c3810931030e00681e70e0102de0068dc10dfe079c28240a3844a261a050c00d22ee22cc1974097801a11bc2d880970971026e5ef800c812f1a3431686f080f303340ce4077801a17bc33940498c760e4c4034047803a413490a8dba8053003405c87750c9a19244334021801a09e47958e53016647b200ec28d001b008401485e9008e003405b8008801b00a40108575008e180c2fa87fd001a17a4184856303ca16bc20887450be2145417782690092152c999801d07da1d3c3ae883312b625542f98927116a2e6404b80770f2a1b8436f8cbd0392112c096853880ef1454010800d005215d402381e50092152c30185f50ffa17a418485630966104499983ed0eba00743a782691066256c45a89270e8a17cc04b8955173216b42a7860d0be2116425085770d6e1ae43508f8908be14040968f86809300a400440478052104401087450bd215d42f8855b0a2a00242a580c30b8e099c03b835101a62d642a4904d0c62028c4ad895512be184c02388e110c6028404d80490cae0ff40c88899113a224c03c81ac809300a40698b590aea00842ad80c30b8e10442f480090a9618c430980a10ac602543a2904d12be218c024800d1eea179c3498347008a417409440d380ee003402486bd005215d406185c704ce002420880210bd2156c069865701ba11ac85f895a81bb0034014800900921af403b80d301be1d6c06e857681a715542ed8671201a12542dd40c38052002414480778052104401087450bd215d42ad881905dd0126014841100421d142f4857507da20cc4af88630ab60fd201ac8e90dad00a601a8029147d00d60108077006a01242ad80c301a6106c13385cf0a2a104a069c0350092100c01080770ab6030c1f3840904ee034c14481f281a70fcc47e40c3806a008403b80c3001a034c3918f7507ed034e01a80d30836099c0108077009e156c28a8d6281a700d4006856f04ed012601a804f004201dc061800d01be14542ad83f70e461f544a08b150092415420d407b962a014e02784b68093008403b85150ab600d4061800d01be0fdc39187d5129a218c204827705123dbc0f94035804201dc061800d0ab6145407b804900f6014c06987250e4603e407e89430fae136401a839681fb152c1cc800d0042156c60387391c762a7450a8371150503e61cc8aa31562295c2e488fd0aa618cc13384991286028c409842f19cd034e07b807b00920e640108077018600342ad85150faa19d44a18c0708d61d6c07c854b0c621ce40698a9c81f303dc010855b00ee14543ea8943180e11ac3ad8813073219d4316805300f60124006843d06be2a8c3888a5715aa099c10b87bd265a19b40cd882926424b8c358405380f6008403b80c3001a156c07c80fd0e464ba45498a830a96014c34989f681fb03e4006807b009203dc1cc802100ee030c2ad85150faa19d44a18c0708d61d6c07e854b0c621ce454e811d075d03f63168aa301d22b54318819481f3003401080771eea030a03dc04901ee0e64006802100ee030c35e855b01be03e403d871525d21c8c375864f148a1bf413381c30f2e18b4023407b81f2003403d802100ee)) (q (ReplayFast.packedGroup 6 0x10940e74075801a008c04b801901be0104150800717662184223878921fa0892020c0971eea0062011c00d012e006439680ef01be001c32d87b10046010403a84d90192250c4a0894d180e2c54431813b01261d6c0944093801a025c00c872d0d7a013c4a786fb08da118c0f0805f11d2358433f8093081629b209dc64506f101d60068007012e006402080230cb621843c4838b18b9010605688e903f24322011c00d0e5a1e0c16f4019800e1ec404b80750a9604ec00c87471086010431881a7181216fa00cc13b02fe006472080750a96001c32d81af03be191431880230cb904ee00c80070cb604ec006818502fe0064003865b0f6212040f78943180e368c297418580ea1b9c04b417f801a001c00c865b00ea04fc07a401980ea152c00387b1012e05fc0c28019034e250c60385bf0c6219744218a470047442c52e4019801a061404b86c5000e196c3d880230e8e1efc3ea8943180e16fc316807700323ce43ae8271070219ac4f281dd0ea61d6428b83c8830b00740068097000e01d40bf854b0cb61ec4017813f0faa250c60386230402053c0c24201801a09e436286b3133a47220bfc6c50a96123c2b7832d058e23e49d086710ea620ac28b825282771d1c07acda3035d01d656a80f50276001c0d38075040205fc3a3875d0f7d080607a813b000e069c4a18c070cb61ec409441a78cb61ec462e87d5020e210c22a85c9154d05fe3ad813b00ea001c04b8941162a069c00687350d8a00fc19b82010ea504ee07a826d050503d6006800700ea196c3d8813b01ea12043a387bf0faa250c603875d04e21914536910b150103d600380750cb61ec407a413b801a025c3628075090d03d61c581ee80eb001c32d809702fe01d407a8e4102761d1c11f413b801a09e432d831f0e6a33e46e28c7101ca219466f91ad093103d603a817f000e196c3d88097041a1d1c3ea8943180e43f42df407595aa05fc003865b0f62025c141820d00ea136406bc943180e04a203ac097041a05fc003865b0eb640fc06b80e500ea04ea06bc00d012e1ef4141817f04f2001c32d87b1064233e417184d901ea250c1f58c0701ae06042df82eb0c5a07e4400417f95aa003404b87b1000e196c11487470faa250c60385bf0c5a01dc0fc86c90bde10f40bf935f04e20e043a4870d0d4212348f384c120be166a11ec75d0bf508a6006831f0e6a1a3c20081f707ae1e9434584c507bd02b624d800c8083123c39a8af90b15001e6c880068047003439a86c51942357c2448368800f00343d880970a8202b43ad80230082037c1148007047908a600680970082037c01180ad0eb615043d88619045208f63c4823c845300348ee831d04d61cb406486bd070616dc2468c4b043101060068023015a1d6c2a087b1012e0104003822901ca08f662e8943180e099a114c00d0082001c056875b0a82025c026874703be18b4114827e8083025c05683c50d8a008c3ad85411a9e1d1c0ef8631154608f4020402395aa003412380ad0a82025c02782810e5a1dc43b780c90b6e039462e8941162a008c16f8268804700340118ce4850300341238541012e013c140800701ca31744a08b1504d20a0e03580968503003405686bb012e1b14123875b0a821ec418e8d4f0e8e1f540ef89430c5a301c1388381050201ac0538c4711d20b0c7fa81d3240213cc4344281801a0c7413c83730575091e00680ad0a821ec404b80df009a155c1e287470faa126c4a0800706de2c545368a251412295c13782ce830f2b1c38b827e815b02b456a40f18e8e077a056c0f10a82025c0c380ad048e0394140828305420a2c4a78447144a2a8c3928e7085171d1c13f4283812e3dd4136cac704da2a8a140c00d0a8231744a18c070f62025c135935f04cf43f41d04247830e03c404b80df048e1d1c133827f8a821ec43ea8941162a013c134ca6d156228246618a5684cf31dc46f4247801a025c39a80c9001a17bc39a82d30ca6357c28c40ad81e2025c05680e50a8231744a08b15030e08760278f6114d9065e00688e903b226e2056c00d012e1b1406f8557015a22142f783ef0c823b643394187801a025c36280f1063a353c0208031030e1cb40cb894e830f15043a382468063003418e82790f7a31a443482bf1216116c0fc800f11d200c40c383428083003404b86c51a9e010418e80df02fe17bc13380a700ee47b487686530166163c1dd8f1f0912135c34e869f0439099e00685ef01be240c03b91ed0166163c24484da8043155c01040f1801a150404b811b0666019413c82731b4a0e0c11e826704d21d1c720823f01e109a6006872d129e318c37d40f1801a046c19982790706150403287471c82077c31680f084cf025c2a0907704221c543de8247a6be08fe87e81de847b003419982790706123403280df01d62e7c3a38381077601bc35081ae844b1e4c3d88c5d12862ec46038573251a487452e41cf9a5e29720e6c65d0c6248e20d6c00d21da12f402f4129a12629b2071c1cd0745025e1db80e30cb6025c2c98acf0a961ec409487d4822b003428185050571025e071865b012e1ec4567854b044a04543408c5d0253250c60381ad047d04560068acf0a96025c07182250cb6073c3d886710bc6375c08a873b153618c411e895b18d604a43eb423d801a196c11e83a10d7e45ba08ac00d159e) (ReplayFast.packedGroup 6 0x343ad8091012e008435e80070f6209e418e824b0c324ba489c87d50886250c6038271070204ac07e82bb017e33a437988e9015a17943008ff50c4e48042418bee830b000c0e18226829f00340a787b1000e008404b883d25d206143ea416f801a157433382df223e05a479c85c309ea0ce20b4c00d0aba447c2f3816e829f00343d880070042025c41e92e90faa024407a801915a903f6006831d04f20aec0f088e903d21af41c1814f0b6e033c37a84e7258903d64a18c0717622a8c826838101f9018e031800c8123364400680f50eb6008404880970f12001c45892e90f621f644a18c070a8209c41c08169001a001c97487b10042025c3c487d9030b250458a821c82d3003435e837503c2052404d4131801a21040b440f59b2200340108091012e1e2400388b125d21ec43ec86bd15aa003404880f508d211c479c813121da39448254131801a11c42348f39129230ac048813123be070c5128a931b922822098c00d08e245c42348f3901761634059805f03c2461415d8417082a3e1207ac00d1f261be437f85831d9a43b42cc859101661a3415a82b709d603d2048c00d066617cc04840f58d4a3ee2049cd050ea6024c9d08f890d4103263ad81308043001c064874f0cb6032401080f482ff0a940ef4169863a0f740b4825f1bed03266c880c8829f003418e8279120623a4213838326fa1c4a064c02115a90126537871d14ed008600387b1004203243a780f90faa250c60385bf0c62012407481bb0cb901260068049012e1b14003814f05d21c341e988d722d226cc26e8b38829f001c3a7809701f21ec43ea89430192301c4a08b150d8a013c101813b029e1efc3ae92dd0565053e003874f01f21ec43ea8943190a03246038049004216fc31a863712822c540278a59207e1c6c53184c32176290209dc00d063e167a024c049012e1ec406480f9000e1d3c3ea8943180e16fc31680210d8a15bc3df875d0276053c074413b8d06176c32f8cb2809303e43d880070e9e1f544a18c070192012453640e9902a296c52e8e8514c503266c880e9000e03241cb874f0f6203e43ea89431762037401040c99b22003407480070e9e1ec407c87d51286301c064935f03be09c431683810fe209fa09bcba9043503260068007026e0ba43a787b1012e03e43ea8943180e09e418e890323da02e49af827107020aec0e180c8826f03a4003874f0f6203e43ea8021026e36444a18bb1072e1ec406e41379b22003404b80e9021a2b1c0c388f3036e18b493e410d801a013413c841f05a60174274875512f208dc5cf81c881d33644086800d012e03a400382e90f06043e3628cb281d303e40748d91021b09b401040f9807a1502074c00d012e0c942aa80070e9e1b143d8804f0faa250c4a08c07162a03a4659819b24a20da4132849506da06d429140e9800e1d3c04b80e90c5a4d7c0ef40e98aaa176c28485911bb2388400740dd954602f417e8ab081932a4c51289631411024e00685550d8a494424d875306d24e8408640218a96008453685410f62001c3a787d51286301c024ca811bc62b1a018c0e9150100a681f80308047445400640218a9615043d880070e9e1f544a08b151286301c64280970042008c3ad821b04e20e841c0815f0c5a01241748093019229b41c88ac7154602f45588a57089a00a2064c00d0d8a0c7448188e9188e0b0c1e981d281270034024854b0a821ec4003874f0faa250c60380230eb609c41c083a1190a086c2b481b319f60e442f08a93144a13545044049801a00743d8854b0a82001c3a787d51286301c011875b074209c40af8c85012e080c0268ac7154602f4226880e806300741d0827102be1d3c52d8a5d14c6113422b880e804700842a585410f62001c3a787d512822c544a18c071762321404b80190046028c5368ac7154602f45588a571c6611343ae804900530d5436f4023812e00c40068097110a09240874021801a152c2a087b1000e1d3c3ea894911e2250c60380970aba00a43ad86bb074218b401080930cce1cdc3128023207a21a2049c00d0a9615043ad83a10c5a008413883810d76157401986670c4a1a5c020c0bf10cd0086006804d00421dd41b74029801a157404b80070d8a00a417487830f5d008e33380450aba025c2a5804101ca35c42e1847d0045010600683330bce06948d780f88053003404b855d0a9615043d880070e9e1f544a18c070d8a0cc40148093008218b494683810cce190c323844310ce032412e81e3230a4804021911d24ca08b2020c55d0d8a1ef433386250d2e01043a940c9801a45c402f886704ba46140684093867610ec23d4029801a0cc400c855d0d8a00a444287af22e2043c24a833b01ba162429140418492010402f82311202003a020c249026e004433f4031801a1b1444287530492279479c91df01760c0405940239526289405e8f2714110066006831d04f200c43de8382800f1ec404b80070cb6006406f80230a9601d4020809305ce1362049c00d012e006401180750a96037c003865b0f62092c41e8bb310c21d6c231878909323ce462e8381128629ec1e08bb1180e4b7404a8dbb14b901d6006854b0e5a1af40778e0521921c2c77b848d09122482011cad5012e006406f80070cb61ec40118041054201d426c8943180e43f455183a10eb6253c2238225020e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d0a06ac061000e02844114079800e028403080cd0a8600642a5855b00521efc3ae807902de256c635851d01ae15f4069caef14f101e603c800c80c300340508019009e09e40ce850301a60e5c2ad861b12820d4c05e83e700c20eda05ec0a10ab6186c4a18c070e9e150c00c854b01d216fc05e865c81a7003400c8883076e003405080190ab6220c0708279033a150c2a580d30fa6250c60385bf02de18c42b240d3801a09e40ce85030032220c7bc40bd884a06ea050cd910031024631880738f6223ec60488068047003409480731741006600380190046134a040c09114e1008e00c80070046031a014c84b0e2e4932011cacf004600660038029007600a4003801908ed015600681a501de3f5c35f85e7033e02046d09050803309dc00680190142016c13c80550c0e00a42a0800705e22b3c1c18da5034a0ca405e80c101a64ba407a83970fa5034e29e872d091a11b410c40c18c8619a42738626817b08ec81e85ca8143003413c867d00b216da00cc029000e00ec014800708ee003400382f100522b3c213874700aa181c2a0827901420e0c13b8ab1158e2a8c3ae86c715aa006427980bd0d76177c0698778817b13cc4d940558052001c02a803a80e315542ed8dd080ab001c178802900aa011400681a513b9015600681a901d639141dd81ac8053001c01489d9001a0154567820300ca01c406080bd04ed0306060827680e300340328070817b00741cb86070a821d3c30d8943190a2ec46038ab1158e369c5518a93017a1a8c3ae8685029d0306006806500aa2b3c2f380c10d7a1cbc06a40c1801a007403280550c0e080c2a0874f14da2b1c5518a93017a1d742e9853b025212b44a183930c7232144074055828e00a613b800d00aa1504567824b00520394086861b12862ec40fb80432426150c20f800705e20304073823715aa0374279873281830304006410d801a169420f4029801a007402a8acf04960b1410183f1000e03b403280a10636232413b85410e9e0e5c28e89431762028c6038c850a8600a45588ac715462a4c35192891c6621ba02ac00d159e054c1ed841f04f21f341258541000e0bc428484b1026239f4169810d01ce433402e86530a62480402a829d057a1d3c1c081290205053e4078128828f001c4ec813188560032094c7b10fa630241384041801a1cdc27986470c86010431540b7801a39cc25882a908e2141c05b4049838e0122083c41b060a1012079c2590632101206bc40d05fe041a066c40905fe106a063c1bf1501025e89e85c9020e024618a8a1480ff27fc18b8a7680f7280418b8a7880a7102418a82588077289418c8a0880430034157896e800f001c01e8020806300341988580800f001c0f98097009e0084018805307ce01ec1fb85cd0e461f744a08b15096e007400683f70b9a1c8c3ee894d10c625246158933087e092c017803b04b210243c3853700fe229c201815507f648f444d887680ff0fdc12c8729080901ee01080070062025c03a810280a7001c03d83f70e46025c010803100fe1f744a08b150ade014a03fc00d0b3a1e242e9840303e2142441b407b812e3dd4018c007078e2bc44a081f3012e0084018800700f500c600e83c70a8610fc027802f00620fdc38e87d5129225044a6893318560d4c431856f07ce173401d840900c209644758d13070e0e141fd853710b2227c43b4061801a152c2a781f718e2031c2d1847d0d42040a01dc00d04f206240984031803a003401783c70a8610fc251888304b2143c0308943129225345d8893310c615bc1f3813108121e1c1fa815707020e1401880f30806040c3118200806300341f385cf0ba21d24202402184ee001e048865b003a024401080070f62025c018854b00fe03f44a18c0702de1d6c0178063007501fe0068021000e1ec404b80cd00fe02443d8827101ae368a08bc1470019035e00680d700fe024404b80210d7a001c3d880ad012636843b880bb029d035e03f87b104e20e040488021012e368c00682790d7a12bc35981e104fa38a42c392d480ff007400680970062024401086bd000e1ec43ad802f107a024c52892e914ce29ec13784a90fa900c60488021000e1ec404b80d701fa250c60380311546183c8264031812e1ec4003802101ae03f44a18c07012204a456a8097000e00843ad80910062045c03f416f839a0e8206bc0d715a9051e05c827d028d035e003809102de1ec404b8021015a4ba406b87d4815b00343978bb30dda079c3a684690f1202ec056416f8122183c00687b1000e008404b875b107a4ba43ea894d10c602449c9414f801a09c4876838104fa0524672859908fe1b6a066c95b18d61f543eb92e90dda1e22056cf39019a0b02048c82f1b22024201dc00d003a152c4878c0717621ec4027875b005e1d8c5338a51101220f413782a5100e09141c98a8d1336287c54e8fb110e215246dd803b11ea22040c24091812e1ec40038021012203f44a18c07029e1d6c1d090fd015903f600686bd0faa1f5c38a92e90b8a063c1cb80d581aa079c1b340ad95aa053c05680910042001c04b8da10ee21dbc0b7839718ba250c4a08bb1180e0d4c05180fd008a061c5368aa314ae28245588b8f12ea246c3324187801a068c32383bd066616dc0cf8fdf0f5a3ce4348819281fb00346d083bd0d7a1cbc01987fe815b) (ReplayFast.packedGroup 6 0x1b341be400d86d60032126c24d0019052e0a5800c827f04fc006429d8cee00320d8c1b100190a6e7c9800c82e705cc00642999156003214bc7ab00190a4e988800c8523213c006428d8962003204ec09d00190a2e1e0800c84e716cc006416b84e6003200ec01d02d500be00e802e850f0da400642838d660032140c9db0019072e0e5800c84ff4cdc006427d90ba0032044c089001909ee3ce800c84f32184006426f85ee0032136c39f001909ae36d800c84d32bb40064267861a0032132c5810019098e453800c84bf157c006406780ce003212ec6ed0019095e766800c84ab182c00642538e860032128c2e10019092e265800c825704ac006424984fa0032123c2ab0019090e216800c84834cec006419d833a003211fc421001908ee1ba800c836f06dc006423785520032118c749001908b6131800c8453094400640b181620032113c2d70019089669f800c843b2eac006421b8d6a003210cc74d001902ce059800c81a3034400642019e7200320f9cb43001907a643e800c83cf34a400641e3a13e00320f0d13500190136026800c83bb20f400641d98f1200320ebc2d30019074e708800c83a3007446541cf9ce600320e6d1290019071e7b5800c837f36e400641bba68200320dac01d074506ce571800c835b3f0400641a5a3ea00320d1c6110019067e612800c833749f40064199963600320c9c66b0019062e626800c831331c4006415382a600320c3cce90019061664b800c83070074898417d803a0e9a0b7cfef001905564b4800c829f3fc400641479bf200320a0cfe1001904c673e800c825f372c006412799ca003208dcc590019044e5d9800c821b0c7400640bb8176003205cc0b9001902d605a800c81eb09e400640ef85760032075c2c1001903a6161800c81cf0af400640e384f60032052c01d014903661d8800c81ab0ecc00640cf8752003205ec2b1001902ae0f4800c81430784006409783ce0032045c1d900190206198800c80fb0c7c006407b8642003203cc337001901be006827b0d7e07fc9a086b280cb00342f380b91612155438384710939018600686410aae49f202bc00d06421394003827b017217cc5cf8749138e070c4f2825507023fbc876859b1cd2111c7b285210c7a3904094868700ad016e006832104f6325c06d802b028101560068b9f0e9209541d981ac80a7007431c812902be203c2b5938708ae11442b8825704822914219867a80a3199c0be404998ba30242dc4047801a1c548be81f704e61c32019c00d03b20a1a005c00d000e09ec1d4833300164cec27c9337057a016c06880330a962eac1ec801705c20664462841c806709dc0068333000e09ec1d4800b057a025499b8c9b0a8200cc435811b25d2011c47d8943176236ec5514047801a001c1d4827b00164cdc435811b008a06941998c9b0b8a0e5c0938809001a03641d4827b266e0114199933b00b601546d088dd0a0900ce0068333000e09ec1d4800b057a13e4068933b11d2190c10584ef001d002e003800b008e00cc13b4047801a0ccc1d4854b17560f6417089e5118a0b0c20e80b50332075a019cac7001a002c3a3800710d6046c64d8541154600cc30d8943190a04dc3038a930e8e12b431d801d17623214944845707e2001c1a8875d02523b94071880e80670034003800b10d6046c242400b801a001c1d4803304ee003400383a9001600ce1ec8841059100665d88c07008d002e0068065000e326c6ef800b090a18c42568ac680172b540038acf001a0ea40198560800f003400380a100920a7c142800b049601ea005c053000e0284024854300fe156c00587170eba0144072807a8017003405080530ab6001c0248543050a09e414f82f10962002c030874f0a3a250c60385bf0fd618b409d8e530f5637b428d90ee8017003400380a100920a1414f801900c21e2c00587ea80c3003400380a100920a1414f8019110601ea029c0490142001c20483170809014605080190a9647940b74049803a003405080190a96001c178804900a224f40298279089e1ec403080810c6201bc04b855b00f21c5416e90f90e4a00bc508816f0712256c05588ff012a0af428d92e900ea3d64223834080f3003400380510142156c03082f10032012449e806f012e152c02980810c6209e40398079070207a40f0812f019e17fc6d1406f81160032030c00d000e0284028893d114e0122028c00d0092028400c854b000e0bc40f386ed10c221742ad8051019a100c1fb8e730a9a15242e98723012a060a028c00d0142156c02488610dda079c003805100c201bc03c8723148a0bfc5374079801a00642a58631000e0bc403988fb0702250c1618bb1080d01be03080a1000e174c93482ff1489014600680a10ab6012400382f103ce217443086ed0032152c13c9311049601442a683810a36164c08986ff00e611cc318807d095e2a72030c0a123ae001a024c00d014200642a580070a86012449e80530ab6018404086310b7e256c63582430a76025c0c59269062a284a030c00d0092001c050893d04f2006417880b9173e1d244e381dd00de1a2c1e783cb253a17cc0e8901b1cc501262a180a10032152c0038061019a01e4024855b0f7e1d7406a80bd02de49a44ad82ff18d60376523853b1489035600680b9036e06742f980d5231e16542cb8f3906c2)) (q (ReplayFast.packedGroup 6 0x77449e87d51286301c4878089037a018c54e93a7054a000c8264089817201bc02e80ab033101be071826b21da09ea030c011000e006c022875d00aa016c2a787650ec61d6c3d8800b0ab614c49af899314ee293402882ff1ec6159406d89430c6217241b8890f0006192a02dc75b154e2aac028806280ab1d6c0228007005e05ac0528ad526be32ec139405181c61b1408e8282805b001c071819d04c60152008c02d0022011e392828e802300b4030854b00361ec4005855b01da004449e87c9128625244a68bb1180e24cc43180a3008e077c138815f00a211345b18a8080a3057c53888a507363c42023c01b00c2002c2ad802d00221f244a18bb1014625344318c07127a152c07687630eca2a8c54084cf05e50046003804501c601ec0528047024e09cc47480a1031607e400880ef24fe0d940604047800e0114052807b005a152c00d87b10016156c07181cd00a207ac5408ab1134e22dc2e48943069604a46428bb1180e124c1c083ff012a039a016c045000e038c03c8265005a1c5c0f5402d805a011400380e300f20994101854b0036002c2ad804f008e01440f58a81018e295c55891d903be17244a189410c7218ec2618c85162a42ea028c061011d011e022800701c601e41328050805b011400380e300f20994030854b00361ec4005855b0f8e011c0a9839707c214740e68943180e0e84316802d15a901160378a9b041e016c02b804500361ec4005855b0c621b1c89e81de80df016c02b80450016156c00380b90be601bc131893d03be18b408b859b08e205ba037c5f30172016c02b80450f62002c2ad800701c60154078893d0c5a2f342cd8943088e301c13883810502070c482405b80ae011400d87b10016156c00380e3033a016c037820f02f20e840ef895b01ae31ac28e406f800e083c144800701c6067402b804500361ec4005855b15621b1c54d405b800e038c0ce8057008a006c005855b04fe09e41c083970251015e02d80e0808b006c005855b00ae01bc022893d0f92250c5d8890f0146083c15081790ec61d9433a80891ef2000a044c06f153501160378057006a001c139850101121d94144801b0542002c2ad8a9b0c622a042698ab1134e476433a85c900890226003803504e6152c0858ad480df015c01a800704c601bc5644057806a1d6c00d87b10016156c00380e300f2097404b8279048209f40cf86ff072e0254223846723b61f4c06889431b122ec454d920d0af10156005855b000e015402b40518a964d7a01ac75d157d00b601980348037001c071802d00a21af400d8715037e057200dc00701c6179c0168051011a05a400d80650f62002c2ad8091127a077c3ea862d0c6219744a4894d1266218c3c38535154619c42bf83fa80a300b4028805b8b2609e487c4051800e00b402d801b00ca1ec4005855b012224f40ef87d50c5a250c6038271070205e42f380e30a96199c2ae808900a2189421e86af0a2e04f4120805f023202ac07540918036001c01680650f62002c2ad80e304fe09e41c0812904e249a44ad8c6b1ec6291c4c18a448037001c01680650f62002c2ad80e30eb6006c35e81dd1eea4ba40b487630eca023449e80fd1286243c0318d4b1012266c54e82a5000601ca046c0fb0309006e04690f9011a001c01680650bce006c28281e316f2024412f86710aa1006e003802d00ca016c005875b011202340bc855b127a19d41c085e7012219c400d831303fe1ea411f80a10536106405a931e8123001c005802d0eb6016c04480ed00ca023449e81790ab619d43d887d5153615244a18bb1103e253443182450ec602441ce82f28123002c540408d800e002c016875b00b60224032855b01c601e404b827f04f2090413e819f0702164c37f846723b603446c4880901222a72044c5e701c6152c333843d0112190c221816f048202ac0cc89250212095411785c10dfe10d406840898aba199c2f3810080b7016c08a402d8bce1ec4005855b000e0224046802d01a6049406e8747127a03c43ea86310cba250c4a489871546301c49987870926128c1ac8b4f05d21e3206ec12501a600b404487b10016156c2be874f02660e840ef895b18d623ec93482ff01b904ce046808901a615f43a7800b0ab601e4092802d0bce1ec400380e30c6219745238f6312862a8c603827107020d645bc808b01dd0496069802d011a0224003875b0a620b6c06d8c7704ea2c0a069c08d0112002c2ad802d024a05e407080d303bd0496044808d005a038406d85310eb6179c003935f0ce2098206dc5650c6215243d8800b0ab61d743b18765132629dc52684cd1ec60bfc03980459286243c001402d811a02242f387b10016156c00380e300f622cc02d81851d56036c015804507c6347c0928c770a5602542e087a9092e14b454d8a931fb2174c016408d8bce001c333855d011a001c00580d9042a152c2ad80e10266031c0ef41338a96002c21e855d0cce001c2f3862d0203014410586ab0a4e003a06cc75b0a62040411980d905461d4a044c00701c602e40ce80610efa04cc2aa83e90c5a194c06c81c7033208c44f280f10a620d2423087530eaa022427b42a980f20992078c00b0ab624f40784217981e0a020e6c75b042e14c2052c3e10399000e005855b01da32240ad804b10e223dc440800301490a9e3ad81288547) (ReplayFast.packedGroup 6 0x15a40088547128625246428c071856265c00e829f006a0f0c13886350c6e0e0401681c3157e000c53c839b10e223946e384a30f9d00b6071819307c62d840a48298803b004c003802d159d00460098acf0006150c019829f003a2afc2e280030c12001c0718cb30aaa1adc008401d8066001c00180e3047a32cc00e86cb0d9a2fa41a681b28067001c016c0e3019e0f645b08151029207b414c4021800604b200dc0031231004e009801b005a152c001855b006618c401280210d0100962a486310a86001c1a8851d003201cc6988943073a0e6c0128bb1180e243c6dd83a10a1a012c42c88f7112e3ddc27f4021800600842eb828511e627fa019c013153500b6003800301c6033c040821d017e039a00dcac900361e4c00982030006013c02086810a3a250c4a08c851762301c58a899714122ac43288a9b0d4600b431886390066295c0658a8126be04a41cd887111420b344d58abe805b14744a18c070a8600b2019c007006623a402bc62d0dad010600d87930026150c001865115361f544a18c070082015a002c00509c5015e2a1801b0f26000c32887d51286301c003935f00ab0e843168194808318c4016d35f07410086003807d01c600ac00780030042063a00dcac90a82001c001801300361a046ef808107e2038c00c81970dae0714221804110a6054200cc51d1286301c2a1863100320e8200dcac90a82001c00d80131bbe000c9af802d0c6227640ef402d800e000c0ca89d90c5a077a00cc5490c62001c1a8851d00e634c44a18245004a143400c401b8102033c07180330056069436a83d502aa30443908b790922005c28f81948027006c2ad8012805318dc31a86e1024207440d583a508a5004e014801b002600d4101800705122afc2a1800303de250c64289970a960a140ef86370c6a250458a8c07005a2aa43048a79149e130c1aa402d8a96077c31b8635009e1b8409081d10356031422940299592006c3c98013006a080c0018a09156210f432885d103be04a4316815f0702265c0148a810c6a0e6c43888a1005a295c01b8ac6805b000c00380e300fa0a34019824b01ce0a5c03b80bb0522017c23284eb088a127c0348e650a7a432c3584029800e155c36b401b9592001c07180cf0102019c0058e530521004e01a8007159e004c2ad8003000e0a24142855503be18b433885db03ce3dec5a790f28027038c659854b019e02040338131043a0a5c3678b4b002d00460ef87d50c5a250c0b685908017074c1374003800e038c001800b0bda015c39282a904b1002e001800b000e038c00880cd0026006c014894918560edc1548ca304b200b408180631b421dbc10380b503860662016c0b902920924050816f08e2090c5fb401b8036004c001800b00220334204855b000e038c032860708061f544a4894d1856218c02a82a904b23dd41fb835d11d627ac016405580060eda014c00307ce004c0058011019a156c2b687dd035217341fb40138006004400580cd0ab6150c1e387d5128625244a68bb1126630ac431802904b201543c3801307ce09dc2a5805b0806173c3178e790059016e001800b081200a412c855b002203342a187d5129a218c4a4800711d60e0461580e3042d004e29a800b00061024066855b000e004c13b8b4f0bce19c4415900107f6063435683b70a1234e41ac8dfb09f61ea45bc84fd0bbe278202ac00300520964005855b002203342a187d5129a218c1e3875f0ec200b60058003081210fc2ad800706a223ac0ab817c8053002c2ad8003002203342a187d512862ec41e3841b081210fc003801b005a00a41f3854f076e09dc02a84030b9e18bc08183710caa47a40ea4055800e038c0ce40298006001c01483b70206179c022c6710cde4004415402d803601e4005855b0006004406685430faa250c5d880070eb614c4014802d076e1b1402883711a0a100c2e787810cb21d4c7c4809506c6084c074402d800600a400385310eb60edc0dc8d048053000c13b401b8006004e2a582768023001c001828904ed000e005855b000e038c3d8801b008a004400187150026015401680290d7a06fc3e48943180e0e8439280ae805300b402a80130006004400d87b10016156c42180290c62069c60483a0805b000c38a80450016001c0b5802d014a4ccc5ee92e880ab004c0018715008a006c005855b000e038c3ad805500b61af40df821f0df21bec9748617088e11b423180ab014205bc068805f034204e439281750fb6285202dc003008a001c3a3874f0a620dc49af405580061c54022800b000e05ac016933304e61be423692e8805b01ec3a387c70e9d004e001800701c606743a381a925d1000e008800b0ab6000c00987b100aa1b1c538802d148e0bfc0ef8637037a0e547b18943180e09c41cd8859113e253443180ed275500de3d88f631286301c138839b12822c5464282ff009e26ac1654013805a000c008801b0f62002c2ad800701c602e40ce85f3127a1f540ef8943129218b46038c2b0336166c1388149088e0e041408117038627943d981e106ee286c675818117b2005401b801280ab00b400180110036002c2ad8a7314922a5417f8054805b000c008801b0f62002c2ad8007051200b455186c71561015631881de80070044022801b0f62002c2ad80070eb61d8c3b2875d00aa016c2a780610d7a))) (q (q (ReplayFast.packedGroup 6 0x2c0018007025e00ea006c00b0006001c00e812f001a0cf473d401d85e2002c0018007053e0a1404b8247039e0a4c0a7870f046e0e042388649098e37bc094400d800e0bc400180e3019e04bc0738e7b046e00740064023800e033c001810d02aa04ac0c382ad172d004e0718031019e04341ea8155025608ec0138b9701421aa49008239083a0dec0bb8016800b2b5400187b10faa252c63f800b159e07640008943121e301c5d8800706a2006c5048ab10056153c0118a81002600cc5518631209a1b1c6dd8f590736076c04c886d05ea224c47a80048067006c558800314121af40ec800701c6037c01a80331526295c1a68a250072032c01380ff012a0a2c037876f02dd008e0058acf0f621f544a08b1500362ac40018a09000e008c52b80e300620b44512402b80162b3c00d8ab100061ec43ea894b18fe0764000894106a6250c6038007005600f40268a811546369c99284c3099e113448f404d824e23a40fc81ba807b001c00180e3006a00cc1a68027007a035405d828a807b1af46d0851100bd00ce056875b03b900ae003800b0056059c3ad876f1b42077c019813d0c5a056200dc0070006038c8a8810f1946006c41a8187046a0d3406785b51d4e058c124403781c623a40dd823503fe00dc097816f124900de35f876f0c0900ce0b780e302360ddc09e91f08037000c00380e30ab2006c257876f16f205bc0c381bb05b22d82014c5550bb6079c038402780ba02ac0a740258176066200ec55d1af1006e35f8222802314340c1400d800e033c001823b021a0f5439081fd08b60bb2005c011007a000c0058405000e003418b80f3020e102401383b6801b002c00684030022000c20285d70a3a253443185430a960f1c4a18bb10412001c6c88409003610fc1a8801d0ec20754144841a803b102421f817d07e9006e2a485d7013d00360058007001a004402081028023002c13b400d876e002e00180070016152c00680111c820a246c8855b050a05fa008c00300220034072800b0a96150c07c801d004a147400d8a71130e27e454c89431292250418b8c85180e24cc6158b150052285476886988053000c0728129073a261c4fc83170a960e541cd887111420e04003820300520cac01b8a468053001c0268203009e2d3c1278b79148e46cc4d5836c801b001c005800d105a402c32d400d800e002c00880410512152c00180e300a60a140d78381001a080c1a68193044e039c4f281b10f5e02ec1bb803302910036005800700220104560800701c6004400580411c820a240018053050a077c316800d0a96150c8838941162a250c6038c85009e00a43d183b4801b00347bd40539b22002a025c0cf01c6020414e81f30f5d01062a580e30d8a014414186bb09a202c4019c3e50029002e2a0800b15a900660e286248017000c008800b01ca00cc00c80030022002c072851d1286301c2a1800701c60104025834d00a604a41d0838100aa23a42d480e680ab18b436b800680a7006402080030016012c1a6829f0022001c071875b039a1ef40a180530cea0e044928e011d4e08cc47481c101ce18ac0b8882080a71d6c3168057105223a4276816f1d4d012e003800300220394025812907020a52025c0070006004407281cd02860f8408d89e7070223a402b80728083001c00180110016039428e8943180e150c020802b819e23a411a8ea70c3e1cca011c007019e000c08687028033000c008800b01ca14744a18c070a8600ac29785b902be0064011843d0096013c4a08ac11c820a141018b15190a2a7431c8a5715020e6c85d402b8006004400580e50066001c008804d0016000c072851d1286301c2a188e90056001c008804d11d20064001800b01ca14744a18c07004610f4025828501c6073402b867507022494700823308860702026c6c501c6022c0fa92a08097150c001800700fa06240a981c908b60f848669201009614bc1c081b101d1012e0fb80070006054c1f0800f0d8a083435091430b4e14a474640198006004400580e50a3a250c6038543000e0fc46ef80810032065c56a8041800e059c3ad802b80ae0e82011c2030006004400580e50a3a250c6038543004600ac2dc8ac121fa000c008800b01ca14744a18c070a8616e47208c85026e01ac0298a9c8057000c008800b01ca00ac019c025154500ae00880070006039428e8943180e150c02a80d9000d008e008800701c601f40c481530056003c24b8e6680172b5400885430006001c0718351021e00cc005935f006a39ec3ea81df144a2b1c4d38a091562295c4a489410c6e18d42e88c2b162a04a44f581b506aa0fc41a68022806b001c071810f0d8a000c141823503f2029c486811f017a22ba005c033000e038c008810f0a86000c027820326be002c01a81ef050a250c4a081df190a301c58a86370c6a09c4540839b066a2b1a01ac07d051a12ea005c0e3019e020403381d7009a002c03682908067155c36c8006802718dc1ce86748023004c56780110066196c003800301c6033c10e83d9017e09444f280ea806700442ad8013159e001c2a580e3019e08741ec825113ca03ac05d88c5096a08aa008cac9159e152c00980030022007414f801b02f20f0a00dc565004a1d7400d401d800e000c07180cf043a0f6405f815116c209ba008c007159e152c00985430006) (ReplayFast.packedGroup 6 0x63417280d10245001e00986c50012001c39781131c0a05946af843511c60dc41438472800f000c00080130012152c07c83ed000e01045ac85490c62005c2d7844909c2171402285ac802f004c0048371000f000c000801307da150c004854b002e03e436282ef000e2d642a486310742256c49388ff1182006c2d7874f015211242708ee50af6171407285ad038602546c8866f00f219c4074858500b2144a00dc0130002002407c86c50616171c196835b0b5a195c03480190bd21e0497b8d9f02f6158c178803f0bfa4b3a00ccd910011001e001800100260fb400486c50276171c6c880070bd2158c6f1895b11824bdc2d686711966176c0b940098002002200bc003002600043ad875d03ba0fb2009c0010949004601485db00b20792006c0010bd2156c21b400b8d7e033c1ec8b610061001e05c81b7033a17cc0cd918f0402165c1b08252800b00042f84003882200060038003000a1c5400680010bda1c9439186bd04b20fdc0a0809702260064290801f0331000600680050e2a000c3d8800b0026076435e801b00020a7c2ad87d712862ec4603801d0c6203241d040019b22000c0058013001a005c0118e7b07e2006c0ec87b1000e0d442a087d71286252c5d88c0718fe000400e8631209a00446dd401d8016011c002401b802e002c2648004802f004c005800d000a037c974401380161d1c002400b801a000c00380e30016025c0ee81130032328c290843902de00740cc400b8026152c006800500061d3c00d80e5108618c40108d910ab6005c0054021801a0dc4003401b800a1d3c009813f001a001c3d887150006010402586e71c82156c0f78943180e0e843168d5f00ed004e3d8800d000a1c5400180070a82004c0ec86bd025e4ccc04b81dd02262b842238521128606645d88095003200845b48ff50bca006c0824021802600640038097001a077408985210332000c00fc16f08c6007600e85e5029500760038097001a077408985210332038c13280050e2a20d41164019800e025c00681dd022614840cc800301be010c04e4017800a000c38b807e80230e847ac815b0021004e23c8004801b0edc00290f90026152c0068003000e038c09780970ab6005c54d80210a9218c4013895b051241341428381191202540754017800a164c0068007025e005c34a4013876e0034002801d00261e4c87c8a9b012e008400c85490c62007c56a40278f62000c47f8c6b1b762b8404a81ce803f001438a8003000e1afc70d826d0646066200cc01d0042003400290f9012e2a6c2c980130f261ec40018007004e006431686430c8e05bc0cc814b052602540618ae1088e223200cc007012e001438a8003003e05bc0cc8293017e046c00c81c510a21ea431389070df9007e00380050e2a11b413486c301861ea436081450a2e007a013c00d000a1c5400386bf03d200dc133401d801a001400980170d2a164a00bc00d000a1c54001800701c6086406a80bb0516086c87c4013801a0014003812f21f1003607080048017150c0244005803a040c001800b001a07640098607003a101400b8409062e1f644a08353000a001c0718ca30a8a152c027801b0f020f9c31483e30836225408840138006007420280050016001c071800d1946037c0f8814907ee30ec050828904b2106c0658013069a156c1818228803b0014005800701c60034651800303b2152c3d8801d004e0a2401582850fb2250c60380330c52156c01683810516093405f814703b900ce0158007000a0a2400e800d0016000c0719151030e0d344268bea8057009c00e80050016001c0718003019e08741ec8377017e09240d18238804f0074002800b000e038c0068ca30a96000c00d8629002e1e041f1900100c61fbc3b7808702de0a2a00ec7b1000a002c00380e3001a328c35e800303b2052461d8025051239ec3ec8943180e004c00e855b004d00960718ca302920284028876f004a3682006c3b7000e00142a5800b0006038c3d88017001a00ac144855b220e250c603802d07020a2c05f811b07ca400487880330d0225bc0c74033800e00142a5800d0056005c2ad82890f62000c8838943180e00b41c0800b01c60a2c04a8bb11b762a72016c7b1054a201a015c00d002e1ec400380050a96002c00180e30d7e156c015910712862ec4016828b012a02fc75380310d0236ec54d403196f20892016c017000a156c3d880030056441c4a18c07001a152c1c0904d153500ae0028289000d00360068ac8804f0e040b782710ca61d6c13d401d800e002c002828900060d34013854b01c60a2c0c980bb014200740d8872b010500760718de4801b005c002800b0006001c07186bf003a003414580bb01ee08646d0805f015608cc013825b044200b2006c0e307c6003200ec16f01aa03da00bc007000a0f6482d40138016001c097800507b20944462821d019e152c42084b50846058400a8017029202cc0d190ed12fa017a006cb610505001613b85410016000c00380e3000a0bc4006801304ca39ec011829e80270034002800b000619441788003030e001c07180cf025e039c73d81551fea48040e5400d800a0bc40058003000e038c006801d04ca39ec14f80350025007600282f10016000c003801d053e0a1404b8247039e0a4c0a780bb046e0e0423880b70dfe1714153401d800a)) (q (ReplayFast.packedGroup 4 0x2c2f4878105f60f941fd8567042216bc3938d130a6e21bc44d8ed10321002e009800f00120034012801100c636840718ca30a96001c362800b043a32343148135198d00460048289001b000400180070bea0bbc00c85e9002200342e383cd0cae0bec46d400d8026005c008800f001201d42a586c501ea026c0068629010a1a84385878105b206b2006c0010006005400782ef003217a41c480070bea03e41318563001a236460388cd04e21e441ab401780260044007800900ea1b1468288d70ea6005c7c480f50d421c1477b91db04ad004600980010006001c00c85e9002a0024177800f01f215bc17d80110c0e307a00ac013001e002403a80070d8a1d6c0178014802f004c007800900ea001c36280158126018a007c013000e1b14004800f002e400400a86a10e1a123417440158006004c00083ed001236442f48007002e003c1f182fb0d4e0e041f2854b0d8a4e840fd875303c21aec00a40178f020022007c0030002004c00483ed000e17d436282ef001e0ba43868d910bd2378c4af8863187a171c2b783d322ad003e001800105de00241f6875d000e1d1c2fa80f91b2217a46f1838912ba257c49988630f0e30f429a85c7001e10dc2b1400f8002004c3118d910bd203e42fe807b0f02406c007848d0a6613c41fc86a12392) (ReplayFast.packedGroup 1 0x180010aed000e00180130002001407c80070bea003c00680090a9600943038b590c620044031875b1b420e840a6895b12ba257c102893310c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h23 h55 h56 h112 h122 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u48 := (R u112 Z2435 112)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z950 u87 87),(R Z4026 u51 51),(R Z950 u87 87),(R Z950 u87 87)⟩,Z1616,Z2269⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u121 Z1255 121),(R Z4101 u63 63),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R (R (R Z1769 u3 3) u39 39) u51 51),Z2425⟩,⟨⟨Z552,Z3712,Z552,Z552⟩,Z1383,Z1905,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3914,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,Z2147,(R Z2803 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3247,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z995,Z4045,Z995,Z995⟩,Z1636,(R Z2323 u125 125)⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨Z1293,Z4121,Z1293,Z1293⟩,Z1798,(R u112 Z2477 112)⟩,⟨⟨Z575,Z3763,Z575,Z575⟩,Z1404,(R u70 Z1950 70),Z2663⟩,⟨⟨(R u112 Z778 112),Z3934,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1500,Z2193,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,(R u112 Z3300 112),Z188,Z188⟩,⟨(R u6 Z1074 6),Z4063,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),(R u112 Z2356 112)⟩,⟨⟨Z471,Z3575,Z471,Z471⟩,⟨(R Z1320 u122 122),(R Z4148 u53 53),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1831,(R u121 Z2522 121)⟩,⟨⟨Z619,Z3858,Z619,Z619⟩,Z1420,(R u112 Z2048 112),(R Z2695 u120 120)⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,Z1522,(R Z2221 u123 123),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3337,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1213 u87 87) u120 120),Z4081,(R (R Z1213 u87 87) u120 120),(R (R Z1213 u87 87) u120 120)⟩,Z1721,Z2380⟩,⟨⟨Z516,Z3620,Z516,Z516⟩,Z1360,Z1852,Z2563⟩,⟨⟨(R u70 Z661 70),Z3881,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R u121 Z2106 121),(R u56 Z2766 56)⟩,⟨⟨Z880,Z4002,Z880,Z880⟩,Z1572,Z2253,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3182,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z975 u19 19),(R Z4031 u63 63),(R Z975 u19 19),(R Z975 u19 19)⟩,Z1621,Z2297⟩,⟨⟨(R u65 Z405 65),Z3433,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1261 121),Z4106,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1775,(R u112 Z2463 112)⟩,⟨⟨Z556,Z3718,Z556,Z556⟩,Z1387,(R u6 Z1921 6),Z2636⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1485,Z2154,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3262 u119 119) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,Z4049,Z1001,Z1001⟩,Z1640,(R Z2327 u125 125)⟩,⟨⟨Z446,Z3510,Z446,Z446⟩,⟨Z1297,(R Z4126 u51 51),Z1297,Z1297⟩,Z1815,(R u112 Z2481 112)⟩,⟨⟨Z579,Z3780,Z579,Z579⟩,Z1408,(R u71 Z1991 71),Z2667⟩,⟨⟨Z792,(R Z3938 u63 63),Z792,Z792⟩,Z1508,Z2197,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u112 Z3309 112),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1089 70),Z4067,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2360⟩,⟨⟨Z478,Z3582,Z478,Z478⟩,⟨(R (R Z1343 u19 19) u31 31),(R (R Z4153 u51 51) u53 53),(R (R Z1343 u19 19) u31 31),(R (R Z1343 u19 19) u31 31)⟩,Z1836,(R u121 Z2529 121)⟩,⟨⟨(R Z628 u69 69),Z3862,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1424,(R u57 Z2070 57),Z2732⟩,⟨⟨Z854,Z3976,Z854,Z854⟩,Z1528,Z2226,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3352,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1727,(R u112 Z2410 112)⟩,⟨⟨Z525,Z3642,Z525,Z525⟩,(R Z1371 u123 123),Z1881,Z2567⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2117,Z2771⟩,⟨⟨Z889,Z4012,Z889,Z889⟩,(R Z1581 u87 87),Z2257,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4035,Z980,Z980⟩,Z1626,Z2304⟩,⟨⟨(R u65 Z412 65),Z3439,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,Z1783,(R u112 Z2467 112)⟩,⟨⟨Z561,Z3724,Z561,Z561⟩,Z1391,(R u70 Z1935 70),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨(R (R (R Z761 u8 8) u15 15) u48 48),Z3922,(R (R (R Z761 u8 8) u15 15) u48 48),(R (R (R Z761 u8 8) u15 15) u48 48)⟩,Z1490,(R Z2164 u122 122),(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3277,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4053,Z1037,Z1037⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨Z454,Z3563,Z454,Z454⟩,⟨Z1306,(R Z4131 u63 63),Z1306,Z1306⟩,Z1823,(R u112 Z2485 112)⟩,⟨⟨(R (R Z601 u5 5) u15 15),Z3823,(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,Z1412,(R u71 Z2002 71),Z2681⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2205,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3319,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),(R Z4072 u53 53),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2365⟩,⟨⟨Z501,Z3596,Z501,Z501⟩,⟨(R (R Z1347 u19 19) u31 31),(R Z4159 u53 53),(R (R Z1347 u19 19) u31 31),(R (R Z1347 u19 19) u31 31)⟩,Z1841,Z2541⟩,⟨⟨(R u6 Z641 6),Z3866,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u57 Z2078 57),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1532,Z2233,Z3059⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u57 Z1231 57),Z4091,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1736,(R u112 Z2414 112)⟩,⟨⟨Z529,Z3656,Z529,Z529⟩,Z1375,Z1890,Z2579⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2135,Z2786⟩,⟨⟨Z897,Z4017,Z897,Z897⟩,Z1587,(R u112 Z2261 112),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3206 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4039,Z986,Z986⟩,Z1632,Z2313⟩,⟨⟨Z425,Z3469,Z425,Z425⟩,⟨Z1286,Z4116,Z1286,Z1286⟩,Z1794,(R u112 Z2471 112)⟩,⟨⟨Z565,Z3749,Z565,Z565⟩,Z1395,(R u70 Z1944 70),(R u56 Z2659 56)⟩,⟨⟨Z771,(R Z3928 u51 51),Z771,Z771⟩,Z1494,(R Z2168 u122 122),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z161,(R u112 Z3293 112),Z161,Z161⟩,⟨(R (R Z1053 u69 69) u87 87),(R Z4058 u53 53),(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,(R u65 Z1675 65),Z2346⟩,⟨⟨Z463,Z3569,Z463,Z463⟩,⟨Z1316,Z4137,Z1316,Z1316⟩,Z1827,(R u57 Z2496 57)⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,Z1416,(R (R (R Z2033 u8 8) u39 39) u48 48),Z2688⟩,⟨⟨(R u65 Z832 65),Z3956,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2214,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4077,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,(R u112 Z2369 112)⟩,⟨⟨Z507,Z3615,Z507,Z507⟩,⟨Z1353,(R Z4166 u63 63),Z1353,Z1353⟩,Z1848,Z2551⟩,⟨⟨(R u6 Z648 6),Z3875,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1451 u31 31),(R u121 Z2098 121),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z873,Z3992,Z873,Z873⟩,Z1564,Z2243,Z3076⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3401,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u121 Z1246 121),(R Z4096 u51 51),(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1744,Z2419⟩,⟨⟨Z537,Z3696,Z537,Z537⟩,Z1379,(R Z1901 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3910,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1477 u125 125),Z2141,Z2797⟩,⟨⟨Z939,Z4021,Z939,Z939⟩,(R (R Z1611 u24 24) u31 31),Z2265,(R (R Z3129 u53 53) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3179,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,(R Z4027 u53 53),Z951,Z951⟩,Z1617,Z2273⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1257 121),Z4102,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R (R Z1772 u3 3) u39 39) u51 51),Z2427⟩,⟨⟨Z553,Z3713,Z553,Z553⟩,Z1384,(R u6 Z1912 6),Z2623⟩,⟨⟨(R u71 Z727 71),Z3915,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,Z2148,Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3258 u119 119) u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4046,Z998,Z998⟩,Z1637,Z2324⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨Z1294,(R Z4122 u63 63),Z1294,Z1294⟩,Z1799,(R u112 Z2478 112)⟩,⟨⟨Z576,Z3775,Z576,Z576⟩,Z1405,(R u70 Z1951 70),(R u56 Z2664 56)⟩,⟨⟨(R u112 Z781 112),Z3935,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1502,Z2194,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,(R u112 Z3302 112),Z189,Z189⟩,⟨(R u6 Z1076 6),Z4064,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),(R u112 Z2357 112)⟩,⟨⟨Z472,Z3577,Z472,Z472⟩,⟨(R Z1321 u122 122),Z4150,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1833,(R u121 Z2523 121)⟩,⟨⟨Z622,Z3859,Z622,Z622⟩,Z1421,(R Z2060 u120 120),(R Z2696 u120 120)⟩,⟨⟨Z845,(R Z3968 u51 51),Z845,Z845⟩,Z1523,(R Z2222 u123 123),(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3339,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1214 u87 87) u120 120),Z4083,(R (R Z1214 u87 87) u120 120),(R (R Z1214 u87 87) u120 120)⟩,Z1722,Z2382⟩,⟨⟨Z519,Z3632,Z519,Z519⟩,Z1362,(R (R (R Z1875 u5 5) u39 39) u53 53),Z2564⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,(R u121 Z2107 121),(R u56 Z2767 56)⟩,⟨⟨Z882,(R Z4004 u51 51),Z882,Z882⟩,Z1573,(R u112 Z2254 112),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3183,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z976 u19 19) u24 24),Z4032,(R (R Z976 u19 19) u24 24),(R (R Z976 u19 19) u24 24)⟩,Z1622,Z2299⟩,⟨⟨(R u65 Z408 65),Z3434,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1263,(R Z4107 u51 51),Z1263,Z1263⟩,Z1777,(R u112 Z2464 112)⟩,⟨⟨Z557,Z3719,Z557,Z557⟩,Z1388,(R u6 Z1923 6),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1486,Z2156,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3263 u119 119) u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z4050,Z1002,Z1002⟩,(R u1 Z1644 1),(R Z2328 u125 125)⟩,⟨⟨Z450,Z3512,Z450,Z450⟩,⟨Z1298,(R Z4127 u53 53),Z1298,Z1298⟩,Z1817,(R u112 Z2482 112)⟩,⟨⟨Z580,Z3782,Z580,Z580⟩,Z1409,(R u71 Z1993 71),Z2675⟩,⟨⟨(R u1 Z800 1),Z3942,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1509,Z2198,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),(R Z3312 u120 120),(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,⟨(R u70 Z1091 70),Z4068,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2361⟩,⟨⟨Z484,Z3589,Z484,Z484⟩,⟨(R (R Z1344 u19 19) u31 31),(R Z4155 u51 51),(R (R Z1344 u19 19) u31 31),(R (R Z1344 u19 19) u31 31)⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨(R Z630 u69 69),Z3863,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1425,(R u57 Z2072 57),Z2733⟩,⟨⟨Z856,(R Z3978 u63 63),Z856,Z856⟩,Z1529,Z2227,Z3052⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z3353,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1730,(R u112 Z2411 112)⟩,⟨⟨Z526,Z3644,Z526,Z526⟩,(R Z1372 u123 123),Z1884,Z2568⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2122,(R Z2778 u53 53)⟩,⟨⟨Z892,(R Z4014 u63 63),Z892,Z892⟩,(R Z1584 u87 87),Z2258,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,Z4036,Z981,Z981⟩,Z1629,Z2306⟩,⟨⟨Z417,Z3441,Z417,Z417⟩,⟨Z1277,(R Z4112 u63 63),Z1277,Z1277⟩,Z1784,(R u112 Z2468 112)⟩,⟨⟨Z562,Z3733,Z562,Z562⟩,Z1392,(R u70 Z1938 70),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨(R (R (R Z763 u8 8) u15 15) u48 48),Z3925,(R (R (R Z763 u8 8) u15 15) u48 48),(R (R (R Z763 u8 8) u15 15) u48 48)⟩,Z1491,Z2165,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z3279 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4054,Z1039,Z1039⟩,(R u1 Z1659 1),Z2336⟩,⟨⟨Z457,Z3564,Z457,Z457⟩,⟨Z1307,Z4133,Z1307,Z1307⟩,Z1824,(R u112 Z2486 112)⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z3829,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,Z1413,(R Z2005 u119 119),Z2682⟩,⟨⟨(R u65 Z826 65),Z3950,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2207,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3320,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1099 70),Z4074,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,(R u112 Z2366 112)⟩,⟨⟨Z503,Z3602,Z503,Z503⟩,⟨(R (R Z1348 u19 19) u31 31),(R Z4160 u53 53),(R (R Z1348 u19 19) u31 31),(R (R Z1348 u19 19) u31 31)⟩,Z1842,Z2545⟩,⟨⟨(R u6 Z642 6),Z3868,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1438,(R u57 Z2080 57),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z866,Z3986,Z866,Z866⟩,Z1533,Z2237,Z3073⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u57 Z1232 57),Z4092,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1741,(R u112 Z2415 112)⟩,⟨⟨Z532,Z3658,Z532,Z532⟩,Z1376,Z1892,Z2580⟩,⟨⟨(R u70 Z679 70),Z3907,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2138,Z2787⟩,⟨⟨Z926,Z4018,Z926,Z926⟩,Z1603,(R u112 Z2262 112),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3207 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z987,Z4041,Z987,Z987⟩,Z1633,Z2315⟩,⟨⟨Z431,Z3470,Z431,Z431⟩,⟨Z1290,(R Z4117 u51 51),Z1290,Z1290⟩,Z1795,(R u112 Z2473 112)⟩,⟨⟨Z568,Z3750,Z568,Z568⟩,Z1396,(R u70 Z1946 70),(R u56 Z2660 56)⟩,⟨⟨(R u112 Z772 112),(R Z3929 u53 53),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1496,(R Z2169 u122 122),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z3294,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,⟨(R (R Z1054 u69 69) u87 87),Z4060,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,(R u65 Z1676 65),Z2348⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,⟨(R Z1317 u122 122),Z4138,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1828,(R u57 Z2497 57)⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,Z1417,Z2038,Z2689⟩,⟨⟨(R u65 Z834 65),Z3958,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1518,(R Z2217 u123 123),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3331,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1105,Z4078,Z1105,Z1105⟩,Z1715,(R u112 Z2371 112)⟩,⟨⟨Z510,Z3616,Z510,Z510⟩,⟨Z1354,(R Z4167 u63 63),Z1354,Z1354⟩,Z1849,Z2553⟩,⟨⟨(R u6 Z650 6),Z3876,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1452 u21 21) u31 31),(R u121 Z2100 121),Z2753⟩,⟨⟨Z875,Z3994,Z875,Z875⟩,Z1566,(R u112 Z2250 112),Z3077⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3403,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u121 Z1249 121),(R Z4097 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1745,Z2420⟩,⟨⟨Z538,Z3707,Z538,Z538⟩,Z1380,(R Z1902 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3911,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),Z2142,(R Z2800 u120 120)⟩,⟨⟨(R Z945 u87 87),Z4022,(R Z945 u87 87),(R Z945 u87 87)⟩,(R (R Z1612 u24 24) u31 31),(R u112 Z2266 112),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3180,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z972 u19 19) u24 24),Z4029,(R (R Z972 u19 19) u24 24),(R (R Z972 u19 19) u24 24)⟩,Z1619,Z2276⟩,⟨⟨(R u65 Z402 65),Z3424,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u121 Z1258 121),Z4103,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1773,Z2434⟩,⟨⟨Z554,Z3715,Z554,Z554⟩,Z1385,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u71 Z729 71),Z3916,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1483,Z2150,(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3259 u119 119) u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,(R Z4047 u63 63),Z999,Z999⟩,Z1638,(R Z2325 u125 125)⟩,⟨⟨Z442,Z3508,Z442,Z442⟩,⟨Z1295,Z4123,Z1295,Z1295⟩,Z1803,(R u112 Z2479 112)⟩,⟨⟨Z577,Z3776,Z577,Z577⟩,Z1406,Z1952,(R u56 Z2665 56)⟩,⟨⟨(R u112 Z784 112),Z3936,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1505,Z2195,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3303,Z190,Z190⟩,⟨(R u6 Z1077 6),Z4065,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1687,(R u112 Z2358 112)⟩,⟨⟨Z473,Z3578,Z473,Z473⟩,⟨Z1322,Z4151,Z1322,Z1322⟩,Z1834,(R u121 Z2525 121)⟩,⟨⟨Z625,Z3860,Z625,Z625⟩,Z1422,Z2064,(R Z2698 u120 120)⟩,⟨⟨Z847,(R Z3970 u53 53),Z847,Z847⟩,Z1525,Z2223,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3341,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1216,(R Z4084 u51 51),Z1216,Z1216⟩,Z1724,(R (R (R (R Z2406 u15 15) u39 39) u48 48) u63 63)⟩,⟨⟨Z521,Z3635,Z521,Z521⟩,Z1365,Z1879,Z2565⟩,⟨⟨(R u70 Z667 70),Z3898,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,(R u121 Z2109 121),(R u56 Z2768 56)⟩,⟨⟨Z884,(R Z4006 u53 53),Z884,Z884⟩,Z1576,(R u112 Z2255 112),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3184,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z977 u24 24),Z4033,(R Z977 u24 24),(R Z977 u24 24)⟩,Z1623,Z2301⟩,⟨⟨(R u65 Z409 65),Z3436,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1269,(R Z4108 u53 53),Z1269,Z1269⟩,Z1778,(R u112 Z2465 112)⟩,⟨⟨Z558,Z3721,Z558,Z558⟩,Z1389,(R u6 Z1924 6),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,Z1487,Z2158,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3264,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z4051,Z1003,Z1003⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z451,Z3514,Z451,Z451⟩,⟨Z1301,Z4129,Z1301,Z1301⟩,Z1820,(R u112 Z2483 112)⟩,⟨⟨Z590,Z3783,Z590,Z590⟩,Z1410,(R u71 Z1997 71),Z2676⟩,⟨⟨(R u1 Z802 1),Z3944,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,Z2200,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3317,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z4070,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,Z2362⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R Z1345 u31 31),(R Z4156 u51 51),(R Z1345 u31 31),(R Z1345 u31 31)⟩,Z1838,(R u121 Z2532 121)⟩,⟨⟨Z633,Z3864,Z633,Z633⟩,Z1426,(R u57 Z2074 57),Z2736⟩,⟨⟨Z858,Z3980,Z858,Z858⟩,Z1530,Z2231,Z3057⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u57 Z1226 57),(R Z4089 u63 63),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1731,(R u112 Z2412 112)⟩,⟨⟨Z527,Z3651,Z527,Z527⟩,(R Z1373 u123 123),Z1886,Z2570⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2126,Z2784⟩,⟨⟨Z894,Z4015,Z894,Z894⟩,(R Z1585 u87 87),Z2259,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,Z4037,Z984,Z984⟩,Z1630,Z2307⟩,⟨⟨Z421,Z3443,Z421,Z421⟩,⟨Z1280,Z4113,Z1280,Z1280⟩,Z1786,(R u112 Z2469 112)⟩,⟨⟨Z563,Z3735,Z563,Z563⟩,Z1393,(R u70 Z1940 70),Z2647⟩,⟨⟨Z768,Z3926,Z768,Z768⟩,Z1492,(R Z2166 u122 122),(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u56 Z3282 56),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4056,Z1048,Z1048⟩,(R u65 Z1670 65),Z2337⟩,⟨⟨Z459,Z3566,Z459,Z459⟩,⟨Z1309,(R Z4134 u51 51),Z1309,Z1309⟩,Z1825,(R u112 Z2487 112)⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,Z1414,Z2011,Z2683⟩,⟨⟨(R u65 Z828 65),Z3952,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2209,(R u57 Z2949 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3321,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1100 70),Z4075,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,(R u112 Z2367 112)⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,⟨Z1349,(R (R Z4161 u53 53) u63 63),Z1349,Z1349⟩,Z1846,Z2547⟩,⟨⟨(R u6 Z644 6),Z3873,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1449 u21 21) u31 31),(R u121 Z2093 121),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z868,Z3988,Z868,Z868⟩,Z1561,Z2238,Z3074⟩⟩,⟨⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u57 Z1234 57),Z4093,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1742,(R u112 Z2416 112)⟩,⟨⟨Z533,Z3661,Z533,Z533⟩,Z1377,Z1895,Z2583⟩,⟨⟨Z682,Z3908,Z682,Z682⟩,Z1475,Z2139,Z2788⟩,⟨⟨Z928,Z4019,Z928,Z928⟩,(R (R Z1609 u24 24) u31 31),Z2263,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨Z990,(R Z4042 u51 51),Z990,Z990⟩,Z1634,Z2317⟩,⟨⟨Z433,Z3471,Z433,Z433⟩,⟨Z1291,(R Z4118 u53 53),Z1291,Z1291⟩,Z1796,(R u112 Z2475 112)⟩,⟨⟨Z569,Z3756,Z569,Z569⟩,Z1402,(R u70 Z1947 70),Z2661⟩,⟨⟨(R u112 Z775 112),(R Z3930 u53 53),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1497,Z2170,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R u112 Z3296 112),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R Z1056 u69 69) u87 87),Z4061,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,(R u65 Z1679 65),(R Z2351 u48 48)⟩,⟨⟨Z468,Z3572,Z468,Z468⟩,⟨(R Z1318 u122 122),(R Z4139 u63 63),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1829,(R u121 Z2516 121)⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,Z1418,(R u112 Z2039 112),Z2693⟩,⟨⟨(R u65 Z835 65),Z3960,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1519,(R Z2219 u123 123),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3333,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1200,Z4079,Z1200,Z1200⟩,Z1716,Z2372⟩,⟨⟨Z512,Z3617,Z512,Z512⟩,Z1356,Z1850,Z2557⟩,⟨⟨(R u6 Z651 6),Z3877,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1453 u21 21),(R u121 Z2102 121),(R u56 Z2764 56)⟩,⟨⟨Z876,Z3996,Z876,Z876⟩,Z1567,Z2251,Z3078⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3408,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u121 Z1251 121),Z4099,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1746,Z2422⟩,⟨⟨Z550,Z3708,Z550,Z550⟩,Z1381,(R Z1903 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3912,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1479 u125 125),Z2143,(R Z2801 u120 120)⟩,⟨⟨(R Z947 u87 87),Z4023,(R Z947 u87 87),(R Z947 u87 87)⟩,(R Z1613 u24 24),(R u112 Z2267 112),Z3166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3181,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z973 u19 19) u24 24),Z4030,(R (R Z973 u19 19) u24 24),(R (R Z973 u19 19) u24 24)⟩,Z1620,Z2280⟩,⟨⟨(R u65 Z403 65),Z3432,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u121 Z1260 121),Z4104,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1774,(R u112 Z2462 112)⟩,⟨⟨Z555,Z3716,Z555,Z555⟩,Z1386,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1484,Z2152,(R u56 (R Z2885 u24 24) 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4048,Z1000,Z1000⟩,Z1639,(R Z2326 u125 125)⟩,⟨⟨Z443,Z3509,Z443,Z443⟩,⟨Z1296,Z4125,Z1296,Z1296⟩,Z1812,(R u112 Z2480 112)⟩,⟨⟨Z578,Z3778,Z578,Z578⟩,Z1407,(R u71 Z1988 71),(R u56 Z2666 56)⟩,⟨⟨Z786,(R Z3937 u63 63),Z786,Z786⟩,Z1506,Z2196,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u112 Z3306 112),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1086 70),Z4066,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R u112 Z2359 112)⟩,⟨⟨Z474,Z3579,Z474,Z474⟩,⟨Z1332,(R Z4152 u63 63),Z1332,Z1332⟩,Z1835,(R u121 Z2528 121)⟩,⟨⟨(R Z627 u69 69),Z3861,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1423,(R u57 Z2067 57),(R Z2699 u120 120)⟩,⟨⟨Z849,Z3974,Z849,Z849⟩,Z1526,Z2225,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3351,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u57 Z1220 57),(R Z4085 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1725,(R u112 Z2409 112)⟩,⟨⟨Z522,Z3641,Z522,Z522⟩,(R Z1370 u123 123),Z1880,Z2566⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,Z2112,Z2770⟩,⟨⟨Z886,Z4010,Z886,Z886⟩,Z1579,(R u112 Z2256 112),(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z4034,Z979,Z979⟩,Z1625,Z2303⟩,⟨⟨(R u65 Z411 65),Z3437,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1274,Z4110,Z1274,Z1274⟩,Z1780,(R u112 Z2466 112)⟩,⟨⟨Z559,Z3722,Z559,Z559⟩,Z1390,(R u6 Z1925 6),(R Z2644 u123 123)⟩,⟨⟨Z751,Z3921,Z751,Z751⟩,Z1488,Z2161,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z3275 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4052,Z1035,Z1035⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨Z453,Z3515,Z453,Z453⟩,⟨Z1303,Z4130,Z1303,Z1303⟩,Z1821,(R u112 Z2484 112)⟩,⟨⟨Z599,Z3816,Z599,Z599⟩,Z1411,(R u71 Z1999 71),Z2677⟩,⟨⟨(R u65 Z821 65),Z3946,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,Z2201,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3318,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),(R Z4071 u51 51),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,Z2363⟩,⟨⟨(R (R Z500 u3 3) u15 15),Z3593,(R (R Z500 u3 3) u15 15),(R (R Z500 u3 3) u15 15)⟩,⟨(R Z1346 u19 19),(R (R Z4157 u51 51) u63 63),(R Z1346 u19 19),(R Z1346 u19 19)⟩,Z1839,Z2537⟩,⟨⟨(R u6 Z638 6),Z3865,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1427,(R u57 Z2076 57),Z2745⟩,⟨⟨Z860,Z3982,Z860,Z860⟩,Z1531,Z2232,Z3058⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u57 Z1229 57),Z4090,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1733,(R u112 Z2413 112)⟩,⟨⟨Z528,Z3653,Z528,Z528⟩,(R Z1374 u123 123),Z1889,Z2573⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2130,Z2785⟩,⟨⟨Z896,Z4016,Z896,Z896⟩,(R Z1586 u87 87),(R u112 Z2260 112),(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3205 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4038,Z985,Z985⟩,Z1631,Z2311⟩,⟨⟨Z424,Z3446,Z424,Z424⟩,⟨Z1283,Z4114,Z1283,Z1283⟩,Z1789,(R u112 Z2470 112)⟩,⟨⟨Z564,Z3746,Z564,Z564⟩,Z1394,(R u70 Z1941 70),(R u56 Z2658 56)⟩,⟨⟨(R u112 Z769 112),(R Z3927 u51 51),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1493,(R Z2167 u122 122),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z141,Z3291,Z141,Z141⟩,⟨(R (R Z1051 u69 69) u87 87),(R Z4057 u51 51),(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,(R u65 Z1673 65),Z2339⟩,⟨⟨Z460,Z3568,Z460,Z460⟩,⟨Z1312,(R Z4135 u53 53),Z1312,Z1312⟩,Z1826,Z2488⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,Z1415,(R u56 Z2023 56),Z2687⟩,⟨⟨(R u65 Z830 65),Z3954,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,Z2211,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3323,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1102 70),(R Z4076 u63 63),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,(R u112 Z2368 112)⟩,⟨⟨Z506,Z3614,Z506,Z506⟩,⟨Z1350,Z4165,Z1350,Z1350⟩,Z1847,Z2548⟩,⟨⟨(R u6 Z647 6),Z3874,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u21 21) u31 31),(R u121 Z2096 121),(R Z2751 u125 125)⟩,⟨⟨Z870,Z3990,Z870,Z870⟩,Z1563,Z2239,Z3075⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u57 Z1235 57),Z4095,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1743,(R u112 Z2418 112)⟩,⟨⟨Z534,Z3670,Z534,Z534⟩,Z1378,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u71 Z714 71),Z3909,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1476 u125 125),Z2140,Z2796⟩,⟨⟨Z933,Z4020,Z933,Z933⟩,(R Z1610 u31 31),Z2264,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z992,(R Z4043 u53 53),Z992,Z992⟩,Z1635,Z2320⟩,⟨⟨Z434,Z3472,Z434,Z434⟩,⟨Z1292,Z4120,Z1292,Z1292⟩,Z1797,(R u112 Z2476 112)⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,Z1403,(R u70 Z1949 70),Z2662⟩,⟨⟨Z777,Z3933,Z777,Z777⟩,Z1499,Z2191,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z187,Z3297,Z187,Z187⟩,⟨Z1057,(R Z4062 u63 63),Z1057,Z1057⟩,(R u65 Z1681 65),(R Z2353 u48 48)⟩,⟨⟨Z469,Z3574,Z469,Z469⟩,⟨(R Z1319 u122 122),(R Z4147 u51 51),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1830,(R u121 Z2519 121)⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,Z1419,(R u112 Z2042 112),(R Z2694 u120 120)⟩,⟨⟨(R u65 Z837 65),Z3962,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,(R Z2220 u123 123),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3335,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1212 u87 87) u120 120),Z4080,(R (R Z1212 u87 87) u120 120),(R (R Z1212 u87 87) u120 120)⟩,Z1720,Z2374⟩,⟨⟨Z513,Z3619,Z513,Z513⟩,Z1359,Z1851,Z2562⟩,⟨⟨(R u6 Z653 6),Z3879,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1454 u21 21) u31 31),(R u121 Z2104 121),(R u56 Z2765 56)⟩,⟨⟨Z878,Z3998,Z878,Z878⟩,Z1570,Z2252,Z3095⟩⟩,⟨⟨⟨Z391,Z3413,Z391,Z391⟩,⟨(R u121 Z1252 121),Z4100,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1748,Z2424⟩,⟨⟨Z551,Z3710,Z551,Z551⟩,Z1382,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3913,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1480 u125 125),Z2145,(R Z2802 u120 120)⟩,⟨⟨(R Z949 u87 87),Z4025,(R Z949 u87 87),(R Z949 u87 87)⟩,Z1614,(R u112 Z2268 112),Z3168⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
