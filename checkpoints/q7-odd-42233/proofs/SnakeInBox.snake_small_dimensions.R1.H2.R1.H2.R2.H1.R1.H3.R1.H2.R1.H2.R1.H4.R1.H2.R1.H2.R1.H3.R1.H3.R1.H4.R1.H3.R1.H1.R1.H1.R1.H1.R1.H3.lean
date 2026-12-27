import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1830818 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359035) (lf 286739) (lf 286739)) (lf 11879686309) (lf 1663051) (lf 132506789159081)) (node (node (lf 118209782210711) (lf 3441009) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674337337364) (lf 62128917192781) (lf 132507192058031)) (node (node (lf 4228112411) (lf 1523770) (lf 4228112411) (lf 4228112411)) (lf 103916332482716) (lf 122610379350171) (lf 140753059381432)) (node (lf 127004935774371) (lf 9445602263833815416992) (lf 106390194929469984315408416) (lf 3326211))) (node (node (node (lf 630813) (lf 3162439) (lf 630813) (lf 630813)) (lf 7449600047) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 5839151171) (lf 1974385)) (node (node (lf 1318945) (lf 139650862661696) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 123709890977997) (lf 1711434935858593852)) (node (lf 89464347826477860678582308) (lf 112713432342723) (lf 811075) (lf 3244303))) (node (node (node (lf 5570207763) (lf 3490135) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 14832771277) (lf 7584194637)) (node (node (lf 102815008776339) (lf 117657945423896) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 122609976533143) (lf 9445818464107210014928)) (node (node (lf 6644080675) (lf 126458199326806) (lf 6644080675) (lf 6644080675)) (lf 140200551866543) (lf 69825364451359) (lf 140754603065566)) (node (lf 8560118009301034123400) (lf 118211393167559) (lf 108203214782563847118798918) (lf 3195163))) (node (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (lf 1080969475564880044) (lf 14027448523) (lf 62129856897103)) (node (node (lf 10805813403) (lf 128654135607336) (lf 10805813403) (lf 10805813403)) (lf 4362575931) (lf 123709622395033) (lf 13651140118577370775602)) (node (node (lf 368677) (lf 139653681234026) (lf 368677) (lf 368677)) (lf 96718788228420168508112928) (lf 140202699612319) (lf 17249067249)) (node (lf 129205167022243) (lf 99135754527527676485877768) (lf 7047274569) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 963870386419859607) (lf 3391859) (lf 963870386419859607) (lf 963870386419859607)) (lf 93696104730989123407855638) (lf 132505178595533) (lf 131407411994831)) (node (node (lf 6375858207) (lf 126456320278586) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 122060556427418) (lf 1007675)) (node (lf 100617059360931) (lf 5033746499) (lf 123709890961569) (lf 3482023))) (node (node (node (lf 1679517) (lf 3408201) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 5167996997) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362543129) (lf 12470404365078690807826) (lf 62129454063665)) (node (node (lf 53330676293661) (lf 128656283091016) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 1826911) (lf 70927023726655)) (node (lf 97318121824421) (lf 13691846853) (lf 6913024035) (lf 3178773))) (node (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (lf 11216124835161333678124) (lf 15906611405) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 128653061865496) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 9445818464106941382832)) (node (node (lf 87650737709102135901454371) (lf 123159932829786) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 7084410014100092207262) (lf 123710025195727) (lf 140203706269886)) (node (lf 58827831894059) (lf 127007486173379) (lf 108203214782563297027211302) (lf 3211553))) (node (node (node (lf 10256632915856673923090) (lf 3408231) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 417827) (lf 13893198023) (lf 69826438324327)) (node (node (lf 10805813397) (lf 105565330604086) (lf 10805813397) (lf 10805813397)) (lf 4094124077) (lf 1794139) (lf 7986798679)) (node (lf 11544101029) (lf 141300197744825) (lf 9371954918371161129118) (lf 141304358772929)) (node (lf 1053944579064422562) (lf 114912455614601) (lf 57731273269289) (lf 3375413)))) (node (node (node (node (lf 40134926082057) (lf 3440961) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 129206509478091) (lf 109412288176133265261609034)) (node (node (lf 13745439023113) (lf 3539315) (lf 13745439023113) (lf 13745439023113)) (lf 104465954168982) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 1810525) (lf 8255266907)) (node (lf 819750800968704162) (lf 13624713411) (lf 9445746397716005191888) (lf 3178765))) (node (node (node (lf 148439304618014) (lf 3457357) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 7315497029) (lf 62129722712109)) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (lf 12953526455) (lf 103367511432038939215151174) (lf 111225898279995991998988336)) (node (node (lf 123705863954585) (lf 1785946) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372719) (lf 53332690034719) (lf 115457138711704186634616894)) (node (lf 128104984289447) (lf 56630687899719) (lf 1603340847951921220) (lf 3162391))) (node (node (node (lf 1946329107) (lf 3375457) (lf 1946329107) (lf 1946329107)) (lf 132503030849705) (lf 5436465223) (lf 130307833036972)) (node (node (lf 1946378261) (lf 102265856147496) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 48934106505241) (lf 974931)) (node (node (lf 93469629776035) (lf 126458870415456) (lf 93469629776035) (lf 93469629776035)) (lf 9371806279240076607646) (lf 140202833862871) (lf 8658083905)) (node (lf 10994736881380318609451) (lf 1035941177416278210) (lf 131407143297191) (lf 3227943))) (node (node (node (lf 100615582834835) (lf 3539303) (lf 100615582834835) (lf 100615582834835)) (lf 3691405331) (lf 16040714439) (lf 69826438291503)) (node (node (lf 14832345237) (lf 119858981978166) (lf 14832345237) (lf 14832345237)) (lf 532541) (lf 51133398278171) (lf 2105561)) (node (lf 56628003282983) (lf 106115557105825) (lf 53332690051161) (lf 141303419248833)) (node (lf 3288703013) (lf 128107668906181) (lf 62129453998121) (lf 3506485)))) (node (node (node (node (lf 11275534473) (lf 3195205) (lf 11275534473) (lf 11275534473)) (lf 4228243499) (lf 120410416439491) (lf 109412288167125515646877738)) (node (node (lf 101715094462601) (lf 3219847) (lf 101715094462601) (lf 101715094462601)) (lf 1515577) (lf 1080978823360118984) (lf 8855513644349823500462)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (lf 34638576148511) (lf 6241869853) (lf 1711438235333132380)) (node (lf 1035927981531652258) (lf 42336097181763) (lf 9445746397715736690848) (lf 3293453))) (node (node (node (lf 13825851550) (lf 3359063) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 13758980293) (lf 7315742765)) (node (node (lf 87421711769747) (lf 100065759117336) (lf 87421711769747) (lf 87421711769747)) (lf 12953526441) (lf 103367511432038389123694614) (lf 141303419363505)) (node (node (lf 864779649745649816) (lf 1966192) (lf 864779649745649816) (lf 864779649745649816)) (lf 140200686117023) (lf 69825498701903) (lf 141304358887647)) (node (lf 6789194545579406164104) (lf 12027736546106405347394) (lf 1603340847951675428) (lf 3408153))) (node (node (node (lf 10470203538) (lf 3490145) (lf 10470203538) (lf 10470203538)) (lf 132504104607917) (lf 7449731147) (lf 69826572574827)) (node (node (lf 6241394717) (lf 117659019165736) (lf 6241394717) (lf 6241394717)) (lf 103366643761306) (lf 123709622509721) (lf 1007667)) (node (node (lf 303139) (lf 128658296356966) (lf 303139) (lf 303139)) (lf 96718788228421268288241712) (lf 122610245099727) (lf 8657969249)) (node (lf 129205167038635) (lf 44535120453701) (lf 1071984270166769830) (lf 3522857))) (node (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (lf 1387141674337452068) (lf 53331750412361) (lf 132507192090831)) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 104576584825608357357895706) (lf 1777849)) (node (lf 10846928735012546469922) (lf 9445602264933595545776) (lf 106390194929471084095537232) (lf 3195139)) (node (lf 11879686315) (lf 8560226109437932765320) (lf 15638257833) (lf 3424567))))) (node (node (node (node (node (lf 548883) (lf 3391803) (lf 548883) (lf 548883)) (lf 12685025453) (lf 58829040083011) (lf 15638012073)) (node (node (lf 819742003801809042) (lf 3457393) (lf 819742003801809042) (lf 819742003801809042)) (lf 1499191) (lf 62128917192777) (lf 140203907735759)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 105565801250972) (lf 121510733373595) (lf 1040507)) (node (lf 100617059377319) (lf 4765294659) (lf 141302345490653) (lf 3350935))) (node (node (node (lf 630829) (lf 3211591) (lf 630829) (lf 630829)) (lf 11879702699) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953558553) (lf 5839151123) (lf 62129856946257)) (node (node (lf 35736342749209) (lf 1638472) (lf 35736342749209) (lf 35736342749209)) (lf 69823216672799) (lf 123709890977949) (lf 1711438234393477180)) (node (lf 89464347790445215167578120) (lf 112163609419970) (lf 811043) (lf 3260687))) (node (node (node (lf 1812127763) (lf 3539287) (lf 1812127763) (lf 1812127763)) (lf 62126769446953) (lf 15906513101) (lf 7584194605)) (node (node (lf 120407194820755) (lf 119856968712216) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 122060287959238) (lf 9445818464107210014896)) (node (node (lf 2886000675) (lf 128657222615126) (lf 2886000675) (lf 2886000675)) (lf 140200551866527) (lf 69825364418639) (lf 140754603065534)) (node (lf 8560118009301034107016) (lf 127007486189767) (lf 108203214782563847118798886) (lf 3244315))) (node (node (node (lf 47832447000599) (lf 3457381) (lf 47832447000599) (lf 47832447000599)) (lf 1080969475564880040) (lf 14027448519) (lf 62129856897071)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 4094124077) (lf 15101272217) (lf 8523800679)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 106115691421873) (lf 140202699579599) (lf 17249067233)) (node (lf 837765199746654370) (lf 128106595147973) (lf 7047274537) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 12175256455500821782594) (lf 61030076801099)) (node (node (lf 963870386419851410) (lf 3424627) (lf 963870386419851410) (lf 963870386419851410)) (lf 93696104703966975552176150) (lf 123709085573321) (lf 131407411994799)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 69823350956091) (lf 999920078253801626) (lf 8523833451)) (node (lf 127005338427555) (lf 5570617411) (lf 141302345474209) (lf 3547567))) (node (node (node (lf 1679533) (lf 3424585) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 5436448837) (lf 1941613)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 3825541145) (lf 1761367) (lf 111225898279995991999184976)) (node (node (lf 53330676293657) (lf 131954818023496) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405487) (lf 53332690034775) (lf 69826438225983)) (node (lf 101716168335525) (lf 1630279) (lf 7181459523) (lf 3195157))) (node (node (node (lf 84672462880915) (lf 3490139) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783085) (lf 8707854109071898132676) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 131951596797976) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 1777753) (lf 9445818463007429755056)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 9371810785588751548590) (lf 140202833862875) (lf 2105473)) (node (lf 58827831861283) (lf 127008023044291) (lf 131407277777095) (lf 3277089))) (node (node (node (lf 10256777031044749778962) (lf 3424615) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 417811) (lf 14966972619) (lf 61030076833871)) (node (node (lf 12684894365) (lf 109963377180726) (lf 12684894365) (lf 12684894365)) (lf 4094124061) (lf 52233044189267) (lf 7986798647)) (node (lf 1368103) (lf 106115691323553) (lf 9371954918370892693662) (lf 17248952545)) (node (lf 1417261) (lf 128107668906183) (lf 7584161865) (lf 3391797)))) (node (node (node (node (lf 145138219417609) (lf 3522881) (lf 145138219417609) (lf 145138219417609)) (lf 4228259887) (lf 120410282221763) (lf 109412288176133265261609002)) (node (node (lf 84628054252200188107210772) (lf 3252619) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101167352037526) (lf 132506252353741) (lf 140203773452463)) (node (node (lf 10671579287) (lf 1572928) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 6510321755) (lf 8255266875)) (node (lf 1035923583082487970) (lf 13624729795) (lf 8302034753247350751392) (lf 3195149))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 7315628109) (lf 893035)) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (lf 12416639145) (lf 103367511432038939215151126) (lf 111225898279995991730552880)) (node (node (lf 123708011454623) (lf 1835104) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 53332690001999) (lf 115457138711704186097745982)) (node (lf 101716705222821) (lf 56630687883331) (lf 1603340847951921188) (lf 3211543))) (node (node (node (lf 1946361877) (lf 3408225) (lf 1946361877) (lf 1946361877)) (lf 132504104607919) (lf 6376005711) (lf 131957301805228)) (node (node (lf 6241361947) (lf 105564391079976) (lf 6241361947) (lf 6241361947)) (lf 104466222637226) (lf 53332287234073) (lf 974899)) (node (node (lf 1351717) (lf 128657893703776) (lf 1351717) (lf 1351717)) (lf 1581121) (lf 123710025162911) (lf 70927023743073)) (node (lf 102816082665643) (lf 1035945575865450695) (lf 130857454854342) (lf 3375401))) (node (node (node (lf 118207768879251) (lf 3359083) (lf 118207768879251) (lf 118207768879251)) (lf 3825623077) (lf 16040845519) (lf 110620845065368920025317422)) (node (node (lf 14832607389) (lf 123157516910646) (lf 14832607389) (lf 14832607389)) (lf 4362575917) (lf 52232909905995) (lf 2105529)) (node (lf 56628540153895) (lf 141300197728433) (lf 53332690051153) (lf 1157564758318907584)) (node (lf 4094042157) (lf 128107132035209) (lf 16175145191) (lf 3522869)))) (node (node (node (node (lf 13423018121) (lf 3227973) (lf 13423018121) (lf 13423018121)) (lf 7449468971) (lf 129206509461699) (lf 131407546245323)) (node (node (lf 101715094446217) (lf 3375485) (lf 101715094446217) (lf 101715094446217)) (lf 4362543159) (lf 1080987069898670284) (lf 9372026984762365821102)) (node (node (lf 14966579351) (lf 126456722931776) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 6510321741) (lf 1711438235333132348)) (node (lf 1384489) (lf 4899512387) (lf 9445746396616225063072) (lf 3326221))) (node (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 14832738507) (lf 925805)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 122610110881991) (lf 141303419347153)) (node (node (lf 1008894837821505688) (lf 2080894) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105015911309487) (lf 69825498701855) (lf 141304358887615)) (node (lf 8560118009301034123428) (lf 113812943986883) (lf 1892455) (lf 3424537))) (node (node (node (lf 10470228117) (lf 3514795) (lf 10470228117) (lf 10470228117)) (lf 132504104607913) (lf 6375989319) (lf 62129856929871)) (node (node (lf 4093878293) (lf 119858042454056) (lf 4093878293) (lf 4093878293)) (lf 104466155389082) (lf 14564384969) (lf 811091)) (node (node (lf 3020234789) (lf 131956831289446) (lf 3020234789) (lf 3020234789)) (lf 96718788228421268288241696) (lf 140202699612375) (lf 8657969217)) (node (lf 102816082649251) (lf 48933703852101) (lf 130857387475110) (lf 3162411))) (node (node (node (lf 100615985488019) (lf 3309935) (lf 100615985488019) (lf 100615985488019)) (lf 1387141674337452052) (lf 62128917192783) (lf 132507192090799)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 104576584816600607743361050) (lf 17248887001)) (node (lf 10847144912193109418018) (lf 9445602264933595545760) (lf 106390194929471084095537184) (lf 3219847)) (node (lf 11611234469) (lf 8560262138234951729288) (lf 128108608430249) (lf 3473719))))) (node (node (node (node (node (lf 141841429446674) (lf 3440955) (lf 141841429446674) (lf 141841429446674)) (lf 15906250925) (lf 58829979623499) (lf 1080992019110232232)) (node (node (lf 963857191877664914) (lf 3482023) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307581975) (lf 12396644407632502292552) (lf 140203907735727)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 122610245001371) (lf 1007723)) (node (lf 127005338443943) (lf 5033730115) (lf 123710025212065) (lf 3416479))) (node (node (node (lf 147339658756124) (lf 3227975) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 1053962173398212802) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 3506557) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772715033) (lf 6107586627) (lf 62129856913489)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 96111964126363120197550110) (lf 121510666272924) (lf 2089087)) (node (lf 89464347826474012186542088) (lf 13423386818) (lf 7181492323) (lf 3293455))) (node (node (node (lf 10134659219) (lf 3211609) (lf 10134659219) (lf 10134659219)) (lf 11215908654132681343016) (lf 14832738501) (lf 893005)) (node (node (lf 120409073901723) (lf 123155503644696) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 122060287959190) (lf 8892402629997261095088)) (node (node (lf 3422871587) (lf 131955757547606) (lf 3422871587) (lf 3422871587)) (lf 140200551833775) (lf 69825364418591) (lf 140754602934462)) (node (lf 1400875) (lf 127008023060679) (lf 108203214755541699262988326) (lf 3277083))) (node (node (node (lf 47832446984211) (lf 3539301) (lf 47832446984211) (lf 47832446984211)) (lf 450611) (lf 14966989007) (lf 69826572574799)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 4094124061) (lf 14564270233) (lf 8523800663)) (node (lf 11275640994) (lf 106115691389105) (lf 140202699579551) (lf 17249067201)) (node (lf 1053937981860438178) (lf 110514274869385) (lf 62129454243913) (lf 3244337)))) (node (node (node (node (lf 13020446866) (lf 3375425) (lf 13020446866) (lf 13020446866)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 61030076801067)) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (lf 93696104730988573316399126) (lf 132506252353743) (lf 140203773485263)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 120960977551514) (lf 8523833435)) (node (lf 127005875298467) (lf 6644392003) (lf 123709622460577) (lf 3383707))) (node (node (node (lf 13691617436) (lf 3162443) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 6241787981) (lf 7584194667)) (node (node (lf 50029725442067) (lf 3408255) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719529) (lf 52232641470535) (lf 111225898279995991999184944)) (node (node (lf 10625612834976808796184) (lf 139651399532616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115691405471) (lf 53332690034767) (lf 115457138711704186634747998)) (node (lf 101716705222823) (lf 47833655337027) (lf 7181459491) (lf 3227925))) (node (node (node (lf 1220629) (lf 3277149) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 1695823) (lf 131957302051020)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 53332287348809) (lf 1007735)) (node (node (lf 11476967587) (lf 131956025983066) (lf 11476967587) (lf 11476967587)) (lf 9371810785588751548574) (lf 123710025195679) (lf 8658083953)) (node (lf 10994520702001000833058) (lf 127008023109831) (lf 131407277777063) (lf 3391779))) (node (node (node (lf 10256777044239291965458) (lf 3457383) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959873587) (lf 16040714443) (lf 69826438324303)) (node (node (lf 14832378013) (lf 1490998) (lf 14832378013) (lf 14832378013)) (lf 4362575917) (lf 52233044189259) (lf 7986667575)) (node (lf 30239321546787) (lf 106115557171377) (lf 9371950412022486253726) (lf 17248952513)) (node (lf 3288703019) (lf 119310502125705) (lf 7584161833) (lf 3424565)))) (node (node (node (node (lf 145140367032329) (lf 3547567) (lf 145140367032329) (lf 145140367032329)) (lf 7449485359) (lf 129206375243971) (lf 109411845445267746617638954)) (node (node (lf 84628054252200188107210760) (lf 3449251) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 855785096552431766) (lf 132506252353737) (lf 9372026984762366017742)) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (lf 69823350956063) (lf 53332555816989) (lf 8255135803)) (node (lf 1035927981128999074) (lf 111063963566275) (lf 9445746397716005191840) (lf 3244301))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 100344827939109294114947140) (lf 7315742765)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416639129) (lf 103367511405016791359471638) (lf 111225898279994892218925104)) (node (node (lf 123708011454621) (lf 1884262) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 69825498701911) (lf 115457138711701987074490430)) (node (lf 101716705222793) (lf 56630687948871) (lf 1603338648525766692) (lf 3277079))) (node (node (node (lf 1243008891927830546) (lf 3440993) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 106114751766697) (lf 7449747535) (lf 1957999)) (node (node (lf 2214830101) (lf 109962437656616) (lf 2214830101) (lf 2214830101)) (lf 104466222637210) (lf 1549287205854838808) (lf 1007715)) (node (node (lf 2751766563) (lf 131956428636256) (lf 2751766563) (lf 2751766563)) (lf 35738356228129) (lf 140202833862863) (lf 70927023743041)) (node (lf 102815948431523) (lf 1035945575865442498) (lf 130857454854310) (lf 3408169))) (node (node (node (lf 100615985504407) (lf 3391851) (lf 100615985504407) (lf 100615985504407)) (lf 4094058533) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 499757) (lf 104576584825608357357961290) (lf 1908953)) (node (lf 56628540137507) (lf 141300197630113) (lf 53332690051105) (lf 3162371)) (node (lf 7315267629) (lf 8560262142083443769540) (lf 132506789404841) (lf 3359031)))) (node (node (node (node (lf 13423149193) (lf 3293509) (lf 13423149193) (lf 13423149193)) (lf 4228243495) (lf 129207314800843) (lf 131407546245291)) (node (node (lf 101715631349897) (lf 3391869) (lf 101715631349897) (lf 101715631349897)) (lf 3825655849) (lf 1080987069898670280) (lf 9372026984762097385646)) (node (node (lf 14966841503) (lf 128655746220096) (lf 14966841503) (lf 14966841503)) (lf 69823216705583) (lf 6510321693) (lf 1711438235333001276)) (node (lf 26940786663461) (lf 5167980613) (lf 843875) (lf 3162383))) (node (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 15906480331) (lf 7584194637)) (node (node (lf 120407060603027) (lf 109961363914776) (lf 120407060603027) (lf 120407060603027)) (lf 12416524441) (lf 122610110881943) (lf 141303419314385)) (node (node (lf 1008911880453079196) (lf 119861129461846) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 105015911309471) (lf 69825364451415) (lf 141304358756543)) (node (lf 8560081976655523119240) (lf 118210990497987) (lf 61029808365639) (lf 3490073))) (node (node (node (lf 1237015) (lf 3375461) (lf 1237015) (lf 1237015)) (lf 864788446912544936) (lf 7449731143) (lf 62129856929839)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 14564384921) (lf 811059)) (node (node (lf 3020234789) (lf 139653412798566) (lf 3020234789) (lf 3020234789)) (lf 96718788228421268288176160) (lf 122610245099679) (lf 8657838145)) (node (lf 129204361715875) (lf 44535120437257) (lf 1908841) (lf 3195179))) (node (node (node (lf 118208171532435) (lf 3375473) (lf 118208171532435) (lf 118208171532435)) (lf 1387139474911428628) (lf 53331750395977) (lf 140203907735783)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (lf 105565801365676) (lf 104576584825607806998102042) (lf 17248886969)) (node (lf 96218610196643) (lf 9445602264933595480224) (lf 106390194929471084095471648) (lf 3227907)) (node (lf 12684992683) (lf 8560262142083443769480) (lf 16175145161) (lf 3506487))))) (node (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 58829979639883) (lf 1925227)) (node (node (lf 963870386017198226) (lf 3359091) (lf 963870386017198226) (lf 963870386017198226)) (lf 93696104730989123407855654) (lf 12396716465226540220488) (lf 140203773485287)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 122060556427466) (lf 1007707)) (node (lf 127005875314855) (lf 5570601027) (lf 123710025113761) (lf 3449251))) (node (node (node (lf 1417373) (lf 3342663) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 5436448843) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362543145) (lf 6107586579) (lf 62129856716849)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 96114251527134608856825886) (lf 123160135041180) (lf 70927023726687)) (node (lf 89464347826477860678565896) (lf 13691822274) (lf 6913024067) (lf 3326223))) (node (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126824) (lf 15906480325) (lf 892973)) (node (node (lf 120409073868947) (lf 126454038577176) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 118761685827734) (lf 9445818464107209818288)) (node (node (lf 6644129827) (lf 139652339056726) (lf 6644129827) (lf 6644129827)) (lf 140200551833759) (lf 123710025195735) (lf 1153061708313116862)) (node (lf 58827831877675) (lf 118211393151171) (lf 108203214782563847118569510) (lf 3178785))) (node (node (node (lf 47832447049751) (lf 3359079) (lf 47832447049751) (lf 47832447049751)) (lf 483379) (lf 16040730831) (lf 69826572574767)) (node (node (lf 14832345243) (lf 102266795671606) (lf 14832345243) (lf 14832345243)) (lf 499771) (lf 1008925627905540248) (lf 8523800631)) (node (lf 11544076450) (lf 106115691389089) (lf 8265145767599913156766) (lf 141304358904001)) (node (lf 1053944579064430763) (lf 119311039013063) (lf 62129454243881) (lf 3309873)))) (node (node (node (node (lf 1122313) (lf 3408193) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 120410416455883) (lf 61030076604459)) (node (node (lf 18143619768341) (lf 3506547) (lf 18143619768341) (lf 18143619768341)) (lf 104465954168998) (lf 123709085556937) (lf 140203773485231)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 122060489179290) (lf 8523833403)) (node (lf 127005875364007) (lf 13356277955) (lf 141302345441441) (lf 3178761))) (node (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (lf 16040452267) (lf 6241755205) (lf 7584194667)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 52232641470487) (lf 111225344864161882050265136)) (node (node (lf 106113677910169) (lf 1753174) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117051) (lf 69825498701915) (lf 115457138711704186634747966)) (node (lf 97318121824393) (lf 56630151028807) (lf 7315677221) (lf 3277077))) (node (node (node (lf 1677893651) (lf 3318163) (lf 1677893651) (lf 1677893651)) (lf 106114751783081) (lf 5436465227) (lf 131957302050988)) (node (node (lf 2214830107) (lf 100066832859176) (lf 2214830107) (lf 2214830107)) (lf 103916399583387) (lf 53332287348761) (lf 974947)) (node (node (lf 11476983971) (lf 139652607492186) (lf 11476983971) (lf 11476983971)) (lf 9371810785588483047582) (lf 123710025162959) (lf 8658083937)) (node (lf 10994736874783114616866) (lf 963883583378350274) (lf 128108608413863) (lf 3211559))) (node (node (node (lf 87421443301523) (lf 3506535) (lf 87421443301523) (lf 87421443301523)) (lf 3691405347) (lf 14966972615) (lf 69826438291535)) (node (node (lf 12684861589) (lf 117659958689846) (lf 12684861589) (lf 12684861589)) (lf 4362575901) (lf 52233044189211) (lf 2105577)) (node (lf 56627600613411) (lf 141300197728441) (lf 1843297) (lf 17248821441)) (node (lf 7315234859) (lf 128107132035269) (lf 7047028777) (lf 3473717)))) (node (node (node (node (lf 110512261243017) (lf 3178821) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 129207314784459) (lf 109412288176133265261412394)) (node (node (lf 119307817394327) (lf 3187075) (lf 119307817394327) (lf 119307817394327)) (lf 104465886920854) (lf 1008921229322191048) (lf 9372026984762366017710)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (lf 34638576148527) (lf 6241869901) (lf 7315628093)) (node (lf 1035927981531660455) (lf 1613893) (lf 9445746397716005126304) (lf 3260685))) (node (node (node (lf 1695919) (lf 3342675) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 14027432139) (lf 7315742797)) (node (node (lf 10404368998033204142098) (lf 92369177608216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288604825) (lf 103367511432038939215052822) (lf 141303419363561)) (node (node (lf 123708011454617) (lf 1917034) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 53332690001951) (lf 115457101795695841518534718)) (node (lf 128104984289417) (lf 12027664488512367419458) (lf 1603340847549022244) (lf 3375385))) (node (node (node (lf 86321931657363) (lf 3473761) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 5302214727) (lf 62129856929895)) (node (node (lf 4093911069) (lf 1376296) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 15101272279) (lf 1007699)) (node (node (lf 3020202019) (lf 139653010145376) (lf 3020202019) (lf 3020202019)) (lf 35738356162593) (lf 140202833862815) (lf 70927023611969)) (node (lf 129204227498147) (lf 1646665) (lf 127558852591782) (lf 3424553))) (node (node (node (lf 118208171548823) (lf 3457387) (lf 118208171548823) (lf 118208171548823)) (lf 4093943829) (lf 1712209) (lf 140203907735787)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (lf 499741) (lf 104576584825608357357961242) (lf 1908921)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 53332555735073) (lf 3187075)) (node (lf 4094009381) (lf 7969930299079227113608) (lf 15638257865) (lf 3408183)))) (node (node (node (node (lf 368669) (lf 3342661) (lf 368669) (lf 368669)) (lf 7449468967) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655833) (lf 6107619411) (lf 9372022478413690945710)) (node (node (lf 8191210140627843104918) (lf 131954281152576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705567) (lf 12839366271999406604316) (lf 14020102023849020457020)) (node (lf 57728186064937) (lf 1459208065542299714) (lf 876643) (lf 3211535))) (node (node (node (lf 3422724115) (lf 3473751) (lf 3422724115) (lf 3422724115)) (lf 62125695672361) (lf 14027432133) (lf 7584194605)) (node (node (lf 120409073885339) (lf 1245208) (lf 120409073885339) (lf 120409073885339)) (lf 864792845495894168) (lf 119311441649815) (lf 132506789224625)) (node (node (lf 2617548835) (lf 123159664394326) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 69825364451407) (lf 140203773386943)) (node (lf 8560118005452542083208) (lf 127007083520195) (lf 61029808365607) (lf 3162395))) (node (node (node (lf 30238650343447) (lf 3391845) (lf 30238650343447) (lf 30238650343447)) (lf 1080961229026328744) (lf 7449862223) (lf 69826572574823)) (node (node (lf 6241624093) (lf 126455112319016) (lf 6241624093) (lf 6241624093)) (lf 4362575931) (lf 15101272265) (lf 679987)) (node (node (lf 335909) (lf 131957099724906) (lf 335909) (lf 335909)) (lf 96718788228421268019740704) (lf 140202699612367) (lf 70926084087873)) (node (lf 129205167055019) (lf 99135754527527676485877828) (lf 7584161895) (lf 3309867))) (node (node (node (lf 118209782145171) (lf 3408241) (lf 118209782145171) (lf 118209782145171)) (lf 1387141673934684180) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 105565801365660) (lf 122610379350219) (lf 17248755897)) (node (lf 100616656707747) (lf 9445602264933327044768) (lf 106390194929471083827036192) (lf 3293443)) (node (lf 15906218155) (lf 8560262142083443753096) (lf 16175145129) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p1830818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcce199807505212cf637585a50dc12cee48582e112392ce62218496966f1d745704b35854209b4183828696671bac476488991121b82598c68506821d0a597c5650ac600e2596c56500712cae19c803896530d1401c4b2784ce09944734b25866e00e2503ca070b852c8e01c89ab0aca1d1258ec15f163a2aba590c59d0b3e256258fc8970f392c764f1827896370e442114b198b82281e50385b095331b8454c84b0962f099c13c4ae98dd22ba258ac0a7015201140454b1391421c82588c265133d2c3e38286330e312c363818a8096171c0c38c4b098bbe16c2583c7590bd61c64582c96b0b652c0e44a886095e72bcc4584b0186222be61328ae105362be257fc7030c762874563871895fb0f844508afb912a20aa57cc8a115ef2a8c1444af5902a1ffa579c9a50b812a1e0048049150d2bc6385872e95df00241e5808309912bb615b837695d7012416a4ae989621704573c9a5107d2aa62668aa895cb2a843964ae38caa1882570c2f10e392b7e442888295bb2b2c2584adb86161cba56cc62d15af167c2d949a9851226a414347a18f4200c242cc85b10b12b56382862f0e312b4e00480c7150d2b464de8612959f04ac54a8acb0af52b3638482e70e3927e638489f8959720e44284ac9829e0792563c9d511352b1645387f304f12b0e3558ac191522afe455887c957b28e438e4abb94721cb255cc57b0e3a2ade4f88852956b195c559c5a50b812ac61328278955f057c4e94a8f8e162a3a0cec19d0d592ab6095857a955705cc2e14aa9890615e23c2c1730dc2170c3c28888954f0a1c552c8af154722543fc4aa1915e2a7e44a886a953b210442d87fc9537016c0254a999076227c4444a9782be0a0254ac6ed00c612ca549c2430d592a463ac8718951f19643964a338eae28ca546c2b305252a2e0c685da9513108c2834a878846143a409c8b506b61e2e3c58812950b108c2864a838cd21702540c5350e5929fe24187590d6925ae4b5886094fb1d7c24186b494f719a42e14a79873a16c253bc4a10ee929d6319872094e70c1c1444a718c661c6a537c12700a6024a3e7c0050f9e1de644c8778931b26340184a6d80c60a2a535c265051125be029827a90f70b7c1ad47918f2200923bbc96f0f251dd63bb87748ce70ec42584405806219cc3d2884f10f5071e0e381cb09ee13d405780b3081210144c34a6993c616ca399c75506161cca416c89710590bfe1c88439074d0bf617f802705f9299e0c381c094cb1a040c585d494c70ab41474a618e821d1419c89ce947f0f3451f4a45826616345224a5f810200e252ec5d30bae1a040c84a5b888a0e9a52bca570bd617b446a4a598d021b2252bc92b0bde238a52aca53124e17bc46f4a538bc2178c46a4a51821a04641be4a4f88da11843644a4d866a1d12525c4e10b3129261e185d2948f1a4401c4a458d92271634089c494871c345184a418d9608a43604a3f8cfe174a51ec31b142528ee38c8a3993c2226a51bc677136d28d641c87d2946714d4518c6e706221cc2517c9db096128b644a883c907322ac41c4a0793aa2172192c031064a20263d1887910111e9e1d885c088a7114c503478380621e0c3d34a2b85ce0b22514c6e30cde1cb2513c0c705b5289611782d28fb31e2c3ec47d7912a1f5a511c9e110b9288638e8a1f92d61fb250ec65f143716742e04a198b3a171250bc329052128560c385d4942714d437287309423158c507c6910e8128361e285d2941708c401c4a098fd6203a503c4550e591fae44f87ea940b151c2624a03913e217a500c9830fa527fe42d87bc901b1fd4455880c8f7f225c3df445f8e62117c39749fd806202dc3cf87c191321f024fdc25b06fd27e6170871c93ef1b843f488ab110d27d62ac841d0a1d27ce33e874293e3227c44e49ef93061fa23c2c78510d127b629484c493d7157426449e9883e143a3f9c78b0fe5279e15c825b03812796342803893c71e243f749e1915622a24efc55b09912776289871c8fa3224c3e84801858e1e363c6880093b720f444a88ae93b30f142eb4825912620924ebc26705ce09e24eac8ab10cd274e2ce85b293a3190432180248f0f099445488af0f1a1e1c3f4880d0ff209ec1ad808f0511083e10781cc939f11c44dc49cd8d2611c401c49cb83c218a24e4c59f0c5a184a4e3c1810bf2175a4e2c67f0071270e33a86289383167c3198610937f167c31989b50c2226f644d8873915621ca4ddc46d137308d401c49b78ec21d024dac2f10ea21c6a4d9c0bf018e03144d9800d03aa076c016840f007126ce05f80c50826106401681d3007126c621e850c935f0ad404249ad818a00e24d5c343068200e24d4c06700ca268a4d3c7fb134b221443649a382ea05dc4b8c971000926861a185650e91218e06385088f131e24431499f80c60a224cec173050d266e2398506933315844cbc55f007126160028161130926563118629041610f40164993882e00b24c8c68f131f1a3401c498d8f3e1dee012877b0f25262e32b85c28eeb1dd40024989883e189a4c3c005130b00943ba88970f21260e45587f4930310744bfc55f0a0d25f6373831b0e5d25ee31d897985e21c6a4bbc3c5098525d637485c092e710641ca497180621de444c879e92df1dec4b6c79f006125ae3c388a092d30e443104967875617124b2c079098d) (q (ReplayFast.packedGroup 6 0x25c47688210c060dd240dcb8700190dd612d893906ea08e43a586ed07ae066c3b2876f127624cc40d863b126a289445f80150aee19542ea4577961a2b04356401580c6133c381825b127208e4376819b02d6099414f828b0fee1fec00a889f110a227444187190aee1ad2512c01709ca029a428c7070feb144c38c47b784ca070c0e0815302d609e44f7828a802b018c29a87030dda1fd43ff88ab102a21443db88b50afe02545868b4b08f600543338a24973b20843018b9d05ba2e9a5d4c063117d2e9e04b88ed04ca1d2c37687650eda2e7c49d8939117e1c0c31d8063053e1c6c45088950fda1fe413c8ba58516054c0b581ba973b180c3b78b9f1715021e5d28373104212ac04b8aeb010e0dd400b84e5173a2c525d2c603012e23b441086ed09561d9449d805d0e96025c476876d12721c0c31d8b9f117e021c0448007021a0ddc16e82f904ca0a7c38d8167114206ec5d1c89502d61fe41454ba196ee22fc5cfc017038607040a58167040e07ec1694b5d8eda24e240dc65f0e961bb41a9876f12661c0c31d8b0d115e22b44588b5d112a227c442881b10c221ac44e88831126274c5af871b0d5a1f940bb81f704892e7608982d4973719542e94b998bae2dbe0b5828a904324bc4108935078a2dbc5cbc4db098d2dbe4978821126a20262fd83c509b6175c2e984c3030a2dba0bac6eb02ea16a42e143278cc2198c0188809064d2086497882110bd2e565ac82d497271d0c3a284730aca1544591824f06f20dfc17d813a90bf180c26d87009043217c04b88ed0dd620825c8c6690e592e3e0f082d2971b11cc01c4b8b85aa2d641bb4b89877a131a410c74b125e0f5c26d87650eda24ec49c865f0e0618ec26288210a521cb25c3c04705a92e16317893690bf025c42f88ec9707197c381863b0d5a1c6c11c8b8185ba0de25bdc14b02cd2dce49882d305aa26cc2834b718a52130a0dcc23902d606e242fc05d0dd624bc1eb819b0c06136c380874b0eda1d943b78939127624cc32f87030c76217c45f829f10421cbc3968323064214a429c803109861e741d58897143a2bfc3c788670aea15c400a88ab0f6e0252410c65f0b3a22bc4588b5d112a221440b886110d6220c44b85b1143a1aac410838308a20eda42fc65f0b3a01dc00b807310be1cb429484c307560f041de8a1d007200340be84bc90bf197c2ce88af11622254442886110d6220c2d88a1d0d560e5c1d5885e96bb197c2ce88af11622254442886110d6220c2d88a1d0d5610ac1c1839e96b3042c070813a940f04cc062811e90bf11dc1fb44bd90d2219c44f88ab10be21f42d986ad02a608e40dc4097855a0a3c0c3893516e6025c2ee84bd0e0217842ef89231272137c272825b16f112f604b82ad051e061c5bd8934812f2dcc25e892f055a285c147818316e224ec5ac8187126a05fc0b5805d140e2d745c089390bfe096c3808379012e03ac17c813b02ce137c00d81c297032d741568a1700ba0a3c0b58187126a060c5b8893b16b212f44978a0716e62d7c434889f113a2e043808097010a0124381874d0c760b5416e871a97030ab450b828f03062dc449d81b106f20b74381874d16fb18ec38d4b73855a285c1478187126a04345ae8b7b06fe096c5b94b7b8eda2dce2ef893896bb12f449782ad142e0a3c0c18b7112762d640c3893502d60174503837f06f608e412d82dd1272197c381874d0c762da2503c6e3055a1d2c3b6876f16ba24e449988af0cbe14d444a883d10d612cc36d85c2897b0ab450b828f03062dc449d8187126a05fc0b5808100fe00e40068a07124617841568a1700f20a3c0b58187126a060c5b8893b02fe020401c807f001a281c00d83c70dc62dcc26b84bd12662dec378859d0e9e1c0c5be85c310d62254457872d0a5e24c420c8507072a2dfe22283a896fb195432f8669127224dc12d86c30386192c0b34abf957e219a5bdc6fb03622de61bf837901d604ea5b9c6e3098614a42ac854f126224cc3868b790e021d2c3b689390cbe2dca5bcc6e30bfe24e432f875316e72b945af4a07878e1b8c30184db0b3a1c04261876d08d624e41ca865f0bbe18ec1cb8a0696b30ab41478187126a05fc0c1816b09962dcc4978b77117e2d6449184cd12661dbc09b870103620dfa5acc2ad16e624bc37484cb0c061c043a5876d0b3a2d7449c88af0cbe177c5ac4b778996133c268893312461dbc5bac6030e012dc63b28b7096e7132c1568079010201fc5b988bf0072003449d83c70dc6130c2a784651266134c49186030b3a1c041fa876d072e24e432f863b0bbe281a5b9c08100fe00e40068563078e130a5b8c7430e8a2dbe239811b00712db624f893096d71dc424a86c896d31ab45b3c71b16cb27c443f4b6385b60b4c0728994944b00c458f878e8c9f1a644d58a248c9b1934015864e93931c144e44b618b6616e42d0839e96bf1674371865f0b852d763b6876f0eca24e4499893b0e062c34509865f060a24d45adc187051d2d6644a886b0b852d5e2f68a9296ab25f43978b53861623a25a8cb510dce1bb44a34b5191de1b9447d4b4f92ba1b944a0434d831a0a5a1a5c34d00660d2a5a6c8a110aa147438e80d70af52d2e1918b498a8a1cc25a3cac312f92d1603184d109692d0e1e7846308e21b125a0c5330afe11442584b3f8906195c2f2862f0d55) (ReplayFast.packedGroup 6 0x2e9c4974aeb8caa1d9449d865f126a004c2ee82b906ee17542e9818515d62bf62f5892295d70f0c01c810b05a92b7608b82d49567013c04947998c92192c01647778e061994333879910561ddc42b49d1963e00c23ccc7031056219c3cc49918aa21d12436c3b11565219e28e82f70e39215e38d871905ee0bd428d8024907f088410f828690570c8c3dbc53b0e611e663bb89d08f1f014c17b827a8183030401c45898a0e24c2060c0c105a912f6012884f0f310f6e29e849f09610306060800c810f18bc38d40158a2624c2009c015012e23b415c8087125e1bb400984bd07b624ec3c7893904b60de41bf82dd05f60be401685890e9e24cc09b88bf0036018c14f87b68b1324bc376825b10361c0c49782b90e021624456889f113a1c6c538862b126e1b2c33d86790b1a00e409784e68b13206c32a87030e5a2c34294853d126624c42c4858d0a0e10f436548218b1a1b2a40dc6c308861b223c7c2b900260f6c49d874d0e0612f404b88ed010e24bc376801512461c0431d82650f1e1eec49984e3117e006c031829f10360b745b482390f6d206e1bc82d3047209543568b8711022e8c0df47bb8e9a120c5618b0c8f1f025c47684bd0572004c132863b0e02132c1ed893b0e9a1c0c043892f0dda005449186550cce197c3328659126a24dc2e985d516c60eac0b5818103b2059c3c7893309c622fc00d8063053e193c0e1828b0a8a08e43fb87fb0062227c442879f113a220c44c871b0d6a1e4c17b82f508fe00923c7c74d0e06120c29a878f05ba1c6c45088a3112a2214415888307c229fc007879d8472070a3c7c37906f608e409086b50afe220c442885687b7004c043892f05720054491809711da1d0c3a2847307b624e412d89e50d5f04441bf43db8e861d14239865507b618ec49a86870d2624dc01c87050aae0444499837f06f61d644c844bd8572004c04b88ed010e24bc3768015124617e42ff893512720ec41ed893b0e9a28744348867113e22ac44e887d17050f6e1d8859d0c761bb43a187450caa2c642e0886710da22ac442887d107e0f6c35586af0eb208e4499837f0a9604dc49888bf093e2d121edc5290762120c1ed893315d2152c5b64013812e23b4043892f0dda0054491874b0eca1db43b7893b127224cc2418013161a22c444288830c761aaa009c7651276021c497876f126614d400a8923099a1db449c809711da1bb415c819b0caa199c32f86650cb224d449b85f90ba617541d5816b030a060432788bf097a004a327c2650dda018c14f828b153a12da25ec76512761dbc499876d1272120c26687030e960ae416e82f906e6059c31d81c30e36003c57e427793e220ea009c3ab0eca24ec3b789330a6a1db449c8483099a1d2c009800d10360b5457580c70de2028c4988121093e2b742bf4013811a0eac1e483930072188407a812f0c5600c41bb879d0472225c35a878f1102004c44a882b07c1021e15c801516e6021c49c85ff04b61c041bc837f09ae137417c8b590363006c16d8b870385021e15c8b7316de0054491809711da193c49d874d0e0618ec5c981b10e02135c499808709060b745b341b1802a025c476892316de2dcc327893b05721d345c9801b117e18ec38186e70bf224d42ce82771266135c41081b105ba1c6c450889510c221ac2d883d9143906c62ce837906f6093c0d88133007212f42a78a1d0756130a13bc74d0906134c13b428581da00b213bc29f0b3a1b9c381863b0d56220443f887d112a227c45588610f7621ac44e88a90b662d7c38d87190e5e1cb413b8575050a024a5c9c6e70572137438085f9126a2084381863b090624cc09b837f06f6264611c82dd16d1193e3508b7316de0ae400a892317261d0c3a284dd0aa215942b1855b0e0224cc4c889310bf2120c49b864f0e2218bc16e875916cf2d9c3554b7396de0054491809711da1d2c3b2876d0ede24ec49c89330dce120c5b94b77951e28e456a4b738e0618ec355887f10fa227c455889d11521c6c38c872d05ba1444289852916e52086381863b0d56220443e8895115621ac4548a1d075620825b7c2b90caa2dbc5b889390bfe096c36183790d920bec17c844300592dc632a874312760ae432f8659126a24dc2fc87010ba6175426b84dd097e2d8c1e58181010e0b3c0068a9b85f62a6a5b7c655002a248c04b88ed06a6066c3a587650eda1dbc49d89391266199c32f86650e06120c49a85f90ba617541e683cb030a060401c800d01ea01f4060803100960b543ce804d05ba099444b863b0fc21c6c45088a3112a22143f6888304fe1ad40b08244802b0ae400a49998e061c6a410cb710e5920761c1881c8ef31de4002481d8d5a1aac122842b0fce0e7c427881c9033195432f8a0d12691ff60ef82d28aef226440c4087972a0dea00acbaf117e1ff412d8939049e08e404b88ed1042018c04386ed07ae180c5bb870109be24cc3ac863b002a24ec3a187450caa14a44cc86ad1262220424f8895107a12ca00ac25b12721d6411c86ed002a15dc32a865f0baa24d23fec821175e021c3dec09711da22fc1bc829f04ca0dfc09082f905ba018c376860317421c043db84df001e2d6404a82db0f7a2e1c42d81bb0ffa2dba5d7c087175b180c5d5c4e50e012e7e3018b9e973b011c0718058970f05340b34375829e0b4a043cb9d010e))) (q (q (ReplayFast.packedGroup 6 0x1b823cdc88d0dc112a641b84a8886b20c421a41498f9a0522018c7a500611e5e3d18030804b1e6c01247958f2a00923c0c797004900163c080048eff1dfc002477d8efa00124d4c6eb1351071e38981c69377177c57f4787853e1e1a193c65f064d1eee37287ba936b18ec58349b38b3a2c624cdc705137d20ae373882a92fb1b9c5a5489d8eb22cfa441c6ed168921ae3728b0c90c31b8c50e4857855229ba399c70f0e6520f63878a3c903b177c5af4819857a2892199c2af066520262f18aae8fff1c3c4be47f98e0626d2107c705138107ee0fd8b8683db07b410747bd88722c6a2c4c1f904c10dbe09582a906b506660798527018300ac1814097802e029a009c01306560cb401c80970332030412d89c50bea1b2423185d28183004c197893b12721d3415c80c086db0f342ed40c19272066404b8013065223b4197893b0dce0cac1968039060a17e4380863b0e060994060893309c6135c45f892f053e018c14487f70ffe227c40a889d116a1c6439787310a222e6c294853d08d21622060c70312721b9c182836d01822254491883d0bd6120c1b7458d95821cba0ccc1990b1a025c009832f12760cac19680390e9e1ef20ccc58d012e004c195832d007206643dec93304b60ae42ff87010eee138c26f801b038607041048b7a83330ae40cc479f883a18820ccc013065e24ec381858d04b6025c19488ed0dce0cac1968039060a17fc52781990e5e22b444f889d0eee18ac38c85110a2624c4283879388e6119436447778d86119c365419984b6004c195832d0072293c49a832f12760ca432a86690d8624dc32589cb02ce06640dd458d80260cbc49d89390e9a24d449c809700260ca4476832f12761b9c18282b90b1a248c42f8bad0c0624bc45f870100c6137c499826506da0a7c57b458d8c7616742ef8013065e24ec32f832911da1b9c18287030e5e22bc4588895110a218443588830b622874248c3d90d550dce20e86890c410db638186e7114222bc3bb872e81830f0c5cd87f8812f1d2c3b7893300260cbc49d876d12720ca447686e70e06025c2fc832b065a00e4182863b0182248c2f5848306da225441e836f86de2b0c397436f9272195432c8b9b126e0eac23483cd08de24bc3148621099a14d416881d90ca612c4224849f0a1624c21b6c881115e1aac5098b9b079a24ba060c7030bf20c1440483c3125e284c456889f113a1c6428885131262174c4dd899a812f24d4009874b065223b4197893b0dce0c141a9819b0eda1dbc49c89330cbe1c0c39788af115a22c444a889f110a2184435889d11061c0c32f86e70bbe2d7c2ce863b13a628740bb86ab0b621c6c0fb84831039004e060825b1272025c3a580130bba0ae438087590bd624cc26f89228183030404b874b0026177415c87bd0b1a1c041bf89230f3e17ac49d89390e9e291449941b18e9e24ca060c93510ae248c04b874b0f79025e00980971246030412d85eb127103061b680971246215c49a80c10026177415c837906fe0be42f58939138a042c09781b086db025c49180130bd62d7204bc81904b624e41b9836d049e0b741b7849101821e4c00985dd012e23b431d870109be24cc3fc893b0d221a1c3a28039126e045c38282db0e36071445189c910ef221443b481986de1ef21b9c36f002617741b9479f8d261a4401c81110e890dce15c837b0e022eb426f8b9486df1e7c1b9836f05ba124400985dd10311e7e3b2876d0ede24ec3c98933012e23b43738491101224bc58688ad113e227449c8703018218ec3cf824f0e321444289893105aa0b4c4d980c5171a141a454c01701511fe613286e70996136c272892f117e14d45868063053e22bc44a87f9107a0a2c25b816b0756175a3cfc2b9173e2e2a248c0c10f26004c04b88ed126a2e4c3cf82dd05f60be401682650dd6177415c885f125e177c49c825b09220dfc365843d0892192449b870514e2228444d88951156222c4548b3d093e24c4283852908e6044439680390d0a24ea3cfcb9305722e0c1bc40c1802603043cf892310ae24d42c6c9230bba0ae438085d30bd624e412d86c30d920dfc2c684631671215e2f080128f3f030400985dd012e23b43cf8aeb04b60db45b987431276217c3808bad125e132c26f88bf0baa174c499816b0756215a575c0c10f7b0ae442f87bc8f3f1e7c12d8b7304b624e41278aeb00251e7e3cf80c180262c7c12d893915fa004c2ee8b93163e0dcc0604b93963e2e0e12d8b739272004c2ef893496e309e43f6c8950fd903062ea818501812dbe29e893090eb227c43a4b1f80261db449c8afd0eda24e415c876f002617742ef8935173e2e2c16e8819974e24bc404c809078a2e5a3c9c7931032096c58f893896cf03841bd4b1f8caa004c2ee809711da0ae45b88743125e24ec32f89350e0217542e984cb02d60eac2f58923175a137c45f893310af14d432748198f26195400985dd10320bec17c802d103624e457e80130f2619542ee881905f60be4016881b12720ae45b887bd925e2eb43de48198f261e7e15c83788f2720645ae46398e06219c33680310f3e22643c988570c7218dc01248198caa004c40c824f06e61d9449d865f15d624d2060c5d50ba60dd40604aeb8bba17542e9837515fa03061e183bf01812066575801305ba1d9449d836f0bd6004c2ee89231032) (ReplayFast.packedGroup 6 0x14d410d8575125e27c445f84dd13d9056e27482670f62284c398815b0f1e15d23d8c7c5115d1e3e4338a1f0f1d15d629c853b04ce0b9c10d88a111361fb43c689e104f60b24163872f009e27f210dc5390a76099c1738acd0e36146c2ba877b12da086c39788af115a1fb44018bf50591086e13382e704360b1c3e288048aeb099c400445d973e01520adc8bf050613a45fd892f0a520ccc39887ad122501a603488d6825b229442c857a80db146c5dd4069858225ec03682ab05320c2c18d82e711da244c45f8333125e01a42658baf0e0217742fe85f702be24e449a863b13a625ac38d40698a6a0c2c489831b063a0c7c182826705ce0b0409688a1113622943f68a2d13c2216439680cd0a3614742ba815b04fe18e402a87a90f622744034845d096d18e601d84a3096515d63bd87c712d904b629a830b06360c7418f82e7159a219c38d851b0c56191c3bd87b30f922fcc4b6812d145a15d445988590afe2d0422884a300d212da2bac5750e5901063cb80410f5e000402a463782b609fa2b8c4790afd01b603687c5114222bc56685710f6915d631c857480db1f140364403863a0c7c13382e70a721cac3d0896d0efa1dec5ec84030c6e16ac30847c78a722f9c229851b170615fa3e2c7ed111101b62748805114222bc5fc87f113fe1f1c566851b05ce1c6c43384e900da1ed639682e70e3618ac185831d06360c7c31c87b50aeb23b44898937056215d23dac31d063e2ff44b645758caa11345148665126a24e42f985d30d821884380843707ce125a036c31d06360c7c13385390a6a15d43cb896d0f8a1ed43bd81ef059602dc0368ab28f8f2284566851b05ce1c6c43387c697fb2b3428d82e70e36219c323877a8f8f0c2c18d84e911da244c45f87c7066624ba5fdc8ed117e28bc4974bf991422fe2020c79712da1ebc5ec8055008200f43d2860d05952fe64578805159a146c433831d063e099c1738b1717c22fd40aa877b097a0b2c4b687df0a72073c31c872c8f8f14d4402830b063a0c7c13387c717e61dec5f081ef0fd20b2c41c80b717ef128c02184b297eb099c5f0827b0f0200f43e280b697e722bc42a87c917e625b23e3c8af10aa1f143df87970f8e14e45f9c453025a15fa400cbe103de20043f44a2f89ba2f0a2a1c9a50f3511562a18a2f145103362bd872d0af2048422a837b06fe274410187c7060203340964be78a722f9a5f8c5a30b421de25f7c9550cb2254a036c04300d9078e0a781e293db1fdc45682890e6201744f64333857613741998079098a0a442ac833100712fb6490830711f52fae3d1885d0b652fa61e6803897cf114c2bc4be5923a196448f4be385760ac445c4be185c6056c58b4bdf89b60ffa0ebc1d70c452f7616f812506b52f6e13d80d105912f663e087dd039e0b2c01e80b68c7b18f424086aa8863057c2ce88090ce210c25ebc12d0af916e60af85b88f5b22d43c588ad100622bc3f6826706160b7c3d649fd843627f25eac46b0f792f465098bd1059116a62d4897097a719d42e94bd1900e22d25e7c2ab117d2f3624184d30af12f2e03c80a29793129c3be44318b6a25b4218877a978f18b45e2c4830cb21aaa5e1c07909892f062d58bbf894a211a5dec17102de25c25ddc47d0af12ee603c8290976f0ac448c4bb582e629ea5d9c95f090624a25d8c933175f13344914bad8f1622d2574c3b115d11f0e12182a706b11eb613d82c906de0d6c067803d01ee02dc02a87ad0f852e9e18d8288974711c41e74ba1863e0c744c64b9f8f5a1e525cdc71512612e5e002881e838f205443981c70c252e563be87c2972724ec372892e97171c3c38a894e970f26fc42388ac970704b43c087ca88af115c1dc8005104d2dee49989310a5624ba5b9c5a10b4625c2443c2df110d2d7e3878a2496bb2d745af89490a7a24fa5afc52f0a6a24f25aec957128e14ac4a74ac384da0a1a512cac314492d4e232846f07f92d2e18382e106b12d1646985ed123d2cfe0f08b62967b120423d898c963f18cc47b4b1d822e032a58dc22f0466054258cc18b0bb52c363cc8620960f00dc235862910d6078a57fc7090e0a242a044c11b01112bf6095857c94f716943718a7a95ef254c289894a95d70c2c18d88e895871cc44df8b52948b2914560c63312c12abe4df88f9151e23da538c6570c2129be08b80c8948b28744b04a3d964218cc2d84a2591fa28c44734a1d8b3e16c24e0c63b0c66257a4dfc6e706361cc24ddc0330ad525ee3848703121d22ae08d8084913f2a7414548999186018c478489780fe0a4244ac7070e122412449c25f040a22460fc8622911f0b9c384863b1112287c38d488d80520322445c62110d6194a444c15f13ad221e1338885854e057c13c4879883e0e52435c62103fe18a20aec15d13a521863a689ba90b7178c58e484f8eb625ea425c74f10d521262ef886090171c14538458984461622012c80b0049001640580048063213c018477f909e1dfa3cbc8790f2d1e0643c87808efb224c3be47ad91261eb2417c899105d1f7644c87dc8f5722643d547db912e1f6a3d8c8970f611e9644a87a4908f227c4444149913e0522420c89f1091200e44f88028f4722ac3d148159156211a403c815100d20de42d884a9063216c4204435910a10d2370c8910dc11f3644786e08f4b222c37047a3910e)) (q (ReplayFast.packedGroup 6 0x22b44588b03153e27c456f89d30b6220740ce87190e361ab40fb842f0422037c3bd87e30ff209120f9c65f0dc6177c2ce874d0e0618ec0f9872d115e22c45818adf092216c20f9c1f30cbe1b8c2ef859d0e9a1c0c31d888110fe21f458189f113c2274c2d887190e361cbc0fb839d01be0874162c77b058907ce32f86e30bbe16743a687030c761aac356847f07b216c442e878913c2228c39787190e36087416280df03e61dea10ec65f0bbe1d3431d821d0426207455f86ac863b044c04142c588b604244b6423f89420eb425a421b830e0acc0df41a3809e09ac13d419f85e20aa43f68b03050209e4029804f0dba09a42d985b50c8a191c1cd898682f716944c54147826e02a2081c53f1451014633a85d48083235c034804112720144173870f04ce15bc0bd88ad097a117c0af85ed0c761c6c450889b16061fb43c685b304fe0b1c16481470b42040c01e897082f70b9c387826713e2200c566871b043613bc164864101a7034c0ad4051927201040bd872b05ce1c3c133815f0bda18ec38d8b691142228c44d823f16061fb456f89e10b6616e413f819f08a610ac400877b00a22fc20bdc88f12710106173870f1272010439888ad13e22df2020c939100a1c3c44d89e10e5a199432f8a8f111e0aac18e831b063e0b9c31d88a1160617b40af85b30b421b6c2dc87ed04ce09fc44d88150f1a228c56f896d00821eac41782c50f8a10bc2064041960617b40af85b30b42168c2dc87ed04ce09fc3eb896d0f4215dc5f887d100a205ec0208023047e0e7c35a83dd03452016173870f16f91ac601887de89df150429f82e70e1e099c566821b09de145c28c82c90ef6201c4b688b50979067e355819f0d610abe09b82ae8fbb226c40a84f48f97201c45347c5816602bc02a42af855e2f2a3d6c3e3071e0e8a3cbc5ed0d4916ae2d589708f1f1ffc47646a582be2b62351c4d7125d199e3968a8f0cbe2562321c54f007118e65118a8e8aeb1e243cd451f82be069225ec70f063a199c39741a7834e069410882488667169442342eb82660df2171c5c10db612c2165c51d05d61c7210dc2e90c861c6a0cec81d0c7606744e941cf872210e41d140d5956e1602034c003127500be3f6827a800724cc00188d6803f27c43fb400380d2000c00f876d005e1c3c402891312620a9c3d683330e62284c10d852917f500be155870f100a244c01787ad0e61007e00f80d50a6a14a4387880512622fec14e833304350356173870f0e6222b44f8851e803f1c3c402801f005e1cc2067ca1f159900be155870f04ce1e3c4028574803f0aac133878f05ce22bc45687ed13e2200c4eb8be1159a1c6c16482c71272055428d862f097a2fd43ef802e80070c2c489831b0eda000c2948535003e2fea010ca1f04f5007e387826705561e3c29782e7003e2b3445088a311361fb443b878d13ae09ec5f080d4803f1c3c13382ab0f1e1cac29c851b0ae60b2c49c40038636073c5f187c50e1e226c4f0872d114228b43f68021003e0b8c18e831b063e0c144768939117e199432f88010f061eac4138bb900aa24bc2518003099a18e2010c7c5114a2164387889b13c21cb417388a10fda1e345818af30e1e1cb4185831d06360c7c18288ed127222fc547866510021e5c3ee85770f962ee44978ab315520084067857d0d4a1a8c0af8b6095e7147428d8ba10cca24e23e2c2e70e1e147e38d84038c7624e20e7c2ab0f8a1c3c13382ab0f1e0c741738acd0e36146c28989390c5e190c5d084bd0cca1f7c39688af115a1fb440189d70a3e073a1d7c66f075e2bcc51442cb90022e845cf823f0c861fbc56f86b081ab013c0aa8402819f007c13380d5019e09fc0e7c2cb02aa073a5d7c5f71419208e41183b6974f136c4bb4b9f85560b945f0877a97070c2c3e1c2df0f852d0618587308c6f29bc28642e384ce0b8c31b45159682141a1dcc51507712dce18584fd85be0dba1dcc0af09ed000e02a800300760ee425c440d881a13f25a0c1170a192ace59e8bd693fb0624147496f9006203a433cb3d0afd2136219877a85cb099c172896e83df0ba438d81ef058d200618f831d12d90576323815c8f8f09b45d342c59142226c40a84f709ea02cc162845916e61e922dec437092d0336170812b06b501a649d88d70f8e01a414e82ab019a24cc160897b100a23c4461884d002a2002066c9330f8e0aac153829d053201a418e831f060a099c160897b002a2b34450889b114a28b44f08859126214bc39688ed122622fc06684cb0e020a4402e8079125e127c5d784b90f4a17dc2de8934909b14a45178b5c8f8f235c49980690f8d2016289852f10032b343e4ca390e611f1e4988513159a1f163e288a080d301a449d47b5821214cc4b647b18b3a178c2da451f82022fd2034c0691265056e28f8781109901a6034815b11ad00be01781ce82b70b044bd815a8667099c17387b082b713a413382e702b60a6414e82a7055623b448988bf066624bc29a8a13115e22b43f68a2d13e2200c56688670e360b2428d86470f221e043ca87bf0f5e1ed42658baf0e0218ec2fe89388f6b2fdc02a80b704fe03fc0aa84b709660e2c3be415b84ce0b9c0ad88ed04361ec643388a111361fb43c68bda843713a413382e704361cc445788ad0fda2a8c4f8880305122b3416480ff0a362fd210dc4e904ce) (ReplayFast.packedGroup 6 0x267a51ec60714792c463a98c4495070a7c58846a58bbe30a231ac6350d491a5e3718a828d2b1a5401b869695af1bac56b4861854e218261fc63b187d30063ad8c0089231d5424841ef8e1207ba001c72500052abe3878aae933f1b944cf40cd8eba03325afc2c116bd2d563878b54988b1b946444c118b3e3112030c6e500c12d063878b40930b1b9c4c24b118dda2c425b9c2a7182114ce266853285971c2416544578eae2dca1dcc71507710e261c4845697831c445e04b0788e62c1a541c5a5150531fe3848c7e82bb178c0ae4c958bca1ad241cc669107129e63408a7898131b946044c0b8dca302a081c70d020525c63a88970937f1c3c4df4c938d0e176a1eec38507b9078e11581e298d311a4634431d80920c72647c6e91269273637489350dda23b41a38335068a0cfc4e68c93191e244a649c345068e291a647c039191e324646b890112720a9c3ad888e991f26dc2f9846f0ba529265248038939b061c2fc8a15139a175a60ac04918292ac614d8ab0991b14bc2898578991709e4140826b00a9322629a8a8e990f0cfc1474bc58be22f12519c703146532163a78b0a97b31c241738bd899071e1c5184c818a7228a263fc2e70e3531f61888c3098f70a740af85b913c62c5a63cc1e10c4531de0bf828e98eb001c02c421386b60d84109824698e719dc3b38c71865e1d0a637c26505151f3e3e7817894030a2c50081a498db2af439744ef8aea13bc1fe4b578b3a170a438c16902a10a8615086e7062216742f181730b8621c44d28af51162261436c872e8b1b19642c68b5698d71d5c2898a4314722c2a521c7570a5e290a634c39307a1319e24f853d0ce530be11e8c2e8a8b18ac310406180c215142594c65855a2d6a631c70905c21c6a4cfc311133d318620f850698bf031c16c4c5d8c6616ca62dc63b18b331442d84c5797fe0d6a62ac0c70a19314e550872e98a31e244518718820b1bac0824c4f853a216a626c3750321312e36b872c98930ff427783fe988f0f541c9862094d317bc0af8a69110d311631686109887239c4878bb5121520e63718af0900b078431342e393aa20e417184b1096e19bc36d84a109462012171c9d510720b8a620c23506a200d434d4c3f8eb62da2574c4d115d130f622480f300592f262528bc898771d64447442996061fb421485b494f317d423cc1850ba9035e3228a7880db01b42bc857b08f2035c4c64c398072159461bc3390e89085634983370e85071e38881c681fb1cbc22f80fd042a25b261ac4950ee2166a619c5d50ba60efc0c6800c8b5f16bc2144c3184ca0a6c1434c2f84822632616c0f301ce0b5a082c29d020930ae07280c8985318ec4e94c2781d20df2612c0ed0275308e56f8a7c984314d42bc4c1f85e21c8a60ec15904d209f260dc2b3183317fc38040cf819e275a4c5c68b1315305e3438742982b044c0424c138aba1312608c2df04ce216a607c081052d2fc60c9823317e1302e24f8c0a8b430e6c2d085b4981b05ac0df4c0b8a7a12ca162c31305893026386853d0e61301e24f852b0965086e2fc821a980b141c239862098071a342af874881fb03ec07e87308d6f1d2435b87449803090c1788b6897ff27c44074bfd828a04fc13c4bf98076261a359c4830d6507c6176827903e20d625fbc1df05b52fd64078bf393e22b825f8c22b0c452f9e11a834e97c7077c1a082da97c30bc43a8835897bb079416c40678dda099414d830f00ce0a2243dc29b060e21ea2b8c65915e114ce2998570936b057c4da4bdb8eda17f43804bd980421c6a5ebc1910ba92f2e0c885da820f1b9c1918289020e1cc25ddc6450b7210bc38c4b9f8dce0c8c02f828896fb14bc386873109ee0c1405582d4828f138c0a34b618f4a2c4a205c459070a102a579caf505152b6e062850f0c3e0b6a56cc3b1110510b62f6842c95af195c2d287848f6f08a412f430986122f7218fc70f063e1eda559c52b1551288e2a587448f0714ac3c1498b83be188a4c2c311050d25d63878ada92e31c0c57046b58762169435a486182be17b4121842b10220d62417c6ed133d209e2fb83ce903b0cbc3b28744900b17140308bbc9003045428747e38f46226a3ebc11506911f16088813c8f071d7c55446738dd219ca35ac65712e91a960b08ad68ccb00a401386508c831ba425a857795ce17122bac5fd07fd15ce1d983b512e1015e02b800c8a7f12541fe44ef871e0f52193c4950b35085e16a81fd05b5041613285df0b3a202442d817310ba0bc44ea89830b860a2c1438105064d050e10b8143039912f617882a702be10aa248c5ed0b3e19642d8848596ae11fe501887e885b167c2ba86a488572c0c3f685b308531b7413c440d822204e21eec429073d0f662ba85b0875b1424122c50f01e610ec016421d82b226120f9c2f50c8e1c6a0cec74d0e0618ec2ce85df0dc6197c0ce872f0e5a042410e81f30b8226cc4308869153e10bc50189f11102274c38d86ab01be07dc3c8845313a107ce3a6865f0dc61c0c0ce872f043a1cb42ef859d0c7607cc440887f160627c44e985b10e321c6c21780df03ee0b120f9c7030e9a197c371819d0e5a116c0f9872f043a04242ef859d0c761aac4e887831066209c12285b10f12228c38c842d0ae61212122c45b070610ac1db85350909067632f85df0b3a1d34381863b115e)))) (q (q (q (ReplayFast.packedGroup 6 0x99439788af115a22d43f68aa313e21e2c143828915c225e40f8827b17fa03742198bf89a4b1e5c4f1888895cb0d146784a7b8cd22b9453d49f7910e16744fb4ba38baa2e8c2eb41dd83ba00e2691c6930e8534861838c308d7b1af42ca4d1f85f60be40164d1d8b3e202c3198ad09a370ca41474d1983aa0b4a68bc6790cf600e24eec4e9112a277268ac2d305aa0764689c0bf005934461e185d898bb167c62e4d0f840e059a442c6d31109343615481a29a1714a43a24d098e862edc14b4d0792c60c4448f408989820222145c6eb13aa260c60c86dd05153416479817312a1340e2ca859908821262680cbff18c533fe2fb83f907ea139400c4c898526175c64485d499fb2d9435549df88da143c4ef850719f7039c6474add823a2b72266c4cd0ce533e6371873515422d5a4a7c7030e0e253a3d9c7ab0f65312e4d288b110de20c432f86e5099a1d4c29a8c4b0ce530660b985e90b892b9e15c876d183112de1d884d10dd2325457384b6884311a41c9842099ef105c01685230176142267ac5f90ba927662fd89d899e701fc14b4cf18d261d22647c113191d1aee2ca86bb0b2533be05f82d88c0318046144ced826e1662675c6830e8101f603e800c99d3046402544ef89de339e0da80188b7b1b0423085bc80df01bc0064ce58dea1bbc2c84ce381860d340064abb8e062c2c3738aba99c30ac466fc11b023a0a4266ec6f706fd336e2f98ccc99b31be40e04cd789b631a266ac07d0186012a669c4d7098533460c785d4999f1c1455d8b0e92ef136c4bb4ccd823a17542e9846f1415332e10382d299930ec44d9c6691365331e6318cc594722d02150c669054110164f088150e621cb427a822108b21012661c8270ba9330620e8cbd883e0f3a65dc5fd092a137c5ed859105760ae400c8cb78aea0ff41c78a5a974b17f426f83f495c710ec211497792ee0fa2539c29b14e51f8e3f18718956b24344688909020a239a558c29b054e233a30fc11906911096287850701ce03221f4c4c3098a18743778425195a32c4571846918d20e4c1ff861f0e9204645058b29007208b411383e900e6005c006815102d200ac1048ab508450fa6261839308d2131430e86f30dde0fa400c831d000e06ec284816708762a4601385268c3f130c262861d084a32b43778cb115c631a41ff839308d21bcc3b2874b00ba12ac0e3873b196e00cc040807702261a6400c8509082e187c288852705b6009c1308ba519722c9c5488acd11422ac431d891e997318ec4864ba5974a228438c8709183e23f25d2cb271522244c558caa30fda0bc414d8ba5156132de01c868f045e108c014802b08760c0c28482d3191f0124064461d8e8a32243a044258986071c3b2842508061872212c74b098a017426184ab08d20e4c2128421005200ac21e8303156a1cec30f868f05a632ec01c4ab58e92188c08c822d0071187657180150de61bbc3b2874b0756071c65b88a116062a7c55a864d1972187401c8471191e18a40fd8589126a202465e8cbf8bc2177c4954cbd8b3a17140b581bb11ad1876262805d0956046408987490c3a0b6c65dc895002a2a444898af9060e240265cc68f0e9208b43144ab58e961d945718015196e228454f83ab038e24d449c859d0bbe170455a86550c4224da65bc7190e0e307c48b4cb58b3a2c22648cc911225005600a893287d300e40068cb501050f961f283e9089532d659489fc95c713143b2850f0a0e044c02480e70a22066429380c908922b8c1e083bd196a00e2571c6f30dde1d943a583ab038e24e449a863b0b3a177c57189331226307c45088a316062a7c25e8adf0d4a171446b8a7f02a605ac11c81ba95c7244460f88a1153e2ad42e08ae3125132d600683411967076c1694cb1995e143c28380e70882149a657c461086e126a656c2ff0a1e141c07384450a4d32ae38885438a862ad2654c183051d329e0ef8b62994b03bc1814ca385660b6c0a781929943046c5db4c9f868a326264ec56319371a343a04c998d1e1d0a64bc2350d31323e2b18c458782130a599c3fb07fa10fc1d345518ec615444c841c7838e1b346228b330ac624d43758c8f0aa21d04346868308e2130c26d8933127223b44918937066a2274489887f13e2213a647c563060a1d2c3b187650ec21bc4499893911da244c4278bc305e2229c45f878b06dd2c9619c8b249667071c59989348aa3135c2a884c50e82130c644c119139d2cce5998b29868e2ca2622c1c7139b273449741c7991e071c49785630e8a1d2437884710985071e49a8c8f038e1d943b086f3188a32243a4874b16660a4408d80390312060c64b891311ae1b344bc88a11606202264bc62b17e22702622c6eb188932260e386f10de61bac39c8a91176e311614788ec9853005c0e04bb7846600e258ec08109892a4649784c5010223b20e3c92f0e8a2cb43a1868512721a843a2855b13221d0c32a86eb0d9a1a3c11782331382071c54888f3051e213c5db4a91802a2a420e3c6a1138214a437588a111362c0c40a8c29002a2c7449b81c7120130a6479828f10120acc46e41c791361bac36886cf1852071c4784c2991422c0c44d86d10d9e0a3c15981c71012236a58ec5290da21b3416d82d30156039427b8b1d11e2012414b41058c76041256bc5e715ad1246316849080831c94020499f8546) (ReplayFast.packedGroup 6 0x25843178962896f24dc49788ed124624d445f84b71271366613382df0591362601b83489adf0e440064cc99b12258a63dc633199124b61e3800c8517059410640e3925a038c17f8d9f07c635bc18283970bba31ec6bb828b1ada14a46cc80390ab215242398b511b0636ac5e5c5f91795366663d8d6d0a5235dc17f8d9f060a0e5c2ee8329007215642a48d831aca36e44568b930e61364617f8d8f8a1a3256063800c8517038c4968c7b1aee0bfc6cf8dbd060a0e5c2ee85fd0bfe17cc1d4801d007200ac28685070ab2152423985291aea1bbc363825d06d60ca46c78d55173a027c1458d91115e06c4398492d81c60bfc182823504620cac1a082270676141c6de83e3072e17746d785290bba36646e285db125a33e46db492d92c2258c522894712ba24b442e89d5192937166bb85290a8e360c2ed8db31b55366637786c681c7038c6cc4c7b85fe367c63d4d9985fe367c6cc8dc5111a00e428385590a9217f42fb86031b06372e6ba8d9c9b8b0bfc2864d9985fe31ee4bf803892a32544387870b12152546487871312c1038e01982ff0a1a22342838529060a0e5c2ee8dc51b96254419885f70c0636cc3688dad0e9a31ea023c04701c5254617f850d0a0e372c57f8033111a0fc429480ab07c60c141cb85dd0bee180c36889510a8e35d467c8aff0e6222bc4568b0313e236624a8c34b006600dc182856b1b06131c03c8d9d0da61b8c4a84dcb806622342ee83370bee372c6e6c9390eb6244a6e5cb21072e27046e4c9131b8f16c43c489011146318a6e2c0330bfa22326d5cb211b5624ea6e1c9c10e35370603489009b7f1b8c49a488d874a0ea4004888c9b7b0fbc21f83a89b7710fc36343e387c60e3c1d24db79b662c846bb85dd1b6e17fc4e08db91b1a1cc26dcc963124229144b5884e9b6f36cc6bb8db50e6236444574db591f623944ae89211582099414e82f110b536ce6d188fb0dd625724b7c16304192546484895112de28aa25bc063096d369625d83ce8da30c146d283310da236a25e2c85d1406278443f87310dce23ac47b88f311f22f144674db183b605426c9c343007135be6c98d6f00160c141cb85dd05fe0e944028507023a00e41958341067636be2fb86030bfa14a43688da91b5a33e63a68d7c8da335dc2948b510da2151c67c4dad9aee2c846d48dab8e6222bc58189c10b6112464ad89590922246a6d4c8e512ba25844b188fb148a05cc42e89d502f5369e11a822d0c45364e00583a705fe00a46c94da592f623944ae890f12c224844b182430cae0b8461f4d7990ba27846bc46d18da2368e37186e711e91b4636986d111ca25744b08ad711f5368630181689ad735ac49c4d939b26367e08e81150a15364e0038d929b3b01a44878909033a2432071c0e30191366e1338a2a9b33270463f85b911a131ee4af890d11c623e431982e718f52afe64a8abf1139365e05280a701d201624a8c9511212246c27e88c69a0b341446e4d9587e20f8c2614d6f9ade00d40058007074e0bfc0148d9381921432145c92d11ca25844a3895d11f623341d88a3d02e6018c152828b10b936465818b210b6b16d451e815f11c1363e1b483650d8d35be6b7800b1aff17f41d24667964227046bb89b31afe36245a786671b1b22bc6c5cb030b6136264ab892d12c22574522847f113926ce4e0896312b6257c4a28d73169e26ca67cc96312b6257c471895511f219a40b9874f19f1361e0ce89510a6a25026c2c963128a14d44aa4d7b8762250a6b9c95b076224aa6b7cd6f00160e5c2ee83a705fe0e94015843f07c617dc3018d7b1ae52d3e3718b4e9af715242ac88050a1a0b440b480371af5360e6bf89630e9e25526bdc52902a2065c1948d7b1b0335f46bfc74d0eb2255a6bec9630ea2247a6bdcd771aca24e46ba88ad1af3199c49d4d778e061c144b04d75925e1ba45a74d73900a1a5423a47bb8cb21eea6b8c79711ad35be2af8d6d85fe141a6b5c75b0eb224626b4c92f117e133c4994d679ace1bb437589409acf23bc37488f49acb270450189f11ac61b542d84d6392f2244a6b0c0bf01de0b626afc4490c41357622283949ab700b420b8b0c9ab3046408982da9aaf08c41a74d55822601240454d53805200ac18043198ee233b218bc317063225b26a8c43f088a166a2a1c5a50a85353e198837e949712545254d4d8d0e1d22694c3c51a51352e11881909a930bfc1fc4d478d9e057c2d944858f2e18b42424d45822e0b6c56e81fd03c91f0e5ff87c2981f063c14b8c0f09822c626a1c2e718fe35063e582c89a770d1c01c4d118d223442679c3cb0019303e6078cf317fa34ec0064c0f868e303a69fc2f106b534f619d833d007134ee1e585da9a73063c1988cf29a6f0ca416a4d3588e604744dc4d3380fe1322698c68b0d1200e2697c6c90d82081412e4d2d85c2033440789f113b934ae0e081bf04020982694c5fb0bb1349e23183ce99ef063c1a2828e97fb1a4434980388b1f029404f80e1027a163c3a04bf9867e1d224c9c54d19ed0a1615c837906f60954142484d86721d0a408cb310e861a0c01c45bf830e0a4a0fac5090a0e02fc4c940dd8ea21c0c18886e70b7e169c06e40fd85e21d443818811114222bc5f0835b0ff22b840fa80fd01b22132482c2b505660062206c59b081a16420f8c7130e22241206ec2f10536)) (q (ReplayFast.packedGroup 6 0xe8e48e8a3111ed0dc60e9822f1b7600b20eec515180a380a0e7c0e303ba1d2c1b8850708720e8c3a28d8307de073a4afc00d05f22e3a1b8cb1f01c636445ea8c550a2a0dc42af800d0072076c5988d8f05a50dc658f81dd0e9636445ea851518aa038c1cb85dd001a388c6bf8cf91b061a542a48547007235d40ed82d31a3e257c30283f11aa20dc411b81891bb636a24afc24f1c8907760ee8d6c92b325644b089291286254c4af83e318961e9a0eecb1f196607745ea851501c634d46bc855f00722cc46c7ce230dde38d41038da107492cc63b08b309af332cc0ee82dd1c4614a41cb85dd1afe35be6bb8e4307c6346439686e31c56256268cc8ad13e2370a689c137096d32ce0ee8b1f01c632cc6b78d191a2532ce5ea8c550a2a35e42af800d196600e26bccbd50a2a14a41cb85dd1aee35fc69a837505a6076c01c846f08e615642a485db1aea199c5908603127235e42da4d3597aa363a0eecb1f1a6a364443185070a1207d40628207083a07740064d9181c62c7c7238d909a6b2c7c0718b8f1a6a038c58f8b8f1b1e141416a4e47900a14147174e4582fa08da721ce2b12c139061f1872c9a27141c28484391a2538fe06282da9c7b0a740088063140138ee23784730bb538e66d8818b00712b460ea8150810f1c143178ad1010d38de17889129c6b1d143a1855f16361a62683cd0711f138ce48d831111e938c617880869c5f078416d4e2d964227046e685b10f12228c40589369c5728f44b5880a9c5300e40c48db0854324d446b8913126e0a844764e258cb223e26d8cdb1007137962b080389b0f18846ff869c9993379404249bb806e26ea333ccc91366361c3334e1f9c4a36760c7828e963f387c1d285fd0c0617dc58f893b1b7e36566c18d9c963f0e942fb86030bfa0e9c01482ff14b6387c0718e291b2a35d458f893b1bb6010455a4b1f85622c7a714c3a50bee180c2fe83f1074e00a417f8dbd14b6387c0718cf91c5236cc6ec4e299c4a2c7e1488c8f0a192346450889b16062a7c4f08b1f0ffe2342713c069121d389637e82b50819387e70f8e238bee0e92710c8df110e246a70fc0e314460e9c1d28029005617f43018e1f0eca1d143a18d530ac21edc1bc837d057604ea6eec9011b9a24d46ee89389c3f240449a893916e7235c489863b16e5387649a8e1b8dd224ba70ccbb1125d288e3b18a22998b33144fc4e1792f61c7270ac97b0e3a0b9c487897111f92cd60b98b3496cf0b9c5b3490d8e3a1c6459d862f121a27e448f4e138d7e0dfa708c62f0d592a065578a81121536562a38d949c1f01044864e0d8082242a705c0490019310e621890e97db2fb44874de58236044c2854a81951e24324baca8112ea37944834c05883a3012676c24b041907760ee8cec9af707740a84ced8c462edc67643df92b224a45d98d7b07bd1ef6284850d0abe1ef24a0c941152a231a6b9c92b119623e46b9888296cf0bc447e40e581ca2d9a704c8eb0ce623d2703c189052d133649a892f126613344914e0585ce2402613c0ef184d380e6ff80389c0338044764b1980722c640064e01860e244a6ffc621045e189a6fecdfd0cbe23e44df890c9bfb24244df88f49bf7058c0a84cb98e461c743848cb89bf3030c0064df78c7631fa6fac8fd0622239a61ac13318690116022800c83af02ec06181d700592a064908915123225ec54041d783ae003262cc94312a631645094df1851e00340c480389bdb0c6c4764dad831e0a5a522c961148a25ac58743ef87e20fbc2c84b1f91ee2c7c50e4c5992160c2c48e49698e3a2c3c59d43e387c6197c32c895887c7256c334895e81c70f8c6f889690da20e3c1c8800b01c6111428883970bba0ea46de85fd0c0617dc6f686951b5a009c2938df5065633e462c4df5807237ce2a4847498b335dc62c4dad860a00b405f852301e6143c5c68d830a5236cc6d64ded80160d041978ded04c6143c07382d1059a0a2c0164df194b6038a1d1c5fd07452f76116822704192e3619d8bdc92d30e443138da712d20b44287811d171937be2d887891406228c43f86ad161e257a6f6c341132d37ae0ec86268da304743684de98ab637a44e787409bd3156c2614de789fe1884239869c9bcb212c48147cb8e120b9c3e58acc9ba7002420f8dd28ea71d4c3ab891e9bc736fc49d4de18a4600b26ecc901008224ea6e7c937127620e449a4351806a0d421b4cb6511390d9e1b383690b3133b60a8800c960f1da467643e387c6038c6ec84ff1b9e047452d800b160d1f2e3e582c69bbf012c0064ddd8e12167462d4dd78ea21d3c48c4351806e0d426eac9c11ba91b4601a81150f7a143a1f1c0e3088a0ea452d8dbd07c60bfc28883970bba2bfc6eb8dd9023a1b4401c85490bfa17dc6c18c5993823162368c5110bba17f430185f70da2270457f8c591bb71d3449c44918922237a6ecc0e305fe296c0048dd39ba6143a62ccb2118b1362e6c588a09baf00246e985dd0a1e047439e873f0abe152c50580390bb6089c19b8b210d8e27046b58dc89bab27c438c4dd381ce04540644d3590c60032071c0e305fe141c69a8620960f2c1c01c4dd1822a14226e7c2350c4135be4318d6f0a0d371601c846b18a936be1338d429afb132426184dd0639310e6d78c7e91a3242462188d099f335f467c875b124136de02089029b5f) (ReplayFast.packedGroup 6 0x99c1634c2d9a3e34da615c2f903fe0b4a57cc70515f12b462118c5484ef09dc59b4a918a0a29be1ca800c948b157c675469d900a07840a8841d0c4608cc34e4a3b94761cba4f2c3bd072927262848507017e104c01649698a2210042834245818e218c10b824505a91ff610b87fc91a30be41ba8ad08ffb0eb416a47ad9b4e1ff233cc5211bc112466d383f0887331a426443f18cf6329a1f1c41d0cf218821c8c2f50e390dc633889d0849327443f0824885ff106401c42a180562a4214ac2070605073e28780c703aa074c00683c7049503260e7844507220322125c039018a143a071c2a11275032612580e30192288c65640c98872073c22283a90c060dc41d3800b00120fc46de82ff0496144407183970bba32b42878523191e032401a80330216361c0c9859912a21d2c37e876f148a0a541f188d112d110e60e784450752180c1b883a71b7a0bfc3d6824b0a22038c1cb85dd195a143c2918cd3018a00b46ba8deb0d2a11d401c81d308721a544e08d77164233e45228dd507c6124443485c302d608dc11c8dee936714d449749599266120c49147b791ae05cc476458592c225c448e43a18b3a1e9a1c8c5f70751092e0e7844506e20e44071824b14460ea430183a089ff254c3af891c8743149c6e6802701da03cc3db424b839e11141b883910e96038c6c185230b0a33e401685b9049633721c8c1cf0a0213fc294844501c60e5c2ee83910742151c2ad85591366180c2fb8d8712b2149c07982d493672dfc0e748ff9a3e0b5a35ec93911ae24dc242891287430e840718a230722073c28084450a220e5c2ee8527004e03b407983a90c0617dc3db82d51bb90e861c881cf088a038c1d089bb074e0ea4293800b0c0617dc0138de703ca30b435e47bd86fa1bf41bb43a18722073c27f8529088a14441cb85dd0b720ea46ff85f7148a35dc5a78dd511590e460e7844506e317f41d442c3845e08ac2ed41dd897a22820e7c1cf0722141c1b881cf0722077400480e3072e17741d082c30f7a15845378c2b004e038447f86030bee1edc59089c11b9a37223dbc76506fa1edc3a148ff8f7a29bc01483a8911b2bfc6e142c387420dc429481cf072207741cb85dd058623fc6c1888d0c0617dc4acc93b1ade365437182e7121123fe1618391001236f444683f10a1a29bc07086ef0b352236019888d0a190b0e57f8529072e17742dc8d8310521af430185f912762c841f18d75169e26cc6b7890112b236ac45682c310ea272235ec5dd1b061af42fb8dca8d7b0e5c35e48298ab2157401c47bb8dca01a235ec9c11b061af471380691b6e383470788ff0f76241a35ec6cf0b621e244518c430dca31fc481466788e61a6a2dcc54907bf153401c43a186e2073c1c880e30a1a145405f85b907421d2c6c18dcd0abe27921d0c5b9039e0e4428680bf0a2a0dc40ee80e3072e177435e86670abe156c01c83a10c0617e470c8d65105232cc499870507bd32ce59089c11b16358a1d0c3970bba0e846594cc98cae24da659c605143b1bbc69146678d7a16e40e783910a1a02fc28a83710a52077407183970bba199c50e85f919660acc6544cb39aee24ec6d98dab1a0e06747194a1d806e15ac3e2838f00120e5c2ee8a1d07430e842fb802d1c5a074c63dc2dd05a528761d4801d00561bd437b84c700b20c0c05482d3010608ac1474667872214541cb85dd0072156433385290722145401c84730ab2143405f87c50016002450e86f50dee0a4414780591992064c05485f700391af60e783910a1a02fc28a837101c61af42af876513cb00e469180130873002c0b28605074210e235ec5b9039e0e4428a83710a52077407183970bba279435e85f90572093c6b782dd17031bbc1bc46bd9aee0e5c2ee86ef0dee16d416e89c10d792a3e4f08a8f126d279629483970bba00e4239855913ca199e30185f90ccd27966bb800b072e177450e82b1051e064c4e085f7075200ac0f289e505a528761c7800b179624ec6bb83970bba2d3c4578b0313822c842d845b986e2038c51185b91bb624ea2dcc1cf072214542a4803903ba038c5118d770a8e0dc429483970bba28742dc85f913822c846ba893b1b1a39022dcc3910a2a152401c8a231aee151c28680bf0a520e5c2ee8dbd0dea16e46dc8b4f1c3e2d4458f4b4f9aea39022dcc9c1115e2c0c2dc4a1d8a520e5c2ee876f143a17e415c824f170235ba50ec9c10ede35dc1cb85dd0dee16d44f2c2dd0d7b16e43c488a31b8516e650e85b911c116d6169822306f110e668f843900590dc60e7839106e217f400485b48c6f27943a145b5875200a431b43ef9bae255c3ae892086e3073c1c88515196624ec1b88c7b03610dc62fe83a90056073c1c885151966143405f81dd18f6038c1f785b50ab200e437783710d7916d6005856b006e079435e43ef8be617f40e7839103ba1454659893b0bfe36f46bb8b210a52038c1cb85dd0eda0fbc2ac803904a61bdc3638655176e0a3c6d9872d115e2c0c2da43ef92762d3c1f74cb38abe2cc401c4c7b839e0e442a68549007237fc0718a230be6151c6ba85fd072e177449d83ef87de24da625c29d04ca216a602c75112251af618182d28b271af42c94a6d91da29b445f4bd582be235a5c7c2f908712c7e39883a3151e341a21cc1d319d90fbe497892318f624d21b8c22306e1))) (q (q (ReplayFast.packedGroup 6 0x24c6318bd904b62ad271ec93b117e244c70a8bff08ad38d6480893307de389e49d892f122614d46624b35920224bc2ce8b3498c70ae455a4bd995f62f642934afb88922bea5ecc0f301da0e0257dc4410d952ad64dc893293bf1d3c49d49b9920224ec3a78068905b2e7404f43eb8f1613f210ecbad08ad024e0498934800b05640024043860e010a049c09315f6277c10e89b90c060fac26d805d098618743a58765164e2ad449c863b18fe22845818aa31012233c46986eb14e508764ef8093043a180c49c863b0d6f240446b882d11d908764ef80930bba1adc49c89010b3a1c24173863b164e244c4768923109e1d6c14d8d411142371c2158bd9007a03441cd839d04391ade48085dd01262bec3b287410caa24e431d8745066e277c6b386b7131f263c23685070a221c246dc82e710d227c439046b792721adc63149df95f6024c2ee81b113be389c3b187411c5a195449c892f0dd2269a4efc9df07d6136c03f808109860f041de861d0072003437e834513f9277e4ef89750df61d1464f8c9d1a75389e7138e2d8c062dce49c8b731201389e2ee86050566003e70c8dcd125e003c4804dcf8a12141c6348d7c9b4311243294cfd8dc624ea4efc9750df6277a631c93712462afe4998abf125d26e64ba86fb0e8a277c3a08da1193a26e257dc09307c12b1e3ad8c62934f18ec48089131b721d6c5638c62931f1da401c472799fa1c621f0c939033a24ea0dcc9330eb224e2007c6e9126624e44918913090618ec1d88c631142228c5818afb153e2b7c35283e1143229fc0a9800f03711ade3b287450e820cdc19c898e83631d945264093926a1adc51b893b0362024c3a889130bfa383448085ff0bfa17744d38dcf124624bc171c6e30762316446b88bf055622243f787e9134a0b8c39383a0934f17fc2fe80d9124624bc2ce86e30762235c47687b7117e09b460c82a5134e29b2711cdcf01b1024e35b81b1146e25ec04989010bfe1b8c6a8c8d71226221c153830b1aa1384e41887cc812724042fe8e0d1246024c59380d9125e1b8c2ff85dd095f235c47687b717aa38f445f40d98ed617f42ff801d057604dc27180a70b322c5408c8e12812715bc2748dcf125e17fc2ee83b118b2014e2ce86e311ae2f5445f826705ce0aac42d8b17019e191c32287e90fe2056c17187a313fe014c06c84af0125373e15885fd0bfe007409b84e3014e02a42c980710a46016262cc4d1117d06c60d886e30d6e28dc2ff8dc092eb373c26247a798b219a44ba46b7926a1e9c35b85ff1266240449d874f0dc601a2174cd75164224cc4978901124624ec64b853510961d3c1d788ad05d236aa70fc8a11331383e480893711da235c319882c8f4f1adc2ff85fd0bba383449789351aea248c5908c970f4e21a4501893711ae18cc4044ded9bda2402706c4d7140a373e2618c6919f536ae2558d7516421e9c4d288b11b9d325e49b866912751ade3b08a450d6e1d145928dab164217fc2fe892f126a359c4808b359226248c4768b3511ad277e3a089df0e891d1e34c874693bf277c64b4cfb8a0e33ec287487d90e621f26a0c26d0e120b8463183071a8130fe11e8663187d380e23684229bff254c09588c89bdf37bc49a49a9926a24bc4d488ec9b1300d46c44def8cae3042217c307105d0ede21783b6950f11c42368a6e8d3300d401986988ed31da461b479f8d1a1e7a4c9c6791326141a4efc47113bd01260248a870a1e10ec2844deb85421422538c5a514e1379e20e886a965708d45954de18e8a08d469d4ddd883a222a6ebc10f0232029a6afc4171abd36be3848dae9bab11242834b3587622cd44d38c189b970d0c122800c9b93042c01c4c4f8876143a621c9350f6e29b251ec709188525ae280821681bf280c4f8887501bd20b613682e7189d20463cc83e288171c4c4b541f7867e204206fc705161e28f4405863318ba10bc16e80df03ee0b4c3c881c5105a184c20586189b77221c46b4db9926a24bc1d089228d6f156c6c58a450d6e1a146d080389b5729146d54db7868a1d0a6d5c7410d6e1a1469d4da18ab6046408a8da10a1d36a648089370c66318c4894da187d610e26ccc3411b2b2cfc0064d91948a2ca26c7c71b1b1b1c244804d8b8ab61d023a3c3390ac21d1a41cc073001908464d28adf0cc62d5c10886ac9027204c41c4aa183b2317a424caa11091123e290848f0b21361e0ce89389aff33bc05f8b91845a0b524b5c2670f4520ce0e982d286fb347c195837c8a771c2c5c842e9940627c406b82e88a73347c68a42e985d220ca0f9c63512d607ca1b8c51b0c8a2c2a165c7030a7214ec16588330f220dc439742e98c8e0ba44cc4d79856e04dc1c04d6f882e2012674c24519d200e26b6c41f07c612441254835817e143a243c835090d3596063824513ea0b6c2ae81df007135463f680fc974319bc1da85c0890f25b424381250af90bce0ae896b05e5279620f89e488a311442e0483385962e82256c833090d0bce32382f3133105c60b8867116ad0ede21985b08717116c256838b076d34d608580e181c204e2218c66f0861341e5ea8c5c99db057c62e496990ea27c45878969041d337603f83bd001903fe249802c808709b46cc8a7301fe010c4d14cb38a9a142262ac877116112a6038800c800b001425443eb89920fac2624c4385ce) (ReplayFast.packedGroup 6 0x7ce38281f287431ba41d04aab8dd62aaa0b8c5e302e132de08e8dd0991b1c1468e4c198dd630624bbc55112ed30f63a78c8c8a771b8c29d4c0d8d1e36623b4c5570ed12eb66e288629753374c63044d98e12366a157c4d9055d2e9624a8ba48f8f1b9c3e340938a8e024a5d0c46f1b492cf61058c3c965719844b64b25898a335c2644aeb95462a924a0c94111e92a964978913117e10bc4764a7789b6131466e84c28c3b18744804a7387de3702525c6cb0eee125a515caeb127527be5d4892e93bf277c49949a78256204a495c7410e8a291434284388bcf179c2f485e511c5179e49585e711a90da649c893706d2370a4c7cbb7038125f62518a7690db1ffc479482f927624cc4768ded117e1d3c41e8aa515051e9e271879c81c3165c070850a8f3b0af4380469f913627843d3893a8c3b24cc4978913127622fc1858457175a284a205c91305c2373449b8b21111a102c44d44ef9b121d221f5c0ed023d033670088ed122622fc1518933125e244c47688bf019a203421743878ed612543ce870086cf1dac26f87010d3e13ba049c4d7098a334c3b1861c800b24d40498005070e15441f040939202024c49a41b18ede138c15d870081270fac1c3809303620f82049c00507d60e1c0498cbf1ace1dbc49c819d0c7624ec5118741066e19544c74093800a0fac1c3809307c21dbc26f870114461da419b83670f6b122c01c442f84da0a8c21743eb870e00140498901126a24e46c3892f12261c242ef859d0c7624ec374875b05c21d8c3a0871b0caa228445189a716062a7c56f84df0b6217043558397075611dc1fa4387800a0e1c1f5479d8d3e16642c880ed021a04e234fc76b092a292c2c8809d196d13be3b584950b3216440768679027200d401984ef0d961b24325869e870f1dac49a8387056232ec15c82bb11da2c9c4918a530dd612bc706892e870f24d4480829912261ed41c384c500ba1544133893b0dc60c2c6a880fd05662a8c53988ec870f240449a892f0dd20e1c1598d510f3a24ea1c3c935125e1ba448087b512260b8438482990ed615bc4768e0104da21b41c384950b3216440768511105d21b648082bd1aa2383c51b893a905f244c45f8139105e043c3fb8a2313e224ec3a8871c8f6b244c1708935053215bc26f84d709c624bc37483870566354446b826710b624ec3198a37126d0e1e49a892f0dd213a4436838687d7240400280930ed61c0427184df0036135c1f587b512fa208449a82e394a6248c49782e3127525f600280930ed61c0426b83eb0f6a138c26f801b0ade13a441089350996014e5298709124624bc49d83b100a5208612d81c10386052c68781670702082441049758b3a1fdc3fd8aa3108e269445784a109462e8450c897d13451ed63b58a23148a2c921f5c00501261dac38084d70f6a359c1f589350ed61c0427184d709be21b648988bf1c0223b4491892f0ea20a8c13685e1127620bc51b89b70ff624dc32a89a510d91ed6049876b0e02138c26b84df0f3a35d449a801b122622fc491892f12760aa41d885e11aa20c2c07e8a9f033e28640a98c0c8f3b1dac6c88a2287d70014049876b0e02138c26b84df0ade13a41c3c709126a244c45f8e0111da248c497859d05c209b415185e1105e1fdc50189f11006035c4fc80d383de034c16442cb9272223c46b400599fa06e448082cb000a33f417383871136100c6c743878e121d943a283050e821e346cd80ab0a1e11b4595400599fa3734002893503472404499891312722dcc384884f05660af44538e0107d622fa002ccfd0596024c3da897712ea137449a80050d9a24e400d89011266244c5b98923117e0b9c31d85df109e0aa445088a308562b7c0a9879d14f900163da84ab19fa13a4480891312722dcc17387090c7616742ef884f04ce28ac45088bf16061fb43d282a903461a942d8838700091ed670e8933126a363467e80931b9a2404497891312722dcc173859d0bbe213c1338c3f001e228445288a713de2c0c3f687a510b21e2c6b488bf0d4a128425182a906de0b94095816102b21de41848b3d0f6a15fa21cc4db0072045408c84390a1d33f616589b70d0a195451b8aff0ec229143a28039022a0ce42878509080214446318da919fa1d741788a7512a533f647e891d05ce29d2631c8a310ee083c49b4bd187c224d2165c2cb126928ae04984dd12ea27be2728017100f32b465883fe85970b2c1f042e98f4a03f2165c2cb126500be01780fc859724d467e893b05d20fbc631897b1202244c133830b0a1202ac5158d431006201c3228647115a229c1658b408f4f0fbc3d342e985d20a6415c82b11b6626e4483895711ba23cc6828889063627bc56142e99266318c5e882e912692f46049876d0e02136c28485071b9e31a42648081191e00a401380e5066200e420e846d08c2194436042e99aea024c3b6870118c6142428380ab125e0ba42728b591202099c4bd82e7127626e43a7825b06fe0c145e842e9924635d44bd85e113720ba412d8417083a125c365861b0d91318e6f1893318c61db43a585111c4e1bc43798975098a33ec21d852701e203b44808069115238f2713cc630eda1d2c2888e2698c7378c6318e3501261c04288893307de24044dc82bd1c79389e71389009c6b144471a84dd126624041f78e3c9c6b144471a4c639bc6)) (q (ReplayFast.packedGroup 6 0x29ea251c00f09462f42584c7b714f52afe1588c868b1b244c49c893b126e163446b49b18ca636844d846b38bca1aca032c06509690d7e10b81e4847b0c3411e835e948335540524a33817e0b6a06ec26505360374174498584ca1e92092c9330ebe3864491895914fe30bc09285370afd147646b82a711da1edc13289848a37147428d8c2e81ab035460f44a3894626ac4c08039097b12f40638be29303031471780330ac2372c3cfc41f049512f634781df181a107c31444a38abe300c20e868d12fe143c1508da105a218921f1ce2f001905ee1f18bd1038e0f8c007892f126a24e40bd8705126e12f425189810f3e15ce1508da0897b0d043478ca682f7177c31d891305e2167461f884f11422c0c54f84bd0d4a235c0ac84a111da0cfc1598c8702d6060c0bd84a3180624da251c0390ac21f3a250ca9f1546099403387a50942128c2b9877d0b8219843d0497d95ba085c652804a8f7f0a4465182968f271cc439683050caa2cfa174c70304ca0c4414d82e887c724bc3c9897d0f7e24ec235852907de35d40078a3310220f8c05f862b0a1a066416a83050f931c0c3e48d6294670fbc49a89331226325c49b82f1109628e4405497d925e1e4c3df800f106a25f449d46698a2224dc28386690802266a41ac41d106a204250cc2650fc51efe3c9800f143215ac4dd8add022e046c08e819905b6085c2868303005203bc02587be94331e4c00787cf127600e4433892f12fb0fbc49a8933192e24dc4258969115922364978935122623b464b8923062217846d548678922192c3cc81f5033235fa417c13d01d635fa410c92111f60a6c13282f112ba23946da885b0c5612423e7c033018a1424287843b03320a8429382d901e233a43dfc7bf0846002c0f247bf883e0784006479d925e24cc48988ed127628cc51c89708f27003c39ccb310ec229146f287611662364c3a246b789c62c52357c70f04da2e1a34fc869183119ae1a280b6864f0ae45ba40dd81ba2612007c00f1269034e2ff879c801f003c480405389be0c9a007c005001e152c2a4854d0a52014c069443380e217f426f849515ce0b8e00c8c4880e31dbc0d881370576138c20585ff003a2c5405480a700e200e402c82530662309a029c03900a624ec3a6893904a61dbc219869f12761d3449c801b0cd60b8a029c93b1b0e13a4129876f0866014c34fc1b1026e0aec27185ff06fe00741988b1480a715bc00d80530cd717fc31b4053924624bc62c80528c6f0ae44108ae68867094c3b785fd09be2dac3808ae70cf60ac470740d39aea15bc27480d287c31dac2fe849514810da6128866a81a7099c489893b05be1d443878cc50616331c5a08433115a27c440180d2801f003c172c59d1269068e3b682b904b61e4c2b5811d0d5d021e3648b390d85003e49a8005001e021c0d183e0810f071c2b0855f0346021a0f7c3371931021e3b2890100720cdc3a186550d1e24dc3898267126624bc49c82e70eb2021c3178abf1b86072c45088a316061e9443b897d03de29c20d1c76d05ca35d452281a285cb2404172836888170aec2728bda85cb0aec3b682e513be01a412d85ff0f2615ac08e8cdc86d30b943b6892f105e277c034825b0bfe1e4c670856a85cb157c0d1c561007203d619b80b6801f386c00740b78ec21a143a1404389ca005c3018b530ad6046c0888818801f001448080b70abe010c6b5893905ca03d449c89131ad6068c5b9863b0bbe003c6e38e2d09ca347400b83970e720fec1ff8c470886126a07ac91305ce14a445f82a90e12213c31d85df187e228445288a708561fb442c878b02c203d2172c933125e24e417387091ad6102c4468369126e2284451862f0cae2c0c43b8a71010e072c4be81ef902e0f7458440f5926635a445f82a902560b9418488668087240402180b787de1c24133852909d2244c49d892f126633145a08cc706161444219851d115e22b43d289f11006128c26c81ef01561e4428687bf08d602dc07a856a8087010c2af85610c6d19ae2ff86c28c6f1d8433b87430c6e03341a482270cd617fc2fe8b348cd71b0c364862b1672347435b4637993e00e2021c0430e121a7c1f78da88087157c2b08042876712841d98a988087010c09fc9130eba24ca021c70904ce36a4450889b114e2c0c3f68aa3153e1e943c5878d0ec20b9c3848913125e24cc49b88870942128c46b86371a3a248c1d885e10742286462e866b043e010c09f87ce8c6f244c3b088bf06de0c1431b4cdd825e0dfa31fc63f02c2274a218c5e3086112be37484ae99570b04655458d8c5a16321dac6e90769335e3ad8cdc981f0d146074b83823a335a53dc70b14f51d563aa8b82874317841d041718dc605c267ec6871b16305c50887410aca33f268ec60309ca1e72682c6870ec61d042a585550e86047467eca0b0bb600e411686291b4e10f421044058e1a1012021c6eb008512be2f084ae8b1f011c2c749ed8dce27b2410c77110412c7e3928b1e99d3031c6744cab8eba34b25a7c5a519551636385858c921b1c945a747cb84ce1f2a22acaff12190ed61da8454875f1b8c1d74b478e1e2d1a61fc5df187d08462ef821081b303640d842f38ea20bca66ec7051c6116d619585b4998b1d446624c0f8d26303a66bc0331a8929ee3718a7a99771db465d43e98aa20fa2663c751198d) (ReplayFast.packedGroup 6 0xa8402280e308320cb4195803903ca0eb400682ff078e19a21d6c0c7075a317a20cc0451642060c0718bd10eda05746e782a11b6613a4122849b0ffa003405f8d7d0a4e0eac1e38449088200e41298afb0d8e177432a893513be24dc2e083c181be21a2022c18301c6057420c84db0782102c3c384c5188a25d418e80450ffa001c19680828783057420c84bf01c60f042ac855d091200e419581df194e14e45db802b082e05a43138db1088e279400643c189b6130c26283c1077a01140f08d5900720cac34e8ca7185620160b48b1a808b00340228d65065633a220cc4bf0306038c0ae8bd108321e1e2ac855d00720cac1f844898aba15643c38d64883305746e782a10912106400581e1106a05a41e881511afa065c1d683ae883310643248d6d001910660ae84191b9d1f261968787865600e225fc01301c5126e01a8033018a092c0f2843b11fd12266b280c7065a0cac4fa80388833149c162c0bf124e143a0c1c0e3065205741588a1701020a3c5dc81830ab20b1401c418393be060c0718329056205745dc8a170102126c147841916421ff45ac816b17a224ec3b68dbf06fe0dec12982dd1a3e00e442b840f0912228454f89350f0e12fc23a865514a6170a3c3c701098617744b3449b89b629dc62289fd0071106629c802b082e07d4224880517e10b16112822b05b62d641bf876d17a1060e0ae80e30562285c0408329112e1e1c5538c770072003420c83c70a1e141c05f852708821114224847510f21a543b6825b0bfe1b2a071c15d01c60014294818307de15745e882c51b5225446d983ef1136278424d42c59b660fbc4bd82c5115a126e512893a858b25ec1f789f11006358c3158901145628f40e28d170c45060e071818305890a4e03c82b505262ee20c1c3ef02ba038c002855d0ab214a4159803903060a3c3e4893b093636a23e4c30500720fbc49d8da70c5624d437187c88e2f09440c181c087f722b41d9c9f11b510b1649d89331b7e26e20becb5f1265038e5e8815d02fa0fbc07183ef17a20b142fe815d09b605f41d9801910ce35dc496852910520cec53d89a7077a0fec1cb871712ba2484472896105e2208238bc49b10ae358c1788717161e247224dc89b13c2126c49a49a7966600342608e06925b136c53b8c450f9e34f471481fb199605a2433c47d1052219a410c5e31c5514ee51c8856875f2e4416c42c582fa2f440ae83ef0a76038e0718db307de0b1429485590aba0ebc3a3c821007114ee1f7817d17a205741d9853b1276244c178892310ae2284300c8bf14aa2f540cf453b82ba0b14414847d86760fc20f9c6cb0d8208a412e417d927605745e881f308fa24b41f78d771b6605f429485590aba14ec26d82bd002e00e4128882f0c022064054822b00e6358402c417d89b61d1c62284c3098a0af43e783bd00e600e4006825102fa180223ec15d17a207cc26d83ef125a36cc23e886790ce31145ba492d89b60acc3c3892d154e311452f4969801a020c5c441f383e624ea42bc9990f7318cc49b46699afa143a0f9c1f31b662f441f7815d0cd235dc3dc84dd122624dc47682f110160c44132829b102727c44f647b9926a24cc1f78913126e22fc4768b4d05e2269a334c15d058a11f629485590aba0ebe48988ed00720c44248862b0f910b164338b8683e724d40ae892d00ba2f441598aa70f0e2e1c1f783af0dc624cc4898937192e22fc4918b5f025618cc4b482a90bc20bc433480d50f7221a440981f3199e11f442b82c50d2d24b63c382b3151a1324592829102fe143c19e8a0b018e24b25c3c83516eb1f3c01c478785662a9c41443af85660eba29dc7870a7638cc3984787922623b418888bf05e21e1a5b9c15303792b8e26184c512ea0f045714b5f9246134c45f47ad8986131463487ac8a7714ec1d1449b8a7624da21fc3fd07f610fc24d47359bfa2d7c6fa873496d71dcc68e4b4d92262ce645f82a311d92afe55f891c966b29ac4894927883e00322f3c5e712b6237c2f8892695c70c7456dc50f15c614223a3c4c5188a01243a3485f8566217a03fc07f00192afe4a98dff176615fa553c33b1951121647b88e911f212144674a6b853629aa53dc0c7076601fc19d804b05aa03bc02d49a78622269a4d4c4c3098a0124234850e92eb130c26283930f5b0c74287469d8d3a1eb4425c20702d120ae10481688ff7130c63485068e8f131462287cf0105082e10583028947082c4d843af875e28ba1d9ca2f056a0ebe5dc85591a790a4e505829282bb05744974323954e1cba0bdc0210e390576251800f0e7224d40ae817b001e0c8c0098933126e235c49d89df0f6e178c53d432382ba05ec251800f06520ac4147816b0646004c49989371276277c52a8a7a86470ca41588291051e102c60a87fd05b6085c4dd8ac882bb24d425187471aea05ec00780131266235c49d89df11da16742f1829d0e0614d41328323081635a462187f70ff62a8c50189a5115e2d340ae8aab105610c2191c8ed04ca24cc29a8703053a178c2ce8e1912460ecc1d883af12ea30644d48869134a2a7c1918a0311622d340ae843110951d1e0bd800f06520ac41478539005200ac3248d6f1ab62fc468b85ff03462b6a251c17b001e128c5e88765065e1d143a387430abe2edc55f8b15858224d4009893911ae04144764a7b8a6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x311465d848f00720cac0da41898a8e131407187fb18d2148433c8d1f039e0b4c194832b0f5a00e409b84630b31036602280710a8e135c26280d917a217f41c3417f8c060af461440e3818a04643fe40d980e201142a38cd309ae1fec63485110a4619e428781cf018a03643d68bd1106a18946bb8e371b6a161449688a081b30114038854719a631a428780c509ae1fec2918511145e04e45e8876b0b3212340c489131276248c30088a112e101c602280e302fe03642a4854d00e210cc5e8407197a218dc03884ae81b3038c02280d919762f420dacd1f0ffa09140db82d3018a02fc34a864d07750366071817f008a06d400e80d917a106de4d38538836b004c071417f808a1dbc19482b1142e0a3c0da85b905620ca4022876f132605fc09b84e1091e347c1bd41b58456089416d837f026e30520bfc2b1065201143b787fd13262e740d8813709c6388c0db80a881c701145e8876b01c615242a681ff02fe137c2fe84950e02312425f81b5057e0274029896b0cf106d62fe84bf0cf606d20bfc1ff008a038c2a685490a522f446ba817f0b721d1c602879f07e21244182862b0f32223416e8d7e82ff07fc02280e30a9a15242948bd10ed617fc41a801b00720944126817f097e355c5f38493037a0da4104865082ff09442ff85c102fe19941b4424d9aea0fc424881df060a18ac3cc893b125633ba0ffc04501c615245e8876b03fe137c2fe84950e02241462441ff808a038c2a4854d03122f4427485b908fa0cec49d8a55164235d46028935126e325c1e08db8831326e401c40e397a2011435b818901c62014071804517a2062435b876b1aea17fc41a801b049a0c1449d82970a22148c33c8257104219543618209041607fc0de82d9018a355a14bc8350bfe1dac28480c51a6a0d3c6ab859504a23362126c8350bfe1dac3fe80c5017e34d40bf8039091a10e42cc86790df2095c0e182090eed05fe12885c10d86206c2f3865081c701145e8818901c605fc35b8a55091a1dac21c85111aee244c17886c6831317f41b340e3808a038c01c833b048a1ff45e8876b07a609344c98d35182a1be42cc8595052e124c2818189075229ba126c3d30d6e01140718039067609145e8876b09c60ad43808df1051e2edc1268dbd072a100449d8935122624dc64b899a82ff01140718bd10ed617fc4dc883506ce00e424689e5018e34d460a8597151a148433c817f0752095c54386c893cb1424287867904ae293a4c9c7fd182a0a4235bcbd1008a0f4432584910d6d20d63b585ff0f4d1ade41a80391aea031419889930a120c140ec864b0a220b64311893b05ba195435b49b985662a9a4d3c02b0a4207d24c7c017057a365a312cd170f321892171c76f09be0c9c0d882e2877707ec01688d1171e00341dd8038836b17f40da80390d921b2c11789818cca082c16944bf97ce12fc1a7467b8bfa06d401c867b0d9125d62d286128777122c1dd82ff1be525a62a6833092cf28cc14a40d981b212be4768265125e24d4257892281b303642a683e28c6f1dac2ff86370f4e006a496caa3126a1474489492b85ba3014446c7030e6228e44cc4867982a0b6a363cd750b0a228454f8935192e36e22c2ca750b0909363b584390cf2074c12686c7167a0b4a419cce9001910e621c84e30b21208671b86b6900b36d43cfc9130ea222323c3c93b0d6f301434ec70318d9097612e81f904060b4a34bc20902cd181633c89c88bcf082c41945c1806600dc1178bb705b60b4c0de80bf052914ee3a88b00897f089c36444398b2e34d4284441990c6076c0e989c900190fa64498378836f18140db837e87c70aec09b86b687a319e40fa43ad84ca0a6c0bd433182ba031412283e282bb00cc01a879e81c7031419e82170cf232ca022c15d008a156c002881d01c6060c3b0892b1bd21d120cac32f0e89038e2ad83e9032a1bc46c5874506820cfc4e780e3087108de4898af9126d065601a89a10686260434c4183806a1f3a071c46d0cd101160ae80e3008a00142ac855d046e136c5e8818315ce065211bc15d008a00142ae855901c62f440c18db3156a1db415c8ae704b617fc26e80870036263a0c1c76d05620a4c0c141959b662ad20c1c03904a60cc45bc40df8052009c3294073846618a2022c0e302ba060c25f807309b601142ac855d162a1db420585fd0032037c4b4803903b60cac12982d31a3e0be4402881a81bf15742ac8009018e00e459983af09822a6a022c15d00e6136c022818301c62b8c2058bd080e7011425f818301c6057400e80df0a5215642ae83ad0eda24cc29d819500e60024414832b04a60f4411b80870dea1bdc2da837f1a3e0bec167813b08260164052850d098235721e8cdb30caa08bc16982dd0b821062039c3d100e6003229dc9331b6600e419581db05a60b7429d85c18e9e257447288fb1582312a29dc4190913325c49a40738eda031c01c83af0656094c17d82db045e021c37a86f7098e0dfc039813a883335dc49d83c78a761cb21d6cd830bce24ec49a8b09126d037e25f818301c605746e782a102d20eb400380df065a0cac0cb815105a2143c5928c690106137426140df875a002c0228b210306038c5e8876d02ba373c27487fd017e35f429383ab07a211c423184490d82177449a893b13be24dc06f88690d2d0eb60ae81831b9e) (ReplayFast.packedGroup 6 0xf4424c815d0416218c5508039167a262a0aec3d1004e00cc0ae8969001a33a4087805b0dde138c2cc401f830600144d383d1004e0d94019815d12d200346748119065a016c00f84dd14090d9624782450417003420f80390d16222a00fc0050306269c1e8802704162d4467c81d9006605744b4800d196e33a41828119021e2a84288805b05ba265432a801f0bae0f3c40c83638d3a258c49088e50c76218200fcb5119f205ac34e8963124223ec31d8c31003e307a105c363091e10cc1058d1486c70cf44b441f5818e10ec4314183800a060c2f981f50922001c0058a65087200d433f8a3f001e29242e98181031a053c693801d069e022c3b686c906d60d941b1870105b220b427340c180520302248c005030617cc21c867f0126174c28783c9192910e60c181f5000a17cc21c44758542149c0f280f318bd0f4e20e85e6830707d430083291b06126c0c18305196212444e086250dea24ec23a840108d2130c5a88939126e167c32c83d288eb00142fc85970b9e173423a4625800a024c283850f0a2218941e68d7c8c4b2d444e08d771b0624ec38c889b13c21cbc39889b306b9180624d8183006e00d40fa8005069e0634264800f0bf2165a2f3c6891395165e283850f05420b44438458597261632264c46d08d22a2a24dc183006e07d4002849b0652132423680930a0711a45e544c98306143c06384e889231244002449b800a07d40c18037006a0d3c24884e9018e218c1508199171912461b9841d0ae6141a21dcc4f15a5060e0fa87c9000a10ec2fc81830922002c00287cf1c7205a401582a115111246002843b0bf2060c00287cf007238e4415898a887707d40028439891e0cb43e7418383ea1f240028183087207d421d80c705a200346308573131110ee0fa850f0a1210ec20f85730a4e369c0788832830707d40028183091f06dc50589cf0ba9121611a869a87a71c2c1e944419c4a12121e9c61118aa2bc2162c2310bb507d600281f50be60f4c51f82c487a707d412280050be60f4c01a80370cfe003c0498a490ba60f24231800d0302053c1ba82db017e11043b68d1f1baa1b02220c5f304ba082c5a143d3800a17cc162c3d308821db412280050be60b1400681890542126c0db8039077e094c340808687a700142f983d30883299401c8419818a1ff21e9c245000a17cc162800d03120f4c1c9824b0a1e1a0405f85d50a4e089422484410d8906262838509018a06240db42c5848a10cc162879887a70a8400285f30bae174c3408bb703ca03140ffc19905ad07d600281ff048a07d41e98035079a130c26484dd01060ac414786f5031a32b454385d287a700140ff83d30ffa031401c8e3903b60b4c17c849087a700140fa824507a6091400284330ae6141c630861b1b2907d600281ff048a07d41508419006a00dc24784e90b0a003c2fc825f0a061ef461282bb170116161ba85039b0612bc49d44e9800a003465684e1879225ca20cc1f5000a07fc1228d830832138400584e90bee24ec1e784af052e0b4c117869a89d3001415082cd0d36124458d44e1883200140ff824503ea0a844e085111b06003424d803909c217dc70c893b1616229442c892f126624e44ac8c2089c3360c1f883bf126e2c3c4508b0302ce11c452b8d0688e30ae40c2824f037510660fa80050ae610ca0fac1ff000a218c0fa8471001a106428344af85ba215c44d89e1125e24cc49c8b11126d106601b846d0126103c2348a8b0bf2347c62685da83eb07fc43180050a0e142406281f50072106400684231c7200ac248c01302d1106620c89c905f20b4a0fac1ff10c631844af81f487a733cc26186f507e10eee14a8e3883ff0eec01b800503fe123c150819905a607940a78439001d07fe1dd8245000a0f4c2388507001a11a44e381fe891f15cc1b9447d8b3e24da238c037006a0bfc28344398bf207fa1e9c8630d1231846ca43bb8f9e00141dd8573033210e41698039045608bc67a81fe87771f3c3fe80bf048a00141dd85070072106416982951c7200341c983d288730014219c331131600e21f8c5d70ba608cc34d43d383fe0f062fc81850bad0eee1228005066231840068387967e1a2c01c43698d362f2a1b3c659126d0d765f78956859b17540c5814f1c7e00e214bc5db1632053c71f41ff83fe093649b82379272196449d41ff9b021af20e7c2b316b506de2eb8bb70ba506d61e789c7001906261c9800c812711b423485d2801f175423885d6800b0114007854b000a1ce404940d9948a00e2049c00f008a152c00282c114460d0c3b18741139e195419f8341103a024c06c84df091e26ac245868d08da16442cc864d0a1e144433c80c705a235541668d35131e098c106815302ca002c1d383f50bba038448d88d311d2041448f40e193822c8417880e10b661d6c42e895b11c623e44ea8aaa81b3003c022854b0ec61d040028a23067e0c1440e809313560364346846d08ce138c4e0864d0a0e143c2cc89130a22148433c80c705a20b3409082f112720ea4543875b183e229c3c58d3f06ba2ac411c896e81c71d6c44088a115262b5447040e193822c84582872281b30cfc6b3854b0e820d0c18289ab0d1a11b423380e11226144449c875b00e323b44f78236801f0114038800f0a8e0012038c04500e2151c26b8cd3098a038c06c876f0312)) (q (ReplayFast.packedGroup 6 0x123c0f28038829b001400f804b029a00cc105414d8be60424247814d001a00e40c1c15d144d05362f98109091e002401c82450d0205740c7876b13021b0a084c46f08e6174a025c109003e14a4002804b029a1bdc0c1855d018a047466f8e2f05ad060e002801f0212012c0a685f919f214a401c8e3903b60b6442582d31a7a060c49d86e7088223da0a6c14d0066031408e8e2f0d360b320a6c48f007238e40ed82d912ce0532025c0050212007c0ea82c500960b6401c80c504b2003420f85150ae6188406485cb10f1012e16281d5003e19340648b83000a17dc2fc801d0212007c2b58039052e12ec67984c1018e012c37b882f075e03bc053805a852f0a5c00242c5800a042400f82c507be0b664c5868b03be18a428284a3075d0b1600f854d0a8e00140ea81090a5200e416285cf05ae1bdc19d828e85af2d440c1cd7719f2060c4e08d62858b0754002864d01920a5e084801f05860a5c5138a9105b50a5e24282c4848b15ac67981b683ab0754084801f000a091414b856b036e123c6b28cf2852f09140ea801f018a0a5608e8259001a107c28a819905a9096608d811d12f9092e2b58be9036d09160ea8109003e00141f88245006626ec0ae848f144e33ca122c109003e00e4105c0c5023a08261af82da83ab0014084801f0a9a123c1ef81d503cb1a2c0ef8629144e249a0eac0050212007c2a6848f0a8e00e40ae8a2703aa36744d78dac83ab35dc00f854719f214a45a8818318f6370a0c7c229044a17520c1c89b13c22c7c49d415d845608bc2ea4109800a007c239846f0ba617e42ac8e3b006e00d408483d3031a0d3c0ae4109800a007c23784730ba611ac2a48037006a04241b9888b0ae6111c5d684e1001904262a48037006a193406484e1001a2eb4150819903ca317a00fc183000a007c08485f30ed619fc24680930d921b0410280708313251c47d8a83119905761ba82dd19f227046bb8b510b1a1c6c44d89e104121af2084c01f030609140c7800502ba060c00f81f5031204244e08d770a22148433c8d1f03aa0b4c1828329041509160c1815d000a007c0fa8189021227046bb800f012606340a585070a2219e44688305041724ec105821986ce24e2105cb511bb628ea0aec01f0306082c0ae818f8a0e1184672415d803e001410585f9030633e40fa81090312144433c81d502ba0544425818f05a505760c6815c841700140c1801f03ea04240c4800f012606040c685070a2205720fac3cd19a5057667c89c11aee057438c889b13c20cc2084c0050306007c0c48037021207d432680c909c2003406382450a1e0ca4236850283eb001404985070a1e1484063800d07920e542e984670752074e0d8876f09be0ff419380188213001400f81830312042432680c909c2003406380050bf21bd44d48cf9031e0912084c18319f2001400f8189089a0b0400780930a0e143c33c80c7001a0a141e483950ba6195435e85d30caa07ac2888108839b29b44974109872e38dc4e08cf91aee061c5a8871d1142226c58189e1126e167c64685b702b224ec34e8b1f0432042435881cc831310743448de700e319e4283401f8306001400f85f3041601c40058a650072031456d4071800a060c00f820b0ed617cc0fa800d0312181429080711a3e09640e98039065a294450340718306001400f820b03ea0034302829503a6092c1c9807083a717cc01981d3091e0b4a038c295000a007c2f98183041607d40c48511050a174c0db85d70d02031416a8305067a06445a88835127630140384295800a007c2f98183041607d40c48511001a1814142876b05ba080c59e86c30caa1a0401c80c50ffa0c1419e8b510f0d082e33a83d1040f076432586228377002c0038033065a1a6c14b418f860a16120a6c14b029a175424282d2803f063c0058183003e35dc00289c115b6031401c8e3903b6054c0dd85dd0bf217dc37786f702d200ac103849905a616d4672830519f2144438c88a11606163436785b28377002c56d80c50072062c0ed8e3907e2123c166822905a606ec103876f036205a415c81c10e020fb400d41bb8016030421185070a1e148c06283ba831f060c00f8005031e19342fc81f502ca003414281bb0c0a00ac5c782f900720314616820a850b33cc66941bb8376063a105c1f5001a17e40b2864d0a1e14241c9867906d2074c5ee82d68377082c00285f70bf200740c186ef0dea1bdc681828503762e745208d3483771ff41d781ba850b0a1414a87fc841700142fb81830182126416e8cf9003e17e46bb86ef0dea1bdc6728d030a2219e40fe82d916a2082a198c2090b090b6614282db052b36744d64285867606ee0878038831f007c0c1800507e207d4679800d03120e4c1df85110a4219e41258033091e063c32681bb0ede2e3c68f828502c906ee0c1867903a6148c16980050baa195414a815d045217040dd82bd0035063e0e98d77044a063c0c28b510c9a05941068b8f05ba33e4105c15d0e3a226c4f0858d04132d4449d872b163d057667c86bc803f060c002801f02ba17dc10583d10dde1bd4681810f007238e4104898a84170cc41c3415d803e07840c1800507a2009c0ae8305091e0cf419680c519f2142416c851105ba2654103865502a206042e88cd316a20d8a0aec3310866082471c401f800a007c2fb8183134e) (ReplayFast.packedGroup 6 0x15cc21e8653098a14240138c8e875b02dc19e800500661a4c0458cf104620eb43a0803705ae1bc4262433d816e00cc0028693011633c411883ad006e0cf41be882719250cf601b80050d2602dc67882310066022c1d682d715b60cf42fb848e86bf0f44483433d80661a4c6788741068a0cdc19e835f003a1bf42c780cc87a323cc4a989190c6635021e4ccaf1a910eb600485db0726109205bc55f0ac200e41d68005027a0f2460b8765016e12f448089391226235c153888e827b17e409e43c9800a1a3c2b0855f0ab608c4116848f192618a42fb8cbc875b0eb4002876504290eb61d68685000a336c05b40cd819a24021e3c5ed11b10eb61d68938877711fc53e43ad8116001449b890112261a4c2cf862d075a248c2fb8cd112260b7c700886111ae0ebe0c28cf4875b29a446b833d8bf20cf2167c5fb059d0ea64a9879711b90e964ac8938870f24bc49c89230d6a24d21bec033006e123c6a64375830e34421b5c50f08d20e4c56d4097856e025a1b4c7050c2226f46e1436386c6185a0ebc63b1b5d02ee63085070a12105c05d879903ad0d9e43e86aa848b156c01b83cd052a34cc122436581862b6a1b1c6d50c290d7e3a48295091d0d3e3a4834f068a061c01c84690bb10d3e19e8348841f2bfc4f888751b86083c59d433d8d2611e2198c9f112f236bc47e42ff89c200e216cc12f15d90b5e67d842315b600a464742cf830a1762166c12906b50b163a4811515b6143c161c3930ba50a5e0198749022a2b6c287800b07262f2a14ac69109dd0a2e33e89b684b30d14691424b83d20a2a122c42505fe1324006420b85e20eb2010c2f1183e099414d802083ff120c429887f0a6615fc2c08a7f0a6e146a0f2c289101a34fa0edce21121106662af8a0e83071d942b08c3682bb0424049850e827b1a2c23c40d98d123772064c3cf036d031e0c382b3018332245ad40bf81260e4c0db40a18bf2061c1598cf50bae273c5ad408b803e022c2b083430831022e00f808b0ec22cc406c408b803e001405080c901160cfc09e80bf0012031c0ed82d50abe00e425e80c0827b0cfc0c68bfd190e175437e8742817f007c050808b067e001405f81e50abe00e467b86fd1a4502fe050808b003e00140cc855f00721a4c66840a1803e00143b2832f103a348c4cb408b803e001409e855f011600e41a08a1c8117007c09e855f000a028404580390682060a050c03913561a4c166409f8682348a045c0c9003e04f42ad820b1c32022c2af8529000a00e43498341001a174c3a183ab072617540ae816b030a0074050809f125e23b432788be814307fc286409f817e2e7405087c5013d082e00f813d0abe001401c8693001a0efc2e9413d8192007c00281d503b604f401c86ef141d079606481db000a007c0ea84e90071076e002801f03aa001c06388630072143c20e840f08e907561a08cf0827b066401c8005003e003c0c083d301260754507409f8dfe027a050c0bf173a04f405041d593821d2c2838511127224dc382871911422c0c6b84199803e0014006814d091e33c401c414d8d220f242e940c9803e00143b1854b1446031650789aa818303040cc8ad080972a8c535401f803e05342a68005019217cc025855d03460474062803319c2075433a8e2f17ad0756002804b0192053400f854d0aba031408e85f319c22d4408485291aee07541668add0caa0b7449d89df078d07560198208829b001400f80c90be604240a681bb94ca00e20a6c04b000a03242f9876d003e04240db814d0ad60f2c247824b030600320a6c10907be1a041298a591036161c1be40c9803e03242ae804b19c22d4408e80c5029a15346c1852915ba14e410b82dd082e26c428a86210a22195449d818b8e062af439641658c762c2a0a6c01f019204742ae804b000a053401980350d36002c0dd88270599053600f8b830193032400f800505b205341e98038829b001400f804b0192053416c803905b217e471d846b08e60dcc6f381910c52224c4d8832905620b3c5c0414d82120b6401c40c9800a05344e085f70bf235dc025801f0a52032437786f702ca00dc71d85490ab206346c1893b095e31341828bc51272235c3cb893682cb00e471c884b0b690326002814d0c9a03244e085f91aee012c00f852902ca360c49d818b001a031c0ea855900720cac1d78d39144e0b740e288571146226c43b89e1126e076c36786e71c4a184a0edc2190e59075649d8d830ad626ec2578e3b1a6e06420c5c00909c200e40c58cf30ad50596002814d0bf2059432685f70096007c2a3854900720cac5c781d5001a0f3c1618a2683ab19e40258005003e152401c814d0c9a03240c583930a1a02fc016844b0b0e012c00f854900720cac3b7814d138217746bb86f7127216d41bf82dd047224ec3a6821916d1062e19582c3072a141420988fe829b001400f8109091e00e40ae8a27031e06dc025814d001638e40c582db05a614042828d1f0c9a212c15c81c107ca06d41d28547093a112a0a6c005003e0424247803902ba289c0db824519e60b4c002815d144e007c02581b1115635dc29482dd1b5a2d4449d89390e9a370c547889a8097007c002804b0be604240a6800b14ca00e42a680c5023a2b74717819901822a120a6c005003e012c2f98109029a19d41038d5b017e07542a6829483ab))) (q (q (ReplayFast.packedGroup 6 0x37ea2b9c3cb0986153c2b3c4c708f2130a0c8c039032238ea0dbc109036d152e21e84210a95158629789328abf22cc42c833d867a24ca2adc32d05a50de609e803886a3156c1a88379049e06a42ea800f0d350d460878351091d156e1c0837b035231042ea454b8c36174a21bc4370c4114fe33a80290c921b1421b8b0c883b192424986c0878f0aec26e870086e727d420e85590a0e039c344837310d620446d0412d8b3e16744648d05118d01ee2ee85d30756285429f8a5718662834524834700f60a4415882b50e862d1405b874b0ec604b42ad855f078e158428984cf0a9515862f688b68abf17b446e455b8bda236a2a5c49f0a56138445088a50fda28b442c84b10af604ac45b82f1110904b64a6894511962554267852b0256144c383812d15c114fe01b803315ca303c1a282970a731d8c3a142cf8ac615941e282cf007107e60fc825e88bb30244ed8c0a81b705640008c1d04f2036c22e4537924202dc48b4375868a0d1c1ba80388a67144c36d86d513e22104642860909e9088639682210e6101062f985f900810ade15b89fa8a47120c3ac85130e4d07be3b4876303de148601c85551935146e3b787008a2b0b7c5ea82788a0b099c48045038b3a1e92280ccc9127113f62678ace89df133c24f8ace89d332fc2e1443f96a610fa270c7590c762142264c12b09a6160225ec52f1681116e514866f08b6171a257c6dd04d209ac3be8bbd0f4219c42e143338e220cca109c20504c1049e0938212894707e40de449d84ce27da04ac9ff1062025425981210a52340a24dc5ff13cd124626f849089330c4414d8265005d12462fe853e88ff03cc29244798982046c0db447589b60f142fb84c3021206dc08d84c688d334045a54461915e1cda22acc49006a2d4c09cc5910b3203b409c444d8ede137c193444b8a6a14ac47d80b711e110ae3b281ef193a30e2163c42b1c3d07260e482c68597250c31982ca88830e3c52e443b927602dc21ccb6d125d10ce5f68a2b1be9108e44c893c881f1cbc396840f0a7a24ba207c8f10622245a1e8c8c1127e2ab448a43b7831e296216ac55309ae131210bc217194a0b52025ca310622012c45743a3963e0e8c37388f911d2239c32c8732873b2d546fa872e86d322e4474845711cd0d9e0af85ed0c7610aa048c26510ba21944c187d90fe631bc0d2809104f900be178802e869f17e4063433d874a15e2165c8ef1206350448a42c58126108a039c1e300e50a8608d82978ace02dc2b54275802a32e20adca0318ba056431a89f10b3e2c3c40583b704ea0bdc42387951792056a14ac46708e6166210ac2f104861d6c5fa835883331b941548311133e060e55180fc824b31fc47340fb816e156425d83f0817b02dc05e40f981f603e414440bd8ab20f141f840b7816e152c002828b017a373405e80b70a961d8c3a080050332378409240bd816e152c3b18005033202f40c18038824b02dc2a580050516022c68289c114461d8c05e87d7024a1d0432a89371226167c17083690802143a092c08b1201042e32588910d85036619f8744817b1a4c3a040b7816e1d2c0028199017a00e42b081830516373205ec74b042a348c3498dcd19b626da05bc0b7000a02f434387410eca3534145808b067a03643eb861f0216142426281250df61752085c08b067a02dc00280bd1a9a1a1c3a08765051603643eb810b0bee17540928508848b0b2c4804125854215cc0f1862281b30f4420e83731baa0362085c0b7000a02f434387410eca022c6a68ba9067a042c30f8349079e043c2e985f90df61bf400e80a70199042e045800503321d9414a40bd800a02dc05e810b048a19f44e08655174e022c1ce8005016e02f408582450cfa27045d3834e8217001409285f7011602f40c180b702161d141a387410cfa04543688cb106d60fe467f80170199049604580bd016e042c3a280050e8219f44e08655024a14441b38d9e824b001405b810b0e8219f4162410b852e1cec0928761017a022c00280b7195a32c4207810a883f2e74051440f806a103c16b8ce315b5103e2fb83bf018e33fa085c761016e32c46568125017a060c01a808b000a103c16b8adb02161bcc3788b9d01460332207c5f7077e0fd427280cc858b19544e082c4824b0a5c32a8761138202f40458125073b144428a836788020d9a1a7c655058b022c57f81ff92720e940ff8922852f02f405b82458e920d1c01a8005052e0b1205ec08b000a0cf41a78765017a091401c434f800a0cf405b8263941e00e205ec41f000a0cf439d80bd049717dc52440bd81160cf420f876506921cec3b08005016e32b417f81250a22141c05e84c9165104963b089c10eca022c57f8939074a248c09281ff8bd61c9a05ec64d011614242838039001a103c05e802d04960bf40ff424b811600142fc834e83ff098c12541259c32270457f8933125e24dc4898939124611542cf865b0bd6228c45289f118b62b7c42c81ff073a04a4092441f800a0cf405b8a470e910d9e49b890112720e9449187130bd60d9c6084419906212d2122c03504890f9659a88ec87bf38041e9414f829e06421e9c933122613f445f43d19a7635321a7c749068e0d3c4bf4241848218c435643ad92160c1c47b437d8302003a19ec0b7000a022c6788693045a26dc3a0833d075a0df46d386290df6) (ReplayFast.packedGroup 6 0x36a452588ed13e21bfc4f640a1800a020c1a7800f0bf206040c28070810b0014041834f001e17e41288085037e0604038c005016e007c0388a3f19e600e44f585670ba620a467d84d70caa10041f78c631b5102160078257016e007c0028083069e10cc2fc862d02ce06a41be89c719ea06ec32a86b90aba1c0426b836b07de24ec6d480ab1136229c1af89e10f160da4373872e810700142fc80b7003e020c00d80850566061c10d8a670b8e08040b34085964e244c49d892f117e06644764083874630141d1800f000a17e405b801f0c5a187426f876b092a1c041a78b51010619544e2839d0a9a22b42c889f10a223852041c5d5035a1b22007c083001e02fc4e080b7003e18b4489893b12022e4c10c830b0b6d020e00780bf0106001404284d70a8e2814024c1f5009102164e08005016e007c49c893b08ea36a44518adf1266248c24185eb04321aaa007c083000e00142fc80b7003e0ae400780a1017a021406481c308e2006c01c855d174d032615c8007000a17e46878167004e016c66a848f02760dda050c2b90bf21dbc226801b069e02840e14085801e0ae40418007000a17e42ac83cd174e07d46998d7d0036070c6f58166801f093c007876f010600142fc80b7003e18b41a780710109030e4e080050c5a0f3404985d31afa1954285851103fd01c6038803917d2042406440718aba031a007c24f057202fc04180050bf202dc00f862d0e020d3c03880cd09ce192416e80c3195a32c406380390786003c0d783f8819b03ec063803917d203260498668818f002401a8364818704242b5811d02220dea038c2b90bf21c0400480b7089a135c03840bf8106002400380050bf202dc00f874b1b0633e415c844d069e1c0400d84d70142070c038c07102122e841f8407184aa19e422680090bf201c4284809301860322050cd0f06a1020e00285f9016e020c05f80c7017a03342e98cf5071e061417f85b901421d2c67c82b90369028605b801f0106002c00280cd19ea06140f480c7017a16e431680a10bf2174c49d838f05fe02fc32689c1031e06ac162876f036b04cc038880106fd06ae4e0864d000a17e404180bf016e031c05e800b0142033467a862d003e174c1df893b030a16e40f4818f003606ac0e1823900e210cc5f2897916722ffc5f0407184aa01c20d5cb270bf218b40a98d0f03562f943b78350835725e41788b391589063e05b801f057206ac0d682fd0866083433c850b015636bc48040cd816e001404180c7017a02845a8801f138217e43168655019a0f040c2818f077e006c49d81c1057233e41ce88ad13e2358a066c0050bf202fc05b801f0b721a6c01a8424814300142fc80b70142285401a80330d35031e00585f919e611b41e085d7030e185a05ec0b7000a007c316834f010b360c7028648810700144e085f9016e007c316800d06fa06044e385d50d3608a42428033017a020c6c180c7078a02141a6864905ba033415c837716b22b6a063c0b7000a17e41be81810baa1a6c114801f003607040de80c705320ae40a983de8107001400681810bf206d426b89d9140a006c04182b3038106d600285f9001a06042ea865506fa02dc00f81b5010a11341a68cf912760b162198b510e5e062645689f1058902f600285f9001a0df405b81810baa1a6c01984850caa270400f862d0a5202f42a381b5010a11341a68cf908662d440c482c598fe240205ec529000a17e41be80b70302175434d8033090a08a400f8d830ad602f423c893b00360d340e082b9058902fe05b8413017d192649d8b511382192438d889b13c224bc29a835d10da241a324cd1915010b0e49c890112462e142f582c2874702dc49d42c5927218b41d188b111662b7c42c893316be248c55f85eb178d0b0e49c893b074a23b410c8b46817f02fc16182c488db0f2c2e940bf88da1a6c7018033017d012e373804a8c5b192405b808b12a103160628744877717c4121862d07761e5a324c6510c92252a328c711126d192638889308463099432441978462065a324c8d315ae24721b3c2a7109e0bc41b388a08c6b277c0344631821e340a312c56319d5148e38385228c3f24e446b8937126a2b5c476461b926a25d449b46178c2e1a6c01a8aee87bf244c6b5890105be0f7c5048b168c2f2cbc333461584ce1f322bbc3b10aee19ca309c8ef093e23c20f8cb2103e2211a308c9310e2a184224ec90f124223944ae8b8b0939184648088d7126a182624e89128c0b244c49988d7120222fc4438a0908ad15862b0893083e307c448587151295076e59387ed0a06076a300c4db0bee0f145d384730acd17ee3b28c708beb04dc3b8838084bf097c3a145e784a6353a2ecca4d0ed2155401c45cb8aaa172a2e7cc7d11d917363a287430d32097e2398296844f0dec1c0822704bd172e2ab80388b0321642c0441988321f32060c1870bea03022e3c00b1745150e133854288a3177c33084510d55170626583f48b6f1cbc2daca3918fd0626450889b1546278439b818886db1a241b645a7896212d4295889886770cec5fb458f9422163a2cbca111356163e3a28d23165916364918931126624bc21c8e190f062b2c33944c98ebe120c264458790b22f322c2c74f0a5e2aea10bcb9d042d160649d893312620e9461e457f8a261f7442844a38b4e2efa0b1c1630946)) (q (ReplayFast.packedGroup 6 0x63c4808d670b3a23b413681a91736211a0d4c7630996135c27184df0e4a10ec0f781a90a5221a449183a10caa1d020f7c59d09ae359c476884315ea20ec0c789010e4a135c21d84e3016e09b442381f10e2a07bc461842f122d063e0628343068200e43b185cb0e821a0c0cc862d067e0cbc04f872509ae10ec26f84e3099602dc25b818f10d221bc418892f13e20d4449a887506c618bc538892306a2359c1d884b5084613b46e68ad486a335cc4a2418f818a0d0c1a080390ec6172c3a086831272137c04f84d7018a0d0c1a080390ec6172c3a08683033224d449b89230bca0e1a062c4d709be138c3b1818f018a027c3a183510e8a1a6429485cb0aaa08bc25b836590ce3422062c6a3031e1c9426b843b09be2404062834d0c5a248c2f589350dd20ec42a1893686c724a44648ad911ed0d7e37686e108322bd41d58b98869b1d8c1a640c59272063c49b80c5126a1d8c4f940c58d461ba43b184d709c6137c0c7862d06be0314480872509ae10ec10a8608818b137c271801b0ec60d8c46b85ff0e2e03121b1c2b311ad0d7e26585a50dd216ec4808725087623b413687cd1062342c0d443518ec62cc4062434d9a4603162e58744813f1d8c062809f0b950cf62fc8a148667144c24f857f0c161f8a198ca0319d90c8e46a81dd12210c5e2fe849509be1b2c3808ce708a90bfe2a98b1c85fb315c38e42cb8ec22cc43128b22858b00a4249844508190b0e22686368367178c132815f04f21fbc3f489a513062aac39481b281eb03d43128c38856f1b941ed42ad8de60a4213bc49f0a2609dc25841b781e2149a089c4c7098601dc0db40cb8ece19f463840078196044c00340cb9c16044c06542938cea0a16028810b03c5095e2a083150e61094624a8771076e2714524424f830e31941568c8884930ac428d41a38346063a112c76b0e0107760ee897884370c545a442158ec60ac42ec83351b6e08cc147411d856a028426e8079177200142638bc308de04742b4421386c6186432e865b0b550726136877d0ef21e8418b81c884031674100420f8dd61282106c6d3095d037637580dc82130a6c0844091854a02420f2c26503c906a625581a884031ba42bb41ed8b3a11420f4c6e70931079e37383228383368c39a40d58eba03520dec2a7042906ee2ce84e88017002c22041b58dce1aba0d9c6eb133906b63ab84bc8173177c31f40598d0e1882006c0b9001900260048058819700240654007800e032a0d5cb6514fd06a66b389411c1212cc33980631179068e64f83470a4106865168855067906663b1818f06860d04290418f8ec61d143a1868f0b9506264988901117e244c6558932830700e43448a4882cf0ec424f86eb0b4a0ccc34f413b8a261612098c5e302e61f543fb8869115a0684083817108b6092208ac173053a178c28f4109830630c207dcc87067e1d8c3a287430aae15545db40cd89ee13d40688385130d0326132815f17d5031e5108278817f03f41788b7081430ad426e8bc312ca02fc44b80a0817f13744b283cd1786047414940a199e613041a64085823a123a03ac0050186007c1b9837880e3070c0df8589044a0984109802b0c4e10841e44049902e207c3ed89d10eea00940f68531094e0ee2023c69702ce00ac525404391e6112c477401f800a003c023801f0caa0ebc021401f800a17e40078047010602dc272893b069e3474024801f0c5a02fc41a8084808717e404180b7149217542e98181077e0034063854d0085011e00285f900ea0ebc50a80b7003e00142fc800f0092032401c804700e218b405b8a3f02ba02ac05040478bf20af427187a70a92024c0ae850719f6011c2c580a28193003c15e80050bf202dc01a80c909c620d4098854d07e20dac089841e819302dc002800f01862d4403a80490bf2007c31683ef1276032429483fb1449032601a80b70ba60f3c1c980a10156142c288879c81430fbc49d843306be0ecc4568a13059501d6024800f000a02dc00f862d0caa028441a89c500ea02fc061c4dd00ee304a05fc3ef16a224ec1fd839c80eb0af403a85be814300141a78049001e00142fc80b7003e01c427187a71276021605b843319f22704316808516a20e74456820f06621004055850f0b061432042c5470ae628140fa82d680e302dc00f80708093003c00285f9016e007c0d8804909ba0f1c49d8ae7069e1d2c4e0808311da021429484c3098a030c1e582d6810b1b9c0c48a80810718045064049800a17e400781b1016e0124041801709ca010c4034083801e012400285f90362001405b801f069e01c66c182c2809300142fc81b1057a02dc3b6825b17b2068c283850914f2293c6e48039022a0ada007c0050bf202dc007804905721db412d8a7900e2020c22681a317b214242838b59149e0dfc08a803881072b9c31b84e680e3001453c834f04b61db415c8ae70bf2135c26d8a3f17b2006c01c8087093615742e88d7d0a1101260078005010602840248ba71a5215744e24049800a020c1a7800f0bf20124128808500e102f65f08912810b012400d80850366003c12880b7003e095c0f380a102a1012600d80a1000a020c1a7800f0bf207040de804900160df40dd855d016e007c37c82d70989012600281670d2e00ac05e84d70a8e28140248284817b0a6405b801f08662c9c31683ef1276) (ReplayFast.packedGroup 6 0x86431680ed0caa07bc5d782bd014a24e431680b7012a373405789191222234c31785f103e102be04a8933014a24e43178dcd016e0af432a81ef175e028432d82990c5a08d44808b67024a063c46d88d5119e144c2418cd70f9636bc17e84691146226c30781cb01ee02cc0578c2f0f1a07241cc8434846b07bc3798596824b240418388cf024a23ac12188a30be2308a052c1ef127208643168961123a02dc04a894b12a608d405082bd11c22bdc05283ad037908d649c821912c2025431688c909fe254c05b8af7046d03ee5708cd715ed029632a81a30ba619544d08dcd046a03ec05b83cd078a00e40ea8341097613040d18655127218b42ea86f3030a085c4e08a57003a029410a88c8846b24e43168513046e2b5445288a710b21e2c48982a9046908de48e8ae10552229445388590f1608d632a82f1025634fc1b083050d4e1d24294857c843b134c3bd8486843714ac27741ad843a06b2030c6e50436276c0304229811e34fa091c315024634fa0d1c1a3074608a40d180b70469068e0d18936846b08644b042318a26321429785871149068e0f785f911ae167c0d18923046e02543168939126624c428989b4845f0aac69242298cb224e210ac8d703e307c410783bb0645083e289891683e307c4488859f136907c61218323035706ac56a41ef8a0224d20d1c1a31271075e19a87650e85068e49b85f70cae24d20ccc5811149011626b84dd008a06644994045802a003c0458901127623b43738634801f00540228511001e068a0d4c8b50f160f4a05dc5f9027a19d451f8829017600e2007c5f914f228fc0078829007219d405d41a38a2200540458901127601141a788ed06361b9c6c18939034604f441485090156075a0d1c0150116240449b862f0b6a15c20ccc4d7002a011426d84dd069e24ec49188d7117e0aac00a808b12020b9c3a78045048a2f542f786050be60b1c3b6862b0f720a4c0cac6750c4504e63858659182104b629585350a6d04862898390821f029407487c481f71d043a18341165d03b6490896306ce2392071c0951275031613287030622204c4bc409f8cc62caa04ac09f012a03143b180e30cfa1a4c348834d0b96043c01c40e3813e154404a8763038e038c29485cb0e7e1a3c3428229045e18b459087b901c203ec45080ed042a04841bf82bb096d03ee31687250aa210ec07d4121812a172c34786850a52154404f82151a25038e39285510876071c04f8095018a1d8c3a2823501c6043c01c868d052a119c3168b210f7204842c88511127204b44898195149a240459382e716c104b6182884f0eb6228445387e316061e2c13382651a7e2404139833f0d4a23d2087c0350c61038e04a8235018a1d8c3418a37035200e43168b210f72043c1a383430b2a2c9c5b3851116c1027e0718095013e172c3478693164218b411786850e7e154439281c70876270407080ed114203ee3d2826704ca240407d88ec81db373438d40e3812a027c2e5868f0d262c8431686850aa203143b18725064e08540e3843b138224d446b85e3019223b2070c2dd05ce0b4c480409f812a027c3b180c5064e02dc3a2876914c208d401c848b052a164458381350032149422283f6813f154404a8655018a1d8c05b8725025a08d421d81a3013e066419f8343038e18b44e780390f72122c34182950b2204e428880ed1a3a24e4292844507ea17740f780e1123608c447440e18f722c844278c0101c2038c3ad88a311be233c0ac8211041d07be48a8c0111b1068e04a812d046a15440628763034607bc33e86910bee00e4380810f068e0a642ca8511139a27044808b670c5a099c392855108761d8c39088a10fda1e940f888890b3e347447041ef834618b448082670e4a154421d8095025a08d40628763038e2c843dc8b670f46226c39085110b2a164408787b4834724043928551087602540968235018a1d8c05b81a31a0a19dc1a48d67021e22545b385950a2207bc68e81f11142373438e41f18aa22baa0f7cb671272076c31d8b12825b1d8c3a240958ec607c404a81ef025a15440e387430e8214a42e5833706720b9419b80b7112a2404392843b108e1fdc30887631a3a2a9219cc0b7112a1c9421d89350b3a1e944508923125e240444a859d0c2a20c43398c590c22244c41a8263909e24e212cc7f7154904b63b1812c83df1d8c0f881ef164d07c63a187410682172a0f7c0fb0a0904b63a08db70b95025604a87630e82172c12c88ec812b02543b187430e8233342fc88d6812b027c4808d050ec614e404a829d0aa21d0466d812c812b0a7429c86ed09561d8c3a085570aaa33342ee85f30bee0252096c9451a4a250a04ac0b71a0a027c48081ef033600744e082830c5a03143b1849f012a032449c812d0b3e0f8c1b3891c83df2534692894a812b018c4e080c90b3e222449487f10022134404a41a9866e0ce401c85cb0ec633aa0c7c75b0f86335a07dc763067e03ec06c874313220ad42ab85cb0aaa08bc1b240c5835203143b1818f068a0d1c2e58262831f06a4682862d031e135c26586f511da1a8c0f8829f03dd07c627188be83df2c9c392843b00c611f41af41a989ae24bc06281a9068a0d1c01c85cb0ec6068c19a818f09be33ac0f789c1120224e44f88ac7122507be4348935124614041d041a9926a02dc26b87250876)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec18283430072024c0a6862905a200840268ddf00ba12d454e828c8043008409689328343068425841ab8dda23b20d1c017030601c46eb81fb16c506563b080a4830b17e4343874b014901660e280950bf21a1c076833d0ba60eac2ea816b027a02bc05b8059122e252449e842311e21bb409581a3030a14a41828d4c80b3071404a85f90d0e03b419e85d3075617540b5813d015e02dc0ca81ab0c26010c47488f311de144c09584cf0af6214c4f8884109ea1004428862b00b106ae0e285f90d0e04f407685d5015e05ac2e983ab012a072c48c81ab1229072e0e580951265072e0e282a3012a17e434380ed067a174c1d585d502d604f405780b7032a144c10d8d6903960f442948d4d05160c144a284c9124a060c1a18cab1201072e2898bf310a5071604a85f90d0e03b419e85d3075617540b5813d015e02dc0ca88bb1182231446188b90a561bb46b48276832b065438388c2832b1c1c0ca8917054623c20d5c52b0347133c32741958db21b5c3668707126624f421188f11186133c44f85a6815f1a1c5978cfd0de202ba038c01700e1063e5d884b0830b0a6c0f241718cfa0292072c0e5000d011e15c876d04b617fc24d81c30296011a07dc0fb005a27c438482e71276025400a8721159a18ac3dc874b037204fc51b86770856213414b846b0c4103ee1d1802d82e203ec01680050e4a27c417382c113be31fc315816910ae24e433a876d0be60a14311417181f600b400287eb13e205a449c85f303620b0c092c8bf024a0aac46b40fb81f6244a016c0fb12261c944f8802d002a277c566402d8fd600b414c82b9024b2f544eb402d93e2049439289310ede1c2413382c102d200b449c85f30e02135c49786e5108e167c49b867517a60a4c314841d084105a63a68df6824b24d407d87250e12099c0ce86e30b3a211c4898931005b10e43f589f105ce099c49c802d159a277c26b8ae717aa235c58b827f053a0aac02688ed055e22fa016c76d0872200c3f5870905ce099c160801509e201141648ae7060a2f5446b802d179e2c5a07dc80313e21c2413387f9061625c43158a3d09b2071409287b9032a24d400286e30b3a03ec498412593e21c2413140fb89e2211a07bc02b004e1492079c05b001212a414840e788f614b42bc40e382e219c41898c52813b22b44f8893309c224c204dc94f011625ea04ccb6f125d01ee4508b031a8d01ce480897b05ce05ea029c5f709be002c24a840b03a6006412883bf07fe296c61a402d83620aec09b837f06f6354c101802d01e603bc2cd814707e6007201bc4df07fe00dc1fe400b8bfa1dac24a8073001600ac22381f2801701cc03d84df0bfa1dac380800b00a602742488037871e0e9a005c07309be17f43b5870100f60ad424a809514b6002c1c780050922253c23f8099013a131c2cc80e3006e0a54697407380f6137c2fe876b0e0212545d28575013a166c2cc846f01ee01cc1db8d2f007219d42a68525004e19940f940738bfa1dac24a84df0e0201ec2ba809d0b3603dc5d2859908de026404d82b5012a00144a7842108fe149401380e703e605a433280e3077a154c6ef8039097e38bc0398d7a81c736cc29484390ada00cc56e8d2f093a195407140f7805611240f940e38866076c230407b892a1dac2fe84df003212441ff838f058a0e9a032c21901c601ec497824d034607bc03280f7024a01ec49c821901f6068c0f7865501da244a07dc0b7087606143ac862d01f6228447686ed04ca11f43d2412581ee07bc49c81a30caa0d740768dcd024906161ba81ce824b02dc32a80ed1232252424f89530c5a0d3c07d88f30b3e2284376898481ef2704499821901ee049432a893b03ae244a092c219074624e407b82190c5a24c447689370a561bb43ac8655066609b448089130bf624ea07bc06503de24e410c81a30caa18b409288e111ca237405b88db030a03dc46741858a5618bc3ad86ed04ca0cca092c9390c5a0d9a08cc03700660a5c0ea40f7814a334452486f3068e337c3a4406580f607bc49c8219034618b407b824d016e04646e6843b1c3200544e0892f024a16ec38c88a510b224cc0328ab3125206144754065929623c4376862f0caa03ec13288a111461e945518a2d10ee16b4305860d00ce174c10983ab00c9061629586ed10a20ccc2bf88a104e209bc51683890961049648e8917123224441078ab310a627c4587411983de01ec07b834f049a02dc49c8dcd1266005408c891d122a24440968aa9156e2b5208cc923126e005446b82430be218bc0d5410f8c5e1fd207bc1ef0432068c32a893b01db1d94052c743199a1d0203dc0ed00f6029415d82b9053224e410c8655127617ec48088d7126e08bc61d88c481db086407140a583de068c32a8a0d034607bc03d865508da086449d87650e02174c5d08a6080f7086449d807b034602940f786550ba60f345d785d5127202dc04a80af165e11e40c2801d01da043c05340ed802a270407640af8ba60f3426287490232123a052c1ef0caa2ebc0d185d308da08645d086f10e8224ea03dc24d012a02dc00a80af03de24e432a89c100f60294076c93302fa22fc489895902560352052c2cf174d01ee31680af049a02dc04a8dcd138203b405281ef1272068c32a8019057e01ec1d48215078a136c21f8ba681db005462840af857a) (ReplayFast.packedGroup 6 0x4e643987a309e604e209ec44d00a504ce12b822112d904be1a78004825b114c4e884ac82432f0c4b2852907562124396411f807a13da08bc6eb0bbe21a443f8a1b02ea07b43bc882280931bac2ef859d108e1e6c5a787cd07b221a443f887704220e0c41b817503da090402441138456053a086c7610be605c2084c76113e500ce0198343041103a6074893281db33ac594874481d324bc072c5350a5624ec05b8930803f003400f40c382b22e5c1ee40498e22195c53889750c7a1ab402483dc817b1b8c2ce815f04ca0a7413c885b03661fac3238130817717cc33a86c2814b0ac450b832901ca34da026c2ab0dba168c02640a38e9e0dc204ec6e70211025e19f866b03ee046c08b87be81271e843e881788113179c01c408582562bf42bd8427089e087203bca3f138a334401c406d89a60a7c132874f115e22b44598aa313e221645cf81210e3a01b4190883f02ee079a03ac9ef08b901ce1c68b9480df0bbc166400f8ede0aec09b8d79001d018e14d80fd1546037202dc8d7117e24bc49185e9076205cc03184d1054a220c32088430dba2bca026c15f140627c43f58bbb04fa1e54027877c808720d4205800a805727c43dc8718805323b44808561137d009e11181f8801f0e041028226801b008409e85f9069e0034007804d089a060c03a80430de201cc32a85d30baa0efc0c0806f004e016c0148087005602142a58076810f10844454029811637e46ef808919f6142420b8526804f00340268021069e003c03a80730caa00a40138653010901be097806f012d01ce2268d8316a2026c49d8073089a360c5a8809b012624ea021c00d009a113401080751b060d3c0078b51013624ec2fc80870ba619540098042810f17e400682b90e020134226802100ea360c1a7800f16a2026c49d83ed010e19540398d8316a2024e5ae8939013a1cb2043c00d00ea17e415c85d5030202940e18255010a194c21e807780ee18a2042c5f90baa003431180778026078a03ac04d001a0ae42fc867517b61db45e9825b07ce1b22026c00d0bf2013433a876d17a6096c31b808708c61b22026c5f9001a01340d88021069e003c49d8075120203ec3fb88bf125e23b46f68a8280eb004c006404d801e0d3c010893b0bf2360c02686550ba601d4294872b16ba361431d808b120236bc05589e902ba0f3a03ac02112760d3c0068d8300ee23b44df807480ef003445680fb00eb004c480404d9b062d4404d804d00e7022c021c9010086015e07d88ac80871ffc021872c809b360c70c809b16ba00542af872c801f003415c8021013604f42fc8083001e0f1c0d884dd0e961db449c811300ea0f2c1e68015007201dc09784c5014e028c04280590caa17540c081af00ae0b644ca81fd00260c02007c5f901060034010893b027a006c02683cb079a00e402380730aba024c05d800f0caa17540c08df90a1e14246ef8417036d003e49c8d830136003c02c40bb804200342fc80830036011c02683cd027a00e449d834f00e6157404989391b060f2c04d831d00fa14240c0851119ea195402c40938266024a023c637008d01ce03981330aa6024e26b876f1a0501ce6c18939117e24cc49889230c7608c202cc63b03fd01362fc800d00420d3c49d813d138e2f4c2e986550d1200e42b384d71b060134009890105ce240413a889b13c21e3a026c9eb0aba0c744f4807c801b008449d813d0bf200345e985d312721a2401c80590106159c26b84dd00e601342ae8cad10f101662fc800d0ba619541a7802117a624e467c809b025a24ea006c02101360d3c49d85f900b200345a8809300a205ac05e808b087223b44898265169a1d441788c7d0fee27c43f588470b5e2662049cb51013624ec49c80bb0caa17540b58195012502f648080fb04b102ee49c8cf916a2026c076400d80b204f42fc83cb079a020c01c801b001a01342a984d705aa01f408681811a061bcc695404d869e008449c8cf90bf2020c00d8b4d013624ec09e8073011601345938b670302058c00780c704c22dca039c17d19f200540cc8164809b01f45a6809b011637e45938b671bbe003c026817a801b04f401c834f004217e433a8051030201f416a800d0116157405d8df90696357c1f58526801b01f416a83ef0cea020c5a6809b1276005403984c50de202f40068b0d0f3216f205ec0870472377c02d802901d2125c08f86c1060a18ac6b188a70f1602f2039cccd022e377c0268217164e01ca02cc34f004204f42fc82bd029a17540b5818100b220d40c2846d17d213740618077098a045c0888ddf014e015c0d78b0d0a7e10820c2c93b16a2244c0c287f70b9d06164f880fb12e22404045801480b324ec49c805916a206140cac8a1154623b463e8912830b026c049405980b22fa20a6c09b1276195433a868919f224e401c8059025b2d44076c071015f22b44f88093909e244a038c40f01160e7202cc4dd00ee1c0416a8772804304f42fc80b7012a1a1c076833d0ba617541d5816b030202bc0c28059057a0654010809300e202960fd86970c45024e4808725087602dc04a80151c3203ec49787f7035606840218d21122500860c280590bf21a1c15e8195127204f4076833d0baa06040578095016e029437881a31c3224bc392843b016e005434385d502d6174c1d581ab034214a40218d4d04ca)) (q (ReplayFast.packedGroup 6 0xca40a68d1b142e367449d816b031a0174015892f006206043b7801d124602942f782fb01e6051c45f8c59055600446058a35034900c604580011226053449d802311ae2f5400382b1142e0ca46ce8d1b02d606340158099172610e4498870705060b0400a893313be040444d84e10e3a24e416e876d014900ae4988707014211d4040807f117e248c01c82ab002217bc08581a5002a24cc4ef87d513e200ac4288d3108361512000c00700462f5446b808b12621c1c1608367127202b42f9893b0ea200c445f8001010601dc49180810bde067c16a88a1002a2b82000c93b0ea2022c498870711ae0d9c49c82a705e20d4c2dd82c108722e4c04c80010ed6002c49185ef033e0b1c07e862b0f720c144c5825d017500c649d89390be616ec05082b508722e4c04c800109c60892000c75112621c1c00a8933166e000444d89e104ae1012003c02317aa235c04589310e0e24d42f180071226010c1788367002a24cc09f8939166e0774450889b0c8a191c3f6881500620a9c063809708522a5c08e86df04d609a45ae80cc8063001c489808b12621c1c0218933002a2cdc44d881513c2008c46b8367127204fc5ea88bf055602cc165893b0ac200c2003c023011605345e8876d000e058a059c02311ae022c498870705820d9c49c80b3012e24ea059c9350ea20d4c04c8931008600544998d69019d02b619f8109012d00065bb870712e20bc4153889b0316278440a866d000213dc27a8031026602b420481550ef101860308c0880470acc05980c10045033e371870705e22b840c58ab9113619bc09489e100020d5439840238116004c05980b5012e24ec2b089350dc624cc09f8015122624c438382b305e22b84011818b1142226c08e8655091228b44f0881508721334103873116fa1394182830301d6085c45440b5869e010a059c0b3012a02d2059c9390c76004c6e6808b12621c1c00a871911422c0c5168a9f016602d61a78bd08167022c00a863b067e073c49a859d0bbe32d41cb81c705660cfc148805d039e24d4643816b1266004c48989b9011624c42e185c50caa0eac5fc8529165e0a842c6892f08ca180c2e08c06807f30bc14d8361047a0bb44c6403b807e00ea058c3051425024e221843680631c345708a1f05e2031c06782810dbe1b4c13484f709ea062c068845900610226450889b0f1a205427b84f5016202cc20484070f4a16b40e4408582ee0c3414340018e0604cc3d587c112e2229442c889b102a22843f68731062a08841788031000209a405a827b04f213e402a8157010900c64b8889b102a1c0c398831504420bc409987a10f822f2427b815d02f609ac05a402383361c0c178801f126624d445f819d002a1584371812b055225c40c582fd1572226c45288a70ce219bc18a84d313c221643c5803115fa0d843f3812d0046091a030c9db056d010e0218095127624d437180051262244c17887510e062f442ce8089106a22fc03088ed05d20c442758c8280c320d445f819b0ed6167404a893b0dc60a0c60d84cb09be135c491892f087202642f08061076a0ec41008ae91532087c0a28092811302545e880051262010c28b8519127624d4371891305e21d4438188d717aa002c52a82a701c60bcc49187810f221ebc04488af0fda067c64540898dc6095c08189d08087025449d89350dc60014498891305e21d4438189711142226c4f88b03145a2a7c4f08257020602243158bd10ed6010c49185e101ae037460d88d717aa0a9c06385a10419037604a893b12e2229c3c588a115461b8c3a8870311da147429d820b06220a6c41a8229117d010e3b58913012a24ec26f8043062e05e40b288ec81af025406b893a8113025449d808912e1035e26584d718ce24ba044c8a115462c0c4f8809512761d4449a80050e0606744048bd111ae1dac41a85ff117e022449184df0e020acc47680dd02ca10e2044c2f111421fb468682a9160620242ce88a70f1617842d8819f01ae0e6c0b081590eea1f840938790806b0ae42fc87008013138c002801d0576051c0d88137014e022408d80350012190a054c6750be60ac402881130c461e6409a864b011619e401b86f90a8e1aea01dc03b0511022605485930b3203dc07880fe806b1dac27181b1026e0aec05380350112375c08d837f0d7e0c62044c2bb026e1dac04483e2806b138c09b82bb014e051c3b58035091a0f8c18c859b08d611bc5bf80f1072a31d42544009826e01e412985f506fe212c0778197045a054400488388217153c0fa40378cea01445e9810b03c633044e1401f803e001200cc5fd092a010c2268cbb02fa00642a78553006e2f7a0c0c44d0ede137c12481630bee001a038c93b069e00345a8806500e105f62fe8495027a32ec0e9846f05c500de01b8039088e0f820bcc4df0bfa1dac380885f0562002a0b2c26506220a6c4f6400785620ca40528291051e0bec0038e2f0676064a0b1c2b106520294148828f05f20bec00382db04562b2207ac76501e904be3a28cdf04bd036626285630aca2ca41568d08812f1d8404b80d88203278440a87310e5a088427a84f702021164192409b902a099c04d893b00d20c7c3d1834f025e2c8449886070a5e13d427b840504420e340598c810b51057601e80d10169053e3b08170829b17ec3b282b101b2346c50b84731941) (ReplayFast.packedGroup 6 0x22c49b8025126100e60138007001e1d9419785cc806300c41a9813f006702543a8893a8063003c3dc8007126a022c0138439164200046b388ed006224ec18880628063009c0458439000e00046b3800f0c5a23b404a80151431009e0138007126a235c2f18031059624ec0138007001e00044768937126a235c5da833110d100c60138007000223b41608939126a041446b4027800e004c02180131226001c49a800f126e022c49884ab0c5a000447689330062019449c8d6b170a009c2ef83d704ca012425284a7022e280c43a8cb513a6030c6f74031801e000447682cb12761ee46354027800223b41328007126a248c2f086eb001e24dc0458931164218b41608065127235ac1d28b850d56220443f8b03153e1e9443a8bc1017206ec0ba84a70c361dfc3ef8142804b24e449981b9021d008e37380be800f001c489800f126e022c498862d000223b40128023012a24cc00a813f021a019449c862f021e148c39388a31136248c23b8adf102a17dc7088a930472235c23a8439125e03a408c84f709fa02ac45f82bd09ca005c0bf81c307fa052c2e880330495008e0038913001e022c498862d000223b449d80231266005452188ad13e22cda011c00111da001c489893b06221d443738025001e24dc045893100461ee4178802701322232013c56f0ea2000447686e7001e18b40ad8164804b001c489800f126e022c498800111da0a6c2cf8633004a24ec373875105d231ac21c893309ae0312012c0250bba053a012c00111da09940038913001e24dc49c8cd71136003c49b808b0c5a0004476859f0bd6248c23a8439125e1bb43d140078002009423a89230026235c003876d0be60f1c45f801111da009c14e82650d4224ec3738353001e24dc04589310c5a1ee42cf85ef17aa0324676886501221f643f9816d04f22f2417a802b8fca069a003c00111da0094013893b0dce11d4491801311ae003c49b808b126218b449c85f10e9a09943cb80070b3e04e442e4027865e1d942c74025801e24dc04589310c5a00044768439125e1bb40128265004e032c09e840b127624cc5bd8d69117e27bc54a802b0a6620ea013c00111da004c132892f0dda022c21c88d7001e24dc316842d12710096491800111da24bc376808b0872004c46b800f126e18b42cf85ef0f720322011c09512760c443a884cb09ae0092007c023001e004c021800111da008c04a893b001e004c48983110ea21b9c045894f0bf202740b58cf50caa014439780af127100962718075125d003e01180950116253c00088d7004a24d401e8939001e1dbc1b38912801f009449a800f0d121a2c01380390046235c000808b007a24e42f6863b012a24ec3a6894f11da2f5414e8367058e244c16e855a804f008c0128935001e1a2c344803911ae0004045803d127217b431d809512761d344a788ed004e2f5414e8367058e244c16e87c905d5003e000808b0046009449a803d001e07840ec81df022600c42ea8087012600fc3108da10dea33942cd8111032100fe2088415007201fc03e82d4801f008c46b80010116009449a803d127217b431d809512761d3447686e7129e188c31480df087a152c21089950ca617dc2ed81eb040a248c0b5829d06ce057c48982c7001e0bdc45f8011012206942d085b3009a1f5201ec6750ed617cc20e85d3007e1752012c0230b76010c01180951276361c3b5819d11ae178c00087b70b7623b4373808b129e0d4c00c800917aa248c132829d017a22fc17b82f50022024408a8a010fa6017c4ea843116ad008e04589310c0e000447682c1002a1c1c499803d06a6004c46b80230dd61edc2ce8bd504ca0a74082893918e624ec4ef8561017a0bdc17a8131140627c43f584a3108e1ec405184a70f2200943ed8775103e052406d839f03a201b4110403f822610843144023811600f449a80611276158400088ed0dce277c49989310e0e015401f8c790f2618ac01188ac807f0004476808b126224cc49a803d00c224ec02a80150e0e099400988d7053a2f544ef80c705ba00fc07081df0226175437786f70be60fa2030c6870bf5015632a8675080604ea01fc03d0026022c4988001060a0cac19787c9065a352c49d89df0d12092c1b685db125e3864030403d810200f41658939095604fc4898933011624c43838015000223b4160826515c20bc414d820b1142228c44d88a5114e031c5518a9f15be205442c878b00ce24d4375808500e600ec182803f0a5214b43a487a112da195441287c102ba015403586db094a2f244d181750b9217941c5406b8f4a13ec0a0838d0ef9015637582650e0e129c281403f807e129c08f403f853601bc02a8afd0256120423d803e80ab01ac02a406f8dd604a4068857d06c213dc23d86a70d521b6c25289a30b8501ae3d487ab13a2211404f80e708f613542be83570d6500ee489829b07ca01bc01d836f00aa1ecc035407381f20c3c17e406780422f5201ec13f1226022c4988707002a000447682c1087203a449786ed04ca2b84178829b0416228444d80c715461e9440a8067028213dc27a803d00e60572040c13f1226022c4988707002a0004476893b0ac228c45f988ac80ff330c1ea406187560182018cbcb0ba500ae24f8e130965008e4f88850800f18e46764001811624c401188d717aa001c00089130562))) (q (q (ReplayFast.packedGroup 6 0x448080fb0faa0b9c133809512761b8c0038931002e0d4c017893915ce0b9446b812517aa004415587e9034a216c3d1816f0c8e2f240154019926624d44988095127624bc29e849f0002240407d883b1aea005c1eb80070762319c26584b900ba316409b82bb014e007431b8d86802f248c0038017012a1d9400c88ed0562008e19a812f0e8a00b41478233165d006600b80190bfa180c04a8021053a235a010c001004500660038765012a0004010801909b61c04193829901ea008e0dc824480330254392843b0031008600382bb175500666b48001120203a449788bf00162a5200bc0070002240400b8019004600146ba84390042113400a8bd101f60b9c4ef86a1115a24cc70b809b1135008600b80231aea00044808025004218d2012c0230bfa2f42011c0070bee008449989df002e2e4c497893b005e0004480806901f6061c45680b114c5008600384df0491006600b893b000e00044768b5100320084226805312721d346ec4021925e24ec000890113be00c4499401991da2f4400b8005087224ec0038001120200645ae89df05ca06d200bc93b000e000448084db002e11d46d1802115ce006431a402188ea2f4200bc4db000e0ac423a8bdb17a1000e3a780028027001c00089010e961dbc3b28068801703ec41d40079226009c003803b007224ec05b8931093e009447686ed00022c9c01782e50f49001e0008901004a23b4183829b00762a8c3768ac302d600e449d80b71262127c00580e5145a1fb416f8033000e17e400982bd162e054c2eb81bf0756005c0c74013807224ec01980210002240401288ed060e00ec55186ed016e24c424f8a830016039400989390ebe008c464403b8016004c0008901007224ec05b89390ebe24c416f88a113b9009e013892e8073009c497802511da0004480800b00261d4c018c057107900be0008d8c804f004c6e680011202009c2dd800512621c5401288ed0dd612ac009800b000e00545b382751c02244c45088a70536082c551878b061200ea013c935005e009c018802511da001c000890112761b9c0344031805e02dc4988039122500be018802511da24ec373800112021c3c219800707de12ac593800b16ce244c14d80fb005e1fdc40788ad020e00ea018c0310026001c0008901016e24c4010871500ca373400a8059127100e601288ed0002240418387150026002c2898939037a235a018c001120200c405b89310e2a12ac0128b2711da004c00584751b9a2d9c28989dd1142229c3f68aa30f16380449a89130dd60a6c13d8073007500c601288ed12761b9c000800707de004c480806916d600c4012800700022404476893b07de1c3c26d83c5098e130c02e85290096244a018c0130002001c012893b120210cc1f7800b000a24c429781a9038100b63a08db7165d00960168025126900b600989391226002c016803107ae00e401e88bf02562d7c24180b70016001c00a863b01a900f603c84dd01b100e601685bb0026002c0038001120224ec1f7870f0dc624e448980050cbe24c40d688bf09ba0482018c5bb006100ce48988d7054e004c0038d6b00020912018c02d002600044918bd1192225dc159885f0e7a32a4597402d802600044808267004a001449884390e2a24e4489892f126a1ba417287a51142213a013c0131b9900960098001069e3242009c0250be6053c0008007002629cc00383ef1276009400089010dce23b44898b9301f60c2c050880f07a5004e49d8025004e1b9c0094027800e0fbc49d800112021c24005891301f60c2c40788ad07a6115c5a08a130a5203a45fd84dd02c900960058007000224040028015027e24d448989f904ce24c445087ed004e24ec3b0802d004a22fc154803118361452018c9130016001c09f8005002a000448089f911421fb449a8931004e24ec01688bf025600943b08b670e12132c55c852901d900b6000890101f620ec002802d09ba139421c8b7b099900b63b080011202034c6dd40278a5e1b8c6624025969a001c00089011c020622011c26d0e2a0b84317851301121c7a007c7bb1275002e4998007800e00cc4894007800e244c00089010e12025449d8043005a22b40058939001e22fc271834f11da01c431d829b0189003e0008901012a24ec016880f0fee0b8418582a906b6003c009c34f11d9003e15487c7011e07a2005c0011202025449d802d101e1fdc0038913016a20d44768b4d117e1f1c0f4808f10f5001e0008901012a24ec489830b11ae010c133802d054e203c3aa89390ed617cc00388bf09c61c0415a8bd5004623b2003c0011202244c46b8095127600b440787551272002c491830b05c20a9c1ac823b06b622b441d826700861c240468123000e2e4c497845f017e00bc26887a102aa013c047823f0ef9001e2f9876b09ae1c0415f82ff00ed0006013892f0026235c0038935000223b414e8025007a099400380271ace003c3168173011610e449889371642211c0b387f71246102c0e64025807e00f401c8d83001e18b40138007127603a401240138062004c489403f800e010c009803f000e010c00088ed04ca009c6b3800f0c5a022c21c893500b6006430f403f800e010c04a800111da09940138d67001e18b40d8808b002610e45908489126a235c2ee8784807b00c44894025921a22b44f8800f0c5a) (ReplayFast.packedGroup 4 0x2e0018005002e0f5c0038001120203ec43f8939074a06e431d85eb18fe1aac45080651606003446b80211a8e0a6414e8dd90026008c4764003800a001c00089010d421db42f980fb05ce22b40018931001624cc00a81711276277c00789dd00520f1c44d84391726026a005c007000a17cc0d888bf002e002c46b80110556000448080fb0faa2f5409285ef034a1fbc0b5878900a2317449b400b802e0f5c31b80068007007c00380050be6000c0d8800112021db400b83d711ae002c01b893717aa04942f789e318b9002e00180050be6001c3b6801707ae000426b810b0a8e2814380857301520b5a001c0b7127600142f980070eda24cc4ef80030e02003c00f84dd001624ba007c005000e1db449d8933000617cc38089df000224041738267002e0f5c017801b117e011c273804517aa235c15580c68007001c000890105620ae447686e70005002e000800f120100260b4863b00f5001600280090ade002c49a8017000e000448080fb10fe00642158937113a03d449c40198002240407d88ad001215bc0058935002e0f5c003893b13be2f4437180030052011c08e801a801700044808935002e0f5c21c892f1c322dec005867280130064499893509ae001c3b7801707ae009449c8ae70012295400e4025812a1a845e8401d917e)) (q (ReplayFast.packedGroup 1 0x24ec00189390e9a001c3b780051bb2010401a801f001a093c26b8099155d0026001800b1272025449d8005002e000448086e711da17ac004834f11ad) (ReplayFast.packedGroup 0 0x480011202002c07d88ad012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1830818 : (runProg 6 (evenMask 217) (s1830818,get4 s1830818 0) p1830818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h60 h106 h122 h123 h125
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u50 := (R (R (R Z4116 u42 42) u106 106) u114 114)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1830818 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1095 70),Z1852,Z2692⟩,⟨⟨Z519,Z3828,Z519,Z519⟩,(R (R u26 Z1295 26) u58 58),Z2025,Z2839⟩,⟨⟨(R u7 Z700 7),(R (R Z4079 u42 42) u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1532 u90 90) u126 126),Z2306,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z928,Z1639,Z2461,Z3327⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3642,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,Z1380,(R u57 Z2078 57),Z2859⟩,⟨⟨Z739,Z4101,Z739,Z739⟩,Z1552,Z2357,(R u62 (R Z3183 u58 58) 62)⟩,⟨Z973,Z1720,(R u57 (R u50 Z2496 50) 57),Z3385⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3722,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1178,(R u70 Z1946 70),(R u62 Z2767 62)⟩,⟨⟨Z618,Z4022,Z618,Z618⟩,Z1428,Z2214,Z2906⟩,⟨⟨(R u1 Z802 1),Z4126,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1575,Z2398,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1002,Z1777,Z2615,Z3443⟩⟩,⟨⟨⟨Z481,Z3778,Z481,Z481⟩,(R Z1213 u72 72),(R u71 Z1988 71),Z2812⟩,⟨⟨(R u70 Z661 70),Z4043,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u62 Z1485 62),Z2267,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u50 (R u26 Z863 26) 50),Z4161,(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1613,Z2424,(R u124 Z3295 124)⟩,⟨Z1048,Z1824,(R u50 Z2650 50),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),Z1869,Z2706⟩,⟨⟨(R Z525 u67 67),Z3835,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1345,Z2040,Z2844⟩,⟨⟨(R u7 Z706 7),Z4084,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1537,(R (R Z2325 u105 105) u125 125),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z935,(R u1 Z1653 1),Z2474,Z3335⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3653,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,(R u26 Z1387 26),(R Z2086 u42 42),Z2878⟩,⟨⟨Z755,Z4108,Z755,Z755⟩,Z1561,Z2382,Z3220⟩,⟨Z978,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u57 Z2503 57),Z3412⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3735,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1187 u8 8),(R u70 Z1951 70),Z2782⟩,⟨⟨(R Z627 u69 69),Z4027,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1451,(R (R Z2222 u105 105) u123 123),Z2910⟩,⟨⟨Z814,Z4132,Z814,Z814⟩,Z1581,Z2410,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1019,Z1784,Z2620,Z3470⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3786,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 (R u26 Z1225 26) 57),(R u71 Z1997 71),Z2817⟩,⟨⟨(R u70 Z670 70),Z4064,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u62 Z1490 62),Z2276,(R u57 Z3013 57)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1620,Z2432,Z3300⟩,⟨(R Z1056 u69 69),Z1832,Z2657,Z3563⟩⟩⟩,⟨⟨⟨⟨Z161,Z3616,Z161,Z161⟩,(R u7 Z1116 7),Z1881,Z2721⟩,⟨⟨Z529,Z3841,Z529,Z529⟩,(R (R Z1371 u89 89) u123 123),Z2049,Z2849⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1541,Z2329,(R u57 Z3122 57)⟩,⟨(R Z945 u67 67),(R u65 Z1673 65),Z2482,Z3372⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3675,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2757⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,(R u124 Z1408 124),Z2191,Z2883⟩,⟨⟨Z772,(R (R Z4114 u42 42) u106 106),Z772,Z772⟩,Z1565,Z2386,Z3234⟩,⟨Z984,Z1754,(R (R u50 Z2562 50) u58 58),Z3422⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3758,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1196,(R u7 Z1965 7),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z638 6),Z4034,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,Z2232,(R u57 Z2921 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4141,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1586,Z2414,(R u62 Z3268 62)⟩,⟨(R Z1028 u5 5),(R Z1795 u67 67),Z2639,Z3501⟩⟩,⟨⟨⟨Z503,Z3792,Z503,Z503⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2824⟩,⟨⟨(R u70 Z677 70),Z4068,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u62 (R u26 Z1494 26) 62),Z2283,(R u124 (R u122 Z3090 122) 124)⟩,⟨Z905,Z1627,Z2436,Z3310⟩,⟨(R u6 Z1069 6),Z1839,Z2666,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3633,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),Z1889,Z2725⟩,⟨⟨Z561,Z3868,Z561,Z561⟩,Z1375,(R Z2060 u72 72),Z2855⟩,⟨⟨(R u71 Z729 71),Z4094,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1546,(R u62 Z2339 62),(R u62 (R Z3179 u58 58) 62)⟩,⟨(R Z950 u67 67),Z1694,Z2486,Z3378⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3716,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,(R u70 Z1938 70),(R u62 Z2762 62)⟩,⟨⟨Z607,Z4017,Z607,Z607⟩,(R u124 Z1419 124),Z2196,Z2894⟩,⟨⟨(R Z786 u72 72),(R (R Z4119 u42 42) u106 106),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1570,Z2390,Z3245⟩,⟨Z998,(R Z1769 u3 3),(R (R u50 Z2567 50) u58 58),Z3433⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z3762,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,Z1204,(R u7 Z1974 7),Z2808⟩,⟨⟨(R u6 Z648 6),Z4038,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1479 u89 89) u125 125),Z2256,(R u57 Z2925 57)⟩,⟨⟨(R u50 (R u26 Z854 26) 50),Z4153,(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1609,Z2419,(R u62 Z3278 62)⟩,⟨Z1039,Z1800,(R Z2645 u123 123),Z3515⟩⟩,⟨⟨⟨Z510,Z3823,Z510,Z510⟩,(R (R u26 Z1291 26) u58 58),Z2016,Z2835⟩,⟨⟨(R u7 Z691 7),Z4073,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2300,(R u124 (R u122 Z3094 122) 124)⟩,⟨(R Z919 u3 3),Z1635,Z2456,Z3319⟩,⟨(R u70 Z1086 70),Z1848,(R u124 Z2682 124),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3591,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1097 70),Z1858,(R u124 Z2693 124)⟩,⟨⟨(R Z521 u67 67),Z3829,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1322,Z2028,Z2840⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1533 u90 90) u126 126),Z2311,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z929,(R u1 Z1644 1),Z2464,Z3328⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3644,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,Z1381,(R u57 Z2080 57),Z2862⟩,⟨⟨Z745,(R (R Z4102 u42 42) u106 106),Z745,Z745⟩,Z1553,Z2359,(R u62 (R Z3184 u58 58) 62)⟩,⟨Z974,(R (R Z1742 u66 66) u114 114),(R u57 (R u50 Z2497 50) 57),Z3386⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3724,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1181,(R u70 Z1947 70),(R u62 Z2768 62)⟩,⟨⟨Z619,Z4023,Z619,Z619⟩,Z1430,(R (R Z2217 u105 105) u123 123),Z2907⟩,⟨⟨(R u1 Z804 1),Z4127,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1576,Z2399,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1003,Z1778,Z2616,Z3445⟩⟩,⟨⟨⟨Z484,Z3780,Z484,Z484⟩,(R Z1214 u72 72),(R u71 Z1991 71),Z2813⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1486 26),(R u124 Z2268 124),(R u57 Z3010 57)⟩,⟨⟨Z872,Z4164,Z872,Z872⟩,Z1615,Z2425,(R u124 Z3296 124)⟩,⟨(R Z1051 u69 69),Z1828,(R u50 Z2651 50),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R Z1874 u5 5),Z2712⟩,⟨⟨(R Z526 u67 67),Z3837,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1346,Z2042,Z2845⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1538,(R Z2326 u125 125),(R u57 Z3116 57)⟩,⟨Z937,(R u1 Z1655 1),Z2477,Z3339⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3654,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2753⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,(R u26 Z1389 26),Z2170,Z2880⟩,⟨⟨Z758,Z4109,Z758,Z758⟩,Z1562,Z2383,Z3231⟩,⟨Z979,Z1746,(R u57 Z2505 57),Z3413⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3739,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1191,Z1952,Z2783⟩,⟨⟨(R Z628 u69 69),Z4028,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1453,Z2223,Z2911⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1582,Z2411,Z3264⟩,⟨Z1022,Z1786,Z2626,Z3472⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3787,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 (R u26 Z1226 26) 57),(R u71 Z1999 71),Z2818⟩,⟨⟨(R u70 Z673 70),Z4065,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u62 Z1491 62),Z2277,(R u57 Z3014 57)⟩,⟨Z898,Z1621,Z2433,(R u124 Z3307 124)⟩,⟨Z1057,Z1833,(R u50 Z2659 50),Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3619,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),Z1883,Z2722⟩,⟨⟨Z550,Z3854,Z550,Z550⟩,(R (R Z1372 u89 89) u123 123),Z2051,Z2850⟩,⟨⟨(R u71 Z723 71),(R (R Z4091 u42 42) u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1543,(R u62 Z2332 62),(R u57 Z3123 57)⟩,⟨(R Z947 u67 67),(R u65 Z1679 65),Z2483,Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u6 Z1925 6),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,(R u124 Z1410 124),Z2193,Z2884⟩,⟨⟨Z775,(R (R Z4115 u42 42) u106 106),Z775,Z775⟩,Z1566,Z2387,Z3235⟩,⟨Z988,Z1760,(R (R u50 Z2563 50) u58 58),Z3424⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3759,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1198,(R u7 Z1967 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u6 Z642 6),Z4035,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1476 u89 89) u125 125),Z2241,(R u57 Z2922 57)⟩,⟨⟨Z845,Z4142,Z845,Z845⟩,Z1587,Z2415,Z3272⟩,⟨Z1032,(R Z1797 u67 67),(R (R Z2641 u113 113) u123 123),Z3508⟩⟩,⟨⟨⟨Z504,Z3801,Z504,Z504⟩,(R u26 Z1271 26),(R u71 Z2004 71),Z2829⟩,⟨⟨(R u70 Z679 70),Z4069,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u62 Z1496 62),Z2287,(R u124 (R u122 Z3091 122) 124)⟩,⟨Z907,Z1628,Z2437,(R Z3314 u126 126)⟩,⟨(R u6 Z1071 6),Z1844,(R u124 Z2678 124),Z3570⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3635,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1890,Z2729⟩,⟨⟨Z567,Z3873,Z567,Z567⟩,(R u26 Z1376 26),(R Z2061 u72 72),Z2856⟩,⟨⟨(R u71 Z730 71),Z4096,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1547,(R u62 Z2343 62),(R u62 (R Z3180 u58 58) 62)⟩,⟨Z951,(R u50 Z1696 50),Z2487,Z3380⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3718,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1168,(R u70 Z1940 70),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z610,Z4019,Z610,Z610⟩,(R u124 Z1420 124),Z2201,Z2899⟩,⟨⟨(R Z787 u72 72),(R (R Z4122 u42 42) u106 106),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1571,Z2392,Z3246⟩,⟨Z999,Z1773,Z2594,Z3434⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z3763,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,Z1207,(R u7 Z1976 7),Z2809⟩,⟨⟨(R u6 Z650 6),Z4039,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1480 u89 89) u125 125),(R u124 Z2257 124),(R u57 Z2926 57)⟩,⟨⟨(R u26 Z856 26),Z4154,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1610,Z2420,(R u62 Z3279 62)⟩,⟨Z1041,Z1810,(R (R Z2646 u113 113) u123 123),Z3517⟩⟩,⟨⟨⟨Z512,Z3824,Z512,Z512⟩,(R (R u26 Z1292 26) u58 58),Z2019,Z2836⟩,⟨⟨(R u7 Z694 7),Z4076,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2301,(R u124 Z3095 124)⟩,⟨(R Z924 u3 3),Z1636,Z2458,Z3320⟩,⟨(R u70 Z1089 70),Z1849,Z2683,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3593,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1099 70),Z1860,(R Z2696 u114 114)⟩,⟨⟨(R Z522 u67 67),Z3830,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1339,(R Z2033 u8 8),Z2841⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,Z2317,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z931,(R u1 Z1647 1),Z2465,Z3331⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3645,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),(R Z1904 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,Z1383,(R u57 Z2081 57),Z2865⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,Z1555,(R (R Z2380 u106 106) u126 126),Z3211⟩,⟨Z975,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u57 Z2499 57),Z3388⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3726,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1184 u8 8),(R u70 Z1949 70),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z622,Z4024,Z622,Z622⟩,Z1440,(R (R Z2219 u105 105) u123 123),Z2908⟩,⟨⟨(R u1 Z806 1),Z4128,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1578,Z2401,(R (R Z3260 u123 123) u125 125)⟩,⟨Z1004,Z1780,Z2618,Z3446⟩⟩,⟨⟨⟨Z490,Z3783,Z490,Z490⟩,(R u57 (R u26 Z1220 26) 57),(R u71 Z1993 71),Z2814⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1487 26),(R u124 Z2269 124),(R u57 Z3011 57)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1618,Z2427,(R u124 Z3297 124)⟩,⟨(R Z1053 u69 69),Z1829,Z2653,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3614,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1105,(R Z1875 u5 5),Z2713⟩,⟨⟨Z527,Z3839,Z527,Z527⟩,Z1348,Z2045,Z2846⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1539,(R (R Z2327 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨Z939,(R u1 Z1659 1),Z2479,Z3341⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3661,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1920 6),(R u50 Z2754 50)⟩,⟨⟨Z587,Z3882,Z587,Z587⟩,Z1406,Z2181,Z2881⟩,⟨⟨(R Z760 u8 8),Z4112,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1563,Z2384,Z3232⟩,⟨Z982,Z1748,(R u57 Z2506 57),Z3415⟩⟩,⟨⟨⟨Z421,Z3746,Z421,Z421⟩,Z1193,Z1958,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z633,Z4031,Z633,Z633⟩,Z1457,Z2228,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z824 65),Z4136,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1583,Z2412,(R u62 Z3266 62)⟩,⟨(R Z1025 u5 5),Z1789,Z2627,Z3479⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3789,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1229 57),(R u71 Z2000 71),Z2820⟩,⟨⟨(R u70 Z674 70),(R (R Z4066 u42 42) u106 106),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u26 Z1492 26),Z2278,(R u57 Z3015 57)⟩,⟨Z900,Z1624,Z2434,(R u124 Z3308 124)⟩,⟨(R u6 Z1060 6),Z1834,(R u50 Z2660 50),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3620,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),Z1884,Z2723⟩,⟨⟨Z552,Z3861,Z552,Z552⟩,(R Z1373 u123 123),Z2054,Z2853⟩,⟨⟨(R u71 Z726 71),Z4092,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1544,Z2333,(R u57 Z3124 57)⟩,⟨(R Z948 u67 67),(R (R Z1687 u105 105) u113 113),Z2484,Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1926,(R u50 Z2760 50)⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u124 Z1411 124),Z2194,Z2885⟩,⟨⟨Z781,(R (R Z4117 u42 42) u106 106),Z781,Z781⟩,Z1567,Z2388,Z3236⟩,⟨Z994,Z1763,(R (R u50 Z2565 50) u58 58),Z3427⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3760,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,Z1200,(R u7 Z1968 7),Z2806⟩,⟨⟨(R u6 Z644 6),Z4036,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2247 u42 42) u60 60),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z847 26),Z4143,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1593,Z2416,Z3273⟩,⟨Z1035,(R Z1798 u67 67),(R (R Z2642 u113 113) u123 123),Z3509⟩⟩,⟨⟨⟨Z506,Z3803,Z506,Z506⟩,(R u26 Z1274 26),Z2005,Z2833⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,(R u62 (R u26 Z1499 26) 62),Z2297,(R u124 (R u122 Z3092 122) 124)⟩,⟨Z913,Z1633,Z2439,Z3317⟩,⟨(R u6 Z1073 6),Z1846,Z2680,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3639,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1892,Z2730⟩,⟨⟨Z570,Z3874,Z570,Z570⟩,(R u26 Z1377 26),(R Z2062 u72 72),Z2857⟩,⟨⟨(R u71 Z732 71),Z4097,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1549,(R u62 Z2345 62),(R u62 (R Z3181 u58 58) 62)⟩,⟨Z952,(R u50 Z1705 50),(R u57 (R u50 Z2490 50) 57),Z3382⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3719,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1172,(R u70 Z1941 70),(R u50 Z2765 50)⟩,⟨⟨Z613,Z4020,Z613,Z613⟩,(R u124 Z1421 124),Z2203,Z2902⟩,⟨⟨(R Z789 u72 72),Z4123,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1572,Z2394,Z3247⟩,⟨Z1000,Z1774,Z2606,Z3437⟩⟩,⟨⟨⟨Z474,Z3775,Z474,Z474⟩,(R Z1210 u72 72),(R u7 Z1977 7),Z2810⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,(R u124 Z2259 124),(R u57 Z2927 57)⟩,⟨⟨(R u50 Z858 50),Z4157,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1611,Z2421,(R u62 Z3280 62)⟩,⟨Z1043,Z1812,Z2647,Z3519⟩⟩,⟨⟨⟨Z513,Z3826,Z513,Z513⟩,(R (R u26 Z1293 26) u58 58),Z2022,Z2837⟩,⟨⟨(R u7 Z695 7),Z4077,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1529 u90 90) u126 126),Z2302,(R u124 Z3096 124)⟩,⟨Z925,Z1637,Z2459,Z3321⟩,⟨(R u70 Z1091 70),Z1850,(R u124 Z2690 124),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),Z1866,Z2700⟩,⟨⟨(R Z524 u67 67),Z3833,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1344,(R Z2034 u8 8),Z2843⟩,⟨⟨(R u7 Z704 7),Z4082,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1535,(R (R Z2323 u105 105) u125 125),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z933,(R u1 Z1649 1),Z2470,Z3333⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3651,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u6 Z1909 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,Z3879,Z578,Z578⟩,(R u26 Z1386 26),(R u57 Z2083 57),Z2869⟩,⟨⟨Z751,Z4107,Z751,Z751⟩,Z1558,(R (R Z2381 u106 106) u126 126),Z3219⟩,⟨Z977,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u57 Z2502 57),Z3390⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3733,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u8 8),(R u70 Z1950 70),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z625,Z4026,Z625,Z625⟩,Z1450,(R (R Z2220 u105 105) u123 123),Z2909⟩,⟨⟨(R u1 Z811 1),Z4131,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1579,Z2409,(R Z3262 u123 123)⟩,⟨Z1013,Z1783,Z2619,Z3469⟩⟩,⟨⟨⟨Z493,Z3784,Z493,Z493⟩,(R u57 (R u26 Z1223 26) 57),(R u71 Z1994 71),Z2815⟩,⟨⟨(R u70 Z668 70),Z4063,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u62 (R u26 Z1488 26) 62),(R Z2271 u106 106),(R u57 Z3012 57)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1619,Z2430,Z3299⟩,⟨(R Z1054 u69 69),Z1830,Z2654,Z3550⟩⟩⟩,⟨⟨⟨⟨Z141,Z3615,Z141,Z141⟩,(R u7 Z1113 7),Z1880,Z2716⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,(R (R Z1370 u89 89) u123 123),Z2048,Z2847⟩,⟨⟨(R u71 Z720 71),Z4089,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1540,(R (R Z2328 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨Z942,(R u65 Z1670 65),Z2480,Z3351⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3663,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u6 Z1923 6),(R u62 Z2755 62)⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,Z1407,Z2183,Z2882⟩,⟨⟨Z771,(R (R Z4113 u42 42) u106 106),Z771,Z771⟩,Z1564,Z2385,Z3233⟩,⟨Z983,Z1752,(R u50 Z2548 50),Z3417⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3756,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1194,(R u7 Z1962 7),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u6 Z635 6),Z4033,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1462,Z2230,(R u57 Z2920 57)⟩,⟨⟨(R u65 Z830 65),Z4139,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1585,Z2413,(R u62 Z3267 62)⟩,⟨(R Z1027 u5 5),(R Z1794 u67 67),Z2630,Z3500⟩⟩,⟨⟨⟨Z501,Z3791,Z501,Z501⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2823⟩,⟨⟨(R u70 Z676 70),Z4067,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1493 26),Z2280,(R u124 (R u122 Z3089 122) 124)⟩,⟨Z902,Z1626,Z2435,(R u124 Z3309 124)⟩,⟨(R u6 Z1067 6),Z1837,(R u50 Z2663 50),Z3568⟩⟩⟩,⟨⟨⟨⟨Z187,Z3632,Z187,Z187⟩,(R u7 Z1122 7),Z1886,Z2724⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,(R (R Z1374 u89 89) u123 123),(R Z2059 u72 72),Z2854⟩,⟨⟨(R u71 Z727 71),Z4093,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1545,(R u62 Z2337 62),(R u62 Z3178 62)⟩,⟨(R Z949 u67 67),Z1693,Z2485,Z3376⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3706,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,(R u70 Z1935 70),(R u62 Z2761 62)⟩,⟨⟨(R Z602 u5 5),Z4015,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1418,Z2195,Z2890⟩,⟨⟨Z784,(R (R Z4118 u42 42) u106 106),Z784,Z784⟩,Z1569,Z2389,Z3237⟩,⟨Z996,(R Z1768 u3 3),(R (R u50 Z2566 50) u58 58),Z3432⟩⟩,⟨⟨⟨Z448,Z3761,Z448,Z448⟩,Z1202,(R u7 Z1971 7),Z2807⟩,⟨⟨(R u6 Z647 6),(R (R Z4037 u42 42) u106 106),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R u124 Z2255 124),(R u57 Z2924 57)⟩,⟨⟨(R u26 Z850 26),Z4146,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1595,Z2418,Z3274⟩,⟨Z1037,Z1799,(R (R Z2644 u113 113) u123 123),Z3510⟩⟩,⟨⟨⟨Z507,Z3806,Z507,Z507⟩,(R u26 Z1286 26),Z2011,Z2834⟩,⟨⟨(R u7 Z688 7),Z4072,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u62 (R u26 Z1500 26) 62),Z2299,(R u124 (R u122 Z3093 122) 124)⟩,⟨Z916,Z1634,Z2450,Z3318⟩,⟨(R u6 Z1074 6),Z1847,(R u124 Z2681 124),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3641,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1129 7),Z1895,Z2742⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R u26 Z1378 26),(R u57 Z2076 57),Z2858⟩,⟨⟨Z735,Z4098,Z735,Z735⟩,Z1550,(R Z2351 u42 42),(R u62 Z3182 62)⟩,⟨Z969,(R (R Z1715 u2 2) u42 42),(R u57 (R u50 Z2493 50) 57),Z3384⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3721,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1176,(R u70 Z1944 70),(R u50 Z2766 50)⟩,⟨⟨Z616,(R (R Z4021 u42 42) u106 106),Z616,Z616⟩,(R Z1422 u90 90),Z2205,Z2904⟩,⟨⟨(R u1 Z795 1),Z4124,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,Z2396,Z3257⟩,⟨Z1001,Z1775,Z2607,Z3441⟩⟩,⟨⟨⟨Z480,Z3776,Z480,Z480⟩,(R Z1212 u72 72),(R u7 Z1978 7),Z2811⟩,⟨⟨(R u6 Z653 6),Z4042,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u26 Z1482 26),(R u124 Z2266 124),(R u57 Z2928 57)⟩,⟨⟨(R u50 (R u26 Z860 26) 50),Z4158,(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1612,Z2422,Z3284⟩,⟨Z1045,Z1820,(R u50 Z2648 50),Z3524⟩⟩,⟨⟨⟨Z516,Z3827,Z516,Z516⟩,(R (R u26 Z1294 26) u58 58),Z2023,Z2838⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1530 u90 90) u126 126),Z2304,(R u124 Z3097 124)⟩,⟨Z926,Z1638,Z2460,Z3325⟩,⟨(R u70 Z1093 70),Z1851,(R u124 Z2691 124),Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1830818 ok1830818)
