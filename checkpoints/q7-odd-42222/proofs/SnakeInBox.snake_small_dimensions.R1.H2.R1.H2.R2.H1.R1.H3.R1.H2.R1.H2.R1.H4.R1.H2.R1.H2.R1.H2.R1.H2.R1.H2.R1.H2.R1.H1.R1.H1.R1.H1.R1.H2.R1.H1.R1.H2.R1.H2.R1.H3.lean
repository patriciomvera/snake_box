import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469212167) (lf 155653) (lf 155653)) (lf 35736342749213) (lf 549473243359494186) (lf 16980353181)) (node (node (lf 6198790635083801870468) (lf 98967321215016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 55528088969221) (lf 7121298999747529801888) (lf 128108608659657)) (node (node (lf 12013756563) (lf 13422362691) (lf 12013756563) (lf 12013756563)) (lf 10994736881380318601250) (lf 876611) (lf 1859763)) (node (lf 7969822190145161576584) (lf 4362477585) (lf 14832672917) (lf 3195173))) (node (node (node (lf 1089541) (lf 13422362631) (lf 1089541) (lf 1089541)) (lf 87046201075363972919820304) (lf 139101174472891) (lf 123709823844512)) (node (node (lf 918828891648401540) (lf 105564659515436) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905692598437) (lf 55530505183301) (lf 7315742765)) (node (node (lf 10268876947) (lf 117661166649416) (lf 10268876947) (lf 10268876947)) (lf 486415151055273996) (lf 3984911095072614285324) (lf 139104127525053)) (node (lf 837756402579759250) (lf 483379) (lf 118761685926038) (lf 3277119))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 123708011454609) (lf 139100905906333) (lf 59930162520133)) (node (node (lf 1187857) (lf 109963242962996) (lf 1187857) (lf 1187857)) (lf 6912598055) (lf 98530627489893313900199942) (lf 139104127590573)) (node (node (lf 17044108140563) (lf 125359358771296) (lf 17044108140563) (lf 17044108140563)) (lf 4228259887) (lf 1712335) (lf 3252619)) (node (lf 121506840682651) (lf 3557064724) (lf 6241869907) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 94568469331996) (lf 40134925950981) (lf 40134925950981)) (lf 15235080355) (lf 140200686117023) (lf 1062975421309026468)) (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 101716168335525) (lf 114912455614661) (lf 7449976881)) (node (lf 13745439023113) (lf 1450033) (lf 1728595) (lf 3260687)) (node (lf 4228128799) (lf 4228276247) (lf 12839366271999406604316) (lf 3309923)))) (node (node (node (node (lf 548899) (lf 11543085063) (lf 548899) (lf 548899)) (lf 53330676293663) (lf 4501284809600976371738) (lf 53332690001951)) (node (node (lf 24740957921293) (lf 13087604776) (lf 24740957921293) (lf 24740957921293)) (lf 55528894275589) (lf 869299194036617376) (lf 128108541542600)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 95669055742114) (lf 1794243) (lf 8389615707)) (node (lf 32437539397651) (lf 106114751783081) (lf 120960373522580) (lf 3162407))) (node (node (node (lf 1409392645) (lf 1695879) (lf 1409392645) (lf 1409392645)) (lf 106113677910169) (lf 103916399599773) (lf 1859683)) (node (node (lf 647185) (lf 11543371820) (lf 647185) (lf 647185)) (lf 99517413499013) (lf 13758963909) (lf 8389501029)) (node (node (lf 86321931657349) (lf 17047289928) (lf 86321931657349) (lf 86321931657349)) (lf 130303739125925) (lf 14027432077) (lf 139104060407996)) (node (lf 18143888236565) (lf 12550840499) (lf 15101272279) (lf 3195205))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 8265006124671624741008) (lf 4362592315) (lf 59380406698020)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (lf 127005338427555) (lf 7896134315035445444742) (lf 138554371768492)) (node (node (lf 5838675991) (lf 17047519332) (lf 5838675991) (lf 5838675991)) (lf 4228243495) (lf 53331750395977) (lf 3326211)) (node (lf 121506840682637) (lf 103915996995749) (lf 8255168603) (lf 3227987))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 1351717) (lf 1581121) (lf 56631493189671)) (node (node (lf 1812111379) (lf 17047175226) (lf 1812111379) (lf 1812111379)) (lf 128105521225897) (lf 8560262142083443769540) (lf 7382859824)) (node (lf 13745371906056) (lf 35737416622121) (lf 1761491) (lf 3195157)) (node (lf 4228112407) (lf 3355754518) (lf 123709890977949) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 35736342732817) (lf 855787295844221098) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 117659019165736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 95119098552483) (lf 581699) (lf 7315742819)) (node (node (lf 29138736029701) (lf 15301640259) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131685) (lf 6241787981) (lf 13946297033705294348346)) (node (lf 87421711769747) (lf 106114751733905) (lf 47834326425623) (lf 3326247))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 106113677893785) (lf 106115557138589) (lf 7181492323)) (node (node (lf 1187975) (lf 125355869110316) (lf 1187975) (lf 1187975)) (lf 6641602578041397330052) (lf 125907571875973) (lf 8389500973)) (node (node (lf 10268876933) (lf 16912449615) (lf 10268876933) (lf 10268876933)) (lf 6936768500368374268044) (lf 15906611405) (lf 17114710206)) (node (lf 51129505521685) (lf 12550824083) (lf 119311441666201) (lf 3227975))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 6644080675) (lf 4362592287) (lf 125909316706469)) (node (node (lf 9731940489) (lf 17047126068) (lf 9731940489) (lf 9731940489)) (lf 26940786663461) (lf 44535120453701) (lf 7449960551)) (node (lf 87421443301523) (lf 12819243183) (lf 53331750363153) (lf 3227913)) (node (lf 8117288054694580748428) (lf 103916265447573) (lf 1810525) (lf 3277149))) (node (node (node (lf 84122371432581) (lf 13892812828) (lf 84122371432581) (lf 84122371432581)) (lf 29140078338083) (lf 35738289045536) (lf 56631426072614)) (node (node (lf 3422740499) (lf 12885549120) (lf 3422740499) (lf 3422740499)) (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 1007715)) (node (lf 119307817394327) (lf 26941055115281) (lf 14430134419) (lf 3211543)) (node (lf 10805829783) (lf 101716973658265) (lf 15101305037) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 548871) (lf 1335443) (lf 1335443)) (lf 53328528744465) (lf 855786745484361882) (lf 53332622934048)) (node (node (lf 95118293049477) (lf 138549740404776) (lf 95118293049477) (lf 95118293049477)) (lf 125905692565667) (lf 1630403) (lf 4501501009324950700074)) (node (node (lf 10182836931262867980292) (lf 16913031292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 59926672416805) (lf 7315497029) (lf 8389607532)) (node (lf 120407060603027) (lf 434227) (lf 47834259308566) (lf 3178801))) (node (node (node (lf 13221568645) (lf 16912449543) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 139101174472861) (lf 15369789603)) (node (node (lf 1433735) (lf 102266661453876) (lf 1433735) (lf 1433735)) (lf 2751782947) (lf 15369543813) (lf 59930162339885)) (node (node (lf 12147990677) (lf 123159664394326) (lf 12147990677) (lf 12147990677)) (lf 8707709976289488437388) (lf 663631) (lf 3162371)) (node (lf 414348759850500108) (lf 3557179428) (lf 123709622395033) (lf 3195211))) (node (node (node (lf 1122313) (lf 125354526933016) (lf 1122313) (lf 1122313)) (lf 12013838499) (lf 106115691405487) (lf 130307497435301)) (node (node (lf 11879456905) (lf 109963645616186) (lf 11879456905) (lf 11879456905)) (lf 22542538801160) (lf 43985364631620) (lf 140203773452463)) (node (lf 963857191877664902) (lf 16040452267) (lf 123709085556937) (lf 3326221)) (node (lf 8117414157133615890572) (lf 846777897163571348) (lf 68725987057741) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 24741763391493) (lf 106115691389105) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 125357211287616) (lf 10403094675) (lf 10403094675)) (lf 32438747504683) (lf 876621) (lf 811059)) (node (lf 6789122479188201341064) (lf 3288702993) (lf 14161584277) (lf 3277083)) (node (lf 12819095703) (lf 101716906541208) (lf 123709890863261) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 10470088732) (lf 548869) (lf 548869)) (lf 53328528793629) (lf 549473243359494170) (lf 139103053652125)) (node (node (lf 7379382255801213173892) (lf 102265856147496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 29140078338053) (lf 869299194305118384) (lf 128108608659625)) (node (node (lf 7748434236364146507923) (lf 13423370312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96218878664867) (lf 12175328519692063703106) (lf 1728691)) (node (lf 7969822190145161560200) (lf 91880723694654925561987088) (lf 120960776290500) (lf 3227941))) (node (node (node (lf 1409359877) (lf 13422878792) (lf 1409359877) (lf 1409359877)) (lf 88521357631641) (lf 103916399665325) (lf 123709823778976)) (node (node (lf 918828892453707908) (lf 11543273516) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517145063557) (lf 55530236715013) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 123158724870216) (lf 99516339626131) (lf 99516339626131)) (lf 97318390292645) (lf 14027432133) (lf 16980476124)) (node (lf 981871590655615122) (lf 417827) (lf 972895731106496662) (lf 3326271))) (node (node (node (lf 13221798021) (lf 92369177608216) (lf 13221798021) (lf 13221798021)) (lf 7084274890716363292816) (lf 7084401006900703232156) (lf 59930162520101)) (node (node (lf 2214731789) (lf 12080242740) (lf 2214731789) (lf 2214731789)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 130307497500845)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 7449485359) (lf 1695943) (lf 3260675)) (node (lf 121506572230805) (lf 103916265447603) (lf 8255152219) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 98966515908636) (lf 22541666230281) (lf 22541666230281)) (lf 12013887651) (lf 140200551866543) (lf 1062977070777794724)) (node (node (lf 7674638256168252833928) (lf 125356808634426) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716168335497) (lf 110514274869385) (lf 7449747505)) (node (lf 18143619768329) (lf 26941189365801) (lf 6107619411) (lf 3293455)) (node (lf 6375612447) (lf 4228177943) (lf 12839492372788972978204) (lf 3342691)))) (node (node (node (node (lf 9518817198302440767492) (lf 11543830572) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 18143888220177) (lf 105016045559987) (lf 52232909938719)) (node (node (lf 24740957888517) (lf 109962437656616) (lf 24740957888517) (lf 24740957888517)) (lf 88253503491431971867082756) (lf 869298094524989600) (lf 128108541313192)) (node (node (lf 29139004465171) (lf 14362894422) (lf 29139004465171) (lf 29139004465171)) (lf 102266259734699) (lf 119860593524930) (lf 8389615675)) (node (lf 50031738724379) (lf 106114751766697) (lf 120960776175764) (lf 3211559))) (node (node (node (lf 2483134469) (lf 14362001415) (lf 2483134469) (lf 2483134469)) (lf 123705863954585) (lf 139100906021037) (lf 6913040483)) (node (node (lf 647199) (lf 13892943916) (lf 647199) (lf 647199)) (lf 125906229502117) (lf 125907840344261) (lf 7315693645)) (node (node (lf 99516339658901) (lf 14362001487) (lf 99516339658901) (lf 99516339658901)) (lf 97318390243469) (lf 14832738501) (lf 139104060407996)) (node (lf 51129505521691) (lf 12148170915) (lf 14564384969) (lf 3227973))) (node (node (node (lf 188423) (lf 105563317338136) (lf 188423) (lf 188423)) (lf 1335331) (lf 35738356244527) (lf 55531914428452)) (node (node (lf 3288604689) (lf 125356405981236) (lf 3288604689) (lf 3288604689)) (lf 783718705347707014) (lf 8486430125394151096454) (lf 130307430383788)) (node (node (lf 5838659603) (lf 138553901154406) (lf 5838659603) (lf 5838659603)) (lf 7449468967) (lf 5436448841) (lf 3350935)) (node (lf 121508719763613) (lf 103915996995733) (lf 14832853147) (lf 3277139))) (node (node (node (lf 79790579942186610048679940) (lf 13087506460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 24741763391523) (lf 35738356162593) (lf 61029808136231)) (node (node (lf 3422724115) (lf 12885450816) (lf 3422724115) (lf 3422724115)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 60480387940400)) (node (lf 17593863946248) (lf 3288719401) (lf 1794259) (lf 3227925)) (node (lf 6375596055) (lf 4161060886) (lf 16980353243) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 12483354682) (lf 1597573) (lf 1597573)) (lf 53328528777233) (lf 855787295844221082) (lf 53332690051105)) (node (node (lf 95117487743109) (lf 123156577386536) (lf 95117487743109) (lf 95117487743109)) (lf 99517145063587) (lf 680003) (lf 7315742763)) (node (node (lf 29139004465157) (lf 15302418532) (lf 29139004465157) (lf 29139004465157)) (lf 59926672416811) (lf 7315529805) (lf 2072701)) (node (lf 102815008792731) (lf 797232803100295312) (lf 52232641372183) (lf 3195179))) (node (node (node (lf 2508919334607006007301) (lf 15301640199) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 123705863938201) (lf 139101174472885) (lf 6913024035)) (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 8412490009117514285188) (lf 15369609413) (lf 7315497005)) (node (node (lf 12147957909) (lf 16913129596) (lf 12147957909) (lf 12147957909)) (lf 8707709976289488486564) (lf 14832738445) (lf 2089150)) (node (lf 51129505521677) (lf 837768498751226002) (lf 15101272265) (lf 3260743))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 3615787041520735256611) (lf 4228341807) (lf 130307766132933)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (lf 22542605918217) (lf 40136939708425) (lf 7449960495)) (node (lf 118207768879251) (lf 16040468655) (lf 5436416017) (lf 3326217)) (node (lf 8117414157133615939732) (lf 101716973625493) (lf 68725987057755) (lf 3342685))) (node (node (node (lf 92918464454789) (lf 117658213859356) (lf 92918464454789) (lf 92918464454789)) (lf 55528357404707) (lf 4362469408) (lf 60480052314150)) (node (node (lf 5570224147) (lf 13893107776) (lf 5570224147) (lf 5570224147)) (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 1007699)) (node (lf 119309428007063) (lf 3288703017) (lf 14698569875) (lf 3227927)) (node (lf 12819112095) (lf 106115288604825) (lf 16980386013) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 1597447) (lf 1597587) (lf 1597587)) (lf 53330676293657) (lf 106115557187765) (lf 53332622835744)) (node (node (lf 112710479093893) (lf 17047027752) (lf 112710479093893) (lf 112710479093893)) (lf 125906229436579) (lf 1728707) (lf 1941613)) (node (node (lf 10182836931263069331460) (lf 2080835) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 216197523944275980) (lf 5167947789) (lf 8389607516)) (node (lf 120409073885339) (lf 3959857203) (lf 51682885550102) (lf 3244337))) (node (node (node (lf 11074117765) (lf 16912539772) (lf 11074117765) (lf 11074117765)) (lf 106113677861009) (lf 103915996946589) (lf 15504007331)) (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 3154452519) (lf 8412634141899923931268) (lf 68726792233005)) (node (node (lf 12147925125) (lf 125358687682646) (lf 12147925125) (lf 12147925125)) (lf 1433647) (lf 647239) (lf 3187075)) (node (lf 414348759850450956) (lf 3557179412) (lf 1008925627905540248) (lf 3244363))) (node (node (node (lf 22541129293829) (lf 138548666662936) (lf 22541129293829) (lf 22541129293829)) (lf 15235063971) (lf 106115691405471) (lf 1062977070778040516)) (node (node (lf 14026940553) (lf 12482895930) (lf 14026940553) (lf 14026940553)) (lf 26391030841352) (lf 40136872591368) (lf 131407076245678)) (node (lf 963857191810515078) (lf 12819226791) (lf 123709085524113) (lf 3162383)) (node (lf 1302559) (lf 828761849185206420) (lf 53332555702301) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 138548935098396) (lf 110511187435657) (lf 110511187435657)) (lf 55528357437477) (lf 106115691389089) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 32438613270563) (lf 745551) (lf 679987)) (node (lf 7969714099905612644488) (lf 35737416572945) (lf 14832836805) (lf 3326235)) (node (lf 855771900802187414) (lf 105565532782744) (lf 139103322218653) (lf 3309947))))) (node (node (node (node (node (lf 155655) (lf 11274616839) (lf 155655) (lf 155655)) (lf 35736342749209) (lf 549473243359428634) (lf 9298167940976811278492)) (node (node (lf 7379454313395251101828) (lf 105564391079976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 55528894341157) (lf 869299194305118368) (lf 128108608430249)) (node (node (lf 1220629) (lf 647235) (lf 1220629) (lf 1220629)) (lf 102816082665643) (lf 1679555) (lf 15168323762)) (node (lf 1269787) (lf 97318524526761) (lf 120960776290452) (lf 3309861))) (node (node (node (lf 2483101701) (lf 647175) (lf 2483101701) (lf 2483101701)) (lf 106113677910173) (lf 103916399665309) (lf 123709555343520)) (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 125906229469349) (lf 11953832472922519257092) (lf 59930565189677)) (node (node (lf 10537312403) (lf 125357748158536) (lf 10537312403) (lf 10537312403)) (lf 97318390292621) (lf 14832771277) (lf 16980476092)) (node (lf 981886983952621714) (lf 417811) (lf 118761685827734) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 94568200896536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8264866511433774596240) (lf 9298010295745849426076) (lf 59930162274341)) (node (node (lf 2214731785) (lf 13893009460) (lf 2214731785) (lf 2214731785)) (lf 127004935774371) (lf 98531217821735768159698950) (lf 139104127393965)) (node (node (lf 47830433718291) (lf 17047486560) (lf 47830433718291) (lf 47830433718291)) (lf 3154468903) (lf 1958095) (lf 3285391)) (node (lf 121508719730843) (lf 101716973740197) (lf 6241869851) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 102265050841116) (lf 40133852274697) (lf 40133852274697)) (lf 15235113123) (lf 140200551866527) (lf 1892455)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 101716168319113) (lf 114912455598217) (lf 7315529777)) (node (lf 18143619751945) (lf 35737416622125) (lf 5839151123) (lf 3326223)) (node (lf 2080595991) (lf 4161159206) (lf 15101305051) (lf 3195245)))) (node (node (node (node (lf 1106053) (lf 12080021511) (lf 1106053) (lf 1106053)) (lf 35736342732825) (lf 105015911211163) (lf 12913153249393756454942)) (node (node (lf 42334217805837) (lf 11274936360) (lf 42334217805837) (lf 42334217805837)) (lf 88255274378863047984037892) (lf 1597507) (lf 128108407095464)) (node (node (lf 15944596496389) (lf 15033172035) (lf 15944596496389) (lf 15944596496389)) (lf 102266259726498) (lf 1679437) (lf 8255266875)) (node (lf 10404368998033204142098) (lf 97318390276241) (lf 1761367) (lf 3227943))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 123708011454623) (lf 139100906021021) (lf 7181475939)) (node (node (lf 647215) (lf 117659287601196) (lf 647215) (lf 647215)) (lf 125905692565637) (lf 15369576645) (lf 7315693613)) (node (node (lf 10537345173) (lf 15033172047) (lf 10537345173) (lf 10537345173)) (lf 130304007577765) (lf 15906480325) (lf 139104060407996)) (node (lf 51129237069845) (lf 12148170899) (lf 14564384921) (lf 3342661))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 2617548835) (lf 35738356244511) (lf 59380406452260)) (node (node (lf 5436088337) (lf 126455917625396) (lf 5436088337) (lf 5436088337)) (lf 1035923583015338118) (lf 8486466157489704943750) (lf 138554371571884)) (node (node (lf 5838725143) (lf 17047535718) (lf 5838725143) (lf 5838725143)) (lf 7449600047) (lf 6510223437) (lf 3178761)) (node (lf 121508719730829) (lf 99517816152213) (lf 14698569883) (lf 3342675))) (node (node (node (lf 79791760533807327459983364) (lf 109961632350236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 29139809902627) (lf 4362584112) (lf 60480052543558)) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 7382630448)) (node (lf 17593863929864) (lf 4362477615) (lf 1728659) (lf 3277077)) (node (lf 6375858207) (lf 106115288703145) (lf 14832853149) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 12885426183) (lf 1204359) (lf 1204359)) (lf 53330676293661) (lf 855787295844155546) (lf 53332555735073)) (node (node (lf 95118293082253) (lf 125355600674856) (lf 95118293082253) (lf 95118293082253)) (lf 125905424130211) (lf 811075) (lf 7449960547)) (node (node (lf 10182728842672787832836) (lf 15436636262) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 59926403964965) (lf 5436448781) (lf 68727732019293)) (node (lf 120407194837147) (lf 864788446912544912) (lf 51682885648454) (lf 3309867))) (node (node (node (lf 10000343173) (lf 15301927012) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 106115557073053) (lf 106993846205060452603936802)) (node (node (lf 1433745) (lf 138550008840236) (lf 1433745) (lf 1433745)) (lf 8412526037914533249156) (lf 13758931077) (lf 68726792429645)) (node (node (lf 99516339626117) (lf 2080847) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488486540) (lf 15906480269) (lf 17114710206)) (node (lf 51129237020685) (lf 1482805) (lf 15101272217) (lf 3342663))) (node (node (node (lf 1368199) (lf 117657945423896) (lf 1368199) (lf 1368199)) (lf 11208532131) (lf 4228341791) (lf 130307766132901)) (node (node (lf 14026940557) (lf 12482797626) (lf 14026940557) (lf 14026940557)) (lf 26940786647049) (lf 44535120453641) (lf 7449927727)) (node (lf 118208171548823) (lf 11745452199) (lf 6510223377) (lf 3178765)) (node (lf 8117414157133615939724) (lf 103915996881045) (lf 53332555816989) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 123155772080156) (lf 92919001325701) (lf 92919001325701)) (lf 55528894275619) (lf 106115691421881) (lf 131407277777095)) (node (node (lf 3025491222364862709779) (lf 117660629778496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 8560118009301034107016) (lf 647245) (lf 1007667)) (node (lf 119309428007061) (lf 35737416605713) (lf 14564352197) (lf 3277079)) (node (lf 10671579287) (lf 105565532881064) (lf 15101304989) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 1105987) (lf 1597603) (lf 1597603)) (lf 53330676293649) (lf 106115557187757) (lf 53332488618016)) (node (node (lf 112711552966797) (lf 98967589650476) (lf 112711552966797) (lf 112711552966797)) (lf 99517413531813) (lf 1859779) (lf 7315742821)) (node (node (lf 86321931657363) (lf 2080963) (lf 86321931657363) (lf 86321931657363)) (lf 486415151055323172) (lf 7315628109) (lf 68727664902236)) (node (lf 102815008776339) (lf 3557187619) (lf 423386199232135190) (lf 3326257))) (node (node (node (lf 13221601413) (lf 2080775) (lf 13221601413) (lf 13221601413)) (lf 123705863905425) (lf 139100905971885) (lf 1035953273856082082)) (node (node (lf 1695903) (lf 12080144436) (lf 1695903) (lf 1695903)) (lf 6912548903) (lf 1630279) (lf 110016824868412175078228012)) (node (node (lf 6641530511650192507012) (lf 138552827412566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719403) (lf 778319) (lf 3195139)) (node (lf 88521223397525) (lf 29140413874196) (lf 1794139) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 17046896664) (lf 22541666164741) (lf 22541666164741)) (lf 11476983971) (lf 140200686117051) (lf 1062977070778040484)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 26391030824968) (lf 43985364631560) (lf 139654017433774)) (node (lf 1253401) (lf 16040452263) (lf 1008921229322191048) (lf 3211535)) (node (lf 2214846491) (lf 846776247694688404) (lf 68725987057693) (lf 3342687))) (node (node (node (lf 110512261177481) (lf 17046929436) (lf 110512261177481) (lf 110512261177481)) (lf 29139809902597) (lf 106115557171361) (lf 1071984270166769830)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 58827831877675) (lf 876623) (lf 67076786634802)) (node (lf 7969822190145161576596) (lf 4362477609) (lf 14832836757) (lf 3178785)) (node (lf 1318945) (lf 1531963) (lf 16980353229) (lf 10200743943))))) (node (node (node (node (node (lf 286739) (lf 11275395112) (lf 286739) (lf 286739)) (lf 53328528793625) (lf 549471593488007194) (lf 53332690034775)) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (lf 55528357404677) (lf 869299194305052832) (lf 128108474212521)) (node (node (lf 15944596496403) (lf 1597519) (lf 15944596496403) (lf 15944596496403)) (lf 102815948431523) (lf 1794253) (lf 8389615723)) (node (lf 32437673631771) (lf 106114751783085) (lf 118761350267028) (lf 3326245))) (node (node (node (lf 4630585349) (lf 1105999) (lf 4630585349) (lf 4630585349)) (lf 123705863954589) (lf 139100906021045) (lf 1013430876934635680)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 125905424130181) (lf 11953940561512599404548) (lf 68726792478765)) (node (node (lf 12147925139) (lf 138551887888456) (lf 12147925139) (lf 12147925139)) (lf 103915460059301) (lf 15906513101) (lf 16980345020)) (node (lf 1286173) (lf 3959840803) (lf 118211594469526) (lf 3178821))) (node (node (node (lf 1105927) (lf 98966247473176) (lf 1105927) (lf 1105927)) (lf 8265006124671624773776) (lf 1564735) (lf 59380406698052)) (node (node (lf 3288473609) (lf 117659824472116) (lf 3288473609) (lf 3288473609)) (lf 127005338443943) (lf 127008023060679) (lf 138554371768524)) (node (node (lf 2080579607) (lf 138553766936676) (lf 2080579607) (lf 2080579607)) (lf 4228243499) (lf 1712209) (lf 3293443)) (node (lf 88521223348365) (lf 101716973740181) (lf 6376087635) (lf 3342673))) (node (node (node (lf 40134926016521) (lf 105563585773596) (lf 40134926016521) (lf 40134926016521)) (lf 8338730055520019054755) (lf 864796144299262110) (lf 61029808365639)) (node (node (lf 1543675923) (lf 138550948364346) (lf 1543675923) (lf 1543675923)) (lf 128105521160357) (lf 128107668906121) (lf 7382859856)) (node (lf 17593863946260) (lf 3288719405) (lf 12470404365078690807826) (lf 3178773)) (node (lf 6375596059) (lf 4161159190) (lf 139103322218715) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 12080701492) (lf 1204357) (lf 1204357)) (lf 53328528777241) (lf 102816351084699) (lf 12913148743045081579550)) (node (node (lf 9887797112474236461060) (lf 13892911144) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 88255274414894044026257412) (lf 565315) (lf 7449976939)) (node (node (lf 29139004497941) (lf 15033983072) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 5436448837) (lf 8255135803)) (node (lf 10404369013426501148690) (lf 106114751766673) (lf 52232641470535) (lf 3309863))) (node (node (node (lf 4630683653) (lf 15033171975) (lf 4630683653) (lf 4630683653)) (lf 88521223381137) (lf 106115557138605) (lf 6778806307)) (node (node (lf 9961593105864873607174) (lf 123156845821996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 125906229436549) (lf 13490495621) (lf 8389501005)) (node (node (lf 99516071190661) (lf 15301640271) (lf 99516071190661) (lf 99516071190661)) (lf 130303739076749) (lf 13758931085) (lf 2089198)) (node (lf 51129237069837) (lf 12550824099) (lf 123709622509721) (lf 3211591))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 2885984291) (lf 4362592303) (lf 130307497681093)) (node (node (lf 5436219409) (lf 138550545711156) (lf 5436219409) (lf 5436219409)) (lf 1384489) (lf 1646665) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 17047715964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702699) (lf 6510223433) (lf 3211529)) (node (lf 6936696433977169445004) (lf 103916265447589) (lf 120960977617050) (lf 3244381))) (node (node (node (lf 79791760605864921497911300) (lf 10469629980) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 55528088969251) (lf 4362584096) (lf 60480052543526)) (node (node (lf 1812127763) (lf 109964048269376) (lf 1812127763) (lf 1812127763)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 7248412720)) (node (lf 88520954929301) (lf 35737416605737) (lf 14698602707) (lf 3162391)) (node (lf 10805829787) (lf 106115288703129) (lf 139103053766813) (lf 3309935)))) (node (node (node (node (lf 1335431) (lf 12886007872) (lf 1335431) (lf 1335431)) (lf 35736342700049) (lf 846779546229620890) (lf 53332622934096)) (node (node (lf 112711552868493) (lf 126455112319016) (lf 112711552868493) (lf 112711552868493)) (lf 99517413499043) (lf 1614019) (lf 8255299691)) (node (node (lf 10182836929063844724740) (lf 16912449603) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 26941055082509) (lf 6241755205) (lf 68727664902236)) (node (lf 102814874558611) (lf 1466419) (lf 51682885648406) (lf 3326251))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 139101174472877) (lf 15504023779)) (node (node (lf 1302663) (lf 17047060524) (lf 1302663) (lf 1302663)) (lf 1368103) (lf 125907840311429) (lf 68726792429613)) (node (node (lf 10537312389) (lf 2080975) (lf 10537312389) (lf 10537312389)) (lf 8707709974640019669132) (lf 8707854109071898083468) (lf 17114710206)) (node (lf 414348759850500116) (lf 29140480991253) (lf 14564270233) (lf 3162443))) (node (node (node (lf 1630343) (lf 123155503644696) (lf 1630343) (lf 1630343)) (lf 11476967587) (lf 11732417495893935505438) (lf 128108474179749)) (node (node (lf 10805715081) (lf 13087752250) (lf 10805715081) (lf 10805715081)) (lf 26391030841380) (lf 44535120437257) (lf 13503516619794991923246)) (node (lf 711652314142883974) (lf 12819226795) (lf 101553310987325458780586000) (lf 3260685)) (node (lf 8117414155484147122316) (lf 846777897163571364) (lf 68725718605853) (lf 3244383))) (node (node (node (lf 110512261111941) (lf 125354795368476) (lf 110512261111941) (lf 110512261111941)) (lf 29140078370853) (lf 106115691421857) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 1400875) (lf 745549) (lf 811091)) (node (lf 119309428072601) (lf 4362477613) (lf 14832787653) (lf 3244315)) (node (lf 12819095707) (lf 105565532881048) (lf 139103322218701) (lf 3195259)))) (node (node (node (node (lf 873787397950718084) (lf 1597575) (lf 873787397950718084) (lf 873787397950718084)) (lf 87046200935750735069642768) (lf 106115557187741) (lf 123709823844560)) (node (node (lf 918820095555379332) (lf 102266124582956) (lf 918820095555379332) (lf 918820095555379332)) (lf 95119098552453) (lf 1613893) (lf 8389501035)) (node (node (lf 99516071190675) (lf 13422420040) (lf 99516071190675) (lf 99516071190675)) (lf 486415151055323148) (lf 6241755149) (lf 8389492828)) (node (lf 120409073868947) (lf 3557187603) (lf 118761685926086) (lf 3244351))) (node (node (node (lf 11074183301) (lf 2080903) (lf 11074183301) (lf 11074183301)) (lf 123708011454617) (lf 139100905971869) (lf 1876069)) (node (node (lf 927837191354318982) (lf 13087703092) (lf 927837191354318982) (lf 927837191354318982)) (lf 6912532515) (lf 56630687899719) (lf 139104127590605)) (node (node (lf 1237015) (lf 17047404630) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 909391) (lf 3227907)) (node (lf 88521223397517) (lf 29140413874196) (lf 6376104027) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 92369446043676) (lf 40133852209157) (lf 40133852209157)) (lf 12013854883) (lf 140200686117039) (lf 1044961022799544484)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 97318121824421) (lf 43985364615176) (lf 7449976913)) (node (lf 18143619768341) (lf 16040583343) (lf 941365585509941392) (lf 3244303)) (node (lf 2214846487) (lf 846777897163456660) (lf 68725718491165) (lf 3228003))) (node (node (node (lf 110512261243017) (lf 94569274638376) (lf 110512261243017) (lf 110512261243017)) (lf 55528894308389) (lf 106115288670369) (lf 1071983720075411622)) (node (node (lf 12013723795) (lf 17047224384) (lf 12013723795) (lf 12013723795)) (lf 10994736874783114616866) (lf 745539) (lf 1859795)) (node (lf 7969822186296669536392) (lf 3288670225) (lf 14564237461) (lf 3178789)) (node (lf 18144022470681) (lf 279255615845777434) (lf 14832738461) (lf 10201653272))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11244a8c37708d9 0x2556256858292a7 0x255e2ea86070c31 0x25662a685db0c39) (w 0x256e2cb86fb07cd 0x25760a6860908a2 0x257e16086d50cdd 0xc224b0c1490b31)) (q (w 0x89c05f496384ae 0x103419a4965846e 0x1fd43cc440d8852 0x1c2c38c47998eb6) (w 0x25a6219872492cf 0x1eea4b5c5f30e45 0x2c281873f0fe6 0x25be08283dc92db))) (q (q (w 0x119e05980b508cd 0x25c62f585fd0a15 0xee24b9c3990775 0x1d0439f49758736) (w 0x1d723a0c00b0e7f 0x2c057873d0ff2 0x22c0c4818712ef 0xaca0ddc1bb036e)) (q (w 0x1c124bcc00f0032 0xfb4241497b8ae6 0x25fe10a846e92fb 0xee24c0c39b0775) (w 0xc4c236498384fe 0x169a189c4010e32 0x97416649858ad2 0x262614283b8930f)))) (q (q (q (w 0x18624c5c2770771 0x1d2c3b2498d8bba 0x1d963da874b815e 0x263e09983f107bd) (w 0x264633786f907d1 0xf724c9c42507b9 0x1fd43a649958272 0x265e057806f0eb6)) (q (w 0x16124ccc26905e9 0x1c624cdc1210ada 0x15a42cf499d8d36 0x17e42f4850a933f) (w 0x268615e866e8bd3 0x11ca4d1c6010e55 0x3f40ab49a5841a 0x21c19c49a783ea))) (q (q (w 0xeb409383d8810f 0x26ae2b485a29353 0x1c9a4d6c4470e65 0x25c439349af8c02) (w 0x26c631c870492e3 0x26ce37f85750cbd 0x1ee24dac5310d99 0x2bc281875d0ff2)) (q (w 0x26e62be8726936f 0x22123b7c7f50edd 0x5fa4ddc3ef07e2 0x1c9a4dec1330b6e) (w 0x8fc4a049bf8866 0x204c00f49c191f2 0x15b408148d791ae 0x2716090801e9387))))) (q (q (q (q (w 0x271e1f883f31175 0x1caa4e4c29d1161 0x273621e89cb8d82 0x5fa3c9c7f90f25) (w 0x1c924e7c5b70242 0x10dc39649d18d82 0xfb417549d38d82 0xf624eac38b053a)) (q (w 0x27661d689d7823e 0x161a4edc5d10e51 0x271637f8639138a 0x1b044eec4370e49) (w 0x27862b5858493bf 0xf5a4f1c45d0e65 0x117420949e58756 0x27a614983d693cf))) (q (q (w 0x2fa4f5c389017d 0x2fa4f6c35103e6 0xe641f2445b88b6 0x125c24c84ee93df) (w 0x18ac32549f1803e 0x27d61cc83bc93e7 0x23e24fbc4ad0cbd 0x1c2c38d49f993e6)) (q (w 0x27f62b6858693f7 0x1eca4ffc4c70b45 0x1ccc4a247b38fda 0x280e21e83d69403) (w 0x2816296852b0e45 0x280a503c6370cbd 0x1b0432e4a03852e 0xf72505c2ab1413)))) (q (q (q (w 0x283e21e8a0d852e 0x1c9a508c6370cb5 0xd5c05f4a13886e 0x2856183833286af) (w 0x285e22f8461017d 0x25c443d4a19890a 0x180421c872692e3 0x287637f85849437)) (q (w 0x287e2db812d02f5 0x5e2510c6b70e3d 0x10b43934a238462 0xd5a513c601144b) (w 0xd5e209841703e6 0xe242414a2983de 0x116e22c845a9457 0x1612516c23302f5))) (q (q (w 0x4b4517c6010ad2 0x28ce18384169463 0x28d62318465017d 0x7ce11581f31401) (w 0x140a500c4230825 0x18e432e47b98f72 0x28e634d872a946f 0x162251dc4ad0cb5)) (q (w 0x1bd438d4a3d8ba2 0x290634d8334947f 0x122a521c3070821 0x8cc47b4a45847e) (w 0x32426c4a478462 0x3142384a4989b6 0x1a142644a4b818e 0x15543774a4d899a)))))) (q (q (q (q (q (w 0x1922528c381149f 0x1edc2814a538c56 0xd4c05f473b8e76 0x4c42c3435381ba) (w 0x29562b585828f6f 0x197a52bc56f0b3d 0x1c1252cc2a70972 0x1a0432f4a5b8ad2)) (q (w 0x162252ec637095a 0x12cc2c14a5f8ad6 0x1ce43fa876694c3 0x2fa531c00b022a) (w 0x1aa438c4a6581ba 0x1d843f687a094cf 0x106c1d483d694d3 0x29b62e581a294d7))) (q (q (w 0x17ac52f4a6f81f2 0x29c615e82d894bf 0x1c62539c2bd05ad 0xfa253ac6490de2) (w 0xbb253bc04b009a 0x52449f4a798d06 0x29f6358896694f7 0x19ea53fc2bd07c9)) (q (w 0x2a0631b84c70d02 0x262a541c54f09b9 0x12f433f4a858736 0x2a1e37684d90d9e) (w 0x1c74544c6f10c91 0x12c6258865e8e3b 0xc32545c06902d1 0xf92546c35504ba)))) (q (q (q (w 0xce2547c2bb08a6 0x1d143de4a91813a 0x1ef63e887458a06 0x19823e8c27905b9) (w 0xbdc2034a938966 0x2a5e341865c952b 0x83c54cc06902d9 0x2a761bb84729537)) (q (w 0x192254fc37d08e5 0xb72550c62b0d5a 0x8342374aa380b2 0x2a9e3dd8502954b) (w 0x1982554c54f0c39 0xaac1ee4aab8a5e 0xa941f683d6955b 0x2ac610a8472955f))) (q (q (w 0xf62559c13907b1 0x2ade2198ab58266 0x2ac255cc62b0cd9 0x1d740574abb86ee) (w 0x2af6107861c8ebb 0x1e661c18799015d 0x2fa55fc6a90c8d 0x19c2560c38f070e)) (q (w 0x8d422d4ac3897e 0x2b1e0a483e6958b 0x1a4564c54f09bd 0x2b3615e82da9597) (w 0x25da567c27f13e9 0xee2568c1470286 0x18cc4b64ad38732 0x1fc2774ad58c62))))) (q (q (q (q (w 0x2b6613482ea95af 0xf7a56dc6a90e3d 0x1c0c2c34add8862 0x17b42854adf87b6) (w 0x1c0c1ee4ae18bfe 0x24dc5704ae38b0e 0x11242374ae1923a 0x299a573c8e915cb)) (q (w 0x154426e4ae98e16 0x2bb62f585ce95d7 0x1612577c10f0775 0xe641f44af18c02) (w 0x2bd621983de95e7 0xf7257bc27f05b9 0x140a57cc3a90846 0xfb41ef47c18f82))) (q (q (w 0x2bf62ee871a95f7 0x15a42dd4aff8e16 0x1804580c5890b16 0x2c161be8ab09607) (w 0x120a583c533013d 0x18ec3824b098716 0x1d463f987509617 0xbca586c4650e65)) (q (w 0x5240b442f380fe 0x1ccc22383e4961f 0x1eae3f987aa9623 0x2c4e3fa87390015) (w 0x2c5604a822f03b1 0x2c5e2b186070b29 0x99a58cc19703a5 0xc1c1984b1b860e)))) (q (q (q (w 0x4fc2d04b1d8522 0x2c8651f83ba963f 0x1bba409c813017d 0x1ac438f4b238a9e) (w 0x2c9e03c80e2964b 0x1cca594c10512e5 0xe444f54b2b942e 0x2cb613b8ad293d7)) (q (w 0x2cbe14282771129 0x1c7a503c2a1140d 0x2cce34d8b318ba2 0x122a59ac3991305) (w 0x7f42434b3787e6 0x2cee22384869673 0x29fa59ec5cb0825 0x9fc4584b3f8732))) (q (q (w 0xadc13482ee9683 0x2d1634d87169687 0x1bb25a3c69b0671 0x16625a4c55506fe) (w 0x1fb43b04b4b87c6 0x115c53480ae8ec3 0x2d361b5837f14d3 0x2d3e1c583f90909)) (q (w 0x2d4622e893708b5 0x142a3c0c7f90f01 0x17a25a9c81f1052 0x2b4a2f4c81f1052) (w 0x1fd43be481f84d2 0x1694416477d8eb6 0x185c26885949053 0x1df63be80ae89a3))))))) (q (q (q (q (q (q (w 0x1cdc5aac6cf0dcd 0x2d66367873696af 0x278c43e4b5b8dda 0x2d7e22e873496bb) (w 0x9845b0c25f0e09 0x204e46e881284c3 0xcd25b1c73311d1 0x27d25b2c5310a66)) (q (w 0x27ec4694b6784d2 0x2c39f877696d3 0x1e943f1473f831a 0x2dae00586350e92) (w 0x2fa5b6c1970825 0x1fd43bf4b6f871a 0x1ce6005828d0e72 0x99a5b8c6f90c91))) (q (q (w 0x3744f64b738c72 0x1eec3f987de93db 0xcc23ddc5030c6a 0x1cf4005430d861a) (w 0xe7413e87408e7b 0x1d8405747df873e 0x2b5e2638ad68ec3 0x269a5bac62b0cdd)) (q (w 0x70c53749a780a6 0x29be1ac83088387 0x1322265c4990995 0x126426644c98932) (w 0x18f624e863c899b 0x12ea36ec5450db9 0x15416644bb892e 0xb2e02a82ca859b)))) (q (q (q (w 0x261a36dc5450db5 0x14c0ac498786aa 0x55e029815682b3 0x15720adc05302b5) (w 0x15042af455d8a82 0x20e02880828a83 0x212040c0510101 0xeac501408580a2)) (q (w 0xd4e2a283528abf 0x155a0a7c04b029d 0x13c26045578a72 0x130e02784c28983) (w 0x1aa262c04f0989 0x124036406b8092 0x1be024806e80db 0x129a252c48f0949))) (q (q (w 0x14f430644a7891e 0x183e29e860e8c1b 0x18d236bc53f0dad 0x124c2b34635892a) (w 0xb0e02682c28acf 0x2932501c3ab141d 0x15ac5764a0f8932 0x265e0248996949b)) (q (w 0x28a24e2c49d1389 0x125456a40bd817a 0x25c643589709453 0x2d32568c04b15a1) (w 0x1d240054ad586fa 0x1d0e3a1800a8e93 0x2ba005c7470015 0x1d6c05747478ebe))))) (q (q (q (q (w 0x2be3b180ae8eb7 0x159a281c7bf0a05 0x1f342b3475f8f96 0x159e3e485668ec7) (w 0x18d23dfc7e30c69 0x1fdc38846358fc2 0x1c463fd87108f93 0x1f9a3c4c7f50f11)) (q (w 0x1fd43ad47cb8fea 0x1da63fc87688eb7 0x1f923d4c7f90f51 0x1fe439e47cd8ff2) (w 0x1ee63fc87b88e7b 0x1ec23e4c7f90f91 0x1fcc3b547b18fe6 0x1dce3f987728ed7))) (q (q (w 0x1e323c1c7f30f05 0x1fcc2b3478d8fe6 0x1d5e3f687568acf 0x2a3a1c7ed0e85) (w 0x1f6c057400b8fb6 0x140e3ed8502815f 0x1d623a9c7a50ea5 0x1e943bd47598f4a)) (q (w 0x1e1e3d287868ef7 0x1e5a3c8c7a50f21 0x1e943ce47978f4a 0x1e8e3d287a28f3b) (w 0x7a3a4c7a50e91 0x125c00f449d893a 0x1416282801e892f 0x7a24dc49b003d)))) (q (q (q (w 0x126400f448d891a 0x1426284801e8933 0x7a3d2c81b003d 0x240c00f47db920e) (w 0x1f8e452801e8fc3 0x7a3f2c889003d 0x244c00f47e7923a 0x1fce435801e8fdb)) (q (w 0x7a3fac915003d 0x22fc00f47f79216 0x1fee476801e8ff3 0x7a40dc84f003d) (w 0x243c00f484f9232 0x6e00d850a803f 0x142a009c0130a15 0x1244260401d803a))) (q (q (w 0x130e24884c28983 0x1302262c4910989 0x14ec26144c18a76 0x131629d84c48987) (w 0x1322265c5430995 0x150c26644c98a86 0x142e02a8986899b 0x1262246c81d0919)) (q (w 0x11c3d2449980ae 0x1f6e41387da8f4b 0x1f822a1c543141d 0x202c3f147e19046) (w 0x1f9640387e48fc7 0x1fb23f3c83f0fcd 0x200c3f947ed906a 0x1fd641b87f48fe7)))))) (q (q (q (q (q (w 0x1fe23fbc82d0fed 0x205c3fd47f9901e 0x200e3ff881a8ff7 0x7a40dc83b109d) (w 0x2dc05e401f9062 0x20c64388970817b 0x23cc183801b0ff5 0xa32427c8f30026)) (q (w 0x1d043bf8aa70d6a 0xf404f486b9626 0x222624b8588813f 0x1422452c703075e) (w 0xec420b48bf833e 0xf9a476c509117e 0x9fc43b49038732 0x1c0c2c4490790be))) (q (q (w 0x5e42d6815a9217 0xebc20b490f8306 0x2a9a476c5cb11da 0x1c642eb85df0e0e) (w 0x64c20a49138e3e 0x40a48ac45b017e 0xec42b68151033a 0x247635488949233)) (q (w 0x1bf24b8c3b11385 0xe3c48a49878c5a 0x162248ac41d070e 0x1622507c5310a5a) (w 0xe7c3a04aed8a5e 0x17c429b4b4d873a 0x14225bbc4a90ab2 0xce25bcc3b1075e)))) (q (q (q (w 0x2dee25c80430d8e 0x25da5bec56b0b9d 0x5f25bfc48d0fb6 0xfa409f817b05c6) (w 0x1a7c4db42e3856e 0x20bc4bb4b8186da 0x9d45c1c90d125a 0x3f40ad4b859282)) (q (w 0x8540db40fd83ea 0x9ec16e4b878bba 0xe4e05983929713 0x13125c5c3770ddd) (w 0xb623b2c53b0eca 0xb6a5c6c2b904d6 0x2e3e56882bb06c6 0x294a5c8c3730ddd))) (q (q (w 0xae45684b9384f6 0x2e5e0a488f4972b 0x2b1a5ccc9bf1141 0xaec5ca4b9b935a) (w 0x2e760348a82972b 0x2e7e00e801b0fe5 0x2e8600e801b11ad 0x1bba5d1c36f08d9)) (q (w 0x743f14ba58d36 0x1e5417f4ba78036 0x12f42d24ba98016 0x2eae2a689b68b4b) (w 0x2eb61d6812307b1 0xf5a5d7c3ab1035 0x11b25d8c3ab052e 0x111c5b14bb386fa))))) (q (q (q (q (w 0x1ba25dac46d16c7 0x4c3fd4bb786e6 0x1fe25dcc01d0036 0x2eee00e801b0026) (w 0xc825d3c013174d 0x22da044c3710112 0x17416c4bbd8e66 0xbec3198252977f)) (q (w 0x2f0603482dc85f7 0x2f0e031821902d9 0x2866245838f1431 0x2b2a5d0c0131741) (w 0x18ac3384bc5893e 0x130a5e4c2bd178f 0x13625e5c7470f62 0x1b3c3744bcd897a))) (q (q (w 0x2f4621c81d8979f 0x2a0433b835d0db9 0x12c236ec4c70c6e 0x83443a4a81855e) (w 0x1b3c3974bd38436 0x2f5e13d864897ab 0x1afc462c8c51775 0x2f6613b8bc09777)) (q (w 0x5a25edcbcf0e61 0x2d025eec04b0092 0x4c5cf4b4184ee 0x23ce4798bb8973f) (w 0x1ba45dcc44716b1 0x18a43244bdf88da 0x12ac340865a97c3 0x1a7431686488957)))) (q (q (q (w 0x2d5634d8b5497c7 0x1f925efc37717bd 0x2f96009801d0036 0xf7a5f3c6ab154d) (w 0x223c5f24be98552 0x124c24a86fc911f 0x8863be822097cb 0x2fae1b4844b08d9)) (q (w 0x2fb6102844d08dd 0x1b725f7c36105ad 0xae412946dd8d02 0x2fce1b982da97e3) (w 0xf925fac2bb05b5 0x14f430d4bf78696 0x12743824bf98a72 0xdf42384bfb8936))) (q (q (w 0x2ffe3f786d697fb 0x300621e843f10c1 0xdf4601c44908d9 0x14e429f86ec980b) (w 0x30261fd83de980f 0x302e219843f10cd 0x3036025804902d5 0x2f92607c6330ce1)) (q (w 0x1a416c4c118742 0x22bc15589409827 0x1d743698aa6982b 0xb6a369c73d0e82) (w 0x7260bc2d7004a 0x1872548c2971522 0x85c0b64c198426 0x9bc3244c1b80c6)))))))) (q (q (q (q (q (q (q (w 0x307e5e98472983b 0x30861b9837d1141 0xdf4611c21b08e5 0x309e1b08486984b) (w 0x30a6031820b02d9 0x11ba615c49f0cc1 0x83454e4c2d8436 0x4c00d881a985f)) (q (w 0x1b5a499c933003a 0x11541f34c318fd2 0x30d610781669867 0x11261bc20508dd) (w 0xa0416e4c398132 0x11245d14c3b80ba 0x30fe31c8660987b 0xf9a620c2170e8d))) (q (q (w 0x51c6194c438742 0xf945ca83e6988b 0x9ac15c82d6988f 0x1f4602e87d09893) (w 0x1c12625cc490e82 0xddc43f4c4d8ade 0x244441989b6989f 0x228c4db4c51925e)) (q (w 0x3072629c8a91012 0x14fc3734c1d8c5e 0x7942044c558a72 0x58416c440983d2) (w 0x14e429e861698af 0x316e357871698b3 0x21d40918135003d 0x7960f2840298bb)))) (q (q (q (w 0x317e218842f10c1 0x1bf23dec7bd0bc1 0xdac5fa4c6184a2 0x81c0a3816a97eb) (w 0x31961b086e898c7 0xdec633c21708e5 0x20bc48689b698d3 0x20f448d89b698d7)) (q (w 0x31be1d08a7e98db 0x1d72638c26d0e79 0xf8c16d4c738f26 0x200443489b698eb) (w 0x2a9c317874098ef 0x31ee37b867098f3 0x2a3a622c3a11889 0x18b43234a8f8742))) (q (q (w 0x31fe36b86ec98fb 0xb620eec1dd0805 0xd0c16b4c81851e 0x7742374c838696) (w 0x7ac30c41dd889a 0xe9437e4c8583be 0x322604a81d8990f 0x1fd2645c62d17ad)) (q (w 0x31aa646c8790246 0xeb43824c6b925a 0x114c3a34c8f8ae6 0x1a5437e4c9188aa) (w 0x324e1be89a48d2b 0x325621d812307b9 0x323643c81351919 0x325e4308bad0fc5))))) (q (q (q (q (w 0xaac64cc2af0fc5 0xf641ef83ad0756 0x218c21a889c9937 0x28662178a18993b) (w 0x1a4c0c6877b0f81 0x3bc64fc4010806 0xd741654ca18806 0x329633d86771947)) (q (w 0x161a653c43110c9 0x12b432f8ca98dfe 0x32b60998af89957 0x1d3a657c14907d5) (w 0x1cf2658c4a50f52 0x29ca659c3a3074a 0x32de13d8cb586e6 0x182e553860b0e8d))) (q (q (w 0x32e62b1856512d9 0x5b2645c6a51915 0x188265dc05d021a 0x10425d4cbd8bca) (w 0x7c40ab4cbf8b0a 0x330e4ab8aa69983 0xf5a58fcb1f02cd 0x331614e83a90846)) (q (w 0x290a5b6c3b116d9 0xa241de4a43875e 0x1cf43d784c0998f 0xd761ae87309993) (w 0x1dd40a74ccb86b6 0xfa41f2874303d2 0x1144104846e999b 0x334625c8496999f)))) (q (q (q (w 0x1caa669c5b70b0d 0x2bea66ac5890cb2 0x17f45d04cd7854a 0x336e2b58ba099b3) (w 0x336266ec7030b09 0x18dc33d4cd98bd6 0xeb41d58cd099bf 0x2e82668c3db15be)) (q (w 0x4042e74ba191ba 0x1c8c21e86ca99c3 0xa4c46b4ce38e4e 0x237466c4ce58546) (w 0x339e4af8ad099b3 0x235a66cccd90e4d 0x2b4a674c1270276 0xd7c36d4ceb850a))) (q (q (w 0x2f02676c7330e5e 0xe442454cef86e6 0x11c2679c23519e3 0x14c43934cf58436) (w 0x33e639286cb19ef 0x1ba267dc5eb0e4d 0x153c3764cfd8d5a 0x34063a487ac99ff)) (q (w 0x2a6a681c27f14a5 0x1bec2cb4d05821e 0x2eaa683c149158e 0x12bc3db4bab8aaa) (w 0x342e2f585849a13 0xf62686c6f70cd9 0x16426e4d0f8256 0x344e2b485829a23)))))) (q (q (q (q (q (w 0x2f9a68ac4a31699 0x4142c34be78d3a 0x34662a7861a9a2f 0xf7268dc5f30c41) (w 0x1bc438d4d1d84d2 0x348624f86469a3f 0x1c5a691c13315bd 0xaac6684d258de2)) (q (w 0x12fc26e4d278266 0x2c7e0828b1e9a53 0xc32695c20f1319 0xeea186c29f0132) (w 0x1c623efc3c10fbe 0x2e044db8d2d8e0e 0x1a7c6964d2f86da 0x34c636a86ec9a5b))) (q (q (w 0xb5a699c49f0b11 0x9fc3264d3584fe 0x34e611c86209a6f 0x191a69dc6a3154d) (w 0x1aa46814d3d9a4a 0x34fe5b883b89a07 0x1cf45a681090775 0x2d326a0c75d0e8e)) (q (w 0x350e1e083b90222 0x351608285d10b09 0x26da6a3c6f10c8d 0x11ca6a4c6090c0e) (w 0x19326a5c37b043a 0x8744db4d4d8d52 0x11b42398ccf089e 0x35461be82d69a9f)))) (q (q (q (w 0xf946a9c2d10771 0x14742e98aa69aab 0x1c6a6abc71b0e32 0x356e2e98d598e12) (w 0x1c7a6aec5d91a5d 0x4b42c54d5f8ba6 0xe646aa846c9ac3 0x358e37a87189aab)) (q (w 0x5aa6b2ccb307d1 0x1bec2cc4c7598ea 0x35a6659875c9acf 0x35ae1d583ad11ad) (w 0x12fc2cc86fb07d1 0x1b3c4c84d6d8292 0x351438d4d6f8e6a 0xb4c0b44d458776))) (q (q (w 0x35ce2e88d329ae3 0x35d615d82b912ed 0x1ee26bbc21902d5 0x18326bcc5d30bb2) (w 0x7840b54d7b8faa 0x1abc5c04d7d828e 0x238a6bfc3811703 0x23626c0c89f0d6e)) (q (w 0x1c245c04d838a9e 0x1c625c0c71b0e3e 0x35726c2c7070d4e 0x2e062288b810ba6) (w 0x19ba6aec6f5158d 0x361e53f82bd0df2 0x16526c4c1950b9d 0x31430d4c7b98f6))))) (q (q (q (q (w 0x351c38c4d8b8192 0x363601384a69a8f 0x1bba59bc231166d 0x2e6a6c7c0c70192) (w 0x89405f4d918732 0x5ac2238b389b27 0x8d46c94b3987ce 0xeec085873c9b27)) (q (w 0x1be412882891b2b 0x365e37286470c9a 0x1d726ccc2750e81 0x365e067849f1b2e) (w 0x366e1dc86f90c95 0x365c1008b6308dd 0x2d8e40888d511b6 0xeec08581130e81))) (q (q (w 0xeea6cbc6f90c5e 0x2d346ca4d9d8216 0x2d8a6cac2750512 0x190c6a34b6386da) (w 0x1c6432086f90772 0xd3436b46418de2 0x162c5b1846d0dd2 0x153c47085f30b6a)) (q (w 0x4143f5862d0c56 0x20446cb83b90c86 0xeec087884911aa 0x2d8e32088e70df2) (w 0x330a46ec8dd19b5 0x17cc47082150a9a 0x131c46f88dd0b0a 0x1fc27984f10952)))) (q (q (q (w 0x2d8c46c85b70d0a 0x43c13f88491106 0x365c1dd83b9020a 0x1be440888d511b6) (w 0x239c31588e50c5a 0x1b5a278c5470c82 0x190c37386ef0686 0x23546cb83b90fd6)) (q (w 0x18ac31686f91022 0x1be44c144f189e2 0x11441c0874689e7 0x19061a0881111b6) (w 0x804108836d0eb9 0x1d0439e864108de 0x236c5da89730216 0xa2413a881111aa))) (q (q (w 0x23762d685868c83 0x17442f98a3f11cd 0x21245b1c5b50b16 0x192c082810f093e) (w 0x2ac447083b90782 0x1d1a5dac64109e2 0x187430c80cf03da 0x2f8c5534cc38682)) (q (w 0x8542378cc30baa 0x235446d8b6311c2 0x12843a088491022 0x4140878113093e) (w 0xf04325839d073e 0x13c440888d50772 0x2ed65da864111b2 0x12925b1c49f16c5))))))) (q (q (q (q (q (q (w 0x1e9c32586490a32 0xe741cf81131626 0x235466dc3b90782 0x2ed426784f11022) (w 0x60c0f8817e89e3 0x365e15b82ee976b 0x8446cfc38108e5 0x13c632084f09b43)) (q (w 0x1cc2320cacf1105 0x369636c8da388be 0x17746d3ca3f0771 0x36ae3d384a49b53) (w 0x13cc66d4dad9626 0x9fc267881111aa 0x8fc2da8d1a99b7 0x134630384d09a37))) (q (q (w 0x134446f856911b9 0x227c6458aa70baa 0x12843a08725086e 0x414089869b093e) (w 0x192c37d839d073e 0x23841dc83c10c92 0x204446a88db1a36 0x236413f84f111a6)) (q (w 0x2d8a46ec4f319b6 0xee41e0864b020a 0x239c6d484f311c2 0x2376441827f11ba) (w 0x2374424810f0c81 0x237634d89da8c83 0x234c4edc43719b1 0x27d4142889f09e2)))) (q (q (q (w 0xe2c5224b63821e 0x25aa522c3f3086e 0xee437c86490d36 0x1904522889f050a) (w 0x2122320c4f111a6 0xee2320c64116c6 0xa1435b8a459ac6 0x175c2ef8d3a96c7)) (q (w 0x28fc3a08cd98e32 0x42c08986f5073a 0x336266dc3c10772 0x336637a8a3f169a) (w 0x2a9c68dc5d71ab1 0x1d0448986b50d46 0xa2466c83bb0216 0x19044738cdb04ea))) (q (q (w 0x190640888d511b6 0x33662ee810f1641 0x238469dc5dd15b5 0x276c44f46418c82) (w 0x239c1cc83b9050a 0x13c627888d30c82 0xbaa320c62d18f1 0xa1469f49db856e)) (q (w 0x1c1c351871898f3 0xe7c08483bc9ab3 0x10ec4ca4daf84fe 0x35c66b883e89b63) (w 0xf741ed842f07f5 0x36d62a2872e9b67 0x2d4c6dbc3b317f5 0x35b26dcc01b0026))))) (q (q (q (q (w 0x3e42e74dbb857a 0x746dc4dbd8ae6 0xeb41f789d69b73 0x36fe14d89e493af) (w 0x2992555c5351555 0x21c45cf4a6583de 0x28061d48a0090e3 0xa9c14a84990cf5)) (q (w 0xd445b74b9f8c6e 0xbb406c82f096df 0x3c00c82b481b3 0x4b42db858a856b) (w 0x370e21d83de9b83 0x97c6e2c3ad0ff5 0x371e3548a5284bf 0x16142c18127092d))) (q (q (w 0x23d41bb88ac9b93 0xea421384129b97 0x373e21283d89b9b 0x1cda375c6cf0dd5) (w 0xeac4f44dd194de 0x1f9a6e9c7f713d3 0x16226eac2930546 0x296409b8dd78dfe)) (q (w 0x376e13483da9bb3 0x37761d6812307b5 0x161c2c2852b0975 0x17fc2f680128a57) (w 0x126a6ecc4b91bb2 0xf6a6efc2930546 0x37862b68ddf0e06 0x1c926f1cbd50dcd)))) (q (q (q (w 0xbf434c4de5887a 0x128c4b642fd8da2 0x154426f46998942 0x379e6ac8d568aa3) (w 0x75a6f4c62b1585 0x364a6f5c429032e 0x37b624184850712 0x2a82584c4371611)) (q (w 0x20c1784def850a 0x15c2644df181b2 0x37ce35487168993 0x4a66fc68319bd) (w 0x37d639585eb0bfa 0x23126fbc6870cb5 0x1b0419c4df98bfa 0x343668685989bf7))) (q (q (w 0x258e22c8963082d 0x38c29b81c10345 0xc9c19183290826 0x24c0078043006e) (w 0xc9e29185408647 0x24dc00e801b0fcd 0x128c144864a8a47 0x1e40ad81809bfb)) (q (w 0x1a6c38f4dff8166 0x380e37987189c03 0xeec1dc811318e1 0x38162a784d898e3) (w 0x161a703c1491869 0x36c0404e09895a 0x382e0118a628103 0xf6a706cbb502b5)))))) (q (q (q (q (q (w 0x35a2707c12f0546 0x148a6b4c06300ba 0x1f9a291c9370026 0x74c04c8e11832e) (w 0x132a709c42903b2 0x15c26644cb80ae 0x150e02b8542899b 0x35aa04fc52f013d)) (q (w 0x48448c4d6b8752 0x22ae4558ba69233 0x2f25d3cc5f1939 0x13c3b240bd8166) (w 0x2df62f28b7c8ecb 0x3252255c6370955 0xec44524c95875a 0xbee1d382fa914b))) (q (q (w 0x34c21d3c39b15dd 0x1a0c5cf4c9d86d6 0x31de4378c76973f 0x32e2636c93518d9) (w 0x441864cb98926 0x34c62478dac861b 0x2a425bfc7a516fd 0x14f43054a918876)) (q (w 0x35d60268d748c17 0x2eaa6a4c53d1a91 0x123c34c4bab8a72 0x35a60248d688d33) (w 0x330a5bdc03d16f5 0x36d45954cc397f2 0x13462b184d09657 0x34ba369c53f0da5)))) (q (q (q (w 0x12d45bd4d2f8702 0x36b60318d7696f7 0x36d61f9807902f1 0x173a70ac5eb0e45) (w 0x66c0eb4e178336 0x386e21484129c33 0xebc31d82911635 0x87e3be821e8523)) (q (w 0x1df613e826d0e81 0x26da58dc12b1b9d 0x176438f4dcf8ba6 0x162270fc6b51c3b) (w 0x66c2094e218272 0x389618283309c47 0xf72713c06302d5 0xc5438c4e298536))) (q (q (w 0x38ae1cd84070772 0x242a716c03d1215 0xc0c1984e2f8972 0x38c622c84148607) (w 0x1d22719c45d0821 0x2dc41de4e3581ca 0x66c5bc8a329c6f 0x11044e54a338852)) (q (w 0x38ee0898b4c9c73 0x28271ec3a907b1 0x38fe0e981d701a6 0x305a720c06715d5) (w 0x14fc3ae873d06fa 0x33de67b87249c87 0x391625485ff0b05 0x391e6a683c11195))))) (q (q (q (q (w 0x72724c4291485 0x1b0c00e4e4b8bfe 0x393e14b8db09c9b 0x180439586c50039) (w 0x5c0088a330852 0x394e04e801c9ca3 0x445198429163a 0x28cc7294e55802e)) (q (w 0x2b1a729c0170022 0x392c0ec4e578732 0x10a472581d49cb3 0x392e00b80111466) (w 0x224a72dc1051cb1 0x1b0c5494e5d86fa 0x29cc4a54a938532 0x393419b4a739132))) (q (q (w 0xdf45394e5f8532 0x340c47c4a7391fa 0x398e47d8e619176 0x3982732cbfd11f9) (w 0x23ea730ce651766 0x2202730ce6117fa 0x7f42238e6115a6 0x39541988269158a)) (q (w 0x397c1d78e4f13da 0x4451983071ca6 0x2522562c429002e 0x395638b86f10c92) (w 0x39544a38a531295 0xfe40968b150ba2 0x26bc719845b0916 0x29cc44c4e618852)))) (q (q (q (w 0x29cc5d98e6294e7 0x2254529889694e7 0x398244bc44714e6 0x10a44d788971582) (w 0x742ff8536912f 0x252c315864b093e 0xd4405f80e10d52 0x392c34d833503ee)) (q (w 0x28cc1838e53158a 0x29ce21480170022 0x2254730cbb311f1 0xcd448a844714e6) (w 0xc1c7298e5f0d36 0x10a400b80111466 0x28cc1838e5f112e 0x392c0fb80170022))) (q (q (w 0x394c21489af158a 0x398244bc3af1c9e 0x77c7214a7384fe 0x257c15e83a507d6) (w 0x18ac2388a7f1b0e 0x22f446588bb119a 0x29ce2238a73101a 0x111c539846d1109)) (q (w 0xd4448a80bf0182 0x225c134833106c2 0x28cc1838e5f0496 0x392c0fb80170022) (w 0x394c21489af158a 0x2c7244bc3af1c9e 0x392c0fb889716de 0x10a400b89af158a))))))))) (q (q (q (q (q (q (q (q (w 0x9a432448979ca6 0x10a444b8a4294e7 0x1044223846c912f 0x10a41b08915110a) (w 0xc1c40f8330958b 0xebc72788810852 0x5c18383af158a 0xa461628290958b)) (q (w 0x2c7601384d71a61 0x211c2e8812d1629 0xb6c37a81630e2e 0x22ec23883e507d6) (w 0x34d46aa88f8962b 0x34d44a34b15962a 0x7dc05f8b15119e 0x24544f6869b1c96))) (q (q (w 0xb24198833706c2 0xc1c72f82b704aa 0x10a400b80111466 0x2b1472883af1c9e) (w 0x111c44b82911ca6 0x17fc0ec42c99c92 0x9a472d89f4962b 0x233c31d82c904ce)) (q (w 0x4451983af1c9e 0x394c4f688970852 0x394418380171c92 0x14dc24f8e4696df) (w 0x9a408281c3003a 0x39640fb863b04ce 0x7dc05f80e116de 0xcb44f683511c96)))) (q (q (q (w 0x5c0088a331cbe 0x39247298e4f0852 0x225c31d82c904ce 0x762070c3af060e) (w 0x39544fa81050ba2 0x70e719845b046a 0x298a196cbb311fd 0x34dc073802f188e)) (q (w 0x23ac1cc89f51206 0x39845d9881511e2 0x70c1968a350182 0x1a6c223824b034e) (w 0x99c13480e1066a 0x397c724863b0592 0x10a418380111466 0x394c5628017075e))) (q (q (w 0x38a0e1c8970522 0x11c42a381fd1546 0x28d445d837d0dde 0x111c0e188d11c66) (w 0x99c13483350d36 0x384724863b0592 0xa4456283af1c9e 0x5c1838e53112e)) (q (w 0x57c70540e18852 0x11c448182dd01ce 0x38cc47e837d13ea 0x233c4a789171072) (w 0xb24133826901c2 0xa445628e49088e 0x393c72888970c76 0x394c1d7824b034e))))) (q (q (q (q (w 0x155a070c429060e 0x22ea0e1c73d0f86 0x1be41f242c9966a 0xd4615d86d6865b) (w 0x59a29bc3af1615 0x116c6f647c383d2 0x1b3222dc41f19e6 0x148a44bc65f0a5a)) (q (w 0x1cbc49b4a3399ee 0xfb44f445458a8a 0x2a8e37f85a6926f 0x2b161d2814307d1) (w 0x1ee41b283750eb9 0x33ce1ba89b696df 0x267a705c0e707d1 0xa7457d4e438b5a))) (q (q (w 0x392615e83ea9c8f 0x308a725c21d0e95 0xaac57c4e5186de 0x39562d4899e9ca7) (w 0x25fa72cc42707b1 0x9dc1e04e5b8892 0x39862df871a9cbf 0x94a12ec25d0595)) (q (w 0x4ac56e42538c5e 0x399609783de9cc7 0x126a733c3a91565 0xa6c1578e698ada) (w 0x39b60ba83d69cd7 0x38da71dce3b0781 0x8c42404e3784fe 0x39c61f78ab49cdf)))) (q (q (q (w 0x104a739c5f3137d 0x1ac438c496392c6 0x39de6ba83e89ceb 0x1c7a5d4c3471751) (w 0x39ee3578e798bbe 0x39f609a809903ad 0x25da73fc6af1c39 0x12fc2ca4977849a)) (q (w 0x1c6c2e28d2e9d03 0x3a0e201846d03ba 0x3a1600587850515 0x3a1e08481110e91) (w 0x1ed2744c2a31cc9 0x155460c4e8b8e92 0x3a3612783fe9833 0x1bb2747c21d1b3d))) (q (q (w 0x11044d74e918192 0x3a5625f8e049d27 0x1c9a74bc2151551 0x86c54e4e998856) (w 0x21e04381b89d37 0x1c9a74ec42b0e49 0x10ac3954e9f884e 0x3a8e21087249d43)) (q (w 0x18042f585fd10e1 0x17fc2f689329d4b 0x144430d4ea790f6 0x1b044564ea98c32) (w 0x12b42c54eab9276 0x3abe2f58ea69d5b 0x1612758c5ab12a9 0x21aa759c5830082)))))) (q (q (q (q (q (w 0x2e7c53c4eb584ea 0xab425b8662973f 0x4dc25a858a896f 0x12de36184b69d6f) (w 0xcc45b2803f03b1 0x172c0d24b65813a 0x148a75cc1cf03b2 0x259275dc5f70bce)) (q (w 0x151405f49658a8a 0xd5e2a28356817f 0x28d250bc545142d 0x15144f64a358a8a) (w 0x762a2801c93db 0x2b0248ac5451229 0x151400d4ac18a8a 0x4e2a280128037))) (q (q (w 0x2862548c5451521 0x15146c94a198a8a 0x37662a28dd89b27 0x37b26dcc5451b71) (w 0x15146fa4ded8a8a 0x29962a28a649beb 0x3932070c54501c1 0x15144f54e4d8a8a)) (q (w 0x116e2a2845a93d7 0x12ea2a2c5691d61 0x1cac75985830d8a 0x183a758c4410c02) (w 0x183a75ec61d0b7e 0x26dc3ee849112c2 0xec400f4ebf8e96 0x3b0e4d6846e9d83)))) (q (q (q (w 0x15de37f85770cc1 0x2cbe5978b4110fd 0x162a762c01d0fed 0x17f44794ec78ba2) (w 0x3b2e12a82ca9d93 0x3b1a766c3411a81 0x17bc4474ec7893e 0x14c02b85a29d9f)) (q (w 0x3b462d5859e8b47 0x3b4e1dd81050b11 0x162a76ac01d0fc1 0x156430f4ed7895e) (w 0x3ade2ff8eb69db3 0x3b6e25986c30cc5 0x148a76ec6011395 0x1c9c67b8edf8bd6))) (q (q (w 0x17f435f87229dc3 0x3b962e889fa9dc7 0x3b9e00d801d092d 0x12e42598ee996a6) (w 0xac600982b09dd7 0x7a776c4970cbd 0x3bbe00d8013003a 0x3b16009801b1d89)) (q (w 0x3b7a2b8c5710e09 0x16ac7224edf8bfa 0x34c1244e458ad2 0x3bc60e981d703e2) (w 0x17fc779c5ed0035 0x3bde775865e9deb 0x136277ccea51d4d 0x2aa44cb4efb8a2e))))) (q (q (q (q (w 0x3bfe2fe8eee9dfb 0x2502780c21b1d85 0x4fc2d24f0394ce 0x3c1636283088b4b) (w 0x150e33f85430cf1 0x33fa08ec11d0ff5 0x15ac7754f0786fa 0x3c2e2c2858b1e13)) (q (w 0x150a375c5470dd5 0x385477f4f0d8db2 0x217a787c96b0e46 0x2c3f74ecf9d9e) (w 0x3baa789c6d71e23 0x743f64f158bda 0x2fa78bc0130036 0xdb42364f19845e))) (q (q (w 0x1e405f4f1b889e 0x3c760be818302aa 0x28c278fc01b1005 0xa845044f218b5a) (w 0x30e60948c389413 0x2fa6f1c69b1bc5 0x1982791c23b0452 0x1eda792c4b9055a)) (q (w 0x33dc45547b78972 0x3ca630180129e4f 0x3cae009801d1e3d 0x3cb645a843510f5) (w 0x1aa797c5fd1e55 0x2fea524c4db1492 0x14aa798c1270276 0x3282799c3db0546)))) (q (q (q (w 0xd8419841e583ca 0x385e2b58e169943 0x1d9a79aca0f0d95 0xdbc16b4f379626) (w 0x3cee1b78ab09e73 0x2f2a71dce3b0771 0x10ac4e54bcb8a76 0x36761cf8d9c9e7b)) (q (w 0x1d1a79fc77d1c75 0xbfa7a0c2010422 0x101c316844b18e6 0x238a639c6fd0806) (w 0xdbc2394f4389e2 0x804108874a9e8b 0x346c6c28f450f82 0x47c09787fa9e8f))) (q (q (w 0xa6c15787fa9e93 0x3ae40fb81ce9e97 0x3d363608c3e9d73 0x3d3e025804f0b35) (w 0x87a7a8c4bf10d9 0x17bc7944f53818a 0x3d56304859a9e53 0x7a7abc223039d)) (q (w 0x3c627acc2af0536 0x8bc0bc4f198446 0x126c4444f5b80f2 0x5e411180be9113) (w 0x3d7603a81291eb6 0x3d7e14982a30fed 0x3d8614982a30ff5 0x11b40658365043d))))))) (q (q (q (q (q (q (w 0xa8c00f4f6388de 0x39c2cc4f658526 0x9a41dc4f678aca 0x3dae1bd87469ed3) (w 0x25d27b6c4af0089 0x14646984f6f84fe 0x3dce21383d69ee3 0x3d5a79fcd9d1e7d)) (q (w 0x108c45a4f578326 0x3dde0f485969eeb 0x3b227bcc2f704cd 0x10ac44e4ec98bd6) (w 0x3df606880a09ef7 0x5fa578c12d15e1 0x1a1c2774f7f80a2 0x1fea7c0c07f095a))) (q (q (w 0x125c2c34f838262 0x383c02982931bbe 0x383e099817f07b6 0xa4c1528e690a55) (w 0x1d4028813307b6 0xab461c4e6980fe 0x38472f88b69873 0x298a7c2c98111d2)) (q (w 0xf046fe839d073e 0x35e66bc875c9f0f 0x161a7c4caff11d1 0x3ce27c5c52b0086) (w 0x3d2c1ee4f39857a 0x3e3621e8aac9e97 0x3e3e157829b0fc9 0x1c127c8c6c11d39)))) (q (q (q (w 0x19543924f938752 0x3e56066821e8cab 0x19ec33b82551945 0x3e5e28e864c9947) (w 0x3962745ce8b0985 0x4a408e4e598752 0x4a601e84ba823b 0x3e66025804d07d5)) (q (w 0xea472982ab1cd9 0x392e1048e4a9cdb 0xf7277fc5eb1dfd 0x305c0364f9b8552) (w 0x285614b8a149f3b 0x26425bac2bd16e9 0x169615e86730b4a 0x3ca62168f291395))) (q (q (w 0x2c6a7cfc5ef0035 0xec44bd4b1b8752 0x2fa60978be892f7 0x1c127d0c1f70345) (w 0x3e8420b4fa3875e 0x1b144384fa18822 0x10ac2b58ea50e56 0x126c75b80129f4b)) (q (w 0x3e9e070856b0ada 0x1c0c2b68f8f07b5 0x31ee25f8c7a9f53 0xee27c1c1211f05) (w 0x38927d5cb4d04e2 0xfc46874e25870a 0x276474487fa9a1f 0x33c30e4e8993d2))))) (q (q (q (q (w 0x3ebe12682c29f5b 0x3ec6356854f1715 0x2421adc35b0821 0x6e40898515062e) (w 0x1de43aa818f036e 0x33c71d87610eb6 0x38ea0dbc61d1986 0xc5e3ae87471b2a)) (q (w 0x3cca28accbf1a25 0x383a65fc3db054a 0x32fa6cac3f11cd2 0x4cc7348e0f0ada) (w 0x383e0e58182997f 0x342a71dc6830cbd 0x174474c4d0b8ad6 0x3cce4ec801e9cd3))) (q (q (w 0x47e1d6811f07b5 0xc5a7d9cf6507bd 0x11bc78d80cb0402 0x1c041ed4fb588da) (w 0x11cc79f8f6a9f6f 0x3ee636287289ed7 0xcfc4bb4fbb8c06 0x11b423789ef0196)) (q (w 0x25de1ba84728197 0x9c439e875d043a 0x52c01680ca9f7b 0x24fc481895d15a6) (w 0x20f42d68fbf8776 0x3f061cc89351236 0x20f47e08a311f7d 0x25141cc89351236)))) (q (q (q (w 0x112451388e89463 0x2512518c8ff1462 0x39a445b4fbf92fe 0x2b4c4ab8fbd036e) (w 0x3674239893f0226 0x20f42d68e698776 0x8541cc89351236 0x23a42278451128a)) (q (w 0x28c443e8fbf0892 0x31843a04fc191fe 0x6dc66185c70b92 0x161456985d10c32) (w 0x367423981050226 0x114410a83990776 0x20f42b48449089e 0x39a443e89351236))) (q (q (w 0x113c22488e91f82 0x21f410a8fbf08a2 0x24d448d883d1462 0x28c647f8399128a) (w 0x2712630cd0b1dd5 0x10fc4d74cc38262 0x39ae73585869cd3 0x29727dfc4ad15c6)) (q (w 0x21f2735c4ad1cd6 0x234444d8e69160a 0x3f0647f89451462 0x27646ea8e650fcd) (w 0x23a2732c3f113d2 0x109c43e8fc39cb6 0x3f047328fc5887e 0x28c446888ff128a)))))) (q (q (q (q (q (w 0x4bc15783de9463 0x3f1e6df87e71f83 0x113c2358fad0eb9 0x31b27d6c7b91a9e) (w 0x1abc3dc4fc986d2 0x1c7c3ae87070e12 0x3554667844f0e36 0x24d448d883d1a96)) (q (w 0x1a4438c4fcb928a 0x298c38380ed0dfa 0x113c136827d18da 0x352c6aa8ccf15a6) (w 0xe6448d883d0776 0x5742e985d90bba 0x353a7e5cfcb128a 0x32a18cc3190d76))) (q (q (w 0x32e016890301ce 0x1f9c03a84b91871 0x11ca61cc0e116da 0x21f410a8d9d036e) (w 0x111c2278c391f9b 0x1c2418c88b70196 0x1c6c38f88e90e0e 0x2c846678ad313f6)) (q (w 0x3f3e49a891b107a 0x333c6c28cf31a9d 0x3f4461c88b69fa3 0x111c227844911d2) (w 0x21f46678ad30196 0x3f3c2ee85d90ba6 0x24d448d883d0776 0x3f2c44d8399128a)))) (q (q (q (w 0x1c2435a8fac9873 0x1c6c38f8d590196 0xe641dd8ccf15a6 0x251449a891b107a) (w 0x353a7d6cc391292 0x20f46678d591a5e 0x17642e989351236 0x251461c89491f5a)) (q (w 0x22dc2148fcc9873 0x1c1c384844f0632 0x1c6c38f80cb11d2 0xeec6678ad313f6) (w 0xe6449a891b107a 0x22da18ccc39128a 0x11247e888e90852 0x333c56980cb089e))) (q (q (w 0x24d448d883d0776 0x17642e9887d0732 0x253c61c83190bba 0xc6647f89451462) (w 0x353c61cc3651fa1 0x23a472988b70d76 0x1c7c38587070e12 0x24d448d883d0e36)) (q (w 0x352c7e44fad928a 0x108c732889b1f97 0x1adc4748d4f116e 0x1c7c38587090d6a) (w 0x20f46678d590e36 0x3eb44a489351236 0xc644688133128a 0x3eb647f8a31129e))))) (q (q (q (q (w 0x3f366c2836f1a9d 0xeac48584b90fcd 0x22dc1558aad192a 0x20f4732889b1f9a) (w 0x3f3609989351236 0x23a445b8c391805 0x20f47e684250876 0x22da7e6c9351236)) (q (w 0x226c732843b1872 0x333c6ac8d4f1f96 0x174c43e8fcd1292 0x3eb42e885dd0bb2) (w 0x246c41e831911a2 0x23fc518894f126a 0x2dbc6a74319928a 0x2dbe1bd8fc89463))) (q (q (w 0x28c261cc12b1b85 0x145c7cb4a31999e 0x1cf43a7806e9b87 0x180c2f78f1e9f2f) (w 0x3c7e07089cb1e52 0x3ca630185ef1e55 0x1bf27d6c7ab0949 0x5aa7e4cb4d0ace)) (q (w 0x36146794fcb9b16 0x3f363a987c699e7 0x23ca7e7c6bf0e55 0xd243374fd38d8a) (w 0xa4c15188029fab 0x3f661d484109faf 0x1f8a7edccb3188d 0x4d43f24fdd875a)))) (q (q (q (w 0x217c43f80e10246 0x3f8615d8d689fbf 0xf5a301c6031f9d 0x3dca7e7c4230556) (w 0x15cc00d4f738752 0x3bc46f58103013a 0xa6c51b4103832e 0x28de10b875c8ae7)) (q (w 0x1f92778c2691ee5 0x3f8e43f82a9052e 0xa7414982a30fc5 0x109c7ba4fe39fc6) (w 0x239c21e889e9eeb 0xa947c74f759eea 0x217c15187f29f1f 0x220c212885e9fcb))) (q (q (w 0x124424a866c9fcf 0x22c414e8c389fd3 0xa4c40d4feb90ee 0x3e842e684169fdb) (w 0x12f42cc4fef9f26 0xddc67e4ff18cfe 0x3fce03c818299fb 0x22c143805f0065)) (q (w 0xf7c6df8c8c8067 0x22e43c82ab0876 0x21e60e9809506ad 0x191a646c06905b5) (w 0x22b27fac48f092a 0x8146204ff78292 0x37ac04e801a9883 0x3fe61548af89bd7)))))))) (q (q (q (q (q (q (q (w 0x3b527fdc5fb1449 0x22aa76ac01b0026 0x81451b4ffd8d7e 0x3ffe36188c4946f) (w 0x3d4a045c08b1165 0xe042384f538092 0xe1405f5001842e 0x401665983e6a007)) (q (w 0x155a803c21108e5 0x402637486ed0a26 0x134402837d05b5 0xe7c1dd40498092) (w 0x40365dd872aa017 0x28227bdc4271ef5 0xd5412e4a098c6e 0x4a6297812884bb))) (q (q (w 0x398a1aac3ab1c9d 0x10bc7234e4f87de 0x24de21989369c8f 0x2a4a731c5f31dfd) (w 0x8ec6da4a938c72 0x17be2f78e389b6b 0x281a73ec43b1cf9 0x108c50a4a078d06)) (q (w 0x39b62118e6c942b 0x2f2a684c5b71a11 0x18dc71d4bcb809e 0x3bfe2208fba9c77) (w 0x3b3a2d8c5b115ad 0x347ae4ad78a62 0x3a261f88e889d9f 0x3c7a7aec3f11fd5)))) (q (q (q (w 0x1c3417e4f1f8882 0x384e0708e1285fb 0x32fa320c4950c81 0x14e47ca4cbf87e2) (w 0x3eee1d48fee9f2b 0xc8a019c4a30065 0xd040db43238166 0x3d3614c8f4c836f)) (q (w 0x16c27e7c3a91f9d 0x1a8417e45b18d0a 0x38ae3858e2a85fb 0xca7ddc4271f75) (w 0x141c1914033821a 0x33ce1b28cf28647 0x21827dec2831f79 0x28227f5c42d0856))) (q (q (w 0x3e543774a098d06 0x10b41d48d0e9fdf 0x403e67283de9a1f 0x2fea808cfe307bd) (w 0x2be2809c013003a 0x99431e5015853a 0x1254325891084cb 0x313c239463d891e)) (q (w 0x191a627c20d1926 0x13433850178d6a 0xa8c7f6404d809e 0x327e28e8c9e9fdb) (w 0x406609d81271005 0x10fc2c2870307b1 0x40a80dc1390c02 0x4dc40141039dea))))) (q (q (q (q (w 0x3f40e8501d824a 0x126c549801ca03f 0x15ac775858b0262 0x408e0218496a043) (w 0x32aa76bc1311dad 0x12b434389f71986 0x409625184da9987 0x409e2df85630b29)) (q (w 0x40a61d484251565 0x160c7598125092d 0x40b609d87f2a057 0x2b1a6e4ceb31b91) (w 0x4ec40d4d679ace 0x4dc00f502f9352 0x4dc0ec5031824a 0x40ae8158584a067))) (q (q (w 0x1f7e3be81090fbd 0x5246b350359a86 0x40de318866c9acf 0x40e609d8127003d) (w 0x1f0281dc4251329 0x1ef281ec6bb0d4e 0x174c81e503f8a3a 0x410e2ff8588a083)) (q (w 0x3baa81dc3a92075 0x269c2e750458b7a 0x40f2824c5a7208f 0x2b1a825c2710e92) (w 0x26e472c504d8742 0xf40ec49b9884e 0x10942118860a09f 0x218c214889ca0a3)))) (q (q (q (w 0x10ec43f5051a0a2 0x28fc563505390be 0x1bfc31d8dc8a0ab 0x160c2548ee8a0af) (w 0x398c3934ee99d66 0x416e14e83faa0b3 0x2b4282ec4270e55 0xf941f382c1057e)) (q (w 0x418635b8718a0bf 0x200a7c3cf870771 0x231a831c015001a 0x3dca466c8cd098e) (w 0x403a832c8651fca 0x27a48328d0f0256 0x1d02687c3f113b2 0x21e40eb4fab9f56))) (q (q (w 0xcde04c833690f3 0x29d2807c8bd136d 0x28045de50658d52 0x2ef635d871e9403) (w 0x1ba24b7c96f02d9 0xac0475067869a 0xf72015c31f063a 0x41a609a808f855e)) (q (w 0x319a7cdc1351f35 0x2252633c9b71a5e 0x403a830c87f20c2 0x319a807ca771186) (w 0x1f0a633c7090e0e 0xd1c01547c383c2 0x41ae10d8bf8868f 0x404a836c2691781)))))) (q (q (q (q (q (w 0x85c6cf506f8036 0x274621e89d0a0e3 0x1b6a837cb5320dd 0x3bfc837435986b2) (w 0x2f865f08704a0e7 0x416c1ec50758d5a 0x1124470505b87ba 0x41e62e88ea0a0ef)) (q (w 0x41ee50286bf1421 0x251283ec43f0e55 0xba41fd4ebb9d76 0x41fe3ec860c85d3) (w 0x299a2b7c56f2091 0x199436d50498dea 0x1cc14f80448db7 0x42061d28e8480e7))) (q (q (w 0x420e0eb80d303a5 0x2db420b84630611 0x95c6e84309832e 0x421672686609ba3) (w 0x48e09a81230fcd 0x350209ac2891b31 0x25426cccad30506 0x9c46cc5087935a)) (q (w 0x93c1804d9995a6 0x319c28f831f0642 0x3614358871f0e32 0x17fc2f688aa8603) (w 0x4226126873898cf 0x422e1dd81091f55 0x422a846c5110f79 0x1c246ab4b4d969a)))) (q (q (q (w 0x17b4777508b954e 0x3814480508f8bfe 0x90a848c491091e 0x17ac447424381be) (w 0x42567758660a127 0x36606c900305d9 0x3db2801c10f12e5 0x16a4310407780ee)) (q (w 0x2d41c6830c9edb 0x3bb2124c1ef0492 0xc361508dd9093a 0x37662c38f150b09) (w 0x112776c56b20dd 0x2dee214809916f6 0x1de14f809900ed 0x40a70cc5ed1c31))) (q (q (w 0x3f8a081c4290762 0x11245524f159352 0x42662fe8db8a12f 0x1c9a84dc7231c2a) (w 0x2e046165093a126 0x427610d847306ea 0x114451b87930601 0x29f44a88473089e)) (q (w 0x114410b8d988603 0x1e4e78d895108e6 0x3db430f81f10485 0x90e2d485690b42) (w 0x25926ccc1fd1d85 0x90c399872f06be 0x1ac438f85d11eda 0x11a42d485690b46))))) (q (q (q (q (w 0x17d47b6424382ba 0x2a94237886103fa 0x20da121c243135a 0x222433e86b714a6) (w 0xb8453784990fda 0x2acc2088b6d05ce 0x9a415282930546 0x4e481d85f5084a)) (q (w 0x41fc2cb42e18752 0x21cc43781490ec2 0x158c730859685cf 0x21cc63b81490e12) (w 0x1aec70182e68b47 0x20046c285a309ee 0xd961b2846c85cf 0x18342cb45a3889e))) (q (q (w 0x259637987090cfb 0x40f42b185bf0b2d 0x1f644b2871b0e32 0x524730c7610e96) (w 0x65c24687db1ebe 0xa4c15181d31f32 0xb8481d8425088e 0xb862fa81390c22)) (q (w 0x1c2c1d084490625 0x109458c8fe28627 0x2b1a7afc1392076 0x41fe1d08f6d8892) (w 0x21842fa8f5f113e 0xc027afc1fd041a 0x235440888db06ee 0x168c17082e68603)))) (q (q (q (w 0x7f430883130602 0x2a7410b8205041a 0x346c81d886085c3 0x1c644588d7f054a) (w 0x1d843ec896514ce 0x11bc2248451113e 0x22a4451880908e6 0x5248388f5f1e36)) (q (w 0x90c30882e1115a 0x1244249859885c3 0x14ec29e859a85cf 0xe6453b43019cc2) (w 0x168c180880d0627 0x350a4b2c14905ce 0x231a5a6cb4d0506 0x372c49589090f26))) (q (q (w 0x85c4b284691056 0x1e4e3088a9d040a 0x114412690711a81 0x395c1f48ad3089e) (w 0xe640a483bb0222 0x228c454889d115a 0x90c17087931012 0x40ec5b68fec8487)) (q (w 0x111c22488e7084a 0x1e4e841835685c3 0x90e12190871169 0x3d92415c0ed0df9) (w 0x2f4c212903b16da 0x25962238a9d0436 0x2a744b2821b11c1 0x22ba4b2c9510892))))))) (q (q (q (q (q (q (w 0x90c4b28dcb9e02 0x39865a68c4092cb 0x11bc464890d125a 0x3c062d18c2d1f32) (w 0x2434496882f1cc1 0x113c74d8a9d1192 0x90c4b28dcb1e02 0x259610b89768487)) (q (w 0x191a4bbc451186d 0x3c8c18c4c378a2e 0x7ac4814dcb847a 0x4cc2da81829cc3) (w 0x3a0e3858e829e03 0x1c6c34985c5207d 0x1c2c38c84010806 0x15b42b581a49ebf))) (q (q (w 0x1f8c35b8b92a07f 0x1fd43f6881b0fca 0x23944f988e28feb 0x251c4f9894aa10f) (w 0x427e35b89669297 0x23f445088d311f2 0x1262851c46f2143 0x429652e829b055e)) (q (w 0x429e2b585ed0b9d 0x1c6c38f870b1b01 0x226438590609b03 0x361445850619106) (w 0x374420850a99ab2 0x42ae0f781a49ba3 0x3352856c29b0935 0x265409c86031dda)))) (q (q (q (w 0x10ec6444eed887e 0x42b615790ac9913 0x25745478d4b1b9d 0x22a444f88af115a) (w 0x370c35b88091146 0x30f44714dcf94ea 0x42a46e750af9162 0x22d26e7d0af1b02)) (q (w 0x41846e788e7187a 0x427c41a4dcfa142 0x37846728fed1fc6 0x15b41348dcf059e) (w 0x235c61e87e299cb 0xabc14d8fa90ff6 0x10c421d8ce5054a 0x16241ec856d087e))) (q (q (w 0x31ba672c1391216 0x30f40458c6f8892 0x227c79c88e48117 0x22e15582690116) (w 0x21fc472ca7d1131 0xa94155808b1106 0x3e3c21889d68117 0x26da61ec2a5110a)) (q (w 0x1aec1b88363029a 0xb5c1f48b170d4e 0xe8415e84bf0e32 0x23bc47b88fb0e16) (w 0x23f445088d311ea 0x10c447588f1102a 0x14c0288a2286c7 0xd8c4d490230ff6))))) (q (q (q (q (w 0x4e40d3808b187a 0x9a42d685b51636 0x22e14d82ab0086 0x328c045843f19a9) (w 0x4e415286570ca2 0x16b467285750992 0x692045cb1b0b6a 0x26a40ec81d70446)) (q (w 0x28c21b1cb1b0272 0x304435b8833125e 0x1c2c38c90a90ba6 0x1946843894b1b02) (w 0x250c83b83a11ebd 0x4284328890d125a 0x27cc4594651a10e 0x9a432888b39162))) (q (q (w 0x74407e81788ca3 0x6447ad80be9297 0x222478c81d101fa 0x235c53e87e28323) (w 0x1cba511c0151076 0x194451181910db2 0x10c421d8dcf0526 0x1434296907d06c6)) (q (w 0x22c09484bb0a0e 0x9a4672849f0086 0x16d458d8139034e 0xb1c786408b8b5a) (w 0x3c6480f8ece8323 0xe5417543639112 0xd8c02880550162 0x30e408f8e4f0322)))) (q (q (q (w 0x4e41ed83ab0e02 0xd8e346867a8323 0x11bc7a28449113d 0x9ec4424395a0c2) (w 0xb2a328c8f91142 0x13240c883631996 0x4a41d587010b5a 0x4e404583db1216)) (q (w 0xe540fe894a8323 0x373c32887f50072 0x1d444442cb8252 0xd74175439580a2) (w 0x11cc8518361088e 0x3b3c09c83df087e 0xd7661c8e4f1636 0x1f8c3f6909f1035))) (q (q (w 0x47c1ae8d6b0feb 0x10fc1ed83ab1872 0x2c6c850813907be 0xf7c21f8c391c9e) (w 0x252c0fe81710272 0x4a40c882cb072a 0x393c2d685b51636 0x10fc1d58c39023e)) (q (w 0x22c1ed890b07be 0x288c24b41718272 0x242c21f81710972 0x47c1ef8c390756) (w 0x2c6c09c808b07b6 0x5c60298f7e8117 0x7420c8ce0d02fd 0x21406b80b3207e)))))) (q (q (q (q (q (w 0x5c485681290322 0x15a41ed8cbf0086 0x162c2c2899b0e06 0x22e09c8b1b0116) (w 0x90a165c6b714e9 0x427c424435d859e 0xd7442d884510b2 0x252e21f8425072b)) (q (w 0x360447382e11885 0x17440e289c3027e 0x71621281390116 0x16dc03f8e0f0b09) (w 0x71609c856d038a 0x235c3f18a7d1035 0xf3c1598425038a 0x716159894b0792))) (q (q (w 0x200c1d683090729 0xacc0e282cf0486 0x325c53e88d685c3 0xb841f88b1b13b2) (w 0xb8615981c5034e 0x206c42d83f11351 0xacc0e282e106ba 0x71481d8394838b)) (q (w 0x37743fa88d685c3 0x71481d82e107e2 0xb86083816c838b 0x1c1c0f680cf1d7d) (w 0x18745fc85130de6 0x346c38f871b1a56 0x17746118341181a 0x52417343958436)))) (q (q (q (w 0x144c38389b705cf 0x1874307871f0e36 0x2fe460687610fb2 0x1fd610d861903da) (w 0x46407680eb0df9 0x3ae0b3816b0046 0x40a4a5c12715f1 0x36146ab4103824a)) (q (w 0x4dc09287fa9387 0x28c64768fa09447 0x1b5a58dc3fd2141 0x1f2e25287a70f96) (w 0xa5c1ea87271635 0xfc09387fb0536 0x30e628386ca9637 0xb2c47e905d1f42))) (q (q (w 0x23e409c8b1b11a6 0xf3414d82571142 0x1fec14b826907aa 0x28c258dc03f024e) (w 0x3b248504a31902e 0xa5c12b8b1b1462 0x49c09c87fb0536 0xf5601f83d5079a)) (q (w 0x1c9a518c10513e9 0x1b0c00d4b1b9d92 0x310e3548a44987b 0x325e70a8ee311e5) (w 0x4141ea8b671175 0x32fe2b588f287ab 0x332e087860110cd 0x2f664508c2117b1))))) (q (q (q (q (w 0x302259fc447167d 0xaa41d481d90492 0x9267cd80991cfa 0x38c2672cdd70cc1) (w 0x34ae2148d93060a 0x34ba6c0c39b1311 0x346c236846f0402 0x375e36890369b9f)) (q (w 0x361438f85d9154d 0x383681d88409bbb 0x1bb2707c5eb1e5d 0x3de2276c4ed0a8e) (w 0xe841f28401056e 0x383e70787269c63 0x15a438283ab1b91 0x3afe07088449cfb))) (q (q (w 0x3b3e20883590e61 0x1f12786c66519d9 0x1a8c38b4f2f8f56 0xdac4db4f398e0e) (w 0x2be43284f5b86fe 0xeac3fd4f7984d2 0x3e6e38588d29eff 0x3ea65d68dbf0ff5)) (q (w 0x104a80fc42510cd 0xeac50640f981f2 0x2d1e1b08b46941b 0x5246b38bb91a19) (w 0xfa41a68d689a1b 0x40de15e8e4916ea 0x39de1d08c451ced 0x381a81fc97511a5)))) (q (q (q (w 0x1946bb5061821e 0x421e38586fc9aef 0x23ca851c27705ad 0xdfc16d50af8d86) (w 0x234c2168866a163 0xee41e0839b021e 0x42d60168d40a167 0x19327d7c2d31f5d)) (q (w 0x146e35c83210a36 0x160a85bcd0b20dd 0x4c00d84970936 0x68285ccb53003a) (w 0x29346de813d0456 0x10f42158e93197a 0x141c4b587270d96 0x16cc2b589551d66))) (q (q (w 0x3b6485c422b8be6 0x3ba265ec5f30b66 0x2e4c47c4ed98dfe 0x32f2774c88511f6) (w 0x3f4c450422b8456 0x12b45b38660997b 0x1c0c25490b6a177 0x17cc11585850b16)) (q (w 0xa5424c422b8b66 0x330c3438f8114b2 0x12bc2548ee6a17b 0x5bc07b8cc09dcf) (w 0x3306231873282df 0x39ec4db8d2f200d 0x373a803cd2d1a36 0x3c6c73d900708a2)))))))))) (q (q (q (q (q (q (w 0x244c0188fac9b9f 0x9fc5224fad9cf6 0x4141dd50bf8d52 0xf940f4814ea183) (w 0x2645bc414f87d2 0x21e60cd81d710f2 0x158c65c8699202d 0x8ec5a850178aca)) (q (w 0x1982861c48b0906 0x3ede25c82af1f6e 0x152439e806109b9 0x431672089b70eba) (w 0x1d82863c5dd1649 0x25b2864c36b06fe 0x2c82135c26b04f2 0xa2413a886b0216))) (q (q (w 0x1adc38d87071a36 0x18dc54b50cb8e3e 0x213c19b87fa952f 0x1bf219bc0e10036) (w 0x1ef432190cd8b82 0x27ec6ac87190a3a 0x2282867c70b0736 0x434652286b70852)) (q (w 0x74c04c81970ff5 0x2bda869c0e103b2 0x243c02c80371942 0x2641fa81cf0326) (w 0x17b4779884f0ff6 0xed416790d30bfe 0x34da01bc0e1023a 0x330418c4ca18d36)))) (q (q (q (w 0x205c01b82331e32 0x40fc5b188a121a2 0x2e5a01bc27f11fa 0x162c0b588f70b52) (w 0x190424f80690ba6 0x3074324864d1a62 0x20544788dc30d52 0x1c5c13f80211b5e)) (q (w 0x9fc35486490de2 0x65c3c94b9783fa 0x2e5c3c9c8a50ff6 0x228407090d1102e) (w 0x29025cbc27f16c6 0x213c20a871d13da 0x7240e085ff0bda 0x434440b8b970ba2))) (q (q (w 0x2284070827f1446 0x1aa438e41c996c6 0x72486985d1109f 0x38401b884b1446) (w 0x2d8c81f88a121a2 0x434a01bc27f11fa 0x38408e81c98852 0x27b63588a44823b)) (q (w 0x17d481f811d1142 0x29063088a4711fa 0x162c2de84b311e5 0x1c6c08287bd0b6a) (w 0x1c64357869f1302 0x228408e88d30e16 0x212c5238a4104ee 0x23e40d388f111d6))))) (q (q (q (q (w 0x23f42fa8611006e 0x2906084900a823b 0x7260708a230391 0x17142038ba90805) (w 0x290438c86af0f7a 0x27ec385839b1a5a 0x22840e488d3148f 0x69c40a88f111d6)) (q (w 0x9dc4f64b9791fa 0x3bce85786609753 0x3c662c486ff0ad6 0x22943fd819706ad) (w 0xee41348f190972 0x10a40708a230732 0x23c44758a4711a6 0x22840d38815102e))) (q (q (w 0x18445d48b97046e 0x23e408e88fd0bea 0xe741dc4b97806e 0x4441e050d184da) (w 0x43445cb90d384fa 0x2ea4450411d823a 0x1a4437e4b9791fa 0x29043a4896d0ec6)) (q (w 0x15a42c285ad1096 0x205447888eb0b1a 0x16ec7848d448ec7 0x1eea6a2c4ad02ba) (w 0x3d9c37e84bf0d22 0x23d46a28a6301da 0x3c6425688ef0ec6 0x4142e885d90ba6)))) (q (q (q (w 0x9a413e826d0e32 0xe6c385898113f6 0x23c447588d3207e 0x23e447b88fd102a) (w 0x17b485783368ec7 0x1e4a19bc4290bfe 0xcdc0e48f190972 0x3845118429102e)) (q (w 0x23e40d38763103e 0xde5cb811d006e 0x4762ff85ed11e5 0x4e42d681c98b0a) (w 0x72219bc0371176 0x72601b88bb0272 0xfa41a6814b2189 0x1be43198631065a))) (q (q (w 0x2b0c58b86730c12 0x1d8e15e84bf18f6 0x192c0ec843b0ca1 0x18a431b88f90252) (w 0x22c382849f02ee 0x16dc09c85ed0b12 0x10ec21290a08f27 0x12cc297817703b2)) (q (w 0x4e42ff85890116 0x413c3fd47bb8b6e 0xeb41d583c302ee 0x17b43c985890116) (w 0x1d8c47d87bb11e6 0xc640e485b711de 0x23c4475833711ea 0x4e430882cf102a)))))) (q (q (q (q (q (w 0xaca0e4c0371176 0xd8c04e809b04aa 0x4e44ca8f4b03b2 0x1c2c4ce42558bfe) (w 0x109485088d30cc2 0x5dc12a83cf0876 0x1c0c37f88fd0aea 0x23cc2ff808b0ada)) (q (w 0x15a418c84c90ad6 0x1adc32642558c22 0xd5447c86511142 0x162c3fd849f0966) (w 0x23cc2ff82551d6e 0x23ac477876311f6 0x15ac167881511e2 0xdc45d81390ada))) (q (q (w 0x23f40e4856911ea 0x17fc2548dc084ab 0xcdc65f81c8866f 0x194416541c984aa) (w 0x23f4167830f11f2 0x42b41fd83da84ab 0x22ec09c881704aa 0x7242b68703006e)) (q (w 0x35cc3264255859e 0x23e432886b70e3a 0xaf43b24337861e 0x10947cd87188ca3) (w 0xabc1fd8fa88f27 0x23f43c987bb9812 0x1eec19b47938272 0x22ec0e482550272)))) (q (q (q (w 0x1eee47e82cf006e 0x5ac073826b14e1 0x137c262861502da 0x16ec24f858d09b6) (w 0x174c3d885850b12 0x1c2c38d89c30ba2 0x1aec3dd842511a6 0x1a419b87930d4e)) (q (w 0x205447888eb11de 0x212c09c88fd0c22 0xdc45d82cf0392 0x4742c4426b84aa) (w 0xdc45d8139095a 0x4e412a826b066e 0x23f416780371176 0x1fec1fd8bac823b))) (q (q (w 0x10ec1aa8c090552 0x4e40e4811d1142 0xde01b88bb059e 0x417a08ec4bf1a19) (w 0x294c32380312102 0xa4c4ca41c98c56 0x51474542558756 0x350a135c5970b2a)) (q (w 0x1abc7414337826a 0x1e4e1cd870b0e32 0x3d4a3ddc27b0595 0xb5c16e81e10692) (w 0x410438c48fb88da 0x421424d49c38e36 0x30fa511c6ff0ada 0x2e345c74b979c9a))))) (q (q (q (q (w 0x3c6c0f0875c971b 0xa0c39e846d08e6 0x42325c7cad304e2 0x1c7c37787090c2a) (w 0x31ee3588d2d0e32 0x4a5e8c12d17a1 0x38fa65fc4b914be 0x18046e04d0d8332)) (q (w 0x34ac0ea4d43895a 0x2648194d458852 0x300c5a387189ae7 0x1ccc18c4b478e16) (w 0x17140d58c9e9d17 0x11bc38c871b01de 0xe841f3840303ba 0x32a077c70b0892))) (q (q (w 0x25320d5c449199e 0xe544bf494d99da 0x33b624f864c993f 0x288e2b585791445) (w 0xf7a75bc6b71a8d 0xcfc3b24f198276 0x51c0ff81669e97 0x1ebc15d8d649ea7)) (q (w 0x389a5e5c4c31796 0x78c4ad4d658416 0x78e0a381670f86 0x1f42713c3a91c65) (w 0x1ac45c84f9b86e6 0x3186630858a9723 0xbdc384903d0639 0x111c3a584111386)))) (q (q (w 0x2e8c66785a31a96 0x111c1f34fa986de 0x40fe63d8f44a067 0x1fc2820c5a31e8d) (w 0x4bc1ee504f8ea6 0x66c01d8e3ea103 0xfea842c5071c32 0x162c2b68ddf02ee)) (q (w 0x14d42968a0f03b2 0x31c0128ecc8a6b 0x5b4237847303d2 0xe741e0821b02ce) (w 0xa0f8776 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,14631403653),(13,14631403667),(14,14631403683),(15,1008895386771816544),(21,663568504858214719061443706896),(25,3726571090403085459461),(27,9298023790596242014249),(36,11274821639),(38,6913015815),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(57,59243748495756043683463301),(59,7416370333286044696709),(64,941344691298836612),(65,900803498022609028),(66,900812294115631236),(67,4787114185115684898169019137499162),(68,3984699404446899347473),(69,77077138468646134782075033),(71,8449455562006669197445),(79,108312365498509),(87,14942214005766452543494),(94,846779546229547167),(95,95668115996806),(101,1582191376817348166978159587270662),(108,574459795199453369606232850566),(112,102815948365981),(117,683379777538824201155905789974),(119,562992838804512827),(124,7010609527555859062931),(126,14362566807),(129,67706930290411786862788755),(142,1148474535667376153),(143,828761848245592211),(145,1144013822027341973),(148,125357748953229),(154,119989614136321549866778630),(167,10256777042040805589010),(171,86871620378770),(172,117658348617879),(173,117658348609682),(183,10805764245),(184,972878684850651271),(200,65289890294399977131229320),(213,1967586870150014916558248818679814),(219,72592421954456328221213749537168132494423790117339142),(221,1025940458198215738607500297679142489616941062),(225,15952379012785535331404239574199746564),(226,42374254097419681823667810842006552641),(228,9866284677848356572777258002830889060517451792390),(238,549474892626935839),(241,47830836387860),(242,166075907614470545595699802427335911899159),(249,88521357598816),(271,1947304454500553425822304321011718),(272,1947304459941199242945950717706246),(277,16980385993),(289,77078318934157808504209433),(292,37222846487516249086408342955864785029),(297,3726467505962992566307),(298,846776247090700445),(302,11476992167),(303,7084364974254520827968),(304,14094229667),(306,126459139874987),(309,16949563708186773108130061673681698820),(328,1040434329870999715),(344,65893984251321865720864930),(346,1026919682362613907),(353,10847144907794660253730),(356,864790091280154665),(357,68726255099940),(358,126455515504802),(368,144131132672335880),(369,65288230010875998232543282),(371,5839020057),(372,1049444278710182040),(377,70125113957525223174881433),(381,3800295016303744548899),(382,481941791554625581),(384,20771134760882776883465626725495472134),(385,56826007564026570526187660),(388,631406246448949846639681708179),(390,574473395614924031984955179142),(393,434183),(395,2048716508564178817836828718137350),(396,139653010686105),(401,34564086254850300066267488124841107589),(403,114912388489360),(406,6644285478),(411,119989614136321549061472262),(419,5435953191799048394387106935570448),(424,13503516619794991620135),(425,1076457628526428294),(426,99517413482653),(427,56826413405900393277423750),(428,16040902827),(429,6936818042713390006439),(430,9408974479267310608409),(433,69823878815965926632259750),(434,35738289037357),(457,797232803100295327),(458,4612122903329598840857),(467,32439150026777),(490,105564190449728),(516,4501271293853754974231),(518,584365431650461100515561529484),(557,7121285486748617646214),(563,105565935583377),(582,89070240825411),(587,887298196832829572),(588,109412279795844),(589,950348591616016516),(590,1022406185653944452),(594,1459208065542299652),(595,1459221259950268420),(597,1062976521022054601),(600,8560320698774203957381),(603,1044961021390069893),(605,1026932878649892996),(608,179226167279687),(609,179227241021511),(610,179227241136199),(612,14362935495),(613,15436677319),(614,15436792007),(616,3579082731498989232197),(630,70125114020586610859294768),(632,837725059920863261),(633,55531981414441),(641,14942340130748496445506),(642,923326993851793540),(644,986377388634980484),(645,15436439719),(650,68916889258322026267508936),(653,454905896783683620),(657,17047437516),(661,8412688190593211465860),(666,322624241769303143099801637911318297215110),(667,127007687401635),(672,114912656949392),(673,8781690634858845773990),(674,125908847091913),(680,436889300592893960),(683,12396644407632368042000),(686,123159329734856),(687,1139511872942612643),(691,1787978535861379090),(695,990912328974778520),(696,124259243802771),(697,1062977070777671843),(699,1062975420973605028),(721,4362461229),(722,972895724394831913),(728,8523364146487770816665),(756,123709890470023),(759,1139536614504374429),(769,1139536613564973213),(773,8032096675049588280127517135863814),(774,1576312652513886238),(775,1576312102422495262),(794,14905446649199623692322),(798,15301369892),(800,250093812170447533423001124868),(808,25994524766561119477415952),(810,1139538814198841509),(830,105784551396514005743026198),(842,549500184615862322),(844,2150185509078721673959301611405318),(873,18444864046566870888793636277804122116),(875,1648378493627318318),(877,16040444007),(878,1144041314314805449),(885,131405666156592),(904,14905527725538191032378),(910,563009333827960868),(924,2028404381750012634529708617285636),(925,14352044320389790793794),(926,14499438098204019703812),(927,1825580282690812405835944039596036),(928,14647012050793696116740),(929,14794586003383372529668),(930,14794766178158820032578),(931,14610172612439680614406),(932,15089733908562725355524),(933,15089787958356128956422),(936,3252489),(937,3350793),(939,3285261),(940,3350797),(941,14351918195407746891782),(942,14462598659850004201478),(943,1801489334743490578),(944,14794640053176776130566),(945,255044967753998781119707029510),(946,3763523139640452431888),(948,3219733),(949,3252501),(951,3186967),(953,3252503),(957,3350811),(958,119988322805682997972582406),(960,3219749),(961,3252517),(963,3350821),(964,3186983),(966,3252519),(968,3350823),(969,309508586310090539787948040198),(971,3350827),(972,1582186420220897410657437207363590),(974,3350833),(977,3350847),(978,89070240825351),(980,3219781),(981,3252549),(984,3252551),(985,3285319),(987,1031443076017758341),(988,14499618272979467206722),(989,68726255099945),(990,262472305979671133941301526556),(991,15053020601789300105250),(992,15053020595190753755202),(993,34636696854548),(996,14499699355916580896826),(997,274854729019052312896213467140),(998,3219821),(1000,216197523877076997),(1005,89070240825423),(1007,119988322805682997972639750),(1008,900808995714924616),(1009,774708206148550700),(1010,756693807639068712),(1011,139648849559684),(1014,1026909785281298532),(1017,729668911339962396),(1018,2535541388632694724605089060954128),(1019,963859390498111574),(1020,810737003167514676),(1021,864780198695960640),(1025,729666712316706840),(1033,837765198806908986),(1037,1134996176338190460),(1039,1351733),(1044,972886381230612566),(1045,549493033964576787),(1048,103364563009564),(1063,68726255484964),(1077,11419197076555677939049360733958707010131013451780),(1080,119860458913820),(1084,544759812911009261866332618886),(1092,8117297056945496178820),(1095,119860459012136),(1099,76171071437373599133302948),(1106,8117409663978744889476),(1109,119860459044908),(1113,8486529189183997968420),(1119,8080516166485946712196),(1122,119860459110452),(1126,7416487432919978786868),(1131,837758600931737658),(1134,139100838273117),(1138,1134999469033889832),(1142,66801232054392092378579076),(1145,119860459208768),(1149,1947304460243504520857998739079192),(1153,4161183766),(1155,8412471988114417819676),(1157,120959433859220),(1159,55616491372029392790372488),(1161,14610384315710249123869),(1162,58337570675921678262050950),(1164,102815008759955),(1166,1026913082406707240),(1177,138553096503420),(1179,1139516820744904867),(1189,842272647731773587),(1190,1884262),(1192,4362584109),(1193,4362559533),(1194,1031445275444134089),(1195,436899197472735261),(1196,53331481591837),(1197,51682885484566),(1198,53332152950815),(1199,6913015855),(1200,47834259308569),(1201,58337607614448570868211866),(1202,35737148006417),(1203,8389492795),(1204,139104060186805),(1205,16980476129),(1206,2150158270771006118228631549427716),(1207,56826192044973149841989640),(1208,842257802781163667),(1209,434196),(1210,3959857188),(1211,4362330137),(1212,1026915284316102803),(1213,124259512311955),(1214,7121298999747328475305),(1215,53330676531229),(1216,3959857172),(1217,55528894382121),(1218,14430027926),(1219,549497985189953586),(1220,55528894382125),(1221,29140413947945),(1222,563003286043754525),(1223,846776247090708633),(1224,60480052051990),(1225,6899897532967468376212),(1226,846776247694688413),(1227,193140408490553001469529890820),(1228,8560118009301033877541),(1229,120960775823507),(1230,15905824890),(1231,14497276102),(1232,60480052543529),(1233,139104060145821),(1234,35737349365785),(1235,10403119255),(1236,103366442524819),(1237,118761685827734),(1238,2089023),(1239,16980082845),(1240,125908175700131),(1241,1044961022195687588),(1242,138554371711148),(1243,2150158270771006118235229424582662),(1244,1139530015287214261),(1245,833265447134036008),(1246,7416419879478747119752),(1247,139102986444981),(1248,8412440461270913384512),(1249,123315045836203089296113709),(1250,69219378967632266308665476),(1251,833258850064269364),(1252,8412530542063915925548),(1253,1139536614571606189),(1254,1139536614571548845),(1255,7416419864085382979720),(1256,139103590326445),(1257,1139536614571647149),(1258,7121258459103539544200),(1259,869298094323474579),(1260,846777897163366547),(1261,6789194545579271716903),(1262,139104060186797),(1263,139103590424749),(1264,120960977666196),(1265,17114341563),(1266,846777897163456675),(1267,9408708775686597656730),(1268,846777897163497635),(1269,869292046204256390),(1270,68723033874468),(1271,4161183782),(1272,574469467638996418572978274436),(1273,56631627382820),(1274,3557064724),(1275,1044961022799585444),(1276,8412580045369423429668),(1277,8389361723),(1278,118760410349715),(1279,8523368657784919367830),(1280,855786745685557292),(1281,1139510223138218132),(1282,16980222149),(1283,1040457421158719657),(1284,1139537714687090857),(1285,9335097462319832539309),(1286,846776247359135892),(1287,240183944110109239443512786950),(1288,1062977070912282820),(1289,139102986444973),(1290,8707705475438841536675),(1291,1148524020670529670),(1292,77076142272406910624071814),(1293,16980123805),(1294,124809335472276),(1295,7416311779893550694536),(1296,68726255484973),(1297,69218788478149531171602564),(1298,139102986395805),(1299,16980074653),(1300,255045572327589054522597621764),(1301,7121298999747529793705),(1302,68010047053911997807755400),(1303,1139529467410227348),(1304,9999654948),(1305,139654957056188),(1306,1148522920890466438),(1307,118477608307068424572575750),(1308,139102986403949),(1309,1062977070778040521),(1310,115461875466333),(1311,8389361715),(1312,3556974611),(1313,855787295844180131),(1314,68726724927524),(1315,1393927256298373330745667625201258292708425732),(1316,79791797634489647120973828),(1317,35738288791561),(1318,16980336794),(1319,59380137852945),(1320,59380137992209),(1321,59380540940324),(1322,120960977666244),(1323,120411020517574),(1324,1044961022799323269),(1325,15168364722),(1326,127008962584740),(1327,139102919360660),(1328,1031445275444134093),(1329,163418362088262686699541282820),(1330,797232802361991302),(1331,8389607525),(1332,193137991266184144307630505990),(1333,869297544769216676),(1334,995382389537726610),(1335,131403183644834),(1336,56627600588808),(1337,90716957876322),(1338,68726725320740),(1339,409607),(1340,69823915520289693616095396),(1341,139652338229271),(1342,8389091373),(1343,56629009989673),(1344,8560320698774204096645),(1345,53331213467656),(1346,32439150157865),(1347,69823804758707675064729648),(1348,67627213692964),(1349,328785314464317460),(1350,12483649703),(1351,3959808041),(1352,71334666952927559860641949),(1353,125907840114851),(1354,770182610449481754),(1355,1062976521021759652),(1356,328785314934104084),(1357,3578997135614385790996),(1358,4362444832),(1359,4362412064),(1360,56631627194404),(1361,124808999780502),(1362,35738288889881),(1363,14610298737421724516418),(1364,53332488560672),(1365,1031448573240443021),(1366,8449455562006669402260),(1367,8449478083853298319529),(1368,53330676416541),(1369,846777897163571357),(1370,846777897163571353),(1371,9334921797192333541529),(1372,60480052568134),(1373,53330676391965),(1374,436899746758762521),(1375,68726255534148),(1376,869292046472691846),(1377,463924643527991334),(1378,2550341651),(1379,47832916967449),(1380,53331213451272),(1381,436889300593090585),(1382,56628070391816),(1383,55528894308372),(1384,193138595101796555179694358532),(1385,434212),(1386,23576378033474275484352518),(1387,9335119975916029411356),(1388,6789194545579405934629),(1389,8389435484),(1390,7121271974300132548756),(1391,7969876246536708718740),(1392,17047462045),(1393,7969876248735731974292),(1394,4362559520),(1395,139650459508768),(1396,8389435451),(1397,436889300727111688),(1398,990907380500955277),(1399,29140413816857),(1400,1139529467074683033),(1401,3557081110),(1402,9334921797192333426836),(1403,454892702644117512),(1404,842272647731773588),(1405,7121289988698977632404),(1406,68727664812061),(1407,68725986779165),(1408,8265132246904217993364),(1409,76472823132798005330247828),(1410,53330676359197),(1411,995381289220677764),(1412,9334921800491069710505),(1413,127007687327907),(1414,17114292383),(1415,47830433693704),(1416,17113169958),(1417,14351864145614343290884),(1418,7564011834922329342092),(1419,53332421566534),(1420,66497856896837421186056339),(1421,139101107355712),(1422,24483552063062511833915398),(1423,7969961829221131354137),(1424,68725651185684),(1425,59380138057776),(1426,8389361709),(1427,62870636635070971071570060),(1428,1220661),(1429,140200685731974),(1430,3557138473),(1431,1026915284315185189),(1432,14832083052),(1433,15906611325),(1434,6778429481),(1435,7121289985950198505625),(1436,58337607564838596356784136),(1437,869298093987987519),(1438,8154447273364238590130),(1439,105010273099817),(1440,1026915276597567525),(1441,8560081976653508829221),(1442,130300517498972),(1443,56825896834004387807895611),(1444,60479649423377),(1445,391858252256108583),(1446,14647012061240868675590),(1447,477902286077374997962968793240),(1448,869299743993495686),(1449,14631403655),(1450,16040960080),(1451,140200484110416),(1452,17114316911),(1453,140200483881008),(1454,106115422715932),(1455,140203706032315),(1456,124258908168355),(1457,68726255165485),(1458,507612242114560930430376452229),(1459,11073396756),(1460,864793391425880128),(1461,2150187987981889525463080228667396),(1462,855787295844049043),(1463,628905579811949209898700840990),(1464,59380406312996),(1465,8449410519962276364451),(1466,60480052568105),(1467,1062973220876525708),(1468,986391134744920196),(1469,5111630262894033054227367273234565),(1470,15101288602),(1471,3286111874179291240596150509764612),(1472,2535541384400568912238349092257798),(1473,554626153516774707917492453380),(1474,37887541377321827859103476480848560132),(1475,4612122903327317114900),(1476,454889953663721480),(1477,59378997141549),(1478,1582191370771944179545430825172996),(1479,1582191376817016103071231919652870),(1480,68724845813801),(1481,486445391383207977),(1482,193138594917351632440735694852),(1483,8449590678241492107427),(1484,9335043392732400189484),(1485,140193571422233),(1486,436889300727308313),(1487,69823915520289693616095378),(1488,119860459159610),(1489,35738289020969),(1490,15905456176),(1491,869298635421351964),(1492,68723033874473),(1493,262472608100405034160608231430),(1494,846777897163399315),(1495,9297974263098257735804),(1496,846777897163530403),(1497,4362584105),(1498,7969822189595405746312),(1499,60480387653673),(1500,17113669695),(1501,9335119980317432512564),(1502,68725651382317),(1503,184668477859241989),(1504,328789163828871193),(1505,436871705521192977),(1506,887262457805217817),(1507,56631627399206),(1508,56631627399209),(1509,16949117455556574667109838766431322116),(1510,109406776270916),(1511,16039903280),(1512,76472675527300427052949644),(1513,1008892082800304153),(1514,2089071),(1515,486444291670253609),(1516,58034785350261517198893081),(1517,140200484110384),(1518,1677885447),(1519,140194980831277),(1520,945853785531260964),(1521,7181475876),(1522,8187830322),(1523,14610312254268725903426),(1524,6936804533563640979589),(1525,35738087710761),(1526,35738087579673),(1527,97309530832932),(1528,3615787041520936583203),(1529,24741763399688),(1530,3154452488),(1531,61027056500783),(1532,6510207008),(1533,801729803912790148),(1534,35738288988192),(1535,1819515279467397166),(1536,1139514621720625180),(1537,4362559536),(1538,4362559529),(1539,647216),(1540,58035376132517817715196052),(1541,1139514621720789020),(1542,2147688455),(1543,56629546762275),(1544,8187830331),(1545,328785315336847385),(1546,8264956587270854148140),(1547,26391030841349),(1548,53332488200209),(1549,292756517445337105),(1550,59380406231075),(1551,1008892082800427033),(1552,105564659392553),(1553,53330676416537),(1554,53330676359193),(1555,869299194304921649),(1556,184663529318678545),(1557,1062975421308764229),(1558,53330676531225),(1559,35737148039193),(1560,1765472083938951214),(1561,32438948716566),(1562,436865108451442708),(1563,486444291670646861),(1564,130307430506668),(1565,454889953395154949),(1566,1067479020399337619),(1567,1062975419295498403),(1568,119686534126683053747281926),(1569,68726255165476),(1570,3959676953),(1571,193138595692164431928665178116),(1572,26391299301411),(1573,982944340239705695252302151686),(1574,124259512541362),(1575,774711499246772249),(1576,564532698138107373520033136656),(1577,425883413369146834369548369936),(1578,884815),(1579,1512804170622910521365),(1580,6510313551),(1581,68727664771149),(1582,8264956585624875040796),(1583,869298644078395420),(1584,1139536614571835540),(1585,53328394526728),(1586,11879170156),(1587,121507578880044),(1588,35736879570961),(1589,554629177676250378731163729936),(1590,76770700660638330011238416),(1591,56629211389993),(1592,973040820109912611788609961990),(1593,11145076283906238189301179624172574352832548962310),(1594,2324505948611653345288),(1595,386269332112014665571836854288),(1596,59380406329389),(1597,37781809852296627105308700),(1598,59380809375812),(1599,13503494099596355174446),(1600,5922711207991803992984720636968964),(1601,61026049794084),(1602,53332488216599),(1603,67076786634771),(1604,66497598579369994469146769),(1605,58830650449961),(1606,328789163828887577),(1607,124259512262803),(1608,14610172621787475607558),(1609,35736879603737),(1610,815246651317002387),(1611,1139540463466315840),(1612,69217681669002059599462444),(1613,8449455563656137965612),(1614,56630217924649),(1615,563003284097572889),(1616,1067408641587847209),(1617,8560329705973257404581),(1618,8560329705973257404578),(1619,7121294495048188510236),(1620,124809066872980),(1621,8560320693276645818516),(1622,842272647731773593),(1623,47832916869145),(1624,1193495687527440388),(1625,1769950940862922756),(1626,56627869065252),(1627,56631627194409),(1628,262469585527588075253608267780),(1629,184665178854596613),(1630,9335119974268372779052),(1631,1139536613497536645),(1632,17114292399),(1633,69218973071693807619350662),(1634,842274297536159913),(1635,454892702778163205),(1636,212947450041573385342862540804),(1637,76472712416232191306178581),(1638,1744450649112204177523799582883844),(1639,6510092319),(1640,69218972995139211023777926),(1641,945866435820986516),(1642,76473007690318433635049620),(1643,8449478083853298245780),(1644,563003283292266521),(1645,309515538076279680325013184518),(1646,120960776036500),(1647,1040457421292904614),(1648,990912328639078547),(1649,1139536064815923381),(1650,8707894648065009942676),(1651,2089330849000310594039578447970308),(1652,837769047366082618),(1653,6778429485),(1654,108309143920676),(1655,328787514561429529),(1656,7121289990348245041297),(1657,20771013044145257318815120054573842438),(1658,436884902143983641),(1659,16980222140),(1660,139103523274924),(1661,16980336828),(1662,60479918055469),(1663,60479649685552),(1664,11990680904179520684036),(1665,563006585048571945),(1666,3578997142212260896793),(1667,51682885484569),(1668,115462211051653),(1669,139102919524500),(1670,4462672392202728040652061304578180),(1671,626454486070406853806583513116),(1672,75321915809862),(1673,120960776331460),(1674,982954919263072627079889969158),(1675,118761350266901),(1676,53332622778400),(1677,8389353501),(1678,846776247694557221),(1679,8389419100),(1680,108309143920738),(1681,7969876246536708718745),(1682,68726725304412),(1683,69218972995139211627798662),(1684,463918595744276488),(1685,58337570657900681810362502),(1686,1024107),(1687,2535524053240387856300673834663942),(1688,22972247214591635689095172),(1689,120960373129285),(1690,454892702644117542),(1691,486444289657053225),(1692,1013430876934512797),(1693,68726255525917),(1694,563009333827960900),(1695,59380406329380),(1696,12961311729172318836749695477174288388),(1697,1139536613296283801),(1698,544751954856225219438200324230),(1699,68726725320772),(1700,2150175607069896720337866078683142),(1701,53330676359185),(1702,68726255288356),(1703,2150175605558407404426254113701894),(1704,35736879677476),(1705,238718271330000935),(1706,35738289086505),(1707,119688268377364150849486914),(1708,8389484645),(1709,8389402715),(1710,67625804087321),(1711,68726725288027),(1712,990910678431932569),(1713,8389492787),(1714,184663529318694929),(1715,47833453936665),(1716,193138595286318047908881178633),(1717,99517815881786),(1718,463918595274227737),(1719,1148522365496639510),(1720,1844859075298320367636),(1721,8117414164280642871429),(1722,193138594917351635189179219972),(1723,436889297707253777),(1724,20771337609745775615846075549136060422),(1725,1765463836863447070),(1726,34636696854536),(1727,2535571098588731946571302363709446),(1728,55529297059885),(1729,900822186565705786),(1730,8389484589),(1731,60480052248617),(1732,990912328638914717),(1733,53332622319625),(1734,1459221259950268425),(1735,7247896585),(1736,140193571446809),(1737,869290396399935622),(1738,7969808689242957881490),(1739,8560081976655388672039),(1740,17114079297),(1741,55529901039652),(1742,3557007379),(1743,4362338321),(1744,4362313745),(1745,140203706032303),(1746,140203236270255),(1747,68725651185700),(1748,563003283292323869),(1749,1747438441694011396),(1750,436871705521209361),(1751,454892702174224403),(1752,815249400700108957),(1753,54710461157667316274757780),(1754,7121204404911619604625),(1755,6862999532423120732292),(1756,119860459159732),(1757,463918595274252313),(1758,120960977117331),(1759,1031427681110368419),(1760,990902432094724249),(1761,55531578957860),(1762,7084364974254185283648),(1763,68726389776420),(1764,8117540285412583686278),(1765,9371729704300569567366),(1766,1139515171880214682),(1767,4612037335486568833030),(1768,77076031609960165746770085),(1769,529895163116881708804236935254),(1770,1144013822497169554),(1771,7181492294),(1772,1031443076017791124),(1773,828761849185075237),(1774,980486294030817753450192322605),(1775,7785341243557791547526),(1776,7785354760954011877510),(1777,17114701904),(1778,139104060088493),(1779,119688268377361402070417474),(1780,463926292795432998),(1781,66498963701488990584733843),(1782,58337681405931763667280006),(1783,56631627259949),(1784,574464631308560197744541761668),(1785,68727664844892),(1786,139104060145797),(1787,8707894651363880632489),(1788,1139532216390811700),(1789,76473007546184552854880396),(1790,454917443333562373),(1791,534854781291796676850608128145),(1792,15905824860),(1793,8389492819),(1794,53331213467716),(1795,436896994557108244),(1796,1031443076018151572),(1797,27490341003283),(1798,6899897525270080618520),(1799,139100838625304),(1800,9371788251645749715076),(1801,76774906955189633609343124),(1802,16980476123),(1803,120960977428637),(1804,8080520683829603762316),(1805,7010605019008093888666),(1806,68726725288013),(1807,68726255525965),(1808,990907379897245853),(1809,8080529691580627828893),(1810,56826413392396192471875724),(1811,9408708775686597681322),(1812,8449455562006669320340),(1813,562982392571469850),(1814,990890334245462149),(1815,1031445272960598149),(1816,68310876587796746245488699),(1817,9408708775686597656746),(1818,15090098717725802151940),(1819,486444288650321940),(1820,1139536614571483293),(1821,1040457421158686884),(1822,846779546632364180),(1823,544755279439118144216222564484),(1824,436889300727308305),(1825,14430027929),(1826,118211258949789),(1827,869294245496037524),(1828,56629009915926),(1829,123616244075262640916799494),(1830,1067479020399337635),(1831,869294244891959449),(1832,436884901003075609),(1833,1031427131153162388),(1834,15101255878),(1835,47832916992025),(1836,1139513522411446420),(1837,53330676506653),(1838,1008898681950707761),(1839,29140078370836),(1840,52230963503135),(1841,16980353120),(1842,1144017671593205913),(1843,846779546632364189),(1844,16980025501),(1845,69823915664418626392457350),(1846,8449586169694599356569),(1847,58337681405931764137042073),(1848,869298094323679385),(1849,139103321989301),(1850,8389607469),(1851,1582191375003184548196083315113988),(1852,68726725124125),(1853,8389238813),(1854,8338919231996424528006),(1855,8389402701),(1856,463922444504809545),(1857,2535494342074613157980039253737478),(1858,1338767792904755849467804898082820),(1859,123615100264523036400721926),(1860,7084396500551558438976),(1861,123158188769433),(1862,2287662005008273268762),(1863,6510092305),(1864,60476360892425),(1865,16979959965),(1866,463924093772177476),(1867,436899746289295389),(1868,139102986395821),(1869,53330676391961),(1870,139104060137645),(1871,139102986395829),(1872,1139540462862295213),(1873,139104060186811),(1874,16980353052),(1875,138553297174556),(1876,53332622811168),(1877,9335119972063175688236),(1878,1031445275444060308),(1879,121510732726300),(1880,76472970778815888511836317),(1881,120960776290437),(1882,93546062451159088094922321490890741462446933677228036),(1883,68726255288365),(1884,472949921383446610264605212812),(1885,139654957080672),(1886,105784588312519601408966686),(1887,6899816456628497383448),(1888,8264983616569360810080),(1889,17113292832),(1890,119861130395734),(1891,118757188673605),(1892,139103053545536),(1893,95668787273893),(1895,9408875409972389175474),(1896,118211594494150),(1897,990907379896197170),(1898,119860459274312),(1899,990910678767444101),(1900,1022438076323659977),(1901,1044961021390069924),(1902,1139536612423999645),(1903,17047724253),(1904,17047724220),(1905,16980418765),(1906,14832083003),(1907,119860257923206),(1908,69521647207922283781292077),(1909,15369715909),(1910,9335083946570128179357),(1911,123159933714528),(1912,1139513522411446309),(1913,567044850345175619681226358848),(1914,14832345235),(1915,1044961022799724708),(1916,14832074780),(1917,418878750978547782),(1918,16118755623708191163966212451378208772),(1919,139101979648157),(1920,8301863595017275383944),(1921,1026943868732391520),(1922,9335119967120340115618),(1923,495449290224181289),(1924,15369658565),(1925,125908847100052),(1926,2089063),(1927,16980476000),(1928,13540207406371123019780),(1929,2251609940123707495251472887627780),(1930,6936804533563103215656),(1931,125358956970084),(1932,846777897163456645),(1933,532527),(1934,4381532844222661455497714086346886),(1935,76473007541679302886227992),(1936,139102650605721),(1937,869290396399902854),(1938,1062975421308838021),(1939,1139530565110038572),(1940,1139532212296941592),(1941,119860458881048),(1942,9298028311789867204636),(1943,2761029),(1944,815249399961788550),(1945,554653963902589310454398484576),(1946,1067478470106644628),(1947,10219793473103403728900),(1948,68726658211932),(1949,436884901003075613),(1950,1139536614571597997),(1951,14647012061240600272902),(1952,119686534126683053747314694),(1953,1026922973514604573),(1954,35737148137504),(1955,20770769650275230990100416275394306054),(1956,7084364964907732607040),(1957,30830781559936236193562640),(1958,1139536612960870563),(1959,6308945927),(1960,7379400247656378327068),(1961,17044376592404),(1962,436896997308620822),(1963,56826413320329801267052684),(1964,8449617691592382103648),(1965,2150158270771006118236879430336518),(1966,68915450200581002192322588),(1967,309514026919005166987890802716),(1968,7084364968756828586048),(1969,1947304460244021047703162245545990),(1970,8264956589474239889504),(1971,47833453600787),(1972,11073396786),(1973,12961311758884995842554548889969729542),(1974,391848905668968473),(1975,55529297059881),(1976,32945885226412326380421124),(1977,1139513522411446436),(1978,851279843697311788),(1979,423386199232077855),(1980,564558693253372435023222276133),(1981,1139514622123343916),(1982,918828891447042180),(1983,7084364974253111541824),(1984,8449581673792694198425),(1985,864780199165861952),(1986,9371680162498933497876),(1987,2048766028281850064247838046617606),(1988,1144016568322891805),(1989,8412688190593211605140),(1990,9335083925129450070164),(1991,1031423831544315944),(1992,139103590375597),(1993,124258908332213),(1994,237708969987889299084955287558),(1995,1460496911638618596537382763282436),(1996,507911),(1997,24741763293189),(1998,653654103178505948025053118473),(1999,1139532215451099283),(2000,65893393987040003075834002),(2001,124258908332195),(2002,9335002863634356600860),(2003,7969943802179849789574),(2004,2096524609450193884873806862857240488372895750),(2005,119988322805685195720671236),(2006,309517653696491036321939496989),(2007,10847144907794593128457),(2008,454916893577846829),(2009,554653963902589314302353752160),(2010,250087464424392286592387227654),(2011,8707894628272793878661),(2012,1139531665762648237),(2013,76472896861219259547877522),(2014,132042519677083008819631920249563324235782),(2015,69218973071704254120624262),(2016,8449455563656138006661),(2017,1144016566443581469),(2018,9372085504066173280321),(2019,76775239001092608731848850),(2020,65965413987461547400656257359443705860),(2021,3579091706258489786385),(2022,2760969),(2023,1031427131354554541),(2024,20771155050723648655206415467477835782),(2025,9335119974268373672000),(2026,495452590436769839),(2027,6678482553739794333720),(2028,855787295844245674),(2029,7971180112830798600502005077164036),(2030,6678527593585029709868),(2031,56523960545025250742829084),(2032,193138595286295528811232698377),(2033,815242252061605928),(2034,54709981492775205646696476),(2035,6973684503757633945628),(2036,7382818883),(2037,1139514622123278364),(2038,9297974257601974780028),(2039,2190737936190730283264697402851334),(2040,71939609680737270797844502),(2041,65288783422205408773832849),(2042,7248584771),(2043,963864881210269719),(2044,842272647731642501),(2045,139103321940125),(2046,9335119980317432447020),(2047,8744788135111843749940),(2048,35738288857105),(2049,3557007385),(2050,14499438113597450928132),(2051,309508586310090530989908664326),(2052,12396707466273219805200),(2053,3556933651),(2054,76473007690322831681683508),(2055,3651096199149264257571815629766672),(2056,56826302738939602538954792),(2057,981896880899375238),(2058,842272647731814548),(2059,170158797780179414380721013967311155019780),(2060,815240603197677592),(2061,1139529465330049181),(2062,729669461498568728),(2063,7084401007450525270044),(2064,567043036882726764990333862022),(2065,887299847174111366),(2066,454903699236519941),(2067,51133398310982),(2068,102816686710941),(2069,8117540285411308576902),(2070,6678451023594399088668),(2071,76169263440255200909238396),(2072,1008895387510153312),(2073,12818202646),(2074,14647012061240600240134),(2075,2089338276640546337849174147645449),(2076,1008905833206161504),(2077,102816485245085),(2078,123315045777652445849600045),(2079,309508586310090532090427023388),(2080,2535494342074613157970692196769798),(2081,945868634844274836),(2082,15369543771),(2083,990912328638857367),(2084,8389435443),(2085,170159296017521804134466056760737304461316),(2086,47832917041177),(2087,3006729),(2088,851283137400242204),(2089,6973684503756694421532),(2090,563000536795168793),(2091,8523418200130002002054),(2092,16980082784),(2093,58035376132523315877314708),(2094,1139540462862295221),(2095,255039224581520290294152691716),(2096,436896996167753753),(2097,89070643503128),(2098,8389435428),(2099,59377856151599),(2100,8449455562006669271173),(2101,53331616079897),(2102,743134073912107033),(2103,14631403698),(2104,4362280977),(2105,1139530564438958237),(2106,945853785061040164),(2107,1008908577555357759),(2108,1139540460647587933),(2109,1139538264577581261),(2110,1139540462862246045),(2111,47833118367769),(2112,6936791021114887446661),(2113,8117414155484147122321),(2114,544759812911009261317113749652),(2115,563003834994483250),(2116,2028404381750012643538557139468292),(2117,119688268305301607734149186),(2119,123160134656096),(2120,13422567491),(2121,1139522868528611368),(2122,1062975421309206692),(2123,35738087563289),(2124,1139532216390860980),(2125,139104060129460),(2126,309514329150460072293512192006),(2127,68726255214637),(2128,9298185939430254411840),(2129,238717171549937702),(2130,8523427196882755428498),(2131,14698127514),(2132,125355869315179),(2133,981886984153948306),(2134,8449559144797226287238),(2135,8744788135112649056320),(2136,22542538645512),(2137,76471642491565117270163481),(2138,106179065685379636817495466535520273825798),(2139,1139529466672201876),(2140,120960910557388),(2141,8707894651363879460884),(2142,567044850271411148738798960774),(2143,68726255165481),(2144,9999654962),(2145,58337607614451869671432326),(2147,68725986664477),(2148,14794640054826781884422),(2149,20771236185313823050036190342233169926),(2150,549493036850831410),(2151,2535551293361492109905549473390620),(2152,3557105699),(2153,29139809804293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1612766c39b080d 0xcd2846c5690b5a 0x364c6958305037e 0x431677a81d2866b) (w 0x1c9a86ac3f32185 0x16dc66150d78842 0x436e6f18722a1b3 0x122c242838f16a1)) (q (w 0x437e0de8d2aa1bb 0x438603f83f305e9 0x1bba7c0c5b71f01 0x7b44db50e38622) (w 0x11ac5548d190ba6 0x35e44fd50e586da 0x30c26bcc44d0896 0x34b438f85d90f72))) (q (q (w 0xc41df4c319abe 0x18d21dfc4a7005e 0x34b437e850304a2 0x1c2c4ba85d90ba6) (w 0x297a873c39b13f6 0xa7c71250e99a42 0x1c0c50290b6a1d7 0xdfc37750b78b0a)) (q (w 0x114c16150ed8aaa 0x39ec79f8aa6a1df 0x25b2878cd1b1a5a 0x42c86582750bbe) (w 0x346c4b98ad30226 0xd347ca50cb9ab2 0x3e5637486ef03c2 0x2d42879c8fb08e5)))) (q (q (q (w 0x108486184850722 0x3c145a950f587e6 0x10b44d184111c46 0x2612711c0b9002e) (w 0x2d4a4c2c05700a6 0x17ac5a94f058bfa 0x5c287bc72719ee 0x26aa87cc13307e2)) (q (w 0x1fea87dc05700a6 0x3400a82311d86 0x4140bd81fd002e 0x21a761c05100a6) (w 0x244c304818f0d36 0x20ec4c68aff0bba 0x20d43f1877713be 0x201c59a898b1e7e))) (q (q (w 0x255c1f9847d08fe 0x3b0c3f982471b3a 0x209c02383b904d2 0x7c05b80b1103a) (w 0x20b400b800d002a 0x5c4407839921f6 0x14c082817b03fa 0x203c1cc83bb00a2)) (q (w 0xacc4ca4087907e 0x3421f8eed20e6 0x3d14405418f802e 0x2ab46a6883488ff) (w 0x1dde21d899504d2 0x15ac0c7883b08fe 0x162c2c2849f0e06 0x17b45a9447f900e))))) (q (q (q (q (w 0x91c23f8ec38bfe 0x5ec1f781fd0ff6 0x21c09990f902e2 0x5c0068053002a) (w 0x21e05b80b100a2 0x59a23fc973101d 0x2dfa776c147040e 0x203c4fa8025049a)) (q (w 0xfa41a485850272 0x256c2b086fb0aca 0x1fcc06286130b2e 0x381c0f1816902ce) (w 0x5c00680150292 0x1ccc3f3495b8ba2 0x5c223800d002a 0x43c6e6880ea0e7))) (q (q (w 0x3400a87f30346 0x205a87ec0b7002e 0x20ec2378dcd08ba 0x27840d385dd0346) (w 0x8c3a1876d0232 0x1f9c407881302d6 0xe8c1d283a10c26 0x11c5638d071cae)) (q (w 0x2e405b80b1103a 0x20b408281490ba2 0x5c0068015003e 0x43ec416895b20e6) (w 0x418c0068015003e 0x26fa08cc017010e 0x341e685895b9e0a 0x68e0d18a6d13c1)))) (q (q (q (w 0x204c6b5845d0826 0x3400a81a715fe 0x373605c80b70162 0x208c33d84bf1299) (w 0xfb41598ead0cae 0xf641ee89610eee 0x161424f87030ac2 0x5c0068a1d0b16)) (q (w 0x1fcc761805700aa 0x7c683883b1b9a 0x21c831800d002a 0x2bfc3f94777802e) (w 0x10cc21888d71076 0x5c00680150836 0x341c3bb883e9a0f 0x5c0068015003e))) (q (q (w 0x37366c887e68eef 0x21c8318777101e 0x205c00b800d002a 0x331e0888cc68eef) (w 0x59c0b580230e81 0x29a422b82190f3e 0x3c1640e8827008e 0xfa42278d751df9)) (q (w 0x209c1cc8e570212 0x5ac011895d103a 0x3bf60a4821b02ce 0x20ec6858e2321f9) (w 0x113c4098d6b0fea 0x2c400684470892 0x1d72711c0b9016e 0xfac8028471067e)))))) (q (q (q (q (q (w 0x32477e880f1c46 0x186430e80230c0e 0x86c4ae816702d6 0x209c02381490eee) (w 0x3400a801f103a 0x46400b808720c6 0x46602b80531052 0x1fca3bbc10508fd)) (q (w 0x3400a8e070272 0x1ddc4148105002e 0x5400f805700a6 0x5c0439063001a) (w 0x1746be40878232 0x36b415c87470e92 0xd2440e8827008e 0x192208cc7b10f6a))) (q (q (w 0x337c126883517ce 0x1e4408c88070586 0x20dc26187b50f62 0x15c02a881d104e) (w 0x5c0068015003e 0x191a08cc349099e 0x3f2a3bbca530062 0x8c7cb47918432)) (q (w 0x207402387c31afa 0x205c6838cd69053 0x192c10d880f106a 0x9c0b389f519af) (w 0x335a711c023004a 0x5ac088802d005e 0x20a45bf8e2302d2 0xaf415f88070f22)))) (q (q (q (w 0x7c267859b0232 0x1bdc00b800d002a 0xfa41a485630aca 0x46637d8ac70292) (w 0x1fcc50d89fb1075 0x83c309881708ae 0x5c00680150436 0xd2402387610f42)) (q (w 0x35d40374791904e 0x1e440b3816b0046 0x209c023875b0e9a 0x2d6a3d0c349103a) (w 0x8640b580c70192 0x111c08c86090f42 0x1bec2b28ac707d2 0x7c3f384cf0292))) (q (q (w 0x46600b800d002a 0x3400a8d6f0fcd 0x13b23d0c447002e 0x388c3438997018e) (w 0x19ac33482bd100e 0x209c25687a10692 0x1824267805700a2 0x7c08c89610b2e)) (q (w 0x16342dd800d002a 0x5c8318149010e 0x265c0638e9089db 0x133c41383490cd6) (w 0x28dc06384728cd3 0x32cc1a68b7f1e0a 0x26441d183a50742 0x201c711866907d2))))) (q (q (q (q (w 0x13b441a90370c56 0x258440e8827008e 0x16ec08c85970c12 0x418c0a480870b1a) (w 0x5c0068015003e 0x1b9c28784a489db 0x18a45f38e230c8e 0x1a1466f867b106a)) (q (w 0x15c02a881d104e 0x1745e54669899e 0x1b3c33488071b5a 0x1ebc3d887370f52) (w 0x111c27688370986 0x1f9c267881d008e 0x165c303860912c2 0x21c2c685bb0232))) (q (q (w 0x5400f90630292 0x3f82276c017001a 0x19a23d0c81d104e 0x130c3d787b10f52) (w 0x133c1a582c1106e 0x17744df883a8987 0x187407588170ba2 0x86452580c90eda)) (q (w 0x130c7118b7f0e86 0xe9440787a1100e 0xfac37a86f90746 0x11c2768ac71cae) (w 0x181c3048961103a 0x16342dd81190b2e 0x7c8318149010e 0x3ae00b800d002a)))) (q (q (q (w 0x415451f879107d1 0x184c10c86090292 0x86c40b8a1b1076 0x5400b820f0fe6) (w 0x165c075816b001a 0x16342dd81490232 0x5400f9063010e 0x11fa075c017001a)) (q (w 0x41470387f30272 0x3400a801f01d6 0x20b2075c01720c6 0xb62075c0eb130a) (w 0x1a45e08a711e96 0x11fe0348a708233 0x20ec4df85eb12b5 0x7c1ec8d6b15fe))) (q (q (w 0xfbc0bc82310fe6 0x3ac099805100a6 0x341c0068015002e 0x5c0068015003e) (w 0x91c0e5808a8987 0x2c4028805302f2 0x204a276c133016e 0x3d1422487e30846)) (q (w 0x5c006801508de 0x184e05c80b70162 0x10fc46b80ef1075 0x184c10a87f3084a) (w 0x209c27683f1100e 0xc6404385b7103a 0x5400f87fb01d6 0x13b62618017001a))))))) (q (q (q (q (q (q (w 0x1a6c2a7837d0ddd 0x25fc41d8ef90e56 0x2074413844901de 0x5c00a800d0ff6) (w 0x20ec7d4880a8cd3 0x66c5a9818f013a 0x11c76181d903a6 0x9a4403881d104e)) (q (w 0x111c4bf418f87ba 0x127c2c48a6d0826 0xd8c31486ff0c96 0x3d143f18e6d106a) (w 0x9a40c787f3042a 0x35ac1ec83dd02ee 0x1d8c41b86691026 0x20744138047100e))) (q (q (w 0x2dc058805700aa 0x20b42db88230172 0x3ac09980870b5a 0x3400a801f0ff6) (w 0x63e27684c3002e 0xa9404586010389 0x5e41ef8247053a 0xc64276818f07e2)) (q (w 0x5409984c30ff6 0x14400b800d00a6 0x21c2db80b70162 0x36740db408b81d6) (w 0x2ac44ab8449031f 0x18043f9821512fe 0x5c00680150ba2 0x257440e8827008e)))) (q (q (q (w 0x5d456c89f48987 0x2d4c25d8a5f020a 0xd843f189cb0d8a 0x1a6c2a786ef1716) (w 0x15402884c30e56 0x20b42db8823003e 0x22c40780870b5a 0x5c00a800d0ff6)) (q (w 0xe045c0417581d6 0x130e40e8827008e 0x3d9c1f484bf0585 0x1e3408a800701ce) (w 0x8743ae87470ed2 0x113c26184731562 0xeec1dc80cb005a 0x11c16781751076))) (q (q (w 0x208c0ae881d104e 0x1fec4ae83990b6e 0x21c07585ad105a 0x5400f808b101e) (w 0x2a7a0bac017001a 0xeec082817903fa 0xfd41cc805100a6 0x22c4078175100e)) (q (w 0x5c00a800d0ff6 0x36747de417581d6 0x10ac216880b0fe6 0x113c00b800d002a) (w 0xee40d588130196 0x207441383990776 0x2dc05880b9008e 0x255c2ee818e8987))))) (q (q (q (q (w 0x257406582151562 0xe641dd83b90356 0x63e023881d104e 0x3d9c25f8cdf106d) (w 0x262c7de8835100e 0x1fcc214880b19d6 0x204c261883b031e 0xee406581ab089e)) (q (w 0x1fec4ae81750776 0x15440e8827008e 0x2e405b80b100ae 0x5c0068015003e) (w 0x16b441685b71046 0x203c1cc808701d6 0x11c82541758116 0x25b20c7c81d104e))) (q (q (w 0x207441380471cf6 0x36742ee871b0e0e 0xee41dd802d1a36 0x29e441b41ab8732) (w 0x2b0c41a83f30716 0x9b41268275100e 0x1bc40c787e30356 0x346c6ce871f0e36)) (q (w 0x5400f80550bba 0x16dc4118017001a 0x21c07585ad105a 0xee4016826902ea) (w 0x22c40783990776 0x3fc43678cfe831f 0x3b407383e905a2 0x20dc41a8a630c6e)))) (q (q (q (w 0x201c3b18b3504da 0x1fcc118890f07e6 0xee4082802d031e 0x207441380470776) (w 0x7c05b805500a2 0x57400b800d002a 0x16b441685b71046 0x203c1cc808701d6)) (q (w 0x2d4a0c7c1750116 0x7640e9809d0336 0x130e21b90f68357 0x256425f8dd70f81) (w 0x7f43418957129a 0x1d241f9817905e2 0x26241388807106a 0x3674261880b1316))) (q (q (w 0x2074413804700a6 0x5400f805500a2 0x16dc4118017001a 0x21c07585ad105a) (w 0x4140c7883b02ea 0xeec1dc802d04d2 0x21e045880f0732 0x20ec0438a1b0fe5)) (q (w 0x3400a8175031e 0x31c16c4087802e 0x14a42a0408b85ae 0x2c44f1881281d7) (w 0x3c020bac0b9016e 0x418a0c7c23f07de 0x144043818f1736 0x261441683a1002e)))))) (q (q (q (q (q (w 0x5aa0bac83f02ea 0x5d440b418f8362 0xbc62f98e9e82eb 0xfec1678243107d) (w 0x11a409c8ab320b6 0xc0440544c382ba 0xd0408280c720b6 0x59c0b5846f12ee)) (q (w 0x130c3f9820d08e6 0x20740238017002a 0x20ec0ae84690c22 0x204c0068d6b05e2) (w 0x2614416814920fe 0x2c405c80b702ea 0x259418044c3810e 0x108c4bb880b0b46))) (q (q (w 0x204c178883b0986 0x2074023814920fe 0x2e405b80870c22 0x5d44c2882d0162) (w 0x2dc00a81a28173 0x2ddc1b18836816f 0x3e845a989f30652 0x28744f0849f013e)) (q (w 0xea402b80550b16 0x20d457c82690c26 0x8cc7a287e31ca6 0x144029817b03fa) (w 0x16d487c880702ea 0x5400b800d010e 0x2c405c87ff0266 0x15e2f88b5280ab)))) (q (q (q (w 0x15604380550bca 0x7f402a8ae511ad 0x1ffc2da813302f6 0x14c00a81750172) (w 0x21c0288017001a 0x8fc57287fa80ab 0x16d4082817b03fa 0x541d387ff0776)) (q (w 0x14400b800d00a6 0x1544078399010e 0x1440298a2c813f 0x41fc69c88168163) (w 0x43ec41680b120c6 0x235c04f87f30bea 0x21c0068015002e 0x418c6e6882c813f))) (q (q (w 0x203c04385b50b52 0x3400a801700aa 0x5d608289808173 0x15440780b9013e) (w 0x5c006801511ae 0x2e60ef846e813f 0x2c20d1c0cb1206 0x278c04f40b18b6a)) (q (w 0x121a178c83f102e 0x15c2c24301969e 0x15e5be84130e06 0x432c537842b1075) (w 0x1c0c41a84190e6e 0x17c42c585851dd6 0x5c41fa82cf16a6 0x2dc02b8b7d08d2))))) (q (q (q (q (w 0x5ec0fe846f088e 0x1ffc2da805100a6 0x11c40e87e7021e 0x1fcc1dd8105104e) (w 0xbc40068015002e 0x27c02a880f0732 0x36643f34047810e 0x5c006801505e2)) (q (w 0x14e21481aa80a3 0x201c12180b10ffd 0x3fec1cc880b1316 0x4143f3805100a6) (w 0xbc402385e90776 0x1544078399013e 0x5c0068015010e 0xea420d89e6801b))) (q (q (w 0x5e2fe8722802b 0x132a023c6650d15 0x199434440518cca 0x15633284cc80a7) (w 0x253202bc6371299 0x19ec4a640878cee 0x2c633c894c813f 0xb3205bc67f1299)) (q (w 0x199428541718cca 0xb36340894c8357 0x2532178c6851299 0x19d44a643298d06) (w 0x130e31d894c8833 0x2532265c6d91299 0xb144a644c7898e 0xb1e163894c858b)))) (q (q (q (w 0x2532266c9ff1299 0x29744a644ed950e 0x14a6585894c8a17 0x25322f4c6dd1299) (w 0x32944a644ab8956 0x18de508894c8c27 0x253231dcda51299 0xa444a6466999be)) (q (w 0x14de29b894c8523 0x253233acb9f1299 0x16c44a645438a86 0x19de503894c8b63) (w 0x253233ccca31299 0x39ac4a6467b9c76 0x1a06504894c8cff 0x2532341d0571299))) (q (q (w 0x19944594685a0f6 0x1a2e852894c8d13 0x3b3a1b1c3631299 0x199477446d98cca) (w 0x1d0e54b894c8dbb 0x9921acc66506b1 0x3be444442658cca 0x25cc0068105021e)) (q (w 0x36da332c7130ff2 0xf2c3934769801a 0x14243b488892026 0x42e23b4c00d0a0a) (w 0x1e4630885b51cc6 0xe5c09c90c10ff1 0x1a6c33087ec8f43 0x206c385871914ce)))))))) (q (q (q (q (q (q (q (w 0x1e8409e83cd1ce6 0x1e86006849d092e 0x141428489e31741 0x1e863f387a1001a) (w 0x39543fb83971ed9 0x1fe23ffc4991006 0x1ffc3fd48078776 0x1ffc6b588068fff)) (q (w 0x1e8608283970f42 0x2fea3ffc00d2025 0x2e823d0c00d0f42 0x396c75248079f26) (w 0x1424403480b9cc6 0x3424d849d0a0a 0xff44058768900f 0x3ad2332c665100e))) (q (q (w 0x1fb435b8769966a 0x1c1c384869b0cc2 0x1c6c38f811104d2 0x1fe45908ad31482) (w 0x125c44485d1100e 0x12743ed87a5091a 0x201e00686651036 0xee466387090ed1)) (q (w 0x2d8c51f871b0e3e 0x7a3b4cd591482 0x41450787a18f42 0x5743ed87a5091a) (w 0x202e00685d11112 0x2c8408289fb100d 0x3b94403480b9016 0x1e82403c00d1112)))) (q (q (q (w 0x201c09c87f3193e 0x1e8640587f902ba 0x19963d086651035 0x1fcc77c812d1111) (w 0x255c0db47a1801a 0x22242d685d10fee 0xeec66781050b0e 0x123424b83fd0732)) (q (w 0x200c24d87db0f4a 0x2ac46ce82150cca 0x1f820dbc00d12fe 0x22242db85d11552) (w 0x260408288078b0e 0x126c24b81b711ae 0x7c38987a1042a 0x141433288030f22))) (q (q (w 0x201a0dbc00d0a12 0x125c0db87f90266 0x1c4c3d082150936 0x19944018791003e) (w 0x6de00685090a0a 0x2fa3c8c10f1869 0x1034182840f0646 0x7045608b650672)) (q (w 0x149429880990326 0xd92191c00d0852 0xeec5f690b50896 0xd961cd83b904e2) (w 0x27ec71585c52079 0xd92206c70b0e32 0x2e340b4436592ca 0x303a403cc2900d2))))) (q (q (q (q (w 0x177438f480b8982 0xa0c0858faa901f 0x204e56989731226 0xe43648ac116f5) (w 0x3409b84b90086 0x2fe00680be8d93 0x2d4240bc00d1389 0x341ab481d801a)) (q (w 0xd4e006835286af 0x28d2411c00d142d 0x342824827801a 0x20a600689148a0b) (w 0x126a416c00d11d9 0x344f8449b801a 0x14260068508906b 0x125a24ec00d0939))) (q (q (w 0x344524497801a 0x20ee0068ac0906f 0x22fa41fc00d16f1 0x345fd48a5801a) (w 0x22fe0068cd09167 0x364a476c00d1431 0x346934915801a 0x256e0068b2a929b)) (q (w 0x37b24b2c00d1bbd 0x345324985801a 0x27ae00689ea938b 0x3cc222dc00d08b5) (w 0x3478e49f1801a 0x281e0068f2293ff 0x3782444c00d1111 0x347df4a09801a)))) (q (q (q (w 0x19fe006867e9423 0x372250bc00d1f4d 0x348104a19801a 0x28d60068cc2945b) (w 0x40aa341c00d0d05 0x3406c4a37801a 0xc36006830c81b3 0x42f2525c00d2185)) (q (w 0x348114a5d801a 0x29b60068ee694cb 0x34aa537c00d1cf9 0x3443c4a79801a) (w 0x2a1e00690ac90f3 0x351254bc00d1b95 0x345114ac1801a 0x14d600685349447))) (q (q (w 0x435219ac00d0669 0x3486c4ad9801a 0x2cae00690dc9617 0x43d25a7c00d21bd) (w 0xa14529400d801a 0x2ade1f78ab696a3 0x4142cb85610b11 0x14a5a9c9f50292)) (q (w 0x2d6e17682eb00fa 0x6418380e11f41 0x2c9e1c88b2696ef 0x2cac52582291075) (w 0x2bae0328aea9497 0x2de67b58f3f1e81 0x2df66aa8451089e 0x32a5bfc42b20b1)))))) (q (q (q (q (q (w 0x1b547ea40b98172 0x24b483b81a28197 0x27aa0d1c82f121a 0xebc7604b8d8326) (w 0x2f2e1b990a2973f 0x104a5fdc42115b1 0x7c42434c0f903a 0x43a20abc15703f2)) (q (w 0x1b144a08eef0c56 0x25145ef88af0d82 0x30d634d8973020a 0xddc4b9810b171d) (w 0x328e0858b82971f 0x24344968211171d 0x350410f4211905e 0x2e3e417890d125a))) (q (q (w 0x3c844918d291271 0x31406688571a86 0x23842258b8f042e 0x84443a89a3085a) (w 0x784569828304e2 0xddc4a8894108e6 0x112c5c2421199d6 0x1134100846e970b)) (q (w 0x6a47468b82971f 0x3684236846f06da 0x19ba652cb8f005a 0x2e0c367824d04a2) (w 0x3294223844b0e62 0x25d44a2802d0216 0x3684470839b1302 0x3a7410888ae994b)))) (q (q (q (w 0x18043914211994a 0xddc74e88ae994b 0x8045c7847311c2 0x30d465288750422) (w 0x215c5ef83188423 0x22bc1bb847317a6 0x11a4787869b16fe 0x2e141dc4319834e)) (q (w 0x42c0898da1171e 0x24b44a089811f6a 0x2e161cd882f121a 0x112c14182711945) (w 0x25445c783b91302 0x1a04457839b1b42 0x84418c88e1170a 0xee40d189808423))) (q (q (w 0x21d451388e10736 0x2e0a0d1c9430422 0xe741cf80c50046 0xf0416e834903c2) (w 0x25447a2898b1796 0x2dfc47040c584ee 0x2fac5bc42118736 0x3a8471c88e110ea)) (q (w 0x20bc486892d1cc6 0xee413f89410d82 0x2ecc23981e10422 0x224c72e80c5115e) (w 0x23da062c9430346 0x250c0628e631426 0x8460828a5e8347 0x5b40b4820b15a1))))) (q (q (q (q (w 0x2de667589408633 0x2de435f8295187d 0x484098850516f3 0x25025c1c8af0b12) (w 0x9a414280451556 0x1414098807515a6 0x2e0c37f856d16f2 0x16dc52e4aab915e)) (q (w 0x398c5558eee94bb 0xa14356864c9557 0x2aac24f8eeb1282 0x108482c4aab915e) (w 0x224c4578a8511c2 0x3144a188f71556 0x400c43a4aab8346 0x23dc5bcc8571436))) (q (q (w 0x2e162d58d129707 0x3144a18aab1705 0x2a1486b88e09557 0x2e0e45785eb11ee) (w 0x2f7e2568b2914bd 0x28c5038b2712b5 0x23dc4a28a1b0c76 0x152c4b64c358a0e)) (q (w 0x12fc6eb84d91ece 0x127c25c8939186a 0x25cc0828a5f211a 0x24b41dc828304e2) (w 0x17ac2de882f121a 0xe645bc855d1246 0x22bc28386cb17be 0x2de647b8b831126)))) (q (q (q (w 0x1c8a5c1d0c11a15 0x68c55585eb16f2 0x3c62062c943018a 0x68e4d4801f1eca) (w 0x250c21983ed126e 0x3cca49bc0c51192 0x2aae06288c9025e 0x16ea5bcc5ab0999)) (q (w 0x398c50c8589095a 0x1bfc380863913e2 0x2f7e4a180c51192 0xddc6858139183d) (w 0x12cc2dd88af1dde 0x232432f89f71416 0x215c5ef8943018a 0x22bc61788749417))) (q (q (w 0x2324395843d087e 0x3bba5efc943018a 0x2f7c35f865314aa 0x1a1c2dd89431cc6) (w 0x24dc47b88571416 0x282e06288c9054a 0x307e1b6844f08e1 0x7a61acbd31539)) (q (w 0x2c0c12a83ad0972 0x30d409c843f132a 0x398c2a289cd115e 0x23244a182a51416) (w 0x24dc47b8857018a 0x14d40cb8e3e939b 0x40ec82e82a31eca 0x9540d1895311c2))))))) (q (q (q (q (q (q (w 0x232409c8601087e 0x24dc47b8943018a 0x23dc42b8c35061e 0x1a6c0e44255926e) (w 0x398c2238bdf2002 0x40e412582911486 0x20bc486892d15f2 0xa7421e8857059e)) (q (w 0x23244a18255115e 0x23dc4e68941018a 0x41dc5524535926e 0x215c43a8535139b) (w 0x7a29ac93711ee 0xd543008c950492 0x10f414e85350272 0x3144648255115e))) (q (q (w 0x3eca124c9371286 0xfc44f489d91556 0x22ba12ac0c51192 0x109c21e88e112a6) (w 0x24dc47b824904aa 0x92606288c91286 0x95623483fb1ccd 0x23244a1842719f1)) (q (w 0x238431f830f018a 0x4bc047453592a6 0x4be02b8704811f 0x92444990771765) (w 0x282e37f8660926f 0x215a555ce6319a9 0x95461a4b03986a 0x232449b842702ba)))) (q (q (q (w 0x9261248943018a 0xa6c00f856d1555 0x215c099808f07ba 0x24dc1d484270492) (w 0x25044a180c51192 0x300c470408f8a6a 0x95615490808493 0x250c457843d20b1)) (q (w 0x1c1229ac0c51192 0x23c29a49378c52 0x14d62199058811f 0x23244a1808f11ee) (w 0x1a3433c408f818a 0x250e1878cf8818b 0x49c33f4aab8866 0xeb400f4bdf8d16))) (q (q (w 0x15fc1ed4ca38756 0xc940c98ac0994b 0x1622192c8291076 0x20a62568cab1366) (w 0x23c4578ba91125 0xac28f871e9367 0xd9c1a28813063e 0x1e3c3aa82c3014e)) (q (w 0x20bc073800b1626 0x23c358892d121a 0xe6414182710776 0xbca015cad3059e) (w 0xde482f42f387e6 0x1c7c2888a630dde 0x1c1c38480e712da 0x1ac438c83bb1026))))) (q (q (q (q (w 0x27bc15f839907ce 0x26cc0158ad30506 0x243441783e713de 0xe6404788af125a) (w 0x111c2348e8a8057 0x12045c681d28a3f 0x1c7c118841f0ba2 0x1c2c082887511c2)) (q (w 0xfcc38c83bb1026 0x2434417851f11ee 0xac2238399125a 0x22bc5d488930d62) (w 0x225c3a1451f811e 0x224c38980570652 0x22bc5b189411752 0x13644914755811e))) (q (q (w 0x19ac2ce89390a8a 0x1b9c0f481ed07d2 0x145c28884570ba2 0x25b4121895f0e3e) (w 0x1bcc3838709128a 0x1d5438c840d0de2 0xa0c13887490f3e 0x2b4c5208b4d04d2)) (q (w 0x2ea44498b631282 0x1c4c496890d105e 0x22bc358802b0732 0xae28f8857011e) (w 0x15a4206c1210b0d 0xa541538055106a 0x12b403f8a351f02 0xea417b8e328a3f)))) (q (q (q (w 0x1c6438588e1063a 0x393c13486b106e6 0x2514457808f0862 0x9222cec02b1192) (w 0xc6a124c8af06de 0x104406182f71a3a 0x168c2238451043e 0xea42128ba31e8a)) (q (w 0x167447b836f0492 0x22bc496882f034e 0xac464889302ba 0x9262ef8bbc8187) (w 0x24b4486882f2082 0xc6e44988af011e 0x23841d4841b07b1 0x167604787190e16))) (q (q (w 0xfbc04788af0d62 0x30c43a831b11ee 0x19fa061c02b1192 0x29cc1ed431b8b6e) (w 0x1c2c47083a90de2 0x23c38c83f1011e 0x19ae01588c90186 0x421a3aac23b1fe5)) (q (w 0x1a1c25848358742 0xea453e88e0912f 0x23c15283db1367 0x232406183f1115e) (w 0x1adc33540c38056 0x22bc04780c31282 0x389c1ac87368187 0x30a335c41b08ba)))))) (q (q (q (q (q (w 0x30e01588c90266 0x27da39bc41b11c1 0x19ac47b4a358c72 0x251438588e1189e) (w 0x28d434382cd0e32 0x232435880c310ae 0x19ae457808f0056 0x1cda4f2c3ed13c9)) (q (w 0x224c53389e50e16 0x22bc61a88f70f76 0x232404780c310ae 0x19ac4a081a70056) (w 0x191c7d686488cd7 0x238239bc7190de2 0x28d638c870b2076 0xac46488af0d62))) (q (q (w 0x19ac539c875011e 0x2d361b9903e8cd7 0x224a5c6c4311329 0x3d647b289410f76) (w 0x6404788af0cd6 0x2382335c02b1192 0x28d40474c4f92ce 0x1ac45e08269146b)) (q (w 0x2324061885706e6 0x32ae04788af0056 0x6bc0da814101e9 0x25b437a86f318d6) (w 0x346c38c8d2d063e 0xbdc6558875164a 0xd2c2a9854b16e6 0xb6c5c886e9056e)))) (q (q (q (w 0x9a413d82791282 0x20bc03483731782 0x30c42b892d121a 0x92c04788af0d62) (w 0x50601588c90756 0x23dc4f2841b189d 0x30c42b81a7186a 0x3d9404788af0d62)) (q (w 0xac46481411126 0x28d443a41af8032 0x5044498f65035e 0x1ac400c866b1246) (w 0x23c01588c9115e 0x23244d988ae8283 0x22ba0d7c08f0056 0xf720dac08f14fa))) (q (q (w 0x373c47b841b2072 0x243441781b511c2 0x50401588c9125a 0x6be0478a73035e) (w 0x143c2528f2f0aad 0x15b45988588836b 0x1eec4a08f59095a 0x248c0a090390d62)) (q (w 0x9a445783731782 0x23240618857035e 0x9e6449808f0056 0xc7e1f684311565) (w 0xc7c47b81c51289 0xa8c0a0808f0e26 0x9e41528f65075a 0x6be01588c9035e))))) (q (q (q (q (w 0x6bc45780c31605 0x23dc1f6859c8187 0x50481c82790186 0x2324457808f0d62) (w 0xfb41ed402b8056 0x90a061c3ab0526 0x273443a41418e26 0x290c223846e835f)) (q (w 0x2f4c2118af92072 0x6be0d7802b053a 0x346c2ef81e91a5d 0x59c590847308de) (w 0x43c417890d125a 0x2f4c43a81af1192 0x1abc63541af811e 0x1e4c5f689670896))) (q (q (w 0x41c4496890d105e 0x3b320e2c08f1a5a 0x9e62e28243849e 0x27ec0e2844b216a) (w 0x26043c98bed12ea 0x24b4486882f0e16 0x2c020e2c08f20e2 0x40c400f84b9211e)) (q (w 0x71447080e10206 0x7160ae84690056 0x18e484790310b11 0x12b4343865f0dfe) (w 0x3d7a18fc02b0542 0x36c483b88e1072e 0xc7c0e288c92076 0x23c496890d0542)))) (q (q (q (w 0x7160d781a70056 0x23846518099168d 0x23c21d903b1b62 0x1a6455f431f8056) (w 0x299c13a86f10e12 0x23246218a411a5a 0x24b44178923063e 0x7144a081af011e)) (q (w 0x19ae28b8d308b3b 0x1bc43238a410ed2 0x310c38c828904ea 0xc7c46447698d52) (w 0x20bc2ce84cf0ed2 0x6bc047892d121a 0x7a18fc1c51282 0x40e01580e10206))) (q (q (w 0x40c47090cf12e9 0xc7c14e829f1192 0x6bc0d381c51282 0x23c496890d02ba) (w 0x3a0a081c4690056 0x243441790770742 0x1c6c38c851d125a 0x6be04788e10e16)) (q (w 0x2b4c1dd80b907cd 0x1bd41dd40b98732 0x373c43a41c58e32 0x23c496890d105e) (w 0x420c1ab81d2863f 0x7c0cb8ef50b3b 0xac21480e1173e 0x38941c680be8f27))))))))) (q (q (q (q (q (q (q (q (w 0x1d404c8b7b1eae 0x4b42148793053e 0x40c42b81af063e 0x40e015808f0e26) (w 0x6be04a88231289 0x23dc21a838b166d 0xc0a18fc02b0206 0x71e21a8915038e)) (q (w 0x12040d7c1af0661 0x391c0d38c5d038e 0x10d41c583ed053a 0x71e015810311ee) (w 0x23c38582f70801 0x6ba181c4470742 0x23dc01584350716 0x25020d7c3030206))) (q (q (w 0x232413482a11886 0x6bc0478303038e 0x9e43de41af8056 0x4444ba89fb148e) (w 0x1c641dd86af0d3e 0x26141f688c90e16 0x243441783a1035e 0x69c187808f125a)) (q (w 0xac08188f7086a 0x43120d7c31f10ae 0x423c6b941c7832e 0x40c40e38279803e) (w 0xac07088f7086a 0x6fc875801e8607 0x10d448a8a79032e 0x2384181802b01c2)))) (q (q (q (w 0x6be08188f7035e 0x6bc43a900310ad 0xac20e838b15b2 0x2512181c10311ee) (w 0x23241f6848308ba 0xac1c5841d0606 0x25f2181c10311ee 0xa3218fc38b085e)) (q (w 0x260408981ad0486 0x391a0d6c70b12ea 0x1e0c0d688c90266 0x1a7c38d8d1b154e) (w 0x243438c86a90d5e 0xb3c015830f125a 0x2384385810311ee 0x23c0d788750606))) (q (q (w 0xfb46df81a2835b 0x25041d388c9085e 0xac0d6885714ce 0x2384385810311ee) (w 0x23c0d788750606 0xe341c280be8207 0x23844f189448347 0x6be1f78be8835b)) (q (w 0x3842148b6d04f1 0x11cc470844703fa 0x39740158c051766 0x40c4498b7d10ea) (w 0x90e496890d105e 0x238481d82a90f25 0x373c43a81391806 0x243441782431192))))) (q (q (q (q (w 0x3974015808f125a 0x165c49c42438206 0x16fc07380ed211a 0x215c53185d10f7a) (w 0x1a7c878871b148e 0xb413687190d5e 0x20bc4c08975020a 0xac187892d121a)) (q (w 0x23c08188930e16 0x6b612188f7035a 0x1b24182890b0821 0x35cc1128915066a) (w 0x127c6a64279864a 0x9a460a85890607 0x23c4a5856d024e 0x6b4464802b061e))) (q (q (w 0xc1c7138944870b 0xac217801f071b 0x90c47b81ad1192 0x4ec7fc4385870a) (w 0x9a44278c148d93 0x1744047830f15f2 0x6b446486c9070a 0xe3481c43858056)) (q (w 0x23dc015842f070a 0xe160d688c90486 0x311468d8c2918d5 0x1c64357869f151e) (w 0x4e4099887510ae 0x224c0d688c9020a 0xe14470870b0206 0x17445a24103811e)))) (q (q (q (w 0x1c0425c890b0cc2 0xf746518f03071b 0x40c1c288e10e16 0x90c47b802b085e) (w 0x1e4e04781ad1192 0x127c2b68a3d0e2d 0x30546a6801f0d52 0x28343c982690552)) (q (w 0xe14470870b0206 0x23dc0d688c9085e 0xac187808f0486 0x64008813c803f) (w 0x29c42698bc88057 0x12b42db8816811f 0x23e04789f28207 0x28da09ec41d1495))) (q (q (w 0x148a0d6c0e1142e 0x66c70d42439dfe 0x1e4e0378d7c870b 0x439469781110ea2) (w 0x11cc6168a0f2116 0x176410d8bf9181a 0x187240bce8f0ba6 0x11cc40b871f0dca)) (q (w 0x14fc336482f8436 0x6c41dd48578a76 0x21d678689348363 0x215e2ca86f710ad) (w 0x129a449c1490b35 0x1a426e48af9a02 0xfa46a98c069193 0x15a42d0813f0732)))))) (q (q (q (q (q (w 0x743ed48e19256 0x17f42f581210262 0x15a42d68d130b0e 0x162c096886e91ef) (w 0x24c430b85d10bba 0x14f429c85ad11ee 0x21bc096858891ef 0x185c5fc85d10362)) (q (w 0x158437d853d0a72 0x14ec47b892b0b2a 0x9b445741b18a7a 0x1bec2b283b904fe) (w 0x7c2da88e10b2a 0x209429e853b0362 0x18424f890509ea 0x232442984dd09b2))) (q (q (w 0x24c20d8c53b0a72 0x174434d86a90e46 0x14fc29c86170dce 0x1a6c62a48258a7a) (w 0x24bc1948637115f 0x6c44468875104a 0x209424f84d8904b 0x1d0a412c53b0a72)) (q (w 0x191426c48c98542 0x17cc75088db12ea 0x232449786a91262 0x301c34d83771152) (w 0x21d429d853918aa 0x209400f81b1111a 0x10dc2f987288c8b 0x1ab435488a91262)))) (q (q (q (w 0x1ac44b589308be7 0x17cc49788c91152 0x6c4446887518aa 0x19144788825003e) (w 0x8ac48f41b1915e 0x2374373422b8362 0x14f429f85390c2e 0x360445484370be7)) (q (w 0x1916115801f125e 0x8ac00f84210be5 0x185a322c64511b6 0x1ca629e853920f2) (w 0x131c2d88a5714d9 0x22a434d87288b63 0x14fc29c8ceb0dce 0x1ca6115801f125e))) (q (q (w 0xd844f78b4312e9 0x1ca446d84491806 0x23c4835885300fe 0x6c448f82f10c8a) (w 0x8ae115801f10ea 0x83c43784390be5 0x191683588f117f2 0x7400d80130fb5)) (q (w 0x1f6e35f84aa8e53 0x9a4412ca3114bd 0x1f6c394850b095a 0x247c43a822b115f) (w 0x21d4457422b8362 0x1922457c1b1123e 0x9fc391869b09e6 0x1ca246dc22b111a))))) (q (q (q (q (w 0x236c2fe88dd8bd6 0x1bb2457c8af125e 0x223429f853906fa 0x16cc00f422b8456) (w 0x8e611c801e8b67 0x7a2dac5b5003d 0x8dc00f45fb8bf6 0x8ce119801e846f)) (q (w 0x7a2fac5f5003d 0x17dc00f45598ab2 0x17e62fc801e8bef 0x7a2f8c5f1003d) (w 0x16e400f455b8ab6 0x16be2d7801e8b73 0x7a2d4c5a9003d 0x179400f423f847e))) (q (q (w 0x179e2f3801e8bcb 0x7a116c22d003d 0x90400f4227844e 0x8f611e801e8483) (w 0x7a313c627003d 0x188400f461f8c3e 0x188e311801e8c43 0x157200fc625003d)) (q (w 0x18442dd455d8c22 0x181630886048b77 0x912123c611048d 0x16dc76b42458c22) (w 0x2d605a8a968c23 0x2c9a312c5ed1c2d 0xfcc3aa48db8476 0x23861678d0e8eab)))) (q (q (q (w 0x147a47bc23117a1 0x17b4842451f8b6e 0x24361a09066920b 0x1cda0a0c2cf0281) (w 0x179c39447378d52 0x22bc46189bf0bee 0x22bc46184330be6 0x16cc83588528be7)) (q (w 0x29b42c348af8b6e 0x17cc61788f09247 0x39a421e8c771152 0x2a4429864520b2) (w 0x13ec27a80ad0156 0x185c731464589fa 0x16542b085850ba2 0x4cc29e853b0a72))) (q (q (w 0x24b62f988f1115e 0x24aa491c5691245 0x4cc6858923125a 0x17cc47888af0c8a) (w 0x191411588c28c8b 0x1c9a115c5f311e2 0x2f022f9ccf711ba 0xddc603464586fa)) (q (w 0x10cc478843d1152 0x247c0d888c30be6 0x14ec42b422b8456 0xd7c36d45f38a7a) (w 0x188406f861e8db7 0x17c42f2872881bf 0xd7c05f80df0e53 0x1684399872f03f2))))))) (q (q (q (q (q (q (w 0x3b420fcc5a90ad2 0x7e449a435f898e 0x131e394858283f3 0x1ca616680571475) (w 0x2a434d86a918a2 0x13ec27a80ad0156 0x21d4115893109fa 0x2a662a81b1123e)) (q (w 0xa9415781330101 0x142c33f84ef09d2 0x2062d98bdf095a 0x8ac49886a918a9) (w 0x35400f40ab925e 0xd6439a88230482 0xaac21783330672 0x1a6c35883611152))) (q (q (w 0x14fc29c86e7180e 0x2a4461822b1262 0xb3404040ad8156 0x158424f84c68103) (w 0x20448f859509b2 0x14f429d8539015a 0x2ac49580a91186 0x2322054c93503f2)) (q (w 0xdf4454888d0be6 0x1b9c603869b0d62 0x14fc29c80a911e2 0x24c40fc80ab1256) (w 0x224c42940a98456 0x7e449580a90b6a 0x1452054c53d0a76 0x136448f40ad8ad2)))) (q (q (q (w 0x14ec29c849f095a 0x15a42ca892a83f3 0x21bc09c85890ac2 0x14e430b85d10bba) (w 0x24c4054853d0a76 0x1c5a0fcc1f90456 0x316405444c78ba2 0x37045a9885289d3)) (q (w 0x17742a2886f1256 0x2a429e84e90ba2 0x9a4256822b1262 0x6c448f88750a16) (w 0x2a605581f91186 0x7a055c2a5023d 0x1bb20d8c55b0482 0x27220fcc6d506ce))) (q (q (w 0x174438d422b854a 0x13be2e6870489d3 0xac227ac5270c45 0x2ec1c942b1803a) (w 0x13ee11f86208727 0x265a0ddc0a90375 0x2a456844fd8152 0x14e60548a288a2b)) (q (w 0x244a29dc0a915a9 0x2a46bf453d8152 0x1656054886a8a7f 0x2a9a2e6c0a90e8d) (w 0x2a45ca45f38152 0x1d6e054875a8e8f 0x1d72057c0a9015d 0x2a43b0475d8152))))) (q (q (q (q (w 0x1d2e054874a8ec3 0x1ee23e0c0a90f81 0x2a43a247b98152 0x1cee054873a8e8b) (w 0x1ef2281c0a90a05 0x2a44db47bd8152 0x215e0548c4690a7 0x3242110c0a90441)) (q (w 0x2a4673486b8152 0x21d60548a6890df 0x792446c0a91971 0x2a45c041e58152) (w 0x22a60548d4e9127 0x35d2457c0a91a81 0x2a46ab48c38152 0x23c60548d2e91bb))) (q (q (w 0x1a62489c0a919b5 0x2a46f346998152 0x1e660548798923f 0x87a491c0a91ad1) (w 0x2a47a0421f8152 0x24b60548c729257 0x1902497c0a91c95 0x2a47a346418152)) (q (w 0x24d60548f629263 0x3f6a49cc0a91fa1 0x2a467949418152 0xc5e0548316928b) (w 0x3ed24b5c0a91881 0x2a482f497d8152 0x25b6054896c930b 0x42724cbc0a92079)))) (q (q (q (w 0x2a474149b38152 0x27260549006936f 0x3d6a4e6c0a91ced 0x2a45f349e58152) (w 0x28a605490c8942f 0x405a51ac0a91bb9 0x2a43b14a378152 0x283e0548a0e8ec7)) (q (w 0x43ca51dc0a91af1 0x2a44094a3d8152 0x291e0548c7a9027 0x3ba1b2c0a906c9) (w 0x2a487340ef8152 0x72605481c89497 0x30c2403c0a9100d 0x2a447d4a578152))) (q (q (w 0x29a60548dce91f7 0xc624e1c0a91385 0x2a439b43198152 0x29c60548b4c8e6f) (w 0x2e23b4c0a90ed1 0x2a484540b98152 0x29ce36780868153 0x159430487410b99)) (q (w 0x34a42cc859b00be 0x8422cdc4bf0a9e 0x3b8c8374211893e 0x42344cd8190952f) (w 0x291c1a689c88323 0x11cc0f086b10dd2 0x1a0e3418a6e9393 0x1ba537c1331419)))))) (q (q (q (q (q (w 0x1eac2f94aa79962 0xd7a56ac4a515a3 0x3441754ad98ad2 0x2c0652f801a81a3) (w 0x19645804b03895a 0x2aa42e8872b0d7e 0x33bc42f4b01841e 0x230a580c2691602)) (q (w 0x318c16c8b2786fe 0x83c0348bc11976 0x2c0443088a310fe 0x2212580c26901ca) (w 0x6a59bc8a119de 0x2c0658086031a1a 0x217c0cb9083181d 0x226453e90c71106))) (q (q (w 0x525a1c5d11602 0x29f4441889b032e 0x2c043018f9e968b 0x83c42f8b451132) (w 0xa6c3f28b431552 0xf3c55682a5055e 0x9a467783c507a6 0x52401781689603)) (q (w 0x137c1bf81191186 0x2f045ce8c6305b2 0x228c43f80e500d2 0x2ab41348b010fc6) (w 0xa6c1e283d3079e 0x2c062a782a5055e 0x2cdc3228e9b10fd 0xf3c55682691602)))) (q (q (q (w 0xf1615283c507a6 0x75a580c6030035 0x1f62576ce3f15da 0x3f3c45b47b38f66) (w 0x17942914b3791d2 0x17944aa4b438be2 0xfbc0be4b458ad6 0x95c5324b478266)) (q (w 0x16760cd859c969b 0x2fa5a9c2351911 0x18d44154b7381ae 0xeea31ac50312da) (w 0x190c1cf86fd01da 0x90440e482b826a 0x2cae20e8b2b0906 0x294a5becd1105d5))) (q (q (w 0x90405f4b818d6e 0x111c5634b95845a 0x91606e8244973f 0x2f461ef826914e9) (w 0x363c01384d70369 0xdcc16e864d0dde 0x27aa0dac6ad04f6 0xfb42418485045a)) (q (w 0x6240c5896c97a7 0x62e2a3801e8313 0x153c2a680270f95 0xb746418c8b0c9a) (w 0x1ab40da86ef0dd2 0x1f2e65b837304f6 0x2f7e15b84bd016d 0x7a5f3c2bd1bd1))))) (q (q (q (q (w 0x26125fcc6210a4a 0x20742084c078182 0x30564cb8e1c903b 0x29a4523ca4708e5) (w 0x30d611b80be9863 0x19b2620c4490171 0xb43a0466d897e 0x290419e824f12d6)) (q (w 0x11b423789751302 0x1732200c39b0802 0x311e09a896b1b3e 0x16e1bf805b05b9) (w 0x2c616b82b70161 0xfac1f484511245 0xda4227846c989f 0x31466678d4b0b9a))) (q (q (w 0x2aa58cc4251631 0x1aa469e40ab87e2 0xc401783c098ab 0x21f453488fe98b3) (w 0x253c57f887c98bb 0x242c0228721039a 0x1f9c7db84b900ea 0x16d41d483ab11d2)) (q (w 0x399409988bf07b6 0x7361f882a50156 0x23a40e68ae91291 0x4cc1f883db0752) (w 0x22dc4a988fe98d7 0x31ac4a7843d0866 0xf6c1d488e91cca 0x23a2635c13307e2)))) (q (q (q (w 0x10cc4a7841b15d2 0x31ce0e689491cca 0x91c7318a69129d 0x60c0e580b510fa) (w 0x26f42db81511336 0xfc448d883d00fe 0x31ac6ea8e650266 0x253a05acc7311fe)) (q (w 0x3e2c2da82cb1f8a 0x282463988ff016a 0x9a4732813307e2 0x2524635829d116e) (w 0x179c29140b5839a 0x54621989bf19ee 0x327c0e5c9b9129d 0x86c573902910fa))) (q (q (w 0x24fa0e6c0b510ba 0x21740e685a920fe 0x39e463641cd816a 0x1d2c6c28d1b132e) (w 0x26942d1897706ea 0x331443e88b70396 0x20f40e688e92052 0x72e05a885d1236)) (q (w 0x73605a8c2f10b9 0x3314165c87d116e 0x246c07749b9a052 0x31ae4dc88e915cf) (w 0x23a405a909710b9 0x253c80d887d1372 0x72e47f81cb18d6 0x2b9c4dccedf129d)))))))) (q (q (q (q (q (q (w 0x22dc2f28b7698d7 0x3b7c4a781cd193e 0x21f43328c6b11d2 0xf4409c81270276) (w 0x31ce05a885d078e 0x26cc0e685f510f9 0x2d442e891b107a 0x73680a88b71372)) (q (w 0x31cc0e68c6b11d1 0x21f20e5c1cb11fe 0x2b9c4a78e69212e 0x20f453441cd90ba) (w 0x2bb24dcc8ff1236 0xa8c6ea856d032e 0x21f409c903b202a 0x10941654ae79372))) (q (q (w 0x3a7c4a78ae70846 0x23fc0e581cd11d2 0x3c643f340b5816a 0x72e4d489e91baa) (w 0x1c2c2178e75116d 0xfb40e5841b11d2 0x10cc4a741cd816a 0x2d41f681cb039a)) (q (w 0x16242d984ba816b 0x3c00c81271432 0x1a44347866c8397 0x27da0e6c7070e32) (w 0x3b7c4e942cb8d0e 0x145c34c8d308d23 0xeec323871f0216 0x1bd437887070e12)))) (q (q (q (w 0x310c13a82890e32 0x31ae41e8ae78d52 0x1caa639c0632161 0x31ee360843d1dbe) (w 0x27645f48bb10fcd 0x2efe1408bbe9913 0x1f9c29186c504f1 0x24540cb819b08b2)) (q (w 0x10747098a79066a 0x9e6570832501c2 0xc1429380e3017d 0xfc5b280350672) (w 0x7540cb81930fce 0x303a01ac0e1013a 0x2b0404a8099107e 0x2d3c01a85230336))) (q (q (w 0x1074570832504f2 0x9e646182d8806b 0x190413783a317e1 0x21d44a043258e82) (w 0xcd648d883d0eba 0xf940a182b90e79 0x2be222cccb3200a 0x7fc4614527820a)) (q (w 0xc643a3810702d6 0xabc56e49418572 0x36fc5d681230fce 0x14543d8880a8247) (w 0x202e0a481470b9a 0xdac018876509b5 0x29e602e8c1705b2 0x15a42d48b430b05))))) (q (q (q (q (w 0x194426d8a83093e 0x1740a38a790576 0x197a328c149127e 0x1b8c26f849f1546) (w 0x9a413789490cde 0x145423f863300d2 0x14415e891b06d6 0x36ec49f82cf008e)) (q (w 0xcd253cc13f1252 0x2b144e68e4903c2 0x5ac01682bd1236 0x41143e0433582d2) (w 0x19bc31486310cbe 0x252426f854b0dc6 0x29e43a582810062 0xdac1be8335028e))) (q (q (w 0x11fc6468c7304d2 0x246c41e82bd008e 0xcd64948069059e 0x194619a86511251) (w 0x136c26e854b094d 0x1eb428a82d904de 0xdfc3b2874b0ca2 0x1a448d883d06d6)) (q (w 0x5240a383351252 0x15c61d68570866b 0x2a2328c9db07d1 0x1a8c1dc8d9b1a2a) (w 0x17d46b040a9948a 0x3c624edc49f0b6a 0x29164d487f30552 0x291253cc37b1599)))) (q (q (q (w 0x2c0425d4a459762 0x74c2db852f0332 0x8c457888f70b12 0x4842b6800f0c02) (w 0x1fc2db818291ef 0x109c21988d29507 0x1bec1f085969547 0x1bee1d48ab687c3)) (q (w 0x225a560c0570cb9 0xfb44214897854e 0x3e2566c9bb1096 0x4ec65f40f981f6) (w 0x2bc62db895495bb 0x234a1c4c389140d 0x106c80f4b4f994e 0xfbc7374b4f969e))) (q (q (w 0x220c814885e96cb 0xde01b8866975b 0x2fc642490291081 0x4072607c3a91569) (w 0x324642488411d7e 0x328e2b2814b0b2d 0x329e2da8e631335 0xec01e890b1719)) (q (w 0x16d43104b8d8272 0x32c63a0892a9957 0x110a65cc13f15e5 0x15b424d4cc3861e) (w 0x8f40f980be998b 0x3392171c2e3047b 0x20a2153c2a70972 0x16a44cf48298d0e)))))) (q (q (q (q (q (w 0x2a441588dc99a3 0x1c6c2ec87190d46 0x1a8e22090588153 0x56a396ce630e59) (w 0x36c0bd899b211a 0xc9e2c583270166 0x222266ac4f110c9 0x16d40c142a7854e)) (q (w 0x18cc39c4cd7847e 0x101266dcac31bd2 0xcf41ffc3ff0dea 0x337e3dc8d7a880b) (w 0x339e2f885e50025 0x33b2679c52d0e55 0x132405b4ced84d2 0x3406600887a99f3))) (q (q (w 0x1882683c5e70c45 0x13bc2e74d0d8ba2 0x34421b8dfa89df 0x5242b340d18542) (w 0x17ac52a40f381e6 0x38542fe88aa8acf 0x17dc4554a558e46 0x4dc2824d0f8bce)) (q (w 0x17ac4554d11824a 0x2bca68eccf71a2b 0x4244614d27857a 0x25e40ad8a1e9a57) (w 0x1ee1f8807b045e 0xfea50fce451155 0x117445081418282 0xea42db8dd1108a)))) (q (q (q (w 0x40a41da81a720a2 0x1ec0a088449a5f 0x119422e88271142 0x19fc0a0cdd12052) (w 0x287c51388b51a5e 0x414409c89050752 0x104233fc3b5034e 0x16142c5856d169a)) (q (w 0x19fe33f88b6943f 0x1174413807b07f5 0x15b42b4896508ca 0xea48148585143e) (w 0x50203dc1391422 0x1a2424f85870ad2 0x22dc03d8601116a 0x4e41d482691422))) (q (q (w 0x19fc1da81a720a2 0x34bc73488b480f7 0x3b2a03dc07b116e 0x5061b1825d06b6) (w 0x25947f184c9011e 0x3e2c37f856d0ad2 0xea409c82691162 0x229c1da81a720a2)) (q (w 0x15b46ec408f80f6 0x4e414d82af0fc6 0x2f9c0a0408f811e 0xed40d390510752) (w 0x132445688b1114e 0x15b47f189650dfe 0x2994821414180f6 0x241429483091156))))) (q (q (w 0x359c1f8884484bb 0x9745f384bf10fe 0x4e44568141116e 0xed40d390510752) (w 0x1ec45388b12052 0x65c151866480f7 0x389c20b88a107f6 0x974382826504b6)) (q (w 0x41441d490290272 0x21142b483b5034e 0x23c03d85ad116e 0x23e2ff88aa80f7) (w 0x1f8c2b6819715da 0x241403d829b055e 0x4e40d383b520a2 0xf7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(6,9334921798840795529369),(9,14631403653),(10,1148524020402397338),(11,16980476109),(13,14631403667),(14,14631403683),(15,118761215754336),(21,810737553594581141),(25,3726571090403085459461),(26,1144020420774961309),(27,9298023757608678400028),(35,128106527785063),(36,11274821639),(38,6913015815),(40,13423403111),(41,128108407095399),(42,14362927207),(43,15369789542),(45,22542404427781),(53,9740061028098951421956),(54,9740205143287027277828),(55,9740205152083120300036),(57,59243748495756043683463301),(59,7416370333286044696709),(61,56523960563048452928815148),(64,1031434827733975136),(65,900803498022609028),(66,900812294115631236),(67,1071984269831225446),(68,3984699404446899347473),(69,22542538801169),(71,995415375960317996),(79,1044959371652808806),(84,309521885785522507104397991942),(85,1031423831812808851),(86,8412706208291262922952),(87,1823983139865886726),(88,71939646574190231227277348),(90,17047134377),(91,1071980969417031782),(92,297273313695539206),(94,846779546229547167),(95,11678236816),(97,869294245227552916),(98,68917110547183968076472422),(101,56631426015279),(104,5132016664599325312378194684592273),(108,70124486718683272657010846),(111,120960775757920),(112,102815948365981),(117,114912388055181),(119,68723906453563),(121,1787978535659577367),(124,855787295843983507),(126,14362566807),(129,1031449122727731332),(140,212947752272915700109789044752),(142,1148474535667376153),(143,828761848245592211),(145,76775239023612806093512861),(148,125357748953229),(151,125908175700070),(154,119989614136321549866778630),(158,869297544769151129),(167,10256777042040805589010),(168,1144053406526513248),(171,7121289985949057605778),(172,117658348617879),(173,117658348609682),(183,10805764245),(184,95668720124007),(186,9999704117),(196,2150123604822501335320604474130436),(197,118757994004561),(199,3431225015844542259208),(200,8117540271117053362312),(209,97318390276254),(213,11476983911),(214,990910677828083869),(215,7121289988699245977733),(216,972888033383817312),(218,55531780022313),(219,1139499775965560897),(221,125234878354646650811206115334039361683462),(225,15952379012785535331404239574199746564),(226,68726724927508),(227,6936818032816577216659),(228,1204380453838667315628562133255603496123760646),(229,68916889231294379242709088),(230,563008784206323785),(238,549474892626935839),(241,47830836387860),(242,20272937941218944191049868701333684247),(249,88521357598816),(252,56630217924653),(264,139102918320149),(271,237698391407338813264566026246),(272,237703832053155936910962720774),(275,88521357631584),(277,815244452360388652),(278,106113677910112),(281,88521223381088),(283,88521223315552),(284,106113677893728),(286,95668317397088),(287,106113677860960),(288,106113677795424),(289,1144053408204169373),(290,6530872568505076744289),(291,7084274890716363227233),(292,68724644487197),(297,3726467505962992566307),(298,6936791021115491426437),(303,7084364974254520827968),(304,14094229667),(309,16949563708186773108130061673681698820),(316,163420478003621937428312424452),(328,842268249416818790),(339,71335072956933717909209234),(344,8043699249428938686629),(346,1026919682362613907),(353,10847144907794660253730),(354,92919941062758),(355,96218610196582),(356,864790091280154665),(357,1031448572972048548),(358,128108474212454),(368,144131132672335880),(369,534842691480189197299693125682),(371,5839020057),(372,1049444278710182040),(376,128106594902118),(377,70125113998057619821215897),(381,3800295016303744548899),(382,481941791554625581),(384,58337681405929564912484504),(385,108310284771364),(390,70126146925649906248163474),(393,434183),(395,250083837167232510801697964038),(396,163421989087104979668874362884),(397,8449514108800147292262),(399,869299193835266217),(401,547231461933678811951114969221),(402,65964988037048598108664762930160517124),(403,66498890013606731157020820),(404,128108473950310),(406,6644285478),(410,76774168463857360694353943),(411,119989614136321549061472262),(419,5435953191799048394387106935570448),(424,13503516619794991620135),(425,131403519107230),(426,99517413482653),(427,6936818042712450351248),(428,16040419431),(430,9408974479267310608409),(431,118211594494054),(434,19949674366112481717460998),(450,8080529691030267994269),(452,869292046204280985),(454,69217607845987619947126906),(457,97318323159199),(458,4612122903329598840857),(467,32439150026777),(479,11953940561512599298098),(482,69217829283487041559535641),(490,105564190449728),(496,51682885492787),(511,34088820228122),(512,302077319260012413655057637382),(514,279255615778709530),(516,4501271293853754974231),(518,972892981387534483),(524,131407277514854),(556,118779397026600764638806020),(557,869297544769118365),(563,105565935583377),(575,463910896545333273),(582,89070240825411),(587,108312768168068),(588,109412279795844),(589,116009349562500),(590,124805442584708),(594,1459208065542299652),(595,1459221259950268420),(597,1062975419899781222),(600,8560320698774203957381),(603,1044961021390069893),(605,1026932878649892996),(608,179226167279687),(609,15235047526),(610,179227241136199),(611,121504424476780),(612,14362935495),(613,140203772993638),(614,7969961829224621981798),(616,3579082731498989232197),(628,14832083066),(630,68310433586670167298441264),(631,1017934476763349170),(632,837725059920863261),(633,55531981414441),(634,1067474071724490848),(637,990910678230573152),(638,21762362033678585266511876),(641,1824016129241743426),(642,112710814679172),(644,120407396073604),(645,125907571605606),(650,19948973277232295430979588),(653,454905896783683620),(655,8560320685028161036391),(657,17047437516),(659,842272647731773461),(660,115460667629670),(661,8412688190593211465860),(666,139101174407264),(667,115461271609446),(668,31133492715769044853112836),(669,2324550989006577582086),(670,1783494179163750429),(671,309517956370640773950334025734),(672,114912656949392),(673,8781668110260619231334),(674,125908847091913),(680,436889300592893960),(683,12396644407632368042000),(684,114912724066400),(685,114912455172192),(686,114912656949345),(687,1139511872942612643),(691,139102919524548),(695,990912328974778520),(696,124259243827347),(697,1062977070777671843),(699,1062975420973605028),(714,1393944955634237999951901235275096629882961924),(717,140212453825625933764273566558335900188678),(718,66499000599488435621961876),(721,4362461229),(722,972895724394831913),(724,14564384864),(727,119311441272928),(728,7969961824274672197734),(729,14564270176),(730,14563876960),(732,119310501748832),(733,977398780306587745),(742,1783450743219552262),(754,14832853088),(755,139103053766752),(756,1144040213863538790),(759,1139536614504374429),(760,14832738400),(761,1783483732595408962),(762,14832345184),(763,139103053652064),(764,121509793472608),(765,139103053258848),(769,1139536613564973213),(770,9298154428527721807969),(773,8032096675049588280127517135863814),(774,1576312652513886238),(775,1576312102422495262),(776,120959769190533),(777,8560307172579944448102),(783,120960776274016),(784,120960775880800),(785,120960239009888),(786,14698373277),(787,990910679237263456),(794,1360489753783627899612408929167579705587580932),(795,1062977070777794662),(797,140200685985894),(798,15301369892),(800,30529029805961730265759748),(802,328798509677707289),(808,55617081717385393904959510),(810,1139538814198841509),(818,729663412841750553),(820,1031433177661751398),(821,28110181947953809681596420),(822,495452590436966473),(826,69217792367483099657945190),(827,1031432078418583654),(828,8560307172579944472678),(829,1031432078150107238),(830,105784551396514005743026198),(832,1139536611417333862),(833,990910679707197542),(834,1139538264443166822),(837,8449514118697630974054),(840,1144053408942530733),(842,549500184615862322),(844,262473817026188621641226010630),(849,139099832033376),(868,102816485318789),(873,18444864046566870888793636277804122116),(875,1648378493627318318),(876,9408695264887715545191),(877,16040583271),(878,68915856024422285364953133),(885,131405666156592),(893,1139516821147656345),(904,14905527725538191032378),(910,563009333827960868),(916,129757741654118),(918,139104060145760),(923,563005483590893597),(924,2028404381750012634529708617285636),(925,1751958535203815490),(926,14499438098204019703812),(927,1825580282690812405835944039596036),(928,14647012050793696116740),(929,1062975417483559014),(930,1806001730732261442),(931,19948788832309556472315908),(932,15089733908562725355524),(933,1841997538375368710),(936,3252489),(937,3350793),(938,7969862727489610219665),(939,3285261),(940,3350797),(941,1751925545827958790),(942,1765436344710070278),(943,1801489334743490578),(944,1805968741356404742),(945,31133418915280305086865414),(946,3763523139640452431888),(948,37782658429555511650361350),(949,3252501),(951,3186967),(953,3252503),(955,486445391383642117),(957,3350811),(958,119988322805682997972582406),(960,3219749),(961,3252517),(963,3350821),(964,3186983),(966,3252519),(968,436878302859436054),(969,653654103731903762788488708100),(971,3350827),(972,158471136067117589551607054342),(974,3350833),(976,5977434210898090623004),(977,3350847),(978,89070240825351),(980,3219781),(981,3252549),(984,3252551),(985,2875719),(987,1031443076017758341),(988,1769972933713297474),(989,68726255099945),(990,32040076413534073833144348),(991,15053020601789300105250),(992,1837526928123854914),(993,34636696854548),(996,14499699355916580896826),(997,6778363945),(998,3219821),(1000,216197523877076997),(1005,1139536613565079654),(1007,119988322805682997972639750),(1008,900808995714924616),(1009,774708206148550700),(1010,756693807639068712),(1011,139648849559684),(1014,1026909785281298532),(1017,729668911339962396),(1018,2535541388632694724605089060954128),(1019,963859390498111574),(1020,810737003167514676),(1021,864780198695960640),(1023,119860459094162),(1025,729666712316706840),(1027,180759194672080791679833112580),(1029,17115270942644244018567956863463243780),(1031,68726725287965),(1033,37782916656943798457442310),(1035,2535563673064669820937465579765785),(1037,1134996176338190460),(1038,7121289991998116544656),(1039,1351733),(1041,140200686117008),(1042,1139531115401748516),(1043,140200551866512),(1044,8449599688189257482388),(1045,982961267451935292378220634118),(1046,8154447272264659714180),(1047,309517049934530480010655236121),(1048,103364563009564),(1050,68726054076475),(1051,990894734372405380),(1053,106114751766686),(1055,120409074065540),(1063,68726255484964),(1065,262470491963644309505084358662),(1067,19949563645109044401799172),(1077,1783460091014545414),(1079,255045269210492248906430283780),(1080,119860458913820),(1082,19345137664821423367127046),(1084,66499000599488435286417556),(1092,990880988396667012),(1094,32039744327097051387052036),(1095,119860459012136),(1097,309514328707733709825612316678),(1099,1031448572972048517),(1106,986391133604241540),(1108,262472608100382516163746594822),(1109,119860459044908),(1111,1338770269389075937576639440928772),(1113,97867407704196),(1119,8449581664445704470676),(1121,19948788832312304915841028),(1122,119860459110452),(1124,1062975417752035430),(1126,7416487432919978786868),(1131,837758600931737658),(1133,7674714822310257369228),(1134,14610384323408709820482),(1136,76471494881641461646311452),(1138,1134999469033889832),(1142,9408708773487171707040),(1144,309512213456488770397886726150),(1145,119860459208768),(1147,9334921799389745979539),(1149,237704134358433848958984093720),(1153,4161183766),(1154,66195625441940361499091092),(1155,8412471988114417819676),(1157,120959433859220),(1158,7248273455),(1159,55616491372029392790372488),(1161,37782658402526765919739910),(1162,106114550341789),(1164,102815008759955),(1166,1026913082406707240),(1167,14610384323408374276162),(1169,19949157798725024617799689),(1173,14610114065644726231046),(1174,1360482944812509530284580905701204096400359430),(1175,15089873537195483340806),(1176,2535489387292104488356479324364806),(1177,138553096503420),(1178,237704134874960694122490560518),(1179,14094319715),(1180,2535541388027715310468409745317894),(1184,1338752936717553130671641852968964),(1185,139103523274797),(1186,2535524052635556007099489067450374),(1189,842272647731773587),(1190,8449581664445704544409),(1192,4362584109),(1193,4362559533),(1194,1031445275444134089),(1195,436899197472735261),(1196,53331481591837),(1197,17114341520),(1198,53332152950815),(1199,6913015855),(1200,47834259308569),(1201,58337607614448570868211866),(1202,950359038520238226),(1203,8389492795),(1204,139104060186805),(1205,14610114065644726198278),(1206,262470491963644302907209203716),(1207,56826192044973149841989640),(1208,842257802781163667),(1209,434196),(1210,3959857188),(1211,4362330137),(1212,1026915284316102803),(1213,124259512311955),(1214,30527812208255180518694918),(1215,53330676531229),(1216,3959857172),(1217,55528894382121),(1218,31132275104545097275015172),(1219,549497985189953586),(1220,55528894382125),(1221,29140413947945),(1222,563003286043754525),(1223,846776247090708633),(1224,60480052051990),(1225,6899897532967468376212),(1226,846776247694688413),(1227,15053106174029839482925),(1228,8560118009301033877541),(1229,120960775823507),(1230,15905824890),(1231,14497276102),(1232,60480052543529),(1233,139104060145821),(1234,35737349365785),(1235,10403119255),(1236,103366442524819),(1237,118761685827734),(1238,2089023),(1239,16980082845),(1240,125908175700131),(1241,37782510828580773917040646),(1242,138554371711148),(1243,309507981847180732473360662534),(1244,139650862653469),(1245,833265447134036008),(1246,7416419879478747119752),(1247,139102986444981),(1248,8412440461270913384512),(1249,15053106181177134825517),(1250,97318457319579),(1251,833258850064269364),(1252,37781367125943504987332614),(1253,1139536614571606189),(1254,163425918354255128197714804740),(1255,7416419864085382979720),(1256,139103590326445),(1257,1139536614571647149),(1258,7121258459103539544200),(1259,869298094323474579),(1260,846777897163366547),(1261,86321931223109),(1262,139104060186797),(1263,139103590424749),(1264,120960977666196),(1265,17114341563),(1266,262470491963644311155090112518),(1267,9408708775686597656730),(1268,846777897163497635),(1269,106114751733918),(1270,68723033874468),(1271,4161183782),(1272,99517749018773),(1273,56631627382820),(1274,3557064724),(1275,1044961022799585444),(1276,8412580045369423429668),(1277,8389361723),(1278,118760410349715),(1279,534855083523274103454310801556),(1280,855786745685557292),(1281,1139510223138218132),(1282,16980222149),(1283,106114550341785),(1284,950360688593019028),(1285,1062975420302393508),(1286,846776247359135892),(1287,29318886388635601662541830),(1288,8449581673792023208084),(1289,139102986444973),(1290,8707705475438841536675),(1291,1783485382601162818),(1292,990910679371653282),(1293,16980123805),(1294,124809335472276),(1295,544758906290436038486907986068),(1296,68726255484973),(1297,8449559140399112691844),(1298,139102986395805),(1299,16980074653),(1300,1805970391362158598),(1301,7121298999747529793705),(1302,69219120713223482054484114),(1303,1139529467410227348),(1304,9999654948),(1305,139654957056188),(1306,119688268314308807794114605),(1307,20771337619650807419521605398909992964),(1308,139102986403949),(1309,2535563673063673692252786527436806),(1310,29016617963676006952960024),(1311,8389361715),(1312,3556974611),(1313,855787295844180131),(1314,6936804533563641004060),(1315,4611983291740143853596),(1316,79791797634489647120973828),(1317,309515841119530950758907732021),(1318,16980336794),(1319,59380137852945),(1320,59380137992209),(1321,59380540940324),(1322,139104060014636),(1323,37783027526586366589157422),(1324,1044961022799323269),(1325,15168364722),(1326,8449626709787021615250),(1327,139102919360660),(1328,1031445275444134093),(1329,163418362088262686699541282820),(1330,108312969625746),(1331,8389607525),(1332,562986241667342342),(1333,869297544769216676),(1334,14631379141),(1335,846776247359135897),(1336,4611983291739942494236),(1337,1044959371652358246),(1338,68726725320740),(1339,409607),(1340,463906498498666504),(1341,139652338229271),(1342,8389091373),(1343,56629009989673),(1344,8560320698774204096645),(1345,7416419872882147139732),(1346,32439150157865),(1347,1031440325292630162),(1348,67627213692964),(1349,328785314464317460),(1350,12483649703),(1351,3959808041),(1352,71334666952927559860641949),(1353,125907840114851),(1354,770182610449481754),(1355,139103590629554),(1356,328785314934104084),(1357,3578997135614385790996),(1358,4362444832),(1359,4362412064),(1360,56631627194404),(1361,1139514621720789050),(1362,35738288889881),(1363,22972247214594934089785348),(1364,53332488560672),(1365,1139536063003795501),(1366,8449455562006669402260),(1367,8449478083853298319529),(1368,53330676416541),(1369,846777897163571357),(1370,846777897163571353),(1371,1139516820744978585),(1372,60480052568134),(1373,53330676391965),(1374,436899746758762521),(1375,68726255534148),(1376,1062977070777532518),(1377,463924643527991334),(1378,2550341651),(1379,47832916967449),(1380,53331213451272),(1381,436889300593090585),(1382,833265441161150488),(1383,55528894308372),(1384,1463728159052103746),(1385,434212),(1386,32039854976034099578814468),(1387,9335119975916029411356),(1388,14430052454),(1389,8389435484),(1390,1139536613497806981),(1391,7969876246536708718740),(1392,17047462045),(1393,7969876248735731974292),(1394,4362559520),(1395,563005482315522054),(1396,8389435451),(1397,436889300727177233),(1398,544757092827847566159984623748),(1399,29140413816857),(1400,1031445275041407129),(1401,3557081110),(1402,9334921797192333426836),(1403,454892702644117512),(1404,842272647731773588),(1405,7121289988698977632404),(1406,68727664812061),(1407,68725986779165),(1408,9335083945471086141587),(1409,9335083937775377088659),(1410,53330676359197),(1411,995381289220677764),(1412,9334921800491069710505),(1413,1031434826929176729),(1414,17114292383),(1415,47830433693704),(1416,17113169958),(1417,14351864145614343290884),(1418,7564011834922329342092),(1419,53332421566534),(1420,66497819976327676002730131),(1421,139101107355712),(1422,24483552063062511833915398),(1423,7969961829221131354137),(1424,68725651185684),(1425,59380138057776),(1426,8389361709),(1427,19949083989229632131055620),(1428,1220661),(1429,7121285486749087539296),(1430,3557138473),(1431,1026915284315185189),(1432,14832083052),(1433,15906611325),(1434,6778429481),(1435,9371977414926336999468),(1436,58337607564838596356784136),(1437,869298093987987519),(1438,8154447273364238590130),(1439,105010273099817),(1440,1026915276597567525),(1441,17047461984),(1442,1031444725688246368),(1443,7969862734087149789334),(1444,60479649423377),(1445,391858252256108583),(1447,851279839670779932),(1448,486445391383273517),(1449,66498041337263707342930065),(1450,16040960080),(1451,140200484110416),(1452,17114316911),(1453,564556274995850791849297059943),(1454,106115422715932),(1455,140203706032315),(1456,124258908168355),(1457,68726255165485),(1458,58337681405930114869600409),(1459,11073396756),(1460,864793391425880128),(1461,2150187987981889525463080228667396),(1462,855787295844049043),(1463,628905579811949209898700840990),(1464,59380406312996),(1465,95668317438089),(1466,60480052568105),(1467,8043627195683594150051),(1468,968389382095683686),(1469,5111630262894033054227367273234565),(1470,455615133428830169463859519558),(1471,139100771688544),(1472,563006585048506404),(1473,1139531116743925810),(1474,120960709107908),(1475,4612122903327317114900),(1476,454889953663721480),(1477,59378997141549),(1478,8117436686676624777349),(1479,35738087579677),(1480,68724845813801),(1481,486445391383207977),(1482,106114550341728),(1483,8449590678241492107427),(1484,9335043392732400189484),(1485,140193571422233),(1486,436889300727308313),(1487,105009199333401),(1488,119860459159610),(1489,35738289020969),(1490,15905456176),(1491,869298635421351964),(1492,68723033874473),(1493,262472608100405034160608231430),(1494,6789217063020538429468),(1495,9297974263098257735804),(1496,846777897163530403),(1497,4362584105),(1498,7969822189595405746312),(1499,60480387653673),(1500,17113669695),(1501,9335119980317432512564),(1502,68725651382317),(1503,454886104903131141),(1504,328789163828871193),(1505,436871705521192977),(1506,887262457805217817),(1507,56631627399206),(1508,56631627399209),(1509,29140078370854),(1510,109406776270916),(1511,16039903280),(1512,56826302738939601130192997),(1513,7121298999747328417888),(1514,2089071),(1515,486444291670253609),(1516,58034785350261517198893081),(1517,140200484110384),(1518,1677885447),(1519,1071980962973802535),(1520,945853785531260964),(1521,7181475876),(1522,8187830322),(1524,6936804533563640979589),(1525,35738087710761),(1526,35738087579673),(1527,97309530832932),(1528,6789217054224445308952),(1529,24741763399688),(1530,3154452488),(1531,61027056500783),(1532,118761014427744),(1533,9334921798841265365145),(1534,35738288988192),(1535,1819515279467397166),(1536,1139514621720625180),(1537,4362559536),(1538,4362559529),(1539,43827361287581155373293572),(1540,58035376132517817715196052),(1541,1139514621720789020),(1542,2147688455),(1543,846779546632364185),(1544,8187830331),(1545,328785315336847385),(1546,123315045723609250254045229),(1547,26391030841349),(1548,53332488200209),(1549,292756517445337105),(1550,59380406231075),(1551,4362461216),(1552,105564659392553),(1553,53330676416537),(1554,53330676359193),(1555,869299194304921649),(1556,184663529318678545),(1557,1062975421308764229),(1558,53330676531225),(1559,35737148039193),(1560,4611983291740143853574),(1561,32438948716566),(1562,783714856452989024),(1563,486444291670646861),(1564,130307430506668),(1565,454889953395154949),(1566,1067479020399337619),(1567,1062975419295498403),(1568,297273313494212614),(1569,68726255165476),(1570,3959676953),(1571,16782842246766628977134978689918976006),(1572,26391299301411),(1573,982944340239705695252302151686),(1574,124259512541362),(1575,163427731927524057269173141513),(1576,1783478783115075590),(1577,425883413369146834369548369936),(1578,68726255484996),(1579,1512804170622910521365),(1580,4630945797),(1581,68727664771149),(1582,9371810766343203471366),(1583,869298644078395420),(1584,1139536614571835540),(1585,53328394526728),(1586,11879170156),(1587,121507578880044),(1588,35736879570961),(1589,1143983031607271453),(1590,76770700660638330011238416),(1591,56629211389993),(1592,973040820109912611788609961990),(1593,22542538711057),(1594,2324505948611653345288),(1595,386269332112014665571836854288),(1596,59380406329389),(1597,1144053408942432429),(1598,59380809375812),(1599,13503494099596355174446),(1600,5922711207991803992984720636968964),(1601,61026049794084),(1602,53332488216599),(1603,67076786634771),(1604,9371792767341615751321),(1605,58830650449961),(1606,328789163828887577),(1607,124259512262803),(1608,5608481266640972120088),(1609,35736879603737),(1610,815246651317002387),(1611,1139540463466315840),(1612,69217681669002059599462444),(1613,8449455563656137965612),(1614,56630217924649),(1615,563003284097572889),(1616,1067408641587847209),(1617,6308945939),(1618,8006774238283755307172),(1619,139098489774176),(1620,124809066872980),(1621,120957017727072),(1622,842272647731773593),(1623,47832916869145),(1624,1338799979950018800216235059494916),(1625,1769950940862922756),(1626,56627869065252),(1627,56631627194409),(1628,10133872678),(1629,184665178854596613),(1630,9335119974268372779052),(1631,1139536613497536645),(1632,17114292399),(1633,7084401006900703100973),(1634,14161297540),(1635,454892702778204165),(1636,212947450041573385342862540804),(1637,76472712416232191306178581),(1638,1744450649112204177523799582883844),(1639,6510092319),(1640,14430027872),(1641,945866435820986516),(1642,837755299376349237),(1643,7121271958905895845984),(1644,563003283292266521),(1645,140210792006660130358445704752050779242500),(1646,120960776036500),(1647,32040076422541273087885342),(1648,990912328639078547),(1649,1139536064815923381),(1650,8707894648065009942676),(1651,14832148576),(1652,837769047366082618),(1653,6778429485),(1654,108312969183333),(1655,328787514561429529),(1656,7121289990348245041297),(1657,1139531665762721980),(1658,436884902143983641),(1659,16980222140),(1660,8781668110262699606118),(1661,16980336828),(1662,60479918055469),(1663,60479649685552),(1664,6973684497164993396764),(1665,563006585048571945),(1666,3578997142212260896793),(1667,1139531116207931488),(1668,115462211051653),(1669,139102919524500),(1670,118757994004573),(1671,1139532213303115820),(1672,112710814769301),(1673,120960776331460),(1674,1139532215451222060),(1675,118761350266901),(1676,53332622778400),(1677,8389353501),(1678,1139532214377480236),(1679,8389419100),(1680,108309143920738),(1681,7969876246536708718745),(1682,68726725304412),(1683,56628405936150),(1684,463918595744276488),(1685,1338770267878103130499090403688452),(1686,1024107),(1688,22972247214591635689095172),(1689,120960373129285),(1690,454892702644117542),(1691,486444289657053225),(1693,68726255525917),(1694,563009333827960900),(1695,59380406329380),(1699,68726725320772),(1700,2150175607069896720337866078683142),(1701,53330676359185),(1702,68726255288356),(1704,35736879677476),(1708,8389484645),(1709,8389402715),(1710,67625804087321),(1711,68726725288027),(1713,8389492787),(1714,184663529318694929),(1717,99517815881786),(1718,463918595274227737),(1720,1844859075298320367636),(1721,8117414164280642871429),(1723,436889297707253777),(1726,34636696854536),(1728,55529297059885),(1729,900822186565705786),(1730,8389484589),(1731,60480052248617),(1732,990912328638914717),(1733,53332622319625),(1734,1459221259950268425),(1735,7247896585),(1736,140193571446809),(1738,7969808689242957881490),(1739,8560081976655388672039),(1741,55529901039652),(1742,3557007379),(1744,4362313745),(1745,140203706032303),(1747,68725651185700),(1748,563003283292323869),(1749,1747438441694011396),(1750,436871705521209361),(1751,454892702174224403),(1753,54710461157667316274757780),(1754,7121204404911619604625),(1756,119860459159732),(1757,463918595274252313),(1758,120960977117331),(1759,1031427681110368419),(1760,990902432094724249),(1761,55531578957860),(1762,7084364974254185283648),(1763,68726389776420),(1768,77076031609960165746770085),(1769,529895163116881708804236935254),(1771,7181492294),(1773,828761849185075237),(1777,17114701904),(1778,139104060088493),(1780,463926292795432998),(1781,66498963701488990584733843),(1783,56631627259949),(1784,574464631308560197744541761668),(1785,68727664844892),(1786,139104060145797),(1787,8707894651363880632489),(1788,1139532216390811700),(1790,454917443333562373),(1791,534854781291796676850608128145),(1792,15905824860),(1793,8389492819),(1794,53331213467716),(1795,436896994557108244),(1796,1031443076018151572),(1797,27490341003283),(1798,6899897525270080618520),(1799,139100838625304),(1800,9371788251645749715076),(1801,76774906955189633609343124),(1802,16980476123),(1803,120960977428637),(1804,8080520683829603762316),(1807,68726255525965),(1808,990907379897245853),(1811,9408708775686597681322),(1812,8449455562006669320340),(1814,990890334245462149),(1815,1031445272960598149),(1816,68310876587796746245488699),(1818,15090098717725802151940),(1819,486444288650321940),(1820,1139536614571483293),(1822,846779546632364180),(1823,544755279439118144216222564484),(1824,436889300727308305),(1825,14430027929),(1827,869294245496037524),(1830,1067479020399337635),(1831,869294244891959449),(1832,436884901003075609),(1833,1031427131153162388),(1835,47832916992025),(1836,1139513522411446420),(1837,53330676506653),(1839,29140078370836),(1840,52230963503135),(1841,16980353120),(1848,869298094323679385),(1852,68726725124125),(1853,8389238813),(1855,8389402701),(1856,463922444504809545),(1858,1338767792904755849467804898082820),(1859,123615100264523036400721926),(1860,7084396500551558438976),(1863,6510092305),(1864,60476360892425),(1865,16979959965),(1866,463924093772177476),(1867,436899746289295389),(1868,139102986395821),(1869,53330676391961),(1871,139102986395829),(1872,1139540462862295213),(1873,139104060186811),(1874,16980353052),(1875,138553297174556),(1876,53332622811168),(1877,9335119972063175688236),(1878,1031445275444060308),(1879,121510732726300),(1880,76472970778815888511836317),(1881,120960776290437),(1883,68726255288365),(1884,472949921383446610264605212812),(1885,139654957080672),(1886,105784588312519601408966686),(1890,119861130395734),(1891,118757188673605),(1892,139103053545536),(1894,549471593689333786),(1896,118211594494150),(1897,990907379896197170),(1898,119860459274312),(1900,1022438076323659977),(1901,1044961021390069924),(1902,1139536612423999645),(1904,17047724220),(1905,16980418765),(1906,14832083003),(1909,15369715909),(1910,53328394526740),(1912,1139513522411446309),(1913,567044850345175619681226358848),(1914,14832345235),(1915,1044961022799724708),(1916,14832074780),(1917,418878750978547782),(1923,495449290224181289),(1924,15369658565),(1925,125908847100052),(1927,16980476000),(1928,13540207406371123019780),(1929,2251609940123707495251472887627780),(1930,6936804533563103215656),(1931,125358956970084),(1932,846777897163456645),(1933,532527),(1935,76473007541679302886227992),(1936,139102650605721),(1938,1062975421308838021),(1939,1139530565110038572),(1940,1139532212296941592),(1941,119860458881048),(1942,9298028311789867204636),(1946,1067478470106644628),(1947,10219793473103403728900),(1948,68726658211932),(1949,436884901003075613),(1950,1139536614571597997),(1951,14647012061240600272902),(1953,1026922973514604573),(1954,35737148137504),(1956,7084364964907732607040),(1958,1139536612960870563),(1959,6308945927),(1960,7379400247656378327068),(1961,17044376592404),(1962,436896997308620822),(1966,68915450200581002192322588),(1968,7084364968756828586048),(1971,47833453600787),(1972,11073396786),(1975,55529297059881),(1976,32945885226412326380421124),(1977,1139513522411446436),(1978,851279843697311788),(1979,423386199232077855),(1980,564558693253372435023222276133),(1981,1139514622123343916),(1982,918828891447042180),(1983,7084364974253111541824),(1985,864780199165861952),(1986,9371680162498933497876),(1987,2048766028281850064247838046617606),(1988,1144016568322891805),(1990,9335083925129450070164),(1991,1031423831544315944),(1992,139103590375597),(1994,267424065029818834691742171142),(1996,507911),(1997,24741763293189),(1998,653654103178505948025053118473),(2001,124258908332195),(2002,9335002863634356600860),(2005,119988322805685195720671236),(2007,10847144907794593128457),(2008,454916893577846829),(2011,8707894628272793878661),(2012,1139531665762648237),(2013,76472896861219259547877522),(2016,8449455563656138006661),(2017,1144016566443581469),(2019,76775239001092608731848850),(2020,65965413987461547400656257359443705860),(2022,2760969),(2023,1031427131354554541),(2025,9335119974268373672000),(2027,6678482553739794333720),(2028,855787295844245674),(2030,6678527593585029709868),(2031,56523960545025250742829084),(2033,815242252061605928),(2034,54709981492775205646696476),(2035,6973684503757633945628),(2036,7382818883),(2037,1139514622123278364),(2038,9297974257601974780028),(2039,2190737936190730283264697402851334),(2042,7248584771),(2043,963864881210269719),(2046,9335119980317432447020),(2047,8744788135111843749940),(2048,35738288857105),(2049,3557007385),(2050,14499438113597450928132),(2052,12396707466273219805200),(2053,3556933651),(2054,76473007690322831681683508),(2055,3651096199149264257571815629766672),(2056,56826302738939602538954792),(2058,842272647731814548),(2060,815240603197677592),(2066,454903699236519941),(2067,51133398310982),(2070,6678451023594399088668),(2071,76169263440255200909238396),(2073,12818202646),(2074,14647012061240600240134),(2077,102816485245085),(2082,15369543771),(2083,990912328638857367),(2084,8389435443),(2086,47832917041177),(2087,3006729),(2088,851283137400242204),(2089,6973684503756694421532),(2092,16980082784),(2093,58035376132523315877314708),(2096,436896996167753753),(2098,8389435428),(2100,8449455562006669271173),(2102,743134073912107033),(2103,14631403698),(2104,4362280977),(2106,945853785061040164),(2110,1139540462862246045),(2111,47833118367769),(2116,2028404381750012643538557139468292),(2118,120960708714644),(2120,13422567491),(2121,1139522868528611368),(2122,1062975421309206692),(2123,35738087563289),(2124,1139532216390860980),(2125,139104060129460),(2127,68726255214637),(2128,9298185939430254411840),(2131,14698127514),(2132,125355869315179),(2133,981886984153948306),(2135,8744788135112649056320),(2137,76471642491565117270163481),(2139,1139531666500919444),(2140,120960910557388),(2141,8707894651363879460884),(2143,68726255165481),(2144,9999654962),(2147,68725986664477),(2150,549493036850831410),(2152,3557105699),(2153,29139809804293),(2155,139102986444987),(2157,140204712886352),(2160,70125113998057619821199513),(2161,486432743241375781),(2166,59380137795601),(2167,88859811161225495891468322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa0a0c5fd1a29 0x17c4455425b953e 0x99631c82ca84bb 0x1c9a184c29b1931) (w 0x16a42cf435b87a2 0xf4603d903a86c7 0x414481d8b6d0611 0x10122cfc89d10c2)) (q (w 0x11b410b88af0e7e 0x2a94200870f08de 0xe6c1dd81090222 0x112c18b440597da) (w 0xe7c62c8f708cff 0xee46cd8d3f073a 0xd341a1846c8d13 0x11bc3a787928e7f))) (q (q (w 0xa2413a82050e7a 0x290469f9071188e 0x2d362d48d128f27 0x33925f3cc69115d) (w 0x27ec13481050ba2 0x17ca62cc9751302 0x326668d8f3f1a5a 0x1c2c38c869b18b1)) (q (w 0x345673d8c9899cb 0x25d2697c0cf0f31 0x1d6c6d547df8fbe 0x8ae11587429a73) (w 0xfa26a0c9731139 0xb443ae814f029a 0x14ea6a1c77106fe 0xd8416d4d4583d2)))) (q (q (q (w 0x1ba469786e69a9f 0x354e1f788449a5f 0xb626aac3a51c15 0x17ca6abc023005a) (w 0xb0a6b0c7070e12 0x2b1c08e8af30692 0x336a6b3c3990292 0x1d8c7b38a63049a)) (q (w 0x228c404811d097e 0x17944554d69805a 0xfbc6074d6f8be2 0x4140998d40981f) (w 0x17cc3d884c49aeb 0x174c63e862b09b2 0x31543548abf0a9e 0x35ee6ba908c9af3))) (q (q (w 0x191c63e862b0dad 0x16d42a790da9aff 0x364e6ba88b70b16 0x364c3918a050d95) (w 0x29cc3734d938c7e 0x29ce34d86530c9e 0x153c26c84bf0e46 0x132445685850b6a)) (q (w 0x22c424f84cf1af6 0x3c244584d999b26 0x36666ba8d991b26 0x9a41848ad31139) (w 0x1bfc2b686610613 0x35d452f85891ffa 0x364e6c988b11b32 0x3a046948d8f1a91))))) (q (q (q (q (w 0x1b9c2ec834314ae 0x198434d871f1646 0x15842b6854f0612 0x162c2c485b50dfe) (w 0x35ec45688a31012 0x364c45a8d2d1aea 0xc9e19386268613 0x292c01285650229)) (q (w 0x2e9c3b58ad312e6 0x3bc57f88dd1142 0x1c1441b889f0e16 0x136426f84bf00ae) (w 0x15ac4f085b50a9e 0xc2424f84b91dd6 0x22b40ae88a30c7e 0x22d46968d751af6))) (q (q (w 0x35a44b945619b26 0x1b9c1a1905114ae 0x16d42a78b230bba 0x2afc44f849f0b16) (w 0x29d4378870b116e 0x22c43548a670e3e 0x35ec45688a30ac2 0x15866c988b51aea)) (q (w 0x166458b814b0d31 0x128c2c58a370b6a 0x2afc15f8dd7093e 0x28de3158de9097e) (w 0x1d343ad814d1ea9 0x13746c782d500d6 0x292e2a786e70686 0x228c591834314ad)))) (q (q (q (w 0x28dc354854f0dce 0x22b46c988b51aea 0xb8a58bc8091af6 0x21c05b868d058e) (w 0x189a043c5b5143a 0x151c45b84cb047a 0x1be404386cf0dce 0x16d42c5849f157e)) (q (w 0x22c43548a37162e 0x35ec26488ad1012 0x364c45a8d75099e 0x8f654383dc810f) (w 0xb8e0438d751e15 0x18d2184c309010d 0x1c644b98d2d0d5e 0x21fc125889d00c2))) (q (q (w 0x2846da87e307de 0x362407e8101121e 0x2184576823103b2 0x1c2c0778aff1142) (w 0x1c141cb8837113e 0x16f425f805900ae 0x15d477584d909be 0xc2424f84b30972)) (q (w 0x18fc17185b50a9e 0x22d46ba8561010e 0x20246bd88ad1b26 0x12f470240879146) (w 0x21c26785bb0ade 0xe5c5cd40a1893e 0x21c42286390e0a 0x227c1d08b9a85c7)))))) (q (q (q (q (q (w 0x15ac2e782e3114a 0x21144f085a9115a 0x12e44f080a1010e 0x18e46de87e28143) (w 0xeac1dd889c85c7 0x1c141cb80fb0fc6 0x12e4050810505c6 0xeac7ee40a18ad6)) (q (w 0x3dec8018fea85c7 0x16a482385a08613 0x400c44e45618ad6 0x22da346c41b0adf) (w 0x3fda050ceeb0142 0x21fc54d8a8b169a 0x25cc44e83a9155e 0x8f250ec087108a))) (q (q (w 0x242c2c4889d0ada 0x8f251bc105021e 0x69c44e90510272 0x22da557c56d0e06) (w 0x2abc576c8ad1b22 0x1f8c08e8536955f 0x2abc2c48137024a 0x2840438845115a)) (q (w 0x18e47d14aaf916e 0x4dc09287e3162f 0x28455785690b12 0x35041d489f0955f) (w 0x2e6e2c48105162e 0x28722b7c56f10c1 0x29a4450868d146e 0x2a1c3308ffd116a)))) (q (q (q (w 0x1bfc2b6856b0ade 0x202455788611736 0x28404388451146 0x21fc08e822a8adf) (w 0x5244ce816900d2 0x1982115c70b0c7e 0x162437f856d150e 0x22b4115899d020a)) (q (w 0x21144308afd169a 0x22d438580a1010e 0x1982115c56f113e 0x1bfc2b68a87133a) (w 0x1c2c11581390b12 0x15bc44f80a1116a 0x21842b48e208457 0x11245638aa5115a))) (q (q (w 0x211411589bf1142 0x227c1d080a1010e 0x3104450422b8ade 0x20241d388611436) (w 0x1a3604388451146 0x22743468ce51169 0x15bc44f80a10456 0x41fc5cc40a1916e)) (q (w 0x4e479a907c8457 0x22842248aa510c2 0x8ac4568569137e 0x2114050868d113a) (w 0x14540b3422b810e 0x1c9a2b7c21b14a2 0x2114115889f0612 0x7b4306422b810e))))) (q (q (q (q (w 0x52456383098b2e 0x2d343dc88ad0faa 0x1c24323849f0942 0x1c6437a86f10de6) (w 0x28445888a32152 0x8ac45a8087108a 0x17c03285148c1b 0x88408689408d1b)) (q (w 0xe846228a8f07d2 0x18320b4c16b02d2 0x22d405088b10d52 0x29ac44f42218456) (w 0x49c4308fe315fe 0x18361f682cf0272 0x16ec24f858d1af1 0x1c7c50c85890bb2))) (q (q (w 0xfb430680c31412 0x88404384cf1146 0x22d405088b10d52 0xb4456240c38456) (w 0x12843e0873d17c6 0x137c3a5875d0946 0x1a460e837f18c6 0x1b9c1a180c310fe)) (q (w 0x1aa42a78d5f1646 0x28445888a31012 0x8ac45a8087108a 0xd0c3cc40c38442) (w 0x1c2c054422b8dce 0x96401d87e28c1b 0x26a4559807b1d72 0x319c043403b888e)))) (q (q (q (w 0x3df24a0c5b7114e 0x74445384af0952 0x319c09680870b16 0x25040be818301fa) (w 0x3b4207ec231025a 0x21c2c588a709c6 0x8c409689410306 0x3f663380fd0ad2)) (q (w 0x22c45a088090d11 0x21c2c588a7095a 0x21fc4a0812d18ce 0x3f41f7889d07e6) (w 0x22b42b484cc81fb 0xe840ab8a7f158e 0x11e444f887f12f2 0x211401d807b07da))) (q (q (w 0x4e4508844701fa 0xeb425787e28077 0xec4ca8ae30756 0x23c50f403b8272) (w 0x4144482807b088e 0x4e40d383a92076 0x33746ca407b913a 0x21140998ca70b6a)) (q (w 0x21fc2248c01154a 0x22720abcc0306fa 0x202482c81571882 0x29b20abcd0f1146) (w 0x229c2db8dc113c2 0x86c4228d93025a 0x396c430860108de 0x2a0a0abc44902ae))))))) (q (q (q (q (q (q (w 0x22d223cc13307e2 0x55e451815701de 0xe8438c86af136d 0x1f8a254c70b0892) (w 0x400c42244cd8972 0x1b2c3938af11ef6 0x218428385eb0ad6 0x138e0ab889f144e)) (q (w 0x368478d8451062d 0x3dec79346cb92fa 0x138c7fe88b10d96 0x289c43088a31012) (w 0x3a5a271c157113e 0x3dec74f90590ba2 0x227c5138861113a 0x17ac7fe47e382ae))) (q (q (w 0x1b2c42288b11b26 0x138c45387e32006 0x289c43088a31012 0x138e52a8157113e) (w 0x5b23f1c1330b15 0x2416252802f004e 0x2e24a0c56d12c9 0x3e7416d496588d6)) (q (w 0xb04227832c92f3 0x1b3c632432d92be 0x8242288470943b 0x28de2278bf6943f) (w 0x218234ac6970d29 0x228c4048a690c4a 0x138c45a8157113e 0x29562d98b448c4b)))) (q (q (q (w 0x21141ae821b04b5 0x22dc53488611b82 0x22d425688a31012 0x23c430425b89c6) (w 0x1894451880914d2 0x96c047c4e3116a 0x167c22383d084b7 0x229c04780a08b3f)) (q (w 0x189412e408f84b6 0x35d42c5425b811e 0x23c2da84ad04b6 0x229c12e8086955f) (w 0x9760478625155e 0x2024312ca6910c1 0x2abe27188b51146 0x22b4082814902cd))) (q (q (w 0x96c10685450b16 0x12b404785b3108a 0x2ca42c5425b84ba 0x96c43085f500f6) (w 0x55c44f85b3095a 0x167c44e407b811e 0x16a42c2425b834e 0x17d4050425d8ad2)) (q (w 0x189403d88a7011e 0x138c45a88a31012 0xf4405c889c80f7 0x55c44f88a31012) (w 0x145c629408f955e 0x1bc4384871f0c8e 0x11444588a670d52 0x1ec854808f089e))))) (q (q (q (q (w 0x23e1c084e3116a 0x22d403d8adb1161 0x14443de40a189c6 0x299c35487090dde) (w 0x2abc0d388b11146 0x138c45a807b2152 0x22a20abc0a1011e 0x2840ab85d90ba6)) (q (w 0x228c40490a9011e 0x1ee27188b500f6 0x3b4a047c6a91a8d 0x5046c940a19416) (w 0x21844b9810f108a 0x229c03d88a11436 0x1a484483e88283 0xb40478ac902c2))) (q (q (w 0x25cc08483990772 0x55c24f8ed282af 0x47445685690442 0x228c4048087108a) (w 0x22d44538399116e 0x278c44f41578282 0x22840ab85d113f6 0x50445a88b700f6)) (q (w 0x1df43a1887e82af 0x299c46e869b1162 0x55c45188090e32 0x34b41cc83b904d2) (w 0x20da1e8c141116a 0x2bb452d890b0972 0x227c043884500ae 0x1a6404744e38e16)))) (q (q (q (w 0xf4427188b104ea 0xee40ab88091ab6 0x42469681050732 0x22d44b98087108a) (w 0x229c11088a70282 0x14dc1d884cc810f 0x15c2bb87050cc2 0x227c34d86a91162)) (q (w 0x21c2e889fb0e3e 0x22d41cc83b904d2 0x349a043c1570282 0x22b443f88450292) (w 0x151441481418b6e 0x21120abc50b1d5a 0x145c4b680fd0212 0x23c13a870910c2))) (q (q (w 0x55c4588a670e6e 0x228445188090ba2 0x41404384cf00f6 0xeec1dc802d04d2) (w 0x5020abcd2d0732 0x198c65486870b56 0x22c4256850b0cc2 0x55c38f869b0d52)) (q (w 0xeec08283b904d2 0x1c7a0a0c0870732 0x414354808f1d8e 0x4fc328415792e6) (w 0x1fc5da817f13d6 0x16dc1348b2f07e6 0x41408788450772 0x2184043839912e6)))))) (q (q (q (q (q (w 0x22840a088b51436 0x297c455422180f6 0x12b47718973020a 0x21c0a088b50442) (w 0x10cc68e89be810f 0x161a0a0c07b1142 0x6c2110c4af0276 0x228439988230b66)) (q (w 0x8d401d41b180f6 0x228457e886118be 0xee043889d00f6 0x16dc4568ac71089) (w 0x1c2c0d8803b0b56 0x1174411889f0742 0x50445a8733088e 0x21c44e807b1142))) (q (q (w 0x22c405403b916e 0x32cc1a6826f07d2 0x13043d784590e7a 0xaf45ba8bc9158a) (w 0x5061078cbb0117 0x6c665783e107d1 0x1ec4508d6f0185 0xec4538087113a)) (q (w 0x227c20d8c0e87a3 0x228407e886115fe 0x177455e40fd80f6 0x22c4134906487c3) (w 0xf84430825b2076 0x21c44e80fd108a 0xec45383d10a9e 0x26541c682e284b7)))) (q (q (q (w 0x299c4588c9b078a 0x4e403d88a118be 0x3f442283e110c2 0xec45383d10a9e) (w 0x227a07ec087113a 0x3f607e870b04b6 0x229c03d80c31141 0x30e043889d0076)) (q (w 0x83c1b08d530915 0x1a6c30e86ef03fa 0x153c03d88a10866 0x83c554425b8ba2) (w 0x218412d896885c7 0x3f445a80c30c02 0x227401d88a707a2 0xee03d88a1010e))) (q (q (w 0x3203dc2c705e5 0x230c1f4400d8712 0x15a42d485a0810f 0x34642ea860e8187) (w 0x3f63eb820f05c6 0x1bba12dcaeb0f31 0xa1432642f38aa6 0x2c0400e849a8713)) (q (w 0x180465f8a5f0b12 0xf4616382ea878b 0x6644ca83ab1111 0xf1471f8eeb0cb2) (w 0x1804301813915ba 0x29cc33d43c59346 0x298c7b384bf0e86 0xee4134802d04e2))))) (q (q (q (q (w 0x23ac40a854f0776 0x23e21f0c98b110a 0x23d426483e11312 0x133c0d3815d1e42) (w 0x12fc3a143e18736 0x127c47f8de309b2 0x133c47a85bb0b16 0xffa266c1050a9e)) (q (w 0x7b40f386b321c6 0x186c45785bf0bc6 0x1940b281f91552 0x127c26c84df098a) (w 0x13342c685691da6 0x1cf43a087af0f9e 0x444084826904e2 0x23e42a783bb0772))) (q (q (w 0x212c5428d81110a 0x18040d3871307c2 0x234c1cd88eb102a 0x10e421f88bb085a) (w 0xf862d48a2e83cf 0x152c0b0888d0b31 0x23fa266c4d909b6 0x1e2c1f088f51ace)) (q (w 0xeec52081050e7a 0x2a141dc82710506 0x234c1cd88eb102a 0x10e421f88bb085a) (w 0xf8601d89af03ce 0x342c6c08eeb11f1 0x16d4300812d0b16 0x22ec0f383e11096)))) (q (q (q (w 0x10b421f843911a6 0x188a0f3c03b135e 0x287424340d581aa 0x138e5c9888087c3) (w 0x293a2bbc29504c9 0x9a4414459f86f2 0x212c6c090b311f2 0x17561cd898b110a)) (q (w 0x17546e0849f0711 0x234c21f88bb0c02 0x1c8c34d842d0872 0x22ec21688d302ea) (w 0xe2621c8601087e 0x1afc2eaca5f11e5 0x1c8c1c488f9095a 0x10fc45d860102ea))) (q (q (w 0xe26216843911a6 0x23ba301cceb1175 0x79c4d784390712 0xeb444443898076) (w 0x84c2e646258756 0x19642c446518406 0x1894382465987aa 0x363c03546258ad6)) (q (w 0x43c39e84df0e9e 0xeec6ce82710506 0x22ec1cc8ad3165a 0x23ac40a854f0c4a) (w 0x18962b58589093e 0x37c41fb83c30e09 0x36ec6b68885056e 0x16a42da88f51096)))))))) (q (q (q (q (q (q (q (w 0x27842b588ef0c4a 0x1c1412f809e8787 0x189641b870484bf 0x3dfa12fc4c904bd) (w 0x110c12f8a5b0ae2 0x194c32783c30c4a 0xec34d85890972 0x15ac360838910ce)) (q (w 0x1c1212fc6bf11e6 0xe2422183c3907e 0xf2c38244438ad6 0x1b04020864f0886) (w 0x23cc2b5865904be 0x1fea221c7210d7e 0x49c09d83cb1362 0x23cc2b5865904be))) (q (q (w 0x3b4a12fc7210d7e 0x110c12f88bb0732 0x1afc479856b0e42 0x212c0828e0684bf) (w 0x29545788a5f11ea 0x15ac12f84ad0a8a 0x1afc1c488f310ce 0x97e64b86c10e42)) (q (w 0x30d21e5c86b13dd 0xa0c1dc4227844e 0x28d438c8fab0dea 0x17ee2fd8e388887) (w 0x1d72312cbf1108d 0x186a10ec209043a 0x170c30b46598b7e 0x170430b48098b92)))) (q (q (q (w 0x196430e45c78b8e 0x196634a87b88c2f 0x4162411c5a910a9 0x5342e64845884e) (w 0x1ab432348618e82 0x1724740487f8c56 0x5aa2b1c5630dfa 0x172603284dd019a)) (q (w 0x22762478ad1094d 0x227e20e843711cd 0x1c9a450c3a71e85 0x11844f548a39d4a) (w 0x1fca453c4850916 0x22ae4d48fe51e32 0x10dc4318d810075 0x21dc23488a31816))) (q (q (w 0x1c2c5338876915b 0xea456c8ad10f6 0x27a445548b1886e 0x8fc24248ab859e) (w 0x28aa45ac43307de 0xfcc4538a0708be 0x22de3d885cc914f 0x218a4d1c4630821)) (q (w 0x26be2e885dd1b82 0x189a505cd7f0dd1 0x107401d4a1d8a8e 0xd841b98487083b) (w 0x284e509803a9457 0x52415f82c10b35 0xb0625f8aeb1ada 0x26844c886330a29))))) (q (q (q (q (w 0x138430f459b857a 0x398c689899f09c3 0x28be2ec8c5a933f 0x161424f85d11a79) (w 0x17645de4a4f8b0e 0x24e66ad85a31272 0x29a42398b231fdd 0x2abe2d186b106ee)) (q (w 0x27265d1836f1391 0x2034559c3771861 0x231255ec8bb117a 0x2d2c5614add8bca) (w 0x2b8e25f86f10de6 0x346c4cb8e790f81 0xdd46c289350e96 0x18247bb437588da))) (q (q (w 0x29c1a08346926b 0x1d643d1893508ae 0x1c7c37985d90f82 0xd1e6af8d850e32) (w 0xbf23acc23f0911 0x398c31042fd8c62 0x2bae35886e88f47 0xea150c2a10075)) (q (w 0x1b543744aed8d62 0x1aa460e851506d6 0x2bc615e8bbf18e6 0x2c063858be51475) (w 0x270c3848c151151 0x2cbe261849c9387 0x12624e1cd851385 0x2d0600e80130036)))) (q (q (q (w 0x15b42b585310ffd 0x1ffe7048ead0e06 0xeca14cc2990075 0x179c78b4b4581f6) (w 0x13746c684d89697 0x4dc09287ec9733 0xd0e1a186e69737 0x2e8e354854f1646)) (q (w 0xf621a1c3430ddd 0x16225dec3d707aa 0x2cce2b58c3f1666 0xddc74d8ab11081) (w 0x27bc1a283fe9793 0x3ca4512434588a6 0x2fc66968852944b 0xea4e5c9cb0075))) (q (q (w 0x16cc4aa455f8abe 0xabc16684b097ef 0x303e155803a8963 0x305634d86b10cc2) (w 0x30d62f385f71e55 0x394c2118a4313e1 0x316e61a872698a7 0x317e2cc81eb19bd)) (q (w 0x1cd2632c43d18b5 0x7f422386230dd6 0x1bae1bb8a9d12a2 0x36844be8b8f0cfd) (w 0x10ac42c88411092 0x1bac01d86c10882 0x30d439187270d36 0x212c42e87fd109a)))))) (q (q (q (q (q (w 0x10dc675803a8cff 0x12fc1618b108dd7 0x1d3c3c58a49068a 0x2154428849f030a) (w 0x20a452f8a4d0e7a 0x414085884304ba 0x2a14134828304e2 0x1afc79589750776)) (q (w 0xe6c42e86eb10b2 0x10dc42088490076 0x213462d84390842 0x1c8c61a867f0ffa) (w 0x319433fc847186a 0x10cc4a8884a8dd7 0x1bac01d867f18b6 0x19fe42e8733088e))) (q (q (w 0x212a375c9d30075 0x277c01d49d393be 0x292621e803a93bf 0x1aa588c4371c1d) (w 0x136426e84a3018e 0x285c3d88751098a 0x3caa26ec6e70dda 0x26fa5c7c43319ee)) (q (w 0xea5c7cb8f0bd6 0x3cdc08b4c3586e6 0x283262dcd571aaa 0x3c9433088030afe) (w 0xeac7144c658556 0x12e4072880318cf 0x4e43b88589029e 0x176442087b90862)))) (q (q (q (w 0x347c2e885d30bba 0x2164426858d0ad2 0x1be415e863116ea 0x32be5c7885b1342) (w 0x4e42c4890b0479 0x32ce2e885dd1082 0x349434d8c6515d9 0x2bb625686291966)) (q (w 0x15b409384e90b11 0x13a625686f115da 0x2bb62188afd1081 0x32cc330869b1a49) (w 0x284480c81270536 0x2bb431484ad09d2 0x32bc42a876310a2 0x2dd442c87fd109a))) (q (q (w 0x2e3c42d89a10de2 0x155c3a587c689d3 0x1ba428880cf0682 0x12b460a8d250dce) (w 0x33e31487fd099e 0x12fc42a88230b49 0x7a427480cf10a2 0x1be453f83e90ce6)) (q (w 0x216c5ba88591342 0x1892067c2bd171e 0x1c6401d851d1262 0x21642278fcf0e36) (w 0x26845ba8d870de2 0x1ff442684a91092 0x33c1fd884b076a 0x3bc442444e9859e))))) (q (q (q (q (w 0x216c15e8c6f1aa2 0x33c42583fb09d2 0x274c01d40cf859e 0x912274ca8518de) (w 0x12142418a25161a 0x212c42e84210cfe 0x29fc22382cf07f2 0x216427488490732)) (q (w 0x916067884716ea 0xec78f8b051081 0x13a442482451316 0x211c1cc8b7510b2) (w 0x298a122c67f019e 0x18966ab84e99aaa 0x26846ab863314c5 0xaf469383bb01ce))) (q (q (w 0x1ff442688238732 0x213468a80cf108e 0x216c06788470ffa 0x305c66440cf848a) (w 0x26b44a44245991a 0x2dd44d086f914fe 0x51c1b588b690ab 0x18cc02782450982)) (q (w 0x3fa44d086731322 0x91615e8c73158a 0x152c32f904510a5 0x9a42cd803109be) (w 0x18c40a3804706d6 0x1a4646847f0c52 0x9144d08991099e 0xaf46398855059e)))) (q (q (q (w 0x5244c84047819e 0x12c0234245857a 0x91415e89911fd2 0x38240284047819e) (w 0x33e2d685691356 0x281c11483531b45 0x10cc1f784850906 0x33dc59e8f16848b)) (q (w 0x238c21383a91d3e 0x11c12288f90892 0x25246c3844716ea 0x262c01d424596ea) (w 0x1f343a7447f886e 0x32428989790d7a 0x33fc16d86e90dda 0x8c479f88768b37))) (q (q (w 0xd041bf84870b9a 0x2f2c2cd844706c2 0x3fa4023815d08fe 0x1be44c881e90096) (w 0x361c15e89a10c62 0x2dd412288cb0e26 0x262c1be859a8d7b 0x91446586bd11f2)) (q (w 0x2dd4023815d0e26 0x268431886f9057a 0x352c28e8852848b 0x113c38c8d5b0e36) (w 0x26440f4804b1fd2 0x268431886f1057a 0x2dd412289471b0e 0x2d941348bee8d7b))))))) (q (q (q (q (q (q (w 0x232c3e6c4311c9e 0x23e457e882310ee 0x57412289470d7a 0x12c5ba8fe9008e) (w 0x268437882bd1322 0x2222122cd87088e 0x275c6df81331f6e 0x12b44d746bd87de)) (q (w 0x423446387631182 0x1a6c35e8863025a 0x1c6c38c80370ba2 0x1ba235ec71315fa) (w 0x208e34d86c1186a 0x91446788558e4a 0x21547e0881a916f 0x22dc1f789d71b7e))) (q (q (w 0x23f245bc245008e 0x11c35e88b710aa 0xaf44c8804b1fd2 0x1af612289a10de2) (w 0x23040678763118d 0x9a433084ad0b02 0xec4118723196a 0x11c12f8433086e)) (q (w 0x264409f804b1fd2 0x9144d08629057a 0x26f402c8bf290ab 0x33c49e8763124e) (w 0xfbc217803b0266 0x11c42a88cf11fa 0x264409f804b1fd2 0x2342067c245057a)))) (q (q (q (w 0x1ac45d342458862 0x1c4c57e8719006e 0x268437886bd019e 0x166c1a08d42819f) (w 0x25cc6aa83b91316 0x355c3be873d11ba 0x33c4b983b91aaa 0x2dd47f4804702ba)) (q (w 0xaf44c8804b1b0e 0x18c431986f10df2 0x1646a740cf9342 0x25e22cdc1790902) (w 0x13042aa87b50ea6 0x186a35eccff0dda 0x1ecc260461b9d7a 0x1d4e06480670c36))) (q (q (w 0x29e235ec36f0d79 0x135464047538ea6 0x186c0a784c10002 0x1f643ba87850f6a) (w 0x1d4c3b080af0e96 0x1e0414744c1857a 0x11ac10e82d7182e 0x11ae22782bd0982)) (q (w 0x31441dd8d550e81 0x25ca260c965182e 0x1d843ba814f01ce 0x12c15e84c10ea6) (w 0x11aa260c44f03d2 0x11c0ae84c10d7a 0x12c3398b751fd2 0x1be415e899103d2))))) (q (q (q (q (w 0x361c06789a10c66 0x1d046c585cc88d7 0x164c1be8c1705b6 0x33c227846b0296) (w 0x361c02581e90c66 0x26447f489a10ce6 0x1d442e6404b857a 0x2b7c5438586819f)) (q (w 0xea235c3ef0266 0x12fc33944c1972e 0x1af646388c10b27 0x40e37f8d090205) (w 0x32426a80cf12f1 0x113c1be86ed05b6 0x295477940cf809e 0x22ec1558751895a))) (q (q (w 0x308429d82d512ea 0x1abc06481c28557 0xaac37486ed182e 0x1d4461041c391de) (w 0x70c16c82db04d2 0x23e42c9814b11de 0x3fa45ba804b11ea 0x13c4d086330c52)) (q (w 0x19cc4c881e9019e 0xaf4023815d1b0e 0x30f42358ffe819f 0x16e42568a550cc2) (w 0xaae1f787588387 0xaac35e453b9196 0x52c3be853b0386 0x111c5ba804b008e)))) (q (q (q (w 0x33c4d086291fd2 0xec1b082d904d2 0x7a41bf85cd06e6 0xb6c1b58d871322) (w 0xaae15e8673009e 0xa3a0d6c5f50359 0x53c00080e712e6 0x17343ba87830556)) (q (w 0xdcc1bf8a2906d6 0x1be45ba82d905b6 0x7a402789a10c66 0x5746c386731322) (w 0x2532000c047057a 0x27d42da88c707de 0x1bb45c882d50076 0xdfc74842ab89aa))) (q (q (w 0x155c7e689788b73 0x1ba437686af09aa 0x144469246bd8b72 0x121a2abc6e50aae) (w 0x1abc4f28d1b174e 0x355c4fa85570dce 0x18c47f4844700da 0xdcc1b0823f1342)) (q (w 0x1d343a587c705aa 0x12c35e836b0eb6 0x19cc027804702ba 0xaf44c881e90b72) (w 0x39c155406d9b0e 0x1b425f893b029e 0x435e8a290eea 0x1be402781e9019e)))))) (q (q (q (q (q (w 0x2dd44d086731322 0x11c0ae82bd1b0e 0xaf42c940018096 0x23d475589dc80db) (w 0x361a067c03b127a 0x12c11f83611676 0x25d446742ab808e 0xaac21b842f113e)) (q (w 0x155e1b9803b0002 0x23f447c86c1192d 0xdcc16a803b0aae 0x155e5ba800106fa) (w 0x13544bc8fcd2011 0x155c33985b90dda 0x12c023815d057a 0x3d242da8a1089ab))) (q (q (w 0x23f447c843d14de 0x249a2abc8bb11de 0xaac29d84370386 0x52c2e6877d0aae) (w 0x2644314804f03d2 0x11c7f489a10ce6 0xb641348d87088e 0xec1b5837f06c2)) (q (w 0xdcc1be80cf00da 0x2dd415e84d505b6 0x1982000c04b0002 0x25cc13481050ffe) (w 0x1b608184ad0772 0x379439385e71fa5 0xfbc47640cf887a 0x60407b81828387)))) (q (q (q (w 0x7a612f905881ef 0x12c00085af0b49 0x112447f404b808e 0x21040a488728557) (w 0x10f673d8852886f 0x13561d08bb914fd 0x151419a8c8d1251 0xaf42fa8af11292)) (q (w 0x31b229dc149127e 0x346c6968c731cf6 0x135442e853b10fa 0xaf41f48a8f0096) (w 0x30441d08a7f08aa 0x9b427444d58e16 0x29dc4c0897504fa 0xe404244e98742))) (q (q (w 0x162c0bd84e501b6 0x16d42fa812d0c4e 0xe45a388628073 0xe2272c23f0b6a) (w 0x13a427288670466 0xe841f4813f059e 0x164437e403982ba 0x1c128814f0ce2)) (q (w 0x305c3b88787051e 0x32643dc87c105ae 0x34b453e8e7b0dc2 0xe468d8a670e32) (w 0x1c2c60884d502ba 0xaf41f48c6f0096 0x101a01cc3a114ee 0xa3e18a86b30312))))) (q (q (q (q (w 0x29fc2238b590095 0x22d446843158742 0x111c18a82ab129e 0x135601c83a114fe) (w 0x1cd44a7847f1dc1 0x23e223fc4470742 0x9fc23f88fd03d2 0x12c36784d512ea)) (q (w 0xe41d08a7f18de 0x11fe39a82aa83d3 0x1cd44a78a1b10f9 0x111c39982aa89ab) (w 0xe9c0a888d089cb 0x135439a885d129e 0x1b3c01c81e909ca 0xe8453f84470096))) (q (q (w 0x17ac2198a3282a3 0x23440f4c4330e4e 0x2bfc42e894f074e 0x1b3c23f831502a2) (w 0xe8453f84470096 0x135660b880a88ff 0x139624884950ce1 0x1394371854f09a9)) (q (w 0x2a4226ac2bd18e6 0x25243f386c10bde 0x202c0108bbf192a 0x1df4267803b11a2) (w 0xd8419a837304d2 0x186c0b182db05b2 0x21ac3b087d909aa 0x29dc547804b18e6)))) (q (q (q (w 0x21f42728a7f08aa 0xfa40a48ac508fe 0xaf418a885d0742 0x914613433582a2) (w 0x57c0b1898105b6 0x19620b1c2bd03fa 0x1f5c3ea85d901e6 0x52430d861d0c2e)) (q (w 0x253c0b184d501e7 0x2174155887d066a 0x2a3c025847f062a 0x11542238a7707d2) (w 0x13940a883a114fe 0x1f344684163857a 0x111c57f84e910fa 0x57415e84e502a2))) (q (q (w 0xe8453f82ab02c6 0x92c3128ace82a3 0x35cc76e87e71292 0x69c0ae860111ee) (w 0x2f2c01d84390462 0x111c53b87cd11a2 0x29fc155816309ca 0xaf40a8894f0742)) (q (w 0xdc462d81ba848b 0x162416b82fb0ba2 0xf7c53281fd04d2 0x1c0c1d5803b0b36) (w 0x10cc644813313ae 0x2a3c46883ef156e 0xfa409f844714ee 0x29fc155815d09ca))))))))) (q (q (q (q (q (q (q (q (w 0x25220ddc2bd0742 0x9dc13f803b0d22 0x91443e81bb12ea 0x29fc1558151129e) (w 0x1b20a8c1630742 0xc540a8406d8b6e 0x29bc4eb881a82a3 0x6ee1f7842f17d2)) (q (w 0x11ac122c4b9092d 0xbee1f789d71b7e 0xea0d6c1ad0075 0x125c2c3413d827a) (w 0xcc6198803a862b 0x398219ac6870a3d 0xd344f7437183da 0x1fc029434b8696))) (q (q (w 0x2fea22ac2eb05da 0x3acc24b400d801a 0x11fe2b48d131336 0x11fa182c3050075) (w 0x8a44ff447f8b5a 0xf6a05dc3f30176 0x188a114c2a50752 0x2c5206ac0d501d6)) (q (w 0x110a04dc1370136 0x9c40848e87132e 0xe641dc8d5b0776 0x8fc2d7862081d7) (w 0x135650a803a8887 0x264a272c9d10075 0x10bc01d44e98752 0x10ee21d803a885f)))) (q (q (q (w 0xea214c4290075 0xe3c01d4435886a 0xa7614e803a871f 0xea156c2ad0075) (w 0xa5c01d42a98552 0xa7e14f803a852f 0xea211c4230075 0x1b0401d442b8856)) (q (w 0x111618784448a3f 0xea19cc3390075 0x1b1401d43338666 0x155e361803a8a77) (w 0xea04bc0970075 0xc3c185409d813a 0xace18782b28617 0xea1c5c38b0075))) (q (q (w 0xc1c01d44418882 0x26604c803a860f 0x1b32197c32f0075 0xc3c0514593861e) (w 0xe1e1c3803a8147 0xea195c32b0075 0x25401d40938126 0x166e4ea803a812b)) (q (w 0xea2d2ca030075 0x20ec01d45b995f2 0x18a61878c208bdf 0xea318cc950075) (w 0x2c2401d4659995a 0x19ce549803a8ce3 0xea35ec30f12c5 0x384c01d46c19486))))) (q (q (q (q (w 0xd561aa803a8d87 0xea362ce4d0075 0x2ab401d44b7896e 0x1b86729803a8d9b) (w 0xea371ce470075 0x3ac401d40e181c2 0x1d46749803a8e6b 0xea3a9cedb0075)) (q (w 0x3e9401d47599e9a 0x1e167c6803a8eeb 0xea3c3cfcf0075 0x3a8401d46818d02) (w 0x1f1e7c8803a8f67 0xea3e6cf3d0075 0x36401d47d5945a 0xc36186803a81b3))) (q (q (w 0xea039c0730075 0x416c01d483b96f6 0x227e18790a090ab 0xea45aca0d0075) (w 0xc3c1ae48b79296 0x23b661e803a86bb 0xea47bc30f17b1 0x21e401d4931a15e)) (q (w 0xc8e191803a90f3 0xea4a5c30f1369 0xc0401d494d9ae6 0x258e74c803a8603) (w 0xea148c2910075 0x288c01d49659762 0x19de33b803a92f3 0xac2464c8c90075)))) (q (q (q (w 0xc7c01d42b1861e 0x68e0d1803a863f 0xea121c2430075 0x2ddc01d4385870a) (w 0x1b26364803a9323 0xea0d7c1af0075 0x95401d499397d2 0x265e5bf803a84ab)) (q (w 0xe4a4d0cdb30075 0x31ec01d4393861e 0x26be537803a9357 0xea4dacdeb0075) (w 0x1a8c01d407780ee 0x26f65a9803a8d47 0xea4e8cf250075 0x322401d46918d22))) (q (q (w 0x149e293803a93a7 0xea4eaca450075 0x3ee401d49dd9656 0xd601a803a9407) (w 0xf12506d0150075 0x17ec01d43c5861e 0x79e18781e68bf7 0xe22508c30f1ba1)) (q (w 0xc3c61c4389861e 0x28567ff803a861f 0xea068c0d10075 0x2c4401d4a1b98a6) (w 0x33e067803a9447 0xea0e1c1c30075 0x14c42c1403b8376 0xa5c53241bb8a5a)))))) (q (q (q (q (q (w 0x16762ce89b4944b 0x16e2514c2a91989 0x17c478b4a2d93e2 0x290e09990189467) (w 0xeb415483cd1111 0x29163328802879b 0x21dc2f685ff1e2d 0x29e6662870494df)) (q (w 0x2a4600d80131489 0x28a645a8a2907b9 0x108c36489911989 0xaa414b8cc49527) (w 0xaa62f58012852f 0x2552556ca491dc1 0x28a42c44adf92f2 0xa7444a4aed9216))) (q (q (w 0x147c3304af1981e 0x4cc6694af9981e 0x234a57ec49b092e 0x952584c423085e) (w 0x2c363fd88d30752 0xfbc0d78d6b07b1 0x1f82586c8b5161a 0x32146194b1195fa)) (q (w 0x745484b158742 0x1d7e076875e9523 0x270a349c6931d99 0xdbc7a285a3125e) (w 0x387c5b788a8925f 0x356448d883d199e 0x247c70f8d609387 0x2cae652865e923f)))) (q (q (q (w 0xcde5208337123d 0x5160a2810702cd 0x41a414d8e110d79 0x259c47483a9132a) (w 0x2efa353c4310d4e 0x1b32045c08b057a 0x1b3235ec3ad024e 0x265609d89d10e02)) (q (w 0x2d444d88c305b5 0x3e143f34b3b9236 0x4dc09c812511a2 0xa642604b3d820a) (w 0x9ec35b871c8983 0x2d4e4058c4e968f 0x7625acc3a110ad 0x161a5b2c43b013a))) (q (q (w 0x104a1e9c29707a6 0x1ce25b7c8a5107e 0x21925bbc2510c82 0x25ca456c8ad16ba) (w 0x2d7c43e4b7b8c4a 0x53a5cbc6cf16ff 0x24d43ae4bb19586 0x2004239846f0682)) (q (w 0xe040ef821e926b 0xe8460183e708de 0x214a0efc8010892 0x1c344c3421f88a2) (w 0x2ee64a98864930f 0x137a5dfc0af17fd 0x8fc0e14bcb8aa6 0x14b629685928387))))) (q (q (q (q (w 0x2f6602b865f1582 0x21925f4c2a50652 0x2fa42118bef8952 0x219c43488010e26) (w 0x3dcc5dc4bf39156 0xa945f9887b1a02 0x2ee25f9c8671156 0x22ac43d8d01084e)) (q (w 0x20045594bfb90ce 0x2fec4338bff90d2 0x108c4b388649843 0x21dc5fd86a91842) (w 0x2de2455c8ab17e6 0x272443d4bf38ad2 0x2fee4348801084e 0x95c4e48fbb10f5))) (q (q (w 0x210409d8665165e 0x2ad44d48e3d07ae 0x21a440083a917f6 0x199480c43d79772) (w 0x199609981270276 0x22ac42f83d710cd 0x108c077886487af 0x21a41eb89d51a02)) (q (w 0x301443243d790ce 0x108c41848ab90ce 0x4cc1fd4bfb9156 0x213c6e18b1c9843) (w 0x1aa43778c1d1a9a 0x2fec3708877163b 0x9a43f982dd01ca 0x1b2461085b9116a)))) (q (q (q (w 0xb3c1be88ab0846 0x22ae43383d71002 0x2fee50682910cc9 0x2bb2610ce6304b9) (w 0x174426c8c27893e 0x86c60f8aa90eca 0x1c12619cc210a9e 0xf1c093813b165e)) (q (w 0x15a45bc886d1866 0x40041f38873027e 0x41fc622887b1a02 0x219407784490742) (w 0x217c1f8884117f6 0x219c1eb88691156 0x3a941ad83d6878f 0x95c7dd435b90f6))) (q (q (w 0x130c1d5835b07ba 0x2ffc43d84270032 0x219c1e3895310ca 0xabc3e588768033) (w 0xacc662812e84af 0x21da12bc85f04ae 0xa8c1528cc520ea 0x19941ee826904ae)) (q (w 0x21ec21380190752 0xf1c4a9886517fe 0x30b4610401990ce 0x2194224907f10e6) (w 0x16b44394257884e 0x142c26486688567 0x33ac569887704d2 0x14da1adc01910c6))))))) (q (q (q (q (q (q (w 0xb14148835b0ad2 0x21a44008c4086b7 0x10142258c46878f 0xd6c1e3886487af) (w 0xd6e433801910c6 0x21ea202c7750a6d 0xa6443b840520ca 0x6443183c710ca)) (q (w 0x298a202c26910ce 0xe7e011839f02ca 0x101472f898b1e8a 0x21a4400826905ba) (w 0xdf4125801910c6 0x1016433835b10be 0x262c7a2839f05b9 0x2dea1cfc2771cbe))) (q (q (w 0x241c285886d00d2 0x99c15b82db05ae 0xdf4202839f060e 0x217c1e38865075e) (w 0x200412584c306b6 0x219c00c886310d2 0x2a7c5918f9486b7 0x274434d837d1766)) (q (w 0x200453180e50fe6 0x241c13e826d10d2 0x25cc43143c7859e 0x15c1ad83c70032) (w 0xb3c483850b10da 0x219c134801910c6 0x2a2c60d8746878f 0xd244b5440590d2)))) (q (q (q (w 0x4245d98a9f0efa 0xf1c03482db080a 0x21b413e88691002 0xb3c483837d0a16) (w 0x219c134801910c6 0x259c1e18864878f 0x1a6c43d8871198a 0x23243408a590ea6)) (q (w 0xf0e1ad80570652 0x295c2a7893509b9 0x29045d18e8f043a 0x25b43de87b915aa) (w 0x1c7c37987090a2e 0x1aa45338d59011e 0x20c2202c8691002 0x101226ec87b0856))) (q (q (w 0x9a41e1887704ea 0x25cc01683c710be 0xf0e00c886310ce 0xf0c26e8c4110c9) (w 0x6443188691002 0x307c2b743c390ce 0x10ac45143c78436 0x1c144e88cc4880b)) (q (w 0xe5c37a87190d36 0x15c3e3887b0772 0xf0c4ba886506b6 0x310a29bc01910c6) (w 0x21dc00c88630786 0x25d443284dd0a6e 0xf0e00c88630786 0xe5c097856b152d))))) (q (q (q (q (w 0x218c4f6887b0772 0x14dc67588768a6f 0xd342e6453790c6 0x1bbc37481e1019a) (w 0x1d041bb895108e6 0x1a6c52c87f301ca 0x21dc3a1832900ae 0xa0c138828510be)) (q (w 0xf0c29b826904ee 0x200400c886306b6 0x341a00cc86710d2 0x1b442a385bd1756) (w 0x1ba437788710daa 0x21a4400869b0d7e 0x217c868839e819b 0x2c8c1adc86d066a))) (q (q (w 0x21ec0668f0f1792 0x78443488011862 0xddc23981fd12a2 0x1bf21cfc01910ce) (w 0x20242e386670732 0x18fc19a886d1732 0xf0c596885e8787 0x1b7c10e8c770f52)) (q (w 0x78400c88010daa 0x1acc4a8837708e6 0x3a3c5e4839f0d42 0x153c1ad439f90ce) (w 0xddc00c88691002 0x1bb21adc8671792 0x219c1bb835b073e 0x78443d80cd1e1e)))) (q (q (q (w 0x25442398c3103fa 0x64434880106ee 0x4740ef40cd90ce 0x14466888731e36) (w 0x211452a886510da 0x644338ee310e2 0x77e066886310fa 0x409c3de85111df5)) (q (w 0x77c5ff887a83c3 0x394443341df90ce 0x33443181331082 0xcb428a435b83be) (w 0x59c436805f00ca 0x217c10d826502da 0xd6c420824b0536 0x21a408281330cca))) (q (q (w 0x33443181df0032 0xea45dc405f90ce 0x26cc43d825707ba 0x1964348801054a) (w 0x1a4031834d16a5 0xaf467a87d118ea 0x19442f836f0096 0x6443488010436)) (q (w 0x219c066886303be 0x2acc43d406580be 0xea413483dd084e 0x31bc15e886505ae) (w 0x64434880106de 0x17c43380cd10c6 0xfc41148bb883bf 0x19442081df10be)))))) (q (q (q (q (q (w 0x219c066886300be 0x1fcc38089d080bf 0x16943c2851f0d7a 0x2194254887b1a02) (w 0x219c43488010dc2 0x3be43e6406580be 0x25c19c40cd90f6 0x67405f801b0346)) (q (w 0x10442098305033e 0x1c0436c40978762 0x77e3f989d1033f 0x1b041508019012e) (w 0x12e45b7409780be 0x21c42e8856b0b12 0x25c34d85570e3e 0x2e443e84470d82))) (q (q (w 0x3104432805f019a 0x219c032886310d2 0x2b8c43940979002 0x193c436883f189a) (w 0x15ac2c488290972 0x1c6438f88710ba2 0x336150869b0aae 0x3a5457181e10e35)) (q (w 0x8a643688691ea2 0x16a42d6882f1081 0x64434822910e6 0x8a4439425790ce) (w 0x127c12b85850ad2 0xa8416788290142 0x21ec0668d2d0732 0x219404b80b90856)))) (q (q (q (w 0x19443188691882 0x64433805f1002 0xa340038114819b 0x11cc3b58783042e) (w 0x1abc29f8d6110a6 0x174438d871f0e12 0x11440168d2d019a 0x2e41dd8ad310f6)) (q (w 0x310443280970856 0x644348801065a 0xb3c02f88670c7e 0x19603288630732) (w 0x9f43128c690a29 0x2e4693844f04da 0x25e4b98ad3057a 0x9b45f58bed17cd))) (q (q (w 0x1662066c97504fa 0x200404b42179ea2 0x19442f801910d2 0x544432409790ce) (w 0x217c04b88630dc2 0x19602f801900ca 0x25e404bc3ab1361 0x218a114c13b0cca)) (q (w 0x217c15082291302 0x41402f801902a2 0x192114c86700ca 0xba42b942579652) (w 0x4cc332878709aa 0x8a4432825710c6 0x8a6032805f10ce 0x19944b38b1710c9))))) (q (q (q (q (w 0x15ac34d806510ce 0x147c43d855710e2 0x218a12bc05f0452 0x147c43d8257038a) (w 0x19408282290d36 0x41241dd405f80be 0x1374032c05f10ee 0x716082898110ca)) (q (w 0x2004620840510c9 0x218c43d886710d2 0x162c2d488728453 0x27cc344849f1d02) (w 0x16fc2e086fd076e 0x2004384871b0ba2 0x17c43b80190c56 0x1aa443b425780ca))) (q (q (w 0x1ef2132c22900be 0x994323871f0a2e 0x64315886904ae 0x218c1148d59038a) (w 0x21ca12bc05f10ee 0x162c26785ad042e 0x127c56a86f301ce 0x1ddc3238719026a)) (q (w 0x18ac43488010c92 0x21dc6ac80650032 0x20ac344406580be 0x174403287150152) (w 0x210470f8d5b123e 0x21a402f8877066e 0x8a412b8adb1002 0x17c43b8863038a)))) (q (q (q (w 0x200432c8bee80cb 0x2a6032886710d2 0x1943898c011061 0xb3c06081c8838b) (w 0x1b041fd8447104e 0x2104332824b10fa 0x9a443280a90b72 0x21a44008a5312ce)) (q (w 0xed402f88770032 0x275443381c510f6 0x17c43b86a900ca 0x2a4a054c1c510f6) (w 0x2ba443241c98ad6 0x71443d80a90846 0x19602f887700ca 0x191c14382731a61))) (q (q (w 0x3c435680a98c92 0x20044398e810b2e 0x1bf42df84f700ca 0x6402f88770c56) (w 0x192078c5c10b86 0x1420e2c86717fe 0x85e66885a9133e 0x3ec443685ab1db1)) (q (w 0x3c42b48705042e 0x174431586fd072e 0x1942e085c30b7a 0x17c43b88670032) (w 0x21da078c1c510f6 0x716032805f0d5a 0x1eac3e78d850bc5 0x8a628b84a515aa)))))))) (q (q (q (q (q (q (w 0x3ec43248647050e 0x64315886710d2 0x95e032805f10ee 0x1d0434b8565190d) (w 0x178443987cf0cda 0x145c1148b4d0f7a 0x191c3bb8273093e 0x18ac43488010c92)) (q (w 0x19402f88770032 0x3c40e282570ba2 0x8a61f88d2281e3 0x9a408e88410b6a) (w 0x2e4c324886310be 0x127c31581c516a2 0x3344439806510fe 0x21dc00c84cf00a2))) (q (q (w 0x41fc420411d80be 0x109c2c588650266 0x21b4431849f0b66 0x4744398b510c8e) (w 0x398c82c8217038a 0x18ac4338a2110f6 0x19402f88770032 0xf1c420411d81e2)) (q (w 0x21a42c581050266 0x127c3248273050e 0x2d44431862b0c8e 0x17c43b8019023a) (w 0x2a9a10bc86700ca 0x5ac30e850f0192 0x16dc42084370436 0x191c5c980f1042e)))) (q (q (q (w 0x21b43158649050e 0x17c43b80191f62 0x2e1408e886700ca 0x127c0328fb110da) (w 0x18ac433811d0c8e 0x6602f88770032 0x1864287860715a9 0x16dc11440c98c3a)) (q (w 0x288477c8018823b 0x17c43b806501e2 0x2a1a00cc87d038a 0x49c816405f8ada) (w 0x9a4585885e80cb 0x3ac5698b2d1082 0x11aa078c8691002 0x12b42db813313fa))) (q (q (w 0x1c641a38d5c838b 0x218c0e288410d62 0x21a400c846901e2 0x3d4452b40f194fa) (w 0x153c1a186e71732 0x1c7c51a85d90f56 0x21a4078886d0d62 0x2d5a078cd5b0c7e)) (q (w 0x259c432845d0a9e 0x17442a2886d0032 0x3c4439871f10fa 0x20b456f40f18d62) (w 0xa642608307083a 0x4844c087f310ca 0x16dc25681050262 0x71600c81c510c6))))) (q (q (q (q (w 0x13042ab89d10a09 0x85e2b5856d0c0a 0x16dc0e28cd30b16 0x40e25687130206) (w 0x7162c38ca9042d 0xab402284e7096d 0x104c0ce85ee842f 0x219420e8b3f0672)) (q (w 0x1b320cec01913f6 0x217c0ce8863174e 0x19843a987010d0e 0x155c25584ad0032) (w 0x8a621b8d26833b 0xa84607885f10c6 0x12ac10b87f3033a 0x174408185570a66))) (q (q (w 0x1c4c25681c50b56 0x279c3808df6833b 0x1074114887d10be 0x12b400c89fb10ca) (w 0x26543f942178e52 0x85c4318ba70d7a 0x18142e58e010032 0x16ac2e88103033a)) (q (w 0x67638984ad038a 0x67414c8b330981 0x21c20cec0f1095a 0x13043f989d10aae) (w 0x71637f856b0ada 0x67c44b822910bd 0xfc285887d08ba 0x151425685890032)))) (q (q (q (w 0x67c6de87f2833f 0x218c4b38865083a 0x1a6c081801900ca 0x7142c4855710e2) (w 0x1b5443a4217895a 0x415e81e307d6 0x217c5e1843702c6 0x18e414c82cb0a16)) (q (w 0x16244398105042e 0x6423488010a8a 0x12b40e281031082 0x77a000c69b1662) (w 0x107422e86c101f2 0x1ca4432887d0032 0x58e0ce80f10002 0x6766078c3f00c9))) (q (q (w 0x58e2e889fb02c5 0x217c3f98b3f01f1 0x1ca43318687033e 0x12b462c88650b12) (w 0x3164432841d16ce 0x4140ce88630056 0x71400081630b12 0x3c400c84ad0206)) (q (w 0x29fc6a282d68003 0xe6409782bd1a4e 0x3314015c9751002 0x218c4ba88650762) (w 0xa6415687f3181e 0x9a407882a110be 0x2f045938c128207 0x30ac2a8416390d2)))))) (q (q (q (w 0x67615e88c300ae 0xb6c4f7834108ad 0x58c3be879f033a 0x21a440090d318c6) (w 0x58e034801908d2 0x58c08481431515 0x40c000886d1082 0xe3c199416387fa)) (q (w 0x107418383af103a 0x32a43b182b2833b 0x274425c813100ae 0x33320cfc8691002) (w 0x9f41368763057a 0x3941d8802b025e 0xe640cf87f3198a 0x6740ae88691002))) (q (q (w 0x21b4078801902c6 0x3b32015c1030002 0x1e540748c9d05fe 0x153c281896d0c6a) (w 0x43440168a2f0d3e 0x25d44b3839b1ab6 0xac43289810e16 0x3c431f88691002)) (w 0x2372015c00110da 0x3a414686930f06 0xb44b3870b000e 0x1d3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8449514095054372479004),(5,14942159955973048942596),(6,1139516821147558041),(9,14631403653),(10,1148524020402397338),(11,16980476109),(12,12886179868),(13,14631403667),(14,14631403683),(15,118761215754336),(21,584376915301819581553311031324),(25,3726571090403085459461),(26,1144020420774830124),(27,9298023757608678400028),(28,563006584713076777),(29,9298028307393767505964),(35,83570266529833),(36,11274821639),(37,7382818857),(38,6913015815),(40,13423403111),(41,128108407095399),(42,14362927207),(43,15369789542),(45,22542404427781),(47,125908242833573),(50,815240603466113052),(53,9740061028098951421956),(54,1031434825854525490),(55,9740205152083120300036),(57,59243600827226212229226540),(59,7416352312289861345324),(61,574464933872088024874136838246),(64,1031434827733975136),(65,900803498022609028),(66,900812294115631236),(67,163423198271183513280208568324),(68,3984699404446899347473),(69,255046176642897882153729859590),(71,8389435460),(73,79724056453164),(74,86321394720812),(75,125908175724707),(76,86321126219820),(77,923341288442667141),(78,112710479093804),(79,1044959371652808806),(80,71335072956948561449623602),(81,918820095353978925),(84,267425577478491560369063084038),(85,1031423831812808851),(86,8412706208291262922952),(87,1823983139865886726),(88,71939646574190231227277348),(90,17047134377),(91,1071980969417031782),(92,297273313695539206),(93,65289927228429318027944084),(94,846779546229547167),(95,11678236816),(97,14429634656),(98,68917110547183968076472422),(100,2150175606163202337614146297921540),(101,56631426015279),(102,19949674366112481449025542),(103,9334917291937733541932),(104,5132016664599325312375995459837996),(106,990901879922860128),(108,70124486700667224745820204),(111,120960775757920),(112,102815277228076),(116,170157800777973700653107694991277528621075),(117,37782510828574176847273990),(119,68723906453563),(120,8449311416026831101980),(121,20771439021789864422490524680926208023),(123,7969822190145161552008),(124,855787295843983507),(126,119687235197548290090704921),(129,8449351965467787141148),(140,212947752272915700109789044752),(142,7416473922675349422233),(143,828761848245592211),(145,76775239023612806093512861),(148,125357748953229),(151,125908175700070),(154,119989614136321549866778630),(158,869297544768987180),(160,17115859209287122865463229162692222982),(162,391830761713639443),(167,10256777042040805589010),(168,6912696361),(171,118755645235253),(172,117658348617879),(173,117658348609682),(180,15952074746926989682207272339933036550),(183,10805764245),(184,95668720124007),(186,9999704117),(196,2150123604822501335320604474130436),(197,118757994004561),(199,3431225015844542259208),(200,8117540271117053362312),(206,8707732500334335254572),(209,97318121750572),(213,11476983911),(214,972880334386102316),(215,7121289988697903636524),(216,423386196278976534),(218,55531780022313),(219,1139499775965560897),(221,130306625126605),(225,9408708771836024586284),(227,6936818032816577216659),(228,950362337860534316),(229,68916889231294379242709088),(230,563008784206323785),(238,549474892626935839),(240,262472305979657620393237692444),(242,20272937941218944191049868701333684247),(243,1139497022286987309),(244,139654956851381),(249,88521357598816),(252,56630217924653),(264,139102918320149),(270,14462684238689358585862),(271,2150158270166174269052187941404678),(272,972892981723308165),(275,95668317429856),(277,2190698326945287159563953180377094),(278,106113677910112),(281,88521223381088),(283,88521223315552),(284,106113677893728),(286,69218788545712873377267858),(287,106113677860960),(288,106113677795424),(289,1144053408204038188),(290,125907303153810),(291,7084274890716363227233),(292,68724644487197),(297,3726467505962992566307),(298,6936791021114149085228),(301,132041688990712804572813642188810321338374),(302,120960708673632),(303,1139536612692566080),(304,14094229667),(309,16949563708186773108130061673681698820),(316,163420478003621937428312424452),(327,1360493837835955270079763040977488186601160708),(328,842266049990410284),(331,116010624786476),(332,125905155678252),(334,99517145063468),(335,92919806599212),(336,125905424130092),(339,71335072956933717909209234),(340,139103053643909),(341,139650862145595),(342,125905155432492),(344,8043699249428670226477),(346,1026919682362613907),(352,31133418915280305086734342),(353,10847144907794660253730),(354,92919941062758),(355,96218610196582),(356,864790091280154665),(358,128108474212454),(368,144131132672335880),(369,436899746289000473),(371,5839020057),(376,128106594902118),(377,59378527240209),(381,8449581669393976696985),(382,58830784782381),(384,58337681405929564040003628),(385,108310284771364),(386,102816082649132),(387,102815814148140),(388,105784551396514005743296534),(389,102266259726381),(390,70126146907631659112349740),(391,130307430506541),(393,434183),(394,7969939284834649260164),(395,250083837167232510801697964038),(396,163421989087104979668874362884),(397,8449514108800147292262),(399,869299193835233324),(401,547231461933678803154887548972),(402,65964988037048598108664762930160517124),(403,66498889973052343808327776),(404,128108473950310),(405,97317853175852),(406,6912745519),(407,130303202009132),(408,6936768498718703976492),(409,8707709976289287110700),(410,1031434826929086567),(411,37782658542145502334623750),(412,8707709976288884260908),(417,7248412719),(418,32439150174234),(421,7449518127),(424,13503516619794991620135),(425,131403519107230),(426,99516742344748),(427,6936818042712450351248),(428,16040419431),(430,9408974477611063681049),(431,118211594494054),(433,118211594469472),(434,19949674366112481717460998),(440,6375776287),(442,20771134708888993592325073727645745158),(450,8080529691030267863084),(451,106114751782956),(452,139098757529645),(453,106114751733804),(454,69217607845987619947126906),(455,106114751537196),(457,97318054649901),(458,4612122903329598840857),(467,32439150026777),(479,11953940561512599298098),(482,9335083928977941962797),(485,14610087047895588143110),(486,8117382642382121746476),(488,55617081744409742328004710),(489,7969876247086464540716),(490,105564190449728),(491,137485043685527081976781372333863855079430),(496,8818412966427470594156),(511,34088820228122),(512,302077319260012413655057637382),(516,4501271293853754974231),(518,972892981387534483),(524,131407277514854),(526,106115557187628),(529,103916399665196),(532,103916399468588),(533,139100906020908),(535,106115557138476),(538,106115556941868),(541,103915996815404),(542,2535563670948053422340648596537350),(544,139100905775148),(545,990910128474759264),(546,9298010295745849294893),(554,564556274995850791849297125479),(556,118779397026600764638806020),(557,869297544769118365),(563,105565935583377),(572,905323042246492313),(575,120960708788377),(582,89070240825411),(587,108312768168068),(588,109412279795844),(589,116009349562500),(590,124805442584708),(594,1459208065542299652),(595,1459221259950268420),(596,562986241667588102),(600,8449626709787826757734),(605,1026932878649892996),(608,1031444174589943852),(609,15235047526),(610,179227241136199),(611,121504424476780),(612,14362935495),(613,140203772993638),(614,17614035694546057457721433262540242948),(616,3579082731498989232197),(624,8117540280465989607520),(625,54407860475112470654386221),(626,139103590326316),(628,842272647127736468),(630,68310433586670167298441264),(631,1017934476763349170),(632,837725059920863261),(633,55531981414441),(634,1067474071724490848),(637,990910678230573152),(638,21762362033678585266511876),(641,1824016129241743426),(642,112710814679172),(644,120407396073604),(645,125907571605606),(650,19948973277232295430979588),(653,454905896783683620),(655,139104127590444),(657,17047437516),(659,842272647126810645),(660,115460667629670),(661,8412688190593211465860),(662,138554371514413),(666,139101174407264),(668,31133492715769044853112836),(669,139104127393836),(670,1783494179163750429),(671,309517956370640773950334025734),(672,114912656949392),(673,8781668110260619231334),(683,130307497500716),(684,114912724066400),(685,114912455172192),(686,114912656949345),(687,1139511872942530604),(688,990912328974401632),(689,3800470681981268074546),(691,139102919524548),(696,124259243827347),(699,125907571646627),(713,138554371571757),(714,1393944955634237999951901235275096629882961924),(717,7121258456904314716204),(718,544750443698973219149466198060),(719,59380137828369),(721,4362461229),(722,1139510222467006508),(724,14564384864),(727,119311441272928),(728,7969961824274672197734),(729,14564270176),(730,14563876960),(732,842272647127662636),(733,977398780306587745),(740,328801257382920209),(742,1783450743219552262),(746,9334971343386042335296),(754,14832853088),(755,139103053766752),(756,1144040213863538790),(759,106114751643692),(760,14832738400),(761,1783483732595408962),(762,14832345184),(763,139103053652064),(764,121509793472608),(765,1139536610342993964),(769,864790091280154669),(773,8032096675049588280127517135863814),(774,309515538777287487471737020422),(775,1576312102422495262),(776,120959769190533),(777,8560307172579944448102),(779,53332421509152),(781,12913157748044910034974),(783,120960776274016),(784,120960775880800),(785,120960239009888),(786,163420478077426933619755229190),(787,990910679237263456),(788,105556404969513),(792,815241703044833324),(794,1360489753783627899612408929167579705587580932),(795,1062977070777794662),(797,140200685985894),(798,15301369892),(800,30529029805961730265759748),(802,328798509677707289),(808,14610258180832802086918),(810,1139538814198841509),(812,842272647127703596),(818,99516675170369),(820,1031433177661751398),(821,28110181947953809681596420),(822,495452590436966473),(824,9334921800491069677612),(825,125907840032812),(826,69217792367483099657945190),(827,1031432078149599276),(828,8560307172579944472678),(829,1031432078150107238),(830,105784551396514005743026198),(831,139098422247448),(832,1139536611148349484),(833,990910679707197542),(834,1139538264443166822),(836,454903148340084742),(837,8449514118697630974054),(838,22065331385368988333826057),(840,1144053408942530604),(842,61030076661810),(844,262473817026188621641226010630),(849,139098757791788),(851,628942758081404567473500282925),(862,1031427680908763180),(864,855787295844098092),(865,76774906955182486582362156),(866,1067479020399255596),(868,102816484991020),(869,3726539576202420789254),(870,8449455562006669197356),(873,18444864046566870888793636277804122116),(875,1648378493627318318),(877,16040583271),(878,68915856024422285364953133),(880,1031427131152957484),(881,869294245227429932),(885,1139536614571647020),(893,1139516821147656345),(904,14905527725538191032378),(910,563009333827960868),(916,129757741654118),(918,139104060145760),(922,76472970778815888511705132),(923,563005483590893597),(924,2028404381750012634529708617285636),(925,1751958535203815490),(926,14499438098204019703812),(927,7449616431),(928,14647012050793696116740),(929,1062975417483559014),(930,1806001730732261442),(931,19948788832309556472315908),(932,15089733908562725355524),(933,1841997538375368710),(936,16979828780),(937,1044961021389996076),(938,7969862727489610219665),(939,3285261),(940,1139536612960788524),(941,1751925545827958790),(942,1765436344710070278),(943,1801489334743490581),(944,1805968741356404742),(946,3763523139640452431888),(948,37782658429555511650361350),(949,3252501),(951,3186967),(953,3252503),(955,486445391383642117),(957,3350811),(960,3219749),(963,1031427131354554412),(964,3186983),(966,3252519),(968,436878302859436054),(969,17946626644749648434348060606965424134),(971,3350827),(972,158471136067117589551607054342),(974,3350833),(976,5977434210898090623004),(977,139102717739104),(978,89070240825351),(981,3252549),(984,3252551),(985,1139540462862295084),(987,1031443076017758341),(988,1769972933713297474),(989,68726255099945),(990,32040076413534073833144348),(991,15053020601789300105250),(992,1837526928123854914),(993,34636696854548),(995,139103590375468),(996,14499699355916580896826),(997,6778363945),(998,1139536614571597868),(1000,216197523877076997),(1002,69219120713223480712249388),(1005,1139536613565079654),(1007,119988322832711193075064838),(1008,900808995714924616),(1009,990910678432129177),(1010,756693807639068712),(1011,139648849559684),(1014,1026909785281298532),(1017,729668911339962396),(1018,2535541388632694724605089060954128),(1019,963859390498111574),(1020,810737003167514676),(1021,864780198695960640),(1023,1067479020265349268),(1025,729666712316706840),(1027,180759194672080791679833112580),(1029,17115270942644244018567956863463243780),(1031,68726725287965),(1033,37782916656943798457442310),(1035,2535563673064669820937465579765785),(1037,1134996176338190460),(1038,7121289991998116544656),(1039,1351733),(1041,1139541013221457961),(1042,1139531115401748516),(1044,8449599688189257482388),(1045,982961267451935292378220634118),(1048,103364563009564),(1050,68726054076475),(1051,990894734372405380),(1053,5111630262893700981303894502055980),(1055,120409074065540),(1063,68726255484964),(1065,262470491963644309505084358662),(1066,58035376132523314467995692),(1067,19949563645109044401799172),(1072,1764733057506782404837633412874244),(1077,1783460091014545414),(1079,255045269210492248906430283780),(1080,119860458913820),(1082,19345137664821423367127046),(1084,66499000599488434212601900),(1092,990880988396667012),(1094,32039744327097051387052036),(1095,119860459012136),(1097,309514328707733709825612316678),(1102,3911160153072286081028),(1103,9298185939430253527085),(1104,1026922973178863641),(1105,16980082716),(1106,986391133604241540),(1107,1148524020469407897),(1108,262472608100382516163746594822),(1110,125357278855196),(1111,1338770269389075937576639440928772),(1112,139101174472748),(1113,97867407704196),(1114,846776246687924268),(1115,842272647127654444),(1119,8449581664445704470676),(1121,19948788832312304915841028),(1122,119860459110452),(1124,1062975417483051052),(1126,7416487432919978786868),(1131,837758600931737658),(1133,7674714822310257369228),(1134,14610384323408709820482),(1136,76471494881641461646311452),(1138,1134999469033889832),(1142,1067479020399124524),(1144,309512213456488770397886726150),(1145,119860459208768),(1147,58031132854396478210514969),(1149,237704134358433848958984093720),(1153,4161183766),(1154,11953832472922518978585),(1157,120959433859220),(1158,7248273455),(1159,55616491372029392790372488),(1161,37782658402526765919739910),(1162,106114550341789),(1164,102815008759955),(1166,1026913082406707240),(1167,1783494178694242370),(1169,19949157798725024617799689),(1173,14610114065644726231046),(1174,1360482944812509530284580905701204096400359430),(1175,37782510828580773917171718),(1176,8744788135112648163372),(1177,138553096503420),(1179,14094319715),(1180,4612122903879489003526),(1184,116010624819365),(1185,139103523274797),(1186,2535524052635556007099489067450374),(1189,138554371711021),(1190,8117414157133615767596),(1192,4362584109),(1193,4362559533),(1194,1031445275444134089),(1195,436899197472735261),(1196,53331481591837),(1197,17114341520),(1198,53332152950815),(1199,6913015855),(1200,47834259308569),(1201,139102986395692),(1202,846777897163448364),(1203,8389492795),(1204,139104060186805),(1205,14610114065644726198278),(1206,262470491963644302907209203716),(1207,56826192044973149841989640),(1208,842257802781163667),(1209,434196),(1210,3959857188),(1211,4362330137),(1212,8449559135450303594540),(1213,124259512311955),(1214,30527812208255180518694918),(1215,53330676531229),(1216,3959857172),(1217,55528894382121),(1218,31132275104545097275015172),(1219,481940690969255986),(1220,55528894382125),(1221,29140413947945),(1222,563003286043754525),(1223,846776247090708633),(1224,8043627195683594068012),(1225,6936804533562298638380),(1226,8707894630471817011244),(1227,139100771057708),(1228,8560118009301033877541),(1229,120960775823507),(1230,15905824890),(1232,54710461135147118309310508),(1233,9408686257138100986026),(1234,35737349365785),(1235,10403119255),(1236,103366442524819),(1237,1144053408942432300),(1238,2089023),(1239,846776246687965228),(1241,37782510828580773917040646),(1242,66498963701480193887723564),(1243,309507981847180732473360662534),(1244,139650862653469),(1245,833265447134036008),(1246,66498041337254910645903404),(1247,139102986444981),(1248,8412440461270913384512),(1249,76771401686464274700443689),(1250,97318457319579),(1251,833258850064269364),(1252,4611983291739942494214),(1253,1139536614571606060),(1254,163425918354255128197714804740),(1255,7416419864085382979720),(1256,1062975421308510252),(1257,9371792767341615587372),(1258,6936804533562499235868),(1259,869298094323474579),(1260,846777897163366547),(1261,86321931223109),(1262,7121285486749086908460),(1263,139103590424620),(1264,120960977666196),(1265,17114341563),(1266,262470491963644311155090112518),(1268,846777897163497635),(1269,106114751733918),(1271,4161183782),(1272,99517749018773),(1273,56631627382820),(1274,3557064724),(1275,1044961022799585444),(1276,8412580045369423429668),(1277,8389361723),(1279,534855083523274103454310801556),(1280,855786745685557292),(1281,1139531665762648108),(1282,16980222149),(1283,106114550341785),(1284,950360688593019028),(1285,13503503106245048795182),(1286,842272647463206956),(1287,29318886388635601662541830),(1288,77076031609960165746712621),(1289,139102986444844),(1290,8744788135111842758700),(1291,1783485382601162818),(1292,990910679371653282),(1293,8449464572504660394028),(1294,990910676015513681),(1295,53330676416543),(1297,1139516818797723672),(1298,887308643468460076),(1299,16980074653),(1300,7785372775353125339180),(1301,7121298999196162334761),(1302,6899897532967468417068),(1303,68727664812109),(1304,9999654948),(1305,1026942225705893984),(1307,61027257827375),(1308,139102986403949),(1309,2535563673063673692252786527436806),(1310,29016617963676006952960024),(1311,8389361715),(1312,3556974611),(1313,99516675170328),(1314,729666712316706881),(1315,4611983291740143853596),(1316,139100905971756),(1317,17946545552251550810861520055699554308),(1318,16980336794),(1319,7969939277136524050533),(1320,59380137992209),(1321,59380540940324),(1322,125908779868256),(1323,37783027526586366589157422),(1324,1044961022799323269),(1325,15168364722),(1326,8449626709787021615250),(1327,139102919360660),(1328,1031445275444134093),(1329,163418362088262686699541282820),(1330,108312969625746),(1331,8389607525),(1332,562986241667342342),(1333,869297544769216676),(1334,14631379141),(1335,125359157444636),(1336,4611983291739942494236),(1337,8744788124117867741264),(1338,68726725320740),(1339,409607),(1340,124256760643716),(1341,139652338229271),(1342,8389091373),(1344,8560320698774204096645),(1345,7416419872882147139732),(1346,32439150157865),(1347,1031440325292630162),(1348,67627213692964),(1349,328785314464317460),(1350,12483649703),(1351,3959808041),(1352,119860458881089),(1354,770182610449481754),(1356,328785314934104084),(1357,3578997135614385790996),(1358,4362444832),(1359,4362412064),(1360,56631627194404),(1361,1139514621720789050),(1362,35738288889881),(1363,22972247214594934089785348),(1364,53332488560672),(1365,1139536063003795501),(1366,139654956752940),(1367,309507075152816012153684426758),(1368,53330676416541),(1369,562986241667473414),(1370,846777897163571353),(1371,1139516820744978585),(1372,60480052568134),(1373,53330676391965),(1374,864790092890669101),(1375,68726255534148),(1376,1062977070777532518),(1377,463924643527991334),(1378,2550341651),(1379,47832916967449),(1380,53331213451272),(1381,436889300593090585),(1382,833265441161150488),(1383,55528894308372),(1384,1463728159052103746),(1385,434212),(1386,32039854976034099578814468),(1387,9335119975916029411356),(1388,14430052454),(1389,8389435484),(1390,995407679915294772),(1392,17047462045),(1394,4362559520),(1395,563005482315522054),(1396,8389435451),(1397,68726859104301),(1398,8117450201325408256044),(1399,29140413816857),(1400,815242248974598184),(1401,3557081110),(1402,9334921797192333426836),(1403,454892702644117512),(1404,9335083949869669720108),(1405,7121289988698977632404),(1406,7416406358234504511620),(1407,68725986779165),(1408,2535563673063636789755240226357254),(1409,9335083937775377088659),(1410,53330676359197),(1411,995381289220677764),(1412,851279839670779948),(1413,1031434826929176729),(1414,465520164310010844900844060716),(1415,47830433693704),(1416,6678451021944930205768),(1417,14351864145614343290884),(1418,53332488445983),(1419,125908175773859),(1420,66497819976327676002730131),(1421,139101107355712),(1422,309515536969362436564698865670),(1423,7969961829221131354137),(1424,68725651185684),(1425,59380138057776),(1426,8389361709),(1428,1220661),(1429,574473397570495088676520214692),(1430,3557138473),(1432,14832083052),(1434,6778429481),(1435,9371977414926336999468),(1436,58337607564838596356784136),(1437,628928245621333290580527087620),(1438,139648514039849),(1440,14631403719),(1441,17047461984),(1442,837768498751226005),(1443,563005484932898857),(1444,60479649423377),(1445,9335079443521799487584),(1446,120960709066848),(1447,851279839670779932),(1450,16040960080),(1452,19949563685641441048133636),(1453,564556274995850791849297059943),(1454,106115422715932),(1455,140203706032315),(1456,124258908168355),(1457,68726255165485),(1458,66498484059114329546588204),(1460,864793391425880128),(1461,2150187987981889525463080228667396),(1462,855787295844049043),(1464,59380406312996),(1465,95668317438089),(1466,60480052568105),(1467,16451022052889497448417853603343024132),(1468,968389382095683686),(1470,455615133428830169463859519558),(1471,1071962826736893980),(1472,563006585048506404),(1473,1139531116743925810),(1475,4612122903327317114900),(1476,454889953663721480),(1477,59378997141549),(1478,8117436686676624777349),(1479,1139516820744765464),(1480,68724845813801),(1481,486445391383207977),(1482,106114550341728),(1483,869297542889594908),(1484,11953940563712092479558),(1485,1026909786019635300),(1486,436889300727308313),(1487,105009199333401),(1488,119860459159610),(1490,15905456176),(1491,869298635421351964),(1492,68723033874473),(1493,262472608100405034160608231430),(1494,6789217063020538429468),(1495,9297974263098257735804),(1496,688325795298417138255372943378),(1497,4362584105),(1498,7969822189595405746312),(1499,60480387653673),(1501,9335119980317432512564),(1502,7084396502201631391808),(1503,33551602663442038795665414),(1504,328789163828871193),(1505,436871705521192977),(1506,887262457805217817),(1507,56631627399206),(1509,40136737955848),(1510,109406776270916),(1511,16039903280),(1512,56826302738939601130192997),(1513,7121298999747328417888),(1514,2089071),(1515,486444291670253609),(1516,9298203974168252039213),(1517,140200484110384),(1518,1677885447),(1519,1071980962973802535),(1520,945853785531260964),(1521,7181475876),(1522,8187830322),(1524,9298190436981426405421),(1526,35738087579673),(1528,309512213456488759951251079174),(1529,118210990096486),(1530,3154452488),(1531,1031445275041407072),(1532,118761014427744),(1533,6899897528015504547884),(1534,35738288988192),(1537,4362559536),(1538,4362559529),(1539,43827361287581155373293572),(1540,58035376132517817715196052),(1541,1139514621720789020),(1542,2147688455),(1543,125906229436460),(1544,8187830331),(1546,8449626707039047622765),(1547,26391030841349),(1548,53332488200209),(1550,59380406231075),(1551,4362461216),(1552,139102650531936),(1553,53330676416537),(1554,53330676359193),(1555,8117414168677883355180),(1556,184663529318678545),(1558,53330676531225),(1559,35737148039193),(1563,486444291670646861),(1565,454889953395154949),(1567,1062975419295498403),(1568,297273313494212614),(1569,68726255165476),(1570,3959676953),(1571,16782842246766628977134978689918976006),(1572,26391299301411),(1573,982944340239705695252302151686),(1576,1783478783115075590),(1578,68726255484996),(1579,1512804170622910521365),(1582,9371810766343203471366),(1583,2150173131189928879590152545550402),(1584,1139536614571835540),(1585,53328394526728),(1587,1031427680908894356),(1589,1143983031607271453),(1590,76770700660638330011238416),(1592,973040820109912611788609961990),(1596,59380406329389),(1598,59380809375812),(1599,13503494099596355174446),(1601,61026049794084),(1605,58830650449961),(1606,328789163828887577),(1607,124259512262803),(1608,5608481266640972120088),(1609,35736879603737),(1613,8449455563656137965612),(1615,563003284097572889),(1616,1067408641587847209),(1617,6308945939),(1619,139098489774176),(1621,120957017727072),(1624,1338799979950018800216235059494916),(1627,56631627194409),(1628,10133872678),(1629,184665178854596613),(1630,9335119974268372779052),(1632,17114292399),(1633,7084401006900703100973),(1634,14161297540),(1635,454892702778204165),(1637,76472712416232191306178581),(1639,6510092319),(1640,14430027872),(1641,945866435820986516),(1642,837755299376349237),(1643,7121271958905895845984),(1644,563003283292266521),(1645,140210792006660130358445704752050779242500),(1646,120960776036500),(1647,32040076422541273087885342),(1648,990912328639078547),(1649,1139536064815923381),(1650,1031432075196457013),(1651,14832148576),(1652,837769047366082618),(1653,6778429485),(1654,108312969183333),(1655,328787514561429529),(1656,7121289990348245041297),(1657,1139531665762721980),(1659,16980222140),(1660,8781668110262699606118),(1661,16980336828),(1662,60479918055469),(1663,60479649685552),(1665,563006585048571945),(1666,3578997142212260896793),(1667,1139531116207931488),(1668,115462211051653),(1669,139102919524500),(1670,118757994004573),(1672,112710814769301),(1673,120960776331460),(1674,4611983285142604193798),(1675,118761350266901),(1676,53332622778400),(1677,8389353501),(1679,8389419100),(1680,108309143920738),(1685,1338770267878103130499090403688452),(1686,1024107),(1687,272379452001303686675146457094),(1688,22972247214591635689095172),(1689,120960373129285),(1690,454892702644117542),(1691,486444289657053225),(1692,188188649181988729358336966660),(1693,68726255525917),(1694,563009333827960900),(1695,59380406329380),(1700,2150175607069896720337866078683142),(1701,53330676359185),(1702,68726255288356),(1706,2550308883),(1708,8389484645),(1709,8389402715),(1711,68726725288027),(1712,1783494180170465346),(1713,8389492787),(1714,184663529318694929),(1717,99517815881786),(1718,463918595274227737),(1720,1844859075298320367636),(1723,436889297707253777),(1726,34636696854536),(1727,13503516620894436360238),(1728,55529297059885),(1729,900822186565705786),(1730,8389484589),(1735,7247896585),(1739,8560081976655388672039),(1742,3557007379),(1744,4362313745),(1747,68725651185700),(1748,563003283292323869),(1750,436871705521209361),(1751,454892702174224403),(1756,119860459159732),(1758,120960977117331),(1759,1031427681110368419),(1762,7084364974254185283648),(1763,68726389776420),(1769,529895163116881708804236935254),(1773,828761849185075237),(1780,463926292795432998),(1783,56631627259949),(1784,574464631308560197744541761668),(1785,68727664844892),(1786,139104060145797),(1788,1139532216390811700),(1790,454917443333562373),(1791,534854781291796676850608128145),(1792,15905824860),(1793,8389492819),(1795,436896994557108244),(1796,1031443076018151572),(1798,6899897525270080618520),(1802,16980476123),(1803,120960977428637),(1804,8080520683829603762316),(1807,68726255525965),(1811,9408708775686597681322),(1814,990890334245462149),(1815,1031445272960598149),(1816,68310876587796746245488699),(1818,15090098717725802151940),(1819,486444288650321940),(1822,846779546632364180),(1824,436889300727308305),(1825,14430027929),(1832,436884901003075609),(1835,47832916992025),(1836,1139513522411446420),(1837,53330676506653),(1839,29140078370836),(1841,16980353120),(1848,869298094323679385),(1853,8389238813),(1855,8389402701),(1856,463922444504809545),(1858,1338767792904755849467804898082820),(1859,123615100264523036400721926),(1860,7084396500551558438976),(1863,6510092305),(1866,463924093772177476),(1869,53330676391961),(1873,139104060186811),(1874,16980353052),(1875,138553297174556),(1876,53332622811168),(1878,1031445275444060308),(1879,121510732726300),(1881,120960776290437),(1883,68726255288365),(1885,139654957080672),(1890,119861130395734),(1892,139103053545536),(1897,990907379896197170),(1898,119860459274312),(1904,17047724220),(1906,14832083003),(1909,15369715909),(1910,53328394526740),(1914,14832345235),(1915,1044961022799724708),(1916,14832074780),(1923,495449290224181289),(1925,125908847100052),(1927,16980476000),(1928,13540207406371123019780),(1929,2251609940123707495251472887627780),(1930,6936804533563103215656),(1931,125358956970084),(1933,532527),(1941,119860458881048),(1942,9298028311789867204636),(1948,68726658211932),(1949,436884901003075613),(1951,14647012061240600272902),(1954,35737148137504),(1959,6308945927),(1960,7379400247656378327068),(1961,17044376592404),(1966,68915450200581002192322588),(1968,7084364968756828586048),(1971,47833453600787),(1972,11073396786),(1975,55529297059881),(1978,851279843697311788),(1980,564558693253372435023222276133),(1985,864780199165861952),(1987,2048766028281850064247838046617606),(1988,1144016568322891805),(1991,1031423831544315944),(1996,507911),(1997,24741763293189),(2005,119988322805685195720671236),(2007,10847144907794593128457),(2008,454916893577846829),(2011,8707894628272793878661),(2017,1144016566443581469),(2019,76775239001092608731848850),(2020,65965413987461547400656257359443705860),(2027,6678482553739794333720),(2028,855787295844245674),(2031,56523960545025250742829084),(2033,815242252061605928),(2035,6973684503757633945628),(2038,9297974257601974780028),(2039,2190737936190730283264697402851334),(2042,7248584771),(2049,3557007385),(2050,14499438113597450928132),(2052,12396707466273219805200),(2053,3556933651),(2054,76473007690322831681683508),(2055,3651096199149264257571815629766672),(2056,56826302738939602538954792),(2066,454903699236519941),(2071,76169263440255200909238396),(2073,12818202646),(2074,14647012061240600240134),(2077,102816485245085),(2082,15369543771),(2084,8389435443),(2086,47832917041177),(2087,3006729),(2088,851283137400242204),(2089,6973684503756694421532),(2092,16980082784),(2096,436896996167753753),(2098,8389435428),(2100,8449455562006669271173),(2102,743134073912107033),(2103,14631403698),(2104,4362280977),(2118,120960708714644),(2120,13422567491),(2121,1139522868528611368),(2122,1062975421309206692),(2123,35738087563289),(2124,1139532216390860980),(2125,139104060129460),(2127,68726255214637),(2131,14698127514),(2133,981886984153948306),(2137,76471642491565117270163481),(2139,1139531666500919444),(2140,120960910557388),(2141,8707894651363879460884),(2143,68726255165481),(2144,9999654962),(2147,68725986664477),(2150,549493036850831410),(2152,3557105699),(2153,29139809804293),(2155,139102986444987),(2160,70125113998057619821199513),(2166,59380137795601),(2167,88859811161225495891468322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc3af868f0e89 0x1ce437e824d19b6 0xb428e80e90a72 0x259c4fd839b1ab6) (w 0x21a4400898112ea 0x27520b1c8650e16 0x58c4318ba707da 0x18fc00c885f1192)) (q (w 0x58e000886d01e2 0x1fcc4208bc5187d 0x275435e899507de 0x58c0158863174e) (w 0x443680f10032 0x2194385899d0206 0x153c5cb86e682c7 0x21b400c81630d36))) (q (q (w 0x1942dc419f8002 0x67c0ce802b10c6 0x58c08180f10032 0xccc1ac8b7e8057) (w 0x217c1c581031192 0x640b1841d0056 0x2d7c0b1402b81e2 0x153c37386cf0032)) (q (w 0x4436802b0d36 0x29f45a7400190fa 0x12cc2de88708057 0x39c5b540658f7a) (w 0x22342df86fd0b2e 0x21cc696826d0f7a 0x17443a1825d10be 0xb4134869b0a3a)))) (q (q (q (w 0x259c4fd839b020a 0x2004385898112ea 0x2194000863f10d2 0x34b40328c1481e3) (w 0x21a438d87190a3a 0x218c432870b00ae 0x400c89e301e2 0x278c222406590fa)) (q (w 0x3c600c887d0e26 0x3c420e8ce510c9 0x1072078c8630032 0x21947b38d611f56) (w 0x1c6c59085130046 0x136426d89fb0e3e 0x21cc7a881cd03c2 0x12b4436805119a2))) (q (q (w 0x200443180f1093e 0x194000801910d2 0x3c4015842e81e3 0x62015c01908d2) (w 0x40e43280f196ba 0x40a0b1c6b112ce 0x194000885f0072 0x171454a83328073)) (q (w 0x1c6428e87bd0d36 0x219438583a10e36 0xe4150838b01e2 0xac000801910d2) (w 0x1ef2000cd2d02c6 0x259c4fd86af208a 0x6201ccd2d19ca 0x196000887b13be))))) (q (q (q (q (w 0x29ca081c0011061 0x341a0b1c49f179a 0x58c2a3854f172a 0x19ec775887d0c76) (w 0x414414886d0e86 0x194542885f0776 0x21941cd83b904d2 0x40c605886301e2)) (q (w 0x21ec752801908d2 0x1334531419f8002 0x3d4452f8f67093e 0x308435f887310e2) (w 0xa0c43488011e1e 0x414414886d04e2 0x9a4542885f0776 0x67c17e839b0772))) (q (q (w 0x218c078886500ca 0x6423481031816 0x67e000887b1d4a 0x1a6c3738bd510f9) (w 0x20a4436819f0a9e 0x217c75283bb020a 0xee41348065150a 0x218c07888650736)) (q (w 0x21ec00c84691816 0x3a9439181030002 0x27ba000c00110f6 0xd2c374833f0682) (w 0x6400088ac80cb 0x6645888a28003 0x3c63898ef9137d 0x11a41f989bb1101)))) (q (q (q (w 0x67e7b784f08207 0x216c49e904d11cd 0x73621f83c4838b 0x77e05a87cb1135) (w 0x127c2e88d1f0c95 0x9a414b83d30b0a 0x23a432c84231c7a 0x4cc48d883d0952)) (q (w 0x784556894e83c3 0xb720f1c5b703be 0x291413480e5163a 0x23a41aa903b0d92) (w 0x1aa464989670002 0xdf441e8aad129e 0x78c42e80b51136 0x78e05a889b0f96))) (q (q (w 0x252210bc5f71405 0x1c2c6f941e383c6 0x2114c03511d2 0x246c11482578e6e) (w 0x8a62e8894f099e 0x2bb4132c2690605 0x275c09383ad1342 0x2d44a7842f0fce)) (q (w 0xd5412b42838452 0x2bb212bc4cf1236 0x95c141813b095e 0x8a6114894f085e) (w 0x274a12bc2390001 0x3b82141c42f07de 0x77c47f8229085e 0x2bb20f1c94903c6)))))) (q (q (q (q (q (w 0x8a6354842f1662 0x82c18c836b1675 0x2a6400081470286 0x8a408281391516) (w 0x307448d849f0946 0x78c49480690d52 0x252405a889b03be 0x253c4a4885d011e)) (q (w 0x77c3dd828283bf 0x2d444d894f1292 0x1eec2da81e083bf 0x19920f0c0b51136) (w 0x78e42a83fb12ca 0x78c0f08d5b1385 0x12a447483a90846 0x23fc3dd891b107a))) (q (q (w 0x226c4a7894903be 0x1f2c55641df816a 0x2d444d81df1292 0x734617800083bf) (w 0x77c27281e911fe 0x27647e341e190ba 0x17ec000420b83be 0x23a41558bb28453)) (q (w 0x161466e823d084e 0x226c65385b51cc6 0x77c0f08133016a 0x455881e911fe) (w 0x23fc4d581cd06de 0x77c05a889b03d2 0x24bc6078658839b 0x246c41e80ef11d2)))) (q (q (q (w 0x226c0e6894f03be 0x2cf460441e1816a 0x39440008c0f0876 0x11a40f0885d193e) (w 0x226c0e6894f03be 0xe343f341e1816a 0x23a41d681e98e16 0x303c37088b50d9a)) (q (w 0x7344a781df085e 0x38d211ec1e111fe 0xabc3e087e71892 0x153427486a70536) (w 0x1f446af800111d2 0x431c53e83731722 0x77c48d883d0d62 0x7344a780b51136))) (q (q (w 0x8f611e81e111fe 0x10c420d8f890055 0x23fc0e6894f03be 0xfbc105402b83c2) (w 0xae01581e111fe 0x17a402386d51015 0x59c494893f0e8e 0x83c54d8e071976)) (q (w 0x2f0c0ef891b107a 0x2d444d823d020a 0x2023c02b10ba 0x8f402381e18272) (w 0x24a2015c02b10ba 0x5246628a8b17ee 0x9740ec893f171a 0x8e40f08c670bea))))) (q (q (q (q (w 0x77c05a889b0862 0x11e42e80010056 0xfec5388c05166d 0x226c0ef891b11fe) (w 0x8f60e6894f016a 0x18c436681e911d1 0x7344a78c0f006a 0x7a60ef843118ce)) (q (w 0x41a43f385f51631 0x7a453e88e90752 0x8e4023810518ce 0xac0ef823d0862) (w 0x11e0e6894f0002 0x3d141b7826911f5 0x3bc47486e109d2 0x7344a781df1236))) (q (q (w 0x11c095815d0056 0x7a605a889b0002 0x23fc21883ef0245 0x77c000804703d2) (w 0x73453e894e808f 0xfbc105841b11d2 0x39462541238506 0x1ac41b987e70a7a)) (q (w 0x20f4607829b055e 0x253c02381df1236 0x226c091885d039a 0x312c29e41e9816a) (w 0xeb44d086b106e6 0xd42105c0e5024e 0x312c3f48ac5057a 0x346c29e86e90f72)))) (q (q (q (w 0x1ac41b98e7b1a5a 0x158453d8a8a8473 0x2fdc0ce86c51252 0x1b240e48b430fce) (w 0x8e401583a90a4e 0x48c42e81e90416 0x77c0e6894f008e 0x20f448d80b51136)) (q (w 0x24a424f8bca833b 0x15c0408c1500c6 0x346c73d8d2d18da 0x3114547815112ce) (w 0xac0ef819d11d2 0x21740e6894f008e 0x26e405a889b0246 0xae02381cd129e))) (q (q (w 0xdcc023c6b11645 0x1f7c46e8038816b 0xd44a488e90e16 0x20f45d490bf1a5a) (w 0x401588d11236 0x48e44686fc8073 0x67622086011395 0x11cc47481fd0d85)) (q (w 0xdf448d883d019a 0xac4688b3d15c2 0x77e0878000839b 0x1da20f4c5f50001) (w 0xac468891b107a 0x234414286a28417 0x90a11cc9490056 0x31b211ec7350ad6))))))) (q (q (q (q (q (q (w 0x3c6c6678d2d1cfe 0x23a2121cd5b1d1e 0x1c7c4fd86b1027a 0x29f407481148507) (w 0x1cec22d876711d2 0xa0c2ee85d90002 0x90c47f83f31a5a 0x356c167815d1236)) (q (w 0xe641dd83b9005a 0xd2074c02b11a2 0x24a430688e916c6 0x23fc1f982311506) (w 0x31ac000812d0486 0x234448d883d01d2 0x22c477040e98056 0x3f0a142c0e9129e))) (q (q (w 0x1d4477080010856 0xe644c4828511fe 0x3a44a7802b11a2 0x6ac0688b06850b) (w 0x1bac19c83331bea 0x6741f9838b1162 0x346340851f0542 0x34447f87c71f85)) (q (w 0x3a44a7819d0002 0x2068c2851292 0x2ac447481ab944e 0xa5e47f837712a6) (w 0x344074894f001a 0x1d740c383fe8557 0xd9c1bc831110d6 0x17cc387828e830f)))) (q (q (q (w 0x61c37786b30d42 0x24a42a782ab11d2 0x9c458587410e7a 0x25cc1dc811304d2) (w 0x11a41c480011b3a 0x246c41e80d1052e 0x253c01588d10732 0x346142894901d2)) (q (w 0x23fa074c7231d76 0x16d45c1428589f6 0xe6407486bf0a46 0x3a6068802b11a2) (w 0xa3e82c89891161 0x33ac365823d0001 0x246c41e828f11fe 0x252401588d10732))) (q (q (w 0xa3e0708000847b 0x310447486cb19d6 0xac468891b107a 0x8f430887e7050a) (w 0x34473185b5194e 0x3172074c0e91292 0x246c41e8233047e 0x8f6074894f01a2)) (q (w 0x2974090856d19a5 0xa1619a8057095a 0x17d436142979252 0x11444748001155e) (w 0x23fc1f38c4114d2 0x60c0bd83f3027e 0x20f414b83bb020a 0x3440ae83991236))))) (q (q (q (q (w 0x3a44a7802b11a2 0x3442da417b847a 0x455781ac8307 0x2e453488e908a2) (w 0x234448d883d1882 0x174419342978056 0xa5c47f83f30506 0x1fc49483bb020a)) (q (w 0xe6411e818302f6 0xac46880d102ba 0x20bdc0e9129e 0x31ac0c1c08f13b6) (w 0x253c068817b1292 0x34601588d101d2 0x3a62da85f51e15 0x2c8c56486af1139))) (q (q (w 0xb4416980e91ab6 0x345469680010c4a 0x25240ae891b107a 0xee4136827d166a) (w 0x23444b981050732 0x3a6068889b0056 0xe64074806d1251 0x34444d8b351292)) (q (w 0x23a2036c02b11a2 0x246c41e8c410f8e 0x23fa074c02b11a2 0x1b44a780e90d22) (w 0x226c01588d1165a 0x2cd4468406d81a2 0x226c03689490056 0x1b5c5a4406d81a2)))) (q (q (q (w 0x253a068c7eb0b9a 0x3a60ce88ff0072 0xae44fa8c5715e5 0x35c41de417b84da) (w 0x8f61cc81090286 0xa0e015897311a1 0x9dc4a48c5101d1 0x43c000883d04fe)) (q (w 0xac468806d10ba 0x8f43a082830772 0x246c41e90d302f6 0x217401588d10732) (w 0x2b4c46840e980da 0x1d44000417b8056 0x1b442e810f047b 0xe22141c02b11a2))) (q (q (w 0x43c00082831d36 0xac468806d10ba 0x3f246b689288507 0x2ddc464824d1052) (w 0x174434d85951292 0x259c53388dd145e 0xd4474870b13f6 0x90c6ad8d2d11fe)) (q (w 0x9a4141894f01d6 0x444084800102f6 0x246c41e8105021e 0x1b442e802b11a2) (w 0x5b201ac0e91136 0x1ba074c2191b1e 0x3f43a7861b0aaa 0x9d409a873d0fae)))))) (q (q (q (q (q (w 0x1e440a190611dda 0xef4107816d004a 0xd41dd40258732 0xd601588d10732) (w 0x41c4228844f115d 0x449f83891cae 0x9c4082810f04ba 0x20f41dc8973005a)) (q (w 0x1b442e83991236 0xd4731802b11a2 0x1bcc384830881fb 0x24fc72b81490e32) (w 0x43eb85f504ba 0x9c4082810f0e82 0xee44b98a41005a 0x20f407e894f0d62))) (q (q (w 0xac46883991236 0x3f601a806d10ba 0x1ce40e6803911fd 0x24fc0a48af3049a) (w 0x43c00085f504ba 0x25cc520802d020a 0xe6448d883d0772 0x3f401a806d10ba)) (q (w 0x23a201cc02b11a2 0x1bac3e688ff212e 0x253c0ce8e630002 0x1b442e80fd0072) (w 0x25b201cc949006a 0x1c2438382750212 0x310c1dd80310942 0x82c354808f0e32)))) (q (q (q (w 0xe6448d883d129e 0x217401c802b11a2 0x8e400040fd80da 0xd4036885d021e) (w 0xac46880fd0c7e 0xe641dd83b90072 0x13f2015c02b11a2 0x10d400040359b1e)) (q (w 0x1b609b883a8073 0x207ed0030001 0x17742c5812d825a 0x22c4245417b8ba2) (w 0x3dc6ff419d8716 0xd3c05f40f780f2 0x85c5a58726839b 0x8cc000420b9162))) (q (q (w 0x179c65e87248467 0x8041ba42398e4e 0x90e2d1846f154a 0x2392141caa91115) (w 0x48298fe7087e 0x221c5348898852f 0x292214bc297100a 0x125a14bc29712a6)) (q (w 0x221c55942ab812e 0x226421182b3900a 0xa5e14b8883084e 0x11cc68d82491289) (w 0x1d02121c24308a2 0x29f4441424984e6 0x10bc20d88990597 0xa5e14b88850866))))) (q (q (q (q (w 0xfea174c5e7111d 0x284427442fd88d2 0x29f444183a908ba 0x444c82970272) (w 0x2d92181c899218e 0x3f7c44787e50646 0x69c1c28b6d122a 0xc1c00a845d0752)) (q (w 0x5614b8e27060a 0x225448e82690e39 0x177450d89f11342 0x117418380150002) (w 0x5614b83a91c4e 0x1c5c2e889bd12b5 0x4e4385863f123a 0x544418aff0002))) (q (q (w 0x1f92184c2fd110a 0x2bc435e86cd071a 0x4e41aa8309112a 0x2bfc000870b052e) (w 0xbf444280151106 0x226417e88850606 0x4e677a859c802b 0x71a00ac0150055)) (q (w 0x9941ee41c7824a 0xdc44242fd95da 0xc2655e88ce8607 0xaa18cc7310055) (w 0x28ac5e743238e66 0x398c2da90b8864f 0xcfe21c80fc866b 0xd1e31686a50c91)))) (q (q (q (w 0x7c40b7825d02b1 0xcc2b2824882b3 0x12120b7c6fd0c92 0x22e20f8c3ef0836) (w 0x972124c8cf15d2 0xd2e082810f03d2 0xd3e30f85592171 0x29821a8c34b0775)) (q (w 0x26b401543558be2 0xd6e265802a86b3 0xd9e78786bf0669 0x166c1c58a8d0661) (w 0xde62f6800086eb 0x4cc2da83ef117d 0x18e414d89f68713 0x22a41b48852873f))) (q (q (w 0x7660ec800086d3 0xaa0e1c1c30055 0x17942c243c397b6 0x28a21e2c56b0b6a) (w 0x28a21e3c58519ba 0x24444e443eb8e06 0x10464a384059066 0x2cb446584271285)) (q (w 0x254c47144118822 0x2d7c01544118822 0x10d64f1802a884f 0x221bc10f1cbd) (w 0x1bba0f3c10f03ce 0x153c0c384a70d66 0x32e40bf44579592 0x116e453802a82ff)))))))) (q (q (q (q (q (q (q (w 0x11ae20f896711c5 0x204a253c5b70b61 0x12ae35888331222 0x1ac4255846b0001) (w 0x1002235c45b1196 0x12de38588331222 0x6343bc90710ec1 0x259c28e87bc8997)) (q (w 0x93c265840689ab 0x112c226839b000e 0x1ce40848980800f 0x24445594007800e) (w 0x4441dd444b9066 0x244422580070736 0x25d40d3870b1066 0x3234804444d896e))) (q (q (w 0x1f144b5873f0692 0x2ecc54f8049206a 0x12de83882cf06fa 0xee41288a770e71) (w 0x290408883990dfa 0x1ac438d85c112e6 0x1c2453384b70e32 0x1ef2265c4ff1ab6)) (q (w 0x1c6435a8643219a 0x23a26ecd590e36 0x1aa438f87bd0a2e 0x69c1dc84dd0e12) (w 0x41241dd81df1ab2 0x1396247808e89bb 0x303419b44dd89ba 0xcde27284dd0436)))) (q (q (q (w 0x140440c839b1601 0x1396343909089bb 0x10a42728b6d0619 0x221c26e88d501c2) (w 0x48388a9f1d36 0x30b41ca821b088e 0x1232186c3371222 0xe560708429129a)) (q (w 0x1376385839b17c9 0x71e21481c70729 0x11cc1dd86e51ac5 0x24240fe84d9099a) (w 0x16cc2d481c71202 0xc40c8491035a 0x2354280848f0012 0x6b618685f509ba))) (q (q (w 0x2ea4443835d0055 0x1d720d6c713035a 0x1f0c1a0828d0f02 0x2a942398a9d0782) (w 0x4106810f1926 0x206419b9071035a 0x25ba001c0090006 0x2b4a004c26905aa)) (q (w 0xaa0d6ca41188e 0xc144d141c78e5e 0x1fbc4828a0a851b 0x2be3ad80af0f4e) (w 0x2186c69b1581 0x10a40004395884a 0x13360858cb0884b 0x133226cc42d20b1))))) (q (q (q (q (w 0x13360168271089e 0x18ac52987771d09 0x1396167824b0522 0x25b2273c9531171) (w 0xda2274c1130216 0x206a1b4ce1f1ab6 0x4e227bc137024a 0x191449341398762)) (q (w 0x1b41828b7289f7 0xaa036c0990662 0x13f605f828d851a 0x21e409281370a11) (w 0x17f4501451181c2 0x2a4429d80168a27 0x472d88488a47 0x19fc39384410856))) (q (q (w 0x8f2293c5230bd6 0x265c66a4533841a 0x34643c945378ea2 0x311c5f681ed0a6e) (w 0x11bc2398c0d06da 0x290469f8ff504fe 0x14cc2f587230d36 0x66403b85088a6f)) (q (w 0x186c2c685cf0b76 0x1c3412587dd1756 0x25d400388af0e96 0x110428888e317da) (w 0x4440878d0b0002 0x15ac2de8a0f020a 0x225483888331222 0xdb429b851f153e)))) (q (q (q (w 0x17ac391846f08e6 0x1e29385330a46 0x1d4400089971141 0x149c391851f000e) (w 0x2a42003c5230bd6 0x179449940778aae 0x149e0ae80068a47 0x2fb44ba827507ad)) (q (w 0x245c41c83bb0212 0xf5e1cd8527066e 0x89e4a68cc1044d 0x144427b89b51036) (w 0xf5c473842901c2 0x149c80180010bea 0x6b21ebc3370056 0xcdc48b883908a2))) (q (q (w 0x11cc23783410a4e 0x143454841ad8436 0x6b60d683d6866f 0xe1470c8e2d0fd9) (w 0x17b421480e116da 0x4066844c870b 0x20cc4888d5b2006 0xf5e29381ad128e)) (q (w 0x26c0eb81ef00d9 0x10a419c8f170a62 0x309444a406d8132 0xe143f6806d053e) (w 0x238c21480e116da 0xd84507810507ae 0x86c6168473088e 0x244441990030002)))))) (q (q (q (q (q (w 0x1fb2036c527035a 0x3845cd8139044e 0x1f4a04dc5f50852 0x17142f0818d0ef6) (w 0x1ce428e824f080e 0x25d44fd89670222 0xe6c5f68981019a 0x290404d88e30e16)) (q (w 0x20cc488894700da 0x40158527035a 0x20cc1b2806da006 0x112c036409b9222) (w 0x33426c8946819b 0x26c47190030002 0x1b4675806d1d36 0x17d40ef8b2080db))) (q (q (w 0x1a6c6b1409b8ba2 0x1bfc08290bb0776 0x1b42d989551d5a 0x15e433040cd8136) (w 0x36f424b418d8dfe 0x160c38286391dd6 0x9a41cb818d1d66 0x1bd438c869b0782)) (q (w 0x63604d806d0776 0x162c4f084b31da9 0x33404d806d031a 0x1bfc2ba8660831b) (w 0x3bac45285ce835b 0x162438284b90c72 0x260446c83970136 0x1a6c0c681ad019a)))) (q (q (q (w 0x9a41dd86f50e32 0x25b20d6c06d0782 0x36f428480210d3e 0x26c52080030b7a) (w 0x2c8428e839d1042 0x6b42bf8c3f019a 0x1bd438c869b031a 0xf04134806d0776)) (q (w 0x3b5468880fc83bf 0x6b42bf8c3f03be 0x9a438c869b031a 0x1b41dd83c10dea) (w 0x27ec46c40fd819a 0x1ac415387bd136a 0x636000869b0d5e 0x63438f83370f79))) (q (q (w 0x43c082809b02ba 0x12dc4458d2d0996 0x334001806d01fa 0x23641ae80e0831b) (w 0x25b4357802b12ce 0x6b641087130496 0x23640efc4d513f5 0x222c0d6818d1c2e)) (q (w 0x42658d2d096e 0xc07e810f0222 0x336066809b1482 0x429c76981990489) (w 0x15ac38c86f501fb 0x1ef451f80fc831b 0x16f4696818d0d5e 0xc03681a70ad6))))) (q (q (q (q (w 0x1abc3de40fd8136 0x34b437a8a3f0e32 0x6b61bb8a46831b 0x44470b88110e72) (w 0x77c0c683bb0772 0x3f41258d2d096e 0xc036863f0b7a 0x400c000809b1482)) (q (w 0x6b600181ac81fb 0x32c37985970989 0x214c66f871b0f62 0x152c3de85f316ee) (w 0x57c26d84df009e 0x11cc236820502ca 0x12dc69690711482 0x28424f83bb0222))) (q (q (w 0x57407e81ad00ee 0xee4134806d0136 0x33480184cb031a 0x152c47840cb8006) (w 0x59426d84df009e 0x2b0c3a1404f840a 0x125c4da888311be 0x1ce4125824d04a2)) (q (w 0x12e4065804f181a 0x6b403b80a1093e 0x43041dc811104d2 0x6340ef83bb06a2) (w 0x5742658d2d096e 0x2904001806d0c7e 0x33480180010136 0x205c3fa404f81fa)))) (q (q (q (w 0xd048388d2d184a 0x13c6168d5b1846 0xd6461640038006 0x1b63678318809f) (w 0x13dc4a681391111 0x24f204dc0e10852 0x57c379870f0cfa 0xe6c4c0840106a2)) (q (w 0x1d2c3ee809b11ce 0x8142fa8839122e 0x4293836d03fa 0x2a944a8846d08de) (w 0xd6402790710006 0x13e2f885228007 0x26e6ac8ccf06d1 0x1de0ae807713a1))) (q (q (w 0x1032050c8f11151 0x9a418640cb998a 0x249a066c3b90e3e 0x1bb4374854f0d62) (w 0x3f680188ca81c3 0x22ea088c5b50fc5 0x26940d5413998f2 0x33ac60188b902cb)) (q (w 0x1ab433f813906ee 0x6b60a481b0831b 0x6c602b808119f1 0x201444384a91105) (w 0x22c479641df9132 0x6be21781ae840b 0x1ca0e4c3a90391 0xc66540738126))))))) (q (q (q (q (q (q (w 0x89e09d8fb68127 0x2642122c0570961 0x15b40e5424d875e 0x9e0138aa68397) (w 0x1f52127c48f15a9 0xc47b42518ada 0xc367cc9004854f 0x1dda19bc0032165)) (q (w 0x3e6422c43418c56 0x9ae7a7826a86a3 0xaa064c48f0191 0x117c015435d88ba) (w 0xda6230802a86cb 0xaa1c2c4650055 0x65c000402b88c6 0x6660cc8000832f))) (q (q (w 0x20dfc1bf0001 0x65400041938326 0x7060e08000832b 0x20cdc19b0001) (w 0x274000439d8bfe 0x4ae0958000813b 0x2092c1250001 0x10e400043d78862)) (q (w 0x101e21f80008803 0x2206c41f0001 0x8c4000441f885a 0x8be11780008463) (w 0x211ac2350001 0x4dc00041bd837a 0x26604c8000826f 0x204ac0950001)))) (q (q (q (w 0x88c0004225844a 0x10a62fc80008447 0x211bc2370001 0x10ec000442d8882) (w 0x74e0e980008863 0x20ebc1d70001 0x75400041d183a2 0x60e7800083ab)) (q (w 0x28a0d0c1a70341 0x69c22240a3834e 0x91e0d38246839f 0x18d20d3c1a71985) (w 0x8dc1ab443997ca 0x10ee36781c686af 0x1b6c191443f8dce 0x2540714441838e))) (q (q (w 0x111611b807d0ab6 0x113636784470631 0x3a9222cc42d1635 0x2b222ec5d105c6) (w 0x1b9a056c5690376 0x1b4437341bb80da 0x23d40828b0e88bf 0x9340cd841688c3)) (q (w 0x162a126c425060e 0x2782183c12d03d2 0x17944f0441786f2 0x1ac4150865c88c7) (w 0x1b3c69744658d36 0x12ce096908c8963 0x398c2c58a0511e5 0x16d44b981051a16))))) (q (q (q (q (w 0xc1c20b8eea896f 0x23f485f88f91a2a 0x23ac40a85b5096e 0xda25bc973020a) (w 0x23ac40a88fd1a2a 0x4147648c608997 0x135625b84cb12e6 0x135426ccb3511f1)) (q (w 0xbc0118ac889ab 0x23e421689ca89ef 0x272a288c27f04ee 0x15c330857b04be) (w 0x9fc13b88f90a3e 0x132c26a8ad304d2 0x7a42c244b7896e 0x1eca26ac5b5025a))) (q (q (w 0x43c01b809303ce 0xe6c46983c10d12 0x24e40a827f0772 0x3a9428883370e55) (w 0x1ca44778d05006e 0x12dc425809311f2 0x23f421b851e8127 0x24c25b884b19b2)) (q (w 0xdc596851e866f 0x34fa01bc093066e 0xdc47c833784fe 0x3ab201bc0930d36) (w 0x24c41ea843703d2 0x212c2d98a550a16 0x1a6c19b88f9006e 0xa9c4254093896e)))) (q (q (q (w 0x173a153c8ef096e 0x179468a88d30336 0x24c447e856b12ce 0x23ac40a82a70a3e) (w 0x1a6c19b88f9006e 0xd5c0e940938126 0x20dc12687fb032e 0x41408781e9084a)) (q (w 0x93602b89d112e6 0x152c69687bf0245 0x198447a849f09be 0x9a413e8e870696) (w 0x205438589751302 0x434402b863f11d6 0xa9c12688d30736 0x24c39488ef00d2))) (q (q (w 0x48e25b884b006e 0xe9c091822911f9 0x1ca4153824d11a6 0x24c01b84b71096) (w 0x2b6447a403789b2 0x10467984ba8127 0x752020c12903ae 0x41245634123812a)) (q (w 0xce415a81a483ab 0x8c424541a58002 0x1284290422987e6 0x23635c85db011a) (w 0x297a126c4c316c1 0x2a4447942a78242 0xda41b280be856b 0x95c1eb848a866f)))))) (q (q (q (q (q (w 0x16d409988be8697 0xf06025889886af 0x7400d849b0629 0x17942da81330026) (w 0x128462f8e80886f 0x1bcc3838709097e 0x104620888f88937 0x221225bc20d03d1)) (q (w 0x92c3464037806e 0x414332816d02ce 0x130e09481d882db 0x199226cc49f13e5) (w 0x7a41e344df8d82 0x1362288c1e10862 0x1366604858704d2 0x14761d5829307b9))) (q (q (w 0x93a26fc4df1419 0x1be4323450f8a1e 0x16a405645218776 0xc1e26183068a4f) (w 0x281a298c9e9205d 0x65c209407b80f6 0xa9456988ce8a67 0x2264493850b04d2)) (q (w 0x2ca44674537928e 0x152e1f9813c8a8b 0x2e6484684bf1279 0x153c55489590ba2) (w 0x1d043d686510aa3 0x42c1dc82710e92 0x152c4b981f909ee 0xe642a789171072)))) (q (q (q (w 0x4f20fcc545119e 0x249c1f981f91bde 0x1eb42a841f9919e 0x245c41c83170e96) (w 0xafc3b78bb08a8b 0x245c2a887390f4e 0x20e44ac853910b6 0x117a29cc54f0c2e)) (q (w 0x9d409a896d142e 0x20e430b89590a72 0x117e1cc854f122e 0x1dcc31982bf1761) (w 0xd1418b85cd0e72 0x117c10182130352 0x4146ce89171072 0x6a61cc83bb09ee))) (q (q (w 0x154422b821300d5 0x1d0439e87ad0e9a 0x360413887491626 0x367408284f70352) (w 0x7e447389750776 0x245c41c900310b6 0x233c1cc8927059e 0x216c08285448353)) (q (w 0x85419683bb199e 0x6a447e80031d1e 0x6a646789270732 0x2e220fcc35b0631) (w 0x10640e3431780d2 0x239c22488fc838f 0x17f41544345838a 0x22e4385840288af))))) (q (q (q (q (w 0x74475b9051030a 0x16cc24f812903b2 0x38bc759890b1196 0x30b409b81fd03d2) (w 0x1c0c1cb8aa508de 0xc46783590006 0xec41d787f883a3 0x203445e84a88807)) (q (w 0x100c29cc8b908bf 0xde41ce80128a8b 0x233c0e885448a97 0xaa44b181d18006) (w 0xc201842b0a26 0xddc0b242a983a2 0x139a0b2c1d10552 0x242a0b2c1650006))) (q (q (w 0x2a92154c137095e 0x74475284e786b2 0x1c9c273842c8a8b 0x5960e881650a8a) (w 0x242c25a8e2f19c5 0xeac1d68a450cca 0x239a0e8c15d02ca 0x23c471454592a6)) (q (w 0x127c717854514fa 0xeb452286651216 0x5941d4815d0756 0x2444254454583a2) (w 0x38bc57488330aa3 0xeac1d68a450cca 0x7622acc16502ba 0x156e0fe820d0862)))) (q (q (q (w 0x2b143bf87890585 0x18ac3178e850516 0xc60f8abf1a9a 0x4a42ad849f0042) (w 0x242c25788d51022 0xea43328e2f11c6 0x5941d583ad148a 0xd8c46f428b82ba)) (q (w 0x10c40a484bd193e 0x1a4604816b09b6 0x156446c828b059e 0x299424f87030752) (w 0x12bc09485450ab6 0xeb45228e2f1216 0xeac234866502ba 0x119c191428b82ca))) (q (q (w 0xa2c57288e686c7 0xea40e885450ab6 0x38bc48584af0252 0x19940ae83ad148a) (w 0x251a0e8c1650756 0x30b4673428b8aa2 0x5741d583ad148a 0x12da233c1d102ca)) (q (w 0x112447344b78436 0x25dc46a853e8a8b 0x1c6c38f87090e16 0x119c2398a770a8a) (w 0x5942e883a9072e 0x74422b81d1096e 0x5941d583ad148a 0x1524046416582ba))))))))) (q (q (q (q (q (q (q (q (w 0x13147208926811b 0xc620e8c93d17e6 0xf043678457866e 0x9bc3a487b503a2) (w 0x30444c89171072 0xd443d781d08783 0x4fc48b83e3057a 0xdec47e41d18292)) (q (w 0x74416c82db0782 0x18c09f81490286 0x239a0e8c8991b5a 0x233c3648515151e) (w 0x245c13f827b04de 0x22c5bc40218042 0x4fc48b8839124e 0x22e0a4893d0ad2))) (q (q (w 0xb6408c90251185 0x1a40a181470292 0x2410781e08233 0x2a3c6b58f751342) (w 0x233c3a3851505b6 0x9ec140826f0042 0x1a408c826904fe 0x226448b815d0116)) (q (w 0x861d68bae8013 0x2ae2045ce431279 0x111c04584bf00da 0x137a036c4cf00a2) (w 0x233c2a281198846 0x3ec4036885b0006 0xf7a036c899088e 0x2a0401041478256)))) (q (q (q (w 0x25405f426f8e02 0x10940c98412857b 0x3d741be889486a3 0xdee10d8859042a) (w 0x3c5a1e0c19903ad 0x29241f1c51319f6 0xe141a84467928e 0xa2e14588e2870b)) (q (w 0x14aa25bc37d1151 0x5cc20b858714da 0x5ce007819712e2 0x1124601837b08dd) (w 0x78c26a817311c6 0x7841f583ad1352 0xa2a1bdc43108d2 0x22d41bd87ed0d92))) (q (q (w 0x1c4c419843103c2 0x24444198a6908ce 0x111c08c437b88ce 0x2164106846f0233) (w 0xa2c1bd829d0cb2 0xa2e23387131066 0x3d741ee816510b1 0xa74145843103c2)) (q (w 0x29f4471428b86f6 0x251c14583a906f7 0x1fb415183df080e 0x21641f883ab075a) (w 0x1c9226fc1e102ca 0x2252295c69b080e 0x11a426f853f8822 0x104414544df8516))))) (q (q (q (q (w 0xf62208c89508d2 0x152653e88e3072a 0xfc426f81e10516 0x101c1ec45518822) (w 0xa4c3f64559928e 0x15442ac455b8546 0x78426f841107e2 0xa2c2a485588823)) (q (w 0x75a2a4c4df03c2 0x16240e581970a5e 0x26cc53e81e911c6 0x78414589111066) (w 0x251a0e5c41110b2 0x15241e781cb1146 0xa8c149855b198a 0x238c53e89468397))) (q (q (w 0x72c1ee8395080e 0x72e26f81e10516 0xa4e4a384071145 0xa2c0e584051129) (w 0x17f478b41cb8526 0x24e2149c9470bd6 0xa4c14589111066 0xa4c2f28a328527)) (q (w 0x396472d88e28527 0x16142da8939128e 0x244441983f11412 0xa4c09981cb0516) (w 0xa4e14584690a7e 0x21641068a9d0515 0x3c5a0e5c1cb0526 0x3c5a145ccfb19ee)))) (q (q (q (w 0x1c94149ccf7061e 0x10161c88336879f 0xe4c208c3530631 0x33c21c9c483090a) (w 0xd741bd44df8482 0xe4a1bdc1cb11f2 0x72c47c837b17a6 0x12141c38b9486f7)) (q (w 0xd945ca43938906 0xcda1b2c1cb11f2 0x14fe245852f871e 0x23e41bd839306ca) (w 0x8d405f43658396 0x238c1d4841286f7 0x17bc4e2822515fe 0x23e42418485070e))) (q (q (w 0x8d424543878396 0xcdc471838f15fe 0x72c47c838706ba 0x7922a4c365070f) (w 0x259c6ad83e70d76 0x238c38583a115fe 0x23e4488844706ba 0x73440e41e58396)) (q (w 0x29f447183a9017a 0x794241848501ba 0xd9405ec1cb11f2 0x29f421740dd8a92) (w 0x3740e6c41b11c6 0xfa206ec1cb11f2 0xcdc24041e58292 0x152604c87ec86cb)))))) (q (q (q (q (q (w 0x18e0318923010d 0x21e1ce809d03b1 0x121a04ec1f9017d 0xe142f780bf046a) (w 0x15461eb83a9051a 0x7a457685b30985 0xa32261c1e10a22 0x2fcc49245598752)) (q (w 0x1d9449d813f173a 0x31145478ac707ce 0x238c06083a102a2 0xfb444a835d066e) (w 0x111c0e588f901ba 0x4fc06140dd8646 0x24ec06e855b87ce 0xd7447183a1158e))) (q (q (w 0x72c47c8323088e 0x23e41f78cd681bb 0x158606e88590396 0x8fc16e83610915) (w 0x22541f783df04d2 0x21640e588f908b6 0x7342b0805901ba 0x216409981cb11f2)) (q (w 0xfbc05e41cd81ba 0x21640e588f9039a 0x21641f7838701ba 0x7340e588f901ba) (w 0x10bc86383d6817b 0x72c47c81cd017a 0x251c21983ce817b 0x3760e588f9017a)))) (q (q (q (w 0x119a031c16100c5 0x3c5a05ec0dd017a 0xc8a00bce15002e 0x179c22140dd866e) (w 0x72e45883e282c3 0x72c05e8b2d1195 0x22c422d41cb912a 0x5c149820a839b)) (q (w 0x1c8411f8caa8417 0x3f2149c0170416 0x10041498859017a 0x2c8c49240fd8416) (w 0x1fc2db81908417 0x1cf43a081870416 0x41408983b904e2 0x244441983bb1b3a))) (q (q (w 0x1c841f980bd1196 0x238c22d88b10802 0x1a6c465800d0732 0x3f405e81cb002e) (w 0x1c9c5778ea4801b 0x5c5778400802f 0x216405e88cb0732 0x10ac145400d801a)) (q (w 0x3f621d8cfe802f 0x44e31081f30341 0x232c48888331881 0x3447c8187817a) (w 0x3fba00bc01711c6 0x2e4239844f08a2 0x133456941918006 0x20cc23980b912e6))))) (q (q (q (q (w 0x5c1bb88cb1222 0x72e00688f9017a 0x72c0d58c0311c5 0x3447c801706ee) (w 0x16d40968306801b 0x65c2a4401783d2 0x72e21281d303b2 0x1fb2105c1e91955)) (q (w 0x72e0e58125026e 0x72a138c52f0909 0x10c19841cb94de 0x6fc0de87ed1216) (w 0xa3420a83b10382 0x8942f780bf060a 0xd7436081cb046a 0x3c5a021c8f90072))) (q (q (w 0xe404381d906f2 0xcdc04a817511f2 0x2f4465804311c6 0x372021c32311f2) (w 0x10e47c8043046a 0x6f44858a650661 0x10541d881c1037e 0x5d63608305051a)) (q (w 0x5d20dec28f0395 0x88c05f802b0822 0x216421281bd045e 0x10c05e88cb0006) (w 0x238c0c380428057 0x8c4105402b8056 0x2ea423588948087 0x2f4465800d128e)))) (q (q (q (w 0x112c4a341878056 0xac0c388f9001a 0xd742068484830f 0x2cb444a41bd84ae) (w 0x27aa0dfc0bd1196 0x10340e984870326 0xeec471810506ba 0xc47c802b14fa)) (q (w 0x344a380bd1196 0xc47c81e904ae 0xac0df80bd1196 0x2f446588590732) (w 0x20cc0c3885901d6 0x344a3802b1222 0x3452015c0bd1196 0x232c01589111066))) (q (q (w 0x22540068947017a 0x24444198a68830f 0x64e00689470056 0x16d42448755066d) (w 0x43c42c83f31382 0xac05e88cb020a 0xe2c4b988f9030e 0x232c0c988f9030e)) (q (w 0x12ac4a34193817a 0x2f4465802b001a 0x1b9423941938326 0x23e410a880f0c3a) (w 0x251c01581930bba 0x2bfc47141bf801a 0x336442c845b083a 0x232c01581870326))))))) (q (q (q (q (q (q (w 0x11ac05e800d128e 0x232c0158cd910b2 0x64c0068947017a 0x42fc006c1bf030e) (w 0xa3415e81d88057 0x287437740bd870a 0xa3c0cb87f8830f 0x6fe24f808e8327)) (q (w 0x1c9a0c1c1830019 0x22640e0ce63085a 0x82e20387268397 0x8e647e842d0471) (w 0x9fc145c37d1479 0x340c1823902ba 0x14440e088ce8473 0x72c0c182390b6a))) (q (q (w 0x340da81cb8306 0xa4e67588808473 0x8e444c8e630416 0x72e00681830396) (w 0x78457682651811 0x22ec21881e90473 0xae0e5800d0056 0x23f2132c175017d)) (q (w 0x8e2015c1c10056 0x8e685f88470862 0x48c0ec81370325 0xe1405f8095046e) (w 0x48e45c8425051a 0x42fc0f486a912ce 0x10c40f1423782ca 0x7a411c8165046e)))) (q (q (q (w 0x8de00681cb0056 0x8e613f80030515 0x13ea145c67f10b5 0xf1c60485b304d2) (w 0x7a4467843103c2 0x70411b82390516 0xae00681cb0056 0x21343fe8f870d11)) (q (w 0x8de13f800309e6 0xac11cc7cb0019 0xa5c1fd83d88057 0xc44081e102ca) (w 0xac44281cb1086 0x23ac40a8d148057 0x1a6c69f41cb9176 0x23f445d827f1e1e))) (q (q (w 0x43c56741cb8396 0xc1656d800c857b 0x72c183c5f1086d 0x4421c3c00d0056) (w 0x72c1c3800d037e 0x2ef20dfc00d0056 0x234c58483a907f6 0x72c0da8967070f)) (q (w 0x3401581bf0d52 0x4cc85b8110837f 0x182a1e7ce630b6a 0x1bdc252826b0f56) (w 0x193428d8c1d05f2 0xc747cd8bd71916 0x23d436e83170112 0x1ab413d88eb102a))))) (q (q (q (q (w 0x13840564089801a 0x22466885a9169a 0x416455183cf0cfe 0x33c3148f0f1cc6) (w 0xac0e581bf11fa 0x29dc5344089801a 0x1c6404786f5091e 0x1ad438f40ad8d52)) (q (w 0x114423741bf8bbe 0x2b400641cb8402 0x1ba2056c0890056 0xd244954201889a) (w 0x25f479f8d3508e6 0x9ae1be88cf122e 0x3c3c34d843b0dd1 0xac1be804904d6))) (q (q (w 0x9ae0068089015a 0x300c7ba8307078d 0xdf409985b50f96 0x22400680ad04d6) (w 0xea421181e284d7 0xc5e574884885f3 0x213418ec0ef1091 0x224649802a8693)) (q (w 0x22613580ad0516 0x2b6402888714d1 0x35644b684e92015 0x244c13a82891a36) (w 0x2b4015426b837e 0x1c9a056c089110a 0x85e14b821705d2 0x226410b86cb1101)))) (q (q (q (w 0x2014443802b015a 0xae0068089110a 0xa4a10bc2971285 0x2b444c9059052e) (w 0xae00680890056 0x22609589bb07bd 0x1646be84b10631 0x2b622382cf05d6)) (q (w 0xa7c41b85330ff5 0xa4e147842507aa 0x1bbc0ed855310e9 0xa4c05683610346) (w 0x2b1c0f28447056e 0x76c20c80d8815b 0x21d415b82930632 0x17244818af3088e))) (q (q (w 0x30c25e8051027e 0x234c0f4881519a2 0x2b447a429f899e 0xe640f48815053e) (w 0x19aa056c8d300ca 0x23c38f8a4104ea 0xe6466380ad1886 0x2054354896707ee)) (q (w 0xac0c1884b1176 0x2b9c00640ad801a 0x2b605688bb102a 0x337214fc359158d) (w 0x26ec09983db060e 0xba601582cf0b6a 0x1b041d281432065 0x1b2445b87fb09ca)))))) (q (q (q (q (q (w 0x20544b388d31612 0x1aa414e83b511d6 0x34174884b074b 0x2b601580ad053a) (w 0x4cc50483070b09 0x44a183c5b505d3 0x44e73185b5194e 0x293408988a11095)) (q (w 0x7047878997197a 0x2b447e80cf1176 0x271c183802a815b 0xac0068ceb1176) (w 0x14cc7b040cf815a 0x23d40ea83dd088e 0x227c12e8b4f0752 0x2d8c45d81e112ce))) (q (q (w 0x7a4067884b0056 0x3405688fd0d6e 0x704105818c8383 0x7a406780ad001a) (w 0x79448682c2831b 0x1e3447a81d50936 0x35842e88b4d04e6 0x1c7c24f86f51512)) (q (w 0x1cdc0478a67037e 0x3447e86b711d6 0x212c056802b059e 0xa7a0c6c18d019e) (w 0x4e447a8aa30742 0x33c42580ad0a4e 0x3c3c34d90591cc6 0xd3a067c00d031a)))) (q (q (q (w 0xc3c06785b31cc6 0x2b6056818d1e1e 0x33e40a8ae71175 0xfc409cc431028d) (w 0xe1427e4147853a 0x68c222418d884a 0xf7a0e0c351031a 0x33ac18441d5872a)) (q (w 0x236409581d4853f 0x29d42548a6904d2 0x374a0eac8211202 0x29241f8899313b2) (w 0x78442a4307918e 0x44c526434f8862 0x55c0064113866a 0x203453441578b6a))) (q (q (w 0x2b40c18157117a 0x704212801682af 0x337405c84470a8a 0xac119812d03d2) (w 0x2b448b88390b6a 0x20e448b88cf0d96 0xa7c056800d02ae 0xfc41744017801a)) (q (w 0x5e00b85b50056 0x1c1c1c0836d043d 0x64405c85170e12 0x23c5338adb14d2) (w 0x1ff4426800d0d52 0x55e056801710b6 0xa745348e0d062d 0x340158157108e))))) (q (q (q (q (w 0x5c42d87fd109a 0x216c0568ab3015a 0x5e00b87fd109a 0x7a41a7845f0245) (w 0x48e0b2800302ba 0x303400188bd14d1 0x29a20abc123041a 0x11240ab811911aa)) (q (w 0x48c1068aa5181a 0x1adc7fa8ab28247 0x1c6437a8a77001a 0x3401581230d6e) (w 0x1512091c017015a 0x83408cc46f0232 0x5940ae802b069e 0x5c0018123119e))) (q (q (w 0x33146994157815a 0xf7413482a30c9a 0x1ab41a283950a3a 0x7a40f0825d03c2) (w 0x5940ae802b001a 0x5c0018123119e 0x55c6178157015a 0x33f200bc0ad002e)) (q (w 0x10b41bb846d089a 0x265c089402ba0b2 0x19fa089cf0f0a76 0x61a091c11309ce) (w 0x16d41bb8a9d03fa 0x30bc33f41579cc6 0x1a6c015812302ae 0x3405680171e1e)))) (q (q (q (w 0xae1ae8550802f 0x7a400b82571955 0xfe429f8300815b 0x95c01c84c3015a) (w 0xd740f840ad802e 0x55e5ca84868247 0x30e06181590c41 0x5660a4818f161d)) (q (w 0x3f620c1c5a90185 0xd841e141878836 0x20145738880831f 0x7060cf88b88323) (w 0x16d4515818b0ddd 0x10741c983f9047e 0x1aa44b381c106ba 0x2b400b800d0317))) (q (q (w 0x646056800d0322 0x64421a81c3062d 0x233a0c8c017001a 0xa2c0e181c1966a) (w 0x13e02786208387 0x70c44c41f18b6a 0x64600b800d0322 0x22020dac00d036a)) (q (w 0x2ba444141c396c6 0x210c11f81c30246 0x64400b800d036a 0x5c11f81f08247) (w 0x121a091c1230516 0x2e820c8c2570072 0x188429281b58bca 0x2b6a00fc241003e)))))))) (q (q (q (q (q (q (w 0x237c46c806902b2 0x259c00f85a90b66 0xd7400686a9015a 0x7e0918017066e) (w 0x2b600b818f0321 0x2dd41b0835b02ad 0x10bc18c86cf0dd2 0x7c05686a90316)) (q (w 0x7e00686a9002e 0x1224243842f07f1 0x15641fc89dc815b 0x2b60568b95083a) (w 0xd740abc9671105 0x62e00680170d52 0x5740c780ad02ad 0x5c006818b0d52))) (q (q (w 0x8e400fc123003e 0x259c21a8882815b 0x3400b86b702af 0x24f200fc01f015a) (w 0x239c1d08ac70ab6 0x5c191844706ba 0x3da00fc123003e 0x3de2da80ad87e6)) (q (w 0x1214241822d06a5 0x16a42f880c28247 0x36f40d085ce8187 0x62e2f2856b08c6) (w 0x1adc4b38b631171 0x92457484f08323 0x3de12080f68387 0x7c607b8a7d1091)))) (q (q (q (w 0x1bd43858ac711bd 0x10fa0f8c1f114ce 0x1b1c19c421f8a8e 0x188c071842905ca) (w 0x34354821f012a 0xe426f824113d6 0x5c00f8369066e 0x6461f6819081c7)) (q (w 0x6441a58b630491 0xd7400680e313d6 0x38e00b801f06d2 0x70a0c8c3ed0385) (w 0x340c884df085e 0x37e59880de8323 0xcdc1ae8191003d 0x22e2071c0e3002e))) (q (q (w 0x7c4006419189e2 0x70c2d480de8387 0xcdc1ae8447003e 0x38c00686b7002e) (w 0x3dc14540df8646 0xe84223893d158e 0x156c19b835d11ce 0x111c1ae88e70742)) (q (w 0xc8c00b801f01be 0x16bc5fc8db8803f 0x11d482c40df82c2 0x38e1918017003e) (w 0x3de675904d118d 0x122c1c78943003d 0x5c19b824101c6 0x48e091831882c3))))) (q (q (q (q (w 0x586071801702c2 0x189c0ad80db0301 0x19fc2da8e63194e 0x10cc210867f01be) (w 0x22f47cd8b5881b7 0x30406d83a71102 0x111c1b4833708ee 0x10040c888b101c6)) (q (w 0x5c0b084210866 0x36e191800d003e 0x37e26f83370245 0x48e11f85b50f45) (w 0x56e00f80170cfe 0x644458844701ed 0x10cc00684210802 0x38c06d818301be))) (q (q (w 0x7c0ad815d1cc6 0x221200bc323002e 0x352c04d401f8996 0x37e117818c81b7) (w 0x135c6a482bb05b1 0x23bc4c6861d11ea 0x127c1e98cd30b5a 0x1964324864b0d6a)) (q (w 0x4cc71e8f390392 0x22ec57f88d30846 0x2d1c475881504d6 0xcf419240e38bba) (w 0x230c42985f305ae 0x23bc47a84a309a2 0x80c1e98cd30b5a 0x192c07186b5093e)))) (q (q (q (w 0x2fc06089370c92 0x3de471e80e51232 0x108c2ac8f39161a 0x4cc32c83a90392) (w 0x2bfc45d88d3168e 0x1774475881504d6 0x212c00b8885001a 0x38e00b830311fa)) (q (w 0x1c43d2848d0135 0x2540008197121e 0xa3c1c2818d0182 0x1c609687bb084a) (w 0x352c4c188bd0135 0x403a04dc39714ee 0x28fc4c181cb089e 0x3ce40df8d4b1a36))) (q (q (w 0x1c207bc5dd12fe 0x26c07b87bb01be 0x26e59a853880e3 0x26c0388237108d) (w 0x5c00683f501ee 0xea4459407181c6 0x26e21189af0d92 0x45c04887570ed9)) (q (w 0x6e400d80290a1a 0x28040c288a5170e 0x2fc060897f088e 0x5cc48c85dd042a) (w 0x26bc146809b01ca 0x1b240e48423156a 0xea409983b5002e 0x127c2e8890a8053)))))) (q (q (q (q (w 0x36a048c64d0e3a 0x12ea06dc81111aa 0x2ad412a8177010e 0xf1c2db83eb0b12) (w 0x4e207bc4310266 0x3dc0ec83cd02ee 0xf1c2c485b70252 0x10c44d7813307d6)) (q (w 0x17444fd80da81ef 0x3400b87bb01ee 0x343dd80291a76 0xa603880e3002e) (w 0xa41a487bb05f1 0xa603880e3001a 0x3da038c1c10019 0x15a467c40db9df2))) (q (q (w 0x1f2c06d41178dfe 0x135c13c40db801a 0x187449e84a30c12 0x16b449385d10c32) (w 0x127c2c38cd30b12 0x246405f864b0182 0x156449b826901ca 0xea40e486590136)) (q (w 0x396c7a288e71eea 0x4cc48b80db042a 0x216c038800d002e 0x282014c0e30052) (w 0x1c2438385d908a2 0x1c65338adb0172 0x26e4408887100a 0x25d448f882b12cd)))) (q (w 0x226404d800c8143 0x26e07180170052 0x3dc1ce8379111d 0x29a440288871566) (w 0x201444c88430136 0xa60718029110e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6936696432327499284508),(1,4362510361),(3,1139494272970956844),(4,623972559259502920144821346320),(5,14942159955973048942596),(6,1867876),(9,14631403653),(10,76169152746272812272721960),(11,1867872),(12,139101173284892),(13,14631403667),(14,14631403683),(15,9298023796643555967029),(16,1135006623913246844),(18,2048763550285671635265127096418310),(19,2804229396312858165257),(20,1135032463309209624),(21,869297544566767644),(25,3726571090403085459461),(26,32643653667929176997437444),(27,864783494277496885),(28,106115556016156),(29,9298028307393767505964),(32,626466576767588673634104983580),(33,106113140523036),(35,563003284634599469),(36,11274821639),(37,7382818857),(38,6913015815),(39,1135025864091598944),(40,13423403111),(41,128108407095399),(42,14362927207),(43,15369789542),(45,22542404427781),(47,125908242833573),(49,1338752936717221071261717682528260),(50,7248191535),(53,9740061028098951421956),(54,5111474260383530255411773276938280),(55,9740205152083120300036),(56,37782658542145503140159494),(57,7231884866604762177580),(59,69219342083116677621710873),(61,574464933872088021575065084006),(64,1031434827733975136),(65,900803498022609028),(66,900812294115631236),(67,7564011834921724510236),(68,56826191981916709892456476),(69,1135015968017186902),(70,3726679194389281349661),(71,8389435460),(72,6604600979859595632676),(73,905329085063544896),(74,79724055724060),(75,125908175724707),(76,77524495597596),(78,104464209018982),(79,1044959371652808806),(80,309521885785522503255637532678),(81,918811848412078109),(84,267425577478491560369063084038),(85,1031423831812808851),(86,65289890334941170675949713),(87,147018765554933608531064367916250281672710),(88,71939646574190231227277348),(90,563003284634574889),(91,1071980969417031782),(92,297273313695539206),(93,65289927228429318027944084),(94,544750443698973220798732795932),(95,11678236816),(97,118211258548320),(98,68917110547183968076472422),(100,262472608174219035353289064452),(101,7969876234440201625732),(102,70126146709440285796376626),(103,7084360440963649765405),(104,980480551411813630885358714886),(106,990901879922860128),(108,70124486700667224745820204),(110,1581200),(111,6899884012821998305308),(112,9298059793554737594413),(116,486442087747846161),(117,37782510828574176847273990),(119,68723906453563),(120,139101174407196),(121,20771439021789864422490524680926208023),(123,8412706189045647376412),(124,855787295843983507),(126,6510157872),(129,869296443176157224),(136,990899682308989024),(137,1139494824807071773),(139,1071972723214041190),(140,76169005118252831973146656),(142,7416473922675349422233),(143,828761848245592211),(145,139101174177888),(146,10000424988),(149,99516071190556),(150,10268876828),(151,125908175700070),(154,119989614136321549866778630),(155,10000310300),(156,6789217060827890548764),(158,869297544768987180),(160,17115859209287122865463229162692222982),(162,391830761713639443),(163,815244451554623516),(167,10256777042040805589010),(168,6912696361),(171,869287095448731688),(172,418882596047626248),(177,8744788123561736405065),(178,12013019161),(180,15952074746926989682207272339933036550),(182,448179329401610212524456935449),(183,36264869868748905027124329159691406054022097084422),(184,95668720124007),(186,470474041341841405352740225052),(189,7969876229490519842909),(191,65288783350141216524509222),(193,120960708706400),(195,869299194237984938),(196,2150123604822501335320604474130436),(197,8080646784069481005085),(198,842270996517191708),(199,12752134252),(200,837768493515882525),(201,56523923592980962855976988),(202,120407194820636),(203,102814740275228),(204,120406926319644),(205,120409073868828),(206,9334921797191528087596),(207,837725059585220637),(208,837756402512576541),(209,97318121750572),(210,176616994671336776666936687901183828524805379934486556),(211,7084401006900702191645),(212,623982232732401433056992043037),(213,16980074524),(214,51682885287961),(215,869294244153565228),(216,71939535839726032070164576),(218,995407680317947962),(219,1139499775965560897),(221,12751568976),(222,869297544768520220),(226,9298122885734654246974),(227,15637995622),(228,116011027570732),(230,1139516819939467308),(231,9298010295745848385565),(232,623972559259502920144821297156),(233,8117414157133414563868),(234,4056937537374329708988472240963649),(235,8117414153834476961820),(236,8117414157133011845148),(238,549474892626935839),(239,1135009371953569832),(240,12147925020),(241,475425801277631000918182338604),(242,47832111562777),(243,76467251603519573124653077),(244,14831845404),(249,88521357598816),(252,12752117862),(256,7248273456),(258,869298640253190172),(261,139102986346524),(264,139102918320149),(267,9335079421529150562344),(270,14462684238689358585862),(272,972892981723308165),(273,88521357598748),(274,106113677910044),(275,1062975418490331269),(276,7121289985950198472732),(277,2190698326945287159563953180377094),(280,106113677860892),(281,88520954478620),(282,106113677795356),(284,15301189673),(286,16978903068),(287,106113677860960),(289,309514026476278796271573245958),(290,1031434827734229094),(291,7084274890715557535773),(294,115459929432166),(295,3911115109379162546180),(296,8449599696438413172780),(297,3726467505962992566307),(299,106113677393948),(301,132041688990712804572813642188810321338374),(303,1139536612692566080),(304,14094229667),(306,3854123346672364729597610584014876),(311,76170886956406666973044860),(312,7121289990348781912108),(321,7379454287553707180064),(322,125907571646617),(326,846779546229661740),(327,102815276302364),(328,842266049990410284),(329,4462605539209329354471460747706396),(331,103915996905512),(332,125905155678252),(334,99517145063468),(336,125905424130092),(339,1139531115402567827),(340,990902430953676828),(341,8449554649994765680772),(342,125905155432492),(344,8043699249428670226477),(345,756673461237424168),(346,119860459208856),(350,454892702174257177),(352,31133418915280305086734342),(353,10847144907794660253730),(354,92919941062758),(355,96218610196582),(356,864790091280154665),(357,837761898056622120),(358,128108474212454),(368,144131132672335880),(369,436899746289000473),(371,5839020057),(376,128106594902118),(377,59378527240209),(381,8449581669393976696985),(382,544750443477612285315605372972),(384,58337681405929564040003628),(385,9298023796643555967004),(386,15301845084),(387,76472454058281298425184300),(388,1135012671293653037),(389,102266259726381),(390,1769950941601251332),(391,130307430506541),(393,434183),(394,7969939284834649260164),(396,1949886),(397,8449514108800147292262),(398,6862873411287219970072),(399,869299193835233324),(401,190),(403,72240439020973289351512105),(404,128108473950310),(405,97317853175852),(406,6912745519),(407,130303202009132),(408,6936768498718703976492),(409,8707709976289287110700),(411,12953575568),(412,8707709976288884260908),(415,1139516821280825369),(416,59380540940293),(417,7248412719),(419,58830650449956),(423,7084364973703757660188),(426,1031443076018184288),(427,8449437547607220232288),(428,63),(429,16040452198),(430,12953575611),(431,118211594494054),(433,12886425745),(434,7121289990348714803344),(435,1139536614437101664),(436,12953575583),(440,6375776287),(442,3914970575181272789438627425878060),(444,14832853020),(445,869290396399943708),(450,842270997523824668),(451,58035117819545187820978220),(452,8449478080003866566752),(453,106114751733804),(454,69217607845987619947126906),(455,106114751537196),(457,7121298999747529146412),(458,103916399665180),(462,14832738332),(463,1044961021121700003),(466,475423685214486089928301445145),(467,32439150026777),(479,11953940561512599298098),(480,66499000599466993064706076),(481,12751568944),(482,120406792110176),(485,14610087047895588143110),(488,55617081744409742328004710),(491,106115557138460),(496,8818412966427470594156),(501,950362887616102444),(511,34088820228122),(512,139101174472732),(513,842272098378350644),(514,106115691323561),(515,139100905971740),(516,4501271293853754974231),(518,106115557187612),(523,120411019968540),(526,106115557187628),(527,139100906020892),(530,103916398542876),(531,15973490875),(533,139100906020908),(534,139100904849436),(535,106115557138476),(536,103915995889692),(538,1581243),(540,166075409397415515089405314794885816041476),(541,111),(542,2535563670948053422340648596537350),(543,884816),(544,103),(550,909375),(554,564556274995850791849297125479),(555,15973490832),(556,1139516263136329756),(558,1139532208269762585),(560,7896071236594054668296),(561,120411019968608),(562,8560320698772056154221),(572,905323042246492313),(575,120960708788377),(582,89070240825411),(587,108312768168068),(588,109412279795844),(590,124805442584708),(594,1459208065542299652),(595,968384432145899622),(596,562986241667588102),(601,120960708714524),(603,262472608100382516163746537478),(605,1026932878649892996),(608,1031444174589943852),(610,179227241136199),(611,121504424476780),(612,14362935495),(618,115458989359132),(620,35893415667635296696777775675886854245),(622,68723973513269),(623,7121289990348244918368),(625,54407860475112470654386221),(626,31074132532296523192131270779343093766),(630,68310433586670167298441264),(631,1017934476763349170),(634,1067474071724490848),(635,53331213066245),(641,1824016129241743426),(642,112710814679172),(644,120407396073604),(645,125907571605606),(647,3911115112127941615620),(648,972877031757152284),(649,139101979770924),(650,19948973277232295430979588),(654,846776247090700436),(655,139104127590444),(656,486444289657053204),(657,1135028615823458400),(660,115460667629670),(661,139100368511004),(662,138554371514413),(664,76169263440255201379000444),(666,139101174407264),(667,9297717515585212448808),(669,139104127393836),(670,1783494179163750429),(672,114912656949392),(673,8781668110260619231334),(674,1135009369000779839),(677,14832148508),(683,130307497500716),(686,114912656949345),(687,1139511872942530604),(689,3800470681981268074546),(691,139102919524548),(696,124259243827347),(699,125907571646627),(713,138554371571757),(719,59380137828369),(722,1139510222467006508),(730,14563876960),(732,842272647127662636),(733,977398780306587745),(742,1783450743219552262),(746,9334971343386042335296),(754,14832853088),(759,106114751643692),(760,14832738400),(761,1783483732595408962),(769,864790091280154669),(775,1576312102422495262),(777,8560307172579944448102),(779,53332421509152),(781,12913157748044910034974),(784,120960775880800),(786,163420478077426933619755229190),(787,990910679237263456),(788,105556404969513),(795,1062977070777794662),(798,15301369892),(800,30529029805961730265759748),(810,1139538814198841509),(812,842272647127703596),(820,1031433177661751398),(822,495452590436966473),(824,9334921800491069677612),(825,125907840032812),(826,69217792367483099657945190),(827,1031432078149599276),(828,8560307172579944472678),(829,1031432078150107238),(831,139098422247448),(832,1139536611148349484),(833,990910679707197542),(834,1139538264443166822),(837,8449514118697630974054),(842,61030076661810),(844,262473817026188621641226010630),(862,1031427680908763180),(864,855787295844098092),(868,102816484991020),(869,3726539576202420789254),(870,8449455562006669197356),(873,18444864046566870888793636277804122116),(875,1648378493627318318),(880,1031427131152957484),(881,869294245227429932),(893,1139516821147656345),(904,14905527725538191032378),(910,563009333827960868),(916,129757741654118),(918,139104060145760),(926,14499438098204019703812),(928,14647012050793696116740),(929,1062975417483559014),(932,15089733908562725355524),(937,1044961021389996076),(940,1139536612960788524),(942,1765436344710070278),(944,1805968741356404742),(946,3763523139640452431888),(949,3252501),(963,1031427131354554412),(966,3252519),(971,3350827),(972,158471136067117589551607054342),(974,3350833),(976,5977434210898090623004),(978,89070240825351),(981,3252549),(984,3252551),(985,1139540462862295084),(987,1031443076017758341),(988,1769972933713297474),(992,1837526928123854914),(993,34636696854548),(996,14499699355916580896826),(997,6778363945),(1005,1139536613565079654),(1008,900808995714924616),(1010,756693807639068712),(1019,963859390498111574),(1020,810737003167514676),(1021,864780198695960640),(1023,1067479020265349268),(1025,729666712316706840),(1027,180759194672080791679833112580),(1031,68726725287965),(1033,37782916656943798457442310),(1037,1134996176338190460),(1039,1351733),(1041,1139541013221457961),(1042,1139531115401748516),(1050,68726054076475),(1051,990894734372405380),(1055,120409074065540),(1063,68726255484964),(1065,262470491963644309505084358662),(1067,19949563645109044401799172),(1072,1764733057506782404837633412874244),(1077,1783460091014545414),(1079,255045269210492248906430283780),(1082,19345137664821423367127046),(1092,990880988396667012),(1094,32039744327097051387052036),(1095,119860459012136),(1097,309514328707733709825612316678),(1102,3911160153072286081028),(1103,9298185939430253527085),(1105,16980082716),(1111,1338770269389075937576639440928772),(1112,139101174472748),(1114,846776246687924268),(1115,842272647127654444),(1121,19948788832312304915841028),(1122,119860459110452),(1124,1062975417483051052),(1126,7416487432919978786868),(1131,837758600931737658),(1133,7674714822310257369228),(1136,76471494881641461646311452),(1142,1067479020399124524),(1145,119860459208768),(1153,4161183766),(1154,11953832472922518978585),(1157,120959433859220),(1159,55616491372029392790372488),(1166,1026913082406707240),(1174,1360482944812509530284580905701204096400359430),(1176,8744788135112648163372),(1177,138553096503420),(1179,14094319715),(1184,116010624819365),(1185,139103523274797),(1189,138554371711021),(1193,4362559533),(1195,436899197472735261),(1196,53331481591837),(1198,53332152950815),(1199,6913015855),(1200,47834259308569),(1201,139102986395692),(1202,846777897163448364),(1203,8389492795),(1204,139104060186805),(1206,262470491963644302907209203716),(1209,434196),(1210,3959857188),(1212,8449559135450303594540),(1213,124259512311955),(1216,3959857172),(1218,31132275104545097275015172),(1219,481940690969255986),(1221,29140413947945),(1223,846776247090708633),(1226,8707894630471817011244),(1228,8560118009301033877541),(1229,120960775823507),(1232,54710461135147118309310508),(1234,35737349365785),(1235,10403119255),(1236,103366442524819),(1239,846776246687965228),(1243,309507981847180732473360662534),(1245,833265447134036008),(1247,139102986444981),(1251,833258850064269364),(1252,4611983291739942494214),(1254,163425918354255128197714804740),(1255,7416419864085382979720),(1256,1062975421308510252),(1259,869298094323474579),(1260,846777897163366547),(1263,139103590424620),(1266,262470491963644311155090112518),(1269,106114751733918),(1271,4161183782),(1274,3557064724),(1276,8412580045369423429668),(1277,8389361723),(1279,534855083523274103454310801556),(1283,106114550341785),(1284,950360688593019028),(1285,13503503106245048795182),(1289,139102986444844),(1290,8744788135111842758700),(1291,1783485382601162818),(1292,990910679371653282),(1295,53330676416543),(1297,1139516818797723672),(1298,887308643468460076),(1302,6899897532967468417068),(1303,68727664812109),(1304,9999654948),(1307,61027257827375),(1308,139102986403949),(1309,2535563673063673692252786527436806),(1313,99516675170328),(1314,729666712316706881),(1316,139100905971756),(1317,17946545552251550810861520055699554308),(1318,16980336794),(1319,7969939277136524050533),(1320,59380137992209),(1321,59380540940324),(1322,125908779868256),(1323,37783027526586366589157422),(1324,1044961022799323269),(1325,15168364722),(1327,139102919360660),(1329,163418362088262686699541282820),(1332,562986241667342342),(1333,869297544769216676),(1334,14631379141),(1336,4611983291739942494236),(1338,68726725320740),(1339,409607),(1340,124256760643716),(1342,8389091373),(1345,7416419872882147139732),(1347,1031440325292630162),(1348,67627213692964),(1351,3959808041),(1352,119860458881089),(1356,328785314934104084),(1357,3578997135614385790996),(1358,4362444832),(1359,4362412064),(1360,56631627194404),(1364,53332488560672),(1365,1139536063003795501),(1368,53330676416541),(1371,1139516820744978585),(1373,53330676391965),(1376,1062977070777532518),(1377,463924643527991334),(1379,47832916967449),(1380,53331213451272),(1381,436889300593090585),(1382,833265441161150488),(1383,55528894308372),(1384,1463728159052103746),(1385,434212),(1387,9335119975916029411356),(1388,14430052454),(1389,8389435484),(1390,995407679915294772),(1394,4362559520),(1396,8389435451),(1397,68726859104301),(1398,8117450201325408256044),(1401,3557081110),(1402,9334921797192333426836),(1403,454892702644117512),(1404,9335083949869669720108),(1405,7121289988698977632404),(1406,7416406358234504511620),(1407,68725986779165),(1409,9335083937775377088659),(1410,53330676359197),(1415,47830433693704),(1416,6678451021944930205768),(1418,53332488445983),(1419,125908175773859),(1421,139101107355712),(1423,7969961829221131354137),(1425,59380138057776),(1426,8389361709),(1429,574473397570495088676520214692),(1430,3557138473),(1432,14832083052),(1436,58337607564838596356784136),(1440,14631403719),(1442,837768498751226005),(1443,563005484932898857),(1447,851279839670779932),(1450,16040960080),(1453,564556274995850791849297059943),(1457,68726255165485),(1460,864793391425880128),(1464,59380406312996),(1470,455615133428830169463859519558),(1472,563006585048506404),(1477,59378997141549),(1479,1139516820744765464),(1481,486445391383207977),(1486,436889300727308313),(1487,105009199333401),(1488,119860459159610),(1490,15905456176),(1492,68723033874473),(1494,6789217063020538429468),(1497,4362584105),(1498,7969822189595405746312),(1499,60480387653673),(1501,9335119980317432512564),(1503,33551602663442038795665414),(1504,328789163828871193),(1505,436871705521192977),(1507,56631627399206),(1511,16039903280),(1512,56826302738939601130192997),(1516,9298203974168252039213),(1518,1677885447),(1519,1071980962973802535),(1520,945853785531260964),(1521,7181475876),(1522,8187830322),(1524,9298190436981426405421),(1528,309512213456488759951251079174),(1529,118210990096486),(1530,3154452488),(1533,6899897528015504547884),(1534,35738288988192),(1537,4362559536),(1538,4362559529),(1539,43827361287581155373293572),(1540,58035376132517817715196052),(1543,125906229436460),(1544,8187830331),(1546,8449626707039047622765),(1547,26391030841349),(1548,53332488200209),(1550,59380406231075),(1551,4362461216),(1554,53330676359193),(1555,8117414168677883355180),(1556,184663529318678545),(1559,35737148039193),(1563,486444291670646861),(1565,454889953395154949),(1568,297273313494212614),(1569,68726255165476),(1570,3959676953),(1572,26391299301411),(1573,982944340239705695252302151686),(1578,68726255484996),(1585,53328394526728),(1587,1031427680908894356),(1592,973040820109912611788609961990),(1598,59380809375812),(1599,13503494099596355174446),(1601,61026049794084),(1607,124259512262803),(1608,5608481266640972120088),(1609,35736879603737),(1613,8449455563656137965612),(1615,563003284097572889),(1616,1067408641587847209),(1617,6308945939),(1627,56631627194409),(1629,184665178854596613),(1630,9335119974268372779052),(1634,14161297540),(1635,454892702778204165),(1639,6510092319),(1640,14430027872),(1641,945866435820986516),(1644,563003283292266521),(1646,120960776036500),(1647,32040076422541273087885342),(1648,990912328639078547),(1652,837769047366082618),(1653,6778429485),(1654,108312969183333),(1655,328787514561429529),(1659,16980222140),(1661,16980336828),(1662,60479918055469),(1663,60479649685552),(1665,563006585048571945),(1668,115462211051653),(1669,139102919524500),(1670,118757994004573),(1673,120960776331460),(1674,4611983285142604193798),(1675,118761350266901),(1676,53332622778400),(1677,8389353501),(1680,108309143920738),(1685,1338770267878103130499090403688452),(1686,1024107),(1687,272379452001303686675146457094),(1688,22972247214591635689095172),(1691,486444289657053225),(1692,188188649181988729358336966660),(1693,68726255525917),(1694,563009333827960900),(1695,59380406329380),(1702,68726255288356),(1706,2550308883),(1708,8389484645),(1709,8389402715),(1711,68726725288027),(1712,1783494180170465346),(1714,184663529318694929),(1717,99517815881786),(1720,1844859075298320367636),(1723,436889297707253777),(1726,34636696854536),(1727,13503516620894436360238),(1729,900822186565705786),(1730,8389484589),(1735,7247896585),(1739,8560081976655388672039),(1742,3557007379),(1744,4362313745),(1747,68725651185700),(1748,563003283292323869),(1750,436871705521209361),(1751,454892702174224403),(1756,119860459159732),(1759,1031427681110368419),(1762,7084364974254185283648),(1763,68726389776420),(1773,828761849185075237),(1780,463926292795432998),(1783,56631627259949),(1784,574464631308560197744541761668),(1788,1139532216390811700),(1790,454917443333562373),(1792,15905824860),(1793,8389492819),(1795,436896994557108244),(1796,1031443076018151572),(1798,6899897525270080618520),(1802,16980476123),(1815,1031445272960598149),(1816,68310876587796746245488699),(1819,486444288650321940),(1822,846779546632364180),(1836,1139513522411446420),(1837,53330676506653),(1841,16980353120),(1848,869298094323679385),(1853,8389238813),(1855,8389402701),(1858,1338767792904755849467804898082820),(1859,123615100264523036400721926),(1860,7084396500551558438976),(1863,6510092305),(1866,463924093772177476),(1869,53330676391961),(1873,139104060186811),(1874,16980353052),(1875,138553297174556),(1876,53332622811168),(1879,121510732726300),(1890,119861130395734),(1892,139103053545536),(1897,990907379896197170),(1898,119860459274312),(1906,14832083003),(1909,15369715909),(1915,1044961022799724708),(1916,14832074780),(1923,495449290224181289),(1927,16980476000),(1928,13540207406371123019780),(1929,2251609940123707495251472887627780),(1930,6936804533563103215656),(1933,532527),(1941,119860458881048),(1948,68726658211932),(1949,436884901003075613),(1951,14647012061240600272902),(1961,17044376592404),(1972,11073396786),(1985,864780199165861952),(1991,1031423831544315944),(1997,24741763293189),(2007,10847144907794593128457),(2008,454916893577846829),(2027,6678482553739794333720),(2033,815242252061605928),(2038,9297974257601974780028),(2042,7248584771),(2049,3557007385),(2054,76473007690322831681683508),(2056,56826302738939602538954792),(2086,47832917041177),(2087,3006729),(2092,16980082784),(2098,8389435428),(2102,743134073912107033),(2103,14631403698),(2118,120960708714644),(2121,1139522868528611368),(2122,1062975421309206692),(2124,1139532216390860980),(2125,139104060129460),(2127,68726255214637),(2133,981886984153948306),(2140,120960910557388),(2143,68726255165481),(2144,9999654962),(2147,68725986664477),(2152,3557105699),(2153,29139809804293),(2155,139102986444987),(2160,70125113998057619821199513),(2166,59380137795601),(2167,88859811161225495891468322)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ec5a38aff070d 0x5c18185dd19b2 0x26e006802902ba 0x17643168ad11209) (w 0x357c38e864d0c92 0x3ce42878d3c81b7 0x2ff2071cd5f0c3a 0x1aa410d837d0402)) (q (w 0xa404d8017001a 0x4a62ee83048137 0x309400b415b802e 0x26e04d802911fa) (w 0x541ec8c9f03c1 0xc0b28881052e 0x57404d88851132 0x2f2014c0170052))) (q (q (w 0x3a9407b409b81be 0x212c014800d0592 0x67a05ec00d0f96 0x3445d8b1b0856) (w 0x2b2416a86ee81bf 0x125c68488ef0a9e 0x19343238937075a 0x3b243954161893e)) (q (w 0x17540b081738d36 0x26bc09983eb0a26 0x5c014800d1492 0x2f4425802901be) (w 0x6c58840bd8472 0x2c1400b40df8026 0x2f601480bd047a 0xcbc51283c11521)))) (q (q (q (w 0x3dc576872b1812 0x29242898ea503c2 0x343e580bc81ef 0x34dc1088e36817b) (w 0x2bb46768c0882c3 0x32f40b088bb03c2 0x10b4752872b0d36 0x5de15e88ba82c3)) (q (w 0x34c460481051531 0x3074324864704d2 0x1904764872b0d36 0x32ec40a8957028a) (w 0x606107815d12b2 0x2b642d58b1f09b1 0x83c0ae8aa911de 0xdfc3b241b98ad2))) (q (q (w 0x5ac377834303d6 0x1a42a78b9d1a32 0x6fe47a8ad911de 0x4142d58a9911dd) (w 0x9a424f8c090ace 0x6fc3158a530c8e 0x1744395869b197a 0x29240c088f50372)) (q (w 0xa40b0820f02ee 0x2f400b800d02ba 0x1f2c05e8017184a 0x2b5c39340bd801a) (w 0x424a0b0c42d0e4a 0x14ec44741778a26 0x220c0ee892c8303 0x66c1db86f10dee))))) (q (q (q (q (w 0x1042908647030a 0x297c13a85b7093e 0x60469f8e8f082e 0x4b4440872b0d36) (w 0x201421680f71d4a 0x3de00688851086 0x3440288870d95 0x334c2e882828303)) (q (w 0x192c34d849f0e56 0x196449b82690c92 0xfac72d88830752 0x60444082970266) (w 0x210c01480f7042a 0x2f44428017001a 0x3de51b8bbe8053 0x9a45f18a5316e2))) (q (q (w 0x287c44183a907ba 0x2ac467e812b1806 0x1ab41bb8b8b0aaa 0x33ac4408297100a) (w 0x5c00680291086 0x78a014c0bd110a 0x220414b816502ba 0x2f401488850006)) (q (w 0x60474d88848303 0xa600b80bd0052 0x1ca05ec54f087d 0x1c0c662818d095e) (w 0xa3c09685b7149e 0x1cc05e88ee80e7 0x1aa4425896711a6 0x282039c8fd019e)))) (q (q (q (w 0x205446980a18e16 0x2da2067c8fd11d6 0xa740a386590bba 0x1ce47e884b00e6) (w 0x60628e8dc507b9 0x340dcc6a90179 0x8ac37741bf802e 0x153410c82070383)) (q (w 0x3ce4018824f01c6 0x1aa46af8d3d0e3a 0x1b3c0ed8d2e8063 0xadc149831901b2) (w 0xb3c56381e5088e 0x24e1788093102a 0x18ac3238d59049d 0xe640328cc70126))) (q (q (w 0x357c66c815d07ee 0x17642e888ef0d52 0xb3c40a88bb0062 0x1cc45d80cf037e) (w 0x5c00688fd0052 0x5c0148073074a 0x28b2039c8fd001a 0x87423740938752)) (q (w 0x39fc6ac88930f72 0xe041b686a91abe 0x4b466e809a819f 0x33c37740d9884a) (w 0x454002854f0d52 0x358412783bb0ed6 0x123c14486f50e0e 0x1c642ec85dd0ba6)))))) (q (q (q (q (q (w 0x1aa456d808f1886 0x33e1bc88c4800b 0x16dc45c80d9073a 0x22f440688c10952) (w 0x140dc8d3b028e 0x1ff44268070800b 0x3834254884880e3 0x29a408ac7fd109a)) (q (w 0x21340388847053a 0xa400680050ffa 0x2042002c073002e 0x249a038c80d17f6) (w 0x1d40368045095e 0x355440d82c30132 0x298c147878d01ca 0xa2413a88e70b9a))) (q (q (w 0x3c6c6678e8f04d2 0x2b4c4b98c410172 0xb3c0a3812d119e 0x11642d89171072) (w 0x233c473829d0cb1 0x20e402286cb1cb6 0x34002885b122e 0x160398029002e)) (q (w 0x36c178807d1331 0x22f435480bd1182 0x5c41348b5a808b 0x341fb80451b8e) (w 0x68c0ae8029002e 0x10941c2818d051a 0xd3c4b388b9051e 0x57401486a9193e)))) (q (q (q (w 0x1410d81650006 0x1160398017001a 0x5c10d81190051 0x1cc0228003119e) (w 0x29247444005800a 0x1b62e8861c808b 0x3c008819b0765 0x191c25d8041126e)) (q (w 0x297c685849f0b6e 0x1cac34d8cbd0ad6 0x10b4752812d0a26 0xa40028045001a) (w 0x414764908c801f 0x11445d88f512e6 0x464258029000a 0x1b5c1c1879d0fe1))) (q (q (w 0xd0c37786e71b1e 0x31f4477854f1592 0x342c34d849f0b6e 0x3b24479872b14be) (w 0x10ac14885131f06 0x164434a4073859e 0xb0c52586d715e6 0x153c03286ef0dce)) (q (w 0x223438786fc80fb 0x1a743558643142e 0x35fc4ac8d308233 0x5344358d2f0426) (w 0x1f41618af307ca 0x1fac3c7811900ca 0xa2413a81350016 0x2e1cd8ad31b3a))))) (q (q (q (q (w 0x23ac40a807311a6 0x212c02288bb059e 0x223438886fc80e7 0x128436882bf0a06) (w 0x3a543368ac31bfa 0x1f61cc862b0ac6 0x191c24f856711e5 0x3b243d941478c56)) (q (w 0x23bc2db81470d36 0xff4215851300fa 0x22ec47588150e26 0x1b4434c407d808a) (w 0x51e31585630cda 0x176c3778c190705 0x191c0a38d310a9a 0x9d409a879b0232))) (q (q (w 0x234c4ba8d9d0512 0x20541cc895f00fa 0x11445d82cf11d6 0x3c00880730c56) (w 0xa400b800d1096 0xd0c12d400f800a 0x169c25e8c450dde 0x462a7815d134e)) (q (w 0x2b640cd88ef11a6 0x1cac34d8cbd149a 0x2054167842d1d4a 0x43c01240458ad2) (w 0xa741488092804b 0x32f40088a4c80e7 0x2aa42e8872b0d36 0x23ba008c569102a)))) (q (q (q (w 0x1cc469801106be 0xb3c01288bb1492 0x83c2b488eb102a 0x340028029008a) (w 0x12022c017001e 0x5cc697407d88b2 0x114c15b85430d9e 0xe5c622904d03ca)) (q (w 0x1cc1ee88d30e02 0x22ec082829d1492 0x205416780251c0e 0x11403e88f511d6) (w 0x3c0028029001a 0x1a6c2724045802e 0x3b240b3872b0286 0x22dc2dc87fb020a))) (q (q (w 0xa7447588150d92 0x602039c8bb1492 0x23bc2d58221163e 0xa7416785690022) (w 0x34c44fc40119492 0x51415f810d1d0a 0x23d416081e51c0e 0x1cc46983a10022)) (q (w 0xa416780251176 0x25644758815000a 0x5c0078045041e 0x20fa007c07d001a) (w 0x66c04d81d70132 0x1160ca81d28023 0x4c41b40738446 0x4609680110136))))))) (q (q (q (q (q (q (w 0x2f9203ec23d0009 0x1d7427f85010f92 0xc4c6d08ccf0d96 0x396c10a8c1f0732) (w 0x231400e80de8127 0x26e2e885eb1552 0xa9c52f8131036d 0x25644298c7d093e)) (q (w 0x16f423f830712ba 0x307c45c88c50522 0x85404d8e5b00e2 0x263a038ca511fea) (w 0x28e403840df853a 0x1c4c04982150136 0x292a038c0df0a26 0xc1c4608b23097e))) (q (q (w 0x127c2c185ad0b6e 0x1a6c52983410c8e 0x26c462872b0ad6 0x37c40680710c56) (w 0x24c10a815d0a26 0x33ec15a40718e26 0xa400680710a26 0x3c00b807d000a)) (q (w 0x10ac572819080e3 0x1f410a80711492 0x3c00b8005001a 0x297c485906e800b) (w 0x1c62a781ba801f 0x22ec7448ae9169d 0x1f600688fd16c6 0x9a424f811d03a9)))) (q (q (q (w 0xfc453a808f1646 0xe5471e4093801a 0x26c60188e68137 0xc2409583f10126) (w 0xa403e8ceb06ee 0x5c002800d0d5a 0xa8c6628be080fb 0xea41ee851d04d2)) (q (w 0x7844b3889f169e 0xa447e8b631176 0x24e00680050d5a 0x45206fce9b108d) (w 0x29d454e82690436 0x37e67580df0d5a 0x24c06f8e9b10b5 0x34002801700fa))) (q (q (w 0x16dc20b8a6c80fb 0x23042db858b025a 0x3a940968ceb1f62 0x5c03e8005001a) (w 0x101c4a988e08127 0x1f400280290126 0x3430180048127 0x101c74440df8126)) (q (w 0x1f4014809301be 0x282c827806e8127 0x35f43e180270046 0x11c467e834d015e) (w 0x2e2c2a785550a9a 0xddc423880d0436 0xa416786ad19d6 0x5c049800d000a))))) (q (q (q (q (w 0x13469c86468047 0x37e3158341065a 0x2dc45f18a7701ed 0xf741548d6a81ef) (w 0x3de0f080f704d2 0x208410d8c1f015d 0x153406f80f710a2 0x3ec467e8a510dde)) (q (w 0xddc3568a1f1806 0x5c01184071d4a 0x24c006807d000a 0x24e675800c8047) (w 0x25041ee40af800a 0x76206fc90b0b12 0xaa401e80412156 0xf740c083ad0752))) (q (q (w 0x37c24f864d04d2 0x3a940f0872b061e 0x2bc45d84070d5a 0xa4006807d0046) (w 0x2aec0024023800a 0x203a01ec0170046 0xeac24b40418d6e 0x2824690858680fb)) (q (w 0x1ab44e381330b6e 0x2be6f788bb0c56 0x167c054802705c1 0x1ab4107864712b2) (w 0x2bc42540df8c56 0x133c40a82cf01be 0x2ed41b18246815f 0x271c09984791cb2)))) (q (q (q (w 0x1fc2db8ceb1176 0x16ac764868281ef 0x2a40868640822b 0x25644ab81451c0e) (w 0x33ac45d811511ea 0x205407b884b041e 0x2be05786ad099e 0x3405790c711f9)) (q (w 0x8c0028029002e 0x1ab405e4023807a 0x1401e802311de 0x8a2002c017001a) (w 0xfcc2008485080a 0x9a452940238462 0xf61eb80298112 0x372057caa10019))) (q (q (w 0x54c4e740f78722 0x3dc22a82610ff2 0x1fc1f985691a12 0x8ec05640f7800a) (w 0x1b9c3678457015b 0x191c24f84eb0a8e 0x2bc13480f700aa 0x1ab403f862b0b6e)) (q (w 0x156002800d1bde 0x472057caab0009 0x15455082691a42 0x156006862b0d5a) (w 0x343568def09c5 0x15410b40f780aa 0x11a4014411581ee 0xa5c00686ad000a)))))) (q (q (q (q (q (w 0x2264020805501ee 0x5c0068055022a 0x15600686ad1726 0xd8417a807901b9) (w 0x220408182690dde 0x23042a78cb714a6 0x5c3568def00a6 0x3de0068055000a)) (q (w 0x3208ac0051556 0x1040028469007a 0x45407b8055124e 0xf600b800d0d5a) (w 0x22623483d70111 0x37a404480410115 0x1bbc1b08455056e 0xf42a78a5304d2))) (q (q (w 0x15402880170d5a 0x45400280f707de 0x104014403d801a 0xf444c82970d6e) (w 0x142348017001a 0x3465b811501ee 0xe841ac89848053 0x6ac45c403d8682)) (q (w 0x211c356859f007a 0x37a01ecdef117a 0x203442386ad017a 0xa400b803d1bde) (w 0xf60068cb7001a 0x38c0b585d9004d 0x21d4186875c80a3 0x14c6cb8bc680ab)))) (q (q (q (w 0x14402c84cf09a6 0x76c1038c6313d6 0x11a44af886f00aa 0x18ac3238017000a) (w 0x22042cf8051801a 0x9a413d8273050e 0x233c35b8b81213e 0x37bc40688bd108e)) (q (w 0xa400b800d007a 0x14e0028aab007b 0x120c2458235066d 0x1212045c3d700b3) (w 0xe444f58337044a 0x22e1eb83ed0116 0x294c13481e115f5 0x3de1eb86ad1132))) (q (q (w 0x7844d48fd715f5 0xf5c2348843159a 0x14400a8bac822b 0x4547fa862b009a) (w 0x167c0068017000a 0x427c1348273050e 0x14c35680f71702 0x340028029007a)) (q (w 0x7b41ff404d802e 0x1b44188818910a6 0x1b9c377834311ce 0x29ac68c86170b3e) (w 0xcc1348273011a 0x37c1f68a530a9e 0x216c48b8899041e 0x13469d86ad1072))))) (q (q (q (q (w 0xf40148005002e 0x3465b800d00a6 0x1420089428053 0x129c05680dc8067) (w 0x27ac03d403d8b6e 0xbc42db8a83176a 0x18bc789404d80fe 0x14e1f0842680a3)) (q (w 0xd74206818f0901 0x40c03dca7d1172 0xdea046c6b70462 0x2bac1b08487044a) (w 0xd7421381f90d9e 0x185406d40ad881a 0xd0c3ae40df8e3a 0x37c51787b9040e))) (q (q (w 0x357c544834701b6 0x93a07bc6b70b3e 0xa1c0478d591cfe 0x1c435b8d5f01ee) (w 0x211c53e88b906ba 0x1adc45e880d011a 0x1ee118807a811b 0x233c006808d0009)) (q (w 0x1f2c00b80930066 0xf44604033801a 0xf63568881017a 0x4fc0a48bf3118d) (w 0x1d3c317873c811b 0x434083806f0152 0x234037c16702d6 0x25642cf80bd1182)))) (q (q (q (w 0x1ab401e8847041e 0xa40028017001a 0x24c01988bd101a 0x2bc019c00d0f96) (w 0x140458032807b 0x39425180508127 0x3fb432683470c92 0x14648b883904d2)) (q (w 0x281c48783690631 0x47c010807507a2 0x1b3c1b0805107b6 0x153c1a186e70dde) (w 0xfb4099804d124e 0xf400b90c70d5a 0x140148033001a 0x2fcc49e404d8126))) (q (q (w 0x133c037813f0292 0x83c4ac89171072 0x183a037c6ad0b3e 0x1f64316870d02de) (w 0x31143b085cd10a6 0x14453588e70742 0x346430b83430dce 0x167c03789270a9e)) (q (w 0x245c42d820f12b2 0x431c35683ed1072 0xa40198017009a 0x3401e8093000a) (w 0x26ec0998bd08053 0x226435b829708d2 0xcc0068029007a 0x259c5d6404d800a)))))))) (q (q (q (q (q (q (q (w 0x13400a86b70082 0x3401e80291132 0xa611c8033002e 0xcdc2f780950349) (w 0x1401c835d06d2 0xe2c11440338052 0x301c19b403d8072 0x10d40cf4041888e)) (q (w 0x245c41c8024809b 0x734026817680a3 0x144c4628019001a 0xa400288b119f6) (w 0x43c71b802480df 0x1e94246806f1446 0x4c00d801d0d36 0x144c67d8725118a))) (q (q (w 0x5c00688b10032 0x17ba00cc029000a 0x121c77c8933008a 0x4b401c8231010e) (w 0xbc6508032804b 0x39c0ec8a631d5e 0x27bc48180950572 0x27d40128447066e)) (q (w 0x57401c89171072 0xf444c827f0462 0x233c0028029025a 0x285a012c00d0032) (w 0x1d0407485550c2e 0xce0b381430a2a 0x187450b8c370bc5 0x22bc3e985550c2e)))) (q (q (q (w 0xcc0848e870e82 0x2b4c1cc8cc704ea 0xcec0ba88e7188a 0x7f41128235017e) (w 0x18ac66380410602 0xe6442d89171072 0xce467838b0072 0x4140af806d03b1)) (q (w 0x145434d8064807b 0x27d413482750672 0x2fcc493854f007a 0x240c0608095027e) (w 0x111c1ae8337038a 0x331c01c89170602 0xf6467885b0732 0x89411a847b0139))) (q (q (w 0x3402c8033007a 0xe2c01280170072 0x1401480191132 0x76c54780628067) (w 0xd842f788e715ee 0xe448b8059086a 0xb3c56790d307f2 0xcc467885b1b5e)) (q (w 0x640148005004a 0x25d44734025801a 0xa444c83f3027a 0xce00c88cf000a) (w 0xadc4b9810502fd 0x6a403f85b705d6 0x216c1f982690716 0x438201ec8cf1132))))) (q (q (q (q (w 0xadc5be404185e2 0x2c2a7814f098a 0x42c39e87af0ee2 0xf4020892712e6) (w 0x20e4234813d11ce 0xe641f9838b122e 0xa24134889910b6 0x216c01988cf04ea)) (q (w 0x64012800d002e 0x5c02880050052 0x64012800d119e 0x2c02688ce8017) (w 0x140068019004a 0x6bc4eb87e48017 0x157c5c7842f039a 0x58200cc469159a))) (q (q (w 0x35c27540258116 0x1b8c24b83370afa 0x3b541f6819d0ce2 0x74009801b1682) (w 0x18742a38cfb02ee 0x17442178cf71552 0x64012820f137e 0x660148005002e)) (q (w 0x127457a81510189 0x4cc7388d6b15fa 0x4c00d8b4107de 0x33dc67d8a23003a) (w 0xb3c0028029085e 0x1b4406440258032 0x18ac02581410c8e 0xce1078cbb1552)))) (q (q (q (w 0xc8c7628397173d 0x1f840198ad920de 0x6c55487a5091a 0x83c67d801d0026) (w 0x174400c802501e2 0x25a44df8cf70d36 0xa42178017001a 0x35c1ba4019800a)) (q (w 0x122c1ae833701a6 0xe2c1f6842f063e 0x1444c8025853a 0xce014800b0032) (w 0x9c201ec3370909 0x216a020c0590462 0x2c00c80050076 0x2b2c49340458052))) (q (q (w 0x206c576849f095e 0x244e680e51d4e 0x78445a82cf03a2 0x2459c404b922e) (w 0x17461d805b06c2 0x239c1d0804b0502 0xae167842f0056 0x245c0e880091399)) (q (w 0x240b3404b859e 0x94a026c2cf1786 0x146469882b90746 0xbdc134864b0c92) (w 0xea42dc8069126e 0x239c0b5835d030e 0xfac0e8804b0012 0x32ec0268105020e)))))) (q (q (q (q (q (w 0x20e4217802b041e 0x640198045059e 0x1400b800d0016 0xe2c42140098052) (w 0x2e01c804100b2 0x220c1ae803900a5 0xfcc118891d12ce 0x660048029000a)) (q (w 0xae08289811921 0xe4112823504c9 0x66c795403386ba 0x103c19840458826) (w 0x200c13480990002 0x21c02283b10122 0xd7414786a90066 0xe2c01580a11092))) (q (q (w 0x211c42687fd1086 0xa401c800d0032 0x600b8009000a 0xe41ae80330901) (w 0x14000800a8033 0x56c00440018052 0xe402040018002 0xdac36b86e68017)) (q (w 0xbc2528b230a9e 0x17cc1de87e90f56 0x357c2ec86f90f72 0x340c5f1863d0c92) (w 0x9fc3548d4d109e 0x340048001002e 0x174409681d8805f 0x279420480f48083)))) (q (q (q (w 0x1e5c505811b05fe 0x17cc3e087e90ed6 0x31f437b86410f72 0x2302022cc1d0c8e) (w 0x127c0bd85b700e2 0x1c2c1d08a8f008a 0x74c0c281931172 0x25404c812d066e)) (q (w 0x2b6c2e885d90082 0x1aa46af90650502 0x8c4017880d117a 0x5c00280290072) (w 0xbe00680090002 0xc9a025c27f1b4d 0xd740fc8427140e 0x48409887f8809b))) (q (q (w 0x93c2a681ba80a3 0x80c4f24053899e 0x23045918aa90942 0x357c140805380a6) (w 0x22f4354884f18aa 0x6441ae804b101a 0xbc2ee8aff1e72 0x3400b8009000a)) (q (w 0x416783f90002 0x242c1c7818c805f 0x174424f80191922 0x2c424884f1a9a) (w 0x9fc6d4827f12ea 0x5e42db80848017 0x12042f781f502fa 0x264096833703a6))))) (q (q (q (q (w 0xe42e88041012a 0x1061678adb0462 0x357c79c805318a9 0xa0435488bd101a) (w 0x22e41ae85dd109e 0x2c423804115d2 0x5c0068001005e 0x60048029000a)) (q (w 0xe41b485ef00b1 0x8942f784828017 0x2e01c800b090a 0x5aa017c51500a9) (w 0x8642aa8d8f01e6 0x23a020cd2f005e 0x318c7548d19004e 0x1040528371040e))) (q (q (w 0x1946638d3f04ea 0x1aa47fa8ae90732 0x14014831308d2 0x3400b80090002) (w 0x9e004800d217e 0x2f8c10c834310a5 0x1aa46af80db01be 0x86430a81c08083)) (q (w 0x34bc368824e8097 0x18ac4af83410c8e 0x114c016803480a7 0x2341f3816702d6) (w 0x22f4460804100a6 0x12c51783a11abe 0x1aa4622870b0e2e 0x35dc3cc4035901a)))) (q (q (q (w 0x153c1a186e701e6 0x1c5c02580351646 0x203438583a1188a 0x64a01ac6a9117a) (w 0x12e0ec81d30132 0x12c07c81370ff1 0xd7401c85d10066 0xd445c8adb051e)) (q (w 0x9c440838b08d2 0x1401480090002 0x261a019c00d002e 0x35c442988c301da) (w 0x1046d683e90502 0x2a3c6228a2f011a 0x357c38581510742 0x230440688bd0d52))) (q (q (w 0x215c1a6802e806b 0x6340ed8555072e 0x17bc61d86e90dde 0x22e400c8361071e) (w 0xfe445e880d08d2 0x328a00cc2cf02ba 0x1d944c386d30b1e 0xdfc4f284a30dce)) (q (w 0x2c8c565854f173a 0x2a3c6228035145e 0x6438581510742 0x22f43548d5f183a) (w 0xa40028033101a 0x240138001001a 0x2aa40184019802e 0x11a4006820f0bba))))))) (q (q (q (q (q (q (w 0x44068029000a 0x2400b8019004e 0x1aa455480e2804f 0x83c013802f9976) (w 0x5c00080190bba 0x222000c00d0012 0x1b8a00cc42f1e2a 0x2b3400c884303c2)) (q (w 0xa4000800508d2 0x25419583648033 0x9c26381d8804f 0x4e411882691512) (w 0x9e21783ef0256 0x1c2c022818503ad 0x21241408a8f0132 0xea4048849f1006))) (q (q (w 0x2bb445a8397075a 0x174c2ec81e105fa 0x21343fe8adb0ba2 0x3400c86a9004e) (w 0x4002842f076a 0x4a400b80090052 0x5200cc009002e 0x26a4808401587da)) (q (w 0x259c674402783c2 0x25947f183df14d6 0x3400a86a91352 0x10bc0048713002e) (w 0x57400280290002 0x12d457640318032 0x31f2019c1e1073a 0x29dc42985d1184e)))) (q (q (q (w 0x2a3c6228a2f0e2e 0x357c7fa870b0742 0x174417e40358d52 0x106354884f0122) (w 0xaa424f8acb11b1 0x35ac56d85d115da 0xd4020826907ba 0x9a42dc86a921da)) (q (w 0x421781e10082 0x3400480050052 0x600c80170062 0x42ee820f005d) (w 0x5c00480190062 0x545d64001801a 0x1b8c1f68530800b 0x400c01c4009885e))) (q (q (w 0x65c04c8a44801b 0x218200bc1d303b2 0xdfc17940198296 0xbe1bc8ba08053) (w 0x2018c03b119d 0x1444040358c7e 0x19dc2a78162800b 0x444088c11192)) (q (w 0xe400a80268077 0x1ca40408a14804f 0x1f92020c00114aa 0x7846338aed0972) (w 0x19da022c6bd0116 0x9c440803b095a 0xa5477b40278002 0x104c382819b198a))))) (q (q (q (q (w 0x22e41ae840d0806 0x141948a590116 0x57402b802714fa 0x111c82640058002) (w 0x10d418088c71172 0x95c01c804502ba 0x40ae81e90306 0x11621a88b8804f)) (q (w 0x11404580ad1105 0x16002802714fa 0x1e1c6df8aff19d1 0x9e000842f1936) (w 0x230425690c70ced 0x42ee888105c6 0x5486380268097 0x11200ac15d0096))) (q (q (w 0x2204194846512ce 0x6b2013c00100ae 0x92c1d58e3121de 0x125c66f88910f1e) (w 0x31140c189950a06 0x175c34d869f182a 0x1c6c38c85d10bbe 0x10d435e88830e16)) (q (w 0x15c607842f004a 0x2012c00102ba 0x1ac40ab804597d2 0x1400a8027004a) (w 0x23347018598800b 0x23434d8679097a 0x15c394850b059a 0x186a00ac001059e)))) (q (q (q (w 0x1d943d882190fae 0x27443fc4025898a 0x1304013ca150ada 0x16ec08284170b0e) (w 0x2fd4012858d161e 0x2e742a78c63093e 0x230405a80691596 0x40ae8057002a)) (q (w 0x22e453e800a8097 0xb3c1fc804b037a 0x54460404b82ba 0x51200ac5dd05c6) (w 0x23341908c4b0366 0x19e41b98b250a7a 0xb34020869b04d2 0xb3c02b87290a16))) (q (q (w 0x2b72020c001101a 0x14e0ae81830186 0x5ac08681ff00a9 0x5245878d6502d2) (w 0x14c463405580d2 0x23040348bf500aa 0x203402580150082 0xea452d401588d2)) (q (w 0xba020c00100ae 0x319c46b8e2f0066 0x78436686e10d7a 0x305438b402f8002) (w 0xe3444484970ba2 0x1af4366802f0e16 0x40f08c67181e 0xb3413480b0805f)))))) (q (q (q (q (q (w 0xce00080570a16 0xea41ee805f0e09 0xcc46c404b8002 0x2d45db86cf0096) (w 0xbc358837314fa 0x40f083d700ae 0x76404080d480a7 0x7a40f083d704ae)) (q (w 0x2482029c0530002 0x1b840828e070082 0x2bfc607850b11b2 0x83c2ee8aa9218e) (w 0x155c0da40558002 0x1b346b589951c5e 0x174444440598002 0x16438589fb071a))) (q (q (w 0x319c60786bd0d9a 0x41c40340598002 0x346c40888d912da 0x3e6c6c28c491cf6) (w 0x14a202dc37314fa 0x4ec4bc8ce91ad6 0x10f202ec001181e 0x17468d8a8f1a5a)) (q (w 0x4145ee8c291ea6 0x20402d842f00b2 0x14c02a8001086a 0xc2a002c005002a) (w 0xadc0d8826706b6 0x1fe433982b4802b 0x1c142b6856b00ee 0x15c45d830902ca)))) (q (q (q (w 0xba029c00102ba 0x10c4604402f8862 0x1560008c0f03c2 0xa940c0816507b9) (w 0x402b832914b2 0x7840ae843100aa 0xfec53e8bac80ab 0x16e02a815d008a)) (q (w 0x26c5388a7d11a5 0x15402d82cf07f6 0x23ba02dc15d03c2 0x327c10785dd1552) (w 0x15ac64782aa80bb 0x296433b8753056a 0x460780570652 0xa5c0b281e280bf))) (q (q (w 0x3342031c15d110a 0x56456088f5038e 0x1c2c38c871b0d36 0x17447788d300d2) (w 0x324c02ec0010a16 0x17c1fd80630f0e 0x18e000815d181e 0x22141528e010e85)) (q (w 0x1b60008c9f0bba 0x2214402820d0485 0xf6a036c06d008a 0x1741d4804108c2) (w 0x404088ef00d2 0x9a43148bc080bb 0x431c04088ef00ba 0xdbc4d2405d8002))))) (q (q (q (q (w 0x1b416783fb00ba 0x574029805b00c6 0x4145764005800a 0xb8c54d849f0ba2) (w 0x3a9c71740539596 0x78445a86cd1036 0x148a02dc0010d7a 0x206c4ca8e2f0aae)) (q (w 0x435e88b50d9a 0x25e4010870480bb 0x16c029805d0276 0x242858899124e) (w 0x233c02b8c0f085e 0x2f7c16d40098002 0x3840348b9d0d9e 0x41b98057124e))) (q (q (w 0x15e42c08a1880a7 0x37c41ed8b2b058a 0xfb432f80210a16 0x15c1948a59054a) (w 0x9bc53c405b8002 0x14c166839f048a 0x202ec00100ae 0x15ac277406397b2)) (q (w 0x13d4330406d8bca 0x11f44998eeb0be2 0x15c03683dd07b6 0x541f4406f8002) (w 0x24cc061893d0292 0x1bc09d81271036 0x239c1d0815d00da 0x560008057086a)))) (q (q (q (w 0x4ec330894b1215 0x15c00a80210972 0x204493906d0002 0x16c44c837300ba) (w 0x4467815d0012 0x5b402f89a08013 0x142c1068927183e 0x5940ae8c0f00aa)) (q (w 0x376a00ac00111fa 0x249c6178bc103c2 0x22641b7805d0102 0x59400a804507f6) (w 0x14467800911fa 0x1ffa002c00102ba 0x142c2db829900a2 0x3312004c0010e52))) (q (q (w 0x15ac009856b003a 0x8c401c80870e0a 0x560008057025a 0x1c14360856b004d) (w 0x2bfc45c841d06ba 0x560008057002a 0x66419982630ff1 0x242c0e985ef02c6)) (q (w 0x4b41bc80731c5e 0x231400080390462 0x4b41188039010e 0xc6200ec0091182) (w 0xd744e8802796aa 0x457f88b90806 0x40406781d280ab 0x21c14c82ad0ff2))))))))) (q (q (q (q (q (q (q (q (w 0x4b41188039003a 0x15c2a7801500aa 0x5600080091182 0x7600080572129) (w 0x274400e829914f1 0x402b806d142a 0x22e468689fa80ab 0x15438187b70806)) (q (w 0x400a85b5047e 0x54c1638674802b 0x2ec0be89ff13d6 0x16b41f9812d0462) (w 0xb1433440558002 0x135402a8cc50992 0xa1402b832914b2 0x1ac403d405b8002))) (q (q (w 0x2c202ed0c707e6 0xb3457582690d9e 0xdcc59188c10a16 0x15c02e88810d62) (w 0xd54462405d8002 0xa540288cc508c6 0x15c1948a5900c6 0x22e2028c0010b6a)) (q (w 0x22043588967009a 0x5600a805d00a2 0x3c1a01dc2cf0075 0xec440804d8876) (w 0xc2400488c11176 0x29a40f480d88013 0x242da84a91172 0x211c00a88bb0612)))) (q (q (q (w 0x1c12004c005101a 0x1fda00ac3a90392 0x319c1ef85ad055e 0xfbc09989d905f6) (w 0xeac036403b8002 0x1a6c02c801d1486 0x2124017896715fe 0x15c607842f002a)) (q (w 0x10d442440518002 0x14602886b112ce 0x166000842f1935 0xabc35889671ad5) (w 0x1641eb8e7107be 0x176000813307de 0x4cc1f78b2500b1 0x1c1202cc05d0bba))) (q (q (w 0xa6c17d8cc50792 0xd5c2da805d855e 0x15c02883ef00b2 0x1460008009000a) (w 0x212c02b80150639 0x2724421405f8002 0x212c3fe805f008a 0x197c03e83da808b)) (q (w 0x29641f882a50156 0x409980570652 0x18e0ef888480bf 0xbc57f8b0511a5) (w 0x24c484a402f80c6 0x1be0008c0f00ae 0x1444037804914d1 0xf140008057005e))))) (q (q (q (q (w 0x15c370802f0b6a 0x144022805f0266 0xbe0008009000a 0x1be00081330635) (w 0x12e14b804b00c5 0xf941f4834d0031 0x1c6415b86f5182e 0x1c1447a86cf022e)) (q (w 0x1046248aeb0052 0x1ac44b388d30752 0x18a402b881511de 0x1244e440198002) (w 0x402b804b0032 0x66037805f0266 0x1ac45988eeb0221 0xa60008133078a))) (q (q (w 0x1440228019005d 0x3c42004c0050012 0x206c03086d701ca 0x9a414d82dd1906) (w 0x1a84113802107b6 0x312467f86ef0d36 0x41b988390a9e 0x16d402e83888033)) (q (w 0x15c01883ef0032 0x249c02f88990266 0x6600088cf00de 0xf0a010c04d11f9) (w 0x2ecc223801d0d36 0xea4382856d150e 0x17c44c837d00ae 0xbe0008133078a)))) (q (q (q (w 0x8401785451765 0x2264493801911fa 0x233c42d805f00de 0x3e3a002c0050012) (w 0x2600082971352 0x200cc4ad0001 0x19840004021854a 0xc632d8000805f)) (q (w 0x2022c4b90001 0x1afc000404b8cae 0x1462ab8000809b 0x202ec29b0001) (w 0xa54000405f855e 0x18e329800080c3 0x2038c65f0001 0x2eec000407394b2))) (q (q (w 0x1de775800080eb 0x203dc7b70001 0x4034000407d8eb2 0x216128800080ff) (w 0x2044c68b0001 0x2a1c000408b91da 0x23e33d8000811b 0x2048c50b0001)) (q (w 0x19a40004093859a 0x26601a83be812b 0x204dc6850001 0x15c000409d8c6e) (w 0x2863a1800080af 0x2052c3290001 0x20400040a98fb6 0x2ae56080008103)))))) (q (q (q (q (q (w 0x10e2056cb030001 0x295400040af806a 0x2d612f80008163 0x205dc0351139) (w 0x4bc00040c18e52 0x3162bb80008187 0x2064cb170001 0x19dc00040cf848a)) (q (w 0x356704800081a7 0x206bc7ff0001 0x1d4c00040d98532 0x37e4e8800081b7) (w 0x2070c8c90001 0x1a0400040e393be 0x39e607800081cb 0x2074c51f0001))) (q (q (w 0xa8400040ed9046 0x3ce156800081e3 0x207acaf90001 0x19540004097812e) (w 0x3e6142800081ef 0x2081c6bd0001 0xe7c000410782c6 0x33606680008213)) (q (w 0x2085ce2f0001 0xd429b410d86ce 0x62328000806b 0x125a088c051005d) (w 0xb1c1774115812e 0x89411a8083017e 0xe41bc819903a6 0x1dc1c5805700e6)))) (q (q (q (w 0x20e09280d3014a 0x45e050810700e1 0x1c208cc27719dd 0xb4c312411b80ee) (w 0x2842968070823b 0x212050c0a500ae 0x2162da84d503d2 0x295c41b8d830dcd)) (q (w 0x1a6c4b3806514b6 0x1c405580450af6 0xcca022c09100ae 0x65424b85ef04c6) (w 0x173c08580630202 0x15c1bc8a5b0b12 0x162201cc5690072 0xba032c56900ee))) (q (q (w 0x17442bd871f0d36 0x16ec022803900ca 0x162a01cc09100ae 0x1a6c00e404580ee) (w 0x105c02285d10e3e 0x29442140398072 0x33642ee8d15019a 0x43041cc83130072)) (q (w 0x28442140398732 0xc4c01c8b2d01d6 0xde45a04039800a 0x24c2c480510cf2) (w 0x3c402b80190182 0x19607980d9198a 0x1424038c1990b9d 0xc2055ccc506f2))))) (q (q (q (q (w 0x19e424c808b00ee 0x3cc06c80f100ae 0xe647b480388117 0xb140554039800a) (w 0x2940398df10236 0x2fc2055c09100ae 0x333c7478d5b1cfe 0x336405540cd9e36)) (q (w 0x14066884b003e 0xed401c83f70626 0xe6002881f000a 0x2ae070810701a5) (w 0x20c04f82c5092d 0x1324052807301a6 0x7a4005818307f2 0x682041c09100ae))) (q (q (w 0x173c1b480e18202 0x1b42f2883f0646 0x294039811b0ad6 0x345442140eb80ae) (w 0x3ac4b9810f0ffa 0x125a08fc3b50106 0x46c162856b00e2 0x29403980d31be2)) (q (w 0x1c60f4809100ae 0x5a092c003006d 0x21240fe828f084a 0xac42180ef153e) (w 0x7a403881251096 0xed401c811f07ee 0x33842844017800a 0xb142b5806d0bca)))) (q (q (q (w 0x2940398df10236 0x29a2015c09100ae 0xac01b80030ffa 0xed408f83f7002e) (w 0xb2a00bc039000a 0x6f4015cad304ee 0x2ea4402881280e3 0x2841fc80710d62)) (q (w 0x5c01c8005076a 0xc59688428073 0x5c01c80a1006e 0x2c40454017800a) (w 0x2b4c00240398126 0x5e389801704d2 0x123409b854b0215 0x32445e83b119b2))) (q (q (w 0x24242b480410e0a 0x15c41a896111aa 0x213424a84930922 0x25ec2464041802e) (w 0x294148811b00e6 0x235426d8069110e 0x15c0488901106a 0x125424784930922)) (q (w 0x39c56988bc80e3 0x5c426807104d2 0x2c603484da80e3 0x240405880a1110d) (w 0x123c24887130122 0x1c60388017109a 0x8448080b1110d 0x1c440f88bd0102))))))) (q (q (q (q (q (q (w 0x1244247884d0082 0x2b2c4604017802e 0x1692020c881108e 0x40c39584970b02) (w 0x2d2038c0e91492 0x206074872b1426 0x153c058cba5005d 0x2304440849f06e6)) (q (w 0x127c05840e78082 0x2c62a78acb06e6 0x30bc0f0840707b9 0x43c03240ef82ca) (w 0x24413489f5020a 0xdcc5e7803280cb 0x30434d8065006a 0x34aa019c85b099e))) (q (q (w 0x5240f28b0f1aee 0x1a46318bf5004a 0x2ac44c90d3173a 0x19600283990a9e) (w 0x2ae0528057022d 0x14c44c81039ed2 0xcc49380650a9e 0x5c42d80050732)) (q (w 0xe44c580348067 0x5c1cc84cf0122 0x239c1ae83928073 0x20c07583a707f2) (w 0xc47e800d076a 0x2a006c01710b6 0x3c44fa83f9021e 0x23f41da800d04d2)))) (q (q (q (w 0x2e00b885b0006 0x46444c8f690141 0xcc01c89270016 0x5c42d80050732) (w 0x37c03880f48017 0x16ec68b400d81d2 0x1f42c68b0f198a 0x127c6318bf5004a)) (q (w 0x1042a78069173a 0x3406f88c11102 0x3a406080e500ae 0x23bc22e8080804b) (w 0x304012800301c6 0x100c5a2402581d2 0x297c061803f04b2 0x30400c80750ad6))) (q (q (w 0xeb404440338122 0x8466286790186 0x24401980cf0212 0x6a019c0570126) (w 0x297c03a401b9c2a 0x3ec04d801b020e 0x18466287f90186 0x15c05280730156)) (q (w 0x39c1b9906c8037 0x23042a7801b1102 0x6e019802500ae 0x1dc2b58c8f0229) (w 0x2940398021011e 0x2f476a402180ae 0x25a467b8cfb0d36 0x2c447740398866))))) (q (q (q (q (w 0xfe0778039110a 0x30c5e0816511dd 0x17c0048cc506e6 0xfc1fd826900ba) (w 0xcc00d80210072 0x30a004c02500ae 0x9a466283b9072e 0x2940398091018a)) (q (w 0xcfc451401b80ae 0xc08781e711de 0x6e00d803992e6 0x2a413488250561) (w 0xe41da80190122 0x2601280090036 0x153c79d852b1715 0x84428884b1086))) (q (q (w 0x211c0198b8f001a 0x2b200dc00900ae 0x3141dd8803020a 0x29403983990152) (w 0x9a4055402180ae 0x84428854f15a6 0x38c003884a8043 0xe6401088431316)) (q (w 0x2932003c0090036 0x1002004c5090202 0x7dc08088bb0342 0xc8c52681650816) (w 0x3c3c82c807500da 0x82c61780b48037 0x398c02b801b0a6a 0x6e78780e920b2)))) (q (q (q (w 0xc8c52681f701c1 0x435c2008db900da 0x6c1da8003016a 0x19fc82c8f0f009a) (w 0x15c00580071cc6 0x60c17389088007 0x245c42680071cc6 0xba001c0170006)) (q (w 0x134837400784d2 0x5e45e80048017 0x3cc6628a3101a9 0x16dc048826901b2) (w 0x304200dc0170006 0x245c00a88d50e16 0x5602b8005002e 0x142408080ff03f5))) (q (q (w 0x1c1419b80bf140e 0x15ac03c82c7058a 0xe2c08d82f505da 0xfcc052807301e2) (w 0x352010c00300ae 0x3cc2b584990242 0x244045867901b2 0xc02b85b70126)) (q (w 0x29c0638c7e804b 0x1d3c3f48ac900d6 0x39fc01687b90176 0x2b4c4b98d5b1a5a) (w 0xb62a7800302ba 0x222a01cc0570c25 0x94016c887005a 0x25ec284403f8042)))))) (q (q (q (q (q (w 0x10602b80df003a 0x1c7c2e885dd0021 0xee2008c69b00a2 0x33141348705072e) (w 0x1b0400880df0082 0xc02b835d083a 0x345408e8ac88083 0x2bc38588d511b2)) (q (w 0x9b46968e7f0176 0xe6456983bb04fa 0xc0ae8d5b0082 0xfc01080250626) (w 0x25d4134801c807f 0x1c64082869b078a 0xc441870b0776 0x179431040418732))) (q (q (w 0x345426e88d480a7 0x10c21a80410626 0xfe0018021007e 0xa4408d897b092d) (w 0x29403980f101a6 0x1dc003404180ae 0x1c141cb883f0772 0xa3c00880df198a)) (q (w 0x1e0018057084a 0x7c0038b050059 0x332003c03f0082 0xc4c4b388d311aa) (w 0x15c05280010023 0x137451d89b68087 0x220c46a84b680bb 0x356c6968e7f00ba)))) (q (q (q (w 0x10c00f83131d1e 0xfc00d80070732 0x189a003c015076a 0x173c05981ef0a82) (w 0x2142b585e50316 0x3c402080db0236 0x16d402b80f9014a 0x1ec284401b8006)) (q (w 0xfe2b5897b0192 0xfc03b881f005d 0xbe02b80030b6a 0x1a6c0288b312171) (w 0x16d402b803f005e 0x235468a40438006 0x11477281e91106 0xe641dd8105078a))) (q (q (w 0x16d400d83130086 0x1e00a8003000e 0x25ec284802701bd 0x6e20e835d0d82) (w 0x6c49980770221 0xe6402b83b904d2 0x10401289270a9e 0x2e42268f068037)) (q (w 0x94493801b11fa 0x20e400a80411132 0x13b200dc007122e 0xadc1688589093e) (w 0x57402b862506f2 0x9e2b581050006 0x2a3c0338faf0795 0x145c58a80d08083))))) (q (q (q (q (w 0x104564809909f2 0x31c43a4878b0f5a 0xee45478f3f1b3a 0x25cc27b90d10732) (w 0x9c04389328083 0x4140208231040a 0xc4b983b921a2 0x249c2a788990732)) (q (w 0x310447e8021004a 0x6c4738839122e 0x24ca00dc015000e 0xfc017802180a2) (w 0x9600185b500ae 0x36402580cb1035 0x8406f801d0116 0x310447e823f00a6))) (q (q (w 0x6c2da802511ce 0x15c0038839122e 0x5a003c0150006 0x28200ac00300b2) (w 0x1204264809505be 0x3e4118840d00aa 0x4407800307e6 0x35a000c057014a)) (q (w 0x30404882691462 0xb200dc0030b6e 0x54000801b1752 0x282000c00706ba) (w 0x262c165401b903e 0x400a83990036 0x153c0814001800e 0x245c00282cf006a)))) (q (q (q (w 0x544c58898802b 0x448b80050732 0x11c4804001800e 0x245c475806f06ee) (w 0x560018005002e 0x1dc28285930061 0x3314382883f0762 0x29403980a100c2)) (q (w 0xacc00f402180ae 0x7e00a8ba90042 0x5400f86b10021 0x8459688988023) (w 0x9662088e6803f 0x20e448b88fd003e 0x1c00080150022 0x5c01489168003))) (q (q (w 0x40038003000a 0x465d482b2800b 0x8421a8037003e 0xf200ac005000e) (w 0x16c1f981cf09be 0x13a00bc003047e 0xc11f85b50056 0x1400383b5002e)) (q (w 0x1a000c001002a 0xda00bc0050036 0x245c01240118022 0x5c01b80111072) (w 0x1c00280150002 0x3b52002c0e30003 0x17ac75282151552 0x144c3968ec90ba2)))))))) (q (q (q (q (w 0x304002842b12c6 0x22e2003c00101d2 0x4645d8881180a 0x221c4428c411105) (w 0x545828036802b 0x39411e80110626 0x1c0898057001a 0x411e8003000a)) (q (w 0x1e219803a800b 0x28c2ae88db01b9 0x294006c0230136 0x22041b980fc8023) (w 0x1401988c10022 0x1ec000858d000e 0x5e00185ad0ad2 0x400280f90021))) (q (q (w 0xc2d6856900f6 0x33dc4c5888e8023 0xc2d68421007e 0x5c02b8a5b072e) (w 0x4600880050002 0x68200bd09b0001 0x266c2598a4d06d2 0x1346dc85eb0646)) (q (w 0x16b40038011002e 0x1e00080030b1a 0x3e405280730019 0x4002800300ae) (w 0x1d4596888e801b 0x10847518cfb19ee 0x38546fc40118df6 0xdcc377869b0e46)))) (q (q (q (w 0xcc46088810a9e 0x6e0068001000a 0x24405485670561 0x400180190b6e) (w 0x93401c4019800a 0x3b4c031801f813e 0x1346dc856b0bd6 0xe6400c84c9002e)) (q (w 0x3400880570036 0xc0008005000e 0xf7c07b80388023 0x2adc1f783ab0992) (w 0x4403781330866 0x40018007001a 0x1e00080030246 0x29342d081550341))) (q (q (w 0x17ac01f84b31336 0x1fea006c5690b5a 0xebc1d887a11576 0x1dc68940118e26) (w 0x1c00280112132 0x16b42b4807b14b6 0xc0008057001a 0x15c404b8314801b)) (w 0x15a403d800d0266 0x3600180570b5a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2064486),(1,1245286),(2,835628),(3,1581158),(4,1139531114261790852),(5,139104127500466),(6,14429241441),(7,1139531665695604884),(8,626455695217632433321513066541),(9,14631403653),(10,7084387486197692563462),(12,110512999563366),(14,129757003153510),(15,8560307179179027529830),(31,1017933926806020249),(36,11274821639),(38,16980484301),(41,120411020066912),(43,1859686),(49,15906709701),(57,127558516809861),(59,1786053),(63,9335043413074439995444),(70,116010624786578),(74,108862993907814),(75,14094344355),(78,129757942939750),(82,15637749862),(90,139101107363904),(91,1071980969417031782),(97,14094319718),(118,139104126615593),(124,13490266265),(133,120958292754565),(134,139102851899488),(150,10268876828),(197,8080646784069481005085),(211,7084401006900702191645),(249,88521357598816),(281,88520954478620),(294,115459929432166),(339,1139531115402567827),(354,92919941062758),(527,139100906020892),(544,103),(612,14362935495),(644,120407396073604),(730,14563876960),(1339,409607),(1368,53330676416541),(1373,53330676391965),(1425,59380138057776),(1503,33551602663442038795665414),(1568,297273313494212614),(1607,124259512262803),(1634,14161297540),(1756,119860459159732),(1802,16980476123),(1863,6510092305),(1874,16980353052),(1892,139103053545536),(2103,14631403698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2478455 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x5e00180f90031 0xb1466280090185 0x3400b84c9012a 0x402b80a500e6) (w 0x1340088db88013 0x30c0048077013a 0x1cc04a82c5198a 0x140018057014a)) (q (w 0x400b800d0992 0x4c40854009800e 0x6e70a80008033 0x3a00fc057003d) (w 0xc096801b00c6 0x15ac00f85eb0a0e 0x3400b84c90012 0x54440401b8002))) (q (q (w 0x93405b86cf01da 0x1cac03182a70a12 0x4400f801b034e 0x30c1cb8a770032) (w 0xc02b856b0bd6 0x1c00684c9000a 0x3600b80010012 0x4b40d383bb00fd)) (q (w 0x4403b8589020a 0xc06183970032 0x340008007000a 0x2e005872a802b) (w 0x23044808c4111b1 0x1a841a68bbe8033 0x642a78b230dda 0x124239846d0412)))) (q (q (q (w 0x2d41bb841f1d1e 0x3400a87030016 0x5c0028009000e 0x2d41bb8ab10002) (w 0x1400a87030016 0x260068001000e 0x36e4009801120dd 0xc00680090bfa)) (q (w 0x2600380050002 0x30c04b810b0a11 0x15c2b585eb191e 0x72005c0030266) (w 0x3c2b6808d009a 0x2c03b81330b12 0x2aec764400b8006 0x4004800b1d4a))) (q (w 0x8ca002c007000a 0x14c01f81f30316 0x15c00285b5021a 0x22080010006) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h106 h111 h117 h120 h122 h123 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3897,(R u1 Z5 1),(R u1 Z5 1)⟩,Z761,(R (R Z1469 u30 30) u157 157),(R u106 Z2374 106)⟩,⟨⟨Z188,Z3981,Z188,Z188⟩,Z880,Z1653,Z2676⟩,⟨⟨(R u65 Z430 65),Z4079,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1049 u5 5),(R u37 Z1883 37),(R u121 Z2943 121)⟩,⟨Z597,(R u56 Z1202 56),(R u106 Z2161 106),Z3489⟩⟩,⟨⟨⟨Z35,Z3915,Z35,Z35⟩,Z782,Z1530,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4002,(R Z296 u69 69),(R Z296 u69 69)⟩,Z903,Z1724,(R u56 Z2757 56)⟩,⟨⟨(R u106 Z470 106),Z4106,(R u106 Z470 106),(R u106 Z470 106)⟩,(R (R Z1102 u30 30) u150 150),(R Z1931 u166 166),Z3204⟩,⟨(R Z646 u69 69),(R u57 (R u27 Z1248 27) 57),(R (R Z2219 u111 111) u123 123),Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3939,(R u65 Z70 65),(R u65 Z70 65)⟩,Z804,Z1546,Z2547⟩,⟨⟨Z334,Z4022,Z334,Z334⟩,(R u27 Z935 27),Z1787,Z2797⟩,⟨⟨Z494,Z4147,Z494,Z494⟩,(R u7 Z1137 7),(R u101 (R u71 Z1988 71) 101),Z3322⟩,⟨Z682,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3670⟩⟩,⟨⟨⟨Z157,Z3961,Z157,Z157⟩,(R u65 Z853 65),Z1589,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,Z998,Z1845,(R u56 Z2863 56)⟩,⟨Z548,Z1182,Z2064,Z3386⟩,⟨(R u7 Z713 7),(R u27 Z1353 27),(R Z2351 u42 42),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3901,(R u1 Z17 1),(R u1 Z17 1)⟩,Z768,(R Z1473 u157 157),Z2389⟩,⟨⟨Z261,Z3986,Z261,Z261⟩,Z884,(R Z1657 u128 128),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z443,Z4087,Z443,Z443⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1898 101),(R u57 Z3111 57)⟩,⟨Z605,Z1213,(R (R u106 Z2168 106) u122 122),Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3920,(R u1 Z40 1),(R u1 Z40 1)⟩,Z790,Z1534,Z2488⟩,⟨⟨(R u7 Z306 7),Z4006,(R u7 Z306 7),(R u7 Z306 7)⟩,Z907,(R u106 Z1749 106),(R u56 Z2764 56)⟩,⟨⟨Z477,(R Z4113 u63 63),Z477,Z477⟩,Z1109,(R u101 Z1935 101),(R (R Z3208 u125 125) u128 128)⟩,⟨Z653,(R u121 Z1268 121),(R u106 Z2250 106),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z809,(R u27 Z1554 27),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),Z4027,(R u7 Z341 7),(R u7 Z341 7)⟩,Z956,Z1813,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u27 Z503 27),(R Z4157 u63 63),(R u27 Z503 27),(R u27 Z503 27)⟩,(R u7 Z1146 7),Z2022,Z3327⟩,⟨Z693,Z1319,(R u37 Z2290 37),Z3701⟩⟩,⟨⟨⟨Z161,Z3966,Z161,Z161⟩,Z864,Z1606,Z2610⟩,⟨⟨(R u1 Z392 1),(R Z4064 u63 63),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1014,Z1865,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1187,(R u121 (R u106 Z2093 106) 121),Z3413⟩,⟨(R u7 Z722 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2359,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,Z772,(R Z1495 u125 125),Z2435⟩,⟨⟨(R Z270 u5 5),Z3991,(R Z270 u5 5),(R Z270 u5 5)⟩,Z891,(R u37 (R u1 Z1672 1) 37),(R u37 Z2706 37)⟩,⟨⟨Z454,Z4091,Z454,Z454⟩,Z1077,(R u37 Z1907 37),(R Z3129 u63 63)⟩,⟨Z626,Z1225,Z2185,Z3506⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z796,Z1538,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z319 71),Z4011,(R u71 Z319 71),(R u71 Z319 71)⟩,Z911,Z1754,(R u56 Z2768 56)⟩,⟨⟨(R u106 Z481 106),Z4128,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1123,(R u101 Z1939 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z665,(R u121 Z1280 121),Z2258,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z821 1),(R u27 Z1559 27),Z2577⟩,⟨⟨(R u71 Z361 71),(R Z4033 u63 63),(R u71 Z361 71),(R u71 Z361 71)⟩,Z971,Z1819,(R u56 Z2807 56)⟩,⟨Z520,(R u71 Z1163 71),Z2029,Z3353⟩,⟨Z700,Z1326,Z2329,Z3746⟩⟩,⟨⟨⟨Z178,Z3970,Z178,Z178⟩,Z869,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z401 1),Z4068,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1020,Z1869,(R u57 Z2923 57)⟩,⟨Z579,Z1194,(R u121 Z2106 121),Z3424⟩,⟨(R u71 Z736 71),Z1434,(R u106 Z2366 106),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z776,(R Z1499 u125 125),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z290,Z3997,Z290,Z290⟩,Z897,(R u101 (R u65 Z1698 65) 101),(R Z2722 u181 181)⟩,⟨⟨(R Z465 u42 42),Z4100,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1089,(R u37 Z1911 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z632,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,Z800,Z1542,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z328 71),Z4018,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u27 Z919 27),(R u106 Z1758 106),Z2772⟩,⟨⟨(R u106 Z485 106),Z4140,(R u106 Z485 106),(R u106 Z485 106)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),Z3317⟩,⟨(R (R Z676 u30 30) u142 142),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2267,Z3663⟩⟩,⟨⟨⟨Z141,Z3954,Z141,Z141⟩,(R u65 Z845 65),Z1581,Z2586⟩,⟨⟨(R u71 Z366 71),Z4053,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2850⟩,⟨(R Z544 u91 91),(R u71 Z1171 71),Z2048,Z3380⟩,⟨Z704,(R Z1337 u122 122),Z2343,Z3754⟩⟩,⟨⟨⟨Z184,Z3975,Z184,Z184⟩,Z876,Z1637,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z418 65),Z4073,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1025,(R u37 Z1876 37),(R u57 Z2927 57)⟩,⟨Z593,(R u56 Z1198 56),(R u106 Z2152 106),Z3446⟩,⟨(R u71 Z748 71),(R (R Z1444 u91 91) u124 124),Z2370,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3898,(R u1 Z7 1),(R u1 Z7 1)⟩,Z762,(R (R Z1470 u30 30) u157 157),Z2375⟩,⟨⟨Z189,Z3983,Z189,Z189⟩,Z881,(R Z1654 u128 128),Z2677⟩,⟨⟨Z436,Z4080,Z436,Z436⟩,Z1050,(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121)⟩,⟨Z598,Z1203,(R (R u106 Z2164 106) u122 122),Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z785,Z1531,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4003,(R Z298 u69 69),(R Z298 u69 69)⟩,Z904,Z1728,Z2758⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,Z1103,(R u101 Z1932 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R Z647 u69 69),(R u57 (R u27 Z1250 27) 57),(R Z2220 u123 123),Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3940,(R u65 Z71 65),(R u65 Z71 65)⟩,Z805,Z1547,Z2548⟩,⟨⟨(R u7 Z336 7),Z4023,(R u7 Z336 7),(R u7 Z336 7)⟩,Z940,Z1788,Z2798⟩,⟨⟨(R u27 Z496 27),Z4151,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1997 71) 101),Z3323⟩,⟨Z685,Z1315,(R u37 Z2284 37),Z3690⟩⟩,⟨⟨⟨Z158,Z3962,Z158,Z158⟩,(R u65 Z854 65),Z1594,(R Z2593 u122 122)⟩,⟨⟨Z386,Z4059,Z386,Z386⟩,Z1004,Z1848,(R u56 Z2869 56)⟩,⟨Z551,Z1183,(R u57 Z2076 57),Z3388⟩,⟨(R u7 Z714 7),(R u27 Z1358 27),(R Z2354 u42 42),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z769,Z1474,Z2395⟩,⟨⟨Z264,Z3987,Z264,Z264⟩,Z885,(R Z1658 u128 128),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z446,Z4088,Z446,Z446⟩,(R (R Z1073 u69 69) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u57 Z3112 57)⟩,⟨Z609,Z1219,(R (R u106 Z2169 106) u122 122),Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3923,(R u1 Z41 1),(R u1 Z41 1)⟩,Z791,Z1535,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z315 7),Z4007,(R u7 Z315 7),(R u7 Z315 7)⟩,Z908,Z1750,(R u56 Z2765 56)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1114,(R u101 Z1936 101),(R (R Z3209 u122 122) u125 125)⟩,⟨Z656,(R u121 Z1270 121),(R u106 Z2251 106),Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z811,Z1555,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),Z4028,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z964 u91 91),Z1814,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u27 Z509 27),Z4160,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u7 Z1148 7),(R u56 Z2023 56),Z3328⟩,⟨Z694,Z1320,(R u101 Z2311 101),Z3703⟩⟩,⟨⟨⟨Z162,Z3967,Z162,Z162⟩,Z865,Z1614,Z2613⟩,⟨⟨(R u1 Z395 1),Z4065,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1017,Z1866,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u56 Z1189 56),(R u121 (R u106 Z2096 106) 121),Z3415⟩,⟨(R u7 Z723 7),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z773,(R Z1496 u125 125),Z2439⟩,⟨⟨Z285,Z3992,Z285,Z285⟩,Z892,(R u37 (R u1 Z1677 1) 37),(R u37 Z2710 37)⟩,⟨⟨Z457,Z4092,Z457,Z457⟩,Z1080,(R u37 Z1908 37),Z3158⟩,⟨Z628,(R Z1231 u120 120),Z2188,Z3519⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3927,(R Z61 u130 130),(R Z61 u130 130)⟩,Z797,Z1539,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,Z913,(R u106 Z1755 106),(R u56 Z2769 56)⟩,⟨⟨(R u106 Z482 106),Z4129,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1124,(R u101 Z1940 101),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z667,(R Z1282 u91 91),(R u106 Z2260 106),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z833 u145 145),(R u27 Z1564 27),Z2579⟩,⟨⟨(R u71 Z362 71),Z4050,(R u71 Z362 71),(R u71 Z362 71)⟩,Z973,Z1822,(R u56 Z2810 56)⟩,⟨Z523,(R u71 Z1165 71),(R u56 Z2030 56),Z3359⟩,⟨Z701,Z1328,Z2332,Z3749⟩⟩,⟨⟨⟨Z179,Z3972,Z179,Z179⟩,Z871,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z402 1),Z4069,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1021,Z1870,(R u57 Z2924 57)⟩,⟨Z582,(R u56 Z1195 56),(R u121 Z2109 121),Z3425⟩,⟨(R u71 Z739 71),Z1437,(R u106 Z2367 106),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z777,Z1527,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z291,(R Z3998 u63 63),Z291,Z291⟩,Z899,(R u101 (R u65 Z1703 65) 101),Z2753⟩,⟨⟨(R Z466 u42 42),(R Z4101 u63 63),(R Z466 u42 42),(R Z466 u42 42)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1912 37),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z635,(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3936,(R u65 Z67 65),(R u65 Z67 65)⟩,Z801,Z1543,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z330 71),Z4019,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u27 Z922 27),Z1761,Z2773⟩,⟨⟨(R u106 Z486 106),Z4141,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),Z3318⟩,⟨(R (R Z678 u30 30) u142 142),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2274 u124 124),Z3665⟩⟩,⟨⟨⟨Z153,Z3958,Z153,Z153⟩,(R u65 Z847 65),Z1582,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z367 71),Z4054,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2855 u117 117) u120 120)⟩,⟨(R Z545 u91 91),(R u71 Z1172 71),Z2055,Z3382⟩,⟨Z705,(R Z1338 u122 122),Z2344,Z3756⟩⟩,⟨⟨⟨Z185,Z3978,Z185,Z185⟩,Z877,Z1638,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z421 65),Z4074,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1028,(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨Z594,Z1199,(R u106 Z2154 106),Z3449⟩,⟨(R Z754 u111 111),(R (R Z1445 u91 91) u124 124),Z2371,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3899,(R u1 Z9 1),(R u1 Z9 1)⟩,Z764,(R (R Z1471 u30 30) u157 157),Z2379⟩,⟨⟨Z190,Z3984,Z190,Z190⟩,Z882,(R Z1655 u128 128),Z2683⟩,⟨⟨Z440,Z4081,Z440,Z440⟩,Z1051,(R u101 Z1890 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z599,Z1209,(R (R u106 Z2166 106) u122 122),Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3917,(R u1 Z38 1),(R u1 Z38 1)⟩,Z787,Z1532,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,Z905,(R Z1734 u42 42),Z2760⟩,⟨⟨(R u106 Z473 106),Z4108,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1105,(R u101 Z1933 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R Z651 u69 69),(R u57 (R u27 Z1251 27) 57),(R (R Z2221 u111 111) u123 123),Z3613⟩⟩,⟨⟨⟨Z87,Z3941,Z87,Z87⟩,Z806,Z1551,Z2560⟩,⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,Z947,Z1791,Z2799⟩,⟨⟨Z497,(R Z4152 u63 63),Z497,Z497⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),Z3324⟩,⟨Z688,Z1316,(R u37 Z2285 37),Z3691⟩⟩,⟨⟨⟨Z159,Z3964,Z159,Z159⟩,(R u65 Z856 65),Z1595,Z2594⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,Z1010,Z1857,(R u56 Z2875 56)⟩,⟨Z557,Z1184,(R u57 Z2080 57),Z3390⟩,⟨(R u7 Z716 7),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u106 Z2356 106),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,Z770,Z1487,(R Z2406 u63 63)⟩,⟨⟨Z267,Z3988,Z267,Z267⟩,Z887,Z1659,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z451,Z4089,Z451,Z451⟩,(R (R Z1075 u69 69) u117 117),Z1905,(R u57 Z3123 57)⟩,⟨(R Z621 u5 5),Z1220,Z2170,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,Z794,Z1536,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z316 7),Z4009,(R u7 Z316 7),(R u7 Z316 7)⟩,Z909,(R u106 Z1752 106),(R u56 Z2766 56)⟩,⟨⟨(R u106 Z479 106),Z4118,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1115,(R u101 Z1937 101),(R (R Z3210 u122 122) u128 128)⟩,⟨Z659,(R u121 Z1271 121),(R u106 Z2253 106),Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z814 1),Z1556,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),Z4029,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z969 u91 91),Z1817,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u27 Z512 27),(R Z4161 u63 63),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u7 Z1149 7),(R u56 Z2025 56),Z3351⟩,⟨Z698,Z1322,(R u101 Z2320 101),Z3706⟩⟩,⟨⟨⟨Z163,Z3968,Z163,Z163⟩,Z866,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z396 1),Z4066,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1018,Z1867,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u56 Z1191 56),(R u121 (R u106 Z2100 106) 121),Z3417⟩,⟨(R u7 Z725 7),Z1431,(R u106 Z2362 106),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z774,(R Z1497 u125 125),Z2450⟩,⟨⟨Z287,Z3993,Z287,Z287⟩,Z894,(R u37 (R u1 Z1678 1) 37),(R u37 Z2712 37)⟩,⟨⟨(R Z462 u42 42),Z4094,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1083,(R u37 Z1909 37),Z3166⟩,⟨Z629,(R Z1232 u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3928,(R u65 Z63 65),(R u65 Z63 65)⟩,Z798,Z1540,Z2511⟩,⟨⟨(R u71 Z321 71),Z4015,(R u71 Z321 71),(R u71 Z321 71)⟩,Z914,(R u106 Z1756 106),Z2770⟩,⟨⟨Z483,(R Z4130 u63 63),Z483,Z483⟩,Z1126,(R u101 Z1941 101),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z670,Z1288,(R u106 Z2262 106),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z840 65),(R u27 Z1565 27),Z2580⟩,⟨⟨(R u71 Z364 71),Z4051,(R u71 Z364 71),(R u71 Z364 71)⟩,Z982,Z1825,(R u56 Z2813 56)⟩,⟨Z526,(R u71 Z1167 71),(R u56 Z2031 56),Z3372⟩,⟨Z702,Z1331,Z2333,Z3752⟩⟩,⟨⟨⟨Z181,Z3973,Z181,Z181⟩,Z873,Z1633,Z2626⟩,⟨⟨(R Z410 u137 137),Z4071,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1022,(R u37 Z1873 37),(R u57 Z2925 57)⟩,⟨Z588,Z1196,(R u106 Z2145 106),Z3427⟩,⟨(R u71 Z742 71),(R (R Z1442 u91 91) u124 124),(R u106 Z2368 106),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3913,(R u65 Z33 65),(R u65 Z33 65)⟩,Z778,Z1528,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z293,Z3999,Z293,Z293⟩,Z901,(R u101 (R u65 Z1704 65) 101),(R u56 Z2754 56)⟩,⟨⟨Z467,(R Z4102 u63 63),Z467,Z467⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1913 37),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z637,(R u57 Z1244 57),(R (R Z2196 u59 59) u171 171),Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3937 u63 63),(R u65 Z68 65),(R u65 Z68 65)⟩,Z802,Z1544,(R Z2537 u117 117)⟩,⟨⟨(R u71 Z331 71),Z4020,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u27 Z926 27),Z1765,Z2778⟩,⟨⟨Z487,Z4145,Z487,Z487⟩,(R u7 Z1132 7),(R u37 (R u7 Z1973 7) 37),Z3319⟩,⟨Z679,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3666⟩⟩,⟨⟨⟨Z155,(R Z3959 u63 63),Z155,Z155⟩,(R u65 Z849 65),Z1583,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2856 u117 117) u120 120)⟩,⟨Z546,(R u71 Z1174 71),(R Z2058 u120 120),Z3384⟩,⟨(R u7 Z707 7),(R Z1339 u122 122),Z2345,Z3757⟩⟩,⟨⟨⟨Z186,(R Z3979 u63 63),Z186,Z186⟩,Z878,Z1644,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z424 65),Z4077,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1032,(R u37 Z1880 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z595,(R u56 Z1200 56),(R u106 Z2156 106),Z3469⟩,⟨Z758,Z1447,(R u106 Z2372 106),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3900,(R u1 Z15 1),(R u1 Z15 1)⟩,Z765,(R (R Z1472 u30 30) u157 157),Z2383⟩,⟨⟨Z247,Z3985,Z247,Z247⟩,Z883,(R Z1656 u128 128),Z2689⟩,⟨⟨Z441,Z4083,Z441,Z441⟩,Z1054,(R u101 Z1891 101),(R u57 Z3110 57)⟩,⟨Z602,Z1210,(R (R u106 Z2167 106) u122 122),Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,Z788,Z1533,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z906,(R Z1737 u42 42),Z2762⟩,⟨⟨(R u106 Z476 106),Z4112,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1107,(R u101 Z1934 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z652,(R u57 Z1253 57),(R (R Z2222 u111 111) u123 123),Z3632⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,Z808,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),Z4026,(R u7 Z340 7),(R u7 Z340 7)⟩,Z950,Z1799,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u27 Z499 27),Z4156,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u7 Z1143 7),Z2011,Z3325⟩,⟨Z689,Z1317,(R u37 Z2287 37),Z3696⟩⟩,⟨⟨⟨Z160,Z3965,Z160,Z160⟩,Z859,(R Z1600 u91 91),Z2606⟩,⟨⟨(R u1 Z389 1),Z4063,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1011,Z1864,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u56 Z1186 56),(R Z2086 u42 42),Z3412⟩,⟨(R u7 Z720 7),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2358,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z771,Z1490,(R Z2408 u63 63)⟩,⟨⟨(R Z269 u5 5),Z3989,(R Z269 u5 5),(R Z269 u5 5)⟩,Z889,(R u37 (R u1 Z1666 1) 37),(R u37 Z2703 37)⟩,⟨⟨Z452,Z4090,Z452,Z452⟩,Z1076,(R u37 Z1906 37),(R u57 Z3124 57)⟩,⟨(R Z625 u5 5),Z1222,Z2181,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,Z795,Z1537,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4010,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z910,(R u106 Z1753 106),(R u56 Z2767 56)⟩,⟨⟨Z480,Z4120,Z480,Z480⟩,Z1121,(R u101 Z1938 101),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z661,(R u121 Z1279 121),Z2256,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z817 1),(R u27 Z1558 27),Z2573⟩,⟨⟨(R u7 Z344 7),Z4032,(R u7 Z344 7),(R u7 Z344 7)⟩,Z970,Z1818,Z2806⟩,⟨⟨Z515,(R Z4167 u63 63),Z515,Z515⟩,(R u71 Z1158 71),(R u56 Z2028 56),Z3352⟩,⟨Z699,Z1325,(R (R Z2325 u111 111) u125 125),Z3745⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z868,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z398 1),Z4067,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1019,Z1868,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨Z573,Z1193,(R u121 Z2102 121),Z3422⟩,⟨(R u71 Z733 71),Z1432,Z2365,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z775,(R Z1498 u125 125),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z289,Z3994,Z289,Z289⟩,Z895,(R u101 (R u65 Z1692 65) 101),(R u37 Z2714 37)⟩,⟨⟨(R Z464 u42 42),Z4099,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1088,(R u37 Z1910 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z631,Z1235,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z799,Z1541,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z327 71),(R Z4016 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z917,Z1757,Z2771⟩,⟨⟨(R u106 Z484 106),(R Z4131 u63 63),(R u106 Z484 106),(R u106 Z484 106)⟩,Z1127,Z1957,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨(R (R Z675 u30 30) u142 142),Z1296,(R u106 Z2264 106),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z843 65),(R Z1577 u63 63),Z2583⟩,⟨⟨(R u71 Z365 71),Z4052,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z1831,(R Z2832 u63 63)⟩,⟨(R Z540 u91 91),(R u71 Z1169 71),Z2033,Z3376⟩,⟨Z703,(R Z1336 u122 122),Z2339,Z3753⟩⟩,⟨⟨⟨Z183,Z3974,Z183,Z183⟩,Z875,Z1635,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z415 65),Z4072,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1023,(R u37 Z1875 37),(R u57 Z2926 57)⟩,⟨Z591,(R u56 Z1197 56),(R u106 Z2148 106),Z3445⟩,⟨(R u71 Z745 71),(R (R Z1443 u91 91) u124 124),Z2369,Z3867⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3914,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z780,Z1529,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨(R Z295 u69 69),Z4001,(R Z295 u69 69),(R Z295 u69 69)⟩,Z902,Z1712,(R u56 Z2755 56)⟩,⟨⟨Z469,Z4103,Z469,Z469⟩,(R (R Z1100 u30 30) u150 150),(R u37 Z1914 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z644,(R u57 Z1245 57),(R (R Z2217 u111 111) u123 123),Z3609⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3938 u63 63),(R u65 Z69 65),(R u65 Z69 65)⟩,Z803,Z1545,Z2541⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4021,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u27 Z932 27),Z1773,Z2796⟩,⟨⟨Z493,(R Z4146 u63 63),Z493,Z493⟩,(R u7 Z1135 7),(R u37 (R u7 Z1974 7) 37),Z3321⟩,⟨Z680,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2278 37),Z3668⟩⟩,⟨⟨⟨Z156,Z3960,Z156,Z156⟩,(R u65 Z851 65),Z1588,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,Z997,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2862 56)⟩,⟨Z547,(R u71 Z1175 71),(R Z2060 u120 120),Z3385⟩,⟨(R u7 Z710 7),(R Z1340 u122 122),Z2349,Z3769⟩⟩,⟨⟨⟨Z187,Z3980,Z187,Z187⟩,Z879,Z1649,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z427 65),(R Z4078 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1046 u5 5),(R u37 Z1882 37),(R u121 Z2942 121)⟩,⟨Z596,(R u56 Z1201 56),(R u106 Z2158 106),Z3488⟩,⟨Z759,(R (R Z1468 u30 30) u157 157),(R u106 Z2373 106),Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
