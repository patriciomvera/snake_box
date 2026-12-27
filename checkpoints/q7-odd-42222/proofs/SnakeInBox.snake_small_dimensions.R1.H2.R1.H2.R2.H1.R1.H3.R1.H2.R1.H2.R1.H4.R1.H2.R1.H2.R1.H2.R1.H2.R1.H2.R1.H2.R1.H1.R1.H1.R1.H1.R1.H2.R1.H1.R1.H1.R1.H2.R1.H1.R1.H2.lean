import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 1679555) (lf 3195139)) (node (lf 385041) (lf 7449468967) (lf 118211594469526) (lf 3252619)) (node (lf 6715326495144419672198) (lf 279255615845777434) (lf 1013430876934635680) (lf 13892812828)) (node (lf 53328528744465) (lf 35738289045536) (lf 139104127590573) (lf 2080950))) (node (node (lf 2483200005) (lf 1384489) (lf 13758931085) (lf 3293455)) (node (lf 3288604689) (lf 35737416572945) (lf 14698569883) (lf 12483354682)) (node (lf 118757994471560) (lf 106115557187765) (lf 55531981545509) (lf 13892911144)) (node (lf 123708011454621) (lf 1728707) (lf 7315529777) (lf 12885549120))) (node (node (lf 1368199) (lf 1044931881915957384) (lf 6510223377) (lf 3309861)) (node (lf 3025491222364862709779) (lf 3959840803) (lf 6241755165) (lf 15435874311)) (node (lf 121506840682651) (lf 139100905971885) (lf 531485236082262086) (lf 14362706006)) (node (lf 8338730055520019054755) (lf 918844288368394372) (lf 549504032302579762) (lf 15301640259))) (node (node (lf 92919001391241) (lf 130304812916909) (lf 6241804309) (lf 3244363)) (node (lf 3556941829) (lf 29140413874196) (lf 53332690034775) (lf 117657945423896)) (node (lf 6375596055) (lf 140200686117039) (lf 128108541542568) (lf 125356405981236)) (node (lf 125905692565667) (lf 43985364631560) (lf 8389607532) (lf 15435874383)))) (node (node (node (lf 1204357) (lf 100616656707747) (lf 119860593524930) (lf 3285391)) (node (lf 385055) (lf 16040468655) (lf 123709622395033) (lf 10201653272)) (node (lf 18143619751945) (lf 549471593488007194) (lf 1013430876934635680) (lf 126454307012636)) (node (lf 87046201075363972919820304) (lf 106115624304816) (lf 138554371571884) (lf 109963645616186))) (node (node (lf 13221568645) (lf 26391030841352) (lf 8707854109071898083468) (lf 3211543)) (node (lf 10805715085) (lf 97318524526761) (lf 68725987057755) (lf 1105987)) (node (lf 10404368998033204142098) (lf 103916399665309) (lf 55531914428452) (lf 126455112319016)) (node (lf 123708011454609) (lf 55530505183301) (lf 7382630448) (lf 125357211287616))) (node (node (lf 22541666230281) (lf 102816082665643) (lf 1008921229322191048) (lf 3309867)) (node (lf 29138736029715) (lf 12148170915) (lf 139103322218715) (lf 2080903)) (node (lf 990879889489084556) (lf 9298023808194401632412) (lf 131407277777063) (lf 16912842876)) (node (lf 55528894275619) (lf 98530627489893313900199942) (lf 15168323762) (lf 16913031292))) (node (node (lf 6198790635083801870468) (lf 8707709976289488486564) (lf 6174687252) (lf 3178833)) (node (lf 47830836387863) (lf 12148162724) (lf 12913148743045081579550) (lf 138548666662936)) (node (lf 12819112095) (lf 140200551866551) (lf 7315742763) (lf 12483739706)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 16980476124) (lf 2080975)))) (node (node (node (lf 1335431) (lf 127005875314855) (lf 6241755205) (lf 3178761)) (node (lf 1302673) (lf 12819226791) (lf 1794139) (lf 11275395112)) (node (lf 17593863929864) (lf 105015911211163) (lf 6778806307) (lf 98967321215016)) (node (lf 106113677910169) (lf 106115489988768) (lf 7449927727) (lf 123157785346106))) (node (node (lf 882795696314450053) (lf 97318121824393) (lf 909391) (lf 3195163)) (node (lf 14026940553) (lf 97318390276241) (lf 68725718605853) (lf 1105999)) (node (lf 120409073885339) (lf 139100906021021) (lf 1062977070778040516) (lf 1491116)) (node (lf 2885984291) (lf 6778626117) (lf 974931) (lf 13422362691))) (node (node (lf 79791760533807327459983364) (lf 102266259726498) (lf 712787) (lf 3178821)) (node (lf 3556941843) (lf 12282388627) (lf 123709890863261) (lf 98966247473176)) (node (lf 990895282853224588) (lf 1432179320012783646) (lf 1044962122311188646) (lf 105565196386356)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 8389615723) (lf 117661166649416))) (node (node (lf 86321394720901) (lf 8707709976289488437388) (lf 531476438915366982) (lf 3211615)) (node (lf 87421443301523) (lf 105015642742935) (lf 53332689952801) (lf 98966515908636)) (node (lf 35736342749213) (lf 140200551833759) (lf 7315742821) (lf 13423263816)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 139104060407996) (lf 138552827412566)))) (node (node (node (lf 873787397950718084) (lf 6715398561535624495238) (lf 14832771277) (lf 3162383)) (node (lf 1187857) (lf 1450033) (lf 8255168603) (lf 12080701492)) (node (lf 972865490711134344) (lf 855787295844221082) (lf 15369789603) (lf 11274838056)) (node (lf 106113677893785) (lf 680003) (lf 131407076245678) (lf 17047175226))) (node (node (lf 319495) (lf 792726454291169416) (lf 1712209) (lf 3211553)) (node (lf 7674638256168252833928) (lf 1466419) (lf 68725987057741) (lf 15033171975)) (node (lf 1286173) (lf 106115557073053) (lf 1062975421309026468) (lf 1597612)) (node (lf 11208532131) (lf 112713432342661) (lf 1007667) (lf 14362001475))) (node (node (lf 110510650499205) (lf 95119232770189) (lf 14698602707) (lf 3227975)) (node (lf 3556974613) (lf 1482805) (lf 1008927827197264028) (lf 10201096216)) (node (lf 4228128799) (lf 140200686117051) (lf 128108608659625) (lf 12080242740)) (node (lf 95119098552483) (lf 44535120453701) (lf 8255135803) (lf 14362001487))) (node (node (lf 95118293049477) (lf 4228259887) (lf 118761685926086) (lf 3342687)) (node (lf 118209782161559) (lf 100617260679318) (lf 53332622835744) (lf 10469531676)) (node (lf 53328528777241) (lf 35738356162593) (lf 7315693645) (lf 15033876576)) (node (lf 8412526040113757855906) (lf 876623) (lf 17114710206) (lf 138553498501216))))) (node (node (node (node (node (lf 286727) (lf 17047535718) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 1794253) (lf 3227907)) (node (lf 647185) (lf 7449600047) (lf 123709622509769) (lf 3187075)) (node (lf 7896026205551422750854) (lf 549473243359494186) (lf 123709823844512) (lf 117658213859356)) (node (lf 53330676293657) (lf 4362469408) (lf 130307497500845) (lf 105565599039546))) (node (node (lf 4630683653) (lf 26940786647049) (lf 15906611405) (lf 3326223)) (node (lf 5436088337) (lf 4362477609) (lf 120960977617050) (lf 12885426183)) (node (lf 1269787) (lf 106115557187757) (lf 59930162274341) (lf 117659019165736)) (node (lf 106113677861009) (lf 1859779) (lf 7382859856) (lf 13893107776))) (node (node (lf 1630343) (lf 1044931881915941000) (lf 101553310987325458780586000) (lf 3211559)) (node (lf 10403111059) (lf 3959840787) (lf 8389369885) (lf 16912449543)) (node (lf 121506572230797) (lf 139100905971869) (lf 531485236082262054) (lf 15033794656)) (node (lf 1351717) (lf 1026932878448541828) (lf 1859795) (lf 15302418532))) (node (node (lf 110511187435657) (lf 130304007577741) (lf 5570600981) (lf 3260747)) (node (lf 83417800140907063963435012) (lf 3557064724) (lf 53332690034719) (lf 123155503644696)) (node (lf 6375858207) (lf 140200686117023) (lf 128108407095464) (lf 126455917625396)) (node (lf 125906229436579) (lf 43985364615176) (lf 8389607516) (lf 16912449615)))) (node (node (node (lf 1335429) (lf 127004935774371) (lf 5436448837) (lf 3293443)) (node (lf 647199) (lf 11745452199) (lf 123159866687688) (lf 10469212167)) (node (lf 17593863946260) (lf 4501284809600976371738) (lf 1859683) (lf 138548935098396)) (node (lf 88521357631641) (lf 106115624304800) (lf 1957999) (lf 12482895930))) (node (node (lf 11074117765) (lf 26391030824968) (lf 663631) (lf 3227927)) (node (lf 14026940557) (lf 106114751783085) (lf 53332555816989) (lf 1597575)) (node (lf 87421711769747) (lf 139100906021045) (lf 59380406452260) (lf 138549740404776)) (node (lf 8265006124671624773776) (lf 6778593349) (lf 7248412720) (lf 126456722931776))) (node (node (lf 40134926016521) (lf 102815948431523) (lf 941365585509941392) (lf 3211583)) (node (lf 1677893651) (lf 12148170899) (lf 123709890977949) (lf 85772107743256)) (node (lf 990895282853224602) (lf 1564735) (lf 131407143297191) (lf 2080940)) (node (lf 29139809902597) (lf 98531217785703672605851654) (lf 974951) (lf 2080835))) (node (node (lf 7379382255801213173892) (lf 8707655931444491223180) (lf 5503483924) (lf 3211601)) (node (lf 47830836371475) (lf 103366241173668) (lf 1843297) (lf 17046896664)) (node (lf 12819095707) (lf 140200551866543) (lf 7449960547) (lf 12886392896)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 16980476092) (lf 123159664394326)))) (node (node (node (lf 1335443) (lf 100617059360931) (lf 7315497029) (lf 3211529)) (node (lf 1433745) (lf 16040452263) (lf 6376104027) (lf 1409031)) (node (lf 88520954929289) (lf 102816351084699) (lf 7181492323) (lf 12215189544)) (node (lf 123705863954585) (lf 1597507) (lf 13503516619794991923246) (lf 125356808634426))) (node (node (lf 1105927) (lf 128104984289447) (lf 1712335) (lf 3277083)) (node (lf 11879587985) (lf 106114751766673) (lf 6510321741) (lf 1695879)) (node (lf 120409073868947) (lf 106115557138605) (lf 1062977070778040484) (lf 12483657786)) (node (lf 3422855203) (lf 6778560517) (lf 974899) (lf 13423370312))) (node (node (lf 79791760605864921497911300) (lf 97318390292645) (lf 745555) (lf 3227973)) (node (lf 29139004497941) (lf 12550824099) (lf 139103322218653) (lf 12215058456)) (node (lf 1302559) (lf 106115691405495) (lf 1071984270166769830) (lf 12080144436)) (node (lf 10773132748219717271556) (lf 8486430125394151096454) (lf 8389615707) (lf 123158724870216))) (node (node (lf 95117487743109) (lf 1433647) (lf 531476438915366934) (lf 3244383)) (node (lf 100615582834835) (lf 855784546461073558) (lf 53332555735073) (lf 12215091228)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 8389501035) (lf 1491023)) (node (lf 125906229502117) (lf 647245) (lf 2089198) (lf 17047404630)))) (node (node (node (lf 1089541) (lf 8486285992611741450374) (lf 14027432077) (lf 3211535)) (node (lf 2214731785) (lf 35737416622121) (lf 4501428942933745877018) (lf 1490951)) (node (lf 118757994471574) (lf 855787295844155546) (lf 15504007331) (lf 13087604776)) (node (lf 123705863938201) (lf 811075) (lf 139654017433774) (lf 12885450816))) (node (node (lf 581639) (lf 1044931881915957412) (lf 6510223437) (lf 3244321)) (node (lf 1204243) (lf 3959857203) (lf 53332555702301) (lf 15033491552)) (node (lf 51129237069845) (lf 139101174472877) (lf 1062977070777794724) (lf 13423181896)) (node (lf 11476967587) (lf 125907571875973) (lf 811091) (lf 14362894422))) (node (node (lf 92919001325701) (lf 130303739125925) (lf 14430134419) (lf 3342663)) (node (lf 29139004465157) (lf 29140480991253) (lf 1135030266232520860) (lf 13087473688)) (node (lf 6375612447) (lf 106115691372719) (lf 128108608430249) (lf 13893009460)) (node (lf 99517145063587) (lf 44535120437257) (lf 2072701) (lf 15033172047))) (node (node (lf 112711552966797) (lf 7449485359) (lf 118761685926038) (lf 3211631)) (node (lf 100615985488019) (lf 104465886920854) (lf 53332488618016) (lf 13087506460)) (node (lf 35736342732817) (lf 35738289045536) (lf 8389501005) (lf 15302312036)) (node (lf 8412526040113757855876) (lf 876635) (lf 17114710206) (lf 17047486560))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047715964) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846892702916925472774) (lf 1794255) (lf 3252619)) (node (lf 253959) (lf 11879702699) (lf 123709622509721) (lf 3219847)) (node (lf 1253401) (lf 549473243359494170) (lf 123709823778976) (lf 123155772080156)) (node (lf 53330676293649) (lf 106115691323553) (lf 139104127393965) (lf 12482797626))) (node (node (lf 4630814725) (lf 26391030841380) (lf 14832738445) (lf 3195157)) (node (lf 5436219409) (lf 3288670225) (lf 1810525) (lf 12886007872)) (node (lf 50031738724379) (lf 139101174472891) (lf 59380406698052) (lf 123156577386536)) (node (lf 123705863905425) (lf 1613893) (lf 7382859824) (lf 117660629778496))) (node (node (lf 1122313) (lf 1342130966160039970) (lf 123709085556881) (lf 3227943)) (node (lf 14161240211) (lf 12282405043) (lf 68725718491165) (lf 16912539772)) (node (lf 121506840682637) (lf 139100905906333) (lf 531481387455791142) (lf 15302230116)) (node (lf 29139809902627) (lf 1630279) (lf 1859763) (lf 15435874371))) (node (node (lf 110512261177481) (lf 130304812884133) (lf 6241689621) (lf 3293515)) (node (lf 1237015) (lf 103366241173668) (lf 53332690001951) (lf 125354526933016)) (node (lf 10805829787) (lf 105015911309487) (lf 7449976939) (lf 138550545711156)) (node (lf 99517413531813) (lf 128107668906181) (lf 68727664902236) (lf 16913129596)))) (node (node (node (lf 1597573) (lf 100617059377319) (lf 6241787981) (lf 3326211)) (node (lf 647215) (lf 12819226795) (lf 119311374549144) (lf 10470088732)) (node (lf 13745371906056) (lf 105016045559987) (lf 6913040483) (lf 17046929436)) (node (lf 106113677910173) (lf 869299194305052832) (lf 7449960551) (lf 13893058618))) (node (node (lf 13221601413) (lf 97318121824421) (lf 647239) (lf 3277079)) (node (lf 10805715081) (lf 106114751783081) (lf 8389369947) (lf 13422362631)) (node (lf 102815008792731) (lf 103916399599773) (lf 128108474425541) (lf 17047027752)) (node (lf 1335331) (lf 4899512325) (lf 1007735) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 95669055742114) (lf 1008921229322190992) (lf 3277119)) (node (lf 29139004465171) (lf 12550856883) (lf 139103053766813) (lf 92369177608216)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 1071984270166999238) (lf 12215287860)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 974935) (lf 2080963))) (node (node (lf 7379454313395251101828) (lf 8707709976289488486540) (lf 6174572564) (lf 3244369)) (node (lf 10256524826167014998022) (lf 12617949348) (lf 53332690051153) (lf 92369446043676)) (node (lf 12819095703) (lf 140200551866527) (lf 8255299691) (lf 1491011)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 16980345020) (lf 125358687682646)))) (node (node (node (lf 1597587) (lf 127005875298467) (lf 7315628109) (lf 3227913)) (node (lf 1433759) (lf 16040583343) (lf 8255152219) (lf 1409159)) (node (lf 119307817394327) (lf 7010609527555859234970) (lf 6913024035) (lf 102265856147496)) (node (lf 123708011454623) (lf 565315) (lf 140203773452463) (lf 126456320278586))) (node (node (lf 73735) (lf 97318121808009) (lf 1695943) (lf 3326235)) (node (lf 14027071633) (lf 106114751733905) (lf 8389402717) (lf 14362001415)) (node (lf 981871590655615122) (lf 106115557138589) (lf 8707908163813707907236) (lf 12886310976)) (node (lf 6644080675) (lf 97926681079912863791333380) (lf 1007715) (lf 1695811))) (node (node (lf 84122371432581) (lf 97318390292621) (lf 679955) (lf 3342661)) (node (lf 1946361877) (lf 12550824083) (lf 139103053652125) (lf 102264782405656)) (node (lf 2214846491) (lf 106115691405487) (lf 1071983720075411622) (lf 13087703092)) (node (lf 10773348921001831055364) (lf 8486466157489704943750) (lf 8389615675) (lf 138551887888456))) (node (node (lf 95118293082253) (lf 3288719403) (lf 531472590289027094) (lf 3277151)) (node (lf 118207768879251) (lf 104465887019174) (lf 53332622934096) (lf 102265050841116)) (node (lf 53330676293663) (lf 9371810785588751483038) (lf 68726792478821) (lf 1695926)) (node (lf 125905692565637) (lf 745549) (lf 17114710206) (lf 125359358771296)))) (node (node (node (lf 2483101701) (lf 8486322024707362447494) (lf 14832738501) (lf 3244303)) (node (lf 3288473609) (lf 3288719401) (lf 14832853203) (lf 1491079)) (node (lf 118757524684936) (lf 846779546229620890) (lf 1876069) (lf 109962437656616)) (node (lf 106113677893777) (lf 1614019) (lf 7449976913) (lf 13087801408))) (node (node (lf 1122439) (lf 8560081976655523119240) (lf 6510223433) (lf 3178789)) (node (lf 1543675923) (lf 3557187619) (lf 68725987057693) (lf 15301640199)) (node (lf 414348759850500116) (lf 139101174472861) (lf 1892455) (lf 1409103)) (node (lf 15235063971) (lf 125907840311429) (lf 811059) (lf 15033172035))) (node (node (lf 110511187370117) (lf 130303739125901) (lf 14698569875) (lf 3162443)) (node (lf 1946329093) (lf 3557179428) (lf 1135028616763637916) (lf 109961363914776)) (node (lf 2080595991) (lf 106115691372703) (lf 128108474212521) (lf 117659824472116)) (node (lf 125905424130211) (lf 43985364631620) (lf 68727732019293) (lf 15301640271))) (node (node (lf 139271) (lf 7449468971) (lf 972895731106496662) (lf 3285391)) (node (lf 118209782145171) (lf 855784546461073558) (lf 123709890961617) (lf 109961632350236)) (node (lf 53330676293661) (lf 4362584112) (lf 68726792429645) (lf 15436529766)) (node (lf 1368103) (lf 12175328519692063703106) (lf 3162371) (lf 138553766936676))))) (node (node (node (node (lf 1106053) (lf 10847144907794593103878) (lf 1794243) (lf 3260675)) (node (lf 385031) (lf 12819243183) (lf 119311441666201) (lf 10200743943)) (node (lf 18143619768329) (lf 549473243359428634) (lf 123709555343520) (lf 125354795368476)) (node (lf 87046200935750735069642768) (lf 869299194305052832) (lf 130307430383788) (lf 13087752250))) (node (node (lf 11074084997) (lf 22542538801160) (lf 15906480269) (lf 3277077)) (node (lf 2951695242168969035784) (lf 4362477585) (lf 6510321755) (lf 1597447)) (node (lf 50031738707987) (lf 103916399665325) (lf 59380406698020) (lf 125355600674856)) (node (lf 123708011454617) (lf 5167980613) (lf 60480387940400) (lf 123158187999296))) (node (node (lf 22541666164741) (lf 96218878664867) (lf 123709085524113) (lf 3309863)) (node (lf 945853788618670227) (lf 12550840499) (lf 105181121531399715726917660) (lf 2080775)) (node (lf 846764701413228684) (lf 9298023808194401697948) (lf 531485236082032678) (lf 15436447846)) (node (lf 55528088969251) (lf 56630687899719) (lf 1728691) (lf 16912449603))) (node (node (lf 110512261243017) (lf 6936768500368374268044) (lf 6174687300) (lf 3342667)) (node (lf 47830433718291) (lf 12617949362) (lf 12913153249393756454942) (lf 126454038577176)) (node (lf 10805829783) (lf 105015911309471) (lf 7315742819) (lf 17047126068)) (node (lf 95119098552453) (lf 128107668971721) (lf 8389492828) (lf 2080847)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 7315529805) (lf 3350935)) (node (lf 9961593105864873607174) (lf 16040452267) (lf 123159866572952) (lf 11274616839)) (node (lf 17593863946248) (lf 105015911276699) (lf 7181475939) (lf 11544100904)) (node (lf 123705863954589) (lf 106115624206496) (lf 7449960495) (lf 117660227125306))) (node (node (lf 13221798021) (lf 92919941079177) (lf 778319) (lf 3326231)) (node (lf 11879456905) (lf 106114751766697) (lf 6241869853) (lf 13422878792)) (node (lf 102814874558611) (lf 139100906021037) (lf 130307766132933) (lf 12081004596)) (node (lf 2617548835) (lf 55530236715013) (lf 974947) (lf 17047224384))) (node (node (lf 79790579942186610048679940) (lf 102266259734699) (lf 1728595) (lf 3350935)) (node (lf 1946329107) (lf 12282388643) (lf 139103322218701) (lf 11543969816)) (node (lf 990895282651873420) (lf 35738356244511) (lf 1071984270166999206) (lf 102266661453876)) (node (lf 55528088969221) (lf 127008023060679) (lf 7986798679) (lf 13422420040))) (node (node (lf 1155085) (lf 8707709974640019669132) (lf 1761367) (lf 3277149)) (node (lf 10256777031044682629126) (lf 100617327796375) (lf 53332690051105) (lf 11544002588)) (node (lf 1318945) (lf 140200551833775) (lf 1941613) (lf 1597622)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 139104060407996) (lf 126458199326806)))) (node (node (node (lf 1597603) (lf 127005875364007) (lf 14027432133) (lf 3326217)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 6241869851) (lf 12080021511)) (node (lf 87971199107208) (lf 855787295844221098) (lf 15504023779) (lf 105564391079976)) (node (lf 88521223381137) (lf 581699) (lf 139654017630414) (lf 138550948364346))) (node (node (lf 188423) (lf 128104447385737) (lf 1958095) (lf 3178785)) (node (lf 14027202705) (lf 864788446912544912) (lf 6510321693) (lf 14362402902)) (node (lf 981886983952621714) (lf 139101174472885) (lf 1044961022799544484) (lf 1409091)) (node (lf 2886000675) (lf 125907840344261) (lf 1007699) (lf 1597519))) (node (node (lf 92918464454789) (lf 103915460059301) (lf 6107619411) (lf 3211591)) (node (lf 1677893637) (lf 6863008549520194945170) (lf 1135030266232520908) (lf 105563317338136)) (node (lf 2214846487) (lf 106115691405471) (lf 128108608659657) (lf 109963242962996)) (node (lf 10773348927598900822020) (lf 1646665) (lf 8255266875) (lf 17047289928))) (node (node (lf 112711552868493) (lf 3288719399) (lf 531476438915268630) (lf 3318163)) (node (lf 100615985504407) (lf 104465887019158) (lf 53332622934048) (lf 105563585773596)) (node (lf 35736342732825) (lf 1581121) (lf 8389501029) (lf 14362787926)) (node (lf 125906229436549) (lf 745551) (lf 2089150) (lf 126458870415456)))) (node (node (node (lf 4630585349) (lf 8486322024707295297670) (lf 15906480325) (lf 3260687)) (node (lf 5435957257) (lf 4362477615) (lf 14832853147) (lf 12482723847)) (node (lf 972865490711134344) (lf 855786745484361882) (lf 59930162520101) (lf 11274936360)) (node (lf 123705863938193) (lf 1630403) (lf 7449747505) (lf 109964048269376))) (node (node (lf 1237127) (lf 1044928033423917192) (lf 53331750363153) (lf 3227941)) (node (lf 1812111379) (lf 3557187603) (lf 8389369933) (lf 15301927012)) (node (lf 88521223397517) (lf 103915996946589) (lf 61029808365607) (lf 1695916)) (node (lf 11476983971) (lf 1026932878649893058) (lf 679987) (lf 15033983072))) (node (node (lf 110512261111941) (lf 97318390243469) (lf 981902380672499858) (lf 3195211)) (node (lf 3557007381) (lf 3557179412) (lf 1135030266232406172) (lf 10201194520)) (node (lf 4228112407) (lf 140200686117047) (lf 128108541542600) (lf 123157382692916)) (node (lf 99517413499043) (lf 40136872591368) (lf 68727664902236) (lf 15302516836))) (node (node (lf 253969) (lf 4228243495) (lf 118761685827734) (lf 3309935)) (node (lf 118209782210711) (lf 1531963) (lf 123709823844560) (lf 10469629980)) (node (lf 35736342700049) (lf 4362584096) (lf 139104127590605) (lf 16912924796)) (node (lf 25841275035683) (lf 1695949) (lf 3187075) (lf 17047519332))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ae25584e109ed 0x12ee21d84bb09f5 0xe32403c3ab08cd 0x25a404c3390342) (w 0x9b2405c19f031e 0x1782188c32d0622 0xcdc2f5480d8baa 0x180c3408660901f)) (q (w 0xdca408c00507fa 0x1022409c0910126 0xb7240ac4c9099e 0x181430148178576) (w 0x1a1430d4603800a 0x1816002808f0c02 0xdfa40cc17d06fd 0x6ec128481b8306))) (q (q (w 0xb7a0ddc27104da 0x73416e481d8576 0x6540d48096903f 0x208e25e84f69043) (w 0x2096047860f0c45 0x1d413848278cb6 0x20ae25285de9053 0x17da416c1a5012d)) (q (w 0x132c204482f86be 0xb4400c483189a2 0x20d60bb83829067 0x20de16582c90031) (w 0x20e628b85590a9d 0x20ee25b817d09ed 0xb9a41ec0f305ed 0xd2c2fb483f8596)))) (q (q (q (w 0x210e28c85c89083 0xff430d86850cbd 0x16442c68845811e 0x15740f6823e908f) (w 0x12240d3811e9093 0x213619b85ec9097 0x213e3c386a10031 0x17c2428c1e50e89)) (q (w 0x16042f548538b02 0x18c6342863090ab 0x154242bc4b708d9 0x12942f74859879e) (w 0x217626185e690b7 0x17aa42fc45108d5 0xf0a430c5810676 0x218e1f783ed082e))) (q (q (w 0xb92432c3590bed 0xab404b486783b6 0x82416782f890d3 0x21b60b4809690d7) (w 0xb3c1794287850e 0xd6c17d486f8412 0x25a439c20d10e3 0xe7c1f6435786ae)) (q (w 0x21de00c8875873a 0xbda43cc50d0a51 0x152c2fd487b85a2 0x21fe2ea85e290fb) (w 0xf3c23e48818986 0x22162fb87fa9107 0x8fa443c34105c9 0xdc417b48898422))))) (q (q (q (q (w 0x22360ef88869117 0x7cc447c5810a65 0x224e0ef82ea9123 0x8fa44ac33b0bd9) (w 0xa3404b489783ba 0xb5416980189133 0x227610680969137 0x227e1b08363012d)) (q (w 0x92418d48a18716 0xd0c2f648a3812e 0x17b2453c4d3114b 0xd9417948a989a6) (w 0xbda456c20d1157 0xcc42f648af86d2 0x22ce15480969163 0xc6418e81691131))) (q (q (w 0x22d615683889133 0x199a1abc35506ad 0xbda307c3fd0c1e 0x92c18e48b786ce) (w 0x22ee09680969173 0x1eba419c2cf1065 0xda43d748bd8bee 0xdac1b68096917f)) (q (w 0x8e414485fa9183 0x64c0b488849187 0x231610682f8910b 0xc62463c365062d) (w 0x197c1fe48c9864e 0x232e1e784808cbf 0x22ea466c56f0be1 0x92446348bb8492)))) (q (q (q (w 0x4b41b38318918f 0x23464638097119f 0x11ea469c5b90bc5 0x92c18b48d5889e) (w 0x23660d3839091af 0x236e0cc819b0f4d 0x237616f85bf08d5 0x237e1ef809f07b9)) (q (w 0xc5a470c45108e5 0x238e2cd8295051e 0x23961ea855b07a1 0x239e15384410b55) (w 0x149a474c6850c01 0x3e444148eb8a1a 0x17fc32e83fc9107 0x2cc14480968bff))) (q (q (w 0x197607b80968513 0x25a476c45908f1 0x7bc11f48ef8166 0x23ce2bb85e091e3) (w 0xd4430f867d0c99 0xb1c172464d811e 0xad41c748f58642 0x108c20448f78346)) (q (w 0x7e400581fa91f3 0xb341a9831883f3 0x23ee06c82e283f7 0x23f629385b50bc1) (w 0x145c1e785570aa1 0x240607c82f891ff 0x20b2481c43d07c1 0xa41e0482d8326)))))) (q (q (q (q (q (w 0x8fc2998537083e 0xf142aa490583de 0x241e2d483dd0b16 0x17962f285b50a4d) (w 0x17a2484c3bb0a6d 0x134086490b902a 0xa2c0df8250921b 0x244603d8270921f)) (q (w 0x18261fe86090cc5 0x8e2331c20905e9 0x36423549138226 0x245e2ac8532922b) (w 0x200a48cc0f905ed 0x134088491b8b96 0xbd248fc179123b 0xeac23649218696))) (q (q (w 0x24961d5885e9247 0x11aa493c2a30705 0x248a494c5290b76 0x24b606f892b896e) (w 0x892497c1830215 0xeac295493183fa 0x24d607c847c9267 0xdd249bc50d0a49)) (q (w 0xdfa49cc0910126 0x19841fe493b82ee 0x24f607e82f88cc3 0x247a49fc43d09f5) (w 0x108429c491f81aa 0x250e0f982ea9283 0xe0a4a2c45108d1 0x84417a494782fa)))) (q (q (q (w 0x252e142824e9293 0x23c33486830c31 0x253e17b8780929b 0xb9230dc61b011d) (w 0x15dc29249518666 0xacc155809692a7 0x255e1e3854492ab 0x11a24acc1fd0451)) (q (w 0x2576170895b8b7e 0x24da4afc43d07c5 0x16dc23449378756 0x258e25a846892c3) (w 0x259628985151021 0x179a4b3c06707d9 0x36408849698aee 0x25b619a82ec92d7))) (q (q (w 0x1d2a4b7c0d30221 0x25ce3868971867e 0x1d9a4bac2ed01aa 0x4444ba897792d6) (w 0x1ac4bac02702de 0x1b2405680450dd6 0x1f3441b82e892f3 0x8dc02f89770d92)) (q (w 0x1e024bdc16f008a 0x249c3d7497d858a 0x25ec4ba806892ff 0x2b402286eb12f2) (w 0x5a417b49758d92 0x1e0405688c5012e 0x43c07286c90fd2 0x1b243e68069106e))))) (q (q (q (q (w 0x2b40b780450dd6 0x231643f879880d3 0xba24bcc5d511e5 0x1a4013897b92fa) (w 0xbdc148886c80d3 0x1fa43c0886d85f2 0x43c05680e50d92 0x43e375816f008a)) (q (w 0x43c3b382b9103d 0x43e02f872d00d2 0x1d2a4bec5c705ed 0x20dc17389818682) (w 0x1b243e6806900ba 0x260e1a2874a906f 0x19c0c8897f0e59 0x11441b8976930b))) (q (q (w 0x253a41bc6eb02de 0x1e024a7c16702d2 0x20dc02e894f1066 0xb7a41bc6c90f9a) (w 0x20542f6494f81a6 0xbb240ac7cd0fd2 0x7341154987866e 0xb1c19382ea9313)) (q (w 0x5bc022896e9317 0x26344c286ea931b 0x14dc3ff498582de 0x20cc0138029021e) (w 0x25d43c082f70b8a 0x1c340c586c90f9a 0x1d9c0b38169130a 0x199c1fe410f80d2)))) (q (q (q (w 0x174c2e8840f0ccf 0x179c2f184fb0c9e 0xa8414d808f0c46 0x1fec3d784bd0706) (w 0x20b40c8872d0e1a 0x201408780670316 0x1f9c36487e9106e 0x2540b786c70f96)) (q (w 0x25bc3b3410f82a6 0x1bac0b7804500d2 0x1fa4364880b0e1a 0x178a0c9c0950326) (w 0x25da311c5d5097a 0x5bc02286eb00d2 0x202e151894680d3 0x37c419c95b05bd))) (q (q (w 0x1c3425b893e906f 0x64c3fd80690316 0x1a608787d702de 0x51c24e842509ad) (w 0x146c2e4410f8296 0x256e2f987ae8327 0x179a30ac6810c29 0x25d62bb896f896a)) (q (w 0x12329c6810ca5 0x5424bbc6830bfa 0x11c24c2c075032e 0x90222bc45709c2) (w 0x92c0e0498d80ca 0x7641258266931f 0x264e1d589289323 0xb7a4cac3690bed))))))) (q (q (q (q (q (q (w 0x1a8404b499791a6 0x266e2d982de9333 0x23c24cec0d9132d 0x84417d48f180be) (w 0x137c20184da933f 0x137e46982dc89b7 0x268610785950a9d 0x268e200840709ad)) (q (w 0x119a4d2c45108e9 0x2e24d3c5e30b6e 0x227c2fb49a980c2 0x3e408f49ab888e) (w 0x26be2238506935b 0x26c61b78371012d 0xbe24d9c2f10471 0x21a24dac47b0b8e))) (q (q (w 0x20bc36b49b7856a 0x26ee4d585069373 0x26f61ae835b012d 0x26fe0cc81a709b5) (w 0x22724e0c0f3022d 0x227617b82f501ee 0x14d60f485170a69 0x14a24e1c0f508f5)) (q (w 0x119a231c5bb08c6 0xaac1c649c588a2 0x26ea4e3c89f012e 0x20c437a49bb8906) (w 0xe741e147878f0e 0x109403a84dc8787 0x1d40a349c98172 0x27362e687769397)))) (q (q (q (w 0x273e1ff840509ad 0x226a4e8c49f0631 0x127c4e8814700f2 0x22ee45d826c93a7) (w 0x274c26b8425028e 0x27564e789a309b6 0x274c4ea842309ad 0x1d124eac9a309b6)) (q (w 0x63445149d7839a 0xce44e789d50282 0x127c0a348a389b6 0x2e420c84d713b3) (w 0x26fc159806300ea 0x276e2ed84db0672 0x176c4e7889f0f01 0x277e1ac86c893bb))) (q (q (w 0x27764ed869d13b9 0x187a4f0c87f0ed1 0x26fc1c6461f8cfa 0x277426d833913c7) (w 0x51a4f2c76b0bb6 0x4b44f3c31b04aa 0x136c04b89e113d3 0x1a7425285db139e)) (q (w 0x27a64f4809693c3 0x276c4f282ab13c1 0x26fc26d833913ba 0x276e39885db0ed6) (w 0x135c21183110375 0xacc03a8147093e 0x136c19c8093033a 0x227c3cc41bb8bb6))))) (q (q (q (q (w 0x278643f86a113bb 0x6ec4f089df06ad 0x27962ed89cf094a 0x276c252899d0da5) (w 0x12244df89ae93b7 0x27b6072811a93d7 0x13724f7c4330a0d 0xd5a1ffc3ff080a)) (q (w 0x27ac202c3590fd2 0xf3c23f49f18bb6 0x21fc3c689dc93e7 0x176c4f589f1094a) (w 0x1aac359840893e3 0x134426589f10d67 0x231625288c493e3 0x176c1ff889f06ae))) (q (q (w 0xfc01e811893eb 0x26fc4f589f113ea 0x20244f5c4890bb6 0x278e2ed89e29013) (w 0x27c641b887f0de9 0x20724ddc9bb0f1d 0x1a844dd49f781be 0x278c19189f09377)) (q (w 0x202625289eb1012 0x212e01f803d1095 0x1e1e252887f0f0d 0x26fc42589ef06ae) (w 0x20c24f1c4890bb6 0x176c4df89e90d56 0xacc09c89e30672 0x16a2355c8090556)))) (q (q (q (w 0x1e1a4f1c4390b16 0x12244f781390d56 0x27d2355c5db137e 0x37c16f47879096) (w 0x1e1c2fb87809097 0x1aae40482b30d56 0x1cfe39f87391061 0x1aac39f88370ddd)) (q (w 0x157429d46ab894a 0x1dbc3ba88308e7f 0x15dc39f87068f0f 0x16dc1d285df0ade) (w 0x2574234846d0386 0x1cfe41b86cb01b2 0x18342b9857b0c1d 0x115422980050bbe))) (q (q (w 0x11a40e581c50b6e 0x1bfc37680d912ba 0x1cfc365868b0df2 0x1aac2528787106e) (w 0x18da307c76b13b6 0xd5a355c6190d06 0x1cfe2ed89cf0376 0x108c00c824b04d9)) (q (w 0x106409789c900aa 0x274c03a84d7028e 0x26fc4d1873f13aa 0x20262ed84db0672) (w 0x136c19c89df0719 0x1dac40485db137e 0x228c0ce83869013 0x176c26d83390e7e)))))) (q (q (q (q (q (w 0x275623f86b69147 0x1a2406c896308a2 0x228c01f80430d76 0x183c3b58809091e) (w 0x273c39f89e89013 0xacc15584db0672 0x1cfe34e85db137e 0xce404b818d0715)) (q (w 0x2752451c2b30556 0x10c34480d9128a 0x123c4f288a3007e 0x136c25288090e7e) (w 0x183c3b585db139e 0x273c0dd89dc8e7f 0x1cfc350876b0bb6 0x11c20ddc4a510fe))) (q (q (w 0x23a1ecc4f507b2 0x162c2d146ab8d56 0x26fc0dd838c9013 0x176c26d876b0672) (w 0x5144f0838c9147 0x177c2b7827100ea 0x257423481c30b6e 0x273c45186d501b2)) (q (w 0x176c26d876b0672 0x51639f84a510fe 0x6ec43f85f90f31 0x1e4421e85a90b16) (w 0x183c43f873f0f12 0x5160a28299094a 0x16a40ddc58b0bf5 0x240a39fc43d0c1f)))) (q (q (q (w 0x51439848a3878a 0x240e2318466828b 0x1bcc4eac0df132d 0x5160a284a50f0e) (w 0x1e1e13880271391 0x1e1c12980af0061 0x135c00c841d0832 0x23e40a08143025e)) (q (w 0xc6446889d10496 0x273c4d18369062e 0x1a943d7832d059a 0x23420a1c5db028a) (w 0x21fa20ec32d059a 0x50e0a18783094a 0x23e226bc0d912b9 0x70c0a38271093e))) (q (q (w 0x26f40ce807509be 0x176c4e789a3094a 0x36416f44df8672 0x51426f83888f0f) (w 0xbf226fc1430672 0xbea47cc2cd06a6 0xfc02086c906be 0x137e0a1814509be)) (q (w 0x268e36681cd0dc9 0x26f40c683390715 0xaac2ed89cf012e 0x23e435049c98566) (w 0x272401f804110fe 0x5140a184df094a 0x137e03381208287 0x20c247cc9b10f5d))))) (q (q (q (q (w 0x20c60a1879d0f46 0x272619c81a10721 0x26f24ccc78d1331 0x273e1af86c90fd2) (w 0xbce01f804105e5 0x272415989cf0715 0x11fa4e4c3390342 0x272441849db81f2)) (q (w 0x5120a1c1450286 0xdbc3d74831917e 0x20c44fb87829393 0x20c645e81430dee) (w 0x22f61a9835f1189 0xe324eec99d0dd5 0x9b412482f31042 0x274426e8423084a))) (q (q (w 0xffc26d8323059a 0x12944f888bd0bb6 0x108c212826c87ff 0x136e191838a884b) (w 0x273c26d85f71189 0x176c1ff89bf0566 0x129443289dc87ff 0x3fc17b43ff87fe)) (q (w 0x20c41ff89f089b7 0x50e0a284a50286 0x50c39a882f0e95 0x12d443f4143828a) (w 0xffe1d28466828b 0x4b4078845d018d 0x226c04b80190812 0x244403c82490496)))) (q (q (q (w 0x1d4196827104d2 0xc5a078c32d04e2 0x1e412e84dd9136 0x20c6196898484bb) (w 0x22ee19688bb0299 0x22ec03c825909b9 0x3c619680f11062 0xc22418c0d10c09)) (q (w 0x1e426e48bb8252 0xc6226ec32d04aa 0x6444d88bd825e 0x9a4138824b00f2) (w 0xcb40a84269865a 0x976196825c9137 0xb82078c0f102a2 0x1daa462c5270b7a))) (q (q (w 0x50c07888bf917e 0xcb435287a30f3a 0x244626189d481e3 0x3c607889bf8dee) (w 0x1e8c196819711a1 0x1dac4df82cd0d4a 0x48c18240f181e2 0x1e0c03a82bb0292)) (q (w 0x1e8c0a188f90696 0x1e0c2ea876b0d4a 0x20424eec0f113ab 0x178416e81b50ace) (w 0x277e2ea82bb0b82 0x171c43ec87d05f9 0x3e4242847b08fe 0x172c3d787a50f56)))))))) (q (q (q (q (q (q (q (w 0x11844ef49e18b9a 0xaec16f80e101a2 0x1e6c35184bf095a 0x277e4f0887f0f42) (w 0x5143d3876b13ba 0x1bda4eec0f10f06 0x1e0c4ee89e19102 0x1a0c31e49dd81e2)) (q (w 0x17f600281d50bfa 0x27860a288db13c1 0x3c6078878313ba 0xcb404b807502a1) (w 0x1e0a4eec36506ce 0x50c4ee89e5903a 0x3643b586a50f46 0x265a4eec0f10dae))) (q (q (w 0x226a4f4c0d90986 0xc5244dc26904ba 0x1ec12c84090262 0xb34196889b02a2) (w 0x27a437b89dd13ca 0x1a943d1879d0286 0x3c436b80d90ed6 0x1e9c0cf88f884b3)) (q (w 0x1e8c45f8783028a 0x1bdc12c876b0d4a 0xc5607886d713d2 0x107c01880ad11a1) (w 0x4c409784090032 0x974133824b0632 0x1e7426b81c304d2 0xb3412c86a50f46)))) (q (q (q (w 0x27a437b8315065a 0x9763b580f10dae 0x2342134c5bd0a4d 0x97425a87a7033e) (w 0x1a943d182cd065a 0x27a437b82590ed6 0x3644f280f10dae 0x1b5a078c0f10dae)) (q (w 0x22fc4ea42598f0e 0xc5628c81c084bb 0x54212ec25d137d 0xcb435280f109ba) (w 0x13763ce825d0286 0x5143d389df04b1 0x1e0c15d825d0ed6 0x1e0a12cc9bf09ba))) (q (q (w 0x1a943d189e1083a 0x3c412c80b30ed6 0xa1e059828684bb 0x3644f280b30839) (w 0x1a943d1825d0dae 0x26fc12c80f10ed6 0x96625a895c81e3 0x97607883390721)) (q (w 0x150a26ec4b50bbd 0x15c11c489b8b16 0x23461288266917f 0x180a300c6010009) (w 0x23e615f82bd0396 0x23a600288e90c51 0x18b430fc61f011d 0x259e1e78966937f))))) (q (q (q (q (w 0xe3a4eac3cf0a99 0x2444379870d06be 0x277e4b085e293bb 0x27724f0c50d0a85) (w 0x1412078c0f104ba 0x93212ec5f913c6 0xe7c1e9424d851e 0xf461cf83d087a7)) (q (w 0x166a1eac39f07a9 0x10dc2cb459b886e 0xefe1ce83be8b2f 0x87a22fc3a108bd) (w 0x10410c421f8082 0x166621b85988433 0x87210dc0410435 0xfc080421d8082))) (q (q (w 0x40e01f81028203 0x1132224c4330891 0x10cc225444d8866 0x1ae01e806a8867) (w 0xf02036c03d00d9 0xb2444643c1873a 0xa2621b82888897 0x3ba446c3690bf5)) (q (w 0x10ac22140ef806e 0xf2601d83c88887 0xf321e5c03b0795 0xd402743cd8076) (w 0x14601a8050809f 0x139a029c03500a5 0x10bc27444e7885e 0x164e218859289d3)))) (q (q (q (w 0x3b21dac3950769 0xe410240ed806e 0x81e01c8206840b 0x22b2424c0671091) (w 0xb3446348ad859a 0x23961cf88e4918f 0xbda29ac5590a69 0xe8c48549dd859a)) (q (w 0x278e1b885f69217 0x238a431c87510c5 0xe6c4b24875886e 0x259606c899291c7) (w 0x274a482c00d1209 0x183400249d3880e 0x181e30380048c1b 0x23a002c60b0009))) (q (q (w 0x1864047460b8c3a 0x23e310808e8c33 0x18621fec66507f9 0x1a1431246198d06) (w 0x180634286008c3b 0x1962310c6850cbd 0x1a0431546258d02 0x18fe340863e8c57)) (q (w 0x181a322c6810c89 0x19dc00246078cfa 0x23e33b808e800b 0x185a1fec67707f9) (w 0x193c31746178c9e 0x18d632786348c5f 0x62306c64f0c19 0xe7400c43a38746)))))) (q (q (q (q (q (w 0x10062008018873b 0x621d0c3a10031 0xe7c00c43938726 0x101e2038018873f) (w 0x62327c6a70031 0x1ecc00c46598f6e 0x199639c80188cbf 0x6233bc71b0031)) (q (w 0x1f0c00c467d8f9a 0x1a0e37d80188d03 0x62342c7bb0031 0x1e7400c46a78eaa) (w 0x1c6e3b780188df7 0x6236dc6db0031 0x1efc00c47398f92 0x5600a84088033))) (q (q (w 0x1022006c00d0811 0xe5c1e44017802e 0xf2e1cb83ca8793 0xf221e6c3970799) (w 0x10b41e543c9885a 0xf3621683cc8797 0xf421e9c43507a5 0x10d41ea43d1886a)) (q (w 0xe4e354839287ab 0x193a1cfc043073d 0x1ac432c40338066 0x10d621a88e48813) (w 0x1992327c6af0cbd 0x1a4433b46598d2a 0x1996364867c8cbf 0x1a0a33bc6bf0d01)))) (q (q (q (w 0x1adc342467d8d1a 0x1a0e34c86a68d03 0x1c6a342c6a50df5 0x1a2436d468d8d3a) (w 0x1a5636287388d23 0x26ea00cc6bb0031 0xcb44e946a78f1a 0x92c00a86848d5f)) (q (w 0x1ac63d1800d0f46 0x1c1a099c133080d 0x198235bc6ed039a 0x178425884c50ba2) (w 0x4b418d46bb8bce 0x1c9a36dc357012e 0x14442e046fb8aee 0x1ce628785c08e37))) (q (q (w 0xc8c15582b30db5 0x1d5602b80b88db7 0x1dbe1668369062d 0x1e7609683670635) (w 0x1ece15e82bf0c05 0x1ede16a82d3080d 0xc7e1668369063d 0x25c03082b10471)) (q (w 0xbe417a80f706ca 0x1eee16681d90412 0xe4e1c984090c09 0x21123dfc32d1051) (w 0x18123e1c29f0ae6 0x24fa3e4c71f0e32 0xf023e6c4b702fa 0x239629b8533083e))))) (q (q (q (q (w 0x209e21688270799 0x19f24ddc5f70ecd 0x213a4e9c017002a 0x16aa4f5c017002a) (w 0x119427d49ef8ade 0x13421e891d07c6 0x27d62e1847893e3 0x116422d80170741)) (q (w 0x27e623f847b0086 0x1a524fdc43b1089 0xb2444949fd8592 0x27fe151837c9127) (w 0x5c00a800d0d09 0x5400686829403 0x11542344a03802e 0x281e2fb874a940b))) (q (q (w 0x8aa504c5f70e19 0xacc4504a0b809a 0x344f548a18722 0x283621c850493d7) (w 0x20c60e281cb1061 0x283e25384b30ccd 0x2042508c3ab0a51 0x86a509c0d101c2)) (q (w 0x12dc2344a158522 0x543464a1781aa 0x28663ba8017001a 0x286e0c181770e09) (w 0x432501c75b1405 0x274a50ec037006a 0x1e8c50049d3801a 0xe2c1ae89548f47)))) (q (q (q (w 0x4dc0a44a018722 0x6ee1a581ba943f 0x14c2510c2950b35 0x11a2511c3b70aae) (w 0x42a512c453094e 0x143c2934a2781ca 0xaec3c34a298ae2 0x28b619987489457)) (q (w 0x2022517c33b1401 0x197a404c5f50ade 0x28c60068017002a 0xbb2519c5790cc1) (w 0x1c845184a3583e2 0x28c61d280308e43 0x14ac51bc3b10c41 0x14842354a399452))) (q (q (w 0x73c30084550b82 0x28dc4944521838e 0x180251bc5211452 0xb04161846b0766) (w 0x170251bca370b7e 0xb040e3851108c6 0xa9422080a69477 0xe6c2e040a78092)) (q (w 0x23a40774a3d8732 0x29062288455147f 0x11a2053c181014d 0x1ffa0c0c4530926) (w 0xdf2521c74b10a6 0x432522c29b069a 0xed4000804701de 0x186430f86510c5a))))))) (q (q (q (q (q (q (w 0xd3c1bf4001943a 0x11aa524c173148f 0x11aa525c399072a 0x13d2208c4690822) (w 0x892526c43b0966 0x8aa527c1ff036a 0x16a2528c047004a 0x11540774a538502)) (q (w 0x10bc27c4a5588a2 0xd341c04a578856 0xa04291822494b3 0x296e14e85a90b56) (w 0x29761d083a30b91 0xed252fc2a30701 0x163c3044a618ca6 0x131e263866f0c3e))) (q (q (w 0x19be1a083430ddd 0x110c2d5856f0be2 0x6bc0eb4a638cd2 0x1341d58a0b0452) (w 0xd3430c863d14c6 0xa8c528817705b2 0x2996151846b06fa 0x298c3168a551219)) (q (w 0x5dc50e86190c3e 0x299452282a3124e 0x2952531ca1d124e 0x42c52f834d137e) (w 0x6dc11249bf943a 0x43402386010362 0x18b409480ef0612 0xd3430d861f0c62)))) (q (q (q (w 0x11b20dbc177143a 0xdf2205c40d0816 0x114422a89bf036e 0xfd420885bf0b6e) (w 0x6de1518a4b14c6 0x18c61a7817314bd 0x26fe21584310b51 0x6de1518631036e)) (q (w 0x1bda52ac2c505cd 0xe02531c3370686 0x1982532c22b0212 0x1804301861b0b1e) (w 0x89400e82288b1f 0x1240bf8110803b 0x29a60af810a94cf 0x1982535c1c70a4d))) (q (q (w 0xcec3994a6d8f66 0x1e4c0e688c494df 0xe0a462c56f0b02 0xa8c39a4a719436) (w 0x13ac538895a94e7 0x6da4adc343066e 0x14143d341b794ce 0x10e42c5895b036e)) (q (w 0x15bc53985ab0b4a 0x17b42f483370682 0x16ac506875e836f 0x256e2b782a31456) (w 0x283615181830705 0x1cba538ca2b0ea1 0x2834538833b1456 0x1d4419d872e94e3))))) (q (q (q (q (w 0x256e2f48a2b12b6 0x6de0db85ed14e2 0x298e2f68a0d14c5 0x17b419e8a0d0ea1) (w 0x17b2531ca630de2 0x256c2f64a718cde 0x36406a8a6314e2 0x173447041b7836e)) (q (w 0x256e241850291c3 0x1e0c53988350de9 0x298e19b83410686 0xe94462890b0a71) (w 0x24543c987330f22 0x16fc0e181cd141a 0x29bc16f88fb0f06 0x17b4531874f01b2))) (q (q (w 0xe9429c48c58f1a 0x6de0db88c49217 0xb72462c3410d9d 0x231436882bb1346) (w 0x160436748c58a3a 0x17b446286e50bd2 0x205a0dbc1b70daa 0x5434a48c5839a)) (q (w 0x298e3f28017001a 0x102c2638a050b1d 0x186a205c5a50b56 0x131e2d28a390502) (w 0x19ac30d844314a5 0x131e26385790c42 0x16ac140894d0885 0xb0c301458f8b4a)))) (q (q (q (w 0x14fc10085c1129b 0x182c33f85930b96 0x302047c281011e 0x180c08382c3024e) (w 0xd340ff838114ca 0x110c33686690c32 0x11c024808f0b52 0xa8c50582250456)) (q (w 0x3062ec83fb07ea 0x183422a80cb08d5 0x15e42b885230cce 0xd3413e830a820f) (w 0x180c30c82c3024e 0x124221866d0cd2 0x49e2ec83f5009a 0x131c13ec4530181))) (q (q (w 0x131e33d85928617 0x28a451c85790c41 0x35c51d86028a7f 0x182c30d8a370196) (w 0xbb40e1822a8b27 0x71c4a685208cd3 0x19ee10382288a43 0x175c2ec83b10ccd)) (q (w 0x14440e38a3b0a52 0x19fe412860b0c06 0x8a24a6c18314b1 0x180c51bc22b035e) (w 0x28ee03c80309473 0x3bc10a80bb0d2a 0x11431681c305fa 0x429f80e50696)))))) (q (q (q (q (q (w 0x297c088861f0c36 0x27c44a68a25125e 0x20d438586310306 0x10442e68a670546) (w 0x11ac1d285cb1002 0x1d9416287490b62 0x1f1c3f1877f1456 0x23c11440018d86)) (q (w 0x16ac3ea8565009a 0x140c21c84830b52 0x294400087f90a0a 0x16c42e6846b0fe2) (w 0x1f8c3e386c30b5a 0x653382a30c62 0x28342c9852104f9 0x299c318861b0c16))) (q (q (w 0x17642088666811f 0x30213ec5b70bae 0x164c0478453039e 0x299c318882504fa) (w 0x41c205408f941a 0x163c09382288183 0x11ac52d85230b4a 0x71c06083f508a6)) (q (w 0xc2c11240c18546 0x20d431880c11452 0x11aa060ca670546 0x282c1d581c71482) (w 0xa8c31880c1121a 0x11c0e7822a8183 0x2834151808f0182 0x3060f982ec811f)))) (q (q (q (w 0x23c3fe81278e92 0x1f8c3e386c30002 0x1ba43cb8a2b0eca 0x140c24184328003) (w 0x1d450687f90a0a 0x20d4385874900f6 0x23e2e687f10546 0xa8c053894d0cfd)) (q (w 0x972053c0d70196 0x70c17641c782d6 0x19fc024866884bb 0x1b0c0e3809704e6) (w 0x1b143f287e30f8e 0x1ba406b80cb0546 0x1d405387f9100a 0x49c3fe808f0e92))) (q (q (w 0x40a5815100de 0x1d943f187c70d86 0x20d438586311456 0x637487970546) (w 0x4037c33f0e91 0x1d9415188350e16 0x637487971456 0x182a047c5190a71)) (q (w 0x6dc00040a782fe 0x49e51587648003 0x1dfc0e3c35f0715 0x49c3d68a2d0f5a) (w 0x1e5c00086e9100a 0x16342a04001836e 0x17b41a0870e824f 0x1b343958a2b0e22))))) (q (q (q (q (w 0x2112000c0010e2a 0x6de39e86930e6e 0x9f650e8a4b1089 0x6bc305863f03ad) (w 0x424114822b0072 0x12b44df827d01ae 0x17842f1857b0ae6 0x18c41c1817f148a)) (q (w 0x9f615185d511e6 0xc2e28b85570a65 0x168a205c51114d5 0x1dc2290c42b0862) (w 0x163e4e6877912b6 0x164e1cc839508cd 0xbac03c82cb0d19 0x1cc437981f302a2))) (q (q (w 0x18c6333860d035a 0x19a6215842f09e9 0x19fe25f857b0bbd 0x97e4b6825f070d) (w 0x3bc0af815d0609 0x11ac42f85bf08aa 0x17fc3178651076a 0x5760238a4b0cce)) (q (w 0x18be19a83330ddd 0x97a362c04d07bd 0xe0a12fc075137a 0x200615087e582fe) (w 0x20d635c87bd1089 0x54242fc45308cd 0x1c343a5825f84be 0x25363c086c90fd2)))) (q (q (q (w 0x256e515827d0ea1 0x186c4b6c1c50c01 0xecc0e7892893e3 0x25460f989509417) (w 0x12fc0b982831089 0xe0c1be85d10ba6 0x200640085e10bce 0x28b628d82150a9d)) (q (w 0x1982520c1230295 0x12fc2f08a538ae6 0x72c2dc87b3095a 0x29661718787132e) (w 0xbb252dc80d0001 0x130c37b8a65867e 0x1cd42bb87a903e6 0x17542f182d904fa))) (q (q (w 0x16fc22a88ba84fb 0x198428886029177 0x42c48e815c94cf 0x9f452d415d8222) (w 0x271c3ff427d8002 0x54403a87df0d7e 0xb2c164868c8d7f 0x7cc52a82eb0fbf)) (q (w 0x54c0a880790d7e 0x1afc52a86f28d7f 0x271e2dd85448d7f 0x296e4228a550ed9) (w 0x1afc3a28a550c61 0x1be412f876c8c63 0x97e3da86a90e6e 0x1aa648681571239))))))))) (q (q (q (q (q (q (q (q (w 0xed235fc50f0a49 0x18e432881890d52 0x292c31085ff02ba 0x18bc52a87728f6b) (w 0x6240ab810c94d7 0x18e40ae87b5008e 0xc12023ca4b0c42 0x16fc0ac815582aa)) (q (w 0x11c31c846b0312 0x11e525862102ba 0x75c45d8a5108d5 0xa9451b822b048a) (w 0x18cc040807f0092 0x182402386490c82 0x12d42568a6b07fa 0xddc16c85d50986))) (q (q (w 0x292c2bd85770ae6 0x5760f98538808f 0x11e2ea80470bc5 0xf340e386c50b1d) (w 0x18bc2e685cb129a 0x170414e8a4e848b 0x180c31882c114b6 0xa76317825f0cc2)) (q (w 0xe400181d7044d 0x1904122829d006a 0xb6431083fd0cae 0x28e2001c62f04be) (w 0xc03e8049054a 0x11942308a6b0cc2 0x15dc2b984b5095a 0x97c06b80cb0af6)))) (q (q (q (w 0x175402380d50c5e 0x9ec112400390fe 0x11542e040478502 0x19541da407d8586) (w 0x9f4001880c81af 0x7cc53240038002 0x175447986e50d9e 0x5541bf41d78d96)) (q (w 0x22040eb4155869e 0x55c0b084f683af 0x400181d682af 0xce445087668007) (w 0x1bc43ad86990e5e 0xc4ad8a2b1102 0x180c52941d78002 0x3840e284ad097e))) (q (q (w 0xb7443f85e101a2 0x1b7c36882bb103a 0xc0eb86d90d0e 0x1e4a001c0010baa) (w 0xc00088f30182 0x91622a846a83af 0x75e00181d70e65 0x75c12fc33f0e65)) (q (w 0x42f184c30dea 0x20042d241d78006 0x1e2c3c2869f0546 0xc00086d50f06) (w 0x3042bb879284fb 0x1ccc001800104fa 0x97c37a427d8006 0xa062f384c304bf))))) (q (q (q (q (w 0x177423480d504bd 0x75c2db827d0502 0x75e00186d50002 0x71e3cc81c70ed1) (w 0x277a12fc2b31051 0xcd437a80d50986 0x1b5400081d7038e 0x1a7c52c41c78006)) (q (w 0x1d3c06c878b0f0a 0x400186d5038e 0xe3ed88348003 0x17220e3c4b50bc5) (w 0xe2a0ebc45d0596 0x10ec423427d937a 0xa062d585a50882 0xba214ec56b0b81))) (q (q (w 0xce438242a5858a 0x18d433342c38e86 0xc0c18285690252 0x14942dd846688bb) (w 0x86614982188ad3 0x15022a6c5510a9a 0x39c302456b8b16 0xb441ce40e781d2)) (q (w 0xb1417c40e9859e 0xbdc10b865c8b1f 0x14922dbc9bd05ea 0x72c4f84107820e) (w 0x18d61d283e88c63 0xf72320c1e51315 0xb5445e459d8b3a 0x197616988d68c93)))) (q (q (q (w 0x17d234cc1d105c1 0xdfa362c2910526 0x17543bf475b82ea 0x145c2a847b58ed2) (w 0x20a63c689ea9003 0x42a2b5c56b0be5 0x103c422483582f2 0x133c26489ea908f)) (q (w 0xa542cc48a18f1a 0x27aa45dc5f70be6 0x22f63c684cd09aa 0xe4246bc33714a9) (w 0xe224a6c19d056a 0x9f44de818d10d2 0x354495427d929a 0x24ae141864c90d3))) (q (q (w 0x16a24a6c4230bd9 0x226c2fa495b887a 0x129c2598a129137 0x27c622089fa93d7) (w 0x11c24fdc5711465 0x7944434a1388a2 0x28e621e84f89467 0x24542dd8453020d)) (q (w 0x41e1d589650392 0xbf24b2c9550711 0x1932525c2cf042a 0x2f40764a4f89ca) (w 0x29662c885a894a3 0x23460f3807911a1 0x258e22880d912c5 0x23e617188f905bd)))))) (q (q (q (q (q (w 0x211452dc5d10bc1 0x296a535c29f0f86 0x7341124a5b8ae6 0x149a53ac2a314df) (w 0x15d43304a778aee 0x267625a899c94f3 0x6740c689bd12c9 0x29ee13482dc92cb)) (q (w 0x18043d980c905bd 0x149253ec61b0c16 0x13844224a7f8b6a 0x5bc08b4a8189ca) (w 0xa840c283829507 0x2a1e2bb852a950b 0x178420a84a90cc1 0x174c2f14a898bc6))) (q (q (w 0x1782546c4a91517 0xd2c1be4a8f8b72 0x26922fcc58b0bf2 0xb2c4274a91878e) (w 0x5b42fb4a938592 0x11e423f845b0202 0x2a562de85448203 0x12a625484b90c41)) (q (w 0x1f0a54bc67109cd 0xb723e1c2a70af6 0x26c27c4a998392 0xf3c4ed4a9b813e) (w 0x29fe53f85e0953b 0x27e04e809f0b55 0x1a8441083610bed 0x26ac28248218f1a)))) (q (q (q (w 0x20863c686a11042 0x145c47f821913a9 0x6740c680968433 0x275606f89249357) (w 0x2a7e16f80cd0c01 0x14a2550c1c90c05 0xb7a551c2dd0b7a 0x1ecc54f4aa5819a)) (q (w 0x212a54fc1c903a2 0x16f440f4aa78b7a 0x84407c89b49553 0x1e3c3b484851557) (w 0x25243b44aad8b9a 0x9dc2a14aaf8572 0x1ecc552427b84f6 0x5ec13d860b0c06))) (q (q (w 0x2ac62e5837f02e2 0x37c559c3ab11b9 0x1916322860a956b 0x182a55acab50f11) (w 0x13ec27b80a502c6 0xa1c09040a584f2 0x2abc3b482110482 0x472557c78d0d42)) (q (w 0x47a0b3c12102ce 0x2743264ab781ee 0x2aee15383829573 0x2ac41be4abd82f6) (w 0x2afe25b88369563 0x1e442448aaf05bd 0x19c2ad80df157e 0x37c4cd4aaf956a))))) (q (q (q (q (w 0x84451382fc9337 0xae41bf87690696 0x2abc36a817705be 0x7341714a2781be) (w 0x289c560c715155f 0x6942814a2781be 0x1e343508489113a 0x27402946a18696)) (q (w 0x1b540bb81110706 0x184c41b84a50d42 0x1c5455887690c02 0x7240e882b9057e) (w 0x1e2c17182df039a 0xf5c553869f0f0a 0x2afc3c880df156a 0x1e62029ca270f2a))) (q (q (w 0xd842fa409d8d4e 0x69c28146a18b2a 0x1a9e24480530f06 0x129406f89450139) (w 0x14c3c181a70d4e 0x73406f895c813b 0x2743c886a7896e 0x73406f8992813b)) (q (w 0x27638a809d0f12 0x27436a80d31581 0x1e362b7885a813b 0x41c3c488210f31) (w 0x1e0c34f87850f16 0xb8c0e888a100a6 0xabc46c410781a6 0x1e0c04e87330676)))) (q (q (q (w 0x41c36a409d80a6 0x2a3c16e409d813a 0x12c42628a78820f 0x234c30188218bc2) (w 0x33406d85b9057a 0x208242dc2e305ba 0x20862dc88d30f66 0x1984258c4b11515)) (q (w 0x180c35d857d0aea 0x74441082df019a 0x2743cb885b0392 0x27634f87850f16) (w 0x2743c884bd12d1 0x33607b82fa813b 0xad415689bd012e 0x1e0c44a87328d3f))) (q (q (w 0x2743cb84a500a6 0x143c5334053906e 0x11ac2dd8524813b 0x17442ba85e08d77) (w 0x216e4b085de9043 0x297244ac0df1289 0x5400686b305ae 0x109c4a042d7802e)) (q (w 0xa3414881c0884f 0x156c1e785529143 0x5960b288ee8aa7 0x2322380c70113a5) (w 0x24b43b348c9858e 0x154246cc7ff0fae 0x145c0f781dd073e 0x24f6168893c91df))))))) (q (q (q (q (q (q (w 0x2be11d80af047d 0xbe24a0c2cf073d 0x18124e9c2cf042a 0xde418181b104ea) (w 0x1941214a27830a 0x29e62bb88ea94cf 0x1c32545c3530711 0x1041204a8f905e)) (q (w 0xa5c4d54aa7807a 0x7ac1764297870e 0x93612685fa9563 0x1992433c2c910cd) (w 0x90a55ac1db03d6 0x2b0e02f8ac183de 0x26f22d3c56f0b4d 0x2a9c17a824100ca))) (q (q (w 0x2b1610882f8954f 0x2b1e02f83bb07d5 0x198a4e3c9c708e9 0x79c1214663859e) (w 0x2b2e15880571593 0x2b3611d80270481 0x2b3e106836f05e9 0x2b4611d80af056d)) (q (w 0xbe2569c2cb05d1 0x179a56ac03f0082 0x1c40a34ad7897a 0xfc02082fa95b3) (w 0x2b762cc85f495b7 0x17aa56fc3450e69 0xd844d54ae18682 0xbd2571c3910712)))) (q (q (q (w 0x255a572c2f902da 0x61427d4ae78a1a 0x3f42404ae9887e 0x9842c44aeb88b6) (w 0x162619e827c84c3 0xb34106836505e9 0x2bc035823e95db 0x26f426d809680d7)) (q (w 0xf4602183d0937b 0x12024dec5c51379 0xf72177c5c705de 0x15644004aef874a) (w 0x8442ad8aa69003 0x15744784aa78b8a 0x156c553885891e3 0xab44de48598422))) (q (q (w 0xf3c42c8551056a 0x22fa42cc55b0422 0xad453348bf83ce 0x26f61088800856b) (w 0x2e421481410269 0x95c129825b0632 0x1cc004802f004e 0x5c00a866484af)) (q (w 0x19e4273425b8fd2 0xebc0e8852889cf 0x1a603481aa875f 0x28420d5c1eb05d1) (w 0xf2409346798a1a 0x1154306865b0cce 0x3412d412788a6 0x614305425b8fd2))))) (q (q (q (q (w 0xdf41c1834d14cf 0x1e40978664954f 0x2bc619681510296 0xf521e9c04307a5) (w 0x10c21a43d58086 0x2a4e1638a92886b 0x97a413c03b104d 0x145c511425f8672)) (q (w 0x2b0e2ae8ac29447 0x22fa563c55d158d 0xaec4a748bf8562 0x8662ab8218929f) (w 0x220a477c55911dd 0x2b40344883890e 0x23c6478890480d3 0x1f22436cad510d9))) (q (q (w 0x2c46847c98d1e 0xce019839291a3 0x2a02073c03701cd 0x10ac4f84393885e) (w 0x259619c8964920b 0x2924f8c42f149d 0x26fc14040a594ae 0x293e1538a6a8503)) (q (w 0x16623ddc0110f75 0x18408b4a6b8126 0x170e2e185309503 0x263a251c1310945) (w 0x263e169851b03b2 0x2bce0ef81f10d29 0x140a355c6ab030d 0x185c32d4af5890a)))) (q (q (q (w 0x72c0e2860295ef 0x704146837495f3 0x179a146cae505ea 0x116c4e144b98972) (w 0x2bee09883189387 0x9c257ec24904cd 0xeac35d4aff80f2 0xd8c09b81469603)) (q (w 0x6341444b03870a 0x542582c5f50716 0x2c141c28b0313b2 0x1a743ba878115c6) (w 0xbb43ef802b058e 0x175426e4385907e 0x27661aa831a8eeb 0xb9a571c359062d))) (q (q (w 0x190c1034385870a 0x32e0658a049607 0xcb409887b71171 0x22e61a288528f6f) (w 0xb9a582c0db0f65 0x25342f54b07858e 0x2c26196865c929b 0x5a585c583002d)) (q (w 0x1edc00b4b0d8b0a 0x5a587c0110016 0x4400587b700f6 0x2c4e15187249623) (w 0x9ba58ac2a30e21 0x1e0258bc1e11616 0x27fc3d74b1986a6 0x27fc3b54b1b8e5a)))))) (q (q (q (q (q (w 0x2c7e1b4874c963b 0x444c882b11165 0x263e105898e9167 0x2c86402876f0efd) (w 0x38406888e914a1 0x164c068860091d3 0x1edc26a80169647 0xcb42f780110016)) (q (w 0x2c96196824b1642 0x2c82593c34b0cb9 0x532590c32d0496 0x2c345904b298846) (w 0x2c00887b7164a 0x2c761a58b1c9643 0xb4c0c94b25862e 0x2c3db801308be))) (q (q (w 0xd5432e41938022 0xd5619680111356 0x5c212c42502a1 0x1edc19686db06aa) (w 0x2c4412580110016 0xf3c43a855486ab 0x146c10a876f0326 0x64e196824b05a6)) (q (w 0x64c2b188751459 0x2c3db8b11162e 0xcb43b7898f0022 0x1c4c0c9c2d30496) (w 0x11c2634875931e 0x11e2d286011452 0xd540c98b2510e9 0xd56169832d0496)))) (q (q (q (w 0x92c5888b170ef5 0xcb4008800b0f6e 0xecc54341938326 0x152c2f944c7839e) (w 0x8743b7872c8a97 0x92c16981c11142 0x8740e18a78843b 0x197210ec7270e52)) (q (w 0x87243ac32d163a 0x92c4c88267037a 0x87643a8712837b 0x22cc137812d1651) (w 0x6f4143821d03b2 0x2c4458b88751612 0x4400587b70496 0x6f65878b21065a))) (q (q (w 0x1b6c13381b9052d 0x92c1968b110022 0xd5c0ce8390843b 0x1b6c5718597043a) (w 0x4412582d3037a 0xd4c10e41bd865a 0x22cc3b785971636 0x2c4412581bd0f3a)) (q (w 0x6f61968b27065a 0x2bb404b421d86aa 0x17cc3f4429795ca 0x133400b4355886e) (w 0x39417b435789aa 0x9de13b8226886f 0x2bfa2cbc1e505d9 0x3e4240476f83ce))))) (q (q (q (q (w 0x1ede0c288248f3b 0x180a3f4c1f31315 0x182a43ac7b31532 0xb9a459c0510c2a) (w 0x12940a5498f8656 0x28b607982f89323 0x81a53ccaf90cc1 0x2c1417142078c8a)) (q (w 0x15ec26285e68c8b 0x2a1e0e28810898b 0x9aa54cc33f14a9 0x1e40a74ae3805a) (w 0x2c162bd85e695ff 0x11c225cc57b0971 0x125c5274b09878e 0xc141be81550bc6))) (q (q (w 0x2c3e15780f0892f 0x17aa588c1851575 0xd0c52a4b17865e 0x2c7616682f89637) (w 0x103627b840d09f1 0x2c863f685810e81 0xf02592c5ad11e5 0x902213c02d084e)) (q (w 0x1aa058c0b1016e 0x156428b88ef11e2 0x2534266825a80d7 0x1ee03d8424964f) (w 0x51c0a8849f026d 0x127e59385ec884b 0x2c9e2d884b5100d 0x107204bc355012d)))) (q (q (q (w 0xd5444c441d86aa 0x20b61aa882c9133 0x2272436c35510d9 0xd5444f489d86aa) (w 0x23061aa88c0913f 0xa1a4d8c3551361 0xd5400b428786aa 0x1b6e1aa86da802f)) (q (w 0x1eea4fcc35513f1 0xd544aa47bb86aa 0x561aa801492ab 0x28ba006c3550019) (w 0xd542db4a2f86aa 0x28061aa8a008b6f 0x25924d5c3551355 0xd5413e496586aa))) (q (q (w 0xb5e1aa82d684fb 0x1a7a2c4c3550b11 0xd540b2469f86aa 0x2c2e1aa8b0a82cb) (w 0x26da586c3551619 0xd5442c49b786aa 0x64e1aa819290b3 0x8720dec3550379)) (q (w 0xd5414b421d86aa 0xd561aa8356852f 0x14ca052c0a506fd 0x3452e43578ade) (w 0x2cae00b86809653 0xdea2fcc5f90b51 0xd1442a437b9082 0x17cc53589b0965b)))))))) (q (q (q (q (q (q (q (w 0x1e1a535c0430bee 0x70c1ab4b2f8b66 0x2cc6266872086af 0x2cce3fd84d30e19) (w 0x280259ac5b3103d 0x20bc3bc496592ca 0x2cde40f87ec9403 0x1fd259cc3451199)) (q (w 0x7f453a4b3b91e6 0x214c26a8b3094eb 0xd2c4ff4b318e1e 0x81a59fc5f7167b) (w 0x2d06114803904fe 0x17a2457c2cd115d 0x20743c84b438afe 0x1ade35b82dc968b))) (q (q (w 0x5400680170031 0x3400a8b2a968f 0x2d0e2678b429657 0x4025a4c0d905c1) (w 0x85c04b4101879e 0xf725a5c8ff088e 0xb444a04b4d879a 0x2d3e22d85c89283)) (q (w 0x205a5a8c3310631 0x83404b4b538386 0x8444a0880096ab 0xda416682fc96af) (w 0x2d6e47987ec96b3 0x25025aec58b1119 0x17141088551159a 0xb741ab85e0959b)))) (q (q (q (w 0x1fba1abc5ad0b66 0x28623f7c5cb0b9a 0x15425afc4cd09aa 0x120c2ad83cf13ea) (w 0x23bc5ab8b4e93eb 0x156428b853703de 0x10d42a74b618422 0x16841c14b638aaa)) (q (w 0x406241810096cb 0x84449e885900d5 0x2d9e4c2841c80d7 0x1ff43ea81cd1421) (w 0x16bc5084b698b5e 0x2dae02d811c9423 0x45a5b6c55911e1 0xbec17c8acd050e))) (q (q (w 0x201a5b7c05b0422 0x2c943bf48078b62 0x256a5b8c77b164b 0x2da4395495b8546) (w 0x2dce0cb812096d3 0x289a5bac063012d 0x18c5b94a2782ea 0x85c07b809696e7)) (q (w 0x2b544d882f505ee 0x2de602a812096ef 0x1f4c508c1cd1421 0x84068896c96f7) (w 0x25b62d982df05ba 0x2df60f780710061 0x227244bc209112d 0x16a244ecad51362))))) (q (q (q (q (w 0xcb45b341bb8376 0x2dfe2d982dc96cf 0x16b452d867f0cc1 0x2e0e2c085389703) (w 0x2a9a5c2c82d135d 0x55430d8b878542 0x2e262d685b3148a 0x3e42428a6b08fd)) (q (w 0x2e2e2ca8b6294d7 0x84444e80970b8a 0x2e3e1e9847e971b 0xb5a5c8c5ad038d) (w 0x1abc2514b93929a 0x5400b86768947 0x65c04b46af801a 0x2e5e00a8690972b))) (q (q (w 0x2e662f184ad1701 0xdfa447c1e9111d 0x20bc3694b9b8696 0x68c0c88096973b) (w 0x84434f8240973f 0x2be41d386609743 0xf3c1db83ec9747 0x1d42124ba58aae)) (q (w 0x2ea6108869e974f 0xf82445c0f71115 0x2be45cc4bab904e 0x20125ccc2df01a2) (w 0x250417c4bad9722 0x3e408d4baf9002 0x17343f987811763 0x19925d9cb2f0dd6)))) (q (q (q (w 0x266c3864bb5859e 0x2ce25dbc74b165a 0x201c3868525094a 0x2edc3ff88d90756) (w 0x1f5c3fd8bad0e96 0x16bc5d98487090a 0x1fcc59786eb05b2 0x2dbc5d748078b9a)) (q (w 0xb445a74b398422 0x14e40f081f50cca 0x5bc4bf4b6f8b02 0x85c438497f900e) (w 0x201c4bf8871973e 0x1b242e687f301f2 0x25fe3c08b2f0dd6 0x16c11c81e70e95))) (q (q (w 0xbe414382cf0cca 0x1cb4108899f127a 0x1fcc07c880712fe 0x2cbc3c086eb0d92) (w 0x25b430d48078b9a 0x16cc0aa8a451622 0xef4018497f8b5a 0xcb418c8131001a)) (q (w 0x70c02280710d9e 0x89411480970d22 0x3f40fe8217042a 0x22bc17982f509b6) (w 0x25fc36a8369059a 0x201c15189470d96 0x1b8434386d90dbe 0x1b8c59786d30b9a)))))) (q (q (q (q (q (w 0x152c17c4071965e 0x1b4c23d847f0b8e 0x2cbc2e686e1100e 0x25c02c869089b7) (w 0x2d2c10b821507de 0xfc1e7855711fe 0xf8202cc0ff01fa 0xf340c380a30096)) (q (w 0x37c0ac86570c72 0xb7c49389ff12da 0x136c02c86dd0a97 0x1a1c36c85cb0b66) (w 0x2cbc36985cd0dc2 0x2cbc36b807109d6 0xb3453a82f480b3 0x201c40b86d506d2))) (q (q (w 0x268c59786d30dae 0x164372822109b7 0x256c3e84059965e 0x70c59082830616) (w 0x27fc16e897f0c9a 0x16cc4938175030a 0x1ee43ec86b50a3a 0x2e443f84a758b9a)) (q (w 0x17343d287eb14ea 0x2c860cb811894eb 0x2d02103c039040d 0x1144ff89bf146e) (w 0x5bc0ba81850232 0x3e42e582a3124e 0x8a413f8b029683 0x1144ff896d146e)))) (q (q (q (w 0xa8c493816f0232 0x1ef435c8b038b96 0x29d402c80f91682 0x1cc45af88529697) (w 0x14e425283fe96bf 0x1cc42c0834510a6 0x37c37982dd0386 0x145c2d885b305be)) (q (w 0x2eb65c8877e87ff 0x2d2c1ffc77907fe 0x160453985aa9697 0x1144514baf8ade) (w 0x24fc0b7811908fe 0x10f45d785f1094a 0x1bda451c76b01f2 0x16cc16f80df15be))) (q (q (w 0x1dac54e879f1146 0x29d45a587a700b2 0x228c0e387ac9147 0x228e2d68b4b0f4e) (w 0x4c456fc4d50019 0x16cc59b4b4b96ce 0x2ede45185cd1767 0x1fd240fc81f0ef5)) (q (w 0x16cc40f8b41166a 0x2d065db88a300b2 0x228c5a08b350f51 0xd144cd87029147) (w 0x2ecc2e6874110aa 0x344fc499b8b9a 0x10c4168af5099e 0x27e623d847f08b2))))) (q (q (q (q (w 0x2bd426484cf1431 0x27e401f80f9105a 0x201c4cd85f30b2a 0x2dfa4cdc8a300b2) (w 0x1f6435a8b359732 0x17342d685b30f72 0x17ea5a0c5cd0fe2 0x21f25ccc59506de)) (q (w 0x11ec23f85c7167a 0x2ece4038b4101f2 0x11e42e183b71431 0x2ede1e7855711da) (w 0x8645db88ed1615 0xf341ef4219879e 0x178c022865b08ca 0x66c06881210c1a))) (q (q (w 0x1dc442586f305be 0x1cc40e581c50432 0x1a6c3b6877f16fe 0x172c2d685b31766) (w 0x228c5a082210b9a 0x2c0a10cc0591336 0x2dfc0e686bd0f82 0x8645b88b4101f2)) (q (w 0x52210cc0591336 0x212c28086f70156 0x4dc4fc87ad0286 0x20b41b883691362) (w 0x11640218b9910fa 0x3e423d847f0b8e 0x8643d2876b1386 0x17342d980591146)))) (q (q (q (w 0x29d459b4059900e 0x1f4209bc5cd0b66 0x4dc27584890a96 0x1e9437086b50f72) (w 0x17342e58b2f0b66 0xc2c247413780b2 0xb740e186cf0b02 0x52602c8b2f0b66)) (q (w 0xa0c1d2882707b9 0x9fc11442198a72 0x1804308861b00a2 0x123e35687b112ee) (w 0x10f44ad8baf0431 0xa8c4df8b11091e 0x61c1d288de8433 0x195c31c8539079a))) (q (q (w 0x1d0c3e9896d0b02 0x34410c87bd0d72 0x249c4ff815901be 0xb7c2e685cb165e) (w 0xb740e281cb0386 0x1640a484870b66 0x1b920a4c517026e 0x8661108b2f09b6)) (q (w 0x19241798b4b0ced 0xda4166865d0632 0x2be41a28b890f26 0x37c068896d0d6e) (w 0x1f7435e87c10fea 0xb7c16e81cd13ae 0x201c11085b30432 0x121c5bd448f8292))))))) (q (q (q (q (q (q (w 0x136e59786e30fea 0x121c3bd8a110ee1 0x1640a48219091e 0x24ac4ad4149826e) (w 0x1f1c36187d512fe 0x6144ff8b91137e 0x121c151892702ea 0x1640a48071026e)) (q (w 0x1ae459a87f880e3 0x16cc03887db0f7a 0x1de2038c1490b5a 0x2e445b4448f975a) (w 0x1c426d8219090e 0x4dc02c82210292 0x133426a87a280e3 0x2bbc29c41498dee))) (q (q (w 0x195c21e8581079a 0xb744b681c30e6a 0x17342e585b30a2e 0x1e7c3d386a30f36) (w 0x16459786d7090e 0x1ea210cc071026e 0x121c3cf82191422 0x4dc02c8b2f0dae)) (q (w 0x2e443d6421980e2 0x1c603887a70432 0x1c42428b3f0dad 0x201c5978059026e) (w 0x3400b8b9680b3 0x201c417805880e3 0x1644308730826f 0x8662d98137103e)))) (q (q (q (w 0x136e3748b910dc5 0x1faa280cb2f0432 0x173410c87f11722 0x1d2419c870a8a97) (w 0xa641c382c3038e 0x37c08b80450452 0x7f42d685b305be 0x152c07c82fb10e2)) (q (w 0x164403835f15b6 0x86424785010432 0x123e2648a188587 0x12140d381430a05) (w 0x2cbc4e686d30efe 0x86402c82c306ee 0x2bdc0274059826e 0x4de1ee83e3079a))) (q (q (w 0x145c2ac888f0d9d 0x17c158823c8433 0x3f407f8691012e 0x171428d82f305fa) (w 0x154c2ad85950aa2 0x257a07fc211079e 0x3fc36e82c38756 0x1b3c4bb8611009e)) (q (w 0x2c4416e81c30392 0x1b9416f80e101a2 0x1b6440385b30432 0x1b8c2e686e10d0e) (w 0x3fe59780590d9a 0xb741d780bf144d 0xb7c182837d06fe 0xdfc51382dc8433))))) (q (q (q (q (w 0xb7c07080d106fa 0x1b541e6c5ad0b66 0x201c07f834b06d2 0x1b8c34386d90dbe) (w 0x201c59789b9165e 0x2e3445f874081ff 0x198c07980f70d02 0x844403899f15b6)) (q (w 0xf8e2e680590e46 0x10c47780f31671 0x1564400888f15a2 0x2222280c2110a2e) (w 0x152e033855b16a6 0x1fb42a582190fa1 0xda41b7878f0a02 0x1fac39183e30696))) (q (q (w 0x1e9435a87d90f72 0x17342d785ad0b66 0x86607f8059100e 0x14e2280c4871539) (w 0x4dc0e183a51012 0xb7c0708b1105ba 0x145c280871d087a 0x17342e58b2f0b66)) (q (w 0x16440380f9133e 0x2c441d581368aa7 0x1c7421e83af0c73 0x1c942a987270a02) (w 0x2cbc2d7899f0e2e 0x3e402c85cd0b96 0xf322a9c0ff0432 0x16434787190e3e)))) (q (q (q (w 0xd2c40383690e2a 0x16438b872500b2 0x2db45ab46ad8aa6 0x213a35bc5c50422) (w 0x1ec63998999117e 0xa64019805b0471 0x70c01082750362 0xc0c1be8b11017e)) (q (w 0x5541828817103a 0xce2d685b30f62 0x1c4d888bf0e85 0xcc10888070032) (w 0xdbc1b483710696 0x4da019c211100e 0xeac4d88099087a 0x1e7c3d480070036))) (q (q (w 0x1adc01987a70d0a 0xbe42e382cf1106 0x154c3568211127a 0x172c597821901f2) (w 0x3fc02c88070b9a 0x286207fc807105e 0x259c1f7841711da 0x121c1e780670ab6)) (q (w 0x15644478730826f 0x10f431c42198a2e 0xebc59785cd0b96 0x8643bd42758b5e) (w 0x4dc3b8877904ea 0x1643898b2f0da6 0x1cc209bc0ff139a 0xd8c4db83910676)))))) (q (q (q (q (q (w 0x1dac3508b9f0bee 0x164389869d026e 0x3fc4038b2f0da6 0x17341f186e081ff) (w 0x20045ad4137965e 0xda43c7854b07a2 0x1b8440385ad026e 0x84407f87f1165e)) (q (w 0x8662e680590e46 0x9d61ef88df009d 0x1643958b910e49 0x23cc37243af81fe) (w 0x3fc59784da87c7 0x1ea4593879e882f 0x220c01987a70f5a 0xbe42e382cf0d6e))) (q (q (w 0x105c07c899f127a 0xebc108821901fe 0x1ac1f186e88067 0xd7c17d8adb01f2) (w 0x16b41d782110066 0x86407f8807165e 0x2c92035c3ff0067 0x1dea07fc03301fe)) (q (w 0xce01980ff00d6 0xc0c40b81b10f91 0x3441be829f02aa 0x1c5404c82df01c2) (w 0xd7c1b489b10e2e 0x10c2e3887d0696 0x3e4242847f08f6 0x16b42d986cd0e46)))) (q (q (q (w 0x16440385cd165e 0xd14520406b8066 0x1d040cd84d3060a 0x16cc16f80df0e06) (w 0x201c1b48aad0b5a 0x1b8409b834b0066 0x3fe2e6806b165e 0x1fb407f88f30fe1)) (q (w 0x2ab42a583d11002 0x8442d6813706d2 0x173459786e100d6 0xf0207fc8070066) (w 0x27d45b08b4316da 0x13a09bc2110a2e 0xf7c46f8b810c2a 0x3842f18465095a))) (q (q (w 0xf1409b86e905be 0x1642d685b31002 0x27d436e86d90dbe 0x1ac108803301fe) (w 0x5bc4c84137965e 0x119c36583450246 0x37c367830506fe 0xda41d586d505be)) (q (w 0x16b42d985f70696 0x201c4fa86dd0b62 0x1ac108803301fe 0x23cc3744219965e) (w 0x16b409b86e50432 0x201c4178b2f0dae 0x3e424289b4826f 0x1ac10880ff026e))))) (q (q (q (q (w 0x123c57a406b8066 0xd5c3bf40ff9686 0x15644d0882d01fe 0x1c4c019869d0a2e) (w 0x273459786d300b2 0x2bd202cc06b100e 0x37c41686f309a6 0x2dc42f982df0b2a)) (q (w 0xcc34e85b300b2 0x201c4e68b2f0da6 0x24c10d403380d6 0xbcc3a381bd083a) (w 0x1e541b482cd16b2 0x246c4a3870912fe 0x3e43f087c50d82 0x1fbc3be8b2f0dce))) (q (q (w 0xcc2e587290546 0x1662e580330f56 0x25f2035c0670239 0xf4c1e689350696) (w 0x1f843e286c100d6 0x3e445787950f56 0x1b9c3be80591236 0x172c01987ef165e)) (q (w 0xbec17782f680b3 0x121c1e983cd0696 0x1f843e286c100b2 0x246c07c88af0f2a) (w 0x2cbc373877d0f56 0x20bc2e580330fde 0xcc2e5877d1236 0xa545c289b080b3)))) (q (q (q (w 0x11fc02185f30bee 0x1fda021c0f9090a 0x1b9c3be805914d6 0x172c01987ef1236) (w 0x76c1464033965e 0x16610882c50a36 0x1ae22d80fd08f5 0x1d2c0ef81f10cc9)) (q (w 0x3fe0cb886c81fb 0x43a09bc2171155 0x3cc09780c701fe 0x4bc59440ff859a) (w 0x26140a384cd09aa 0x107403a8197043a 0x2b5420e410f859a 0x9c0364219859a))) (q (q (w 0x9e0488169022e 0xa3621e829f1755 0xbce1d589031245 0x264c287851113d5) (w 0xeac0e6852905e6 0xd5e32282dc8607 0xdc01d89a50d69 0xd14364810e875f)) (q (w 0x2914418881c821f 0x1d2c0878799102e 0x1f2c3638175030a 0x43e39689270fce) (w 0x3442098a7905b9 0x179c2e885d3079b 0x71c4cb89a711a6 0x1f9c3968805096a)))))))))) (w 0x43e08786c70f96 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609019945),(1,554629177676250378731163729936),(2,14942159955973048942596),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(14,26391030841349),(19,60453338393663073563123862),(25,974901),(33,9408852905719020052633),(35,147018932215478466456184367503375276752900),(39,9740061028098951421956),(40,9740205143287027277828),(41,837725059920863261),(44,628943362507443418936215150755),(52,9371954901324905283721),(53,118761685704851),(54,900812294115631236),(55,1135011022094180476),(56,119860458881048),(61,61964385023750113577926813),(62,549504032302391315),(71,1062975419295498403),(75,95668115996806),(78,2048768509300306193827614299308036),(79,7247896585),(82,119687235224565491083509766),(83,980472087565787576298069237766),(87,1044928033423917201),(88,1044950023857815697),(96,125906699329709),(101,6174220307),(102,855784545655709849),(107,15052993565896005427204),(115,1764762774112797123438590556241924),(116,887309743919513732),(118,1252017190694215698),(119,1252047977422446610),(120,6494033124650616619061),(126,139650124783762),(127,623989486582548123243903131795),(128,77077544409622790849085592),(129,963870386419851410),(131,68726724927524),(135,628928854512033706960554041397),(147,1315884179333265633110311154237616734750162948),(153,8080516166485946712196),(155,8523238035801391882390),(161,121504424001589),(162,8389402683),(164,1139532214645030940),(170,549474892626935839),(171,53332488216599),(174,8707894651363544965293),(178,797232802361991302),(179,118757927362696),(192,6376087572),(201,8523238030302826963044),(213,99517749076101),(219,51987721358538431929761808),(221,140193101766704),(222,1035930730243580061),(227,8389607521),(235,124259512262803),(252,1026919682631073957),(253,869298094726373530),(258,1324083581899038754),(259,30830486299435568262791184),(268,842273747243344016),(269,1035923583082487970),(270,102815948365981),(271,1035927981531652258),(290,4563566611),(294,1148522370128240802),(299,2431064375634437656085536154981390103377748101),(300,563003283292323860),(301,17047437516),(302,12617949221),(303,8707732492637753811089),(304,1135037411917013169),(308,59380406312996),(314,79791797634489647120973828),(315,220702223016165384),(317,531481387455619119),(318,7121289989798489202822),(320,267426181904570926632681062406),(323,105015240040582),(324,1076457628526428294),(326,2069045965934690386126154739351560),(331,56524034377048545159151750),(334,4501537039771236974642),(338,12282405028),(346,8560194579840548241553),(353,55531847360520),(363,981896881436541108),(375,968382783818195111),(377,55531511816228),(385,250093207264793344846038638598),(389,1062976521022021796),(392,584365431650461100515561529484),(394,8449410519962276364451),(399,1148520721598988442),(426,139103053308061),(427,14647012061240264728582),(445,140192095010848),(450,869298094390812829),(457,2150175607069896720337866078683142),(462,887298196832829572),(463,109412279795844),(464,950348591616016516),(465,1022406185653944452),(471,14362263559),(474,11953940561512800755716),(479,125358017413317),(480,112163609419908),(481,125358017388676),(484,179226167279687),(485,179227241021511),(486,148380726074083324036531759050290251341830),(488,14362935495),(489,15436677319),(490,15436792007),(492,292183169190877664491053064261),(510,14942340130748496445506),(512,923326993851793540),(514,869299743993495686),(515,986377388634980484),(516,89070240825423),(517,59380406231075),(518,53332622811168),(520,5503557652),(526,6899906537417474179206),(530,56826376431345803499552908),(531,8449626709239144939661),(537,114912656949392),(538,128107467563177),(539,104465887019031),(545,12396644407632368042000),(548,123159329734856),(549,139100369035427),(550,123159329734800),(555,531478088451285062),(558,1360493835177742709519972781484735790412169234),(559,119861130453138),(561,55530907533333),(587,20771662081252574172268693514380263430),(591,139654956810397),(593,542281212823131344695930888326),(596,118781573940590636859768898),(597,436899197472735261),(600,8389353501),(604,8389402701),(605,53331481591837),(610,8389238813),(611,68726255067141),(619,50581091942425),(622,68727664902241),(623,972888031773327513),(627,1837521430901375006),(628,1576312102422495262),(640,1040449724912951449),(656,884815),(666,8707903660212067082409),(671,14499595754981330272292),(678,70126220951332925597876386),(692,59380406648900),(693,1148482783078531142),(708,9334921796641772249222),(711,100617462005910),(713,753731),(715,103366241132713),(716,16040902830),(717,17047609518),(718,499959486921359428),(723,130299510521904),(731,69822587350213885338714246),(737,1062977070777917636),(754,563009333827960868),(764,140193101783088),(766,247607956609005874137090015236),(767,14352044320389790793794),(768,14499438098204019703812),(769,14647012050793696116740),(770,1582191371073917402547305542893572),(771,14794586003383372529668),(772,14794766178158820032578),(773,14610172612439680614406),(774,15089733908562725355524),(775,140200483881008),(778,3252489),(779,3350793),(780,14351918195407746891782),(781,14462598659850004201478),(782,3219733),(783,14794640053176776130566),(784,14499618272979467206722),(785,68725986779165),(786,3252551),(789,3252503),(791,106115557138460),(792,12961311729172319095035640455412973574),(794,7969930299079226622021),(799,3252517),(800,102816485318825),(804,855787295844049043),(806,23576378033472625478598662),(807,900808995714924616),(809,3252549),(812,94568872820868),(814,855787295844180131),(815,756693807639068712),(816,14610298737421724516418),(817,104465886945443),(818,139648849559684),(819,15053020595190753755202),(820,6510313551),(823,139100905971740),(827,1026909785281298532),(828,56631627423780),(829,88859811093664354722398216),(830,729668911339962396),(831,8389607501),(832,963859390498111574),(833,810737003167514676),(834,864780198695960640),(838,100066430959748),(840,729666712316706840),(842,1134996176338190460),(844,454892702778163205),(847,58337423101966889293914246),(851,454916892235472925),(852,328785314866995220),(853,1947304454500553425822304321011718),(855,125358956970084),(856,65893984305373307922112576),(857,14631403655),(859,1040457420286353577),(861,59380406452244),(863,59380809375812),(866,17114194087),(877,58337570675921678262050950),(893,1026913082406707240),(896,119860458913820),(909,4501537034272000852003),(912,119860459012136),(924,4501537037571811065906),(927,1148522365094273072),(938,62870636635070970534658181),(941,53330676531231),(951,71333560125763489614766213),(954,68726725287995),(963,3557179417),(966,139100838273117),(974,968389381894627481),(977,119860459208768),(985,14647012061241271173124),(986,138550948839547),(987,1012664271464551554390421651462),(989,6899906537418279641241),(991,71333523232275341860118673),(993,2535571098588731946571302363709446),(998,53331213426717),(1007,100067706298500),(1010,35737349333009),(1012,125906632220845),(1015,15436791927),(1024,1040457421292904614),(1029,53330676359197),(1030,8389492795),(1031,139104060186805),(1032,2150158270771006118228631549427716),(1033,864796144299327633),(1034,139654957113532),(1035,3959857188),(1036,53330676531229),(1037,53330676531225),(1038,3959857172),(1040,8389484645),(1041,563003286043754525),(1042,15089787958356128956422),(1044,119860459159610),(1045,121504424476780),(1046,1013405584475758726),(1047,17114341559),(1049,6174449684),(1050,436865108451442708),(1051,6174449693),(1052,1071983720276500646),(1053,53332622712861),(1054,855784546460967059),(1055,12617949331),(1056,2089023),(1057,125908175700131),(1058,2150158270771006118235229424582662),(1059,18112881600841156542584293692463513606),(1060,8449514108801221181593),(1061,3557179421),(1062,139102986444981),(1063,837758600931737658),(1064,1026920232185536612),(1065,1139536614571606189),(1066,139103590383789),(1067,53330877587476),(1068,69823399088026170202333318),(1069,68726725246996),(1070,8389492765),(1071,6174761028),(1072,139103590424749),(1073,70126110225834137407783044),(1074,17114341563),(1075,103366241099939),(1076,454916893577551897),(1077,100616656674966),(1078,824256599149428880),(1079,855784545857069206),(1081,869295345141883030),(1082,119989614136321548591611908),(1083,574469467638996418572978274436),(1084,56631627382820),(1085,104465886789779),(1087,8389361723),(1088,8389091357),(1090,88521357598816),(1091,1139510223473844388),(1092,8560329682331811217544),(1093,1148518522240098457),(1094,140203705983159),(1095,9335097462319832473769),(1096,9335097462319832539309),(1097,103366241132707),(1098,50583373783069),(1099,8560320675132556468360),(1100,56826413405900393277423750),(1101,9408695226399170773030),(1102,9408663734191557648528),(1103,1148524020670529670),(1104,8338788606713825362083),(1106,139102986346653),(1107,139103321890973),(1108,139103321948317),(1110,842273747377660054),(1111,140200283398294),(1112,139102986395805),(1113,1582206226354241226135316910358532),(1114,869299194305044649),(1115,842273747578904726),(1116,1139536614571483293),(1117,2089190),(1118,1139532214243139642),(1119,779215655408902277),(1120,1148522920890466438),(1121,77076031551403474180931720),(1122,55529297059881),(1123,846779546565206189),(1124,855786745685713050),(1125,1040449725517078678),(1126,139102986403949),(1127,6936818045462370312349),(1128,465521676315952699018717667461),(1129,8389361715),(1130,118761685434451),(1131,139101174423733),(1132,9371972920122735861789),(1133,725165861937872960),(1134,4563836948),(1136,6308945942),(1137,255045572327589054522597621764),(1138,8560320698774136848516),(1139,59380137992209),(1140,163424104707293808320003088390),(1141,59380540940324),(1142,120411020517574),(1143,8523427179288354660498),(1144,8560320698772056490117),(1145,8389607525),(1146,106115422920868),(1147,869299193029795985),(1148,14647012061240600199174),(1149,3557064729),(1150,68726725320740),(1151,1040457422434017446),(1152,968374537145335961),(1154,262472608100405034160608231430),(1155,69823804758707675064729648),(1156,8560320698774203957381),(1157,1062975421308764229),(1158,328785314464317460),(1159,12483649703),(1160,8389042205),(1161,53198971810228306418278551),(1162,45084540575769),(1163,8707903660214080315556),(1164,968378385771675801),(1166,328785314934104084),(1167,436889298781052953),(1168,100617260679231),(1170,55531176271892),(1171,4362412064),(1172,55529900900372),(1174,454916893577748509),(1175,436884899660742676),(1176,91812442480676),(1177,59380406493220),(1178,7969961829224420925593),(1179,59380540940361),(1180,1144019871287689361),(1181,35738288889881),(1182,118209782268051),(1183,53332488560672),(1184,109413689352324),(1185,1031427680909017261),(1186,6174728212),(1187,53330676416541),(1188,1040435979809603753),(1189,102266461061291),(1190,16980222140),(1191,32439150026777),(1192,1031430429688086701),(1193,68726255534148),(1194,869292046472691846),(1195,4353895526038982172710),(1196,91812442480648),(1197,495449290224181289),(1198,50581091942420),(1199,53331213451272),(1200,8255143956),(1201,563003285574164505),(1202,7121289989798757638278),(1203,574474001664461016664517189785),(1204,8389435484),(1205,29139205824520),(1207,8389492833),(1208,139650661785757),(1209,139650661785628),(1210,8389435489),(1211,14351864145614343290884),(1212,8389435451),(1213,17047134372),(1216,139654956818613),(1217,139654956818589),(1218,8117414164280441512081),(1219,139101174407332),(1220,454892702644117512),(1221,102816485318820),(1222,8560194570494699421841),(1223,139100771754162),(1225,55530236444692),(1226,17114292407),(1227,68725651185684),(1230,68725986730009),(1231,1040435979809530006),(1232,9408884439714182324393),(1233,8412471985915394564120),(1234,64877025083414),(1235,8389361732),(1236,62870636635070971071570060),(1237,869290396399935622),(1238,7969961814378463568008),(1239,1013428676904353937),(1240,1148522920622030982),(1241,57732960187655974944956552),(1243,869292046204256390),(1244,1148518520494489624),(1245,12752158772),(1246,1040457421293019305),(1247,647216),(1248,824246703007883400),(1250,6174728260),(1251,4353895519990527082518),(1252,864796144097943616),(1253,6936754982421794078865),(1255,106115691372688),(1256,8154447273364238590130),(1257,127005875265686),(1258,454911396019609629),(1260,7121289991997915218074),(1261,972895730301067417),(1262,104466155495574),(1263,8389361684),(1264,531485236082286630),(1265,17114259615),(1266,864793387331919892),(1267,470474041341845907852789784730),(1268,68723033743385),(1270,118757994471447),(1271,15905456176),(1272,240189082819596848264240037894),(1273,1040450275608436886),(1275,3959857181),(1277,14610312254268725903426),(1278,9297974263098257735804),(1279,4362584105),(1280,140202766508128),(1281,119860459110452),(1282,6174179347),(1283,1556652),(1284,12751962140),(1285,55528088829957),(1286,53330676359193),(1287,15053020599040051101762),(1289,64877494984774),(1290,1035932928931324066),(1291,53331817111577),(1292,14631403702),(1293,1008892082800304153),(1294,1677885447),(1295,544759510605645776477924507788),(1296,17047609535),(1297,1062976521022054601),(1298,6510305300),(1300,7181475876),(1301,3959857177),(1302,824256599484997779),(1303,9334921796642040709254),(1304,738667313830600773),(1305,1139510223473844393),(1306,103366241132677),(1307,26391030816776),(1308,53332622778400),(1309,7231902889800170012805),(1310,67078128689202),(1311,212945635287622766310694371332),(1313,1144053408338509924),(1314,35738087710761),(1315,35738087587871),(1316,35738087579673),(1317,1040435979809480854),(1318,6510329933),(1319,2535524053240387856300673834663942),(1320,1252017190694215701),(1321,119688268318808558325563458),(1322,12617965749),(1323,6510207008),(1324,56630217932847),(1325,1024107),(1326,801729803912790148),(1327,35738288988192),(1328,14647165196274395291652),(1329,138553096503420),(1330,99517413490845),(1331,980477830443131667243044421638),(1332,283744370790965268),(1334,2150158270771006118239079124484100),(1335,454892702644117542),(1336,139102986346524),(1337,105564659392553),(1339,68726255534116),(1341,59380406329380),(1342,12961311729172318836749695477174288388),(1343,68726725320772),(1344,761196308224721041),(1345,84122706968609),(1346,53330676359185),(1347,144294678971646624732074235431289633161220),(1348,119688268377364150849486914),(1349,869298094726373552),(1350,8389402715),(1351,106115154280476),(1352,531481386717618198),(1353,99517815881786),(1354,531481385576587302),(1355,1765463836863447070),(1356,100617462063261),(1357,53332622319625),(1358,8523368657784315240601),(1359,983043171880908645190596796422),(1360,982954919004746136508650536964),(1361,55529901039652),(1362,29140413816851),(1363,980477830443131674390876635142),(1364,55531981414441),(1365,8523368657783107166361),(1367,55528894308372),(1368,103366241099909),(1369,55530236583956),(1370,1144013822497169554),(1371,7969817686545936883848),(1372,193137688850221267516594921478),(1373,4362338321),(1374,4362313745),(1375,6509994013),(1376,8560320671284265549957),(1377,1031434827398979717),(1378,1040432131183288470),(1379,8449545644995675234437),(1380,8560081978854747472005),(1381,1044930232648343685),(1382,8560329682332482404521),(1383,1148518522240229545),(1385,12148048019),(1386,12282380423),(1387,68726725287965),(1388,6936696433977169420421),(1389,12752183431),(1390,140203169136814),(1391,1139532216390623365),(1392,139104060088493),(1393,71333892167156816453861509),(1394,100617260679327),(1395,4353895527688249614374),(1396,436899746289295377),(1397,118210789040275),(1398,102816619552937),(1400,76774906955189633743585437),(1401,9297974259800998035580),(1404,119988322805682997972582406),(1405,8080529691580627828893),(1406,56826413396900891879309452),(1407,8117414164280441520261),(1408,59380406493204),(1410,8389361741),(1411,12617998517),(1412,4353895523839958990921),(1413,1067479020399337635),(1414,1139541012483776675),(1415,58337054131051667529400373),(1416,6510092305),(1417,1008898681950707761),(1418,810740296265924657),(1419,139104060137645),(1420,139650930303163),(1421,139100503318685),(1422,102816619479190),(1423,1148522920890761268),(1424,7969700589106730508424),(1425,118780356216756352330022916),(1429,119861130395734),(1430,139103590260893),(1432,9335083928977069547560),(1433,1144053408404865052),(1436,574474002143932229797817794694),(1437,1026943868732391520),(1438,12818325545),(1442,1008908577555259412),(1443,123159933714528),(1444,29140413874201),(1446,12027736550504988745796),(1447,124259243802771),(1448,9334908288042517373082),(1449,11073445941),(1450,6752269531134546804870),(1454,140200283398255),(1455,1139536612424073373),(1457,8781690634858845773990),(1458,59928820064288),(1459,66497819985342022083092614),(1461,972870438513459333),(1462,8523427210624637386885),(1463,628950012964690522429470466221),(1465,972888030967963793),(1466,7416374830838089588870),(1467,9408879909723054481552),(1468,972865490711093381),(1470,69218235057809072816455813),(1473,9335083949869669654692),(1475,8032074386990134676606213104476166),(1477,77077544414125838975705254),(1479,1035946675981058198),(1480,8389582945),(1481,9335034389382376636596),(1482,6420192104062886551686),(1485,12818325536),(1486,140200685797400),(1487,869290396399902854),(1488,574474000815766656490729963654),(1489,144294678971639197999012557251924394655750),(1490,69823915664426324584898696),(1491,465521676205209175934534566033),(1492,69822587350213336656715910),(1496,972895729294246041),(1498,1144014922679730308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43c1efcabf0e19 0xcbc429410f8ece 0xffe15f8aa487c7 0x182a20bcaf906ad) (w 0x1fea247c17102f6 0x193a087c7af021e 0x45c022805b051a 0xdf41bf816f030a)) (q (w 0x24f44cf89d30696 0x14f423780f9090e 0xae4490428d8422 0x70c14c82dd06fa) (w 0x19c2ad88890482 0x5d45cd44db8422 0x122c07c828d133e 0x43e3b3810f09b6))) (q (q (w 0x1a0a146c0530f25 0x43c3fd44db917e 0x143e25b8894821f 0xb9a087c10f0f5d) (w 0x43c2a5c2c512e2 0x9e01382e88aa7 0xd2c3fd88190e19 0x43c16280f905ee)) (q (w 0x2e6c17b45ad8aa6 0x16ce4c08a548b5f 0xa8414d85d1108d 0x178c2f384fb09ca) (w 0x201425e88230706 0x1f2c36384ab0b66 0x1fcc386817d0fce 0x16b42a9810f0e5a)))) (q (q (q (w 0xe8a14dc7af0ff6 0x2d8a2a9c51b0356 0x3e407985531442 0xa6c108858f05ea) (w 0x43e08782c515aa 0xbf418b828b0435 0xbf40df83168517 0xa6e2c0808e837f)) (q (w 0x3c09789cb012d 0x16b601e8b748aa7 0x11de01b803b08ed 0xa2a31cc3c70df9) (w 0x135412d41bf837e 0x260c1818a43099a 0x1f2c36384870fae 0x19163b3872d0fce))) (q (q (w 0x21e400f82031165 0x5d40e6898914de 0x2cb41518a5f0ffe 0x1f9c36381050132) (w 0x5d4533401f87ae 0x29141bf80d115f2 0x10743cc881d102e 0x1d2c36487cb003e)) (q (w 0x182a00fc6c70fce 0xd340688af9170e 0x1e6440e8817069e 0x122c00f834b13ba) (w 0x1cb408788030f96 0x1d9c32286c70fce 0x1aaa00fc76707be 0x7c3fd46458136))))) (q (q (q (q (w 0x1a862668ade803f 0x1ab60de8af10cca 0x1ffc10982470629 0x70c0e68665012e) (w 0x109440b807900ea 0x1e45da46c18f32 0xd1435684250d82 0x43c3b3872d0e96)) (q (w 0x45407b80f3007e 0xf7c3b3401f803e 0x51a00fc7fb003e 0x7c3d743df8316) (w 0x3445d182dc803f 0x16e42e885d3134e 0x1f5c0e384b5132e 0x1b1c3e587e7100a))) (q (q (w 0x179a356c487003e 0x17442e989c5079a 0x71c25a89970b72 0x1f2c3f388050fe6) (w 0x1cb400f86ad075e 0x2d1a00fc7fb0ece 0x6e417243cd899a 0x163c17b82910436)) (q (w 0x163a10dc2c501f2 0x5f44b946ad942a 0x86c17b834b06fe 0x1fec00f82c501f2) (w 0xbb210dc10f0f5e 0x1e6419480ff01fa 0x3f640285e30baa 0xe0c13c82a113e1)))) (q (q (q (w 0x5f4311882306fe 0x12d407e80ff8e1a 0x86c3f985b3100a 0x1ebc3fd86c7003e) (w 0x2d5417d401f8e5a 0x62c5ca40fd95b6 0x1840cb81168437 0x1b9e0c580968d83)) (q (w 0x1c2602d86c1022e 0x81630086430409 0x8e2391c6c10dcd 0x2e6c07e4729841a) (w 0x45c04a816f0e8f 0x1b04332805b0e12 0x3e443586c915d6 0x1fec3b38abf0e1a))) (q (q (w 0x2bac55a82e88efb 0x121c1e9877d058a 0x5bc0c587468efb 0x28ea3a3c6c1022e) (w 0xf943a5879583ce 0x25c106823e8f57 0x1eac3a58acb03ce 0x1eae07b80670d92)) (q (w 0x1eec11c82a906e9 0x198c3a5820903b2 0x3dc07987ab0cca 0x1d1e3d780670e8e) (w 0x1eae15482b1012d 0x1c323d8c1d90472 0x1df455f848b0e8e 0x1ebc3fd810f003e)))))) (q (q (q (q (q (w 0x1d1e0f2874a821f 0x43c3b382c505d2 0x12dc386401f803e 0x1df607c8b8e821f) (w 0x1f162e389411269 0x80631482010c01 0xd9404b85ad1641 0xb340df436786ce)) (q (w 0x5bc08c41bf865e 0x46c056886c8f93 0x1f4607c80ad823a 0x1f4408e805d1281) (w 0x11fe07c877d08fe 0xf7a1ffc3ff082d 0xc9c3a443df825a 0x11441ec89c4882f))) (q (q (w 0x117e250845e87b3 0x1f420afc15f08e5 0x3cc08e4473858a 0x47c05a886c8efb) (w 0xeec43b80e901e6 0x157444b83ef07da 0x23bc44443ef80ce 0x28ea3f0c2110ab2)) (q (w 0x1fde1dd87eb83ea 0x18040b78a470c35 0x29140e580d10232 0x1e6440b881d150a) (w 0x1f2c36381ad037a 0x201e55f870d0fce 0x20264e284ed07b9 0x238c07682010a89)))) (q (q (q (w 0xafc06882de8403 0xe9c1d68201103f 0x11c44d284e51012 0x1f9c3e583c708ae) (w 0x1812100c4510d8e 0x29140e580d109ca 0x205c40e88e1150a 0x6f4403879901ca)) (q (w 0x1f9c3e586c7035a 0x290a1d3cabf0e1a 0x129425a8805068a 0x10e431a43ad8e96) (w 0x5bc1d684fb08ce 0x1fdc33280f30232 0xfb222bc74b0a3a 0x73443c83a50ac2))) (q (q (w 0x1c341d384570ffe 0xf543d7874b157e 0x1fcc10087d708a2 0xe9e082872d1006) (w 0x1e6443f829b1009 0xa2a0dec1bd03c2 0x21fc3cc832d06ce 0x19941688b2d100a)) (q (w 0xeb423383a5037a 0x1d2c3fd86c90a3a 0xa6e07986648517 0x119c1d2828b037a) (w 0x1d2c3fd851d075a 0xd942d641bd88a2 0x7f41668ae505ea 0x73440b82270f32))))) (q (q (q (q (w 0x1f5c02e81bd0ffe 0x1fcc1d38201008a 0x1c3400f810508fe 0x1cb43fd8803157e) (w 0xe9446a8466837b 0x62c08c42018fd6 0x292c0f088a106ea 0x8043e286650326)) (q (w 0x145c07c874b075a 0x10743cc418b8ffe 0xa45b7880510fe 0x292a014c6c900aa) (w 0x199403681931272 0x1d2c1d6818b0052 0x1f5c18187ff0a2e 0x1cb43f387cb0d8e))) (q (q (w 0x3e403589f301f2 0x91c2cd40298ff6 0x8540f081c10aaa 0x24fa035c517059e) (w 0x1994079811902de 0x27141d287eb00d6 0xc0c3ff874b075a 0x1f2c36387d707a2)) (q (w 0x1fcc55f870d0fce 0x13ec07287c880db 0xfc41e28439134a 0x155c4e283a507da) (w 0x1b9a0c5c7ff075a 0xb3408c81371642 0xf2c29f8656826f 0x394470847509c2)))) (q (q (q (w 0x114429e87e70f96 0x1e6409b819387ae 0x1b240c581cd102e 0x1fcc0368abf0e1a) (w 0x4de364841c80db 0x205c0c5ca450c61 0x1542a986648403 0x4dc0498091032e)) (q (w 0x3441008799065a 0x2ba41ec846909ca 0x1c343a583ad00d6 0xc0c3ff8451157e) (w 0x1f2c3f386c70f5e 0x1ae3f987d707a2 0x1e64596887f1009 0x1fec3ff83ad026e))) (q (q (w 0x64c58e41378e96 0x205c113879903fa 0x2afc3868137039a 0x1ac03180450ff6) (w 0x6f401487f300da 0x1cb400f8abf0e1a 0x152c07f40298ff6 0x11cc3f985b3100a)) (q (w 0x7c39680290ece 0xa63fd87af0d8e 0xaa43cc8b530471 0x1d2c10686c9083a) (w 0x4840b38197012e 0x1fec55f870d0d92 0x187a035c01f0052 0x46c316872304e6))))))) (q (q (q (q (q (q (w 0x13b421f846914a2 0x26941f084e501ca 0x19c3eb83c708e2 0x1fcc228806b008a) (w 0x7c082880308fe 0xa436487e70d8e 0x1b63fd8abf0e1a 0xf4440082c30ffd)) (q (w 0x1ac02280670fae 0x7c03682111556 0xbd2035c0290ff6 0x25c1068239050e) (w 0x4840b38ab5032e 0x1b616286c90efa 0x2944071861d0c51 0x119c0b080bd0046))) (q (q (w 0xf1c23a847108d2 0x16414d40bd88a2 0x200c10882970b1e 0x19c3eb80bd00b3) (w 0x12d4036805b00c2 0x2c6c3e888050fe6 0xb1436481050272 0x2ad4152406d8ece)) (q (w 0x1d9c014801f0efa 0x27b44d240bd80d6 0x1643e887f3078e 0x18403380690fae) (w 0xb1403680bd00b6 0x7c014806b0ece 0x186a00fc7fb0d92 0x7dc34640298952)))) (q (q (q (w 0x1d141d5873a80b3 0x1ae1d9852880d3 0x193a036c581162d 0x263a05ec015001a) (w 0x78c02c40ff858e 0x4de0ba87b680b3 0x64e2ab85171121 0xbaa0dec05d0fed)) (q (w 0x74028420183e2 0x1ae0e7806a842b 0x73e19886a110a5 0x89e1a183450e5d) (w 0xc20b5c16b0269 0x344502405d80ba 0xa2e1dd853a84e7 0x5ae18b816b0639))) (q (q (w 0x91214dc2a915f9 0x2ac4342424581a2 0x1a62161c867107e 0x133457f436581c2) (w 0x59c04b43678262 0x2a7c1ab43a796e6 0x14da1abc61b0c16 0x2b4c00c43ad8ab2)) (q (w 0xfc60b8835687b3 0x135420ec5850bdd 0x7e00f878088af 0xe641ca89150db1) (w 0x11ce3d982dc88e3 0x11fe26a84cd00e1 0x265c16f84ad14d9 0x13861d987b28953))))) (q (q (q (q (w 0x1e8a2b0c57f0be1 0xb1451945b38b0a 0x79416586588be3 0x219c17682e703d6) (w 0x158626a85608c0b 0x20f2016c02d0781 0x77c32f461d858a 0x1962316c70f03e2)) (q (w 0x18b40f281db03d6 0xcae19584168c5b 0x2c2220bc4ad0bc5 0x794532463188a2) (w 0x119a31ac7070e8a 0x1a5234cc4c10762 0x12244d746c983b6 0x1c8e41f862c8dcf))) (q (q (w 0x31e07d812b018d 0x149207dca5b0951 0x1c3a095c3950736 0x28dc33d44a99316) (w 0x29e0b980a68cf7 0x28623dbc4d31161 0x2c3405e47c98b0a 0xa7c1f840bd8e76)) (q (w 0xfc61be837f054e 0x1ecc53e80a71575 0x191601a8644814f 0x29a3fbc4a51389) (w 0xcac17640a7857a 0x1fda400c74903ca 0x9423547f7874a 0xb7c47d85bf014e)))) (q (q (q (w 0x5ec1c140a781b2 0x16a42078442900f 0xa8c114440f8b4a 0xd601a80390d1e) (w 0x8e2221c2bf05bd 0x145c447480980c2 0x1f7e16287de9047 0x2a022cbc3330b2d)) (q (w 0xcd41c248278346 0xe1626688b8866b 0x233a418c5cf15cd 0x173c318483d859a) (w 0xeb628b83ac8c63 0x1b9a22bc34508ad 0xb4406346e7834a 0x211e28b8b6c818f))) (q (q (w 0x2df2438c48712cd 0x443d8405780ae 0x1c2600387088f63 0x21b3c32d06cd) (w 0x87457840018442 0xa5e56a829690fb 0x154a441c5591671 0xe6c04e4553865a)) (q (w 0x9e0b68026813b 0x49a12bc09104ad 0x156c43841278b62 0xa5e166829690e3) (w 0x95a447c0e11645 0x114409342578806 0xd043918886824f 0x2a743ab4723858a)))))) (q (q (q (q (q (w 0x1bba3b1c75d0ec6 0x208a448c331065e 0x3fc3a648238ab2 0x20fc433865881ff) (w 0x219e16381ab0c82 0x228e006801714b9 0x1f02062c0c508bd 0x117e1ca839b0a52)) (q (w 0x22ae01d80390a89 0xba2364c1eb0d91 0x2bec03848b383ee 0xe72467c2cd065a) (w 0xa84403402f805e 0x235657987488543 0x1bba289c5130a81 0x1cba46fc329064e))) (q (q (w 0x240e46f86f1065a 0x2456376833f0e1d 0x1cc410e80150d19 0x248616289189237) (w 0x119a42fc4ad10bd 0x1cc2491c525082a 0x1084016492b843a 0x1c3d5876e805b)) (q (w 0x1dbe03c826e8843 0x105a3d5c09d0a51 0x12fc58244178ba6 0x12fc1d889a6926b) (w 0x192431684a89273 0x293a254c8df0dda 0x219a4b3c417126a 0x249c25448df91be)))) (q (q (q (w 0x23f2254c34b11be 0x232450348df8aee 0x130c09e81231193 0x48e1a584a901aa) (w 0x4f62fb8a550f01 0xd2c09e83291411 0x2112091c12302ee 0x284a09ec7b90d6a)) (q (w 0x7ac15244a98b9a 0x211452787e492db 0x1f9620b8a5b126a 0x10b44b8ca130fb1) (w 0x1f9c36387e492e7 0x1e641a6834f0f96 0x1f92091c1231082 0x1f9601a871f0e32))) (q (q (w 0x2aea09ec7d90279 0x105c408497d82fe 0x260e0ac8a6892ff 0x23ec46e802501f5) (w 0x1f9c3638997097e 0x1e0207dc0d90f96 0x3ec3b3498f9082 0x48e420812301f7)) (q (w 0x9aa4c8c18314ad 0x13443fc499980e6 0x54451499b8e16 0xa3c2cc46b38d66) (w 0x110622084fa851f 0x26be06a84b71289 0x9e44c18ab912d5 0x36416f83830576))))) (q (q (q (q (w 0x10b421784a892d7 0x20144c08814936b 0x24ba40ac8410246 0x354162834b086e) (w 0xb1417383430e1a 0x1fec0918805131e 0x1e6240ac841102a 0x24be38687b7103a)) (q (w 0x1fec06c8123100a 0x5dc4b541239082 0x1d9c3f386c70246 0x25aa091c841102a) (w 0x1f9c36381230306 0x48e42088150ece 0x874100883f0d19 0x80637982c70e62))) (q (q (w 0xdfc1be817312cd 0x8061008768902b 0xdcc0a9896706f9 0x1a6c3b985f3052a) (w 0x48c1bb85f70eda 0x54e3bf820105fe 0x48c1be8a4912cd 0x242e28c890a8403)) (q (w 0xb924b3c1e505c9 0xb144b3496b8c5a 0x1a2c37f881492cf 0x48c40d498f8df2) (w 0x6dc4b387e49037 0x105c52d8935053e 0xdfc0bf817306fa 0x54c09189ff0246)))) (q (q (q (w 0x20fc36482e482ff 0x48c16289ff0e56 0x7020a9c15302fe 0x6de28c817f849e) (w 0x1cdc39e86930401 0x263c19f83290e66 0x1bc38541c18246 0xbd2037c1530382)) (q (w 0xcc3a6415386d2 0x1d4c09188148383 0x752100c7590d2e 0x148c4bb863d0546) (w 0x237423885e1004a 0xaf415f88fb143a 0x3643c3837d0b72 0x1bc09181050402))) (q (q (w 0xdfc0b980a68403 0x1b0c091837d053e 0x2b72053c7c70fc6 0x29c3b2417386d2) (w 0x1bca037c06f0402 0x1bba053c06f114e 0x27fc33786ed12ce 0x1bc4538123014e)) (q (w 0x8060b48372814f 0x13341bf8183168d 0xd0c09188a5129a 0xdfa0c1c0a700de) (w 0x29c0c181231436 0x1bc11388a8814f 0x1d7a0c1c0a70de2 0x29e05381831036)))))))) (q (q (q (q (q (q (q (w 0x1da20c1c12306fd 0x22c43c382e58576 0x129406c88328d93 0x29c03786f30d92) (w 0xd1451587328d93 0x29c03788a90f6e 0x17b444886f48f6f 0x20cc16f84a50576)) (q (w 0x29c03787b701b2 0x28ac40d879080df 0x1f961e685ec8f6f 0x1b2405389950f6d) (w 0x5dc0c1406f80de 0x2f2037c06f014f 0x168a05ec73b0b0a 0x14f42cc41838872))) (q (q (w 0x152c03787808b33 0x29e03780a70e1a 0x24ba07dc06f01f6 0x3ec40281231276) (w 0x1d9c40d87fb01b2 0x52a037c06f014e 0x1eaa053c14f0152 0x3ee25984a708ca)) (q (w 0x2a82091c4d50799 0x6bc2fe43cd83a2 0x19842e98a888a97 0x2bec32488a28d93) (w 0xcc416683690ac2 0x20560f389988f6f 0x206e04982b111a1 0x5ca451c1e50549)))) (q (q (q (w 0x5ce1b48aed1292 0x17142a848a5859a 0xc7a453c2111292 0xe6423a424d849a) (w 0x29c44c431f872e 0xe662e68956814f 0x11d60d28b9f003d 0xe8224bc5d5092d)) (q (w 0x2e2a0f1c1f703c6 0x3ec1794899841e 0xeac49480d101c2 0x22a610487b085e7) (w 0x1daa468c577020d 0x9244ec492f86d2 0x144a4abc32d1356 0x56432245138b1a))) (q (q (w 0xc5c14785f492cf 0x266629e88ba931f 0x270e2e885750bbd 0x1e0a4b1c9630f49) (w 0x160c3d149cb902e 0x274e2d98734939b 0x6e60fc81b916c5 0x17da0fcc2e505b9)) (q (w 0x293c40349d786d6 0x296c25884c5108a 0x15dc0e6810693b3 0x116c07a847c93bb) (w 0xa2e2ae828a81eb 0x1a1223ec517122d 0x87400a86b10ede 0xa1614282508d63))))) (q (q (q (q (w 0x1dbe3c181450f59 0x245e033855b047d 0x1a124f5c32d0e69 0x5440a58079025e) (w 0x27c60a189ed843a 0x66c10d89d7003d 0x1cd44f586a513e2 0x7343d680331396)) (q (w 0x29e09780a693af 0x17924f5c1cd11f5 0x27ac36b45e58aee 0xcb44f649d793ae) (w 0x50c4e5873513db 0x272e27588db0f5a 0x15cc4bfc81f12fd 0x1e0c2ea85e10af6))) (q (q (w 0x72c0e2873513da 0x1e6c36b88db1396 0x50c27586a30f42 0x32422148db8f5a) (w 0x71415e82dc8193 0x1ebc49785f68887 0x236c06c881d0f06 0x24be2b385c091b7)) (q (w 0x1b5c32489851181 0x70c0fa84d70d0a 0x272e10e832d0d4a 0x10a2053c2d5014d) (w 0x4c44e686b1077a 0x29c3428079029e 0x27b40b784fb0872 0x29e10e832d0d4a)))) (q (q (q (w 0x11b457c841314a5 0x53e12c8a2510b6 0x50c25a89cb014d 0x275c3d487af0ede) (w 0x1cd43d688db0f4e 0x15dc06087a8814f 0x29c3a8833f0f5a 0x1dd43c140c18e6a)) (q (w 0x1daa060c0c10f5a 0x304194825994aa 0x125a053c0a70ea2 0xaec2ea85e10af6) (w 0x56413f86448183 0xca61be82250456 0xcc4bf8461125d 0x207415d85e3082a))) (q (q (w 0xcb44ab814c8853 0xb44360889c88db 0x202444e46a581e6 0x200a358c2cf0412) (w 0x1ab417b476f9176 0x1ab6162801301e6 0xe441c5835d136d 0x62e542818a8eeb)) (q (w 0x9b2184c2bb0611 0x26ac4ab8249027e 0x200e02d8ac084db 0x2d42404c3251515) (w 0xc942f6485b825a 0xe2c15984049177 0x121c4d648db8722 0x26b614185a8925f)))))) (q (q (q (q (q (w 0xb8a4e5c3cd1451 0x273607088dd004a 0x53e25a8273029d 0x4565cf811510e5) (w 0x21fa4ebc1e91705 0xa61a7834d0052 0x272e30589cb1089 0x207c16e834f0315)) (q (w 0x19824f6c2bb13fe 0x21cc5cf49f18ba6 0x24be03380f9125e 0xe0a4fac4c31129) (w 0x72421449f98652 0x2acc2f080e105ba 0x10a2502c5d50576 0x175440b85e1038a))) (q (q (w 0x10a40e582dc8853 0x28262e384808853 0xfc508ca8306fd 0x20bc332403d807a) (w 0x1bc01e8688942b 0xfc02082fb0696 0x3c00386850d3a 0xd7c56d403d8022)) (q (w 0x1c007803d0cca 0x178a003c69d0022 0x106c219400f8986 0xf629e83d28023) (w 0xf5201fc53d0abd 0x145c3b740418a7a 0xf562a8876e87a7 0x1dba20dc54f0edd)))) (q (q (q (w 0x14f410f45178aaa 0x153e2ab876e843f 0x1dba2a8c55b0edd 0x8443b745558ab2) (w 0x146e28d876e8423 0x1dba2abc5950edd 0xf3c3b745498a92 0x82e105876e879f)) (q (w 0x1dba107c20f0edd 0x23fc3b74217842e 0x156e483876e8ab3 0x1dba29ac5350edd) (w 0xc2c3b7455f9342 0x1656511876e8617 0x1dba2dbc5b70edd 0x22243b7454d8a9a))) (q (q (w 0x1a76477876e8d13 0x1dba444c8cb0edd 0x27cc3b7485990b2 0x23be5b1876e9197) (w 0x1dba423c8470edd 0x2e843b748839106 0x21c6438876e91ff 0x1dba483c99f0edd)) (q (w 0x4043b7499f959a 0x1ade35b876e8203 0x1dba41cc8390edd 0x14f43f749a1974a) (w 0x1406280876e8fdf 0x1dba4f9cb770edd 0x64c3b74a1b9752 0x1f863f0876e8327))))) (q (q (q (q (w 0x1dba0dfc53d037d 0x208c3b743ad875a 0x26f64de876e9047 0x1dba4a4c9490edd) (w 0x229c3b74a1d958a 0x245e48b876e914f 0x1dba4c7c53d131d 0x6e43b7447d88fa)) (q (w 0x1dbe44c876e8373 0x1ab2147c53d051d 0x1bc342453d8a7a 0x34c41a46ad86ee) (w 0x226601b8a3e906b 0x24ae3b4892b0de5 0x9241898257012d 0x255403d82710622))) (q (q (w 0x108c03c812d0282 0x1ee003832d0832 0x1c2fb86e7113d 0x25e00380968283) (w 0x20b212bc0070809 0x1c1444311800e 0xc4e00388c08513 0xa1a202c0071361)) (q (w 0x1c2004287800e 0x106600386da8803 0x21da1d0c0070741 0x1c20346db800e) (w 0xe8e00383a2880f 0x25521cec0070739 0x1c099482d800e 0x21de0038a2e8267)))) (q (q (q (w 0x16da44fc00714b9 0x1c07445b7800e 0x230600389aa81d3 0x162213ec00704f9) (w 0x1c34f4589800e 0x59600381648d3f 0x21624aac007136d 0x1c4414859800e)) (q (w 0x23fe00388fe9107 0x128a4d5c007173d 0x1c5b344a3800e 0x26de0038a1a9363) (w 0xe9a1f7c00707dd 0x1c3db43a7800e 0xbe003802e8f6f 0x255a10dc0070435))) (q (q (w 0x1c0f14957800e 0x11d6003847483c7 0x9b2236c00708d9 0x1c4b2426d800e) (w 0x236e00388da92cb 0x24ba08ac0070229 0x1c3ba492f800e 0x92c10e816a800f)) (q (w 0x38404e416b8026 0x28043fd4775848a 0x86c0488ba69403 0x286e3528acf113a) (w 0x1c24510c0f7012d 0x289e10889169447 0x1f92335c66b081d 0x273c1c74a2f8ac2))))))) (q (q (q (q (q (q (w 0x28ee12b83189467 0x1fd43a1806d1689 0x28fe3fc82e3039a 0x1fd2520cb2d0e85) (w 0x37c3828a41118a 0xcc409185ee9483 0x23ac20580469487 0x88435c87bd1626)) (q (w 0x1fd40e68a430ade 0x1e441988a2f0f4e 0x37c06887051482 0x1fe45008a3f01c2) (w 0xd142c287e4808f 0x37c38287430ff2 0x1c1409185e88663 0x48e3fc833101be))) (q (q (w 0xae415d81730f21 0x1c9409182df0ef2 0xdfa023c7fb008e 0xdf2091c34f02e2) (w 0x48c1ab834d04f6 0x17220b9c50d0066 0x47a13dc51b059e 0xab40b243319356)) (q (w 0x20241a981fb0716 0xb144594165864a 0xc961e985c883f7 0x1d7c3fc834114a9) (w 0xf3c07a4047808e 0x1d0c023877881eb 0x954096846c808f 0xe3a1a9c419105a)))) (q (q (q (w 0xb340a9446d8332 0x154403388fe8fcb 0x209c4e782f68ff3 0x7b41ec47fb858a) (w 0x70c4fc43d983f6 0x4e439287db05da 0x22ce2ae89089013 0x11e247fc28f0bf5)) (q (w 0x6c41844a2f879e 0x29064798046947f 0x1d7a516c2d11459 0x1d0c0e181e5102e) (w 0x243c1354a438f22 0x2274362821e84d7 0x172c2e28519003e 0x18410fc47d0a66))) (q (q (w 0x14661bb823b0486 0x14e400c828f15c5 0x10142e282d10bea 0x7c3588743113a) (w 0x287a147c3770b96 0x124410d80750d4a 0xd344ec80030e0a 0x1d7c15d80c102aa)) (q (w 0xa3c1ec80990122 0x1ae43bc86b1041a 0x290c3a187db0f7a 0x12942f084150ade) (w 0x29043fa8a5b0bc6 0x1b8c00f87910baa 0x172c023837700de 0x18414787788007))))) (q (q (q (q (w 0x14642aa80030472 0x1fd42f0856f1486 0x1b8c3c885d51482 0x87a001c04700de) (w 0xd2c07b82fb0466 0x1b8c1bb837d0ef2 0x25c14c8a4300de 0xc3a182b10552)) (q (w 0x17842b78a410fea 0xe02387910baa 0x1d0a060c0f3115d 0x41a10fc0030c82) (w 0x1de2083c577079a 0x22943bc428f9362 0x1bc371801f0006 0x87c3af803306ee))) (q (q (w 0xb341b4898e8007 0xce413e8778843f 0x9f63a180030f4e 0x1d0c19182af1515) (w 0xf663bc80030f4e 0x36c09d8a3f03a9 0x36e2ea8817103a 0x18fc06d85970ebd)) (q (w 0x15cc2f184b10cc2 0x1ef42f085770af6 0x1e9c11087430fb6 0xf643c885d50006) (w 0xe023827d0e0a 0x26ac106891310e5 0x9f60308a3281b7 0xf6615882a9012d)))) (q (q (q (w 0x10a220ac911008d 0xcfc40444298576 0x146603780030e86 0x2c4c28c88810e09) (w 0x2cea28cc003008e 0x11c2ea82c512a2 0x1de43a185190f4e 0x1ef435c84288a33)) (q (w 0x11c00187250fb6 0x106228cc5190ebe 0x20b457e425384a6 0x1066191818d1182) (w 0x270c2ef860313e1 0x131e2bb840b098e 0x1fd420a87e90ebd 0x1e443a185e70aee))) (q (q (w 0x2a1a20ac0470a32 0x296c20b89f901c2 0x1d7c4cb881f126a 0x1f6c3de86b90fd2) (w 0xc3928b13008e 0x1d0c28c8791082a 0x18fe50087a700de 0x2ec00c807900b9)) (q (w 0xeac1d887d3098e 0x149c29281c3074a 0x1ef435c85df0b6a 0x87400187250fb6) (w 0x1b8c3a185190f22 0x15dc50087a700de 0x1c1431f87f5008e 0xa3c3824003882a)))))) (q (q (q (q (q (w 0x1d0c00184a50986 0x1b8c02385190f22 0xe50087a700de 0x23e457c80e108e5) (w 0xb1419982e68033 0x17603787ae808f 0x7e019801f0dd6 0x14e2147c9990fcd)) (q (w 0xf4c218842b0b4e 0x88e14781c30446 0x21943d082a3137d 0x1f9c11188170f16) (w 0x105625a86688447 0xe941d582230fb9 0x10b421583e107ba 0xf862b785208447))) (q (q (w 0xe941d585350fb9 0x1cf4216842b07ba 0x1c7c14785210ade 0x5043f342238446) (w 0x25cc42c81008283 0xa3c21780330282 0x40611187cf0fce 0xee4373831305ad)) (q (w 0x17dc02188ed10c6 0x154416c83cf10e2 0x19c24487e7051e 0x1f3c3d0806f0dbe) (w 0x12a43ec40438446 0x10b408080430283 0xf3c1ea4043885e 0xda416689488203)))) (q (q (q (w 0x7e021801f051e 0x70c36f80670d11 0x1f3c2a888171322 0x7c3c5828f0446) (w 0x7e02180030f42 0x10b400f88590281 0xa3c11187cf085e 0x13d43c685a2803f)) (q (w 0x10e21784310856 0x25c200fc01f0ee5 0x10bc21680330906 0x10220a0c2230f9e) (w 0xee600b8015001a 0x129426988370dfd 0x1bc36f83110a06 0x88c3e785510abe))) (q (q (w 0x7c147814107a6 0x22c416b41418fce 0x140424389a111da 0x12a437f87d9079e) (w 0x10bc21682d9157e 0x1b7c033828f003e 0x1e840a080031322 0x19a2188c2230f9e)) (q (w 0x5040018311094a 0x15fc2ca41418f42 0x132433480028623 0x7c18883b9094a) (w 0x7e14782230f9e 0xcf415d884b0dfd 0x7c45d85ed0f16 0x684001401f8282))))) (q (q (q (q (w 0x68626980028283 0xa0cfc19f0005 0x133c001419b8336 0x102626880028623) (w 0xa217c4470005 0x13f40014445888a 0x11ce2448002888f 0xa241c4830005)) (q (w 0x69c0014485890a 0x12262648002834f 0xa263c4cb0005 0x63c0014195832a) (w 0x6a60d48002831f 0xa0d2c1a50005 0x13fc00144c98a12 0x133e28180028997))) (q (q (w 0xa268c5050005 0x13ac22440038a0e 0x1136275844c8893 0x122a269c4eb09b1) (w 0x24c23a448b89d6 0x3d624380f488eb 0x2c22126c3690499 0xe410244d98b9e)) (q (w 0x81611183028073 0xbca181c377161d 0x15dc42e42f38446 0x1b7c0d3839089d7) (w 0x12940e6866909ae 0xcec42a85ef0fba 0x16a42b782990e7a 0x1c7c218842b0b46)))) (q (q (q (w 0x12241dc401f803e 0x7c3ac884d0622 0x7c3ac83370086 0x4f43e88772803f) (w 0x22c04185c7136a 0xfe41fb83f3011a 0x7c3d0806f0dbe 0x26d4517813c8087)) (q (w 0xfcc046808b0106 0x10e02183f907ee 0x10c24389b50fb1 0x7c3d0806f0dbe) (w 0x10e1f085ea803f 0x1d6402183410e79 0xa3c00f87cf0446 0x10e14a8598803f))) (q (q (w 0x2d626780b50995 0x7c3f185770a41 0x7b456943e18fba 0x11641db83b889fb) (w 0x120c2b784790b86 0x10c421584150b46 0xf3c2a7801f0fc6 0xfcc1fb89b5027a)) (q (w 0xfe4041808d0116 0x1cf42b7815c803f 0x10ac1ee8521074a 0x1f3c1118759085a) (w 0x11e200fc3d3003e 0x7c1f040838906 0x12144ed401f851e 0x18841e485128117))))))))) (q (q (q (q (q (q (q (q (w 0x7c33986710c4a 0x7b4428408d89d2 0x1b3c0378734827b 0x88e03786d282bb) (w 0xbe2147c4a10b91 0x44407280a112b2 0x95a024c049021a 0x37c37a40a180ea)) (q (w 0x43616e82e30576 0x238a088c01f0c99 0x7c3e143b7803e 0xf7600f860a8773) (w 0x18621f0c01f0cc1 0x7c30d43f3803e 0xfe600f861e87ef 0x199a20ac01f1049))) (q (q (w 0x7c310442b803e 0x10c600f8608885b 0xff223cc01f0bfd 0x7c29f43fd803e) (w 0x128600f88448907 0x1172073c01f01cd 0x7c507445d803e 0x140600f8aa689ff)) (q (w 0x1aaa093c01f024d 0x7c2474503803e 0x4de00f8136891f 0xd5a04ec01f0139) (w 0x7c3224357803e 0xfc600f83f08a0b 0x2042283c01f0f55 0x7c07d4509803e)))) (q (q (q (w 0x125e00f849681f7 0x27ea28cc01f12cd 0x7c4bf4521803e 0x81e00f82068a7f) (w 0xa20c5c01f0315 0x7c4fc4029803e 0x169e00f89ca8b2b 0xca20a7c01f029d)) (q (w 0x7c4f64329803e 0x17fe00f87748b87 0x28120b9c01f02e5 0x7c2144609803e) (w 0x7e00f86c88853 0x1e8a2c7c0f30b1d 0x194c1f0460b8622 0x186e16285c88c33))) (q (q (w 0x187e23980f91195 0x236c1c481a904ad 0x19411e46218646 0x18fe19c8964847b) (w 0x155442488f111c9 0x17da320c3d303da 0x16642f946458626 0xc2c21385388c9b)) (q (w 0xd3c3ad442787a6 0x199e20285f68cc3 0x1a334c1f30615 0x17a2338c9cf0352) (w 0xb1444546738622 0x1aae0cf80968d13 0x1f8235cc3c70a81 0x1992362c88301e6))))) (q (q (q (q (w 0xb8a364c2cf05a2 0x25a012c0250046 0x31e07986c1018e 0x25ea367c0f30ff5) (w 0x130421546df8e8e 0x33c233860d095e 0x1afc2dd85110042 0xeac2928b010a56)) (q (w 0x15042ce89368983 0x15061e3850d0756 0x1ae22cec5770d75 0x17442f085670aca) (w 0x15dc4b084dc8acf 0x199226ec4b501b2 0x9c403c85bb8c92 0x1ec33246b9843a))) (q (q (w 0xe3203dc21d025e 0x94e191825304da 0x1ee098807b04b5 0x1ae2129cb1904a5) (w 0x94c12f825713ce 0x94e03d89570646 0x127425180a1028d 0x255c129842304b6)) (q (w 0x201203dc32300f6 0x16143b387ff09ba 0x199412d81f103ea 0x1bac09781310832) (w 0x255c0a0826d027e 0x874191887d0332 0x2d3a03dc07b06a6 0x2d421940a18596)))) (q (q (q (w 0x4fe14f8a58816b 0xe220a3c3350de5 0x1c338819512aa 0x13dc05184f4800f) (w 0x94e0f788b283eb 0x1bda12bc2ad1355 0x11cc26f40a7814e 0x1c1c3f486ee84bf)) (q (w 0x82c080426d8aee 0x65c2a941018a36 0x1924189836b06da 0x10bc00142ad865a) (w 0x1b12191c667034a 0x221404b43358082 0x36c13e4353834a 0x1c32211c2390833))) (q (q (w 0xe3c23681a711b2 0x1dbc36289b70ff2 0x241c07b80f9012e 0x16dc4e785c5058a) (w 0x166a251c8f708db 0x84447784a306be 0x128e2e2846d0126 0x68c25180f9022d)) (q (w 0x166c47744a388da 0x122c22244dd8746 0x1d1453b8804888b 0x112422385e90d8a) (w 0x23bc28584450b0e 0x48436282110ff2 0x79c3aa859b0346 0x70c4db84dd0056)))))) (q (q (q (q (q (w 0x3cc23681a30126 0x24044a4835f05f2 0x6e20d1c2110946 0x68c0ec851b0b36) (w 0x128c4a4890106be 0x11b404986c50422 0x24041af84dc8347 0x252436781db03d6)) (q (w 0x11b404981a3058a 0x267c2db41a38422 0x26dc0d18061046e 0x68e10889b70846) (w 0x6e620c82310d3d 0x6440dc80f7022d 0x172c4e3419192aa 0x95c06d41b9878e))) (q (q (w 0x273c178882681b7 0x36c0c88423071e 0x19c239811e81b7 0x7ae2da85428323) (w 0xc1420a812509cd 0x151c0b085b50b22 0x173c4e384d90732 0x273c17d4125878e)) (q (w 0x8be06d822f00c2 0x8c643989ab022d 0x33211bc8730661 0xac3aa425786ba) (w 0x8c4178838e8057 0x36c106822d1356 0xac1f3803e845b 0x36c50a8a3303de)))) (q (q (q (w 0x95c4aa82410346 0x1d2a015c115045a 0x36c0ec866306be 0x454516802a822b) (w 0x69c090402b845a 0x43c27d41a78056 0xfc1f48439105e 0x8b412b89550482)) (q (w 0xbc0d381a30082 0x36c11b80f3022a 0xac090819902de 0x43c0f78a14821f) (w 0xac11b80f301b6 0xf4504402b822a 0xac49780f91202 0x9f2015c1a3045a))) (q (q (w 0xac11a822f0226 0x83404b402b81b6 0x43e02d8ac881b7 0x44e10481db047d) (w 0x22bc37e89f70f11 0x79c39d41158e12 0x193c0ec873a8347 0xb3c44e41a38346)) (q (w 0x16c030864f034f 0x1a2408a875683b7 0x83439d83d901ee 0x76c01f823f0486) (w 0xd1a116c1a30fae 0x16042cc87eb111a 0x23fc40a82670a5e 0x22fc565807305e2))))) (q (q (q (q (w 0x45407b809707b2 0x8b40d187d703b6 0x1ca208ac02b05b2 0x76c08a822d8552) (w 0x25b43ab81a30fae 0x252c18a41158e76 0x8fc0a982b1007e 0xb3c10486b1113a)) (q (w 0x76c0d181150c9e 0x5bc2d741158fae 0xac3cf81a3822e 0x76e08a80f305a2) (w 0x76c030889d0fad 0x68a08ac11505a2 0x17f20d1c0f305a2 0x68a0edc2bd139a))) (q (q (w 0x11d408b422f80c2 0x22b445b80968463 0x14542fe423585a2 0x31a11bc3991062) (w 0xb44480845b041a 0x6bc2a085fc818f 0x1c3406387f3046e 0x207440b80df0042)) (q (w 0x1b1c3e582350f32 0xb44079822f113a 0x4542e582210176 0x25c1168740818f) (w 0x1a02117c121034a 0x69e02d8061034e 0x54c0fe8b5d0a85 0x16f415d878f046b)))) (q (q (q (w 0x95e42585cb0572 0xf412b8abf0115 0x1efc062824c84af 0x8cc296852f0b92) (w 0x1d02062c1ef059a 0x54c06282339596 0x1a04166889d00ae 0x1fcc06083690cc6)) (q (w 0x1d7412b87f280af 0x2dc56340c592da 0x1c0c062824d9586 0x198c020868100ae) (w 0xda4060889d1292 0x1c0a02bc7f3059a 0xac43a0426784ae 0x9f44d985f684fb))) (q (q (w 0x1b040f7805b0fe6 0xf444de80c50e06 0x288c10688c2818b 0xf444de82570e06) (w 0x25b43ae81ef00b6 0x31606287f3080a 0x13f4063c0c70eb9 0xac3d280c50d02)) (q (w 0x93a062c3d1137a 0x2b3c57283150f62 0xb3c10481dd034e 0x15c3f980c50026) (w 0x31640b875c8027 0x27ba0f6c1c303da 0x95e1f5853b0872 0xeec074827d1139))))))) (q (q (q (q (q (q (w 0x7b4121829904ae 0x19c36280410aba 0x15c3c780130fe6 0x4dc27184f88027) (w 0x195c32d8483082a 0x150c2a285910792 0x2c412181fd0386 0x1fbc2398439016e)) (q (w 0x10428683ed07d6 0x19c1eb87b90d6a 0x9f412040578132 0x1e9402b80b18422) (w 0x19c00987ed0056 0x267c0f382b680af 0xac108855f122e 0x1d0205bc89d0b8a))) (q (q (w 0x113438187f108ae 0xfac2398abf12ea 0x1a0405b804107da 0xb1416882cf0eba) (w 0x1fcc0338057113a 0x99a02bc0130fda 0x1d0408782a91446 0xf443f98405114e)) (q (w 0x1a04162875d00ae 0x1a0411982d1059e 0x2c205bc2d1059e 0x2c63f9889d00c2) (w 0x90c34081e5018d 0x1d0445482b11596 0x227404880610162 0xac3d28057016e)))) (q (q (q (w 0x1eec50d40578fe6 0x1e5434040b1859e 0x1fc41a286a50162 0x1fcc55f89750e06) (w 0x4c01f80670fda 0x59c11740b180ae 0x227415c82dd0386 0x1fcc23983e9085e)) (q (w 0x15c01f8067086a 0x1d7202bc0b10026 0x1a0202bc0571146 0x227457288bf1152) (w 0x2c63f98a2d034e 0x101404b80f7120d 0xb3c3b78681117e 0x84451680b10b8a))) (q (q (w 0x15e3a087f300ae 0x5cc153880702e5 0x1ee435a85f10eba 0x4c3f6802b0f4a) (w 0x1fb43c789790fe2 0x1fc205bc2110026 0x2dc10f832f12a6 0x8442868057074a)) (q (w 0x4c3f687410fe6 0x2b2c1f2803e816f 0x1c0c10d8a230242 0x8b40098211016e) (w 0x1d043f981a700ae 0xf6420280cc816f 0xe7405b8239117e 0x15c3f981a7005e))))) (q (q (q (q (w 0x1dc135402f8e82 0x241e14077883e 0x70c0f280c4816f 0x1e3c15880b700ee) (w 0xb440608a2d113a 0x4c3f98741005e 0x2c43a0401380ae 0x4e00982cf0412)) (q (w 0x1a12017c6c10de1 0x121c01e8aeb0356 0xac1628a1d0fa2 0xefa02bc0f910d6) (w 0x70c018873500ee 0x1de3c182bb05c2 0x7bc01883a510ad 0x11d405488af00ee))) (q (q (w 0x240448c886d050e 0x121c24281170066 0x47402b875101be 0xc601580f900b6) (w 0x474243803d0901 0x1bdc01885c700b6 0xc601580f90e12 0xc4441892d0f51)) (q (w 0x12143a887090dee 0x474243879f00ae 0xc601580f900b6 0x24c04a89c901f9) (w 0xc601580f90062 0x844243803d15d5 0x1a14168893d0fa2 0x3e4435802b0062)))) (q (q (q (w 0xf417740318026 0x24642e3847b090e 0x4c07c890705f6 0x1de54184f680af) (w 0x4c24280f916d5 0x2a60d2811e812b 0xf44ed40b180c2 0x844058886d0322)) (q (w 0x121404a87c51202 0x4a04ac01301f2 0xdfc01840b19762 0x2c402b816f0696) (w 0xd2c50880308163 0x227c018c05b00ae 0x171c22d80f910d6 0x1e7400940578026))) (q (q (w 0xc41cf405780ae 0xf4108886b127a 0x3e4058848700ae 0x22fc39740138026) (w 0x1a0a018c767080a 0xc60188a2d10d6 0x15e18085b9060d 0x1d9c108820d0c99)) (q (w 0x18411840318062 0x16c43d86828163 0x1d9a05bc86f022e 0x31601880fd13c6) (w 0x2b0c3b0850d1135 0xbdc16886830916 0x2dc058811d0166 0x7f443780c500c2)))))) (q (q (q (q (q (w 0x241c2e7846f05f6 0x26f2018c0130062 0x11bc1e887571522 0x36c11f40b18b9a) (w 0x10434181ef049a 0x19c2ae86c5112e 0x394009846f0162 0x26ea058c0f701e6)) (q (w 0x1cba059c767080a 0x18401880f71152 0xbc439784db0166 0xc407980b31376) (w 0x22fc45486828063 0x2de07b80f300c2 0x22740a98315049e 0xb3c43581dd159e))) (q (q (w 0x3163b38a2d0d06 0xf1c2e68a950249 0xd2c0c8875708a2 0x1d3c04c81a5005e) (w 0x3cc060889d05ee 0x824108868305a2 0x4c3b380c503fa 0x2a5a017c0310d2e)) (q (w 0x10440c080c5885a 0x69420280fc818f 0x16c0188767022e 0x221408b40cd805e) (w 0xbc02d8031019a 0x10bc01f402f8162 0x3360fe8a2c8163 0x2b2c03980b10171)))) (q (q (q (w 0x3cc05b86830422 0x24445483d9034a 0x184017811700c2 0x2cc3978031034a) (w 0x4c0dc8114805f 0xbec3b78a208063 0x11bc44e84050b8a 0x2a42058c2110026)) (q (w 0x2c417d811501ca 0x19c0198013080a 0x2a6438640b380c2 0x46c23988190e96) (w 0xbdc1a58169004e 0x9e34480f7058a 0xdfa056c2c50159 0x3ac47040b782c6))) (q (q (w 0x16b405440db89ca 0x2a61788291012e 0x1282074c3d30c35 0xa8452281230afa) (w 0x1e6441088fd0962 0x2a6419387ff0e1a 0x1f2c363874b03e6 0x260440240eb8386)) (q (w 0x1cb417382e901d6 0x19bc38540eb858a 0x43e59e82f481fb 0x70c0fe82a30449) (w 0x52087c2c5021e 0x146c0bf41158afe 0x273c4aa898c823b 0x43c174411f86ba))))) (q (q (q (q (w 0x43e16287350e1e 0x29fa092c13d0549 0xeac3a481638aee 0x20fc4b54125824a) (w 0x122c1a9811682cf 0x5a6316877d01e6 0x44c08e81b7007d 0x5a456986590412)) (q (w 0x6ac03081670656 0x494567889d0bb6 0x884009846f0e96 0x43c39d815d058a) (w 0xb140b341138e5e 0xe9c0e38472823b 0x1ccc3a483490baa 0x281c1b785ad06d2))) (q (q (w 0x57452a874b0d12 0x88431682e8824b 0x574516810f058a 0x206423980a8821f) (w 0xd2c092866f021e 0x29543a58689140e 0x1cbc39a815d0226 0x43e0a9874a8153)) (q (w 0xd5a080c5510201 0x152c11b4113869a 0xb7440e881f01c2 0x1a4c39d83d1137a) (w 0x2a439982bb0e6e 0x1c3c0ae801308de 0x93451141258e8a 0x1a9411f8659041a)))) (q (q (q (w 0x2afc40b86ef0386 0x225c02083ef08e6 0x494033855d0d8a 0x2a43a587330e8a) (w 0x1c3c0ae801308de 0x10ac1d88922824b 0x18342e085d90bae 0x724513881f0a1a)) (q (w 0x1cdc34982dd0386 0xaec22883650066 0x5a60ae80130152 0x122c470815b030d) (w 0xa6409080e50706 0x8e404c81970d82 0x18ec10880b10166 0xf342a081c30dde))) (q (q (w 0x11ac12282dd01be 0x14740b4873b00d2 0x4c2378451024a 0xaec0ae806f0e96) (w 0xcc39b86930e66 0x1a638787350152 0x8d2092c211021d 0x1a416680a90066)) (q (w 0xb34092874b0a1a 0x2ba092c70f00d2 0x84451682970d3a 0xb3408740af8aaa) (w 0x934018410f80d2 0x2274457865901ca 0x2bc02082cd0182 0x11bc03481250e8a)))))))) (q (q (q (q (q (q (q (w 0x43c10481fd0026 0xc60ae874b0e1e 0x1060fe89e10421 0x56404d827f0221) (w 0x2624537892713fe 0x2a434988c514e6 0x142034c0310e6a 0x19544bb86170192)) (q (w 0x104c1ed83b50ca2 0x8942d285a9038a 0x96012827f0506 0x18dc08485c3030d) (w 0xfcc08883ff11f2 0x27fc0ac802507ba 0x2be2012c9270136 0x4261ee80c1903e))) (q (q (w 0x27fc0ac8a45102e 0x2a401889270136 0x43e34987370e6a 0x30639b86930181) (w 0x18ec0c380df11b9 0x1a4012895b0182 0x9fc11282830e6e 0x564349810f0222)) (q (w 0x29cc4ff89270136 0x9605480310e6a 0x144309881f0c01 0x71400e8737004a) (w 0x43c088827f044a 0x249c04d81590d26 0x1cd40188a7313fe 0x180433540258152)))) (q (q (q (w 0x940648a0d009a 0xa0c112801d038a 0x1a4c087811104fe 0x27fc0ac8a730e6e) (w 0x2a439a89270136 0x6842f4401d8062 0x1d242148350804b 0x207c30080250c96)) (q (w 0x5ec2d586ef0ade 0x1cdc34981850146 0x4244ff892702b2 0x249c0ac87370d26) (w 0x27fc114827f146e 0x29cc00e822b0396 0x20bc05480310e6a 0xffc52d83e0803b))) (q (q (w 0x47a012c4c50962 0x1d2a018c2110aa2 0x18c090401d803a 0x4f423e404d88e6) (w 0x1a62e983e080c7 0x18641da40a38ba2 0x30623085c08153 0x1102084c2150451)) (q (w 0x15b414e410f830a 0x7600e8730823f 0x13a055c0ab09a1 0x63c355409f813e) (w 0x4f60d088b8824b 0x119a0adc4890c15 0x14220aec453095e 0x5a6233845508a6))))) (q (q (q (q (w 0xfda0b9c4a708cd 0x13e20bfc175030a 0x606574843f0926 0xa320c7c94f0f31) (w 0xd8c4aa41a5929e 0x1bca0d3c38b0722 0xec409341ab951e 0x72093c50d0756)) (q (w 0xd8445a41b78676 0xc5a0d3c1a71356 0x2c5c00e41b986d6 0x13220eec56f038f) (w 0x122450141ed8872 0x85603786d083df 0x87e2e783c70ad5 0x852117c8770039))) (q (q (w 0x13940af423188e6 0x8ce35b894882bf 0x1c020f5c5cb03d5 0x266a0d0ca630342) (w 0x720d0c1a10622 0x1bc37041e983d2 0x8de28d83a2846b 0xe7a11fc06f0dc9)) (q (w 0x90600b800d002a 0x720f0c1e10039 0xe1400e42438cd2 0x93e26381a0849b) (w 0x1d3212bc4890d5d 0x8c0544267805e 0x269c4ef85d10826 0x2a620b85e30bce)))) (q (q (q (w 0x72135c8530039 0x2954369427d8896 0x7dc2a78908850f 0x7ce0f9801c83ef) (w 0x1c2146c56f0a72 0x17b4038c4890622 0xa5e0b080c48523 0x44a148c3410521)) (q (w 0x1b5455e83f10246 0xd1419786e50d96 0x17a42f6801d0b02 0x1b5c34386d900e2) (w 0x1c45ce86ea80e3 0xc6018823280e3 0x7414880710da1 0x44e2f8801c80e3))) (q (q (w 0x251c3658343050d 0x1c408986cd0546 0x8ce45c801c8247 0x1984280829f07b9) (w 0x11fc45c42879622 0x7414383cd0dca 0xb7c36580d1102e 0x1c434386d9157e)) (q (w 0xa4609186d10576 0x48c3688abf00e1 0xa643db86ca8533 0xa6614886d50dd6) (w 0x268c15189310fc9 0x108436886eb0d9a 0x192446786910b0a 0x197455f86cb107a)))))) (q (q (q (q (q (w 0x743758369065e 0x1b5414c80710da2 0x1bac4dc81230522 0xfdc13b89888247) (w 0x282a13bc61300a2 0x218400e429181c2 0xa761a0801c8533 0x16ca099c1330269)) (q (w 0xd0457085ed0912 0x1dac0098716826b 0x8ec033803e8543 0x92400e403f8472) (w 0x926181801c8477 0x46055801109a1 0xa055c0d51289 0xccc00e40038866))) (q (q (w 0xade19f801c8553 0x72168c32d0039 0xacc00e42d98672 0x7960f2801c8567) (w 0x72158c2b10039 0x77c00e41f183e2 0x7660ec801c83bf 0x720f3c1e70039)) (q (w 0xcbc00e42ef864e 0x996132801c85e3 0x7217cc5810039 0x161400e427184e2) (w 0xc062c1801c85f7 0x72137c26f0039 0xd1400e42af855e 0x92e125801c8607)))) (q (q (q (w 0x7203cc0790039 0x95400e42ab8556 0x98e131801c84ab 0x72123c2470039) (w 0x1d400e407380e6 0x86610c801c80eb 0x72182c8c70039 0x262c00e4307910e)) (q (w 0xc9e4c2801c862f 0x72078c0f10039 0x20b400e432b8f7e 0xcbe45f801c865b) (w 0x72198c65d0039 0x2c2c00e433390fa 0xcee4a1801c8673 0x7219fc5970039))) (q (q (w 0x26c400e421d843a 0xd0e596801c8683 0x721a2c5530039 0x73c00e41bf837e) (w 0x6f60de801c839f 0x721a3c3670039 0x1c8c00e43499046 0x1b6036801c869b)) (q (w 0x721abc3e30039 0xa6c00e435d9036 0xd9e449801c8537 0x721b5c9d70039) (w 0x14d400e41938326 0xe3e1ec801c870b 0x720b5c16b0039 0x11c00e439f946a))))) (q (q (q (q (w 0xe9e50d801c808f 0x721dfc63f0039 0x107400e43c38c42 0xab6156801c8793) (w 0x721ecc7c90039 0x4f400e407b80f6 0x8b6116801c827b 0x14ca00ec1350039)) (q (w 0x8fc3d441358672 0xce60f8867c847f 0x5400686ad0d21 0x3ec288816887c7) (w 0x14ac49485290af2 0xecc09341699452 0xf96111876a824f 0xf9e14e8a550d19))) (q (q (w 0x1a321f4c2f90a71 0x12d42f243eb854a 0x19dc0e183e70d2a 0x1e0a1f3c3eb03e6) (w 0x11a21f5c2ef0552 0xf8a1f6c455019e 0x1bc36e4017802e 0x106603786e887c7)) (q (w 0x1e6220ec4890341 0x5943c0407b80f6 0xb9a210c94f0f32 0x2742fe4423853a) (w 0xa541a941b5836a 0xd6c15583888867 0x8be0db822f1356 0x4ca1adc3b70181)))) (q (q (q (w 0x1874198839f0d12 0xda437889031192 0x17ec14985988267 0x1bcc38683690fca) (w 0x344070835a8527 0x12fc2e582bb05be 0x2484379435b895a 0x1174228834b0e06)) (q (w 0x172c37c81550b82 0x6ac37b806f0d96 0x2b4c485867c876f 0x38c0f981fb08d6) (w 0x181c2ba86270e0e 0x15bc37c868b0a12 0x10d637884ad097e 0x14e4569808f0745))) (q (q (w 0xe941d9870703e6 0x7cc174401b8036 0x11ac01088790e0e 0xb0437984350036) (w 0x1f41db82b90b7e 0x12b425f856f00de 0xa4c37a835b0de2 0x1bdc2e5868b0bba)) (q (w 0xa94379401b8356 0x6c286870703e6 0xa4c37a835b0de2 0x1bd200dc68b0bba) (w 0x6c2f185d504da 0xe6400986f280fb 0x142457c81af0dda 0x174c16e80a90146))))))) (q (q (q (q (q (w 0x15cc07085b90b6a 0x207c2f185770af6 0x6c03e86f1132e 0x1bc36586f90d16) (w 0x165200dc1ab0dee 0x31203ec2a315f2 0x105c0b084bf0ba2 0x18c44d285e70bc2)) (q (w 0x172c37c86fd0c72 0x2d740f5408f8036 0x178437a815303fa 0xb14386801b101a) (w 0x23a0a9c6f30de2 0x4c44e8353009a 0x1bb437982cd15da 0x16e405182dd15f2))) (q (q (w 0x179c2f086f5097e 0x25bc386881f101a 0x1be4345801b02a6 0x6ac37b806f0d96) (w 0x13602680968037 0x1bc36584730645 0x23e0d586f70e1a 0x16f428a88e905bd)) (q (w 0x87c4d2816102a7 0x1c0c228863909b2 0x23c37e803d0116 0x1b2c2e586f90d16) (w 0x1bdc38686f300de 0x13940a9403d8356 0x18e426c821f134a 0x172c37c868b08a2)))) (q (q (q (w 0x6ac37b870d00de 0x62a045c6fd007a 0xb7403686f50cc2 0x6fa047c6f90d16) (w 0x23c15d86f506d2 0x1a2c11082050e0e 0x1c3400d870b0df2 0x23e0d586f7103e)) (q (w 0x3e404780130dd9 0x1bc365808b0e06 0xf437981ab0dee 0x80c0bf408b8dfa) (w 0x14415189270452 0x110c4bb86010c22 0xfda047c06f150a 0xe0c1bf827902be))) (q (q (w 0x13c409f40f98d16 0x5d40bf80ed11c2 0x11442e5862901f2 0xf5c04786ed0026) (w 0x207c01e89cd0116 0x1b2c379868b0df2 0x3e60d586f700de 0x1c1c33e82f90515)) (q (w 0xb740e181c90346 0x4fe03381ad057a 0x4fc3008b1101f1 0x22c1eb808f0dda) (w 0x1a2c40f803d139a 0x1c2c03786cb0df2 0x6ac37b86f30036 0xc1c13e8338807b))))) (q (q (q (q (w 0x1bc36582c50a7a 0x6c385803d0de2 0x44c0d586f70de6 0x6c385803d0de2) (w 0xcbc33e401b8de6 0x1014108827b145a 0x12744ff86ed0de6 0x25342fb834b0e02)) (q (w 0x1c3403786cb0bda 0x176c20e403d8036 0xf40d586f68117 0x23e2eb8738807b) (w 0x2c405982b10471 0x1bb40e186f30422 0x1b2c38688c5102e 0x1bd400d86f700de))) (q (q (w 0xf2058c03d036e 0x146433d40f9836e 0x249c15189ff148a 0x71400286470b86) (w 0x207440b881f01c2 0x1bdc03783490dda 0x1a2c058870701f2 0x1637a801b0df2)) (q (w 0x1437885db01f9 0x219437b4005807a 0x144ca870c807b 0x6d406040058de6) (w 0x207415d887f0042 0xcc37a810d0baa 0x105c40f868b0df2 0x2c6002870b126a)))) (q (q (q (w 0x1bb405880af0de5 0xf8408387070036 0x1a2c20b8a5b126a 0x1438586f9103e) (w 0x89413f81368163 0xa8c4938af900fa 0xf8421580b113fe 0x207c20b893514b6)) (q (w 0x1438586f90d16 0x641f0407d820a 0x207c20b893514b6 0x10a443286f48033) (w 0x1438586f90d16 0x1bca058c07d0dee 0x1bdc05886ed0056 0x1bc01e407d80fa))) (q (q (w 0x1b2c06c881d0dea 0x1b6a01ec70d00fa 0x1544033810101ea 0x29141a7841480fb) (w 0x27cc376809913fe 0x10ac3838063058a 0x296c479856f0de6 0x1754406867f082e)) (w 0x1c2c00d86f90d16 0x1b2c01e86f1000a 0x160d586f700de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,990894183341555753),(1,7969912284128411254880),(2,140198202007580),(3,869298094457823328),(6,14631403653),(7,8389607453),(8,990901879922860128),(9,100616656592982),(10,14631403667),(11,119860458881089),(12,562986240862134278),(14,1139516270988492864),(15,14610384314612012646466),(18,4611983285142604193798),(19,6752323574879898247233),(20,2535563673063673692252786527436806),(21,106115154387097),(22,13423386765),(23,824257699197952052),(24,8449514115399230496870),(25,974901),(26,11274821639),(28,19948973304261590514810884),(30,10469416988),(31,68915265733147416218247271),(32,6752269531131862171749),(33,16040583271),(35,12953510069),(36,6752309994253034094609),(38,7416374831937936892000),(39,9740061028098951421956),(40,9740205143287027277828),(41,837725059920863261),(43,34088820228122),(44,1031424382374027410),(46,17047224345),(52,14610384323958465462338),(53,55531914207237),(54,16980418747),(55,532505),(56,139098422247448),(57,9731940485),(58,10537279629),(59,5645379301272529387612),(60,10537246853),(61,139650930024506),(62,65289927264458114644082790),(65,968389382096076896),(69,139103052759068),(70,2393579377594298915494469717999646),(71,4353913542086423437362),(74,824251650809790550),(75,11678236816),(78,30529029805961730265759748),(79,9740367281670242508804),(80,124259243827347),(81,1783494180170465346),(82,119687235224565491083509766),(83,9298023757608678400028),(84,563004935177306178),(85,50583373586457),(86,972878136973926550),(87,8449451059505949515878),(89,77075773269963194342907957),(90,8117540284864371687520),(91,52231164657695),(94,1139541012483997768),(96,4501537032623471607829),(98,32040076422541273087885342),(99,32040076422536874369990676),(100,3556974611),(101,6174220307),(102,100615582801959),(107,15052993565896005427204),(109,53332152672275),(115,215421515808933400127878594564),(116,1031439775671165030),(117,1144014922814128193),(118,1252017190694215698),(119,1252047977422446610),(120,792721503736561717),(125,250093207818029009129751756804),(127,139100771762228),(128,968384432145981542),(129,963870386419851410),(132,79791760641907464358526992),(135,53332488495121),(136,2324550987356571828230),(138,1139541013222342803),(142,103366375415848),(143,531485786106380338),(145,139100503080984),(146,95668317429856),(147,31133566471216297230483462),(149,7248584771),(153,77075920906960681243672604),(154,8560320698775344808099),(158,139103590129760),(160,106113677893728),(161,121504424001589),(162,8389402683),(163,106115087376412),(164,1139532214645030940),(167,37782510828574176578797574),(170,549474892626935839),(171,53332488216599),(173,1139532214645293120),(174,6107463709),(175,4353868498393568370719),(177,8389435460),(178,1139516821147672745),(179,103366241173544),(180,250093206895826921679432499204),(181,981888085410594979),(185,53332421525572),(191,14462684238689358585862),(192,3579078218002280480785),(193,14026653804),(197,16118228248875984687684932382610309126),(199,1144016563490496537),(200,7416352313939464470624),(201,1139536613296480358),(202,106113677910112),(205,88521223381088),(207,88521223315552),(208,995415372738592796),(210,1026922973178863641),(211,1148524020469407897),(212,106113677795424),(213,12953288732),(218,2008181402940612463480270967848964),(219,16980123837),(220,9408686257138100986026),(221,140193101766704),(222,1031434826123780229),(224,12215287927),(227,16980476091),(231,1139536612356759685),(235,124259512262803),(236,11342749859),(237,247607957088684273748131594246),(238,16980074605),(239,12148056227),(240,15369281699),(241,1031440325292630162),(242,12148088997),(243,11342749829),(244,15369314469),(246,990910676015513681),(247,9335047908976948412468),(248,12148056197),(249,15369412773),(250,53332622934033),(251,8449626709787826757734),(252,102266795630628),(253,125906363785349),(256,7084410014100092207265),(258,30528955942418746553212934),(259,3763342978062366261264),(261,92919941062758),(263,96218610196582),(264,100616656707686),(266,98966247579700),(267,100617059360870),(268,102816619405456),(269,95668317429913),(270,12550693021),(273,12215058497),(275,139100905775156),(278,824254950418972808),(279,139101174423705),(280,8006792250477536354356),(281,139103590645917),(282,117657945423937),(283,124804368728166),(285,12550791339),(286,70125113921492577663877265),(287,125357211713636),(288,14631403719),(289,1062975419631181926),(290,4563836947),(291,11745452195),(292,869287647553495093),(293,12550758563),(294,139103590637725),(295,995381837633945628),(297,1031448572972048517),(298,11879669901),(299,9335079443521799487584),(300,105565734215744),(301,17047437516),(302,12617949221),(303,905316444572688480),(304,1135037411917013169),(305,15906250893),(306,15906349221),(307,98967389151284),(308,59380406312996),(309,139103590645948),(311,1062952877562298508),(312,1062952877964951692),(313,6174449683),(314,79791797634489647120973828),(315,533579534295943020773369267594930157568004),(318,16980025507),(320,267426181904570926632681062406),(322,102266461053090),(323,1783478783115223046),(324,131403519107230),(326,1031448572636602477),(327,124259512238235),(328,55528894308357),(331,32040076422541273087885335),(332,16980418753),(333,6936818041063719862412),(334,16980091061),(336,864775246866546728),(338,12282405028),(340,12953559221),(341,12953460911),(342,1148520719854018707),(343,12953460905),(344,11879653521),(345,12953460881),(346,8560194579840548241553),(347,12685058205),(353,864794494696235072),(360,12685107357),(363,981896881436541108),(364,12953559197),(370,102266795630643),(375,12685107381),(376,16980091067),(377,3726679192188915843078),(380,16980484325),(381,16980484301),(384,15906676941),(385,16980091037),(386,103366643867823),(388,549471593689333786),(389,1062975419631042662),(392,139103053652064),(393,140200551866512),(394,8449410519962276364451),(395,12550840484),(399,64877025058838),(402,125908175700070),(403,990895282651865233),(404,237704134358433848958984093720),(405,8707705472689257029777),(406,12953460894),(408,104466222637219),(409,1144035264181829789),(410,69218899275718010443341960),(413,125906699329714),(415,12953493673),(416,990894734640914585),(417,16980418717),(418,6899865997874069479571),(419,1139531114798620805),(420,139103590228070),(422,139100503318568),(425,95668317397088),(426,139103053308061),(427,139103590645947),(429,37783433332433039709872134),(430,6936813534164752146565),(434,55528894382085),(435,12617949347),(437,1139536614974324905),(445,140192095010848),(450,1062975419295539302),(455,11879653534),(457,2150175607069896720337866078683142),(462,108312768168068),(463,12617949317),(464,116009349562500),(465,124805442584708),(467,631406246412078879789404102809),(470,1031432078150107238),(471,14362263559),(474,11953940561512800755716),(476,309517956370640773950334025734),(479,12953510045),(480,112163609419908),(481,106115422879840),(484,139102986543292),(485,179227241021511),(486,119989614136321549866778630),(487,118210990497894),(488,14362935495),(489,15369789542),(490,1044959371652808806),(492,139104127500470),(494,1783450743219552262),(495,6936818032266821443724),(496,1783483732595408962),(497,109961363914817),(498,12886392984),(499,815240602794885217),(500,1139536614974324900),(501,103915996053562),(502,6174253075),(503,69218973071709751813152921),(504,30527812208255180518694918),(505,1751925545827958790),(507,1765436344710070278),(508,1805968741356404742),(510,1824016129241743426),(511,14647012061240600272902),(512,112710814679172),(515,120407396073604),(516,121509793472608),(517,59380406231075),(518,53332622811168),(519,12396707466273219805200),(520,5503557652),(522,1841997538375368710),(523,1024091),(524,138548666662977),(525,1071984269830963302),(528,76776124467317889999020057),(529,16980025522),(530,56826376431345803499552908),(531,1062975417147826278),(532,4611983288441944481798),(534,1769972933713297474),(535,114912455172192),(536,1806001730732261442),(537,1076465325107781728),(539,104465887019031),(545,3557105699),(559,15301369892),(561,55530907533333),(568,10201096245),(569,119310501748832),(571,64877494984711),(572,1751958535203815490),(574,1062975417483559014),(577,1769970184934146084),(578,119311441272928),(580,139103053766752),(581,119311374549089),(583,14610114065644726231046),(587,309507981847180732473360662534),(591,139654956810397),(592,262470491963644309505084358662),(596,6308945990),(597,436899197472735261),(604,8389402701),(605,53331481591837),(608,3984951623620231405574),(611,121510732996704),(612,990910679237263456),(613,120960776274016),(615,120960775880800),(616,120960239009888),(617,995415378107793505),(619,50581091942425),(620,463922444504809545),(624,119989614149839496648482822),(628,1576312102422495262),(629,8389435421),(638,125906229469331),(639,1837526928593756226),(641,237698391407338813264566026246),(642,29015916919841163728584713),(643,250091091570799508456984330244),(644,262470491963644302907209203716),(647,53332152852509),(649,64878367531078),(651,1071980969417031782),(656,1783485382601162818),(671,309517049159767222316508954628),(672,531481387657257033),(676,131407277252710),(678,70126036357782601903390822),(679,128108474212454),(682,128108473950310),(683,140203772993638),(684,1031442525658071142),(685,68310433586670167298441264),(688,1139536613564973213),(691,4612217502014202634313),(692,59380406648900),(708,1139516820879122589),(711,824258248752439443),(713,753731),(714,29016617963676006952960024),(716,16040444007),(718,68726255288340),(723,16783329051835726748712216444658647046),(726,905319193217540233),(733,76773800155056507379228804),(737,29318886388638902076645382),(754,68726255484964),(764,140193101783088),(767,250093812170438521828048805894),(768,14499438098204019703812),(769,14647012050793696116740),(770,12617949353),(772,37782658434059111680614406),(774,15089733908562725355524),(775,140200483881008),(778,3252489),(779,3350793),(782,855784546662293651),(783,7933005275835791097952),(785,68725986779165),(786,3252551),(789,3252503),(790,99516876472360),(791,106115557138460),(792,56631157776457),(794,1026920232185004060),(800,8449424030211402571878),(802,17114292368),(809,3252549),(815,756693807639068712),(816,53330676506655),(818,139648849559684),(823,139100905971740),(825,139104060285024),(827,1026909785281298532),(828,56631627423780),(829,10847144908894574551048),(833,810737003167514676),(834,864780198695960640),(838,100066430959748),(842,1134996176338190460),(844,55530840760349),(846,8449369985366539518054),(848,139103053258885),(850,9408663729242950017171),(851,454916892235472925),(852,328785314866995220),(855,125358956970084),(856,77075773301490041740353689),(857,14631403698),(863,59380809375812),(866,8449433037409784758374),(868,139650259116164),(877,70125667436400930001584260),(879,17047134377),(893,1026913082406707240),(900,6420228132309881241733),(909,4501537034272000852003),(912,119860459012136),(927,1148522365094273072),(945,534845411969048621400455708724),(963,3557179417),(977,119860459208768),(985,14647012061241271173124),(986,138550948839547),(998,53331213426717),(1007,12148170884),(1019,14832672855),(1024,1135009922582651004),(1025,8560320671284265689221),(1029,53330676359197),(1030,8389492795),(1031,139104060186805),(1033,864796144299327633),(1035,3959857188),(1036,53330676531229),(1038,3959857172),(1039,434195),(1040,8389484645),(1044,119860459159610),(1045,121504424476780),(1047,17114341559),(1049,6174449684),(1050,436878302859436054),(1051,6174449693),(1052,1071982616738316390),(1053,53332622712861),(1055,12617949331),(1056,2089023),(1057,125908175700131),(1059,1031417234541551718),(1061,3557179421),(1062,139102986444981),(1063,837758600931737658),(1067,53330877587476),(1069,9334908288042517389469),(1070,8389492765),(1071,8389353540),(1074,17114341563),(1075,103366643851433),(1076,454916893577551897),(1080,7933005282983690838118),(1082,119989614136321548591611908),(1087,8389361723),(1088,8389091357),(1092,968389382095683686),(1095,14499555202240765665286),(1096,139100906020892),(1098,50583373783069),(1100,25994340245071138465660932),(1104,8338788606713825362083),(1109,64878099054599),(1111,140200283398294),(1118,1139532214243139642),(1122,55529297059881),(1126,139102986403949),(1128,68726255165476),(1129,8389361715),(1130,1135006622973837436),(1131,139101174423733),(1135,8389435428),(1136,6308945942),(1138,8560320698774136848516),(1139,59380137992209),(1140,163424104707293808320003088390),(1141,59380540940324),(1145,8389607525),(1146,106115422920868),(1148,14647012061240600199174),(1149,3557064729),(1154,262472608100405034160608231430),(1158,328785314464317460),(1160,8389042205),(1162,851279846649954332),(1165,8043699253277900382340),(1166,328785314934104084),(1167,436889298781052953),(1170,55531176271892),(1171,4362412064),(1172,55529900900372),(1173,100066497347612),(1177,59380406493220),(1178,1024077),(1180,8389435469),(1181,35738288889881),(1183,53332488560672),(1184,109413689352324),(1186,6174728212),(1187,53330676416541),(1188,855784546461098086),(1190,16980222140),(1193,68726255534148),(1198,50581091942420),(1199,53331213451272),(1201,64684615462110249345261593),(1204,8389435484),(1207,8389492833),(1210,8389435489),(1211,14351864145614343290884),(1212,8389435451),(1214,4362280977),(1217,34636696854548),(1219,139101174407332),(1220,454892702644117512),(1225,55530236444692),(1226,17114292407),(1230,68725986730009),(1234,64877025083414),(1235,8389361732),(1236,62870636635070971071570060),(1238,43984693362735),(1239,53332152655897),(1246,1031433178601300070),(1248,824246703007883400),(1250,6174728260),(1254,434181),(1255,106115691372688),(1256,8154447273364238590130),(1257,1139541012483932224),(1258,454911396019609629),(1262,68726255165481),(1263,8389361684),(1266,864793387331919892),(1268,68723033743385),(1269,55528894308377),(1274,68725315641373),(1278,9297974263098257735804),(1279,4362584105),(1281,119860459110452),(1286,53330676359193),(1289,64877494984774),(1291,53331817111577),(1292,14631403702),(1296,824254399589310608),(1297,55314776475501594624000133),(1298,6510305300),(1299,7416415369282788204646),(1300,7181475876),(1301,3959857177),(1302,100616455266451),(1304,738667313830600773),(1308,53332622778400),(1309,7121289991998116413584),(1310,67078128689202),(1314,35738087710761),(1318,6510329933),(1320,1252017190694215701),(1322,12617965749),(1325,1024107),(1327,35738288988192),(1328,14647165196274395291652),(1336,139102986346524),(1341,59380406329380),(1346,53330676359185),(1350,8389402715),(1353,99517815881786),(1357,53332622319625),(1361,55529901039652),(1364,55531981414441),(1367,55528894308372),(1371,7969817686545936883848),(1375,6509994013),(1387,68726725287965),(1388,6936696433977169420421),(1394,100617260679327),(1398,102816619552937),(1404,119988322805682997972582406),(1405,8080529691580627828893),(1408,59380406493204),(1411,12617998517),(1418,810740296265924657),(1423,1148522920890761268),(1429,119861130395734),(1432,9335083928977069547560),(1433,1144053408404865052),(1438,12818325545),(1444,29140413874201),(1446,12027736550504988745796),(1455,1139536612424073373),(1458,59928820064288),(1468,972865490711093381),(1480,8389582945),(1481,9335034389382376636596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1437a81330de5 0x1bdc03786cb007a 0x19ea002c70d0356 0x210a00dc0810096) (w 0x2314029403d8592 0x1b7c07587808097 0x2c618883c880c7 0x1e02075c1410009)) (q (w 0x18e03187af008e 0x9207ac13d0009 0x18c3b387cb0d8e 0x3e414c880481f3) (w 0x2744058825a81fb 0x1e64166835705e2 0x249c1a5848f148a 0x1b1c1ff880b13fe))) (q (q (w 0x201403187670f96 0x3f607e87af01f2 0x73402581dd14f5 0x3e440280fd0ffe) (w 0x3e603187670f02 0x1ebc07ec3bf0009 0x9da083c78101f2 0x5d403582bd0c02)) (q (w 0xb7440f8205150a 0xa8c55483830652 0x4143e586c7039a 0x3e40318767020e) (w 0xc0c0e7842480d7 0x1b1c0048019100a 0x24403187670f96 0xf72004c075032e)))) (q (q (q (w 0xe0c4ff8af902b2 0xd143cc8817148a 0xa8c3e586c70176 0x140a086c0630ece) (w 0x20140ac8a5b0052 0x2914181838313fe 0x199410e8799084a 0x65c03a8009021a)) (q (w 0x1b1c04c80930122 0xa8c08280050f96 0x84c12383148013 0x8a42e185048053) (w 0x25c07b82fd03fa 0x4143e586c70052 0x27fc0ac834b0012 0x70c52282a30706))) (q (q (w 0x260318767102e 0x62c214813d1009 0x205c00486650176 0x1b2400287cb0d8e) (w 0x1d9c1c189ff02b2 0x16ea004c2a300c6 0x243cc82d1043a 0x2600289ff0696)) (q (w 0x1b1c0e780191009 0xa603187670f96 0x1d9c3e586c70851 0x24014879900c6) (w 0x1ffc0028343100a 0x41c07c878100d6 0x2403786ea8013 0x1845104009820e))))) (q (q (q (q (w 0xa61a981210236 0x18240cd825f0fad 0x1f2c36384eb000a 0xfba030c0630ece) (w 0x11bc2398067066a 0xd6c2f1406b812a 0x11bc36383d1137a 0x17540318767012a)) (q (w 0x20143c080610ffe 0x12030c0090e5a 0x18412f819b1096 0x1d9c004872d0576) (w 0x2bb4014406180c6 0x1e04004872d08e6 0xa5a014c0610f32 0x18c44d28935082e))) (q (q (w 0x1f2c05783c70ace 0xa43eb80610f32 0x243968805012a 0x18c3b380330f02) (w 0x24e1d5816280c3 0xa43eb80610ffe 0x66c12f4029900a 0x28ac03d4061800a)) (q (w 0x1bc27587af000a 0xe1a03dc0630ece 0xabc16c82b5139e 0x1e040a0855d03d2) (w 0x2403d87ff0e5a 0x17440280290dd6 0x1203dc0290dd6 0x1d9c402807b13d2)))) (q (q (q (w 0x1ee01486eb00c6 0x14743c381db11f5 0x32400487cb0d8e 0x18c3b380290dd6) (w 0xf341d480688133 0x1ffc468816311e6 0x1f5c0648a5b0132 0x201401486eb00f6)) (q (w 0x18c3b387cb0d8e 0x9e407380ee8053 0x24ec1c1810b1306 0x10843d7817712fa) (w 0x24014872d01a6 0x1d9c06486010c52 0x1a63e586c700c6 0x14181800700b9))) (q (q (w 0xa4396878100d2 0x1ffc0e881c90012 0x1d9a003c0630ece 0xcca02ec06311f6) (w 0x1d9c06f80051666 0x2adc026406980c6 0x1f5c026c47300ce 0x2541a98069124a)) (q (w 0x5943d7806f0dd6 0xbc418280090e5a 0x172034c0290f02 0x8dc4504007800e) (w 0x28b457283750cca 0x1b242a082111292 0x54412f80790fae 0x1459983030336)))))) (q (q (q (q (q (w 0x207440b81c301be 0xac04a80690f32 0x1e0401980070dd6 0x1ffc01480090e5a) (w 0x3d2003c0630ece 0x144c0b080c701be 0x1f2c1e384d9134a 0x18c3b380290066)) (q (w 0x1cb404a800708a2 0x1f5a02ec7810012 0x1cb4003805d00d6 0x239202ec7810012) (w 0x211c0358a2d0d3a 0x1741e982110aaa 0x1e04004872d000e 0x5940c78004800f))) (q (q (w 0x1d9c03787af0b12 0xa4396878100c6 0x1e00480070dd6 0xa610d848b0241) (w 0x1202ec303093d 0x1d9c003805d157e 0xac4195405d80c6 0x143ff821903d2)) (q (w 0x2afc3cc856f0aee 0x174402814512de 0x1e04004872d000e 0x239a003c0630ece) (w 0x13c0c281810a42 0x7241e686010c26 0xeac179895f048a 0x13e243807c8013)))) (q (q (q (w 0x21c202ec21d0009 0xb6400240638776 0x1ae0cd800480d3 0x17b424489d30bd5) (w 0x1cac440871480f7 0x1f614e891505de 0xa6a04ac4890e41 0x29c38b409983ce)) (q (w 0x1c0cb8644815f 0x31e2fa80068177 0x2b62073c5f7000d 0x17dc189830d061e) (w 0x1ee205dc0bb000e 0x1322077c3970952 0x4e412740f5890a 0x1d440a187ac81ef))) (q (q (w 0x40e243810281f3 0xb4c05d82cd0d19 0xfa433b40bb85aa 0x41e1ce81c3039a) (w 0x43624483111655 0x1e7a089c2350f49 0x2254501411b87c6 0x4ce03787168243)) (q (w 0x12240d081210219 0x1eb2086c5db094a 0x25e43a741218832 0x4f610b841a826f) (w 0x1a09fc841000d 0x3dc00241418aae 0x54e266800481ef 0x1a0a8c1510009))))) (q (q (q (q (w 0xa14138416186d2 0x5de57d800482cb 0x1a0c0c31104ad 0x69c003418590ca) (w 0x7c0118a60831f 0x12d44d38a5b0972 0x175415d8a3c803f 0x17cc003419b8066)) (q (w 0x1ac4572838e8343 0x68e0ec82cf0412 0x288a0d3c23b0371 0xb4400241ab845a) (w 0x6e64ca8006835f 0xd20dfc1750771 0x1a6c0edc9a50026 0x29440df803b0d0e))) (q (q (w 0xdf421681750c52 0x277c1ca841306fe 0x2a344b789a70ba2 0x6fe25a806f0bc6) (w 0xa8c2bb873f003d 0x25bc2c9802f0e22 0x6fc1a584b513be 0x1d3403786d1000e)) (q (w 0xde44d6817e803f 0x5fe25a893f087a 0x5fc042808706a1 0x7c16e85230152) (w 0x104c0df842d0c96 0x25bc4d388d30ba2 0x164c0a285e3151a 0x216a00fcb91096a)))) (q (q (q (w 0x2412043c0970626 0x39a054c58d0b22 0x9c20bfc007163e 0x2441c7807303ce) (w 0x16ac20989c480e7 0xa8c526843b09d2 0xfe433a84b307ea 0x5fc3a78661148a)) (q (w 0x38a048c697150a 0x119c24d8023017e 0x2fe22985d9144a 0x89c12685611405) (w 0x102c140820681c7 0x128407187610ae2 0x1d4c39f8109017e 0xfcc30883f90c4e))) (q (q (w 0x16aa05fc0050d2e 0x13cc27f85a90aca 0x2fc278860e81c7 0x27fc4a3834b01c6) (w 0x10540488b15124e 0x1d9c3308a85148a 0x1d9434b875300de 0x1c440bf874f003e)) (q (w 0x2fe0dd8a5e8123 0x1bc36882670121 0x16c1b780288123 0x1a542fb846f037a) (w 0x1ff43bf86a50026 0x1cac30183cd035a 0x1b0c3e3818b050e 0x2afc002806f0dd2))))))) (q (q (q (q (q (q (w 0x273440f8661102e 0x1fdc1b54029800e 0xd740d540e38466 0x1714071867700b6) (w 0xc0c3528013074e 0x16c598872680b7 0x6b40e481c50606 0x70c17f8abf000a)) (q (w 0x38e0378123102e 0x164c38c84ef124d 0x42601a82870c06 0x18ac3018a51063d) (w 0x4c23783af050e 0x1bc09180e30212 0x273440f8661103a 0x2d7c3bd41098066))) (q (q (w 0xa1c3b683cd0606 0x1c01481090d36 0x2afc0028817103e 0x15840e7891a8053) (w 0xc0c3bd8769049a 0x8fc19380868213 0x1e4c11f80bb0f26 0x40c3b8417f84d6)) (q (w 0x1c4c102811716f2 0xf7c1ec807300aa 0x1e41a380870436 0x2ec156868d034e) (w 0xf9434d892b0212 0x14181876d0ed2 0x2ec0d3817e80ab 0xc0c1358793047e)))) (q (q (q (w 0x2afc1bb8054810f 0x244003801f0052 0x1e1425283408177 0xa8c05f41038b26) (w 0x4260dd8380817f 0x15c415f811f0b45 0xa7c15383930b4e 0x4c22884e50212)) (q (w 0x21c1a080bf0e2a 0x129c25984ef09da 0x48c0818377094a 0x14019800700de) (w 0x273443a40bf957e 0x1c6a084c29f07ba 0x128430084530932 0x4242fc411f87ee))) (q (q (w 0x1408184fb02ea 0x426139810f157e 0xcc2d383fb023d 0x47c14f837a823f) (w 0x43c0818365016e 0x42421d84f104e6 0x48c55f8005017e 0xa400380bb00de)) (q (w 0xe0a05bc091003e 0x119c1d987b3014a 0x42427880b70b7e 0x1c03781230206) (w 0x2ec05f8abf000a 0x296048801f0052 0x29404389951179 0x2ec00f802906ee))))) (q (q (q (q (w 0x24455f8005000e 0xdc01d81da814b 0x48c01980a5006f 0xee03780910176) (w 0x2962fb83690efd 0xec3cb80b7800e 0xa6048801f0052 0x1dfc07688e10025)) (q (w 0xa1c330881f0c56 0x1bc37480b70f2e 0x7c04880290d86 0x170c05287968077) (w 0x244003803b0e56 0xee00f87c70d86 0x23aa052c3410e29 0x57c1e583810b42))) (q (q (w 0x28e427c84511426 0xa4402840b782ea 0x4c05282a31312 0x120c32b8613016e) (w 0x48c40b845f010e 0x9ac253807f00de 0x13dc2528a390606 0xddc0038abf000a)) (q (w 0x29203fc1750066 0xf2a05bc087039a 0xe0432b859f0a86 0x57c3008039036a) (w 0x4c2288a1301b6 0x2dc0e481cd03a2 0x1fc3308103010e 0x13e425284a71472)))) (q (q (q (w 0x2240ba84f7081a 0x2afc0028377010a 0x1bc00381230066 0x8b410d81168073) (w 0x744004878900ce 0x22bc11081c3010e 0x2afc002806f0246 0x23a2004c377000e)) (q (w 0x1bc004881d01c6 0x16a004c0e5000e 0x12944a288e90392 0x3bc07288af0012) (w 0x68c237847711c2 0xcc55f80050026 0xe403780070246 0xe8c08340098386))) (q (q (w 0x1a8400a83550e42 0x2afc00284cd09aa 0x244014803b0012 0x1c640e687c080b7) (w 0x207c4e682870c06 0x9ac05b80e3006e 0xcc1bb800900b6 0xc0c03780070246)) (q (w 0x24455f80050052 0x7fc44740098076 0x120c1f984ff144a 0x14413b86110c2e) (w 0x8944c48a9b0522 0x16e514806f0546 0xb8449484e107c1 0x3ec03b407f944a)))))) (q (q (q (q (q (w 0x19c03f80e101a2 0x238407288af0f12 0xbcc02d80a50026 0x21c52680371452) (w 0x205c081803906ee 0xcc003806f0246 0x213a02dcabf000a 0x1de3528709115e)) (q (w 0x1dc08b820d0165 0x4c0d188e101ca 0x18040ff83f280ef 0x8ac02886130c22) (w 0xdc21e82a3044a 0x38403b872100de 0x13d4139895d02de 0x135426684f703ea))) (q (q (w 0x205c081805b094a 0x1bc09180390012 0xa40198abf000a 0x26048803b000e) (w 0x2afc1bb881700a9 0x24048803b000e 0xa1c1e6877a8053 0xb5a01bc81f0d36)) (q (w 0xc0c3bd824d0ac2 0xe428e80368073 0xddc3b6805505fe 0xec0038abf000a) (w 0x2601480090122 0x1a014c82f000d 0xe604b8037834e 0xf42028c1250009)))) (q (q (q (w 0x15600989bd08de 0x16e2f6894d0219 0x17a40e3831105ad 0x216162894880ef) (w 0x219a043c4891099 0xf4c0fb408985e2 0x296169816a8123 0x5ca044c0891001)) (q (w 0x78409a40b388a6 0x2ee1cd81b4816f 0x1a05fc5cf0a81 0xd6400340db86be) (w 0x3b61b8800681c7 0x1a077c36f000d 0xd8c00340fb86c2 0x1e1b680068207))) (q (q (w 0x12083c12f0009 0x4c40024109825a 0x43e26a8004821b 0x1208bc33d0009) (w 0x65c002411f8332 0x4b60ce8004824b 0x1203cc0790009 0x634002407580ea)) (q (w 0x4c62638004825f 0x1209ac4090009 0xc0c002415f833e 0x5ce15b800482d7) (w 0x120a5c14b0009 0x4e42694005829a 0x53607680e68273 0x10e0d0804301cd))))) (q (q (q (q (w 0x5d604b838f0479 0x25c0af842f0171 0x1a1204cc0790132 0x2620bfc1d903ce) (w 0xe3c052868500be 0x6bc0848107021a 0x10bc03a80b880bf 0x267436b406580ca)) (q (w 0x2e60b585ea8133 0xb7407082bd0a11 0x15240d0418b85c6 0x65e0b080c6831b) (w 0x92c052810d0639 0x12940a840a5835e 0x1294419410d80ea 0x1ea403689e48333))) (q (q (w 0x643d6419d839a 0xb8c3cd86a3033a 0x1eb401280a6833b 0x9aa053c79b0d46) (w 0x67e0e687a902d6 0x12443d1810f0791 0x5a451483b10316 0x344070879b0d46)) (q (w 0xb7415d87831122 0x5241ab410f81be 0xaec3c1810f0f52 0x67405380df05ba) (w 0x10f44e28b4c821f 0x129429c879f074a 0x9ac17c83d30616 0x70c0e687a902d6)))) (q (q (q (w 0x110c306865b021e 0x37c3cd86a3014e 0x29e0ce80d101c2 0x41c05280790d09) (w 0x1e0c448814b02a2 0x67c16e82b90576 0x1ac00c87ad0116 0x1a8c0ce80df014e)) (q (w 0x95418d40a58f36 0x104406b410f800a 0x72c2df860d08d6 0x32406c88fb0f0e) (w 0x62448887ac8193 0x2474354804900da 0xae43b587830c76 0x1e1c51588f90192))) (q (q (w 0x1e6c35180d90886 0x29428e80a70dae 0x1244f587a88093 0x2222024c0a50dae) (w 0x1d4002406d81ca 0x29e04987a8814b 0x25a064c0170f45 0x1c5a06bc10301f6)) (q (w 0xb343bd40498092 0x13e031804e81f7 0x18e22d82530741 0x1f5409080310efd) (w 0x1b143bf40318e56 0x1f543fe803100ce 0x1e40a840318e56 0xb5416986828207)))))))) (q (q (q (q (q (q (q (w 0x6263da85e282d3 0x1dfa0cec2cb13f9 0x68e2e6819f8026 0x25a0d3c17909ed) (w 0x42418c41ab80ea 0x54c35741ad835e 0x1dea0dac5ed129a 0x6ee3fe829d14aa)) (q (w 0x19da003c0070359 0x5841cf83310c3a 0xddc11f82ef0ef6 0xe7c0078172835b) (w 0x175417b80f30cee 0x8fc0dd81ad0f26 0x1c9a007c377058a 0xd2c440863513fe))) (q (q (w 0x6ec0d68793001e 0x6f60b982ec801f 0x6ec00781df1102 0x3e3bd81ad0f26) (w 0x28b44e082170b59 0x3be07782f4835b 0x25a0ddc2b301ad 0xa43bd412d825a)) (q (w 0x3c01487a8837f 0x42404b400f8ef6 0x1e433b41c79476 0x4c409a86ae839f) (w 0x76e163803683b3 0x60e2c5818309a1 0x63a0eec0d701cd 0x5ac0da418f836e)))) (q (q (q (w 0x60446685a4836b 0x1e4c0cb82f10b16 0x1ea4151881d0ef6 0x3c3b080df037e) (w 0x16644a44181836a 0x5840cb830503c3 0x1c9c178877b059a 0x20743c941818302)) (q (w 0x6d43b080df0302 0x4fc40c4181801e 0x6d40df87a90302 0xaac07d81c68303) (w 0x1a4071838d0566 0x3ee3d480eb0f52 0x1af412484290e4d 0x1ff400787610f82))) (q (q (w 0x3ec3c987a90302 0x1dea07dc7a901d6 0x12fc24b41b582c2 0xaec3e086bd0bc6) (w 0x1ff42ea800f0ec2 0xd2c0da87930302 0x54408381ce836b 0xcc40ec81af0296)) (q (w 0xb720e3c06b035e 0x34425684bf0176 0x170416f85e301c2 0x1af4393801308a2) (w 0x1b940c087fd0066 0x10a4007876100de 0x1e4c15d85d50ef6 0x1f0435e81b5038e))))) (q (q (q (q (w 0x1bc37281810ffa 0x3ee007876101f6 0xe2a087c109021d 0x1a408f83910376) (w 0x6d44ce86e4836b 0x1ff407d800f0ec2 0x3ea0dac7a90302 0x3ee0da800f0012)) (q (w 0x1ff43e086bd0049 0x3ec00787610302 0x27d400941b58e4e 0x1d8407d806f0dca) (w 0x6d40c087fd001e 0xf0c0d241bb8ef6 0x3ec0078761055e 0x6ec3d4802b0dca))) (q (q (w 0x13ea007c77b036a 0x1ea40be8ad716ca 0x1ff407d800f097a 0x32007c1bf0302) (w 0x284a015c131026a 0x277400740fb8796 0x1a120dac7170303 0xe7c17680f303be)) (q (w 0x1e7c239876b015a 0x6d43a88173014e 0xdc0d58150836b 0x24c3ab41ab800e) (w 0x24ca049c00f13ba 0x1c04b41bb8aee 0x6ec3c481bf83b6 0x203403a80791526)))) (q (q (q (w 0x15dc2f284a502a2 0x24c0b9825d02e6 0x7b42d54093801e 0x15dc15185e5094a) (w 0x71e2e687628377 0x277409881351405 0x41c34141cf801e 0x20343a741d980ba)) (q (w 0x5440a5807903b2 0x15dc4ee806b039e 0x6bc09b41cf801e 0x4de00781cf13ba) (w 0x73e09881351431 0x6ea0dfc173037d 0x11cc09b817304ba 0x3c0da806b0126))) (q (q (w 0x11e431e81d28127 0x1afc01085110bfe 0x24cc4a9859d026f 0x217c34787190df6) (w 0x14920ddc00f0756 0xeac580852b026e 0x1c7449c81ba826f 0x14fa0ddc093001e)) (q (w 0x179c2f084bf0ba2 0x74e46881c903a2 0x76634787190e22 0x18b20edc82b02a1) (w 0x1c4c01382ed035a 0x5cc12e817311d6 0x6ec37d806b03b2 0x9e0da800f0126)))))) (q (q (q (q (q (w 0x24e045816b0bd9 0x1ac26741ad8e56 0x6ee0b5807a836b 0xa8c2ca41d98f5a) (w 0x76408281cd03bf 0x3d20f5c00f004e 0x156c25283d10872 0x7f4285846707aa)) (q (w 0x24a4112852908c6 0xbaa07ac3ab0cf2 0x3dc0a88079033a 0x1f5407a81ed8386) (w 0xa8c007806b0ac6 0x235417540f582e6 0x46403c80c3033a 0x3dc02281510296))) (q (q (w 0x5cc151806b0456 0x5cc07a847303da 0x764049806b0eca 0x9c0d681eb004e) (w 0x5cc12e88de804f 0x1eb400781810ea2 0x7341348b48808b 0x29c42f787510ade)) (q (w 0x1b5c022808b02d6 0x5a022c00f004e 0x57c0a88131026a 0x1b5416381bf00ea) (w 0x27743688173101a 0x1bc03881210aee 0x24e03886e8802f 0x3c01380170089)))) (q (q (q (w 0x9c03786cc802f 0x9200bc0170e2e 0x963a8879b0d46 0x684267843301cd) (w 0x264c3cf8473004f 0x1d440ad81cd01be 0x2aba022c0250f5a 0x1eb4022807101a6)) (q (w 0x2c1a012c751004a 0x94406878307d6 0x11600780170aee 0x94022801d0f59) (w 0xdf2012c00f002e 0x71c0e04045827e 0x122405e40c38b96 0x1f5414e85eb0bda))) (q (q (w 0x941518044817b 0x1bc2758092804b 0x34e275800e808b 0x2542f640f5802e) (w 0xfc204ac07d0162 0x25438880b1827e 0x1c6400b80f50e56 0x3c01287170d1e)) (q (w 0x96035814a802f 0x7240e888210a7d 0x9436b88fb1272 0x20343c181af00be) (w 0x1e6c351875101f2 0x1812012c5770bb6 0x1e7c012805f82e6 0x9600b800f014e))))) (q (q (q (q (w 0x15a442f84bf026d 0x34c01240958756 0x29e2e682a0804b 0x289a069c20d01dd) (w 0x16c2f482650086 0x12941d5879f003a 0x11bc228889508d6 0x6ec06f876b0542)) (q (w 0x1d4400780170442 0x3be01287ad003a 0x6ec0d282f100f5 0x743a880ef0dae) (w 0x64200ec0250f5a 0xa54100837302da 0xa012c1a101ce 0xc4414a82011026))) (q (q (w 0x121401381a101ce 0x1ee04581b48007 0x23cc49a83cd0145 0x1a6c0e940ef94f6) (w 0x26a207ac5770256 0xe3c04b8075085e 0x6bc0358007006e 0x79c5188162806f)) (q (w 0x19c01b816900f2 0x1a5c3a780950eae 0x884095880d01ea 0x4ac07740758aee) (w 0x1c01c4095903e 0x17c03a4007835e 0x25201cc77f09d6 0xbc1d780758aee)))) (q (q (q (w 0x13ac00985cd00be 0x142c0c18516812b 0x170204bc2110a4a 0x25c290851f092a) (w 0x2a8c16d84a5079a 0xeac05f8925138a 0x173422883d10faa 0x4c40f87c70d86)) (q (w 0x1ac02f802f00c2 0x1b0c058802e80c3 0xd4c02640978f8e 0x141c0d88056809b) (w 0x4ec28487970696 0x22404280cf01ba 0x24940ae84670ae2 0x2f41d584c1017e))) (q (q (w 0x25c16280d3009a 0x1b0c00984510d32 0xe404a80610f8e 0x20340dc86d48073) (w 0x24c111806f0aee 0x25a201cc06f0072 0x217403584cf094a 0x13601c8577090a)) (q (w 0xe4026846f033d 0xe60078017003a 0x1bc34380750da1 0x134022805e809b) (w 0x1bc00780170126 0x54201cc039003a 0x5ac035808b0022 0x1ea008c77113aa))))))) (q (q (q (q (q (q (w 0x1db400884730162 0x1bc038869b0eee 0xe7c3ef81668023 0x884008874d053a) (w 0x3c00b801d0072 0x1a6c3b683f08023 0x3fc0128002808b 0x9c1a5808b008a)) (q (w 0x1c4008848501ce 0xe400e800f00de 0x5ac02d4003802e 0x4c2378221069a) (w 0x5840f081968023 0xb7c02982b915da 0xbc00880df103a 0x3c1108003069a))) (q (q (w 0xe400e806f00e2 0x3f43bf4003802e 0x5e014877e8023 0x7607580690719) (w 0xa22012c7b511e5 0x9e1c58389032a 0x36c0718025001d 0x72012c0e70006)) (q (w 0x9400b401d855e 0xacc1c840258006 0xbe00180d70352 0xc0178027018d) (w 0xe0128003036e 0xc3d684eb015d 0x3341124025801e 0x6f2013c1c311aa)))) (q (q (q (w 0x4841518027128e 0x1f408e40278012 0x3c4ba8002805f 0x1a022c77f0073) (w 0x25d4013404d824a 0x1140128003001e 0x9e0e48126804b 0xbc395801f0005)) (q (w 0x9601287170e26 0xbe16382ef05cd 0x524022c04d0355 0x23143a8404d82d6) (w 0x136166804c80a7 0x1b5c3b580530f06 0x15e0b5825880a7 0x14e012800f00a6))) (q (q (w 0x3c00186a70ea1 0x1dac162842280b7 0x14e029802500b6 0xa02dc16102ed) (w 0xf9a02fc0530012 0x25340a9800d002a 0xc13e829d14e2 0xa8c4a3805f004a)) (q (w 0x1fa00ac0530006 0x135c06c8a290966 0x15c3a84053839a 0x54351879b00a6) (w 0x14e012800f0006 0x3940ab808d1111 0x1e940d3844f0b62 0x285c512810b0f3e))))) (q (q (q (q (w 0x35448f89af096e 0xc02981790976 0xc506879b002a 0xd343894015802a) (w 0x1c5c00180250012 0x25d43d64015802a 0x1002012c003001e 0xfa029c10700e6)) (q (w 0x2a40a68041071e 0x4c51384ab09ca 0x20ec27d87d50efe 0x3c3e386c30f9a) (w 0x6f425b817d0346 0x54012803b03ca 0x1bc00180390dd2 0x184404f4013804a))) (q (q (w 0x7241e689770a42 0xbcc12280b312be 0xec42b440258756 0x10614e82c2807f) (w 0x9649280e10049 0x844516817f144d 0x1484259803e80af 0xb740e483cd0a12)) (q (w 0x1e6c3518365103e 0xaec2e085d9011e 0x3c11080a70a1a 0x1e7c02b804d0f06) (w 0xa84228850f004a 0x1b5c02087510ed6 0x1a8c00980150442 0x96001800f0f36)))) (q (q (q (w 0xc644e980530191 0xb340b0805b000e 0x1e0a01fc16b00ba 0x1dac082803f1456) (w 0xecc0e48898807f 0x215c26b80cb02ae 0xfc25b850f106a 0x1d4201fc79b01b2)) (q (w 0x54012803f0082 0x9600780030026 0xfe1668161086d 0x240f2829d05d9) (w 0x9400980150006 0x56097812c8027 0x17b40a980fd07b1 0x4c012c0690bd6))) (q (q (w 0x11a2008c0130022 0x8bc3894027804e 0x12a020c013031e 0x3c0208013030a) (w 0x4c008822f0e9a 0x257401388568083 0x164c28688ab01be 0x9e3a684b70382)) (q (w 0x1d743ab844f00d9 0x2ac4348a170216 0x20dc36880d502f2 0xc25b800f004e) (w 0x4402080130052 0x272008c013002e 0x261a00bc5270d36 0xecc1d880170386)))))) (q (q (q (q (q (w 0x4e4248856907da 0x253402384a50ade 0x94426880f0552 0xe0098003001e) (w 0x1dfa007c1531431 0x440018013008e 0xaac12840038072 0x1a4087832c8023)) (q (w 0x17b40a98b928027 0x9628e8002802f 0xa013c5390005 0xc0400140398a62) (w 0x11e1de80028083 0x752025c0250769 0x14dc001404d804a 0x15e472800280a7))) (q (q (w 0xa02cc0590005 0xeb4001405f83c6 0x1a62ac800280c3 0xa036c54f0005) (w 0x11f4001407187a6 0x1d64de800280e7 0xa03dc8390005 0x7ec001407f8aaa)) (q (w 0x2264018002810b 0xa045c2530005 0x1b14001408d8c82 0x24e1218002811f) (w 0xa04ac4fd0005 0xc940014097884e 0x27e08a8002813b 0xa048c0910005)))) (q (q (q (w 0x2dc00140a7851a 0x2ae1c280028153 0xa058c3490005 0xbe400140b383e6) (w 0x2f60c98002816f 0xa05fc33b0005 0xf400140c783d2 0x15602a8002807b)) (q (w 0xc2064c0e90005 0x13c0014025804a 0xe03180028063 0x1aca027c0b30549) (w 0x1c42a6406385f6 0x33640587128197 0x4203dc20f00f5 0xf04138826f0016))) (q (q (w 0x1c40138403005a 0x460f280728017 0x922013c1f1130d 0x1ea00ac911002a) (w 0x543a640738282 0x3c200ac0730efe 0x38c369811f0026 0x21fc0a7876901b2)) (q (w 0x1c4c25a81431222 0x1a6c3b6877f0e9a 0x5a009c377002a 0x1d3455f8117030a) (w 0x11c00640138026 0x15bc053800b073a 0x4a005c0b300e2 0x20fc02c400d828e))))) (q (q (q (q (w 0x188c3b4832111ea 0x36009800d0efe 0x127401e8027080d 0x2534007813903ae) (w 0x4c0068337109a 0x243b5400d80e2 0x984176400f801a 0xc5c0a287688027)) (q (w 0x5600780b30efe 0x59200bc0cd0ed5 0x25c137827d005e 0x3c33780b70166) (w 0x24fc3b84015802a 0x1dac3bb817d0062 0x1841d289c507ca 0x5400b84b703ca))) (q (q (w 0x272006c00f001a 0x19406b400f88b2 0x1cc02882af003a 0xc0414015801a) (w 0x1b6a001c071079e 0x17401b82d50116 0x1c41f2806708e6 0x2ec0fc401780fe)) (q (w 0x34425684bf0b82 0x114416f85e301c2 0x88434d87b50eee 0xf94018802505ca) (w 0xf5c00a874d002e 0x5611081c1001a 0x1401682630155 0x16078838f0212)))) (q (q (q (w 0x1200bc2150ea1 0x15a002c1af01f2 0x73c0d780710206 0x31c039805100fe) (w 0x1ed4060887e803b 0x24d420b80bb0ed2 0xb7c01080d10d36 0x70400e82e505ba)) (q (w 0x543bf874d0442 0x1db400c4015801a 0x1d343bf87130d36 0x15bc0554015802a) (w 0x54488877e803b 0x4d439040158e9a 0x5419f83e48043 0xe740098088804b))) (q (q (w 0x9404680950416 0x7940088053083e 0x4600a807100fe 0x32c1ce81d70481) (w 0x1c405980530122 0x4e049804100da 0xa3c09880a503b9 0x1c400982c90152)) (q (w 0x4e036862f01d6 0x197c2ea807903b5 0x20a2012c83f0e2a 0x4c409a85df0baa) (w 0x2c0128001094a 0x18bc41f818501d6 0x2e009862f06ce 0x220436a80d513bd))))))))) (q (q (q (q (q (w 0xf9400584c3030a 0x2e00680150022 0x1f7c035802b0205 0x540058173017e) (w 0x130c0c4400b801a 0x1dfc00a800b005e 0xe08080028017 0x1da008c2fb0ce5)) (q (w 0x2c05b85e90912 0x4450c4013801a 0x75c04f4015810e 0x9e058800a804b) (w 0x17b40738b3d00f9 0x443b58a190912 0x2c0098015004e 0x36014800b801a))) (q (q (w 0x4e03881410279 0x1b5c108806912c5 0x4840058009015e 0x250200ac00d002e) (w 0x3b40ba40278116 0x394063802705fa 0xc1e28113134a 0xcc038821100ea)) (q (w 0x1b32001c06d0026 0x12400b40138266 0xd436c8018804f 0xc009802700de) (w 0x5c090800b002a 0x2404c4003801a 0x5600680170242 0x1bc06c800513c9)))) (q (q (q (w 0xe9400e85e6800b 0x185416f827508ca 0x62c1f085090366 0x296c40f8417139a) (w 0x1440028687126a 0x88403a8073078a 0x5c090811b08e2 0x5bc01f8000800b)) (q (w 0x36448e80f9121a 0x62000c01700de 0x1400980010d0e 0xc08d801508e2) (w 0x3400b81210016 0x3409080171222 0x154033808e8003 0x31431280fa8007))) (q (q (w 0x105c49a815907c2 0x1d741c1837d14b6 0xf5c118861f0186 0xc00f8b150ea6) (w 0x191c00d8186800b 0x56423c83fd0c6e 0x249c52d8417126a 0x414002875706fa)) (q (w 0x7c58a87110ea6 0x163b287510006 0x112009c009015d 0x6bc02d8021035e) (w 0x4a41844015859a 0x5438a85d502aa 0x273402687b30362 0xf840c5863d0c66))))) (q (q (q (q (w 0x207c38c84790862 0x1c0868592802b 0x66c3c282cd035e 0x24d403580150032) (w 0xc01a8a5b082e 0x20404d867a800f 0x180431d8643030e 0x27fc40f815915f2)) (q (w 0x77c1c181cb038a 0x1b0c3e3872b0546 0x140098049000e 0x4001800d020a) (w 0x194c05140058016 0x15ec2f180230096 0x1d742f389c5128a 0x1e3a983d70c3e))) (q (q (w 0x9fc2d483db0451 0x5c42ea81110506 0x27fc4d385e302f6 0x2c5400387570706) (w 0x1d4438884c3003e 0x1e00186970eca 0x103c11483db08d5 0x19b4141827f0b52)) (q (w 0x5c44ff83ff0222 0xb7c1c185bf02f6 0x1f1c39582a3103a 0x12401d89110d86) (w 0xc002800701be 0x13c0058001001a 0x2dc05c40018016 0x7bc2f440038002)))) (q (q (q (w 0x2dc3a880090022 0x37c0cc85e8800b 0x405b8003000a 0x19bc52a4003801a) (w 0xc05e8000800b 0x14c012805e800f 0x3cc02f40098072 0x48a006c2a5015a)) (q (w 0x2842454013942e 0x1c4152800d00be 0x113c00380050026 0x2c00080030192) (w 0x123405a84ca800b 0xb142f48063001e 0xc00580070022 0x1bc0ad80050002))) (q (w 0x400288d70246 0x163a006c00b0006 0xa94064805f031a 0x21400883c10012) (w 0x3240038005001a 0x2c03880010006 0x86 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h74 h92 h111 h117 h120 h122 h123 h125 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4160,(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,(R u101 Z1890 101),Z3319⟩,⟨(R u7 Z305 7),(R u7 Z1148 7),(R (R Z2222 u111 111) u123 123),Z3854⟩,⟨Z540,(R (R Z1468 u30 30) u157 157),(R Z2483 u111 111),Z3970⟩,⟨Z776,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2797,(R (R Z4049 u27 27) u63 63)⟩⟩,⟨⟨(R u1 Z43 1),Z970,(R u101 Z1938 101),Z3388⟩,⟨(R u7 Z342 7),Z1199,(R u101 Z2320 101),Z3908⟩,⟨(R (R Z598 u74 74) u92 92),Z1527,Z2551,Z3989⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),(R u56 Z2875 56),Z4068⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1021 u92 92),(R u56 Z2031 56),Z3495⟩,⟨(R Z410 u137 137),(R u57 Z1253 57),(R u42 Z2347 42),Z3929⟩,⟨Z682,Z1544,(R (R Z2615 u52 52) u179 179),(R Z4009 u22 22)⟩,⟨Z859,(R Z1760 u106 106),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4091⟩⟩,⟨⟨Z184,Z1117,(R u42 Z2124 42),Z3665⟩,⟨(R u42 Z460 42),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3952⟩,⟨(R u7 Z723 7),Z1588,(R (R Z2695 u120 120) u124 124),Z4028⟩,⟨Z897,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z945,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3324⟩,⟨(R u7 Z314 7),(R u71 Z1165 71),Z2267,Z3896⟩,⟨Z557,(R (R Z1472 u30 30) u157 157),(R Z2487 u128 128),Z3975⟩,⟨Z782,(R (R Z1654 u92 92) u128 128),(R (R Z2803 u117 117) u120 120),Z4053⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z995 u28 28) u52 52) u148 148),Z1957,Z3424⟩,⟨(R u71 Z362 71),Z1209,Z2332,Z3913⟩,⟨(R Z621 u5 5),Z1532,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3994⟩,⟨Z804,Z1724,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4073⟩⟩,⟨⟨Z158,Z1051,(R Z2058 u120 120),Z3524⟩,⟨Z443,(R u121 Z1270 121),Z2358,(R Z3938 u63 63)⟩,⟨(R Z700 u74 74),Z1550,Z2627,(R Z4015 u22 22)⟩,⟨Z873,Z1787,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4100⟩⟩,⟨⟨Z188,Z1124,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3689⟩,⟨Z500,(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2408 u63 63),Z3958⟩,⟨(R u71 Z739 71),Z1592,(R u37 Z2710 37),(R Z4034 u27 27)⟩,⟨Z903,Z1866,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z952,(R u37 Z1910 37),Z3351⟩,⟨(R u71 Z320 71),(R u71 Z1172 71),Z2276,Z3900⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1487,(R u57 Z2497 57),Z3981⟩,⟨Z790,(R (R Z1658 u92 92) u128 128),(R u56 Z2813 56),Z4058⟩⟩,⟨⟨(R Z87 u74 74),Z1002,(R u37 (R u7 Z1974 7) 37),Z3443⟩,⟨(R u71 Z367 71),Z1220,Z2339,Z3919⟩,⟨Z635,Z1536,(R Z2588 u122 122),(R (R Z4000 u22 22) u27 27)⟩,⟨(R u1 Z817 1),(R u42 Z1729 42),(R u57 Z2921 57),Z4079⟩⟩,⟨⟨Z163,(R (R Z1075 u69 69) u117 117),(R u57 (R u42 Z2067 42) 57),Z3632⟩,⟨(R u42 Z450 42),(R u121 Z1277 121),Z2370,Z3942⟩,⟨(R Z704 u74 74),(R (R Z1579 u27 27) u63 63),(R Z2644 u123 123),Z4019⟩,⟨Z884,Z1813,(R u57 Z3110 57),Z4106⟩⟩,⟨⟨Z284,Z1128,(R (R Z2191 u44 44) u171 171),Z3752⟩,⟨Z520,Z1384,Z2444,Z3962⟩,⟨Z761,Z1598,(R u56 Z2754 56),(R Z4038 u27 27)⟩,⟨Z907,Z1870,(R (R Z3209 u122 122) u125 125),Z4145⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z964,(R u101 Z1933 101),Z3382⟩,⟨Z334,Z1182,(R u37 Z2290 37),Z3904⟩,⟨(R Z594 u74 74),(R Z1496 u125 125),(R u121 Z2523 121),Z3985⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),(R (R Z2855 u117 117) u120 120),(R Z4064 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1017 u92 92),Z2011,Z3470⟩,⟨Z386,Z1235,Z2343,Z3925⟩,⟨Z652,Z1540,(R Z2592 u122 122),(R Z4004 u22 22)⟩,⟨(R u65 Z840 65),Z1751,(R u57 Z2925 57),Z4087⟩⟩,⟨⟨Z180,Z1108,(R u121 Z2102 121),Z3645⟩,⟨(R u42 Z456 42),Z1288,(R Z2377 u106 106),Z3946⟩,⟨(R u7 Z713 7),Z1583,Z2677,Z4023⟩,⟨Z891,Z1819,(R u57 Z3124 57),Z4116⟩⟩,⟨⟨Z290,(R u7 Z1137 7),(R (R Z2217 u111 111) u123 123),Z3757⟩,⟨Z529,(R (R Z1391 u92 92) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3966⟩,⟨Z771,Z1614,(R u56 Z2765 56),(R Z4043 u27 27)⟩,⟨Z912,(R u37 Z1880 37),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4161 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z924,(R u101 Z1891 101),Z3321⟩,⟨(R u7 Z306 7),(R u7 Z1149 7),Z2254,Z3866⟩,⟨Z545,(R (R Z1469 u30 30) u157 157),(R (R Z2484 u111 111) u128 128),Z3972⟩,⟨Z777,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2798,Z4050⟩⟩,⟨⟨(R u1 Z44 1),Z982,(R u101 Z1939 101),Z3390⟩,⟨(R u7 Z343 7),(R u56 Z1200 56),(R (R Z2325 u111 111) u125 125),Z3909⟩,⟨Z599,Z1528,Z2560,Z3991⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1022 u92 92),Z2033,Z3500⟩,⟨(R u65 Z424 65),(R u57 Z1254 57),(R u42 Z2348 42),Z3935⟩,⟨Z687,Z1545,(R (R Z2616 u52 52) u179 179),(R Z4010 u22 22)⟩,⟨Z864,(R Z1763 u106 106),(R u121 Z2942 121),Z4092⟩⟩,⟨⟨Z185,Z1118,(R u42 Z2126 42),Z3666⟩,⟨Z461,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2386,Z3953⟩,⟨(R u7 Z725 7),Z1589,(R (R Z2699 u120 120) u124 124),Z4029⟩,⟨Z899,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z947,(R u37 Z1906 37),Z3325⟩,⟨(R u7 Z315 7),(R u71 Z1167 71),(R (R Z2270 u106 106) u124 124),Z3897⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1473 u157 157),Z2488,Z3978⟩,⟨Z785,(R (R Z1655 u92 92) u128 128),Z2806,Z4054⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 (R u7 Z1962 7) 37),Z3425⟩,⟨(R u71 Z364 71),Z1210,Z2333,Z3914⟩,⟨Z626,Z1533,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3997⟩,⟨Z808,(R u42 Z1726 42),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4074⟩⟩,⟨⟨Z160,Z1054,(R Z2060 u120 120),Z3608⟩,⟨(R u42 Z444 42),(R u121 Z1271 121),Z2359,Z3939⟩,⟨(R Z701 u74 74),Z1553,Z2639,(R (R Z4016 u22 22) u63 63)⟩,⟨Z878,Z1788,(R u60 (R u57 Z3001 57) 60),(R Z4101 u63 63)⟩⟩,⟨⟨Z189,Z1125,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3690⟩,⟨Z506,(R (R Z1339 u74 74) u122 122),Z2435,(R Z3959 u63 63)⟩,⟨(R u71 Z745 71),Z1594,(R u37 Z2712 37),(R Z4035 u27 27)⟩,⟨Z904,Z1867,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z954,(R u37 Z1911 37),Z3352⟩,⟨(R u71 Z321 71),(R u71 Z1174 71),(R u37 Z2278 37),(R Z3901 u22 22)⟩,⟨Z577,Z1490,(R u57 Z2499 57),(R Z3982 u27 27)⟩,⟨Z791,Z1659,(R Z2832 u63 63),Z4059⟩⟩,⟨⟨Z88,Z1003,(R u101 (R u71 Z1988 71) 101),Z3446⟩,⟨(R u71 Z368 71),Z1222,(R u42 Z2340 42),Z3920⟩,⟨Z644,Z1537,(R Z2589 u122 122),(R Z4001 u22 22)⟩,⟨(R u1 Z819 1),(R u42 Z1732 42),(R u57 Z2922 57),Z4080⟩⟩,⟨⟨Z164,Z1103,(R u57 (R u42 Z2070 42) 57),Z3635⟩,⟨Z452,(R u121 Z1279 121),Z2371,(R Z3943 u27 27)⟩,⟨Z705,Z1580,(R Z2645 u123 123),Z4020⟩,⟨(R Z885 u22 22),Z1814,(R u57 Z3111 57),Z4107⟩⟩,⟨⟨Z285,Z1129,(R (R Z2193 u44 44) u171 171),Z3753⟩,⟨Z522,(R Z1388 u92 92),Z2450,(R Z3963 u27 27)⟩,⟨Z764,Z1600,(R u56 Z2755 56),(R Z4039 u27 27)⟩,⟨Z908,(R u37 Z1873 37),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z4146 u63 63)⟩⟩⟩,⟨⟨⟨Z35,Z966,(R u101 Z1935 101),Z3384⟩,⟨(R u7 Z339 7),Z1187,(R Z2299 u173 173),(R Z3905 u27 27)⟩,⟨(R (R Z595 u74 74) u92 92),(R Z1497 u125 125),(R u121 Z2529 121),Z3986⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R (R Z2856 u117 117) u120 120),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1018 u92 92),(R u56 Z2025 56),Z3471⟩,⟨Z387,(R u57 Z1242 57),Z2344,Z3926⟩,⟨Z659,Z1541,(R Z2593 u122 122),(R Z4005 u22 22)⟩,⟨(R u65 Z843 65),Z1754,(R u57 Z2926 57),Z4088⟩⟩,⟨⟨Z181,Z1109,(R u121 Z2106 121),Z3651⟩,⟨Z457,Z1296,(R Z2378 u106 106),Z3947⟩,⟨(R u7 Z714 7),Z1584,Z2683,Z4024⟩,⟨Z892,Z1831,Z3158,Z4118⟩⟩,⟨⟨Z293,(R u7 Z1139 7),(R (R Z2219 u111 111) u123 123),Z3820⟩,⟨Z531,(R (R Z1392 u92 92) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3967⟩,⟨Z772,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u56 Z2767 56),(R Z4044 u27 27)⟩,⟨Z916,(R u37 Z1885 37),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4152 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4167 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z938 u27 27),(R u101 Z1895 101),Z3322⟩,⟨(R u7 Z311 7),(R u71 Z1158 71),Z2256,Z3868⟩,⟨Z546,(R (R Z1470 u30 30) u157 157),(R (R Z2485 u111 111) u128 128),Z3973⟩,⟨Z778,Z1640,Z2799,Z4051⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z3413⟩,⟨(R u7 Z344 7),(R u56 Z1201 56),Z2329,Z3910⟩,⟨Z609,Z1530,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3992⟩,⟨Z802,Z1712,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4071⟩⟩,⟨⟨Z141,(R (R Z1046 u5 5) u22 22),Z2052,Z3501⟩,⟨(R u65 Z431 65),(R u121 Z1265 121),Z2349,Z3936⟩,⟨Z693,Z1546,(R (R Z2618 u52 52) u179 179),(R Z4011 u22 22)⟩,⟨Z866,Z1765,(R u121 Z2943 121),Z4093⟩⟩,⟨⟨Z186,Z1120,(R u42 Z2135 42),Z3668⟩,⟨Z493,(R (R Z1336 u92 92) u122 122),Z2389,Z3954⟩,⟨(R u71 Z733 71),Z1590,(R u37 Z2703 37),Z4032⟩,⟨Z901,Z1858,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z948,(R u37 Z1907 37),Z3327⟩,⟨(R u7 Z316 7),(R u71 Z1169 71),(R (R Z2273 u106 106) u124 124),Z3898⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1474,(R u57 Z2490 57),(R Z3979 u63 63)⟩,⟨Z787,(R Z1656 u128 128),(R u56 Z2807 56),Z4055⟩⟩,⟨⟨(R u65 Z68 65),Z997,(R u37 (R u7 Z1971 7) 37),Z3427⟩,⟨(R u71 Z365 71),Z1213,(R u42 Z2335 42),Z3915⟩,⟨Z628,Z1534,Z2570,(R Z3998 u63 63)⟩,⟨Z811,(R u42 Z1727 42),(R u57 Z2919 57),Z4077⟩⟩,⟨⟨Z161,(R (R Z1072 u69 69) u117 117),(R Z2061 u120 120),Z3610⟩,⟨Z446,(R u121 Z1274 121),Z2365,Z3940⟩,⟨Z702,Z1555,(R Z2641 u123 123),(R Z4017 u27 27)⟩,⟨Z879,Z1791,(R u60 (R u57 Z3002 57) 60),(R Z4102 u63 63)⟩⟩,⟨⟨Z190,Z1126,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3691⟩,⟨(R Z514 u27 27),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2437,Z3960⟩,⟨(R u71 Z748 71),Z1595,(R u37 Z2714 37),(R Z4036 u27 27)⟩,⟨Z905,Z1868,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z958,(R u37 Z1913 37),Z3353⟩,⟨(R u71 Z330 71),(R u71 Z1175 71),(R u37 Z2284 37),(R Z3902 u22 22)⟩,⟨Z579,Z1494,(R u57 Z2503 57),Z3983⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),Z2850,Z4060⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1008,(R u101 (R u71 Z1997 71) 101),Z3449⟩,⟨(R u71 Z369 71),Z1225,(R u42 Z2341 42),Z3923⟩,⟨(R Z647 u69 69),Z1538,Z2590,(R Z4002 u22 22)⟩,⟨(R u1 Z821 1),Z1735,(R u57 Z2923 57),Z4082⟩⟩,⟨⟨Z178,Z1105,(R u57 (R u42 Z2074 42) 57),Z3641⟩,⟨(R u42 Z453 42),(R u121 Z1280 121),Z2375,Z3944⟩,⟨(R u7 Z707 7),Z1581,(R Z2646 u123 123),Z4021⟩,⟨(R Z887 u22 22),Z1817,(R u57 Z3112 57),Z4112⟩⟩,⟨⟨Z287,(R u7 Z1132 7),(R (R Z2194 u44 44) u171 171),Z3754⟩,⟨Z523,(R (R Z1389 u92 92) u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3964⟩,⟨Z768,Z1603,Z2758,(R Z4040 u27 27)⟩,⟨Z909,(R u37 Z1875 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z968,(R u101 Z1936 101),Z3385⟩,⟨(R u7 Z340 7),(R u56 Z1189 56),(R u101 Z2307 101),(R Z3906 u27 27)⟩,⟨(R (R Z596 u74 74) u92 92),(R Z1498 u125 125),Z2541,Z3987⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),Z4066⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1019,(R u56 Z2028 56),Z3488⟩,⟨(R u1 Z389 1),(R u57 Z1244 57),Z2345,Z3927⟩,⟨(R (R Z675 u30 30) u142 142),Z1542,Z2594,(R Z4006 u22 22)⟩,⟨(R u65 Z847 65),Z1757,(R u57 Z2927 57),Z4089⟩⟩,⟨⟨Z182,Z1112,(R u121 Z2109 121),Z3661⟩,⟨(R u42 Z458 42),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2380 u106 106),Z3948⟩,⟨(R u7 Z716 7),Z1585,Z2689,Z4026⟩,⟨Z894,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3166,Z4120⟩⟩,⟨⟨(R u7 Z303 7),(R u7 Z1145 7),(R Z2220 u123 123),Z3823⟩,⟨Z535,(R Z1393 u123 123),Z2472,Z3968⟩,⟨Z774,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2770,(R Z4045 u27 27)⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),Z3317,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z943 u27 27),(R u101 Z1898 101),Z3323⟩,⟨(R u7 Z312 7),(R u71 Z1163 71),Z2258,Z3895⟩,⟨Z551,(R (R Z1471 u30 30) u157 157),(R (R Z2486 u111 111) u128 128),Z3974⟩,⟨Z780,(R Z1653 u92 92),(R (R Z2802 u117 117) u120 120),Z4052⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z3417⟩,⟨(R Z360 u136 136),(R u56 Z1202 56),(R u42 Z2330 42),Z3912⟩,⟨Z618,Z1531,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3993⟩,⟨Z803,(R u42 Z1723 42),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4072⟩⟩,⟨⟨Z155,Z1050,Z2055,Z3505⟩,⟨(R Z436 u74 74),(R u121 Z1268 121),Z2353,(R Z3937 u63 63)⟩,⟨(R Z699 u74 74),Z1549,(R (R Z2619 u52 52) u179 179),(R Z4012 u22 22)⟩,⟨Z868,Z1773,(R u121 Z2944 121),Z4099⟩⟩,⟨⟨Z187,Z1123,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3670⟩,⟨Z497,(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2406 u63 63),Z3955⟩,⟨(R u71 Z736 71),Z1591,(R u37 Z2706 37),(R Z4033 u63 63)⟩,⟨Z902,Z1861,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z4130 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z950,(R u37 Z1908 37),Z3328⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),(R (R Z2275 u106 106) u124 124),Z3899⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1485,(R u57 Z2493 57),(R Z3980 u22 22)⟩,⟨Z788,(R (R Z1657 u92 92) u128 128),(R u56 Z2810 56),Z4057⟩⟩,⟨⟨(R u65 Z71 65),Z999,(R u37 (R u7 Z1973 7) 37),Z3430⟩,⟨(R u71 Z366 71),Z1219,(R u42 Z2336 42),Z3916⟩,⟨Z631,Z1535,Z2579,(R Z3999 u22 22)⟩,⟨(R u1 Z814 1),Z1728,(R u57 Z2920 57),(R Z4078 u63 63)⟩⟩,⟨⟨Z162,(R (R Z1073 u69 69) u117 117),Z2064,Z3613⟩,⟨(R u42 Z447 42),(R u121 Z1276 121),Z2369,(R Z3941 u22 22)⟩,⟨(R Z703 u74 74),Z1556,(R Z2642 u123 123),Z4018⟩,⟨Z880,Z1799,(R u57 Z3013 57),Z4103⟩⟩,⟨⟨Z247,Z1127,Z2170,Z3746⟩,⟨(R Z519 u27 27),Z1381,Z2439,(R Z3961 u22 22)⟩,⟨Z758,Z1597,Z2753,(R Z4037 u27 27)⟩,⟨Z906,Z1869,(R (R Z3208 u125 125) u128 128),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z961,(R u101 Z1932 101),Z3359⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R u37 Z2285 37),Z3903⟩,⟨(R (R Z593 u74 74) u92 92),(R Z1495 u125 125),(R u121 Z2516 121),Z3984⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),(R (R Z2853 u117 117) u120 120),Z4063⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1012,(R u101 (R u71 Z2000 71) 101),Z3469⟩,⟨(R u71 Z370 71),(R Z1232 u120 120),(R u42 Z2342 42),Z3924⟩,⟨(R Z651 u69 69),Z1539,(R Z2591 u122 122),(R Z4003 u22 22)⟩,⟨(R u1 Z823 1),Z1750,(R u57 Z2924 57),Z4083⟩⟩,⟨⟨Z179,Z1107,(R u57 Z2076 57),Z3644⟩,⟨(R u42 Z455 42),Z1282,(R Z2376 u106 106),Z3945⟩,⟨(R u7 Z710 7),Z1582,Z2676,Z4022⟩,⟨(R Z889 u22 22),Z1818,(R u57 Z3123 57),(R Z4113 u63 63)⟩⟩,⟨⟨Z289,(R u7 Z1135 7),(R (R Z2195 u44 44) u171 171),Z3756⟩,⟨Z525,(R (R Z1390 u92 92) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3965⟩,⟨Z770,Z1606,(R u56 Z2764 56),(R Z4042 u27 27)⟩,⟨Z910,(R u37 Z1879 37),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z969,(R u101 Z1937 101),Z3386⟩,⟨(R u7 Z341 7),(R u56 Z1191 56),(R u101 Z2311 101),Z3907⟩,⟨(R Z597 u92 92),(R Z1499 u125 125),Z2548,Z3988⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R u56 Z2869 56),Z4067⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1020 u92 92),Z2029,Z3491⟩,⟨(R u1 Z392 1),(R u57 Z1245 57),(R u42 Z2346 42),Z3928⟩,⟨Z680,Z1543,Z2607,(R Z4007 u22 22)⟩,⟨(R u65 Z849 65),(R Z1759 u106 106),(R u57 Z2928 57),Z4090⟩⟩,⟨⟨Z183,Z1114,(R Z2112 u106 106),Z3663⟩,⟨(R u42 Z459 42),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2381 u106 106),Z3949⟩,⟨(R u7 Z722 7),Z1586,(R (R Z2694 u120 120) u124 124),Z4027⟩,⟨Z895,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1146 7),(R (R Z2221 u111 111) u123 123),Z3824⟩,⟨Z538,Z1447,(R (R Z2482 u111 111) u128 128),Z3969⟩,⟨Z775,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2796,(R Z4048 u27 27)⟩,⟨Z918,(R u101 Z1889 101),Z3318,(R Z4157 u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
