import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (node (lf 123705863938193) (lf 12885549120) (lf 123705863938193) (lf 123705863938193)) (lf 1564735) (lf 12913148743045081579550)) (node (node (lf 42334217805837) (lf 3457383) (lf 42334217805837) (lf 42334217805837)) (node (lf 127004935774371) (lf 138553498501216) (lf 127004935774371) (lf 127004935774371)) (lf 8412670172895966150788) (lf 1071983720075411622)) (node (node (lf 46732801155093) (lf 15301640199) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 123709085556937) (lf 974931)) (node (node (lf 120407194837147) (lf 17047027752) (lf 120407194837147) (lf 120407194837147)) (lf 12819292339) (lf 123709622493385) (lf 3211535))) (node (node (node (lf 872488965) (lf 3424585) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 14362894422) (lf 12013838499) (lf 12013838499)) (lf 140200551866527) (lf 6913040483)) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (lf 11879653543) (lf 119310502125765) (lf 7315742763)) (node (node (lf 99516339626117) (lf 10201096216) (lf 99516339626117) (lf 99516339626117)) (lf 3288719405) (lf 14698602707) (lf 16712007896)) (node (node (lf 121506840682651) (lf 12215287860) (lf 121506840682651) (lf 121506840682651)) (lf 16711688373) (lf 8255152219) (lf 3490073))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 1597507) (lf 13134568224772871192612)) (node (node (lf 14026940553) (lf 3506557) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 6241755205) (lf 7315497005)) (node (node (lf 100615985488019) (lf 102265050841116) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 121510599237829) (lf 139104060407996)) (node (node (lf 6375596055) (lf 12483739706) (lf 6375596055) (lf 6375596055)) (lf 11585104751532957909018) (lf 53332555767837) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3277151) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 55531042021381) (lf 65428391780391)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 130304812884139) (lf 663631) (lf 13503516619794991923246)) (node (node (lf 10805780629) (lf 98967321215016) (lf 10805780629) (lf 10805780629)) (lf 12550824083) (lf 119311441748167) (lf 3326211)) (node (node (lf 53328528777241) (lf 12482797626) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021045) (lf 139103053766813) (lf 3457325)))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 123158187999296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1432179320012783646) (lf 1585320401457348688)) (node (node (lf 86321394720901) (lf 3285391) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 98531217785703672605851654) (lf 136904835915977)) (node (node (lf 46732801122309) (lf 2031751) (lf 46732801122309) (lf 46732801122309)) (lf 11879702699) (lf 941365585509941392) (lf 1007667)) (node (node (lf 102815008776339) (lf 105564659515436) (lf 102815008776339) (lf 102815008776339)) (lf 855784546461073558) (lf 119311307448473) (lf 3326223))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 15302418532) (lf 15235113123) (lf 15235113123)) (lf 9371810785588483047582) (lf 6913024035)) (node (node (lf 927837191354318982) (lf 3228023) (lf 927837191354318982) (lf 927837191354318982)) (lf 15637749897) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 6641530511650192507012) (lf 116558433779736) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416605737) (lf 1744981) (lf 8255266875)) (node (node (lf 121508719763613) (lf 13087703092) (lf 121508719763613) (lf 121508719763613)) (lf 16711688361) (lf 14832853147) (lf 3326235))) (node (node (node (lf 319495) (lf 3359063) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 17047289928) (lf 55528894275589) (lf 55528894275589)) (lf 811075) (lf 130307497681093)) (node (node (lf 7674638256168252833928) (lf 10201653272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 95669055742114) (lf 6241755149) (lf 68726792233005)) (node (node (lf 7896026205551422750854) (lf 109961632350236) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 990909030104334484) (lf 17114710206)) (node (node (lf 12819112095) (lf 13423263816) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 68725718556749) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565637) (lf 16644735060) (lf 125905692565637) (lf 125905692565637)) (lf 117111747322053) (lf 13208400242012121219110)) (node (node (lf 1220629) (lf 1105987) (lf 1220629) (lf 1220629)) (lf 130304812884133) (lf 1712335) (lf 139654017433774)) (node (node (lf 7969714099905612644488) (lf 11274838056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 169328347856932) (lf 118761685827734) (lf 3482023)) (node (node (lf 53328528744465) (lf 13893058618) (lf 53328528744465) (lf 53328528744465)) (lf 139101174472885) (lf 139103322218701) (lf 3424565)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 138551351017536) (lf 1335331) (lf 1335331)) (lf 140200686117051) (lf 1585320401323032608)) (node (node (lf 112710479093893) (lf 3408241) (lf 112710479093893) (lf 112710479093893)) (node (lf 1384489) (lf 17047535718) (lf 1384489) (lf 1384489)) (lf 8486430125394151096454) (lf 136904835899561)) (node (node (lf 99516339626131) (lf 2080903) (lf 99516339626131) (lf 99516339626131)) (lf 11745452199) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 981886983952621714) (lf 116559775957036) (lf 981886983952621714) (lf 981886983952621714)) (lf 16711606453) (lf 136904298930329) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 29139809902627) (lf 16912449603) (lf 29139809902627) (lf 29139809902627)) (lf 175926223028256) (lf 15504007331)) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (lf 32438747504683) (lf 630851) (lf 68726792478821)) (node (node (lf 47830433718291) (lf 126454038577176) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 1531270608053633044) (lf 208915598884972)) (node (node (lf 8117414157133615939724) (lf 116560312827956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1116998272919437464) (lf 53332555817045) (lf 3490077))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (node (lf 125905424130211) (lf 15033172047) (lf 125905424130211) (lf 125905424130211)) (lf 1859779) (lf 1062977070778040516)) (node (node (lf 5570207763) (lf 11275395112) (lf 5570207763) (lf 5570207763)) (lf 11068262641749675245580) (lf 15906513101) (lf 139104127393965)) (node (node (lf 10330320810210796666888) (lf 117658213859356) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282405043) (lf 52232641372183) (lf 3162371)) (node (node (lf 855771900802187414) (lf 14362787926) (lf 855771900802187414) (lf 855771900802187414)) (lf 855787295844155546) (lf 105180088500219139439820828) (lf 3522857))) (node (node (node (lf 110511187435657) (lf 3228003) (lf 110511187435657) (lf 110511187435657)) (node (lf 8412490009117514285188) (lf 125358687682646) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111478853765) (lf 131407277777123)) (node (node (lf 29139004465171) (lf 1105999) (lf 29139004465171) (lf 29139004465171)) (lf 8707709974640019669132) (lf 53331750395977) (lf 202317522370640)) (node (node (lf 32437539397651) (lf 13892911144) (lf 32437539397651) (lf 32437539397651)) (lf 169328347742228) (lf 136903762043093) (lf 3211529)) (node (node (lf 87046201075363972919820304) (lf 125356808634426) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103915996946589) (lf 121510330736797) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 1597519) (lf 2886000675) (lf 2886000675)) (lf 105015911309487) (lf 123709823778976)) (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1333088032240467976) (lf 1477220814650114056) (lf 1049465172316979368)) (node (node (lf 99516339658901) (lf 98966247473176) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 102157552558725185994768402) (lf 15168323762)) (node (node (lf 10478164980977407000588) (lf 126455380754476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12282306713) (lf 9150593986187708924056) (lf 3375385))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 29140078370853) (lf 13422420040) (lf 29140078370853) (lf 29140078370853)) (lf 12953575613) (lf 59930162274341)) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 58827831877675) (lf 1794243) (lf 7315693645)) (node (node (lf 100615582834835) (lf 92369446043676) (lf 100615582834835) (lf 100615582834835)) (lf 97318524526761) (lf 119311307530389) (lf 139104127525053)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 51133398294557) (lf 3277089))) (node (node (node (lf 22541666164741) (lf 3244381) (lf 22541666164741) (lf 22541666164741)) (node (lf 99517413531813) (lf 16912449615) (lf 99517413531813) (lf 99517413531813)) (lf 55531042054213) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 97318390292645) (lf 15906611405) (lf 1957999)) (node (node (lf 1261025489527668744) (lf 16644276252) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550856883) (lf 12618104422856248672278) (lf 3252619)) (node (node (lf 35736342749209) (lf 2031798) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 139103322218715) (lf 3309867))) (node (node (node (lf 7379454317793767399558) (lf 3506533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 56627600613411) (lf 17047404630) (lf 56627600613411) (lf 56627600613411)) (lf 125907840311429) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 14362001415) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 53331750363153) (lf 202317522141232)) (node (node (lf 50031738740763) (lf 125355600674856) (lf 50031738740763) (lf 50031738740763)) (lf 12685058213) (lf 123709622509721) (lf 3195149)) (node (node (lf 123705863954585) (lf 17047175226) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 53332690034775) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 548869) (lf 548869)) (node (lf 123708011454621) (lf 13893107776) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 1843297)) (node (node (lf 9887797112474236461060) (lf 3506535) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 127005875314855) (lf 17047486560) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 136904835916005)) (node (node (lf 29139004465157) (lf 15301927012) (lf 29139004465157) (lf 29139004465157)) (lf 4228243495) (lf 123709085556881) (lf 974899)) (node (node (lf 102814874558611) (lf 98967589650476) (lf 102814874558611) (lf 102814874558611)) (lf 12282388647) (lf 136904298930389) (lf 3244303))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 15033172035) (lf 15235063971) (lf 15235063971)) (lf 140200551833775) (lf 7181475939)) (node (node (lf 1433735) (lf 3539315) (lf 1433735) (lf 1433735)) (lf 15637749927) (lf 128106595147973) (lf 7449960491)) (node (node (lf 117108525670533) (lf 13087473688) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 14430134419) (lf 8389615723)) (node (node (lf 103914386186389) (lf 102266661453876) (lf 103914386186389) (lf 103914386186389)) (lf 16711590057) (lf 6241869851) (lf 3522841))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 55528088969221) (lf 126457259802696) (lf 55528088969221) (lf 55528088969221)) (lf 565315) (lf 1603340847750348836)) (node (node (lf 11879587985) (lf 3539325) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 7315497029) (lf 68726792429645)) (node (node (lf 118209782145171) (lf 105563585773596) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912512144) (lf 990910679573217476) (lf 139104060407996)) (node (node (lf 6375858207) (lf 12886392896) (lf 6375858207) (lf 6375858207)) (lf 11585104751532957843482) (lf 68725987057741) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905424130181) (lf 123159530176596) (lf 125905424130181) (lf 125905424130181)) (lf 97926090784102505085681668) (lf 61029808136231)) (node (node (lf 12013756563) (lf 12885426183) (lf 12013756563) (lf 12013756563)) (lf 130303739125901) (lf 647239) (lf 140203773452463)) (node (node (lf 10268876937) (lf 12215189544) (lf 10268876937) (lf 10268876937)) (lf 6863008549520194945170) (lf 118761685926086) (lf 3350935)) (node (node (lf 35736342732817) (lf 13087752250) (lf 35736342732817) (lf 35736342732817)) (lf 103916399599773) (lf 123709890928845) (lf 3522861)))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773784) (lf 125357211287616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115691405495) (lf 1585320401457348640)) (node (node (lf 95117487743109) (lf 3309935) (lf 95117487743109) (lf 95117487743109)) (node (lf 6715398561535624495238) (lf 17047519332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217821735768159698950) (lf 136904835915945)) (node (node (lf 83418980732527781374738436) (lf 16912449543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 1728595) (lf 811091)) (node (node (lf 120409073901723) (lf 11543273516) (lf 120409073901723) (lf 120409073901723)) (lf 12953510069) (lf 136903762026649) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 15436636262) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 106993846205060452603936802)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 7969930299079227113608) (lf 7315742821)) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 26941055115281) (lf 51132995510293) (lf 8255135803)) (node (node (lf 6936696433977169445004) (lf 109963242962996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 16711688345) (lf 14698569883) (lf 3375389))) (node (node (node (lf 581639) (lf 3408215) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 14227767375) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 125909316706469)) (node (node (lf 1204243) (lf 10469212167) (lf 1204243) (lf 1204243)) (lf 102266259734699) (lf 7315496973) (lf 139104127590605)) (node (node (lf 1253401) (lf 10469629980) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 990910679573102740) (lf 2089150)) (node (node (lf 10671579287) (lf 1491023) (lf 10671579287) (lf 10671579287)) (lf 105015911276699) (lf 51132995575837) (lf 3424553))) (node (node (node (lf 84122371432581) (lf 3490145) (lf 84122371432581) (lf 84122371432581)) (node (lf 125906229436549) (lf 138552693194836) (lf 125906229436549) (lf 125906229436549)) (lf 125907840344261) (lf 13208364209366475784230)) (node (node (lf 15944596496403) (lf 1597575) (lf 15944596496403) (lf 15944596496403)) (lf 130303739076749) (lf 1695943) (lf 7449976913)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 169328347856916) (lf 118211594469526) (lf 3514795)) (node (node (lf 53330676293657) (lf 116560715481146) (lf 53330676293657) (lf 53330676293657)) (lf 106115557073053) (lf 123709890863261) (lf 3473717)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 17047224384) (lf 2617548835) (lf 2617548835)) (lf 140200686117047) (lf 123709823844560)) (node (node (lf 112711552966797) (lf 3441009) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 16913465468) (lf 26940786663433) (lf 26940786663433)) (lf 8486466157489704943750) (lf 128108474212521)) (node (node (lf 117108525670547) (lf 85772107743256) (lf 117108525670547) (lf 117108525670547)) (lf 12819226795) (lf 6107619411) (lf 1859795)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (lf 12953510057) (lf 136903761928345) (lf 3227925))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969251) (lf 16913031292) (lf 55528088969251) (lf 55528088969251)) (lf 1441187619047604256) (lf 1035953273856082082)) (node (node (lf 3288473609) (lf 3187075) (lf 3288473609) (lf 3288473609)) (lf 58827026571307) (lf 12175328519692063703106) (lf 59930565189677)) (node (node (lf 47830836387863) (lf 16644243480) (lf 47830836387863) (lf 47830836387863)) (lf 4362477609) (lf 12544200348022960848916) (lf 208915598884956)) (node (node (lf 8117414155484147122316) (lf 117659824472116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1116992775226982552) (lf 68725987057755) (lf 3522845))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (node (lf 99517413499043) (lf 15301640271) (lf 99517413499043) (lf 99517413499043)) (lf 1613893) (lf 1062977070778040484)) (node (node (lf 1812127763) (lf 11543085063) (lf 1812127763) (lf 1812127763)) (lf 11068532859376786292772) (lf 14832738501) (lf 138554371768524)) (node (node (lf 1261025489527685140) (lf 123155772080156) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550840499) (lf 65427317907479) (lf 3187075)) (node (node (lf 1318945) (lf 15033876576) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 105181121531399715726917660) (lf 3162411))) (node (node (node (lf 110512261177481) (lf 3391845) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526037914533249156) (lf 126458199326806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907571875973) (lf 128108608643271)) (node (node (lf 46731190509587) (lf 1695879) (lf 46731190509587) (lf 46731190509587)) (lf 8707709976289488437388) (lf 5436448841) (lf 202317522370608)) (node (node (lf 50029725442067) (lf 116559507521576) (lf 50029725442067) (lf 50029725442067)) (lf 12148170901) (lf 119311441764505) (lf 3227913)) (node (node (lf 88521357631641) (lf 126456320278586) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 139103053717661) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3342663) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 14227767363) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 123709555343520)) (node (node (lf 1187975) (lf 3539313) (lf 1187975) (lf 1187975)) (lf 1333091880732508168) (lf 1477224663142154248) (lf 1117020816129196200)) (node (node (lf 117108525703317) (lf 12215058456) (lf 117108525703317) (lf 117108525703317)) (lf 16040583343) (lf 14430150867) (lf 7986798679)) (node (node (lf 10478164982626875768844) (lf 16644407340) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 16711606441) (lf 1794139) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3227987) (lf 11074183301) (lf 11074183301)) (node (lf 24741763391493) (lf 116561655005256) (lf 24741763391493) (lf 24741763391493)) (lf 12953575601) (lf 1603340847750594628)) (node (node (lf 10805715085) (lf 3416479) (lf 10805715085) (lf 10805715085)) (lf 58827831894059) (lf 119860593524930) (lf 7315693613)) (node (node (lf 100615985504407) (lf 94568469331996) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 121510330785989) (lf 16980476124)) (node (node (lf 2080595991) (lf 16644472884) (lf 2080595991) (lf 2080595991)) (lf 67624193450027) (lf 68725718605853) (lf 3326241))) (node (node (node (lf 40133852209157) (lf 3277149) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119098552453) (lf 16913129596) (lf 95119098552453) (lf 95119098552453)) (lf 46734143692805) (lf 1892455)) (node (node (lf 10403094675) (lf 1490951) (lf 10403094675) (lf 10403094675)) (lf 103915460059301) (lf 14832738445) (lf 7449960551)) (node (node (lf 88520954929301) (lf 138548935098396) (lf 88520954929301) (lf 88520954929301)) (lf 12282388643) (lf 12618104419007622332438) (lf 3260675)) (node (node (lf 53328528793625) (lf 16912924796) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472891) (lf 123709890977949) (lf 3326251))) (node (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 125359358771296) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 1071984270166999238)) (node (node (lf 46731190542357) (lf 14362402902) (lf 46731190542357) (lf 46731190542357)) (lf 7449485359) (lf 5436416017) (lf 202317387923504)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058197) (lf 136903762043081) (lf 3244301)) (node (node (lf 88521223381137) (lf 12885450816) (lf 88521223381137) (lf 88521223381137)) (lf 9298023808194401697948) (lf 53332690034719) (lf 3326271))))) (node (node (node (node (node (lf 286739) (lf 3473729) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 116561118134336) (lf 123705863905425) (lf 123705863905425)) (lf 35738356244511) (lf 53332690051153)) (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (lf 56630687899719) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 15436144742) (lf 46731190509573) (lf 46731190509573)) (lf 7449468967) (lf 123709085524113) (lf 1007715)) (node (node (lf 120407060603027) (lf 12215222316) (lf 120407060603027) (lf 120407060603027)) (lf 12819292327) (lf 123709622493337) (lf 3260687))) (node (node (node (lf 2483101701) (lf 3490121) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 15033983072) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 6778806307)) (node (node (lf 1433759) (lf 3162487) (lf 1433759) (lf 1433759)) (lf 15637749925) (lf 128107132035271) (lf 7181459499)) (node (node (lf 117110136348821) (lf 109961363914776) (lf 117110136348821) (lf 117110136348821)) (lf 3288719401) (lf 14698569875) (lf 8389615707)) (node (node (lf 103914386186381) (lf 105565196386356) (lf 103914386186381) (lf 103914386186381)) (lf 16711590041) (lf 104576584825608357357961242) (lf 3195163))) (node (node (node (lf 73735) (lf 3490133) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 16644636744) (lf 29140078338053) (lf 29140078338053)) (lf 581699) (lf 128108474425541)) (node (node (lf 14027071633) (lf 3383707) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 5167947789) (lf 68726792429613)) (node (node (lf 6715326495144419672198) (lf 10469531676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864788446778294416) (lf 990910679573217428) (lf 139104060407996)) (node (node (lf 10805829787) (lf 1491011) (lf 10805829787) (lf 10805829787)) (lf 11585104749883086422042) (lf 53332555702301) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3375457) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517413499013) (lf 125358553464916) (lf 99517413499013) (lf 99517413499013)) (lf 97926681079912863791333380) (lf 65427854647335)) (node (node (lf 14161240211) (lf 12886007872) (lf 14161240211) (lf 14161240211)) (lf 130304007577765) (lf 778319) (lf 139654017630414)) (node (node (lf 14563877013) (lf 102265856147496) (lf 14563877013) (lf 14563877013)) (lf 1482805) (lf 118761685926038) (lf 3416479)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021037) (lf 139103322218709) (lf 3375413)))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624741008) (lf 126456722931776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405487) (lf 12986944728738600452128)) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 8486285992611741450374) (lf 16644882534) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 86321931657363) (lf 16912539772) (lf 86321931657363) (lf 86321931657363)) (lf 12819243183) (lf 5839167571) (lf 811059)) (node (node (lf 837756402579759250) (lf 13087637548) (lf 837756402579759250) (lf 837756402579759250)) (lf 12282405033) (lf 136904298930377) (lf 3358995))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 2031683) (lf 1351717) (lf 1351717)) (lf 1441187619047604256) (lf 15504023779)) (node (node (lf 1140957193) (lf 3277175) (lf 1140957193) (lf 1140957193)) (lf 1400875) (lf 8560262138234951729288) (lf 8389501035)) (node (node (lf 1237015) (lf 123155503644696) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 8117288054694580748428) (lf 12080242740) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 16711491737) (lf 120960977617050) (lf 3391773))) (node (node (node (lf 1122439) (lf 3424599) (lf 1122439) (lf 1122439)) (node (lf 95119098552483) (lf 14228774996) (lf 95119098552483) (lf 95119098552483)) (lf 1630403) (lf 130307766132933)) (node (node (lf 1543675923) (lf 10470088732) (lf 1543675923) (lf 1543675923)) (lf 102266259726498) (lf 14027432133) (lf 139104127590573)) (node (node (lf 18143619768341) (lf 13892812828) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 1761367) (lf 17114710206)) (node (node (lf 12819095707) (lf 1695926) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 68725718556701) (lf 3457321))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 92918464454789) (lf 92918464454789)) (node (lf 6641602578041397330052) (lf 17047388244) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 112713432342661) (lf 13208400238163494748198)) (node (node (lf 29138736029715) (lf 13422362631) (lf 29138736029715) (lf 29138736029715)) (lf 6936768500368374268044) (lf 1958095) (lf 7449747505)) (node (node (lf 32437673631771) (lf 109962437656616) (lf 32437673631771) (lf 32437673631771)) (lf 1387137825643986964) (lf 123709622509781) (lf 3547567)) (node (node (lf 53330676293649) (lf 117660227125306) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472877) (lf 139103322218653) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 13422362691) (lf 2885984291) (lf 2885984291)) (lf 140200686117039) (lf 1013430876934635680)) (node (node (lf 918820095555379332) (lf 3457393) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10920688686960707141640) (lf 2081016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1646665) (lf 136904835670185)) (node (node (lf 117110136283283) (lf 92369177608216) (lf 117110136283283) (lf 117110136283283)) (lf 16040452267) (lf 5839151123) (lf 1859763)) (node (node (lf 51129237020685) (lf 123156845821996) (lf 51129237020685) (lf 51129237020685)) (lf 12953510041) (lf 8265118743802991411352) (lf 3211543))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338083) (lf 2080835) (lf 29140078338083) (lf 29140078338083)) (lf 1441187619047604256) (lf 1876069)) (node (node (lf 5436088337) (lf 3219847) (lf 5436088337) (lf 5436088337)) (lf 32438613270563) (lf 1679555) (lf 68726792478765)) (node (node (lf 47830836371475) (lf 138548666662936) (lf 47830836371475) (lf 47830836371475)) (lf 3288670225) (lf 1531274456545656852) (lf 1711436586065690716)) (node (node (lf 8117414157133615890572) (lf 123157382692916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1116998272919339160) (lf 53332555816989) (lf 3178785))) (node (node (node (lf 1122313) (lf 3473755) (lf 1122313) (lf 1122313)) (node (lf 125905692565667) (lf 2031695) (lf 125905692565667) (lf 125905692565667)) (lf 46734412161093) (lf 1044961022799544484)) (node (node (lf 5570256915) (lf 11543830572) (lf 5570256915) (lf 5570256915)) (lf 11068532859376786292748) (lf 15906480325) (lf 130307430383788)) (node (node (lf 1261021641035644936) (lf 125354795368476) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170915) (lf 65426780905495) (lf 3195139)) (node (node (lf 18144022470681) (lf 15302312036) (lf 18144022470681) (lf 18144022470681)) (lf 855786745484361882) (lf 105181121517887267174711324) (lf 3195179))) (node (node (node (lf 6198790635083801870468) (lf 3424613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113757855876) (lf 16644751446) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125908377247941) (lf 131407277777095)) (node (node (lf 46732801122323) (lf 14227767303) (lf 46732801122323) (lf 46732801122323)) (lf 1433647) (lf 6510223437) (lf 1657385143260282928)) (node (node (lf 50031738724379) (lf 117659019165736) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995733) (lf 123709622509769) (lf 3293449)) (node (node (lf 106113677910173) (lf 16644522042) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 139103053652125) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3375433) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 14228676692) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 1013430876934635680)) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 1333091880732491784) (lf 1477224663142137864) (lf 1117020815994978472)) (node (node (lf 117108257235077) (lf 102264782405656) (lf 117108257235077) (lf 117108257235077)) (lf 8781505959783715651750) (lf 14698586323) (lf 205616661184598)) (node (node (lf 88521223397525) (lf 138550008840236) (lf 88521223397525) (lf 88521223397525)) (lf 16711606425) (lf 6376104027) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 55528357437477) (lf 117661166649416) (lf 55528357437477) (lf 55528357437477)) (lf 12953575585) (lf 1603340847750594596)) (node (node (lf 10805715081) (lf 3441021) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 1679437) (lf 8389501005)) (node (node (lf 118208171548823) (lf 98966515908636) (lf 118208171548823) (lf 118208171548823)) (lf 97318390276241) (lf 121510330785941) (lf 16980476092)) (node (node (lf 4228112411) (lf 138550545711156) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 53332555767885) (lf 3178789))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (node (lf 125905692598437) (lf 2080847) (lf 125905692598437) (lf 125905692598437)) (lf 55530236715013) (lf 61029808365607)) (node (node (lf 12013707411) (lf 1491079) (lf 12013707411) (lf 12013707411)) (lf 95119232770189) (lf 15906480269) (lf 7449960495)) (node (node (lf 10268893333) (lf 17046929436) (lf 10268893333) (lf 10268893333)) (lf 12282388627) (lf 12618104422856248573974) (lf 3285391)) (node (node (lf 53330676293663) (lf 2080950) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 139103053766869) (lf 3391789))) (node (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (node (lf 10846892702916925472774) (lf 126458870415456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 7822338331541218279556) (lf 1071984270166999206)) (node (node (lf 29138736029701) (lf 15033171975) (lf 29138736029701) (lf 29138736029701)) (lf 3154468903) (lf 6510223377) (lf 1007735)) (node (node (lf 87421711769747) (lf 16644374568) (lf 87421711769747) (lf 87421711769747)) (lf 12148056213) (lf 119311441666201) (lf 3326221)) (node (node (lf 123705863938201) (lf 13087801408) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401632412) (lf 53332690001951) (lf 3350935))))) (node (node (node (node (node (lf 548899) (lf 3506497) (lf 548899) (lf 548899)) (node (lf 123708011454609) (lf 117660629778496) (lf 123708011454609) (lf 123708011454609)) (lf 1432179870104141854) (lf 53332555735073)) (node (node (lf 9887797121271134789636) (lf 3359083) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 127005875298467) (lf 16644866148) (lf 127005875298467) (lf 127005875298467)) (lf 98530627489893313900199942) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 2031623) (lf 46732801187861) (lf 46732801187861)) (lf 7449600047) (lf 1008921229322191048) (lf 1007699)) (node (node (lf 120409073885339) (lf 102266124582956) (lf 120409073885339) (lf 120409073885339)) (lf 12819292311) (lf 136903762026697) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3539273) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 15301640259) (lf 12013854883) (lf 12013854883)) (lf 7084410014100092207262) (lf 7181492323)) (node (node (lf 1695903) (lf 3211639) (lf 1695903) (lf 1695903)) (lf 15637815465) (lf 128107668906121) (lf 109412288176133265261609002)) (node (node (lf 117110136283269) (lf 10201194520) (lf 117110136283269) (lf 117110136283269)) (lf 4362477615) (lf 8043744303020015894674) (lf 8389615675)) (node (node (lf 103914654638229) (lf 12080144436) (lf 103914654638229) (lf 103914654638229)) (lf 12953395353) (lf 14832853203) (lf 3277083))) (node (node (node (lf 188423) (lf 3539285) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 138551887888456) (lf 55528894341157) (lf 55528894341157)) (lf 680003) (lf 128108474425509)) (node (node (lf 14027202705) (lf 10200743943) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 7315628109) (lf 59930162339885)) (node (node (lf 7895918115861830975622) (lf 13087506460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 972894631594852500) (lf 2089198)) (node (node (lf 10805829783) (lf 1597622) (lf 10805829783) (lf 10805829783)) (lf 105016045559987) (lf 68725987057693) (lf 3326247))) (node (node (node (lf 79791760533807327459983364) (lf 3408225) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 126458065109076) (lf 125906229502117) (lf 125906229502117)) (lf 97926681115943859833552900) (lf 13208400242012121219142)) (node (node (lf 7748434236364146507923) (lf 1597447) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130304812916909) (lf 909391) (lf 131407076245678)) (node (node (lf 14563942553) (lf 105564391079976) (lf 14563942553) (lf 14563942553)) (lf 1387137825643986964) (lf 972895731106496662) (lf 3449251)) (node (node (lf 35736342700049) (lf 12482895930) (lf 35736342700049) (lf 35736342700049)) (lf 139100906021021) (lf 123709890928797) (lf 3391797)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 16644571200) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115691405471) (lf 1585320401457250336)) (node (node (lf 95118293049477) (lf 3375473) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707362447494) (lf 138553901154406) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7896134315035445444742) (lf 136904835899593)) (node (node (lf 117108257235091) (lf 2080775) (lf 117108257235091) (lf 117108257235091)) (lf 16040468655) (lf 6107603027) (lf 679987)) (node (node (lf 981871590655615122) (lf 109962706092076) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282405017) (lf 123709622395033) (lf 3490067))) (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 24741763391523) (lf 2031811) (lf 24741763391523) (lf 24741763391523)) (lf 175926223028272) (lf 15369789603)) (node (node (lf 2214731789) (lf 3342711) (lf 2214731789) (lf 2214731789)) (lf 25841543503907) (lf 8560262142083443753096) (lf 7315742765)) (node (node (lf 17044108140563) (lf 125354526933016) (lf 17044108140563) (lf 17044108140563)) (lf 4362477613) (lf 1531274456545771540) (lf 1711436586065690716)) (node (node (lf 8117414157133615939732) (lf 13893009460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864791196094234776) (lf 1810525) (lf 3440925))) (node (node (node (lf 1237127) (lf 3473751) (lf 1237127) (lf 1237127)) (node (lf 99517145063587) (lf 14362001487) (lf 99517145063587) (lf 99517145063587)) (lf 1728707) (lf 130307766132901)) (node (node (lf 1812111379) (lf 11274616839) (lf 1812111379) (lf 1812111379)) (lf 1417261) (lf 14832771277) (lf 130307497500845)) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 65427317907527) (lf 17114710206)) (node (node (lf 12819095703) (lf 14228570196) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 68725718491165) (lf 3506473))) (node (node (node (lf 110511187370117) (lf 3539297) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 125908377215173) (lf 13208400242012120989734)) (node (node (lf 46730922074131) (lf 13422878792) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486540) (lf 1712209) (lf 7315529777)) (node (node (lf 50029859676187) (lf 11274936360) (lf 50029859676187) (lf 50029859676187)) (lf 1387137825643986964) (lf 119311441764553) (lf 3178761)) (node (node (lf 87046200935750735069642768) (lf 123157785346106) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472861) (lf 139103053717709) (lf 3522869)))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 6644080675) (lf 13423370312) (lf 6644080675) (lf 6644080675)) (lf 140200686117023) (lf 123709823844512)) (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 1333091880732508196) (lf 17047715964) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1477224663142154308) (lf 1117020816129425576)) (node (node (lf 86321931657349) (lf 94568200896536) (lf 86321931657349) (lf 86321931657349)) (lf 12819226791) (lf 6107586579) (lf 1728691)) (node (node (lf 10478164982626875818004) (lf 125355869110316) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 16711688375) (lf 9150593986187843141784) (lf 3277079))) (node (node (node (lf 11074117765) (lf 3211601) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 2080963) (lf 55528894275619) (lf 55528894275619)) (lf 175926222913568) (lf 59930162520133)) (node (node (lf 5436219409) (lf 3375485) (lf 5436219409) (lf 5436219409)) (lf 58826892337187) (lf 1794253) (lf 8389501029)) (node (node (lf 10256777031044682629126) (lf 17046896664) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 4362477585) (lf 119311307530437) (lf 208915598770268)) (node (node (lf 2214846491) (lf 125356405981236) (lf 2214846491) (lf 2214846491)) (lf 1116998272785121432) (lf 68725718605909) (lf 3244321))) (node (node (node (lf 13745036271621) (lf 3195229) (lf 13745036271621) (lf 13745036271621)) (node (lf 125906229436579) (lf 2031823) (lf 125906229436579) (lf 125906229436579)) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 82814444134824463330082835) (lf 12080021511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 13758931085) (lf 138554371571884)) (node (node (lf 1261025489527685128) (lf 126454307012636) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 12618104422856248672326) (lf 3227907)) (node (node (lf 35736342749213) (lf 15436529766) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187757) (lf 123709890978005) (lf 3244331))) (node (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 117111747289221) (lf 131407277777063)) (node (node (lf 15944596496389) (lf 14228185172) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 6510223433) (lf 1657385143260282928)) (node (node (lf 50029859659795) (lf 123156577386536) (lf 50029859659795) (lf 50029859659795)) (lf 99517816152213) (lf 136904298930391) (lf 3178765)) (node (node (lf 123705863954589) (lf 138550948364346) (lf 123705863954589) (lf 123705863954589)) (lf 139100905906333) (lf 9298167940976811344076) (lf 3244351)))) (node (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 14362001475) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 1859683)) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 11342766245) (lf 114912455614661) (lf 7449976939)) (node (node (lf 117110136316053) (lf 105563317338136) (lf 117110136316053) (lf 117110136316053)) (lf 1450033) (lf 14295916691) (lf 16712016089)) (node (node (lf 103914654638235) (lf 17047060524) (lf 103914654638235) (lf 103914654638235)) (lf 12953493657) (lf 6241869907) (lf 3473689))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 29139809902597) (lf 123158724870216) (lf 29139809902597) (lf 29139809902597)) (lf 869299194305052832) (lf 1603336999258325028)) (node (node (lf 11879456905) (lf 3473789) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 5436448837) (lf 8389500973)) (node (node (lf 118209782161559) (lf 12215091228) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766673) (lf 117112149942421) (lf 16980345020)) (node (node (lf 4228112407) (lf 17047126068) (lf 4228112407) (lf 4228112407)) (lf 11585104751532957909034) (lf 68725987057749) (lf 3227941))) (node (node (node (lf 22541666230281) (lf 3244383) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517145063557) (lf 2080975) (lf 99517145063557) (lf 99517145063557)) (lf 55531042086981) (lf 65428391780423)) (node (node (lf 14161191059) (lf 12482723847) (lf 14161191059) (lf 14161191059)) (lf 130303739125925) (lf 8707854109071898083468) (lf 7449927727)) (node (node (lf 10805780631) (lf 94569274638376) (lf 10805780631) (lf 10805780631)) (lf 12550824099) (lf 103367511432038389123694614) (lf 3293443)) (node (node (lf 35736342732825) (lf 105565599039546) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 121510733455517) (lf 3440941))) (node (node (node (lf 24740957888517) (lf 3408231) (lf 24740957888517) (lf 24740957888517)) (node (lf 10847144907794593103878) (lf 16644833376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 8412634141899923931268) (lf 1044962122311188646)) (node (node (lf 46730922074117) (lf 15033491552) (lf 46730922074117) (lf 46730922074117)) (lf 4228243499) (lf 101553310987325458780586000) (lf 974947)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 136903762043033) (lf 3162383)) (node (node (lf 106113677893777) (lf 109964048269376) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808193998979228) (lf 12913153249393756454942) (lf 3375425))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x150a54cc32f085d 0x17143084a9b88de 0x7dc0544a9d89ea 0x22ec3f34a9f8402) (w 0x2a8e39387309543 0x1cf2552c7670fd1 0x179439d4aa787d2 0x1d5c455882c9553)) (q (w 0x109a555c0090966 0x12ea556c09d013e 0x20fa557c5d90bd2 0x10741fc4ab19176) (w 0x1db44044ab38826 0xda255ac42d1013 0x225c43b4ab78692 0x18f455dc7eb1573))) (q (q (w 0x243ac8756957b 0x2140b8877b0eaf 0x279420e89c88eb3 0x22d43c04abf8692) (w 0x2b0600480990eaa 0x18ca561c8b11005 0x5c1384ac58446 0x231443e4ac7801a)) (q (w 0x2b2e45d88b89593 0x10c43998acd9002 0x2b4645d8800959f 0x2b3a569cacd0861) (w 0xd241b54acf83d6 0x2b5e3b5884495ab 0xdac56ccaa51179 0xda256dc3490e6a)))) (q (q (q (w 0x91c1b44add8482 0x2b8611c836895bf 0x1e2604c87630f11 0x4941bf4ae39036) (w 0x1dfc459876e95cb 0x55a034c09900d2 0x22743884ae780aa 0x2ba610280a8913b)) (q (w 0x1512575c5cd0e65 0x1fb2576c10f0a3e 0x231445b4aef95ae 0x2bce209874a95e3) (w 0x1e6a57ac6a90e61 0x2be63f38af79176 0x1fba57dc51b0ac5 0x2bf61b587ef8eda))) (q (q (w 0x1c6257fc6a90e79 0x77c21b4b018a3a 0x2c1628f87189607 0x194a583c16b0781) (w 0x2b2c4484b098d22 0x2c3628d85669617 0x219a587c801086d 0x2c4e45c8b119176)) (q (w 0x201c435c86d10d5 0x2c5e5668436962b 0x1d2a58cc5e50a89 0x17cc39f4b1b8802) (w 0x2c7e2c18b18963b 0x1c62590c5e70a89 0x14dc32a4b238c5e 0x136436b4b258e26))))) (q (q (q (q (w 0x1e0445a882a964f 0x1b6c594c0990966 0x23144474b2b8dbe 0x2cbe1118718965b) (w 0x2a2a598c6830e41 0xfa439f4b338e8e 0x278c470801c966b 0x21d6458887493c7)) (q (w 0x147c0734b378fbe 0x2cee087801c9673 0x2cf647b8a4d0151 0x11bc32887130a85) (w 0xeb41d38a0e967f 0x287650e801c9683 0x1f525a1c6cd0e85 0x2a8440047d5916a))) (q (q (w 0xd9e2168367168b 0x21ca5a3c6cd0e79 0x2c4441f4ad195a2 0x22c43ef4b118c22) (w 0x22ec3ee4b498fd2 0x1e925a5c8010fbb 0x2d363ca87a5916a 0x2d3e3b288670c21)) (q (w 0x151a5a8c50d0a61 0x2cee389862f1676 0x1b345a9c3ed0e79 0x2d5e3b3886896ab) (w 0x1d2a5acc51d0a89 0x2cdc3214b5b8822 0x21ca59bc6c505ae 0x2d7e4488b5d9176)))) (q (q (q (w 0x22fc3f0c8970fc1 0x1ece3b687b296c3 0x28325b1c7690fd5 0x7240544b658cfa) (w 0x225c4214b67861a 0x103c0544b6990ee 0x1dac3f68370881f 0x2db62988b6b908a)) (q (w 0x2dbe1b68abb0c7d 0x22fa5b8c46f0ca9 0x2d843984b73912e 0x1c1c3994b6185ae) (w 0x1cca5bbc53316eb 0x2dee2e68b798e4e 0x2b4621b8ad10c85 0x2c3a5bec48d0acd))) (q (q (w 0x222440c47658eca 0x1d963b287e69033 0x1d2c54147e786e2 0x2dfe3668916961f) (w 0x2e0626a84d30e75 0x19525c1c5af0e75 0x2d141b84b858c5a 0x1eb645d87ac970f)) (q (w 0xdfa5c4c6cd0ca5 0x2e361f98b8b84a6 0xdc25c7c62d0ca1 0x2e4643b87690fd6) (w 0xc4c0544b938c7e 0x2e5e577836e972b 0x14c25ccc5870e41 0x2cb443e4b9b95de)))))) (q (q (q (q (q (w 0x2cb61f7873e90fb 0x10ca5cec5010c39 0xfd439f4b9f8802 0x1cfa5d1c5ed1743) (w 0x1a8415f4ba58bda 0x5a25d3c2d105ae 0x1cfa5d4c5890236 0x2eb62f98bab87ce)) (q (w 0x2a525d7c5af0e7d 0xce40544bb18e96 0xf4c0e48b949767 0x2ed60e28b95879e) (w 0x20ca207c40d081d 0x146c2a247638ec6 0xb141e94bb78be6 0x107c21080a89773))) (q (q (w 0x2ef61a4836e9777 0x2c3e0fc81c9161d 0xf323d8c76b0f61 0xf741e74bbf8832) (w 0x20ae41584b29783 0x2efa5e1c46f0ca1 0x106c1e74bbf8586 0x2f165df80a902fe)) (q (w 0xf325e3c7090e65 0x21145bb4bc9858a 0x1fb43b3876b117a 0x22c4420476b8fd2) (w 0x2a1a422c8bd1083 0xda25bbc9bb0482 0x2f3631f8bcb9576 0x14c25e7c7050e12)))) (q (q (q (w 0x2f46080836b0e1e 0x82e105809d041d 0x1ba418d83150799 0x2f4e0e6818c841f) (w 0x1bea5eac8b11179 0x1d525ebc33709fa 0x188431e4bd9916a 0x1d4c41484b297b7)) (q (w 0x2f7608e85469053 0x1fc25efc51d0a85 0x8b41b44af195e2 0x2f8e290856297c3) (w 0x2f96131847b0ca9 0x19525f3c51b0e31 0x2fa6316846f0d0a 0x1e425f5c51d0a91))) (q (q (w 0x2408587511166 0x1e1444487f88f23 0x13fa3fcc0990812 0x1ed441a81ef00ca) (w 0xc0c04c877f0ea6 0x1d4e05a8297053a 0x9be137800f04e9 0x9d61ac840b079d)) (q (w 0xdc2424c8c51091 0x160c2a54bed8202 0x17745f54bef8bca 0x7ac58b873097d7) (w 0x18f4382873097e3 0x21ce43988b917e7 0x2fd63988acd085d 0x9044cc868b12bd))))) (q (q (q (q (w 0x18ec3218621048e 0x1234342867e97ef 0x13dc24d4bf98c5a 0x2ba60fc8ae897f7) (w 0x2cc25fec34915c1 0x1c1431e4bff8afe 0x21dc601c7351803 0x1fac3b38769117a)) (q (w 0x2b0c3ce47678fd2 0x301e2398654980b 0x1e82557caaf0e75 0x24c1794c0990da) (w 0x12cc3ae882e9817 0xa72417c85b0ebb 0x11d432b423b8476 0x303e0808530981b))) (q (q (w 0x562608c6870ca5 0x1a3c3904c1380ca 0x305e0f08c12982b 0x2d4260cc4590a69) (w 0xccc21b4c1b88b2 0x18fc3858530983b 0x188435d863c983f 0x308e3108a909843)) (q (w 0x190a612c1eb02a5 0x308c31e4c2788b2 0x2d743e44c238d12 0x20fa615c6431853) (w 0x225c3cf483f95ee 0xa740ac8af78f9a 0x10c2616c33300ca 0x20b42594c2f83be)))) (q (q (q (w 0x30c627b8610905b 0x1f2a619cac31041 0x30d621a8ac39586 0x195a61bc0fb182d) (w 0x99c1bf4c3989ae 0x1f2e45887ca9877 0x277261ecac30539 0x22cc3bf4c3f8722)) (q (w 0x1f3241ac099106a 0x24c17847698ed2 0x310e34487209883 0x562622c1eb1505) (w 0x2a8440f4c4795f2 0x1e063c080989893 0x1e723b6c76d0f45 0x1adc39847a39162))) (q (q (w 0x22c44348c309897 0x2dcc43b479d8f3a 0x2dce0f0861090ef 0x2a2626c6b70c75) (w 0x1bea627c33f0676 0x314e3988c519616 0x1cd462ac8450a5d 0x1f365b187cc98af)) (q (w 0x4b42b54b6397da 0x316e387852e98b3 0x13dc24e4c5d86da 0x1c1c2974c5f80ca) (w 0x318e2df852e98c3 0x319631386291555 0x18ea633c6db1555 0x143422c853116d2))))))) (q (q (q (q (q (q (w 0x21de43b863c98d3 0x31ae384870d0e6a 0x562636c6b70e6d 0x177c25d4c6f81f2) (w 0x1c5c1bf4c718be2 0x297c6384c738a8e 0xb241ea4c71946e 0x179c2c0854a98eb)) (q (w 0x31e62ee85ac98ef 0x1e8443687ed06d5 0x31be63780f90f43 0x21ca3d0c7a102b1) (w 0x301421b48739176 0x9dc1c44c7b82ae 0x31fe120829c98fb 0x32061a983dd06fd))) (q (q (w 0x151a641c1010f41 0x20cc2594c858a36 0x152c28d85969067 0x32262f98c878a92) (w 0xdac645caef0a5d 0x323e2bb8564991b 0x213245ccb4f1171 0x212440e484d96ae)) (q (w 0x2d5e1c08748969f 0x1dca648c6310e31 0x22ac40747739156 0x22cc3a88008901f) (w 0x2340fd81b48ea3 0x144c2fc85569927 0x325e162822a992b 0x326612682c505d9)))) (q (q (q (w 0x1d2a64dc12d0ac9 0x2f543994c9d883a 0x238405447e98fd2 0x1fa63f4836a97ab) (w 0x327e38187011919 0x1bea650c8bd0e65 0x14342ad4ca389ee 0x329e35f8736994b)) (q (w 0x186a654c0e906d5 0x10940544cab8a0a 0x41c4894cad8846 0x91c11c8978995f) (w 0x31ac3b383689963 0x32d62d385629967 0x14ca65bc50d0a5d 0x2e1265cc45301d2))) (q (q (w 0x1f3414b4b8584ba 0x112c2404cbb86da 0x32f604681aa8903 0x265a65fc5a9079d) (w 0x22243c24cc18482 0x330e414880c8f0b 0x33162088a5f081d 0x12ea663c48d0ad1)) (q (w 0x15a2475c8eb11e6 0x1b6437c48f3827a 0x332e08387e89993 0x1ed2666c25d0cb1) (w 0x1a023dac77f1166 0x1ed404c4ccf8db2 0x334636c86f08f6b 0x334e25987630f75))))) (q (q (q (q (w 0x1be466ac6d90e9d 0x3366113871899af 0x2f161f183591789 0x336e48a8241125d) (w 0x15a25eac9e917a9 0x31543994cdd827e 0x13c028838898ab 0x136426d82ee99bf)) (q (w 0x316e62d836a89b7 0x267a0e8c13b03a1 0x231444e4ce195e6 0x338e0c183ce913b) (w 0x8aa672c70d0c79 0x30c5b34ce78c5e 0x1fc646287f096cf 0x1f1a674c3c10fca))) (q (q (w 0x190a3b1c4b30ec6 0x58c0644ceb9572 0x1d563aa800899db 0xd341a5823f0ead) (w 0x332e2e68cca99df 0x1e560048bd90f29 0x1cca3c2c7850131 0x18843344bd998c2)) (q (w 0xc5618a82c899e3 0x124203bc04d00ed 0x11342474491889a 0x124e2268492891f) (w 0x2b12319c4510c65 0x13b43744ac588a2 0x1b9627686e48dd3 0x149a23fc44b08fd)))) (q (q (q (w 0x1441454527889e 0x1b9e27686e68517 0xa3a146c0510519 0x13c0a2428f80a2) (w 0x5260278148828b 0x141a0a3c04f028d 0x13a4284450789d2 0x1e6026807889d3)) (q (w 0x11f203ac04d00e9 0x10743a7447d8896 0x4de02381368a13 0x121a27fc4e109fd) (w 0x12c24444878096 0x122e025848a8913 0x118a033c04500cd 0x110c23344638886))) (q (q (w 0x17fe27285fe88cf 0x1b82300c4e50c01 0x110c23246e189ce 0x18ae224862a88cb) (w 0x9f228cc4470a31 0x12413f427d8092 0x1d3e1aa8b8c84ff 0x31e25c6c359177d)) (q (w 0x11445574bbf8a3a 0x31e6212874a955f 0x2cea034c04500d1 0x29c5da4b3b88a2) (w 0x83e276820e814f 0x1d4a5dac44918c9 0x1d84004475389c2 0x1d6e3ad80088ec3)))))) (q (q (q (q (q (w 0x262004c75f0011 0x1dfc04c475f8f06 0x2663c380988eff 0x35a05cc78b0171) (w 0x1e3406b47838f1e 0x12ce41884b281af 0x169228cc83b0a31 0x21542d2478790a6)) (q (w 0x18ae438862a8b4b 0x1c42353c8870d4d 0x2284388478b913e 0x1c4645187108f1b) (w 0x1c723c7c8a70e39 0x229438e4831915a 0x214e457871c9077 0x35a38ec8a90e39))) (q (q (w 0x23143c340d7918a 0x1a9e46286a68f0f 0x2202411c8971045 0x225c44a4855912e) (w 0x2e644b80b890e3 0x1e0a412c86d1049 0x22ec3f9478390da 0x1e2e45d878a8fe7)) (q (w 0x1e32410c8b11041 0x202c3f1478d9162 0x1f4640587d08fc7 0x1dfa3e9c8b30fa5) (w 0x22cc41d477f9166 0x1de645a87789017 0x1d5241dc8b510ad 0x22d44154755916a)))) (q (q (q (w 0x205e45588169057 0x1efa3c9c8ab0f25 0x22ac3e147bf9156 0x146645585188f87) (w 0x1c72315c8ab0c55 0x22243ad471d9156 0x1dd643187748eb7 0x22408c8631021)) (q (w 0x218c04c400990c6 0x12ce43184b28133 0x1ea23bec7fd0ef9 0x1ff43dd47a98ffa) (w 0x1f1e3fe87c68f77 0x1fea3edc7fd0fb5 0x1ff43b047fb8ffa 0x1146228801c8ec3))) (q (q (w 0x72225c44b0039 0x113c00e44b5896a 0x1106220801c889f 0x72226c44d0039) (w 0x239c00e44b98972 0x215e50c801c8ffb 0x72431ca170039 0x25ac00e486d931a)) (q (w 0x221e51b801c9103 0x72444ca290039 0x28ac00e4895928e 0x227e510801c912f) (w 0x72450c9a90039 0x271c00e48a393fa 0x229e517801c914b 0x72454c9230039))))) (q (q (q (q (w 0x289400e48ab9466 0x6600c84ba803b 0x12ea008c0110975 0x1114243401b8036) (w 0x12262228488890f 0x121a222c4450915 0x138c244448789c6 0x111627184448913)) (q (w 0x123a245c4eb0921 0x13ac249448f89d6 0x110647484408923 0x1ff2226c0530899) (w 0x23c442b44938086 0x13ae47788628977 0x22023fec8d510d9 0x2444443485791a2))) (q (q (w 0x21b6481888890c7 0x225a440c8cd1129 0x23ec44f4887920a 0x225647b8a1c9113) (w 0x228a44bc8d91141 0x2374452489f91ca 0x228e48488a69143 0x22aa452c8c91151)) (q (w 0x23fc00e48a7921a 0x29e05080a6803b 0x92a3a9c1b90ea5 0x1d5c3de882d0d86) (w 0x112c2a447bd8ea2 0x22ae00c88949153 0x22b649c824112a9 0x20b2457c7170a91)))) (q (q (q (w 0x1cc42dd85cf0e46 0x5fc1e848b18e6e 0x25e2459c40f0152 0xcfc45948b58d6e) (w 0xf3219dc3d70676 0xf4245dc359083a 0x152220dc17f0836 0x1522462c4d909aa)) (q (w 0x231426d82ef09ae 0xd2c1a687569193 0xb8c16f8040919b 0xd841af84b885bf) (w 0xd6420e83d485c7 0xfc36982f291ab 0x1ab459448e788f6 0x23417648f7864e))) (q (q (w 0x3840a448fb87c6 0x8f414e41498396 0x248e6028158920b 0x11f24a3c065086e) (w 0x1954329896b89aa 0x18f24c6c6830c5a 0xcbc37d49a98d52 0x27f611e8c20938f)) (q (w 0x305434489d513ae 0x56403289c90e42 0x1e8c4008b5d01f6 0xca40ef84371006) (w 0x138c5718444942f 0x28763e588929433 0xcb437d4a218df6 0x28a611e8bda944b)))))))) (q (q (q (q (q (q (q (w 0x28ae00d80191145 0x26fa517cb351385 0x170465b4a339636 0x16342bd89d313a2) (w 0x1e8c0ac80651392 0x10dc40088031562 0x28de07d832903be 0x2fea455c01b1155)) (q (w 0x644404ae380ca 0x644f148818036 0x12342554c658036 0x17043ce8c3699e7) (w 0xca42174cf583c2 0x1274295861099ef 0x7ac03284f71826 0x243ec82bc99f3))) (q (q (w 0x33f627a8b2899f7 0x1e7a67fc3f70e7d 0x30cc24e4d019046 0x34162bd87209a07) (w 0x1aec6134d078d12 0x342e199842e9a13 0x2b82686c10106d5 0x33dc687c8011542)) (q (w 0x228a689c9171a23 0x209a68ac1210222 0x4444f4d178fa2 0x225a68cc01b0032) (w 0x346e00d80190022 0x1bda68ec5770c2d 0x1f416b4d1f8dc2 0x1d2c4cf407d8656)))) (q (q (q (w 0x348e032829c9a43 0x349602f81e902b1 0x1cea515c0111455 0x10045d84d278d52) (w 0x34a6344867c9763 0x307a632c01118c9 0x114c62f4d2b88b2 0x34be2bd8c149a5b)) (q (w 0x19b2698c2770531 0x20844494d338c42 0x114c24184969a6b 0x1aa436c86510cf6) (w 0x208c43886fb0df2 0x13bc30c4d378c5a 0x34ee1c889189a73 0x1b643794d3d9236))) (q (q (w 0x1fbc3a4889b1a7f 0x245c6898bfd0802 0x24dc39d86a90d9a 0x34fa689c3330692) (w 0x1cec3a48d418d52 0x20042178401126e 0x2adc3f58aa110e2 0x344e1998d1319b6)) (q (w 0x350e2d885bd1065 0x247a6a2c4590c7d 0x246c69e8d13072e 0xc643744d13923a) (w 0x3526229863e9a8f 0x351e33d8d470cfd 0x200c41087a319f1 0x194a67cc80710d6))))) (q (q (q (q (w 0x27fa6a5c62d0d06 0x17042974d4d80ca 0x21ac44c4d4f81f6 0x354e42487989aa3) (w 0x35564008ab11a9d 0x22826abc4371282 0x273400d80110032 0x24fc51b8a16939b)) (q (w 0x1cfc1f983f5130a 0x77c4a94a179342 0x10ba6acc1eb146f 0x1b643a34a339466) (w 0xccc6aec6f31ab7 0x1cec354880510e2 0x28ce1c88a33137e 0x346a6afc23d0c79))) (q (q (w 0x346e36589af935e 0x344c1998a33142d 0x10dc0ef8940942f 0x28be51789a09467) (w 0x26926b0ca170722 0x285c5178d61072e 0x1e6c5588c18942f 0x35865ae881e945f)) (q (w 0x3ec2e08a2f186d 0x20046228436945f 0x1f9a622cad51542 0x35964c38d638472) (w 0x359e33388550fd5 0x205c466848706da 0x7ac1fb8d56902f 0x35a63b28ad49aaf)))) (q (q (q (w 0x35946b5c6cd0e75 0x8e46914d6d9ad2 0x15dc4ca8a3f1adf 0x20a6b8cd2f0e42) (w 0x35ce607802d098a 0x35d611c82d70ef2 0x28e44c787810a1a 0x1d5a6bbc8ed147a)) (q (w 0x264c4c58d798262 0x8e4118823f0ebe 0x1bec14e804909c2 0x35dc032829b02aa) (w 0x163430b4d778202 0x35d43c04d7b94de 0x163447e8a51132a 0x35dc6bd850d0e42))) (q (q (w 0x1aa43668d711aeb 0x200421784030e76 0x2b5c3b487e110e2 0x1fb43f58aa11812) (w 0x35c6199810115aa 0x2fb46bdc7cd0539 0x33fc6bec9870472 0x1c842c689e500ca)) (q (w 0x77c6b889ef1282 0x35b40f581d903ce 0x1f9a6b6c3330202 0x35c66b489f10482) (w 0x35fe4ae8d3f0e91 0x29ec51f806518fd 0x35d439085770af6 0x1cec3548d7f07ee)))))) (q (q (q (q (q (w 0x10bc20084030e7e 0x1da43f088711002 0x1fac5508c0915ae 0xccc0808ad50fda) (w 0x1fac55c8c269aeb 0x16345f686bb13ca 0x90467f8721130e 0x35d44f789f11282)) (q (w 0x7ac0ec81e703be 0xccc0808d6d1ae2 0x1d2468e8c449adb 0x1bcc6bb86d9188b) (w 0x100c39d86a90d9a 0x21c4400842f0802 0x302456b87690fc2 0x2a840ec81e703be))) (q (q (w 0x2b546b487ed0fd6 0x35d634783330202 0x33fc4a081df128d 0x35d44f280651afa) (w 0x251e19981010d1e 0x2b5c6048c451aed 0x10043f087690fda 0x2a84400842f0806)) (q (w 0xccc35486f30db2 0x40456a87eb10e2 0x1d241208c22988b 0x1140aa4c239666) (w 0x308c6224d75808e 0x35fc37983f70db2 0x100439f873b0d52 0x2ae44388801085e)))) (q (q (q (w 0x40456a87eb1542 0x13143a94c238666 0xb5c5fb86fb085e 0x1f8455c88711002) (w 0x1aec3f58aa10ed2 0x90467f898717da 0x308c46f89f11282 0x7ac0ec81e703be)) (q (w 0xccc6b689471ae2 0x2b5c60749478202 0x8e46604c238fda 0x22060088880988b) (w 0x304a660c50d1a9d 0x281a6b6cbed15f2 0x16342bd8a091982 0x2b5c55c8d2b13fe))) (q (q (w 0x1c8468687ed0fd6 0x282c4a183490482 0x1cfc1fb83ed13be 0x18f2660c1011ad6) (w 0x28343108d719a4e 0x31fc03289ff0d12 0x1a245064d778482 0x18f4613862113fe)) (q (w 0x34343f58ab91a4e 0x277c50583490482 0x33046b5873f07da 0x280e5018d189983) (w 0x34664ff83971391 0x26246bec3971309 0x1194407877a9aff 0x303c6b9802d098a))))) (q (q (q (q (w 0x281c504850d1a4a 0x64c3908d2f0b1a 0x18d4080836507f2 0x2fb43f68ad71812) (w 0x360668c8d7f0472 0x14440b8812f0f05 0x20b441987570f12 0xd2415a82b10572)) (q (w 0x166c4e08d838202 0x273403e808100fe 0x271446d89cb127e 0x348c6c083ef072e) (w 0x1da43f082d705a6 0x1cfc5f687ed0fd6 0xcb411c86a90d96 0xe226c0c73b1afe))) (q (q (w 0x9dc5b24d85825a 0x32ec36c861f0c42 0x282c35d86f30c7a 0x274a5b2c32d0472) (w 0x12bc6a78d878b1a 0x15427784530e16 0x31fc37d86430c7a 0xe5c49f89d50d76)) (q (w 0x3626196823907de 0x36244ef834916c9 0x21c46918d190e7e 0x1fac56b87691572) (w 0xcb46c08bed0fda 0x2d960808d7f0472 0x1984395850f0e21 0x1bcc0408d830cba)))) (q (q (q (w 0x1241a482d705a6 0x1cfc1f789491a4e 0x2854521805900be 0xa744c789ff1472) (w 0x1da43f088711a46 0x32ec3f687eb0fde 0x32ee08083491a1a 0x348c3e48aa106e1)) (q (w 0x1a3c0808cbb13ca 0x35fa65dcb650d06 0x35fa65dccbb0472 0x330465d8d7f865a) (w 0x35de6bb8a0a9977 0x1c2c6c185b90a5d 0x190c31e82d308be 0x28e450a89490d76))) (q (q (w 0x2b5c0808a41131e 0x275461089d69b03 0x18f45134d89930a 0x1a241cb8d889b17) (w 0x35dc39f83ef1b02 0x16414b80491a46 0x35de622829d00be 0x3606344862113e5)) (q (w 0x261c4f286bb0c7a 0x2d946918d7713e2 0x2ae43f087690fda 0x32ec62283710fd6) (w 0x344c08089471982 0x344c4a38cc11afe 0xae44148776928f 0x2d9616b82d30106))))))) (q (q (q (q (q (q (w 0xb4c040807f1b05 0x1f843f6807d05ae 0x32ee11c8bed0fd6 0x2b5c1b6870f181d) (w 0x18fc43d88790fde 0x251e4a38a169983 0x253c07c81df1ad1 0x29b250bc73f07ee)) (q (w 0x201421784010e96 0x2a845fe4d138ed2 0x7ac21b8d779002 0x348c51d858d14c6) (w 0x285c4c882391a26 0x100466a4d138666 0x1aa46bfc42f0de6 0x1f2c39d88051126))) (q (q (w 0x28ec6918a6d0ed2 0x264411c8d13182a 0x1d4a689c333142e 0x10bc26281eb03be) (w 0xb5c32186fb086e 0x1f8455c88711002 0x2b843f58aa10ed2 0x8e46898a650d76)) (q (w 0x23d41998a171322 0x22aa3a9c9b10692 0x2d141b448ab8022 0x27ac3a98928942f) (w 0x1d4c1cb8a048ea7 0x1d4e4a389cf0722 0x251e052809d0685 0x1942689c0651489)))) (q (q (q (w 0x2a526c1c46b0d0a 0x21c439d86a91aba 0xccc0ef8437100a 0xfa41fa8959141e) (w 0x14ba1f4c9330e7e 0x18f26c4c50f0b62 0x2a526c6c6ab0c46 0x36464ec8d8f95e6)) (q (w 0x2a844008bb1085d 0x3644507833315aa 0x24cc53489bb0202 0x36561fb89589b27) (w 0x1d4c4fa83e91b25 0x1d4e3e1827e87d3 0x2a5a6c9c3491a19 0x163460a4d9795e6))) (q (q (w 0x10043a58a969b33 0x2a84400842f1b37 0x365c508833315aa 0x24d453589bd0202) (w 0x66a6cbc9db13ee 0x1d660cb8a9d0eb2 0xccc0f58cf9086d 0x276c1c88d96953b)) (q (w 0x257a1f4c3e91526 0x24e439f832f07ee 0x14340f58d4f1ad2 0x15ec2c6897512ee) (w 0x40456a87ed15ae 0x10c458d898099f3 0x2b54550880103d6 0x92460f4d978202))))) (q (q (q (q (w 0xc9c2028069004e 0x35a46418431066e 0x1fb456b834903d6 0x2a8440087eb1572) (w 0x33426cec10115aa 0x32b439d87490d52 0x187427785051302 0x30544bc8d9d12ee)) (q (w 0x25bc468849519f2 0x2b543f5887112e2 0x3346080839712ce 0x1b344af832f1afd) (w 0x25e44c0873b0d52 0x25d4286853108b2 0x25dc30b896d0aee 0x1fb456b8cd11b2e))) (q (q (w 0x2a8440087eb10e2 0x4041cb896715aa 0x6c00c885699a3 0x334448a4cf98022) (w 0x1ae44164cd192e6 0x36761c889609b2f 0x333a668c96519a2 0x25c467c4ccf84ee)) (q (w 0x25f4668896292e3 0x20aa1f4c3e912fe 0x33466c6864308be 0x33e622384491139) (w 0x14bc29884c108c9 0x1e0440687550a22 0x1e5409b4d9f8efe 0x368628685110f2b)))) (q (q (q (w 0x368e287859d0a5d 0x36960ec81c102a5 0x10ba6d3cb431515 0x10c26d4c3230806) (w 0x14c26d5c1d9080a 0x1e1a6d6c4470886 0x143c0ba85b91b46 0x1d7442d85d28f0f)) (q (w 0x14bc26085309b5f 0x164019829c9b63 0x1384272860e9b67 0xa5c31c86f29b6b) (w 0x36de1928303060e 0x36e622784510e31 0x36ee27084e70df1 0x36f61bf83510769))) (q (q (w 0x36fe023804502ad 0x1d5c3c086dd1059 0x9414d4dc18eaa 0x36c46d74dc3852e) (w 0x371e0f284309b8b 0x5626e4c22d052d 0x31f26e5c05f03ce 0x8cc31e4c7d8802)) (q (w 0x373e466882c9b9b 0x374619683331311 0x35726e9c4010e91 0x15d430b4d5d90e2) (w 0xcae195829c9bab 0x244a6ebcb1b19ed 0x29344554dd987ee 0x2936407875e9157)))))) (q (q (q (q (q (w 0x229a6edc1eb0861 0x296c00d80110032 0xc1441a84fe94b7 0x14c241ac6f30df6) (w 0x20cc3b0851101de 0x18e635c86ab0c72 0x363466886b91055 0x1b7636e86f299a3)) (q (w 0xa6a6eec27f0535 0x20ca109c29d0426 0x1c1c394872b1b62 0x164121829c9bbf) (w 0x378e31786569bc3 0x8ea6f2c1e70ebd 0x148438c423b80b2 0x37a6366895e9bcf))) (q (q (w 0x294c51389011651 0x35d46d68b289bd7 0x18b434286529bdb 0x37363128dcc9bdf) (w 0x1cba6f8cdb308c9 0x17426f9c5c90d7a 0x79c21b482f905e 0x1d526fbc3311beb)) (q (w 0x37ee3c08df98462 0x1e0407680fd1bf1 0x36ac6fb8ad506d2 0xd2440487ef1b52) (w 0x37fe03284649bfb 0x17240ec83071651 0x10dc21787230e4a 0x38066fb87310e6e)))) (q (q (q (w 0x380e31882870cf9 0x189641686250ead 0x38161e281bd077d 0x228236ec3250db9) (w 0xf02703c35706aa 0xbec14b41b7836e 0x6dc2184e09860a 0x188c6af41b7880a)) (q (w 0x383628885309c17 0x38061998e010de5 0x14b2707c32917e1 0x1c62708c8bd1082) (w 0x2fc2709c52506ae 0x1cca70ac7270666 0x1c9c0f58333162e 0x2b3e2df8ace9c2f))) (q (q (w 0x38664d586891371 0x1cbc24e88211179 0x19422c85bf09ee 0x16fc70b4e1b8d6e) (w 0x13f427a8b2a9c2f 0x65a595c6fb0de6 0x2c0a0eac16d03aa 0x34d424d4b038666)) (q (w 0x387627084e31b76 0x4461f8811106fd 0x2df60a1852316f9 0x387e49f81211141) (w 0x8746a5896b0ca9 0x19ec371828b001e 0x314a4b5c62d0cfe 0x25aa710c6bf065a))))) (q (q (q (q (w 0x3844399496b8d06 0x304a708c50f0b6e 0x1c82711c0fb03be 0xc641454e258aee) (w 0x389e33f867b0517 0x2de2714c6c51abd 0x38b66c98e2b95b2 0x14d46c484551651)) (q (w 0x385635b8e149c5f 0x38c63988ad906d1 0x1bc2719c6b70482 0x1cc271ac7311616) (w 0x199a71bcab9117e 0x31b44f84e398db2 0x2794400868f1596 0x16fc1998a9d086e))) (q (q (w 0x1e8c4344c6d83d6 0x31b663689ea9c77 0x370271ec3911381 0x13ec098813304f2) (w 0x19b4333845b08aa 0x221424c849b194a 0x1214032882710a2 0x200445e8e0088ab)) (q (w 0x1fac5508aa510e2 0x380635b824117da 0x1d8271fcd3918a5 0x84c0aa823f0262) (w 0x1943e8876d1a46 0x155c09985fe9c83 0x21747208851194a 0x1434080882b1066)))) (q (q (q (w 0x1ccc4228cb69c83 0x1af43568e410b6e 0x27b438d84851c7e 0x279c4f088df1a3a) (w 0x1bca422c10113de 0xccc4224e3f9616 0x347422a89ec908b 0x1c143928d0d0fde)) (q (w 0x27cc42287090dfa 0x27c4347868313ca 0x27bc71e89a31c02 0x279c4f088df18da) (w 0x22fc39b484593d6 0x358424e4c6d9572 0x386c22c87050c76 0x386e27b80650d6e))) (q (q (w 0x20ca58bcb170e6d 0x1c4c2a34e418e4a 0x391623786551c87 0x391e09981311581) (w 0x39261ad835d0895 0x392e28985151555 0x562705c6b31c15 0x185a726c05901ee)) (q (w 0xf423f4e4f8bae 0x394e0e381449ca3 0x2c4627b8b111831 0x1a445238cf512fd) (w 0x54a60cca810d1e 0x319a64dcc091936 0x19b6336866704f2 0x20543aa823319a1))))))))) (q (q (q (q (q (q (q (q (w 0x118422f866d090e 0x1aac555466d8c42 0x18ec12182330d72 0x220c43c866d0c7e) (w 0x14442868a771936 0x242c28587010a1e 0x19b63108a591462 0x20241cb8b031421)) (q (w 0x2a3c3368d4f108e 0x3ec5178a470d12 0x276c38f8a8103c2 0x291a336cc191512) (w 0x19b44bf86951622 0x78407d8c191512 0x3302336ca810b82 0x8cc31c4a2f8482))) (q (q (w 0xe444ed4b118c76 0x28bc660c9bd1833 0x2fb267ac62101f6 0x1de43c04e559576) (w 0x65c0cd81bd010a 0x54c0df8dec810b 0x9ec35d80850b72 0x363431e842d00be)) (q (w 0x2ae44018c7f052e 0x30243d88ad70ed2 0x2fb43f687eb154a 0x284412081df0666) (w 0x242c1c88397137a 0x118431080fb14b2 0x26f20deccf508be 0x74c30b4cf58742)))) (q (q (q (w 0x6f60de89da9caf 0x1c2c5cdcb9b06d9 0x28be1208a2f0e1a 0x30247118cf51421) (w 0x1c2c1218b1099eb 0x14d42988d2b0b72 0x2842588c45901f6 0x211c3b68e230742)) (q (w 0x26f467a88791622 0x1a245238459145e 0x28c448581bd151e 0x18620dec0fb14b2) (w 0x10b2588ccb70b5e 0x33d60ef83331b36 0x116c0988bb508a9 0x2d446d88ca50b72))) (q (q (w 0x1c6c2868485196e 0x1e64424876d01f6 0x37ea22ac79b1562 0xe5c4ed4d2b847e) (w 0x37ee2bb85689b37 0x201c67a8d9b1421 0x126c2d78d3899eb 0x29da72cc485196e)) (q (w 0x74c0968e591bf6 0x19407d8c1302aa 0x33d4604882515ae 0x1a3c5478a470916) (w 0x24340de8a890d06 0x2ac45e841bd8cda 0x37ee4008cf59542 0x208c33386eb092d))))) (q (q (q (q (w 0x2d4441e88431592 0x188438d848518d2 0x73c0a2482388b2 0x15a4291874b0736) (w 0x2a5c41ec5770ac6 0x122c544882314ee 0x1a2c3488a47151e 0x19b40de897f0d2a)) (q (w 0x6f60a5890d01f6 0xb22336c57115f5 0xd846714225844a 0x2f261af8bc898d3) (w 0x2e6e01280271735 0x303a671c24906d9 0x2ac41b68e598066 0x2e6c0ac879b1542))) (q (q (w 0xc441124e5b81fa 0x10dc0128922844b 0x1d22188c0fd0fce 0x2d146c943198632) (w 0x2b3439849238862 0x397e43888049cbb 0x7ac6414e618df6 0x398e577836a9907)) (q (w 0x7742184e6598c6 0x270439389da9ccf 0x39ae38b85449cd3 0x1c6261ecc3d086d) (w 0x18b433f464b8c96 0x27a43658c649cdb 0x39c64f48c649cdf 0x38e65648e390e8d)))) (q (q (q (w 0x1bec739ce5f086d 0x39de1998d229ceb 0x1cfc39d83f30da9 0x18446a886fa9cf3) (w 0xa7457b81569aa3 0x17647374af780ca 0x27e273dc73f0e7a 0x54a73ec40119aa)) (q (w 0x37438c4e7f83c2 0x354c2ad4e8181be 0x15646a981529d07 0x13dc0f28d509d0b) (w 0x397c3794d518b82 0x91c6118bec9d0f 0xfd41fb89a3130e 0x3a261cd89c09847))) (q (q (w 0x1db47118e8b92ca 0x250407d8b51108e 0x308e22c850d1846 0x54a746c89d0fc9) (w 0x1634390483f907e 0x3a461ce89c09d1f 0x1aec4c383f71465 0x2a9455c88030c7a)) (q (w 0x90408083710fd6 0x3a4448e4a338666 0x28ce3108a331d23 0x1a54245883d13f1) (w 0x196c5198965075a 0x404517483d91c2 0x17a42ec8c64945f 0x3a4e4f4873b1467)))))) (q (q (q (q (q (w 0x13445f781a70c39 0x348a74ac5e509aa 0x1b5274bc87b0fa2 0x1c7c74983f91d2a) (w 0x114c67587ea9d2b 0x147407c854306e2 0x1b441fb8c651282 0x3a4c35489e91d2a)) (q (w 0x268c12085e50e3e 0x3192675c96513e2 0x2c7c5f7851d09aa 0x1cfc4f48ceb06f6) (w 0x3a2474885e51d26 0x268c1d18964963f 0x31963218bf7047a 0x261a519c9e91465))) (q (q (w 0x28cc39f4c6598ca 0x259451489f29467 0x11644f286950d12 0x3a42632c98718ca) (w 0x3a261238ceb97da 0x1fbc7448e3d1345 0x1aa44c38c6510f6 0x2c7c4f589f11d26)) (q (w 0x18f46c089e498cb 0x20f44f64d81984e 0x24744f289f31846 0x20f61d686950d16) (w 0x9041b88abb1b01 0x2504083883d12ca 0x31941f983f71346 0x27c458f89eb1466)))) (q (q (q (w 0x20f674986a913be 0x3a42519c23919d5 0x28cc3f587691a46 0x11547114b1f8472) (w 0xfd41d28941123a 0x27844f38b1f1346 0x27aa22ac32f11be 0x2f8c4f6845517be)) (q (w 0x27cc24589e512ca 0x19343488739130e 0x39bc36686830d1e 0x238438f883d1cf6) (w 0x348a22ace9313be 0x2a84686483d8f9a 0x1d1c18d86e6963f 0x11645174c238e96))) (q (q (w 0x28cc11c883c98cb 0x277c3668987065e 0x27942c8891d1d26 0xe6c4b287210b1a) (w 0x11544e083911346 0x33ac63289f099d7 0xe6c1c889651346 0x163448e89e51382)) (q (w 0x33ae22a87210b22 0x27ac6c0c5830e41 0x348a22ac45519d6 0x1a0c7124ceb865a) (w 0x11541cb89c09c7b 0x39be57989f888ab 0x196c34c4e7b9382 0x21f643e86669d13))))) (q (q (q (q (w 0x1b9a748c39d1239 0x1d1c3a58e938846 0x3a660f584349d2b 0x39d274dc809086d) (w 0x39d60f5833309ee 0x90474ec3911345 0x20045ae8e9f8c7a 0x27e43a484011d32)) (q (w 0x188473986f30db2 0x1a3c34489f113e6 0x27bc0f58e7513ca 0x39ec4ef833308aa) (w 0x39f43794ea19d22 0x210c40488711d32 0x1cfc2d7852f108e 0x14340808d651aae))) (q (q (w 0x34142c389ed13d6 0x24740f58e7513ca 0xe4439089a3073a 0xccc22a89ef1d42) (w 0x2bfc6b2ce7b13be 0x90407c83709ceb 0xfcc1fb89a31282 0x2fea73ec6bb130e)) (q (w 0x19437c829b0cc6 0x1a0c4f289f309ee 0x198c4f94ea18d1e 0x1be469b829b17f6) (w 0x261a751c4f700ca 0x27b4519850d1aae 0x27942c38d2f13d6 0xe4439089a31d46)))) (q (q (q (w 0x208473e89f11d42 0x200c4028aa10f96 0xccc73a84371002 0x11544f781eb1aca) (w 0x7ac7398e7b13be 0x277c199845513de 0x1cfa22ace911cf6 0x1cf436a89a389b2)) (q (w 0x355e2c38c429467 0x1bca6b2c5dd0e7d 0x2d141b54e758d76 0x79408384371cf7) (w 0x3a4627b86f89cfb 0x2702752c5931829 0x21f437c445588aa 0x3aa624286669d4f))) (q (q (w 0x11f222ac4551d15 0x9045ed4e8b807e 0x3ab607c8c169d57 0x1fe26b6c1011ad9) (w 0x3ac60998eaf85fe 0x151267ec4fd19f9 0x1c2c3334eb38bba 0x3ade28d85429d6b)) (q (w 0x352a6cbc6ab1b2d 0x14342ab4eb984ba 0x3af672f86f69d77 0x1b3475c4ebf886a) (w 0x3b063bb80829d73 0x3a2c3284ec38efe 0x21be74d886e9d17 0x11f274dc4f70c1d))))))) (q (q (q (q (q (q (w 0x18bc32a86530d96 0xd6c143838888fb 0x1d240e98b9e9d8b 0x27e439b85af0c3a) (w 0x1bcc37d86d909de 0x2e7e40188bd1126 0xccc5cf88751d3d 0x18ea5cfc58d0c42)) (q (w 0xccc7504e9f88a6 0x20843e5869112ca 0x3a8640288711006 0x1cba763c5fd0ff1) (w 0x1adc5cf4ec98e12 0x3b2e242849a973f 0x20043848aa106d1 0x3a8e4388ea29d9b))) (q (q (w 0x39da767cbc71a19 0x1adc6294b6396c6 0x2c4e58987329da3 0x33be1b88cef06d5) (w 0x2ca4769c7230e61 0x3b4a76ac32711ee 0x4cc2ac4ed38d5a 0x3b6636f86f89daf)) (q (w 0x1944116845316d9 0xa5a76dc62d1bde 0x2f3c71b4edd8482 0x2d8a5e7c2410c86) (w 0x1a244f889e50482 0x1adc31e4edf8d06 0x18845f687eb1572 0x3b8622a89f70482)))) (q (q (q (w 0x21146d085af0a5d 0x304c0aa81d303b2 0x27dc29488df13c2 0x1fe2771c06508aa) (w 0x10dc217830303b2 0x200c772c29b1bee 0xccc3cf87a30ed2 0x22f42d78ece9dcf)) (q (w 0x211c42088450fde 0x3b9c6098ee303a6 0x1945b18231047e 0x3b844f88c1513ca) (w 0x237c4f38edf13e6 0x277c1cd89650a52 0x40422a89f7072e 0x2116390839d123a))) (q (q (w 0x1ccc68687071915 0x316a645c101178e 0x230c45e87ef1082 0x1cba645c1011916) (w 0x16fc6454ecf8e0a 0x3b8648e89ef1dbf 0x11544fb85930b1a 0x314439b4ee3908a)) (q (w 0x14a41ce859498a3 0x35e2774cee3108a 0x3b9c0aa8231047e 0x35e6080806516c6) (w 0x1ab47698b0b0db9 0x8fc4168dcb1c8e 0x35e477381550462 0x322c2db85c916c6))))) (q (q (q (q (w 0x277a36ec0650202 0x27844f386dd072e 0x27b422a89f711be 0xe6c4b28ee313ca) (w 0x21147748591123a 0x15fc2bb8ee08dbb 0x11544fb88450dba 0x27c435b86fa8dbb)) (q (w 0x10dc4028ea110e2 0x21160f5845513ee 0x31fc4228ea313e1 0x1f2c402806509ee) (w 0x7ac21b88031042 0x1adc75548458666 0x30544f989f11617 0x21144f285871aae))) (q (q (w 0x7ac21b880116ba 0x11544fb86dd13d6 0x2594199839d123a 0x211673789df0736) (w 0x30544f98b9f13e1 0x277c22a89f71aae 0x160c1cd89651cde 0x1b744f5884513de)) (q (w 0x35e66728368973f 0x31fc3e48aa116ba 0x3b92750c6b70482 0x39ea751c8090fa2) (w 0x1d54466842f01da 0x7643c0875f0ff2 0x3b41b54ee183ce 0x1e043af8755119a)))) (q (q (q (w 0x5441a38d849dc7 0x179c30b4d8586d6 0x361407c89411dcb 0x20044018aa10f46) (w 0x9dc13d8ee1086e 0x39dc109829b047e 0x27cc46f89e113ce 0x19475089f11662)) (q (w 0xe7448e8b9f13ca 0x259473789df0666 0x160c22a89f70736 0x1b744f5884513de) (w 0x18742778ed89b0b 0x25040ec85e70ff2 0x2c0c21784371bee 0x226c6c287cb1006))) (q (q (w 0x27c459889f31d46 0x2e7c4f280651d42 0xccc42289ef0b06 0xe6c1ce8965123a) (w 0x11544fb88df13ce 0x39bc4ef86dd13d6 0x3a8e07e88cc9b0b 0x1512773c37106d2)) (q (w 0xdc2774c0e90b5e 0x4cc0ab4c47988e 0x2c347718ee113da 0x8fc4f9848b04f6) (w 0xa74109829b1662 0x2a843d187cb13e2 0x2ac40088031d42 0xe1c217858300ca)))))) (q (q (q (q (q (w 0x27bc4f28401195a 0x21145cf8d850666 0x27844f3839b12ca 0x27dc4f488e111be) (w 0x27ac1ce891d08aa 0x27a673789df0dba 0x3b2c13d84fb1dc5 0xa6c598813313e6)) (q (w 0x20844f8823102ae 0xc4455087a30f96 0x20044018ea1187a 0x279421b858300ca) (w 0x21145cf833313de 0x27dc46f89e113ce 0x27ac1ce891d08aa 0x259473789df0dba))) (q (q (w 0x21164f481d30736 0x3a84245868313e1 0xccc4f280650cda 0x11544fb88e1173e) (w 0x39bc4ef839d123a 0x15c4390839b12ca 0x1b744f5884513da 0xcb4628445593f2)) (q (w 0x115622a8e9c8dbb 0x17e62fe85f91651 0x10da422cb4f0ab9 0x190a46fc33103da) (w 0xccc14b48e18d6e 0x115622a89c092cb 0x1cc426385b31059 0x1c9439949e18e66)))) (q (q (q (w 0x125a4f3c5b313cb 0x1cda4f4c63b1ac2 0x2b2c3e449eb8b66 0x27c608d854a93db) (w 0x10ba4f9c7090e61 0x27de36c874d0802 0xccc3e58803085d 0x1bec69a849c961b)) (q (w 0x2e7e0928b20969f 0x31460a281cf0e95 0x34d62b185690a46 0x1cc26b0c22d0ca9) (w 0x3ba43994d859596 0x170c4154e6f86d6 0x21742ff4e9d8b66 0xcdc35e88f690bb))) (q (q (w 0x16fc5ba8c6291ef 0x1c825bacacb1562 0x160c7724ee18d22 0x3bae0f584369dd3) (w 0x1ad639186b50e61 0x3bb628d85710a89 0x1cda777c2351dc5 0x6042d648b99172)) (q (w 0x27d622a89f48303 0x2a2778c02708cd 0x15220fac1ff03ea 0x9043214ef38bce) (w 0xda4386863e9deb 0x3be6078836a9def 0x8dc12488cd0eaa 0x3bf619387809df7))))) (q (q (q (q (w 0x3bfe17d82f70cd1 0x1d7a780c7c30ebd 0x184430580b70386 0x114c5c940b785f2) (w 0x2e4e2a2854301d2 0x130c2314f038bca 0x10da782c63f0c7a 0x3c260f18f07866e)) (q (w 0x1d463a8880d08c5 0xda2785c6a91551 0x3c3612386c513e6 0x32ca4f2c5bb13c9) (w 0x15cc2b44cb3848e 0x188c3124f0f827e 0x3c46385863a8c4b 0x1ac43984f138a62))) (q (q (w 0x3b41b646b18e46 0x2b9278ac241069a 0xd8c6dc4f1787e2 0x3c6600c801111d6) (w 0x3c6e00c80110251 0x3c7629280db0b59 0x51278cc01b1e31 0x22242b585630af2)) (q (w 0x6400d844f089a 0x137461c4f1f91d6 0xc4c18b822a9873 0x295c3658a2a862f) (w 0x22064a688809e43 0x2a845658ec906d1 0x2f061a98bc0929b 0x3b265588b5d183d)))) (q (q (q (w 0x98c128844d0cfd 0x3e44944f238c5a 0x5c1394f25820e 0xd6c2264f27801a) (w 0x2b5c45e8bd89e53 0x2c625ecc7ed154a 0xaec3af4b198ada 0x16c0ac42bb905a)) (q (w 0x72c0a3405b81fa 0x3cae0f58c128397 0x1a9e67e86ed0d4d 0x1bb622384430a65) (w 0x32da796c357113d 0x1adc5ed4f2f9562 0x150c08a844a9e63 0xcbc4c84f338a8a))) (q (q (w 0xcbc4c94f35940a 0x13542404f37940e 0x3ce636c86f68903 0x1522070c0e10395) (w 0x72e5f281230e26 0x38de35b8e371e61 0x11fa79dc0e111a9 0x3cf62a3854509a6)) (q (w 0x114c2d78c6d0c75 0x42636c5470a8a 0x72c79fc5f10bbe 0x79445c41cb88f6) (w 0x21f437848b98b8e 0x3d06656874a90fb 0x16b2044c0890355 0x19d43a34f438bb6)))))))) (q (q (q (q (q (q (q (w 0x3d1e123836e9e8b 0x1c9c7a4cc9d08a9 0x3d3637387489e97 0x1c627a7c6e70e8d) (w 0x3a4c3a34f518a4e 0x3d4e1f9873c9d27 0x14342e680fb18ad 0x115c22e8aaa98af)) (q (w 0x3d5e35889e09eab 0x6ca426c84d0ab9 0x15aa7acc3e30306 0x15220a1c5230286) (w 0x91c610456b8a3e 0x3d6e38b85629843 0x351a7aec053091d 0x351a247c62d091e))) (q (q (w 0x1a1c7364d478c5a 0x3d8634986509ebf 0x3d7a7b1c1231145 0xd744514f658506) (w 0x2b2475a855a9ecf 0x146c53a4eb59092 0x1bbc3534f6994d2 0x6c00c88628d4f)) (q (w 0x92431f4f6b94be 0x1aa439b4f6d88ba 0x3dc638387309edf 0x151a7b9c4f7092d) (w 0x30403a4f7588de 0x126c680815680eb 0xda227cc4f903d2 0x447b54d018f9a)))) (q (q (q (w 0x7b43af4f6b94be 0x3dde21784370806 0x6bc047818310c5 0x122a7bcc3e3036a) (w 0x14c248448b80a6 0x28ae52b8a2a8923 0x2862053c09d014d 0x18b46c14a198096)) (q (w 0x4461ab811094af 0x3b626c1c7251c21 0x1a1c7914e11864a 0x22ce1ec88b29db3) (w 0x392a6d0c0471b41 0x3c23e4e4b888e 0x1d46221875088fb 0x1e1a75ac71b1d69))) (q (q (w 0x4245cd47878e56 0x391e0238e469737 0x33f22fcc4e50bf1 0x13947634cfd89c2) (w 0x3c8e2218f549d8f 0x2da473c03911cd 0x139c6e040b79b6a 0x2cae6dd8b2a9b83)) (q (w 0x38ba41acdbb1069 0x1a1476d46ed8dda 0x1a9e27086a69c5f 0x3b526cfcdad1b3d) (w 0x27c1a24ed5866e 0x146c58c43418682 0x2c662238da0868b 0x239a27cc06109f1))))) (q (q (q (q (w 0x27c37348e788ee 0x20d602488349b43 0x390a76dc5dd0e75 0x390e5e1846f0b12) (w 0x32327aac7130ca1 0x3dee2e081070a1a 0x3cf27bec1870365 0x325a79fc5451e7e)) (q (w 0x3dfe1af8631049a 0x229a7c0c5050c25 0x137a7c1c25304ca 0x7ba7c2c6cf0a06) (w 0x15e430b47b58f6a 0x8fc11887569f0f 0xda47518f569f13 0x3a8e5508acb06e2))) (q (q (w 0x1b0c7abc5b31651 0x3e362e187369f17 0x3e3e3c28797026d 0xf3a7c8c2410f79) (w 0xb0c1764f93830e 0x2ef456c87349f2b 0x177c4e64f978e4e 0x1944e44f998be2)) (q (w 0x3e7615a87569f37 0x23327cfc25706fd 0x99c78b4fa1848a 0x3e9623d88ae9f47) (w 0x14ba716c5bf1c59 0x10441e64fa78a16 0x14ba7d5c9dd1f53 0x161c54d4fad8202)))) (q (q (q (w 0x61c1718bb89f5f 0xfdc5a142e387c6 0x305c57c83709773 0x40c4664af981f2) (w 0x17742f789cc9f63 0x2b2c5e3836a9f67 0x1b341fc4fb59542 0x1cc27dbc73f0e76)) (q (w 0x268c39e4fb98dfa 0x15fc2c98f5c9347 0x3e40ef87e69f77 0x27ce4f9836a9f7b) (w 0x3efe23881230a8d 0x3f0623485f10a85 0x26fc3f381eb126d 0x1adc6158d229f87))) (q (q (w 0x27fc5088a0b12ce 0xf8c5e44c2b923e 0x13545978c409f8b 0xf8c1af800f08fe) (w 0x17c400d4b2f858a 0x2cbc7e4c5431f8f 0x2cbe00a800f05c6 0x2cbc7e484750035)) (q (w 0x2cbe00a800f05c6 0x3f26186833b0851 0xb8c5978fc10035 0x6a7e0c015001e) (w 0x94c78b4fcb8d9e 0x3f3e26885069f9b 0x1d0c7e8c6d10035 0x3c17183e30be6)))))) (q (q (q (q (q (w 0x3f3c0644fd3802a 0x10f4207808d05de 0xb1400a83e3075e 0x3c03b835f1f9a) (w 0x2d747988a8a9f9f 0x3f5619984351002 0x24c419980651d41 0x3f5452189b9150a)) (q (w 0xb8c00d4fd79426 0x2a5a7ecc015001e 0x134406481d31fae 0x3d7433f89811fb2) (w 0x95411187210ae2 0x23ec177822d043a 0x102c20c80a9011a 0x1dc7e788bb0836))) (q (q (w 0xb1400a800f07c6 0x10047e9835f1f9a 0x3f3e049801a91f7 0xf8c47d8fd79932) (w 0x23ee00a800f05c6 0x3c17183e31fad 0xb8c7e74fd7802a 0x3d727e7c015001e)) (q (w 0x1c6410786810a36 0x3afa7eecbbb1fb7 0x274c27b89c30666 0x1b640e989631392) (w 0x146c20e8f5d0d02 0x3240fa87191fb6 0x6c7ee84d1013e 0x193c10e82230d32)))) (q (q (q (w 0x1dc17782ed0d52 0xb8c1f188fb1fae 0xd7c1628015001e 0x270a03bcfcf0802) (w 0x1bec44d8809085e 0x6d247dc9c909ee 0x3f1c0d84ebf9f8e 0x5400782e307c6)) (q (w 0x3f7665189c89faf 0x3f7e217880510e2 0x3f8628d85711f81 0x274a47dc8fb1411) (w 0xc7c20088fb1fbe 0x1aa403b82c50676 0x3cac49b48fb802a 0x200c3d18a491302))) (q (q (w 0x6a7efca83085e 0x8ac0748713118a 0x22ec50983851fbe 0xb8c1f182e511f6) (w 0xc7c200835f001e 0x2a419e82c50676 0x2d9c7eb81cd061a 0x231603b80151f9e)) (q (w 0x2a0c7e180e91d7d 0x258c691891a91f7 0x20045508369157e 0x258255fc8030f96) (w 0x2afc48c89ab1a46 0x107421788030f96 0x3f3400782e311f6 0xcf418f840106be))))) (q (q (q (q (w 0x3f5c0e6830d0152 0x8b403b801516ce 0x3f3c16288c505e2 0x13dc51048fb87c6) (w 0x259c35b8a219a46 0x247c4ff8a111416 0x8b412a88fb1412 0x2a419e88c505e2)) (q (w 0xc3419d8fd7039a 0x3f3c03b831f16ce 0x3f4c16283e3002a 0x2316199897680ef) (w 0x303247dc4f71491 0x2f2255fc2550d9e 0x3f2203bc3e300ee 0x32641cc833d1776))) (q (q (w 0x3f3c16283e3002a 0x5a41c38148981b 0x2d9c18680a9017e 0x1a643904169839a) (w 0x3f0e2c58fdb1d7f 0x324a7ebc33312c1 0x8747e18bbb1f8e 0x5a417782ed1f96)) (q (w 0xf4c7e781cd181a 0x162c5978713079a 0xb8c1f180770236 0xd7c1628015001e) (w 0x2c2c54540779fc2 0x5a6685880116ba 0x3f6a606c5831d7d 0xb141af82ed043a)))) (q (q (q (w 0x185406380a89d7f 0x5475f8b67061a 0xb141e683d3039a 0x10441d74ebf86be) (w 0x107454f81b50236 0xbc27e1c5e7083e 0x30327e3c2551f96 0x1c4c2f38fc31d7e)) (q (w 0xf347e78fc71f9a 0xd7c03b8583165e 0x5400782e3058a 0xc5c0544c0d87c6) (w 0x30341268c99067a 0xf341e98fcf039a 0x1dc2c18b2f0e26 0xb141f1835f002a))) (q (q (w 0x3264150822a80ef 0xa86162835f049a 0xe140a48ba9075d 0x14fc29d81b48293) (w 0x2a405f8148965f 0xc5c1158b670676 0x3f847e6801505da 0x3f3c15083d3039a)) (q (w 0x1c4c1af82c5079a 0xf8c03b85871f82 0x12ac34484908293 0x31c5978ba9895e) (w 0x2d9c18680a9017e 0x134400d4c0d8b0e 0xbbc00782e31752 0x3f841e981cd181a))))))) (q (q (q (q (q (q (w 0xf347e78b2f002a 0x161c7e0835f058a 0xa72597c3e300ee 0x10045098333161a) (w 0x2c3420589dc961b 0x5241168b2f00aa 0xd7c16283e3079a 0x3f3c38982a11302)) (q (w 0x1dc2c38fc107c6 0x107403883ae961b 0x3f345868bbb0822 0x3f3c00a87130542) (w 0x1dc2c38fc1079a 0x2cbc162835f07c6 0x10740fd83ae961b 0x2f3c4dc4b2f9776))) (q (q (w 0x3f545094bcf950a 0x2cbc4c08a97179e 0x6742a58453087a 0x355c58681d30342) (w 0x8b460682ef0d52 0x7347e382a10292 0xf341e984011f9e 0x1dc2c38fc10e26)) (q (w 0xb8c1f18fd31fc2 0x3f341628015001e 0x10744ec407786be 0x6760b489be8293) (w 0x52454a42a19426 0x2a1c35b8a928293 0x2cbe2f884de961b 0x2eca03bc0770291)))) (q (q (q (w 0x52600a8c99067a 0x1de1f180771791 0x20025d9c2811efd 0x6d2439cd0b10e6) (w 0x270a5e7c0e90b5e 0x22ec4ed4c0d90e6 0x4044994ebf952e 0x33ce2bd8cf29eff)) (q (w 0x3c17185f50035 0x3f061f18741002a 0x3f0e48f8c6513fd 0x3afa187c30f0dd1) (w 0x1ba61f182c51f82 0x3afa7e0c4011791 0x6c275fc3e3058a 0x3f4475f41b189b2))) (q (q (w 0x3c00a82e30dd2 0x3afe26d801a8dd3 0x30327e9c253137d 0x303635b83cd0802) (w 0x547e782ef0676 0xf8c16286e9045a 0x11646154fd586be 0x21ca615ca0513fe)) (q (w 0xe746158fdb9f82 0x1cb41878e030d12 0xbbc35b831f049a 0xb1445d822d1f8e) (w 0x1ba4177833b1faa 0x3c17182c51f9e 0x30ae03b83e3002a 0xd7c344820f0cf9))))) (q (q (q (q (w 0x39dc1ce89189fab 0x26ac613887b0fa2 0x28127efc9a51362 0x3f7c1ce8fdb1f86) (w 0xf8c45d83971faa 0x32427e1c6a9058a 0x1dc00b852706be 0x3f5600a800f05c6)) (q (w 0x22f43f7884118b9 0x4042df872f1186 0x7d42068bc89fbf 0x2722206c3e3002a) (w 0x33b42074fe188b2 0x31944e4443f887e 0xb141f18faa99db 0x136c0da4fab86be))) (q (q (w 0x3eac1ca801b0256 0xcec1768253081a 0x3c17183e3002e 0x1dc7e782c5002a) (w 0x5760ae8ec4881b 0x58c34e84a50191 0x83c7018681073a 0x4ac0ae84190152)) (q (w 0x1dc7e38017036a 0x2ecc7e7841b1176 0x18c4143822b04a6 0x3c17182c506be) (w 0x25820aec3e3002a 0x8b45d989b71f86 0x18c4143822b04a6 0xb141f182ef06be)))) (q (q (q (w 0xb8c75f815c9f57 0xb141f18015001e 0x1234107868082bb 0x18c414388bb1faa) (w 0x3afe1f182c506be 0x3f0c4978d6d1481 0x94c1778fab1302 0x18c4143822b045a)) (q (w 0xf8c16288bb06be 0x3f6c5324d6d9766 0xe744c08d6d140a 0x8ac11688bb1766) (w 0x1aa41af8631050e 0x35b616283e305de 0x35b434e820f1c05 0x3f1c0ae81d31d7e))) (q (q (w 0x5400782e31f9e 0x10345d986e900ee 0xd7c16283e31176 0x1a741878e0282bb) (w 0x3f3c7e388bb1766 0x540ae800f05c6 0x2a2a107c3e3058a 0x22ec5d989811856)) (q (w 0x3c1718fcf1f8e 0x18c4143822b05ca 0xb1400a815d06be 0x3d42107c20f07c6) (w 0x5c1878681091a 0xa1c0ae820f1176 0xb8c162835f0c62 0x1dc1f18015001e)))))) (q (q (q (q (q (w 0x83e5d9896302bb 0x2fca172cc0d13a9 0x1fac5528ab9117a 0x574172820e861f) (w 0x3f3c7e386e9081a 0xb1400a800f05c6 0x2752172c35f07c6 0x83c172869d8482)) (q (w 0xb8c1628fcf1f8e 0x5741f18015001e 0x3f3c7e389d4841f 0x5400782e3058a) (w 0xa6a172c15d07c6 0x2d747894c0d8fa2 0x10a45e44c2b9562 0x574206809f013a))) (q (q (w 0xc2c1a1409f87c6 0x27c7e982ed0456 0x3f3c16283e306be 0x83c2068bb30c62) (w 0x272470d89d2813f 0x32442938cf31a3a 0x6d408c891b13b2 0x6c4e7801709b2)) (q (w 0xbb406180bf018e 0x83c0ae89a104a6 0x1dc24086e905ca 0x3c1718fcf1f8e) (w 0xb141f183cd1776 0x2382061c01506be 0x27a08cc24308c2 0x3f3c12982f10186)))) (q (q (q (w 0x2a1204fc3e3058a 0x30e21582a110e6 0x67454282411371 0xa3c45d8980833b) (w 0xb141af822b062e 0x38dc3848368851f 0x3cc44b0887b0fde 0x25ec147822d04a6)) (q (w 0x9044d2428f92f2 0x8b4176833b1416 0x2f3c5e342e587c6 0x2a84565836906e2) (w 0x2d9c4e18d0b1002 0x2a12185c9a10802 0x5a60b480c30d6e 0x3f3c374830b1791))) (q (q (w 0x2592185c3e3002a 0x3f6c4ea440d9a02 0xc2c17786a91386 0xb147e78fc70dd2) (w 0xf8c00a800f05c6 0x275412089a08617 0xb147e78fc70616 0xf8c00a800f05c6)) (q (w 0xc347a78fc88617 0x94c1768947079a 0xb147e7835f0616 0xc2e14883e3002a) (w 0x32641768223051d 0xc2c4b1428f858a 0xbc40bf81b08853 0x2d9c214824d0292))))) (q (q (q (q (w 0x3f1c1858fc5051e 0x3c17182c51f9e 0x3f6437483e3002a 0x6d40b1812a8363) (w 0xc7445981f50192 0x136c03b800f002e 0x8747ec82ef09a2 0x5419d82ed04a6)) (q (w 0x58e16283e31f9e 0x7fc0da843f0255 0x94c3728163081e 0xbbc17684db09a2) (w 0x5c0d8833b1f52 0x3c1628fcf06be 0x3f6403b83e3002a 0x7d61508a0c8363))) (q (q (w 0x7d20b1c40b02c5 0xb92061c9810186 0x26da0cec981033a 0x30c50986b702d2) (w 0x2a52061c19d1302 0x58c06181698722 0x3c1718fc70dca 0x52445d86e9002a)) (q (w 0x3f3c16281b10836 0x40449740c387c6 0x6fc0a9414994ca 0xf8c7e080c282c7) (w 0x57404f89628187 0x83c4d080c31766 0x3d7204fc0c302ba 0x2c220aec58d0aee)))) (q (q (q (w 0x1d1c52f419d84a2 0x18bc0ce41b189da 0x9045e58eaa833b 0x7fe55d8ab683eb) (w 0xb4a107c2411d56 0x2782126c3290472 0x7b43c4428f9f12 0xb8e1948eea8543)) (q (w 0x60c634838701cd 0xbc61338c8085cb 0x1d7a185c56d15f5 0xdc218ec0670ee6) (w 0x168c555433b8472 0x85411f80cf0d7a 0xdac39887331da6 0x2b2c1e083bf156e))) (q (q (w 0x1ffc40087f11542 0x3b47c4440f9a16 0x8b461e441b93c2 0x10fe28f844e8853) (w 0x3a6a240c25704d6 0x13b60f5833310de 0xdc2372cf0104fd 0x1afc39846e99f62)) (q (w 0x1af42e7873690e7 0x297e143822a9167 0x3e32584c6bd0e6d 0xc9c7714bb38d7a) (w 0x32462d188f6979f 0x391264cc4850aad 0x1d8440d4cf38b0e 0x380e57f86f29adb)))))))))) (q (q (q (q (w 0x2c7270dc1ed1e0d 0x12147b94e4587ee 0x3c061f2873e9d7f 0x1cfa798c3e50e79) (w 0xf6c39e4f5187c2 0x3e365ae8c209ee7 0x303a7d5cb5f0de1 0x114c6b04fb188b2)) (q (w 0x3f06607836d1ac3 0x3f0e246856f15f5 0x29aa782c6ff1e09 0x22027e2ca771dda) (w 0x3f1e2f985dd0bde 0x256c2f885df14b5 0x17cc5494fc994d6 0x264a7e7ca6912b2))) (q (q (w 0x152a7e9ca710d9a 0x38ca7eac58708de 0x10da7ecc6fd0e06 0x24fa50bc703142e) (w 0x3f6e4ed89cf0be6 0x1c0c07c8e7b1605 0x1c0c680829c9cf7 0x2a042bb8a769a03)) (q (w 0x1f3473b4fe39526 0x3f127f2c70306da 0x2cc27e2c0e90202 0x29bc51f8a7b0af6) (w 0x11b428084a89fcf 0x2a942d78ca09fd3 0x31be0ef8c6e9fd7 0x34c0bd8b4d026d)))) (w 0x17a42ec8a2a969b 0x7f7c73f1fdb 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,119860593524869),(12,119860593524883),(13,119860593524899),(14,1008895386771816544),(45,10330505473189352775685),(51,9740205143287027277828),(52,193140408490553001469529890820),(58,941344691298836612),(59,7859240819739455676573),(60,900812294652559497),(62,90673421170501635002310673),(66,25942680003083386629978382538154258800297690316804),(68,56825417187140972093513861),(76,14942214005766452543494),(79,927844339186688157),(83,846779546229547167),(91,980554900165229981190756499462),(92,128451320029296518781566984),(97,8486430118245580431517),(107,124824616366432827151122451),(112,117658147291287),(136,815246651317002387),(140,13134644785965663854597),(155,1252047977422446610),(161,118210789040275),(162,819742003801809042),(163,963857191877664914),(164,8412670144302153113621),(174,136904298930375),(177,10330460425648139870228),(180,17047150773),(192,990912328638914717),(206,1121526064956645539),(216,207),(219,96725650673923516201844767),(222,76171514163677233965932569),(229,70126147105814232777859205),(232,7010586994713040208025),(234,85837127659277656353087508),(250,3984960646211776692265),(255,196266785415204),(261,1008911880453062808),(263,3984960646212179370025),(265,1333091880732483592),(274,11544125607),(285,10920688689159931633669),(294,90673421260580225223573545),(311,1026919682631073957),(314,869298094726373530),(318,1324083581899038754),(319,1324114368627269666),(325,1076460377775333538),(326,1035923583082487970),(327,4237311749177155977445416408010090299873443846),(336,1012664271464551554390421651462),(349,65798611401359282513404559324264660998),(367,71636086715060426458071173),(369,11806353092075116109849),(370,519991642913288143195096645779),(376,1031427131153162388),(389,123709488275654),(391,1391681011582804004),(392,2398315446752919101445),(394,131403183644834),(395,8338788606713825362083),(396,140200484659367),(398,1582206226354241226135316910358532),(405,10920675176161690656776),(413,1387137825308483604),(416,105564995944616),(418,1139534415213011092),(435,160950945412883540674370338836),(500,66498742336053757865033852),(518,2398315447853034815524),(519,170161455769596328516097280782108167839750),(525,34712057849259261767232851214418659736563721871366),(532,6087718304690961907720),(543,959382729979379844),(544,89070240825411),(546,179227241136199),(549,887298196832829572),(550,109412279795844),(551,950348591616016516),(552,1022406185653944452),(554,16711630906),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(574,76473118411316372855619747),(575,1026932878649892996),(576,8449568168490229342342),(579,179226167279687),(580,179227241021511),(581,15436677319),(583,76775349875236576192692358),(584,15436792007),(585,89070240825351),(601,14942340130748496445506),(602,923326993851793540),(604,986377388634980484),(605,89070240825423),(621,8154384221869138354346),(628,114912656949392),(629,900808995714924616),(630,3579091728801162666009),(636,3578997151557035933713),(639,12396644407632368042000),(643,123159329734856),(644,140203705983159),(652,14647120165776485146642),(659,981902380739747986),(693,990909029164417171),(722,128150638308093626264731674),(764,2150175607069896720337866078683142),(767,1576312652513886238),(768,1576312102422495262),(786,2048768509300306193827614299308036),(789,14647192232167689969698),(793,126459139874978),(796,3791275063645512537353416850561782706618810372),(805,1031439776610664613),(822,136903627808966),(846,1026920774155706405),(851,4605269957576641661647759859619637851299495942),(856,208915598762085),(858,208915598762029),(878,4612172457770047873065),(880,1648378493627318318),(882,252563343764976175208785379334),(883,16040902830),(884,983017480915911201266231123974),(886,3791270979592536053018604915250385118984011782),(904,15938536383717355175986),(910,218261044904022),(935,1139510223138218132),(936,207996898847158477818741964804),(937,1787985130246430754),(938,14499438098204019703812),(939,14647012050793696116740),(940,263423613822098648064228874757448870350895880211578884),(941,14794586003383372529668),(942,14794766178158820032578),(943,14610172612439680614406),(944,15089733908562725355524),(945,10884056434532395089986),(946,169878908960800),(947,11400650846886330859556),(948,3481897),(949,11400650838089163898900),(950,3547417),(953,3252489),(954,3318025),(956,3219725),(958,3350797),(959,14351918195407746891782),(960,14462598659850004201478),(961,129660319644891343849947155),(962,14794640053176776130566),(963,124834135071054884078067732),(964,15089787958356128956422),(965,15385134061506068627506),(966,15532708014095745040434),(967,215512265834582),(968,1703885825068828578298268649308164),(969,3252501),(970,212945635287622766310694371332),(974,1265564827779670048),(976,1955580069388444925960),(977,3449113),(978,3219739),(980,3350811),(982,3416349),(984,3514653),(985,3547421),(986,1947304454500553425822304321011718),(989,3350817),(990,11419197076555677939049360733958707010131013451780),(991,3252517),(993,3252519),(995,3350823),(997,3449129),(998,2531625),(1000,3547433),(1001,3186987),(1002,3219755),(1005,3350827),(1006,3416365),(1008,3481901),(1009,3547437),(1011,2398315446753187594260),(1012,4612235508163019161620),(1015,3547445),(1016,3383611),(1017,3416379),(1020,23576378033472625478598662),(1021,3350847),(1022,774708206148550700),(1028,3547457),(1029,213862998392918),(1031,3252549),(1032,3318085),(1035,36264825269981099208242023842620071410161684627460),(1036,3285319),(1040,3449161),(1041,3800484190580992712724),(1042,3514697),(1044,14352044320389790793794),(1045,14499618272979467206722),(1046,14610298737421724516418),(1047,2150173130585465956269840052797468),(1048,219910312345686),(1049,15053020595190753755202),(1050,7464194158209324258287834796113936),(1053,3219805),(1054,11400416626716331769881),(1055,1535745066797285396),(1056,3449173),(1058,12138489076939800231958),(1060,3383639),(1062,13023932792477858709526),(1065,224308358856790),(1066,3481959),(1067,756693807639068712),(1070,1765463836863447070),(1073,139648849559684),(1077,3514721),(1078,1026909785281298532),(1079,194068164771872),(1080,3481969),(1081,208915598884909),(1082,3449189),(1083,1715930838434856996),(1086,35667370448773167937355846),(1088,119860458913820),(1091,1035916984536039526),(1092,963859390498111574),(1098,954852191243370580),(1099,810737003167514676),(1102,15237560108916392214578),(1103,864780198695960640),(1104,100066430959748),(1105,136350314676356),(1106,729666712316706840),(1107,1134996176338190460),(1108,544758000333823975430472908932),(1109,119860996178004),(1110,8412471988114417819676),(1111,990909029164671124),(1112,119697676230353639839383581),(1113,208915598516253),(1114,1026913082406707240),(1116,4612172460518827106333),(1117,1148521271623344298),(1122,1008898681950707761),(1124,527425932905113608858195280020),(1126,14647012061241271173124),(1130,1148520721598988442),(1135,1441205211434917905),(1136,1603350193599184932),(1139,76170185836009530773053573),(1141,14631403655),(1145,972895730300870809),(1147,2535571098588731946571302363709446),(1149,139651399295057),(1154,10920927381589718278152),(1169,25692072022796068251238425),(1187,105564995911839),(1190,15385147566806989709348),(1202,1333101226581344292),(1205,5172631012894655723887128110088360),(1208,119860459012136),(1222,75264155698213596261810308),(1233,16980222140),(1236,1603411766250586148),(1239,119860459110452),(1251,1657384041869484077),(1254,14631403702),(1264,980563363679120083354257047618),(1265,837758600931737658),(1266,208915598630941),(1267,208915598680155),(1268,32644723813294625893433412),(1269,1711436585126076507),(1270,3121449),(1272,8117540287062857719961),(1273,14020912673431214268436),(1274,1523770),(1275,1441292075940716592),(1278,1603338098971090985),(1281,119860459208768),(1291,4390617852658932023328),(1292,3763523139640452431888),(1294,3023145),(1296,32644576126734451198951449),(1298,1657384041869320233),(1300,13134568225872583958569),(1301,16644784332),(1303,3726625146244608368665),(1305,139103523274924),(1307,8264843959344669401113),(1318,11990734953972924284934),(1323,1062976521022054601),(1325,138553096503420),(1327,69823804835322751310135459),(1356,175926223028269),(1357,8449599696438547857609),(1358,3579051196404516331545),(1359,8301962670360853979270),(1360,3416373),(1361,208915598770235),(1362,3449141),(1363,139104060186805),(1364,139104060448981),(1365,2150158270771006118228631549427716),(1366,864796144299327633),(1367,1139540463332368590),(1368,3416405),(1369,77076068507949713904205980),(1370,1950094376940470304),(1371,169328750534692),(1372,3481957),(1373,2924853),(1374,1391671665264181284),(1375,8449626716386507464867),(1376,1582191371073917402547305542893572),(1377,2629929),(1378,126459139874981),(1379,1026915284316102803),(1380,3383655),(1381,3416445),(1382,3121473),(1383,37783433305407044301864985),(1384,32644723678178389057110048),(1385,209461327675424),(1386,169328750534676),(1387,3514709),(1388,3121461),(1389,37783433354950488090910740),(1390,1387164214124494889),(1391,1387164214124494893),(1392,1387137825644060713),(1393,12101501001654193168409),(1394,7859159751647963676829),(1395,1261083214357930006),(1396,8301962670360853946502),(1397,1711436586065502237),(1398,990910679572750483),(1399,2793781),(1400,3121467),(1401,17114341559),(1402,208923115102330),(1403,22064667280065436634521622),(1404,29319144589002841736323097),(1405,118761685950662),(1406,238047824592916),(1407,16980082797),(1408,124259512524978),(1409,1441187617638162457),(1410,124259109585043),(1411,11585253403306211369010),(1412,208915598639181),(1413,13134644787066249322537),(1414,138555109965933),(1415,88521357598816),(1416,102766996638913338410704916),(1417,194072191909980),(1418,2892097),(1419,4612172457769041264672),(1420,3136320309993406652420),(1421,2089023),(1422,139102516641949),(1423,1878047777414856729),(1424,8302007727800892760212),(1425,125908175700131),(1426,8560320693827207323812),(1427,138554371711148),(1428,2150158270771006118235229424582662),(1429,7464194160325719286939221154316294),(1430,139102986444957),(1431,71334482607099957166186636),(1432,136904701681880),(1433,15973777508),(1434,139102986444981),(1435,37782658411531216999448588),(1436,7859114700806403817619),(1437,567045152502920110435027959940),(1438,954858789118541908),(1439,71335183677958597983772873),(1440,11342651456),(1441,1139536614571606189),(1442,2629941),(1443,139103590383789),(1444,2531629),(1445,2629933),(1446,3320801259330226839575),(1447,3984857048028190998536),(1448,1531271707766587412),(1449,139104060186797),(1450,139103590424749),(1451,140203705950387),(1452,990912329042010260),(1453,17114341563),(1454,3416421),(1455,3023205),(1456,37783433354926297895436300),(1457,25692367184208747146018841),(1458,27404360062709763976092039114932252269254893764612),(1459,927846538478362758),(1460,2924885),(1461,187470289600532),(1462,3136315825087020564500),(1463,30528992813381748808515604),(1464,8560320698775009566884),(1465,12986944727638283100185),(1466,1878069770600488980),(1467,1117018063993380901),(1468,208915598639163),(1469,1711436583582261277),(1470,8523368657784315240595),(1471,9335119980313002213400),(1472,16980222149),(1473,16980475997),(1474,8560329707622390669481),(1475,176475173322772),(1476,9335097462319832473764),(1477,6936791021115491508372),(1478,846779546565206189),(1479,1062977070912282820),(1480,196266382622740),(1481,544758907139085297784979890212),(1482,510088122598982573651716604038),(1483,1535756613347213332),(1484,136904768659657),(1485,3136315816840481808389),(1486,8302025743848334500000),(1487,8302007727800892956829),(1488,139102986346653),(1489,139103321890973),(1490,139103321948317),(1491,6085460710890110692861538700902412),(1492,75263602228335191608819848),(1493,139102986395805),(1494,139102516633757),(1495,16980082781),(1496,2031679),(1497,208915598680141),(1498,255045572327589054522597621764),(1499,9335025397028340605076),(1500,1139536614571483293),(1501,9408767324131020636294),(1502,1387141124380196884),(1503,139102919499930),(1504,855786745685713050),(1505,8707908163813708046537),(1506,62266579616690819971547270),(1507,208915598639155),(1508,855787295844180131),(1509,196266382737444),(1510,3726683693039764258852),(1511,3434420939639644749683349256953638294986473476),(1512,12545173125541533229081),(1513,860289793879400594),(1514,837765198806908986),(1515,1657384043010334737),(1516,1391681010508931092),(1517,1603340847884836900),(1518,7969952822025031721093),(1519,990912329042010308),(1520,169335864074290),(1521,120411020517574),(1522,8560320698775009304709),(1523,124259244089522),(1524,1040457422299799716),(1525,1139531116543770772),(1526,1387155418031357977),(1527,9335174021313602289812),(1528,37783433354953237272592409),(1529,14021128846213328445476),(1530,4612235516959917588528),(1531,881488572200419183259267137589),(1532,1040457422434017446),(1533,1477234008990990344),(1534,1387141124380270633),(1535,1121523316177952921),(1536,1603349094557589540),(1537,114861087508179586625798180),(1538,2629913),(1539,8560320698774203957381),(1540,3514649),(1541,71334187369106840803901597),(1542,1950085029682266120),(1543,12544168821175362166809),(1544,8707903660214080315556),(1545,10330505466592283009044),(1546,136904567357641),(1547,84628386370159656615223316),(1548,138555176689788),(1549,12544240881519320178708),(1550,175926222856224),(1551,107606942186582415216246804),(1552,1603338098971156525),(1553,2089190),(1554,10330613566177009647636),(1555,13134568224771998818340),(1556,2924841),(1557,15385071001764564074516),(1558,22065294469363942759276564),(1559,1441187619047448601),(1560,1585320401322975264),(1561,2695489),(1562,1337604827618082848),(1563,84628386424220445135052825),(1564,1031448573240443021),(1565,8449455562006669402260),(1566,2398292924906760044552),(1567,17047691445),(1568,71334187369105191335133341),(1569,136904701575369),(1570,1026915276597567525),(1571,1955517018993661739016),(1572,2695477),(1573,208915598884965),(1574,1603350193599430724),(1575,7600927850414807957638),(1576,1148517970739388562),(1577,563017030879019056),(1578,4612235508165166907412),(1579,37783433354947741056475161),(1580,118211594469399),(1581,12545173129390964776980),(1582,102770058275970783453151252),(1583,12101501001654058950681),(1584,1531291499445788692),(1585,12544348973407935283220),(1586,3726625148993387438105),(1587,18445127752557667787647279751185350660),(1588,855787295844049043),(1589,4612172462718655553572),(1590,534854480019477870189562601570),(1591,2398315447852229402632),(1592,139652809531549),(1593,65289853454974268908798100),(1594,57430876315714855898464410),(1595,8301994210404001357972),(1596,17114259615),(1597,2398292919958219440136),(1598,824256598410518567),(1599,10920927384338698674184),(1600,842272647731773588),(1601,29319587364910404303265800),(1602,972895731307806868),(1603,614085967448973804700899147924),(1604,5132063715691063278097326744469652),(1605,563000536660877337),(1606,3394583760614417907732),(1607,1121520016703504534),(1608,20771398447066532342024390612902699014),(1609,66497856833785376866992273),(1610,12618104424505784590406),(1611,68311208692245968312369315),(1612,103367511472574634396368969),(1613,129665264115498192266797076),(1614,17114292407),(1615,535978938896654356),(1616,230905831440476),(1617,1657384043010400304),(1618,12618104419007823659030),(1619,208915598639149),(1620,169334790332466),(1621,1013428676904353937),(1622,9408767324130752200838),(1623,5756068744873541566485),(1624,1026913077574344741),(1625,4612172462718655569965),(1626,995415928669397190),(1627,1531274456680013844),(1628,12544673261168878067794),(1629,9866139701226494640779349021149481066978768789510),(1630,56825896815999337094086801),(1631,8154447273364238590130),(1632,138555176222772),(1633,11990861078954968186946),(1634,869299743993495686),(1635,1040450275608436886),(1636,202326179184688),(1637,4612235504314728464413),(1638,8707908163811694452905),(1639,1040455772024987687),(1640,973128469002902271657532473380),(1641,10662695505647880470594),(1642,17114316911),(1643,1657464863356223536),(1644,124258908168355),(1645,8412471985915394564120),(1646,972895730301067417),(1647,104465887019143),(1648,106115154411564),(1649,11363649242107861958661),(1650,1603340847750209572),(1651,8449410519962276364451),(1652,11400637310795862392858),(1653,10920801279150615986201),(1654,60453006050484584177803289),(1655,119997251088368065889599494),(1656,13208400242012121243686),(1657,75264192591702293503836308),(1658,1878047778421514265),(1659,1441187619047579689),(1660,1860053724232704050),(1661,2150098839976533167854894152990724),(1662,262472608100405034160608231430),(1663,139102986281117),(1664,4390563806714154745864),(1665,1445699465750544392),(1666,136904768676041),(1667,136904701567177),(1668,13134536690777708666916),(1669,175926223028265),(1670,1387155418031472665),(1671,1445684620799877161),(1672,2398355981899552628777),(1673,1117002661502328841),(1674,1116992224263118997),(1675,2695465),(1676,136902620020800),(1677,9335119980317432512564),(1678,1121520017039089824),(1679,911234489611508778457467584558),(1680,12752093228),(1681,10920801280799883427865),(1682,10330613552982870097937),(1683,16980344941),(1684,9187550532427432140966),(1685,12961311729172319095035640455412973574),(1686,12101951374811271077913),(1687,136904567349449),(1688,1333157301674344456),(1689,13208400238163696074790),(1690,9408812373322172383384),(1691,128456928663761964417753136),(1692,123709823385681),(1693,1121496922730168344),(1694,136899398631448),(1695,202326179414064),(1696,202326180470832),(1697,123314344747336099095494722),(1698,13134536697925339783204),(1699,1144041864204951750),(1700,1603389776018030628),(1701,1121526065091354788),(1702,7379562355799399538697),(1703,12544222866021097381913),(1704,32644576180791392233455645),(1705,2810137),(1706,11843246591220134420505),(1707,136904701550793),(1708,1008892082800304153),(1709,2089071),(1710,233663334547504),(1711,13134568224772871004201),(1712,1044961022798503973),(1713,19647000139807061178581012),(1714,139102919499964),(1715,11400619322788585160774),(1716,2398342471100536193044),(1717,139103590645933),(1718,12064467880474358890500),(1719,89463204114834492072730649),(1720,13135221312139983339556),(1721,6896682826795324079514544788078605),(1722,153933305774087),(1723,1445687919536087081),(1724,13135468948546837192740),(1725,1391638675888308232),(1726,136902151077932),(1727,13578244930325969379376),(1728,136904768757973),(1729,68725584339012),(1730,229256563998828),(1731,1121515617717239904),(1732,1531277205727518740),(1733,13135108660576446341156),(1734,195720251220004),(1735,16644579511),(1736,2031809),(1737,1387155418434150425),(1738,1139547057851572252),(1739,14610312254268725903426),(1740,136904567431369),(1741,138555176788092),(1742,1121496923803910184),(1743,3791262810821603970887542994623255882623926276),(1744,16040902801),(1745,1531276106215890964),(1746,10330604558978157584404),(1747,9372085521109073895524),(1748,1441187618846269481),(1749,1441187618846138393),(1750,186922681524244),(1751,2515281263158786803703400460992540),(1752,1531270608053706772),(1753,10920783266401373855749),(1754,193520556695584),(1755,111232096331939019871346729),(1756,801729803912790148),(1757,24696709168),(1758,614076294861681134167680811156),(1759,153933775577095),(1760,18444864046566870888793636277804122116),(1761,1333091880732508165),(1762,3791295481418417005295087090829540971006623764),(1763,1441205211435089949),(1764,1333156202632519718),(1765,10330469437794794242065),(1766,1603340847750127651),(1767,2150158270771006118239079124484100),(1768,105564659392553),(1769,17114710079),(1770,1013430876867469472),(1771,1441292072853545001),(1772,9334903776744562720792),(1773,1441205211435089945),(1774,732949363068038787095003938824),(1775,1010261835289819438783794733076),(1776,10920927381589449711621),(1777,1062975419295498403),(1778,980472087565787576298069237766),(1779,124259512541362),(1780,9335119980314075955240),(1781,564532698138107373520033136656),(1782,3791507817615253956627998588333557120564887568),(1783,1062976521022021796),(1784,6572233602312347882243692461105177),(1785,1711436586065502285),(1786,1441187618107891729),(1787,1441187617638129681),(1788,973040820109872077192202076164),(1789,1445702214193946649),(1790,8782476496976976179004525519249414),(1791,802215371406632653983806726148),(1792,20771236167982662500094916836267859974),(1793,1657463763710623792),(1794,11585104749883086422047),(1795,100067706298500),(1796,1333126515751460900),(1797,1603340297994346537),(1798,1531270607113715731),(1799,309521886043776919736875819033),(1800,1657381293090267177),(1801,124259512262803),(1802,37782658542144952981594137),(1803,37782510914149167776735257),(1804,9187527986383426224180),(1805,175928370536465),(1806,43435608637448),(1807,6715430083433273114652),(1808,563017028999684137),(1809,84627943648315082530856985),(1810,136904768757975),(1811,70126220951332925597876386),(1812,13134644785966536302633),(1813,169882935853115),(1814,4612122914324446879769),(1815,584377522458296290606049566740),(1816,4612235516959112183844),(1817,4612235513110821486633),(1818,563017031013466192),(1819,563017030543646756),(1820,15238159087667168165958),(1821,2892057),(1822,1121523316178034903),(1823,209464347951152),(1824,123315045840711636725891138),(1825,71335183677954748685951124),(1826,139102516519069),(1827,1764762774112797123438590556241924),(1828,887309743919513732),(1829,262469585527588075253608267780),(1830,10330361346456203501573),(1831,1013430327178862752),(1832,1026932878649893013),(1833,819743653069250706),(1834,1607831799772512281),(1835,123709823844385),(1836,102761830983060319459549189),(1837,25692699171557228517990405),(1838,176480005865580),(1839,3023169),(1840,176478864670768),(1841,187470289715220),(1842,37782510914158513222991892),(1843,1441205211435089951),(1844,138550948839547),(1845,990910679572963476),(1846,1044962122512515238),(1847,7708078285741688073339318464585778),(1848,119860459159610),(1849,202864257794080),(1850,1657385142790258733),(1851,10920801290145732263961),(1852,1139536064815923381),(1853,4390617852658462203929),(1854,29319587364910404303454237),(1855,10330613546385800347668),(1856,15167824019),(1857,10367601642015057035286),(1858,292182262238213470250569220116),(1859,176478999117872),(1860,1049464070926041191),(1861,584377824689863854081204355237),(1862,11400637341584805478450),(1863,136904768757961),(1864,1657385142522028080),(1865,140203169145015),(1866,17114644663),(1867,13171304057792448725017),(1868,11806353092076257017881),(1869,1585320401457192992),(1870,118781573940590636859768898),(1871,1603389776487817314),(1872,4612140911130032021512),(1873,567611759686263561220191520715571594469382),(1874,136904567234713),(1875,35667370426252419813392432),(1876,108203214782563297027350601),(1877,13134568225872584024105),(1878,84628386370166254490329113),(1879,23576378033470976211156998),(1880,1764762773206545521117784350785542),(1881,9335038908376978964628),(1882,15237506057473788264470),(1883,990910679707459780),(1884,9335174024613210726569),(1885,12618104422856248696902),(1886,1445715960773869616),(1887,12101528036447238037572),(1888,14315015690164528848900),(1889,1582216129874555527191914881269764),(1890,1040435979809480854),(1891,240189082819596848264240037894),(1892,15385039467769938346004),(1893,12101528030949210136584),(1894,176479871082532),(1895,1711436585126092892),(1896,563017030409257008),(1897,25502392427),(1898,63140865323836744350787136037151031302),(1899,103367511432038389123375129),(1900,8523427179288354660498),(1901,139104060399829),(1902,10920927384338698674214),(1903,563003285439946777),(1904,136904567357609),(1905,419240837358325359305714266051415610802180),(1906,1013428677709660317),(1907,119997251088368065554096134),(1908,1121520016568877213),(1909,1441205211434975257),(1910,1121517267924459668),(1911,3434420939639401343435736071774076892465905668),(1912,11953940565911115702281),(1913,8301994215351803682964),(1914,13134568224770857803817),(1915,13135468944696331903012),(1916,1387137825643929619),(1917,8053089726611606117099180201844742),(1918,118477608307070073638617094),(1919,13208400238163494576175),(1920,139102986395821),(1921,5132006768031404556359188546494500),(1922,881511235353359539980885852164),(1923,175926222782481),(1924,175926222757905),(1925,139103322153069),(1926,14020912673430744506413),(1927,968391031162069145),(1928,1603340847750471748),(1929,107606942218116409841975316),(1930,11363649242107258019859),(1931,7859128224800969097373),(1932,8043708269823272599732),(1933,65894058146388948857061525),(1934,120960977117331),(1935,557138911736567513753108643926),(1936,1139547061073256666),(1937,2150185509078721673959301611405318),(1938,954846687443263509),(1939,1026919682362613907),(1940,896316943174353028),(1941,84628386370172851560062996),(1942,7084364974254185283648),(1943,1878051627987542036),(1944,139104060137645),(1945,544758907139085341769740632196),(1946,954868685662224433),(1947,963875884916981809),(1948,1657456061760274480),(1949,77076917049169904617586839),(1950,68916741670855888258367620),(1951,564565947767651439914572292244),(1952,1148531166959239302),(1953,1013430326775750810),(1954,140203370799303),(1955,11363649242107862163476),(1956,140204444147770),(1957,1148554806459080827),(1958,140203169136814),(1959,17114644654),(1960,139102986395829),(1961,139104060088493),(1962,1062977070777917636),(1963,170158797699037393845380075860786378047494),(1964,66497819940297229112336524),(1965,118761685827763),(1966,14362935495),(1967,1040457421292904614),(1968,8707894651363880632489),(1969,9150544416351546679442),(1970,1040457421293019305),(1971,1116993324915638404),(1972,136353602519124),(1973,17047437516),(1974,13134536697924534312965),(1975,208923115102300),(1976,208915598770259),(1977,139104060186811),(1978,8449581680390569533588),(1979,8032626513990533241755717719015430),(1980,628940037776913479627451900052),(1981,3579060210200035606557),(1982,66499000599488434212601996),(1983,1116976276176281621),(1984,1013430876934578321),(1985,9297974259800998035580),(1986,567044548187548226914440323212),(1987,1013430876867133593),(1988,119988322805682997972582406),(1989,1393944955634461183224634582716776889777782790),(1990,1878057676240756781),(1991,212949262507803467967247810566),(1992,93546062451159088094922321490890741448934485527674884),(1993,8080529691580627828893),(1994,56826413396900891879309452),(1995,37782916774040687840886804),(1996,121510330548381),(1997,900819983783895049),(1998,982944340645534065972954054660),(1999,8449455562006669320340),(2000,119988322805688496067747846),(2001,8449568151997353664669),(2002,8449599694786998206597),(2003,1531339877957410836),(2004,9408708775686597656746),(2005,196270208417872),(2006,12544200348022960726041),(2007,9187509993982599512265),(2008,102762421292397422382063641),(2009,139103053717686),(2010,1878069770264682516),(2011,76473007690308537896304796),(2012,208915598860396),(2013,136903761911961),(2014,2398315446753187569689),(2015,7969952822025367298181),(2016,462835198996400102463921629244080510935060),(2017,127008023158985),(2018,623997043549228555283837689877),(2019,139103053717532),(2020,1135028610454421532),(2021,8744788135113588580515),(2022,7859128224800969089181),(2023,1117014211944939548),(2024,9335119974269313196195),(2025,9335119972063175688236),(2026,9187509993982599438484),(2027,810740296265924657),(2028,563015381141594153),(2029,995395581529194524),(2030,13577704458238510768176),(2031,309521886043776930732528926745),(2032,900819987810918469),(2033,1135026411431264342),(2034,294651794644443915313326792724),(2035,75264155675634018493841480),(2036,70125999545371894375563397),(2037,169889378574458),(2038,139104865755357),(2039,139104865755324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fc637f86bb1abd 0x28f45308c6514e1 0x1fbc5588fc09fe7 0xdb27e0c827103e) (w 0x1c0c12086b7157a 0x1c0c7e04ff58dfe 0x352a7e0c1010e02 0xa627fbc22d0d52)) (q (w 0x3fe613b87eb0ed2 0x8b424e8c4906d1 0x1c0c328865308a6 0x3fee2b78a9a9893) (w 0x3ff64eb83971419 0x2dbe074845316dd 0x1bfc3818eed0a86 0x15127ffc5710a36))) (q (q (w 0x1bfc381854316de 0x1a2c344896c96df 0x1a2c3418978a003 0x3741af88a0a007) (w 0x401e3808faca00b 0xcbc3b2c7651a19 0x15145c08e50a013 0x17bc5154e518a86)) (q (w 0x2edc4ac500b8bba 0x15125dbc0e901f2 0x3ec2806c543007a 0x3fa44514aef95de) (w 0x2f8c33f86311456 0x1a342ba8b7d091a 0x2c844ac4fe98506 0x3092807c0e901f2)))) (q (q (q (w 0x17847b550118202 0x176444050139346 0x444758db8a02b 0x32fe0d88cbf0032) (w 0x405e13484790cb1 0x406609184770a95 0xda2809d0130e7d 0x2a2c120901b957a)) (q (w 0x1c0c39e8b470d52 0x39ec4c0501d8dfe 0x260480e83f712ba 0x6fc3fc501d9426) (w 0x1e6c191843102ae 0x9047518a171002 0x1ac47c5501f9516 0x22f40db87310e66))) (q (q (w 0x200419183310fe2 0x3a8c50b87e5154a 0x1bf43818241156e 0x7ac52e8a35121e) (w 0xd6408982e49d47 0x3efc245856285cb 0xb946dc4f8b8a36 0xb960d88359013e)) (q (w 0x2a254fc1b1153d 0x6c45e240a98362 0x2e560d88b94978b 0x2aba574c1b115d1) (w 0x6c45dd4aaf8362 0x32b60d88cac9777 0x6a5b3c1b116cd 0x6c4627401b8362))))) (q (q (q (q (w 0x660d88018989f 0x72a008c1b10021 0x6c47a041cb8362 0x3c660d88f189e83) (w 0x3c6a78fc1b11e3d 0x6c403b4f1b8362 0x3efe0d88fca80ef 0x3cfa7e5c1b11fa1)) (q (w 0x6c40614f3f8362 0x27e0d8809e8187 0x179c0d8c51b1ff5 0x2cc42b8848e9fa3) (w 0x407c247cd570d06 0x1bf41dc8bc50156 0x244452e8a35121e 0x355c524806503d6))) (q (q (w 0x407e5418edf14da 0x27d4751848f1515 0x3b7c5368911203e 0xf8c172448f9506) (w 0x407e2458afa85cb 0x3a8c5459021982a 0x15c47c582e513ea 0x2a4438d8a790a36)) (q (w 0x2a0c76f8a6d091e 0x3f6454542e59222 0x351c545448f9662 0x16345368a4918ca) (w 0x123c38f858302ba 0x2a2c1208ffe891f 0x403472487190c8a 0x24442f3851b1d6e)))) (q (q (q (w 0x9ec6f646458aee 0x37cc0ec85b70536 0x401c6fb83331da6 0x366452480651826) (w 0x4045098a5d0dfa 0x1da43f68ad71812 0x2a9445e88030fd6 0x2a2a6a3c7031a1a)) (q (w 0x19145368d471c02 0x2a4438d8a791c4a 0x28d448782e5091e 0x284a172ca1314ba) (w 0x2a5c172895d1cf6 0xd941d78981203a 0x2b2c7dc42e58296 0xe5c4ee448f8d52))) (q (q (w 0x2772172c2e50c8b 0xb961728d478736 0x8e419481eb142d 0x19145094ea39302) (w 0xb944cf8ea30c8b 0x33ac5244ea39a8e 0x1aa46af8a8b1b32 0x29227c5c6ff1552)) (q (w 0x19140808d991fca 0x3e2c5368ff11516 0x2b843f587691572 0xb944cf87030472) (w 0x29227c5cea31506 0xa7454580651b32 0x284c19486ff1c52 0x1da455c89dd072e)))))) (q (q (q (q (q (w 0x2b847c587eb152e 0x2a0c6a389810472 0x1c0c172899f1d46 0x11bc7aa8fae85cb) (w 0x154c0e081369d47 0x1943cb8c7b09da 0x28c4523875b0666 0x278209bc1eb1216)) (q (w 0x3bac35688011596 0x28547c4833317e2 0x1d6e37e8a3911da 0x2a241998241142d) (w 0x18bc00c801c8f2f 0x1964329847508f6 0x166c51f8e77045a 0x1af42d7882f1d46))) (q (q (w 0x1cc43998ed30d52 0x1fac5528769117a 0x294451185290dfa 0x25b40e18e9a9f17) (w 0x16bc2d98ea31daa 0x1cc439986a90d7a 0x200c45e84370862 0x1bf43f68aa510d6)) (q (w 0x7ac467896912de 0x29ac1998764a00f 0x2b2c20d836a8ecb 0x285c35688011542) (w 0x23d450d8bf11dd6 0x1d9476f83331496 0x106e37e870303d6 0x36e40c390170021)))) (q (q (q (w 0xf8c66f8c69079e 0x36a44fa8359013e 0x1afc2db8b29132a 0x37cc20081b90d52) (w 0x10dc39887331da6 0x200c45e8df71a16 0x34346658aa512a6 0x29445318a81118a)) (q (w 0x1c0c20d88fd1446 0x3b7c4b947658dfa 0x1d944bb901792fe 0x106e20d90168ecb) (w 0x2a044bb8fd914f5 0x2ca23b2c7650836 0x36d474d81c3138a 0x16cc75189c91b7e))) (q (q (w 0xc9c35486bd0b5e 0x10c439887331da6 0x200c45e8e1b1dd6 0x1fb45528c0910d6) (w 0x275280bc1eb0dfa 0x22f480ec7310d6e 0x3e6480c50238dfa 0x228404782f30da6)) (q (w 0x100404f83e318d2 0x20240db843113ea 0x22dc46187810fe2 0x1d5418f8337064e) (w 0x8dc5f88fb9130a 0x24fc4ea86b715be 0x1bf44e589c511b6 0x3b407c80fd03d6))))) (q (q (q (q (w 0x2a941b4822d06d6 0x10c2369c7032046 0x2a944018f999636 0x1c62813c1eb204b) (w 0x195433f85370706 0x161c2b88f5d0c5a 0x392405186e68a6f 0x11ec324871916ae)) (q (w 0x14dc7e3873b0a92 0x4da5abc721164a 0x2d5c09bc97f0462 0x8b417287210b0e) (w 0x10ac0a58365075e 0x152c326873aa053 0x1c4c29d8656a057 0x40b67e3902a8a77))) (q (q (w 0x40a438f868f026e 0x10dc36c8ebc826f 0x261427b832f0e8e 0x161c1fb86a91392) (w 0x3f6c3908b1d0e76 0xe6c34889db127e 0x3f407c80ed026e 0x409c1b5836901d2)) (q (w 0x7ac29482e50e06 0x7ac81282e4826f 0x32c4622895e9d7b 0x39143cb897e9963) (w 0x2612812c8ad1962 0x275449f8e45048e 0x3e4812839b13b6 0x4dc75e836b06d2)))) (q (q (q (w 0x2aa209bc1eb0e06 0x2314199832f1bd2 0x2aa42f98a369bd3 0x1b6437986a90e76) (w 0x10dc21784010e92 0x200c3f588711bd2 0x1c6c53b4a37954a 0x74c2f38a8f1a3a)) (q (w 0x160c21b895b1662 0x25fc54083331cf6 0x200c09b82e5146e 0x90473b4a37954a) (w 0x2aa42f98d589bd3 0x391449c4ebd8e76 0x35fc199832f12be 0x3e640ef8ebd0d52))) (q (q (w 0x3c141818a4c9aff 0x378476e81d91cee 0xccc6fb8d0b0482 0x29644bf8a890f2e) (w 0x200c51b8d7f1216 0x2a943b48ab910e2 0x1e5e29482e50fd6 0x28de5ab871f2059)) (q (w 0x28dc6588e451159 0x1c6c5474a37845a 0x179c5448b311f8a 0x2a044ad82410b06) (w 0x3a407c8a3712fe 0xebc3cb836b06d2 0xb940a583650e06 0x274a3cbc1370856))))))) (q (q (q (q (q (q (w 0x1c6c4e84a4d8b06 0x122c4eb8d3516af 0x1c8434586951aff 0x1e5c1cd8ebd949a) (w 0x4de172814b026e 0xda407480f9146d 0x1c6c4cc479786d6 0x26a455449999326)) (q (w 0xb9438187969353 0x290403287a08f2f 0x2a1251bc7030482 0x29ba542ca710e36) (w 0x25d253eca7d0e36 0x1d6a7e2c97b0e36 0x3b429d854b1a5a 0x20841b58e6f01d2))) (q (q (w 0x200c1168aa11596 0x3bac50b86a91002 0x1bf438181eb17e2 0x155424c453b8666) (w 0x290c539806518f6 0x29ce21b88031042 0x29cc38d801b1111 0x152c229847508f6)) (q (w 0x3a428e851f0b5e 0x2b2c1b58e6f0e66 0x1c0c21b88011542 0x27dc37c48898dfa) (w 0x1fac55288711006 0x147c00d888693ef 0x152c590847508f6 0x13bc4fb836b01d2)))) (q (q (q (w 0x1c0c4ab85e70c3a 0x29f47278e7b0666 0x287414d48878a76 0x3b8c13d8e1112af) (w 0x8fc11884ef13ee 0x1942f38d010c3a 0x23e45278a3d12a2 0x764443871b143e)) (q (w 0x39ec19981d303ce 0xccc444853b14fa 0x2b2c737453b9f8a 0x221e37e87031542) (w 0x2cc42458afb0a75 0x14ee09b82e5182a 0x126435e881308cd 0x3b42aa87310ec2))) (q (q (w 0x28dc63d8acb1042 0x2004401823f0462 0x29c421b8a1700ca 0xccc4808a271482) (w 0x3e62444c6fd1fb2 0x22d47dc88c31012 0x4dc29482e51112 0x28de39086890a76)) (q (w 0x3f6453d8ee512a9 0x8dc17d8ee294e7 0xda47b686f118a6 0x1fbc43a887109de) (w 0x230c45e88bf0c3a 0x25dc49c8fb90bce 0x233c801896d116a 0x764539896f12d2))))) (q (q (q (q (w 0x74c0f381eb03be 0x1bfc37e8703146e 0x1c84344853b026e 0x230c0748afc946f) (w 0x29ce45a8fb918da 0x2bf637f87032006 0x74c53d85e71a39 0x39ec4aa84371dd6)) (q (w 0x200457e8fd90666 0x4dc51b851b110e 0x2a1251bc53b0e42 0x3752542cfc51fb2) (w 0x3bac0e98a7b0bce 0xccc73d8955086e 0x29cc4bc4afd9fb2 0x146c443880115fa))) (q (q (w 0x14ec51b8699150a 0x4dc37f87030e42 0x2fc47fb8a168a77 0x1f22443c6fd03d6) (w 0x8b414d8d4b091e 0x3e2c51f836900ca 0x1c0c1998e7b110e 0x19fc13b8583026e)) (q (w 0x161c2b88f5d0c5a 0x2c9438c448f8e3e 0x401c1b4822d146f 0x19fc1c1848f12ee) (w 0xebc09b87030c5a 0x160c215814b06ca 0x161c2b88f5d0e3e 0x7ac53d448f8a76)))) (q (q (q (w 0x10c2444cfd91112 0x38d440486d91ba6 0x3ee40f584f71186 0x22244b688b512ee) (w 0x14a417286fd091e 0x161c2b88583026e 0x317c3ad448f8a76 0x19641b5845301da)) (q (w 0x1aa41168aa11042 0x2fc450b88011006 0x29f419981eb1dd6 0x161c2478a851f8a) (w 0x14ec38f85710b06 0x123e09b86fd0e06 0x1cb439086910da5 0x123c1cd8ebd026e))) (q (q (w 0x16b229dc14b05ca 0x24fc369c019030a 0x261436785410896 0x2c946a5865501f2) (w 0xa0414f836b065e 0x405c4438be500a2 0x4dc381862d1ebe 0x2d5c4eb814b1d7a)) (q (w 0xb9438f848f0736 0x14ec2c385711eba 0x10c47638e9a8eb7 0x20244358dab10a6) (w 0x23042738ee30ec2 0x3b411b84431186 0x3ee471a8337064e 0x16c1b583690c76)))))) (q (q (q (q (q (w 0x21d435b8ed11b7e 0x408c4ea87a3154a 0x2d5c4e484f70eb6 0x7ac29d85710b0e) (w 0x1c0c247839b1d7a 0xb940a586ff0dfa 0x3fac7ff4137826e 0x1c6c51e448f86d2)) (q (w 0x90424744e79486 0x2a22247c6fd0e06 0x90465888ad1c8a 0x15540e08a188a77) (w 0x21ac0ab8ae31d36 0xcd41928c09104a 0x14ec1b48d010fda 0x19438187a101f2))) (q (q (w 0x3a42d7854a8eb7 0x15542a781550c12 0x2b8c24e8a1908a6 0xc94604882510d6) (w 0x14ec1b48d010fda 0x1d6c0f481db03c2 0x7a627b870300ca 0x259c29dc39712c5)) (q (w 0x28241cb89d28a9f 0x250c7228dd08aab 0x26a450848879422 0x1bfc1cb85551416) (w 0x18f41f68afe9113 0xebc4ed89d5130a 0x1fac1968ab91112 0x1bfc38183691a02)))) (q (q (q (w 0x2752456c54f06ca 0x22b24d4ca0b072e 0x26a4719824103d2 0x1c0c68c854f00ca) (w 0x196c09b814b0dfa 0x7a639086890d06 0x2832456c5e51ca1 0x275a50cca070e36)) (q (w 0x28641cb8a4396ae 0x2a162f78a0294e7 0x2bf609b902114e5 0xb40ba8cc31e09) (w 0x3e40f0819b032e 0x2ae44a189f50c7e 0x16bc2f983e50f62 0x1fb43f589890aaa))) (q (q (w 0x1aec7818fff0e7a 0x1e5c35486b90d56 0x282c50881f50482 0xe5c7fe8a0113f6) (w 0x146c29486ff0e06 0x1a6424a813714e6 0x1e5e39081e915fa 0x2bfe4ed8b531309)) (q (w 0x2ae47f8863d0d52 0x275412083690fd6 0x1bfc3818797075e 0x7a457e814b06ca) (w 0x283435b81f48f2f 0x1d9a5a9c7031416 0x1adc1b48fff0b5e 0x2d4c1cb89d50482))))) (q (q (q (q (w 0x29cc3818afd0f2e 0x4dc2a7813703d2 0x2c043658a0283d3 0x155450884f71892) (w 0x28da3cbc3970706 0x389c113c227043a 0x19fc68c85830f2e 0x1c7c2c38f5d0c5a)) (q (w 0x31223cbc57114e6 0x155427b8e350d52 0x19ec36c87970dfa 0x3d742c1871f0c5a) (w 0x15c453985871a32 0x221c0f0875a8f2f 0x340432d83971112 0x1c0c1b487eb1572))) (q (q (w 0x1943cb89a90482 0x29cc2c38d190a9e 0x1d6e09b81e90ae2 0x276c57c8fc70e75) (w 0x18f4354875b149a 0xda43f586ff1572 0x1e5c4d482410e06 0x161c68c854f00ca)) (q (w 0x18f435b813703d2 0x9041b487eb1572 0x153c03287971352 0x1c0c0f485871a32) (w 0x270a0f4c1370dfe 0x4dc0f4839b0752 0x2ae42d78d70826f 0x343412087eb191a)))) (q (q (q (w 0x28ec5208a470202 0x7a638086ff0e06 0x77c2d78cff12a9 0x52453287a1191a) (w 0x1c0c1208cb11512 0x34023adc14b0e02 0x7a4032875b0666 0x3b4c1818dea83d3)) (q (w 0x79c0ec829b085e 0x200c45e85c90b6e 0x2a9464687a10ed2 0x29041b580650fd6) (w 0x7a4719814914ca 0x1c0c34186890666 0x4dc0a587010dfa 0x1d6e58d842c8293))) (q (q (w 0x1e5e3a583870ad1 0x1b34443cb831919 0x1c0c5338a8f0202 0x3f4c44348898e02) (w 0x1c6c5308a770202 0x1c0438189991112 0x1c0c63748878c6a 0x28de1fb8b469113)) (q (w 0x29365358991129e 0x34745408d6b1329 0x32343d085af03a6 0x22245268101153a) (w 0x19409b87010e06 0x52474a82e495fb 0x37fc14d41498e42 0x36cc4148303101a)))))))) (q (q (q (q (q (q (q (w 0x1c046078dad1bda 0x36846564b838202 0x3126029874b0e8e 0x2cc424587971f89) (w 0xbe40344c5f982a 0x10c470d8437037e 0x7ac6418c251cb6 0x1fb460481010e02)) (q (w 0x1c0c6868aa51006 0x3ec48008e94984b 0x1fb456b8c5f12f2 0x1c0c0a489731a1a) (w 0x1c8409b82e50e02 0x122c3cb8a728293 0x317e1728c151662 0x19ac0ba82fd1651))) (q (q (w 0x1b641e083bf0156 0x120c0298401195a 0x7543cb874b0e8e 0xfdc1f2894313ea) (w 0x262439d873d0b5e 0x2d4c7f88d8d1422 0x1aa422f8a73141a 0x27fc31e863f0d12)) (q (w 0x317c5058c650482 0x1fc456487b11572 0x34343f287ed0fd6 0x27ec47189670202) (w 0xe5c0a48a051402 0xb9437f86fd0e06 0x3c620a4c721026e 0x1cec39f86cb07b6)))) (q (q (q (w 0x122c69a8a7296a7 0xb940a58c151662 0x1adc57f4c5f8856 0x2ae431e86a90d76) (w 0x275468682410fd6 0x1bfc3818c5f139e 0xd940a483af026e 0x5260a489630296)) (q (w 0x39ec50b82391499 0x298c57fc1eb0666 0x340262fc1370b1a 0x222452682390652) (w 0x4dc62f8a3b00ca 0x31be1c2874a98bf 0x5760ae8c838cfe 0x1cb4316871f0eca))) (q (q (w 0x5241cb8a0518be 0x3ac262fc13705ca 0x16e41b381531976 0x204c3be8d7303be) (w 0xb4c16b802d08ca 0x35d43f587e1191a 0x2b5c6d88c0f1b5a 0x1fb46048dcb0e02)) (q (w 0x330e08087031a1a 0x330c54086cd1329 0xccc7758a511fce 0x343455288030c6a) (w 0x163467fc6a90e06 0x330c4c74d2d892a 0x28e42bb86cd147a 0xccc7f28cff148e))))) (q (q (q (q (w 0x34b435481010c6a 0x1d4e3a9877a9987 0x194432a822d1985 0x1fb456b8c0f08a6) (w 0x1c7c38087031a1a 0x1df40414cc38c5a 0x28244098d4f1a4a 0x27fc016858d08ca)) (q (w 0x37444c48d2305ae 0xe5c6618a110d9a 0x1f843b48c090c6a 0x8b40808db10fd6) (w 0x114c32886a90caa 0x34343f68ad7181e 0x18b438f87010e06 0x22f43548fb8805b))) (q (q (w 0xb43818d0d154a 0x2b5c60784530ca2 0x1c0c62f8d0d0fda 0x18b40a4871f0e02) (w 0x3bac0ae8976805b 0x1c7c366895f065e 0x317e1cb89670c5a 0x1aa462f8fb912fd)) (q (w 0x22f460784530ca2 0x1fb45528ad71006 0x18b401689731a1a 0x4dc17287010e06) (w 0x2982016c1490e3e 0x2bfc38d8a630aee 0x163453e4aff94ce 0x8e45b14c5f8af6)))) (q (q (q (w 0x29f451f8afd1987 0x343455288031dd6 0x221a53ec3330e06 0x29f42bb84e71986) (w 0x2a944018eeb18be 0x1c0c1998aff1a1a 0x374414d4887826e 0x2b8c03286cd0cca)) (q (w 0x346441287690e76 0x1fb43f585af1412 0x34346468e251a0a 0x28445398a0d0202) (w 0x1c043818887140a 0x2982332c71f026e 0x2e0a443ca670e36 0x200c45e842f1da6))) (q (q (w 0x7646048ad70ed2 0x2a942e485b703ce 0x32343d087ed0fd6 0x387444381011a1a) (w 0x317c2bb84e700ca 0x1c0c199841b0eca 0x18d438f81370e02 0xe5c01686650e5a)) (q (w 0x16fc504441b8292 0x29cc0808c8d1c4a 0x1c0c332841b140a 0x52438f81370e02) (w 0x3baa20dc02d072e 0xfdc4af84e7865e 0x353c4bf89390e7e 0x25dc56b88031dbe)))))) (q (q (q (q (q (w 0x38943f68aa50b5e 0x3f140808d0d191a 0xb420d896712e6 0x1c7c09b87010e06) (w 0x298a016c3970292 0xccc0f48eeb0b1a 0x200c1cb8a050292 0x29941208369154a)) (q (w 0x3f64381802d026e 0x106e016813714ca 0x29ec54082411ae1 0x16340f446658dfe) (w 0x4dc1998eeb0cca 0x2a94401802d0292 0x16bc68687eb1572 0x1c0c20d8101191a))) (q (q (w 0x7645c141e98e02 0x294c21b842f1da6 0x1fac3b48ff50666 0x36c455288bd1006) (w 0x1fb46048dcb15ae 0x40464685b71a1a 0xb40f487010e06 0x35c450841e98836)) (q (w 0x27fc2c68a0918c6 0x7a45058c650482 0x1fac2d78ad71572 0x4046868c8d0fda) (w 0x1c0437f87030836 0x7a601683970292 0x25b42c68c2512ed 0x34343f68ad71f62)))) (q (q (q (w 0x259c4b7897312f2 0x4dc380870303d2 0xb601683970292 0xb40f4c137139d) (w 0x17045288cba8837 0x166c49f89f5065a 0x2d4c1f783db130a 0x16344ed873f0d9a)) (q (w 0x52c1b2802d075e 0x30246ba8c8d0b5e 0x194435481011b5a 0x1fb456b8c0f08a6) (w 0x1c0420d87031a1a 0x199631681490e3e 0x2b8c5238b2d1291 0x1d2a3b2c7011a9e))) (q (q (w 0x3f8a443c73f0872 0x120c2a688870eca 0xb94332896b1eba 0xd9401683af026e) (w 0x32342d78fc10296 0x34343f68ad70202 0x1c7c380841b0e06 0x1aa47dc862d0292)) (q (w 0x22f460784530ca2 0x34343f68aa515ae 0x1c04381862d0836 0x274a332c1490e3e) (w 0x16bc44389db0b7e 0x29cc0808c8d1c4a 0x1c043818665139e 0x52438f813705ca))))) (q (q (q (q (w 0xd9401683af0856 0x2cb449f41378296 0xb41d78d4f13b6 0x32342d7814b06ca) (w 0x34343f68ad70e02 0x199620d81010e06 0x361c4e48c651351 0xb41d7842b0292)) (q (w 0x106c09b814b06ca 0x4dc6318664826f 0x40468687ed15ae 0x153c38087030836) (w 0xd9401683af0856 0xe6c0f4402d8296 0x139c4e14137805a 0x24fc39f83f7130a))) (q (q (w 0x1a2c4eb414993b6 0x1c743af41e98e42 0x10c419381bf0837 0x7ac7758e1b1b6a) (w 0x32342d781488a9f 0x1fb456b8d4f0202 0x343455288030e02 0xe6c1d48703026e)) (q (w 0x361c3904149805a 0xa7c32a46658d2a 0x275c4ea862d1ebe 0x3d744e48b571f62) (w 0x38944e947658e02 0x1d9660784530eca 0x34343f68ad70e02 0x5243328703026e)))) (q (q (q (w 0x35fa443c02d0736 0x221c4d4c71f0d16 0xb940a581490cca 0x1d920a4c02d0736) (w 0x2b5c0a48c630cca 0x4043818d0d0fda 0xb41cd81370e02 0x52463186651352)) (q (w 0x40468687ed15ae 0xb94016839b026e 0xb60a587010e06 0x3b4c2e183270bf1) (w 0x184474d8eeb1c36 0x2a944358803117a 0x4de27b81eb0fda 0x55a0a4c4750da5))) (q (q (w 0x154c74d42e5837e 0x1fb4604886b02a6 0x22aa2a9c70306d6 0x268c39f86658bc2) (w 0x2572369c99107ee 0x253a3b2ca830bda 0x29b2443ca630bda 0x26a64c08a8b18ca)) (q (w 0x28365448c6514d5 0x3d02533caf313a5 0x1bf46254a738a0a 0x26a64d48a4894fb) (w 0xeda57ecda10151 0x52c0168aff86ca 0x14742ee8a9a965b 0x1a143168bc31e42))))))) (q (q (q (q (q (q (w 0x2d5e28e8a2a96a7 0x3fea5c1c5dd1455 0x3baa62fc51b2016 0x19419984f71a06) (w 0x8b43548e3098c7 0x1a143168be91786 0x1fa265dc6fd0e06 0x1fa62a385af01d2)) (q (w 0x29d47b4856f1ff6 0x11bc65d8a8d0e36 0x330e29486fd0e06 0x33fe23881230a95) (w 0x1aa4681c22d0cad 0x34b61ad8f669a33 0x13aa6b5c3590e31 0x11c42a54d718036))) (q (q (w 0x17d42f08a2a9aff 0x27d26d0c9591b0f 0x5ac1e48ae119d2 0x1d2c5df899b0802) (w 0x2aa439f8f210d9a 0xf2637e87030bca 0x2aa41b486a91579 0x403a55ec6ff0e06)) (q (w 0x29a453a8f690ada 0x1d2c2008d0a99d3 0x3640d381289b67 0x1594806873f0c2e) (w 0x146c2b685e5068a 0xd161878368834f 0x2e0a6dac5010c25 0x40625c1c73f1346)))) (q (q (q (w 0x1b3c32c4dd38be2 0xfbc4ac4deb88ea 0x327c2d785c10e7e 0x37fc7328a929bff) (w 0x387638087031bff 0x1cea732c5dd1ed5 0x3ac62f78e7b8d96 0x3af600c801b0895)) (q (w 0x11ec23a8ec791d6 0xa3e769828e9dcb 0x72781c44b0ca9 0x3c1600c80110036) (w 0x3d9e3a5841313b1 0x2dba73dc5e91cf5 0x2dbe2f2851b0ada 0x3d9a7b6c02d1529))) (q (q (w 0x2cb47b3cf6d005a 0x178c2c08b9c965b 0x3ca61ae8f28973b 0x39927c5c5230e31) (w 0x34b45824e658bde 0x18b45f48be51db2 0x34b2582c68d0506 0x266c1c482ab04b6)) (q (w 0x10dc273812d063e 0x154604880302a6 0xdac3d087ed154a 0x7ac596802d0e06) (w 0x71c05d820c9f73 0x285a7e0c1af0366 0x3f027f2c247065e 0x11c4724838901c2))))) (q (q (q (q (w 0x1d0c3688a2b17d6 0x3e44ac8fcf07ee 0x24242948fb901d2 0x283c54989d914fe) (w 0x2ada7dcc14b005a 0x20041558aa1045a 0x10c44fa8073067a 0x3ee4200841d195a)) (q (w 0x2c145438fe51336 0x29fc0f589090d1a 0x283c4ec8b2d0506 0x266a19ecf6d005a) (w 0x2a1c4ac8fe51c8a 0x3d742a98f5f01f2 0x2764141833d148a 0x2a4c0f58b2d14ea))) (q (q (w 0xcf60168a7f141e 0x2f947dccd2d0e31 0x27a27f3c6870c5a 0x32243a184530d52) (w 0x3e44ac8fcf07ee 0x14a40a586ff01d2 0x27a60168a451526 0x21ac401854f02a5)) (q (w 0xdac3f68aa51812 0x1c0c7f2899b13d2 0x29fc27b81eb120e 0x3f9c543802d148a) (w 0x20c440c84451f86 0x153432d802d165a 0x283c19e89d90a36 0x402c549433d805a)))) (q (q (q (w 0x32c0db8ac0888b 0xfdc1f2812913ea 0x92431d86a90e86 0x40345c98453046e) (w 0xc9c22285430a8a 0x2ae440184371c36 0x1f943f58aa50fe2 0x2edc7f2836b1336)) (q (w 0x1c0c62f856f150e 0x52c1b286ff0dfa 0x7ac4838a2d14aa 0x1c6c7b48a751526) (w 0x54a222c529005a 0xdac3f68c0918b2 0x50c225454f8e06 0x11ec72487190c5e))) (q (q (w 0x3eac31d48199212 0xfdc32f87430d52 0x2a1c7f2899b13d2 0x3f3c64484531032) (w 0x153c07480f912b2 0x1114522848b09ee 0x29fc0f5814b0dfe 0x1c6c53a8f6913b2)) (q (w 0xb42948a93151a 0xcf60168a0f067a 0x8dc1558e4715cd 0xdac1b480fd045a) (w 0xc9c19b87ef0eda 0x29f45f888c3063e 0x330c3468a87161a 0x28b452a86fd0e06)))))) (q (q (q (q (q (w 0x2764141872d03d6 0xb4596871b151a 0x21ac2fe8e9a888b 0xc9c19b88c10ebe) (w 0x8dc7688a7d0eae 0x3f40768369150e 0x13dc2a981371ebe 0x1c0c2228a451eba)) (q (w 0x241c5168a550dfa 0x2a344ec828303d6 0x2cb40168a750e36 0x1116813836a826f) (w 0x146c7f345538e06 0x2c3411b83448cbf 0x3b43b0865f150e 0x1c0c429855301fa))) (q (q (w 0x15343968907145a 0xb459681370cb6 0x283c53f833d13b2 0x153a2a9cf6d005a) (w 0x1cc45868cc30916 0x1c0c1b58aa5117a 0xb428d872d0dfa 0x100466a866a8a9f)) (q (w 0x206c218827d090e 0xc9c56488090f8a 0x22dc46180090ec2 0x38dc53e823717e2) (w 0x12546618a87161a 0x2cb414886ff0dfa 0x1cb40f58907145a 0x2601681370a9a)))) (q (q (q (w 0x206e2f885df0031 0x20c637e8b131861 0x146c0a58819190d 0x8dc6338e349033) (w 0x20645438b0d1c6e 0x20c42d785c30b66 0x24522848b09ee 0x153c07480fd01da)) (q (w 0x241c5168a550dfa 0xcf409b872d03d6 0x27647b68a0f14fe 0x260168553151a) (w 0x4de2948fc71f91 0xcf61418f291ebd 0x153e20e83590711 0x19022a9c5ef1e09))) (q (q (w 0xcf438c48199576 0x214e343862d17ca 0x1cfa004cf670011 0x1c6c54649e99f66) (w 0x40244cd4ae794ea 0x2b5c6078453170a 0x1c0c0f58d0d0fda 0x2cb4343802d0e02)) (q (w 0x2e146ff8a0e970b 0xb408087010e06 0x2e4e3688a2a970b 0x1fb456b8fb11849) (w 0xa4438087031a1a 0x2e145438a55165a 0x245348a0f005a 0x29fc70e802d14fe))))) (q (q (q (q (w 0xb40048a690202 0xa4424a8c24970b 0x2ede0168b2d14aa 0xe2479082a31ea9) (w 0x159c54387170a42 0x291424585991f62 0x2a4c573814b176e 0x114c6049011025a)) (q (w 0x34343f68ad7181e 0x2cb45c289d91dbe 0x29fc0048a690e06 0x2d322b3c701005a) (w 0x10744fa83c10376 0x302480885670802 0x1fb42e085b10fe2 0x1c0c6868c9f0fca))) (q (q (w 0x29a40808a7f0dfa 0x2b9c2a68f6d0012 0x260168b8513b2 0x27640048af3141d) (w 0x2572004cf6d005a 0x16047c045679756 0x16664848cad0bca 0x18625a6c1131ec5)) (q (w 0xfdc54f86d509a2 0xe043388718970b 0x15451582ab0a3a 0x222436882e705d2) (w 0x1d1c5c289591566 0x108c2cc8f5d1ebe 0x1794554873f0e96 0x24596828306ca)))) (q (q (q (w 0x3db2173c02d1212 0xba415543818e96 0x18641008b671566 0xa0c34680730a0a) (w 0x1cfc39d8909195a 0x3ec47af8a8680e7 0xb43808a451eba 0x2b5c1c080730b33)) (q (w 0x343464f87ed0b5e 0x1c0c1738a690202 0x3db4596828306ca 0x1ce0168a0f0012) (w 0x168c15d816d0ba5 0x2b5c1df83c11b62 0x1f943f68c9f0fe2 0x40468689f50156))) (q (q (w 0x100420e8cad10b2 0x69c3a5871d14d2 0x241c48480730a9a 0x1bf43818a55145a) (w 0xb40a583650e02 0x3db4396865b0c06 0xcf47c540738012 0x18b432a82631db2)) (q (w 0x28aa0d3c2830d0e 0x256428e8c7708d2 0x160407480f9201e 0xaee53e8a8684c7) (w 0xdac55288bd160a 0x24016870304c6 0x3bcc4ac4263965a 0x18ec07480f908a6))))))))) (q (q (q (q (q (q (q (q (w 0x22f43f7887506d6 0x1c4c5868a7d1186 0x2437f87030cfe 0x2cb47af8a871526) (w 0xb8411542e7805a 0x104277844f09be 0xaa471a8a9f036a 0x28ac36c86e30126)) (q (w 0x1c4c28e851f0d02 0x25642f38549115e 0x3e4116899b08a6 0xda456f863b01d2) (w 0x22f43f7887506d6 0xb9c5868a7d1186 0x2437f86fd0e06 0x3d747af8a871212))) (q (q (w 0x2cb41418a9304c6 0x197c15d4263805a 0x33a41b58aa5117a 0x24596802d0e06) (w 0x2a4c131854d0a52 0x2bd47174263805a 0x166415d87010dfa 0x2b5c0808b2d005a)) (q (w 0x343455288bd0fda 0x114c0d342bb8e06 0x29147d88c0f150e 0xb438082bb1fd2) (w 0x2b5c59682830012 0x29a43818d0d0fda 0x1cc0168a9304c6 0x52c1d840099eda)))) (q (q (q (w 0x26016800906ca 0x244ec8e951529 0x2f12004cf67005a 0xe7449b402d9926) (w 0x228a0d3c00900e7 0x98e5fc8b7d050e 0x171c2a2811b12b1 0x1bfc6a242bb8b5e)) (q (w 0x1a14603826285c3 0x31f414a42638c5a 0x69c54a42e7885e 0x1a2c34a848a834f) (w 0xe061cd8a94867b 0x27721d8c1e5142d 0x200c6d941a7834e 0x16663818369154a))) (q (q (w 0x8b411c8b7f1a95 0x1dfa32fc0090b32 0x3b74685876f0606 0x19c63b4880300ce) (w 0x2a940ee81ed1736 0xda450b8d010fd6 0x24a432f892f19b6 0x1c0438184950b0e)) (q (w 0x245419988c7124e 0x14dc66d465f8012 0x13dc4fb8369045a 0xccc32f89250b2a) (w 0x24b448a87210e06 0x14b229bc009073a 0x1fbc42083691ac2 0x16fc39988c3117a))))) (q (q (q (q (w 0x24b449a8cbb1252 0x2438086fd0e06 0x24ba2cac39d0c5a 0x2448a89351fb2) (w 0x1654444c39d0cbf 0x1fac5f08d4a8b2b 0x13dc71a8d370d52 0x24b449a89250666)) (q (w 0x2437e8703122a 0x3d74316867b0db2 0x2c161998e9095eb 0x2bd2596ce3f0e61) (w 0x165629b8595073a 0x25b45208fd9148d 0x14dc2ca888895eb 0x1c40544537834e))) (q (q (w 0x16561ce891e80e3 0x14de29b88898012 0x27de19984f713ed 0x336c4928b7d86d2) (w 0x243818915125a 0x1bfc3818bcc96ff 0x2e6e1208459170b 0x69c5bfc39d16fd)) (q (w 0x14de29b86890d06 0x1ccc18381b91ead 0x2c146858e1b086e 0x2a944388803117a) (w 0x2ede19986fd0fd6 0x37e229bc5371111 0xdac1b4802f01ea 0x24a44fb88898e06)))) (q (q (q (w 0x231c49689250ae2 0x2ffc39089151242 0x15343c780091a0a 0x2f360d3865b0a6e) (w 0x24a41b48abb05c1 0x15c44978cdb124a 0x1c0c6828721073a 0x14de29b8bcd0012)) (q (w 0x14dc341868916fd 0x14de0048595034e 0xe74495871b1261 0x3b925bfc0091577) (w 0x2f362a2854b0a3a 0x151a5f0c5bf1941 0x3c9428d8edb1dca 0x1b345a383f71226))) (q (q (w 0xdac57080e9122e 0x34bc492870313ee 0x28dc48b4c258012 0x27dc73e8ae11226) (w 0x24a400487030666 0x24b44928c250ae2 0xe746978009122a 0x376448b4c2596fe)) (q (w 0x2419986bb0762 0x336c0fa86a90e7a 0x24b44988c25125e 0x24381839d122a) (w 0x2a6c23787e8984b 0x1fa637e87030a36 0x121c18186df0cd5 0x22240dc88150f02)))))) (q (q (q (q (q (w 0x1fbc68584371c36 0x22dc4618ac91012 0x1fa449485bf0e66 0x153437f86fd092a) (w 0x244638921124e 0x38443c044878666 0x7740f688710cd7 0x22243998831117e)) (q (w 0x2edc33689290b7e 0x13dc62986bd0d5a 0x1bf4243848b124a 0xccc4638921124e) (w 0x19aa243c0091262 0x22fc3f788711112 0x1ccc0ee81ed1186 0x24942df84f71062))) (q (q (w 0x121c2b8857b1252 0x231c49089270dfa 0x24b449a80091262 0x30945bf8009122a) (w 0x2f844944487873a 0x336c1b4848f154a 0x24544968935125e 0xe7400486fd0e06)) (q (w 0x16546128b7f090e 0x121e0d380090a6e 0x1a0c3168f5d1905 0x1a24747448f9b32) (w 0x18f478589288a6f 0x2ae429b892505c2 0x1bfc38183690fd6 0x123c4978cdb0012)))) (q (q (q (w 0x197a2cac39d0012 0x121c1ce8595091e 0x123e0048abb034e 0x38943a386750f2d) (w 0x2d1421645958aee 0x336c0e983690cbf 0x12946cc861b0666 0x247c3cb84010916)) (q (w 0x38941ce874b122a 0x16542bb80090e06 0xe6c0d38487091e 0x123e2c48b52890f) (w 0x7bc09c80b105cd 0x9543dd8d2d0896 0x266c4198473045a 0x1afc2db8b8f1bde))) (q (q (w 0x3b4c39981b90d52 0x342c21b87311be6 0x2a943b48803117a 0x24245168a550fd6) (w 0x1c0c66580091266 0x19fa09cc3330dfa 0x127c6dc82e7850e 0x176c38c86150a4a)) (q (w 0x11cc2358a2b1a5a 0x4e41b4822d0caa 0x7f431689090b1e 0x1c0c665895914fe) (w 0x4e600489330dfa 0x6e42db8cd303dd 0x37cc769873300c6 0x22f414d8d0b086e))))) (q (q (q (q (w 0x1fac55287691006 0x1bf43818ccb0012 0xfdc4cd446b8666 0x1fac55c8ff10e7e) (w 0x2a1c3818fcf06d2 0x2564396836516ee 0x7740f686708c2b 0x1fac552846108b2)) (q (w 0xda45c28a171a02 0x241c52a87030c2a 0xccc1d88a870012 0xb230ac36516ee) (w 0x333c582402d87c6 0x1fac3b48871052e 0x19ae199870306d2 0x11d46968b570e31))) (q (q (w 0x7ba338c62d08f6 0x1e1459487b913ca 0x3b4c18181b90d7a 0x22f414b8d0b0e62) (w 0x2a9403187691006 0xda46808a170fd6 0xccc00486fd0e06 0x28ac2eb8bde8f73)) (q (w 0x9fa418c6570d9e 0x37cc18185b70ec6 0x22f46858ed30e66 0x1bf4552846b1006) (w 0x3b4c6f9882c88d7 0x2c414d47638dfa 0x36a40db827f0f02 0x1fc43e086fd0e06)))) (q (q (q (w 0x202421b87d1116e 0xb44fa49319186 0x210429689310b5e 0x1c046c18763117a) (w 0x20c44cd402d8666 0x1ee4338822d0472 0x29542c28cc3148a 0x244998907145a)) (q (w 0x1c0653f8ae70c5a 0x8b44cd86cd0cad 0x19c44fb866b15c2 0x1c0c2478a451eba) (w 0x2b9c31680091266 0x19ac68c8c52891f 0x3d74338833309ee 0x123c5498cc3148a))) (q (q (w 0x123e573862d0dfa 0x166411c8a371335 0x29d43818f7b12b2 0x230c4048db28b33) (w 0x166454985bf0e66 0x123e37e848f14d2 0x29fc1e487011525 0x3ce21e4c97d091e)) (q (w 0x1d1c354859989de 0x28ac2ec873b0c32 0x19ae73d87eb10e2 0x266c0838d951fdd) (w 0x2ba43358bfd15aa 0x1d2c20e842313ea 0x2449989090666 0x3402335c48f14fe))))))) (q (q (q (q (q (q (w 0x20cc3dd81ef0162 0x37cc76981b90b6e 0x200c45e8d0b0e66 0x29541b48a17154a) (w 0x332c1998009145a 0x4e20f7c6fd0e06 0x32744fa41398d0a 0x14ac39989310ce3)) (q (w 0x3a407a8757005a 0x2914235836b1112 0x8fc118899b0272 0x332c4ac81ef0472) (w 0x295437e87030666 0x24cc4848907145a 0x19ac549865b0012 0x25f424783c914d2))) (q (q (w 0x25f430a802d95ce 0x6e46db831c8273 0x2450b8d0b0162 0x200c3f588710ed2) (w 0x2e143818369154a 0x29ca0f7c3331a02 0x3d14257431d9212 0x29142c7831d0956)) (q (w 0x3404229845900aa 0x2af45348333170a 0x4e453f80091266 0xb45bb8a8715ce) (w 0x28aa09cc36512fa 0x3f64549431d8bc6 0x69c0168a870272 0xb62438a0f12fa)))) (q (q (q (w 0xa54451801f00cd 0xf9c6348b051d8a 0x27d418384010606 0x200c7bb875f1a16) (w 0x7b44ac876910e2 0xec43f58aa503ba 0x243818369142e 0x4e6199890714aa)) (q (w 0x29a47b4847b1f71 0x3da42b982ba8763 0xaee2a685bf14d2 0x1c642a3811d1a59) (w 0x29a47b483b10ae6 0x15f413143b18a9a 0x27dc09c8a45045a 0x28b431683b11112))) (q (q (w 0x1e3c38e813f120e 0x153432d880b0ede 0x4e630a80091266 0x2ba451585e91f0d) (w 0x1d2c2b284230a42 0x242409c8a7f0af2 0x4e60048933027e 0x29a47b485730ac9)) (q (w 0x1ccc46187ef1112 0x241c51686fd0576 0x1e3c0048933027e 0x186a131c54d0cb6) (w 0x32b45748a2b0a06 0x1594290874b0846 0x2a4c1318a7f0af2 0x283c48481a70272))))) (q (q (q (q (w 0x24cc016813f12fa 0x34b209cc009090e 0xe243b98067003e 0x1984200875f160a) (w 0x2594685827704f6 0x7b43b488711006 0x34043f58aa503ba 0x243818369142e)) (q (w 0x7e199890714aa 0x98e7878c5f0915 0x24499813f003d 0x16bc0838c9e8763) (w 0x2d1c1fb873b12b2 0xec411c899b0d9a 0x24499826314d2 0x2ddc00f4263951a))) (q (q (w 0x24cc09f836504c6 0x32aa00fca8d0012 0x108c656848b15d2 0x29fc2bc874b0ad2) (w 0x4fc4be8909003e 0x1cca00fc0091266 0xda455288bd0576 0x2449986fd0e06)) (q (w 0x3c3c3f4848a84c7 0xcc47bb43b18ae6 0x1c0c6d481b70f02 0x2e3414643c98dfa) (w 0x27d4061854f07c6 0x3d44ac8f890792 0xec45348ccb1112 0x1fc440487ef06d6)))) (q (q (q (w 0x266c39988b71186 0x98c5bb82390576 0x29541b286fd0e06 0x4fc4be8907145a) (w 0x7c54980091266 0x15e46248568803f 0x4e400f8a7f027e 0x2449981a7005a)) (q (w 0x27c200fc487141e 0xe6400f402d8be6 0x7e00484871266 0x1d1a061c0091235) (w 0xb8209cc7210cee 0xccc1208edd1852 0x27244e7896b13aa 0x290c2c98fbb0b16))) (q (q (w 0x4e4521426392c6 0x270c061827704c6 0x98e6218a428273 0x154a146c70316f9) (w 0xaee554873b1db6 0x273c55c863d0d52 0x2e141b484590fd6 0x2cc44ea8241051a)) (q (w 0x290c4e186ff0e06 0x27543418e6c851b 0x3d7414689db1fb2 0x258c52182631392) (w 0x2e6c4ea41398272 0x162c4e489cf12d6 0x258c09c85931f76 0x103209cc0c31486)))))) (q (q (q (q (q (w 0x7ba131c7030482 0x9c19982411b76 0x98c19980491a02 0x1fac4388495170a) (w 0x2754120870306d2 0x69c09c89c31a5e 0xda20f7c01f12c6 0x1c0c4e489f70d3a)) (q (w 0x4478f426397fe 0x10840af8f870bd2 0x19d43a58be30ad2 0x57e2a68b3314f6) (w 0x265422c8b6f1321 0x1aa439e83e5131e 0x1fac55c863d1fe2 0x57c1208b8506d2))) (q (q (w 0x109a0afc6ff0e06 0x1d2c2b4813d827a 0xa3659986e30cea 0x274c2ec85e91e31) (w 0x2ae431e86a90e76 0xa3412083690fd6 0x1bfc381826302be 0x15fc3908bff06ca)) (q (w 0x3c620afc0c30272 0x57c4b142639346 0xa362ef8ee482bf 0x10bc0dc83030835) (w 0x1fac4388a171b76 0x1c0c1b48aa51006 0x1140318769052e 0x1c0c1b48d010fd6)))) (q (q (q (w 0xccc0d381390a9a 0x1a740f7801f15ea 0x196c09c80c317fe 0x69c00f81ef02be) (w 0x1164642897285c3 0xdac31d80e908a6 0x230c45e87ef10ea 0x2cc44bc88b514fa)) (q (w 0x1c0c170897f12da 0x30c09c857f0dfe 0x69c00f81ef02be 0x69c611801f1386) (w 0x4e60fd80a88187 0x30c00483ad1235 0x6445240c3803e 0x7be12e8b8882bf))) (q (q (w 0x2762170cd5b0ded 0x246a00fc0c3003e 0x24061c3970756 0xec6579891a8013) (w 0x12721e4c3971235 0x2400f440d89de 0x186c252848a8013 0xb3616682ee8837)) (q (w 0xbbe23d82690cad 0x2762235c8770e61 0x2bcc0d340098012 0x20416b401f803e) (w 0x361c39f40818d82 0x220d3c95907de 0x34e437a4009803e 0x257451b899e803f))))) (q (q (q (q (w 0x123e23d8bdc890f 0x1b9224ec5bf16f1 0x9dc2a7457d8092 0x17842fa8a028c2b) (w 0x4400d815e8cc3 0x26fa335c5ef02bf 0x49c6dc46778012 0x18c4173469d822a)) (q (w 0x93c12f88a285cf 0xa2420c83888dcb 0x11e623c80408def 0x225237ec3291ac5) (w 0x2db237fc10d022e 0x2a52380c24108b2 0x46c37f4703873a 0x1ba637483688dff))) (q (q (w 0x11c0258ca511f1 0x1d8e7c486e88e3b 0x1dbe0eb81e30ebd 0x32da3c7c0cd0f21) (w 0x10da3c8c5c1020e 0x32f405447b98652 0x1c23ddc0130306 0x12c2ae404d809a)) (q (w 0x12144a4404b808e 0x2c605887b480e3 0x316a3f4c1f30355 0x3c12405caa11562) (w 0x3a3455b48318bc2 0x4e60f9813890ef 0x1d7a0f9c44f1151 0x90455b48898662)))) (q (q (q (w 0x130e26187509153 0x38a245acad513bd 0x171c7da49318c42 0x1d8c1a68ef892d7) (w 0x1fa60bf87e88ec7 0x27c611c8b8719ed 0x2a124fbc5ab0a4d 0x1c1480d4a178bba)) (q (w 0xd2443b4a738e12 0x29f62f9902a90ef 0x34aa542c11d1145 0x91c1b84a8d9b52) (w 0x2af65d589f89577 0x27e404f833b133d 0x11ec21f4ae795aa 0x2ba670485f8887f))) (q (q (w 0x151a57ace9d0f01 0x215a599cf3d007e 0x263a5a3c26b04ae 0x18fa5a9c99708b2) (w 0x1b347984b5788c2 0x3c10e898c96db 0x26363168e270cfe 0x2dbe00c801109d5)) (q (w 0xa2a5bbc0b50f69 0xa2e33f867b043a 0x12225bec4c70c85 0x1a0c4c64b7f9ada) (w 0xe601c847e931b 0x154a150c1dd0541 0x9941bf45538bba 0x95c13588a2970b)))))))) (q (q (q (q (q (w 0x2d5e1218b569713 0x26325cdc5111919 0xfdc4c14bb79eba 0x7340c74bdd87ea) (w 0x420e6c3cd07a6 0x147428f844f1ba6 0x8d41b4407780ee 0xce47ca4235919a)) (q (w 0xa06140867e8673 0x2e6a5f0c0f51c19 0x13dc4e34b9b81ea 0x3bec37449c78d76) (w 0x1952374c7810ebe 0x14747594c258d0e 0x31260eb86e89853 0x2222244c8150911))) (q (q (w 0x20243f784370ec6 0x22263688740902b 0x12246524c598bea 0x1a2c31882808913) (w 0x3d47318be08503 0x316e60a8a4897c3 0x151a62fc3f52025 0x12062378be90902)) (q (w 0x2df2633c70313b9 0x303c4904b7d8982 0x111e22384431436 0x2e6a642c8cd06d1) (w 0x8c46cf4b9b869a 0x404120805f00ca 0x17840af4c89804a 0x13d43084c938bea)))) (q (q (q (w 0x3e845f64c9f8b7a 0x168c2e94ca19a1a 0x14440bd45d39b62 0x2e1c2164cab8a1e) (w 0x373a65dc3290472 0x2a847da836b0b6e 0x330e02c8158997b 0x280a667c6cb0e85)) (q (w 0x2c542184cd38da2 0x33562248d8a962b 0x3182674c0211d85 0x37146304d019562) (w 0x333e2fa8cce9a57 0x345269cc2ad05a5 0x3fc6614d15813e 0x35160238f8e9987))) (q (q (w 0x34564cd8d1512b1 0x39c04985250031 0x35860c18fc11eb2 0x215a6b1c1e70f01) (w 0x215e4af826504a6 0x964127825f0ff9 0x9845a3425990ae 0x1b96372897c84bf)) (q (w 0x326242bc5b70e65 0x94c4514b478a1a 0x88c2284d6d84ca 0x362e1978e749b07) (w 0x14b26cacf110a65 0x5f4073452d832a 0x17ac0da40e78282 0x5f65668aea8283))))) (q (q (q (q (w 0x32f65658ed31979 0x17240808cf508b6 0x387c640445b9916 0x62088c93f0222) (w 0xd0a6cfc5db0bd6 0xcc46643438586 0x36ee032829a9b6f 0x37160c18d9f035d)) (q (w 0x373e22184490c75 0x35066a58d410cf9 0x116473b8ec90f91 0x37661098ddc9ba7) (w 0x37766858b4517d9 0x626f2c1d91bc9 0x367c6f7cf590126 0x444132837d1142))) (q (q (w 0x367e49f8985013e 0x2e526f9c2651901 0x61c2ed81af0402 0x27c0888d9f06fa) (w 0x261446e83f106a6 0x367e2f68baa8223 0x27326fcce3d176d 0x17a44444dff8da2)) (q (w 0x263c7e58b6e9c1b 0x640088d7096df 0x38463548eaa9ae3 0x25c270ec2cf0da9) (w 0xf94706873f0bb2 0x364c5f684551962 0xcdc1938c489c1b 0x20243f7842f0862)))) (q (w 0x3b8c6f28f069893 0x7646b14e1f919a 0x3bc07f86249ac7 0x38a622c8f130c76) (w 0x77c07d883f1835 0x1b3455781ee907f 0x155f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,974901),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(15,111229477430258939705786416),(22,9335025395927688126617),(28,1026932878649893005),(37,1540295950055694343),(38,905319193217540233),(45,10330505473189352775685),(51,9740205143287027277828),(52,193140408490553001469529890820),(56,7379400247656378327068),(57,139654688333848),(58,941344691298836612),(59,65289853522527713026613382),(60,900812294652559497),(62,90673421170501635002310673),(64,11068393247788337758237),(66,25942680003083386629978382538154258800297690316804),(68,56825417187140972093513861),(76,14942214005766452543494),(79,102815948365981),(83,846779546229547167),(84,95668115996806),(88,1947304454500553425822304320954374),(91,980554900165229981190756499462),(92,128451320029296518781566984),(97,16711688216),(107,124824616366432827151122451),(112,117658147291287),(115,63475357839827164751626387),(136,68008977255361106969722908),(140,13134644785965663854597),(155,121510330073116),(156,783714856385847430),(158,532372252379549026161985265815),(160,68009641365157813406564492),(161,118210789040275),(162,819742003801809042),(163,963857191877664914),(164,69219120699712135027204243),(174,631424684228144656839748559031),(175,119860458881048),(177,10330460425648139870228),(180,17047150773),(190,1445724208050642973),(192,990912328638914717),(206,1121526064956645539),(211,139104865493020),(216,1031445275377049801),(219,96725650673923516201844767),(222,76171514163677233965932569),(229,8560320691625230835845),(230,65893393987040003075834002),(232,7010586994713040208025),(234,85837127659277656353087508),(244,1121515066686251110),(247,9335097462319832473769),(249,66498779121444518171295876),(250,3984960646211776692265),(255,196266785415204),(261,1008911880453062808),(263,3984960646212179370025),(265,1333091880732483592),(274,11544125607),(275,70126147164367078200500387),(282,983017480915911197967628943364),(285,10920688689159931633669),(294,90673421260580225223573545),(300,815242252061605928),(303,1031423831544315944),(305,9335034389382376636596),(311,1026919682631073957),(314,869298094726373530),(318,1324083581899038754),(319,1324114368627269666),(320,1121523314097201315),(325,70126220951332925597876389),(326,1031445824998514845),(327,517249969381954759364457372192820938555398),(336,123616244075262640916799494),(349,139104060350560),(358,584364524919202901947091009676),(367,71636086715060426458071173),(368,1657464857853296688),(369,11806353092075116109849),(370,10330460425648139870216),(371,1044962120432017571),(375,8707894651364685750405),(376,1031427131153162388),(389,123709488275654),(391,1391681011582804004),(392,2398315446752919101445),(394,131403183644834),(395,8338788606713825362083),(396,140200484659367),(398,1117016417478852821),(405,10920675176161690656776),(412,56826413392396192471875724),(413,1387137825308483604),(414,136904835653801),(416,105564995944616),(417,58035339221018021035573392),(418,4612172462716038299684),(435,160950945412883540674370338836),(448,17047150761),(472,140200685797400),(484,136902150914072),(500,66498742336053757865033852),(518,1477295581642129416),(519,170161455769596328516097280782108167839750),(525,8597218689972501536928),(532,6087718304690961907720),(543,8449568168491303059590),(544,89070240825411),(546,77072599961546025733398548),(547,1531340431739609141),(549,887298196832829572),(550,109412279795844),(551,950348591616016516),(552,1022406185653944452),(554,16711630906),(557,8458074315425119599540157458620422),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(565,4612235516962333802532),(572,69218567076679453313663109),(574,76473118411316372855619747),(575,1026932878649892996),(576,571997517122971441599870042246),(579,1144053408941309980),(580,970648358311206202707257393174),(581,15436677319),(583,8449581680390569140357),(584,15436792007),(585,89070240825351),(590,1711436584387780667),(601,14942340130748496445506),(602,923326993851793540),(604,986377388634980484),(605,89070240825423),(609,269896318663066720822047588356),(621,8154384221869138354346),(627,1441205211434950681),(628,114912656949392),(629,900808995714924616),(630,3579091728801162666009),(636,3578997151557035933713),(639,12396644407632368042000),(643,123159329734856),(644,140203705983159),(652,14647120165776485146642),(659,981902380739747986),(662,102761830983068565259853837),(667,136904701649097),(669,136902151045160),(679,1148520721598955670),(681,1139533865859850336),(682,136904230830144),(691,1144053408338501660),(693,990909029164417171),(702,30830486299435568262791184),(714,9408961000907780841655),(716,1657456068538499120),(722,128150638308093626264731674),(745,57828314142947229433182057222967091220),(764,2150175607069896720337866078683142),(767,1576312652513886238),(768,1576312102422495262),(778,1148520721598824487),(786,2048768509300306193827614299308036),(789,14647192232167689969698),(793,126459139874978),(796,3791275063645512537353416850561782706618810372),(802,17047691328),(805,1031439776610664613),(815,1391648023146528800),(816,1139532214645792832),(818,9335047913376606036052),(821,9335047916675744858136),(822,136903627808966),(824,17114259514),(827,17047126135),(846,7859128224800230776966),(851,4605269957576641661647759859619637851299495942),(856,208915598762085),(858,208915598762029),(873,1139527264494059564),(878,4612172457770047873065),(880,1648378493627318318),(882,1116992224464355368),(883,16040902830),(884,51177326554227825285614408649511403526),(886,3791270979592536053018604915250385118984011782),(891,8523238035801391882390),(894,2398315445104255696916),(895,729669461565677652),(896,30528513261097222461005844),(897,17047150745),(904,15938536383717355175986),(910,1540348728224423943),(935,1139510223138218132),(936,207996898847158477818741964804),(937,1211524377943007266),(938,14499438098204019703812),(939,14647012050793696116740),(940,263423613822098648064228874757448870350895880211578884),(941,1441292072853569568),(942,14794766178158820032578),(943,14610172612439680614406),(944,15089733908562725355524),(945,119997251088368065889673222),(946,1144053408404865052),(947,11400650846886330859556),(948,3481897),(949,11400650838089163898900),(950,3547417),(951,119686534126683053747314694),(953,3252489),(954,3318025),(956,3219725),(958,3350797),(959,14351918195407746891782),(960,14462598659850004201478),(961,129660319644891343849947155),(962,14794640053176776130566),(963,124834135071054884078067732),(964,15089787958356128956422),(965,15385134061506068627506),(966,15532708014095745040434),(967,1703885825068828578299368362262532),(968,12544222867120810532893),(969,3252501),(970,212945635287622766310694371332),(971,1148536666665304247),(974,1265564827779670048),(976,1955580069388444925960),(977,3449113),(978,3219739),(980,3350811),(982,3416349),(984,3514653),(985,3547421),(986,1947304454500553425822304321011718),(988,1441187617906696224),(989,3813556047655863219273580453986451),(990,11419197076555677939049360733958707010131013451780),(991,3252517),(993,3252519),(995,3350823),(997,3449129),(998,2531625),(1000,3547433),(1001,3186987),(1002,3219755),(1005,3350827),(1006,3416365),(1008,3481901),(1009,3547437),(1011,2398315446753187594260),(1012,56826413320329801267052684),(1015,3547445),(1016,3383611),(1017,3416379),(1020,23576378033472625478598662),(1021,3350847),(1022,774708206148550700),(1028,3547457),(1029,1878051627853062164),(1031,3252549),(1032,3318085),(1034,589382020818824303714407374620712511971334),(1035,36264825269981099208242023842620071410161684627460),(1036,11400574281844173340708),(1037,121510330343571),(1040,3449161),(1041,3800484190580992712724),(1042,3514697),(1044,14352044320389790793794),(1045,14499618272979467206722),(1046,14610298737421724516418),(1047,2150173130585465956269840052797468),(1048,9335061429123290472544),(1049,15053020595190753755202),(1050,7464194158209324258287834796113936),(1053,3219805),(1054,11400416626716331769881),(1055,250090185208498724753669038102),(1056,3449173),(1058,12138489076939800231958),(1060,3383639),(1062,13023932792477858709526),(1065,8523427203480563409065),(1066,3481959),(1067,1711436586065551445),(1070,1765463836863447070),(1073,139648849559684),(1077,3514721),(1078,1026909785281298532),(1079,194068164771872),(1080,3481969),(1081,208915598884909),(1082,3449189),(1083,36876591371245432701624356),(1086,35667370448773167937355846),(1088,119860458913820),(1091,9335047913369357680668),(1092,1139531665762648237),(1098,954852191243370580),(1099,810737003167514676),(1102,15237560108916392214578),(1103,864780198695960640),(1104,100066430959748),(1105,136350314676356),(1106,729666712316706840),(1107,1134996176338190460),(1108,1387164214527172649),(1109,119860996178004),(1110,76472970819351584565772488),(1111,990909029164671124),(1112,119697676230353639839383581),(1113,208915598516253),(1114,11364059142792415715348),(1116,4612172460518827106333),(1117,1148521271623344298),(1122,1008898681950707761),(1124,527425932905113608858195280020),(1126,14647012061241271173124),(1130,1148520721598988442),(1135,1441205211434917905),(1136,1603350193599184932),(1139,76170185836009530773053573),(1141,14631403655),(1145,972895730300870809),(1147,2535571098588731946571302363709446),(1149,139651399295057),(1154,10920927381589718278152),(1169,25692072022796068251238425),(1176,13134644787066249257001),(1187,105564995911839),(1190,15385147566806989709348),(1195,1661854653530554376),(1202,1333101226581344292),(1205,15385147560757058314260),(1208,119860459012136),(1222,616563963479765780579032154280),(1228,1035945573583085612),(1233,16980222140),(1236,76775202215699647589425177),(1239,119860459110452),(1251,13577258555143807836205),(1254,14631403702),(1264,980563363679120083354257047618),(1265,837758600931737658),(1266,208915598630941),(1267,208915598680155),(1268,139102516641974),(1269,1711436585126076507),(1270,3121449),(1272,2398355981899217051668),(1273,14020912673431214268436),(1274,1523770),(1275,963886882651070610),(1278,1603338098971090985),(1281,119860459208768),(1286,623990696393527666154492207129),(1291,1139532216055365696),(1292,1035945574925262912),(1294,3023145),(1296,32644576126734451198951449),(1298,1657384041869320233),(1300,13134568225872583958569),(1301,16644784332),(1303,3726625146244608368665),(1305,139103523274924),(1307,139103590260893),(1313,126458199982199),(1318,8449563617055335612444),(1323,1062976521022054601),(1325,138553096503420),(1327,69823804835322751310135459),(1331,140202766508128),(1337,554002134572900388),(1342,76473155304806720170336404),(1346,9150544416351278243986),(1350,3568225410830828503389053222119651370225238022),(1356,175926223028269),(1357,8449599696438547857609),(1358,3579051196404516331545),(1359,1013405584475791494),(1360,3416373),(1361,208915598770235),(1362,3449141),(1363,139104060186805),(1364,139104060448981),(1365,2150158270771006118228631549427716),(1366,864796144299327633),(1367,9335097462319765364905),(1368,3416405),(1369,77076068507949713904205980),(1370,1950094376940470304),(1371,169328750534692),(1372,3481957),(1373,1387164214124453908),(1374,1144053408338255930),(1375,8449626716386507464867),(1376,1582191371073917402547305542893572),(1377,2629929),(1378,126459139874981),(1379,1026915284316102803),(1380,3383655),(1381,3416445),(1382,3121473),(1383,37783433305407044301864985),(1384,32644723678178389057110048),(1385,209461327675424),(1386,169328750534676),(1387,3514709),(1388,3121461),(1389,37783433354950488090910740),(1390,1387164214124494889),(1391,1387164214124494893),(1392,1387137825644060713),(1393,12101501001654193168409),(1394,7859159751647963676829),(1395,93096659790488945385873428),(1396,3300661392367683694741657975685453377106477062),(1397,1711436586065502237),(1398,990910679572750483),(1399,93393246190384046278090777),(1400,3121467),(1401,17114341559),(1402,20771337609745775615846075549136060422),(1403,22064667280065436634521622),(1404,29319144589002841736323097),(1405,118761685950662),(1406,1076486766456979590),(1407,1116998271979683893),(1408,124259512524978),(1409,1441187617638162457),(1410,13577299087540454170665),(1411,11585253403306211369010),(1412,208915598639181),(1413,13134644787066249322537),(1414,138555109965933),(1415,88521357598816),(1416,102766996638913338410704916),(1417,194072191909980),(1418,194068164886560),(1419,4612172457769041264672),(1420,3136320309993406652420),(1421,2089023),(1422,139102516641949),(1423,1878047777414856729),(1424,8302007727800892760212),(1425,125908175700131),(1426,8560320693827207323812),(1427,138554371711148),(1428,2150158270771006118235229424582662),(1429,7464194160325719286939221154316294),(1430,563017031013466160),(1431,71334482607099957166186636),(1432,136904701681880),(1433,68916741670855888258506900),(1434,139102986444981),(1435,37782658411531216999448588),(1436,7859114700806403817619),(1437,567045152502920110435027959940),(1438,954858789118541908),(1439,71335183677958597983772873),(1440,11342651456),(1441,1139536614571606189),(1442,2629941),(1443,103367511472574634396393545),(1444,2531629),(1445,2629933),(1446,1117009816449163413),(1447,3984857048028190998536),(1448,1531271707766587412),(1449,8412616112100734443564),(1450,139103590424749),(1451,13134536697925339521029),(1452,990912329042010260),(1453,17114341563),(1454,3416421),(1455,3023205),(1456,37783433354926297895436300),(1457,25692367184208747146018841),(1458,27404360062709763976092039114932252269254893764612),(1459,105015240040582),(1460,2924885),(1461,187470289600532),(1462,139103590375597),(1463,76473302829213116002795564),(1464,8560320698775009566884),(1465,12986944727638283100185),(1466,1878069770600488980),(1467,1947311891812675323878802223988742),(1468,208915598639163),(1469,1711436583582261277),(1470,1603336998922854436),(1471,252561531298705554139634515972),(1472,16980222149),(1473,139104865657020),(1474,6936791021115491385477),(1475,176475173322772),(1476,1117018613817319570),(1477,6936791021115491508372),(1478,846779546565206189),(1479,1062977070912282820),(1480,196266382622740),(1481,1139547061073166509),(1482,56826413405900393277423750),(1483,1535756613347213332),(1484,136904768659657),(1485,50583239565331),(1486,1013427027905683616),(1487,8302007727800892956829),(1488,139102986346653),(1489,139103321890973),(1490,139103321948317),(1491,6085460710890110692861538700902412),(1492,75263602228335191608819848),(1493,139102986395805),(1494,139102516633757),(1495,16980082781),(1496,2031679),(1497,208915598680141),(1498,255045572327589054522597621764),(1499,616563963479774794375490879656),(1500,1139536614571483293),(1501,1148522920890466438),(1502,1387141124380196884),(1503,139102919499930),(1504,855786745685713050),(1505,8707908163813708046537),(1506,6899906537417474179206),(1507,208915598639155),(1508,855787295844180131),(1509,196266382737444),(1510,1031445275444158612),(1511,3434420939639644749683349256953638294986473476),(1512,12545173125541533229081),(1513,860289793879400594),(1514,837765198806908986),(1515,1657384043010334737),(1516,1391681010508931092),(1517,1603340847884836900),(1518,1139514620110077996),(1519,990912329042010308),(1520,382843355279015955),(1521,120411020517574),(1522,8560320698775009304709),(1523,124259244089522),(1524,1040457422299799716),(1525,1139531116543770772),(1526,1387155418031357977),(1527,9335174021313602289812),(1528,37783433354953237272592409),(1529,14021128846213328445476),(1530,4612235516959917588528),(1531,881488572200419183259267137589),(1532,1040457422434017446),(1533,1477234008990990344),(1534,1387141124380270633),(1535,1121523316177952921),(1536,1603349094557589540),(1537,114861087508179586625798180),(1538,2629913),(1539,8560320698774203957381),(1540,3514649),(1541,71334187369106840803901597),(1542,1950085029682266120),(1543,12544168821175362166809),(1544,8707903660214080315556),(1545,10330505466592283009044),(1546,136904567357641),(1547,84628386370159656615223316),(1548,138555176689788),(1549,12544240881519320178708),(1550,175926222856224),(1551,107606942186582415216246804),(1552,1603338098971156525),(1553,2089190),(1554,8523427210626449350820),(1555,13134568224771998818340),(1556,1139531116745236628),(1557,15385071001764564074516),(1558,22065294469363942759276564),(1559,1441187619047448601),(1560,1585320401322975264),(1561,2695489),(1562,1337604827618082848),(1563,84628386424220445135052825),(1564,1031448573240443021),(1565,8449455562006669402260),(1566,2398292924906760044552),(1567,17047691445),(1568,71334187369105191335133341),(1569,136904701575369),(1570,1026915276597567525),(1571,1955517018993661739016),(1572,8782533445845597685855752194072582),(1573,208915598884965),(1574,1603350193599430724),(1575,869292046472691846),(1576,1148517970739388562),(1577,563017030879019056),(1578,4612235508165166907412),(1579,37783433354947741056475161),(1580,1139523418284466333),(1581,1144051209919463496),(1582,102770058275970783453151252),(1583,139654956753053),(1584,1531291499445788692),(1585,3578997150460208816153),(1586,3726625148993387438105),(1587,2080921),(1588,855787295844049043),(1589,4612172462718655553572),(1590,534854480019477870189562601570),(1591,17114259623),(1592,139652809531549),(1593,65289853454974268908798100),(1594,57430876315714855898464410),(1595,8301994210404001357972),(1596,17114259615),(1597,2398292919958219440136),(1598,824256598410518567),(1599,10920927384338698674184),(1600,842272647731773588),(1601,9408884439714182512823),(1602,119997251088368065553940484),(1603,614085967448973804700899147924),(1604,462798143642090709674493337666205410992134),(1605,563000536660877337),(1606,3394583760614417907732),(1607,1121520016703504534),(1608,20771398447066532342024390612902699014),(1609,1139532212296941592),(1610,12618104424505784590406),(1611,68311208692245968312369315),(1612,103367511472574634396368969),(1613,129665264115498192266797076),(1614,17114292407),(1615,1585320400853245984),(1616,983017481616946023962465476614),(1617,1657384043010400304),(1618,12618104419007823659030),(1619,208915598639149),(1620,169334790332466),(1621,10404346509172259651611),(1622,1148522920622030982),(1623,5756068744873541566485),(1624,1026915284315185189),(1625,4612172462718655569965),(1626,995415928669397190),(1627,1531274456680013844),(1628,12544673261168878067794),(1629,19647332203718386087362580),(1630,69288544791962579870113434342940262404),(1631,66800678661077631243796642),(1632,138555176222772),(1633,10330559509787811454981),(1634,869299743993495686),(1635,1040450275608436886),(1636,202326179184688),(1637,4612235504314728464413),(1638,8707908163811694452905),(1639,1139536613564973213),(1640,973128469002902271657532473380),(1641,9335119974268373672000),(1642,1603406818917769252),(1643,1657464863356223536),(1644,124258908168355),(1645,8412471985915394564120),(1646,972895730301067417),(1647,104465887019143),(1648,106115154411564),(1649,11363649242107861958661),(1650,1603340847750209572),(1651,8449410519962276364451),(1652,1582216129874555527191914881294342),(1653,10920801279150615986201),(1654,60453006050484584177803289),(1655,119997251088368065889599494),(1656,13208400242012121243686),(1657,75264192591702293503836308),(1658,1878047778421514265),(1659,1441187619047579689),(1660,1860053724232704050),(1661,2150098839976533167854894152990724),(1662,262472608100405034160608231430),(1663,8117540287063193264261),(1664,1878068670753316884),(1665,1062975421309026341),(1666,136904768676041),(1667,136904701567177),(1668,13134536690777708666916),(1669,175926223028265),(1670,1387155418031472665),(1671,1445684620799877161),(1672,2398355981899552628777),(1673,1117002661502328841),(1674,9150427333206057779228),(1675,2695465),(1676,1031448572636012581),(1677,9335119980317432512564),(1678,1121520017039089824),(1679,911234489611508778457467584558),(1680,12752093228),(1681,10920801280799883427865),(1682,10330613552982870097937),(1683,16980344941),(1684,9187550532427432140966),(1685,3791295484243229327861710073166652096009961492),(1686,136351724232836),(1687,136904567349449),(1688,1333157301674344456),(1689,13208400238163696074790),(1690,9408812373322172383384),(1691,128456928663761964417753136),(1692,11068816619138860818468),(1693,1121496922730168344),(1694,136899398631448),(1695,202326179414064),(1696,7464543298409599800248604806119472),(1697,123314344747336099095494722),(1698,25994783020972103023345680),(1699,17047691433),(1700,1603389776018030628),(1701,1121526065091354788),(1702,7379562355799399538697),(1703,12544222866021097381913),(1704,32644576180791392233455645),(1705,2810137),(1706,11843246591220134420505),(1707,136904701550793),(1708,1008892082800304153),(1709,2089071),(1710,233663334547504),(1711,13134568224772871004201),(1712,304929558425733114329430414417468262088851),(1713,118477608307068424572575750),(1714,139102919499964),(1715,11400619322788585160774),(1716,2398342471100536193044),(1717,124258908332215),(1718,1116992225001382034),(1719,89463204114834492072730649),(1720,119860459274312),(1721,6896682826795324079514544788078605),(1722,153933305774087),(1723,1445687919536087081),(1724,13135468948546837192740),(1725,1391638675888308232),(1726,136902151077932),(1727,8117540287063193190533),(1728,136904768757973),(1729,1022407834921386116),(1730,229256563998828),(1731,139104865722525),(1732,1531277205727518740),(1733,1657385142790397997),(1734,195720251220004),(1735,16644579511),(1736,2031809),(1737,1387155418434150425),(1738,881516070650809633274893729812),(1739,14610312254268725903426),(1740,136904567431369),(1741,138555176788092),(1742,1121496923803910184),(1743,139103321940125),(1744,139104865722396),(1745,1531276106215890964),(1746,10330604558978157584404),(1747,9372085521109073895524),(1748,1441187618846269481),(1749,1441187618846138393),(1750,186922681524244),(1751,2515281263158786803703400460992540),(1752,1531270608053706772),(1753,175938973737001),(1754,1013430876934611145),(1755,119988433544700833395154950),(1756,801729803912790148),(1757,10920801280799883444249),(1758,614076294861681134167680811156),(1759,153933775577095),(1760,18444864046566870888793636277804122116),(1761,1333091880732508165),(1762,68009014171355707654439059),(1763,1441205211435089949),(1764,1333156202632519718),(1765,10330469437794794242065),(1766,1603340847750127651),(1767,195720318328899),(1768,105564659392553),(1769,250089580302831017679363710996),(1770,1013430876867469472),(1771,1441292072853545001),(1772,89471357796391453502808072),(1773,1441205211435089945),(1774,25692072022792768911081497),(1775,1010261835289819438783794733076),(1776,10920927381589449711621),(1777,1062975419295498403),(1778,119686534126683053747281926),(1779,124259512541362),(1780,89464237222583958740738073),(1781,8560320691627646886052),(1782,3791507817615253956627998588333557120564887568),(1783,66498963701488990584733843),(1784,6572233602312347882243692461105177),(1785,842272647731642501),(1786,1441187618107891729),(1787,1441187617638129681),(1788,616563963479824333971391955112),(1789,1445702214193946649),(1790,8782476496976976179004525519249414),(1791,1139541012483850413),(1792,20771236167982662500094916836267859974),(1793,1657463763710623792),(1794,11585104749883086422047),(1795,100067706298500),(1796,1333126515751460900),(1797,1603340297994346537),(1798,51180409903912041617042725877588492313),(1799,309521886043776919736875819033),(1800,13135149190224514818089),(1801,124259512262803),(1802,37782658542144952981594137),(1803,37782510914149167776735257),(1804,9187527986383426224180),(1805,175928370536465),(1806,130307430383661),(1807,29233467167557698008823380608488263713645146456068),(1808,563017028999684137),(1809,84627943648315082530856985),(1810,136904768757975),(1811,70126220951332925597876386),(1812,3969995447304090084824900767981379097775513606),(1813,169882935853115),(1814,4612122914324446879769),(1816,4612235516959112183844),(1817,4612235513110821486633),(1819,563017030543646756),(1820,15238159087667168165958),(1821,2892057),(1824,123315045840711636725891138),(1825,71335183677954748685951124),(1826,139102516519069),(1827,1764762774112797123438590556241924),(1829,262469585527588075253608267780),(1830,10330361346456203501573),(1831,1013430327178862752),(1832,76472970796833586428920008),(1833,819743653069250706),(1834,1607831799772512281),(1835,123709823844385),(1836,102761830983060319459549189),(1837,25692699171557228517990405),(1838,176480005865580),(1839,3023169),(1840,176478864670768),(1842,139654957080789),(1843,1441205211435089951),(1844,138550948839547),(1845,990910679572963476),(1847,7708078285741688073339318464585778),(1848,119860459159610),(1849,202864257794080),(1850,1657385142790258733),(1851,10920801290145732263961),(1852,1139536064815923381),(1853,139103590686925),(1854,29319587364910404303454237),(1855,10330613546385800347668),(1856,15167824019),(1857,10367601642015057035286),(1858,292182262238213470250569220116),(1859,176478999117872),(1860,1049464070926041191),(1861,584377824689863854081204355237),(1862,11400637341584805478450),(1863,136904768757961),(1864,1657385142522028080),(1865,140203169145015),(1866,17114644663),(1867,13171304057792448725017),(1868,11806353092076257017881),(1869,1585320401457192992),(1871,1603389776487817314),(1872,4612140911130032021512),(1873,75264340179174479430852809),(1874,136904567234713),(1875,35667370426252419813392432),(1876,108203214782563297027350601),(1877,13134568225872584024105),(1878,84628386370166254490329113),(1879,23576378033470976211156998),(1880,139103590588621),(1882,15237506057473788264470),(1883,990910679707459780),(1884,9335174024613210726569),(1885,12618104422856248696902),(1886,981896882174345348),(1887,12101528036447238037572),(1888,14315015690164528848900),(1889,1582216129874555527191914881269764),(1890,1040435979809480854),(1891,119860459249796),(1893,12101528030949210136584),(1894,176479871082532),(1895,1711436585126092892),(1896,563017030409257008),(1897,25502392427),(1898,63140865323836744350787136037151031302),(1899,103367511432038389123375129),(1900,8523427179288354660498),(1901,139104060399829),(1902,10920927384338698674214),(1903,563003285439946777),(1904,136904567357609),(1905,419240837358325359305714266051415610802180),(1906,125908712857797),(1907,119997251088368065554096134),(1908,1121520016568877213),(1909,1441205211434975257),(1910,1121517267924459668),(1911,3434420939639401343435736071774076892465905668),(1912,11953940565911115702281),(1914,13134568224770857803817),(1915,13135468944696331903012),(1918,118477608307070073638617094),(1919,13208400238163494576175),(1920,139102986395821),(1921,574473397570256385799292502148),(1922,123159933714528),(1924,175926222757905),(1926,14020912673430744506413),(1927,968391031162069145),(1929,107606942218116409841975316),(1930,11363649242107258019859),(1931,7859128224800969097373),(1932,981896881436541108),(1933,8043699249427864813717),(1934,120960977117331),(1936,1139547061073256666),(1937,2150185509078721673959301611405318),(1938,954846687443263509),(1939,1026919682362613907),(1940,109413689352324),(1941,84628386370172851560062996),(1942,7084364974254185283648),(1943,1878051627987542036),(1944,139104060137645),(1945,544758907139085341769740632196),(1946,954868685662224433),(1947,963875884916981809),(1949,77076917049169904617586839),(1950,68916741670855888258367620),(1951,68916741670855888258441364),(1952,140200014643334),(1953,1013430326775750810),(1955,11363649242107862163476),(1956,140204444147770),(1957,1148554806459080827),(1958,140203169136814),(1959,17114644654),(1960,139102986395829),(1961,139104060088493),(1964,66497819940297229112336524),(1965,118761685827763),(1966,14362935495),(1967,1040457421292904614),(1968,8707894651363880632489),(1970,1040457421293019305),(1972,136353602519124),(1973,17047437516),(1975,208923115102300),(1976,208915598770259),(1977,139104060186811),(1978,8449581680390569533588),(1979,8032626513990533241755717719015430),(1980,628940037776913479627451900052),(1981,3579060210200035606557),(1982,66499000599488434212601996),(1983,1116976276176281621),(1985,9297974259800998035580),(1986,567044548187548226914440323212),(1988,119988322805682997972582406),(1990,1878057676240756781),(1992,93546062451159088094922321490890741448934485527674884),(1993,8080529691580627828893),(1995,37782916774040687840886804),(1996,175938973736992),(1997,900819983783895049),(1998,982944340645534065972954054660),(1999,8449455562006669320340),(2001,8449568151997353664669),(2002,8449599694786998206597),(2003,1531339877957410836),(2004,9408708775686597656746),(2006,12544200348022960726041),(2007,9187509993982599512265),(2008,102762421292397422382063641),(2009,139103053717686),(2010,1878069770264682516),(2011,76473007690308537896304796),(2013,136903761911961),(2014,2398315446753187569689),(2015,1067479020399337635),(2018,1035945573314650152),(2019,139103053717532),(2022,7859128224800969089181),(2023,1117014211944939548),(2024,8449622213886928822429),(2025,9335119972063175688236),(2026,9187509993982599438484),(2027,810740296265924657),(2029,995395581529194524),(2030,13577704458238510768176),(2031,309521886043776930732528926745),(2032,900819987810918469),(2033,1135026411431264342),(2038,139104865755357),(2039,139104865755324),(2041,564565343267803042475728511001),(2044,1391704096830160904),(2050,842273197890117764),(2052,25692071982258723265708057),(2053,139104865722581),(2054,990910679573217413),(2057,139654956810397),(2058,9335065932722917834780),(2062,1711493214941192314),(2063,1035946675981164744),(2069,76473155304808919395377300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbe2e486c30e5d 0x2c2717c08f1145 0x1c1c69540b1808a 0x28ac04781409a57) (w 0x31a416188a3153e 0x27c4848f93079a 0x387e1a58e1e8283 0x2fb470f803317a1)) (q (w 0x20243f788411a1a 0x241c51688c3117a 0x3ec0a94bd194aa 0x78c21b4e1f83be) (w 0x38f60b583ce9c6b 0x12446783330535 0xd341b54e3f808a 0x14ca731c0f51c93))) (q (q (w 0x18b40f74e6d8e16 0x381e1a88e0683df 0x3f3201cc4d70071 0xd6480244d786aa) (w 0x1bde1ac86f69d3b 0x2afa2a9c5e50aa5 0x1a3c7514abf8c5e 0x2d1e38d8b469d47)) (q (w 0x3162612c62d1849 0xd740734c5987ee 0x2f861a68be081cf 0x3de26e2c3e31b89) (w 0xf8c3dd4eb3813e 0x112622486248f77 0x2dda312c0ad19d1 0x2443b4b7789c2)))) (q (q (q (w 0x5061f1814090ef 0x205a644c0451911 0x11431248178012 0x446088893e8c4b) (w 0x33a61f383e51275 0x7320f7c68703dd 0x1ae46ca4ec9858a 0x2ddc37d4d9588be)) (q (w 0x4400d8db89de7 0x39607289f69df3 0x14c4789850f0c71 0x8cc1218ab116ba) (w 0x11647118dd30f36 0x16bc65b423381f6 0x18e611486328487 0x34e0dd80d31a89))) (q (q (w 0x35b24fbc2830711 0x1f1c4464dd39b8a 0x3c1e2008cf69df7 0x3c2e09381151149) (w 0x184a6b0c81b1ac1 0x1cdc37d85af09de 0x44c09188a49e23 0x2fbc5c089709e3f)) (q (w 0x2afc00d4f399852 0x3b942a5811d089e 0xb9c4514f458a3a 0x3d5601f844a85cf) (w 0xc72542c10f1509 0x1b14707431d8bae 0x167428985569c1f 0x4034089844a9eaf))))) (q (q (q (q (w 0x40347994f638a86 0x3d9e1948c3c9e67 0x77c07c8b870861 0xcdc27d8ed0970f) (w 0x3db667c87e49da3 0x15127bcc1230369 0x3b46774f639ec6 0x35027c0cee71f12)) (q (w 0x39dc14d822d04ee 0xccc316868300ca 0x3e1e31386669a83 0x5027c5c3df15c9) (w 0x5064cd89591a2a 0x3d9a6e9ca9f1ba5 0x35b478b4f8f847a 0x16dc2878c549f2b))) (q (q (w 0x6d46e28e2e98ab 0x1d826e2c09f07c6 0x3be6098cc301de 0x3e2a717c3511f45) (w 0x91c7de4f8b86a6 0x3e46234fa1865e 0xca461a89049f47 0x9046bd88a8986b)) (q (w 0x3eae11c8c469af7 0x37127dcc68b0e41 0x2bbc6c94dc5969a 0x19461a4aef8a1a) (w 0x3f0619b86e8986b 0x1ee27e1c34b0ea9 0x35242564fc9968a 0x1c4c3188f329a93)))) (q (q (q (w 0x3f3612083709f97 0x40342a184691d8d 0x3bac5a582d29d8f 0x3f66317869c9697) (w 0x5027f2c5530e7d 0x374c1bf414186a2 0x24240a08d150832 0x25644cd83f106a2)) (q (w 0x1c4c18e8a9a8283 0x18bc5a6431d8b02 0x11bc5928b710a92 0x2d342b581f28833) (w 0x1a4c0e5841904a2 0x25f220cc46f1212 0x3456199856b871a 0xeda6e9c70d0c81))) (q (q (w 0x3c8432b8f611712 0xc7454d851f0a3a 0xc7623785e50b02 0x3d86009800b1149) (w 0x1d5a7f3c10706e1 0x9141b84235846a 0x3fae11a8fe98212 0x3a361a48e8d15a9)) (q (w 0xafa745ce8b0ca5 0xb5c16a822f0d46 0x36de6db8bec845f 0x2c2242bc72510ad) (w 0xe444ea4b098b92 0x3fd661d8ff1950e 0x266c7fbc3911309 0x3b527fecff51ff7)))))) (q (q (q (q (q (w 0x34827ffc8571612 0x1b2439b4bc19782 0x34861c889d28d93 0x1d2c0b4c16913b9) (w 0xb4c0158082a003 0x8a438c402b85aa 0x1d241e68527062a 0x4002114cf9318d2)) (q (w 0x172436445278802 0x400618a85088d93 0x400e090826b06fd 0x2cda090c1211709) (w 0x3b546fa4b37847a 0x2e167698b091652 0x37d62718ebb149d 0x25d269ac5771a69))) (q (q (w 0x200275dc9b31fe6 0xcdc1888437197a 0x322c2e4810103ce 0x6e40df8e849fe7) (w 0x34346db8b509d0b 0x230c45e87ef1082 0x3b7c53f50058202 0x3b7c4e950079376)) (q (w 0x6e40b1500f9342 0x404645e8ed482c7 0x215c40188bd1709 0x405e7da8800970b) (w 0x406622d884b168d 0x35d20e1c1c31d09 0x1c762a6871d1aa6 0x2fb26a9c4e51be9)))) (q (q (q (w 0x37d611c824d1692 0x37d40ec81e71d5d 0x37d635f81010dfa 0x8fc5658b091979) (w 0x10dc3f38e859002 0x22f45c24eaf8666 0x277280dcaa5170b 0x3e147b550219636)) (q (w 0x3e4c634812b007a 0xf8c5e28eb3011a 0x3abc545899f03a6 0xe6c4c08e011bea) (w 0x322c2d785cd12ba 0x14a40a5902106b2 0x28d44888a5d121e 0x10044fc8a950202))) (q (q (w 0x149c4df8edf1506 0x406c6c9403d9636 0x28d401e8403080a 0x2c6c4878a5d137e) (w 0x17040cb403d8a4e 0x1c1c38586a6978b 0x3a6c03480270a62 0x5646d686010c1e)) (q (w 0x1a63c288611b12 0x18064ad85eb1501 0x3be2353c23d052d 0x143c2974df58032) (w 0x37d64758df48a1f 0x26aa6c3cd871741 0x13f43084e018a6e 0x3dae7f78a7e9d5f))))) (q (q (q (q (w 0x1f94080833300d1 0x1fb44358ad71812 0x233458f406983d6 0x3e1634a8d04963f) (w 0x15c3fb8b1f1001 0x15e3fc84091c36 0x144415e86a51139 0x1a46ef87d5000a)) (q (w 0x2b5c3c087891a8a 0x1f943f690090166 0x15c6c983491ad2 0x5640a981630012) (w 0x1b2c5c740578202 0xe6c4bb40699702 0x219c30540b38472 0x17a4368873a8813))) (q (q (w 0x2a2c6788a908c17 0x366468383070606 0x388c6e58a491a8a 0x21fc3cd81631c3e) (w 0x2452e8b9b1016 0x2ec41cd89810202 0x408453c8527137e 0x2a0c2d787651636)) (q (w 0x58e58d803d152e 0x26a41078d071521 0xf9436689f91516 0x260401e8a970a52) (w 0x2a423b2c6a91636 0x36646838a8b1842 0x2d8c3f58a491572 0x1d944cf823917da)))) (q (q (q (w 0x26040b1873f0e76 0x26fc5d88a830736 0x2a5c8108a790a4e 0x15a0b1cb1b007a) (w 0x20043cd8eeb05f2 0x2c6c51a8a5d121e 0x159c4fc405783d6 0x202c6c985af0b82)) (q (w 0x4040b180571542 0xf454b8527137e 0x3ec0cb40579636 0xd24646416383be) (w 0x26fc4fc810105f3 0x1cec1fa83e70b5e 0xf458d8a970e7a 0xfa22b3c0570a1a))) (q (q (w 0x52c80481d30736 0x27741a4803d0a52 0x1ce44cf8b1b13f2 0x26fc80983e707ee) (w 0x2ec401e8a9718be 0x159e58d895d0ace 0x267c1cd82391301 0x1fbc4fc8bed1e62)) (q (w 0x32344ee88470692 0x16bc29389bf1f5a 0xf458d8a970e76 0x3ec5d880570a1a) (w 0x38f40b147658ace 0xd1c1a487b313f2 0x16bc7d68c8d108e 0xf454b84010e7e))))))) (q (q (q (q (q (q (w 0x159c07d80570a1a 0x58e58d8527137e 0x77c37e839b1301 0x2a5c4fc83e5133e) (w 0x277407d8bb1007a 0x2c6c2b38527137e 0x322431e47f782c6 0x4c4224839b1302)) (q (w 0x16e42e58a8b1c3e 0x1b346048ad71572 0x1fac6468e5b0f42 0x364c1a483f90fda) (w 0x58c3fb83b90806 0x26fc33b81c313ba 0x10ac3b286a90a4e 0x2c6c54b8a5d121e))) (q (q (w 0x2ec402b850d007a 0x159c07d81df0326 0x2a4c5ba8a7e807b 0x58e2908f4280af) (w 0x186404680c705e5 0x2c342d7899b04ce 0x1cc439986a90d7e 0xccc21788011596)) (q (w 0x108c6568727153e 0x242464e874b13ea 0x276401e89590ad6 0x35b410f9000818f) (w 0x10740748c6906fe 0x20044fa80571176 0x7ac56784310e4e 0x31c1a8803d14fe)))) (q (q (q (w 0x31e54989d912b2 0x2fd20e1cad30e61 0xfc44cd832f0d7e 0x25641ef89f50e4e) (w 0xb2c1154527807a 0x31c2938a928acf 0x14c33a8afc818f 0x34d4210841f0e8e)) (q (w 0x258a293c74b1c4a 0xe44063856b8746 0x2c546184677818e 0x36646fc848a8ecb) (w 0x2004565901c8fef 0x1c9c01e8333085e 0xa440a58d350fee 0x52c29389f50a52))) (q (q (w 0x37e2293c0c70cee 0x149c4e847f79b32 0x26140748ff48a4f 0x200435f86b716ea) (w 0x10bc58b835307be 0xccc0f585bf08aa 0xf453cc9d31c2e 0x24fc33b80c70a4e)) (q (w 0x2ac041822e8a4f 0x8a43798bbb0dbe 0x44416786bf0476 0x23741dc835307be) (w 0x156c0e085fe845f 0x36644e48485168e 0x8bc7348c4b13aa 0x15342948a4313ae))))) (q (q (q (q (w 0x12cc3ec86030a1a 0x1d7443088290eee 0x215c4e589c51da6 0xc04015422f9612) (w 0x1bcc5dd86e10156 0x44416786bf0452 0x44646e835307be 0x39a462587f713a9)) (q (w 0x1ddc117865b0222 0x2c2425988291116 0x1f2c43888571da6 0x201442487dd1596) (w 0x342c3ff88011006 0x14a44e289cb0666 0x19dc14880c7007a 0xf453c85270a9a))) (q (q (w 0x44649f8677018e 0x126c0a684ef1621 0x143438d84850ab6 0xe44088414d83a6) (w 0x31c1c889db018e 0x369442f85fe818f 0x3b54802885e8223 0x16dc2e4842f0bfe)) (q (w 0x322c400879b1b4a 0x2744080845b2032 0x236c4e589c913ae 0x180c69a89a1138a) (w 0x8a6245803d0296 0x1a541d7422fa01e 0x403c180c58d0e42 0x8be215814b045e)))) (q (q (q (w 0x149e2bb8fb9075d 0xc9c7ff90050ebd 0x2004218842f03b2 0x27244e8845b1fe6) (w 0x26844e288db1396 0xf4215814b0a4e 0x8bc807830108b7 0x31c215814b13b2)) (q (w 0x17fe8028de4845f 0x35d40198a551979 0x2fb440187a319ea 0x20047da85c91542) (w 0x80465646778202 0xc9c5e88ed48eef 0x10bc2db85c903b2 0x241c33b8c8b0862))) (q (q (w 0x26ec01e8a55145a 0x1fde2bb87968cef 0xf4217839b1fad 0x3bc13d8d6290bf) (w 0x3be03282130536 0x1bec2958dcb09fd 0x1adc31087370c76 0x3bc4d58d99136e)) (q (w 0x20dc1cd89611fae 0x2c24769882b1066 0x1e8c3e5887110ae 0x200c4028b5d1596) (w 0x26b4301885f1002 0x38a2077c9a711ae 0x26b46a089b70d6e 0x2c2470089a711ae)))))) (q (q (q (q (q (w 0x2b2c3e5887110ae 0x200c4028ab116ba 0xe6c4b08d0b1002 0x3be01e80ef1372) (w 0x25d2295c5ff1da9 0x106c3fb45ff9a16 0x3d0220dc5771c4a 0x364c7a4463b8402)) (q (w 0x320a41bc8011542 0x14aa42fc6830c5a 0x342c193896f12d2 0x172468e85ff0e3a) (w 0x2464585af0b6e 0x74c217839b0202 0x14ae01e843103b2 0x1a0c316815d1661))) (q (q (w 0x19dc29580ee82bb 0x31c33b80ef106e 0x3d2c56740ef845e 0x14ae803803d136a) (w 0x303a2ffc7271d19 0x2104686870f1b6e 0xc9c5c28de5154a 0xf4218842f03b2)) (q (w 0x3b7c47e8a511446 0x1c3c72c8cbc8cef 0x2b2c5f68d0d1612 0x19dc4008aa11562) (w 0x4045118a5111fa 0x8bc077852b1dbe 0x4b430a40ef818e 0x364c0aa829b08aa)))) (q (q (q (w 0x200c55087a30f96 0x3d32117c1011002 0x3b8c22a82f5083a 0x2b5c0a642f59b26) (w 0x1f943f68849104a 0x2a3c20d8a7705ea 0x8c45188a591216 0x7640e98b63047e)) (q (w 0x194117842d03ce 0x2a4c1cd897f0666 0x14a4506815d007a 0x536549839b12fe) (w 0x2a240aec2411bb9 0xf40a68a471b32 0x276c549839b12fe 0x3f346f8414d937a))) (q (q (w 0xe6c4bf8333153a 0xd2c29887611026 0x16f40ac80250e1e 0x1f2c7318bed1a1a) (w 0x2a84558880b0f46 0x2a4c21888011006 0x53454081eb13b6 0x242c51889bd0202)) (q (w 0x9601e80c701de 0x25641c88ba3127d 0x2012063c0251746 0xccc7828eeb1aba) (w 0x1aa46c383a312e2 0x2e8439e89a30bc2 0x109a077c02507ea 0x31c077414d8392))))) (q (q (q (q (w 0x3be3a98082818f 0x362c16b8dcd1c12 0x8f435d89fd0d4e 0x10c40f58f04845f) (w 0x25641c8893e85eb 0x134427440c7818e 0x268220dc619155a 0x2a7c00f452b818e)) (q (w 0x1d2c3a384230db2 0x236440288710bda 0xcbc2f6873b0d52 0xf42178ba517ba) (w 0x14ac5d28bdd065e 0x7e063893d004a 0x26ba298cf85075d 0x386230ac5f50bc2))) (q (q (w 0x3e14682896113fa 0x26aa33bc9c71356 0xe6c6978961153a 0x3b5a33bc677136e) (w 0x1d4e38d8b2b0bfa 0x34fc3a483851a51 0x166c3a989b90c5a 0x21244d388d71a36)) (q (w 0x10c440288710ffe 0x1d4e19786a903d6 0x1d4c4db8bd7045d 0x258454e8cc31356) (w 0x19dc4d9839b0a1a 0x1cec5ee86a9065e 0x1f7449e80250e7e 0x1f2c3d1880116ba)))) (q (q (q (w 0x21ac64f880510e2 0x10c440189bb100e 0x26d4295803d03d6 0x9430a80c7003e) (w 0x27d200fc0c7127a 0x106a063c03d1246 0x2702117c74b1baa 0xc6c213441b8692)) (q (w 0x1d2c11781c90e8e 0x14ae1238c26845f 0x18564c98a3d14e2 0x18545a88fe113a9) (w 0x72430c46158202 0x2ab418d84e9084e 0x185473d874b0e8e 0x2b5c55c89d90602))) (q (q (w 0x8bc68687ed0fd6 0xfdc39d841b0d52 0x52c5d285ed1b3e 0x274a117c3650856) (w 0x343455288031bb6 0x8bc01e8bab0836 0x202c40082f48c2b 0x16bc1178101007a)) (q (w 0x24fc30a85e10bea 0x34aa117c01f004a 0x36ba17ac7290e56 0xefc1e086a50b46) (w 0x1dda2fac2f5113a 0x1fdc3a58d1d00a6 0x354c2fa46158bda 0xbd458381628beb)))))))) (q (q (q (q (q (q (q (w 0x32b430c85031456 0x17b4301872d0e96 0x58e5168a551212 0xae415885a31bd9) (w 0x36c417a83bf0782 0x58c53a850d196e 0x10b40e981d903ce 0x266c52a8a2d065e)) (q (w 0x58e301872d007a 0x216c65585d31919 0xf0415887850f4e 0x79c1a482f5077e) (w 0x3cdc17ac42d03b2 0x23e45278a1f1326 0x94396803d0856 0x1f943f886030202))) (q (q (w 0x2a9440187ed15ae 0x17d22e9c01f1b26 0x143465b8db1088e 0x200c0b186150ba6) (w 0x1fc44248c0915ae 0xd243f287ed154a 0x367c1fb89f51b26 0xf4294814b174a)) (q (w 0x40400480250e5a 0x58e301822f003e 0x174e65680c50c25 0x1d2c2bb8d1d00a6) (w 0x14dc37340538fee 0x1d2c4a487470846 0x1fb44aa8ad71836 0x25041fc8d930d9a)))) (q (q (q (w 0x1cec0298951193a 0x4041b2842b0e7e 0x14c2f4901480a7 0x7c012816312b2) (w 0x7ac0634053845e 0x376c53f416393de 0x58c6c98aa51006 0xcbc17a4163807a)) (q (w 0x2b5c3f287f10202 0x23f45288a230fda 0x364c55288031bb6 0x20c439f42f5807a) (w 0xbd44ca83f718b2 0x364c55288031bb6 0xf464e816308aa 0x8bc00f80250e5a))) (q (q (w 0x3274063402580a6 0x8bc02980251ab2 0x5f4218401f803e 0x10b46028e22804b) (w 0x50c33c8de680a7 0x14842d6818d06ba 0x153c1a883f88287 0x2aca0b1c28313ee)) (q (w 0x19c20b1c163071a 0xf454980250e4e 0x3a544ec417d83be 0x200422c8c2a845f) (w 0xcbc2ba842d148a 0x140c543899b0c26 0x1cec3548e7b0c16 0xbd40a18a2a85eb))))) (q (q (q (q (w 0x1d2c656841d084a 0x50e7f687471212 0x11240b18d5f12f9 0x16e4230812d0262) (w 0x1e8c65b8b511c3e 0x20044018ab116ba 0x182c4cd832f085a 0x2954483842b097a)) (q (w 0x3ec117814314ea 0x1cfc01e819303be 0x27640be873b0d52 0x5f473d8a87003e) (w 0x291217ac01f13b2 0x2a1c1558aef0d1a 0xba40f7828300aa 0xfe44be83490f42))) (q (q (w 0xc7c68a83331376 0x3ec0ef81930856 0x128417341ef93ea 0x2e2432a861308e6) (w 0x291429286850a0a 0x25f43168e230e32 0xd441f981630daa 0x364c70f89bb025a)) (q (w 0x20044018aa10f46 0xbd451581ef085a 0x1d2c20e8cad13ea 0x2424215873f0e76) (w 0x5f4117814314ea 0x64c0ef80fb13b2 0x5f47f6803d003e 0x371a0a1c01f13b2)))) (q (q (q (w 0x3ec01e80571002 0xfcc701405794fe 0x32436c838d0682 0x1542778cad0e8e) (w 0x184403d8d150e96 0x21ac0cd89bb02b2 0x1eb440587a310e2 0x20044018805100e)) (q (w 0x170402b89d90862 0x77c01e890914fe 0x52c0a1820b01f6 0x15e215801f0326) (w 0x10c40128d011001 0x50e0de80258b9a 0x920b1c02512fd 0xf400f81df01f6))) (q (q (w 0xccc0298a4682fb 0x58c0be81bd1d1e 0x3ec0ef803d0746 0x8a20f7c057003e) (w 0x10ac02b830108b6 0x7be0f789db0296 0x2752029c33300a5 0x272c4e489630466)) (q (w 0x82e6fc89c511b6 0x14a461183a30a6e 0x442114c057003e 0x1e8c5a38ca11b46) (w 0x200c4248aa11562 0xcbc21687ff1002 0x27543488aaf130a 0x27144d089c91046)))))) (q (q (q (q (q (w 0x274438e89d70c06 0x290c07d803d03be 0x7c2458d35075e 0x15c114830103de) (w 0x37ea088c14b0856 0xcbc612842d08a6 0x3ae47af8985053e 0xc9c7e0422f807a)) (q (w 0x211c40487ef085a 0x275441f8c1b0266 0x272c4d089c9045e 0x77c01e89c511b6) (w 0x3d744e8820b01f6 0x8a418081110a4e 0x14a4215814b03de 0x14a088c057003e))) (q (q (w 0x2dba029c1df007a 0x15a0f7c98f0da2 0x15a105c1110722 0x25d2114c1110736) (w 0x122c3fb8a3d00a6 0x2ad2117c057003e 0x14bc17c88471fae 0xe1c4fa8c8f0a16)) (q (w 0x184c2d7874b083a 0x77c01e87f7094a 0x1634390801f01f6 0x15c0888229045e) (w 0xccc32f42338416 0x26cc4ba8a711f9a 0x8a41178d990466 0x7c07d81df007a)))) (q (q (q (w 0x8be105811100ae 0x8ce4b08aef12f1 0x2ac46c98c1b136d 0x8cc711879b1542) (w 0xcdc77e423381f6 0x387c216882b0266 0x227460488030e52 0x172c3f287ed154a)) (q (w 0x94523429f8b72 0x77c01e816300a6 0x16bc7db416381f6 0x364a155c96105f2) (w 0x26ac19982e78cbe 0x32744fa82ab00a6 0xf42158d9902c6 0x7c07d81df0326))) (q (q (w 0x1434105811100ae 0x3a3a155c229045e 0x15c00f8163037a 0xa7a0b1c17d0452) (w 0x383417c83490c42 0x25844bc8fc512f6 0xf4467896f12d2 0x14342a680fb03be)) (q (w 0x37346e086f482fb 0x1cec5d486a909de 0x4cc09880550b1a 0x26ac4db85af08a6) (w 0x387c0ac8dcb1986 0x2d446d887871aea 0x21c46c98dad196e 0x2a845588b5d0f46))))) (q (q (q (q (w 0x1ffc4008803100a 0x8cc0be8333085a 0xaac0b18c9d13ea 0x8bc2a6850d0452) (w 0x7c07d81df007a 0x58e105811100ae 0x9630180251fc5 0xf401281430e41)) (q (w 0x15c00f80fb03be 0x25d465d8fd2804b 0x39ec2bb8e8b1366 0x18d43168b310d06) (w 0x50e29b803d0a52 0x940a185951d75 0x7c07d81df0a52 0x14dc088839b0416))) (q (q (w 0xd9a012c05702c6 0x26ac19982410692 0x217c119896d1482 0x15347ae8c9d13ea) (w 0x58c1cd8537004a 0x77c01e81110416 0x9602b801f01f6 0x25da088d0170861)) (q (w 0xe8c0a1ca3f00a6 0x9402b801f1a0e 0xf43b241639846 0x341c4e485c103be) (w 0x308c02b801f02c6 0x21ac61889aa82c7 0x10c440088071016 0x14c44e985c102fb)))) (q (q (q (w 0xf4215814b02c6 0x15c00f80fb03be 0x3cbc4004163804a 0x274c2e089d10862) (w 0x7c07d81df007a 0x2c5a0b1c02502c6 0xf40be41bd8d6e 0x5f62e080fb03be)) (q (w 0x82e0ef803d0861 0x2ac46a7850b1935 0x77c1058801100e 0x5f60be857b01f6) (w 0x82e02b839102c5 0x82c0be8d070285 0x15c00f8c230736 0xb9a0a1c163004a))) (q (q (w 0x5f601e89b5118a 0x10b2114c1df018d 0x26cc7eb850d1aaa 0x32744fa817d0452) (w 0x58c0a1820b0736 0x7c0ef803d004a 0x2b3439b401f80ae 0xa6c13d8e46804b)) (q (w 0x14244fa40578426 0x196c37341438db2 0x5f600f89dc82c7 0x82e00f8a950722) (w 0x5f60be801f0701 0xf46858e851bb9 0x7c51a8a5d121e 0x8e424342298202))))))) (q (q (q (q (q (q (w 0x29244d48b6300a6 0x14e00f89810a52 0x14c6cc815d1515 0x5f44c08229152e) (w 0x2a5401e820b137e 0x16bc6d34053803e 0x3f3454b899f07ca 0x3b7c65d80c71016)) (q (w 0x260410589bf0202 0x10c44008aa102fa 0xf40298a8303d6 0x96c020401f803e) (w 0x2b2c601403d80da 0x2ec0d7405396ba 0x3e344ea406d8366 0x1a2c348880113ae))) (q (q (w 0x26841978d81086e 0xe8c4e7898513a6 0x2fcc4bc40bb803e 0x8b412f8b5d1596) (w 0x10dc7c5851f1002 0x160c19783af173e 0x25fc4bb895f0d7e 0x52c4ec80bb12e6)) (q (w 0x273a05dc01f0856 0x15ac4ec40c7803e 0x27541238e3682bb 0x39a44c289a113ae) (w 0x36047dc869113b6 0xebc4e980c70b06 0x52c05d89d902ba 0x91c53940bb8856)))) (q (q (q (w 0x1a4427789d518a6 0x360435f832f0c3a 0x274c4d085e70b06 0xe8c0e989cf130a) (w 0x25da0aec9db003e 0x27640ae89731dd2 0x2ee00f80bb03a6 0x139a0aec72710e5)) (q (w 0x8d20becaa51006 0x20b4105c36b01da 0x170c2d987090e46 0x2c5c5f883111542) (w 0x139c35f832f1002 0x236c4e2822983d6 0x26844ed89851396 0x2ee05d89d90ad6))) (q (q (w 0x2e842f983a312e5 0x13dc43882e0845f 0x3bac4e48233900a 0x3604197858713a6) (w 0x7c4e786910e42 0x7a211ac73b0d52 0x273c4e985831842 0x2a9455c880309ce)) (q (w 0x27541238ab70fd6 0x26845d689f5046a 0x64c4e789631fb6 0x2ec4ec822f0e5a) (w 0x114c5fb40bb803e 0x26120f4cd8117de 0x214c80f40bb8176 0x97e28d856d1fa2))))) (q (q (q (q (w 0x79c20180fd1ddd 0x10dc54c8ad5156e 0x1fc440487ef036e 0xcbc39888b71186) (w 0x27d439383490d7e 0x28b452a8907193a 0x266c549838d1376 0x82e466820a853f)) (q (w 0xaae416872513c1 0xa7e05d829f12f9 0xb4c173c2ff1bc9 0x20243f18437085e) (w 0x1b147868ee71186 0x3d9474942f5848e 0x97c18e8f5d0e96 0x3e4c6348ef884bf))) (q (q (w 0xf9c1ac841d199e 0xc7e6518a44863b 0x10642cb41b18362 0x152c237831e86cf) (w 0x6c41b38d6901d2 0x7ac19785f30296 0x26ec273880510e2 0x29fc00f8a69071a)) (q (w 0x1d7442d85d48363 0x7c74d8c310b3a 0x1a4c59f431f83d6 0x1b0418f8a450832) (w 0x27d40d886a90d5e 0x139c403886b063a 0x10ac0a5825f14fe 0x28b452a89090326)))) (q (q (q (w 0x7c53485f30e5a 0x12fc22e8ec28363 0x28aa12fc6430dea 0x29142c08b9d1c9e) (w 0x1e2444686e104be 0x1d6c0e981d903ce 0xb5c16982b90562 0x21c4401832f17b6)) (q (w 0x1fac55287e11572 0x327435489f5156e 0x295448381931552 0x97e123801f14d2) (w 0x22ec156832f1695 0x5f455b431d87ce 0x29fc123831d13ea 0x26ec0d88a8704be))) (q (q (w 0xa7c2f98d27071a 0x7c4be8a691336 0x2ec1cd817d8176 0xcbc73084e68363) (w 0xc3c17a425f89ee 0x2cb43828ea6853f 0x1d2430e86d909de 0x10bc21b840103a6)) (q (w 0x21c478842f5865e 0xc7640088051596 0x1fdc4ba848505ea 0x25844bd848b0012) (w 0x179c1c88b3112da 0x7c4b985831b32 0x8a46ce42f5865e 0x25a44b782f512ee)))))) (q (q (q (q (q (w 0xa7a17ac6bf119e 0x233c4b4896f065e 0x258417a89790d8a 0xe444b08cb10722) (w 0x2ec0d8897f05ea 0xe6c4af41b182fa 0x6c60d880bb02fa 0x7fe12381ff1841)) (q (w 0x160c6c0864d0a85 0x25dc11984e6853f 0x14747d7896d053e 0x25cc7588971065e) (w 0x8ce39d86a9003e 0x1c4c38b8a5f089d 0x7a445681130246 0x25dc1568d570b06))) (q (q (w 0x308427382d312f6 0x1f8455c8803065e 0x32c41b487eb154a 0x1aa4119897904de) (w 0x25842f983490e76 0xe6c4b988d112be 0x6c464e822f13ea 0x2ee00f80bb02fa)) (q (w 0x26820bec1891145 0x1a441d189d51f42 0x273c4c289d31b02 0x24f20c4c93f003e) (w 0x252c49d82290746 0x6c64ad89451196 0x9635f802509cd 0x6c44ed85c7130a)))) (q (q (q (w 0x62605d89d90312 0x15c4390833d0cd9 0x7a605d893e8363 0x8d2114c5871829) (w 0x26847d089d51f66 0x7a406383a3130a 0x1d1a063c18913b2 0x258a0c4c4f71992)) (q (w 0x2b6456a40c7818e 0x82c45841e996f2 0x20041228aa11596 0xcbc35f84371f7a) (w 0x241c063838d1376 0x266c4be8a2d14aa 0x2a4c05d895903be 0x8d62c0847e845f))) (q (q (w 0x2e0c14fcab30e95 0x8bc00f8a69071a 0x8be06380bb12fa 0x8bc063839b12e5) (w 0xe6c06342f5803e 0x3e44f9431f845e 0x2a84565839112c2 0xcbc35f84371002)) (q (w 0x24e40ef822f018e 0xcf618f895f0176 0x3ac41b3c5dd12e1 0x1d6a119c95f0466) (w 0xdc45528803065e 0x258407c82331962 0x77c19e897f0722 0x2ec18f893912be))))) (q (q (q (q (w 0x2ee11782f5018e 0x31e6188fb510cd 0x622117cee50cad 0xbd677582339cbe) (w 0xc7e2f3809f1b89 0x33c2d180fd0f79 0x2de439882150d42 0xefc1e08ad5156e)) (q (w 0x20043f88aa11596 0xd2439384310ffe 0x170c2d99010867b 0x2b540f48d69154a) (w 0xf1410d82bc8703 0x23dc28985a30bfe 0x26476987310fb2 0x2a9419b87f1117a))) (q (q (w 0x2b540f48d690fca 0x10661a487270012 0x3e42e38fb50811 0x100c20284188813) (w 0x116e2b686168833 0x241c167833d0ce1 0xe344dd8a2d14aa 0x25f44ec8b1b1526)) (q (w 0x3244398445d8176 0x200c45e83c1085e 0x7a43f28aa50fe2 0x121e1a4872715aa) (w 0x3b8c28982170f19 0x10bc398832711ee 0x2a943ff88b7156e 0x1c9c00487f50fe2)))) (q (q (q (w 0x128624380fd0692 0x5ac0d6808d1e81 0x121c07484a10782 0x27d453a87270692) (w 0x29fc2f3831f08b6 0x7640f381eb12b2 0x2c6c22e81d303be 0x2ec549838d1376)) (q (w 0x28b452a8909120e 0x276400f8a6912fa 0x151411a8bea863f 0x2efc5e9800d01b6) (w 0x1b34515851d0e96 0x39142f2860b1552 0x2b5211acb8307ca 0x2c6c6ed88011542))) (q (q (w 0x3e44fa823514fe 0x2e0c4dd895907ca 0x276418f838d1c8a 0x7c534897d0176) (w 0xf14289817a846b 0x1e9410b8215113a 0xda419b87811dc6 0x1fc440487ef086e)) (q (w 0xd2400488b71186 0x173c2dd9010842f 0x10140f48d69154a 0xcdc3fc431f95aa) (w 0xe6c4e7445b864e 0x106419e445d803e 0x25cc22e82348833 0x1a443194487803e))))))))) (q (q (q (q (q (q (q (q (w 0x12866c085831f72 0x8d425ec3a31341 0x3c0a273c2350736 0x72e12e81cb08a2) (w 0x27144e5838113b5 0x2a9440188db1b56 0xc7a281c1eb06d6 0x121a18fc33d01f2)) (q (w 0x22820d8c2350362 0xa342a2450b8226 0x48c285428d8a8e 0x23c47380408a17) (w 0x2374227452187c6 0xa9c2908f3d0a3e 0x1c841548695054a 0x121c04f8ee10a16))) (q (q (w 0x3df2153c0bb046a 0xd846b042a98bbe 0x29c054452187c6 0x17c401e88af036a) (w 0x23c19c800b08ee 0xaa400883e304b6 0x142c29088a1011e 0x27c1f182a70b06)) (q (w 0x8d405d842b0296 0xc9c13e425b890e 0x1adc458831d0f86 0x22144618d3313b6) (w 0x31242428431046e 0x27244eb81df170e 0x272c49f89d513a2 0x1d2c20089c511b6)))) (q (q (q (w 0xc0412d81b10012 0x3ee40a5842b06ca 0x139c11a87210d22 0x2c5c2fe845a854f) (w 0x171c35b84090222 0x24fc4ed89d513a2 0x274c77088db1396 0x6c407482a71ab2)) (q (w 0x8d4273825b0772 0x1c5c3898c968223 0xf443d8e9e854f 0x10045dd8c490116) (w 0x147c15388a10e96 0x275c35b862118da 0x272c49f89db13aa 0xa9446e89c511b6))) (q (q (w 0x1c847dc82a30d22 0x8d424380bb0222 0x31a01ec4e704b6 0x274c4e480f90b8e) (w 0x161c6ac893f13b6 0x8d412d803d0b06 0x2b0201ec4e7090e 0x199c28a8dab0dbe)) (q (w 0x230c564889d1012 0x18841248237116e 0xd147688c4b090a 0x27444e489d70d6e) (w 0x272c4ed89d51cd2 0x106c00489c511b6 0x1c841808fb90d22 0x8d4243814b0b06))))) (q (q (q (q (w 0xf44fa81b106ca 0x2e2063c4e70856 0x21c4e4880500c2 0x2ca43be8ea3086e) (w 0x33f44ea86a911ee 0x16bc2e185b31066 0x2de47698c4b0e62 0x3b42018405042e)) (q (w 0x140c19e80f901fa 0x274c73489d103d6 0x271446d89cb13b6 0xf44fa841b018e) (w 0x8d405d82cf0362 0x8d41cd84e7090e 0xd4c7ec82f0807b 0x1a745808ec8818f))) (q (q (w 0xbc40638f8b022a 0x31e1a983dd04ce 0x3274088c03d12c5 0x3d8c2f88cbe8363) (w 0x9261ac809f07c6 0xc2c6cc8b310915 0x3a4146425b8ae2 0x258419e84050702)) (q (w 0x25bc05d82cf1c5e 0x6c44fa88cf12d2 0x25fc2b881110a36 0x121c12d897703d6) (w 0x7a2146c03d046a 0x171c1c8896101f2 0x96c4bb828d1272 0x6c44fa803d12fe)))) (q (q (q (w 0x96e0888487046a 0x25dc7bb8e1b179d 0x3b411b8b210eae 0x2b541b480e901fa) (w 0x25bc1c889610692 0x36ac3f788cf12d2 0x1c9c62588c31012 0xcdc3748d9c851b)) (q (w 0x77c61784370806 0x1fbc6d5828d1272 0x25e462588c31012 0x15c428d811104b6) (w 0x25a44b78235090e 0x6c44fa8727119e 0x8d212dc03d12fe 0xcf2088c1110722))) (q (q (w 0x2ec1678b1b1cae 0x25fc467896912de 0x4444b081b113ea 0x179c11a8583007a) (w 0x84421f428d890e 0x25e455585450a96 0x3b4c2d785b30b86 0x234410b87331896)) (q (w 0x1c9c467896912de 0x2e2151c1eb0326 0x1df40308805010e 0x23dc4198b29086e) (w 0x1cc476985b30b86 0x25b410b84f70e66 0x100c20282a30b0e 0xcf407480fd01da)))))) (q (q (q (q (q (w 0xa344bb81eb0832 0x8d405d82cf0326 0x233c4b4896f090e 0x25d40d889f50e4e) (w 0x25fc088896104b6 0x77c18f4061807a 0x4444b080611272 0x233c4bf81b113ea)) (q (w 0xb3c01e896f12d2 0xe6c25e403d8176 0x21e1f289e880c3 0x1b34456851d1e31) (w 0x160c3058aa90602 0x24fc07c84448173 0xe8c05c89d30836 0x1840a5842b010e))) (q (q (w 0xf405d845d1c8a 0x18611a839b046a 0x21e4d183670e7d 0x3c6c3a585d31c9d) (w 0x17942c1860b1e72 0x21c1f98e4511a2 0x2e422289768173 0x27d407c89630692)) (q (w 0x21c1f983e512c2 0x1844b98e451272 0x52c05d8235007a 0x77c7cc4061803e) (w 0x82c1228ee68173 0x146c2b68b9e8223 0x82e0dc82e48363 0x85e28f851d0321)))) (q (q (q (w 0x8d625b864b08fd 0x16b400c88eb0895 0x165c23884690a92 0x67c0d485450a92) (w 0x6a61c78391024a 0x26c03681850895 0x11a46fa8181041a 0x37d20c0c549007e)) (q (w 0x6042ef82458be2 0x2b941c781250716 0x3cfa0c0c3510352 0xe3c09281810b2e) (w 0x39c22541818722 0x17c400840e78142 0xfc54f8c870bbe 0xe3c1c881250016))) (q (q (w 0x17c400d41a98846 0x5454f8c870bbe 0xe441c6812504e2 0x96e0d48423071e) (w 0x26c0d08b391b71 0xe2c1a8820d190e 0x10941c78391024a 0x96c26b81a9070e)) (q (w 0x6844848a9e8343 0x9c20d0c4230722 0x4c00b8b67059a 0x17c426a81b30322) (w 0x68401c847f096e 0xde41c681250352 0x6862128423083a 0x266c54987271c1d))))) (q (q (q (q (w 0x24cc53f8a8713ea 0x51a0d4ca0f0dca 0x9ac22641c7838e 0x16b212dcbe904ae) (w 0x912138c51d0bbe 0x228a122c5df06a2 0x38544f1428d8722 0x227c00e88a510da)) (q (w 0x37d40c28f8304b2 0xb7445d82cf06a2 0xfc40c081af036a 0xe2c1a884d71e2e) (w 0x360a12cc245024a 0x35ac6348cdf007e 0xd441ef841d1f16 0xfe12281250a92))) (q (q (w 0x337c0c881a1035d 0x147c28e8db90142 0xa8e1228351024a 0x2a4153c3190711) (w 0x64410081a10026 0x39c0d981b501c2 0xa8c2a482350072 0xe3c1228351024a)) (q (w 0x95c22740e78362 0xfc8018cdf046b 0xf7c20e8f8b18d2 0x1e402042a386a2) (w 0x69610b81a5013a 0x6b4020820100f1 0xb3461c8010859b 0xe3c1c68c77034a)))) (q (q (q (w 0xd44801851d0546 0x11ec1358245024a 0x30e402041a58e26 0x19542cb84a71bea) (w 0x9ac2a581a508f6 0x147c28e8db908f6 0xd4409287130a36 0x6961c78391048a)) (q (w 0x152423d81490895 0x5261228125034a 0x69621183850acd 0x6a2166c2451741) (w 0x8742a783890eee 0x24241a88d6d1eaa 0x2a7c65682a685bb 0x1c9c7078a7f0402))) (q (q (w 0x3e2c78b89f51336 0x25f41a881c705ba 0x24241c58a0f071a 0x2a1c1c789331526) (w 0x6020e3c2cd0722 0x71c00b851f0c76 0x27d20c0c3911212 0xfc53f81c79c2a)) (q (w 0x25f40c0851b0362 0x2a4c1c58a0f071a 0xe44543838f1266 0xfc44cd4181859a) (w 0xe439381b51c1e 0x151401f856f13ea 0x25f412281250a36 0x2a4c1c58a0f071a))))))) (q (q (q (q (q (q (w 0xe44543838f1266 0x383c4cd41b1859a 0x11c4234872704b2 0x151401f859713ea) (w 0xe344be8245024a 0x24cc549838b141e 0xb3453f8a87071e 0x2d74320403f8722)) (q (w 0x383c17187051002 0x266a12cc23d0d8a 0xfc28f82591f2a 0x25f41a88a7f0362) (w 0x283c5498933071a 0xe44543838f0716 0x27d201fc453059a 0x33dc1698c4b0776))) (q (q (w 0x20243f188bd07be 0x1ec43d8875036a 0xccc11e8b3711c2 0x147c2c085448363) (w 0xfc40908f5501ce 0x266c0a084d71e2e 0x60401f8b0d0362 0xd44092819308a6)) (q (w 0x24241c6897d048a 0x2a1c1c58a0f1526 0x64201fc2cd0722 0x8742a78389084a) (w 0x6d40708037089e 0x6843a540e7835e 0x14741bc80e718ee 0xfc2a4851b0a3e)))) (q (q (q (w 0x9141c783911212 0x6a2073c12506a2 0xe3c1c580e7193a 0xfc2a4851f1f2a) (w 0xe441668245024a 0x36143e440e786a2 0x291403289050243 0x1c9c7078a7f18ee)) (q (w 0x1b140738f8b13ea 0x147c7ca899b0652 0x494543803f0a92 0xe344be824506a2) (w 0xb345078a931266 0xfe1c783910716 0x95c31781a50e95 0xa8c1c889090292))) (q (q (w 0xfe1a8803f1c5e 0x2fca073c26b0469 0xa4403041418d8a 0x60608a8c808293) (w 0x306a0c8c32d0d4d 0x15c475b41a196d2 0x6a625b86d4834b 0x3d720d8c255113d)) (q (w 0xe6c4e1421d8ae2 0x4a40b28720846b 0x284435b830e82cb 0xdb412ccb1d048b) (w 0x59404f89df0692 0x38120b2c9a501d2 0xaf458e8a110e4e 0x1f043e287d50132))))) (q (q (q (q (w 0x363419a832504fe 0x1da455c8d230532 0xdb43f287eb0fe2 0x247c4ef80650692) (w 0x238c500811b013e 0xb3c4b389a501d2 0x285c39f42118422 0xa8e1ce89c28533)) (q (w 0x196c10882a78252 0x9cc79381650d32 0x8b4505823504de 0x59624a837d0076) (w 0x171c38c84a11411 0x37408987371286 0x262444f86bf01be 0x22f401d825d04a2))) (q (q (w 0x26941168371154a 0x2622108c0e906fa 0x247c35f810f0362 0x28242e38c170e6e) (w 0x1fb4604803b1b02 0x8b41b88aa5117a 0x6c6074837d134a 0x227c69182551ba1)) (q (w 0x8b408d8113123e 0x5c15342518076 0x3a0444f42a78076 0x250c0d88647054e) (w 0x1da4108896704a2 0xa6450883710fd6 0xec074822d02ca 0x596507837d134a)))) (q (q (q (w 0x283a0d8c22d04b1 0xdc40d881290546 0xec074822d1e4e 0x6c6505837d134a) (w 0x5944ff8b99141d 0x6c60d882a50423 0x6c4108868f141d 0x283a0b2c16513fe)) (q (w 0x14f439d41b1846a 0x9141b842118e32 0x8444d280e9045a 0xec13982230442) (w 0x6c431a826f05d2 0xffa111c16506fa 0x954110864f0422 0x162c44f87210c5e))) (q (q (w 0xdf401d810f0236 0x43e1118a0b02ca 0xebc55488d507f5 0xba460b80db1412) (w 0x37444a1812905b6 0x30243b48d2304a2 0xdc44ff87ed0fd6 0x284c087891f0452)) (q (w 0x3a411682231416 0x5941be89a50076 0x280a06dc1b112ce 0x283a087cedb1d62) (w 0x17cc4a140db81b6 0x59608080f9140a 0x6c6536801f126d 0x8464c48dd11add)))))) (q (q (q (q (q (w 0x3332111c065188d 0x10744e142458d22 0x9660f2843684a3 0x3e1a139c34915bd) (w 0x177433542a38db6 0xcdc19387b4854b 0x1c641aa8f32854f 0x27c48b42cd8a36)) (q (w 0x1d2c20f8f4e85b7 0x196c61142dd8cb6 0xb96407883885c7 0xba619a83251651) (w 0x2e2a180d02b0e41 0x8e4111430b86aa 0xc3e2b08f5c8447 0x152a18ccb6d1311))) (q (q (w 0xa5a18ec12308f6 0x2f7c501431f8472 0x280a192c64d0e72 0x3ac414c83251db6) (w 0xcd414d43258e42 0x9ec337433780c6 0x1c3423543398dbe 0x250a19ec34514e6)) (q (w 0xd2407c89df07ce 0x35ea1a2c36906e2 0x20443e2436780ca 0x190a1bcc27f08c6) (w 0xe0636382d7098a 0x150a1ddcc291be9 0x4400c844b089e 0x6321fdc8eb0036)))) (q (q (q (w 0x2efc78e812903f2 0xfcc1f28e451c9e 0x12dc554873f0daa 0x160428e8a9b201a) (w 0x36d41fd41f98bca 0x3b1a1ffc5e50b02 0x7e41ff44098e26 0xffe669898883f3)) (q (w 0x1026204835b0455 0x152c38b84690775 0x16042f281f90a8a 0x11c42348ebc83f3) (w 0x56c06c8e528777 0x2ca476a8e3481b3 0x56e76989e51166 0x106635b82410679))) (q (q (w 0xb5a211c5c7194d 0x8e4196836f1692 0x11160988488887f 0x1ad436488571059) (w 0x11763168c1088b7 0x1d2a234c0ed1c91 0x9464ef8a1304a2 0x2dfa235c1e11f45)) (q (w 0x11fe2ac85570262 0x2b2c5ae823d0281 0x121e7df8de28283 0x36ca244c68f19e5) (w 0x23c7bc44a19002 0xf045788730894f 0x12f66118a90896f 0xb6616c83090591))))) (q (q (q (q (w 0x3422184c5c116e5 0xd406441a18342 0x8ee196823a898b 0x3dba26ac8df1519) (w 0x2cec5528651117a 0x139e074811d06e2 0x6ba281c3490789 0xf6c39f450b9036)) (q (w 0x3bac6028f2a8a43 0xccc77545258666 0x14c635f86dc8a4f 0x96229bc72518a9) (w 0x2bd45bc45578666 0x30c22acc4050806 0xa3c55b456190de 0x1c9c5508acb08d2))) (q (q (w 0x159e4338c30851f 0x300a2b5cad718c1 0x33922b7c8c110f2 0x165656f82470d76) (w 0x20b22cbcd5b1609 0x173440545b98ec6 0x16565ae85948b97 0x3b4c4598aa10b71)) (q (w 0x3bec37045b993ca 0x2f542a789108b9f 0x28404d8051009e 0x24222e9c8dd0146) (w 0x179646e85d5872e 0x17d646e839d1211 0x23a44788043051d 0xa3c4008526851f)))) (q (q (q (w 0x10c6fe428f8ba6 0xaf22ffc8e911e2 0x12f444e85030c52 0x240c2cf85a30d06) (w 0x2c0c7198ed30ba2 0x1f5441d87e50fe2 0x36a43af87811f02 0x23c40218dab1bee)) (q (w 0x36041a4800911d2 0x28c050801f167a 0x131c14788ff0136 0x17fc46187310e66) (w 0x174c39380151ec2 0x168c20083c08c17 0x216438b85d10712 0x2b547c08e6f01f2))) (q (q (w 0x1ffc40087f11542 0x1ccc263815d0c16 0x160c2ff88c30e62 0x23641a4828f11fe) (w 0x10c0278391007a 0x1c9c46e805111d2 0x7c59e890d0ba6 0x28c05085f51ec2)) (q (w 0x2c00988630136 0x2392021c909002a 0x308a021c0430bca 0xccc6bd89031662) (w 0x160c0fc88ef00ca 0x54005801310c6 0x28c050801f167a 0xccc17a404f8136)))))))) (q (q (q (q (q (q (w 0x234411488ef00a3 0x547b0801f167a 0x26e04d80a30142 0x22a455288031839) (w 0x740f5809b1206 0xe6c7b088d1009e 0x242414688d9073a 0x218c44f85d311ba)) (q (w 0x10c00a800b0026 0x338a005c8dd0baa 0x16dc287401381fa 0x10e32d869a802b) (w 0x1a5a027c65b0915 0x196c248409b8cb6 0x28e31684bc8143 0x2b1207ec65b0c65))) (q (q (w 0x19cc25e41f98cb6 0xa3e33d84bc851b 0x12f21c4c67f0979 0x1a0425e448b8cfa) (w 0x131e34284bc8923 0x12f2287c6890979 0x1a0c25e45d18d0e 0x175633a84bc8ba7)) (q (w 0x12f2141c2830979 0x1b8c25e45e58c62 0x123624684bc8beb 0x12f2143c2870979) (w 0x2cc425e42898512 0x182e5fc84bc8bff 0x12f230acbe90979 0x341c25e462d97fe)))) (q (q (q (w 0x18ce69b84bc8c63 0x12f231dcd4b0979 0x389c25e464794ae 0x193e6ab84bc8c97) (w 0x12f232fcec50979 0x3b6425e466b971e 0x19d666384bc8ce7 0x266233bc8530979)) (q (w 0x196c50c46798cb6 0x19f637b84bc8cf7 0x12f233fc98d0979 0xa2c25e4681976e) (w 0xa0614084bc8517 0x12f2341cc250979 0x3d9425e44818902 0x1a1e62184bc8d0b))) (q (q (w 0x12f2344cfcb0979 0x1a425e468b9f72 0x96e12d84bc80d3 0x18e222ec45d0979) (w 0x4dc0f944bd8cb6 0x18e600580e901f2 0x1ff232dcd6b1141 0x391403281eb1f56)) (q (w 0x160c09484eb003a 0x18e41fd81f30b0e 0x227c00f8061112a 0x228c38c836315e6) (w 0x114425a84b9112e 0x2c0a5872d089e 0x3be41ba873e8c73 0x227c00f889503e6))))) (q (q (q (q (w 0x12d425c8639166a 0x381c6dc43758016 0x1c9411b8f908c73 0x1ccc39b83690026) (w 0x1ac42348f0d178e 0x8de6b58e708027 0x16bc0f4865b1ce1 0x12e42a383fb01d2)) (q (w 0x113c22884b50896 0x11a6005801f112a 0xda22b3c1eb0acd 0x2f1c39b886d1a32) (w 0x159c5508acb0026 0x12ec24984410896 0x742c384eb08a2 0x7c44a84690b06))) (q (q (w 0x8da009c00b1146 0x3a43d088a10692 0x19400985af03e6 0x161c00e84eb03d6) (w 0x218c01e84690b06 0x114425a84b91146 0x1cb400f8895089e 0x18e444b40138016)) (q (w 0x18e2009c00b0026 0x21c4582401d8016 0x1d1c75686d90f3e 0x4a42a3858709d6) (w 0xdd42a98fc70be6 0x7444b88a11ad6 0x1144225886300c2 0x4c453814b089e)))) (q (q (q (w 0x28ac005801f112a 0x4e00584b50972 0x151a00ec0f91cfd 0x11c3ca41f38b0e) (w 0x8de23b8b2e808f 0xdd605185d30ca9 0x2a2220c71f0c95 0x2c66240a98016)) (q (w 0x124e0058b9488d3 0x32b225dc00b1775 0x2c25a44eb8016 0x113e005844e896b) (w 0x114225cc00b0971 0x2c22544518016 0x159e0058c4e8897 0x1a7231cc00b1b71))) (q (q (w 0x2c240465b8016 0x1de00580768903 0x3d12346c00b1e65 0x2c34446978016) (w 0x1a660058f628d13 0x31a124c00b0491 0x2c0e540c78016 0x1a6e0058f548397)) (q (w 0xeea09cc00b0271 0x2c16643bb8016 0x39e00580e6859b 0x732005c00b09cd) (w 0x73600b82c5013e 0x4a2273c7ef04e5 0x299c541403b8076 0x132416b469d9412)))))) (q (q (q (w 0x3ef43f5882f0fc2 0x288c528823915c2 0x92603b82488d4f 0x22c45818b451f01) (w 0x1a9c4ca824912a6 0xa4419983af083a 0x288c528892d00c2 0x3b4c531836511fa)) (q (w 0x27d439b85a10e12 0x1dba2d0c7310e4e 0x1a9e3f788150ec6 0x274a358c6cd0575) (w 0x308453d46c7873a 0x28fc2c3864f182a 0x1fac3b48ab91cee 0x1b2607c82390676))) (w 0x2ea36ac3e51fc9 0x1b1c4968a090d92 0x1b544ca8bad12a6 0x1b265418b5b1506)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,974901),(5,315820090035538133399380426651949542580260),(8,14631403653),(9,729663412841750553),(10,1531292598890307604),(12,14631403667),(13,14631403683),(14,10330613559580208341014),(15,5704785945),(18,4612122918173140164633),(21,6085386449600359341903236829511696),(22,9335025395927688126617),(28,125357748953229),(29,6641571046246063448210),(30,1148556447806980121),(31,1148535015250239645),(33,1117020814115668071),(35,25994340245071138465660932),(37,1540295950055694343),(38,905319193217540233),(39,13423403111),(40,9408276366892263088153),(41,15385147566807594008612),(43,3300650500174640297126871971063377574643171332),(45,10330505473189352775685),(48,140192094945305),(51,9740205143287027277828),(52,1139538264443166822),(54,8117414155484147122321),(56,7379400247656378327068),(57,139654688333848),(58,941344691298836612),(59,7969952822574183719069),(60,900812294652559497),(62,90673421170501635002310673),(64,11068393247788337758237),(66,25942680003083386629978382538154258800297690316804),(67,1139527816330936360),(68,56825417187140972093513861),(76,14942214005766452543494),(77,1117020815994716263),(79,102815948365981),(80,14362927207),(81,15369789542),(83,846779546229547167),(84,11678236816),(88,237708063293524588113074257929),(89,75263897236567199928655909),(91,980554900165229981190756499462),(92,1441292072853413913),(93,1148512467341869081),(97,16711688216),(99,1031441425207042221),(105,3173191286739557343248),(107,124824616366432827151122451),(108,100066363891861),(109,959372284820365376),(112,117658147291287),(114,117661972979867),(115,1031440325292630162),(119,2068993960362527685788170719436804),(126,125359560605799),(135,9335115476717469696064),(136,119997251088368066158075910),(140,13134644785965663854597),(144,163285866332268),(155,121510330073116),(156,95668317429913),(158,532372252379549026161985265815),(160,1878069770868596777),(161,140200014372922),(162,819742003801809042),(163,963857191877664914),(164,140199074471961),(166,7084410014100092207265),(173,63144820480365258807557029473636556806),(174,208915598368813),(175,119860458881048),(177,16040444007),(178,76472712416232191306178581),(180,2080949),(190,9150427322761369313412),(192,7859155248048000762003),(196,1657464857115041840),(200,1333121018059104294),(206,1121526064956645539),(208,30528587061584315644411924),(210,1121517267924459716),(211,139104865493020),(212,130307430506668),(216,139652205051969),(219,96725650673923516201844767),(222,4612140932571649671200),(225,4612235516959917588512),(227,56219662753015577052520473),(229,574473397090681576128855122066),(230,8043627195683594150051),(232,7010586994713040208025),(234,85837127659277656353087508),(244,563000534916046868),(247,9335119974268909715500),(249,9187437930890198024340),(250,3984960646211776692265),(252,125359560630375),(255,463926290916220973),(261,1261042532360593416),(263,3984960646212179370025),(264,732918538042295384257480433689),(265,1333091880732483592),(267,959382731590189211),(270,1121515618522693831),(273,22064851765523321018589204),(274,11544125607),(275,70126147164367078200500387),(276,136904567333065),(279,8707894651365021622436),(281,1445795674628628528),(282,136902083944512),(283,71334482607099954548801669),(285,1333090231464960005),(289,1531345375180005396),(290,9187541524126652276905),(292,65289853427952121523052701),(294,90673421260580225223573545),(296,12885426234),(300,1441205211434975261),(301,69218862391245859177250918),(303,3984933609221654945817),(305,9335034389382376636596),(311,1026919682631073957),(312,120410818715802),(313,1387164214527172653),(314,869298094726373530),(318,1324083581899038754),(319,1324114368627269666),(320,1121505170209136742),(321,100616656707686),(323,100616522457190),(324,100617059360870),(325,70126036357782601903415398),(326,128108339978342),(327,1071984269831225446),(332,1139527816599535680),(335,9408690758538839294108),(336,123616244075262640916799494),(337,1612353544966168646),(338,1139532216055037976),(339,1947304460243541378314050268758022),(340,66196547783655892404306060),(341,980563363679048020811141709890),(349,139104060350560),(358,8338919231996424790197),(364,97318256025762),(365,6899816456628497383448),(366,17114292327),(367,71636086715060426458071173),(368,1657464857853296688),(369,2089063),(370,2761029),(371,980472087565864142989494001670),(372,2150158270771006118236879430336518),(375,8707894651364685750405),(376,1031427131153162388),(378,9408276366892263145497),(380,3394583760614820585492),(384,76473745600619278101029012),(388,12986944723789992402969),(389,846776247359135892),(391,119311173222599),(392,2398315446752919101445),(394,131403183644834),(395,8338788606713825362083),(396,9335083931177367109676),(398,8449599696438547423365),(399,10920711208807604494374),(402,76473745600617078876274752),(405,10920675176161690656776),(411,1333105624627855377),(412,13208400238161615511593),(413,1387137825308483604),(414,563009333827641380),(416,105564995944616),(417,58035339221018021035573392),(418,762647535842285814455130685465),(435,30528070435645666550423577),(442,1121522214451314790),(444,2069013776471317541727036852420612),(448,107605466447052119063502884),(452,1044959371652808806),(472,140200685797400),(477,119861063262405),(484,136902150914072),(500,66498742336053757865033852),(509,990911779286196428),(511,9335119974268372779052),(516,36558191984233262256601242251142922403),(518,1477295581642129416),(519,170161455769596328516097280782108167839750),(524,68726255165481),(525,102266795630643),(529,1711436584387452957),(532,6087718304690961907720),(543,32642952709671524061315084),(544,616562451879706344231133266022),(546,7951551351285401212577852564906003),(547,1531340431739609141),(548,250093812170447533423001124868),(549,108312768168068),(550,109412279795844),(551,116009349562500),(552,124805442584708),(554,16711630906),(557,119697676230340995455664173),(558,1062975417483559014),(561,11953868503918762827780),(562,11953940561512800755716),(563,11953940565911115702276),(564,106115691405456),(565,3578907060873059311624),(572,69218567076679453313663109),(574,76473118411316372855619747),(575,3813588059175486948344135645567639285800157188),(576,69218973125754596474650726),(579,8449590678241492107427),(580,9187509990133503131796),(581,1071984269830963302),(582,118210990497894),(583,8449581680390569140357),(584,1071980969417031782),(585,6936818042712450351248),(590,1711436584387780667),(592,228715531870249),(595,66498779238551853317988485),(601,14942340130748496445506),(602,112710814679172),(603,37783433354933995416469530),(604,120407396073604),(605,140200551866512),(606,125359560679527),(609,269896318663066720822047588356),(610,62870636617056572025176197),(611,128108474212454),(618,3568251274284576785656348202509811981467402246),(619,959366238043398301),(621,8154384221869138354346),(627,1950114167948484653),(628,114912656949392),(629,140200551833744),(630,3579091728801162666009),(636,3578997151557035933713),(639,12396644407632368042000),(641,11585104749883287748634),(643,123159329734856),(644,140203705983159),(645,64382236590912980722548883),(647,136904835670118),(652,14647120165776485146642),(656,139102986444987),(658,3578997148809330630676),(659,1441205211434917913),(661,107598382897332214319980589),(662,102761830983068565259853837),(664,563000536325267497),(667,68725584338964),(669,136902151045160),(679,1148520721598955670),(681,139103053717600),(682,136904230830144),(683,1441205211434917917),(684,517249969057436205706030699464956550709254),(688,3579082721601907982368),(691,106114751766686),(693,1932111866281762836),(695,15790975936429204144164),(702,30830486299435568262791184),(714,1878170376182603821),(715,13577952109486422892585),(716,1657456068538499120),(720,4237488712957843111991471194924780823081656373),(722,128150638308093626264731674),(732,8458705676934413308094302736588806),(741,15385147554159988547604),(743,1328622920084013102),(744,128108473950310),(745,136904835899494),(746,131407277514854),(754,15235047526),(762,140203772993638),(764,2150175607069896720337866078683142),(767,136904567357542),(768,9298154421375527026716),(773,1031442525658071142),(778,1031441426146426982),(786,23576857594766550171230217),(789,14647192232167689969698),(790,1121522215726293094),(792,136903627710566),(793,128456928654684946174648368),(796,97867407704196),(797,1121526064956604518),(802,17047691328),(803,1062975419899781222),(805,70126036357782601903390822),(807,136903493492838),(813,959366238378934421),(815,855784545454309478),(816,1139532214645792832),(818,9335047913376606036052),(821,1062977070777794662),(822,136903627808966),(824,17114259514),(825,8449369985366539518054),(826,972895730502123622),(827,8449568167940607778918),(828,963864886244073516),(829,963875881360351296),(830,842273747377504358),(831,616563358389612630462206115942),(832,616563358463453651052084396134),(833,1031432078150107238),(834,1031433178601300070),(835,136903694819430),(836,8375812720143709413478),(837,136903694557286),(838,8117540287063797440674),(843,567043036882735793081651765394),(844,8117540287063797285021),(845,108312969625746),(846,15033172032),(851,71946047463235388637012618972120719366),(856,1139536614101721184),(858,208915598762029),(867,136904231297120),(868,76473745578097429726363701),(873,1139527264494059564),(874,1139527816263868512),(886,3791270979592536053018604915250385118984011782),(894,2398315445104255696916),(895,729669461565677652),(896,30528513261097222461005844),(897,17047150745),(904,15938536383717355175986),(919,14020088513049668526157),(935,1139510223138218132),(936,207996898847158477818741964804),(938,14499438098204019703812),(939,14647012050793696116740),(940,263423613822098648064228874757448870350895880211578884),(941,1441292072853569568),(943,14610172612439680614406),(945,119997251088368065889673222),(947,11400650846886330859556),(948,3481897),(949,11400650838089163898900),(950,3547417),(953,3252489),(954,3318025),(956,3219725),(958,3350797),(959,14351918195407746891782),(960,14462598659850004201478),(961,129660319644891343849947155),(964,15089787958356128956422),(965,15385134061506068627506),(967,1703885825068828578299368362262532),(968,12544222867120810532893),(969,3252501),(971,1148536666665304247),(974,1265564827779670048),(976,1955580069388444925960),(977,3449113),(980,3350811),(982,3416349),(984,3514653),(985,3547421),(986,1947304454500553425822304321011718),(988,1441187617906696224),(989,463042169349179571497212215443),(991,3252517),(995,3350823),(997,3449129),(998,2531625),(1000,3547433),(1001,3186987),(1002,3219755),(1005,3350827),(1006,3416365),(1008,3481901),(1009,3547437),(1011,2398315446753187594260),(1012,56826413320329801267052684),(1015,3547445),(1016,3383611),(1017,3416379),(1020,23576378033472625478598662),(1021,3350847),(1028,3547457),(1029,1878051627853062164),(1031,3252549),(1035,4426847663265572241338163546333431378942672900),(1036,11400574281844173340708),(1037,121510330343571),(1040,3449161),(1042,3514697),(1044,14352044320389790793794),(1045,14499618272979467206722),(1046,14610298737421724516418),(1047,2150173130585465956269840052797468),(1049,15053020595190753755202),(1050,7464194158209324258287834796113936),(1054,11400416626716331769881),(1056,3449173),(1058,12138489076939800231958),(1060,3383639),(1062,13023932792477858709526),(1066,3481959),(1067,208915598630997),(1070,1765463836863447070),(1073,139648849559684),(1077,3514721),(1078,1026909785281298532),(1080,3481969),(1082,3449189),(1083,4501446951832549498916),(1086,35667370448773167937355846),(1088,119860458913820),(1091,9335047913369357680668),(1092,1139531665762648237),(1098,954852191243370580),(1102,15237560108916392214578),(1103,864780198695960640),(1104,100066430959748),(1105,136350314676356),(1106,729666712316706840),(1108,1387164214527172649),(1109,119860996178004),(1111,990909029164671124),(1113,208915598516253),(1114,11364059142792415715348),(1116,4612172460518827106333),(1122,1008898681950707761),(1124,527425932905113608858195280020),(1126,14647012061241271173124),(1135,1441205211434917905),(1136,1603350193599184932),(1145,972895730300870809),(1147,2535571098588731946571302363709446),(1149,139651399295057),(1176,13134644787066249257001),(1187,105564995911839),(1190,15385147566806989709348),(1195,1661854653530554376),(1202,1333101226581344292),(1205,15385147560757058314260),(1233,16980222140),(1239,119860459110452),(1251,13577258555143807836205),(1254,14631403702),(1266,208915598630941),(1267,208915598680155),(1269,1711436585126076507),(1270,3121449),(1272,2398355981899217051668),(1274,1523770),(1281,119860459208768),(1294,3023145),(1296,32644576126734451198951449),(1298,1657384041869320233),(1300,13134568225872583958569),(1301,16644784332),(1303,3726625146244608368665),(1305,139103523274924),(1307,139103590260893),(1318,8449563617055335612444),(1325,138553096503420),(1331,140202766508128),(1337,554002134572900388),(1342,76473155304806720170336404),(1346,1117009816449130645),(1356,175926223028269),(1357,8449599696438547857609),(1360,3416373),(1361,208915598770235),(1362,3449141),(1363,139104060186805),(1365,2150158270771006118228631549427716),(1366,864796144299327633),(1368,3416405),(1371,169328750534692),(1372,3481957),(1373,1387164214124453908),(1374,1144053408338255930),(1375,1031441426414936227),(1377,2629929),(1379,1026915284316102803),(1380,3383655),(1381,3416445),(1382,3121473),(1384,32644723678178389057110048),(1386,169328750534676),(1387,3514709),(1389,37783433354950488090910740),(1390,1387164214124494889),(1391,1387164214124494893),(1392,1387137825644060713),(1393,12101501001654193168409),(1395,93096659790488945385873428),(1396,3300661392367683694741657975685453377106477062),(1397,1711436586065502237),(1398,990910679572750483),(1401,17114341559),(1403,22064667280065436634521622),(1404,29319144589002841736323097),(1405,118761685950662),(1407,1116998271979683893),(1408,124259512524978),(1409,1441187617638162457),(1410,13577299087540454170665),(1412,208915598581837),(1413,13134644787066249322537),(1414,138555109965933),(1415,88521357598816),(1417,194072191909980),(1419,4612172457769041264672),(1420,3136320309993406652420),(1421,2089023),(1422,139102516641949),(1425,125908175700131),(1426,8560320693827207323812),(1427,138554371711148),(1428,2150158270771006118235229424582662),(1429,7464194160325719286939221154316294),(1430,563017031013466160),(1433,68916741670855888258506900),(1434,139102986444981),(1440,11342651456),(1441,1139536614571606189),(1443,12618036868861838139465),(1446,1117009816449163413),(1447,3984857048028190998536),(1448,1531271707766587412),(1449,8412616112100734443564),(1450,139103590424749),(1451,13134536697925339521029),(1452,990912329042010260),(1453,17114341563),(1454,3416421),(1455,3023205),(1456,37783433354926297895436300),(1458,27404360062709763976092039114932252269254893764612),(1461,187470289600532),(1462,139103590375597),(1463,76473302829213116002795564),(1464,8560320698775009566884),(1465,12986944727638283100185),(1467,237708969987889299084955287558),(1468,208915598639163),(1469,1711436583582261277),(1470,1603336998922854436),(1472,16980222149),(1478,846779546565206189),(1480,196266382622740),(1481,1139547061073166509),(1483,1535756613347213332),(1485,50583239565331),(1491,6085460710890110692861538700902412),(1493,139102986395805),(1494,139102516633757),(1495,16980082781),(1497,208915598680141),(1498,255045572327589054522597621764),(1500,1139536614571483293),(1502,1387141124380196884),(1503,139102919499930),(1504,855786745685557292),(1505,8707908163813708046537),(1506,85837312243812533516058644),(1507,208915598639155),(1508,855787295844180131),(1509,196266382737444),(1510,1031445275444158612),(1516,1391681010508931092),(1517,1603340847884836900),(1519,990912329042010308),(1520,46733808017427),(1521,120411020517574),(1522,8560320698775009304709),(1523,124259244089522),(1525,1139531116543770772),(1526,1387155418031357977),(1528,37783433354953237272592409),(1533,1477234008990990344),(1534,1387141124380270633),(1536,1603349094557589540),(1539,8560320698774203957381),(1540,3514649),(1541,71334187369106840803901597),(1542,1950085029682266120),(1545,10330505466592283009044),(1546,136904567357641),(1548,138555176689788),(1549,12544240881519320178708),(1551,107606942186582415216246804),(1552,1603338098971156525),(1555,13134568224771998818340),(1556,1139531116745236628),(1558,22065294469363942759276564),(1560,1585320401322975264),(1561,2695489),(1562,250085953230210760012963512345),(1563,84628386424220445135052825),(1564,1031448573240443021),(1565,8449455562006669402260),(1566,2398292924906760044552),(1567,17047691445),(1568,71334187369105191335133341),(1570,1026915276597567525),(1573,208915598884965),(1574,1603350193599430724),(1576,1148517970739388562),(1577,563017030879019056),(1579,37783433354947741056475161),(1581,1144051209919463496),(1582,102770058275970783453151252),(1585,3578997150460208816153),(1586,3726625148993387438105),(1587,2080921),(1588,855787295844049043),(1589,4612172462718655553572),(1591,17114259623),(1592,139652809531549),(1593,65289853454974268908798100),(1594,57430876315714855898464410),(1596,17114259615),(1597,2398292919958219440136),(1598,824256598410518567),(1599,10920927384338698674184),(1602,119997251088368065553940484),(1605,563000536660877337),(1609,1139532212296941592),(1610,12618104424505784590406),(1612,103367511472574634396368969),(1614,17114292407),(1617,1657384043010400304),(1618,12618104419007823659030),(1619,208915598639149),(1620,169334790332466),(1623,5756068744873541566485),(1624,1026915284315185189),(1625,4612172462718655569965),(1626,995415928669397190),(1627,1531274456680013844),(1628,12544673261168878067794),(1632,138555176222772),(1637,4612235504314728464413),(1639,1139536613564973213),(1640,973128469002902271657532473380),(1641,9335119974268373672000),(1642,1603406818917769252),(1643,1657464863356223536),(1644,124258908168355),(1645,8412471985915394564120),(1646,972895730301067417),(1648,106115154411564),(1650,1603340847750209572),(1651,8449410519962276364451),(1652,1139514622123278364),(1653,10920801279150615986201),(1654,60453006050484584177803289),(1655,119997251088368065889599494),(1659,1441187619047579689),(1660,1860053724232704050),(1661,2150098839976533167854894152990724),(1662,262472608100405034160608231430),(1663,8117540287063193264261),(1665,1062975421309026341),(1668,13134536690777708666916),(1669,175926223028265),(1671,1445684620799877161),(1672,2398355981899552628777),(1673,1117002661502328841),(1675,2695465),(1679,911234489611508778457467584558),(1680,136904231526496),(1681,10920801280799883427865),(1682,10330613552982870097937),(1686,136351724232836),(1687,136904567349449),(1688,1333157301674344456),(1692,11068816619138860818468),(1693,1121496922730168344),(1694,136899398631448),(1697,123314344747336099095494722),(1699,17047691433),(1700,7221112288367633829467881114189860),(1702,7379562355799399538697),(1703,12544222866021097381913),(1704,32644576180791392233455645),(1708,1008892082800304153),(1709,2089071),(1713,118477608307068424572575750),(1714,139102919499964),(1715,11400619322788585160774),(1717,124258908332215),(1718,1116992225001382034),(1720,119860459274312),(1721,6896682826795324079514544788078605),(1723,1445687919536087081),(1724,13135468948546837192740),(1726,136902151077932),(1727,8117540287063193190533),(1728,136904768757973),(1732,1531277205727518740),(1733,1657385142790397997),(1734,195720251220004),(1735,16644579511),(1736,2031809),(1738,107606942186586264648130580),(1739,14610312254268725903426),(1741,138555176788092),(1744,139104865722396),(1745,1531276106215890964),(1748,1441187618846269481),(1749,1441187618846138393),(1757,10920801280799883444249),(1758,614076294861681134167680811156),(1759,153933775577095),(1761,1333091880732508165),(1763,1441205211435089949),(1764,1333156202632519718),(1766,1603340847750127651),(1767,195720318328899),(1768,105564659392553),(1769,13134568224770857787428),(1771,1441292072853545001),(1772,89471357796391453502808072),(1773,1441205211435089945),(1776,10920927381589449711621),(1778,119686534126683053747281926),(1779,124259512541362),(1780,89464237222583958740738073),(1781,8560320691627646886052),(1783,66498963701488990584733843),(1785,842272647731642501),(1786,14631403698),(1787,1441187617638129681),(1791,1139541012483850413),(1797,1603340297994346537),(1800,13135149190224514818089),(1801,124259512262803),(1802,37782658542144952981594137),(1805,175928370536465),(1806,130307430383661),(1808,563017028999684137),(1813,169882935853115),(1814,4612122914324446879769),(1816,4612235516959112183844),(1817,4612235513110821486633),(1820,15238159087667168165958),(1821,2892057),(1823,162738995732487),(1824,123315045840711636725891138),(1825,71335183677954748685951124),(1826,139102516519069),(1827,1764762774112797123438590556241924),(1829,262469585527588075253608267780),(1830,10330361346456203501573),(1832,76472970796833586428920008),(1834,1607831799772512281),(1838,176480005865580),(1839,3023169),(1841,169330495365139),(1842,139654957080789),(1843,1441205211435089951),(1845,990910679572963476),(1846,12544231877068844466196),(1849,202864257794080),(1850,1657385142790258733),(1851,10920801290145732263961),(1852,1139536064815923381),(1854,29319587364910404303454237),(1857,10367601642015057035286),(1859,176478999117872),(1860,1049464070926041191),(1864,1657385142522028080),(1867,13171304057792448725017),(1868,11806353092076257017881),(1869,1585320401457192992),(1870,102816350904452),(1872,4612140911130032021512),(1873,9187541524128263217353),(1874,136904567234713),(1876,108203214782563297027350601),(1877,13134568225872584024105),(1878,84628386370166254490329113),(1879,1585320401322639377),(1880,139103590588621),(1881,76774906955189633609343124),(1882,15237506057473788264470),(1883,990910679707459780),(1887,12101528036447238037572),(1888,14315015690164528848900),(1889,1582216129874555527191914881269764),(1893,12101528030949210136584),(1894,176479871082532),(1895,1711436585126092892),(1897,25502392427),(1901,139104060399829),(1902,10920927384338698674214),(1903,563003285439946777),(1905,419240837358325359305714266051415610802180),(1906,125908712857797),(1907,119997251088368065554096134),(1909,1441205211434975257),(1910,1121517267924459668),(1912,11953940565911115702281),(1913,61146678544042320883858389470298701830),(1914,13134568224770857803817),(1915,13135468944696331903012),(1919,13208400238163494576175),(1920,139102986395821),(1923,1441256888481456169),(1924,175926222757905),(1925,7859128216003466666008),(1927,968391031162069145),(1929,107606942218116409841975316),(1930,11363649242107258019859),(1932,981896881436541108),(1934,120960977117331),(1935,7859042644861767557144),(1936,1139547061073256666),(1937,2150185509078721673959301611405318),(1938,954846687443263509),(1940,109413689352324),(1941,84628386370172851560062996),(1942,7084364974254185283648),(1944,139104060137645),(1946,954868685662224433),(1949,77076917049169904617586839),(1950,68916741670855888258367620),(1955,11363649242107862163476),(1956,140204444147770),(1960,139102986395829),(1961,139104060088493),(1963,12618104422306761334854),(1964,66497819940297229112336524),(1965,118761685827763),(1966,14362935495),(1971,2398279414107877933064),(1972,136353602519124),(1973,139104865452128),(1974,1391679362986172466),(1976,208915598770259),(1977,139104060186811),(1978,8449581680390569533588),(1979,8032626513990533241755717719015430),(1981,3579060210200035606557),(1983,1116976276176281621),(1984,119997251088368065889640454),(1988,119988322805682997972582406),(1991,3726535061606871859208),(1993,8080529691580627828893),(1995,37782916774040687840886804),(1997,900819983783895049),(1998,982944340645534065972954054660),(1999,8449455562006669320340),(2002,8449599694786998206597),(2003,1531339877957410836),(2004,9408708775686597656746),(2007,9187509993982599512265),(2008,102762421292397422382063641),(2009,139103053717686),(2010,1878069770264682516),(2013,136903761911961),(2014,2398315446753187569689),(2017,118779396986073865080848388),(2019,139103053717532),(2020,1391648022005620768),(2023,1117014211944939548),(2026,9187509993982599438484),(2027,810740296265924657),(2030,13577704458238510768176),(2031,309521886043776930732528926745),(2034,139102516641888),(2035,1387155418031357981),(2036,1387155418031431685),(2037,983017481616946023962465419270),(2040,15302303844),(2043,136901345771564),(2044,1391704096830160904),(2045,12148113452),(2046,6936791021113813270572),(2053,139104865722581),(2054,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299c50489f10175 0x10044ca86c7125a 0x193a36eca830e96 0xe141c446e182c6) (w 0x58c2e980a3075e 0x28fc7ae836714f6 0x254c2f98eed0dc2 0xc6c36e80e901f2)) (q (w 0xca41b287470e96 0x299c50480bb0522 0x24b43648455132a 0x1b765418a810d8e) (w 0x378413d80ad0109 0x25940cd842d053a 0xfb45048d59118a 0x1ec43b488030b5e))) (q (q (w 0x1fac552873b0e7a 0xdac35486b90fda 0x29ec4bb81f50482 0x193c3908c150d2a) (w 0xd2447e8a510b0e 0x1b1c49680f9059e 0x1b2422a8e4512a6 0xa444628366810b)) (q (w 0xfb47f246e1947e 0x1b843588a7a8dc7 0x2143718a0900c2 0x24b436484550dba) (w 0x2165408a830d8e 0xeb4145847d0c95 0x174c7dd8593073a 0x24b223ec0a30bfe)))) (q (q (q (w 0x1a1a358c01f0d8e 0x1ac434e45938b26 0x216042869d94c6 0xc7a358c39913a5) (w 0x1de43b8431f865a 0xf3a364c0670106 0x21453f46dd88d2 0x274c64e8a82810b)) (q (w 0x1ac6358892c8dc3 0x288c5288ee30f69 0x75c21846e391fa 0xd6c38c46e5880a) (w 0x120c33346e78bca 0x1bde05187188dd3 0x342238ec2cf1465 0x34844da4729847a))) (q (q (w 0x1202042ca7f010a 0x2a0a12dc25b022a 0x39c59247538292 0x2c040e6475d8a3e) (w 0x1d9c1b747618bca 0x3b9c1738a988ecb 0x1f745508803049a 0x39dc61e87c90f96)) (q (w 0x25dc2aa8dd100ca 0x28fc059839b072e 0x274c5288a2311fa 0x2144ca86bf125a) (w 0xe5c50442e794fe 0xb9c2c38a63003e 0xb9e53f892d13a6 0x91c04286bf0679))))) (q (q (q (q (w 0x1dbc60a8a7a8edf 0x27b42d0476f94fe 0x282400f8e771506 0x2cc1cd839712ee) (w 0x29fc04286bf125a 0x2ce3b78a3f13a6 0x2ca19ec2470679 0x2ce363899505ce)) (q (w 0x29fa173c6c50679 0xe4c4e940b38166 0x348453f433d9412 0x2ce0598393936a) (w 0x13fa01fc03f1505 0xb9625f846305ca 0x6ba27fc7530d61 0xcf2036c06d0926))) (q (q (w 0x60c285433d89fe 0x14cc3858c4c8927 0x31ac3b244ff88b2 0x168628687008a17) (w 0x321234ec69d14fd 0x1ac66778f890212 0x1cdc39986bd1c81 0x1e247c08aa5117a)) (q (w 0x16e2363cdf71bca 0x230c0ad45b99596 0x20046d486e50d4e 0x254c1c9815b8b72) (w 0x25dc5288a2311fa 0x21437089ef067a 0xfe01f869c8727 0x103e1a48727081d)))) (q (q (q (w 0x140c2af80cd19f5 0x168c2cf859d090a 0x18ec4178a3f14de 0x1af453f84891dda) (w 0x8b411885af0d52 0x1ccc39880e9005e 0x2b2c56a8ab71da6 0x20043f888491542)) (q (w 0x14a405982cf0ffe 0x29ec00481930d3a 0x100c39383491c66 0xe4c01f89b5081e) (w 0x21419e897713a6 0x27bc47e8a2314a2 0xe7402144898dc2 0x195c329862b08de))) (q (q (w 0x1e2c15e861f0fae 0x168c2cf892d0a06 0x1af4371882f1bee 0xbc11682310d52) (w 0x2adc76987330e62 0x2a843f98acb15aa 0x64c29480b3059e 0xd247198a7b0012)) (q (w 0x1014201869d0e4e 0xe4c01f89b5081e 0x288c528897713a6 0x2314244843711fa) (w 0x21437089ef067a 0x37dc3c7855e8087 0x18ec3718a6f090a 0xbc11682311dda)))))) (q (q (q (q (q (w 0x23f456a8ab701d2 0x14a419e89771446 0x1a747518a3f0012 0xcdc32e86f88abf) (w 0x1f643158099016a 0x140c10d82bd0fae 0x157c3f287f1113a 0x28fc2d1859f0b3a)) (q (w 0x1aa435e8ea3105e 0x3b4c39987310b5e 0x1a7429480b3059e 0x38cc53d80090326) (w 0x101420187270692 0x23f45118a51081e 0x212c4628489086e 0x10c53f88910f92))) (q (q (w 0x27bc1c9803f136a 0xcf44bb89d30dc2 0xe744964043810a 0xbc11886e31bee) (w 0x230c3f78ad5156e 0x122421b8a7f0086 0x26d42078403080a 0x27bc1c98193007e)) (q (w 0x23f446289d30dc2 0x25dc0428a511446 0xfe53f8555067a 0x3002021c1271be5) (w 0x3c094408596ba 0x106454b40b3802e 0x1bf46a38980816b 0x4a607c81eb152a)))) (q (q (q (w 0x184210dc2391ecd 0x1a6219bc4f10b86 0x1c6203bc09f00ee 0x874390433d868e) (w 0xb8c52e421d8c9e 0x1adc310887c8727 0x28040308a5c881f 0xeb449382910752)) (q (w 0x13c65d689f48913 0xfa2aac39d1395 0xe5c4e5455f8b1a 0x174c6f48a528b1b) (w 0x138c270849a8b3b 0x3604276803e89c3 0x28e4244896f09ca 0x280400f8a4b0c9e))) (q (q (w 0xe4c2aa89270b1a 0x138441387d10b3a 0x292c3278a3900ca 0x249c2c68a01003e) (w 0xe4c244896f0aaa 0x117612e845c8727 0xfa244c6cb0c8d 0x80c01f44e18b02)) (q (w 0x138e2c1803e8407 0xfa272c577007d 0x161401f45558b22 0x16062f6803e8aef) (w 0xfa100c201007d 0x179c01f41fd83fa 0x1406280803e8b07 0xfa2c2c5e9007d))))) (q (q (q (q (w 0x178c01f458d8bd6 0x1416282803e8b23 0xfa2c7c58f007d 0x15e401f45758aea) (w 0x15b62b6803e8af3 0xfa2cec5d7007d 0x176c01f459f8bb2 0x7de0fb803e8b73)) (q (w 0xfa103c207007d 0x187401f4205840a 0x1766309803e8baf 0xfa2edc617007d) (w 0x186c01f45e38c32 0x141e3018506807f 0x8322f3c6030bed 0x154c443420d8c06))) (q (q (w 0x14ae35d852a8bd3 0x38ca2f5c71b1931 0x1c9c25b45ed8e4e 0x15be35b856e896f) (w 0x17622fbc31b02c5 0x2f0a301c5db018a 0x1d2308c4c70146 0x12a4130826b023e)) (q (w 0x11bc30a8481095a 0x272a03ac4e104b6 0x1d212dc9ad0722 0xb1c7d44075898e) (w 0x7140c682090152 0xd5408f812506f6 0x151430185ad002e 0x14742ce85db0d1a)))) (q (q (q (w 0x29541c9825a838b 0x1414103803e8413 0x1b7c19086f8840f 0xb1e2bc856284b7) (w 0xc8648b801f1311 0x246a1c9c3911235 0x12a61c88481803e 0x270a2d5c5ab0e31)) (q (w 0x20f419d46138722 0x273a30bc32d0472 0x270a30cc93f020e 0xdba30dc39d0756) (w 0x9b21b7c101107a 0x29a2006c00d002e 0x8243fc426d9efe 0x18ae1048bb48c3b))) (q (q (w 0x1d7a323c20911ed 0x824416465d8412 0x1a9e104877e8d3b 0x1e0204cc2090131) (w 0x8243c446e18412 0x1b9610488328dc7 0x20a2380c2091055 0x82425947538412)) (q (w 0x1d7e1048b648967 0x20ba3b2c20919a1 0x824594476f8412 0x1dde1048e468ee3) (w 0x392a376c2090dd9 0x824761477f8412 0x1e161048ee28f03 0x3c8a3c3c2091a85))))))) (q (q (q (q (q (q (w 0x8247bb47898412 0x1e3610487b48f17 0x1122150c2090541 0x82431244498412) (w 0x2c610480b08c4b 0x358a3c7c2091bc9 0x82406947958412 0x1e7e1048aaa81a7)) (q (w 0xba202bc20900ad 0x8246cb42e98412 0x116e104845a8f4b 0x15f2153c209054d) (w 0x82426a457d8412 0x1566104855889ab 0x56a363c2090d8d 0x824155415b8412))) (q (q (w 0x8b45b585348413 0xaae328865308a6 0xc6619d83191169 0x13944ff8c37123d) (w 0x1434503857b0afe 0xc643f68ad70a5e 0x250c083880b0f36 0x281411a89670cc2)) (q (w 0x15ee087873b0b5e 0x30dc30dc61b123d 0x19442c28a028ca3 0x13c65b8a07196a) (w 0x2b5c390868f13fe 0x259c18c87ed1812 0x1cec2d78a05046a 0x43e087857b0bfe)))) (q (q (q (w 0xe743478d4d123d 0x1da44e18721053a 0x115411c8bfd0fd6 0xfdc1f389891ba2) (w 0x15ec39e810f1286 0x186a087c23512ce 0x43e39d810f02ca 0x5962c9862d0d01)) (q (w 0x1e1a18cc1010c35 0x143465b8d730efa 0x30542af8a071a4a 0x247c1b789ff1a5e) (w 0xb4c15c89c3073a 0x27ec6e88239087e 0x1fb456b8c091312 0xd241b587eb0fc2))) (q (q (w 0x8d44b3436f934a 0x2eac22a836f0af7 0x1b3435489430cc2 0xdbe4d28319021e) (w 0xc64316c6170af5 0x27fc08786cd1312 0x13c5f146519a5e 0x2d041ce81650afe)) (q (w 0x194448f457f9a5e 0x14a43658a030afe 0x1e442af457f821e 0xcec3f68c1515ae) (w 0x18b44ff823512ce 0x43c36689890632 0x26941b7857f140e 0x1b6414743198c36))))) (q (q (q (q (w 0x3b2c37a80a306df 0x1f3c3e588251126 0x15fe6e8821100ca 0x15ea316c7570cb9) (w 0x27fc7ae84f70afe 0x161c38f891f140e 0xc94271858b0ae2 0x1aa43668319140a)) (q (w 0x267a087c9a5021e 0xc66199832f00c2 0x202477584e30e41 0x260434886fb1136) (w 0xc6400f806114da 0x348c2718c5a864b 0x29b440487d11dd6 0x226c37d457f803e))) (q (q (w 0xc644cf82390afe 0x157c60a457f864a 0xb82330ca3b0ca3 0x1982170c57f0632) (w 0x264411c8eeb1a46 0xc022bfc319003e 0xdc42a984e301d2 0x264a180c2391dd6)) (q (w 0x263c0328ecb0cda 0x15fc114804f0602 0x20243f787d11042 0xc94170889b1126) (w 0x1762170c10f0632 0x263c27b855309c6 0x1762180c4ef0452 0x3a453e43258aa6)))) (q (q (q (w 0x13dc37e8fbd1292 0x13bc390832503d6 0x3252192c2290472 0x1d7c18f86f30cc6) (w 0x1f2c43884550aff 0x17cc5d588490fba 0x1ffc4008803100a 0xc447de8a151292)) (q (w 0x3bac27a84fd147a 0x138c2b881eb09ee 0x8e40048229064a 0x23ea180c3190602) (w 0x1a4439084e30b0e 0xc0618080611302 0x1f743e588710afd 0x200440188051092))) (q (q (w 0x13f41888fbd0ffe 0x11540f58eeb09ea 0x305464e8a610abe 0x8e450d80091a5e) (w 0xc4600f8a6d00c2 0x2eac3bd8f9d08a9 0x3b42f4894f0106 0xb5c1b8802901f2)) (q (w 0x1f243ee8aa1049a 0x13cc27b84fb1a46 0x8e41d783111476 0x286c4c880610292) (w 0xb841808a6d11ea 0x43c18c801f0296 0x154c094895c8053 0x1aa44cf873b0be6)))))) (q (q (q (q (q (w 0xebc2f9829e8253 0x4a40a4873b0e7a 0x43c01486a90296 0x16442ce89cc8053) (w 0xa7e34482cc8253 0x1a72166c11f0615 0xc0623182e1901e 0x2b8a188c3510e31)) (q (w 0x185a18ccd231a2e 0xcb418c432581f2 0x167454d43198472 0x4fc33a44558a3a) (w 0x61c03644fd8b1e 0x157c2728f5c80db 0x1d7c0bc83c08aff 0xac431280ad080a))) (q (q (w 0xb5c77a8381004e 0x1f8455c8c7f05a6 0x1f943f587f10ed2 0x90453988a90692) (w 0x185e3938ada82f3 0x3a1a330c4bb0e95 0x19b61998d0b0d6e 0x29a2340c59f0e7d)) (q (w 0x399a344c9cf0722 0x13ac3a5471f880a 0x5c40ba879e8ebf 0x1e9e277803e8efb) (w 0x36ea219ce5f0865 0x157c33f47b59586 0x80405447bd8afe 0x190c17286fa8f87)))) (q (q (q (w 0x158a172c8711572 0x398c7f5456389ca 0xcc01883708faf 0xce3498b708063) (w 0x1adc2b7856b1fbd 0x15ae2df81010482 0xcfe19f808b05e5 0x2d5a2b7c45f0f3d)) (q (w 0x41608284611cda 0x1a4e5508b5d1ded 0x31fa3f9c3331ce5 0x194a198c0630662) (w 0xb6c78f47f78146 0x2bb216dc91d1226 0x176a3fcc5770aa6 0x72405447fd8aee))) (q (q (w 0x10840fd87ba9023 0x43463484bb083e 0x17dc3a547bb87c6 0x302c0608342902b) (w 0x4436782371882 0x11ec04780410552 0x7f42ed40c187c6 0x814282803e846f)) (q (w 0x53618d814c8553 0x1d1c3a584eb0976 0x13ae30185db0687 0x13aa411c2cf07f1) (w 0x1f5c22d48298af2 0x147c227445b9596 0x81458780a88faf 0x20b65ac8ee49057))))) (q (q (q (q (w 0x2bea417c35d0e31 0x154c3a248318ada 0x20ce5428a688e8b 0xf0a41bcaf314d9) (w 0x1dc21dec3bd0e12 0x420b6c17502da 0x1b921e1c5910b3a 0x362a13ec27d0f8e)) (q (w 0x1f1e35d8bdb16be 0x1d1a41cc0a30621 0x3d74248483b8baa 0x20f62cf85e28923) (w 0x3c821ccc39912f9 0x20fe39f873d0b3e 0x212e3c88107172d 0x16b2429c0611529))) (q (q (w 0x2ae478945ab8b56 0x21663f687eb15ae 0x283a14fc56d053d 0xe644998d8f10a6) (w 0x167c2c28a2a8733 0x216e2c185da90a7 0x245a42fc55f0d0d 0x266c1b880f9073a)) (q (w 0x261a430c985188a 0x1fbc4308ce9041e 0x265c3548eab10f6 0x193c73b898e90df) (w 0x262448b83211322 0x26442c5802c90e7 0x164c77a845316a6 0x1fac3b48ab910e6)))) (q (q (q (w 0x24ec4c383ef1152 0x265c4cd86a919d2 0x176a016c86f188a 0x152c0b08dd11946) (w 0x114c5a989910b16 0x21cc2c9898f1dea 0x266c62289970d52 0x1da455c88711afa)) (q (w 0x21bc01688610fd6 0x267a016c99b0e72 0x262448b81618292 0x257c4cd83a9075a) (w 0x162c3904593805a 0x21862ee8bde8e73 0x245c4cd839d1309 0x177428e8e5090df))) (q (q (w 0x21f620c898290e7 0x8da443c5811755 0x200c2ab42378b02 0x359c7c0488b954a) (w 0x1c94284869d0db2 0x2de439989f50e0a 0x10dc10586c68a13 0x20243b683391a16)) (q (w 0x142445b88c31592 0x12144c283911306 0x262c46989930cf2 0x257c032899f1336) (w 0x1ab435e886f02c2 0x142628d85628417 0x1fbc7ab8f810d39 0x1db645b88c31092)))))))) (q (q (q (q (q (q (q (w 0x17ac380813310b9 0x156e2428f570ab6 0x10dc7c083390f1d 0x213c40487ef10aa) (w 0x3e247de478f90a2 0x156c34e876f0a2a 0x1af4356820b1eae 0x26141c889830f1e)) (q (w 0x19e44c78993090a 0x3744114804f0a12 0x264427189970bfe 0x257c4cd814b0642) (w 0x262c437898902c2 0x3dc42ad420b91a6 0x2cb22adc4850eda 0x2d3a36dc7230db6))) (q (q (w 0x1942ad84f30982 0x130636d84850f1e 0x2b2440483390d8d 0x2c5c45b88c303b2) (w 0x82c36d84c10e6e 0x19e46e8898b11a6 0x26141c88983090a 0x17fc02785091326)) (q (w 0x257c4cb8229131e 0xc844c884e302c2 0x266c4c4886f0296 0x82c014899c8417) (w 0x17fc4c283911306 0xc844c884e3132e 0x82e4cd886f0296 0xaec0168ff71305)))) (q (q (q (w 0x26440b0895f1fca 0x2624437814b0642 0xb610586351336 0x13067fb887d1339) (w 0x2624437816112be 0xb6105802d1336 0xb4105cce11309 0x13ce6e882f4805b)) (q (w 0x2c742f985930e75 0x13cc016455b9276 0x26240b0895f133e 0x156a279c86f0416) (w 0x8a46e88cb11f7a 0x3fec4c184f3131e 0xc840b0899112be 0x52c4cd820b1312))) (q (q (w 0x13044cb432190de 0x2644190898f0452 0x5844af899b003e 0x267c4af805110de) (w 0xb6016886f02c2 0xa2a028c5d30cd5 0x82c4c44161843a 0x174c319402d805a)) (q (w 0xaa62c782a88417 0x130a019c62f0065 0x35e41a5834d0062 0x31d2190c3691dee) (w 0x2960a380e1014a 0x1872070c56d1d6d 0x37dc3c244c18606 0x13ce3f885028987))))) (q (q (q (q (w 0x27943b18ed30d39 0xd6c591455b9166 0x1c8c392869c8b27 0x19241b786f08c67) (w 0x195a1b7c6a90c9a 0xc82324c0a30dae 0x47c2a5466b96ba 0x1b1e0f68eae8cf3)) (q (w 0x151222ac4e108a9 0x2dca36dc51b0ada 0x160c2eb47638b8e 0x146c2b685648edb) (w 0x1e166c4879e8adb 0x190a3c7c4fb0df5 0xe644ec484f848e 0x20de41b89ce90a3))) (q (q (w 0x199639f8ccf0cc9 0x8ba273c4e710f5 0x1c4c28f851d01ce 0x1f0e0fb87c2845f) (w 0x1b8242ac5811771 0x3f920f6c1dd03da 0x4cc3b843e187c2 0x12142f5855d0a26)) (q (w 0x110c17084668a27 0x17ae07c8aba8abb 0xb242ecfc70e7d 0x79458b43ed87da) (w 0x21f620f83cc90df 0x21ba44bc747137d 0x3cc4016486f8b8e 0x22b635486bb114f)))) (q (q (q (w 0x20564df8815112d 0x1d2c36c84010cd9 0x2054343466d8e8e 0x35428c46879356) (w 0x20561ce89a081ab 0x26821ebc3d70059 0x8f46164897872e 0x175c01680e903a6)) (q (w 0x2e0426886d10a96 0x21cc2a982bb135e 0x5244d8896109c6 0x26fc40a8919003e) (w 0x26f424a8897134a 0x1fcc0c448978c6a 0x22c64b081eb1fae 0x1d7e2ce86030ebd))) (q (q (w 0x4cc32e832300ad 0x3ad202bc1310eae 0x55e0ab87991ab6 0xc8c13d87b51b51) (w 0x225c33689608647 0x1a1c4d28149136e 0x1a1c4d281491162 0xbc27d80568cdb)) (q (w 0x20840ac82131d96 0x10dc40187a30f96 0x12140328157187a 0x77c42d893c80af) (w 0x269c46b805703a6 0x26cc17a801f1362 0x174c02782f50a12 0x7c4d887210cda)))))) (q (q (q (q (q (w 0x26940a48fd712c2 0x2c120abc687092a 0xe2436c827712ae 0xbd605185d3051e) (w 0x138c2c388b11355 0x7c0a489b102ae 0x174c1474157934a 0x2bcc4d0428f8146)) (q (w 0x1a1e35b8ca28cdb 0xa8c77f85f90a25 0x3a6a289c71b090a 0x19b40ab4799909a) (w 0x1c6c2428e3882af 0xeb41ce81648cdb 0x165e438859682cb 0x55e0ab88151231))) (q (q (w 0x26fa304cb130c11 0x1394390471b82ae 0x2bec24f85d88f6b 0x3bca24fc5531d6e) (w 0x160444048159946 0x1614300484d94b6 0x12e42f34601909a 0x3e6c4b144b5896a)) (q (w 0x216e1998560909b 0x216a440c0611229 0x974016489783d6 0x22c61a48f7a84bb) (w 0xb4c01084cb0d91 0x1ad42ac44cb85a2 0x2a943f088bd174e 0x8c01083710fd6)))) (q (q (q (w 0x602280030002 0x1c9c1a48f6d0ab1 0x2e9a001c009156e 0x1f5400384b10f02) (w 0xc30e40078dc2 0x10dc0ee80450d6a 0x2adc30e4003885e 0x11411c842f0fd6)) (q (w 0x237c194843703ba 0x2a9445e80028963 0x1c46683690007 0x19743f087d50002) (w 0x96411c84b10dc2 0x10dc0ee88df085e 0x132a000c0450652 0x8e43f088711d22))) (q (q (w 0x27141ce8920800f 0x16cc2e1879f145a 0x8c1a6834b178e 0x1fac35a833b06d2) (w 0xbfc1838007117e 0x237c21782590472 0x1e02283291dd6 0x1c0008003156d)) (q (w 0x646f82390652 0x414a80490c39 0x1f443f78bfd0472 0x10dc0ee88df085e) (w 0x1142001c3291012 0x38ac55b40078bca 0x4400c844c8047 0x95401644518036))))) (q (q (q (q (w 0x12c62bf85fe84ab 0x228a265c6bf1c61 0x27c5a684a70926 0x15663de85fe8927) (w 0x125a35ac5b90c01 0x26ea24bc49b1de2 0xbec37846c98e36 0x96448942fb8df6)) (q (w 0x1ef62c38a948df7 0xdc410ac2150579 0x1ebc3f88aa50a06 0x5d439581970f56) (w 0x2643b887d90b6a 0x5d61cd891a8133 0x24523d5c5611249 0x3054348892510b6))) (q (q (w 0x1cdc35b892f0e42 0x22ce48f85c703ca 0x10dc19981751229 0x79445988c31012) (w 0x32e432c48b3923e 0x249413382f10d1e 0x30c438d89f50e0e 0x2ac473e8b7b15d6)) (q (w 0x1aa45e3880710d6 0x108c01685c70e6e 0x79421b88011596 0x22cc2c387aa85e3) (w 0x79419982f11252 0x5d448a85c7123e 0x10dc05b8dc685e3 0x2f64677880110ce)))) (q (q (q (w 0x1adc45c40b79f6a 0x19cc019465989ee 0x146c28f87d71eba 0x19ce5a1802c8067) (w 0x1c1e13584c7180d 0x57a133c2670059 0x1cfc3d5c59f0b0a 0x22d63d5873a9167)) (q (w 0xfe445ccc9d1235 0xb3c1e489371166 0x14aa1fcc19306ca 0xe1455644e789ce) (w 0x174c2f1838909d2 0xc6c0b187c30146 0x24bc365874b0e8e 0x2eac39d891d09ce))) (q (q (w 0x3d741fc89130b02 0xf2449b84950a9a 0xc6c0b185fe870b 0x27d420e891a82c7) (w 0x1d1c0b1892f09ce 0xe1449584e50e96 0xe442ac4163926e 0x58e0b18d3c870b)) (q (w 0x1fbc48c88a90ce1 0x28a448d887b0722 0x24bc34a86bb122a 0x157c42f8c150e42) (w 0x58e49b8163124a 0x6a40af84d10bb1 0xaec2718553059e 0x57a1e4c1631252))))))) (q (q (q (q (q (q (w 0xf24758864d10c2 0x24a427182bb0e42 0x1b3445a416382c6 0x22ca1e4c163005a) (w 0xfe60b1802d07ca 0x16bc2c08caf05f1 0x3c9442c8ad485f3 0x1cfc35483f71226)) (q (w 0x58c01682f90e76 0x249422c83f9123a 0x1394495850d0abe 0xf2449784e31252) (w 0xb41f988b285f3 0xc6c408416382c6 0x1d2c3a385db0c06 0x58c48c82f90f56))) (q (q (w 0xbe64998163926e 0x24da1d8c3b1126d 0xc9c32e43c995e6 0xc9e70d871f0f16) (w 0x39d21fcc6bb1449 0x2d5401644e9865a 0x16061cd89328a9b 0x342a301c3f30059)) (q (w 0x245419984010466 0xe5c48f89370b02 0xb2119c2f91266 0x327451b891d17fa) (w 0x20243f782591226 0x1d2436c8b051136 0x245419982f90466 0x24dc1c889190b02)))) (q (q (q (w 0x8ce4998397123e 0x28dc0168b1b1a21 0x247445883491226 0x34bc4948c9d1256) (w 0xbe411989250452 0xe4448c8581122a 0x24cc1cb891f126e 0x200c1fb86fa8467)) (q (w 0x22a43548aa50e7a 0x246464e891d041e 0x245419982f90722 0xe5c48f89370b02) (w 0x83c0a146959266 0x1a5401686bb0f8e 0x160448a892f19b6 0x247c49b83911232))) (q (q (w 0x50e1198933072e 0xb4119c6bb02f1 0x244c64e8e45123a 0x1a5619989371242) (w 0x165e2ab85971009 0x87458083830711 0x28c2e98eb102be 0x24942cb8695125e)) (q (w 0x160448a82f90c9e 0x50e49989370286 0x74c0168d770f71 0x1cb439f83e907ee) (w 0x244c64e891d1926 0x20021c1c915126e 0x155c79285c11016 0x24540a189290706))))) (q (q (q (q (w 0x24cc69d82f90b02 0x246c0a1c3c9123e 0xf261aa8f9e8707 0xb22adcacb0ab5) (w 0x1a244d84487890e 0x1a562c180768b03 0x3d4c39f859f19a5 0x1a5401643f387e6)) (q (w 0xbb6176802c8d2b 0xd0a161c2c30059 0x17c1954205840a 0xd0e1f8802c8657) (w 0xb21f1c3e30059 0x9a401643eb87d6 0x996132802c84d3 0xb2129c2530059))) (q (q (w 0xf9401643dd87ba 0xfc6366802c87cb 0xb21fec2cf07f9 0xb3c13742f385e6) (w 0x1b36368802c84df 0xb2367c6cf0059 0xb3c16540938126 0xb2616782c88597)) (q (w 0xb21fbc3f70059 0x23c01642c5858a 0xbae175802c811f 0xb2368c2cf0dad) (w 0x22c01642c18582 0x236046802c8117 0xb236bc74f0059 0xb3c18a46fb971a)))) (q (q (q (w 0x1d3e464802c862b 0xb226dc4db0059 0xb7c01645678ace 0x896167822485bf) (w 0xd023d5cf590059 0x2afc0164341859e 0x20465e4802c8f8f 0xb242cceb30059)) (q (w 0x30ec01644d789ae 0x27e04f802c9167 0xb245ace450059 0x37ac01648bb946e) (w 0x23266b6802c918b 0xb2467cb6d0059 0xb3c05d46978d2e 0x31e063802c8177))) (q (q (w 0xb20e5c1cb0059 0xc2c01648d19726 0x6060c0802c8617 0x2b1a108c2cf0421) (w 0x91401648d3859e 0x23561678b26848b 0xb2253c4a70059 0x117401648d79e02)) (q (w 0x36167800c88bb 0xb246cc2cf1e69 0x73401642498492 0x1d863b0802c839b) (w 0xb2021c0430059 0xb3401646d58daa 0x306060802c859b 0xb203bc0770059)))))) (q (q (q (q (q (w 0xcfc01648dd9bde 0xbbe177802c867f 0xb2444c8890059 0x37fc01647bb8f76) (w 0xa6167802891cb 0x192242ac8550059 0xb3c0d44649859e 0x29616780a48353)) (q (w 0xb2167c4930059 0x138c2a2402d87e6 0xdfa1f9c583024a 0x1c5c28f854b0d36) (w 0xfcc2c1812509ae 0x1a6a1f9c4e30686 0x1b446e449384a6 0x22cc0278f5a80db))) (q (q (w 0x180c7f2469b8bfe 0xe4e1d283929167 0x314241dc83b1eb5 0x13c2b1856901be) (w 0xe941c88c150d36 0x270a06fc4e5187e 0xe441d08393003e 0x158e1d086128727)) (q (w 0x6234dc2650fad 0xc4c18681150e9e 0x15940e78427028a 0x20ec28d8de70e9a) (w 0x274428485d5051a 0x1c841d283910742 0x30fc1c9868909c6 0x196c3eb8f3c828b)))) (q (q (q (w 0x5141a980430ec2 0x1a24271864f0bfe 0x3640f941458726 0x1294251803f0aca) (w 0x1c844e885090a36 0xe8c1c88e8909c6 0x274206cc4e30e42 0xe440a280d901be)) (q (w 0x2cca06cc3930d12 0xdf413282530fae 0x393427d877681bf 0xc8c7658c7b0426) (w 0x275460a89c9109a 0x1e8c3e588211896 0x2c0c40088031596 0x24fc4e281df0666))) (q (q (w 0x138c1f983911236 0xe9444083930d12 0x1c9c06c8c3f0746 0x2b3458140d98ac6) (w 0x246c49f89d51896 0x1c9c06c85ff028b 0x1a241f984e30722 0xe942b188810726)) (q (w 0x6206ccc3f0746 0x1f5c34686390b22 0x27d41a98043039a 0x1a2427181c501b2) (w 0x36660c8c3f0726 0x58c016801f0d11 0xe841d280d91fca 0xe942548688805b))))) (q (q (q (q (w 0x58e1d080d98c26 0x27144e481df00ad 0xccc48d88db13a2 0x138c60a804f1062) (w 0xe4439381451102 0xf744fa86131102 0xe941d0802d0686 0x276c61f81630746)) (q (w 0x24fc01686030722 0x71601683430722 0x5120e7c343127d 0x7142ff89db0e4e) (w 0xe441d186131102 0x27d41d2816309c6 0xb41ee86030686 0x276a016cc3f0742))) (q (q (w 0x30a400841638c06 0x39ac79e84d313b6 0x37c1bf8c730e2e 0x1c6206fc64f0bfe) (w 0x1c4ed873f0a7a 0x37c1b98127022a 0x225c15240df82c6 0x1cf42ee85af16de)) (q (w 0x276c301873f1346 0x37e01680df0b0e 0x21a0b1c3a512fe 0xe9430183a301be) (w 0x24d40a48162810f 0x35fa043c3a5010e 0x1a3438b87d70cb6 0x73c1bf40df8b0e)))) (q (q (q (w 0x1c5c3eb865b04ca 0xdfc38a844082c7 0x3d740938265039e 0x71606f868d0ae2) (w 0x24fc1a18e151ff9 0xccc34341cf805a 0x1eac4a489550fe6 0x73c4fa80c70072)) (q (w 0x4c08a83570a92 0xf40a48163038a 0xb4043872d03d6 0xe9448d416381be) (w 0xf743b0416382c6 0x135c49f41c586aa 0x64c0a2416382c6 0x516396803d0e4e))) (q (q (w 0x73e1ba8b011dc9 0x73c0f9c1451235 0xd5412985e5074a 0x73a129c163010e) (w 0x7ca132c1f30146 0x21c0b1826504ce 0x4c45241f3874a 0x24bc32c892484cb)) (q (w 0x49c457847b028a 0xd5c346858b04ca 0x94c06f81f30e2e 0x5160b18087005a) (w 0x2e643d88090171 0x18fc0f9c8971481 0x8b4229891b0172 0x6042a4861f1102))))))))) (q (q (q (q (q (q (q (q (w 0x18e432d871901be 0x31c0e283a50fae 0x27d41a983a30086 0xb40b185c7028a) (w 0xccc0de4043810e 0x193c2d781f30173 0xe9448d803d03d6 0x21c396802d0086)) (q (w 0xdd42a085fe805b 0xe44021802d04ce 0x44132402d85c6 0x1a6c1bf403d8032) (w 0x177400840438616 0xb60168c3e810f 0x31e6188e3b1825 0x1522016c02d0ac5))) (q (q (w 0x307a06fc8af0086 0x200207fc46101fe 0xccc2938bf1010a 0xb601680d8810b) (w 0x36649a82f11225 0x273a016c3a10059 0x22820a2c9c30902 0x3cc2974163871e)) (q (w 0x6c01e40f38a22 0x22743528502807b 0x6061a480090fe2 0x6f6492801f1475) (w 0xe440ab820f1e91 0x24d400f8a6a82af 0x7ce07c896a838b 0x20243f784d5156d)))) (q (q (q (w 0x12740f488c301ea 0x236c4b1820f8b7e 0x414e4253938a 0x2a943b48803051b) (w 0x8e419483690fd6 0x227406a83c4854b 0x1a7c31386a11d52 0x1b8c2e185b30dca)) (q (w 0x237c5bc8aa30cba 0x200c45e871f1b52 0x1f9455287f11592 0x35639383490012) (w 0x230c40487d10519 0xca411c82a5178e 0xb8e06a8ab6851b 0x932185c27912c5))) (q (q (w 0x3b3c320430d85fe 0xc4e361845f0b92 0x3d1a191c23915f1 0x210c3f78ab91ba6) (w 0xdce12386c5108e 0x1c3c38588191e8d 0x40412383731f62 0x18021b9c6c508b2)) (q (w 0x114c206437d8b3e 0x26fc57388628727 0x3a409181250226 0x48e12a84868227) (w 0x14e11e86c500a5 0x25721eec79d02b1 0xea448989430292 0x8f404243f3875a))))) (q (q (q (q (w 0x10644ad40858d6e 0x19aa206c3f31272 0x30f440080651542 0x7ac00f83330a4e) (w 0x24e446584418482 0x12064a1871b07e6 0x3b40e08551008d 0x2fec63d821300b6)) (q (w 0x252403284ed1e56 0x1e8c0f58333128a 0x149c40188210f96 0x255411483f31272) (w 0x7c4a7871b0902 0x15a023c9131286 0x24e419989451196 0x3034442405b87e6))) (q (q (w 0x119a19cc33904f6 0x3b2c24c84bf0062 0x1f243e78aa1104a 0x145474181548063) (w 0x8fc7c4877701da 0x203c0188e770426 0x7c0f381d90cba 0xccc00480650672)) (q (w 0x2544038805b0063 0x17fc4a4804f0a12 0x251446586350452 0x138c38d83f31272) (w 0x253c4ae8391008e 0x24fc1cb8943003e 0x2a842ca405b9226 0xd9c64e894080e3)))) (q (q (q (w 0x3b61f989390666 0x3b44a481570c9d 0x255420682bb0d52 0x1c6c1f9893900b6) (w 0x253c4ae8391008e 0x24fc1cb8943003e 0xc6c41540479226 0x11c1ce893e80b7)) (q (w 0x3b64d18e1c808f 0xdf2023c04712b1 0x15bc31f41578e5a 0x18f20f3c7050e56) (w 0x1ac434e4213915a 0x398c42b8b091da6 0x49c0098f0a8673 0x19721b3c11f022a))) (q (q (w 0x42a088c78d0222 0x130a002c24b000a 0x8fc1188da91b56 0xd54591410b956e) (w 0xdf628f80e68497 0x27d21f9c3d7079d 0x75415f440d9152 0x1f4c35380eb0b6a)) (q (w 0x1a8c40687510602 0x1f423183050432 0x190c0c884e905a6 0x1aec4e38de10702) (w 0x1f743d6801f047a 0x200c3e5880116ba 0xcb412c880510e2 0x756101804681d7)))))) (q (q (q (q (q (w 0x202101c855008d 0x1bf2040c32d0472 0xe5c509421983ca 0x119e550855a857f) (w 0x119c4008b0300e5 0x28d448783971426 0x1734083850a8903 0x5a424089be890f)) (q (w 0x24da240c9dd152a 0xe742ff83f10052 0xa60b489bf0576 0x126652483f11d45) (w 0x24dc1f882391f79 0x5a44df8c670e76 0x1ca251c5af0666 0x2a2c039c2411f7a))) (q (q (w 0x5a44df8a970946 0x26fa251ca950666 0x1ce199816900e6 0x86473280c70931) (w 0x6c407c81df0052 0x10ac54b8703126e 0x2a2c2518169137e 0x2922039ca9500e6)) (q (w 0x77c27187bd0ac2 0x1cc63389370362 0xafc54a83330946 0x1ce4ee8a950902) (w 0x31e19686bf1945 0x7b20d8c6451529 0x3fa414b83031f86 0x342c21b8ae11cc6)))) (q (q (q (w 0x8e440487ef0fa2 0x22d405a42bf8652 0xa141608ce68903 0xb065658338850b) (w 0x12661fb85f30ce5 0x128e00f8c7114d9 0x3e047698bb30411 0x3bac4008aa11596)) (q (w 0x21644fc44a98666 0x20243f7810b0226 0x1cdc58b88c303a6 0x2a5c1998a35121e) (w 0x26fc00f8a6d0932 0x216225fc4a302d2 0x42c21b89f903a6 0x18cc39988c31012))) (q (q (w 0x28d44878f810226 0x128c0b489bf0666 0x126454b84bf0d7a 0x1da085c01f14da) (w 0x2de44fc8a9509c6 0x128c0858aa5117a 0x29b424c8a970952 0x28d40b489bf003e)) (q (w 0x85473b4077921e 0x1f542d18a490a06 0x1af43ca87711d46 0x1c9c5518da90d52) (w 0x2a54271824913f2 0x10dc76984010372 0x200c45e8df71a16 0x1fac55287f10ed2))))) (q (q (q (q (w 0x12a425183330fca 0x7c5368499152e 0x243c51a8169137e 0x138c5e6407780ee) (w 0x12a42518113152a 0x7c5368499152e 0x243c51a8169137e 0x42c03b80468217)) (q (w 0x12045454077808e 0x5a44df804700ee 0x2af203bc01f14da 0x2d435d85f302f2) (w 0x7c5368047146a 0x319c49b80770666 0x26fc0d889dd00e6 0x138c01440b582d2))) (q (q (w 0x19410d802983d6 0x29b42158fd51492 0x42e0b489bf003e 0x42c07480290df9) (w 0x29b421585f3152a 0x5a44df8937003e 0xd2439384ca8053 0x1cdc264876e8217)) (q (w 0x1c8c3f088bd05ae 0x132c3f58aa50e4a 0x442089c6bf06d2 0x37dc12681d905fe) (w 0x1fbc3f18a990f72 0x1c2439888c31012 0x2a5c35f84a90226 0x8e405a8a8b0052)))) (q (q (q (w 0x24dc00f833300ee 0x1cc02381b118ce 0x5a44df8a35121e 0x160c023402993ba) (w 0x1de1cd839880e7 0x28c33b8be50065 0xce34285d10506 0xa44c0807713b9)) (q (w 0x1de04780408053 0x11a05acbad008d 0x22d40234111813e 0x6c61f5804682d3) (w 0x766390864d10c1 0x11a10ac7d70d31 0x171c2a582498236 0x22dc19c42838b5e))) (q (q (w 0x7f402343398fca 0xfae1d0897c83fb 0x12064b388810051 0x25f41f5c3a507d6) (w 0x128e1d084808933 0x1b225fc4d11c39 0x494023406d9036 0xa40fd8660824b)) (q (w 0x13467e48ae08987 0xa2048c09108f1 0x1d2c01444798e92 0xf1c1e5808889ab) (w 0x130c014874b0976 0x31c5084089822e 0x64c35a43c793fe 0x2241ac88a08797))))))) (q (q (q (q (q (q (w 0x151a044c36106be 0x112c44a86ff0b16 0xc186842e8977 0x253446188010fc6) (w 0x1afc19785bf0e6e 0x1c2472e40038472 0x116a186c4d1086e 0x6f44ff445b9542)) (q (w 0x130e34987c8837b 0x13462a9857707f5 0xefc1e082b102d9 0x188c359863c82db) (w 0x3ec07c89b089af 0x13ae2ce84ea89db 0x2842281c4e30ed9 0xfec45541c5838a))) (q (q (w 0x122a1fdc5d90a02 0x13342ec42898512 0x14262fa8028899b 0x142e15d86cb09a1) (w 0xc421e5c3cb008d 0x178402345118a3a 0x14be08385ca8a2b 0xea265c2390995)) (q (w 0x8845a680dd06ee 0x3762f586c88077 0xdde317825716e1 0x43a29ec01d1265) (w 0x6d4023454186ca 0x107620e80288aa3 0x2a4a18bc317084d 0x104451442796f6)))) (q (q (q (w 0x158e7c980468ab7 0x14742bb859d0a89 0x151473580428acb 0x10e38b80428adf) (w 0x10ba2cac38f13b1 0x168e19481411002 0xa2119c3330465 0x3e419d45cb96b6)) (q (w 0xa9c2d986468bab 0x10c421787331546 0xa9e39387ff116e 0xf8c34a84e3059d) (w 0xd2467c42cf8b06 0xdc2218c0090e4e 0x1d6a276c36509da 0x77c2768aa51006))) (q (q (w 0x106453586d3008e 0x1c6c44083330482 0x52c5348149005a 0xa22ecca650052) (w 0x4d43b845e18e8e 0x17d61ce89ce826b 0x1764494860194d2 0x188e2fa89288bb3)) (q (w 0x24a2161c2c310f9 0x25cc313c149075a 0x29ac2c084190c5f 0x18ce5328a690052) (w 0x23d449484410175 0x17d42ec8a650052 0x190653485810177 0x5e42f48bab13e9))))) (q (q (q (q (w 0x18419285e9808e 0x217c51d86011252 0x286c31985810c82 0x1aec21588d90052) (w 0x18062ec8a6514d2 0x29942ec82e714d5 0x25cc27685e885cf 0xb9c1ce839b1252)) (q (w 0x10ac35d88d91436 0x21ec3f789cf048e 0x29a43008a651842 0x160453480bb0bb2) (w 0xb9e31380288177 0x23d450d84a90b01 0xb9c4b985f51252 0x1de415c802a89db))) (q (q (w 0x237c6d481ed0ee2 0xa2015c43703ba 0x27d41a48d0f1bae 0x2ec023866507ce) (w 0x13b6276858114d6 0x8e42768fbd0c45 0x18bc2c0842b11b2 0x119c40044ed8052)) (q (w 0x1d622ecc55708cf 0x8fc11885af0d8e 0x1eb4435873b13ea 0xfc44678fbd01f2) (w 0x29ac5268801100e 0x23d40f584a90a4e 0xb44d880bb1436 0xb9c4b9833309da)))) (q (q (q (w 0xccc02b423f8c46 0x194451d84850062 0x18405d863511ea 0x24a4014823f0b02) (w 0x15e50d8a610bea 0x15c02784e50f2d 0xa411f8651139e 0x31bc2ac40578176)) (q (w 0x174c05183890292 0x8fc05d80570962 0x15e2fa89290052 0xf7c02340bb94d2) (w 0x8fe1f180468293 0xaa173cc9d0051 0x16f43c3802b8d5e 0x100c37182590b62))) (q (q (w 0x1c7c70d832f085e 0x1c7c015877087bf 0x10bc20182591c36 0x101421a402b865e) (w 0x1b043c0443583ba 0x1522168c2d305a2 0x20cc01d44e591aa 0xa201dc2210a52)) (q (w 0x20fc54344ed95e6 0x13b441184270a56 0x1fac5528ab9117a 0x8e41b289f5177a) (w 0x109e08381930732 0x65c0cd807f0ef9 0x66405781968337 0x1b61b0806c815f)))))) (q (q (q (q (q (w 0xa2060c2690181 0xd8605481998586 0x1cea2c0c5ef1111 0x16c601e86cd0bde) (w 0x149c73b8de105c9 0xb966fb87690666 0x9043f58aa51006 0xa403085291152)) (q (w 0x1d7c1d745bd8d52 0x3c7443645e989c6 0x161c614900d0166 0x1e8c2f48ead1482) (w 0xfdc0238b031006 0x10ac2de873f150e 0x16c42ee851d06ca 0xe0c01480610522))) (q (q (w 0x235c4fa40b387e2 0x3b6c2d885dd0166 0x1b3c01e40b38b62 0x16f62c8803c8b63) (w 0x2ca2fac59d14b5 0x2ce00f80bb0296 0x3b2a300c6d908f1 0x19417a85271866)) (q (w 0x291c7ae84e309ee 0x29dc1998fd50a96 0xbd600f80bb034a 0x88c61685b11a05) (w 0x1c4c01480610296 0x88e00f80bb0a3a 0x88c2ff84850061 0xc631a802900c2)))) (q (q (q (w 0xc4111c229148d 0x29dc518890b0a72 0x3a400f80bb034a 0xa40308a9305ea) (w 0x138c2928a468063 0x3a401885431f5e 0x2ec014806105ea 0x17d2018ca93003e)) (q (w 0xa403088970b22 0x88c00f80bb0b5e 0xc4549801f0176 0x138c2758ee48063) (w 0x11bc5238c630052 0x184215803108a6 0x2a4c00f80bb0052 0x7c1dd80ba8063))) (q (q (w 0x291c2618e76834b 0x10ac22984eb034a 0x7c05d84e30482 0x1840188a890882) (w 0x696549890b0052 0x200c76e8c7d0859 0xdc43f58aa50ed2 0x11c0a380f903be)) (q (w 0x31e438b851f0a36 0x52c2a585470b06 0x904199801f0176 0x1e0a0a3c02900c2) (w 0x145c353812f02ee 0x1d44180880d069a 0x9e431f86b908c6 0x193c3108bdb04f6))))) (q (q (q (q (w 0x37846c68a4700be 0x2ae476e8e77053a 0xdc43f687eb0ed2 0xebc0d2814701d2) (w 0x2a24220824109c6 0x242c51883330062 0x52c1b2842b1526 0x184148801f0176)) (q (w 0x13bc66b40318052 0x100402381d30a06 0x149c6858b03086e 0x1fac55288711006) (w 0x4be00f80bb0666 0xebc0978ad50ce1 0xa440a583650856 0x4be074802900c2))) (q (q (w 0xa403084671605 0x1841488afe828f 0x5de215814b0052 0x15403b412f825e) (w 0x27c03681590026 0x7cc3d1804707c6 0x1f9c4008803045a 0x7c05d83330a4e)) (q (w 0xa403086fd025e 0x16f203bc9f503d6 0x10ac271854b09d6 0x1dc0bb81a58052) (w 0x4bc00f80bb0296 0xb3c16187c280ef 0x1c24090417787c6 0x1afc11c81131cee)))) (q (q (q (w 0xccc2708a4502ee 0x160c516854b115e 0x7c05d814b034a 0x27d4097802900c2) (w 0x44e03b80f9008e 0x18419486bf0619 0xf2090c1eb0052 0x3b340e1417789be)) (q (w 0xb7c1e684011bb6 0x10411681770d52 0x29c10680bd018a 0x14743eb808f094e) (w 0x27c0f5814b0856 0x22bc07c804707c6 0x2ec097812113ea 0x152403b8113003e))) (q (q (w 0x29e097801f0176 0x177c0a585f10079 0x11c053801f0176 0x18203bc07701f2) (w 0x12a2053c0290a4e 0x200c21887a31b7e 0x7ac01480610ffe 0xeda053c077014e)) (q (w 0x11c2c1854b09c6 0x2ec0a583650856 0x29c0978291003e 0x1e82062c02900c2) (w 0x152c27184e11a26 0x3e40ef81e90b5e 0xa4030801f0176 0x29c03b8349025e)))))))) (q (q (q (q (q (q (w 0x164c4ec4077818a 0x14742d681850972 0x11c23d85831dca 0x241c20c8147150e) (w 0x18400f80bb145a 0x1332053c0770052 0x138c2f4803d09a6 0x52c1b2842b014e)) (q (w 0x184148801f0176 0x29e01880770052 0xa403084190061 0x240451384a8818b) (w 0xc40148061018a 0x23b425440c5814e 0xa40308c63142a 0xc4053807708a6))) (q (q (w 0x1dc00f80bb08de 0x862018c0c50062 0xc4059804701f2 0x27d203bc02900c2) (w 0x1dc2f98bab156e 0x2a8411c801f0176 0x2cc03087b91002 0x1de0f580290062)) (q (w 0x3bd46e682fd06f1 0x39dc12683811452 0x1f8455c8de1052e 0x2cc19482390ed2) (w 0x7c05d82bb0d52 0xa403080770062 0x22a42788046814f 0x2ec05387eb0baa)))) (q (q (q (w 0xa40598061003e 0x2e0401e40a78062 0x154c19d80e90a96 0x138c15d80b30352) (w 0x1dc018801f0176 0x3160a5802900c2 0x153a089ccff0429 0x102408988231e76)) (q (w 0x9dc52082ad093e 0x1f8414b8e77049a 0x29c06287eb0ed2 0x8e40a584e3075e) (w 0x1aa47f285530652 0xd94030829104de 0x2ec15d80b30352 0xc403b8029003e))) (q (q (w 0x5cc3c140a78856 0x1d443bf870d0eee 0x373453a82fd0602 0xe0477a84d70c7a) (w 0x37841958297049a 0x1f8455c84e1093e 0x1fb43f58a450ed2 0x8e407c85d5064a)) (q (w 0x2cc51686a90652 0xc400f80bb0576 0x29c543890700ee 0x13c2062c02900c2) (w 0x2a1c062804702f2 0x2cc19480a7145a 0x1dc15d86a900c2 0xa4018801f0176))))) (q (q (q (q (w 0x20f41c98548814f 0x1f3c0cf81a3104a 0x1941928d23008e 0x3f942a98239148a) (w 0x17a45df84550a3a 0x1dc0538eb1007a 0xa4401880b30652 0x7c05d802900c2)) (q (w 0xc61b2842b0296 0x3b6c0ec858b0705 0x3ac401e40618062 0x3ac44e6407780c2) (w 0x18603b839d00c2 0xa402385971391 0xafc44d818880ef 0xa44e489c511b6))) (q (q (w 0x15c03b88bb065e 0x1de1ce80611d4a 0x80a053c8010aad 0x2ce1b58ae1020e) (w 0x233c19d88870c31 0x18402b80b30836 0xb1c2d78fa68167 0x4d431540c59052)) (q (w 0x19b46d182a3194a 0x3144e88b47090a 0x271413d806300ba 0x8e418f8081053a) (w 0x13c01480090856 0x236c56488490666 0xc6c09e405d820e 0x27443a587470ad2)))) (q (q (q (w 0x233c39d85af196e 0x10ac083805d07e2 0x18423e804f00ae 0x1f942aa80291d4a) (w 0x1f843b487ed15ae 0x1dc1ce80b30fd6 0x155411b80471392 0x13e7528077073a)) (q (w 0x13c02ec39d12c5 0xeb44b1404f875a 0xc4027838280c3 0x1de55082c0809f) (w 0x5141cd88810942 0x14a40148921118e 0xc402789350856 0x9c407183628167))) (q (q (w 0xcc05181cf0502 0x114c4958f5d1d7e 0x22f42a48eed1042 0xd940f48b7901d2) (w 0x14747d7892513ea 0x1a44462815f0bbe 0xbc002403384ba 0xdac1b487930f7e)) (q (w 0xc440487ef064e 0x146438840058692 0x114c30f80cb1d7e 0x67412286530396) (w 0x3b4c354820908ba 0x1441388c31546 0x3ebc49280330b86 0x57c2cd851d0bbe)))))) (q (q (q (q (q (w 0x2454348825d118a 0x248446386350012 0x2ec21582f101b2 0x27d439383490166) (w 0x16018804f126a 0xda4171820b0fd5 0xccc1a48921118e 0x1aa4751892509ee)) (q (w 0x1c9c39985af1546 0x2cc05d804f126a 0x13cc3ff402f8062 0xce0f682bd086e) (w 0x1b7c2428eb5054d 0xcc49580970806 0x3a406680cf1dda 0x8c431d80d506d6))) (q (q (w 0x2494017822d1f12 0x1c042598ea30fb2 0x279c35485af0412 0x2ecc55187331da6) (w 0x10ac1788921118e 0x1c9c1a480b30176 0xccc027893513ea 0xaf2017c031000a)) (q (w 0x33c06883c50302 0x1b847c482310faa 0xc9c6d4836b06d2 0x1fbc019c1b71c36) (w 0x22dc46187f11012 0xd243938005005e 0x24d449088c713ea 0x72a002c031009e)))) (q (q (q (w 0x1b413280c10d22 0xee41f1809f05b6 0x10ac17880d9000a 0x2ec018804f126a) (w 0xc40ba40058166 0x181c3848e20805f 0x1afc186828d054a 0x24d40178881065e)) (q (w 0xc40148005009e 0xc445c8028800b 0x1f0c04681ac80db 0x31e410b82850152) (w 0x9542c9835b0a7e 0x160c18e82150246 0x126a04bc4e30bd2 0x2ddc14d86f90cc6))) (q (q (w 0x6dc6d484370162 0x20043e4881f1122 0x2ce19c80770fe2 0xd9448d809700ae) (w 0x143288333124a 0x11c1a487270996 0x231c03689f502b6 0x2204490804f126a)) (q (w 0xc4014842b005e 0x1f246e4863a812f 0x15c59680770d52 0xa3c27182770db2) (w 0x174c05185ff0712 0x27d439380970962 0xbc440833300da 0x231c4908935000a))))) (q (q (q (q (w 0x1602780310052 0x271446d80b31391 0x1c9c01883331996 0x276c4b189f50836) (w 0x167478c402f80ae 0xbc1b285db0b22 0xe741d685550bfe 0x81402780050ca2)) (q (w 0xbe2158029000a 0x142aa82dd0bfd 0x17fa017c029005e 0x1c7a036c1650b16) (w 0x127410788c31012 0x141d6805c812f 0x16bc41682828167 0x162c08d89f516f2))) (q (q (w 0xbc01980b2818b 0x10c43f887270692 0x20243f787d11c7e 0xeb406288b71186) (w 0xce4fa802f000a 0xe741d6871f04a5 0x15c24e88c31012 0x27d401780050066)) (q (w 0x2ce1ce89da8067 0xce002804f0066 0x276c062c39d0009 0x18400240cb809e) (w 0x57446187ef15c2 0xcc4fa83490196 0xeb40024033818a 0x1ac04885e680c3)))) (q (q (w 0x6ac0da80a9030e 0x9a404781170fd2 0x27c16186390272 0x1ae04483e30f76) (w 0x258c02b800313b5 0x14014806100d6 0xe019804f005e 0x258a02bc04f13b5)) (q (w 0x1afc398870915c2 0xeb45508acb00ae 0x1afc7ee4057800a 0x22444ed8ea5065e) (w 0x14017804f00ae 0x9f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792319407653467446512659537929),(1,75264081834659612197396533),(2,1121522211497713717),(3,124804368728166),(4,974901),(5,315820090035538133399380426651949542580260),(6,810740302977589293),(8,14631403653),(9,729663412841750553),(10,1531292598890307604),(12,14631403667),(13,14631403683),(14,10330613559580208341014),(15,5704785945),(17,563000534916046884),(18,4612122918173140164633),(20,254),(21,435611277676259751311662625511887413256198),(22,16711589932),(23,1121522207739617333),(24,4362510361),(25,9187509975287142555701),(28,125357748953229),(29,1117009817590079637),(30,119860458881089),(31,118761215754336),(33,7859263338287885090860),(35,1277980),(37,1540295950055694343),(38,905319193217540233),(39,9187509973081945186349),(40,1121526064956866662),(41,15385147562958698946601),(45,1076465325107781728),(46,136900473200680),(51,9740205143287027277828),(52,1139538264443166822),(54,136904566841446),(56,229254952820781),(57,121510329843740),(58,8449568162992670687328),(59,126035128763685774618337286),(60,900812294652559497),(62,90673421170501635002310673),(64,11068393250537116868637),(66,37782658542144952042070041),(67,1139532216055464069),(69,79724056453164),(70,86321394720812),(73,112710479093804),(75,2535541386516189096561751393378310),(76,79327478062417243668854350739719159961110295118741510),(77,1117020815994716263),(79,102815277228076),(80,14362927207),(81,15369789542),(82,4340906128920235752770040612667437),(83,1873550775662485533),(84,11678236816),(87,10478164980977407000593),(88,29015916919841163728584713),(89,138555176460412),(90,139102516633628),(91,1393928619754375390240381297546493832613494790),(92,4612140932571649613856),(93,14227767361),(96,4645199219728307279557854323843116),(97,16711688216),(98,1121522213578088501),(99,13577366641534864564265),(101,1121522209618665525),(105,387334858533429264),(107,124824616366432827151122451),(109,959372284820365376),(110,11364005052866367823897),(111,66498779274588898083373100),(112,990910129817288800),(114,117661972979867),(115,1031440325292630162),(117,2048763550286114379647491600752646),(118,1139541013154988077),(119,2068993960362527685788170719436804),(121,1531274456545337363),(126,125359560605799),(127,107606942186582413068673029),(130,881516070392514679995069865989),(133,562982392571469860),(135,9335174023511216128064),(136,102815276302364),(140,13134644785965663854597),(146,117110136283164),(148,121510330548320),(154,17614096576439002827719840546276114438),(155,121510330073116),(160,1878069770868596777),(161,139100503080984),(162,116561118937240),(164,103916399665180),(166,8818408463377465000097),(171,139103052759068),(173,309504959495711181206230114310),(174,208915598368813),(176,616564265600544713496077836390),(177,815240603264761988),(180,139102515462172),(182,3501383071578177821898116451357111458084290566),(186,136900540301336),(190,9150427322761369313412),(200,1333121018059104294),(204,846779546229661740),(205,3166850113202586542088909032765238270226497542),(208,30528587061584315644411924),(211,139104865493020),(212,130307430506541),(216,106115556016156),(222,954873085051469896),(226,1135023667216056444),(227,56219662753015577052520473),(230,8043627195683594068012),(232,7010586994713040208025),(234,106113677393948),(243,3969700081877295698907242098942764090570883076),(244,563000534916046868),(247,9335119974268909715500),(250,3984960646211776692265),(251,88521357631584),(252,125359560630375),(254,88520954478620),(255,463926290916220973),(256,88521223315552),(259,972888033383817312),(263,20771155038340621079033867414555312134),(264,732918534389799519218492055577),(265,13135221293998041481252),(267,959382731590189211),(268,29318849441099861742297108),(269,2398315445104255696904),(270,1121523864859893862),(274,11476983853),(275,70126147164367078200500387),(279,1062975420436734133),(281,250083837610012928011340685340),(282,136902083944512),(285,1333090231464960005),(287,103916398542876),(289,1531345375180005396),(290,9187541524126652244012),(292,117108257234972),(293,125908175724707),(294,90673421260580225223573545),(296,12885426234),(298,125905155678252),(300,1441205211434975261),(301,1657381293090267181),(303,3984933609221654945817),(305,9335034389382376636596),(306,729666712316706881),(307,125906229436460),(308,125905155432492),(310,1117009266021408789),(311,1026919682362613805),(313,1387164214527172653),(314,869298094726373530),(318,262470491963644309505755635746),(319,1324114368627269666),(321,65289853454955023696666717),(323,100616522457190),(324,8781695138456392818790),(325,70126036357782601903415398),(332,1139527816599535680),(335,8117535783462223265888),(336,15089873537195483340806),(337,1612353544966168646),(340,110511187435616),(341,584377824689863788102519529492),(349,139104060350560),(354,102815814148140),(356,95668988559405),(357,102266259726381),(358,7859159751646956953644),(360,408346816606203134717848882137094495977476),(364,97318256025762),(368,1463728159052103746),(370,8620816395821826323789499861336089),(371,1532087),(372,262470491963644311155090112518),(373,130303202009132),(374,6936768498718703976492),(375,8707894651364685422636),(377,8707709976288884260908),(380,139098422247448),(381,202317387923503),(384,262470492258837264976979705860),(388,12986944723789992402969),(389,819747498070695971),(391,119311173222599),(392,124258908299445),(393,114861087508175737261236260),(394,131403116462125),(395,4584299997133433996984602823254174),(396,29319144665570633075466265),(399,1333094629780037670),(400,881506398985921727018633035782),(401,29319144589005041095122969),(402,2693463350283608498201),(405,10920675176161690722321),(408,89464237222583958740738065),(411,12987070831176427577376),(413,1387137825308483604),(414,15168323635),(415,71333744647242472825593900),(416,105564995911725),(417,103915996815404),(418,762647535842285814455130685465),(432,6936818042712248942636),(435,959366237305086017),(439,111229920192670001940709456),(441,37782658488106155097038873),(442,1121522214451314790),(443,8560320691627378516131),(446,1031441426817654949),(448,107605466447052119063502884),(449,16979787800),(450,75264081834659063180083296),(452,1044959371652808806),(460,16644497448),(472,12953255960),(478,1414164371814563866),(481,121510330146912),(483,911200038620237977906646982697),(484,1031427680908894356),(485,121504357154844),(491,106115557187628),(494,29319845655344686706098184),(495,435611277676267181671981431926452451090438),(496,1139527816263934048),(498,139100906020908),(500,66498742336053757865033852),(501,136901345738792),(502,139101174472748),(504,139104127590444),(505,7121298999197371154476),(507,139100905775148),(508,1657380193578623017),(509,8117549295911714947156),(510,9298023808194401501229),(511,9335119974268372779052),(518,1387210946589925417),(519,37783285790011147801985094),(524,68726255165481),(525,102266795630643),(526,12819325111),(529,1711436584387452957),(531,5030498150712126831678721827905565),(532,6087718304690961907720),(537,1661864000788758560),(538,11806353092076055691295),(543,32642952709671524061315084),(546,7951551351285401212577852564906003),(547,1531340431739609141),(548,30529029805961730265759748),(549,108312768168068),(550,109412279795844),(551,116009349562500),(552,14631403719),(557,126035128763685774618370054),(561,11953868503918762827780),(562,11953940561512800755716),(564,106115691405456),(565,3578907060873059311624),(572,1949886),(574,9335174023512558084198),(575,3813588059175486948344135645567639285800157188),(576,105564391800872),(579,37782916814587378138382365),(580,1139536613565079654),(581,1071984269830963302),(582,118210990497894),(583,8449581680390569140357),(584,8781668110262699606118),(585,887308643468460076),(587,812186592452325406393152118854),(588,12148080680),(593,1121495824293101608),(602,76170481051454408871673953),(603,4612172441275964211226),(604,120407396073604),(605,616557614147101374077266329684),(606,125359560679527),(607,130307430424621),(608,2324550983508281131014),(610,62870636617056572025176197),(611,128108474212454),(616,9335034403127479705696),(618,190),(619,1603340297994346532),(621,8154384221869138329644),(624,119311307448416),(625,136903762026592),(626,76171071351794758839337005),(627,3726625148993790189613),(628,1657385142790234153),(630,1581239),(636,3578997151557035933713),(638,7933005275835791097952),(639,881516071277998931781018525716),(640,114912724066400),(642,114912455172192),(643,114912656949345),(644,16040452198),(645,9335083945472763830368),(647,136904835670118),(648,1017933926604660917),(649,32704912702920521713348818999536647200942806138886),(650,139103053766684),(656,139102986444987),(661,13134536690777708732461),(662,102761830983068565259853837),(663,1878069769794920477),(664,563000536325267497),(667,68725584338964),(669,136902151045160),(670,84633957642685075398303766),(672,9335174023511215177781),(678,139103590424620),(680,8117414157133011845148),(681,139103053717600),(682,136903761535072),(683,1441205211434917917),(684,75264081834659612935897184),(685,614077502901971453869552664712),(686,32040223973972566092587012),(687,136903761928288),(688,3579082721601907982368),(689,8080529691580627828764),(690,986405426651365472),(691,106114751643692),(693,37782658542155947695218713),(694,118211795402848),(695,66498890031614534005981228),(698,119311441666144),(699,119311307055200),(700,119311441272928),(701,136902083084328),(702,3763342978062366261264),(703,136903761911904),(704,1139527817471950892),(706,139103053652064),(710,121509793472608),(711,119310501748832),(714,16644481177),(716,1657456068538499120),(718,121510733455456),(719,139103053766752),(720,30528587061584316181323796),(721,4612140917728041345065),(722,128150638308093626264731674),(725,1017934476763349170),(732,121510732996704),(741,1581243),(743,1328622920084013102),(744,128108473950310),(745,136904835899494),(746,11363433064927097757721),(747,990910679237263456),(748,309514328707733704327517413382),(749,120960775880800),(752,238),(753,120960239009888),(754,15235047526),(755,9298154428528259072097),(757,11363649242107526488089),(758,4612140914428902522921),(763,16040583271),(764,2150175607069896720337866078683142),(767,136904567357542),(768,1556591),(769,139100905971756),(772,4612235510914550038608),(773,1031442525658071142),(776,1062975420436652134),(777,136902084042816),(778,1031441426146426982),(779,4612172457768638652436),(781,136902083084312),(782,2324550987356571828230),(785,136903425425432),(786,2804112281281264459785),(790,163421989087109479419942584324),(792,136903627710566),(796,97867407704196),(797,1121526064956604518),(804,76170776163349484110921773),(805,70126036357782601903390822),(807,136903493492838),(808,136904567234656),(814,1783450743219552262),(815,855784545454309478),(826,972895730502123622),(828,8117540287062857916569),(829,963875881360351296),(830,842273747377504358),(831,616563358389612630462206115942),(832,139102919295072),(833,1031432078150107238),(835,13577366643735498661936),(837,136903694557286),(843,567043036882735793080309530668),(868,1474612),(870,139104127393836),(871,130307497500716),(872,138554371571757),(874,1139527816263237676),(875,1139510222467006508),(877,990910129816895584),(878,7121289991998116413584),(881,1841997538375368710),(882,1837526928123854914),(883,115461003173990),(884,13208765037980454543458),(886,462801633251041998659313081271926728556550),(891,125908175700070),(893,846779546565206060),(899,8449626709787826757734),(909,16711581748),(910,139103523274797),(911,1441205211435065375),(916,13134536690777708666921),(919,14020088513049668526157),(924,136904768659609),(930,1139540462392541280),(937,1751958535203815490),(938,14499438098204019703812),(939,14647012050793696116740),(942,8560320693827207323829),(945,12987070831176628543513),(946,118790096313830843708096548),(947,11400650846886330859556),(948,3481897),(949,11400650838089163898900),(952,262470491963644309505084358662),(953,3252489),(954,3318025),(955,215421515808933400127878594564),(958,2150123604822501335320604474130436),(961,129660319644891343849947155),(962,462801633251024664778421683349437343121412),(964,262473817026188621641226010630),(965,980545228758551464768329465862),(966,237698391407338813264566026246),(967,1657384041399582737),(968,12544222867120810532893),(972,292183169190855138795529175062),(975,262470491963644302907209203716),(977,3449113),(978,1783485382601162818),(979,118757994004561),(980,3350811),(984,3514653),(985,3547421),(986,136904768675936),(988,1441187617906696224),(989,9408681737044121247788),(995,1031441426414854188),(997,3449129),(998,2531625),(1003,117112149655684),(1005,3350827),(1006,3416365),(1008,3481901),(1009,3547437),(1011,2398315446753187594260),(1015,3547445),(1016,3383611),(1019,1062977070777532518),(1020,1139527813981954144),(1021,3350847),(1022,990909026748538976),(1028,3547457),(1029,1878051627853062164),(1031,3252549),(1032,855787295844098092),(1034,61146678487097079076730896824938987526),(1035,4426847663265572241338163546333431378942672900),(1040,3449161),(1041,7084401006900703100973),(1042,3514697),(1045,95668317397088),(1047,124258908299411),(1050,7464194158209324258287834796113936),(1051,14228660308),(1052,1031439775671165030),(1056,3449173),(1058,12138489076939800231958),(1060,3383639),(1061,29319661241958691688972317),(1063,13134568224770857803821),(1064,2031656),(1065,139104865722464),(1069,3579082721601907925024),(1070,139102516641820),(1071,136902687375456),(1072,1139531116745236676),(1077,3514721),(1079,4612172460517820334109),(1080,3481969),(1081,9335079442423094091976),(1082,3449189),(1083,4501446951832549498916),(1093,1391665615533842461),(1099,3579082721601907925017),(1103,864780198695960640),(1105,136350314676356),(1107,139104060137516),(1110,139100771164261),(1111,990909029164671124),(1112,3579060210200438284317),(1113,1139527815860584492),(1124,1116992224464355372),(1126,14647012061241271173124),(1128,1139547061073166380),(1129,1026913085091373101),(1131,139102986395692),(1135,1441205211434917905),(1136,1603350193599184932),(1138,1139541012483850284),(1145,972895730300870809),(1176,13134644787066249257001),(1187,105564995911839),(1269,1711436585126076507),(1274,1523770),(1281,119860459208768),(1294,3023145),(1296,32644576126734451198951449),(1301,16644784332),(1303,3726625146244608368665),(1337,554002134572900388),(1360,3416373),(1361,208915598770235),(1362,3449141),(1363,139104060186805),(1371,169328750534692),(1372,3481957),(1373,1387164214124453908),(1380,3383655),(1381,3416445),(1384,32644723678178389057110048),(1387,3514709),(1390,1387164214124494889),(1391,1387164214124494893),(1392,1387137825644060713),(1393,12101501001654193168409),(1396,3300661392367683694741657975685453377106477062),(1403,22064667280065436634521622),(1404,29319144589002841736323097),(1409,1441187617638162457),(1410,13577299087540454170665),(1413,13134644787066249322537),(1414,138555109965933),(1420,3136320309993406652420),(1426,8560320693827207323812),(1429,7464194160325719286939221154316294),(1434,139102986444981),(1448,1531271707766587412),(1454,3416421),(1456,37783433354926297895436300),(1467,237708969987889299084955287558),(1470,1603336998922854436),(1472,16980222149),(1480,196266382622740),(1485,50583239565331),(1495,16980082781),(1497,208915598680141),(1504,855786745685557292),(1506,85837312243812533516058644),(1507,208915598639155),(1509,196266382737444),(1520,46733808017427),(1522,8560320698775009304709),(1523,124259244089522),(1525,1139531116543770772),(1526,1387155418031357977),(1534,1387141124380270633),(1540,3514649),(1546,136904567357641),(1549,12544240881519320178708),(1552,1603338098971156525),(1555,13134568224771998818340),(1558,22065294469363942759276564),(1562,250085953230210760012963512345),(1564,1031448573240443021),(1566,2398292924906760044552),(1574,1603350193599430724),(1577,563017030879019056),(1579,37783433354947741056475161),(1582,102770058275970783453151252),(1586,3726625148993387438105),(1599,10920927384338698674184),(1605,563000536660877337),(1610,12618104424505784590406),(1617,1657384043010400304),(1619,208915598639149),(1620,169334790332466),(1625,4612172462718655569965),(1627,1531274456680013844),(1632,138555176222772),(1642,1603406818917769252),(1644,124258908168355),(1646,972895730301067417),(1650,1603340847750209572),(1653,10920801279150615986201),(1654,60453006050484584177803289),(1659,1441187619047579689),(1660,1860053724232704050),(1662,262472608100405034160608231430),(1669,175926223028265),(1672,2398355981899552628777),(1679,911234489611508778457467584558),(1681,10920801280799883427865),(1682,10330613552982870097937),(1686,136351724232836),(1688,1333157301674344456),(1692,11068816619138860818468),(1700,7221112288367633829467881114189860),(1703,12544222866021097381913),(1704,32644576180791392233455645),(1714,139102919499964),(1717,124258908332215),(1720,119860459274312),(1724,13135468948546837192740),(1732,1531277205727518740),(1734,195720251220004),(1736,2031809),(1738,107606942186586264648130580),(1741,138555176788092),(1744,139104865722396),(1748,1441187618846269481),(1758,614076294861681134167680811156),(1761,1333091880732508165),(1766,1603340847750127651),(1767,195720318328899),(1772,89471357796391453502808072),(1776,10920927381589449711621),(1786,14631403698),(1797,1603340297994346537),(1800,13135149190224514818089),(1801,124259512262803),(1805,175928370536465),(1806,130307430383661),(1814,4612122914324446879769),(1825,71335183677954748685951124),(1830,10330361346456203501573),(1834,1607831799772512281),(1851,10920801290145732263961),(1852,1139536064815923381),(1867,13171304057792448725017),(1868,11806353092076257017881),(1869,1585320401457192992),(1870,102816350904452),(1872,4612140911130032021512),(1877,13134568225872584024105),(1882,15237506057473788264470),(1887,12101528036447238037572),(1888,14315015690164528848900),(1893,12101528030949210136584),(1902,10920927384338698674214),(1903,563003285439946777),(1906,125908712857797),(1914,13134568224770857803817),(1915,13135468944696331903012),(1923,1441256888481456169),(1924,175926222757905),(1927,968391031162069145),(1930,11363649242107258019859),(1932,981896881436541108),(1936,1139547061073256666),(1938,954846687443263509),(1940,109413689352324),(1942,7084364974254185283648),(1960,139102986395829),(1966,14362935495),(1972,136353602519124),(1973,139104865452128),(1977,139104060186811),(1978,8449581680390569533588),(1988,119988322805682997972582406),(1991,3726535061606871859208),(1995,37782916774040687840886804),(2002,8449599694786998206597),(2009,139103053717686),(2010,1878069770264682516),(2019,139103053717532),(2023,1117014211944939548),(2034,139102516641888),(2035,1387155418031357981),(2040,15302303844),(2044,1391704096830160904),(2053,139104865722581),(2054,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c06087d70975 0x46c1d6804f0f76 0xa421580030a52 0x141ce8033000a) (w 0x158419989628007 0x25b2019c5c703ca 0xcc4768a150bb2 0xc023802f0196)) (q (w 0x390c05d4033818a 0x1aa47da80e9020e 0xccc2ab886f1002 0x171c019868f000a) (w 0xbc00180470196 0x141d680c512c6 0x162bb86788007 0x1cec45385851e31))) (q (q (w 0x28c03a8490805f 0x13e05d8a048067 0x165202bc21f05b1 0xb44644061805a) (w 0x1d61d184a280d7 0x1c1a044c59f1669 0xd7c0e6408f8146 0x27e1d183848123)) (q (w 0x1a5a05dc4430601 0xd242f640c18a3e 0x32e0188210818b 0x1e2a066c0310689) (w 0xb41da40cf8e3e 0x12e025847e81a3 0xa206ac4130051 0x109401440d98822)))) (q (q (q (w 0x44e20a802881c7 0xa208dc4170051 0x107c01441218842 0x48e0c180468053) (w 0x11a097c185008d 0x61c023413982fe 0x24e0498046827b 0x11a086c10d008d)) (q (w 0xfd4023414787de 0x5961ec804682bf 0x11a0b9c3e7008d 0x45c023417783f6) (w 0x2360468046822f 0x11a0bcc5b9008d 0x804023417f8b1a 0x60e0fb80468303))) (q (q (w 0x11a0c2c3f7008d 0x6bc02341878686 0x6760d980468313 0x11a0cfc1ad008d) (w 0x64c0c640478356 0x63e0c9818e831b 0xff204ac1930129 0x64c41141a38326)) (q (w 0x69636c85e08327 0x6ae2f085f709a9 0x6b6280846d095d 0x9040808b911de9) (w 0x184c11a8967134a 0x26941208e54835f 0x6ce309823512ce 0xe241b680551ff1))))) (q (q (q (q (w 0x123430f870d095a 0x6cc755863d0a1e 0x15ac2af81010482 0x26944b38c6513fe) (w 0x6bc2298613046a 0x1d9422284488367 0x2ae400a8eab0c7a 0x1fb43f5884915ae)) (q (w 0x40412080090fca 0x281c1b8801598ca 0x6bc230845f0366 0x40412089fb11c6) (w 0x8d44b38613134a 0x1cfc2d78c5c835f 0x21e43f78ad7019a 0xbea0d9c10110f6))) (q (q (w 0x349465b85f90c0a 0x302456b88710096 0x1f943f687eb1092 0x118422f8a0706da) (w 0x217c318870d0e16 0x18f43218d8d1b9a 0x6bc50881b31d56 0x90400489fb11c6)) (q (w 0x259c63289ff0202 0x12e30989a5046a 0x22c40d7c1850e79 0x26944ff8631140e) (w 0x6145d741b58c26 0x6de08088b1196e 0x205c3758309035d 0x1e9431b81b5036e)))) (q (q (q (w 0x238c6c48a2f01fe 0x1aec3548c6513f6 0x1fb44358ad70366 0x22b44ef834906da) (w 0x40402586b71422 0x259c30989a50482 0x1ba42b440ff846a 0x13542f083870db2)) (q (w 0x1cec1218a068367 0x217c31083af0366 0x2b2456b80ff0abe 0xd241b687e50fda) (w 0x1adc50888ad13be 0x31944ff804b0d52 0x904004814b0202 0x8d44b38613134a))) (q (q (w 0x10644d2404b8c36 0x3941e740ff8c26 0x6d638c823f0367 0x184c4d28bed0c35) (w 0x12c0368a0a836f 0x19469883888387 0x19442ff89ff0afe 0x28c11a89671dbe)) (q (w 0x184c4d285411422 0x1da40258a0b0ba6 0x70c48f81b70fd6 0x284476f861a836f) (w 0x282c30989a50a82 0x1edc0f841c38096 0x13ec7c485cd0266 0x322c080815502b2)))))) (q (q (q (q (q (w 0x281c032836f17c2 0x1ed44ff8f5d123e 0x22440e1865100da 0x27ec47180770f36) (w 0x1504508823512ce 0x174c3fb8613134a 0x6dc116837508a6 0x1c62025c04b1416)) (q (w 0x6ac02541558366 0x32c3e680cc8097 0xf9414c41598472 0x3aac43d87ef081a) (w 0x12c027889109d2 0x18340e080988367 0x7842d789df02a2 0x238c15d873b114e))) (q (q (w 0x1e6c025804f13f6 0xcd414980f910ce 0x9ec44884e90dde 0x6cc35c86ab0d52) (w 0x247c31080090cd2 0x26643f89c3073a 0x5bc2fd85b50b49 0x1d14384870f0cba)) (q (w 0x3341b687570f3e 0x21ec55c87ef1e2a 0x161c25584530c7e 0x13bc02a805f13fe) (w 0x1be463f8de11a46 0x1ae448f80f90132 0x6cc1ce86a90d56 0x120c13c827b1386)))) (q (q (q (w 0x27ec47186670cd2 0x24310804b009e 0x22443e4887f0482 0x6143a14099834a) (w 0x13c7e386a90d76 0x9cc4ef40cd8096 0x13a0b7c18502e6 0x1fbc0b7804b10ba)) (q (w 0x3360668eab10f6 0x2a845ae82130819 0x90431080cd0132 0x12c14c804e8133) (w 0x5be0d28666819b 0xe4450580991349 0x13c3278587182a 0x270c11a89670096))) (q (q (w 0x138c43983fe8133 0x5640c28af90576 0x259c5058241019a 0x27fc4e1839d123e) (w 0x12c02782350132 0x270c1c889a5021e 0x76c4328e9a8133 0x144c2fc87711092)) (q (w 0x1a1c62689eb08ae 0x1822066c6210d6e 0x2ecc2fc87710b66 0x17e4422410f8e4e) (w 0x18043784159892e 0x277c20e81590d7a 0x21e415180cd021e 0x27ec44188c11132))))) (q (q (q (q (w 0x264508858b123e 0x27fc242867b09ee 0x138c2b88a070b0e 0x204c4e1804b009e) (w 0x15ea066c8e30dc6 0x13e4066882515c6 0x27fc2b88a07090a 0x138c2c5891f0b0e)) (q (w 0x1e62066c04b009e 0x282a087c1db0bfa 0x259c35486b7048a 0x2b8c12d82fb08a6) (w 0x3ad440e888f1d7e 0x247c08780cd0dbe 0x13dc04c8a110b16 0x27fc242867b09c6))) (q (q (w 0x13c2b88a070b0e 0x1aa412240cd8096 0x1572087c25b05f6 0x21ac64a82a3066e) (w 0x223c44c88491592 0x9c0a78967021e 0x3afc7658ae308a6 0x264508858b123e)) (q (w 0x121433d84e309ee 0x15c4503858713fe 0x9e505804b009e 0x224c33782f70df1) (w 0x1b7c40e88211592 0x43c2078026821f 0x13dc04c8a110dbe 0x27fc242867b09c6)))) (q (q (q (w 0x13c2b88a070b0e 0x107423c40278096 0x207c5658bb2821f 0xd3c0ae82bc829f) (w 0x277c39383bd0782 0x1fec0bd8407021e 0x53c37287a90fb6 0x4c409989c313f6)) (q (w 0x207c56587f1004e 0x2b241518849192a 0x19ec5038485103a 0x208443487630ae2) (w 0x162c48f80991422 0x138c2c389ff09ee 0x9f20a7c04b009e 0x1be431486bd05d2))) (q (q (w 0x1b6433386f10cde 0x224c64a82a3029e 0x207441088491592 0x26450889fb11c6) (w 0x121433d84e309ee 0x281c099858713fe 0x13c2c5891f0ae2 0x259a013c0270096)) (q (w 0x3340138ae30736 0x1214271858b123e 0x15c4503858713fe 0x9e4e1804b009e) (w 0x174c3ae84e500a1 0x20bc3254051805a 0x3d7405180170a3e 0x12c02785710b0e))))))) (q (q (q (q (q (q (w 0x32a066c0270ba6 0x9a44d283c7143a 0x26423d837500a2 0x247c2c389ff09c6) (w 0x9c025804f0b16 0x28c113838880a3 0x161c7ae80270ba6 0x32e025804f0ae2)) (q (w 0x11ec02880db06e9 0x9e013804b009e 0x32c01380cd113d 0x12e36c810e804f) (w 0x94406280271415 0x270c1cd89671422 0xe4436440278132 0xf4a013c9c3004e))) (q (q (w 0x8fc1628091027a 0x924039854a80a3 0x6ac01385fe8123 0x33634589668197) (w 0x36e1208bcb1de9 0x33404c80ff1421 0x32c50581ab004e 0x151204cca0f004f)) (q (w 0x32e2bb824900e6 0x122a066c5e519b1 0x280a07fc225062a 0x44c054410f807a) (w 0x21d46bc41138236 0x230c45e87ef0237 0x46e552811a829f 0x15ba0acc0390aa1)))) (q (q (q (w 0x576092818700e6 0x5ee1aa824f06fd 0x63a0d2c1730e7d 0xcfa0c7c3d5013a) (w 0xbca0d9c2690d9e 0x22c26c84cf098a 0x6de36887f68117 0x21a096c12d0ad9)) (q (w 0xc436440878bde 0x11dc7d28e788383 0x7c0278367115e 0xd541ab82650856) (w 0x27220e1c14b0382 0x276c35f84e304be 0x403445784710386 0xd5c13283510e2e))) (q (q (w 0x7c02783670296 0x27640e083550856 0x27620e1c1c106a2 0x7040e1802d06a2) (w 0x7c043804e8387 0xd541ab82650856 0x21e0e081c30296 0x16bc1a8802513b5)) (q (w 0xf0c04381c10386 0x994215801f009e 0x70c0a5835506ae 0xb44ec40258382) (w 0x960e08351004a 0xf3a043c57911e5 0x6720e1c23f0272 0x4840e1412f825e))))) (q (q (q (q (w 0x6760af885c8243 0x2a20e5c4ed13a9 0x56209cc6dd0272 0x57403980df09c2) (w 0x172c4fa4159824a 0x73608984d482bb 0xc4497839d13a9 0x72c5058ff1136e)) (q (w 0x1cc2ed41cb950e 0x12d20ecc4e3039f 0x179c26d808b058a 0x1544023813d0246) (w 0x5941e6408b811a 0x15542ed41db81b2 0x7c62e68c8a83db 0x20aa0e6c2070399))) (q (q (w 0x5fc00841f38a12 0x7f40e7417982f2 0x10644b141cf8aaa 0x25f20fbc39d0396) (w 0x7de0e581f70832 0x1bcc0dc83050161 0x224421b8191053a 0x5042d188010f92)) (q (w 0x7ee194823d0d8a 0x1841d28a0f12fa 0x52c0e581f70d92 0x8060c2873e83ef) (w 0xe74522420382ae 0x2341e58550840b 0x66409080e90152 0x1fbc4fa8371047e)))) (q (q (q (w 0x36c43d83470692 0x6661208459184e 0x2a4a103c203148d 0x1aa41e5874103da) (w 0x18436482070332 0xf2c2ed419983fa 0x614549855503db 0x6660e581fd0332)) (q (w 0x7f40cc858f03d9 0x73c1008a928333 0x7dc0cc804f00e6 0x664101897e8333) (w 0x2cc549419983ee 0x27d42a88173039f 0x1fbc1b88ab701d2 0x6944fa41ed847a))) (q (q (w 0x14ac6e78a470466 0xb5c03d81ed10f6 0x8f435d811b0fbe 0x7b60fe83cb0652) (w 0x55c100c15f0e7d 0x80e36483a51526 0x163c1e581fd0bb5 0x7b60e5820303da)) (q (w 0x1aa44fa834901b5 0x114c0e782bb016a 0x7b402785770122 0x7dc10181cb0332) (w 0x12fc39d40918132 0x25f40ab85550bae 0x7f40cc809112fe 0x1064364409183ee)))))) (q (q (q (q (q (w 0x714499802d016b 0x66604c8529003e 0xccc3218e971489 0x2c34270822d08a6) (w 0x15bc6de80df1266 0x2640928187005a 0x72c0cc804f00e6 0xc420c893483db)) (q (w 0x2640e581ed0d92 0xbe410081c083db 0x2640f681f782ae 0xbe449a41ed8122) (w 0x72c00f81fa8407 0x7ee0fd81ca840f 0x20044fa8f070799 0x4c3ee8727043e))) (q (q (w 0x234c01b82d716c2 0x8f42a8837f00f6 0x940e586c50652 0x22fc40482e48027) (w 0x1b1411e8aa31186 0x1f7469c83cc8413 0x10dc05488010052 0x4c0e981830302)) (q (w 0x8f410489f50292 0x1cc0e586c50652 0x13c0fd8025024a 0x106436481ed040e) (w 0x3302009c1cb0132 0x4c54982030062 0x4e048809903ee 0xa6018849912c1)))) (q (q (q (w 0x4e04880130901 0x17842ed805b09a9 0x24620e881080b7 0x29d452281070b41) (w 0xe744e841818d92 0x7bc017418394ea 0x13540a685da805f 0xbc2cf88d70bc2)) (q (w 0x4d43c1402f948e 0x1df439581e7015e 0x22b44fa841b10ee 0x1884755830b04f6) (w 0x14cc22189db10be 0x1ec408381051b2a 0x236c28687ed15ae 0xccc14b8ab91b1a))) (q (q (w 0x9047f387eb0ed2 0x217c708873a815f 0x2ae405785af13b6 0x27641208fe70fd6) (w 0x41c0c18c1b005e 0x9047f387ed15ae 0x38c054402f8d92 0x178426a82a90a12)) (q (w 0x28404d8d48815f 0x31fc02a80af0c42 0xbc102839d0666 0x1da455c81831836) (w 0x1fb456b81070fd6 0x1b240e582411fce 0x19a017c0990026 0x11843e280558eea))))) (q (q (q (q (w 0x373477a82fd04fe 0x308435d824d00fa 0xbc1948c7f052e 0x60c60d87e1003e) (w 0x41c3f587691572 0x9047f387ed15ae 0x26400986c90396 0x15542c78180805f)) (q (w 0xbe00981cb005e 0xba04dc2411fcd 0xbe02781cb016a 0x16a050c0b50395) (w 0x18fc38585330b5e 0x2b5c083857908b2 0x1fac55c82410fda 0x167c6b840af8136))) (q (q (w 0x2bc523805b0b0a 0x2762057c6c90af2 0xfc04384a50e42 0x135418d882b0152) (w 0xfe15485790bc2 0x19d4241862102dd 0xfc2bc813f19ba 0x26c3f28ac9015e)) (q (w 0x4c0e586c90012 0xbe027802f0142 0xa5c1c087291069 0x1f2444887e310ea) (w 0x78c0eb88c3117a 0x173405c8ca700a6 0xfe3628329047a 0x26400981cb00c2)))) (q (q (q (w 0x682029c02f009e 0x21e22c850d0a5a 0xc6c37a882b0f4d 0x15e42f084d50db2) (w 0x224c16b808714ea 0x21e443a87e315ae 0x1aec11e872910f6 0x163c429805a810f)) (q (w 0x2a4c1948087148a 0x13c04c801300c2 0x14c01783a50396 0xbe401f8198805f) (w 0x13c017801f0406 0xbe04c80130396 0x106436483a50b29 0x3c406b403f8396))) (q (q (w 0x218422980da80a7 0x1b344fa84d10692 0xaec35485770daa 0x21e5c084d080b7) (w 0x2be2a985770a96 0x9dc003822b0c71 0x1da455c82971842 0x47474e8abb0fd6)) (q (w 0x9bc15680af01d2 0x16c0c981a9049a 0xaec354811b0fbe 0x9040e78fe50ff2) (w 0xbc01f80130d92 0x1e04c83330396 0x15942a980870009 0x1c1d2811f1526)))))))) (q (q (q (q (q (q (q (w 0x80a002c02f007e 0x13a2003c0b50382 0x27d201fc4010c02 0x21c455186f30096) (w 0x2c0c40088051596 0x12e199893313b2 0x50448d88011605 0x1adc025802d0722)) (q (w 0x2640e58005000e 0x2e042a5404b8026 0xaec7f28e1d06f6 0x344271812913b6) (w 0x140e580070096 0x16e4ec8099005e 0x21e01688b31525 0x1f416982b50eed))) (q (q (w 0x100c61687dd01ee 0x39dc61a8af70f92 0x1aec194823d03be 0x291427083fa815f) (w 0x72c14f8a75015e 0x154c1c88a2d0a52 0xaec0d483e113ea 0x80c1c88a930356)) (q (w 0x72c003805b010e 0x264002804b005e 0x17448a40058026 0xfac38d8031000f) (w 0x144be800512ce 0x245402e897c800b 0xbe1d689d88027 0x12e11f812106c1)))) (q (q (q (w 0x276202dc3ad0731 0xbc002405d874a 0xbe002829100b6 0x214202dc1751265) (w 0x16c01886c900ea 0x2640028291005e 0xb40308932800b 0x16e1ca89d8805f)) (q (w 0x141d880618756 0x21e2ba81cc80eb 0x2912057cced12c5 0x2bc1cb897d18ca) (w 0x38e00a89d0816b 0x36c0fa84610c62 0x106c55b8f970b92 0x172c35b824113ea))) (q (q (w 0xe5c4b188db138a 0x364436480b50202 0x72c0028075106e 0x2d66cd8a9280eb) (w 0x3de016838b13b1 0x1d600280b500ea 0x41600281d503b1 0x1cc00281d50ff9)) (q (w 0x6c40ac81050766 0x1d4276800503aa 0x3b0421f4075800a 0x11844b687530656) (w 0x1da408083730b6e 0x32cc5be84d7109e 0x2b7c3f58ab90d8a 0x33ac51d4101848e))))) (q (q (q (q (w 0x33543b4810112e6 0x91c56f87eb1572 0x76a080c1cb0d8a 0x139c06d89f5068e) (w 0x1dec3b9806708b2 0x2b401082ad0106 0x1cbc3ef82d705a6 0x53c750811b14e6)) (q (w 0x8619686c5048e 0x1a033c0b30405 0x72c03386230042 0x1e3648075000a) (w 0x1b141238ce50201 0x46407140218396 0x841cb88db0c62 0x22f466a89310626))) (q (q (w 0x2fb43f58aa51572 0x366c0e582470d8a 0x1b240038075000a 0x1c1cb89ce800f) (w 0x1e002853b000a 0x52010c3950009 0x29d41898b5108c2 0x21c56b8ab9117a)) (q (w 0x29143f687eb154a 0x24cc1368c6517da 0x29a44ec86c50042 0x25f451689071526) (w 0x72c3648247000e 0x2762003c075000a 0x1c00ac38b0742 0x7540ec8007800a)))) (q (q (q (w 0x118c06d4021800a 0x20c3bd880f119a 0x19402c82d70992 0x46c75087df00be) (w 0x1b14123832d1966 0x2a4c4ec83951266 0x844be8a2d120e 0x1d400281cb0d92)) (q (w 0x1400a80070a52 0x90435b8486800f 0x19e36488370043 0x19c03ac4ed12c5) (w 0x1405a80050396 0x19e00283a1000e 0x25f40e580210d91 0x141cf89328043))) (q (q (w 0x13fc0438a448107 0x22f4420887514ea 0x3ec2e68c570e6a 0x27d4586872714d2) (w 0x20c00281cb0b96 0x19c5498a690042 0x30c0024021800e 0x4c40b880d680cf)) (q (w 0x27d4070878913a2 0x172c2d785bb1392 0x114c386870b0c9e 0x363458587671b9a) (w 0x2ae435b88e10c7a 0xdc43f288db0fd6 0x19c07c81cb0482 0x141cb83a10d92)))))) (q (q (q (q (q (w 0x84003839712c6 0x141cb89db000a 0x1c6c88004800f 0x20415c816c800f) (w 0x29cc3fa87df077e 0x8635d823d0236 0xa4400283a910a1 0x1a041314007800e)) (q (w 0x2a9a033c43901b2 0x19c044802d11a2 0x19c21c871c80cf 0x3dca003c005000e) (w 0x1c26a406781da 0x29a42138a44800f 0xc9452240838d92 0x1a043c97d0d92))) (q (q (w 0x2a4a002c00509da 0x1340644007873a 0x5dc02540898152 0xe40b38550815b) (w 0x10c2b785490b12 0x28201cc187023e 0x67a021c91b00ba 0x10a02ec549042e)) (q (w 0x24ca059c0a1071e 0x48c5e040c38722 0x2cc06140d7883a 0x24d2021c0a10086) (w 0x4c02189db000e 0x1ac06b81c6800f 0xb40c380d11b7a 0x4940e5814b000a)))) (q (q (q (w 0x7c02780310d92 0x26400281cb010a 0x2e40e54043800e 0x10c00285c703d6) (w 0x2a4a021c0070132 0x284401889bd005a 0x224c01f8e9880d7 0xca443d88751012)) (q (w 0x114c09b854a807f 0x1aec5108a470b0e 0xfc3214085847a 0xc44de8125010a) (w 0x2a4c11e86bb0652 0x52c0e281cb00d6 0x10c0038a11000a 0x10c0358006807f))) (q (q (w 0x242c518803f01d6 0x140e580431422 0xa44b3403f800e 0x2392003c007007e) (w 0x61439e873f0a2a 0x14541ce88d0807f 0x10e0c2873d0e7e 0x50a035c41d0ac5)) (q (w 0xfe003803f0086 0x1b2401f888b0135 0xfe04c80050396 0x10e008801902c5) (w 0x1972017c02f007d 0x2c1474d83050bf6 0xd2c466879f0662 0xc8476e86b90886))))) (q (q (q (q (w 0x21ac77b8add1b1a 0x2d743e5811b10e2 0x3c408180451542 0x20044018805100e) (w 0xccc2ab87e7187a 0x1b2401fc24103ca 0x2640b480050396 0x216003802f009e)) (q (w 0xbac249812f0079 0xe406f87431b7a 0x16040168fc7024a 0x359402140398c06) (w 0xe0c30182cd0b02 0x1c017804f010a 0x31fc03887c8805f 0x77427a83070c4a))) (q (q (w 0x10dc1fc84e905ae 0x200c44987df19ee 0x8f419486bb0236 0x72c01780050d92) (w 0x41c10c40438132 0x72c364803f00e3 0x2640178043000a 0xbc0af871c807f)) (q (w 0x13a201fc007007e 0x135436c84010866 0xfc0f283290bc2 0x1401781cb0132) (w 0xfe016900a805f 0x36f4229822d15a1 0x1474373836701be 0xfc3a186a911a2)))) (q (q (q (w 0x52c068860303d6 0x1b24016801f009e 0x1b22021c0990062 0x2caa01fc031007e) (w 0x1e8c43881530266 0x3a45818803100a 0x147438c80fd0dae 0x1d0c35488d10b36)) (q (w 0x140f58043007e 0xe430183330396 0x7c0278025000e 0x1b240168907145a) (w 0x21601780990062 0x2744a3809505d9 0x3c04885ad031a 0x234407e81f9002e))) (q (q (w 0x10c25e803f0e86 0x16040428f690622 0x344301802d0072 0xc4364814b000a) (w 0xbc00f804f000e 0x3e04c83330396 0x13c018819d0d91 0x190a00bc099003e)) (q (w 0x1145ae80eb0886 0x5c12c8f8f1002 0xccc007823d0d76 0x140f580070396) (w 0x4c003c02f0132 0x1e00389670052 0x3e0bd8f2d06fd 0x4e08b810d1145))))))) (q (q (q (q (q (q (w 0xc442883ad02e9 0x26400382910d92 0x5c1d18850802f 0x25f2003c0070522) (w 0x1a00bc3a70756 0x7fc4fa40298756 0x72c00386c90b96 0x3ec0798784805f)) (q (w 0x5401740398b82 0x51c38e402f800e 0xf6c033403f800e 0x1161d480748087) (w 0x1d6003806790a2 0xfc54981cb018a 0xeac003815d0d92 0xac40774085800e))) (q (q (w 0xe040c8823b0656 0x2ae46e682d705a6 0x46c3f587df0ed2 0x1aec123893504e6) (w 0xfc04280c5065a 0x72c01786c900ea 0x1a01fc00702ba 0x13dc02a40438086)) (q (w 0x1b6413f86f50f8a 0x1da423c819118fe 0xac401087eb0802 0x27d42068349056a) (w 0xb5c169807f0086 0x46c44987df00fa 0x1b2401f8247000a 0xcb435d8907145a)))) (q (q (q (w 0x52c03a81cb005e 0x2ec2da819a80ab 0x1c2c0218d4f13ea 0x373431e884f1c16) (w 0x1da455c80810476 0x1fac3d787df15ae 0x3e406e811b0fda 0x15449981e10646)) (q (w 0x72c12380050d76 0x28b4364803f00ea 0x1b146594055920e 0x2a4c00285c70396) (w 0x15601f86c900aa 0x6fc3e080530ea9 0x843be857d04fe 0x64431e80490e16))) (q (q (w 0x1fac67c87691572 0xad415c82b10fca 0x10c4fa840d0692 0x1f416b82d300fe) (w 0x46c53987df0102 0x2401786bb065a 0xfc03a81cb048e 0x382c01c40098d92)) (q (w 0x2b5c55c8a6b1b9a 0x291c3f687eb0c9e 0xb5c19185eb00fe 0x242c51889350102) (w 0x53c08d84230fbe 0xa419686bb048e 0x1d401f80550012 0xbc00281cb0d92))))) (q (q (q (q (w 0x5600a80068013 0x368439f40098012 0xe5c47240218362 0x1cf439f80210a2a) (w 0x2d400480070362 0x1840034021800e 0x2bc31889d08053 0x36420d884b1236)) (q (w 0xa4400289d909aa 0x1c0d581cb0482 0x19c41b800709da 0xa400380210d92) (w 0x1cfc2768fb28043 0xa6004800707da 0x8401480b5000d 0xea44994015802a))) (q (q (w 0x5e0038017122a 0x5400380c502b9 0x5e36480170396 0x5ac3f78ca9008d) (w 0x23455184b71186 0x44c21e89f50836 0x6c420080d901aa 0x72c00a86b709aa)) (q (w 0xfca010c009000e 0xdac4fa834701b2 0x1ecc0cb816b0c2e 0x1adc39b88c30fde) (w 0x8407c81e10b8e 0x2400380050396 0x3dc3648017002a 0x18b2002c0070012)))) (q (q (q (w 0x227a003c2b3056e 0xcd43c7400986ce 0x24c09e8a2a802b 0x44400985510312) (w 0x8631a8004802f 0x98432a8475036d 0xa600280a30ba2 0x14051835317cd)) (q (w 0xdfc1be8718805f 0xb2a01cc00506a6 0x61c6de403f8a12 0x10e0028267024a) (w 0x984007802506fd 0x1405185d117ca 0x4940a581870086 0x167428e85aa801f))) (q (q (w 0x27d40a48038804b 0x16cc40487e30056 0x14c444d85c70b86 0x35aa015c4f7018e) (w 0x11bc00240398a3a 0x11e13080048087 0x12024c6570009 0x11d4002405388f6)) (q (w 0x186365800480ab 0x1192033c6cf0009 0x11cc00240218042 0x1f612b800480eb) (w 0x1203fc26b0009 0x2f9400240858caa 0x24e79080048123 0x1204acc390009)))))) (q (q (q (q (q (w 0x3b94002409b8f8e 0x2be24780048143 0x12059cb250009 0x39c00240b58182) (w 0x2ee1ba80048173 0x12005c00b0009 0x174c00240c18d06 0x31631d80048187)) (q (w 0x12063c60b0009 0x131c00240d18c2a 0x1a6034800481ab 0x12051c0a30009) (w 0x19fc00240d78ba2 0x36e244800481b3 0x1206ec47d0009 0xaac00240df8eba))) (q (q (w 0x38e117800481c3 0x12073c6110009 0x192400240e98dee 0x1b6036800481d7) (w 0x12047c08f0009 0x1564002409f813e 0x3be7ba800481db 0x12078c2550009)) (q (w 0x153400240f385de 0x3e6133800481ef 0x1207dc3f10009 0x92c00240fd84d2) (w 0x40e1e480048203 0x12082c3770009 0xcc00240038006 0x4367d280048067)))) (q (q (q (w 0x12089c50b0009 0x6cc00241179072 0x23c3eb8116800b 0x22082c0d5020a) (w 0x147c05c4009822a 0x4940a483111b7a 0x19c02441158146 0x94024c0a1021e)) (q (w 0x2f404e805c8233 0x176029804100f2 0xe3402e809501d5 0x28c0928073020a) (w 0x147c3eb80b900a6 0x1761c68115022e 0x104164818f00f1 0x43c05284dd0cfa))) (q (q (w 0x147c07187d700a6 0x68c017841d0622 0x94082838d06fe 0x9602e80a306a2) (w 0x225a004c1270011 0x3e400781190b8e 0x10a2007c3510146 0xac02e802503be)) (q (w 0x29141998065001e 0x241c50788511266 0x2608280a30012 0xca007c0a30a21) (w 0x40c36d8149007e 0xca012c12500e6 0x65436c8151025a 0x21c416a87370de6))))) (q (q (q (q (w 0x20143ee8acb0f46 0x77c58188011006 0x1afc032825f004a 0x21444998a450666) (w 0x8ac1568049141e 0x28c004807d050e 0xe3c0078351020a 0x27643648d911526)) (q (w 0x3e080844a8013 0x2ec06280550da1 0xb40148161005a 0x1c6c1c880c30146) (w 0x1cc05a40098012 0x283a012c5770196 0x1c6a014c9330062 0xb4001c0270006))) (q (q (w 0x1474709800e8057 0x24402380c10142 0x3a2007c0a301ae 0x24c28e8beb0076) (w 0xb602180e701a2 0x6a017c0e3022d 0xce28e87d70136 0xee0798d2d0e32)) (q (w 0x276401fc4ed0051 0x37d2020ca2d0012 0x24c017404780c2 0x10405186c90a22) (w 0x13b404c404993b2 0x1040a180490062 0x2cc066403193b2 0x874145864b0712)))) (q (q (q (w 0x28c1d483970e42 0x192a020c0310186 0x1c8410e80df0202 0x104001800f0722) (w 0x3e05180310186 0x3ba004c9a70011 0x3c407e87d70016 0x3540688283045a)) (q (w 0x2400780430b12 0xc6051864a8017 0xcc07980670021 0x28c1ac80390e32) (w 0x314c354803a8023 0xccc3938a4509ee 0x2a4c1cc89f50016 0x364400880990146))) (q (q (w 0x2e4ec800f071e 0x27d2012c025001d 0x28b4549839902b6 0x2640058025120e) (w 0x3c1c780090022 0x22005cd9113b2 0x264ec800f071e 0x42a008c2e713b1)) (q (w 0x2a4c1cc89f50472 0x276400580090022 0x34b401980e88013 0x28c07d80f313b2) (w 0x474086400b8012 0x9602387428023 0x3a41ae80110971 0x3c28e85dd0dce))))))))) (q (q (q (q (q (q (w 0x2f9c0578f288023 0x28c78785730a36 0x11c0174033801e 0xbe004801106a2) (w 0x2c1430786af15d1 0x21ac2e280631946 0x158410d87cb10e2 0x7944018805100e)) (q (w 0x13dc19682390aae 0x44049873a8073 0xe47e789d90012 0x241c39684ed141e) (w 0x29141cc8a75145a 0xb401985290d92 0x2764017800b0012 0x244ec80110226))) (q (q (w 0x30c39c4009801e 0x212004c00f0012 0x6c018400b81fa 0x51c39f851508a2) (w 0x1cfa007c0db01aa 0x44422740118a2a 0x5fc00c401b8a46 0x55c0a3873e8033)) (q (w 0xbe0ab81a4805b 0x167c2ed81f30bc1 0x5e11f80168063 0xd6420581650ac5) (w 0x28c28482888067 0xee07d81ae8073 0x5541e68225018d 0x28c1ac841d02e6)))) (q (q (q (w 0x38b453440418012 0x2a021c9330012 0xfc364400b80ea 0x6c0da403f93b2) (w 0x10040ee820f13ea 0x1dc4008d0b086e 0x29a451689070666 0xe6469687190012)) (q (w 0x2c02d8a0f13b2 0x6e36480a301aa 0x283c00d852f014d 0xe640048a6900b6) (w 0xfc54986c913b2 0x2405181b48037 0x1e346d489f4808f 0x27641cc8907008e))) (q (q (w 0x210445e8bc6808f 0x17343b5853306d6 0x12bc2298047020e 0x13405480ab0a0a) (w 0x10dc20081b903a2 0xccc03b88011a16 0x16c50780391056 0x2c696871901ca)) (q (w 0xe6451689070146 0x52c06a8a930d92 0x13f453a850d0b1e 0x29a44ec803f0036) (w 0x1ac00c400b8012 0x14411f80171146 0x74432f817c8033 0xa5200dc9d90276))))) (q (q (q (q (w 0x1ee400081dd0982 0x20043e4842f11be 0x283c194802308b6 0x28b448385bf00b6) (w 0xe6411c800914d2 0x2b82000c6c913b2 0x2d843ef8709154a 0x22417f807b05a6)) (q (w 0x2a405585050c3a 0x8e41583290472 0x62c03781ad1455 0x6e401181d10036) (w 0x27d421787b9083a 0x116c08586bf1002 0xe419483411056 0x42c78d91141e))) (q (q (w 0x35401f800b0472 0xa445348a2d120e 0x2436489d90732 0x1409540019526) (w 0x4e409185670116 0xd6437d82750386 0xcc51583d70816 0x27d41ee81f103a6)) (q (w 0xa4136804300ca 0x1b244ec83991266 0x29a42df8001148a 0x16c002ca930012) (w 0x15c05f855a8017 0x179c269808b0246 0x4c1e683cf00d6 0x8fc0568017011a)))) (q (q (q (w 0x4e1ac804b0222 0x16fc08381e5016d 0x6c20e80128037 0x2c507809713ea) (w 0x29a45168907000a 0x2436489d90732 0x5e400c40059526 0x173a005c359002e)) (q (w 0x20546ec86f90d5a 0x27d46d480b116ee 0x29a400f89070016 0xccc21b81d30012) (w 0x1e7a005c9d90732 0x1af411885371736 0x1bcc6e182970d5a 0x7a430e83070606))) (q (q (w 0x2c08385cd1e12 0x224421b8d0b0372 0xccc03b88010f92 0x146c88a0f0052) (w 0x245348a2d120e 0x2a4c36489d90732 0x1302002c001148a 0x33dc18f80150372)) (q (w 0x20043e488910f72 0x283c35f810b08b6 0x291400282391b22 0x28b44838a930002) (w 0x27641cc800914d2 0x1607b80018d92 0x382005c03b0001 0x407d80a301aa)))))) (q (q (q (q (q (w 0x2c2e086c9020e 0x2912009c00914d2 0x7942e0801310b6 0x29a40028a0f0016) (w 0x164ec83990012 0x3ec00288530e75 0x69c00040058002 0x2c6415780d28017)) (q (w 0x353c3c882d30376 0x1f84354853d178a 0x16460487b115ae 0x1fb43f580e100be) (w 0x17040f0846b01aa 0x9b400580870baa 0xa4453480a31266 0xcb436482390012))) (q (q (w 0x16c00289d90732 0x1d5c15a82d08017 0x347a009c0f50212 0x9342cd82b919fa) (w 0x451686a90126 0x10d43f588710fc2 0x1ee4150888d0652 0x2a944018da9120e)) (q (w 0x283c364800517fa 0x3844ec83990016 0x10d46d4801307be 0x1f844018e1b019e) (w 0x27d45fe87eb154a 0x241c05180d50082 0x40048a69145a 0x283c19486c90472)))) (q (q (q (w 0x144ec83990016 0x1ac6d08024802b 0x2764000835902e6 0x1abc00986ec802f) (w 0x328c70d83df019e 0x2b5c3f088711006 0x1fac5528403080a 0xd245fe8d110fda)) (q (w 0x54522801713ea 0x245348a2d120e 0x283c19486c90472 0x144ec83990016) (w 0x29a40058a0f00e2 0x1b244ec83990012 0xc4049400b800a 0x55c014858f0e76))) (q (q (w 0x2c00086c9005a 0x3dac20e81928027 0x27640098d9109aa 0x4e00580050002) (w 0x17842f188710b31 0x27d43548bfd0fd6 0xa40fe802f0e76 0xcb4364802d02ae)) (q (w 0x541738082802b 0x4002800b0026 0x64ec83990012 0x283c00f838f1265) (w 0x40048a691b22 0x244e7400193b2 0x1c6c76f891a800b 0x2e00289db0002))))) (q (q (q (q (w 0x28ec494831912e5 0x1b400040138012 0x2c1d480ec802b 0x40048003002a) (w 0x5141d080008017 0x403680090016 0x41cb80028017 0x400583910016)) (q (w 0x8400382e08017 0xc004809e800f 0xe5c00240158002 0x6ec00340058002) (w 0x14d46c4808105a6 0x2b5c3f08bc5088e 0x39343f687eb0f62 0x8e4196833b1a4a))) (q (q (w 0x246c0f0801d008a 0x2e6c354879b11b6 0x142e080e11016 0x28c24a800f1e4a) (w 0xea41cb80ed01ba 0xe8438d80f70012 0x1600080c30016 0x36422881470021)) (q (w 0x2400283970752 0x2c00080c300d2 0x10f421d80c8800f 0xf6c2d483d108d2) (w 0x3fc01b80350a42 0x34110844d06c6 0x2b5c29a84530176 0x3c942e0836b0fda)))) (q (q (q (w 0x4c074833d000e 0x141c241830f08a2 0x1a438d800501b2 0xe8439080ed01ee) (w 0x30c05183a9072e 0x24000800b01ba 0xfa40e48316800b 0x4042d384d51ea2)) (q (w 0x1cb4051835500fa 0x13c00f8143007a 0x37401380030746 0x30c00280690012) (w 0x802003c00b0002 0x6f43548d510a2a 0x99403f808f018a 0xcbc01e8e13000e))) (q (w 0xac027801500d2 0x37400280270006 0x2400080c30016 0x1ab0146) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h52 h56 h58 h60 h63 h64 h92 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z799,Z4068,Z799,Z799⟩,Z1553,(R Z2408 u63 63)⟩,⟨⟨Z267,Z3789,Z267,Z267⟩,⟨Z947,Z4151,Z947,Z947⟩,Z1763,(R Z2646 u123 123)⟩,⟨⟨Z456,Z3927,Z456,Z456⟩,(R u7 Z1145 7),Z2048,(R u57 Z2921 57)⟩,⟨⟨Z629,(R Z3998 u63 63),Z629,Z629⟩,(R u92 Z1368 92),Z2260,Z3384⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z4088,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1595,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1001 92),Z1846,(R u37 Z2710 37)⟩,⟨⟨Z483,Z3946,Z483,Z483⟩,(R u56 Z1186 56),(R u121 Z2102 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z682,(R Z4017 u27 27),Z682,Z682⟩,(R u92 Z1433 92),(R u37 Z2284 37),Z3437⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨Z879,Z4108,Z879,Z879⟩,Z1659,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3878,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,(R u37 Z1910 37),(R u56 Z2769 56)⟩,⟨⟨Z531,Z3964,Z531,Z531⟩,(R Z1230 u120 120),Z2154,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),(R Z4034 u27 27),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1470 u30 30),Z2342,Z3500⟩⟩,⟨⟨⟨Z159,Z3754,Z159,Z159⟩,⟨Z905,Z4132,Z905,Z905⟩,Z1732,Z2612⟩,⟨⟨(R u65 Z424 65),Z3908,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1111,(R u37 (R u7 Z1962 7) 37),(R Z2832 u63 63)⟩,⟨⟨(R u92 Z584 92),Z3981,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u121 Z1280 121),Z2198,Z3327⟩,⟨⟨Z771,Z4051,Z771,Z771⟩,Z1533,Z2365,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z805,Z4072,Z805,Z805⟩,(R (R Z1579 u27 27) u63 63),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z284,Z3823,Z284,Z284⟩,⟨Z961,Z4156,Z961,Z961⟩,Z1788,Z2681⟩,⟨⟨Z460,(R Z3934 u60 60),Z460,Z460⟩,(R u71 Z1158 71),(R Z2060 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z637,Z4002,Z637,Z637⟩,(R Z1393 u123 123),Z2264,Z3390⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4092,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1604,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3853,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1016 92),Z1865,Z2753⟩,⟨⟨Z487,Z3951,Z487,Z487⟩,Z1193,Z2117,(R u57 Z3123 57)⟩,⟨⟨Z694,Z4021,Z694,Z694⟩,(R u92 Z1438 92),(R u101 Z2311 101),Z3449⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3716,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,(R Z4113 u63 63),Z884,Z884⟩,(R u37 (R u1 Z1678 1) 37),Z2573⟩,⟨⟨Z386,Z3896,Z386,Z386⟩,(R (R Z1072 u69 69) u117 117),(R u37 Z1914 37),Z2773⟩,⟨⟨Z545,Z3968,Z545,Z545⟩,(R u57 Z1242 57),(R Z2168 u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4038 u27 27),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1476,Z2346,Z3509⟩⟩,⟨⟨⟨Z164,Z3760,Z164,Z164⟩,⟨Z909,(R Z4137 u60 60),Z909,Z909⟩,Z1749,(R Z2616 u52 52)⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,Z1120,(R u101 (R u71 Z1988 71) 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z594,Z3985,Z594,Z594⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2221 u111 111) u123 123),Z3335⟩,⟨⟨Z776,Z4055,Z776,Z776⟩,Z1539,Z2369,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4077,Z811,Z811⟩,Z1583,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z291,Z3827,Z291,Z291⟩,⟨Z970,(R Z4161 u63 63),Z970,Z970⟩,Z1814,Z2688⟩,⟨⟨Z472,(R Z3938 u63 63),Z472,Z472⟩,(R u71 Z1167 71),(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z651 u69 69),Z4008,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1424 92),Z2268,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z866,Z4099,Z866,Z866⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1025,(R u37 Z1874 37),Z2758⟩,⟨⟨Z497,Z3955,Z497,Z497⟩,Z1199,(R (R Z2141 u44 44) u58 58),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z702,Z4025,Z702,Z702⟩,(R u92 Z1443 92),Z2330,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z894,Z4118,Z894,Z894⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z396 1),Z3900,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1097 u30 30),(R u101 Z1934 101),Z2799⟩,⟨⟨(R Z567 u28 28),Z3972,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1265 121),Z2188,Z3317⟩,⟨⟨(R Z754 u111 111),(R Z4042 u27 27),(R Z754 u111 111),(R Z754 u111 111)⟩,(R Z1497 u125 125),Z2351,Z3515⟩⟩,⟨⟨⟨Z185,Z3769,Z185,Z185⟩,⟨Z913,Z4141,Z913,Z913⟩,Z1753,Z2621⟩,⟨⟨Z446,Z3919,Z446,Z446⟩,Z1127,Z2022,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z605,Z3989,Z605,Z605⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2252,Z3352⟩,⟨⟨Z782,Z4059,Z782,Z782⟩,Z1543,Z2373,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4083,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1590,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3831,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z994 u28 28) u52 52),(R (R Z1842 u44 44) u52 52),(R Z2696 u120 120)⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,(R u71 Z1174 71),Z2086,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z677 u30 30),Z4012,(R Z677 u30 30),(R Z677 u30 30)⟩,(R u92 Z1428 92),Z2275,Z3432⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z875,Z4103,Z875,Z875⟩,(R u92 Z1633 92),Z2560⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,Z1032,(R u101 Z1898 101),(R u56 Z2765 56)⟩,⟨⟨Z522,Z3960,Z522,Z522⟩,Z1209,Z2147,Z3204⟩,⟨⟨(R u7 Z713 7),Z4029,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1447,Z2336,Z3472⟩⟩,⟨⟨⟨Z155,Z3745,Z155,Z155⟩,⟨Z901,Z4128,Z901,Z901⟩,Z1726,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z415 65),Z3904,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1103,(R u101 Z1939 101),Z2806⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z3977 u60 60),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u121 Z1274 121),(R Z2193 u44 44),Z3322⟩,⟨⟨Z764,(R (R Z4047 u27 27) u60 60),Z764,Z764⟩,Z1529,Z2358,Z3524⟩⟩,⟨⟨⟨Z192,Z3782,Z192,Z192⟩,⟨Z921,(R Z4146 u63 63),Z921,Z921⟩,Z1757,Z2632⟩,⟨⟨Z452,Z3923,Z452,Z452⟩,(R u7 Z1137 7),Z2029,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z615,Z3993,Z615,Z615⟩,(R u92 Z1325 92),Z2256,Z3373⟩,⟨⟨Z791,(R Z4064 u63 63),Z791,Z791⟩,Z1547,Z2383,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z800,Z4069,Z800,Z800⟩,Z1555,Z2435⟩,⟨⟨(R Z269 u5 5),Z3791,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z952,(R Z4152 u63 63),Z952,Z952⟩,Z1765,Z2675⟩,⟨⟨Z457,Z3928,Z457,Z457⟩,(R u7 Z1146 7),Z2052,(R u57 Z2922 57)⟩,⟨⟨Z631,Z3999,Z631,Z631⟩,(R u92 Z1369 92),Z2261,Z3385⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z4089,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1597,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z328 71),Z3841,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1005 92),Z1847,(R u37 Z2716 37)⟩,⟨⟨Z484,Z3947,Z484,Z484⟩,Z1187,(R u121 Z2106 121),(R u57 Z3110 57)⟩,⟨⟨Z684,Z4018,Z684,Z684⟩,(R u92 Z1435 92),(R u37 Z2285 37),Z3439⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨Z880,Z4109,Z880,Z880⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z368 71),Z3879,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,(R u37 Z1911 37),Z2770⟩,⟨⟨Z535,Z3965,Z535,Z535⟩,(R Z1233 u120 120),(R Z2164 u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z725 7),(R Z4035 u27 27),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1471 u30 30),Z2343,Z3501⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,⟨Z906,Z4133,Z906,Z906⟩,Z1734,Z2613⟩,⟨⟨(R u65 Z430 65),Z3909,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1112,(R u37 (R u7 Z1971 7) 37),Z2850⟩,⟨⟨(R u92 Z586 92),(R Z3982 u27 27),(R u92 Z586 92),(R u92 Z586 92)⟩,Z1282,(R (R Z2217 u111 111) u123 123),Z3328⟩,⟨⟨Z772,Z4052,Z772,Z772⟩,Z1534,Z2366,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z4073,Z807,Z807⟩,Z1580,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z285,Z3824,Z285,Z285⟩,⟨Z964,(R Z4157 u63 63),Z964,Z964⟩,Z1791,Z2682⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,(R u71 Z1161 71),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z641,Z4003,Z641,Z641⟩,(R u92 Z1421 92),Z2265,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z4094,Z859,Z859⟩,Z1606,Z2511⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,Z1019,Z1866,(R u56 Z2754 56)⟩,⟨⟨Z490,Z3952,Z490,Z490⟩,Z1194,Z2135,(R u57 Z3124 57)⟩,⟨⟨Z699,Z4022,Z699,Z699⟩,(R u92 Z1439 92),(R u101 Z2320 101),Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3718,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,Z4114,Z887,Z887⟩,(R u101 (R u65 Z1692 65) 101),Z2577⟩,⟨⟨Z387,Z3897,Z387,Z387⟩,(R (R Z1073 u69 69) u117 117),(R u37 Z1915 37),Z2796⟩,⟨⟨Z546,Z3969,Z546,Z546⟩,(R u57 Z1244 57),(R Z2169 u122 122),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4039 u27 27),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1485,Z2347,Z3510⟩⟩,⟨⟨⟨Z178,Z3762,Z178,Z178⟩,⟨Z910,Z4138,Z910,Z910⟩,Z1750,(R Z2617 u52 52)⟩,⟨⟨Z441,Z3914,Z441,Z441⟩,Z1121,(R u101 (R u71 Z1997 71) 101),(R u56 Z2862 56)⟩,⟨⟨Z599,Z3986,Z599,Z599⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2222 u111 111) u123 123),Z3337⟩,⟨⟨Z777,Z4056,Z777,Z777⟩,Z1540,Z2370,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R Z4078 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1586,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z293,Z3828,Z293,Z293⟩,⟨Z976,(R Z4165 u60 60),Z976,Z976⟩,Z1817,Z2689⟩,⟨⟨Z473,Z3939,Z473,Z473⟩,(R u71 Z1169 71),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z652,Z4009,Z652,Z652⟩,(R u92 Z1425 92),Z2269,Z3415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z868,Z4100,Z868,Z868⟩,(R (R Z1630 u30 30) u64 64),(R Z2537 u117 117)⟩,⟨⟨(R u7 Z340 7),Z3866,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1027,(R u37 (R Z1888 u5 5) 37),Z2760⟩,⟨⟨Z500,(R Z3957 u60 60),Z500,Z500⟩,(R u56 Z1200 56),(R Z2142 u58 58),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z703,Z4026,Z703,Z703⟩,(R u92 Z1444 92),Z2332,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z895,Z4120,Z895,Z895⟩,Z1712,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3901,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1098 u30 30),(R u101 Z1936 101),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3973,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u121 Z1268 121),Z2189,Z3318⟩,⟨⟨Z758,(R Z4043 u27 27),Z758,Z758⟩,(R Z1498 u125 125),Z2353,Z3517⟩⟩,⟨⟨⟨Z186,Z3776,Z186,Z186⟩,⟨Z914,Z4142,Z914,Z914⟩,Z1754,Z2623⟩,⟨⟨Z447,Z3920,Z447,Z447⟩,Z1128,(R u56 Z2023 56),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z606,Z3990,Z606,Z606⟩,(R u92 Z1317 92),Z2253,Z3353⟩,⟨⟨Z785,Z4060,Z785,Z785⟩,Z1544,Z2374,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3651,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z830 1),Z4085,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1591,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u71 Z319 71),Z3832,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z995 u28 28) u52 52),(R (R Z1843 u44 44) u52 52),(R Z2698 u120 120)⟩,⟨⟨Z479,(R Z3943 u27 27),Z479,Z479⟩,(R u71 Z1175 71),(R u121 Z2093 121),(R u57 Z3013 57)⟩,⟨⟨(R Z678 u30 30),(R Z4014 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u92 Z1429 92),Z2276,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3701,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z876,Z4105,Z876,Z876⟩,(R u92 Z1637 92),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z362 71),Z3875,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1038,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R u56 Z2766 56)⟩,⟨⟨Z525,Z3961,Z525,Z525⟩,Z1210,Z2148,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4031 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1462,Z2339,Z3475⟩⟩,⟨⟨⟨Z156,Z3746,Z156,Z156⟩,⟨Z902,Z4129,Z902,Z902⟩,Z1727,Z2594⟩,⟨⟨(R u65 Z418 65),(R Z3905 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1107,(R u101 Z1940 101),(R u56 Z2807 56)⟩,⟨⟨Z573,Z3978,Z573,Z573⟩,(R u121 Z1276 121),(R Z2194 u44 44),Z3323⟩,⟨⟨Z765,(R Z4048 u27 27),Z765,Z765⟩,Z1530,Z2359,Z3525⟩⟩,⟨⟨⟨Z247,Z3783,Z247,Z247⟩,⟨Z924,Z4147,Z924,Z924⟩,Z1758,(R Z2641 u123 123)⟩,⟨⟨Z453,Z3924,Z453,Z453⟩,(R u7 Z1139 7),(R u56 Z2030 56),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z621 u5 5),Z3994,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1326 92),Z2257,Z3375⟩,⟨⟨Z795,Z4065,Z795,Z795⟩,Z1549,Z2386,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,Z4070,Z802,Z802⟩,Z1556,Z2437⟩,⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z954,Z4153,Z954,Z954⟩,Z1773,Z2676⟩,⟨⟨Z458,Z3930,Z458,Z458⟩,(R u7 Z1148 7),Z2055,(R u57 Z2923 57)⟩,⟨⟨Z632,(R Z4000 u27 27),Z632,Z632⟩,(R u92 Z1372 92),Z2262,Z3386⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3658,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z4090,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1598,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z330 71),Z3850,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1011 92),Z1850,(R u37 Z2719 37)⟩,⟨⟨Z485,Z3948,Z485,Z485⟩,(R u56 Z1189 56),(R u121 Z2109 121),(R u57 Z3111 57)⟩,⟨⟨Z686,Z4019,Z686,Z686⟩,(R u92 Z1436 92),Z2299,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3713,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,(R Z4111 u60 60),Z881,Z881⟩,(R u37 (R u1 Z1672 1) 37),Z2570⟩,⟨⟨(R u71 Z369 71),Z3881,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,(R u37 Z1912 37),Z2771⟩,⟨⟨Z540,Z3966,Z540,Z540⟩,(R Z1234 u120 120),(R Z2166 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z733 71),(R Z4036 u27 27),(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1472 u30 30),Z2344,Z3505⟩⟩,⟨⟨⟨Z161,Z3758,Z161,Z161⟩,⟨Z907,Z4134,Z907,Z907⟩,Z1735,Z2614⟩,⟨⟨(R u65 Z431 65),Z3910,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1115,(R u37 (R u7 Z1973 7) 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u92 Z588 92),Z3983,(R u92 Z588 92),(R u92 Z588 92)⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨⟨Z774,Z4053,Z774,Z774⟩,Z1535,Z2367,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z809,Z4074,Z809,Z809⟩,Z1581,(R Z2459 u64 64)⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨Z966,(R Z4159 u60 60),Z966,Z966⟩,Z1799,Z2683⟩,⟨⟨Z467,Z3936,Z467,Z467⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R Z646 u69 69),Z4004,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 Z1422 92),Z2266,Z3401⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,(R Z4097 u60 60),Z864,Z864⟩,(R (R Z1627 u28 28) u30 30),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z335 7),Z3855,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1023,Z1868,(R u56 Z2755 56)⟩,⟨⟨Z493,Z3953,Z493,Z493⟩,(R u56 Z1195 56),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨⟨Z700,Z4023,Z700,Z700⟩,(R u92 Z1440 92),(R (R Z2325 u111 111) u125 125),Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3719,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z891,Z4115,Z891,Z891⟩,(R u101 (R u65 Z1698 65) 101),Z2579⟩,⟨⟨(R u1 Z389 1),Z3898,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1932 101),Z2797⟩,⟨⟨Z547,Z3970,Z547,Z547⟩,(R u57 Z1245 57),Z2170,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨(R u71 Z745 71),(R Z4040 u27 27),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1495 u125 125),Z2348,Z3512⟩⟩,⟨⟨⟨Z179,Z3763,Z179,Z179⟩,⟨Z911,(R Z4139 u63 63),Z911,Z911⟩,Z1751,(R Z2618 u52 52)⟩,⟨⟨Z443,Z3915,Z443,Z443⟩,Z1123,(R u101 (R u71 Z2000 71) 101),(R u56 Z2869 56)⟩,⟨⟨Z602,Z3987,Z602,Z602⟩,(R (R Z1312 u28 28) u58 58),Z2250,Z3339⟩,⟨⟨Z778,Z4057,Z778,Z778⟩,Z1541,Z2371,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4079,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1588,(R Z2483 u111 111)⟩,⟨⟨(R Z295 u69 69),Z3829,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z991 u28 28),(R (R Z4166 u60 60) u63 63),(R Z991 u28 28),(R Z991 u28 28)⟩,Z1818,Z2693⟩,⟨⟨Z476,Z3940,Z476,Z476⟩,(R u71 Z1171 71),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z670,Z4010,Z670,Z670⟩,(R u92 Z1426 92),Z2271,Z3424⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z869,(R Z4101 u63 63),Z869,Z869⟩,(R (R Z1631 u28 28) u64 64),Z2541⟩,⟨⟨(R u7 Z343 7),Z3868,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1028,(R u101 Z1890 101),Z2762⟩,⟨⟨Z506,Z3958,Z506,Z506⟩,(R u56 Z1201 56),(R (R Z2143 u44 44) u58 58),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z704,Z4027,Z704,Z704⟩,(R u92 Z1445 92),Z2333,Z3469⟩⟩,⟨⟨⟨Z141,Z3738,Z141,Z141⟩,⟨Z897,(R Z4126 u60 60),Z897,Z897⟩,Z1723,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z405 1),Z3902,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1100 u30 30),(R u101 Z1937 101),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3974,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u121 Z1270 121),Z2190,Z3319⟩,⟨⟨Z759,(R Z4044 u27 27),Z759,Z759⟩,(R Z1499 u125 125),Z2354,Z3519⟩⟩,⟨⟨⟨Z188,Z3778,Z188,Z188⟩,⟨Z916,(R Z4144 u60 60),Z916,Z916⟩,Z1755,Z2626⟩,⟨⟨Z450,Z3921,Z450,Z450⟩,Z1129,(R u56 Z2025 56),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z609,Z3991,Z609,Z609⟩,Z1320,Z2254,Z3357⟩,⟨⟨Z787,(R Z4062 u60 60),Z787,Z787⟩,Z1545,Z2375,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3652,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z840 65),Z4086,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1592,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z996 u28 28) u52 52),(R (R Z1844 u44 44) u52 52),(R Z2699 u120 120)⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,Z1177,(R u121 Z2096 121),(R (R (R Z3024 u27 27) u60 60) u63 63)⟩,⟨⟨Z679,Z4015,Z679,Z679⟩,(R u92 Z1430 92),(R u37 Z2278 37),Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z877,Z4106,Z877,Z877⟩,(R u92 Z1638 92),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z365 71),Z3876,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),Z1905,(R u56 Z2767 56)⟩,⟨⟨Z526,Z3962,Z526,Z526⟩,Z1220,Z2150,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4032,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1468 u30 30),Z2340,Z3488⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,⟨Z903,(R Z4130 u63 63),Z903,Z903⟩,Z1728,Z2607⟩,⟨⟨(R u65 Z421 65),(R Z3906 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1108,(R u101 Z1941 101),(R u56 Z2810 56)⟩,⟨⟨(R u92 Z575 92),(R Z3979 u63 63),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u121 Z1277 121),(R Z2195 u44 44),Z3324⟩,⟨⟨Z768,(R (R Z4049 u27 27) u63 63),Z768,Z768⟩,Z1531,Z2361,Z3528⟩⟩,⟨⟨⟨Z261,Z3784,Z261,Z261⟩,⟨(R Z938 u27 27),Z4148,(R Z938 u27 27),(R Z938 u27 27)⟩,Z1760,(R Z2642 u123 123)⟩,⟨⟨Z454,Z3925,Z454,Z454⟩,(R u7 Z1141 7),(R u56 Z2031 56),(R u57 Z2919 57)⟩,⟨⟨Z626,(R Z3996 u60 60),Z626,Z626⟩,(R u92 Z1328 92),Z2258,Z3380⟩,⟨⟨Z797,Z4066,Z797,Z797⟩,Z1550,Z2389,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3618,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z804,Z4071,Z804,Z804⟩,(R (R Z1578 u27 27) u63 63),Z2450⟩,⟨⟨(R Z272 u5 5),Z3801,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z958,(R Z4155 u60 60),Z958,Z958⟩,Z1787,Z2677⟩,⟨⟨Z459,(R Z3933 u60 60),Z459,Z459⟩,(R u7 Z1149 7),(R Z2058 u120 120),(R u57 Z2924 57)⟩,⟨⟨Z635,Z4001,Z635,Z635⟩,(R u92 Z1373 92),Z2263,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3660,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),Z4091,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1600,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z331 71),Z3852,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1014 92),Z1864,Z2722⟩,⟨⟨Z486,Z3949,Z486,Z486⟩,(R u56 Z1191 56),Z2112,(R u57 Z3112 57)⟩,⟨⟨Z690,Z4020,Z690,Z690⟩,(R u92 Z1437 92),(R u101 Z2307 101),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3715,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4112,Z882,Z882⟩,(R u37 (R u1 Z1677 1) 37),Z2571⟩,⟨⟨(R u71 Z370 71),Z3895,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,(R u37 Z1913 37),Z2772⟩,⟨⟨Z541,Z3967,Z541,Z541⟩,Z1235,(R Z2167 u122 122),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z736 71),(R Z4037 u27 27),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1474,Z2345,Z3506⟩⟩,⟨⟨⟨Z163,Z3759,Z163,Z163⟩,⟨Z908,Z4135,Z908,Z908⟩,Z1737,(R Z2615 u52 52)⟩,⟨⟨Z436,Z3912,Z436,Z436⟩,Z1117,(R u37 (R u7 Z1974 7) 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u92 Z591 92),Z3984,(R u92 Z591 92),(R u92 Z591 92)⟩,(R (R Z1309 u28 28) u30 30),(R Z2220 u123 123),Z3333⟩,⟨⟨Z775,Z4054,Z775,Z775⟩,Z1536,Z2368,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,(R Z4076 u60 60),Z810,Z810⟩,Z1582,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z290,Z3826,Z290,Z290⟩,⟨Z968,Z4160,Z968,Z968⟩,Z1813,Z2687⟩,⟨⟨Z470,(R Z3937 u63 63),Z470,Z470⟩,(R u71 Z1165 71),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R Z647 u69 69),Z4005,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1423 92),Z2267,Z3408⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z865,(R Z4098 u60 60),Z865,Z865⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z336 7),Z3857,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1024,Z1870,(R u56 Z2757 56)⟩,⟨⟨Z494,Z3954,Z494,Z494⟩,(R u56 Z1197 56),(R (R Z2140 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z701,Z4024,Z701,Z701⟩,(R u92 Z1441 92),Z2329,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3721,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z892,Z4116,Z892,Z892⟩,(R u101 (R u65 Z1703 65) 101),Z2580⟩,⟨⟨(R u1 Z392 1),Z3899,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1076,(R u101 Z1933 101),Z2798⟩,⟨⟨Z551,Z3971,Z551,Z551⟩,(R u57 Z1253 57),Z2187,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u71 Z748 71),(R Z4041 u27 27),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1496 u125 125),Z2349,Z3514⟩⟩,⟨⟨⟨Z182,Z3764,Z182,Z182⟩,⟨Z912,Z4140,Z912,Z912⟩,Z1752,(R Z2619 u52 52)⟩,⟨⟨Z444,Z3916,Z444,Z444⟩,Z1126,Z2011,(R u56 Z2875 56)⟩,⟨⟨Z603,Z3988,Z603,Z603⟩,(R (R Z1313 u30 30) u58 58),Z2251,Z3351⟩,⟨⟨Z780,Z4058,Z780,Z780⟩,Z1542,Z2372,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z821 1),Z4080,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1589,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u7 Z314 7),Z3830,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4167 u63 63),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R (R Z1839 u44 44) u52 52),(R Z2695 u120 120)⟩,⟨⟨Z477,Z3941,Z477,Z477⟩,(R u71 Z1172 71),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨(R Z675 u30 30),Z4011,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u92 Z1427 92),Z2274,Z3427⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3690,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,(R Z4102 u63 63),Z873,Z873⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2547⟩,⟨⟨(R u7 Z344 7),Z3873,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1030,(R u101 Z1891 101),(R u56 Z2764 56)⟩,⟨⟨(R Z519 u27 27),(R Z3959 u63 63),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u56 Z1202 56),Z2145,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4028,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u92 Z1446 92),Z2335,Z3471⟩⟩,⟨⟨⟨Z152,Z3743,Z152,Z152⟩,⟨Z899,(R Z4127 u60 60),Z899,Z899⟩,Z1724,(R Z2592 u122 122)⟩,⟨⟨Z410,Z3903,Z410,Z410⟩,(R Z1102 u30 30),(R u101 Z1938 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3975,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u121 Z1271 121),(R Z2191 u44 44),Z3321⟩,⟨⟨Z761,(R Z4045 u27 27),Z761,Z761⟩,Z1528,Z2356,Z3521⟩⟩,⟨⟨⟨Z191,Z3780,Z191,Z191⟩,⟨Z917,Z4145,Z917,Z917⟩,Z1756,Z2627⟩,⟨⟨Z451,Z3922,Z451,Z451⟩,(R u7 Z1135 7),(R u56 Z2028 56),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z612,Z3992,Z612,Z612⟩,Z1322,Z2255,Z3372⟩,⟨⟨Z788,Z4063,Z788,Z788⟩,Z1546,Z2376,Z3609⟩⟩⟩,⟨⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨(R u65 Z843 65),Z4087,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1594,Z2488⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z998 92),Z1845,(R u37 Z2703 37)⟩,⟨⟨Z482,Z3945,Z482,Z482⟩,Z1182,(R u121 Z2100 121),(R u92 Z3098 92)⟩,⟨⟨Z681,(R Z4016 u63 63),Z681,Z681⟩,(R u92 Z1432 92),(R u37 Z2281 37),Z3436⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z878,Z4107,Z878,Z878⟩,(R Z1656 u128 128),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z366 71),Z3877,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),(R u37 Z1906 37),(R u56 Z2768 56)⟩,⟨⟨Z529,(R Z3963 u27 27),Z529,Z529⟩,Z1222,Z2152,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4033 u63 63),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1469 u30 30),Z2341,Z3491⟩⟩,⟨⟨⟨Z158,Z3753,Z158,Z158⟩,⟨Z904,(R Z4131 u63 63),Z904,Z904⟩,Z1729,Z2611⟩,⟨⟨(R u65 Z422 65),Z3907,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1109,Z1957,(R u56 Z2813 56)⟩,⟨⟨(R u92 Z578 92),Z3980,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u121 Z1279 121),Z2196,Z3325⟩,⟨⟨Z770,Z4050,Z770,Z770⟩,Z1532,Z2362,Z3530⟩⟩,⟨⟨⟨Z264,Z3786,Z264,Z264⟩,⟨(R Z943 u27 27),(R Z4150 u60 60),(R Z943 u27 27),(R Z943 u27 27)⟩,Z1761,(R Z2644 u123 123)⟩,⟨⟨Z455,Z3926,Z455,Z455⟩,(R u7 Z1143 7),Z2033,(R u57 Z2920 57)⟩,⟨⟨Z628,Z3997,Z628,Z628⟩,(R Z1339 u122 122),Z2259,Z3382⟩,⟨⟨Z798,Z4067,Z798,Z798⟩,Z1552,(R Z2406 u63 63),Z3614⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
