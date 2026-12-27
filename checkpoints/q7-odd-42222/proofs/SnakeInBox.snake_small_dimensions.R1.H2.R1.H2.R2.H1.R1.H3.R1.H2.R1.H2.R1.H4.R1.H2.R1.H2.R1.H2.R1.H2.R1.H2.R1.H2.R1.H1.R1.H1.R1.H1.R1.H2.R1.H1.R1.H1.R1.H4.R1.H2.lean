import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 155653) (lf 127004935774371) (lf 14832738445) (lf 3326247)) (node (lf 647215) (lf 16040583343) (lf 68725987057741) (lf 16912539772)) (node (lf 118209782145171) (lf 549473243359494170) (lf 1071984270166999238) (lf 138550008840236)) (node (lf 87046200935750735069642768) (lf 565315) (lf 974951) (lf 2080963))) (node (node (lf 2483200005) (lf 11342749833) (lf 941365585509941392) (lf 3293515)) (node (lf 2951695242168969035784) (lf 106114751783085) (lf 1135028616763637916) (lf 125354526933016)) (node (lf 10404368998033204142098) (lf 103916399665325) (lf 68726792478821) (lf 12483739706)) (node (lf 7084274890716363292816) (lf 125907840344261) (lf 139104060407996) (lf 125358687682646))) (node (node (lf 1237127) (lf 97318390292645) (lf 1761367) (lf 3252619)) (node (lf 1220629) (lf 12148170899) (lf 123709823778976) (lf 125354795368476)) (node (lf 121506840682637) (lf 1564735) (lf 138554371768524) (lf 109963645616186)) (node (lf 55528088969251) (lf 43985364631560) (lf 3178761) (lf 55528088969251))) (node (node (lf 110512261177481) (lf 4228259887) (lf 6241869851) (lf 12483354682)) (node (lf 99516071190675) (lf 12953510069) (lf 55531914428452) (lf 125355600674856)) (node (lf 12819112095) (lf 140200551866543) (lf 7248412720) (lf 125357211287616)) (node (lf 125905424130211) (lf 119860593524930) (lf 3227927) (lf 125905424130211)))) (node (node (node (lf 1204357) (lf 127005875364007) (lf 647239) (lf 3277119)) (node (lf 1433745) (lf 35737416622121) (lf 68725718491165) (lf 92369177608216)) (node (lf 1253401) (lf 105015911276699) (lf 1071983720075411622) (lf 105565196386356)) (node (lf 123705863954589) (lf 1614019) (lf 8389615675) (lf 138551887888456))) (node (node (lf 11074084997) (lf 10994736874783114616866) (lf 679955) (lf 3244369)) (node (lf 11879456905) (lf 106114751766673) (lf 1843297) (lf 92369446043676)) (node (lf 981871590655615122) (lf 139100906021037) (lf 7315693645) (lf 13423263816)) (node (lf 3422855203) (lf 918844288368394372) (lf 2089150) (lf 125359358771296))) (node (node (lf 22541666164741) (lf 95119232770189) (lf 118761685926086) (lf 10201653272)) (node (lf 1946329107) (lf 12550824099) (lf 7181475939) (lf 94569274638376)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 7449960495) (lf 123157785346106)) (node (lf 24741763391493) (lf 647245) (lf 3178765) (lf 24741763391493))) (node (node (lf 86321394720901) (lf 4228243495) (lf 14832853147) (lf 1597575)) (node (lf 99516071190661) (lf 12953510041) (lf 1062977070778040516) (lf 98967589650476)) (node (lf 35736342749213) (lf 7084410014100092207262) (lf 974899) (lf 13422362691)) (node (lf 95119098552453) (lf 6241755205) (lf 3277083) (lf 95119098552453)))) (node (node (node (lf 1335431) (lf 1384489) (lf 1695943) (lf 3342661)) (node (lf 927837191354318982) (lf 3288703017) (lf 139103053766813) (lf 102264782405656)) (node (lf 13745371906056) (lf 855787295844221098) (lf 128108474212521) (lf 12080242740)) (node (lf 106113677893785) (lf 1613893) (lf 68727732019293) (lf 15301640271))) (node (node (lf 13221798021) (lf 95669055742114) (lf 981902380672499858) (lf 3244383)) (node (lf 7674638256168252833928) (lf 3959857203) (lf 53332555735073) (lf 102265050841116)) (node (lf 88521223397525) (lf 139101174472885) (lf 7315497005) (lf 15033876576)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 3162371) (lf 138553766936676))) (node (node (lf 79790579942186610048679940) (lf 6936768500368374268044) (lf 118211594469526) (lf 11275395112)) (node (lf 29138736029701) (lf 3557179428) (lf 15369789603) (lf 105564391079976)) (node (lf 1302559) (lf 106115691372719) (lf 139654017630414) (lf 17047175226)) (node (lf 55528088969221) (lf 876623) (lf 3162383) (lf 55528088969221))) (node (node (lf 112711552966797) (lf 11879702695) (lf 6510321755) (lf 14362001415)) (node (lf 1237015) (lf 12148088985) (lf 1062975421309026468) (lf 11543273516)) (node (lf 35736342732825) (lf 4362584112) (lf 811091) (lf 15033172035)) (node (lf 99517413499013) (lf 14027432133) (lf 3244321) (lf 99517413499013)))) (node (node (node (lf 873787397950718084) (lf 26391030841380) (lf 6510223433) (lf 3162443)) (node (lf 5435957257) (lf 4362477609) (lf 139103053652125) (lf 109961363914776)) (node (lf 14563877013) (lf 106115557187765) (lf 1941613) (lf 125356405981236)) (node (lf 123708011454621) (lf 55530236715013) (lf 8389492828) (lf 16913129596))) (node (node (lf 188423) (lf 59926403964965) (lf 6174687300) (lf 3211631)) (node (lf 10403094675) (lf 3959840787) (lf 53332488618016) (lf 10469629980)) (node (lf 121506572230805) (lf 103915996946589) (lf 139104127590605) (lf 2080950)) (node (lf 8338730055520019054755) (lf 1646665) (lf 3252619) (lf 17047715964))) (node (node (lf 110511187370117) (lf 8707709976289488437388) (lf 123709622395033) (lf 12080701492)) (node (lf 3557007381) (lf 12148056213) (lf 55531981545509) (lf 11274936360)) (node (lf 2080595991) (lf 140200686117023) (lf 7382859824) (lf 12885549120)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 3293455) (lf 88253503491431971867082756))) (node (node (lf 647185) (lf 12819226795) (lf 68725718605853) (lf 15301640199)) (node (lf 10256777031044682629126) (lf 105565331456152) (lf 531485236082262086) (lf 117659287601196)) (node (lf 35736342700049) (lf 12953575613) (lf 1859795) (lf 15435874371)) (node (lf 1368103) (lf 14832738501) (lf 3309861) (lf 1368103))))) (node (node (node (node (lf 286727) (lf 127005338443943) (lf 15906480269) (lf 3309867)) (node (lf 9961593105864873607174) (lf 8781505959783715651750) (lf 53332555702301) (lf 2080775)) (node (lf 118209782210711) (lf 549471593488007194) (lf 1071984270166999206) (lf 17047060524)) (node (lf 87046201075363972919820304) (lf 581699) (lf 974935) (lf 13422420040))) (node (node (lf 4630683653) (lf 8560081976655523119240) (lf 1728595) (lf 3342667)) (node (lf 10805715085) (lf 106114751783081) (lf 1135030266232406172) (lf 126454038577176)) (node (lf 102815008792731) (lf 103916399665309) (lf 59930565189677) (lf 12886392896)) (node (lf 1335331) (lf 112713432342661) (lf 139104060407996) (lf 126458199326806))) (node (node (lf 1368199) (lf 97318390292621) (lf 531476438915366982) (lf 3187075)) (node (lf 29138736029715) (lf 12550856883) (lf 123709555343520) (lf 126454307012636)) (node (lf 121506572181645) (lf 35738356244527) (lf 130307430383788) (lf 12482895930)) (node (lf 29140078338083) (lf 43985364615176) (lf 3211529) (lf 29140078338083))) (node (node (lf 110512261243017) (lf 7449485359) (lf 8255168603) (lf 12885426183)) (node (lf 99516339626131) (lf 12282405033) (lf 59380406452260) (lf 126455112319016)) (node (lf 12819095707) (lf 140200551866527) (lf 1007735) (lf 126456722931776)) (node (lf 99517413499043) (lf 5436448837) (lf 3277079) (lf 99517413499043)))) (node (node (node (lf 1335429) (lf 6715398561535624495238) (lf 778319) (lf 3350935)) (node (lf 1302663) (lf 3288719401) (lf 105181121531399715726917660) (lf 94568200896536)) (node (lf 18143619768329) (lf 105015911211163) (lf 128108608659657) (lf 12080144436)) (node (lf 123705863954585) (lf 1630403) (lf 8255266875) (lf 17047289928))) (node (node (lf 13221601413) (lf 96218878664867) (lf 14698602707) (lf 3178845)) (node (lf 11879587985) (lf 106114751733905) (lf 53332690051153) (lf 94568469331996)) (node (lf 981886983952621714) (lf 139100906021021) (lf 7315693613) (lf 1491023)) (node (lf 6644080675) (lf 1026932878448541828) (lf 17114710206) (lf 126458870415456))) (node (node (lf 22541666230281) (lf 130303739125925) (lf 118761685926038) (lf 10469212167)) (node (lf 3556941843) (lf 12550824083) (lf 6778806307) (lf 98967321215016)) (node (lf 8117414157133615939724) (lf 106115691405487) (lf 7449927727) (lf 125356808634426)) (node (lf 55528357437477) (lf 745549) (lf 3195149) (lf 55528357437477))) (node (node (lf 95117487743109) (lf 7449468967) (lf 14698569883) (lf 13422362631)) (node (lf 99516339626117) (lf 12282306713) (lf 1062977070778040484) (lf 12215222316)) (node (lf 35736342749209) (lf 1581121) (lf 1007715) (lf 1597519)) (node (lf 125905692598437) (lf 7315497029) (lf 3326235) (lf 125905692598437)))) (node (node (node (lf 1335443) (lf 26940786663461) (lf 1958095) (lf 3211591)) (node (lf 1187857) (lf 35737416605713) (lf 139103322218701) (lf 105563317338136)) (node (lf 17593863946248) (lf 855787295844221082) (lf 128108407095464) (lf 13893009460)) (node (lf 123705863938201) (lf 5167980613) (lf 68727664902236) (lf 15302516836))) (node (node (lf 7231862348606289805445) (lf 102266259734699) (lf 6241804309) (lf 3277151)) (node (lf 1204243) (lf 3557187619) (lf 53332622934096) (lf 105563585773596)) (node (lf 88521223397517) (lf 106115557073053) (lf 68726792429613) (lf 15302312036)) (node (lf 15235063971) (lf 98531217821735768159698950) (lf 3187075) (lf 17047519332))) (node (node (lf 79791760533807327459983364) (lf 8707709976289488486564) (lf 123709622509769) (lf 11543085063)) (node (lf 1677893637) (lf 3557179412) (lf 15504007331) (lf 11274838056)) (node (lf 2214846491) (lf 106115691372703) (lf 131407076245678) (lf 12885450816)) (node (lf 29140078338053) (lf 876635) (lf 3211535) (lf 29140078338053))) (node (node (lf 139271) (lf 12819243183) (lf 68725987057755) (lf 14362402902)) (node (lf 47830433718291) (lf 12953395353) (lf 1062977070777794724) (lf 13087637548)) (node (lf 53328528777241) (lf 4362584096) (lf 811059) (lf 15033983072)) (node (lf 125906229502117) (lf 14832771277) (lf 3277089) (lf 125906229502117)))) (node (node (node (lf 2483101701) (lf 22542538801160) (lf 6510223377) (lf 3195211)) (node (lf 3288604689) (lf 3288670225) (lf 1135030266232520908) (lf 10201194520)) (node (lf 7969714099905612644488) (lf 106115557187757) (lf 7315742821) (lf 126455917625396)) (node (lf 123705863905425) (lf 6778626117) (lf 16980476124) (lf 2080847))) (node (node (lf 319495) (lf 216197523944275980) (lf 6174687252) (lf 3285391)) (node (lf 12013707411) (lf 12282405043) (lf 123709823844560) (lf 13892812828)) (node (lf 121506572230797) (lf 139100905971885) (lf 139104127590573) (lf 105565599039546)) (node (lf 1351717) (lf 44535120437257) (lf 3285391) (lf 1351717))) (node (node (lf 110512261111941) (lf 1433647) (lf 119311374549144) (lf 1490951)) (node (lf 3556941829) (lf 846776247694688404) (lf 59930162274341) (lf 13892911144)) (node (lf 4228112407) (lf 105015911309487) (lf 60480387940400) (lf 13893107776)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 3326223) (lf 88255274378863047984037892))) (node (node (lf 253959) (lf 16040452267) (lf 6510321741) (lf 15301927012)) (node (lf 87421443301523) (lf 105565197238424) (lf 531485236082262054) (lf 123156845821996)) (node (lf 53328528744465) (lf 12953575601) (lf 1859763) (lf 16912449603)) (node (lf 25841275035683) (lf 15906480325) (lf 3211559) (lf 25841275035683))))) (node (node (node (node (lf 9518817198302440767492) (lf 127005875314855) (lf 8707854109071898083468) (lf 3326251)) (node (lf 1187975) (lf 1450033) (lf 8389369933) (lf 2080903)) (node (lf 6715326495144419672198) (lf 4501284809600976371738) (lf 1044962122311188646) (lf 12215287860)) (node (lf 88521357631641) (lf 680003) (lf 8389615723) (lf 117661166649416))) (node (node (lf 4630814725) (lf 1400875) (lf 712787) (lf 3178833)) (node (lf 14026940557) (lf 106114751766697) (lf 12913153249393756454942) (lf 138548666662936)) (node (lf 102814874558611) (lf 139100906021045) (lf 68726792478765) (lf 1491011)) (node (lf 2617548835) (lf 125907571875973) (lf 2089198) (lf 138552827412566))) (node (node (lf 1630343) (lf 130304007577771) (lf 531476438915366934) (lf 3219847)) (node (lf 1677893651) (lf 12282388643) (lf 1859683) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 1957999) (lf 13893058618)) (node (lf 55528894275619) (lf 8560262138234951729288) (lf 3227913) (lf 55528894275619))) (node (node (lf 1155085) (lf 4228243499) (lf 4501428942933745877018) (lf 12886007872)) (node (lf 86321931657349) (lf 12282405017) (lf 130307497681093) (lf 138549740404776)) (node (lf 12819095703) (lf 140200551833775) (lf 974947) (lf 138551351017536)) (node (lf 125905692565667) (lf 6241787981) (lf 3326231) (lf 125905692565667)))) (node (node (node (lf 1597573) (lf 8486285992611741450374) (lf 909391) (lf 3178821)) (node (lf 1433735) (lf 4362477615) (lf 139103322218715) (lf 98966247473176)) (node (lf 18143619751945) (lf 102816351084699) (lf 128108608659625) (lf 13087703092)) (node (lf 123708011454623) (lf 1728707) (lf 8255135803) (lf 14362001487))) (node (node (lf 11074183301) (lf 102816082665643) (lf 14430134419) (lf 3277149)) (node (lf 14027071633) (lf 864788446912512144) (lf 53332690051105) (lf 98966515908636)) (node (lf 1286173) (lf 106115557138605) (lf 8389501005) (lf 1695926)) (node (lf 2886000675) (lf 1630279) (lf 17114710206) (lf 138553498501216))) (node (node (lf 40134926016521) (lf 130303739125901) (lf 972895731106496662) (lf 10470088732)) (node (lf 29139004497941) (lf 6863008549520194945170) (lf 7181492323) (lf 12215189544)) (node (lf 8117414155484147122316) (lf 106115691405471) (lf 13503516619794991923246) (lf 126456320278586)) (node (lf 29139809902597) (lf 876621) (lf 3244301) (lf 29139809902597))) (node (node (lf 95118293082253) (lf 7449600047) (lf 120960977617050) (lf 1105999)) (node (lf 810731505810817156) (lf 12953493673) (lf 8707908163813707907236) (lf 102266124582956)) (node (lf 53330676293663) (lf 35738356162593) (lf 1007699) (lf 14362001475)) (node (lf 125906229469349) (lf 7315628109) (lf 3178785) (lf 125906229469349)))) (node (node (node (lf 1597587) (lf 26940786647049) (lf 1712209) (lf 3227975)) (node (lf 2214731785) (lf 4362477613) (lf 123709890863261) (lf 10201096216)) (node (lf 17593863929864) (lf 855787295844155546) (lf 7449976939) (lf 117659824472116)) (node (lf 106113677893777) (lf 6778593349) (lf 8389607532) (lf 15435874383))) (node (node (lf 1105927) (lf 102266259726498) (lf 5570600981) (lf 3318163)) (node (lf 1812111379) (lf 3557187603) (lf 53332622934048) (lf 10469531676)) (node (lf 121506840682651) (lf 139101174472877) (lf 68726792233005) (lf 15436529766)) (node (lf 11476983971) (lf 127008023060679) (lf 3195139) (lf 138553901154406))) (node (node (lf 79791760605864921497911300) (lf 8707709976289488486540) (lf 123709622509721) (lf 11543830572)) (node (lf 3556974613) (lf 29140413874196) (lf 1035953273856082082) (lf 13087604776)) (node (lf 2214846487) (lf 140200686117047) (lf 139654017433774) (lf 13087801408)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 3244303) (lf 55528894341157))) (node (node (lf 253969) (lf 16040468655) (lf 8389369947) (lf 15033171975)) (node (lf 47830836387863) (lf 105565331554472) (lf 1892455) (lf 11543371820)) (node (lf 35736342732817) (lf 35738289045536) (lf 679987) (lf 15301640259)) (node (lf 125905692565637) (lf 15906513101) (lf 3178789) (lf 125905692565637)))) (node (node (node (lf 4630585349) (lf 26391030841352) (lf 101553310987325458780586000) (lf 3244363)) (node (lf 5436088337) (lf 4362477585) (lf 1008927827197264028) (lf 117657945423896)) (node (lf 1269787) (lf 106115557187741) (lf 8389501035) (lf 138550545711156)) (node (lf 123708011454617) (lf 6778560517) (lf 16980476092) (lf 2080975))) (node (node (lf 581639) (lf 486415151055323172) (lf 5503483924) (lf 3309935)) (node (lf 14161240211) (lf 12550840499) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 88521223348365) (lf 139100905971869) (lf 130307497500845) (lf 12482797626)) (node (lf 24741763391523) (lf 43985364631620) (lf 3326211) (lf 24741763391523))) (node (node (lf 92919001391241) (lf 3288719403) (lf 123159866572952) (lf 1491079)) (node (lf 83417800140907063963435012) (lf 12819292339) (lf 59380406698052) (lf 117659019165736)) (node (lf 6375596055) (lf 105015911309471) (lf 60480387940400) (lf 117660629778496)) (node (lf 88255274414894044026257412) (lf 1794255) (lf 3277077) (lf 88255274414894044026257412))) (node (node (lf 385031) (lf 12819226791) (lf 8389402717) (lf 15435874311)) (node (lf 118207768879251) (lf 1531963) (lf 531481387455791142) (lf 125355869110316)) (node (lf 53330676293657) (lf 12953575585) (lf 1728691) (lf 16913031292)) (node (lf 56627600613411) (lf 13758931085) (lf 3227943) (lf 56627600613411))))) (node (node (node (node (lf 1106053) (lf 127005875298467) (lf 663631) (lf 3211583)) (node (lf 1302673) (lf 35737416622125) (lf 8389369885) (lf 85772107743256)) (node (lf 7895918115861830975622) (lf 105016045559987) (lf 1071984270166769830) (lf 102266661453876)) (node (lf 106113677910173) (lf 811075) (lf 8389615707) (lf 123158724870216))) (node (node (lf 10000343173) (lf 58827831877675) (lf 745555) (lf 3211601)) (node (lf 10805715081) (lf 97318390276241) (lf 12913148743045081579550) (lf 17046896664)) (node (lf 120409073885339) (lf 103916399599773) (lf 8389501029) (lf 1597622)) (node (lf 2885984291) (lf 125907840311429) (lf 17114710206) (lf 17047404630))) (node (node (lf 1122313) (lf 103915460059301) (lf 531472590289027094) (lf 10200743943)) (node (lf 29139004465171) (lf 12282388627) (lf 6913040483) (lf 17046929436)) (node (lf 8117288054694580748428) (lf 1432179320012783646) (lf 7449960551) (lf 117660227125306)) (node (lf 29140078370853) (lf 8560262142083443769480) (lf 3326217) (lf 29140078370853))) (node (node (lf 9887797112474236461060) (lf 7449468971) (lf 14832853203) (lf 1105987)) (node (lf 99516339658901) (lf 12953510057) (lf 130307766132933) (lf 17047027752)) (node (lf 1318945) (lf 140200551833759) (lf 974931) (lf 17047224384)) (node (lf 125906229436579) (lf 7315529805) (lf 3195163) (lf 125906229436579)))) (node (node (node (lf 1204359) (lf 8486322024707362447494) (lf 1712335) (lf 3227973)) (node (lf 1433759) (lf 35737416605737) (lf 123709890977949) (lf 12215058456)) (node (lf 17593863946260) (lf 7010609527555859234970) (lf 128108608430249) (lf 109963242962996)) (node (lf 88521223381137) (lf 1859779) (lf 2072701) (lf 15033172047))) (node (node (lf 13221666949) (lf 102815948431523) (lf 14698569875) (lf 3211615)) (node (lf 14027202705) (lf 1466419) (lf 53332689952801) (lf 12215091228)) (node (lf 414348759850500116) (lf 106115557138589) (lf 8389500973) (lf 14362787926)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 17114710206) (lf 17047486560))) (node (node (lf 40134926082057) (lf 130304007577741) (lf 118761685827734) (lf 11274616839)) (node (lf 1946361877) (lf 1482805) (lf 15504023779) (lf 102265856147496)) (node (lf 8117414157133615890572) (lf 140200686117051) (lf 140203773452463) (lf 138550948364346)) (node (lf 55528894308389) (lf 745551) (lf 3326221) (lf 55528894308389))) (node (node (lf 95118293049477) (lf 11879702699) (lf 1810525) (lf 1695879)) (node (lf 810733704834072708) (lf 12953493657) (lf 1044961022799544484) (lf 105564659515436)) (node (lf 18143888220177) (lf 35738289045536) (lf 1007667) (lf 14362894422)) (node (lf 125905424130181) (lf 7315496973) (lf 3211553) (lf 125905424130181)))) (node (node (node (lf 1597603) (lf 216195324652584968) (lf 6510223437) (lf 3342663)) (node (lf 3288473609) (lf 35737416572945) (lf 139103322218653) (lf 13087473688)) (node (lf 10268876937) (lf 846779546229620890) (lf 7315742819) (lf 123157382692916)) (node (lf 123705863938193) (lf 4899512325) (lf 8389607516) (lf 16912449615))) (node (node (lf 73735) (lf 1417261) (lf 6241689621) (lf 3178861)) (node (lf 3025491222364862709779) (lf 3959840803) (lf 53332622835744) (lf 13087506460)) (node (lf 86322065875085) (lf 139101174472861) (lf 110016824868412175078228012) (lf 16912924796)) (node (lf 15235113123) (lf 7896134315035445444742) (lf 3227907) (lf 17047535718))) (node (node (lf 84122371432581) (lf 8707709974640019669132) (lf 119311441666201) (lf 12080021511)) (node (lf 29139004465157) (lf 3557064724) (lf 1876069) (lf 109962437656616)) (node (lf 4228128799) (lf 140200686117039) (lf 7382859856) (lf 109964048269376)) (node (lf 55528894275589) (lf 1695949) (lf 3260687) (lf 55528894275589))) (node (node (lf 385041) (lf 11745452199) (lf 6241869853) (lf 15033491552)) (node (lf 10256524826167014998022) (lf 100067639099544) (lf 61029808365607) (lf 13892943916)) (node (lf 53330676293661) (lf 4362469408) (lf 549504032302579762) (lf 15302418532)) (node (lf 125906229436549) (lf 14027432077) (lf 3227941) (lf 125906229436549)))) (node (node (node (lf 2483134469) (lf 26391030824968) (lf 123709085524113) (lf 3260747)) (node (lf 5436219409) (lf 97318524526761) (lf 1135030266232520860) (lf 123155503644696)) (node (lf 50031738707987) (lf 139101174472891) (lf 7315742765) (lf 17047126068)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 16980345020) (lf 123159664394326))) (node (node (lf 1122439) (lf 486415151055323148) (lf 6174572564) (lf 3342703)) (node (lf 7748434236364146507923) (lf 12148170915) (lf 123709823844512) (lf 123155772080156)) (node (lf 121506840682645) (lf 139100905906333) (lf 139104127393965) (lf 13087752250)) (node (lf 29139809902627) (lf 40136872591368) (lf 3350935) (lf 29139809902627))) (node (node (lf 110511187435657) (lf 3288719399) (lf 1794139) (lf 12482723847)) (node (lf 86321931657363) (lf 855784546461073558) (lf 59380406698020) (lf 123156577386536)) (node (lf 6375858207) (lf 140200551866551) (lf 7382630448) (lf 123158187999296)) (node (lf 95119098552483) (lf 1794243) (lf 3211543) (lf 95119098552483))) (node (node (lf 647199) (lf 16040452263) (lf 6510321693) (lf 16912449543)) (node (lf 118209782161559) (lf 549473243359494186) (lf 131407143297191) (lf 126455380754476)) (node (lf 53330676293649) (lf 869299194305052832) (lf 15168323762) (lf 2080835)) (node (lf 10847144907794593103878) (lf 15906611405) (lf 3309863) (lf 10847144907794593103878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e23ddc29506e1 0xdfa241c4170906 0x9523dec3330332 0x16523dfc3270616) (w 0xcc42ce47c18b12 0x16dc320861c8f87 0xe6c3e2c00507aa 0x21c04483688f8f)) (q (w 0x123424983e08f93 0x1f3615882d08f97 0x16de00285b90b6d 0x20c2da86450ba5) (w 0x5f41b945b9800a 0x9540d882348f9f 0xac416941b184b2 0x1f4e0e782d08fa3))) (q (q (w 0xb423eac3910879 0x71c16847d783aa 0x20c2df85da8fb3 0x9623edc6170bb7) (w 0x11bc2c947dd80da 0x1f860cd80908fbf 0xf823f1c3550b51 0xdda3f2c495091e)) (q (w 0x143428147e782e2 0xd042d447e9899e 0x1fb6268857e8fd7 0xf542e986450c35) (w 0x152c2a387ef8106 0xbbc17886d08a97 0x1fce198859e8fe3 0x1cfe39f86610031)))) (q (q (q (w 0x16723fac53b0b45 0x19142f347f78a76 0x1fe623f843e8bcf 0x10f23fdc4870b31) (w 0xcd42ce47fd884a 0xfc41d547ff8a76 0x16a21d5c3c7078a 0xa8c0484801869e)) (q (w 0x9cc0b080908547 0xd361a6809084e7 0x200e1c4838b0789 0xd542d348058032) (w 0x13fe27f85ae900f 0x121c404c5890b2d 0x20362d487ae9017 0x203e1fd83f90b35))) (q (q (w 0x7cc408c53b09d5 0x20560f182da9027 0x133c27448178676 0x206e13c80909033) (w 0x207616582c90031 0x207e1ab83590121 0x2086048822d0629 0x125c411c33d0b3d)) (q (w 0x209e24b859e904b 0x242414c32b0b3d 0x58440d482b853e 0xd3240dc313062e) (w 0x16fc311434d8696 0x16ac3ce45bf87aa 0x8bc18b45ab8826 0x20be0918090905b))))) (q (q (q (q (w 0x1d9a418c5a90ecd 0xd8c048483386be 0x584406483586c2 0xd6c188480d8316) (w 0x20e61908312906f 0xc3a30dc61b07a9 0xed4228483b845e 0x20fe28c85a2907b)) (q (w 0x20da417c22d105d 0xd741894837845a 0x20dc04888418246 0x21162b785969087) (w 0x1d7a423c22f0621 0x10f2424c1910326 0xef2425c2d30aea 0x1112426c3bf0132))) (q (q (w 0x9ec1884445884a 0x16d213dc5550502 0x131c26f45558c8a 0x16cc30c83d4909f) (w 0x2ac13a80908c33 0x2146215844884eb 0x1822429c5270b29 0x20c1a385d70c76)) (q (w 0x604027841c90ab 0x17442d985ed0c4a 0x86410f82690106 0xffc1f045b3813a) (w 0x216606a82d690af 0x216e26f856b0b29 0x133c1da850b0a09 0x217e20c83c090bb)))) (q (q (q (w 0x1f620c5c18b0fc1 0xe9427747e18562 0x1f2e3e5859a90c3 0x962431c04f0221) (w 0x16ec30f486580e2 0x72410f45bb87aa 0x219e06a843c8c3f 0x1eda434c50d09d5)) (q (w 0x13c08a486b8b02 0x10fa437c17310db 0xe543fe4871872a 0x21d614c837690e7) (w 0x21de27085710879 0x21e6263852b09bd 0x43a43dc47f10e1 0xe54271487d82fa))) (q (q (w 0x22060b8837290ff 0x12e230ec61d07a9 0x33c43748838832 0x22161fe84f090df) (w 0x10ea443c1f305b5 0x15c426f4889884a 0x22360bb83769117 0x20c31286430ba1)) (q (w 0x22460388256911f 0x20a449c28f06ed 0xa541bb45d38ba6 0x225e29384dc912b) (w 0x226615482a10121 0xb5444dc5750875 0x227e20c83c2913b 0x10ea450c56d0875)))))) (q (q (q (q (q (w 0x18c1e248a388fa 0x39406f8018914b 0x22a606a8114914f 0x1d9a455c34105bd) (w 0x20243a848ad90ea 0x22c62c48852915f 0x87a459c0cd05a5 0xc8416d48b5839e)) (q (w 0x188c1ea48b7857a 0x22e614c888c8c47 0x36444dc89b05a5 0x22f6269857e9177) (w 0x171245fc5a50ecd 0x11f42cc45c58c82 0x183a461c5271183 0x16c4002460f8c82))) (q (q (w 0x63c0a748c58c86 0x8bc0dc48c780da 0x77c11782509193 0x23361ca88769197) (w 0xb4a467c35f0b51 0x198404848d1908a 0x23562b482d291a7 0x127a46bc0d511a1)) (q (w 0x1f6224fc4a307b6 0x153c28144a3908a 0x10642b048d98406 0xf641ef849a91b7) (w 0x237e212844691bb 0x10e2470c52f0b31 0x23962cb88e38ada 0x2c2473c46f11c1)))) (q (q (q (w 0x207c2d4405d80ba 0x107c26148e9883e 0xd941b3809091d7 0xa8e15582a291db) (w 0x1b32155c7e30d25 0x23c616b88ef838e 0x242474c8e90985 0x127a1a9c35306a2)) (q (w 0x13b2479c191033a 0x112a276c1eb099e 0x10d427048f581fa 0x109421c44358ae2) (w 0x244150837e91ef 0x114c47448f9903e 0xc6c1a7837e91d3 0x100403684a091f7))) (q (q (w 0x1b40a248fd8162 0x24062c1872e91ff 0x240e1eb83dd0935 0x2072482c4690625) (w 0x11a4482814500de 0x24264178254920f 0x241c24d8401028a 0x242e48188dd093e)) (q (w 0x241c48583ff0935 0x20ea485c8dd093e 0x4e40728019103a 0x237424f890b01be) (w 0x24360e786fc9077 0x15b412c85190b25 0x50c44e843b0376 0x2082487c46f0182))))) (q (q (q (q (w 0x240c4858135030e 0x127a410c49f0666 0x11a40a2858f121e 0x1b405883f30936) (w 0xccc47982a900be 0x1ce202fc58f093e 0x163c481890b903e 0x244e1a786849223)) (q (w 0x244602f865d1221 0x175a48ac8090e41 0x23cc1bf45d78c76 0x244424f83330c77) (w 0x51248bc7230b1e 0xc541178243114e 0x24448a88a78246 0x163c48188dd093e))) (q (q (w 0x24248ac65d08de 0xa8448a48a7914e 0xccc488805f122e 0x163c39188f3093e) (w 0x6c202fc8e70dd6 0x11a424d83ff0f7e 0xaa4036890f028a 0x127c1998089032a)) (q (w 0x207c3a841b18b1e 0x2446404866108d3 0x1a3a48ac2a505ed 0x17e02f846f11ae) (w 0x245e22c88f311d5 0xf5e1eb83dd0941 0xf761a7879d0699 0x113a250c58f122e)))) (q (q (q (w 0x1d142344919876a 0x245c250846f1012 0x19bc1f044a18b1e 0x123c250866f8cd2) (w 0x11bc45744a1892a 0x163c1eb881f069a 0xfc077811a87af 0xf5c0078041000e)) (q (w 0x23cc16789170942 0x1ef401fc4590b1e 0xf5e2c7863a81df 0x128645d88090d61) (w 0x18ee33088e90e8d 0x3bc1eb831b0941 0x1f9201fc46f007e 0x15142af40ef8cd2))) (q (q (w 0x36416943d7882a 0xdec2d487388cd3 0x1bcc3f2403f807e 0x22ec355437b8dee) (w 0xfe237803f06f6 0x3b21bdc51109e5 0x1f940a28015001a 0xd3409183150486)) (q (w 0xa8419981990122 0x1cb43f244f38552 0xdec36046f78e4e 0xe442c985190a4e) (w 0x10ec21f81bb0ada 0x22ec34380d5113a 0x147429685be86f7 0x109c00285930b7a))))))) (q (q (q (q (q (q (w 0x7340df856d0852 0x1aa406a889d0876 0x1a1c32586b50d72 0x11bc37b88bb06f6) (w 0x239c391805f007e 0x174432185ec807f 0xdee2d6876680bf 0x163c48181b10699)) (q (w 0x6411782548b7f 0x49447e805707fe 0x1b424d814507e6 0x23742df883b120e) (w 0x127c199890f11e6 0x244c1bf40578b1e 0x163c479849f0666 0x6202bc72300ae))) (q (q (w 0x232c1ff886503d2 0x51417b849b024a 0x20840ca806d120e 0x243c46e82cf0b7e) (w 0x1d1e2c7849f0666 0x228c212844f0ce5 0x11433b864901aa 0x15c22e87470082)) (q (w 0x229a02bc03f0e46 0xccc48188dd0b7e 0x23cc15482a1093e 0xa9417b865d0b1e) (w 0x15e39182cf00ae 0x163c48181b108d1 0x202402b86610e46 0x17c04141b188de)))) (q (q (q (w 0x11a62a2855680bf 0xccc47981b106fd 0x16fe2c7849f0e46 0x1b40a0891106fd) (w 0x15b42c9851904b2 0x35444e843b0376 0xccc48185bf0d22 0x20242c7849f0e46)) (q (w 0x1d420a0c05708de 0x15140d888090b5a 0x1d043a484190abe 0x11bc01f880900ae) (w 0x208201fc141050a 0x16ba02bc195027e 0x5062af813f8a8a 0xeb442f41b18832))) (q (q (w 0x239c01f86ea893f 0x16fe21a8438807f 0x1abc3a3c0d911a1 0xfe01f846f0dee) (w 0x23f237bc34f0b59 0xca410c2590052 0xfcc41082410152 0x49424d801907f2)) (q (w 0x215c09a81390276 0xc4c4218905045e 0x240c46e835f0622 0x62054c3270586) (w 0x2a43b34139845e 0x2a62c7803f0cca 0xc9c09dc2c31085 0x208623788088937))))) (q (q (q (q (w 0xdfa054c0a90e76 0x163c199834900ae 0x20ee06a889c80af 0x215e46b88090d21) (w 0x215a42fc0d505a5 0x11bc02b885785d2 0xb7a02bc0a9007e 0x104453c2c30692)) (q (w 0x11bc02b88570086 0x1a8202bc0a9007e 0x4ea457c689039e 0xaa42c789030666) (w 0x198209dc46f10ae 0x1040218809114e 0x2a402b846f0276 0x23b43b34057807e))) (q (q (w 0x1d543ad87e48153 0xd543a8413b80ae 0x1ef423788090692 0x1f963a288d28cc3) (w 0xd54342879d06a5 0x13cc2d4875090af 0xaa442b82e9059e 0x113a077c0ef0cc2)) (q (w 0x16ac07744f381fe 0x208433082a910ae 0x15e01f80570276 0x19a2077c833007d) (w 0x1acc077873b0562 0xb7a077c83100ae 0x1a9a09dc0410086 0x100412a45ab91ae)))) (q (q (q (w 0x20042d5440187fe 0x3bc25082e908de 0x15e01f846f00ae 0x15c37787e30e05) (w 0x94201fc8e7007e 0x15e193814b0616 0x10e2077c47d1011 0x10bc05f430b8722)) (q (w 0xf8409180df01f6 0x8bc40e80910032 0x94c432806f045a 0x964036832704b2) (w 0x20bc12840bf864e 0xc4207dc3270296 0x1bc12684a1903a 0x37c0728138849b))) (q (q (w 0xc9c03688c704aa 0xc9c484814a8273 0x1bc12484a08b57 0xc9c05f81390b56) (w 0x6440e8846817f 0x4e619380df01ca 0xc0a2d5c0cb0b71 0x4e40a746618242)) (q (w 0x90c03784a08273 0x49418944a1864e 0x1bc00c881d1043 0xc9c1298259045e) (w 0x9c1fa80b0903b 0x49c09280ed07c2 0xc9c07d814f0296 0x936193824c81f7)))))) (q (q (q (q (q (w 0xb5205fc0bf0272 0x1c8a417c4df0ae6 0xfc05f88319066 0xc9c332875b0eaa) (w 0x1d1e2438746817f 0x2fe05f88338d66 0x1d6c193818f1085 0x1c8c41982c30cca)) (q (w 0x47418040bf817e 0xac416980c1028e 0x2a41a0873b00da 0x1c8c332875b007e) (w 0x2fc42bc73b0b12 0x6ac28b87c4914f 0xac42bb859505a2 0x13fc16f48d38b12))) (q (q (w 0x112c227857d09ff 0x1d743b180ff08aa 0x23762c185810ece 0x36c065843311a5) (w 0x121423a82b105a6 0x20243ac87530cc6 0x1c8c45388d391ba 0x2fc39d80ef0ebe)) (q (w 0x237640586b2914f 0x229e05f873b114e 0x76c2d886430be9 0x212446e45b1800a) (w 0x1cec45388dd81de 0x49407640bf817e 0x229e0a7814b005a 0x24402bc06d00ae)))) (q (q (q (w 0xd6e1ad835d064e 0xd6c473c7d10e75 0x19943ad803f059e 0x2fc34980d50e46) (w 0x35424388d086b7 0x207412680fa91d3 0xf84093830e81f7 0x3ec45380710492)) (q (w 0xd6c47382c3064e 0xfc16788e90d66 0x1c8c332875b0eaa 0x3ee05f869301aa) (w 0x3bc3af81970151 0x19943ad88310e76 0x23a435980fb0e46 0x210a054c0bf0d26))) (q (q (w 0x641fd8033014e 0x49c092813107c2 0x934128822f0626 0x1d5441d81bb103a) (w 0xb0c07d86650eb6 0x23a435980a9064e 0x29e39180bf0d26 0x210a054c57309bd)) (q (w 0x29c23e875f032e 0x19943ad82c3064e 0x23a435980fb0e46 0x35447380bf0d26) (w 0x1a4a053c0bf0d26 0x20c442b40bf90be 0x128409c40fb9066 0xfc193875501f6))))) (q (q (q (q (w 0xc4209cc665014e 0x126c0578405048a 0xb3c09c80ed005e 0xf84092814f0586) (w 0x29c250814b024e 0x1d6c01f83270cca 0x2be3aa872301f6 0x3bc3af88d3017d)) (q (w 0x1cec15880fb0e46 0x1cea057c833015e 0x19943ad88dd0936 0x29c05780ab0e46) (w 0x3ee0558272817f 0x35447380ab0935 0x19943ad80bf0d26 0x20cc05780a70e46))) (q (q (w 0x2be23e889c814f 0x12fa05fc47d11a1 0x30405f87310232 0xfc4858333118e) (w 0x11f42c940bf814e 0x4e608b80b08233 0x29c19980bf06fd 0x1cb205fc0a705d2)) (q (w 0x2fe05380bf05d2 0x15e19980570699 0xdfa122c23504a1 0xccc01f82cf00ae) (w 0x1202bc0bf014e 0x3543e842498b6a 0x1a3c139c721049b 0x15e39680bf00ae)))) (q (q (q (w 0xccc187c34906fd 0x9121adc057014e 0x2e4076800b005a 0xd4c036814b029e) (w 0x16da122c33306a2 0xd4615a82b3039a 0xb3c1ad824506fd 0x2fc0538333007e)) (q (w 0x201c3ce40bf80ae 0x29c02b80bf0826 0x29c47d873880af 0x142aa85de817f) (w 0xd4e2eb8082848b 0xed4452435b8bc6 0x15561da85008943 0x29c18d830f017d))) (q (q (w 0x3541748686817f 0x1d1c35886af0fa2 0x16d64508596861f 0xc3a27dc4c709f5) (w 0x15e0538057017e 0x29e2d683d70981 0xe2c1db40bf903e 0xede1c784d4861f)) (q (w 0x10c21ebc4130aa1 0x10c1054431871a 0x135620985528417 0x83a106c0430419) (w 0x104082420f8086 0x41e0208106820b 0xea2207c40f0841 0x104c13a43a98712)))))))) (q (q (q (q (q (q (q (w 0x3e601c80f884eb 0xeba20ec4070839 0xf41d843af807a 0xece01e83b28763) (w 0x14a028c03700a1 0xdc02a4053806e 0x108620584a480ab 0x1532252c40b094d)) (q (w 0xe041cf44a7881a 0x3de01c80f6873f 0x205a0ffc03b03fd 0xb0c41b454d857e) (w 0x13b628684ec8aa3 0xeaa2a9c38f0f95 0x104c13d43ab9006 0x175e1ef890684f7))) (q (q (w 0x122d9c4070b65 0x175404140058b7a 0x17462e880828b7b 0xf52041c5d90105) (w 0x190c2e843d58c42 0x172e32285ca8ba3 0x186a124c6450491 0x190430a45d58c8a)) (q (w 0x178632085e08bb3 0x17f22fbc6410bed 0x18d404145fd8c82 0xf5631a83d48107) (w 0x173a2e3c60b0b8d 0x182c2f245cf8c16 0x17ae30585ea8bcb 0x1812300c60b0c01)))) (q (q (q (w 0x182c00246058c16 0xe3e1c78018800b 0x621c4c3890031 0xe3400c43d987b2) (w 0xe2e1c58018871b 0x621efc3df0031 0x1bcc00c460b8ed6 0x186e36a80188c2b)) (q (w 0x62310c7810031 0x1adc00c46358eee 0x190e3b780188c83 0x62322c70d0031) (w 0x1c9c00c46b78eaa 0x1a5e34b80188dab 0x62379c77d0031 0x541f040198ee6))) (q (q (w 0x3600683e0802b 0xeba00bc01707c1 0xe0c1d843af8706 0xece1c183b28763) (w 0xec21d7c409075d 0x10241d943b18812 0xc3e208830e8767 0x182a1c5c0450715)) (q (w 0x195430a43e18cda 0x182e328861a8823 0x18d230ac6850c41 0x1934320461b8cf6) (w 0x18d633986428c43 0x1ada320c6590c89 0x197436a46438cca 0x193632486968c8b))))) (q (q (q (q (w 0x6232ac6810de5 0x1d1431d40198cee 0x175e19385d68c77 0x190a2d9c1570b65) (w 0x343ad822f002a 0x73c36046738eb6 0x48c18a46778d52 0x1b8234bc34d0122)) (q (w 0x132c2bb46b78a4e 0xa8415486968d83 0xd7c18846d58636 0xd7418a46f38586) (w 0xad42db435d8246 0xb241ef470d8566 0x14743f747278596 0x1b4c2dc4755851a))) (q (q (w 0xfec1d4476b8db2 0x15821fdc4ef09d6 0x1f6c1d9476f852a 0xa442b047738812) (w 0xe5e1cb843e8eef 0x18823bec1cb109d 0x1cfa3c0c017002a 0xdc23e5c017002a)) (q (w 0x10dc25c47db851e 0x13c20c886d0786 0x201e2bc84489007 0x10ac21680170719) (w 0x205e227844b008a 0x195240ec0eb029d 0xa641b84831857e 0x20de14885589067)))) (q (q (q (w 0x5c00a800d0c85 0x5400686409087 0x10a421d4857802e 0x229e253855c914b) (w 0x87a469c5a90e05 0x1940a748dd809e 0x1f2e00687ca91d3 0xe44479c3ad0779)) (q (w 0x14642a284e90a02 0x23ee26785610abe 0x16aa47ec4150981 0x15622d5c1bf039a) (w 0x11ec31149038a8a 0xe54270490788e2 0x32c06d87c49213 0x243e0fb88609217))) (q (q (w 0x2446067847f0875 0x5c00680150c89 0x5c435f472d8e5a 0x72c26f491382fa) (w 0x215e3898856922f 0x71c46e491b8a72 0x240e48185a6923b 0x247e01c80370221)) (q (w 0x1e02486c1c71219 0x1d6c4214781801a 0x7e407882de8eb7 0x4fe1a0813e9087) (w 0x23c490c0870559 0x108c08e846c811f 0x33c23f8911025e 0xe8428584e89247)))))) (q (q (q (q (q (w 0x109c238843a924b 0x146c26484de924f 0x24ae05c80ec9253 0x11a62d3851908d1) (w 0x3400b80150c15 0xe4401946db8db6 0x24be1cd85d4925b 0x10f2498c92909c6)) (q (w 0x924214857709b2 0x21da26cc1c103a2 0x24be26c8929125e 0xae421e839d0491) (w 0x24be4978575056e 0x70426584350aed 0x24ce0de821e886b 0x28221ac2b70869))) (q (q (w 0x286025829b0836 0x24d61c283870aed 0x10a4122c24501f1 0x5ec0504937884a) (w 0x5ee493892e8143 0x31406984350491 0x5e41ba417b82f6 0xd0c1b84939852e)) (q (w 0x3e408842898512 0x178c1cf80010092 0x247c2e883530c1a 0x24ee1a283728003) (w 0x24f61c283810879 0xfa621d83e90879 0x24fe20b847b0965 0x25060fd81ab0431)))) (q (q (q (w 0x250e0248025043d 0x3e24a2c26b0abd 0x12da4a3c4250852 0xdd24a4c4070816) (w 0x136c10c494b8686 0xa2c2af856104d6 0xe341c7857e929b 0x254614c8374929f)) (q (w 0x14da4a9c60f073d 0x157c2d984db0472 0x118425383030ab2 0x18dc31e848b07a6) (w 0xd0c2e880830c56 0x15242dd45378532 0x16ce245862d06a6 0x21d40b8853706e1))) (q (q (w 0x160421d843d07d2 0xa642b485630ace 0xa241a94537923e 0x1aaa245c48b0c5a) (w 0x168c315c33b067a 0x10742b085190a56 0x18b6312860d073e 0xc0c27b82390ab1)) (q (w 0x7fc0ee82b90aee 0x237410e81a50492 0x17fc316804f072a 0x174404185d30bea) (w 0x250c0b882cf0686 0x163423083710532 0x24f421d843d0916 0x218a11cc1710532))))) (q (q (q (q (w 0xd4c31685e3128e 0x21d40b8891f0ba2 0x10fc14482991286 0x5c411c84270916) (w 0x8e629b891f10ea 0x25441a1835b128d 0x8621adc91f021e 0x12412481a7035a)) (q (w 0x48407c83030222 0x174c1a985e70bc6 0x6b60b8891f0686 0xf8e1f283e3087d) (w 0x6b41b8448b8ac2 0x15b4212842906b6 0x8e41e583e90aea 0x25420d6c299127a))) (q (q (w 0x157a11cc34502d6 0x6b41adc407081a 0xbe20d6c2990472 0x1aca29bc2db0576) (w 0x44a2f3c331067a 0xdd2316c039006e 0x187231bc21f021a 0x9242db85d30a92)) (q (w 0x38c075864c8a93 0x86400d821c928f 0x78c43280168037 0x12c0bc811492ab) (w 0x25660ad810e92af 0x256e07180eb0e7d 0x18724aec1c109bd 0x71c376495f8e1a)))) (q (q (q (w 0x20ba4b0c33510b2 0x146429d874b039e 0x258e4898376905f 0x259614882990ddd) (w 0xcc42548963117d 0x255c0d648bf867a 0x6b4260875e835b 0x156420a8545117e)) (q (w 0xcec28c89650ac2 0x6b62cf859b0662 0x1c5a45fc3410b4d 0xa64126856111fa) (w 0x5f41bb49638a32 0x93438449678532 0x72c445891092d3 0x222e38c86e90d5a))) (q (q (w 0x222c0b989231235 0xcd419b824d0d5a 0x259c2cd851912d2 0xa4447e85609117) (w 0x258c38483350dd2 0x166c12687170a32 0x6b42cf888b11fb 0x167c4b385e6835b)) (q (w 0xcdc4b387089117 0x222e44586ad0b3e 0x174c10f81bd0491 0xa241bb8179021a) (w 0x192c35a86b90472 0xcf42f3862b12ca 0x18ae2cf83310676 0x222c31588fd0b3d))))))) (q (q (q (q (q (q (w 0x35406780c501a6 0x16a43cd41ad835a 0x160c222462b8682 0x222e22984be888b) (w 0x5be025816f0229 0x1cec4b287e70d61 0x23f6198833b067a 0xe44417855309e1)) (q (w 0x219c3a586ed0e92 0x6ec0e781c712ce 0xb4c42c873b0aea 0x23f438380d512c2) (w 0x6b60d687450b3e 0x1a4c34587eb0fb5 0xb422a9c3310676 0x154c34682b1115e))) (q (q (w 0x22fc3ed455389ae 0x1a342a283310d26 0x1a2c14887e10ab2 0x1a842cd85190a76) (w 0x1a44353859f0aa6 0x73c3e641ad835a 0x20be0b888948aa7 0x5c00680150ca9)) (q (w 0x22942a448af8f32 0x15642b083e30b66 0x24c413585d287c7 0x10744a245498ab2) (w 0x14a42ea86270ba6 0x223c20e45498a92 0x16ce2ac856104d6 0x15dc447c2b90b6d)))) (q (q (q (w 0x129c2c084f703fa 0x9ac04185bd0c7a 0xae408f80b683fb 0xdd431b85b70216) (w 0x18942e8834303f6 0x7f42af841d0c52 0x86410f80490096 0xf4c1e5829911ba)) (q (w 0x248409540b78b1a 0x2194448814b04de 0x31421e410b80e2 0x136c31180050852) (w 0xc121bac5290a36 0xae408f834304ce 0x18a431285b70ba2 0xf2c027804b083a))) (q (q (w 0x109c05b411f8b1a 0xf8a15cc54904cf 0xe444a184f10a32 0x117c2bf8423087a) (w 0x22bc29e810a860b 0x68c15f84d1060a 0xb8439b410b8caa 0x13de31c84a6860b)) (q (w 0x24a449885290ba9 0x34c21a85b68a93 0x16f42e9892f018a 0x213c49484a68c4b) (w 0xa4429581cb0ab2 0x8fc0e480668c6f 0xf3428f8227047a 0x14c424543cd8522))))) (q (q (q (q (w 0x218c421821c8917 0x10f40e4839f009e 0x122c3118427016e 0x176c3ed834112ce) (w 0x20c31e86370c1a 0x8e42e885c9079a 0x1f9c1bb81790512 0x6ec10f41c98522)) (q (w 0xf36060810d0a6e 0xe6c2e9817b0b65 0x9ac02585650ad6 0x86410f84df09c6) (w 0x14ac0e5855911ba 0x223c26c417b8522 0x7fc10e448b8382 0x16341cd862289b3))) (q (q (w 0x70421a84e10b16 0x176c2de85b70996 0x18de0be894a886b 0xdac49c88ab05f1) (w 0x87c0d2821c9087 0xca447c5b710cb 0x195407588ab80de 0xb7c07c82070166)) (q (w 0xd0402385e30376 0x174c000854901e2 0x21f44a8811506a6 0x5f44018637124e) (w 0xa643f386c50472 0x1ed41f4858312ae 0x159c21e83910b02 0x1c7415d81c90e02)))) (q (q (q (w 0x1dec3cb8737049a 0x7f410e40018cfe 0x15843c48515009e 0x12fc20a84530abe) (w 0x250c00087ad0982 0x159c2c1843d0f4a 0x1e5c3bd867f0ac6 0x64ab82990472)) (q (w 0x259c312848b04cd 0x255c11c85d30b7a 0x16341f4862283fb 0x2da133c56d0b16) (w 0x18940fe842703a2 0x255c11c85db04ce 0xdd41f140b792ce 0x16cc08f821c83fb))) (q (q (w 0x10f44a684db0ab2 0x7040fe83cb084e 0xae410c411f8532 0x1f9c11c811f1252) (w 0x10f208fc9570532 0x23741ca81c1126e 0xa6411c811f10c6 0x1240e8821e823f)) (q (w 0x259c14c80b7023e 0x1cdc15d81c8816f 0x1c743cb877b0cfe 0x38c085411f849a) (w 0x1c040f9853701d6 0x259c05b87b1023e 0x1e5c3bd867f0002 0x8e4126871d06d6)))))) (q (q (q (q (q (w 0x1d3c14c87e70d8a 0x103a000c6a512ae 0x1eb426084bf08a6 0x1c04038806d12ce) (w 0x1e5c3bd867f02f6 0xa643f386c50472 0x225205bc5830f4a 0x7cc10f8701021a)) (q (w 0xdac35285370376 0x10d2085c0c10532 0x31414c80a10c6e 0x58c05340a181a6) (w 0x1cdc15d8842814f 0x87408981f901e2 0x96c21a804b02f2 0x1dec33f80a70122))) (q (q (w 0xa6434087990f2e 0x1ee435280d3018a 0x1c0403680a10f5a 0x42c3d8817b016e) (w 0x3040a4814f00ca 0x1e5c3bd867f0002 0x1b1411c824d0e3a 0x1a943a782990fce)) (q (w 0x43449985b68003 0x16f408f80c501a6 0xa241bb870102f2 0x1f9c36280010672) (w 0x1dec33f82390532 0x1d3c126871d0f2e 0xfbc03340018d4a 0x13c2032c23d0476)))) (q (q (q (w 0x5e42de40a189a2 0x60d68000814f 0x1d9205bc24d0e39 0x2de35280b7060a) (w 0x2da085c0490c3d 0x60d6874f0002 0x1aa205bc54709f1 0xcec19e86c9105e)) (q (w 0x44e12686cb0b3e 0x1a243f9824d0d95 0x1a2437281130da2 0x47e215857e8227) (w 0x600081130d9d 0x14dc27880c10fa9 0x247c49e87ee8227 0x16f42fb81dc82f7))) (q (q (w 0x87410f803b034a 0xd6c0bd80d3021a 0x14bc296851d08ea 0x5e414485950b2e) (w 0x1624429823906ee 0x142c275417b8532 0x132c4ae41a5899e 0x101c2068556835b)) (q (w 0x7264a1839e8383 0x2404398888b0e51 0xe141c0843883fb 0x1bc16086448473) (w 0x1abc0f9814f05b6 0x188c00281a30dd6 0x102c25942678182 0x14b42c942b9880e))))) (q (q (q (q (w 0x4344324375890a 0x44c211857e87c7 0xc021f4c2bf09a2 0x10a407c815b02b2) (w 0xe7c21e87fd0aea 0x188c30c85e50c1a 0x1aaa0acc049127a 0xefa0adc32f065a)) (q (w 0x5e41bb43ef809e 0x14da245c297086b 0x109c21c458b83e6 0x178e17087388b67) (w 0x1796126817b0e11 0x174c2fbc1bf0491 0x13444a382da8c3f 0x74443b46258af6))) (q (q (w 0x9b43f74637873a 0x161c242816b0cab 0x16641bb83710b0a 0x140a3ccc48b0b2a) (w 0x18723dac4d3040e 0x12142ca87e78a3a 0x7342b7870d08ea 0x1ff616b885f11a2)) (q (w 0x190a401c7c10001 0x14dc07180eb07d2 0x146424386b30672 0x1bbc293876103e6) (w 0x165c167817b0a5e 0x10a4330417b8b12 0x132c2db43e98aea 0x21b40ac46618c3a)))) (q (q (q (w 0x200a0acc115021e 0x1eca0bdc00102f6 0x1b43c9867b11f2 0xafc3224793829e) (w 0xb8416d88038582 0x53c037879303e6 0xb84357479382a2 0xb8439247938f26)) (q (w 0x99a421c7ef105f 0x3043c986fd05c2 0x218c0aa886c84cf 0x1e4e26484dc8dfb) (w 0x18340c186fd073d 0x175430c81590bde 0xb8439546fd927a 0x60c0aa811090c7))) (q (q (w 0x17bc0ac86fd0092 0xc02024c93d0baa 0x15d40ab815382a6 0x1242f7843d0306) (w 0x12649e85d502b2 0x7741f489430879 0xa6c432821f0452 0x17a403b80750096)) (q (w 0x16ec02486030bf2 0x11f423a886307aa 0xdac1678589090e 0x14b429785270a3a) (w 0x7cc2784049927a 0x1624024859682b3 0xb841f781fc8093 0x60e2c185810766))))))))) (q (q (q (q (q (q (q (q (w 0x210c2bb828b1281 0x18742db8267056e 0x86a0adc15b105e 0xdc01d800303ba) (w 0x184c2fc818302b6 0x20bc16785d507aa 0x12c14d888e8007 0x218c30e800300e6)) (q (w 0x11f423a84370866 0x31429685270a3a 0x14bc067882f01a6 0xe40485890092) (w 0x12613582630431 0x40bd80030f81 0x219411483e88007 0xce431280950226))) (q (q (w 0x7cc2f586050bb6 0x1a84311868b068a 0x1474297837706e2 0x1a542c4829910a6) (w 0x1a4c144869b0c8e 0xdca039c5190d0e 0x1652089c34502a6 0x121423a880b00e6)) (q (w 0x2fa039c5890b2e 0x12d205fc2850552 0x1a3a0a9c15502ba 0x4001807305c2) (w 0x1ce0ee82188007 0xbdc1aa80bf0f79 0x165429786e90e3e 0x202c35687130cb2)))) (q (q (q (w 0x16242cb847d0e2e 0x400185e5049a 0x12142db87e6817f 0x32c06d81bf08ea) (w 0x1f4416888090b2a 0x191c34d868d0562 0x162400180bf0d2a 0x6b43e340038002)) (q (w 0x5562648916817f 0x9a40d1801b00e5 0x5ac2c587ef12b6 0x214c1bb83710e96) (w 0x147430c85f50532 0x1d0c39e865f046e 0x165439d848b059e 0x121c358848508ea))) (q (q (w 0xc00086910b2e 0x56e214843c80e7 0x5ee0de81c9000a 0x9a410e8219009e) (w 0x5ac30687ef079a 0xdc408586190c46 0xa3c292853306ee 0x1cf432f80730dda)) (q (w 0x165439d848b0e86 0x1a442cb848508ea 0x5ea039c0030002 0x87410c804f021a) (w 0x5ac30687ef04d2 0xdc408586190c46 0xa3c292853306ee 0x1ac403983390dda))))) (q (q (q (q (w 0x16542438475090a 0x1cf432f80010b2e 0x1a4439d848b0e86 0x1e642ac40738006) (w 0x99411f417b8532 0x42c0b580670fde 0x1bb4147837706e2 0x1cf432f817a8217)) (q (w 0x4348873b0e86 0x149c3a5417b8006 0x164421d80c10b16 0x4039856d02f6) (w 0xf8c1bb41838006 0x60c0dec6ed051e 0x8c0628623000a 0x1644472843b07d6))) (q (q (w 0x1d0c39e865f02f6 0x15b4001873b0d22 0x403985870b0a 0xce42e4810a82f7) (w 0x121c24286b10c32 0x1d0c39e865f0b32 0xce40de410b8916 0x31431186b1000a)) (q (w 0x10ec1f58023019e 0x5ec085859111ca 0x1cc2b685850b0e 0x1cf432f80010e76) (w 0x1ce00186910e86 0x1f72085c2e10e41 0x42c039417b8552 0x197c3fe40738006)))) (q (q (q (w 0x1c1c06a87430e7a 0x4001869100e6 0x1ce23e85968007 0x42e21782c10afd) (w 0x156420d84170a95 0x38c16d41838ac2 0x3ac32241bd8672 0x15c421c41c98d5e)) (q (w 0x9fc10541dd89ba 0x1ac20fec5050a02 0x3cc2dc4229865e 0x148c0aa40f381ea) (w 0x5560e6861e81eb 0x2082131c1b50461 0xb2442342678596 0x9fe0eb82d484d7))) (q (q (w 0x1cda131c27704c5 0x1412145c7210b12 0x1d143e5429b899e 0xf360b9810e856f) (w 0x16a42d2828109a9 0x124424c87ca87c7 0x9b442a43e98e8a 0x122e1ff859e87df)) (q (w 0x157a291c52b0ab1 0x11ec485454b8832 0x1094221458b88e2 0x1646257855e8887) (w 0x165a2e4c419096d 0x35445145e588de 0xd4416945eb884a 0x16142ca435185ae)))))) (q (q (q (q (q (w 0xa343aa87ef0bf3 0x17e628e85f88c07 0x235a302c1cf0431 0x2a4168461f88fa) (w 0x1c3406182d28c4b 0x1bf62e985bd0492 0xb5c16880d10e19 0x1c4e2b584dc81a3)) (q (w 0x1d1614b817f06ed 0x18723ccc52709c5 0x165c2ca83ed08e6 0x1f1e2c385968f7b) (w 0x15bc2ca447388e6 0x16b41a083708f97 0x11f425a47dd8a8a 0xafc160873e8ffb))) (q (q (w 0x4140b285a88e7f 0x2086224844f085a 0x1d52210c62f0841 0xb423aac29d0a5a) (w 0x14942ca482f838a 0x25425b45258b0a 0xed427944b78132 0x1c4e389859489e7)) (q (w 0x210e0ca81870121 0x922423c0d910e5 0x16da431c2d3018e 0x31c169486d838a) (w 0x75c3868862818f 0x15cc3e94863838a 0x3641ca884a8ae7 0x17f62fe85bc90fb)))) (q (q (q (w 0x16f243ec87d0e81 0x12e425a809f02be 0x25c42a409f84c2 0x223e14e83769117) (w 0x11fc45d48bf82ea 0x235606c88d491af 0x1b3c46ec1cf05ad 0xddc04b805491f3)) (q (w 0xbac3488171022a 0x1b3c39082490b86 0x73c0e281d7056a 0x197c39e82d705a6) (w 0x15606c887d0772 0x12fa31dc63b0ea1 0x116402a873b033a 0x364444863a8cbf))) (q (q (w 0x1cec0ce865f08de 0x36444e463b80aa 0x1d2432fc47f039e 0x364466463b8c76) (w 0x1b3c31d8741039e 0x1a4406688f88c77 0x1f2c168463b8c76 0x1f2e0ea85330e83)) (q (w 0x1c8223cc4790f8d 0x18ec02a873b05ce 0x18ee264866080ab 0x15c621e857109b9) (w 0x1652330c1d50c49 0x164a3e3c5850a42 0x364444487d9142 0x19bc166894e91f3))))) (q (q (q (q (w 0x1baa166c015001a 0x5c16648fd91de 0x100e2018884859b 0x9e613c827d0371) (w 0x9f6451856d00e5 0x141e28783b50a0d 0x20e235dc6bb0f01 0xe2c2824781857a)) (q (w 0x78626781ef03c2 0x16e2162c2c50715 0xdb417f81a704ba 0x149c427425d82fe) (w 0x20e63f186c68b73 0x1572442c5450ab9 0x1a40a2490b8a32 0x246e19f86ee80d3))) (q (q (w 0xea2490c33b0b39 0x4940a64923805e 0x33c43d492f864e 0x21e60ea887890f7) (w 0xef2187c045061d 0x143414d49318722 0x1572499c2050537 0x4a204dc09d0136)) (q (w 0xc4c0588405026a 0xa412382410496 0x2603580090062 0x1e7400b80150c29) (w 0xe640eb84e08053 0x188c1d780b68063 0x109c21480050c2e 0x1e740068028816f)))) (q (q (q (w 0xd0c0bf85bc8053 0x1852123c37106ee 0x53c0a4806f024a 0xaf439f424b864e) (w 0x157601e87728733 0x24920bdc33302f5 0xb040de473f899e 0x1dce15888b2837b)) (q (w 0x1daa0f0c50d03c1 0xc7434b476b8c9e 0x22ce01c89368d2f 0x3ca492c33912a9) (w 0x252404f40f38072 0x60e1ad8182813f 0x22ca301c29d0c05 0x22426a48b3870a))) (q (q (w 0x15e62bc84e8926f 0xc4a49cc12708d9 0x77c4644941864e 0x602464c2c909a6) (w 0x115425f405f80be 0x25162e386169287 0x251e0e681bf0b6d 0x23d2240c4810b31)) (q (w 0x49c18948f5885a 0x253611682509297 0xb6a4aac06f04b1 0xe542b8495783ce) (w 0x256e1a583148ae3 0x1ce44aec34f0621 0x258e2fd81fe92c3 0x20b24b4c0c51149))))))) (q (q (q (q (q (q (w 0x20b619381270e4e 0x1c324b5c33f0fe9 0x122c2ce40d781ae 0x25b6193826a8917) (w 0x5a4b7c53d002d 0x20b400b49718a7e 0x5a4b9c0110016 0x44005882d00e2)) (q (w 0x25de14c86de92eb 0x95a4bcc2990d95 0x1ce24bdc1e512de 0x20cc3b3497d8692) (w 0x20cc391497f8dce 0x260e1af87049303 0x4446582a71055 0x232610088c89057))) (q (q (w 0x26163dc86f30e6d 0x9224c3c6270839 0x5a4c4c2390196 0x44005882d0932) (w 0x8bc4c283270b42 0xd04135498b864e 0xc9c1178984931b 0x263e1ff814a930b)) (q (w 0x20b44c589711309 0x26024c2c00b0022 0x262e18889818682 0x4c21882c91179) (w 0x22f6008800b105a 0x44421834b04d5 0x4e41a6434b864e 0xc9c4b0413986fe)))) (q (q (q (w 0x53a4b0c2c9045e 0xba400b80ed0802 0x9440f1834b12c2 0x20b419380130daa) (w 0x25d411780110016 0xed413d85088697 0x134c10386f3117a 0x81e193822f0592)) (q (w 0x81c289827b0f69 0x2c416897512f6 0xc9c37988c90022 0x1b34103c2c9045e) (w 0x12427b427b9192 0x13de2ac82491252 0xd2c103898b04f5 0x81e1648327045e))) (q (q (w 0x9440dc82710559 0x7441ce879884e3 0x83c37986e684f7 0x8bc16481b904f2) (w 0x83c0dd85b8841f 0x9aa107c6e10dc6 0x83a13cc3271302 0x8bc46582510366)) (q (w 0x83e13c86cc8367 0x20ac12b8123131d 0x6cc07d820f03be 0x25d44bd827912da) (w 0x44005882d045e 0x6ce4b98985064e 0x2c40a7811701d9 0x4c14186971086))))) (q (q (q (q (w 0x9541fa84010016 0x9440f181af12e6 0xc9c4ba80110daa 0x4e40764117845e) (w 0x45c1a68195029e 0x10041fa81e307ae 0x1b544ae825504a2 0x25d416480130366)) (q (w 0xc9c008800b045e 0xd2408b40ed92e6 0x20ac37983d712fe 0x25d411780ed06ba) (w 0x35435040ed864e 0xc9c4c680ec822f 0x1e7209cc20701db 0x5a0d7c4130b4a))) (q (q (w 0x86a0d9c4990922 0x7a44aa41df84be 0x11f41ca88e4840f 0x86e0f988b6841f) (w 0x97e386882f0b6d 0x52213cc1c705ad 0x6d4105428388de 0x82e4a3861c836b)) (q (w 0xb5a156c5fd03fd 0x14bc2ca40d781ae 0x14b424485988693 0xd360df87c48697) (w 0x16621aec06f0299 0x14b424043d78a5a 0x165c23086028827 0x118618083710226)))) (q (q (q (w 0x15a09bc13704ad 0x4142284481854a 0x12260bf888e88a3 0x167a289c3290b39) (w 0x14ec37c4325864a 0x158c42945b98f42 0x1a5e29589168bfb 0x1e6601584030751)) (q (w 0x1e76247842b1271 0x1ed62b481cf05a9 0x944200802d029d 0x12443ad440180e2) (w 0x6bc048482b8d66 0x126e0d7849a8123 0x62a40dc1af1035 0x6bc40f418b835e))) (q (q (w 0x20b60d78834903f 0x3ea417c1af11d9 0x6bc00b40fb835e 0x1b560d786d4802f) (w 0x226240bc1af102d 0x6bc00a4835835e 0x360d7800c802b 0x210a44cc1af1249)) (q (w 0x6bc1664843835e 0x22f60d7896e859b 0xa8a464c1af12e1 0x6bc07642a3835e) (w 0x4e60d7813881db 0xdca0d7c1af0365 0x1464275409f813e 0x232e006894e8367)))))) (q (q (q (q (q (w 0x157a31ac0170c69 0x1fac1b747dd8fba 0x23b619f87f686df 0x16a42d28937105d) (w 0x15a442f4925808a 0x6ce0dd81b2926f 0x1f4a4aac4910db5 0x1f8c398495d8ad2)) (q (w 0x25b616782fa92c3 0x25523d0c7d30f41 0x255636487f50932 0x87401d82690559) (w 0x25c629c859a92df 0xb424b9c7d10e91 0x5c00c46778cee 0x18d24bac015001a))) (q (q (w 0x25c231ac00d002a 0x35416a49718926 0x20861da882092f7 0xb124bfc3b30779) (w 0xcac18942c5858e 0xd7c16182de858f 0xb440d985949303 0x133c0d9c5630ad2)) (q (w 0x160c3d149858a1a 0x126439647a38b02 0x201c282498b8922 0x201e229850f076a) (w 0x1ce2410c4531041 0x231c24d498d85ce 0x264606f8642931f 0x1cda484c5651211)))) (q (q (q (w 0x264e39985fd8bfa 0x9722a5c2990a95 0x73c484425d82da 0x8406585f69213) (w 0x17de2b482d305a2 0x253a09fc13f0abd 0xc9c4c7499581ca 0x265e2b482d0931f)) (q (w 0x158c2fc83750c39 0x221620a888486eb 0x91a4ccc18b11d5 0xa2408985d3052e) (w 0x113a4cdc5630ad2 0x249607f8455124a 0xb324cec56300e5 0x175c49c499f8916))) (q (q (w 0x5400b861a8baf 0x63c0484939801a 0x268e00a864c9343 0x26962cb847506e9) (w 0x22aa408c1eb1021 0x1f8c34748ab81ca 0x26a60fa84f0934f 0x142c1da83a10789)) (q (w 0x1b1c4768702878b 0x15a416980d90fb2 0x32c4a389a49357 0x1ee44d2c99705a6) (w 0x1a0c2b185691356 0x22d24d5c79b0efe 0x1ed4060811b008e 0x160c3d3873901fe))))) (q (q (q (q (w 0x26ac3d989370d4e 0x1c0a3dac7670532 0x26ae2b488ed0fb2 0x1eca4d6c99d0f71) (w 0x1b1c4d689ab1212 0x11543c587af111a 0x1b9c14c87b508ae 0x160c3d3873905d6)) (q (w 0x1e9e3b389370d4e 0x1e9a3dac2eb0dcd 0x24dc353873905d2 0x1e9c0b388ac8f4f) (w 0x1ce449b86a705d2 0x24dc39c86a70f6a 0x12242fb85d28f4f 0x158c2b481130512))) (q (q (w 0x27402683c08f6b 0x184c2f783b30302 0x8444b648ad82ae 0x6942a5878492db) (w 0x21540dd85b904da 0x20cc16887b50fb2 0x15a443a816d02fe 0x1db43c6867109ae)) (q (w 0x26743d245b98b06 0x160c3ae879f0b72 0xab601d82ac8b73 0x20cc1ad886512dd) (w 0x5fc060811b008e 0x21d4169816702da 0x3fc2c085690532 0x87413489628f3f)))) (q (q (q (w 0x11c41985f710ca 0xb4c0b380c10236 0x16042b4829910ea 0x3fc3cf87710cea) (w 0x1fd24b1c5b912da 0xc2a4b7c6eb1316 0xcfc3fa84f108de 0xb440dd88fd0a76)) (q (w 0x15a416980d90d5e 0xc2e26782110ace 0xc2c47ec99d0e6d 0x15824b1c9630e62) (w 0x262e28c853b12ca 0x46c2278047093d 0x10ec44180c102ce 0x10644c585a308de))) (q (q (w 0x11e39180ff0ace 0x36435987d91235 0x1d5c023856905a6 0x1d7c4b6872309e6) (w 0x1d92023c5b912c6 0x258c3af804700e6 0x126400640478ac6 0x246e4c78127093f)) (q (w 0x160c4b1c5690f41 0x1f4c39949ab808e 0x1e7c4ae87a88fa7 0x26b609180908f3f) (w 0x25b42b4879f0fa5 0x1d823cfc9ab008e 0x11e023879f12ba 0x1fdc19f88d50d79)))))))) (q (q (q (q (q (q (q (w 0x160c4cb81c70df2 0x205a35ec58312c6 0x62c4a18493001a 0x112c227842b008a) (w 0x1234249872c8df3 0x10407f818b1286 0x1af42d2854f0df2 0x1af6023896d0f4e)) (q (w 0x1db43c686711349 0x1e942c185630ad2 0xd942d7479f8b06 0xd0441945af8a9e) (w 0x113c2be84ff0f4b 0x1e9c3cf80ff0896 0x1af410882cf05ea 0x2940a346bd92da))) (q (q (w 0xb4c25e86b30182 0x1be43b2803f0cd2 0xd9c1af882f0256 0x1142d784ff0316) (w 0x112c227857d0856 0x1d7439188f501fe 0x15a44b680470d7a 0x1e82023c7a70b06)) (q (w 0x51e2c185690b72 0x36441985f71159 0x11643c2887505a6 0x19c43b681470952) (w 0x24dc2b4875d0d3a 0x51e02385830b02 0x1a2c29d81a508b9 0x15a416887d90376)))) (q (q (q (w 0xef225ec047126e 0x13c413683910aba 0x14c134821c8abb 0x231412485c10ba6) (w 0x15722d7c66b0ed2 0x16bc20c854b1316 0x157614c835b0912 0xecc0c083911099)) (q (w 0x14ec30985ef09e2 0x19d437d87870bee 0x364065855d0ee2 0x24dc43a883302ae) (w 0x1f6416985830b02 0xb440df81cd0376 0x11c25e84570ad2 0x186a25ec4cf028e))) (q (q (w 0xc4c133813b1236 0x1d2c1af82c304d6 0x19dc4a3833f1336 0x1ea406c80cb0bee) (w 0x24343c886790eea 0xb4c06082d1039e 0x1e9c108856912da 0x2424394455d897a)) (q (w 0x25b42ae84570e66 0x12f60a38047097a 0x152c2fc816d0ca9 0x157643a88330912) (w 0x1e243da83ef0a95 0x26741ad877b0cfe 0x21d40b6817f1066 0x25b40a384570532))))) (q (q (q (q (w 0x1eb21f7c047097a 0x1e3c3b88675134a 0x12f42b1856907de 0x124424c875a87df) (w 0x24c427844bd8d66 0x184c20c853b0766 0x1f642fb81bb0dde 0x16042b484cf05a2)) (q (w 0x1d7c33187530b06 0x24dc34984570eae 0x16be1f78147008e 0x1d5c2d789090ec1) (w 0x11c49b869308ae 0x1d922d7c3ef028e 0xfbc3af85af133a 0x1a4c3d285a887df))) (q (q (w 0x11c0a383ef08aa 0x268a023c7a7126e 0x11a0a3c00d002e 0x1f4a1f7c7a70fc6) (w 0xc2e2b483ef0616 0x16be352899d0d3d 0x11a2dcc9370616 0x1cc22dcc5b905d2)) (q (w 0x16e618585b911fa 0x12fa2f7c48d0e59 0x1cdc22a819d007e 0xdac49b89010d1e) (w 0xfbc18580470b72 0xecc4a28050808f 0x23ea185c3bd0786 0x1a643458419052a)))) (q (q (q (w 0x133c286885d1022 0x16c15382228767 0x404081864d0122 0x15ec269813b05be) (w 0x141c287854f0a0a 0x227a080c205076a 0x1440808699072a 0x71434588c50b82)) (q (w 0x122416881bb03aa 0x1a8416980db0196 0x1a543d385690766 0x1a7c2c1869d0c8e) (w 0x24dc0238689040a 0xdcc12e82d08203 0xb4c06d80cb06e2 0x1a44081c5630ad2))) (q (q (w 0x1e9c080834106be 0x1a7c32386950d36 0x1e9c49b82ab126e 0x97617586dc8203) (w 0xece0808583008e 0x13c21e1c45709e5 0xc2c0dd839108d2 0xb4c06d848905a2)) (q (w 0x133c1e186d70832 0x160c2c089370ad2 0xfbe02387a705d6 0xc2e24483950615) (w 0xf0c36b84190062 0x1b4436f83ef0dc2 0x160449b856505d6 0x4041d980470b06)))))) (q (q (q (q (q (w 0x1b4c36c81028767 0xd7c36780470c9e 0x1b7c02383410f4e 0xbac1d980470da2) (w 0x4063d387e30202 0xf1c1f888510e59 0xed4031850f0942 0x16a43d3410388ae)) (q (w 0x20443dd86ea8767 0xc2a1e3c4cf0a1a 0x24dc2c185810832 0x1cca018c5650062) (w 0xecc0188341078e 0x1a3c08187290e62 0x240402386cd126e 0xbcc39140318202))) (q (q (w 0x1a3c02386cd0062 0x1a72018c101126e 0x11c2c1893704ba 0xefc42680508203) (w 0x1b944ce86de8207 0x16ba12ec031008e 0x9741758031126e 0x1b344c2873684bb)) (q (w 0xc2e12e8031008e 0xc612e80310bf9 0x974018830b0e65 0x1f340d3876a8063) (w 0xdc4146811305fe 0x24c16980db0196 0xd7c41786d10d9e 0x15f427f834106aa)))) (q (q (q (w 0x1154227844b008a 0x15a434486dd01fe 0x1e9c2c189370ac6 0x47a12ec031008e) (w 0x16a44b8814705ba 0x171402842ff899e 0x11d41df884d06ea 0xb4c06d8597086e)) (q (w 0xa6c1d682ff0d4a 0x1a6c02385630ad2 0x1e9c40386990d2a 0x97410280310202) (w 0x59c1414051926e 0x10e4343833f023a 0x364345830106e6 0x1f3416981d50182))) (q (q (w 0xd041af83950d22 0x159c2b185690b52 0x4043d388070d32 0x24dc12e82050062) (w 0x40442986a48203 0x1a4c2b180510d42 0xbac3d387e3126e 0x17bc4a1405184ba)) (q (w 0x6cc39b410192e2 0x143446c818b0202 0x1b34018865d099e 0x240449b868f008e) (w 0x250a023c0510f4e 0x3640c586af092e 0x264c2d282d30a9e 0xc432e8569008e))))) (q (q (q (q (w 0x1e9c48089370d1e 0x224106403180a2 0x71c37f80ed0936 0x260409d81f90432) (w 0x1ed43a6835f0586 0x19f4435888d0d86 0x1a8c07f87950ef2 0xa643d18735126e)) (q (w 0x1d8c01885810dc6 0x1cd417585810062 0x160401889370d46 0x160439a886b0fc6) (w 0x266441740478062 0x1142d285a90502 0x11607f8455089e 0x1cd402389250f55))) (q (q (w 0xc43d1886b0d46 0x232a018c9370b02 0x5142488499024a 0x1b40c78139118e) (w 0x11c06f8994808f 0x11e16181390936 0x1461ca85bf10e1 0x233426484cb0b15)) (q (w 0xe540e784e100a2 0x167420c898a8113 0x161c1c9855c81db 0x1ee4039847d11ca) (w 0x2243d980ed0203 0x1dfc3cd86e70f16 0x1d42076c71f0d06 0x1c7c37387030fc2)))) (q (q (q (w 0x1e2a09dc33f0656 0x1dfc3cd86e70202 0x3b6076813b0d06 0x3b437388b90d8d) (w 0x35e06b82d081db 0xe401e88df0ce1 0x170402982168203 0x215406d88c504d2)) (q (w 0xdc416b82b3056a 0x1f8414781c70fb2 0xcfc34280468277 0xa242d587d0808f) (w 0x1c0c02387510f9a 0x4240b6817f0276 0x1e6c3bf86830772 0x11e07686e710ea))) (q (q (w 0x32c1f5820b05a1 0x21142cc85850b0e 0x11f403988d111ca 0x1dfc3cd86e70f72) (w 0x1b1a023c0470d06 0x11e38f804711ae 0x31a076c3290fe9 0x251c06b40c7856a)) (q (w 0x5a40ba85bc8277 0x1d9c02387ae8367 0x1543a5404785d6 0x82e23f88f883f3) (w 0x8360f381f70c85 0x242023c2e5008d 0x976007812511fe 0xa0e24884990051))))))) (q (q (q (q (q (q (w 0x127a14dc09500bd 0x12444ba42ff8922 0x6160c289a08603 0xc2e07280df0031) (w 0xdd614f82a70121 0x85e14781c7042d 0x10c2063c0c70275 0x7d4455413b88d6)) (q (w 0x5b449d4393874a 0xad406582d28767 0x5561448154877f 0x1382106c20d05b5) (w 0x14ec28943c7873a 0x17e04e805e87df 0x204a218c0e51321 0xe4a234c50b099e))) (q (q (w 0x3941ae439380b2 0x127e072860a86bb 0xf1a264c01b00a5 0xcfc37441d183a2) (w 0x58c09443c7867a 0xce02c80328253 0xc5a02cc0cb1149 0xb42094c3110252)) (q (w 0x25320b1c70d0386 0x32c0ad44ff853e 0x9fe06d827e82b7 0xd76093849106b9) (w 0x174c2de886301ad 0x141e28684ee81af 0x16822aec16901ad 0x159624c85638a7e)))) (q (q (q (w 0x1a52023c0470e71 0x15a61c2838110ce 0x51a2c5c70d05a1 0x257a2d5c4990922) (w 0x16be46882d308ea 0x168a2dcc39d0e19 0x14fc3ad45bf8a72 0x16fe24c85be8bdf)) (q (w 0x1b92015c02b0751 0x165a2fbc73705c6 0x116447545fd88ea 0x195614a85228c27) (w 0x22da2d7c5f90b5d 0x72635781bd0392 0x19ae24784950029 0x19de1c0838709b9))) (q (q (w 0x29a26cc86509b1 0x1c400a40a782d6 0xb64322866b125e 0x1bac09c81c903e2) (w 0x125c41442d98d5e 0x19f629f872c8cd7 0x15722a1c2370a85 0xdc41b9829d051a)) (q (w 0x1bf4053888e853b 0xdc14d40a78e1a 0x29e15980a68537 0x15d405380250879) (w 0x29e06a82d310b2 0x15642af83e70839 0x193c14c821c87cf 0xb4a20ec0370076))))) (q (q (q (q (w 0x133c408455d856a 0x1af615d88028d47 0x25aa0dac2770369 0xb0c42042778922) (w 0x141e26785068d87 0x184a2b2c33f0ac9 0x115c25046138336 0xd76193835c8943)) (q (w 0x92a001c2110005 0xc9c12e424b8272 0x18ee1c3863a84bb 0x2202fc40700bd) (w 0x159c05b4009810e 0xfcc1fa85a0816f 0x128628784a08dc7 0x2237cc0db1311))) (q (q (w 0x109405b400987b6 0x1c6c279870e816f 0xca435544f38e2a 0x143435146fd8656) (w 0x1bfe17887048d47 0x253a38dc05f0ac1 0x4ea39ac00d002e 0x6dc1db40bd817a)) (q (w 0xe1c27087748277 0x180431f43b78702 0xf401d84fc8c03 0xc9c4a58146807b) (w 0x133427c44fd8586 0x13e60dd82d6899b 0x1d3619183210d55 0x19323b1c94b0e59)))) (q (q (q (w 0x16ca3b4c00f000e 0x58c2db45b388ea 0x36c0e982d682c7 0x1baa3bcc1630ed7) (w 0xff401547898272 0x1c1ba82068057 0xdd60378256840f 0x1b6a1fec63b09c1)) (q (w 0x1b244a5814f00e2 0x19744d6478b8d52 0x1baa3cac22d0d5e 0x161c2fe479f85c6) (w 0xc4c3ca83108bfb 0xaf41a0879f05c6 0xbe23cac0930e9a 0x1aa436486510936))) (q (q (w 0x126c14b83768937 0xdac08480930f2a 0xa5e24283d68127 0xbf4049862d10a9) (w 0x221c17187328127 0x18ec44b43d7857a 0x1d341eb879e8c5b 0x149c21b859887af)) (q (w 0x3041eb85fd0c5a 0x12141cd88e48c5b 0x3041eb862d0f2b 0x1b7c0cb878a87af) (w 0x1d3415e86a90936 0x3041b5846f10ea 0x1adc44386c88937 0xaf424d85990532)))))) (q (q (q (q (q (w 0x1ff41eb80c10e9a 0x34c062810906ee 0xd04049807b02be 0x17f414b86028127) (w 0xddc04b8114818b 0xd4c01c810e812f 0xbf41a38609012e 0x24e04989590126)) (q (w 0x25e0e481390d5d 0xdda0e4c52710b5 0x234a049c09304c2 0x121c097811d0f02) (w 0xa541a08093019e 0x14d42cc409386ee 0x8f400f8066823b 0x6dc2bf401f847e))) (q (q (w 0x1254038881c80cf 0x252c13380290c2a 0x1ebc38186c704d6 0x476242811c825f) (w 0x6de3b686710fdd 0x8f631185cf003d 0x7a11fc1f705b5 0x47431185cf0a5e)) (q (w 0x1fac3bf85fd0a4a 0xaf41a08311044a 0x24c1b6817902e2 0x149408e823c844b) (w 0x14bc42a82650bfa 0x89419186b50c96 0x5e40b5817105fa 0x4ba0bcc09306da)))) (q (q (q (w 0x5f40bc874d0fd6 0xd04049816702e2 0x160c2214093857a 0x24e3158092825f) (w 0xa5c3f786030869 0x1e320bcc5fd0bf2 0x8f620482258886 0x1dfc3cd868302f1)) (q (w 0x1fac3a88343068a 0x1b4c0bc40938126 0x6da0bcc41d0db2 0x17f43e241b78f1a) (w 0x10d60ab895887af 0x216442580250b5d 0x1e6c34188d1090a 0x1ce224dc0d50efe))) (q (q (w 0x126c38f45358fd6 0x24e3f580930937 0x1eb22d7c17d1291 0x8622e7c6c5092a) (w 0x5439a46038396 0x188e213843a8c13 0x12e2304c66f0c11 0x11fc444441b8836)) (q (w 0x222c454462b819e 0xddc1588261086a 0x4ba130c0d505a6 0x206221ac4090816) (w 0x1b9a316c80f0a72 0x14d629a82e310ea 0x1ee441286c702e2 0x14d2325c7eb0126))))) (q (q (q (w 0x1fac32587af02fa 0x19ac3e887508a6b 0x24c3dc864b8d8e 0x24e3f587af01aa) (w 0x1a0c049817104c1 0x1fac29a871f0f36 0x24c0be82608127 0x14d438f879b0d06)) (q (w 0xcf42d140938fd6 0x1e743dd82d884c3 0x1cc216cc72f0d5e 0xb6604982d90f9e) (w 0xdcc1b8816b0189 0xb6616c87208a6b 0xda40a880c506e1 0x196c39585a50502))) (w 0x24c1b585a90e4a 0x54639b82d905fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117405154332609020028),(1,990894183341555753),(2,15089733908562725355524),(4,34564086254850300066267488124841107589),(6,14631403653),(10,14631403667),(11,14631403683),(12,1008895386771816544),(13,26391030841349),(15,663568504858214719061443706896),(20,17047437516),(21,13423386765),(24,974901),(25,60755754297986471634763909),(30,64878099054599),(31,121504424001589),(34,9408852905719020052633),(35,139653010686105),(36,61026049794084),(40,55531511816228),(41,9740205143287027277828),(42,837725059920863261),(43,53199119357142803239403573),(44,6174449683),(46,62870636635070971071570060),(47,237708969987889299084955287558),(50,663550369827195340507324743684),(51,115460667695267),(52,56825417187140972093513861),(57,8389607521),(65,14942214005766452543494),(68,250093207264793344846038638598),(71,105564995911839),(72,95668115996806),(73,4362592281),(75,6899902038216967225372),(77,60480387555345),(79,119687235224565491083509766),(80,1062975419295498403),(83,193138595802858409918919286790),(84,59380406312996),(87,563003283292323860),(91,17115798327393573106423068297084846084),(94,14363025563),(95,147019596829535789103983317549784231886852),(98,37781809852305973222555654),(99,14647012061240600272902),(104,14647012061240264695814),(107,2048716508564178817836828718137350),(118,1139536614571597997),(119,8389402683),(121,1764762774112797123438590556241924),(122,58830650449961),(123,1252017190694215698),(124,1252047977422446610),(125,105015240040582),(128,14362263559),(129,79791797634489647120973828),(130,819742003801809042),(131,963857191877664914),(133,124259512262803),(137,549474892626935839),(139,1026904284635504661),(140,68727664902241),(142,8389238829),(143,124259512541362),(148,65893393987040003075834002),(151,6308945990),(155,584364524439560528934246506645),(156,102815948365981),(157,126459139874987),(159,140193101766704),(160,140200483881008),(163,119860458881048),(168,631425589077609703482752991257),(169,53332488216599),(170,106179065928800743338298495913529268371462),(172,8707894651363544965293),(173,4563836947),(177,119988322805685195720671236),(183,184663529318678545),(188,50779496402592119956684825),(189,8707732492637753811089),(193,267426181904570926632681062406),(194,783714856385847430),(197,1013405584475758726),(210,1062976521022021796),(214,59380406231075),(215,139103053308061),(216,1148522365094273072),(217,119686534126683053747314694),(218,100067035119783),(219,529870376669163829950157144080),(222,815246651317002387),(224,884815),(228,8389435428),(232,55531914207237),(238,59380406648900),(239,220702223016165384),(240,8523427179288354660498),(252,1026922973514604573),(254,70126220951332925597876386),(255,1324114368627269666),(259,71333560112250490971201669),(261,53332152852509),(262,567034573368836689217998438464),(263,68726255525961),(267,2398315445104255746056),(269,1031427131153162388),(274,963835197752205382),(276,7121294495048188510236),(284,753731),(286,117655663788111),(287,8449455562006669197445),(290,212945635287622766310694371332),(291,980477830443131674390876635142),(292,14499438098204019703812),(293,76774906955189633609343124),(294,3959857177),(302,463042169349179571497212215443),(303,119989614136321548591611908),(304,1139540462862246045),(305,11544125607),(307,855787295844049043),(309,855787295844180131),(312,307647164981960973384654319580393866657932),(313,102266795630617),(314,1076457628526428294),(315,1139536614504374429),(316,29140078370836),(317,68726255067141),(318,8389402644),(319,55528894382085),(321,139654957080733),(324,35738087710761),(325,138550948839547),(331,1024077),(333,237708063293524588113074257929),(334,250087464424392286592387227654),(337,869292046204256390),(341,1148518520494489624),(342,30830486299435568262791184),(347,119860459159610),(348,6510313551),(354,109413689352324),(355,9334908288042517373082),(358,981896881436541108),(383,139103053258885),(384,9335061429123290472544),(386,138551418593404),(389,8264871014483444801632),(391,14362935495),(402,139102986395829),(420,8389607469),(421,8389238813),(422,144294678971646624732074235431289633161220),(424,14647012061240600199174),(425,14794640053176776130566),(429,647216),(430,76472638606797828695203973),(439,140192095010848),(442,71333560112251041129668741),(445,130854770163776),(452,887298196832829572),(453,109412279795844),(454,950348591616016516),(455,1022406185653944452),(457,8449514104402369257605),(459,50582433988613),(460,99517815881786),(463,11953940561512800755716),(468,112163609419908),(469,70126110225834137407783044),(471,179226167279687),(472,179227241021511),(473,53330676506655),(475,15301369892),(479,434195),(481,1040449724912951449),(482,69823915664426324584898696),(483,1139514620110077996),(486,436865108451442708),(490,14942340130748496445506),(491,2535563667321644988452426095837188),(492,923326993851793540),(494,869299743993495686),(495,986377388634980484),(496,89070240825423),(497,2089190),(499,12396707466273219805200),(500,1139532214243139642),(503,139103590375597),(509,8560320698774136848516),(510,2048746222752747775117194059366404),(512,507612242114560930430376452229),(513,1031448573240443021),(519,114912656949392),(520,774708206148550700),(521,8389402701),(525,53332488224785),(526,11274821639),(528,1765463836863447070),(536,7084279393766033498176),(538,712783),(545,64877494984774),(546,6308945942),(552,64987511328610068534067346),(560,20771662081252574172268693514380263430),(564,9335092958718527447213),(569,8389402715),(572,8389353501),(576,477897147441575265352743911477),(577,53331481591837),(580,6510092305),(581,16980222140),(589,139650057347097),(591,50780861876043571369492520),(592,8523364146487770816665),(593,563000534513328169),(594,1576312102422495262),(595,1648378493627318318),(603,53332622319625),(606,1139532214645030940),(612,653654103178505948025053118473),(614,531485236350738502),(618,16040902830),(620,10847144908894574551048),(630,8707903660212067082409),(633,534845411969048621400455708724),(635,147018932215478466456184367503375276752900),(636,11073396756),(637,531485236082286630),(638,505136966904773384462115471384),(639,56826413392396192471875724),(643,1040457421158686884),(649,139104060137645),(657,60479917916205),(658,8389484589),(666,37781809852305974094929926),(667,58035376132517817715196052),(673,130307430383661),(676,14499595754981330272292),(677,495449290224181289),(678,1139510223138218132),(680,846779546565206189),(681,55529297059881),(682,8781695141208057897161),(686,3556933651),(689,1139531665762648237),(690,139101979648157),(692,10201096245),(696,59380406493204),(697,55531981414441),(700,1062977070777917636),(709,14647012061240264540164),(712,495449291700437025),(725,1139532212296941592),(727,53331616079897),(728,2028404381750012634529708617285636),(729,8389353540),(730,8389361684),(731,14647012050793696116740),(732,119989614149839496648482822),(733,14794766178158820032578),(734,14610172612439680614406),(735,1139536613564973213),(738,3252489),(739,3350793),(740,53332622778400),(741,3219725),(743,9298154421375527026716),(744,14351918195407746891782),(745,14462598659850004201478),(746,14499618272979467206722),(747,4442367695447091975749065837281414),(748,3252551),(749,15089787958356128956422),(752,3252503),(753,17047232693),(754,14832083066),(755,1139514621720789020),(757,563003285574164505),(759,9335119974268373672000),(763,138550612820008),(764,1024107),(766,1024091),(768,3006759),(769,454889953663721510),(770,454892702644117542),(772,14631403698),(773,756693807639068712),(775,3252549),(777,123708548259985),(778,139648849559684),(780,14352044320389790793794),(781,1026909785281298532),(782,14610298737421724516418),(783,68725986730009),(784,729668911339962396),(785,6174760980),(786,59380406329380),(789,53332152655897),(790,1139538264577581261),(794,119861130395734),(795,55528088829957),(797,250093812170447533423001124868),(800,810737003167514676),(801,864780198695960640),(802,100066430959748),(805,9372085523848792080404),(806,729666712316706840),(810,60479918055469),(815,454916892235472925),(816,59380406329389),(820,3557179421),(821,139103321940125),(825,65893984305373307922112576),(827,7248584771),(830,1139541012483850413),(843,55531914240041),(849,1139537714687090857),(859,1026913082406707240),(861,119860458913820),(862,12148170884),(864,4501537034272000852003),(865,846779546565075101),(874,58337570675921678262050950),(877,119860459012136),(881,139102248345788),(889,1148521271623344298),(891,140203706032315),(892,14499555202240765665286),(894,1139514622123278364),(895,100066900779060),(902,14647012061241271173124),(905,68726725320772),(909,2190737936190730283264697402851334),(915,986391134744920196),(918,14631403702),(922,981896880899375238),(927,1062976521022054601),(928,68726724927524),(930,53330676359185),(931,8389042205),(938,2535571098588731946571302363709446),(941,119860459208768),(945,61662227409873644037750941),(948,89070643503128),(949,3557138437),(951,59378997141549),(953,32439150026777),(955,59378996977705),(956,14647012061240868618246),(958,486445391383207977),(964,842273196816441388),(969,59380809375812),(970,8389435469),(972,8449626709239144939661),(978,12818325545),(989,4362584109),(990,119688268377364150849486914),(991,584365431650461100515561529484),(992,8389492795),(993,139104060186805),(994,2150158270771006118228631549427716),(995,8389484645),(996,864796144299327633),(997,68726255165485),(998,3959857188),(999,53330676531225),(1000,3959857172),(1002,13221117972),(1003,55528894382125),(1004,29140413947945),(1005,35738289020969),(1006,140193101783088),(1007,121504424476780),(1008,32439150157865),(1009,17114341559),(1010,837765198806908986),(1011,119688268318808558325563458),(1012,1071983720276500646),(1013,2089023),(1014,125908175700131),(1015,2150158270771006118235229424582662),(1016,99516070494248),(1017,139102986444981),(1018,1139536614571606189),(1019,139103590383789),(1020,53330877587476),(1021,8389492765),(1023,139103590424749),(1024,17114341563),(1026,574469467638996418572978274436),(1028,8389361723),(1029,8389091357),(1030,88521357598816),(1034,6936791021115491508372),(1037,56826413405900393277423750),(1039,1148524020670529670),(1040,77077544409622790849085592),(1041,139102986346653),(1042,139103321890973),(1043,139103321948317),(1044,139102986395805),(1045,9335047908977753456668),(1046,1148522920890466438),(1048,9297974263098257735804),(1049,4362584105),(1050,869292046472691846),(1051,60480387653673),(1052,106115154280476),(1053,50581091942425),(1054,1040449725517078678),(1055,139102986403949),(1057,869290396399935622),(1058,8389361715),(1059,454911396019609629),(1060,725165861937872960),(1061,4563836948),(1063,59380540940324),(1064,120411020517574),(1065,8389607525),(1066,23576378033472625478598662),(1067,119860459110452),(1068,3557064729),(1069,68726725320740),(1070,1040457422434017446),(1071,3557179417),(1072,8560320698774203957381),(1074,26391030816776),(1076,8707903660214080315556),(1078,982954919004746136508650536964),(1079,436889298781052953),(1081,55531176271892),(1082,4362412064),(1083,55529900900372),(1084,56631627259949),(1085,454916893577551897),(1086,68726725246996),(1087,59380406493220),(1088,35738288889881),(1089,53332488560672),(1090,131405666156592),(1091,8449455562006669402260),(1092,6174728212),(1094,53330676416541),(1096,71334187369105191335133341),(1097,35737148137504),(1098,4362444832),(1100,71334666952927559860641949),(1101,6174449684),(1102,50581091942420),(1104,8255143956),(1105,68725986967572),(1107,110620697468896131712155694),(1111,138553096503420),(1112,8389435451),(1113,373817462782877700),(1114,454892702644117512),(1115,842272647731773588),(1116,53330676359197),(1117,6174449693),(1118,1067479020399337635),(1119,4362313745),(1120,8389492833),(1121,8389435489),(1122,14351864145614343290884),(1123,66497856833785376866992273),(1124,1139541012483776675),(1126,55530236444692),(1127,17114292407),(1128,68725651185684),(1131,6509994013),(1132,9408884439714182324393),(1133,59380138057776),(1134,55528894308372),(1135,64877025083414),(1136,8389361709),(1137,8255144004),(1138,8389361732),(1139,864793387331919892),(1140,8117414157133615890445),(1142,139103590260893),(1143,819747494715301925),(1144,819747494715301908),(1145,109406776270916),(1147,6174728260),(1148,50583373783069),(1153,140200484110384),(1154,8154447273364238590130),(1155,15053020599040051101762),(1157,130299510521904),(1159,8560320698774204096645),(1160,53331817111577),(1161,1008892082800304153),(1162,7121262966551994540184),(1163,486444291670253609),(1164,1040450275608436886),(1166,2693463351933144473625),(1167,1677885447),(1168,139104060088493),(1169,112163609419925),(1171,6510305300),(1172,7181475876),(1173,810733155279609988),(1174,6051198665896525602885),(1177,1040457421293019305),(1178,67078128689202),(1180,125358956970084),(1182,548884),(1183,6510329933),(1184,7010605019008093888666),(1187,119988322805682997972582406),(1189,8080529691580627828893),(1190,56826413396900891879309452),(1191,801729803912790148),(1192,35738288988192),(1193,14647165196274395291652),(1194,76473007546180153733644328),(1195,8449455562006669320340),(1197,7121289991997915218074),(1200,140202766508128),(1202,105564659392553),(1203,53330676359193),(1204,6174220307),(1205,1139536614571483293),(1206,105563317248041),(1207,9335083928978009071660),(1209,1008908577555259412),(1210,123159933714528),(1211,1008898681950707761),(1212,810740296265924657),(1213,29140413874201),(1214,139650930303163),(1215,12027736550504988745796),(1216,1148520721598955670),(1217,1148522920890761268),(1219,14462679743887837822992),(1222,17047232681),(1223,544750141319921844904694808710),(1231,9335034389382376636596),(1235,140200685797400),(1236,8707894651363544899717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac392872b0189 0x160c080837306e2 0x1cdc0a884410126 0x54604987ce818b) (w 0xdc414682e302f1 0x20cc049837302d6 0x20ca062c0c50126 0x20cc2fb41798126)) (q (w 0x1bb2062c0c50126 0x24c3dd42d98f76 0x17de01887048883 0x195c38580930a69) (w 0xa640ed45358e22 0x9426d88c50bea 0x212c2b48595052a 0xacc15a8859123e))) (q (q (w 0x35442f83710ade 0x31404981090a6a 0xdcc0b580a6856b 0x19fc0498371051a) (w 0xad438e877b0f2e 0x209435740a7818a 0xb8c35440c5814e 0x209404980c51066)) (q (w 0x5841b440c5814e 0xdcc0be897482c3 0x24c411848b0922 0x5ae06280a7067a) (w 0x5ac049891306e5 0x11041e340c5818a 0x31435680a7104e 0x5ac0a8871682d7)))) (q (q (q (w 0x24c1b940c5818a 0x5f6158872082d7 0x226a139c82904e5 0x1abc139846f01aa) (w 0xb62139c0c5014e 0x19ac19f824d0126 0xad606280a7104e 0xa542cf86fd0d61)) (q (w 0xb4c1b8846f0562 0xad406a80931136 0x1d22053c0c5014e 0x167a15ac24d02a2) (w 0x233c15a42d98602 0x29e0538273018a 0x29e053817102d5 0x1c7a062c4f509a9))) (q (q (w 0x29c39c416b8c3e 0x29c24d817185c6 0x9cc41986e684e7 0x1b9a139c0a70126) (w 0x5c6053817102f2 0x1ee404988810c95 0x5443d780d504e6 0x24e05381710e3e)) (q (w 0x29e133835f05f1 0x5220a8c46f10f9 0xff2051c14d0146 0x5c623d8471086e) (w 0x18520bcc4990601 0x21b2139c0eb01c6 0x16241a442b583ae 0xb4c06181628603))))) (q (q (q (q (w 0x161c3de43498e1a 0x99c39a43698c3a 0xb0c1af85bf1296 0xa2c2ca43fd8656) (w 0xe0c1c284468883 0xd240e980d08707 0x28e051881a81a3 0x216a0e9c58908c1)) (q (w 0xe321a4c1cb0a66 0x1420f3c1f703ce 0x21dc06580db02e2 0xa443014051872a) (w 0x111e2938740870b 0x118637789651239 0x256a24dc35f0e45 0x13561938843045a))) (q (q (w 0xf8a266c5470999 0x14842c9453589ea 0xc8c35945218b0a 0x15be05c83128a8f) (w 0xe5a301c2bf1029 0x17ac3ae439781a6 0x192e3e6873a8bd7 0x1d6a335c1c70431)) (q (w 0x17bc377466f8a7a 0x1ab60be82d08ce3 0x1d02358c3610b51 0x113235ac527039e) (w 0x187207ec42d01fa 0x476292811d0bfa 0x190a362c4cf10d1 0x4e400a867306ea)))) (q (q (q (w 0xc8c077873a86eb 0x19ce3af876505b6 0x1c8a137c26f0469 0x1d92339c6730576) (w 0x1bba376c73b01de 0x1bf63a08533064e 0x52403781250c85 0xfc39ac139029e)) (q (w 0x11a3a6c1390862 0x1d340c981850d62 0x1f2c37786fd0cca 0x11e0e787650c96) (w 0x1a4a051c1250145 0x11e0e7804710b2 0x10c40c2c3270e69 0x14bc3a044318272))) (q (q (w 0x192c21886ef0d63 0x12a44248765007e 0xf5e1df83d68c97 0x16242ca852d0a3a) (w 0x6fc37784310e76 0x212432581c7039a 0x198c3ac87530d26 0x10c63b2803f0952)) (q (w 0x1ac2061c0c30ab9 0xacc168451d838e 0x126c2d4455d837e 0x1f4424dc73b0ece) (w 0x1bba218c43101aa 0x15da325c7650a3a 0x231c41645178a2e 0x190c060869304ce)))))) (q (q (q (q (q (w 0x6ec0fa889d1076 0x1ac609c83270cca 0x1012051c2cb0145 0x49c3378375074e) (w 0x28c321806f029a 0x6140b384b9082a 0x28e09c83270cca 0x10fc4a383eb0fcd)) (q (w 0x2be057892710fa 0x16435880a30182 0x1d9c376803f08fa 0x1d8433187590ea6) (w 0x1d94218875f008e 0x30413e40478c96 0xe4c30186428147 0x7cc0de833901ce))) (q (q (w 0x5340518536829b 0x1d5c293876103e6 0x1c2419c87650422 0x68c45940a3808e) (w 0x444451864302a6 0x13c1cb80c101d6 0x11f410886930a6e 0x44407386728223)) (q (w 0x1d9425481f3037a 0x44602387090672 0x28c088820f0ec1 0x8c1cf40a38eca) (w 0x28c29786ee8223 0x29c10640a38eca 0x1d82053c323057a 0x30406980a7017e)))) (q (q (q (w 0x1cec43e89690872 0x15b42c485850b0e 0x1d4c34987670232 0x1c2410886630eb2) (w 0x28c3b2847d008e 0x29e17287228147 0x11e02387090146 0xa6a051c7e10935)) (q (w 0x86410f815704d2 0x22f405040bf86e2 0xf5c219851681a7 0xac42cb83ed0062) (w 0x13540a5414d8fa2 0xf8c3db4185864e 0x8362978776837b 0x552107c0e905b5))) (q (q (w 0xac418141558e8a 0x8b409982548537 0xb1a12ac84309aa 0xc7c2cf42c78246) (w 0x4c609884d48607 0x24a218fc26d0abd 0x58c08e4375856a 0x212c01282d682c7)) (q (w 0x164057439381b6 0xdd43f740af88fa 0xd140aa43758b7a 0xac441983bf05a2) (w 0x1c9c01789a8872f 0x161c30e402f8af6 0x75429580a887c7 0x9b402f43ed8fae))))) (q (q (q (q (w 0x17e2ac856102ae 0x58a202c0bf06ed 0x58e16980db0196 0x532218c601094d) (w 0x16243e68595037e 0x5340e682d0829b 0x126e00b8234887f 0x1043f289810d09)) (q (w 0x23404580850086 0x24c32140418cba 0xb943b482e10087 0x19740088007001e) (w 0x2141268658810b 0xba432440858082 0x22e32e8085810a 0x36c0a682eb0ca1))) (q (q (w 0x199c336803505a6 0x196402082b10cba 0xd6340865d05ca 0x4401a80930ed1) (w 0xd40458664806b 0x19ec4768410806b 0x36431085530fc2 0x44003800f05a6)) (q (w 0xbac32c86510562 0x1974049864905ca 0x1c00786430082 0x197404280350022) (w 0x3e1fb840e800f 0x6f2008c91506fd 0x14040de4035899e 0x21628281bc8083)))) (q (q (q (w 0x6f2045c5030379 0x142c0de408d8a12 0xfde28781bc829b 0x6f2208c50d0379) (w 0x134c0de4205840a 0x134e2a781bc899f 0x6f21dac3b50379 0x80c0de42018402)) (q (w 0x82610481bc8407 0x6f2280c85d0379 0x23640de44ed89da 0x6960d281bc8a07) (w 0x6f2282c73f0379 0x15540de41fd83fa 0x7860f081bc8a13 0x6f2285c83d0379))) (q (q (w 0x12840de450d9232 0x143e41081bc8943 0x6f228bc7e90379 0xf0c0de43c5878a) (w 0x11a623481bc8787 0x6f2283c5070379 0x24cc0de454f8d46 0x15b631681bc8aab)) (q (w 0x4ea0dec6c50379 0xdac021413b89ea 0xf3606683cc8087 0x1aba01cc0390489) (w 0x242122c7210f12 0x1efc116830d0012 0x4d441a840104b2 0xfcc1ff806f0246))))))) (q (q (q (q (q (q (w 0x207a004c007064e 0x4d600385a90c26 0xf72048c0070121 0x1c0c5430d800e) (w 0x9d600382748317 0x3ea1eec0071059 0x1c02b40fb800e 0xf6600383d880af)) (q (w 0xe3227ac0070da9 0x1c402438d800e 0xf7e00383de8c03 0xe221c7c007071d) (w 0x1c41a4389800e 0x18b600387268c43 0x210a324c007129d 0x1c151464b800e))) (q (q (w 0x175e00385d68547 0xff2328c007131d 0x1c24043fd800e 0x135600384d48903) (w 0x6120f3c00703cd 0x1c12a4185800e 0x4c6003813084ab 0x4a2003c007005d)) (q (w 0x4e009822f0272 0xbe0ad80db0c75 0x1d7c094c9610f5d 0x1966175873082b7) (w 0xbac36f465d8dbe 0xddc0e380be8ccb 0x19ae148866a8ccf 0xb62313c62707cd)))) (q (q (q (w 0xc3418942d98b7e 0x1bec1f789728cdb 0xb5c0e781c70f52 0x1f6437d466f8f5a) (w 0x154c3d4467391da 0x36435f82b10ce6 0xcac0bc85a08ce7 0x213c0d684f682f3)) (q (w 0x84433a877112ee 0x1ea40e781790a32 0x1d2419582d90ebe 0x36406586bf0ce6) (w 0x1eb4094866f01b6 0x1d7c049869f0cba 0x196434f41798252 0xd140b4837285b3))) (q (q (w 0xb94049869e89ef 0x1cc40bc87170cb3 0x1976172871682f3 0x15fa074c0e9047d) (w 0xed407e423f806a 0x83e0f8820e81fb 0x6120adc17902b5 0x13d431082430246)) (q (w 0xf943b7875e82f3 0x16642c3861d05ce 0x1b7c06885250b2a 0x1dc433a852f0a3a) (w 0x1cc40ad86fb0f1e 0x147433240d18d3e 0x34439886fb02b6 0x21821f2c65d01a3))))) (q (q (q (q (w 0xf9439845118a22 0x1d7c173873087cb 0x1996170875e8a4b 0x34438b87310126) (w 0xb62068c3e50d3e 0x194439842d98126 0xb6616c852487cb 0xa7e153829f0121)) (q (w 0x10fa153c74702b5 0x1964398443f8562 0x10fa292c7310cca 0x1b7c3c787710cea) (w 0x149438b815b05b2 0x90612084f48a4b 0x61c32586211299 0x16dc1f144f58636))) (q (q (w 0x6b413d85210b26 0xa9c32e427b8a4e 0x1d7c049869f0e62 0x36c1a642a78252) (w 0xa5c2fc85fd080a 0x86c38b88d1077e 0x56c3c787710cea 0xc2c16c86df12ee)) (q (w 0x1d2415386bf0272 0x24c34f80d10a4a 0xca1a6c1290ebe 0x9ec059801900de) (w 0xe441ca839b0f0e 0x15ac26f84dd0376 0x1e3c3b886750b26 0x4e418582d90dbe)))) (q (q (q (w 0x1a7c06885250e92 0x149c094875f0126 0x1afc1a687a902b6 0xc2c1f24019854e) (w 0x11bc24386bf0272 0x14943a480d10032 0x1d7c049869f02b6 0x36c2c540198252)) (q (w 0x2502019c351128e 0x14d43cd40b3824e 0x101c48584f081a3 0x6ec10a8035081a) (w 0xa641ad412981a2 0x1d0c400875902b7 0x4a63cd81290f9a 0x1e4210ac47d0571))) (q (q (w 0xef41c883950252 0x4a620484070782 0xe441ca84ed0f21 0x1bd42048407077a) (w 0x7041ad8519052a 0x9ee09486d901a2 0x1f443cd88010e85 0xa9e13d875901aa)) (q (w 0x1b6415382f30d35 0x4a613d87590252 0x143a09ac1350f35 0xc409a823d05ce) (w 0x1e0c3cd80d10816 0xf7416641358252 0x21441d583a30c26 0xed425085a9008a)))))) (q (q (q (q (q (w 0x1e6c06883f7059e 0x24c34d806308b2 0x11609487830eb2 0x4d4022812f0f19) (w 0x212022c40b0812 0x16bc34d4085876a 0x1143ac801905d6 0x892022c72b05ce)) (q (w 0x102c204803108a6 0xf8209ac1290f06 0x89600b8015001a 0x11bc24b88bb0d71) (w 0x24c34d818b097e 0x4a43c183f70a06 0x1140688135006a 0x20a416641358f36))) (q (q (w 0xf0c22b83c510a2 0x4bc35c878d076a 0x102c20482cf11ae 0x1a6c03180d1008a) (w 0x1d6409a80190b5e 0xae2097c1290f06 0x64097818b88de 0x1412097c759026a)) (q (w 0xae400c41358a72 0x4d4112846f091a 0x3440948783008a 0xac433486b8808b) (w 0xc0c2cf8743066e 0x1b62022c12f008a 0x62097c04502b6 0x125c00c415b8332)))) (q (q (q (w 0x65e0cb80188333 0x620c9c1930031 0x125400c423d8926 0xa9e20f801884f7) (w 0x6215cc4590031 0x115400c42d988a6 0x6760ce80188607 0x62185c48d0031)) (q (w 0x63400c434d891e 0x6260c48018831b 0x620cfc19f0031 0x12ec00c419b8336) (w 0xe8e25f801886b7 0x621d5c4c10031 0x12a424e40198986 0xf0e254845c8783))) (q (q (w 0x22207ec45701f9 0xdac24040898252 0x1460948050878b 0x20ec34d82e90e55) (w 0x16843c8846f039e 0xa4437a83350fee 0x101c2ab855f0a32 0x11602286d9081a)) (q (w 0x1fcc11e830b0449 0x167a1f0c0450e22 0x1c4419883e10316 0xb943954045808a) (w 0x1143ac80930d36 0x62c09787108317 0x312022c0450eb2 0x2b41ad40c58502))))) (q (q (q (q (w 0x149c0e040ad8746 0x4be3c880450f2e 0x15e421583a10449 0x155c16c85190892) (w 0x1e5c2068407042a 0x6dc1da814d008a 0x1fc1e483cf086a 0x1e61e880790102)) (q (w 0x4a438882e30e55 0x56203fc0790f06 0x7041c886f50a32 0x102420383bd041a) (w 0x4a438880450f2e 0x1e43c1807f0db2 0xb642244045806a 0x344022812e80f3))) (q (q (w 0x17541d784cc808b 0x114318862f0bb2 0x24c377407f894a 0xb8c34740818d16) (w 0x1a22094c09301a3 0x4f40a181290006 0x4e40f1833904b2 0x24c07580e30c9a)) (q (w 0x24c347412f81ce 0x1a940d7882282b3 0x6de11580908317 0xddc0b385e50005) (w 0x193409c86910b12 0x4bc14280eb01c6 0x4be04980e70d12 0x1a920e0c1af04c1)))) (q (q (q (w 0x38c32681c1025e 0x34404980e701d6 0x1a42097c0e70126 0x38c32681390f82) (w 0x1464073809301d6 0x24c326818b025e 0x39c04080e301d6 0x62e0d7859e825f)) (q (w 0xce407180eb0c86 0x83617187228383 0x2ac0db4215825e 0x22440a580ab811e) (w 0x23c09580170806 0x4e40f183391132 0xafc08f808f89a2 0x11c1a6412b89a2))) (q (q (w 0x28409583f9002e 0x7043b285270ec2 0x38c075864303c6 0x5a095c5190da2) (w 0x1d84050808f07f2 0x78c0e087650a4e 0x146407180eb0c86 0x119c0338256811f)) (q (w 0x1f5405040678286 0x168c3b240a18c86 0x19c05087610a4e 0x4ac3ae8425011e) (w 0x78c19c80c10a32 0x38c0758643057e 0x964055825680cf 0x11ac2bf408f827a)))))))) (q (q (q (q (q (q (q (w 0x12c12d80f28143 0x65c08781150122 0xe7400181670312 0x704023843d069a) (w 0x68c3a980c10ec2 0x38c07586430272 0x39c34984250da2 0x8ac138404b808a)) (q (w 0x4f40c481970122 0x1d94451834d0006 0x109402584d104ee 0x78c07383390182) (w 0x3ac3218139057e 0x47a025c6d101c6 0x38c0758643057e 0x150409b40ab8eba))) (q (q (w 0x1344267813b08da 0x190c0f183390156 0x10ac1ed80e301d6 0xd342cf875d069a) (w 0x62c02340ab8672 0x3ac32183390156 0x12e02586d101c6 0x94407d827506f5)) (q (w 0x6240cb80910456 0x3ac32181e30672 0x11a055c13d01c6 0x2ac368808f0bde) (w 0x3ac32181e30672 0xa025c04b01c6 0x12c0c5876502a2 0x39c19c80c100ce)))) (q (q (q (w 0x38c07586430272 0x20409782150da2 0x1b4186404b81ce 0x23e022885480cf) (w 0x16f2055c0450ea9 0x11430e40f3808a 0x45602285d081f7 0x174a041c0450105)) (q (w 0x1141a9411f808a 0x4be02285da8257 0x16ea09bc0450ba9 0x11430c413b808a) (w 0x50e02283d4827b 0x1fba0a8c0450a91 0x114483418b808a 0x6de02282468347))) (q (q (w 0x6ca05bc045016d 0x11431d41b3808a 0x35e02280d68383 0x1f120f1c0450539) (w 0x1140b84215808a 0x74e02281d282e3 0xf5a08ec0450239 0x1141564225808a)) (q (w 0x55602281548457 0xdd2123c0450809 0x114057425b808a 0x2fe02280be815f) (w 0xba130c045072d 0x114333402f808a 0x58e022816284e3 0xda213ac045087d))))) (q (q (q (q (w 0x8f43ad4045808a 0x1062a28040853b 0x15fa156c60f01f5 0x3fc28643538576) (w 0x18411143698572 0xdd61ee85a88447 0x6360c6819f0121 0xd40d2879909e1)) (q (w 0xe5e0f981a486f7 0x621d0c23d0b35 0x2321d7c3a307e6 0x65c048408d898a) (w 0x39406f8614877b 0xf3e1df87788793 0x96012802305ad 0x4621e8c5270ff5))) (q (q (w 0x11f406a85271142 0x1bc133861487ab 0x18521ebc13904b2 0x2609c81250012) (w 0xc6c120825506fd 0x49c00480288483 0x9064be82408013 0x1eca1f0c61f04f5)) (q (w 0x2cc1a6800707aa 0xf2435383e10052 0x90c0a282730e3e 0x5ec18683d7062a) (w 0x1ee409c831b0482 0x1e00484d50506 0x9cc1e4816b0d4d 0xd3414187b90272)))) (q (q (q (w 0x2ce00383ff0052 0x2cc2eb80670289 0x1c1ff802908ce 0x1e18d800909aa) (w 0x1c7c3d983d50f71 0xa40f881f50a7e 0x49409384f50c2a 0x56c12a81330d4e)) (q (w 0xc6c125819109aa 0x2600381790272 0x8b41fa80b10121 0xb4200802704b2) (w 0x52c09281230c2a 0x19b2013c13900e2 0x614036806f0c5a 0x4c40138029024e))) (q (q (w 0xc6c00381790012 0x262638696800f 0x12ca013c0ad081d 0x1442016c4b5013a) (w 0x2ec2b7406783de 0x2ce114873a80e3 0x2ce05983190a8d 0x212023c0470d65)) (q (w 0x972042c4cf0402 0xf741b08363031e 0x2ee19380df04ce 0x4c6149828701e5) (w 0x660cd82a70031 0x70c2db8131036d 0x472099c7cd0766 0x2034048411d879e)))))) (q (q (q (q (q (w 0x121c2da41458336 0x5e609b842082d7 0xd4a0bdc15f06e5 0x14e400a4185806a) (w 0x6615c80188337 0x7be37482e50101 0x35a042c3f70109 0xbac36440d78686)) (q (w 0x9a404740818102 0x20cc0ab809503e3 0x259445a860510ea 0x1bbc0f786530aa6) (w 0x30c02941f58102 0x183430888c50b8e 0x6fc1f583bb073e 0x9b410c85590abe))) (q (q (w 0x602012c02504d2 0xd442f6810d04c2 0x3cc08a808f018e 0x2544198157004a) (w 0xefc4a3402590ea 0x1f34114c0f3021b 0x25441981570512 0x1bbc0f7808110ea)) (q (w 0x432120c6530de2 0x212a086c6f10ca6 0x4342f8818101b2 0x1bc40fa80250a96) (w 0x23c134821904da 0x2540ab86530482 0x1bbc4b2883310ea 0x922012c1ef0102)))) (q (q (q (w 0x9402985c3077e 0x8640df801b0de2 0x194c120808f04d2 0x20cc43a809502ae) (w 0x7bc377808112ca 0x13c1248626804b 0x6fc01280c312ce 0x9a413682190036)) (q (w 0x1bc43298241011e 0x254419815712ca 0x2040f786ef10ea 0x960cc859a8037) (w 0x181c3808275068d 0x14641df8249004a 0x2740ba85610d56 0x55c378865302fe))) (q (q (w 0x194c114883310ea 0x219443a81570de2 0x734419821d04d2 0x1bbc4b2801b043e) (w 0x6e3f181ef0102 0x11e406385f901f5 0x6c38140258696 0x16142c380fa8037)) (q (w 0x206156839e809f 0x155a04ec4330aed 0x146427384e50082 0x30e0f382da8083) (w 0x106a086c4c90439 0x149c38941ef82fe 0x6e00d86ea83eb 0x1b2a114c0a50755))))) (q (q (q (q (w 0xfb438442418efa 0x9560c483bc8497 0x85212ec30b0539 0x9ce21c8429084e) (w 0xa0e0b6817f023d 0x1aba0fcc77303f1 0xe6c05b42879072 0x6a05bc4c7072a)) (q (w 0x220c3c24293866a 0xab61b08310853b 0x14ac16dc5130035 0xc2c42b430d8a32) (w 0xc6e18d801a866b 0x1c6a1a5c0930d19 0xae41a5435191b6 0xef6297855886a7))) (q (q (w 0x66645781990d75 0x6660cc823d0b9d 0x1a720f5c1eb0035 0x24c35043c98126) (w 0x4460888438879f 0x5c00680150715 0x7960f2801a87ab 0x6a1cbc3970035)) (q (w 0xae41d1427784ee 0xf86185893887af 0x2021f1c2eb0e09 0x16d42c283eb0046) (w 0x17f42cb859911ca 0xf963fa801a8103 0x1a22000c5ab0001 0x2182068c83301a2)))) (q (q (q (w 0x6a0fbc1f7029a 0x14bc27881f383e6 0x8f40a343f38a32 0xfd62cf81478616) (w 0x22142d643ff8676 0x1eec0b383410756 0x35a200c295112a 0x1a4445f81e309ee)) (q (w 0xcfc19486a10d0e 0x1464200801b0a76 0x1a540a3859b0b3e 0x35e34986a70c8e) (w 0x1a3406b89a70d4d 0x51e153845a81af 0x1a4a1ffc3ff01ad 0x35c1fa83310f76))) (q (q (w 0x16a41a083ff0036 0x129c32a40d78d4e 0x59c00043f58012 0xb8c344858f10ea) (w 0x13f2000c68705fa 0xed404643ff8aca 0x151434c8009122e 0x156446d86a1020e)) (q (w 0x98c41f83fd1302 0x99c1ff801b0b56 0x434886f30d86 0x1a1c19e80d10682) (w 0x1a2414c86a701ae 0x1a2414c888d05c6 0x3ca000c0d705c6 0x12241d981b7051a))))))) (q (q (q (q (q (q (w 0x1a842d5896a811b 0x1f3400d808d056a 0x1a1c06580db0266 0x191c34a88d705a6) (w 0x434682b101ae 0x1a3446b80d681a3 0xff434341078002 0x34434886a7020e)) (q (w 0x81c1b582fa820f 0x99c27e864d0a7e 0x9ac46b86870d86 0x6c353835f0652) (w 0x1a8406b868d07da 0x40688691020e 0x22d2000c6a70556 0x170c029811f03be))) (q (q (w 0x41e06d863681a3 0x6a0dbc2910a45 0xcec00d41df8ffe 0x99e000868e840f) (w 0x255a155c2910035 0xaac2ac43fd857e 0x6a155c5190a76 0xc2c2f740d381a6)) (q (w 0xcee19d89210b3e 0xffe39182eb0da1 0x6a128c2510035 0xf1400d422d845a) (w 0x8a400783aa878b 0x100606788888453 0x6760ce83030745 0x6a196c32d0035)))) (q (q (q (w 0xc9c00d43398672 0xcce199801a864f 0x6a154c2a90035 0xc8400d41e983d2) (w 0xca6194801a8643 0x6a201c53b0035 0x94c00d425984b2 0x101629e801a84a7)) (q (w 0x8ca12bc2570035 0x8dc1184233846e 0xa96152801a8463 0x6a19fc33f0035) (w 0x1bc00d422f845e 0xa86150801a80df 0x6a121c2430035 0x1ac00d424f849e))) (q (q (w 0x1b6036801a80d7 0x6a203c54d0035 0x22dc00d44098aa2 0x1036463801a8817) (w 0x6a02bc0570035 0x8dc4b2441b8c42 0x98e11b8262883f 0x6a135c26b0035)) (q (w 0x232400d4421917a 0x10ce443801a8853 0x6a10dc21b0035 0x194400d41398272) (w 0x10fe476801a886b 0x6a1aec35d0035 0x153c00d4097812e 0xfbe1f7801a8893))))) (q (q (q (q (w 0x6a076c0ed0035 0x180c00d445389fe 0x8de11b846088ab 0x6a008c0110035) (w 0x13b400d445988d2 0xa7e14f801a88bb 0x6a009c0130035 0x158c00d420f841e)) (q (w 0x2ee05d801a88c3 0x6a234c67d0035 0xcec00d4007800e 0xcee21084ea8037) (w 0x12e405804b0d65 0x19321e7c3cf0ec1 0x5400680438086 0x5c426582728843))) (q (q (w 0x138c43b84e10a52 0xe7405b41719252 0x9ce1728738816f 0x1912235c1590e45) (w 0x100c278446d85ca 0x1082240c1f308f3 0x24c34c4017802e 0x123604986a48843)) (q (w 0x1d42247c30b0331 0xb5c3e881c7000e 0x124e0ae84a4800f 0x16c2069c1e501a5) (w 0x5120d5c1ab0382 0xbac35741c18502 0x16a41a088330d52 0xa0636380930d0e)))) (q (q (q (w 0x1aca247c58f091d 0x3ea140c281050e 0x17f414b85f90066 0x3f43004033877e) (w 0x3f61fb8063010a 0x60403b84a70135 0x50c0ab85f30c7a 0xdc41bb88c10276)) (q (w 0xa542fe82970bf2 0x236c02f409b8a5e 0x1dc02684d880bf 0xa1e15f87ec809b) (w 0x102129c51904a5 0x152020c39111e6 0xbb438343f78aa6 0x7fa02ac0550d9e))) (q (q (w 0x12407a81ad0862 0xe1629581cb070a 0x14ac148884f0ab2 0x8f423044318396) (w 0x24c13986a6892b 0x56e0ad828084e7 0x9ce13985e30ecd 0x9224bc0930ecd)) (q (w 0x9cc38f877f0d06 0x12740ef87b8893b 0x241424a80288953 0x19ac16180ed0652) (w 0x6cc14482690ea2 0x22e441988750682 0x1c7c3bf8683018e 0xa624e87b904e6)))))) (q (q (q (q (q (w 0x3340d9c2e90d4d 0x9cc38f84a904f2 0x12540148766892b 0xfdc18686248053) (w 0x1ee401487b3039e 0x9cc38f8739093a 0xa4429788da8053 0x1c7c06a8006861b)) (q (w 0x1d9c0d9828104e6 0x7c2003c7390052 0x1d1410c87cd02da 0x1a0c1bb80bf1066) (w 0x9cc38f81c70212 0x6ce0148007051e 0x744159824901a1 0xefc044874502da))) (q (q (w 0x15cc1bb80bf05a2 0x1dfc34181cf0532 0x9cc38f80070212 0xcc3dc40898052) (w 0x1c7c3bf8683087e 0x2243d9828104e6 0x1a9a014c0290366 0x1e00380290126)) (q (w 0x1c37382eb0e71 0x1c4c686e68053 0x1e01486a7092e 0xa02014c45701f9) (w 0xe9425040898272 0x3f61998280817f 0x16720c9c1930501 0x6ce2cf830b0ce2)))) (q (q (q (w 0x1a240e8c2e50d99 0x9ce17086cc83e3 0x24c0f843338da2 0x24c34441f18666) (w 0x7a422943338666 0x10fe02386d0874b 0xdd6003818f06e9 0x114e14f81e904a1)) (q (w 0x1a22bc5a7000d 0xc2403444958b52 0x1c2d483dd060e 0x1d92034c0e506ea) (w 0x1912183c709007e 0xb2c16480690586 0x73c23c861a80d3 0x472184c3890376))) (q (q (w 0xdd638487530cc6 0x47223cc52f1181 0x125e35286470d2a 0x1276185823d0c69) (w 0x1d5a1e4c3c90eb9 0x23e442b44218842 0x12a604986d08943 0xc2c0cc84a10939)) (q (w 0xb420ccc58f08de 0x1286382817d11de 0x1c3a100c2010371 0x1d9225dc7190ae2) (w 0x824045448d891a 0x8263f580068117 0xa0225fc4d3000d 0x53c14044c18922))))) (q (q (q (q (w 0x130e1af8006829f 0x962262c22f062d 0x240c003426f84de 0x13364a582808993) (w 0x1a1f0c23d07c1 0x200400344cf8dee 0x114011895289a3 0x11f447285f90826)) (q (w 0xe0e1c1876c808b 0xc42c482b11269 0x134e2d280068827 0x7a156c22d0559) (w 0xa0c0c585cb044e 0xddc0b687450512 0x89e05084c4803f 0x9c2191c3230501))) (q (q (w 0xc9c1404271851e 0x13164678006864f 0x1072055c16d0155 0x191c32d84d585d6) (w 0xe041b983710156 0x24c23988c111ca 0x6c402240ab88fa 0xbac36582990a4e)) (q (w 0x11f42da88c10472 0x1a3400380ab0682 0xa0a022c7050126 0x220c20c836d063e) (w 0x1f41a3436d88fa 0x136c040836d00f6 0x4dc303804505a2 0x21142c283eb0156)))) (q (q (q (w 0x165c23988c111ca 0x11623e823901de 0x1ee04883dd058d 0x1f600389830929) (w 0xa7c03581e904b1 0x147c00f406b810e 0x11c423d81a3003f 0xdc41a1812f111a)) (q (w 0x2061d98489052a 0x12241d9801f0315 0xa541b88343111a 0x249c1fa8110803f) (w 0x183c00f83d3084e 0xd0c097863f011a 0xecc244829506e2 0x105c2b0401f8102))) (q (q (w 0x1b2c0d8801f0a62 0x1c141b882eb0682 0x195c385871f052a 0x1f438380930d1a) (w 0x15841f588f6803f 0xa6449f8417094a 0x4ac319847b0796 0x1f438383b30512)) (q (w 0x372040c6570e8a 0x10e42328023016a 0x21e213858d124e 0xf1c13b85bf10ad) (w 0x6b40c1822a8157 0x62c05587190a36 0x1c2c0d8810d010e 0x4542e0812b0bba))))))))) (q (q (q (q (q (q (q (q (w 0x1582043c2810cae 0x12c40d1855f0a2a 0x21c25781408157 0x20cc44683410156) (w 0x4bc040897910ea 0x1c7c1d987450512 0x1c7432b870b0126 0x7c03e8707008a)) (q (w 0x4fc4a8401f8d96 0x1a341f1801e80fb 0xbac39b401f8126 0x1dec0aa86e50103) (w 0x1f3404986a50cfe 0x1b82043c3bf0766 0x6fc19f82eb12aa 0x235c14081c3038a))) (q (q (w 0x2ae04980010f9a 0x8e436984ad10e9 0xbac20e808d0b6e 0xefc04980010156) (w 0x25bc39940b58726 0x1c9409982b5067e 0x21c05a865b011a 0xa043e683bf0726)) (q (w 0x394206408791ae 0xf3c05d807b0c36 0x1d2c1e780690e96 0xc7c04740b587ca) (w 0x12240af84af0cb6 0x3763dd8895052a 0x1ec234806b05e9 0x2ec32282ad06ba)))) (q (q (q (w 0x1c84235824500d2 0x2d203dc281067e 0xf3c09c8069055a 0x2d619f83e50e96) (w 0x235c1b580dd00f5 0x7c0038045010e 0x304237843481bb 0x43649e82390e7a)) (q (w 0x50414c82eb0c15 0x4e41af80bb01ca 0xa6403e4111886a 0x1f417586ce80fb) (w 0x11bc25684ab0222 0xa0400380930002 0xe4c12f407d91ae 0x1b02079c28d01e6))) (q (q (w 0x62c124842708c6 0x3cc3ee4111823e 0xa0408684b902da 0x3ce02c81ef11ae) (w 0xc412d83d30221 0x444146836e8223 0x7bc086827f02f6 0x3cc20b84af00b2)) (q (w 0x446b828100fa 0x21c00380dd0126 0xdda088c01f008a 0x10e41ce870d013e) (w 0x3cc25781110aea 0x1c0498001021a 0x37403e88d70502 0x1f600f8045010e))))) (q (q (q (q (w 0x1f405a88cf07d1 0x374022808706d6 0x7c46b8281000e 0x23c136859080fb) (w 0x225414a848902be 0x21c26a807d0f76 0x7c06e8001008a 0xd7c39b407d8126)) (q (w 0x1d3c003809f8b52 0x7c022808700fa 0x24c04086a480fb 0x27c3a74087808a) (w 0x1c04386e504c2 0x1143bd867f003e 0xa0c1328064810f 0x4c41bb837102fe))) (q (q (w 0xacc38682490b9a 0x98c379406585a2 0x1b3c07f832b1302 0x3dc22282eb0dba) (w 0x70c0e382490bbe 0x235c140813300ca 0x1dac04980070002 0x23a411d409f877e)) (q (w 0x59c39e82650656 0x1f840e38745011e 0x1b4c3ed8893051e 0x8e4060846f05d6) (w 0x235c140809f127a 0x193a04fc0930002 0xdc01d82eb042e 0xee0b68894806f)))) (q (q (q (w 0x24c0008037013e 0x2ec24f8434806f 0x14a04fc6cf0272 0x27c14c88b5020e) (w 0x2d40a885c305d6 0x24c00087cd076e 0xcfc1f2847100ea 0xa0425a846f0b92)) (q (w 0xdac01b800711ae 0x73c04f407582da 0xecc17580bb816a 0x5b425a846f00ea) (w 0x446b828106d6 0x1d601b8093000e 0x37604982eb0001 0x6bc36d838f0611))) (q (q (w 0x124424c82ff002a 0x37446b8281006e 0x3ce00f807d010e 0x16dc36981cf0ee9) (w 0x13541df8393011a 0x3cc1f280bb0156 0x1c000836b01ba 0x1f401b833f0126)) (q (w 0x21c00f88d70502 0x249c0fd86f88157 0x171c0a881150346 0x41c02980d10b82) (w 0xa6410c88b5096e 0x3ea05dc9290126 0x249c16a88770b72 0x2ec175809e81a3)))))) (q (q (q (q (q (w 0xdac05a84d500a2 0x43e6810d00ea 0xa0401b80070126 0x7ec08a405191ae) (w 0x14c2e185c10492 0x106414c8219043e 0xbac36d809309aa 0x12cc02c889d01b6)) (q (w 0x11bc24c8491005a 0x2ac3e6810d00a2 0x24c000803700ea 0x21c03e88d70502) (w 0xec032402d803e 0x1dac1df87250cb6 0xdac3e6807b11ae 0x7c043800711ae))) (q (q (w 0xad43994037805a 0xee1df865b011a 0x1ccc13b85bf0599 0x135c01d4051867e) (w 0x1c9403d82fd00a2 0x1c46b828106d6 0xdc016801f010e 0x14632d81328077)) (q (w 0x16fc3dd83410ec5 0x1ccc390832b00d2 0xa041b5805108d6 0xefc0ea876b11ae) (w 0xb401b803b0e4a 0x1a00fc01f010e 0xab4003402d8fc6 0x35a01dc091006f)))) (q (q (q (w 0xa02028c093003e 0x122c0cc405984aa 0x8f416640658b3e 0x1c22034c59b05b6) (w 0x29400740758cc2 0x1ee18587f2801f 0x4a03ec03503ed 0x15f406140138592)) (q (w 0x27e0f2833a811b 0x6aa055c093046d 0x24c13840b5870e 0x30e1aa80068177) (w 0x1a06ec34f000d 0xd9400340f386ce 0x3fe1ab800681ef 0x1a083c359000d))) (q (q (w 0xd84003410d86c6 0x4460928280800f 0xa0208ac1230501 0x1264140411f824e) (w 0x39e07382808247 0xa02071c0e30501 0xcbc14040df81be 0x49e19b8280824b)) (q (w 0xa02095c33d0501 0xcac140412f863a 0x4ce0c882808263 0xa0209bc18f0501) (w 0x3ac1404139832a 0x396072828081d7 0xa02037c06f0501 0x61c140406d80da))))) (q (q (q (q (w 0x5061a68280827f 0xa020aac27b0501 0x624140415f832e 0x5b619f828082cf) (w 0xa020bdc3390501 0x52c14041498292 0x5fe09681a08297 0x134a096c12d0781)) (q (w 0x61e2ab81838a8a 0x62607280df0c85 0x179c2cf848b1055 0x134c06284948317) (w 0x3ac0718642818b 0x24414f8222831f 0x57c15380b08323 0x16c03783a50122))) (q (q (w 0x47c14f80130c86 0x16e19381150222 0x184153806d0161 0x65630f869280c3) (w 0x8520cbc16d0b39 0xb5c16880db0566 0x15fc05e83128343 0x68e2618456817b)) (q (w 0x8bc009811f062d 0x198c019411f864e 0x11bc44d41ab8ea6 0x6ac3b280ed035f) (w 0x1d8416982b10e76 0x6ae16b81cf038e 0x198c3b28025008d 0x5b41f240478ea6)))) (q (q (q (w 0x6c60e781c70ec2 0x1182024c04903fd 0x68422f875b0246 0x5c41f689290736) (w 0x32c06d87530cc6 0xb44158873b0262 0x124335412381b2 0x1262d180ed0556)) (q (w 0x4c40918761097a 0x36416882b10e76 0x157412485fb008e 0x198c0d580cb01b6) (w 0x23dc4bf40ed8ea6 0x13c43ab83910832 0x100c01a81a508de 0x71c3b0816d07ca))) (q (q (w 0x185c07681bb039e 0x198c023855d000a 0x32c06d80d90ea6 0x1bc32140058356) (w 0x4443b083ed023e 0x17ec0a4814f0092 0xacc39d82490262 0x198c16882af0562)) (q (w 0x1d9424781b10ea6 0x32c00281930066 0x6ac06080d901b6 0xc52002c7530cc6) (w 0x25b2023c14b0486 0x1b40a74005800a 0x3c42854049831e 0x48e036814a81db))))))) (q (q (q (q (q (q (w 0x5c63b0839503e9 0x18f208fc11f0e75 0x5c3ad40838106 0xc3c233844a834b) (w 0x3fc04841ab87aa 0x1436841b1820e 0x70e1618732800b 0x1cda0e3c1310b3d)) (q (w 0x2fc01441d585ce 0x10b4033838c8053 0x1b940ea848c817f 0x53a040c6e50102) (w 0x115a0f2c06f01ca 0xe140db41ef897e 0xb2c164864083ef 0x7fe145859683f7))) (q (q (w 0x1cda10bc2c11061 0x243c10b421985ca 0x5cc25a42178af6 0x8ae06184568447) (w 0xc4a117c06d0121 0x53a11bc327022a 0x130449c423b88de 0x1cca121c59f0916)) (q (w 0x8da122c3cf05ca 0xdac122410d821a 0x91609c8090846f 0x1d8212ac02d0e65) (w 0x8de3998237005a 0x96e33681150121 0x24e212fc06f0c35 0xda130c14102aa)))) (q (q (q (w 0x6c424a4265857a 0x676185819c84e3 0x9de005823508a5 0x1562121c16d0485) (w 0xca42a283e1107e 0x1f44399874b0346 0x36412a87610532 0x9ee12182370e32)) (q (w 0x1a8413fc2eb0e65 0x1b8412a87610126 0x9fc370427b84f6 0x9ec04986a11172) (w 0x90e12182550ec2 0x123c13dc19307ad 0xa06262873284ff 0x1f64141c2eb0dc1))) (q (q (w 0xac412180930d42 0x8dc38c82810e96 0x90e12a87610e66 0xaa415081c304b5) (w 0x1d8407e80dd06fe 0x9563b0815b0387 0x19e41e282750dc1 0x1ec411b87190eea)) (q (w 0x9543a587610486 0x1cca12ac76102b6 0x12140e9425b8986 0xac43ba86790b2e) (w 0x1ec42c482370e32 0xd0412d874b0486 0x53c088825e83a7 0x186a12dc3270292))))) (q (q (q (q (w 0x96a038c07101ca 0xc9c135807104c2 0xa0c35040718326 0x1d2c39982750126) (w 0x1dd433c81d300e2 0x24c35082430f62 0x1c611b871904aa 0x94a023c115008d)) (q (w 0x20ec43e822d0376 0x1a8408b841b0122 0x70c0998139027e 0x11f407e82370e32) (w 0x1c412187b10ec2 0x45c077874a822f 0x45e03882430f62 0x45c11b801f00e1))) (q (q (w 0x374097831080e3 0x1c6428e86e0822f 0x1c412187b1046e 0x24c17586a080e3) (w 0x1c409cc02d0ec2 0x19e401240718e66 0x1c6412187b10eea 0x1c63708071046e)) (q (w 0x1c20a2c4bf0289 0x32038c7330272 0x110a09cc14102aa 0x1ad403841c38762) (w 0xdc117814e83a7 0x434048422d821a 0x160c279422f84ca 0x5040aa8856846f)))) (q (q (q (w 0x1902121c0710d6a 0x1c1a129c0890222 0x1bc12982558f82 0x64c121814f0292) (w 0x90e03885270d6a 0xc9c129c8b10e0d 0x224129425b8d6a 0x90c07280df0c82)) (q (w 0x37e03886b504b6 0x90e0a081550e59 0x5ec117425385ca 0x1bc35e8441045f) (w 0xb94129814f00da 0x149c06f80e702f6 0x37e038858f0326 0xbc09e85f503b1))) (q (q (w 0x13743c980210996 0xbe1ca857109c6 0x165424285850449 0x111c0e281d70b32) (w 0x193c36986cb03b3 0x96e3ef814e84a7 0x37c35b81d104a5 0x74436540df80e2)) (q (w 0x37c1a480710f96 0x5b42cf40df80e2 0x97e3728253891e 0xe8a130c12b0b3d) (w 0x5b40d942658326 0x91a13ac76504d7 0x4240e782478532 0x9d603880df04ea)))))) (q (q (q (q (q (w 0x37c12982190e39 0x86606f825f04ea 0x213c03883850ca9 0x72c06f87650a56) (w 0x1d5a129c0710432 0x1c4295887f04fe 0x97c0c1865484bf 0x86412980710396)) (q (w 0x9841f686ca8307 0x8640c186e5091e 0x8ba06fc07101be 0xc15e80890092) (w 0x84c27d404982f6 0x151425f85590b02 0x24417c80f708ae 0x724024816702be))) (q (q (w 0x1c24293859908de 0x1d9406f807103a6 0x73c054897a8093 0x9842d087090a32) (w 0x1a4c024848f02da 0x5a024c07101be 0x10a00bc14102aa 0x53c05c804381d6)) (q (w 0x57c00b80890246 0x1a4415e822f00da 0x1ad4346817b0f82 0x24c06b848d0a4e) (w 0x2a606b86a4802f 0x1c406f80170091 0x14cc4278384802f 0x5c20f81cb077a)))) (q (q (q (w 0x984125404980e2 0x5c0248765091e 0x24c054404980e2 0x37c03880170692) (w 0x12a434440178092 0x5e06f80170093 0x1c243a986630049 0xe8c0e08494804b)) (q (w 0x1d5c15c80b989a6 0x9740e780d9119a 0x37e01287650e12 0x37c06b80cd11b9) (w 0x9638480250eca 0x3360388017014e 0x37e067852710f9 0x5c0668693090e))) (q (q (w 0x2b40bf40cd80e2 0x26445340f78746 0x170c31c805300ee 0x11dc064862280a7) (w 0x7402981510492 0x87c07a84e3035a 0x14ac0e5887f0efa 0x107c3a986630212)) (q (w 0x261c2ad401d8036 0x11dc1c2816f02a2 0x14ac3be887f1112 0x72c06788770736) (w 0x9740b280f680a7 0xed416c8495089e 0x1df43ab80530eba 0x1d4c00e80d710fe))))) (q (q (q (q (w 0x6c295841f0396 0x5c01280cd0eca 0x3cc048401d80e2 0x134c24a8019097e) (w 0x9610483708033 0x14e2c082370bed 0x7404cc2990049 0x32610481e2803b)) (q (w 0x1b4c00b81f10d96 0x1c400e86d10c9e 0x64c0c48148802f 0x75c3e38224803b) (w 0x1a4c42c8795038a 0xc9c044805b003a 0x1c2418387c10e76 0x149c2c787530cc6))) (q (q (w 0x1c40b88757041a 0x1214017401d802e 0xbe1ca81dd0b66 0x1a4a02dc21107fd) (w 0x5c038805b01be 0x5a00ec01d090e 0xca40d9405b80b6 0x16c349826b03f2)) (q (w 0x743b2801b0e12 0x7624782648037 0x1c8c29582e300e9 0x6e03880170036) (w 0x149c33b865b03b1 0x1b4153805c80b7 0x43401b829f0122 0x7d201bc3270326)))) (q (q (q (w 0x39403781e9125a 0x1c3c031803703f6 0x16c32b8707005e 0x149c10886770f82) (w 0xc9c086803a805f 0xf44178802e8077 0x1a42017c2eb0e6e 0x24c29387c1098a)) (q (w 0x24c01780a902b2 0xbe03880170036 0x16e17583ed0dfd 0x176017801700e2) (w 0x5c24b81290d19 0x6c02e802f0126 0x123c114814e805f 0x211c060816d0326))) (q (q (w 0x7202ec72910e6 0x1c9402e82b90192 0x24c06b865b0e5e 0x17611e8198803b) (w 0x24c06b801d0dfd 0x1c400b801b005e 0x196c39281e2803b 0x2e41a0848f0dfe)) (q (w 0x35c00e8303092a 0xbc00d80710126 0x24c06b82eb002e 0x16c00b802f0036) (w 0x1c4049802f01ae 0x8ea00bc01b002e 0xb4366401b8182 0xbe0168736803b)))))))) (q (q (q (q (q (q (q (w 0x132202dc18d06fd 0xfdc3834075850a 0x2e63e586ca8123 0x3260ad80fd06fd) (w 0x5c268828b10a5 0x102402d40cd80e2 0x3243e080910636 0x33406182e100ea)) (q (w 0x16e03880170a4e 0x7602d801d002d 0x1f0406e80c30e41 0x6dc2a284570a66) (w 0x16e00e801700e2 0x16c36682e10171 0x1cdc00b8071003a 0x1c1a00ec017005a))) (q (q (w 0x16e29987c10f96 0x96203ac415030d 0x2c40aa82210a82 0x149c03a806d0756) (w 0x3f40cf82a300e2 0x5c00e81070362 0x1d4176805a80eb 0x5c00e80dd00e2)) (q (w 0x844458805480b7 0x5c06e801d00e2 0x32200ec49500b6 0x74017405b854a) (w 0xebc166401d802e 0x374032819d0606 0xbbc00e837906fa 0x1b8c2a1402f802e)))) (q (q (q (w 0xe3422840658756 0xf5424e800d002a 0x33c44485430852 0x1fcc245846f091e) (w 0x35c17b807b0f86 0x5c0838379005e 0x5c0168495003a 0x2b40a383aa805f)) (q (w 0x1d4176805c80eb 0x125417981b106fa 0x1543b9885680bb 0x844247830b047a) (w 0x37417980d705da 0x24ac0a74075892a 0x1dcc25d40918246 0x9dc0488055019e))) (q (q (w 0xeac28c82d9014a 0xdf403a85a1015a 0x37408381b101fe 0x1c4149805d092a) (w 0xbcc06b82ed0422 0x15600e8017005e 0xc2c11e83ed10ad 0xbb400e805500e2)) (q (w 0x1682017c017005e 0x1541be802f00ca 0x7624a8017003a 0x5c00e83790929) (w 0x1b3404c8722802f 0x1d941e8843e803b 0x1232017c071002e 0x1c400f88c305ca))))) (q (q (q (q (w 0x7600e802f002e 0x2da017c1370075 0xbc1164055838a 0x17625e85a2805f) (w 0x2240c484bd005d 0x154c384406582da 0x1cec161806480eb 0x29c349872300ea)) (q (w 0x196349801d00e2 0x19405380a30e11 0x197c38440658d26 0x1a4a03ac071002e) (w 0x1960328075014e 0x16742cf84c108d1 0x28e26184cc80eb 0x296032801f002d))) (q (q (w 0x1304006801508d9 0x101c10382610916 0x29e052801d01ce 0xbe2021c0e30085) (w 0xb9400040a7814e 0x223400e80a5014e 0x10c403280170532 0x11ec068406580e2)) (q (w 0x73c41d80d51252 0x16742608670814b 0x294384816d04c2 0x5c03286630ea6) (w 0x142a00ec01d00e2 0x159c078815300fe 0x1d5c3ae82230846 0x11fc4888927021e)))) (q (q (q (w 0x120c067886f0c56 0x19400b801d02e6 0x19400b89670ea6 0x19606a88dc803b) (w 0x7603884310039 0x5c34481d1003d 0x74254801d0da2 0x8441ff8692803b)) (q (w 0x296106870880ff 0x29e00b88c300e1 0x1ac1ec40ad8eca 0xbac352406b8222) (w 0x29c39b801d014e 0x72053c0ad0126 0x1ac0d2407f80fe 0x28c01d83130ce2))) (q (q (w 0x5b404482c30986 0x1ac126873a80d7 0xe2035c7230212 0x25a40a9839d038a) (w 0x82c1e687f91076 0x1d4c06a806b08fe 0x29c00e807f014a 0x102a01cc071002e)) (q (w 0x7a035c0890086 0x11aa03fc01705e2 0x7403f805105c6 0xe601c807f814e) (w 0x1e18b80070461 0xe4052c3ed00e1 0x1c24106801c8073 0xbcc00ec07f0072)))))) (q (q (q (q (q (w 0x14ac43c82408073 0x1fc201cc03900e2 0x1df401c801d06d6 0x1c1201cc0710a56) (w 0x21e4365807f85ce 0x1c4004801d00e2 0x29c1768332814f 0x1c4004801d0072)) (q (w 0xe609f82448013 0x15141de828506fe 0x4bc06e84cf03de 0x1b2c03f801c814f) (w 0x8ac382407f814a 0x1fc29588370a8a 0x1fe0528071003a 0x1fc139801d05da))) (q (q (w 0x240fb407f803a 0x1d2004c07100fe 0x74004802d01fa 0x1fe174873680eb) (w 0x1a9403281d50dc9 0x1c403a871d00fe 0x15421d4065803a 0xbcc17486cc80ab)) (q (w 0x13441fb4075803a 0x1c140388075003a 0x1d600e806505d2 0x36444e80550ff1) (w 0x17dc11c84c7007a 0x3b201ec70508fe 0x43c38a870f0846 0x5cc200887b1222)))) (q (q (q (w 0xf445d868d019e 0xb400b847f00e2 0xf60328075003a 0x15600e82ef04cd) (w 0xb84032c4c10e59 0x1d63f9832d0916 0x18c42f0896901f1 0x88c087849302ba)) (q (w 0x4b4067862b08be 0x15403a817308de 0xcb400b87f30916 0x72004c01d0012) (w 0x2601e8009060a 0x1c400488c3002d 0x5e15082348013 0x106a00ec40f0755))) (q (q (w 0x267a01ec0fd008e 0x1c12023c59f0982 0x2202ac6cd05da 0x1344383407189ae) (w 0x1fe177868e80eb 0x22052c1ed0011 0x13a400440ad89e2 0x2de29c80088163)) (q (w 0x2205cc4050011 0x1c41cf40c3874e 0x1c603881da8193 0x22066c4ef0011) (w 0x86c00440d183c2 0x37e1fd800881af 0x22072c1e70011 0x34c00440ed8a0e))))) (q (q (q (q (w 0x3d6280800881a7 0x2207bc14d0011 0xd400440f98ada 0x3fe0de8008806b) (w 0x22086c5550011 0x1044004410f8a2e 0x4be09a80088253 0x22074c0e90011)) (q (w 0xe5c004406780ce 0x4de1bd8008826b 0x2209fc23f0011 0x66c004408d811a) (w 0x1f603e8008828f 0x220a4c3e50011 0x27c004414d87e6 0x53e1f78008813f))) (q (q (w 0x220a8c45d0011 0x1124004415383be 0x5760f9800882b3 0x220afc4030011) (w 0x10cc004416588b2 0x5be0f5800882cf 0x220b8c4810011 0xff4004417f850e)) (q (w 0x10602080088307 0x220c2c1850011 0x2fc00440298052 0x2610b8008817f) (w 0xd407f80410199 0x1822020c4190252 0xd40fe4187816e 0x63645c86cc8313)))) (q (q (q (w 0x43a0ccc3010e41 0xac12c410f8406 0x95c00580168337 0xf6c01583a904b2) (w 0x542005c035015a 0x5e0b782a50336 0xf12056c0a501fd 0x43a01cc7470072)) (q (w 0x8e408e40ff897e 0x844040410f88fa 0x1c1408780388337 0xe607f865b0e6e) (w 0x1a3c099803d00ad 0x2bc39080d501ba 0xfc25187471012 0x1cdc38286cd08fa))) (q (q (w 0xdac01c865b0e4a 0x49c26880468073 0xe601c870511ae 0x142405e403d85da) (w 0x11e2a280dd007f 0x2be23e88e30231 0x3042bf84230879 0xe44057800902ce)) (q (w 0x57409a80cd0a32 0x32004c0f7006a 0x53400583890186 0x2e0ae80350a32) (w 0x59c0c182c11182 0x49413e80c101ae 0x20dc0238720815f 0x1af4004852f0602))))))) (q (q (q (q (q (w 0x1cdc01a80f700fa 0x1ca418680ae8013 0x49439b80550012 0x1ca023c039059e) (w 0x1cdc00483190516 0x1ca4437807e8013 0xf402386cd0012 0x18ac14e40098072)) (q (w 0xf0c0d5844d02e6 0x1f4177810504ce 0x5fc24a83df020e 0x194096810b08ce) (w 0xcc43f9848b08de 0x2601a80390012 0xe6004801f0e45 0x2401ec2f108d5))) (q (q (w 0x3bc39040478072 0xe40ae8737012e 0x44400380bc80ab 0x1e0c1808d085a) (w 0x15602a84790e6d 0x154032c18d0e45 0x9ba023c0470012 0x248c12b840701ae)) (q (w 0x5940a4813707f2 0xd40af815d02e2 0x42c0a3859c80ab 0xd415e80e90c92) (w 0x42c00a40738306 0x4bc03e81890716 0x560c1803501ee 0xa2425384890105)))) (q (q (q (w 0x1c8428f87db068a 0x1ca4039854b11b6 0x1b340738295002a 0x15432d846b0e46) (w 0xe4004812b007a 0x220c3944015808e 0x1c8c39781770052 0x3b41c888f708d6)) (q (w 0x54032847f014a 0x3d2004c0390012 0x37408b80bd036a 0xc8c0034015806a) (w 0x1e01a857f01ce 0x6c201cc42b027d 0xf6152805b00c2 0x217c34a864702c5))) (q (q (w 0x14bc12a817d008f 0xbcc0cd84d1007a 0xf600480ff00b2 0xd41da80bf00f1) (w 0xb2c033860080ab 0x18c15c8089006e 0x26c0788382806f 0x42416980c10236)) (q (w 0x196c392811c80b7 0x11ac01b808100c3 0x1c140948211006a 0x15dc05a86ac806f) (w 0x36c0658475090a 0x1cbc21282d30b2e 0x5f4108865b0516 0x19402d837480cb))))) (q (q (q (q (w 0xae403180290102 0x1c1401b817d08d6 0x2407f8059007a 0x542014c2110bee) (w 0x4540a5802b049e 0x242015c057053e 0x94413b849b0282 0x41c0d880b900da)) (q (w 0x5bc07e8011002e 0x134407f8059054a 0xc0403a40118012 0x9343a740178e3a) (w 0x5c0be80470152 0x2426880290022 0xd2c384401185e6 0xae183802a802f))) (q (q (w 0xaa008c01108d5 0x79406f402b864e 0x4a41218327006a 0xde0b780ff00b2) (w 0x1c84145809d1011 0x196c14b85fd016a 0xb4416980210196 0x8442fb803702fa)) (q (w 0x1cda010c7370e0a 0x44382802100c2 0xca008c0090052 0x1cdc366865b0e4a) (w 0x542008c0110e0a 0x1d1c39b40218a32 0x1b6a008c7050022 0x35c348402982aa)))) (q (q (q (w 0x11aa01bc0c1019e 0x44178801105da 0xe2408583d4807b 0x574066807d0312) (w 0x4d405c80f7006a 0x5040918270808f 0x11c15f809f0142 0x3dc092815b006a)) (q (w 0xe6400a8720808f 0x1f4023852f0f82 0x38c0b34015824a 0x1bc12d40478582) (w 0x1b3c305858901d6 0x162415b4057808e 0x11bc0a081550b26 0x56c00580570006))) (q (q (w 0x2e092804709a2 0x28406983f10db5 0x56c1d5800f0296 0x55449180d2801f) (w 0xc00740478282 0x2c15f8455008e 0x4940ad803509a2 0xc0405387208007)) (w 0x16d2001c0150006 0x13444058691019e 0x1c003090e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139100503080984),(1,477899867967427294730040164448),(2,864783494277496885),(3,56523960590063449932144668),(4,12214648929),(6,14631403653),(8,138550680387686),(9,981888085410471980),(11,105565197107252),(12,905324140683903072),(13,6936696424627225985045),(14,8117486236718087667808),(15,12080390209),(16,882798443012866092),(18,532528),(19,8117540284864371687520),(20,8154442757663808094236),(21,23020881123849506174956602787733612242729007677468),(22,1581239),(23,544750443698973216950442098716),(24,974901),(25,562986240862134278),(26,1859686),(27,6678405933715008233493),(28,120410953105510),(29,842270996517191708),(30,138550680297574),(31,4827787958159051232478474454581350),(32,761198503824990281),(33,6678451021395375169564),(34,98964435902529),(36,105564391800872),(37,58035117733961951493972012),(38,10847144922638604115985),(39,1783494180170465346),(40,139100301754433),(41,7969804171896079056948),(42,7933005268139813683296),(44,95668316930076),(46,9335115456374825811996),(47,267417113706356050573987610630),(51,124258304204933),(52,76473265935712872613806124),(53,56523960527012502910107676),(54,79724055724060),(56,10773096719422698307588),(61,1139531115201470560),(62,110513066385510),(66,968384432145981542),(67,138550545489985),(69,8781695138456392818790),(71,2324550987356571828230),(73,532505),(76,532521),(77,37782695296021511012581400),(81,8080520683831348838428),(82,12148088997),(85,7083878516217344237593),(86,129754520166502),(88,129757943185604),(89,851279839670779932),(91,16980484301),(93,3542067625268091363356),(94,8338892196103197253810),(98,103),(99,14647012061240600272902),(100,1459208065542299652),(102,127558517031076),(104,761199607564877926),(114,116010624786578),(115,99516071190556),(118,107763482263654),(121,12819292319),(122,118210990227558),(123,15638012006),(124,139103791849574),(125,1783483732595408962),(127,11745435750),(128,14362263559),(129,79791797634489647120973828),(133,124259512262803),(134,108863933456486),(137,549474892626935839),(142,562986240862167046),(143,58035007116514368512426012),(148,15637749862),(151,139101979877478),(152,139100906020892),(154,1062960025125568556),(156,121504961134620),(157,1806001730732261442),(158,1751958535203815490),(159,14094319718),(161,1824016129241743426),(162,1076448831896076384),(163,139104127500435),(166,1017921280072982637),(167,16980074540),(169,16980123692),(172,139099563147308),(174,12148056108),(175,16980484140),(176,7084410014100092207265),(179,846776247694557228),(181,8388845588),(182,139100904849436),(183,11342749740),(188,32040076422541273087885342),(189,103915995889692),(190,102266795630643),(194,115461003321446),(195,139104127500466),(197,1139516270988230684),(199,7084364964907463475228),(200,574464933171080219927644454956),(201,88520954478620),(202,7084234340173814956085),(203,139104058966044),(204,102266796220461),(208,262470491963644313353777725446),(209,15973441719),(215,14831493140),(225,12027808616896059334728),(227,139102986395676),(242,66497856775236381344890908),(248,12148080680),(255,1135009372893585500),(256,68310876614821645363994726),(258,100616656707686),(263,6936791021114149085228),(266,262470491963644302907209203716),(275,68312389328910379384070188),(281,102266259726381),(284,753731),(291,3542067618670417510424),(292,14499438098204019703812),(302,1139532214645293120),(305,11476983853),(316,29140078370836),(317,990902429208543260),(331,1024077),(333,549471593689333786),(354,109413689352324),(358,981896881436541108),(384,8389091373),(389,139103053766752),(391,14362935495),(400,103916399665196),(402,139102986395829),(403,103916398542876),(410,9335047908976948412468),(424,2190680990948923155772052043137030),(425,8006792250477536354356),(429,120960776274016),(436,7933005275835791097952),(452,108312768168068),(454,116009349562500),(457,434181),(464,139104060285024),(465,120960775880800),(469,120960239009888),(478,68726859104301),(479,434195),(484,117660630319190),(490,14631403719),(499,12396707466273219805200),(517,842272647127662636),(519,114912656949392),(521,68723973513269),(526,11274821639),(527,105556404969513),(528,109964048924744),(543,9298023796643555967004),(565,12886392984),(582,138551351246972),(583,139103052759068),(586,190),(587,1134990672538214424),(592,837769598330011693),(607,16040452198),(609,12819325111),(610,1532087),(616,1581243),(617,238),(620,10847144908894574551048),(636,11073396756),(667,58035376132517817715196052),(692,10201096245),(738,3252489),(748,3252551),(757,64684615462110249345261593),(764,1024107),(766,1024091),(775,3252549),(820,3557179421),(862,12148170884),(902,14647012061241271173124),(918,14631403702),(931,8389042205),(953,32439150026777),(978,12818325545),(989,4362584109),(996,864796144299327633),(1000,3959857172),(1005,35738289020969),(1029,8389091357),(1049,4362584105),(1067,119860459110452),(1068,3557064729),(1082,4362412064),(1092,6174728212),(1120,8389492833),(1135,64877025083414),(1136,8389361709),(1138,8389361732),(1139,864793387331919892),(1144,819747494715301908),(1147,6174728260),(1160,53331817111577),(1167,1677885447),(1182,548884),(1187,119988322805682997972582406),(1212,810740296265924657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x11aa005c043031d 0x24008803d0006 0x23941c8814c8007 0x64c09c81e4801f) (w 0x39c0bd81670d7a 0x1e15e8006802b 0x2400181990029 0xc00a80070022)) (q (w 0x4a003c0090022 0x83c070838d044e 0x57415e840b0afe 0x5624381fe8027) (w 0xd400a83210025 0x23840088003000e 0xe39b8007090e 0x167a003c08500a9))) (q (q (w 0x1254166830b06f2 0x4609480f909a2 0x1282009c0b70741 0xc0a9801109a2) (w 0x123c0e340118012 0x1c8c14a8024802b 0xa44012403d82b2 0x23c2012c6cb0e12)) (q (w 0x1c22012c02501b2 0x52021c6cb0132 0x11e01e814f004a 0x15636588330e11) (w 0x57c2cd830b00d1 0x1413d805080af 0xd0402a8025091e 0x4401e8057092a)))) (q (q (q (w 0x1c22012c0090006 0xeaa02ac6cb0fb6 0x123c00280510326 0x1540be86690012) (w 0x1f2402b8025081e 0xf402384950682 0x2400180130022 0x1ec009872c8023)) (q (w 0xc941858186804b 0xafc100403d857a 0x51a023c0a5006a 0x58400e40558216) (w 0x3418584950f92 0x11c02a838900fa 0x2dc07f803d0466 0x56405280ad01da))) (q (q (w 0xc0088025006a 0x514269400d8012 0x7c200ec30b0746 0x3439184950f4a) (w 0x240018011004a 0x146429781348007 0x3601680028013 0x4601a84bf0115)) (q (w 0x1a4c10280f50bd5 0x1234001801f087e 0xb12012c00d002e 0x3cc0c8402d80ce) (w 0x3c40b7802d05be 0x40446f8569023a 0x43400383ad0792 0x440188035040a))))) (q (q (q (q (w 0x1400b400781ee 0x107434a80328063 0x1c02480310126 0x5c2468003004a) (w 0x7c0ca4007801a 0x960068017091a 0x247c08e802b11cd 0x1662015c09301aa)) (q (w 0x40c21b83910042 0x8540d485c505a6 0x17f41c981a101f6 0x191c14b85f9077e) (w 0xeb402c802b092e 0x15a4108810d01fe 0xbec00b848d0842 0x340018007004a))) (q (q (w 0x3424680170e8e 0x5e42ec81c2800f 0x17f414b815701f6 0x1c541bb83710bf2) (w 0xee41a9836900a6 0xbac02289790e16 0x17fc0268180802f 0x55c09e81430bda)) (q (w 0x21d42fc85fd052e 0x5c387802186e2 0x25e4365870b0212 0x1c7438482eb008a) (w 0x9600f843e802f 0x28c0148327005d 0xa6a014c2c3064e 0x1b3c2c481130242)))) (q (q (q (w 0x69c16980c10052 0x17a41c980710e1a 0x4ec07d81a10bea 0xa61df86d3027a) (w 0x8e449e806d0035 0x1cf416183270076 0x64c01480330826 0x2ec369811c8037)) (q (w 0x17e42fe82970036 0x136200dc2eb083a 0x17ec0c08077012a 0x55c4a382490be2) (w 0x7340df8833077e 0x1b9414c824706ee 0x1400d867f0ef6 0x340848017004a))) (q (q (w 0x5e001800705d6 0x8c064860f009d 0x23dc444852d0b2e 0xee41b487150b32) (w 0xeec10e401b8e16 0x23c13682690abe 0x165c0ba81690b12 0x1c3c1bb883311ca)) (q (w 0x121c02289790036 0x195c38e87090d96 0xeec21e401b85d6 0x9a42af83e7043a) (w 0x31c047862904da 0x15d40ba81691066 0xa643e882d306ee 0x1d1c33f877b0dca)))))) (q (q (q (q (q (w 0x6c06c8005010e 0x1c00682eb002e 0x12c08f40078006 0x5740bd85370016) (w 0x2e00182e30576 0xd423e800f1181 0xc00382e1091a 0x130c2a2803e801f)) (q (w 0x107c39d80b3077a 0xaec01a800b0602 0x3dc00182e30092 0x1a4404d806a802f) (w 0x91c2ca81bb0b12 0x2400b80930d2a 0xb84024800f091a 0x26001800705c6))) (q (q (w 0xc042a281a30e75 0x124005841f077a 0x82005c00305c6 0x2c04982990d2a) (w 0x12400780090842 0xc17182e1091a 0xc00382e5000e 0x238401b816a8013)) (q (w 0x1c00484871016 0x24170848c8013 0x1c1728003000e 0x57c0cb40078006) (w 0xc4413180f48013 0xb0c2618131017a 0x3440dc400b806a 0x8cc09f842f071a)))) (q (q (q (w 0x434033802d07aa 0x440058005040a 0xd407b812f0012 0x172005c0070006) (w 0x102007c15f02da 0xe41ea401189f2 0x4424a801305ba 0x2ac368810d061e)) (q (w 0x3540058421001e 0x2e00180070002 0x1442c81bb01d9 0x4fc211843d0722) (w 0x2c3b9873b0586 0x4006870901aa 0x2e003800300a2 0x3e06c82790d9d))) (q (q (w 0x166a004c009000d 0x1c2400f8013066a 0x6bc2cd401182be 0x57c004801101b2) (w 0x12004c00d000e 0x7442b4011803e 0x4bc384801f06a6 0x1400f8018802f)) (q (w 0x2c1758007002e 0xdda00bc00d0006 0x1f6c1a1834506a2 0x542cd87070a32) (w 0x1c3c00f828f091e 0x5632b87090d96 0x2c175800d0021 0x17c36b40118006))))) (q (q (q (w 0xddc05d87bb083a 0x166c28c8005052a 0x1c00a8011091e 0xc00582eb0212) (w 0x1600b8009001a 0x3643e884c5001d 0x3400480050086 0x16001800b05d6)) (q (w 0x2600080930315 0xc003800505c2 0x2e001800505ca 0x2c4066805501c9) (w 0x4067843c801b 0x2c006839105ca 0x614211803501ee 0x2e0018005000e))) (q (q (w 0x2617082e50011 0x2417289110001 0x1c00281850846 0x9c1ad40098006) (w 0x166c0c3803908b6 0xc00580130576 0x9740048007000a 0x2417080010126)) (w 0xb940018005000e 0x628003000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  intro h27 h28 h30 h42 h44 h52 h56 h58 h60 h63 h64 h92 h111 h117 h120 h122 h123 h125 h128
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
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z947,(R u101 Z1940 101),Z3506⟩,⟨(R u7 Z316 7),(R u71 Z1175 71),Z2343,Z3936⟩,⟨Z535,(R (R Z1470 u30 30) u157 157),(R Z2641 u123 123),Z4015⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3001 57) 60),(R Z4102 u63 63)⟩⟩,⟨⟨(R u1 Z43 1),(R u92 Z1010 92),(R Z2060 u120 120),Z3668⟩,⟨(R Z360 u136 136),Z1210,(R Z2380 u106 106),Z3954⟩,⟨(R Z621 u5 5),Z1531,Z2758,(R Z4034 u27 27)⟩,⟨Z805,Z1750,(R (R Z3208 u125 125) u128 128),Z4141⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1103,Z2170,Z3854⟩,⟨Z440,(R u121 Z1271 121),(R (R Z2485 u111 111) u128 128),Z3974⟩,⟨Z693,Z1553,(R (R Z2800 u117 117) u120 120),Z4053⟩,⟨Z868,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3351,Z868⟩⟩,⟨⟨Z186,(R u7 Z1137 7),(R u37 Z2285 37),Z3908⟩,⟨Z469,(R u92 Z1421 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3993⟩,⟨(R u71 Z739 71),Z1594,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4073⟩,⟨Z894,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3425,Z894⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z961,(R u37 (R u7 Z1971 7) 37),Z3610⟩,⟨(R u71 Z321 71),Z1187,Z2349,Z3940⟩,⟨Z546,Z1485,(R Z2646 u123 123),Z4019⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u57 Z3112 57),Z4112⟩⟩,⟨⟨(R u65 Z64 65),(R Z1046 u5 5),(R u57 (R u42 Z2074 42) 57),Z3691⟩,⟨(R u71 Z366 71),Z1222,Z2435,Z3960⟩,⟨(R Z647 u69 69),Z1535,(R u56 Z2765 56),(R Z4038 u27 27)⟩,⟨(R u1 Z819 1),(R Z1760 u106 106),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z4147⟩⟩,⟨⟨Z155,Z1108,(R (R Z2217 u111 111) u123 123),Z3896⟩,⟨(R u42 Z447 42),(R u121 Z1279 121),(R u57 Z2493 57),Z3980⟩,⟨Z701,Z1580,(R u56 Z2810 56),Z4058⟩,⟨Z876,(R u37 Z1873 37),Z3372,Z876⟩⟩,⟨⟨Z284,(R u7 Z1146 7),(R u101 Z2311 101),Z3914⟩,⟨Z480,(R u92 Z1426 92),(R Z2588 u122 122),Z3999⟩,⟨Z761,Z1600,(R u57 Z2922 57),Z4079⟩,⟨Z902,(R u37 Z1910 37),Z3446,Z902⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z970,(R u101 (R u71 Z1997 71) 101),Z3641⟩,⟨(R u71 (R Z333 u69 69) 71),(R u56 Z1195 56),Z2365,Z3944⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1495 u125 125),Z2689,Z4023⟩,⟨Z796,Z1712,Z3166,Z4120⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1072 u69 69) u117 117),(R Z2112 u106 106),Z3753⟩,⟨Z386,(R u57 Z1242 57),Z2450,Z3964⟩,⟨Z679,Z1539,(R u56 Z2769 56),(R Z4043 u27 27)⟩,⟨(R u65 Z843 65),Z1788,Z3317,Z4156⟩⟩,⟨⟨Z162,Z1123,(R (R Z2222 u111 111) u123 123),Z3900⟩,⟨Z454,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2523 121),Z3984⟩,⟨Z705,Z1584,(R (R Z2853 u117 117) u120 120),(R Z4064 u63 63)⟩,⟨Z880,(R u37 Z1880 37),Z3382,Z880⟩⟩,⟨⟨Z293,(R u71 Z1161 71),(R u42 Z2330 42),Z3923⟩,⟨Z493,(R u92 Z1434 92),(R Z2592 u122 122),Z4003⟩,⟨Z770,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u57 Z2926 57),Z4089⟩,⟨Z907,(R u101 Z1932 101),Z3471,Z907⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z992 u28 28) u52 52) u148 148),(R u56 Z2028 56),Z3661⟩,⟨(R u7 Z341 7),(R u56 Z1200 56),Z2375,Z3948⟩,⟨(R u92 Z588 92),Z1527,Z2753,Z4028⟩,⟨Z800,Z1728,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4129⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1083,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3820⟩,⟨(R u65 Z418 65),(R u57 Z1254 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3969⟩,⟨Z685,Z1543,Z2796,(R (R Z4049 u27 27) u63 63)⟩,⟨Z859,Z1818,Z3322,(R Z4167 u63 63)⟩⟩,⟨⟨Z182,Z1128,Z2267,Z3904⟩,⟨(R u42 Z459 42),(R u92 Z1328 92),Z2551,Z3988⟩,⟨(R u7 Z716 7),Z1589,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4068⟩,⟨Z885,(R u101 Z1890 101),Z3388,Z885⟩⟩,⟨⟨(R u7 Z306 7),(R u71 Z1169 71),Z2339,Z3927⟩,⟨(R Z519 u27 27),(R (R u92 Z1445 92) u124 124),(R (R Z2615 u52 52) u179 179),Z4009⟩,⟨Z775,(R u92 Z1633 92),(R u121 Z2942 121),Z4093⟩,⟨Z917,(R u101 Z1936 101),Z3495,Z917⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z950,(R u101 Z1941 101),Z3524⟩,⟨(R u7 (R Z317 u5 5) 7),Z1177,Z2344,(R Z3937 u63 63)⟩,⟨Z538,(R (R Z1472 u30 30) u157 157),(R Z2642 u123 123),(R Z4016 u63 63)⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R u60 (R u57 Z3002 57) 60),Z4103⟩⟩,⟨⟨(R u1 Z44 1),Z1019,Z2064,Z3670⟩,⟨(R u71 Z362 71),Z1213,(R Z2381 u106 106),Z3955⟩,⟨Z628,Z1532,Z2760,(R Z4035 u27 27)⟩,⟨Z811,Z1751,(R (R Z3209 u122 122) u125 125),Z4142⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1105,(R (R Z2191 u44 44) u171 171),Z3866⟩,⟨Z443,(R u121 Z1274 121),(R (R Z2486 u111 111) u128 128),Z3975⟩,⟨Z696,Z1555,(R (R Z2802 u117 117) u120 120),Z4054⟩,⟨Z869,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3352,Z869⟩⟩,⟨⟨Z187,(R u7 Z1139 7),(R u37 Z2290 37),Z3909⟩,⟨Z472,(R u92 Z1422 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3994⟩,⟨(R u71 Z745 71),Z1595,(R u57 Z2919 57),Z4074⟩,⟨Z895,(R u37 Z1906 37),Z3427,Z895⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z964,(R u37 (R u7 Z1973 7) 37),Z3613⟩,⟨(R u71 Z327 71),(R u56 Z1189 56),Z2353,Z3941⟩,⟨Z551,Z1487,Z2676,Z4020⟩,⟨Z791,(R u101 (R u65 Z1698 65) 101),(R u57 Z3123 57),(R Z4113 u63 63)⟩⟩,⟨⟨(R u65 Z68 65),Z1050,(R u121 Z2102 121),Z3742⟩,⟨(R u71 Z368 71),Z1225,Z2437,Z3961⟩,⟨(R Z651 u69 69),Z1536,(R u56 Z2766 56),(R Z4039 u27 27)⟩,⟨(R u1 Z821 1),(R Z1763 u106 106),(R (R (R Z3261 u111 111) u125 125) u128 128),Z4148⟩⟩,⟨⟨Z158,Z1109,(R (R Z2219 u111 111) u123 123),Z3897⟩,⟨(R u42 Z450 42),(R u121 Z1280 121),(R u57 Z2497 57),Z3981⟩,⟨Z702,Z1581,(R u56 Z2813 56),Z4059⟩,⟨Z877,(R u37 Z1875 37),Z3373,Z877⟩⟩,⟨⟨Z285,(R u7 Z1148 7),(R u101 Z2320 101),Z3915⟩,⟨Z483,(R u92 Z1428 92),(R Z2589 u122 122),(R Z4000 u27 27)⟩,⟨Z764,Z1606,(R u57 Z2923 57),Z4083⟩,⟨Z903,(R u37 Z1911 37),Z3449,Z903⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z971,(R u101 (R u71 Z2000 71) 101),Z3644⟩,⟨Z334,Z1196,Z2369,Z3945⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1496 u125 125),(R (R Z2699 u120 120) u124 124),Z4024⟩,⟨Z797,(R u42 Z1723 42),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4121⟩⟩,⟨⟨Z87,(R (R Z1073 u69 69) u117 117),(R u42 Z2124 42),Z3754⟩,⟨Z387,(R u57 Z1244 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3965⟩,⟨Z680,Z1540,Z2771,(R Z4044 u27 27)⟩,⟨(R u65 Z847 65),Z1791,Z3318,(R Z4157 u63 63)⟩⟩,⟨⟨Z163,Z1124,Z2254,Z3901⟩,⟨(R u42 Z455 42),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z3985⟩,⟨(R u7 Z707 7),Z1585,(R (R Z2855 u117 117) u120 120),Z4065⟩,⟨Z881,(R u37 Z1885 37),Z3384,Z881⟩⟩,⟨⟨(R u7 Z303 7),(R u71 Z1163 71),Z2332,Z3924⟩,⟨Z497,(R u92 Z1437 92),(R Z2593 u122 122),Z4004⟩,⟨Z771,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u57 Z2927 57),Z4090⟩,⟨Z908,(R u101 Z1933 101),Z3472,Z908⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z994 u28 28) u52 52) u148 148),(R u56 Z2031 56),Z3663⟩,⟨(R u7 Z342 7),(R u56 Z1201 56),(R Z2376 u106 106),Z3949⟩,⟨Z594,Z1528,(R u56 Z2754 56),Z4029⟩,⟨Z802,(R u42 Z1729 42),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4130 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1097 u30 30) u150 150),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3823⟩,⟨(R u65 Z421 65),(R u121 Z1265 121),(R (R Z2482 u111 111) u128 128),Z3970⟩,⟨Z687,Z1544,Z2797,Z4050⟩,⟨Z864,Z1831,Z3324,Z864⟩⟩,⟨⟨Z183,Z1129,(R (R Z2273 u106 106) u124 124),(R Z3905 u27 27)⟩,⟨(R u42 Z460 42),(R Z1339 u122 122),Z2560,Z3989⟩,⟨(R u7 Z722 7),Z1590,(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4069⟩,⟨Z887,(R u101 Z1891 101),Z3390,Z887⟩⟩,⟨⟨(R u7 Z311 7),(R u71 Z1171 71),(R u42 Z2340 42),Z3928⟩,⟨Z520,(R (R u92 Z1446 92) u124 124),(R (R Z2616 u52 52) u179 179),Z4010⟩,⟨Z776,(R u92 Z1637 92),(R u121 Z2943 121),Z4099⟩,⟨Z918,(R u101 Z1937 101),Z3500,Z918⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z952,Z1957,Z3525⟩,⟨(R u71 Z319 71),Z1182,(R u42 Z2346 42),(R Z3938 u63 63)⟩,⟨Z540,(R Z1473 u157 157),(R Z2644 u123 123),(R Z4017 u27 27)⟩,⟨Z785,(R u37 (R u1 Z1677 1) 37),(R u57 Z3110 57),Z4106⟩⟩,⟨⟨(R u1 Z45 1),Z1023,(R u57 (R u42 Z2067 42) 57),Z3689⟩,⟨(R u71 Z364 71),Z1219,(R Z2406 u63 63),Z3958⟩,⟨Z631,Z1533,Z2762,(R Z4036 u27 27)⟩,⟨(R u1 Z814 1),Z1754,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4145⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1106,(R (R Z2193 u44 44) u171 171),Z3868⟩,⟨(R u42 Z444 42),(R u121 Z1276 121),Z2488,Z3978⟩,⟨Z699,Z1556,Z2806,Z4055⟩,⟨Z873,Z1868,Z3353,Z873⟩⟩,⟨⟨Z247,(R u7 Z1143 7),(R Z2299 u173 173),Z3910⟩,⟨Z477,(R u92 Z1423 92),Z2573,Z3997⟩,⟨(R u71 Z748 71),Z1597,(R u57 Z2920 57),Z4077⟩,⟨Z897,(R u37 Z1907 37),Z3430,Z897⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z966,(R u37 (R u7 Z1974 7) 37),Z3632⟩,⟨(R u71 Z328 71),(R u56 Z1191 56),Z2358,Z3942⟩,⟨Z557,Z1490,Z2677,Z4021⟩,⟨Z794,(R u101 (R u65 Z1703 65) 101),(R u57 Z3124 57),Z4116⟩⟩,⟨⟨(R u65 Z69 65),Z1051,(R u121 Z2106 121),Z3746⟩,⟨(R u71 Z369 71),(R Z1233 u120 120),Z2439,Z3962⟩,⟨Z652,Z1537,(R u56 Z2767 56),(R Z4040 u27 27)⟩,⟨(R u1 Z823 1),Z1765,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4151⟩⟩,⟨⟨Z160,Z1112,(R Z2220 u123 123),Z3898⟩,⟨Z452,Z1282,(R u57 Z2499 57),(R Z3982 u27 27)⟩,⟨Z703,Z1582,(R Z2832 u63 63),Z4060⟩,⟨Z878,(R u37 Z1876 37),Z3375,Z878⟩⟩,⟨⟨Z287,(R u7 Z1149 7),(R (R Z2325 u111 111) u125 125),Z3919⟩,⟨(R Z490 u106 106),(R u92 Z1431 92),Z2590,Z4001⟩,⟨Z768,Z1614,(R u57 Z2924 57),Z4087⟩,⟨Z905,(R u37 Z1913 37),Z3469,Z905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z982,Z2011,Z3645⟩,⟨(R u7 Z339 7),(R u56 Z1197 56),Z2370,Z3946⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1497 u125 125),(R u37 Z2703 37),Z4026⟩,⟨Z798,(R u42 Z1726 42),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨Z88,(R (R Z1075 u69 69) u117 117),(R u42 Z2126 42),Z3756⟩,⟨(R u1 Z392 1),(R u57 Z1245 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3966⟩,⟨Z682,Z1541,Z2773,(R Z4045 u27 27)⟩,⟨(R u65 Z849 65),Z1799,Z3319,Z4160⟩⟩,⟨⟨Z164,Z1126,Z2256,Z3902⟩,⟨(R u42 Z456 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2537 u117 117),Z3986⟩,⟨(R u7 Z710 7),Z1586,(R (R Z2856 u117 117) u120 120),Z4066⟩,⟨Z882,(R u37 (R Z1888 u5 5) 37),Z3385,Z882⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1165 71),(R u42 Z2335 42),Z3925⟩,⟨Z500,(R (R u92 Z1442 92) u124 124),Z2594,Z4006⟩,⟨Z772,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z4091⟩,⟨Z909,(R u101 Z1934 101),Z3488,Z909⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z995 u28 28) u52 52) u148 148),Z2033,Z3665⟩,⟨(R u7 Z343 7),(R u56 Z1202 56),(R Z2377 u106 106),Z3952⟩,⟨Z599,Z1529,(R u56 Z2755 56),Z4032⟩,⟨Z803,(R u42 Z1732 42),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4131 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1098 u30 30) u150 150),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3824⟩,⟨(R u65 Z431 65),(R u121 Z1268 121),(R Z2483 u111 111),Z3972⟩,⟨Z689,Z1545,Z2798,Z4051⟩,⟨Z865,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3327,Z865⟩⟩,⟨⟨Z184,(R u7 Z1132 7),(R (R Z2275 u106 106) u124 124),(R Z3906 u27 27)⟩,⟨Z461,(R u92 Z1368 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3991⟩,⟨(R u7 Z723 7),Z1591,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4071⟩,⟨Z889,(R u101 Z1895 101),Z3417,Z889⟩⟩,⟨⟨(R u7 Z312 7),(R u71 Z1172 71),(R u42 Z2341 42),Z3929⟩,⟨Z523,Z1447,(R (R Z2618 u52 52) u179 179),Z4011⟩,⟨Z777,(R u92 Z1638 92),(R u121 Z2944 121),Z4100⟩,⟨Z921,(R u101 Z1938 101),Z3501,Z921⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z958,(R u37 (R u7 Z1962 7) 37),Z3608⟩,⟨(R u71 Z320 71),Z1184,(R u42 Z2348 42),Z3939⟩,⟨Z541,Z1474,(R Z2645 u123 123),Z4018⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R u57 Z3111 57),Z4107⟩⟩,⟨⟨(R u65 Z63 65),Z1032,(R u57 (R u42 Z2070 42) 57),Z3690⟩,⟨(R u71 Z365 71),Z1220,(R Z2408 u63 63),(R Z3959 u63 63)⟩,⟨Z635,Z1534,(R u56 Z2764 56),(R Z4037 u27 27)⟩,⟨(R u1 Z817 1),Z1757,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4146 u63 63)⟩⟩,⟨⟨Z141,Z1107,(R (R Z2194 u44 44) u171 171),Z3895⟩,⟨Z446,(R u121 Z1277 121),(R u57 Z2490 57),(R Z3979 u63 63)⟩,⟨Z700,(R (R Z1579 u27 27) u63 63),(R u56 Z2807 56),Z4057⟩,⟨Z875,Z1869,Z3359,Z875⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1145 7),(R u101 Z2307 101),Z3913⟩,⟨Z478,(R u92 Z1425 92),Z2579,(R Z3998 u63 63)⟩,⟨Z758,Z1598,(R u57 Z2921 57),(R Z4078 u63 63)⟩,⟨Z899,(R u37 Z1908 37),Z3443,Z899⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z968,(R u101 (R u71 Z1988 71) 101),Z3635⟩,⟨(R u71 Z330 71),Z1193,Z2359,(R Z3943 u27 27)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1494,Z2683,Z4022⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),Z3158,Z4118⟩⟩,⟨⟨(R u65 Z70 65),Z1054,(R u121 Z2109 121),Z3752⟩,⟨(R u71 Z370 71),Z1235,Z2444,(R Z3963 u27 27)⟩,⟨(R (R Z675 u30 30) u142 142),Z1538,(R u56 Z2768 56),(R Z4042 u27 27)⟩,⟨(R u65 Z840 65),Z1787,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4152 u63 63)⟩⟩,⟨⟨Z161,Z1118,(R (R Z2221 u111 111) u123 123),Z3899⟩,⟨(R u42 Z453 42),Z1288,(R u121 Z2516 121),Z3983⟩,⟨Z704,Z1583,Z2850,Z4063⟩,⟨Z879,(R u37 Z1879 37),Z3380,Z879⟩⟩,⟨⟨Z290,(R u71 Z1158 71),Z2329,Z3920⟩,⟨(R Z491 u106 106),(R u92 Z1432 92),(R Z2591 u122 122),Z4002⟩,⟨Z769,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u57 Z2925 57),Z4088⟩,⟨Z906,(R u37 Z1915 37),Z3470,Z906⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z991 u28 28) u148 148),(R u56 Z2025 56),Z3651⟩,⟨(R u7 Z340 7),Z1199,Z2371,Z3947⟩,⟨(R u92 Z586 92),(R Z1498 u125 125),(R u37 Z2706 37),Z4027⟩,⟨Z799,(R u42 Z1727 42),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4128⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1076,(R u42 Z2135 42),Z3810⟩,⟨(R Z410 u137 137),(R u57 Z1253 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3967⟩,⟨Z683,Z1542,Z2778,(R Z4048 u27 27)⟩,⟨(R u65 Z856 65),Z1813,Z3321,(R Z4161 u63 63)⟩⟩,⟨⟨Z178,Z1127,Z2258,Z3903⟩,⟨Z457,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2541,Z3987⟩,⟨(R u7 Z713 7),Z1588,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4067⟩,⟨Z884,(R u101 Z1889 101),Z3386,Z884⟩⟩,⟨⟨(R u7 Z305 7),(R u71 Z1167 71),(R u42 Z2336 42),Z3926⟩,⟨(R Z514 u27 27),(R (R u92 Z1444 92) u124 124),Z2607,Z4007⟩,⟨Z774,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4092⟩,⟨Z910,(R u101 Z1935 101),Z3491,Z910⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z996 u28 28) u52 52) u148 148),Z2055,Z3666⟩,⟨(R u7 Z344 7),Z1209,(R Z2378 u106 106),Z3953⟩,⟨Z618,Z1530,(R u56 Z2757 56),(R Z4033 u63 63)⟩,⟨Z804,Z1735,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4140⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1100 u30 30) u150 150),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3825⟩,⟨Z436,(R u121 Z1270 121),(R (R Z2484 u111 111) u128 128),Z3973⟩,⟨Z691,Z1546,Z2799,Z4052⟩,⟨Z866,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3328,Z866⟩⟩,⟨⟨Z185,(R u7 Z1135 7),Z2276,Z3907⟩,⟨Z467,(R Z1393 u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3992⟩,⟨(R u7 Z725 7),Z1592,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4072⟩,⟨Z891,(R u101 Z1898 101),Z3424,Z891⟩⟩,⟨⟨(R u7 Z315 7),(R u71 Z1174 71),(R u42 Z2342 42),Z3935⟩,⟨Z529,(R (R Z1469 u30 30) u157 157),Z2639,Z4012⟩,⟨Z778,(R Z1656 u128 128),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4101 u63 63)⟩,⟨(R Z943 u27 27),(R u101 Z1939 101),Z3505,(R Z943 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
