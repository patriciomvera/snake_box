import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1333091880732508168) (lf 120960574849172) (lf 3350935)) (node (lf 3288473609) (lf 417827) (lf 9298167940976811344076) (lf 3482023)) (node (lf 88520954929289) (lf 34638576148511) (lf 893035) (lf 10201194520)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 69826438225983) (lf 13087752250))) (node (node (lf 13221568645) (lf 1053944579064422562) (lf 6510288983) (lf 3162443)) (node (lf 15944596496403) (lf 104465954168998) (lf 53332690051153) (lf 3506557)) (node (lf 120409073885339) (lf 140200686117023) (lf 7449927727) (lf 13892812828)) (node (lf 2617548835) (lf 14027432077) (lf 3514795) (lf 126456722931776))) (node (node (lf 22541666164741) (lf 7449468967) (lf 6376104027) (lf 3473751)) (node (lf 954848893111279762) (lf 1531963) (lf 1013430876934635680) (lf 11543830572)) (node (lf 4228128799) (lf 869299194036617376) (lf 974899) (lf 117659019165736)) (node (lf 303109) (lf 1958095) (lf 3522841) (lf 14228774996))) (node (node (lf 112711552868493) (lf 3288702993) (lf 123709890978005) (lf 3457381)) (node (lf 118209782161559) (lf 8389091357) (lf 13208400242012121219110) (lf 15033171975)) (node (lf 1318945) (lf 117111747289221) (lf 15571026104) (lf 138550008840236)) (node (lf 127004935774371) (lf 5839151123) (lf 3391797) (lf 126458199326806)))) (node (node (node (lf 1597573) (lf 128104984289445) (lf 103367511432038939215151126) (lf 3506497)) (node (lf 10805715085) (lf 3691405331) (lf 69825498701911) (lf 3391859)) (node (lf 101715094446217) (lf 69823216672815) (lf 892973) (lf 123155503644696)) (node (lf 123705863938201) (lf 1925325) (lf 1720444884026638398) (lf 117660227125306))) (node (node (lf 13221798021) (lf 130304007577765) (lf 53332287332377) (lf 3342667)) (node (lf 15944596496389) (lf 104465886920854) (lf 53332555800657) (lf 3408255)) (node (lf 88521223397525) (lf 140200551833775) (lf 140203773485287) (lf 126454307012636)) (node (lf 11476983971) (lf 15906611405) (lf 3244303) (lf 14227767363))) (node (node (lf 1677860873) (lf 12819243183) (lf 14967070875) (lf 3178845)) (node (lf 1237015) (lf 105015911211163) (lf 7181492323) (lf 12483354682)) (node (lf 4228112407) (lf 581699) (lf 1666396739890462770) (lf 139649252048936)) (node (lf 92370051022980) (lf 794705) (lf 3211559) (lf 15435874383))) (node (node (lf 385041) (lf 91880723694654925561987088) (lf 121510733455517) (lf 3408231)) (node (lf 7895918115861830975622) (lf 4362444829) (lf 131407277777063) (lf 16912449543)) (node (lf 53328528777233) (lf 1630279) (lf 2072795) (lf 12214362166)) (node (lf 127005338427555) (lf 51132995624981) (lf 3522869) (lf 138553498501216)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 122060287959190) (lf 3227975)) (node (lf 11879587985) (lf 169328146415636) (lf 140202833862871) (lf 3449251)) (node (lf 7969822190145161576596) (lf 106115691405495) (lf 138554371817676) (lf 92369446043676)) (node (lf 106113677861009) (lf 1925339) (lf 3227907) (lf 139650460008506))) (node (node (lf 188423) (lf 1062946280693907596) (lf 14564384981) (lf 3391829)) (node (lf 5704458261) (lf 101717107875993) (lf 12986944728738332016672) (lf 3539327)) (node (lf 121506840682637) (lf 1581121) (lf 7449976913) (lf 100066832859176)) (node (lf 2751766563) (lf 1695823) (lf 3211543) (lf 15033172035))) (node (node (lf 92918464454789) (lf 12819226791) (lf 53332555767885) (lf 3408225)) (node (lf 47830836387863) (lf 104466155389082) (lf 7315431461) (lf 1105987)) (node (lf 10805829787) (lf 1630403) (lf 7986798679) (lf 11543273516)) (node (lf 30239321546787) (lf 123709085556881) (lf 3424553) (lf 17046683727))) (node (node (lf 1433745) (lf 106114751766697) (lf 123709890928797) (lf 3539303)) (node (lf 18143619768329) (lf 11658900736126495326236) (lf 127558852591782) (lf 85772107743256)) (node (lf 53330676293649) (lf 1035941177349128326) (lf 2089147) (lf 116560447045686)) (node (lf 8486322021408760414342) (lf 12544200349672429731908) (lf 3473719) (lf 139654889193596)))) (node (node (node (lf 4630585349) (lf 102816082665643) (lf 1777753) (lf 3424585)) (node (lf 10403094675) (lf 11437512784544503578662) (lf 9371954918371161129118) (lf 3391869)) (node (lf 1269787) (lf 106115691372719) (lf 1957999) (lf 105563585773596)) (node (lf 8264866511433774596240) (lf 7315628109) (lf 3326211) (lf 13893107776))) (node (node (lf 1237127) (lf 3288719399) (lf 15101272277) (lf 3539285)) (node (lf 117108525670547) (lf 12953526441) (lf 8302034753247350751392) (lf 10470088732)) (node (lf 990878240020267148) (lf 869299194036617376) (lf 202317522141232) (lf 13087604776)) (node (lf 2751766533) (lf 909391) (lf 3408153) (lf 16912449603))) (node (node (lf 756688309476966532) (lf 3288719401) (lf 53332555702301) (lf 3539297)) (node (lf 84023517546408279781031942) (lf 483373) (lf 195720318058532) (lf 14227767303)) (node (lf 10671579287) (lf 696389) (lf 1900760) (lf 116559775957036)) (node (lf 56628540203047) (lf 5839167571) (lf 3244331) (lf 126458065109076))) (node (node (lf 1695919) (lf 797232803100295312) (lf 139103053717709) (lf 3375473)) (node (lf 10330573011789929414664) (lf 69823350956087) (lf 15638249640) (lf 102264782405656)) (node (lf 88521357631641) (lf 1477224662940811272) (lf 208915598770268) (lf 138550679928886)) (node (lf 26940786663433) (lf 12544200349672429617172) (lf 3244349) (lf 26940786663433))))) (node (node (node (node (lf 1106053) (lf 1333091880732491784) (lf 990910679573102740) (lf 3375425)) (node (lf 5435957257) (lf 417811) (lf 1826911) (lf 3506545)) (node (lf 119307817394327) (lf 69823216705591) (lf 8389501035) (lf 13892780056)) (node (lf 123708011454623) (lf 1695949) (lf 1720444884563640414) (lf 12482895930))) (node (node (lf 13221601413) (lf 1417261) (lf 53332287348761) (lf 3195211)) (node (lf 1677893651) (lf 104465954168982) (lf 53332690051105) (lf 3539325)) (node (lf 981871590655615122) (lf 105015911309487) (lf 8523735087) (lf 116558702215196)) (node (lf 6644097059) (lf 14832738501) (lf 3547567) (lf 138551351017536))) (node (node (lf 1677795333) (lf 7449600047) (lf 12765570287955625000986) (lf 3490135)) (node (lf 954846693886673028) (lf 4228341803) (lf 843875) (lf 12214255623)) (node (lf 6375612447) (lf 106115221553312) (lf 811091) (lf 123156577386536)) (node (lf 95119098552483) (lf 1712209) (lf 3277083) (lf 14362001487))) (node (node (lf 95118293049477) (lf 4362477609) (lf 139103322218715) (lf 3506533)) (node (lf 118209782145171) (lf 532525) (lf 13208400238163494748198) (lf 15033491552)) (node (lf 53328528793625) (lf 116561924366530) (lf 15571026104) (lf 139649520484396)) (node (lf 100617059377319) (lf 102157552558725185994768402) (lf 3424565) (lf 138552827412566)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 103367511405016791359471638) (lf 3522881)) (node (lf 14026940557) (lf 3959840787) (lf 53332690001951) (lf 3424627)) (node (lf 119309428007061) (lf 69823216672799) (lf 8389501005) (lf 126454038577176)) (node (lf 106113677893777) (lf 1794255) (lf 140203706269886) (lf 123157785346106))) (node (node (lf 7231862348606289805445) (lf 130303739076749) (lf 5973385241) (lf 3227987)) (node (lf 1946361877) (lf 106115288719529) (lf 53332555735073) (lf 3441023)) (node (lf 88521223397517) (lf 140200551833759) (lf 1144045712696983758) (lf 138548935098396)) (node (lf 93469629776035) (lf 14832738445) (lf 3260687) (lf 14228676692))) (node (node (lf 2751602697) (lf 16040468655) (lf 1810525) (lf 3277149)) (node (lf 30238247673875) (lf 12819325099) (lf 6913024035) (lf 12885426183)) (node (lf 6375596055) (lf 680003) (lf 8523800679) (lf 100067101294636)) (node (lf 94569074278532) (lf 6510223377) (lf 3309863) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 97318524526761) (lf 139103053766813) (lf 3424615)) (node (lf 7896026205551422750854) (lf 368669) (lf 128108608413863) (lf 16912539772)) (node (lf 53330676293661) (lf 6912925767) (lf 2072763) (lf 13087719478)) (node (lf 127005875298467) (lf 46734814781461) (lf 3359031) (lf 139653010145376)))) (node (node (node (lf 1597603) (lf 8560118009301034107016) (lf 118761685827734) (lf 3342663)) (node (lf 14027202705) (lf 1499191) (lf 140202833862815) (lf 3187075)) (node (lf 7969822186296669536392) (lf 106115691405487) (lf 138554371817644) (lf 94568469331996)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 3252619) (lf 12885450816))) (node (node (lf 319495) (lf 1062944631225090188) (lf 119311441764505) (lf 3424597)) (node (lf 5704491029) (lf 12416639145) (lf 12986944727638820388896) (lf 10200743943)) (node (lf 720662262378037388) (lf 1441187619047604256) (lf 7449747505) (lf 102265856147496)) (node (lf 303139) (lf 663631) (lf 3227927) (lf 15033983072))) (node (node (lf 92919001325701) (lf 16040452263) (lf 68725987057749) (lf 3440993)) (node (lf 47832447000599) (lf 532539) (lf 195720318304324) (lf 1597575)) (node (lf 10805829783) (lf 1613893) (lf 7986798647) (lf 13087637548)) (node (lf 30239724216359) (lf 123159329751244) (lf 3457321) (lf 17047347326))) (node (node (lf 1302663) (lf 97318390276241) (lf 139103322218701) (lf 3359083)) (node (lf 18143619751945) (lf 1564735) (lf 1071984270166769830) (lf 92369177608216)) (node (lf 87045020344130017658339344) (lf 5436399685) (lf 1925307) (lf 117659958689846)) (node (lf 8486322024707295297670) (lf 12544200349672429731860) (lf 3506487) (lf 8486322024707295297670)))) (node (node (node (lf 4630683653) (lf 102815948431523) (lf 53332287348821) (lf 3457353)) (node (lf 10403111059) (lf 11437512784544503578646) (lf 9371950412022486253726) (lf 3416479)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 7449960551) (lf 10469531676)) (node (lf 8265006124671624773776) (lf 14027432133) (lf 3350935) (lf 116561118134336))) (node (node (lf 1368199) (lf 4228259887) (lf 14564368537) (lf 3359063)) (node (lf 86321931657349) (lf 12953526425) (lf 1013431976714764448) (lf 11274616839)) (node (lf 990879889489035404) (lf 106115624272048) (lf 202317387923504) (lf 11274936360)) (node (lf 335909) (lf 1712335) (lf 3424537) (lf 16913031292))) (node (node (lf 95117487743109) (lf 4362477615) (lf 68725987057693) (lf 3375461)) (node (lf 100615582834835) (lf 483357) (lf 1892455) (lf 14228185172)) (node (lf 14966579355) (lf 565253) (lf 1900728) (lf 117659287601196)) (node (lf 88859811084653856798556166) (lf 6107603027) (lf 3309867) (lf 138552693194836))) (node (node (lf 927837191354318982) (lf 864788446912512144) (lf 121510330736797) (lf 3408241)) (node (lf 10330573015638421454856) (lf 69823350956079) (lf 13355938164705535475754) (lf 105563317338136)) (node (lf 106113677910173) (lf 1477229060987322376) (lf 16980476124) (lf 139650191573046)) (node (lf 10920688686960707141640) (lf 120960776315076) (lf 3277117) (lf 10920688686960707141640))))) (node (node (node (node (lf 1204357) (lf 92919941079177) (lf 1761367) (lf 3408193)) (node (lf 5436088337) (lf 3959873587) (lf 53332690034775) (lf 3539313)) (node (lf 101715631349909) (lf 69823216705583) (lf 1024109) (lf 116558433779736)) (node (lf 88521223381137) (lf 1679555) (lf 1720444884563640382) (lf 13893058618))) (node (node (lf 11074183301) (lf 97318390292645) (lf 5973401625) (lf 3244363)) (node (lf 46730922074131) (lf 101167352037526) (lf 53332690018337) (lf 3359103)) (node (lf 981886983952621714) (lf 105015911309471) (lf 69826438324327) (lf 117658213859356)) (node (lf 11208532131) (lf 15906480325) (lf 3162383) (lf 139650862661696))) (node (node (lf 2751537157) (lf 11879702699) (lf 14967087323) (lf 3539287)) (node (lf 954848892909928580) (lf 4228341787) (lf 876643) (lf 12214919222)) (node (lf 2080595991) (lf 1597507) (lf 811059) (lf 126455112319016)) (node (lf 95119098552453) (lf 6510223437) (lf 3522847) (lf 14362992726))) (node (node (lf 112711552966797) (lf 3288670225) (lf 123709890977949) (lf 3539301)) (node (lf 118209782210711) (lf 532509) (lf 13208400242012120989734) (lf 15435874311)) (node (lf 53330676293663) (lf 112163408068740) (lf 2089213) (lf 102266795671606)) (node (lf 127005338443943) (lf 1744981) (lf 3473717) (lf 139652339056726)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 103367511432038939215052822) (lf 3547567)) (node (lf 10805715081) (lf 417829) (lf 69825498701855) (lf 3473779)) (node (lf 6789122479188201341064) (lf 96111964126363120197550110) (lf 139104127639725) (lf 138548666662936)) (node (lf 123705863938193) (lf 1925327) (lf 3187075) (lf 126456320278586))) (node (node (lf 1105927) (lf 792728653582860428) (lf 6510288921) (lf 3277139)) (node (lf 46731190542357) (lf 106115288719513) (lf 12986944728738600517712) (lf 3473791)) (node (lf 121506840682651) (lf 9371810785588483047582) (lf 1076488969238724782) (lf 139648446742556)) (node (lf 1351717) (lf 15906480269) (lf 3293455) (lf 14362001475))) (node (node (lf 2751668233) (lf 11745452199) (lf 53332555817045) (lf 3318163)) (node (lf 47830433718291) (lf 12819325083) (lf 7315677221) (lf 12886007872)) (node (lf 6375858207) (lf 811075) (lf 8523800663) (lf 102266124582956)) (node (lf 94569275629700) (lf 663569) (lf 3375401) (lf 16912449615))) (node (node (lf 1187975) (lf 106114751783085) (lf 123709890928845) (lf 3457383)) (node (lf 1253401) (lf 1024045) (lf 130857454854342) (lf 17046683655)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 2089195) (lf 12214460470)) (node (lf 127005875364007) (lf 48933972254741) (lf 3408183) (lf 138553901154406)))) (node (node (node (lf 873787397950718084) (lf 10994520702001000833058) (lf 999917878962077846) (lf 3375433)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 140202699612375) (lf 3219847)) (node (lf 7969822190145161576584) (lf 106115691405471) (lf 130307833036972) (lf 100066027552796)) (node (lf 123708011454617) (lf 1679437) (lf 3260675) (lf 13087801408))) (node (node (lf 581639) (lf 1062946280693858444) (lf 15101272279) (lf 3473749)) (node (lf 5704425477) (lf 12416639129) (lf 123710025179297) (lf 10201653272)) (node (lf 990879889489084564) (lf 106115691389105) (lf 202317522370640) (lf 105564391079976)) (node (lf 3020234789) (lf 647239) (lf 3277079) (lf 15435874371))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 53332555767837) (lf 3490145)) (node (lf 47832447049751) (lf 4362559533) (lf 195720318304292) (lf 1105999)) (node (lf 12819112095) (lf 5704884293) (lf 7986667575) (lf 11543371820)) (node (lf 56628540153895) (lf 114912791199888) (lf 3506473) (lf 117661971955796))) (node (node (lf 1433735) (lf 106114751766673) (lf 123709890863261) (lf 3391851)) (node (lf 48929945329673) (lf 69823350956091) (lf 130857387475110) (lf 94568200896536)) (node (lf 87046200935750735069642768) (lf 4765294601) (lf 1794235) (lf 123157516910646)) (node (lf 1384489) (lf 12544182333624451366932) (lf 3522871) (lf 1384489)))) (node (node (node (lf 10000343173) (lf 129205167038635) (lf 5973401685) (lf 3490121)) (node (lf 84672462880915) (lf 11437512780695877238806) (lf 1843297) (lf 3441021)) (node (lf 102815008792731) (lf 140200686117047) (lf 8523735147) (lf 13087506460)) (node (lf 8265006124671624741008) (lf 14832771277) (lf 3449251) (lf 117660629778496))) (node (node (lf 1630343) (lf 7449485359) (lf 15101272217) (lf 3408215)) (node (lf 117108525703317) (lf 12416524441) (lf 1013431976714698912) (lf 11275395112)) (node (lf 1302559) (lf 106115624272032) (lf 974947) (lf 13892911144)) (node (lf 2751766533) (lf 1695943) (lf 3473689) (lf 17047249022))) (node (node (lf 95118293082253) (lf 3288703017) (lf 105180088500219139439820828) (lf 3391845)) (node (lf 118207768879251) (lf 1024059) (lf 61029808365639) (lf 14362001415)) (node (lf 12819095703) (lf 5704884293) (lf 1769656) (lf 123156845821996)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 3178801) (lf 139652204838996))) (node (node (lf 1187857) (lf 450611) (lf 139103053717661) (lf 3441009)) (node (lf 10330573015638421438472) (lf 69823350956063) (lf 16040960235) (lf 10201096216)) (node (lf 123705863954589) (lf 1477229061658427400) (lf 2089087) (lf 105565599039546)) (node (lf 1333091880732508196) (lf 120960776315028) (lf 3326269) (lf 1333091880732508196))))) (node (node (node (node (lf 1335429) (lf 128104984289447) (lf 103367511432038939215151174) (lf 3440961)) (node (lf 5436219409) (lf 3691405347) (lf 69825498701915) (lf 3359091)) (node (lf 119307817394325) (lf 69823216705567) (lf 893005) (lf 117657945423896)) (node (lf 106113677893785) (lf 1794253) (lf 1720444884563509310) (lf 116560715481146))) (node (node (lf 13221666949) (lf 97318390292621) (lf 6510288981) (lf 3260747)) (node (lf 5704425491) (lf 855785096552431766) (lf 53332689952801) (lf 3383707)) (node (lf 1286173) (lf 140200551866551) (lf 69826438324271) (lf 123155772080156)) (node (lf 11476967587) (lf 13758931085) (lf 3211535) (lf 1695811))) (node (node (lf 22541666230281) (lf 11879702695) (lf 14832853147) (lf 3359067)) (node (lf 954848893111279748) (lf 11584834533905444192282) (lf 811043) (lf 12482723847)) (node (lf 6375596059) (lf 565315) (lf 679987) (lf 138549740404776)) (node (lf 94569275629730) (lf 6510223437) (lf 3178785) (lf 15034081376))) (node (node (lf 253969) (lf 4362477585) (lf 139103053766869) (lf 3359079)) (node (lf 6715326495144419672198) (lf 1024065) (lf 131407277777095) (lf 15436144742)) (node (lf 53328528777241) (lf 116561454579844) (lf 2072811) (lf 105565330604086)) (node (lf 127005875314855) (lf 51132995625029) (lf 3506485) (lf 126458870415456)))) (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 122060287959238) (lf 3211591)) (node (lf 11879456905) (lf 303125) (lf 69825364451415) (lf 3252619)) (node (lf 7969714099905612644488) (lf 96114251527134608856825886) (lf 139104127393965) (lf 139648178307096)) (node (lf 123708011454621) (lf 1794243) (lf 3195139) (lf 138550948364346))) (node (node (lf 73735) (lf 1062946280693907620) (lf 123709622509781) (lf 3375445)) (node (lf 1677893637) (lf 12953526455) (lf 12986944728738600517664) (lf 3506559)) (node (lf 86322065875085) (lf 9371806279240076607646) (lf 1144045712696787118) (lf 94569274638376)) (node (lf 2751766563) (lf 8707854109071898083468) (lf 3326223) (lf 14362894422))) (node (node (lf 84122371432581) (lf 12819226795) (lf 68725987057755) (lf 3375457)) (node (lf 30238650343447) (lf 12550758555) (lf 6644342821) (lf 1597447)) (node (lf 86441664369572614550798358) (lf 1614019) (lf 8523800631) (lf 105564659515436)) (node (lf 1368103) (lf 6510223377) (lf 3408169) (lf 16913129596))) (node (node (lf 1302673) (lf 106114751783081) (lf 139103322218709) (lf 3506535)) (node (lf 13745439023113) (lf 1024029) (lf 130857454854310) (lf 17046757502)) (node (lf 53330676293657) (lf 963883583311200390) (lf 2089179) (lf 13893025846)) (node (lf 8486285992611741450374) (lf 51132995510293) (lf 3424567) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 122060220711062) (lf 3408201)) (node (lf 10134659219) (lf 65425170161703) (lf 8265145767599913156766) (lf 3375485)) (node (lf 7969822190145161560200) (lf 140200686117051) (lf 138554371571884) (lf 102265050841116)) (node (lf 123708011454609) (lf 6241755205) (lf 3285391) (lf 12885549120))) (node (node (lf 1122439) (lf 1433647) (lf 14564384921) (lf 3490133)) (node (lf 86321931657363) (lf 106115288604825) (lf 1013431976714764496) (lf 10469212167)) (node (lf 990879889489084556) (lf 106115691389089) (lf 202317522370608) (lf 11274838056)) (node (lf 3020234789) (lf 778319) (lf 3375385) (lf 15436636262))) (node (node (lf 684626317392527492) (lf 1450033) (lf 68725987057741) (lf 3514795)) (node (lf 84023517438318590189256710) (lf 4362559517) (lf 195719646969892) (lf 1695879)) (node (lf 14966595743) (lf 630853) (lf 15638143161) (lf 13892943916)) (node (lf 56628540137507) (lf 123159329751184) (lf 3522857) (lf 123159530176596))) (node (node (lf 1695903) (lf 106114751733905) (lf 139103322218653) (lf 3285391)) (node (lf 10330573015638421454868) (lf 35738356211743) (lf 15638257833) (lf 100065759117336)) (node (lf 87046201075363972919820304) (lf 1477229061658427460) (lf 2072701) (lf 126456051843126)) (node (lf 22542605918217) (lf 12544200348022960848916) (lf 3359035) (lf 22542605918217)))) (node (node (node (lf 11074084997) (lf 1053937981860438178) (lf 48934106603545) (lf 3539273)) (node (lf 1220629) (lf 11437512784544503480342) (lf 53332690051161) (lf 3473789)) (node (lf 102814874558611) (lf 140200686117039) (lf 8523735143) (lf 10469629980)) (node (lf 1335331) (lf 15906513101) (lf 3482023) (lf 123158187999296))) (node (node (lf 1122313) (lf 4228243495) (lf 1008925627905638552) (lf 3424599)) (node (lf 117108525670533) (lf 864792845495894168) (lf 1013431976446263456) (lf 11543085063)) (node (lf 2214846487) (lf 106115624206496) (lf 974931) (lf 116559507521576)) (node (lf 368677) (lf 1827023) (lf 3490073) (lf 14227767375))) (node (node (lf 112710479126669) (lf 4362477613) (lf 105181121517887267174711324) (lf 3424613)) (node (lf 100615985504407) (lf 3959791645) (lf 13208400242012121219142) (lf 14362402902)) (node (lf 14966579351) (lf 5704818693) (lf 15571026104) (lf 126455380754476)) (node (lf 100616656707747) (lf 6107619411) (lf 3375413) (lf 123159664394326))) (node (node (lf 2214731785) (lf 483379) (lf 139103053652125) (lf 3457393)) (node (lf 101715094462613) (lf 34638576148527) (lf 1941613) (lf 13087473688)) (node (lf 106113677910169) (lf 1477229061658411016) (lf 69826975096895) (lf 12482797626)) (node (lf 1333088032240467976) (lf 118761551593620) (lf 3277119) (lf 1333088032240467976))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x256643f84930b16256425e49818a3e25fe26184e092fb124425d48a787b2034c20445ab8b5601aa2d8c001114e16c24bdc5850a6e09642c18537029a0994457c8af0619163e2c7800080a3014410549798a6a14ec28e8265108125de084809492eb0d641bb45f78d4e17da431c09110c525ce26a89718a8a0a42343c6a70d0d25be053880e92db0b24116496b8906103a4b4c0e50545259e1d483ab046124de3c2893692cb06ec379496385de0b7438b4961862e162a4aac955045d257e138834292bb0f6c402469387d60fc22d2c5a500d5171e2568373080d05ce03581730b4b169434985c692b7147c3c6480385e61a9c40149598786146429c44bf877e0eec25f410f819200fc087495784b20994187c30f115f22bc03545ab8cee16aa4aac4ff0af1254e1d4848092a309f445a494f8f161e442448788929b0174099494b90fe01ec136833e8ba70a442e981fc87d7150c1f584d692930f641f9494787820ef4279494582ba01ea4a1c445081d250618d831900f524fe13b885c86530ca4195807a927b0f64205493b8722120249cc3c90a7524de364807a926b032424184109267070c10d822c9263086c0d5492f87be1214203492d80ba061409d492b84720a62494c36b0c7f0ddc20381cd0c2916762ce863e90cb0aac43249278fca15543bd492584e20cea491c435082118a617387a4870318a41c048258376080a2f0c4290162114c07e88250bc1158e15c8562924309f414e491f87960df2430c2a505460944430491d816203f248dc3d9083a0d641fa891990ce134a2c8c45307e5028603585a90b4a1a3c34985910b8e00040508176922f033c065880e922b06ec489c27d0521238e0e782a48c630d6447145e18bc218c442fc2910a8e0fca2e9c85f0ba5244621a855c921f034c2aa829a921b0474168490b86d6138a484c27504da01ea0c6c269031a01aa483c66109a524160b384b290e315e4330c8710cc1240e21688ee919310e42ae45c1885a23222ddc6910b75168e2d185c08b4f169c03549019002185a47fc36b11fb130c26f48fb8576205a47cc2bd102d23de04c812491eb0194119459f8b3e174a479c1e7054123c62a184d48ba31a442e848ef879212ca476c0e305491896312838090a7214c44248eb82de098c026820311d303f4473c5d30d0216f2472c65d0b9d238e26184d2918b159c2b288c491c3128c07b48df86b2136246ec0b111b710a40b780f68b7f026c2df48d98166235246bc35909ae150c1fa48d588aa221621388d08fef15942b3856b0f221ef43e987f71109234e1ac885691a30d641fc48cf8576233621b855c9193059c46448cb8856232602680fc918f10f42ae48c589e213b4129852e9187019409d48c181620fd245fc1870af60eb409d41018202082a3fbc7d30f7a0b6c16c872d0ec61fdc45ec50f0af5192e0ef82a08c4f192c2cbc3810b2e189a45dc065046916fe0ac81248327195c2df41818302064a45cc3c906f922de07082a4916b154c0ea8298916700c4019829c916307540fe412385a215d40ac81228c7707540ff41cd8d4e18ea0e3c1c7000e0732457c5ab0cee17fa0abc157115b024403d48ab81be01ea352c6a50d4e177a310c091049601ea2c6c58d0c420e02454c4c309a9229e34a858e914b0f3c29d48a3810201fc19948a187b2102244fc5410b0d22760c381890f3d18ce34886329137153c181829a91330aec2ae48978a3e14d244ac8590a75188e311838091271d9416c874a91230be4445488f817a223623e83fc911715ac2b887f090d30c4c43448898912161a443c26b00f522162b385690725220e17182d30e99220619e887f863e0c8403d484588a612ca333c8450ccd21f618882a290ef10ec43b487b90460fd243cc2e70e1921de05e811290eb0b8c439c2e70ec121c6340869e90df077c152486d8bd20a42435c195087a0452405c2911016135a434c31500f5219e33086810c6921960f18319054d218e124886182aa01ea42fc59f0bc907960f2807a90bb09bc03d485b8a76136442cc67b0cbb1a6c32e459d8b3a194a42bc3d907e9215626187a090a712cc41bc8370c61214615d8562909f09c410547ab8f560052426c6db0f8201ea32fc6910cbd1e063c086c90029212e14e884990221732423c4310ab921163538678908703dc2f5c5eb0d4e16da420c06b0702169c34a8622907f0a84152815d01d120f623883fc907711bc1fe46558cae195241cc43b0abd1a6634c88378d36194241ac81b0cf520ce41786788cd71a4433545f58b4617d2418c65b105f1a9c352482d8cd61a44355482b8d5617be34885ee90531aac413c6910c7d17a62d185e8904b1a6c2dc48238b42179a0c9c19300f51a1e34385489043112c2bc481f80ba08d22d7c6130b3701ac2cd85ae903b06a40f946378bc61a722d0c5a10c6d069e11a8231034e088240dc69b0d31206615a88178876157240ac65b10271a9c33348118d4e17aa407c00100d6163c34a85a68b2700042c98590901b1354405c5e510131a04330460b8b46182a403c69b0c61201600083810b221a3c31245e38b3a178a401c5eb0535200634d85e0831b169434985dc82fb06340be807a8fff063c19f47fd8f0e1fee1ac83f08ff30754270854505311fde235847f07251fd60ec852109c10bde06a848b05ee1fce20485470535) (ReplayFast.packedGroup 6 0x224c13f857b0efa1d342b38569055e0bac28a833d0e2e0eb418d813b11ee04da4eac2af0ab5269e3cc89a68ba702c42bd8695131a143428785650ad21fdc13f89bd072606ec157829106860cf42ef825704da09d4179882f0ba614bc4a081fb039e0ef44e9c4f50f9527463cf84350f39273e21588d6930f00244c349cd806200bc07c40e581ca104a4e5c5e70bca168440488d6939318b42f249c785f60bf42ca48e991d220924e2c65d0c2d270e17a82c6938306dc26a49bf812e03a24dec76f00260024008867e87df098c0b783ee9377197426a49b990b214da072c0e50932103a4dbc25103dd26d61638772935713b427882530a5d26864d086f89327029c05a88049317160c414840690b7097428483c910b525f6125852c92470d6426b48e1889a11441c048cb89060f0c25e48898a3a18322d7c35306d20dda163c54d111107ee2a5851f0b0906d60da87db0e1a1e3c14280b1058e1fc40fd87e912fa1f8c20f899301a6179c0c985ae83f71e3c38681fb0fb50d7e06983d90852177c2f381cd032616841af481d839e07fa2edc0b1052217942cf804d0c7602c414885e70bca064c30e859f085226c402688cb03fe22e40b181d305ad0d7e34788e107e50b1e05882c70606153c142835f0976120c2c386b10b8717a44c9435f883210d43f180d310390b1e3f481fb816210a4142804d079226aa0dac35f0f0e1be44c6874d04fa02c40da82910bce17940c9859f058e26340fd874c882f00244c541fb84ba07ec21585ae83f70a5402681fa858f26343a681b504fa02c414885e70c3a064c2ef882f10221fdc48787890a9e0a6c064804d0856232c2c38483082e248c1b4878b094e0df210bc4ff0af5046e03585ab0bb6170c10b811b058d26ce243848d108126c6023816d01f926a6026820286bf26844d4835e808301040ff435f86be1fda4bec43512f90d7e1af89af91d60b643ac48eb8f822654475499383760a42304c0090c110d7e058854f050a15ec27f81bb0522177c2f28811105e167c4048587076e13641a3835f1326011c1328202935b0f741f949ab83760d64480c29112020dfa4d4c3030fed269e0098011001219da34ac5690af6143c2868799132a004c34a49a5933203f24d1c54f03a6148c14c882b0b0926864c882d90de926463818990933f0b4c4cec883131b1e144c6499b8a12237a4ccc61b0b7926364ca898c932326544c84997878e21024cac57b0ace15a428780088c130044009862287df0ccc30386090b76186432a8429009a0f24465837f07de12ca4c9c3030a9e0a1444d88a7053126462bd85670ad2143c4c7c01300221a024c6c57b0ace15a4287898b802600443c04989809a22e24c3c013002219b24c2c369121b013421688b891d715ec2b385690a1e1a9e00986a6914f074c453481d809a2072453c1d1122d207607c85eb113516be02680f885d314ec2e8867c85af0ed42d7836c85ab0b5c38982d50e2d0b5e16b82e90e991ef6124832f00de09e23ddc1b704051ede2a782988f671cec39b880e8f5f056404d80ea8f570174116479586220ab419c890901be0a8a3b5c271056e0ce23a9c0290a2208d239cc57300251c762b9801085030a0414185928dff1b8c4b38231074e1002371c3a9074a1002192c11d064a0b4236dc26d04ea1b5e434890d00f510ce08b810d086603aa369c1bb0e211b3e13e829a8d7309f414c46a780221a3234dc34f08011a5600886768d2310b4475468f8aaa229a00ac6e300291a2637586888d031ad4340467f8d8a19fa33bc6cd0ced1a3636d87aa8ceb1b7c33a46738dce19ca336c6b90cd9195e37786568c9b1af432646238d82188a1c9c6d707251806016860086a300f41a843458da20d12345c03b10390dbe1de836e86e30ef41b8436d876a0d241b643938da60e4a009c013072500260048392802300441c940158f660052344c7bb00291a0637f80148cff1dac00a46778f2a005233ac7af002919ce3db80148cdb1c7400a46578f7a0052326c7390029188e3a980148c031b3c00a438f871e00521a8c35100290d161a28014870b0e1400a434f869e00522ccc6010b3117f630085fc80d7193403540018cee00021f1c68f07c516ce34785b28c231a3c308460d8d2a188a2c7c6950b1d053e306814e8baf18342eb462b8d2218aa30cc6910c31171634d85c48b5b1a6c2d646438cae190a30ec6570c39191e340867e8c5b1a04336461b8d02186a27dc6a709f5110e35384428a931a342a4462b8d1615222e2c6890a9113ee33984fa8b5b19d427d44438c8e110a1f1c62b07c516a631683e2829f17140a7406b8b5a01aa2cac5a900d500062ca80008b331664000498389fa14ba2e3c4210b8d255e13189569253154449449178062245a17bc55505ed229e20f88a6917f11fc45f47f58aa61fd244dc285113521ae15d886a83bb00cc0ee41db8066076a1f1c34b07c50db601a836c81b300c406c40d78062035a310c3c10c41055e1df815680af00dc02b43d587760f521ebc3bb07ad0f4e1dd83d281d300e407440eb807203aa073c03901cd2076126881c83df00ec0f7452d878214b20f9c03b03e512661df849886c70d3c1b14365869e0d921b3c34f06cd14ae1e0852a8a5f0f04297449b877e126a24bc3bf092d0dbe1a8836e83e300ec0f8437186a20dc202cc03700b1)) (q (ReplayFast.packedGroup 6 0x1e2c53a89290df2292c52d8a670e9a13fc42e878d09ee1ccc12e81b7079229c629d8a710d09217642e87890aa2292c53384ff05aa1e2c26183c906d61fdc28f889714db199c26f4a4b90ba0b544948a4b0e660ae421f855c949724a442e82d50f0e1e243c586f908460d6447b492992521ccc44c843b0f0e106442e82d50f160f2452586350c66202432981bb11be14243a6898d089615944a784ac9497226421d878706b221743c483d908320b543c58a6d07ea112c22a809f0e2e22fc53b857a925321743c4889908761e1c1ec8a7508320b543c584f70f1a0d641e489290aca253a440c4df0cd61aac51c485d90ba233c37c485d94ea0b543c587850d92292c39984f705721e3442383c909861e1c1ac89e50e2e29f453484ff09a6197c33e88970f22220443f885c94d31e142bd846b08fe29a2063c0ad018d214e14888231109031e0b3845510a503060608005018d289615c8a7d144a250442ec17b10ba0cea53ec18b04ee0d0a525ca7d0eca293421887870162293420c8a4a94fb29f404f80ab01621c5c3c38431111929f616a878b14f71dfc3c1891503760f24026842d0bce17940c9861d0b3e03e44d8837f03fe0d6c4534a758ab2156c15d82b90df21ccc53a8789086226743c34a758ab60ae439982bb0df2156420c89d50eca1e140698a750f0e013453c809f14ce15a42b386e3082d29e607c85b91002245253ac2d506be1e2a537c4310ab117ae14e85eb01f129ae15c855a86bf02c41af8914923711ac20b42d594d61e1c16a891b05760ae437c899d0e65246e3c285690ace105c239857b09fe29ac3c3855b122215743c4843d0df20d6448d878d09ee29bc3994a6b887211bc53a8a6a933b0d64537491b89860f6420e891b06b2112c269886707e1246e20e836b0aa20f6426183591236134c32d8663039a1874205840706ee0dec24183c301de12dc21e86f885ab0b544ce877c85ab29ac3be878508e611dc23184170a1a0b5253bc98d0ace145253ac7850ad2159c1fd83a5082d29ce26c866514e3175c4d44a6f885623de05888f694db0f641f2841d0ff929ae3c2857b0ad2159c239841694d3159c20b4a5b94ce26342868a5a94cf15ec2b38a5a94cb05bc131804d079203f42de85bb0c8e181c3298539066616042584a5b8f0a119c52d4a6382ce03da530c6430cdd297e026820311ce03ea52ec2631351296e23c841694b30b743be4a578862103a529c24d14a521ee0e082908033005c00c887a94ab0f242584a538352087a526c2af0ab929160568a45149a1d1c27b87ed083e1f8c48882b9149d294613e82f90535107e1ac84c3085615441b5891b083e18bc31a88130c36137c2988376949f0b943d14a4d815a10ac525c35911ef06ec47b85450a8621ee43d82909493136c27c48f7837623da523c2910bce064c32a80f7126a12ba522c7e913cb11540b380ad08522792521c62d0be129061fd83fd147f009c1b248ab87fe0e8c1fe4289855a250415082a303da22aa143c2870512163a51ec583106720cc29a4a3b8b76194a51cc54d0912160a51bc42707f2275c1aa8840946b10d42ac4a33906614e2518c2af1221215e3f389110fc1107e20f8856940310a42298a010af128be30d8634945b107c4a44a29885214140268359145128ae1818285058e20ac4874a2988a60f242bc837f0c321a72513c2af063a0cf2512c2af12820cf2511c4290b21232e19e834305e6095c46548b5850a0c0c45a8301905607ea17fc30105fe1652510c2ed0e99280634e863307f1252e43f8a011295207e13a881e943f0f741fa428b85160f742e24a1d8c4a286e263859294331adc38d8840942f0c0c2c24a1582c6033c07d4a138a3a1612313c33912d2242222ec62708b9284618e82a2941f142c2bc4a0d87660ee429a49fd898e27f24f7c9cd13de2102505c04901f9256614c88a70535252e4ac894a9413080c0d08200940f077410043ad93b60eb4283860c814b141c28084d1070216641ee80a507e928163e780130012004434446a78f821a9a4c7c5690ace1c0c004898e9407159c2b489a691c7032447148cb8a76232c2c34a0184ae0cfa34ac6950e9d27fe18583090b4d27f60d884d4931f1c0c2b38569131d05a60b484b2911314ec44483cf0b4d27ee02681fe93f327a4142876893ef00c401780fa93eb096411f824303fa134429b424184b214e429d824109a207f24f9c3b3076e12c21e3c3c708a212b24f8c58f0b9127be1a5834707e927b61ed844107e5110e1ed844d090e110a2d8c3d907ba16c406c41438282050c2c341778b4a05da4f5c3b9076e160a4f4c34b069a1a1a0d3c48d034d222629d8537078e22224f3c3050a4616121d6c9db09b20d7430641b5836a0eb43a349e38e7a278a1d6c7330e7a15ec2b3856905b21cbc4ca850f0759278e00483ad8026004432641b5836a0eb44f149e58792214a4f1c7790f1e278415786eb0f9e0b642e9876093c30b4c3d149df8a3e152c2c149dd8132030a4edc501098a13524ecc0c901ed275e1ed844d07e5273e28e85010a6d069e183858680c301840d349af87860eba4cfc8330a6d0eb61d689af0f0d1a9e00486a6875b06d41d648f789ae199433185e90b420a442a388c091270abc2e9c343067a0c6c48443ad9342267c05885d303760eb42f385e50b4220244e743ad8522) (q (ReplayFast.packedGroup 6 0x9bc15c887f067a055c2c5856d110614b2106c0a10e660ae41e187fd157a1d942f086c70f1608343c388470f12034c1a18ac502c20f2456d420d8d8e1e2c2f080a10e660ae41e187fd157a1d9416a878f0f0a1b2419d834305e605840aa820d10fe29f40468717015a03f42db85b91022201c32e8a230a8e14fc14c81cf096e0842106c2f301421ccc3fe80ed157a1e44197807104a225541068211003e015a4aacabd0eca153c0508733158a256c4cf46c781421ccc15c83c30f0a1b2419d834305e6065c43f879101421ccc15c88830f1a2b144a545e181421ccc15c87fd0bc21e2c21289110f111786050873305721ff421484230f0e211c3c443c381421ccc3fe82d50f1e095c1e182e70efa0ae44b186450f1610a416a878f0786095c050873305ce1df415c89630c8a1e2c22982ed0e9a1ff405887850d920cec1a18a7d02c205ec07e85e100f616e40d6824f10362552322c18f068512de050873309ee2b14318878c8787028439982d50f1e1e1c1e1878b08720dcc2ae43c384ae028439987fd157a1d941e18aa10efa211c3c480d30846220c1a1878d02c20f2407d899915450f0e050873305aa1e3c1b9c2b9153902a606985cd0baa20440c98ae28143255c3fe8a6f084a013455e876501a615545338aa10d8e1dfc3c180a9079a0dcc2d185f515ca02821b9c66505aa1e3c2828a9f05aa1e3c28286a30c8a02a41e189570f161ff45378425157a1d94069855506e60d642068787090610e441084b68153255c16a878f0a0a1ff45378425009a2af43b280d30aaa299c3bf878315c209940548ae50c3e191433286a306fe0d641ab81bb09aa276c2a1857908120bbc220845c95cb034c2d185f515c703ec0a0890e95c30b543c785050ffa013456fc53b04831a142eb882481532a844ab82d50f1e14143fe8a6f084a013455e876501a6155453386c70efe1e0c054859f0c362024323837f13fa0d6c12085a70b1e028c53c40a98be216f4050c29d01f203ec0e981d1014202a40bb495785aa1e3c28287fd14de10940268abd0eca034c2aa8a6715421b1c3bf878307922b744fa816312ae17c434f890f053a074c2d3830f091228f42bc851d089e115c30649578ffa1e0c3638abd0eca2a845338a6f05aa1e3c28289f502c6034c026842507922b743bf859f0c362024323837f13fa14ec1ad82410b4e163c1f089570b6e028c07c495781a6155440881cd121e1024244895693eb034c026842507922b7407d85b70b7a16ec408859f0c36191c329890f06fe14d452a89f50b02122c1874add82da099456dc0fb0a762b6632385bc901f074c0e8880e95af28ec07d4ad5809a29e253dc15f01cd29be550877d15aa1ff455e876505aa1e3c0268a6f0aae267428281bb0f0e258c569878b085a29ec1e4809f07fe0d4c1bf89c509b12b4e238883d031e0fec26080bf07360d92537c78914de28d43c54a6f8f1229bc5694ad58f1224443c5855d08622b4e3c387fd05aa28a43c74ad181920da42094a67957a09f43b245458aa6034c212836b0a8a102c2a38543053a290c27145458aa6191432085f50c5a0a742a284e2929f15f455e87650ffa034c2aa84050f16253c16386b10d5e17d43218a66959f151c2054acd8862295c2098a9302be0ff42228498933f267c2c24acb8d521974269429f8402212414f4287850e0a72564c491086a10524a5c1fb0a3e267a3fec6f90ffa252c3994ac789a627141bb4ac585aa14143c74ab78f5e04d24a5c2bd05aa252c3c7495b89ee256a4afc4f70abd252e17382ed12c61df43a6818712bd1ff637c82d50f1e1ff415d8a9c9197141426c47fd8df21ff446687888ffb2af43b282d50f1e1e143648555156e205c3c383d9083a14140dd88df0cb61994331865f105e17a42d0867d122a0bb43fe82e712c6027c3a6844b125a1df40c4894b11961e4255bcac50f16108416a878f07b22ada31fc3590c7d2b1640b8786890b122c2428840958714145254ac18b1615bc24b4abf82a60a8a55ec2d50f1e1e1436482e712c60bb43be874d055e2aee4498a95831605ec4a08a9495730acc4414ab78a0a0f9422987fd156b18cc34e85789567141426a4ab1837607f2557c35308012ab62458a549557148c28e88408b230f64058859095530f2444b4aa789ee13ca517ca2f06fd217642e8650954b02c450048458a0a0f2431888450caa198a551c36b06f9171e32a85c707e11a662bc8699095923f62a5851f11f92a8616a82e70f1d2a7e0dd84d891ff153428f88fe953b0b9c3be4a9b8bca167c52e4a9983d60aa2530ca6108192a5e1578a27063a05ec54ac9090675210e42186ce9527104c207815f012e039a519ca330ca514ce2998584952317bc547c6ab058d28ce2e885bb01fa0a3c10142fb804e0e1c1b2425b85f6148c12d8a330b112a362288355078e2a2e41b83f095130f642034a8786ee137c4098614950b0bec12d83329507187c04f886c950312244d982d706ae0dda53fc6a90d5e1ab432e861d0c8e135c1bf8539035a00fc53bc257041529d62a184de94d31ac42fa86ce932f0f3c4cb4a678846243c2a3840894b702ac2e04a4b837622a24c9c3690819246e22684511325220e27b855a85ab0b543be82e511061c5c534850d123526361e4853892371e144c6850f123524a64c6874c90bb201c1f942d585aa) (ReplayFast.packedGroup 6 0xb9c3f44b3b88621a424dfc9bf06652c8e2ba8b23026d2ce63f482e70f3d2c9e13e890e937f05bc43c432d966a086c00680070aea2c9c59c8059046208b40d28573002611ec1d28b3b073e01c4037809506e615c43488401065a10c42ab89bf05492cee43482cd026e05540ce4b358aea2cd259cc57516712c9e2ba8b27167324cc59ac0650e712c9e2b5821b001a2c9c2b8832506220c8c03d87ab034a1564218836f09e229cc59a87e90fe22cde44087ec94e729cc3f14b3585ce2cce3cf87a511021e82593c00700b2086c006855b057e0cdc5934b318a1e14340094b2f8e8e2cb6173873496570b9c3d04b2985ce1d9a593c86900ba0254118839f07a52c7e3a18741163e1d12592c4d90cb6199441785e9122a26d64da877494e70b9c3ce46918d2215d453983fb164711ec39c4a73843600340038365074a0e8c1d3823110c60b3409b4691843600342ba873905a215ac455847b00ca047405e83fb06a60e9447a8231035a070c12b89090d220b9c3a3870d14ba173c400865d0d8d1a4637d87a30e6a141453941e98e8e1a4438641a9834a06a40f487ab0dad2c8621b836e963f22043a447b786061eda49dc38912752c76233847913791346058887b09a20a4258dc0b107e52c66132825913652c5e2c785c903b92c5618982d09627147c4dc4af186b21d4a573c39b08052b7637b899d0ee1090e2c382430b05299e0b6804701f52996403885e928b08641164249806e0d0c19e8249011e2512528c04d01f528be21c8a4c8b4b06e40d7859282eb16940ba48e591ca237a498c1c3126128361fe8ae715c1039e2078a9302be2b8400280e693d7153c52849c98986154c0ea89151392138a4e5c1bb133a1c3415a87791396245242dc04715b91d4e0db885a86c30d843a943cb80920f2a2d8c427145d145e2168a6486970d2c2d844178ae215b42b784168a27144c1c4851692f727ac4bd4979941a25e251bca67146d2b761e78adc8bb709f42ed475380461d4a1bdc55106f50f2e21683ca957f0d1c5784aab87722aaa4cbc3b3132d12161db84848fe715543f9480f8066203a3fcc5530ff12a362138a8c803302d400c49b3876e26ca53ac55114e9077e15581de818f10ac06345b1806216c250cc71f14311ece35d87b290c3087c430432b86562afa2c8c4290b210146139805096230acc4af4a5985ce296216bc03505ad18263ab8608882f1e1420b4a4f8076293a4aac57312a90dc601e8370961f04ec09a8063023e195a582c7d300122c120f7c1a903dd0dee20e836b07b2130c1ac84d70cb6198c0e6861d0b42102c1bd83f5019200fc04f8112961b196c26b43cb879605b41be899901f5298e069842314c52c2e1e48376961307542a240eb80de01540758114960f0d6c0e084d6960b1f4c00980110cad2c0e1cd83d4960314342bd4a75839a204c53a840a89f713ec32d4aff86220a82419c8330b1101460e2805095030f2421685050af21a6434e869f0d42123430c86470caa14d4259851d0a4605b454045af8a0a115c2278aab14790bee21882fb0b5e0fea17dc4310786039417d83fa8cd719ac35581fa95fb23ac3ac44d18366134244bc50915ca216642c8896907f087c41f4969928225a403d4afb83c60c8c1504af988fe15ea572c1bf0a1222a2222c20d086213dc1b88a5701ca0e1c2228a3f878628fc1fd4a7f83f6130c3568a7f0c5a2b9246ac33b067a09bc1b948818a3e2202056c0ad11a92bde22a84b295eb130c491490b8986242a579c3cb06fd2bc61ab835b10090576152815d05412bbe40a84de95db0d0c19d831f06e528be1ac83c9145e2212575c6430cc52ba6056841e94db29b429a4ae788f611a40044ae187fe0ff41d18364843f00e401d82a482b3025c200409b813605620efc3110542078c0ef8ae104e209dc36b8573043d2b960e7897e906b14142298537106a15e242ec16b08aa21724a5c505129514c620d845309121a7432986ab0af212b42988a3895c70c0c1634ae186e60ce256dc65d11512b1619c825506e52af6188833a954314144544a9d8a9e27fc2d38a8b891a161a42ec85d095d29be2a5898094cf0d2c1a383f6907705bc4ab415982b203a2254c42f1075127e24f84a91479293e275837094431c2450ec7d7133f26743a1436f807a0dba4c5c2ef149d13be0f384f709dd261e390898692e32a2c256488186d6153421084891102150c4c5495b885e11bc52048ad82a222b24abc04d085a03f24aac56b0aea281203cc07700f20cba141c1bb0506028c148494f87ea150c26944d189a202941ed83f4908b0f2425647fd898a28723c7c2b704ee09bc4a0807b01be0a9a364c48709591b1e1fd83fd06a6027c4b884d68c43045c0a98112847308f411c84e08bc306cc2c94373831605ec03d40838102020c29d42d5863a0cf419d8abf0c410796041807f09610286050873305aa1e3c1b981e4896f0d64500420d8862157a0f2c20d007e028439982d50f1e1e1436482e70efa12dc3c684f705da258c3a68a7d04e20d0c108817b03c912de16a878f01421ccc173877d096e0bb44b1874d04e2178419d83430c8a0bcc0b0878b129e1e2442388450f0d12de050873305aa1e3c3c286c90f220b9c3be82b902ae0cec43f8a7d12c50f0e21883fc841b0b543c78a9d05aa1e3c0508733041a09c4510415784ee)))) (q (q (ReplayFast.packedGroup 6 0x15c44998231045a259c27f81ad0a5604241798869031604ec04f839507ae24542ef85e5102220244a883668213086c59a800d0db608b40d281dd04620e7c4b380a9000e003c56282550dae0dcc04a813b0212030a1ebc7490e7e1d14398854b098622a413e865b0cca197c34385e90d3a15e41f4891284f70774049800d04362cd413d84b909f2218c27d81c3110e08cc08e83d689f7024c13d8b2c89f324cc59644b984f6024c2bb821b166a0b4408e8887165d0f4e12b869084f706ec10d8b35012609ec11884ff05ce1e843b388a9098607542a9865b102615c4270851f0f4909ee04982570ae209ec083c7a10f4a141408343958eee1bfc3bd436789b20d643ec427b85ce024a10ac8070cba253a0d5c04d0856080447380f8820b08540dd809305ce085410d8b350356095c082822c8357086c0d4821501261414054879b020a06ac0e788e5156104160d28104842b06a44988b2d0125041608281a981522cd410d800d000e15d400786db035208543ca87390186259c09d421584362cd400680070152024c49886db045a08540d481ad046213fc007836704f61cc432282bb1226030c2f1813b0d3a208213dc36704362cd400680070152024c36d822d042a06a40d6823109fe003c32282bb018604ec225827b12262b721b3c21b166a00342ba86db0352027c09d89670e7108560d4800d0152001c007821b166a1b6c2ba80930aee085409d80c3046207741cf833f068625dc434432387a6025213dc6370af108de1e4853484531aa42c2421592ce12020d4c00d0aea086c36d8931166a02a40d4857101260b040cf8161031e061c1b982370626095439c8519072a288411681ad046213fc10a873f03fa1bca10ac22d035a08c427f8223042a1acc38787050dfa114c41a85790d2e1a74417865f13b626fc58c853d0b0508560fe87dd03fa1efc36c87a90452113c13d80af014616642c983810bb2276c262821509f509ee1e4895715b214d2114c7bf0db21ea426d8a8083fb02c422984290af21a8c34e85e90c66217a082cb350152024c0d68105045213fc0fe82e70f361d9c46f86650cbe17a434e89150af2027c2258453113a04ea114c571021607f415a88b705420dbc191898309e907f61738b3b0f35041608281dd8aea1ce2082c21b001a2cd411886db04ae02a400381ad020a024a08cc44b10e104161b3850505ce1e6c46f865f0d3a19f42bc853b089626ba049c0a90aea2cd40498b310fb608a44998747020a22c415d81870685042e1578afe820f2c4c5254105800e15d40498b310f46086c59a8229045a24cc3a381a5035a02a43ed84ff001e15c44aa888b12ce0e7c082811d020e04ec04f80c3023207743f481fd086e042c59087e30ab613e427a854d09120f2428c8a3c83fb027c3d187470aba0ad407f8779082222441ac8b2483bb10f425c41198906126c45b87791122153c48a86a50b0d041e59a80a90aea024c598821b045208b42b8895512ce0414166811d0232222c2b989330e8e1e8c0d281ad0fb613fc09488b102c2098c3dc87cd033e0034496818900f61fa411b82550a3214ac29b84db0cf21a1433d84430c16175c32e83ad066607f42e482f903b90416003800f026e04e40618107020a1572114c00d0aea086c59a8093166213fc36d822904f61d1c443811d05a2218c4aa83d7875204da13dc7a304ae086c0dd827b164606ec2e685cf1022197452584d50fda14f40d581cf03d61ae43bc427b8376086c44581ab05f2073c3bc8ab103d6173c56d87ec812702a4006821b166a08cc11881ad034a070c12b86db0ad61f6c3a387a301261fb42b887f104f61de41eb82f305420ad4458c99d0e19208e409882f11fa277c1b4896a87af086c59a8233035a130c05487db07ae196c49143d78ae21fc41d7c82f03f509ee17c88b08497208c48a40938ad62cd410d823303861d1c00682310db61e8c05487db034a267438683af01260f541eb827b073a062421e824b027613d404f836f111622dc3bc854f05f224542ef8811105e27ac49ac9350b0d0ebe59a80070aea02a41b389cb075e1ce24e5c56b166a086c11981c30e8e15d405487db133a1c341ac8231034a06b422587390ae615c423a87e9084e0f245a084f506d22c841bb855d0c2e2cfc4e54b41849614ba59fc8070cba1a4a59dc99d0df522de15a88b6916322c44248950964707f40e781aa926307844984887801a24cc1398886937f08c411684ff035a13524a5c6290dff07ec354865d15411a463a4894b0e8902a605484390d210cb6173874683d30b9c3f640a9815210ec34840a9801a15d419687391676086c168809b023a1a4459184190ae215cc2b582c1015207a437f8b3d137e0b9c3f849bf937e0be454cc2e70ef126fe4df8603105e0b1c4d5c2e70fc51bfe54c8b3d05ce1fc459b87e283d30b042b58b3b065a15cc2b8821b05a2026c3488419001a15d439c811d164602a403282570dfe24cc116809f035a26ac17381e89357098c3a140a986de1b2c3cf86fb0f2e1e4c3ce87a30f4a2ccc1e4854d0912220454c89ab0ece13dc13e80a90e6a1414540826513ea058c2d74b2392121bfc094833e81531b2c3cf86fb0f2e1e4c3ce87350f4a013459983c90a9a12244408a990ece09f40698505104a2a0442d80a90b5d0cb6196800d166a218c1668b22967b) (ReplayFast.packedGroup 6 0x1cf43ab8acd082e0da405585c1133226223abc5eb009a10b417d83c90b861cf42188a4c8e7b17ac2a687e308fa15ac392873985b602822e1c5410e4210c41e183fb013e0d4c1bf85c30c3d1c862a6854f0ee61f8c157856b0142001416d82d90af61c943ad850d0a1e15a41c98aba85f715f42a7854d01b217ac1e4842d093a15043b3879d0f4610c40dd82fb089611f438c80ab02ce291a17dc54105f62a0c1e14637933a1f622f5c6370a9a153c4ce87d50ee217ac51887d68dff013437f45eb8c6e153c4ce8771055e1ea43df854d0a9601341e4842d03761bfc3ed87030c3e196433288b906fe17ac4ed836d06ae1d6430788eb0d93183422586c88e0706ec2a085e90bae0a4441280ab04ae1c8c1a1833b031605ec18c884c8dff06ec29e850509aa0b7433280a10bae207408546a585ba0282348c53d0a8206ec282880d052118de06c899d0f3517ae29e85ea8c27058407b45eb8a12270206cc2e70a9a03642bf81bb0bd6027c05882fc8bd7150454d82908b6726743ea457f8ad6145e16980a089f7256c1d2857a897f1fa421a87e281b3036425f82e50e5611c427cc99d0fb512fe239846308ee159c172898681b303640fa80ed0fd20b94393847d144112e6172872681b310b406c828f0a2d105e3bc877108fa1c5206cca5d082e028c0b782630baa17440c986550c0e27cc199857f09620f3c06c44178a820a442f38193107510563ed872b08f611a450243e988fa119c23c898685fb1f8c1e187da81b30bf40b789f70a9a153c4e385b301b229421ebc7e10566211c3ec838b86b22302002c00507d2152c2a7838b0f950efe27b82bd10710ef629a867b0cba18c21ddc51f0a6a0ebc33c415989ee13b2002c0050d221e62002c3e9000a0ef41df82b911061f2c0ac87c514ae244446787c10f8e1c0c21483c9082a0bcc49288970ead056600282b911061f2c1f4815909f6105a0acc1590f9e001415c88830f960fa41dd83bf0e0622043e383d70e422ba446487c0882f22043e3441587d2001415c88830f96147c1de83bf14ae24443e087c706b20f2453f420782160c442ad820706750ec61b58b0a82d30f3c0b443678b32184a0acc00505ce1e6415c815906ce1f1c48887c5076223243e0850511fe101e40a863082b30b740ac436787620d9c1de83bf14ae1f041d883c18a0a12e21d8c00505ce1e6415c88830f9505660ac87d2800b001439e405780ae082a1c5c38b0edd0e361b584068717001439e81e709ee251a1c1c437082905661c1841681d307544c0407982de098c0268a3314a901de1ac8505156a0fc2002c3e90d221e641c5838d07060ec417980050e060aec27d88cf0f8e1f14244807710321f0420d83d907920d644b88455130e061c19e407787d21a443cc80050e06233c3e284fb00f21f1a002c3e90c6e0014026876f0a9e09f41de83c100ee034c07487cb037612fc0e784f481d3034c13e841909f207543e080b10bd501de1de83bf00ed00161de83bf000a01de3e28a570d4900163488799055e18dc1d882f307d203b4202841900ee0e0c15182a101d2073c0028365037601344ce81ff0f82175421c81590caa1f1c2258489108918de3488799149a0fa43b7854f04fa0ef41df840f0f8a034c0dd804d0c6e12fe14e884903fd0ec61de83bf0762295c3e086910f32233c4ce870287630fa43e284bf0f8e12241d887030dfe1dbc40c87c108360f641e4835912e2112c22987cf0af613fc54f8831058d1bfe348879907d20a4c03cc2bb091215f41c5838d07060f2421088170f820f641ac897108aa114c4c387cf030e0cf42b58078876312fc3e387c50f4e0ec4211804d0dfe1dbc13e890f01a617b42f885f31002167c0c98915050612f450a8a67015e203a37fc3e90f8a12fc3e3804d084612243488799055e1bfc35886af0bae19544128a5504ae05841a146ff858e1f1236bc56b014112fe3e286910f3213ec38186d70dfe1dbc48780d30be6064c348879909f61c0c212804d01f603e40b080b1097e10e43e046ff8d221e641c5838d07760efc1c182af0dfe1e1416e87cf07ae0b6c4c346ff87160e341c183110ad61f3c1778987031e0cf236bc70304fa1dbc51786a5933a1f021f4c6910f321f4c1f487850aca0b743e7469185ce0e0c1698955014113ee21e84fa8c6f0ef41e081cf03aa274a2ecc2850f6d13ee0ca84be89f310ec5848702897b06ec0ff44b988a621c431843e9877e0f044b043d7831e11dc25e41498ad605221e9cb330f390e5631883c910b10d9e44087c4864b0f2444a423784be08da13dc8810eb508de284827a8293052411b87a282931f3c082814884f726e457242378f9e003415c81dd94fa21a446a41a5841a0dba0aec15d15f601ea0bec43506dd052617187608213237c32f867d046d041e15c8882820b041405440ff829203da054c093043609ec2b88b3503ba0c941c4852b021202a44438577165e095c17381068153003410d8b3503ba09ec192836705e60e242b8852b0212024c054822d12ce069415082a904aa01ec07f813b125a05f410d822d035a08c427f82e70f361bec0fe879e81ff001c00780ff01850d9e59a821b04f60c94443857103ba0e24049852b02120d9c0d6822d03760f4a1b3c2e706cd0426188810886cf252c3d0427b83ba0e2404980a9001a086c59a827b0db6)) (q (ReplayFast.packedGroup 6 0xa841238858912306a4448483b8dde1e943f887ef02320bbc2a9872d0ef6208641d882091cf18c443388ac8e070b6c36b454180b2156c27b893f0aba106447385eb088a01344ce87db0a0a14f42a0879b0f7e1ea40dd84d50cca17a42d185d70e060a44141820303fe1dc40578265142a203a0efc1df0e91239e02c893f093a157421885eb11ce06a419542d5843e0b52195c6eb0f461e9c18e8a2705aa0cac56048e780b2156c27b893f01b21e943f887490dfe239a472c7eb0fde10d4472493f81b2222e17382d31116028248cc6310fcd24262bf87f09183027c1a988c091d723943f748e781b21dec2aa87e5093a03b429e8acd06d206ec282890d138a1352472c5510fc923563f685530ef122b6215838a913b227445648c58f3a15443d048c18896100a45cc7e70aa21f7a44ec553113922b63bb85550fc1224644887e2913b15443b94895886210e4449c7df0aaa1dd2448c5510fd9039e0738412910f06fc0dd872e83bb29ec2074005800a07720aec00502b904160028104815300140544249800a092243fc005141921c6002893e90d300145984863800a2bb2049c0050125218600288ac8f1f00143c7485f800a235242cc00512d121260028a249077001454a4157800a055a41cc005152d0dce0028372904300144494289800a0a222e9c0050ba50026002800880230014008481d800a265238ec0050e39203600289088db7001436d4013800a004a3cac0050f29202e00289408653001419447ff800a21fa3e9c00511891f3e0028860830300140c042cb800a21a203dc00500f5016602c82b905961f2e2b285710edd0d9e1b3836c8f832cac3f647578a7e1bb622980768d232ca43bc42cb80b20ae406c82bf8f4a15fc313405981b217ac02c8119057e06a616e81a8857f036408c876105b206a62b880a082331d8c17687f080b31d5c2f580d900b2028416e82db0e8e1fc43d3856d037626743ed84150231016600280ed0eae0afc06c8571111615cc2ba86ef0ef60bbc58285530e5a1fbc0d480650d220cdc19a82cb10d21edc02c4691800a15c406c85550aa61fbc2ba8573160a01940d486ef0dda1d244458691059e047c36d822d04621f0432b4691800a1bbc168821906e61a4202cc38500b2047c04a839d026d1f1e12c82d68f8b06ec55947338e621ccc3b846918266027c34847c18ffe06b401287eb0bb61b8c3ee47b780ca08b44b3802502751e9e3bc85550fc51e662f489148eaf17ac15787570edd1e1643a87a305da1d3a3b7c0a114b227823abc5eb055e03642b886268e7b1e8c3cd873381621a42390c2e70d9313e43a3462993161cac17387188c4f18a43f845eb81b21fda27dc99d0e450f5e16c80a0842f1ce438c41df933a1f72072c3fb004f009c1fe40d98a9e077c07280d90ef103962a781df01ca15343b984310ee202c421a87750a7e1c8206cc1df0a9e152c3bb80d90e6213dc2ad854f03be036439882b909f5077e06c854b042e1d1415981df07ae1fb20efc0050a960b9c17782dd0f421ca4050821f03bd0f5e2a5821701ca15343f084350fce10c43ec87b50f9203643a284190a7e14f41eb83c90c6a18cc1ac861b1012194c1bb84d306da13fc28385010c1e1b242bd421781ca03642a68217086a2ae43a042179572001410b80d90a9a1d043a382e705de0b7417687350e221ccc39782af02160c4410f81ed06e6189a10bcab9042d0bee2808840842f03643a180d901ca15343a084310e7e106429f853d07920e2c1ac80c70c6a1c4440484d309fe085c57c846b0b85039606c854d0a9e152c17d87770ee61cc427b8a350a9e039417d8771016214fc3ba85eb0ef21c862298a230c661a7428285788bd7153c17d854b0eee036439884f70ac613ee2bf876688ef2ad451142fb8a960bec06c874505661572222c53f0a7a1cfc3a3842b0a0a0e2c1ac891885f7152c2a7854d01b20bec22280e5162228c439f87350bd613ec23b87208bd70364588854b0a9e153417d844514622cba27dc42b0a7e14f41c583590c6a202410b84d2888b03640728b110e7e1d0c222844b09f6293439a44fb885214fc58d86330ca605bc477444581b22c443a180e50e7e10a429f853d07160d6431a880909a613fc27d40e581ca153c06c87310a9617043bb40e58a96153c2a680d905f6111407280d9162217ac51784710e6a1c8617287108bd72c44072844b01b2152c39d87370d761d0c540874708ce11e42e1c56713c503962a5854f01b203943bb87310b8313dc2ac40e58a96153c2a680d905f60394222c745082f0acc42340e581ca28bc2a5854f01b2153417d84170ab213dc59740e58afa152c2a780d90a9a0bec072874506e20acc2098039088903962a5854f0a9a036417d83c307f6009c2be8365070e03941b483a506a614f42ac84f70e8610b41e48ac709f714142bd874685f71d043f08b110ee50466218853d0a820f0c1fd809f06a6202a06cc0d90bd60bec29e811881b3153406c85eb05f613ec2a786ff0ee513ee29e879d023306ec3488505013e135408c83c285f7153c2a680d90bd60bec27d85c10b8610c4526877908de1dd22e1c773145e1f7a2e0c54f0a9a13ec39083c308620fec0138365074a29342bd877889f71e743d1879f086211bc20bc4fb07f50bee076857d0a9e17ac02683e5093a10b41e482fb0b86) (q (ReplayFast.packedGroup 6 0x12241ec8971089615ec27f88330a3213d416381cf0d6217d435c453f886e049c20c807701da256c3cb86cb0f361e741ec84890a7e1e8c22985c7116e1fec328453f80ee256c21b853f0f39256e21b841912b615fc4d5883b05f209f417388b30f721f341f989918d520b1a459ca91116505ce2578173095924fe05d893e92d3037404e49618912114c2e382c68353018c09d81330056111c0d442f585f20bd43b241ef843207ba0cdc19b022908de28f823692a300dc089494d921610841b58a608f4b15cc43f407780ee25da23bc4890f960f641ac84770f4a098c1e48a8d0c2e194433d897106fe096c25889cf089a07940b28a18913b22043ea47cf823a2272046c0e10226044404687ce9293122420443e987d21c8a4a0c1a109c5152647f862d0a91248e05d894082f3248c0bc4941816e00520bcc17900f5248e02a8185021901de03b8923086e0f4a491c92309d508a62e28228924701dc2bf89230c4d249e15289b70545248e3e08437110226aa48dc43b0e45235e4408724917310ec3ea424d849a07ba3fdc8070ff522de12184af095a050c0b9c08502e522760bc8132912711fc5824891806200d420648298016047c4a6807a8f4b1c6c35b871f07e61c8a349c455016625222a6c4891511131e05e854c87e70d6432e88070376135c1f988d7098a131c48d43f386b21974403869311090afe24482c71052228203bc0770562220a03bc43700ee10ec20c82bf0f4a1e743cf879b0e3212241ec80b308aa0fcc319865310890afe15f82e50e590afe25c82e708760afc1728722857f10642bf87e3057e1caa29ec7410e7e1c4415fc4890a7901de15f807710bb1e7c275c57f167901de21d841909d61e7439a879b07b214fc3d1845300ed171e1ec86a90d5e201c32185c680ef01dc3cd453f8f360f6424486cb0f2610641e48a8d03760d644b8844b089a15ec27f810911be148c32d86630cbe073432a867d1142295409f897889d7145c17384eb0ad61f8a275c2e305ce12242b582b509d610ec20c87db0ec204143c7853f0d12018c09d813308960b34027810d019222840e683c90c9e12b2166c11d043e01ec16681ed054113ae08184ea8f1f02dc05d86888eaf02dc05d86748a9b02dc05d868c8a7f036c04e453d87b211da275c1850f9d1116007844489d300fc086409d823e027223bc0b310b90fd623c83288657143c11a43298012004c4d741df83ce1e3c10841a98746120206cc19102fe01ea02cc4eb03be016406c81a9065210dc44880d900b215940d443299132077e02c80d912d226e415789410353270445b889c81b306a415d88cd03be06a447d853f0a7a13dc2a68419087a0cac19480d9132a0d6423b86630b420fc42298892865310f415d831d0ade0ca4150806f09d2125c2c5432b8352153421e83f50576077c198832a8a9b22640d4453d83520aec2ad43f58aca077a0d4c05903be15940d4870c83bf01644e081df108e0fd421a84370e122544382853d0e1a114c4b0863510122ae44b289228a7b01644e081df07ea10dc423870506b210d438484190a7e220c379896512461d4c33186f50b420fc4225899087eb01644e0855c83bf016449388b910320fd429e843d03bd14f6526892683bf27144e387cb03bd0fd602c88b9124e20644e0855d1106106421e89c70fee153429f853d0faa1d041ac81bb15e2135c3ad86630b42258446c83f508961c9404f8b01117e15a42d941df83be15343ab87d4938f1fac2a687de938b1fc42a687e293830aec157895093731bdc2a9870a935f004434049958e6215543a0498387922b1a472c2e711ca1c324bbc2b50ab925ae17985190906162a4b4c7070aa21c2a3abc4270ead242615a88cc8f97109c21087d48653087c19482a1054607b406f807a89d71f2c275890892c314fc1ac842707e1242648487a50a9e1d9a484c96105ce24224b0c54f12b70b9c2bf8778924f249c2a7854d0ee52546387854f0ded252e27b8370928f02044d949238a7a248a49fc0b70ced22e6387854d0e0d13ae45c893f09d6251a45bc8cd0fc113ae313854b0a9a1f04539843701c222dc2b084eb0825251e02c88d4927f016445c82b511a922e649f855d128e10dc45c854d0afe1e924a3c05911d524fe02c82b511d71bec472c2d30ad61be246ac8790df522e62bf879c8fc323ac2a5854d0fc12276387854b0e1514a629484f4842f085c17282d30e2d1e1e3ed82dd0f0d22560058003001a1bac173867690771e6c3e2c2e70fb51d0e16987808e7b11e42a04733864e0aa237fc3e507d210520cec1350272054c044819c8bd72b9c26045b38012004400986748a8300440048013002912d60088013001219ca23bc53d0f8911160f5883e85ab114c23b41df8fe21f743ab87ea81b31f542aa877080b3036402c855d127e15040ef88e505aa24443cf87e70aa625043ba42d580b2157406c854103be239445c893f118a0b5444e41df8a8201642ad84f703be24444238a1c83bf036402c85410ab613dc0ef893f0aba03b42f586ff087e11142d985550e7a0b5439987a685ab0c7451384b505aa162a37fc0590a82156c27b893f0aba2254464879f0e861bfc3f441df8fd623240ef45418a8224fc02c80d90bd620ec44880d900b224fc41d87cb1282016449f80d9107606a446a4941863a289c19d8091043e) (ReplayFast.packedGroup 6 0x1a4358860b0bd2168c2fa8017122501a6173827d016205bc2148843019e032c3e686e90f720614489887b0366163c2cc85c903f601a430186051022201c14c81db033e238444240698b9205bc54280690b4d0616058816f0852210c06785e70bc6168432a860713ae078422881848353006446a83ef065a02c41598ab90f82147c26181fb0d621ab42d1862d11b6238c270417181a6096a040c6250a3a16b2034c06902de10a445180fd0b6e16ec0d4865311c205c200bca85066603f414c8081002d0cae2468aaa85eb11fc235832884cf200453241e182de0bd20d4c811105e0a642c2852503b5067e17c85270b0a1ac430585f512560cca0c2c2f90bbe179c2f1882f0326181c07e88a305f5005e00b81a1122d05e62a3838a82d7121c2c34113872e0e6426c401982260064313415989ee0782089c0190fed01de025880e803300643cf8b3d08ee006600c88f900ee1e6c0b587c480ef00640b5811300ee1d9c0ac8173857a15720acc27d0f46114c365879701da106421b8b210f3a12241ec89610b8e160c121898b061614640b9864f039a1a1c2a684dd02b21e82089c2e505ce05ac03b801902f2099c17c82bd0e56061416987e30142096c064887501261e3c0cf8112830b05ac03b801902f20af439588750ede1bac29f80930f1e1a240298063038a06a4310802b030a01ec1b1826b074a22ea133c077153105e6172843710ba2a6417382f9086e0af437587e305a6096c3c280a10192024c3c78267065604340bc826b1102084c27b87c086571e3c0cfc053033d099e04981c5033f0274344416b82d615fc3cd416b8a6615fc00c82bd12be0f4c2bf8019057a257c3d0851f0d961e4c0b583c9077a130c44b85010a0e1d3c0cf871908aa02cc46c85b10c5e18d431988130c8e194c3fa8539128e099a0cfc019057a257c3d084c30ff609f436686cb0f261e5c2b5832b0efa19dc181819f03f61aa432e828b106914ce2bf8019086e2c843ce8b3309ee1f4a195c1c506550c960d081da85eb0ccc29984b282e305c4199808709650afe05a887a84bf029c50f416b80ee1d9c3b8816b0e9606fc284825f064a266a0b5c0770ee21d9c15f871502d6115446c88370ff10afe03b8019057a1f1c3b887670d8a15dc15f8833065619fc0cf814901420bd42af41e183c213c22afc27f0eda1da4361855f09ee0f243bb851f03f6130c1de86a905161404283865d106b1714583895c86570af402980bb00c6188408b802b030a01ec135832b06c520ce0e281c30cfd0afe03b8019057a1d9c2b580b705ea1fec3b989b50912106c15f86af01921954088882d82c229523fdc2bd01ba157c4a584128f8f1dc43b3876d0ed21b0c20c84370ee612241ec856b014209fc4e186a90b8e201c2e28451089a234c05a80a70ff916061358944803300642c08b3886030be41804581803211de3fd879e875b13fc46f401988ee00642c08735075a1e8c3e383fd104f0ffc22583530cc314142bc8661153d1f1e05e86288f4b19542f7c489084221122c4c811105e24d436745818afe18a400c84770a2e02f43d243ed874a14521d6c4770032223c0b2c56b042d006600c85890f4601dc0b2879b01da1d9c39a82ef08a60c2418586cb0f261e5c1f684870b0206ec28288350af2099434e89ff0cbe0eb21f6c4530d961e5c0dd85050af21a8c34e86a10bd2197c32a891509b20fb40b945898032059403b87670606129e2b5877c894b17b44ad86ce84cf109c4224165803201dc13381650f361cd43b386cb0f261e5c1e4842707e60d642f686170ca21aa41bf86cf108a0f1c2c4804b027e209a133c79b0e6a1d9c36587930f2e0c041e48427091212341f983591166185c1bb82650f8d096e54886ce82cb006439a879b084e1b2c3c9879714aa0fcc3284019803201dc23b8165090612243a08267094a129c39f825b0be2186c207836912e9099e398873f05f2120c2448741091a121c35d873704b617cc40885ef0caa180c35587f90666114413382fb9556161212dc9690e61059600c80770e621cfc416816502e2109c17c86bb0e6e1cec1e485870d5e19541e38845089a2aac12d82fb106520b600c873f00ee109c39882f9116e2952415c0a713591fe621388ee8e7b15ac39540198afe20ec2bf873d00310c0628f81fb060220b43fc473d85ce122424683b704c61ee437488b2803315fc00c890a853f1764415858680330a7c17387b90dd21f343f1841b00310a7e202826305f20a7c17c896f0e7a180a1f9c42707e525be13182f905ce0ccc3dc87cd02ca22ca4b4c9eb12b7032420848b3884e256a413c44d1555074e45986dc80330f6413e82f904c622dc54785d10bc617bc4138ab1104a245417b81d303a200640f2896e853f00c40178033053d256e1f983590792185c33d837f0a720ddc02585230a3e0b5a485c0770afe1a4245bc64f0e7b20bc2c3469383aa25fa29fc0b712d111de21d84768a7b119c39e44b983aa242a23bc53f08ee12e43cf44778a7e106403b84770e3210dc3ce879b0e6a1d9c34980b3049511de29f841908ee10dc29e44778a7e11da42ec4190e2a246c395872505f2258223bc2e5086e246c23b87248a7f10ec29f402380460d9229fc53f10b91fee169856b0f1514fe590843700ee14fc39a8731163e1cfc20c874105f225843a383590792))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc21c8a5d05ca173c39588010cba11c436342bf88720b9439588750a2e1bac15f4301817e04ea171c035005e0df2166c48900f10b1605c80bf00290b0e567890e853f0a7c14642bf820a11c441e80e587f6039405c834e853f252c2ac428d8862039a140c42d084a1f7a12dc33100b2000441d424580520d3a03bc8e5048a096a022c04500ed091619880590afa0064122857f0c5202f441e425b80b20004173857f0fb5091621e8059003108de05c80bf0d0108a61d283fa843f11ec234871c842f22043834215806a00cc27141ef823e0b2406180250f5507ae02c8000828f27e43bf4145905e20440a38145113e0a6a03cc42d00f106762a7819c83cb154c34941df80b216220d5c4210b8d06a615581de833f0c244d1419d86060a7a0c0c34d0ff905f62a8894c82bb087c0ae4179820a2c3a0bac059108504fe2aa84b8823711b42f540e98a9603a2087c0590d9d035e02c86b8815311bc29e4023874e008a049c1fb09862b2a000c57f0001020656888fc80030cc43b7800101260b9c06b810f0fda2ae43bc800109ee020413e80b10f9a1ee4374842b06b202a42c285870a32120c08d813f02ea17b4252890f0fc505d6400880709a104fe0be84ec823713b40be836f042a1292087c0d70f9a1ee437481fb01530d6421580b10d621aa42f488070cba22b4054894e81af1f343dc86e900020bcc17c877905660a840e781e70fda260433886690bd2201c32e842b115a18c4054c54709a1024e0008093057a21e2049c00101020cc4173870d087a257c3f682370ec218a4054878f0312045c02981390d11023620e88d2810b143c4de40018afe0002033c2a105a215cc0f78a5280030b9c3a3899d0001013e5048a0680030b9c3a387cd0f721ba4046808106621c3421e804f05ca21d4314876f0312024c3c7811b0ef2098c0878081093a02142838263066606ec13e813f00ce228c41285cd0b9e204441788010cba1ae43678587122a0afc1f581d1014e1a1c00087fd0b6a123c06b410f8c06181c40885d10d9e043c412408584c60ccc042813f84fa268c0ba8143027e29a2042c2630666228c0428ade8237024c3c78189056a046c23a8954809f10f437582f305f21de415a82a1054607b40f580df01b60604344807b009e045c17280bb0e5504e608f813902690236173808d0e8e1fb41808779056a1c341f287208273119423a871c811b0cb404683310f820cc41808690811b0cb419887c1011a098c16980a105ce02c4215804d02720b8c3b08093124e03240d580f9039e16dc150882f05e607ea09cc3310c510236196833101020b9c38687ed087a06ec16980a1027202341bd8a72827308dc3b083310c5204143c7411b925a0b3409a40a59012266a040c57d07ca0cc400340178ad624a2003c01700321bec3cf879b000e1e8c0588505096d003e2858aaa800f02940078019002e1e7c2b582170efa0c0c3b3830703761cd4159827f035a0bcc37d879b08521b2c3c98797037e1d3c08d844b08a2113400384ff02720b0c0404139889a11440e081b30e6a1d9c21480b10d961e4c2dc86a902f203dc09c80c9069618bc153868703ce21520bcc16d09462aac2c141398b7207040d98429016203dc1a588ac810307040d988070272164c3fe8080823706fc0e081b3060e0c1413f842901621b2c3c98797110a18bc31a88070c8e046c0b685a7031a163c1ee8687099a0b1422188888237194447740a5802e1e6c00c879f014a115438c844b001e0bcc37d80b102361cd42b5877d04fe0c0c16c82910ece1d3c2f282b310120eb432580070ad2071415186770b7e025c0ce411b802e1e6c3cf80a5089a114400780190df610a4058879711ee0f9c2b5877d04fe0c1418382910bbe179c34381930b4213144d889ee814b005c00c879f0f361bec058856b0efa09fc429400f802e1e7c00c81790f361bec146811b03761cd40cf877d0366070400786a9100e1cd40d981c1001e1aa432e844d08a210a436587930f2e029409c87fd0b8a0f9c26941398516133c12f400f885202c436587930f2e16140f285870a3a1d9c25188e11086032c2cc40078d9a15a42b389a700ca23d445d82450442003c00380c30276218409c419f8f3e046c22a844d08a20a342bb86cb0f261e5c16081b3038206fc17885f90bf6164c2cb83dd098a1474114411b851a1e7c00c86fb08521b2c3c9879703761cd42b5877d05b20b6c0cf862f0c6620442fb882f0ca6069c4f3858503ca161c28e8767090e265c44d8299019612cc0d0816d0235067e058842911a105e600b879b033e05e42ef85e7105e064c2d0865500321bec3cf80b104b6114421489d70d961e4c2c381a90946282a12dc42913ae1b2c3c987970b0e161424685230a3a265c259816d146d05e639a80190df61e7c21480b10522244c3b381e50d52201c0bc41e58b0a07ec28c84ef0f41067e00b819f0f35078616c84a6835316141958586833f006437d879f085202c42b5877d04fe0a442ef85e7105e064c30e81a713ce07ec16389b105ae26220c2c1e501f505be14083e30d0d005e00b80698afe20ea00bc57f167a005c17c857f05e601a417387790e420acc55c82a305421f0406481cf0a3e23744bf862d0b7901a600c88d4802f15fc59e80190afe235405882e7085205bc3dc87cd07de06a4348827d1086) (ReplayFast.packedGroup 6 0x1b7c0698a79013e22aa08dc04d027201d4039806d001a000c00583a10dbe1094069899d109a29e404f80ab0236063c3364409871201d401e803b0a5e102427a86e688672674346440988121bba1c1c6ef00e600f401b800d000600e4005886b002a126444083830dbd102609c81d514de19a432e86710bea01d4039806d0bb224dc2b58ac30dd50f56006800b000619dc2bf8894874300f401c8ac886cf0bcc19d42f987420f52154c46908f60e4a152c1390da21b5402684dc830b05b40c24277815e21ea110c5050a6904e609c86c5007600e415782a483e3027c059810d030e19b209cc00d0006002c33b813905821d0a0a8c03d007210c420941398d8a01d4039806d007600340018039001624dc39986ef05520c4403b86768133004c110400582721e8400280990fce1b9c0a887ed05f20bb417782dd0ebe1ca43c684c90f9e0aec406864483d30adc25b833d04ee0b2a09cc1e90ad60b4c3c6400583e21fb409c874506661e8415c800486ab150c25c40058dce0bbc16e8729000a1e3209cc1f10e1602643f381390c6d07c60f8857f0f4107c604c87e703e21f64237851683e31c2c0f8899d0e8907c6385842b016202643e486e50572215c0f8877700d628b4225851683e31b9c424856b0e520b6c3c641c791e21022097c7a50d5d0266097870b02a21f043f682f901320bbc394818705ba1e34176875f099204cc223849d0f9e041408f8673038e254c3738795101a0ea425a821d045a007c15d8432838f1b9c40684c9013212740e38231046a120410c801f073a025403d412f813207c4394812f08fa11ec23487ed096a0b742b9878c843f0f3c132853a835f1a842bc412f83e21ca4097809908961f243da86e50fb210a419980b10f420ae415787450eee05443f684ef009a176c0d781b9043e1a841aa86390c6a168c30d80f901960d9a1aac9d707f220ac2bc83550a06201210fc1b9085218742d0882b06cd05460f881510e5107c617782db0fda15ac3c6412f83e21ca416d878d025e15ac3f641f1825e1fb40a8c09908fe133a097c0990dce15dc3e082ef05ba0bb4394878d0ebe149c09681648133145c3f680990dce1f0417782dd05da1ca43c6875f0a4a041426484cd027605440c58373101a0b2c10c84e106760ae40f8825509fa15c429540db8576042c43e83110f2a093406d81870245040e0e2858081831654060884081870364081886481830e2c4ed40998132145c3f64099843e142c19987a101821b9c16e82ed0f1a1d7c04c84c90999026606085310132047409780c3101a00944b6833e8a6304a40b2452786860cf413a82ca8a4b0abc41044ef8fb20bb43af83330f4210a43e486e70dca1644277806b0fde20e43bb450b8a16145e2b5857b099e1e3428782d90ebd142e3f682f985ba0bb4177878d0ebe1ca405b80bb05f10d9e0d78367121913be29886330b21087e10f878d05b60b7416c87290fda1d7c05f80b9082a19ca10fc21f0ebe15ac17687ec843f087c394822305820bbc00b87ec843f02fc05c82f8838f0414373821f08f611a433984b500c6071a09ac21f0269132603284c889c30dcc0b28219025608c226eca1504fa016453380f9053a02bc051880e82df01640b744d9889e15e2269c01f01290f8e1f1899a899f15a42b384b486370d0c19e831b10e104e63f682ed05de0b743e0875f0e521e340c78471020a0c0433980b902710c060318300899b059409b44c98aea15cc25a44b98a0a134a0fbc76f0f0a041449f8105027604d4031811f0ced01ae06980b104fa01643178639102207342f485a3164e0a7449e829101f203dc07f823f00fe01ac1b585cb03ed037606e8412896f0d0c19d819105950c961c98013001200441a783fa83ef07dc19244a7905e277a100c26504011296024816d01f512560558a62891f280c23f871888ef01642618aef1495026e06981cd013629d44b5840c86eb24542f288090b3e06ec26189c90c760dd426b4467920e15e2228c26504b22102221c1050de9105e2ba871c87eb119c1fa429f882e0a7a12dc51b04b5071e10e86db046105961b982191629001e02c87f70aca001a0a4c0250292071c0e48165020a1dbc23e84158af615a443441c3902a23fa0a4c02503861d3c16c82ed05d61df438c80b9029219da0e1c025038619dc05c816582ca18a21f7c8c70aca00621f5c43107f50f9e21783fa87c7219c04643d3902620bc53781fb039e0bcc15043ad80722542193c32706221fc403b87a286c3052c087402b80c600ac1b0821d04590e9e04f8aae873311ec2348540871707042f041a38346068426a437b81a605d21b1c49508210d2e13e827f0ec9026e2aa809a866701dc445432d837e266a07fc14101fd0cae2b48010860f04143a542f9820a19ca14cc00b00061a020ecc299053607640eb8916859b1c9438a8b090e510b0e2ce8a5480ef15fc03b406780ce0a8a15fc8810fc5096e26484de8137034c40881cd0585019e04d806680ef01dc12d82e7059a1d1c15f87e901da0c1c3bc82f902e21f8c14fc431053d05c602c8170860f0acc42387e30fd22ae459b417d8192073c0be42bf85ce0afc12d4305839e29ba166c2e700ee096c18282d305ca0284166830681cb03941fe430786621cac37583e50f0a15cc082841501ca21fa166c7e908620b343f143058376)) (q (ReplayFast.packedGroup 6 0x541e4802d02720a4c03a807300da00f401c857d0a3e220433a8acd109a0ef428285090d12188c2b5832f124900e6006800b0006195c04d856d03e100de0068003001602b400a802d00ea01cc0368037086e10ec33a884d1102080a01bc173003100b600c800d0006002c14c811b092d006600c8003001a002c32681510cea026c09c803d0076011434480370cee00b432b88fb0d022c24154402d801a002c00180ad002a011434480370cee0f2400c80390c9a04e40a886750aaa1b4436a802d091223ec28286810d3228f40698171089e115c28e852310b60c2c42040458272003400580030032054433a80ad002a15fc33b804511f61a0451586d6808b003400580030aca195a01cc00d0006002c0568015007a00e420c8421082619d201bc3310aee225200cc06d00ea01cc426800b000600341ea8681006e0aec33b864d003219d40068003001602b400a842702721b4436a8263027e17b431e85cf05ee092c5588825014e011209fc0030016003405680150da21b5401683f2803301640568019013600f401d8039086e0d8c2ac839314920efa01bc00d0016000c1ea868100da01d4039884d006e04fc4668674827f003400580030cee0034001800b00ee195c326809b007a00ec09f82a9877e07c62b78392827f0034001800b015a005409c86d10daa00b41f98669027d00de006800300160f54340864d001a000c005806d00ea01cc42682a9086e19d409c8037001a000c01c800b03e2092e125808c87ab0034005800300da01d4039884d133a1932056c00d0016000c056843d0d0201b403a80730872213421a867507b2106409c86d5005a01ac45640ad801a000c0058497015a00340058003007200dc1ea886b0d02193402681390526026c03a807300da00f41b2899d109a0a3433a80d3084a29e404f80ab080611c433640db89b6036a264c4db12f9019e26d8066859b136c16640058b82001225ac8f30009111e4af800482b305640024445888a001220dc4db1189102626d89188783136c3f043bf8a5200120d4c1a900090eb61df8004849b136c12643a1926200121c1caa700090dc6441800485cb2ae40024289851200120f6c1ed0009079e0f38004854b139c002429989ee001213cc4db0d15088626d852c83e7136c0f9421189ea0012107c4f30009066e2788004820f13b400240c589b60dc204dc3a1013502f61d283a907f502b615c89110dbe111c204409b817a0034001800b002a02b41d283a9071201d4039806d018a21341f586df07aa026c28781070d7a159420d41078d8204e4069842d009a09743dd85cd0baa20440c982a481370034001800b002a1bac1e480bd027201b403a8073018a213405683a9074a0fac36f80d3085a13fc01e803b0a26026c37381070d7a013413c85bd0c8e14d428c84f481370f242168139001a000c0058b0911020dac35e86570572026a062c0bd001a000c0058015015a0314375850f0ad61b0416c8780818b0d6427f8aa4817b0034001800b002a1ad40cd86bd017a1a341ea80c5086e1b7c1ec80ad001a000c00581cb0dd6143c36081b707c6266c04f8663117e168446c866c8397109c37640c58d6a000c00580bd07aa0aec01b8039018902f60068003001602b41d283a90876100c05e866d11f60b9433b419b80ea01cc03682bd0396213421d83ad0335072e1c4838700ea00f401d81cb0706072c0068003001600542be83ad086e080c36f41cb801a000c00580150cee072c03b84f70cae00142b283c0815b0034001800b015a125a0cdc07300da00dc01c843b10ee066a0e5c2bd0ab5046e01d803705720844138820f001a000c0e540ad874202b436f811b0d7a0ae40068003001600541c484210792088414c841b110600141b585650dd6026e2828883000a04e42aa803b006e026c32d8679154206b453b853a883701d401e803b0dde14bc440841a8443046c35e8389070e01d401e803b04420e0e297838308372a9c3734221844202b608d86bd0572220c05686b5086e0eb2056c11b0d7a0ae4006800b0006211c3468359007600dc00284c3015a18c426b8509035a213c31140ad801a000c005800502361af415c88470d1a0e8400a86630b4202b43368af907830f0437543a182361af420d83a10dde01dc36682b91221106e08d86bd001a000c00586df0836111c24bc3330ced111e21c84338572157220dc1390daa00b4006800300161a342048419087a0a64058806b01191026006800b00061a3401b803906661b344358563053213dc00280b1083d046e1ea840902361ad41d6843704410eb615d88fb055300dc00180390016031608a83ad030e0312110c039006e21ac36f800d0006002c00a88fb0d1a15f4101c3d908361fdc37686ea823703b409c8293007a0034001800b02360a34219411b801a000c00584330dbe046c20c8409070e04e403a807300da0034001800b0872005424b84470aae080c1428571126d080e1e4813901a61554026820304f216dc2de88110c8e0a6c179858b0a32159411086ea84f30e240068003001603ec07c816102ce027c33682a91185080e09c80d30aaa01340fa807500da1b0413c81b704ba297c10181610b9a200c1a0444782722c24373803d007613c208dc00d0006002c204811b002a10b402680ed02720a4c03a807300da00f44ce884d051a) (q (ReplayFast.packedGroup 6 0x418742ff80020bfa0bbc00102ed0efe0008958877300044ff43b7800221021dac00108b90ece000858c875700042cb4399800218321c0c00107010e4e000859a871f00042d5438d8002169a1c2c001114d0df60008624836b00042ca41258002245a02fc11b030e017c09d806f031606d409b80b702490de64bb855d05761d9a1b9c3330e9d0d8e2bd84150ace0fb21aac1350ab90d3e112857a83b3154c0ec41af8a0a06ba195c00107e505162a7814482030adc0804203885a080a191c55107190c6e21684a4840f0abc10343158a9e285a001c2ab0005066624e8198862712742404301893a10fa17bc49d0931001e25d800685cf13040034197832e001a0c1c183000d0b162328006853b118c003429b88c2001a0cac195000d0a06217800684e70f44003426b8926001a12fc491000d092e2368006848f11d4003422588e6001a0e4c471000d06260c48006833b11bc003418f887a001a09ac435000d01e621c80068073063c0034001826a000439d819d0e0200e44ce87be807301e415781c90f86067438080010e7601341da83b3086208944868379000e0d4c56980390e3e0bbc3e6422580021cec0e487c3086206ec3b6819d0e02187c30b85e90cba245404f80ab07fe1c7c1a9888d11961f320e4c19d0e02000439d804d0eda0edc1da83b300b21094069840d0c82186c1be407980021cec0dd819d0e020edc1da8059133a1efc4648847000e1f0c1408079121a1e5c30a861f039a168c2eb840d14b626a4069871f04ba1db41448754833b0edc1da83b300b207242ae8817119a10640ce41c985761e5c11282e70f9906763df87c307b218fa000c0010532156c15c813586661e5a000c00100b20ee41da83b3007714140e440018f9a04d420c80c500021c04216842b084a001c3df87c31222159425487d1152601dc15787968003067409a87cd048e1efc20e87c300760002123c817044b0aec2bf8796833b031409a841907720ed402c8007084e10843df87c3108e206420982bd0eda032439d827d03aa1394521829c826b04d43df805907720ed41d984c306b22a1a000c0590f2e00043fb41358f9a04d4003819d0aca1f420e4c4c314d9067621c83b700ee1e5c2b58a2f0f061db40ce81d508661cea09ac1c90c9e204c02c84c3026907263e683b7076612b422583b707720ecc02c87f70af613fc51e4135876a0ee426f4103870e28fa00fc67d0a6900561e284570965003e07f8a8a800f13ac3cf8103001e007c003857705de0b74393878b020a0b141128021039200541238139026900860ed830102f6098c0108400844b001c16e878b05de1c9c0818573073107ae13e81bb00b20a0c4d4858f04ca27fc4ac414b884a2a8a081c14b0f16040c2b887ea827305ec09c80a7128901d611280748207001c081814b0f161f5c0f5879f003e097c1254247803e0194123425f8fae07ac3cf82bb0e12003c4cf424b855205ec09c80a706260cea123c01f020a018c20b8014840f0c741a041e384e609ac014410181b2078c080886483df0d641aa83f682070bbc393400f801e1c9c1778006801f007c275879f04e2049c0a5878b02060ae400783388207007c082813902ca047c0958103002904d608f813483230ae41a1414b85ba001a03ec1910235007e00382ed0eb9003e393802b03160c54189810500ba07bc007813310520b2400a87ab12ce007c191400f83de112c3938105000e0c5c3f5802b00fa0c443ba82f30aee248c16287090fae24ec007881f07521442007c27d013e001c2a787b10dc206b40128291002a177c2f385e3012e204441785a10d3a0a6c48785870b0a15e40a587df0906003c208841913d907be393802b00ba04140c5813b0496248c16281ee83b701d40538227023a092a054c1b71335029615582068133176444d81db019627c2003c0a90fd202641988006813302a43f4879f0fae029438480b10f3e0d64215899f05720b3c261824708960fe431a88090812135c27f81ad037e15ac3ae8271124a08d411785690ace0eac1278098814b029415d88cd0fbe15a42b3854105ee1d740df83e3013e02cc45f8726814b112c052875d057605fc05085690ace150423f825e814b0aec46687df07b206fc1ac841d07e2029431a42478ad602842b382f7048d02a63f4856701520bdc3ae83078ad60f5a17bc415103a15ec00a850f06550b3e15c837084bf0b6c393424785b21d7205ac25f016a0602101c049123d02461888abd067a091c0a98091005105fe154820302fe029a001c003063507a600181e881b7000c06d40c38006030a165c0030a610aa600185268513000c292426380061382125c003099905960018164848b000c1224203800612da072c00301c907c6001869a81b3000c06c41a9800606a20eec00310e1072e001886282e7000c42f4157800621620a8c003109104fe00181568273000c1b9411b80060a22056c0030ba5029e001880c8137000c1a7407b80060e3a03ac0030db501ce001838480db000c3ca40458006202a01ec0030ffd00ae00182ca8053000c03d4021800602fc01480210a262034015403b8576244201cc46f07cd00de001811d025a203416787b6805b1d941838714803312340a184ae801b10c40ee84128017114c1ac85050396150c2334003803200340058003006e0ccc33b82b9015a) (ReplayFast.packedGroup 6 0xc1c01e4205879a14ea0a2c163061605120a7c45b120905160678145091a053a0f4c915074e2a7a0edc535047a06320eac0490249072e2bd856707da0fea043c537010e14d20dec3b9077d06e60a98028810f021c0c64173896a0c14150413f839e25fc0f340e585020fea02fc1d515862054537403d81ca1d3c01e87610372017c39782b900161d6442382cf04f61d8c09f833b03960c5c38982e10e99017e072874f02e6099402f804d03ea06e41e4842d007a1d843a886bf110e0b7405081a90b72173c30b81ff06fe073c1ad810b0e9628541e280a3070a29e20d4c5051002197440d828313fa2a7c4ed84d907fd05ce0dc803d0ec205cc0bcc505127105ce02f804d0481039643a803d840a00f43a582af02e615943b180e50e5e29340dc805f01da26743ac843108fa1d6c2b385690af6182437181a9017202fc0394173837a1c4a072c03d0e9605440528178807b06e40de871301ca0ae4167817314fa0bcc01e876307920eec27f8af90ace15a430440e5837a1c4c02f81b90e5e03943ad835f0eb211f43fb8a2b002d0396397805f133a1d64218847d01ca0d8c1fd41bd8ad60b6c3a641b9837a01e43ac81db037207a439741bd841206f43b081db03721cbc02f899d0eb206742b4856704520c92104c1bd04121d820edc1bd0ec2076c104c5670ad20d3c30441db89fe076c09a875b00f21d641ec88e700bd076e1b98a4d0e9615741b982b90e5e075402f80c50a8a076a0dec1bd0aba04d43ad80790eb20f6420c805f0d7e1414104872f043a1d2c035c06b1159087609a875b00f21d641ec805f11ce0b92104c0790eb207a64ce805e837b0dcc02f82b90e5e07a403c81bc83d30dcc157874b0572017c397804d133a1d640f4875b01a6109453c809f01561c4c01c81c905ce100c581808b027507a60f4803903920fec51f81eb87360b9a0edc75b06e6017c0ed88470379076e02f80ed055e0a340dec99d0eb106ae03c8a4c80bf076c3fb805f0412076c0f586f5037a01dc3a787590afa08743a58759119e1d6c244854f0ad61d340d58ae2843b0aec22a856b0e26061c19e87bd0685017e10481db0aee07ac3ac86f5037a0ad44bb88cd08321d6c1ec821d06b20f24110807709121d3c4b8844b08aa15ac389857b0ace15a402f851484431fdc0ed421d856a233413d87f68413076c10485650ec5082637a818f00ee08220edc6f503b6063c439820991321d3a103c31d0b1615b411082530541076e3b081db03d71bd40f5876111f608162bf874e83d71bd40f588fb0e9d07ae2bb887483d30bbc38941bd83d206f43b141e983720af403b874f03d6065447d875900061d2c2a584c3057a07a4466874d0eb60a141ec854883d7233413d41db80161d620dec8f90eb20af42ae818f001615943b041b9859e0dca0d4c4051102111208dc2dd06720c4405041018bce17942d08809129d038626387228187242406180030f3a0b4c2b8878881bf063c4bb40c380061e7403b87e480070ac400180e110ca06e406c8100800706a406f81db0186046c0ee82070782063c21d84190192000c0d681eb037a0dac49e8aeb15e907ae0ed818f000606b408d88b906b2130c26b86630b4223640a8872483b70ac42ae41a98562219406c81b9022a06e40d4818e8373000c158820500aa011415341a990ca0364158810d0006219406c81b9035106f644087dc8373081c10489d483530ac443e80a110de046c0d482db023106a61c888810ead046646b872c820310dc08a400380060464080417983d61d3208dc17900aa046a059c0b307c505e614c81a882cb1be43788443046d04e634784530e19046613780d8820b073c14a8993041d01fe07b807f01f1025651d8a5480eb0aac0f38afe803b15dc16e82ef02321e4400e872c806f06e40578912804328541e2401d8ae600dc0ed8021059606f40828065026e047c08e8657004a1edc00e823504320e7c04a8028804300dc0ed810502f2061c0b2803904c604ac387811f024204e432b8b05038a143c3a487f1004228a43ee4037806e0ea4582845f070d00de01b816508c61f7422f87f1020a01d440f802b043a0b4413882270e9204cc1c8870f08ca2c1451482c488cb087413887491452091a03ac03702ca118c3ee844b035a01d4015831100ba1dec099809f1226179c2d08465160a22141234465889622141624037824200dc582407580ea098c19f4037820a047c01b865688c711ec2348b04843b22ec117821d037b15d45824041837a0102230c05912410806023820088bf11ac4494391817602dc32b4389826a103a14ec29d044a1a9a044c235045e0224127406187120cec18c80610089093e0aa824e870f0e1c1c885108307060c0cb802888bb117c1d9864888a304d42ac443f84fa016442584bc849f093c014406980d21e6a1f0c2a90676065c01540858a1a02120bbc0790ab1010e1b583c90c3a190c551840b081a010c1f0848b0b2606d203fc07f02ed10f6112898f08730aec21ac18f0ab910ce44085b2885f0b6c37841eb85b61c4a000c00103d502d600080b481830004060406b800201aa20ec00108a1105e000880483b300040ec418180020602208c001115d102600084d0831b00040c643ff80022afa1fbc00111c10fce0008a8087cf00042d743d580022a721e8c00113e90f16000880e861f)))) (q (q (ReplayFast.packedGroup 6 0x1aa435686ab0cba18b4572808907b218ac13f86d6811306843ce82bb00ce1dcc0f28741050e08cc0448342834310dc46788cd06f20af40f28734818701dc28f8a3901861b2c46786dc8187147c2a5858505e6160c2468253147201dc1ca85010a0e15ac28480a104fe0c0c06181bb15ea196c32f89e90cfa0a9a061c0c30576233c1438740831308ec29b4143960e105a06bc32b0c2e109c1ac83c906fe012c1bb86a90ca217b406b85230a3a050c1c982d707ee17ba0a1c0590402050c52a40d78656185c213835907920dfc354867b0bda06ec02c8109131a094c280850703f2107418580d682230d6433040eb8312000204bc915013e045c124811080ab015404b80ea829b08cc1a14087829a021a08dc11b05da029a091c2b9060904660b6808301f903960e48000803b1fdc00e87f081c710841d840398072000206cc1a1082d024612881f280cf0ab415880d9063208f419d400180021cac3fb80010e56072c033872306b2157420c81190e22267437888cd031e1c941e483d909121d4c4b8844b01c9019e0e580010e5604643888263102e1bc404e85670dfe0392000c2670aee18a400081cb06bd0006033872d02321b4c37880910e2a0d8400087228123258c2bb86290396042c048887c80cf1cb42bb86290232072c388805f06a2258c38a810b062221f4126806701c6048a0e5c1cb057618a40e582bb0e3201dc2b2872c84cf15c44b141cb839615c44b1826e83970464388872d00ee1c6415782670396031437881190e220a3427d42678de2099c16c872286c31bc416cc119133a1c42133c72d00ee1c6415787150de2046438883e50da600043958267013a159c1f480e58ad20392133c19d0ad215ac05082d901cb15ec11a822d130d000608c8711009a09f438d86b70a0a099c03c83610bda173c4d481ff04ca07441b1844b01ca2a7c33285e9006e0002072c04d0e360d4c1ad80e508060e14392809f084a29e21b1c5050cc215e41ad86a30bd200021b0c8010cba206c1488a9f118215e2133c27d033e141402683c9085a06a41f985b90cf6113c22b8a1512f1046608c82b904cd09be2b2872a82330464133c3330e3104661b881190e2e099c18283610a12098c39186310cb6204c47f826e860b08cc182436182320d8438b426782321c5c39e81190e2e1414133871505ca0c442b8872d02e6199c554426782321c5c13383618ae21cb2133c00b0e4614141b086f112360eb446b826715510d86149800b0e460164076836100f61c921b0c50507921014440848906de0a64083ca3d0a32041a03ec07d00d90d4617782ed12c6007438a810b00da0d440f680d886bf0bb40bf896286a307d402f80db0e290d3e0dd81a8864b159c58e43238156034c56a42cd8e1a1ba43bc806b0fc502263188af509fe06b40df8088836306c4386406b884a0f640354223920628ec4ab41cb859a1bc2042c223039500f6042803c860b0f8401e4089811200f20bfc17f0079078e0f1803c86030e8401e40db81b600f2154c2a900790bd620a803c85c3160401e42df84461e12169cb0100790a264df803c80a3014401e4287924a00f213ac81d007909c63b5803c814f029c01e426d92ce00f2036c06d00790916499803c80bb017401e405b80b600f2113c227007908f6136803c845708ac01e42358a1a00f2031c0630079086e10d803c846709c401e4231846600f2117c23100790196032803c845b143c01e421d845e00f210cc235007907160e2803c841319ac5374207843200f2100c14d06c10456116803c81871d9c0618734803b15dc00e8626812f045404b8116815b08244c7850f0ad61be457c842e80c306c410086f311d60abc2ae841912ca159c2b5898f0df2081c382830115e202b401e84ff00c209b413a8156840f0fd414386f105be22f401e40ad83620f2415788df15e2198c01e8655051202b4378816115ed080610085650e1d080615981b100ee1bec2ae80a5059e147c1e488810e0e10c438283bd09fe142401e898f04e20182022c045067506c6475843d0ad626820bec53b047a14d20a8c245080104e617a86f0824b004c004801106a1010606987ad0402010409281b113f502760db825d07920872010ca670041014e1e4840506de05642448421057205443d3877907b20d644b8844b08aa1cac09c8807011a027c04e8187156e014a04ec0b10e19014e0c38421021a00fc029837f0d1218544178ae3013a028209cc4550e56108431e8617114204e41bf80c9030e1e3c27441518ab6000c38681510e5629143ed82e504c622043f8820709060c74508817d0541039e1f2800b0e0901ee21880e712960832039c07300f60c4a0a0c48b028212c2165c457141d0ac6056803c854f10744c6428785120822142c4530af10a062a7830b07720f14143414f82ce2b5c0a742398aa20dac12d8239090a098213dc295040201040924267904619e208cc2dd0e561fdc16e872b059e09fc15c811904ce09be1aa872484cf130c02c88ff0cd217141ec826e82330b3c28f857d00b20ae408c83c9119a211c44b86f10e4600f421680b1077a09c449284ff06860bcc2bd80890b0a112c0d682670d5109be391826380f21572130c36b064610341ef80d1076d094e2438582846f11341f8422984c222920e3c1cd0cba071a110c8cd113908762848a708413) (ReplayFast.packedGroup 6 0x1a6092821080a30a7414b802880870ab42bd402780ba04da00dc137044e0b4200ac0eb0ede262c00d801500a201a406383fa8037010c075805100d2006c1d18087134d006e00a805100d2009c0118365074a0054075805100d2262c3b782df0036086c11881491155021e4c58224808703ac2b9876e8077147c34b869f102620bc32387f513be021c0fd401b802a0144034867701722b8200ac0eb0f460b7407587a30a0a03ac3d1805100d201e4218801508761bec3ce801b01a61d9c17287350d961e4c06880cd0efa010c06c8265036a169401d81a90d510366028806908761bec03c8431002a1e7400d80d30ece0b9439a80d91271010e028806908761bec21880150f3a006c069876705ca010a01dc411058e097a00dc01500a201a403c83c901d61e8c21d86fb08621e741b784190d9600ec282801b0e6a0b943b382ed05ba03c42f885f30c8e064c32a853b063606340b18aac81e30a641e48461164e073c1c185190a6a19e43428683020a168c32a831b02820c3a00dc0f100a201a421d86fb009a03ac3d18505002a01e41e4843106de10643c986cb0376216c0d485b90b9e185c33d80f901f607fc1bf85350036028c0b181cf078a14643b3820f0aae20fa078c05100d210ec37d804d01d61e8c03c83c908321b2c07880f308020d4c1bf834f0c2d03ce028806908761bec0268079079203ac3d1841905ba053c3be80c785a6089406340f180a201a4075898b017100ee01d80438e6a096402180d98d0a175c02880690876078c37d404380a201a403c80eb02f21e8a01dc01505ca1d9c01d8461047e043a01dc03b00a201a403c83c90be2191c0be403b81d614143d1401580a201a4218879d083601e407587a308761bec20c87930d96005401d80cd06d60f242618505158e29b41ab835b0a36010c30a8617039a204c32e892f09c60364550404386d60f24101814b090a03c416182508077014403484310f3a0dac20d8079079203ac3d1852100750056028806908621e741b58079079203ac3d18419002a148453a86790a0a05f200ac05100d201e421d86fb08621e741b583cb08360f2407587a308321e4c36581350c3a190c32a80430296102c2068547002a19a4409881b0cf20b2c24285050a3614d200ac05100d210c43ce836b083603ac3d1807908761bec20c87930d96096c1008485002a0b2c079886d0d4504d6365805100d201e4218879d06d6106c07587a308761bec20c87930cde1a84341866304b6130c2828179097213641ab8239090a0edc0e681630c9e2952040c51f062a1ac435685f50c5a020444d4105905e01642448423020a14642c140bd817a28fa082c1cd1022034c2448171020a1182099c42d009a06ec055816714b623a411185b90b76116432e865313b62c6452a408580f20212080c43107860fec04f8353120103ae381805100d20b640f0869481c7122425385b70929024e209815f0545014607580930df6014439a87930d96002c1ac832b0f46185c07180eb01261bec028873500b21e4c36583ef0fee0ad406b876681c729240718559086e1e72075c0930df606843d182ef01d61dbc0fb8247058a031e2b989a6812701444ce873480a30d640288093057a1bec058842b0202031c099850502fe1e8a099c6cb00a2024c15e86fb00d61e741ac80b10856040406381350266196c22880051296208c170413380a2024c15e86fb01620d6421586cb00d61e7408080c7026a18c400240c780161e8c34a856b0efa280c16d82ac8127031c46680930df5040628481bf0202244a049c13300161e8c1b887f700161e8c1e4851f012504ce1aa80c780a21b2c3ce806b0df604cc06387a282671b2c028806b0df601641f7405180b21d9c15980510df6031c1f787a2818f002c1054051856602c4028879d083e0dc2028c2b305ee05cc179813300a1024e1de80c709fe123c2bd405186b21e8c17685050126079c3b7815d11da0c04028417385ee0acc0cc87a30a0a12d4203817283330acc17b81338aba0dc409a81990792031c09942f785ee002c3fb87a280a3014433b42f785660d52170c2490711066628486310cb6197c409867d11fe2aa44e84133891e1a52021c4230085049e0938198800304cc0004137826e0002123c24700010b16162800082f705ec000405d80ba0002098c1310001018e0318000817702ec00040bf817e0002094c1290001062e0c58000830f061c00042d988fa000205bc0b7000102e605c800080cb019400042d388f60002156c47f000104860908000825b04b4000411d823a0002095c12b0001047e08f8000854f15f419742a38afa0bda150c57d093500762c5801c84d709ac00e429d8642007214bc31f003909be18b801c84cf0c7400e42618ada007212fc57100390946448826080ff273403f4105852e041211bc4250645036e00180da83ef07dc314421387b608da045c08b05f1082e15e843483c7013441241c5806200cc23086c280df01bc0f1805b038a0862048c2130416024414c424d805e00cc0ff424984be007209dc13b000108f62358000844b11a40004201899625020f6c7d501a61dc20dcc2a1054607b40dc41f9833a0a720f9c74700161cfa0f2c1c505c1072e03b873483930b4c2b4857b045a278a0d0c30702ff1a541128a0281870aec0bf40898a3e130c2a580770186)) (q (ReplayFast.packedGroup 6 0x62c0ab405b8852016400e827f00de069c4f3805a80c701240b6808480af0f2400e851f077a13fc0588429000a0a4c031806b00ae06b4044407195f621f40788153019900fe00e8077002a0ae40028287029a0bcc0b0803f0e0a2bf42258903075e193a032c2ad029100fe00e8077002a0ae40028287029a055401f812700e201942b582a680cb029439c403f857200140a68161050e0bcc261801d046601140c5824f03f61ac435485a30cba0a2409880650af60bd41158091131e00fc214891c8113001408482f10a0217f41fb408581fa26641bf406f81621ac435485e9100e1974204894e80d70074181808880c7007428f83c9077a14042838359098610a42a783f90b6218bc31c8049102620bc0a287f500b7094c1db4003800615dc0f98003003a01dc00a8005046615dc00582ef030e1e1c138802b00ba016c12280e08007001402c801d00ee005403580030d761cfc1ac80c300ce233c050834b0e621d0418183d909122b8c0978a8d0d52113440385c5016a0232001c063003a01dc00a82bb04420314261801d00ee0054001806b00b20aec1ac83c90a3e0ef454385070a0200d41a4808501f60afc21b80dd00de115446c862f0c66204c32987f502d226cc256406f803a147c1e483bd09fe0014119818706720bcc04480a10056017403782450d110226261835900b2007428f83c9150e0d2401a83bd0a02141c104831503ae1aa4403865d0516084c0a1408581120072035c01d00ee005446787ca80a70fec1cd8a3e800b0bb4035801d00ee0054029800500f229341838778800b01ac0298005060e13e406f406b803a01dc00a8053000a09740db806b11f601e40d882eb135200e407285cf05ce200404580f9122901ae00e8077002a014c002830709f21f6c0d880a9032a063c15d86650bd2025a029c01d000a01dc00a805311f60c1c04e870c80a7001457883070fb50016176805300d601e404281bf003a01dc00a85090e8e0ae400288471152070c3f1406b803a01ac18387470ef20f2444b82e480d7007403b801500a623ec0df850904fa0c1c37487b90e8e1c3415c83c9085a225c223829908621f8c244810501a605c42db85df0c9e196c0c2830906160a4413b84d5036a028c50d405380d6014c18387db0e8e1de419682e50cb6204c0a7406b803a01dc00a8053060e1f6c3a3832d0572196c409806b029e0a62035c6e9021e15840d8806b097d053e00e8077002a0ae447f84bf0ab9014e183801d0792225c03b8015037e14243dc87db0e8e014c1ac832d0212109c331865f0a46147430e85a10caa19f41bb82130452053a097c12f058d056e2a783b90b0d053e1b682d70c1e12341e3839881e70abc079414186860cec0c5802a821f063c42840b382c605b425580b2819703f407b804901a6032c1c785a881e70ae439840bb82560b42028c6790cf620440e2834e809b206c2bc401d821e0072010c2bb05721bca00ec0f30fee050405d801d11f61c3402881bb0042059c055842d14b6013447485b905b6095c40080a1122609bc3bc82af067504060fa83750ef229244ea402181e61fdc05d88fb0e1a00740a0805103761ee4374833102420114216804d0296028c05781010fc6034c21f81d10b2617e401085b70b7a20442cf8b2713520bc413282fe8203007407987f7017623ec0a0805102421c34026842d079209f40dd810104c21bfa0a5c70d009a10b448a8a790bce034c30e87e3121a0da4146405191f61c34028874702ce02ac11982b9053e15743f1841902961de4133833a82970d9c1bd40f3828202ec07987f701d61f6c38680bb0d921c345228a6a829308f435340f3828202ec0a487f70fb603cc4584149817605043fb80518e8e08cc15c833b0686062c028414184be0f5a07dc77911f6002c3b84063857a0dc202bc219043a0174031827900ad02ce0ed853a811f08b407d4055804e277409d401d8fee02ec047810f016e0ae43ed83550fc6015400e800305ca2ba4386405580aa0ae41aa87e3016e1f6c0a080b3057200e419e4141857208cc1a081950599015615c83550fc602dc3ed86e904ce01443bc805500d61c3202ac197031e0adc02a413580720cfa047c08f04be1ce2086c439017503ae061873881b31a74319865f03dd023e06c808f017606ac07582ed0ef103ae05d808f01b223ec08680eb0072039403c80070492120c0df805905da1f8c284825d01a626a421285cd038e173a086c2ed0e1903ae176874681bf06c406f8778811f023c36482ed01b1023e06c80bb05da06c415d808f07ad036608680bb0072039403c800705ce09ac05380eb01b104860228778822f01143b8410d821a043c364410d821a1c34087c25f0d49043607980ba816706fc05940fb846a278a07cc09f027502ee1998014803b00e413382ab06820774135801d04c2132425a40b78572098a047c03904de0cf2000c05d00b600040478117021a10dc3d74045855e011202dc05d02760004090811f062609b402d80f880e7061c19c80a7023a0b4410d8227000204dc05d80b700e503e610d807281e7061c15d8343067a0a7405340f184660aac19c401b823a006a075c0e504e6290206cc051067d0346169806502750116158817b0316029c02240cd831600a2042c19d0109016e02d83a9073a134c10c40c78c260ce2043c15b0541) (q (ReplayFast.packedGroup 6 0x1c00e827d033e01641a785ed0b9e0efc1408295008100e62ef803910220712021c13b00461002013c5050376009c02685cf049900ee0058007003a1b643b887db0006153c28281bb04fa01440cf821f004e113c22b8039069e00dc48a82830bda173c3548053077e0a040e880ef097900e6003801d0bbe1794417880907aa276c1cc4027803a09f40cf81bb0a0a153c03f8579009a028c057869d0bda173c32f83bf050227f413d4001807200040138060800300e4000803b0e1a001c00e82af0a0a2aa41e98678807723ec0028039030e01b40214039807200041988047009e1c3437b8007003a1acc261800500be141401d857905ba112c0b283c3042d013e00088fb008f002c3b887db000e007402f80028003011c000404b83ce0a640d2819a808f0014022404380161e1a000c001007302b4013c8fb0043002c0028afd0ace0192000c01d0016000402c80070006005c01080270de60a64282820d034a1c1c1e48489020d009e00388fb0005000600580010db223ec3594001801600fc00b805905ba00e4000800500161c143838165004b10c441383c28003141401388fb003a061c002800703760b7405080250576121c246807305e600ac000809f00fe245422b85df105e0bea01cc00b000e00fc2108038807f1dc447d86f68073002c00b8007003a09f424480590a0a067c1e48699147a113c22b851d0732009c0ad83b707721ac435780d50bea190c3f94027800e099410f804b048100960c38007000a007415d807305e600ac2c380010d62027c3cc40178fb623ec38640158b920e340238265009d002e013801d00ee005400280250016019c030400b804a001400b800b003a01dc00a870d0e72036c03e4025802e1ce42b58024802f00740028077002a011400383e5001600fc4ce8016804f001c1f2800b133a00fa00bc00707ca002c01f80050376016400e8077002a009400b82c1004e0d1c1a681471619009e013801d07ca01dc00a8007001600fc37b86c30576061c467833d0ee60bcc1958990804f001400e83e500ee0054012801704fe001c02c800b007e22d418180ad119e074c06b40178ace028400b80c30271009600383e5001600fc37487b90ef2001c00e832b01ae19a4074400b8016001e0028007004e00943ed8afd0ace07e2012c027000e001400e8077002a15dc012873f02461e1a012c007004e0074282810d0e0a001402c8077002a1ea436c81bb05ba02841778025022e112c13e807f0af2013405180af0d3a17b433d865f13fa163c04381bc804f007403b801508720074003807700860054002805b007201e404680250896044428286f3016203642bc402580720aa4048833500560174013805502760b240128114812300e400d8134811b1a94021407f8a0a15e4351869d0bd2197c4b9401b8036029a021c1b1000a007403b801500b600e403c899d00861d1a03cc2330321016e17781b10e72267400e8077002a0014091856b0e8d014e00e84170b1e284c4e782650771001e00e808f11f606ac00340358a3e196c32f8477105e19f401a897a800f014c16e805b0662001403c809f017e059405c8007005a19fa03cc0e500f20ff2003c01d000e09f40cf850501ca06ec02c83e5122a177c2f385e50bc620bc4f481930b3e202434e89db119627f42bc835302260ed42208587061609ec03f841907f5016e1778053835601e402d80e50072014a02dc05b0e71022e2bd803d8ad200f202dc1b10156001c0dd80050ad61de403c8101046e24543f185e502ee098c146859f054a293c4d4825700b6014c14d824b0ae6281202dc183066e016a043c2650409014e1fd81eb1481001e00e808d0396023400280910e8e007403c82ef01ca00e417380070116014c09b8449010d02460ce81c8811f01dc00a408d803a01dc05b8014811303444aa4085817202fc344406f817202fc33f405b840e095202bc943001f024c2074003803a000c01f80570e6e1aec39f86f30a0a0a1421480b100b21a5c351869f03fa280416a882f0b46191c0e081b306ba0f6c1ee800f0232105c3d98a130476273a02bc03f0aee000c00e8077002a0ae402b805b0ee201bc03a878680df0164282801d0aee147c55486790f0e204c09f8afe80b70074002800300ee005401f80570e0a1ea436c8505057208cc1e4806305320fcc227845700b602bc051818100d614741be838b09aa196c082816e80d7141429a867b051e26ea02dc6d9003a1ea41f98457089e10b402d840500d6148c28e83810732183c1b6804907720e4c0b180cf02e90126216804902da2694101406b885a0f2413e80590a0a007451e8535094619e4342882f0bd2168c2c28277122603dc07e830903660752031c42d079209f402c8505003a0014261851f155200ec51e86790d0a19ec2bc84d9091a204c34385a30cba128c3fa8aa1051e032a02dc293003a07b43ea8171020a0bcc2db80c680af0164282801d01ce0a1421480b10d2e1a8c34e869f14020b5441785a30cbe191c1a3835d07b60f744e6800f02322aac06081890b0900fe0018005007e1d1c39f86f313ca010e2b38569011e010c4f1403f803a01dc00a82b906e2007403b8003007e1f6c38689e5000a1c34058801d08521ee4374851f002a0ae4119835907920ef415f85070a02015c3bc806300b602841938afb01e2) (ReplayFast.packedGroup 6 0x2c00087a90006009c2b485670026002400a40038002006c3dc4001801a002c007801d011e001400380030db2000403381330e09003e006800f003a023c000800711f6005c01380610ad2159c0098009002218040994017803a023c000800b002e0074006800f0002001c17786e90265003e00e808f00020abc00c801f05de003a00fc01d000e009c2b48567108e10ca007c007003a031415f843100ae040c0074019803a023c00c801b0e8e009c2b485c2801b002c0068021003e1c12010c001003a0014075808e803f002c0068001003a001c00186d902650036000800d00420014192808a801b007c00e808f11f6008c006800105de1c3405583748047007404788fb004a00362b48567004e004c1948009024a0044011800d0ce9009e002822d08f215ea012c01d011e00040058025002f0bbc00b4025803a023c47d800105de008c3a387e3057201ea011c01d000e038c000401f803a023c000800b000e007c361803f0266007404782cf0e6100861778778803f000400d801f0e06007404788fb0002001c38680ab0295007e00f80a105b6000200fc01d0036023c47d856b0e1a00740478001000e1d1c15c8299041a1f8c24a81050b6d006e1778001803a023c005800500021ea400d87b90a0a002c3d488fb0dfa0d341a38349000e10b44c1401b85b215ec2b482f504ea159c116801580220d12000c005008a0054002802105b2022c00e80150002001401086d705b222d42bd84ff045a08d401185df0cb607a2000c015000a007c01e8001002a1b5c00f84ff004a006c16786ba804b0074181827f000e07ec1dd86b1079e17a42fa827703b1006e00280150dae00741818001000e007c11a822d09fe09fc02c857706620f2401385df0c2a193c32d867904ee05f401286b10bea006a012c01d000e0f2429a851d0a7605f4216800b000a069c0b58025031a1174041839715e5009e00e8023902220bc2ec8315039e14642b48068803f005401082d90af5006e2ec81a301310066157804a802b001400d80150526048200ac023002a00742a5801b05260cc42828ac305ba00d200ac01f0046001c00e801b05260004198805903760b7428281af00fe15e40268655014602bc34e85cf0cf61aa432f824d12f627f4291858f162e00540ff80f50031007e0038023000206ec00f86b10d52175c126834e803f141401181bb00b2001c00e80270a3a276c2c1865f0942007a013c01b000e007416e80a10622016422b844f05260cc41d585ff004e161c121830d027a0abc014811a804f001c00d802305ba0284188850509420abc08581cf004e095c19c8029831606e2013c2e91561008e02c80230a0a001c00e85790d42195434f86470d3a186434b882f00020cc42168019079200960038005096605f429d816d05c60632011c01b0a0a001c02c801d0002008c28f849f003a147c26180070a0a01640124023803614140038059003a00042168023098a1474012c025079228f2012c0070a0a0abc25084a30a6a01ac34282dd0051008e0038001003610b40118007089e115c1d985dd055e112c0028505066200ac35886af0d5a168c321864705ba009405980a1051e009a011c0050d76008c352402b800e113c22b83b30bba0df422585050056028c057838b0302009457584d48057001c22b844f075617fc00e850500b200ac2c3824305ba0a4c198830d02c6025407f402b86fa184400382af003a0164244848d0942128c1b6802b00920eda015c17d13ce1a14014c0a10b46009e4ec887c804b001c00182af000a141402c833105ba028403a887d01920f2401286650cbe168c33e831b02f205f413440258a0a001c00e84d51196150c1a983eb12921d02011c2ab062201c200dc001000e007401d802500361de43a380270046028451587e308620202011c2b90045009e3a382b9003a001c2238299083210c40d287e302b212245158105010a0284327882d0059006e012801b01e61cc401182dd0ec9008e00282330281006e000802500b20cc400d84c30046071452182148047001c00580628037000401d802500b21a940008007003a001400d816102f6062c0158029040e0b44094812b025a047c1e183fd0832009c35d8741091205c4069830b0045009e18080268047001c00e83f3079229541f386590b460c6a00dc001000a00c405f80b9005e006c0118741060219d2011c00508620fac01180bd013604dc10d811d014e08ba00dc005000e00740b882f300360cfa017c5050002001c017801c806314140008007003a010c017c44b0af21a5c40881c507e5009e0f281f0804b000401d8025037600740038779004e0c0c51587e30862077c2ef86150cb61b1c4c28056804f1de4002827d000e1ba4198800b014200bc016816102f6062c013802b005213fc10382d1025a0f4417e402f8ef203b4003809f029500b60028088804b009400e854b0986001c0008331037600b4361850500a20b7428f84d5106225ea016c05f0039009600080250075009e0bd818b014e00ac0148207017608ba012c001000a0b7405080250d8600b403780270896010c0bd818b014e00a4015820705a204ac08f81510229009e00383f300390096003801d0a0a014410f81bb04fa067c013844f08ae00e448a809f004a00dc018802f006610fa01bc283006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h50 h56 h58 h64 h90 h100 h122 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z995 u28 28) u52 52),(R (R Z2168 u105 105) u122 122),Z3613⟩,⟨(R u7 Z340 7),(R u57 (R u26 Z1244 26) 57),Z2376,Z3830⟩,⟨Z577,Z1565,(R u56 (R u50 Z2754 50) 56),Z3949⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),Z3231,Z4052⟩⟩,⟨⟨(R u65 Z65 65),(R Z1075 u69 69),(R u36 Z2228 36),Z3661⟩,⟨Z441,(R (R Z1389 u89 89) u123 123),Z2437,Z3878⟩,⟨Z635,Z1589,(R u56 Z2813 56),Z3970⟩,⟨(R u1 Z814 1),(R u101 Z1935 101),Z3337,Z4074⟩⟩,⟨⟨Z155,(R u7 Z1148 7),(R u37 Z2278 37),Z3721⟩,⟨(R Z489 u90 90),Z1447,(R Z2487 u128 128),Z3902⟩,⟨(R u7 Z713 7),(R Z1657 u128 128),(R u57 Z2922 57),Z3991⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 (R u71 Z2000 71) 101),Z3439,Z4115⟩⟩,⟨⟨Z289,(R u56 Z1198 56),Z2356,Z3780⟩,⟨Z529,(R u30 Z1510 30),(R Z2616 u52 52),Z3925⟩,⟨Z758,Z1756,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z4015⟩,⟨Z947,(R u57 Z2080 57),Z3564,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1009,Z2193,Z3618⟩,⟨(R u71 Z362 71),(R u57 Z1251 57),Z2388,Z3835⟩,⟨Z586,Z1571,(R u56 (R u50 Z2766 50) 56),Z3953⟩,⟨Z797,(R u101 Z1892 101),(R (R Z3235 u61 61) u64 64),Z4057⟩⟩,⟨⟨(R u65 Z71 65),Z1115,Z2236,Z3670⟩,⟨Z451,(R (R Z1393 u89 89) u123 123),Z2446,Z3882⟩,⟨Z679,Z1597,Z2843,Z3975⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3385,Z4085⟩⟩,⟨⟨(R u36 Z159 36),(R u71 Z1163 71),(R u101 Z2317 101),Z3742⟩,⟨Z493,Z1487,(R u57 Z2499 57),Z3908⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3998⟩,⟨(R (R Z914 u90 90) u114 114),(R u56 (R u36 Z2028 36) 56),Z3500,Z4122⟩⟩,⟨⟨(R u7 Z305 7),Z1203,Z2362,Z3786⟩,⟨Z541,(R u30 Z1514 30),Z2627,Z3935⟩,⟨Z773,Z1765,(R u125 (R u121 Z3137 121) 125),Z4036⟩,⟨Z956,Z2124,Z3570,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,(R (R Z2219 u105 105) u123 123),Z3645⟩,⟨(R u71 Z368 71),(R (R (R u26 Z1312 26) u28 28) u58 58),Z2414,Z3861⟩,⟨Z595,Z1580,(R (R Z2800 u114 114) u120 120),Z3960⟩,⟨Z801,(R u101 Z1901 101),Z3321,Z4064⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1126 u94 94),(R u124 Z2252 124),Z3708⟩,⟨(R u26 Z456 26),Z1428,(R Z2460 u64 64),Z3886⟩,⟨Z693,Z1606,(R u56 Z2862 56),Z3982⟩,⟨(R u50 Z868 50),Z1958,Z3424,Z4089⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2340,Z3759⟩,⟨Z500,(R (R Z1494 u89 89) u94 94),(R u50 Z2560 50),Z3913⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z3013 57),Z4003⟩,⟨Z919,Z2052,Z3510,Z4130⟩⟩,⟨⟨(R u71 Z321 71),Z1219,Z2368,Z3792⟩,⟨Z551,(R u30 Z1524 30),(R (R Z2644 u113 113) u123 123),Z3939⟩,⟨Z778,(R Z1814 u100 100),(R u125 (R u121 Z3144 121) 125),Z4041⟩,⟨Z967,(R Z2138 u58 58),Z3577,Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1051,Z2223,Z3654⟩,⟨(R u65 Z418 65),(R Z1363 u28 28),Z2432,Z3874⟩,⟨Z599,Z1584,Z2806,Z3965⟩,⟨Z806,(R u37 Z1913 37),Z3327,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1135 7),(R u124 Z2261 124),Z3715⟩,⟨Z473,(R u124 Z1438 124),Z2483,Z3898⟩,⟨(R Z703 u94 94),(R Z1653 u94 94),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3986⟩,⟨(R u26 Z878 26),(R u37 (R u7 Z1974 7) 37),Z3433,Z4099⟩⟩,⟨⟨(R Z191 u100 100),(R u56 Z1189 56),Z2344,Z3764⟩,⟨Z519,(R u30 (R u26 Z1505 26) 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3921⟩,⟨(R u71 Z742 71),(R u50 (R u36 Z1726 36) 50),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4008⟩,⟨Z935,(R u57 Z2067 57),Z3521,Z4135⟩⟩,⟨⟨(R u71 Z332 71),(R Z1231 u120 120),Z2372,Z3826⟩,⟨(R Z570 u28 28),Z1560,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3944⟩,⟨Z785,(R (R u36 Z1841 36) u52 52),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4048⟩,⟨Z976,(R Z2143 u58 58),Z3601,Z976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z996 u28 28) u52 52),(R Z2169 u122 122),Z3614⟩,⟨(R u7 Z341 7),(R u57 (R u26 Z1245 26) 57),Z2382,Z3831⟩,⟨Z579,Z1566,(R u56 Z2755 56),Z3950⟩,⟨Z794,(R u101 Z1889 101),(R (R Z3232 u61 61) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z68 65),Z1076,Z2230,Z3663⟩,⟨(R u26 Z443 26),(R (R Z1390 u89 89) u123 123),Z2439,Z3879⟩,⟨(R Z647 u69 69),Z1590,(R u56 Z2815 56),Z3971⟩,⟨(R u1 Z827 1),(R u101 Z1936 101),Z3339,Z4077⟩⟩,⟨⟨(R u36 Z156 36),(R u7 Z1149 7),(R Z2299 u61 61),Z3722⟩,⟨(R Z490 u90 90),(R u30 Z1449 30),(R u57 (R u50 Z2490 50) 57),Z3905⟩,⟨(R u7 Z714 7),(R (R Z1658 u94 94) u128 128),(R u57 Z2926 57),Z3992⟩,⟨Z891,Z2011,Z3446,Z4116⟩⟩,⟨⟨Z290,(R u56 Z1200 56),Z2358,Z3782⟩,⟨Z535,(R u30 (R u26 Z1511 26) 30),(R Z2618 u52 52),Z3926⟩,⟨Z765,(R (R Z1759 u100 100) u114 114),(R (R u124 (R Z3104 u122 122) 124) u128 128),Z4016⟩,⟨Z948,Z2086,Z3566,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,Z2194,Z3619⟩,⟨(R u71 Z364 71),(R u57 Z1254 57),Z2389,Z3837⟩,⟨Z588,Z1572,(R u56 Z2767 56),Z3955⟩,⟨Z798,(R u101 Z1895 101),(R (R Z3262 u123 123) u128 128),Z4058⟩⟩,⟨⟨Z87,Z1121,(R u36 Z2238 36),Z3701⟩,⟨(R u26 Z452 26),Z1425,Z2450,Z3883⟩,⟨Z680,Z1598,(R Z2853 u120 120),Z3978⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1940 101),Z3386,Z4086⟩⟩,⟨⟨(R u36 Z160 36),(R u71 Z1165 71),Z2329,Z3746⟩,⟨Z496,(R u125 Z1488 125),(R u57 Z2503 57),Z3909⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),(R u57 Z3010 57),Z4000⟩,⟨(R (R Z915 u90 90) u114 114),(R u36 Z2029 36),Z3505,Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1209,Z2365,Z3787⟩,⟨Z545,(R u30 (R u26 Z1517 26) 30),Z2630,Z3936⟩,⟨Z774,(R u36 Z1773 36),(R u125 (R u121 Z3138 121) 125),Z4037⟩,⟨Z958,Z2126,Z3572,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1022,(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨(R u71 Z370 71),Z1341,Z2418,Z3866⟩,⟨Z596,Z1581,(R (R Z2801 u114 114) u120 120),Z3961⟩,⟨Z802,(R u101 (R Z1904 u69 69) 101),Z3322,Z4065⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1127 u94 94),Z2253,Z3710⟩,⟨(R u26 Z459 26),(R u124 Z1429 124),(R Z2461 u64 64),Z3895⟩,⟨(R Z699 u94 94),(R (R Z1631 u28 28) u64 64),(R u56 Z2869 56),Z3983⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 (R u7 Z1962 7) 37),Z3425,Z4090⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2341,Z3760⟩,⟨Z503,(R u30 (R u26 Z1501 26) 30),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3914⟩,⟨(R u71 Z736 71),Z1712,(R u57 Z3014 57),Z4004⟩,⟨Z922,(R (R Z2058 u100 100) u120 120),Z3512,Z4131⟩⟩,⟨⟨(R u71 Z327 71),Z1220,Z2369,Z3801⟩,⟨Z557,Z1553,(R Z2645 u123 123),Z3940⟩,⟨Z779,(R u36 Z1819 36),(R u125 (R u121 Z3149 121) 125),Z4042⟩,⟨Z969,(R Z2140 u58 58),Z3578,Z969⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1054,Z2224,Z3656⟩,⟨(R u65 Z424 65),(R Z1364 u28 28),Z2434,Z3875⟩,⟨(R Z621 u5 5),Z1585,(R u56 Z2807 56),Z3966⟩,⟨Z808,(R u101 Z1932 101),Z3328,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1137 7),(R u124 Z2265 124),Z3716⟩,⟨Z477,(R u124 Z1439 124),(R Z2484 u128 128),Z3899⟩,⟨(R Z704 u94 94),(R (R Z1654 u94 94) u128 128),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3988⟩,⟨(R u50 (R u26 Z879 26) 50),(R u101 (R u71 Z1988 71) 101),Z3434,Z4100⟩⟩,⟨⟨Z285,(R u56 Z1191 56),Z2345,Z3775⟩,⟨Z522,(R u30 (R u26 Z1506 26) 30),Z2594,Z3922⟩,⟨(R u71 Z746 71),(R u50 (R u36 Z1728 36) 50),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z4009⟩,⟨Z940,(R u57 Z2070 57),Z3524,Z4138⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1233 u120 120),Z2373,Z3827⟩,⟨(R Z571 u28 28),Z1562,(R Z2722 u61 61),Z3945⟩,⟨Z787,(R (R u36 Z1842 36) u52 52),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4049⟩,⟨(R Z991 u28 28),(R (R Z2164 u105 105) u122 122),Z3602,(R Z991 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z999,Z2170,Z3615⟩,⟨(R u7 Z343 7),(R u57 Z1248 57),Z2383,Z3832⟩,⟨Z584,Z1568,(R u56 (R u50 Z2764 50) 56),Z3951⟩,⟨Z795,(R u101 Z1890 101),(R (R Z3233 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z69 65),Z1103,(R u36 Z2232 36),Z3665⟩,⟨Z444,(R (R Z1391 u89 89) u123 123),Z2442,Z3880⟩,⟨(R Z651 u69 69),Z1591,Z2817,Z3972⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z3382,Z4078⟩⟩,⟨⟨(R u36 Z157 36),(R u71 Z1158 71),(R u101 Z2304 101),Z3724⟩,⟨(R Z491 u90 90),(R u30 Z1450 30),(R u57 (R u50 Z2493 50) 57),Z3906⟩,⟨(R u7 Z716 7),Z1659,(R u57 Z2927 57),Z3994⟩,⟨Z902,(R u36 Z2022 36),Z3467,Z4117⟩⟩,⟨⟨Z293,(R u56 Z1201 56),Z2359,Z3783⟩,⟨Z538,(R u30 (R u26 Z1512 26) 30),(R Z2619 u52 52),Z3929⟩,⟨Z768,(R (R Z1761 u100 100) u114 114),(R u125 (R u121 Z3132 121) 125),Z4034⟩,⟨Z950,Z2117,Z3568,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,Z2195,Z3620⟩,⟨(R u71 Z365 71),(R u30 (R u26 Z1293 26) 30),Z2392,Z3839⟩,⟨Z593,Z1574,Z2788,Z3958⟩,⟨Z799,(R u101 Z1896 101),Z3318,Z4060⟩⟩,⟨⟨Z88,(R Z1123 u94 94),(R u36 Z2241 36),Z3703⟩,⟨Z453,Z1426,(R Z2456 u64 64),Z3884⟩,⟨Z682,Z1604,(R Z2855 u120 120),Z3979⟩,⟨Z864,(R u101 Z1941 101),Z3388,Z4087⟩⟩,⟨⟨(R u36 Z161 36),(R u71 Z1167 71),Z2330,Z3756⟩,⟨Z497,(R u125 Z1489 125),(R u50 Z2548 50),Z3910⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1678 1) 37),(R u57 Z3011 57),Z4001⟩,⟨(R (R Z916 u90 90) u114 114),(R u56 (R u36 Z2030 36) 56),Z3508,Z4128⟩⟩,⟨⟨(R u71 Z319 71),Z1210,Z2366,Z3789⟩,⟨Z546,(R u30 (R u26 Z1518 26) 30),(R (R Z2641 u113 113) u123 123),Z3937⟩,⟨Z776,Z1791,(R u125 (R u121 Z3142 121) 125),Z4039⟩,⟨Z961,Z2132,Z3574,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1044 u5 5),(R Z2221 u123 123),Z3652⟩,⟨Z386,Z1358,Z2420,Z3868⟩,⟨Z597,Z1582,(R (R Z2802 u114 114) u120 120),Z3963⟩,⟨Z803,Z1905,Z3323,Z4066⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1128 u94 94),(R u124 Z2255 124),Z3712⟩,⟨(R u26 Z460 26),(R u124 Z1430 124),Z2468,Z3896⟩,⟨(R Z701 u94 94),Z1637,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3984⟩,⟨(R u26 Z875 26),(R u37 (R u7 Z1971 7) 37),Z3427,Z4093⟩⟩,⟨⟨Z184,Z1177,Z2342,Z3762⟩,⟨Z512,(R u30 Z1502 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3919⟩,⟨(R u71 Z739 71),(R u36 Z1723 36),(R u57 Z3015 57),Z4006⟩,⟨Z926,(R (R Z2060 u100 100) u120 120),Z3514,Z4132⟩⟩,⟨⟨(R u71 Z328 71),Z1222,Z2370,Z3803⟩,⟨Z561,Z1557,(R (R Z2646 u113 113) u123 123),Z3941⟩,⟨Z780,(R u36 Z1822 36),(R u125 (R u121 Z3150 121) 125),Z4043⟩,⟨Z970,(R Z2141 u58 58),Z3579,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1058,(R u36 Z2225 36),Z3658⟩,⟨(R (R Z436 u89 89) u105 105),(R Z1365 u28 28),Z2435,Z3876⟩,⟨Z628,Z1586,(R u56 Z2808 56),Z3967⟩,⟨Z809,(R u101 Z1933 101),Z3333,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1139 7),(R u124 Z2268 124),Z3718⟩,⟨Z479,(R u124 Z1440 124),(R Z2485 u128 128),Z3900⟩,⟨Z705,(R (R Z1655 u94 94) u128 128),(R u57 Z2920 57),Z3989⟩,⟨(R u50 Z880 50),(R u101 (R u71 Z1997 71) 101),Z3436,Z4102⟩⟩,⟨⟨Z287,(R u56 Z1195 56),Z2351,Z3776⟩,⟨Z523,(R u30 (R u26 Z1507 26) 30),Z2606,Z3923⟩,⟨(R u71 Z748 71),(R u50 Z1729 50),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4010⟩,⟨Z943,(R u57 Z2074 57),Z3545,Z4139⟩⟩,⟨⟨Z334,(R u57 (R u26 Z1239 26) 57),Z2374,Z3828⟩,⟨(R Z572 u28 28),Z1563,(R u101 Z2729 101),Z3946⟩,⟨Z788,(R (R u36 Z1843 36) u52 52),Z3211,Z4050⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z2166 u105 105) u122 122),Z3604,(R (R Z992 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1003,Z2191,Z3616⟩,⟨(R u7 Z344 7),(R u57 Z1250 57),Z2385,Z3833⟩,⟨Z585,Z1569,(R u56 (R u50 Z2765 50) 56),Z3952⟩,⟨Z796,(R u101 Z1891 101),(R (R Z3234 u61 61) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z70 65),Z1105,(R u36 Z2234 36),Z3666⟩,⟨(R u26 Z450 26),(R Z1392 u123 123),Z2444,Z3881⟩,⟨Z652,Z1592,Z2821,Z3973⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z3384,Z4082⟩⟩,⟨⟨Z158,(R u71 Z1161 71),(R u101 Z2311 101),Z3733⟩,⟨(R Z492 u90 90),(R Z1473 u61 61),(R u57 (R u50 Z2497 50) 57),Z3907⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z3997⟩,⟨(R (R Z912 u90 90) u114 114),(R u56 Z2025 56),Z3469,Z4119⟩⟩,⟨⟨(R u7 Z304 7),(R u56 Z1202 56),Z2361,Z3784⟩,⟨Z540,(R u30 (R u26 Z1513 26) 30),Z2626,Z3930⟩,⟨Z771,(R (R Z1762 u100 100) u114 114),(R u125 (R u121 Z3136 121) 125),Z4035⟩,⟨Z952,Z2122,Z3569,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1020,(R (R Z2217 u105 105) u123 123),Z3644⟩,⟨(R u71 Z366 71),(R u30 (R u26 Z1305 26) 30),Z2394,Z3854⟩,⟨Z594,Z1577,Z2799,Z3959⟩,⟨Z800,(R u101 Z1898 101),Z3319,Z4063⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1124 u94 94),Z2250,Z3707⟩,⟨(R u26 Z454 26),(R u124 Z1427 124),(R Z2458 u64 64),Z3885⟩,⟨Z683,Z1605,(R Z2856 u120 120),Z3980⟩,⟨(R u26 Z866 26),Z1957,Z3390,Z4088⟩⟩,⟨⟨Z178,(R u71 Z1169 71),Z2332,Z3758⟩,⟨Z499,(R u125 Z1493 125),(R u50 Z2551 50),Z3912⟩,⟨Z728,(R u101 (R u65 Z1692 65) 101),(R u57 Z3012 57),Z4002⟩,⟨Z917,(R u56 Z2031 56),Z3509,Z4129⟩⟩,⟨⟨(R u71 Z320 71),Z1213,Z2367,Z3791⟩,⟨Z548,(R u30 (R u26 Z1519 26) 30),(R (R Z2642 u113 113) u123 123),Z3938⟩,⟨Z777,(R Z1813 u100 100),(R u125 (R u121 Z3143 121) 125),Z4040⟩,⟨Z966,Z2135,Z3575,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),(R (R Z2222 u105 105) u123 123),Z3653⟩,⟨(R u65 Z415 65),Z1359,Z2430,Z3873⟩,⟨Z598,Z1583,(R (R Z2805 u114 114) u120 120),Z3964⟩,⟨Z804,(R u37 Z1910 37),Z3324,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1129,(R u124 Z2259 124),Z3713⟩,⟨Z467,Z1437,(R Z2482 u128 128),Z3897⟩,⟨(R Z702 u94 94),Z1638,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3985⟩,⟨(R u50 Z877 50),(R u37 (R u7 Z1973 7) 37),Z3432,Z4094⟩⟩,⟨⟨(R Z189 u100 100),Z1182,Z2343,Z3763⟩,⟨Z515,(R u30 Z1503 30),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3920⟩,⟨(R u71 Z740 71),(R u50 (R u36 Z1724 36) 50),(R u124 Z3098 124),Z4007⟩,⟨Z932,(R (R Z2062 u100 100) u120 120),Z3515,Z4133⟩⟩,⟨⟨(R u71 Z331 71),Z1225,Z2371,Z3823⟩,⟨(R Z569 u28 28),Z1559,(R u124 Z2682 124),Z3943⟩,⟨Z782,(R (R u36 Z1839 36) u52 52),Z3158,Z4045⟩,⟨Z973,(R Z2142 u58 58),Z3589,Z973⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1072 u69 69),Z2227,Z3660⟩,⟨Z440,(R Z1366 u28 28),Z2436,Z3877⟩,⟨Z631,Z1588,(R u56 Z2811 56),Z3969⟩,⟨Z811,(R u101 Z1934 101),Z3335,Z4072⟩⟩,⟨⟨Z141,(R u7 Z1146 7),(R Z2271 u100 100),Z3719⟩,⟨Z484,(R Z1441 u90 90),(R Z2486 u128 128),Z3901⟩,⟨(R u7 Z710 7),(R (R Z1656 u94 94) u128 128),(R u57 Z2921 57),Z3990⟩,⟨(R u50 (R u26 Z882 26) 50),(R u101 (R u71 Z1999 71) 101),Z3437,Z4114⟩⟩,⟨⟨Z288,(R u56 Z1197 56),Z2354,Z3778⟩,⟨Z525,(R u30 Z1508 30),(R Z2615 u52 52),Z3924⟩,⟨(R u71 Z749 71),(R u50 Z1732 50),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4012⟩,⟨Z945,(R u57 Z2076 57),Z3563,Z4140⟩⟩,⟨⟨(R u7 Z339 7),(R u57 (R u26 Z1242 26) 57),Z2375,Z3829⟩,⟨Z575,Z1564,Z2753,Z3947⟩,⟨Z790,(R (R u36 Z1844 36) u52 52),Z3230,Z4051⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),Z3610,(R (R Z994 u28 28) u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
