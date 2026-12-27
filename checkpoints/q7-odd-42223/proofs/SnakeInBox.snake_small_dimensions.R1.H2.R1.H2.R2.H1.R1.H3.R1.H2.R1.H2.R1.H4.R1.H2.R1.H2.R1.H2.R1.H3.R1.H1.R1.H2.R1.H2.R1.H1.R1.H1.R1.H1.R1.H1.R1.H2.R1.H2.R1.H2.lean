import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126455380754476) (lf 155653) (lf 155653)) (lf 59927477723173) (lf 1744981) (lf 811091)) (node (node (lf 3288473609) (lf 15436636262) (lf 3288473609) (lf 3288473609)) (lf 12550824083) (lf 8389369947) (lf 17114718399)) (node (node (lf 2080595987) (lf 131956831289446) (lf 2080595987) (lf 2080595987)) (lf 106115691405495) (lf 59930162274341) (lf 3309873)) (node (lf 3422871587) (lf 876623) (lf 62129722662957) (lf 14227767303))) (node (node (node (lf 4630618117) (lf 15436529766) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 990910679573217476) (lf 17114783959)) (node (node (lf 12013707411) (lf 16107044936) (lf 12013707411) (lf 12013707411)) (lf 12416639129) (lf 139103322218709) (lf 16980517057)) (node (lf 270233571573268492) (lf 35738356260897) (lf 131407143297191) (lf 3195211)) (node (lf 56628003282983) (lf 7315529805) (lf 139104127639725) (lf 17046683655))) (node (node (node (lf 40133852209157) (lf 131953878499386) (lf 40133852209157) (lf 40133852209157)) (lf 35737416572945) (lf 9076798002144061472918) (lf 8523833403)) (node (node (lf 14295408787) (lf 16643981391) (lf 14295408787) (lf 14295408787)) (lf 1531963) (lf 105784551419033653416149022) (lf 3227907)) (node (lf 12819095707) (lf 1728707) (lf 66528037642341) (lf 3228003)) (node (lf 468400752277372964) (lf 647239) (lf 69826572574823) (lf 126454038577176))) (node (node (node (lf 253959) (lf 138551351017536) (lf 253959) (lf 253959)) (lf 132504104607917) (lf 8255152219) (lf 68727664902204)) (node (node (lf 7895918115861830975622) (lf 126458199326806) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860077) (lf 15101321437) (lf 3293455)) (node (lf 6509830161) (lf 56630687899719) (lf 7449960491) (lf 11275395112)) (node (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 9372026984762365821102) (lf 123156577386536)))) (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129753983303820) (lf 50583239802900) (lf 2056439)) (node (node (lf 5436219409) (lf 16644595832) (lf 5436219409) (lf 5436219409)) (lf 1458324) (lf 68725987057741) (lf 17114833121)) (node (node (lf 120409073901723) (lf 136355548954736) (lf 120409073901723) (lf 120409073901723)) (lf 106115691372719) (lf 486445941139210276) (lf 3211583)) (node (lf 97867944738979) (lf 1679555) (lf 68726792429645) (lf 15033171975))) (node (node (node (lf 2508919334607006007301) (lf 17047142526) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26941189365801) (lf 990910679573102740) (lf 16577650871)) (node (node (lf 14161240211) (lf 14227767375) (lf 14161240211) (lf 14161240211)) (lf 101717107875993) (lf 1135030266232520916) (lf 16711950529)) (node (lf 414364152811913228) (lf 35738289045536) (lf 135255433986214) (lf 3342667)) (node (lf 100616656707747) (lf 5167947789) (lf 139104396091597) (lf 12215058456))) (node (node (node (lf 40134926082057) (lf 12885450816) (lf 40134926082057) (lf 40134926082057)) (lf 91880723694654925561987088) (lf 119311441764505) (lf 16980599019)) (node (node (lf 17044108140563) (lf 17046683727) (lf 17044108140563) (lf 17044108140563)) (lf 4501284810151336165402) (lf 140202833862875) (lf 3350935)) (node (lf 14966841503) (lf 55531042054213) (lf 66527500738601) (lf 3342701)) (node (lf 101716705222823) (lf 1695943) (lf 69826438324271) (lf 139648178307096))) (node (node (node (lf 1187975) (lf 1695811) (lf 1187975) (lf 1187975)) (lf 8855301943827497287824) (lf 16846135515) (lf 16980484317)) (node (node (lf 13745371906056) (lf 139652339056726) (lf 13745371906056) (lf 13745371906056)) (lf 8389140541) (lf 15101272273) (lf 3277079)) (node (lf 53330676293657) (lf 963883583311200390) (lf 15906726059) (lf 12482723847)) (node (lf 129204227498147) (lf 5839167571) (lf 62129856716849) (lf 136350717116456)))) (node (node (node (node (lf 1597587) (lf 1597622) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 119311307530437) (lf 2056371)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (lf 7010591510958326464662) (lf 6241820749) (lf 17114800321)) (node (node (lf 981886983952621714) (lf 139654620758136) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866551) (lf 1876164) (lf 3178821)) (node (lf 24741763391493) (lf 1925327) (lf 110016382146554406048989228) (lf 15435874311))) (node (node (node (lf 319495) (lf 12482838586) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 51682885648454) (lf 136905708208312)) (node (node (lf 46730922074131) (lf 15033172047) (lf 46730922074131) (lf 46730922074131)) (lf 16711688377) (lf 53332690034775) (lf 1144052860462039232)) (node (lf 6375612447) (lf 869299194036617376) (lf 57731273498697) (lf 3342673)) (node (lf 127005875298467) (lf 3984911095072614285324) (lf 139104127590573) (lf 13087473688))) (node (node (node (lf 83572548509830) (lf 13893107776) (lf 83572548509830) (lf 83572548509830)) (lf 106114751783085) (lf 123709622493337) (lf 17114816731)) (node (node (lf 10256777031044682629126) (lf 125358553464916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1126004372998078634) (lf 140202699612375) (lf 3326217)) (node (lf 6509830175) (lf 55531042021381) (lf 62129453998121) (lf 3309935)) (node (lf 101166412513416) (lf 53331750395977) (lf 110621361574202983892762670) (lf 105564391079976))) (node (node (node (lf 1302663) (lf 14228676692) (lf 1302663) (lf 1302663)) (lf 1499315) (lf 16846119067) (lf 69827243663423)) (node (node (lf 119307817394327) (lf 136354475212896) (lf 119307817394327) (lf 119307817394327)) (lf 35738356244511) (lf 6778806307) (lf 3178789)) (node (lf 106113677861009) (lf 44535120437257) (lf 62129722712165) (lf 548871)) (node (lf 1053944579064422562) (lf 5839151123) (lf 508967238012370992) (lf 102266124582956)))) (node (node (node (node (lf 1409359877) (lf 14228570196) (lf 1409359877) (lf 1409359877)) (lf 7449600047) (lf 121510599237829) (lf 16712130791)) (node (node (lf 1812127763) (lf 14362001480) (lf 1812127763) (lf 1812127763)) (lf 9076653869361651826838) (lf 123709890978005) (lf 16980582641)) (node (lf 4093911061) (lf 9371810785588751483038) (lf 495453140528414790) (lf 3211591)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 139104396091627) (lf 16643981319))) (node (node (node (lf 1368199) (lf 117660227125306) (lf 1368199) (lf 1368199)) (lf 62125695672361) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 46730922074117) (lf 15435874383) (lf 46730922074117) (lf 46730922074117)) (lf 106115288604825) (lf 53332690001951) (lf 3162371)) (node (lf 6375596055) (lf 680003) (lf 62129454243881) (lf 3277151)) (node (lf 1384489) (lf 15906611405) (lf 1957999) (lf 116558433779736))) (node (node (node (lf 13691388045) (lf 125357211287616) (lf 13691388045) (lf 13691388045)) (lf 106114751766697) (lf 1117015867454570648) (lf 2072701)) (node (node (lf 118209782161559) (lf 138552693194836) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026797) (lf 53332622934096) (lf 3162383)) (node (lf 2214797329) (lf 125908377247941) (lf 7315742819) (lf 3219847)) (node (lf 32438613270563) (lf 62128917192777) (lf 140203907735727) (lf 11274936360))) (node (node (node (lf 1695919) (lf 15033983072) (lf 1695919) (lf 1695919)) (lf 12550856883) (lf 68725987057755) (lf 69827176546366)) (node (node (lf 7969822186296669536392) (lf 131956697071716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216705583) (lf 106993846205060452603936802) (lf 3326247)) (node (lf 1335331) (lf 468418346611163144) (lf 59930565189677) (lf 589831)) (node (lf 33538393350181) (lf 14698602707) (lf 1085498367919390896) (lf 13892943916))))) (node (node (node (node (node (lf 286725) (lf 131952938975276) (lf 286725) (lf 286725)) (lf 130304007577771) (lf 46734814781461) (lf 811059)) (node (node (lf 5435957257) (lf 16107044931) (lf 5435957257) (lf 5435957257)) (lf 1507506) (lf 53332555767885) (lf 9408965512754617893054)) (node (node (lf 3959644179) (lf 136354877866086) (lf 3959644179) (lf 3959644179)) (lf 106115691405487) (lf 486445941139456068) (lf 3326257)) (node (lf 3615787041520735256611) (lf 876635) (lf 68727060930637) (lf 14228185172))) (node (node (node (lf 2483200005) (lf 16107618416) (lf 2483200005) (lf 2483200005)) (lf 16040452263) (lf 990910679573217428) (lf 17114783927)) (node (node (lf 14161191059) (lf 16643981384) (lf 14161191059) (lf 14161191059)) (lf 16711622839) (lf 139103322218701) (lf 16980385985)) (node (lf 414348759649124364) (lf 292768064666468384) (lf 135255904018630) (lf 3244363)) (node (lf 10846892702916925472774) (lf 5436448781) (lf 139104396091621) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 136351925076026) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446953) (lf 9076798001593970114710) (lf 8255266875)) (node (node (lf 14295441557) (lf 16644694136) (lf 14295441557) (lf 14295441557)) (lf 67624193466427) (lf 105785658228184424664121374) (lf 3252619)) (node (lf 14966579355) (lf 1613893) (lf 62129454227529) (lf 3178861)) (node (lf 468396903785332744) (lf 778319) (lf 62129856897071) (lf 131951596797976))) (node (node (node (lf 647199) (lf 139650862661696) (lf 647199) (lf 647199)) (lf 132503030833297) (lf 6376087579) (lf 68727664771132)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (lf 8389107771) (lf 15101321433) (lf 3326223)) (node (lf 6510092321) (lf 98530627489893313900199942) (lf 7181459499) (lf 11543830572)) (node (lf 96218878664867) (lf 101553901283135817486237712) (lf 1974385) (lf 125355600674856)))) (node (node (node (node (lf 1204359) (lf 12483739706) (lf 1204359) (lf 1204359)) (lf 129754184654988) (lf 46734747664404) (lf 2023635)) (node (node (lf 11879456909) (lf 16912449603) (lf 11879456909) (lf 11879456909)) (lf 1507476) (lf 6510321741) (lf 17114833089)) (node (node (lf 120409073868947) (lf 138554572243056) (lf 120409073868947) (lf 120409073868947)) (lf 106115691372703) (lf 15839568068) (lf 3244351)) (node (lf 24741763391523) (lf 1794253) (lf 68726792429613) (lf 15033491552))) (node (node (node (lf 1105927) (lf 105565599039546) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 1761367) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 14228774996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136901614297257) (lf 1135030266232520908) (lf 16175079617)) (node (lf 414364153214566412) (lf 35738154827808) (lf 1108016365720617126) (lf 3178833)) (node (lf 127004935774371) (lf 7315628109) (lf 139104396091565) (lf 102264782405656))) (node (node (node (lf 79791760533807327459983364) (lf 13087801408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494582086001678942224) (lf 123709622509721) (lf 16980599003)) (node (node (lf 47830433718291) (lf 17047347326) (lf 47830433718291) (lf 47830433718291)) (lf 4501275802401721630746) (lf 140202833862871) (lf 3178761)) (node (lf 1318945) (lf 46734143692805) (lf 57731139051561) (lf 3211631)) (node (lf 97318121824393) (lf 1827023) (lf 69826438291503) (lf 94569274638376))) (node (node (node (lf 1302673) (lf 1597519) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 14832853147) (lf 139105000063196)) (node (node (lf 17593863946248) (lf 125359358771296) (lf 17593863946248) (lf 17593863946248)) (lf 8389107757) (lf 8302034753247350751392) (lf 3326231)) (node (lf 53330676293649) (lf 1035941177349128326) (lf 16040943787) (lf 12483354682)) (node (lf 129205167038635) (lf 6107603027) (lf 62129722499121) (lf 138549740404776)))) (node (node (node (node (lf 1597603) (lf 1491016) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 121510330785989) (lf 1728691)) (node (node (lf 1543675923) (lf 647240) (lf 1543675923) (lf 1543675923)) (lf 9076653869361651925158) (lf 8389369941) (lf 17114734817)) (node (node (lf 2214813717) (lf 139654889193596) (lf 2214813717) (lf 2214813717)) (lf 140200551866543) (lf 15839568068) (lf 3195205)) (node (lf 55528357437477) (lf 1794243) (lf 110016824881924623630434348) (lf 15436144742))) (node (node (node (lf 581639) (lf 12482895930) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 51682885648406) (lf 2056315)) (node (node (lf 5704425491) (lf 15034081376) (lf 5704425491) (lf 5704425491)) (lf 12416524441) (lf 69825498701915) (lf 1144052859925168320)) (node (lf 2080595991) (lf 1597507) (lf 57731273498665) (lf 3178845)) (node (lf 127005875364007) (lf 14832738501) (lf 130307497500845) (lf 10201137176))) (node (node (node (lf 3020005381) (lf 116561118134336) (lf 3020005381) (lf 3020005381)) (lf 132503030849709) (lf 136903762026649) (lf 17114816699)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 1126004372998078618) (lf 8265145767599913156766) (lf 3178765)) (node (lf 35736342749209) (lf 97926090784102505085681668) (lf 66527500509225) (lf 3342703)) (node (lf 828759099802173576) (lf 62127843418185) (lf 132507192090855) (lf 11274838056))) (node (node (node (lf 1433735) (lf 14362001475) (lf 1433735) (lf 1433735)) (lf 1532083) (lf 9224371956933029675162) (lf 69827243532351)) (node (node (lf 119307280507017) (lf 138553498501216) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956091) (lf 7181492323) (lf 3211559)) (node (lf 123705863905425) (lf 57729259970569) (lf 68727060930667) (lf 1597447)) (node (lf 1417261) (lf 14430150867) (lf 508966138500743216) (lf 105564659515436)))) (node (node (node (node (lf 2483101701) (lf 14362787926) (lf 2483101701) (lf 2483101701)) (lf 11745452199) (lf 121510599237781) (lf 16712130775)) (node (node (lf 5570224147) (lf 15033172040) (lf 5570224147) (lf 5570224147)) (lf 9076653868811560468630) (lf 139103322218715) (lf 16980582625)) (node (lf 6241394709) (lf 9371810785588483047582) (lf 495453140528414758) (lf 3227975)) (node (lf 1368103) (lf 1679437) (lf 132507057873069) (lf 16644104312))) (node (node (node (lf 1630343) (lf 123157785346106) (lf 1630343) (lf 1630343)) (lf 35737416605713) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 5704425477) (lf 15436734566) (lf 5704425477) (lf 5704425477)) (lf 136902151184553) (lf 69825498701855) (lf 3187075)) (node (lf 6375858207) (lf 811075) (lf 66527500755017) (lf 3318163)) (node (lf 26940786663461) (lf 14832738445) (lf 62129856929895) (lf 117657945423896))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 97318390276241) (lf 1794139) (lf 68727731888189)) (node (node (lf 118209782145171) (lf 139652204838996) (lf 118209782145171) (lf 118209782145171)) (lf 4362575931) (lf 53332622934048) (lf 3211535)) (node (lf 4362346521) (lf 116561924366530) (lf 7315742763) (lf 10200743943)) (node (lf 58827831877675) (lf 53331750363153) (lf 140203773485287) (lf 13892911144))) (node (node (node (lf 927837191354318982) (lf 15301640259) (lf 927837191354318982) (lf 927837191354318982)) (lf 12282388643) (lf 6510321755) (lf 69827176415294)) (node (node (lf 7969822190145161576584) (lf 136354743648356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823216705567) (lf 1876069) (lf 3195179)) (node (lf 2617548835) (lf 468418346611146760) (lf 68726792478765) (lf 1105992)) (node (lf 26941055082509) (lf 14430134419) (lf 1007715) (lf 116559775957036))))) (node (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (lf 96768634470540) (lf 51132995510293) (lf 679987)) (node (node (lf 3288604689) (lf 16107724912) (lf 3288604689) (lf 3288604689)) (lf 12349489300) (lf 68725987057749) (lf 17114833145)) (node (node (lf 6107389979) (lf 138553901154406) (lf 6107389979) (lf 6107389979)) (lf 106115691405471) (lf 486445941139456036) (lf 3195187)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 68727060930605) (lf 14362001415))) (node (node (node (lf 4630683653) (lf 16644489336) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 972894631594852500) (lf 16577781975)) (node (node (lf 10403111059) (lf 16912449608) (lf 10403111059) (lf 10403111059)) (lf 106115288719529) (lf 139103053717709) (lf 16712081633)) (node (lf 414364153214615572) (lf 35738289143856) (lf 135255904018598) (lf 3260747)) (node (lf 10847144907794660253702) (lf 6241755205) (lf 132507057823949) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 138550948364346) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 123709622509781) (lf 8255135803)) (node (node (lf 116558434312338) (lf 16912449615) (lf 116558434312338) (lf 116558434312338)) (lf 2287666513556575436826) (lf 105785658223678075989245982) (lf 3285391)) (node (lf 12819095703) (lf 46734412161093) (lf 62129454227497) (lf 3195245)) (node (lf 468400752277372936) (lf 909391) (lf 69826572574767) (lf 136349643374616))) (node (node (node (lf 647215) (lf 589891) (lf 647215) (lf 647215)) (lf 106114751733905) (lf 6107586587) (lf 563017030879117372)) (node (node (lf 18143619768341) (lf 136353804124246) (lf 18143619768341) (lf 18143619768341)) (lf 4362575917) (lf 15101321377) (lf 3211543)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 4501501009324950700074) (lf 1490951)) (node (lf 102816082665643) (lf 101553901350691461298487312) (lf 62129856946257) (lf 126455112319016)))) (node (node (node (node (lf 1335431) (lf 12886392896) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 414377900465750036) (lf 2023603)) (node (node (lf 10805715081) (lf 16913031292) (lf 10805715081) (lf 10805715081)) (lf 105015777091751) (lf 8389402717) (lf 17114800369)) (node (node (lf 119857371898002) (lf 139654083887216) (lf 119857371898002) (lf 119857371898002)) (lf 140200686117047) (lf 1933541) (lf 3277119)) (node (lf 55528088969251) (lf 1925325) (lf 59930162339885) (lf 15301640199))) (node (node (node (lf 73735) (lf 12482797626) (lf 73735) (lf 73735)) (lf 62125695688749) (lf 47834326425623) (lf 16712130745)) (node (node (lf 1220629) (lf 14362001487) (lf 1220629) (lf 1220629)) (lf 12953526441) (lf 1135030266232471756) (lf 1144052860462170336)) (node (lf 2214846487) (lf 12953575601) (lf 62129454243941) (lf 3211601)) (node (lf 100617059377319) (lf 6241755149) (lf 132507057627309) (lf 105563317338136))) (node (node (node (lf 79791760605864921497911300) (lf 12885491776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491191824) (lf 136903762043033) (lf 16980598971)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 4501284809600976371738) (lf 123710025162911) (lf 3211529)) (node (lf 2214846489) (lf 55530236715013) (lf 66528037642313) (lf 3244399)) (node (lf 828759099802173576) (lf 1958095) (lf 110620845065368920025317422) (lf 12215189544))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 14967070875) (lf 2089087)) (node (node (lf 17593863929864) (lf 126458870415456) (lf 17593863929864) (lf 17593863929864)) (lf 1564735) (lf 6913040483) (lf 3195163)) (node (lf 106113677910169) (lf 44535120453701) (lf 1126030764565946538) (lf 12885426183)) (node (lf 1053937981860438178) (lf 5704933395) (lf 508967238281003088) (lf 139649252048936)))) (node (node (node (node (lf 106663500726406) (lf 1491023) (lf 106663500726406) (lf 106663500726406)) (lf 4228243495) (lf 121510330785941) (lf 137455463973042)) (node (node (lf 3422724115) (lf 1695816) (lf 3422724115) (lf 3422724115)) (lf 9076653869361651925142) (lf 8389369933) (lf 17114734785)) (node (lf 6241394715) (lf 140200551833775) (lf 1892455) (lf 3227973)) (node (lf 55528088969221) (lf 1925315) (lf 110016824868412175078228012) (lf 16107044871))) (node (node (node (lf 1122439) (lf 13893058618) (lf 1122439) (lf 1122439)) (lf 35737416605737) (lf 47834259308566) (lf 8523849851)) (node (node (lf 1677893637) (lf 15301640271) (lf 1677893637) (lf 1677893637)) (lf 16711622825) (lf 53332690034719) (lf 1144050660901912768)) (node (lf 4228112411) (lf 565315) (lf 66528037642343) (lf 3211615)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 139104127393965) (lf 10201194520))) (node (node (node (lf 5167751181) (lf 117660629778496) (lf 5167751181) (lf 5167751181)) (lf 106114751783081) (lf 136904298930329) (lf 16846250171)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 1126002723126591642) (lf 9371954918371161129118) (lf 3195149)) (node (lf 53328528793625) (lf 97926681079912863791333380) (lf 1925227) (lf 3252619)) (node (lf 101166882300040) (lf 62128917192781) (lf 140203907735787) (lf 13087604776))) (node (node (node (lf 1433759) (lf 14362894422) (lf 1433759) (lf 1433759)) (lf 1466531) (lf 1810525) (lf 69826438225983)) (node (node (lf 6789122479188201341064) (lf 139653010145376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956079) (lf 6913024035) (lf 3227943)) (node (lf 1008911880453079192) (lf 468418346611163204) (lf 62129722712109) (lf 1105987)) (node (lf 26941055131685) (lf 14698586323) (lf 16175194349) (lf 13087637548)))) (node (node (node (node (lf 4630585349) (lf 15033876576) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 119311307415701) (lf 16712130743)) (node (node (lf 10134659219) (lf 15301640264) (lf 10134659219) (lf 10134659219)) (lf 12953526455) (lf 139103053766869) (lf 16980582593)) (node (lf 6241624097) (lf 1581121) (lf 468430992672604198) (lf 3342663)) (node (lf 25841275035683) (lf 5436448837) (lf 139104127639781) (lf 16912449543))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 9076798002144061571222) (lf 8523833451)) (node (node (lf 10268876947) (lf 16107044943) (lf 10268876947) (lf 10268876947)) (lf 136901614182553) (lf 69825364451415) (lf 3195139)) (node (lf 12819112095) (lf 1614019) (lf 66527500754985) (lf 3342687)) (node (lf 26940786663433) (lf 1695823) (lf 69826572574827) (lf 123155503644696))) (node (node (node (lf 385041) (lf 131954281152576) (lf 385041) (lf 385041)) (lf 132503030833321) (lf 6376104027) (lf 68726792364093)) (node (node (lf 118209782210711) (lf 123159664394326) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311931) (lf 53332622835744) (lf 3244303)) (node (lf 6509830169) (lf 125358017388738) (lf 7449960547) (lf 10201653272)) (node (lf 58827831861283) (lf 62127843385361) (lf 140203773452463) (lf 116559507521576))) (node (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 68725718605909) (lf 69826371108926)) (node (node (lf 7969822190145161560200) (lf 138553766936676) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11732417495893935505438) (lf 59930162520133) (lf 3309867)) (node (lf 3422855203) (lf 647245) (lf 68727060930661) (lf 1105999)) (node (lf 59926672416805) (lf 14698569875) (lf 1007699) (lf 117659287601196))))) (node (node (node (node (node (lf 548899) (lf 138550008840236) (lf 548899) (lf 548899)) (lf 129754184655018) (lf 50583239802948) (lf 67076786634802)) (node (node (lf 5436088337) (lf 16643981379) (lf 5436088337) (lf 5436088337)) (lf 12349489300) (lf 6510321749) (lf 17114833137)) (node (node (lf 10404369013426501148690) (lf 139653412798566) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 140200686117051) (lf 468429893160960036) (lf 3227955)) (node (lf 12013854883) (lf 1695949) (lf 62129722466349) (lf 14362402902))) (node (node (node (lf 4630814725) (lf 16912924796) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 990909030104334484) (lf 16577781943)) (node (node (lf 12013756563) (lf 17046683720) (lf 12013756563) (lf 12013756563)) (lf 106115288719513) (lf 1008927827197329612) (lf 16712081601)) (node (lf 414364153214615564) (lf 35738289143840) (lf 130857387475110) (lf 3293515)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 132507057823917) (lf 94568200896536))) (node (node (node (lf 40134926016521) (lf 139650460008506) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446929) (lf 136903762043093) (lf 17114833147)) (node (node (lf 1237015) (lf 16913129596) (lf 1237015) (lf 1237015)) (lf 4501284810151336230938) (lf 123710025195735) (lf 3326211)) (node (lf 14966579351) (lf 55530505183301) (lf 66527500738633) (lf 3309933)) (node (lf 468400752277356552) (lf 1712335) (lf 69826438324327) (lf 138548666662936))) (node (node (node (lf 9961593105864873607174) (lf 1597512) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030800529) (lf 4501428942933745877018) (lf 68726725247036)) (node (node (lf 17593863946260) (lf 138552827412566) (lf 17593863946260) (lf 17593863946260)) (lf 68723839311917) (lf 15101305049) (lf 3227927)) (node (lf 53328528744465) (lf 98531217821735768159698950) (lf 16040960235) (lf 1491079)) (node (lf 102815948431523) (lf 1728595) (lf 62129856946225) (lf 131952670539816)))) (node (node (node (node (lf 1335443) (lf 1491011) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 50583239688212) (lf 2056403)) (node (node (lf 11879456905) (lf 17046683715) (lf 11879456905) (lf 11879456905)) (lf 135802505339063) (lf 68725718556749) (lf 17114800353)) (node (node (lf 119859250970779) (lf 138555109113976) (lf 119859250970779) (lf 119859250970779)) (lf 105015911309487) (lf 15839568068) (lf 3350935)) (node (lf 55528357404707) (lf 1794255) (lf 68726792233005) (lf 15301927012))) (node (node (node (lf 188423) (lf 13087752250) (lf 188423) (lf 188423)) (lf 35737416622121) (lf 52232641372183) (lf 16711884985)) (node (node (lf 1677893651) (lf 14362992726) (lf 1677893651) (lf 1677893651)) (lf 12953526425) (lf 1826911) (lf 1144052860462170304)) (node (lf 4228128799) (lf 12953526449) (lf 66527500755045) (lf 3244369)) (node (lf 127005875314855) (lf 7315496973) (lf 139104127590605) (lf 10201096216))) (node (node (node (lf 92919001391241) (lf 12885549120) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 136904298930389) (lf 17114816747)) (node (node (lf 10256524826167014998022) (lf 123159530176596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 855786745484361882) (lf 140202833862815) (lf 3227913)) (node (lf 4362346527) (lf 55531042086981) (lf 66528037642281) (lf 3285391)) (node (lf 101166882300070) (lf 1712209) (lf 110621361578709332567638062) (lf 102265856147496))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 1378133375235407890) (lf 14698569883) (lf 69827243663455)) (node (node (lf 84122774184073) (lf 131956428636256) (lf 84122774184073) (lf 84122774184073)) (lf 35738356244527) (lf 7181475939) (lf 3277083)) (node (lf 123705863954585) (lf 40136939708425) (lf 1941613) (lf 12886007872)) (node (lf 1053944579064430763) (lf 6107619411) (lf 508967238281003056) (lf 12215222316)))) (node (node (node (node (lf 872488965) (lf 1695926) (lf 872488965) (lf 872488965)) (lf 7449468967) (lf 117112149942421) (lf 17114800375)) (node (node (lf 5570207763) (lf 14227767368) (lf 5570207763) (lf 5570207763)) (lf 9076626847213796245654) (lf 105181121531399715726983244) (lf 17114603713)) (node (lf 6241345557) (lf 140200551833759) (lf 61029808365639) (lf 3342661)) (node (lf 55528357404677) (lf 1925339) (lf 132507057873125) (lf 16107233392))) (node (node (node (lf 1237127) (lf 116560715481146) (lf 1237127) (lf 1237127)) (lf 26941055115281) (lf 51682885550102) (lf 8389615723)) (node (node (lf 5704458261) (lf 15302516836) (lf 5704458261) (lf 5704458261)) (lf 16711622809) (lf 69825498701911) (lf 1135043461647171776)) (node (lf 4228112407) (lf 581699) (lf 62129454243913) (lf 3244383)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 9298240007368015970476) (lf 13892780056))) (node (node (node (lf 9887797121270329483268) (lf 123158187999296) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 1117015867454570708) (lf 16846119099)) (node (node (lf 100615985504407) (lf 136353669906516) (lf 100615985504407) (lf 100615985504407)) (lf 9224227823600260169882) (lf 1843297) (lf 3326221)) (node (lf 53330676293663) (lf 97926681115943859833552900) (lf 7449976939) (lf 3187075)) (node (lf 1400875) (lf 62127843418129) (lf 140203907735783) (lf 11274879016))) (node (node (node (lf 1695903) (lf 15033172035) (lf 1695903) (lf 1695903)) (lf 1466515) (lf 53332555817045) (lf 69827176546398)) (node (node (lf 7969822190145161576596) (lf 126459138850916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823350956063) (lf 7181459491) (lf 3309863)) (node (lf 1008911880453030032) (lf 468414498119122952) (lf 68726792478821) (lf 1597575)) (node (lf 59926672416811) (lf 14295916691) (lf 16175194289) (lf 11543314476)))) (node (node (node (node (lf 1409392645) (lf 15302312036) (lf 1409392645) (lf 1409392645)) (lf 16040452267) (lf 121510330671253) (lf 17114783975)) (node (node (lf 10403094675) (lf 15435874376) (lf 10403094675) (lf 10403094675)) (lf 12416639145) (lf 123709890928845) (lf 16980517089)) (node (lf 6241624085) (lf 35738356260913) (lf 495453140528185382) (lf 3162443)) (node (lf 56627600613411) (lf 6241787981) (lf 130307900350637) (lf 16912539772))) (node (node (node (lf 22541666164741) (lf 126456320278586) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672337) (lf 9076770979996205891734) (lf 8523833435)) (node (node (lf 117108257235091) (lf 16107823216) (lf 117108257235091) (lf 117108257235091)) (lf 9150449853405433495704) (lf 69825364418591) (lf 3219847)) (node (lf 10671579287) (lf 1630403) (lf 57731273269289) (lf 3195235)) (node (lf 26940786647049) (lf 663631) (lf 62129856929839) (lf 125354526933016))) (node (node (node (lf 647185) (lf 136352327729216) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 6241869907) (lf 68727664902236)) (node (node (lf 6715326495144419672198) (lf 125358687682646) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4094124077) (lf 53332488618016) (lf 3260687)) (node (lf 4362346513) (lf 1630279) (lf 8255299691) (lf 11274616839)) (node (lf 10994520702001000833058) (lf 62128917192721) (lf 8855513644349823500462) (lf 117659019165736))) (node (node (node (lf 1140957193) (lf 15435874371) (lf 1140957193) (lf 1140957193)) (lf 12550824099) (lf 6241869909) (lf 17114816751)) (node (node (lf 1269787) (lf 139653278580836) (lf 1269787) (lf 1269787)) (lf 11732696719070832476190) (lf 55531981545509) (lf 3178801)) (node (lf 6644080675) (lf 745551) (lf 62129722662989) (lf 1695879)) (node (lf 59927477755949) (lf 8043744303020015894674) (lf 1007667) (lf 123156845821996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x208a48ac60d0505 0x208a48bc81f0a82 0x136a48cc8210a6a 0x137a48dc47b0962) (w 0x101a48ec3d50916 0x6bc0e9491f8692 0x1b643ab86fe83a7 0x2486033824b0dff)) (q (w 0x248e31d82dd0cc1 0x1b1e00486c90d8d 0x1c8a492c56f0a19 0x241c286c10eaa) (w 0x24a60568288924f 0x1b02495c5a30a19 0x1b6a360c0090d86 0x2403386bd0eb2))) (q (q (w 0x24b60c985048d87 0x58c193492f89da 0x752499c2ed1263 0x30c1434935809e) (w 0x9c449cc2a1126f 0x24f60b483269277 0x143249fc0ad0509 0x123426d49418b4e)) (q (w 0x19c36486e29287 0xa2a371c71d0d93 0x1b2a4a2c0c30566 0x19c02686d90eae) (w 0x25262498408928f 0x124c331494b87d2 0x253e1f98438929b 0x14a24a8c3f50c29)))) (q (q (q (w 0x56c1954953835e 0x255e25b84da92ab 0x90c4acc5c10bdd 0x4fc05280de92b7) (w 0x257e061828892bb 0xa0a4b0c64d0c29 0x58c26d496384e2 0x18c24b3c48712cb)) (q (w 0x184c14349698c36 0x9dc060828492d7 0x25be2b3852292db 0x18c24b8c3f3087d) (w 0x25d615b897388a6 0x14424bbc59f0a19 0x183414344118822 0xa5c0a280e092f3))) (q (q (w 0xa8c143497b8526 0x1d64390497d84e2 0x19c1c286db12ff 0x260e13a82829303) (w 0x4324bcc0c312f1 0x9d414449858286 0xabc15987d0930f 0x262e30882829313)) (q (w 0x524c6c68910ad 0x1ea417c82f0ed6 0x524c7c7831156 0x9cc141487190e2) (w 0x19aa4c9c2b31323 0x1d6437d49958c22 0x265e05e82848df7 0x1d64376499984ee))))) (q (q (q (q (w 0x266e243840e8ddb 0x21124cec3e90815 0xb4a16fc2eb05be 0x95403d499f860e) (w 0x268e18482909343 0xa4209ec13d00f5 0xa624d2c1a904f6 0x268c18489a78c1a)) (q (w 0xc1403d49a3835a 0x13b42978506860b 0x6a413d82969353 0x26b630482d29357) (w 0x198a290c5210d05 0x162c33049af8c76 0x194c16b49b18c6a 0x26ce159893685af))) (q (q (w 0x14324dac1af03a1 0x79c10349b78b62 0x26ee30e86309373 0xa524dec1ad00f5) (w 0x192c1cc49bf8602 0xc4414a49c18c92 0x271625b867a9387 0x244a181c3030609)) (q (w 0xa52182c64d0ca6 0xb9c3ff49c78c46 0xb6442249c991e6 0x273618782d09397) (w 0xa524e7c7210709 0x17042f649d18c52 0x27360f289cc93a7 0x10f24eac5ff0cc5)))) (q (q (q (w 0x1a7c46749d787ce 0x20c1ba49d991aa 0xfa421949db86ee 0x50c23684d493bb) (w 0x155c2ae850293bf 0x5d4035817693c3 0x89410f82d082eb 0x19820bbc5670bc2)) (q (w 0xf7c2f949e38c6a 0x1af24f3c24713cb 0x13b428249e98eb2 0x1aec38f838493d7) (w 0x1c7e0d785248d77 0x95c03d49ed8bae 0x27be1fa842084af 0x1ea4f8c14b064d))) (q (q (w 0x174c29149f381ae 0x27de1fa842693eb 0x1c324fcc57d0cc1 0xbfc4fdc6df0e9e) (w 0xabc4c849fd80ce 0x2806235810c93ff 0x12744fb4a03813e 0x195c09f810c93ef)) (q (w 0x1982167c2d1059e 0xa5a502c5050bf6 0x9c414b4a0781b2 0x282e0f582089413) (w 0xdd42dc835f0a55 0x17ec282435f8be2 0x229a507c665141b 0x1240744a118092)))))) (q (q (q (q (q (w 0x86c0c281f09427 0x284650880ec942b 0x1b161c286c50e49 0x8f4392c2d90649) (w 0x28660c881c6942f 0x143250dc1a90525 0x1240764a1d8b5e 0x28861a1840e943f)) (q (w 0xa52511c15d143d 0xd242074a2581b2 0x28a61a4899c944f 0x28ae28386010815) (w 0x18c2516c487144d 0x5a40734a2f889a 0x28ce0cd81c09463 0x28d61a485430a11))) (q (q (w 0x140a51bc0d9087d 0x56c1934a3989da 0x1c8e39183849477 0x20a251ec2db1475) (w 0x191c4c58a3f853e 0x290e06d82969483 0x342522c6111251 0x284c37280ed02a6)) (q (w 0x218c3e486bf0092 0x2414e82a10d7a 0x6340ca83ed0506 0x2914515840b133a) (w 0x223c3d086111052 0x191c52087ed0692 0x29061ec84de8d7f 0xdea522c3491455)))) (q (q (q (w 0x1a6c47a4a4787b2 0x244434c890c9493 0x191c35f85470a86 0x232c50e89c08d7f) (w 0x191c35f88ff1122 0x270605b8a228d7f 0x229a525c3e90811 0xcaa35fc6470d7e)) (q (w 0x6bc1494a4d82c6 0x1cac3ab86d8949f 0x8d41954a5180ce 0x2956276851894a7) (w 0x8f45264a5786c2 0x296e158828294b3 0xcaa36dc6db00cd 0x1a8c4314a5d847a))) (q (q (w 0x2844511815b11ea 0x262c4538a3f0fda 0x236c06187c9015a 0x1074288498b8d7e) (w 0x297e0ae84de947f 0x92612486ff00cd 0x1bfe12f825100f5 0x25ea530c3610a39)) (q (w 0x12bc2214a638352 0xd0c2b7851294cb 0x28e61a48a3894cf 0x249a534c5fd0811) (w 0x102a535c4f309ea 0x184c2124a6d8692 0x184c1444a6f850e 0x18ec16e866294e3))))) (q (q (q (q (w 0xa54110813c94e7 0x1274239413d852e 0x29de2b7866a94eb 0xe1253cc2730511) (w 0xab414547298e52 0x29f6246866294f7 0xfcc22c4a7f8c76 0x18c2540c4270852)) (q (w 0xa944d14a838c32 0x1b3e3aa86ce854b 0x2238ac7550e29 0x19ea35cc7570d72) (w 0x12c421849a38c6a 0x79c0c44a8587de 0x1dae3b5807a950f 0x12a2544c6350cc5))) (q (q (w 0x17ca254c4ad0716 0xfa421a44ad87b2 0x2a362fe84069517 0xc5c03d4a8f8cc6) (w 0x9944d04a91862a 0x1f5c29e889e9343 0x154c29d87e4913f 0xc2403d489f913e)) (q (w 0x6b414943098616 0xa4c06b89bc8617 0x100c28349bd852a 0xfa420344038c02) (w 0x11a423582d29527 0x1b7e3a786de88d3 0x11023a7c9fb00cd 0x20fa21dc43b0c16)))) (q (q (q (w 0x151c3eb44418b82 0x2a56201840693f7 0x2a5e25f84bd1301 0x197a54cc10d05a5) (w 0x7ac1684a9b8c6a 0x9e454fc655153b 0x1dae41a876a9543 0xa6a551c0d90875)) (q (w 0xdc01c87a30c46 0x18a406e8294954b 0x1c843ac874a954f 0x622390c3850b9a) (w 0x19541684aa983d2 0x2ab60f382d09557 0x94e131825300f5 0xa52131c5210535))) (q (q (w 0x121432f452181b6 0x2ac62578682955f 0x23e2559c083038d 0xdda55ac5490a9e) (w 0x1af40044ab78692 0xe144bf87348d7b 0xbf255cc4c112ff 0x4ec12282fd8e9e)) (q (w 0x17bc11886770bde 0x194c341474f8cf2 0x27a43724abb8c46 0x1b7c03340098012) (w 0x27a653486628dbf 0x170455ec4ed0a35 0x257601b895c957f 0x262a4efc3cb13bd))))))) (q (q (q (q (q (q (w 0xcfc1b5498b8c8e 0xda619f836886d7 0x1782269c3cb09a5 0xcf41ae45e1879a) (w 0xffe1a083fe86bb 0x6d226ac3cb09a9 0xf342ef41b58072 0x6de01c81b68bbf)) (q (w 0x38206fc03701bd 0xd402840e1806e 0x14619e835a806b 0x3421adc3111575) (w 0xefc1f240d1805e 0xf861df83e087cb 0xd921b1c03306c5 0xcc1b343658066))) (q (q (w 0x12e016804a86cf 0xd4a026c02d0099 0xcd41ab4353866a 0x130e1e184c286af) (w 0x1312260c3c30981 0xf142e844c58786 0x17361e285cc8ba3 0xf8a1aac33506a9)) (q (w 0xf142e743e3877e 0x13e619d84f88b9f 0x33a0d2c0310349 0xc40d140cf805e) (w 0x69e01881a68347 0x27aa4e6c2791399 0x168450549eb8a5e 0x29d61fa8a749417)))) (q (q (q (w 0x24ba4a3c02d128d 0xf340bb492f8a66 0x29661728a5882ef 0x1c82535c33b14d5) (w 0xaa44de4721878a 0x159c2fa85e0937b 0x1b7403346818d02 0x1b6636c80668dbb)) (q (w 0x9ba033c6e100cd 0x1c1c13746e18e0a 0xe16393838484df 0x13e2382c73f09f1) (w 0x1d5c36c44f98e82 0x1b563ac86d48db3 0x1d12383c7590e25 0x1d6435e47138eb2))) (q (q (w 0x1c9e3ac89ce8d7b 0x1b82382c7590e09 0x1d5438d46e18eb2 0x1b9e3aa86e68e37) (w 0x13e237ac7550de9 0x1d5413744f98eaa 0x19e39d806684df 0x1b421c2c73b0709)) (q (w 0x1c3c36b46d18e1e 0x1bae38786ea8daf 0x1c0a37cc70f0df1 0xcf400a47038e1e) (w 0xe261c48014867b 0x521a0c3410029 0xccc00a4395872a 0xcfe19f80148667))))) (q (q (q (q (w 0x521c9c3930029 0x21ac00a470f8ee6 0x1cfe43680148e77 0x523a0c8670029) (w 0x1f5400a47458fea 0x1d5e44880148eab 0x523acc87d0029 0x21d400a47739102)) (q (w 0x1fd642580148fab 0x52408c8110029 0x1ec400a484b9112 0x219e44680148f63) (w 0x52435c8790029 0x441cc4015910a 0x4e00983988023 0xd8a1ccc7770731))) (q (q (w 0xcdc1b24363866e 0xd9e19b836686cb 0xd921b1c3c106c5 0xf041b343658782) (w 0x1cfe3bf873e86cf 0xda21b5c3c906d5 0x89434043698792 0xcce3ba83328d03)) (q (w 0x1c3a19fc03b067d 0x1df439d402b8056 0xe663bf83988e1f 0x1d0239dc64b14e9) (w 0x1d8c3a247418ef6 0x1d563b087548e8b 0x1d623abc7a30ead 0x1e4c3b947598f1e)))) (q (q (q (w 0x1dd63c387d48ee7 0x1fd23bbc78310e1 0x1d9c408477b8ede 0x1e0e3cd884a8efb) (w 0x219a3d8c75d0f61 0x1e2c43547d58f3e 0x563cb80148f17 0x1dea3fac62712a5)) (q (w 0x1cfc03d48118022 0x109a425c1e503ce 0x443bb4867867a 0x21ae45581e703d6) (w 0xb52436c10b0725 0x195c1c9886d0502 0x21d6309842690e3 0x195c438827f05a9))) (q (q (w 0x18344d6446b88d6 0x21e6277860690e3 0xb4243ec653133d 0x220613c83110ca6) (w 0xb5e13c831105ad 0x10ec21e862506d5 0xa0454f8010910b 0xb440f381b69113)) (q (w 0xa4414a86090c4e 0xae4198488d84f2 0x35c446425984b2 0x96419882510dfe) (w 0x1cf2128c301054e 0x130404286ff8d92 0xc94331813108ba 0x224631a89a3064e)))))) (q (q (q (q (q (w 0x254e11985731301 0x21dc45887890d85 0x1f643e986c2933f 0x23ac2a487e0935b) (w 0x12340b18124939f 0xb6c17287f094eb 0x14341da8050953f 0x8f42f94abb8a22)) (q (w 0x2b0e02488129583 0x2172562c23512a9 0x443c14ac78562 0x288c4264ac98026) (w 0x90c1944acb816e 0x4c008882e959b 0x2b4613b8282959f 0x1c92569c983105e))) (q (q (w 0x9d430a4725846a 0x2b5e2b785f295ab 0x1d1256cc5b90a49 0xca256dc0110026) (w 0x152c55b4add82d2 0x2b7e1ea8980956f 0x1f52570c0b901d9 0x1d442e64ae384ea)) (q (w 0xb34109856100ce 0x28d22b0c6410cf2 0x2b41454a358b02 0x2b8601f8ae095cb) (w 0x204642880131021 0x1022573c5b50b42 0x16a456d4ae987da 0x60a2d4c7f91006)))) (q (q (q (w 0x18520ecc1d909ea 0x154445143f987f2 0x1242a881c695b7 0x10c0b380ec95d7) (w 0x12cc25d898095db 0x5040a4847295df 0x29162a58a4495e3 0xd92579c4ed0a39)) (q (w 0x19e257ac6dd0e36 0xa8c4b14af78b82 0x2bee1ec87b295f3 0x1ea257ec2a30505) (w 0xbcc1924aff95f2 0x2c0e24187289603 0x2c1611c85810959 0x148c29482230bc1))) (q (q (w 0x5a41798328960f 0x1a1434d881d1052 0x190457b4b098486 0x2c3600780c49617) (w 0x2712587c2a30c61 0x2be45844b118c82 0x121c2044b0995fe 0x2be44064b13816e)) (q (w 0x2c2634e8b09162b 0x2c2458bcaf91015 0x2c2457c88229613 0x443be4b098d32) (w 0x38258cc8170026 0xa4c14b8145013a 0x190417989c49637 0xf943638730963b))))) (q (q (q (q (w 0xf8c35d872a963f 0xbd417b86dc9643 0xbc01680e89647 0x185c30e8828964b) (w 0x440098014964f 0x66c063829a9653 0x2cb61798a3c9657 0x2cbe324859d0cd5)) (q (w 0x9a2585c2f31615 0x149203ac07500d6 0x9a2598c1c10336 0x7c410382090116) (w 0x2552045c1b30362 0x1f144218b3385b6 0x28f44214b358486 0x2424343891105e6))) (q (q (w 0x2cd642187c5166a 0x217c59bc29d0505 0x2cd64128271166a 0x19ea392c2f30e49) (w 0x15c42f742fb85f6 0x11dc2044b398b7a 0x31c0734b3b87d6 0x15c42778504967b)) (q (w 0x13742f4867c967f 0x2d0e2e086769683 0xcaa584cb091669 0x2d161218b3582d2) (w 0x243a5a3caf9104d 0x2c26584882715f2 0x2d2600980110ea9 0x17b25a5c57f0e45)))) (q (q (q (w 0x9dc1444a6794ce 0x2d263ed8b48969b 0x2d3e3f48af90f99 0x120c1aa4b099612) (w 0xfb4204840b16a3 0x2d561a7872696a7 0x102a5abcb3f0a12 0x1af41f6860709fe)) (q (w 0x28aa5acc18d032a 0x2d565ac8b3f16aa 0x9b420583510d79 0x2d565aa860504d6) (w 0x190417c85c50cf1 0x190425d82fa96b7 0x1ba45a980d096bb 0x1b6c36f870716aa))) (q (q (w 0x3b459d8aed007e 0xcec3034b5381ce 0xf0c33b4b5f8672 0x13cc3934b61878a) (w 0x4bc098867a96c7 0x102c1d283548263 0x1c4435e83ed0812 0xbea5b2c6d90db6)) (q (w 0x34217dc6410272 0x261f483ed0012 0xfac23b84b308cd 0x2da659d8b5496cf) (w 0x2d9430384ed0ac1 0x1413683ed0132 0x8bc36f86e901a2 0x3b419485e3007e)))))))) (q (q (q (q (q (q (q (w 0x2c7451886b5143e 0x2d8433684d702d2 0x1586179831d0c82 0x2c761f5845d0811) (w 0x54c5b5c13901cd 0x9040b2832896db 0x4c417d80e696df 0x1a8c40e42fb8c82)) (q (w 0x1cd42604b71901a 0xd9c5b1860696e7 0xde41f680cb068a 0x12450983d906f6) (w 0x1b745b286bd0e36 0x2cec5af8b250db6 0x16c43354b638a9e 0x1a2c350890c96eb))) (q (q (w 0x218c343885c96ef 0xc925bbcb7716f3 0x3a25bdc22f05de 0x2dfe01f8b7d81a2) (w 0x1c4437483550002 0x2e0659286d90dbe 0x2e0e458869f1179 0x2e160a982f1064d)) (q (w 0x2d4c5258b511339 0x1b6c2a7864116d2 0x287c59286d90e22 0x102a5a8c0ed007e) (w 0x2d425c3c339066a 0xbec3208b6102ba 0x2cda5a8cb5b170e 0x2c742604b8984e2)))) (q (q (q (w 0x2e365c48b709717 0x11fc24885630e4d 0x40c20486070596 0x1c9a5c7cb8707da) (w 0x1024303849109ee 0x284c4264b91970e 0x2d845c883e901a2 0x11fc58e84669723)) (q (w 0x10225c9c3eb020a 0x2e3e1f68b8f023a 0x47439385630595 0x292c3038491022a) (w 0xfc07480d107d2 0xbec5c78b910d7a 0x2c945c38b611726 0x10bc28c41158c82))) (q (q (w 0x3a42de81a70cee 0xfc3938b810386 0x1af424880270696 0x9ac13684090816) (w 0x2d5408a86030c0a 0x153c5c38b8d1726 0x1ba403386f70db6 0x2d845928b5b0dbe)) (q (w 0x213208ac2fb0c82 0x1af21a5cb711712 0xd2a2b1c26b04da 0x4565a88115143e) (w 0x1c9a1a5cb891045 0x102c303834f09de 0x2e1c00283ed16ca 0x145c1b24b518db6))))) (q (q (q (q (w 0x12dc21886070cee 0x2cec5a880d107d2 0x1b7438d86df0dd2 0x2d8436d856316c2) (w 0x137a1b2cb870c82 0x1c9c241899b073a 0x2e1c04c80d10dca 0x1b1c58145179676)) (q (w 0x1814135826d0812 0x84c2e48517059a 0xd9417c86791622 0x287c07380ed007e) (w 0x19045b08b3b02ba 0x84e5c382fb164a 0xbe635186a111dd 0xbe442b869f10b9))) (q (q (w 0x45608a821305f3 0x69c28087050de5 0x5ec1f6840b0c0e 0xd9637981a68427) (w 0x64420783ab0b29 0x1c4c5ac86bd004e 0x2e1c320821306ca 0x1af4379421382f6)) (q (w 0x9b420581a7004e 0x17040bd82130c0a 0x7142f881c70aae 0x2e1c592854f0be6) (w 0x3b4043808500ba 0x2bb417c80858086 0x2c942b04115822a 0xbcc5b78b8705f6)))) (q (q (q (w 0x10241d2840a8427 0x456596811485f3 0x14000826d16c5 0xf5424184d886cb) (w 0x145e1aa899a874b 0x13141d28b7f1382 0x2da459d8b1307d2 0xd945928b870a9e)) (q (w 0x1c442a78b8716d2 0x1ba439c86db0db2 0x1c9a1b2cb250dbe 0x17f4321856185f2) (w 0x2cec5c386db06ca 0x1a2c4274365964a 0x13fc0e045639192 0x8c42e1821709f2))) (q (q (w 0xf6427e835489f3 0x1c4427c85f10bde 0x13e611886bb0e46 0x13e42ae85590bdd) (w 0x4136860709f3 0x70227ec231000a 0x71a0bfc19d02fe 0x13e227fc03f004e)) (q (w 0xd520bfc23102fe 0x17c42f783d90ae2 0x1ae439187110b7e 0x5fc303826b0d82) (w 0x102c17c84fd09fe 0x8c45928b3b170e 0x1240c6851682ff 0x1b1c0ce81c50382)))))) (q (q (q (q (q (w 0x1ca435d8711170e 0x17ba0cecb3b170e 0x67227cc5bf14ee 0x13145be83a5007e) (w 0x2cec0bf83e907da 0x1b94118854f164a 0x85c2f8417f8e6a 0x8c402483d9038a)) (q (w 0x5fc2fe8b12833b 0xe961d3840e82ff 0x1c9c1ea84830be6 0xd9411884f902fe) (w 0x1afc2b18b770a9e 0x26720bfcb3b170e 0x2d4c3888b6906aa 0xf141ea86d90db6))) (q (q (w 0x19ac2b785ef0be6 0x90c19583290586 0x287c5928b870a9e 0xb0e0b480ed007e) (w 0x181c065826b0d81 0xd5426e84ef098a 0x102c17c872707c6 0x34227ccb3b170e)) (q (w 0x1c9a27ec3e907da 0x13f417c84f90c86 0x1c4439587390dd2 0x1b6436d86df0dba) (w 0x13e60b48b3b170e 0x13f61df83c309b9 0x2c9435f82c309f1 0x3b401f8a1f1462)))) (q (q (q (w 0xca2161c16909fa 0xb0c117851785de 0xb320bfc17f02d2 0x1c9c135864303ba) (w 0xf8c397872d0d82 0x4e424384da83bb 0x5fe0bf815501ce 0x8640e085010bdd)) (q (w 0x1852161c231042a 0xf842f942cd8682 0x1b64335872b0ade 0x90c50f8acd05de) (w 0x1afc0ad854f164a 0xe7c1ce840e8ac7 0x19ac2b785f30b7f 0x153c12186bf0ac6))) (q (q (w 0xbc40a98acc8ac7 0xefc1e285f08c0b 0x90c30285630e0b 0x1a1c47745638a9e) (w 0x1a7c47a46058d12 0x218a389c605121a 0x1a8c47a498d931a 0x158c4c64b038d16)) (q (w 0x5fe0bf87131606 0x26342b1c16501d9 0x5fc0218aed1606 0xafa08acb09022a) (w 0x5fe144828b04e2 0x5fa4c6c3e309bd 0x18ac0bf4b03863a 0x2b45a8c31d1623))))) (q (q (q (q (w 0x9c414e828496a7 0x261c5a6875696ab 0xbc01680ea96b3 0x2da606880ea96c7) (w 0x70a5b7c47709b5 0x2dc08a4b718092 0x2df616d8a4c822b 0x2dfe0e0801b0389)) (q (w 0x2e063d6824316f9 0x1f0a5c6c0ad02fd 0x1a2434387bd1702 0x69a5c0c7c90d16) (w 0xb6c1924b8f82f6 0x90c5cac2f31723 0xb6c4984b979702 0x1f0c34f87bd1263))) (q (q (w 0x2e065c082f3172e 0x1eb45cbcb890f51 0x2e6e0b084de9733 0x45608a8b811731) (w 0x2e34073813713f9 0x15bc4f385ef0432 0x20cc3b4862b0cd6 0x5a456686bf063a)) (q (w 0x21043d5854f0486 0x211c34486871076 0x2bac5c781c49703 0x1bd439883e10092) (w 0xbdc1218b230d92 0x158e021856295d7 0x17bc2df85c115d5 0x2bae17a82430be6)))) (q (q (q (w 0xa6c2f8808b0881 0x287c54f80c707c2 0xe6c0ad832b01ce 0x1824324864b159e) (w 0x1cc4575856f0cd6 0xbdc40586c904e2 0x1da441a82ed05ea 0x178c2b1831d1066)) (q (w 0x2b32045c2430a9e 0x135c045844182b6 0xc7431585e30d6a 0x287c418408b8cda) (w 0x210434f883b02d2 0xc743158b8d0116 0x39a045c7ab1702 0x4dc0734a9f82b6))) (q (q (w 0x202a5c0c15515d7 0x2e664158b8f9712 0x2e625cec18d0a09 0x22e58481150116) (w 0x45611c82430fe5 0x13042de83e90ac1 0x2d8433d8679163a 0x22fc5944561970e)) (q (w 0x2e662d185af1653 0x2e7e2d585b51651 0x566021815901d9 0x2d1211bc237038d) (w 0x214c46788d505b6 0x2e8634586890d0e 0x214c5d1cb891031 0x20dc1798440974b))))))) (q (q (q (q (q (q (w 0x214a5d3c8db174a 0x2e9c46a86a1165a 0x2e8641b8ba111b6 0x1ee25d3c553112d) (w 0x1f52045c08b1742 0x2e8646380130022 0x102a5d4ca5107c1 0x1ca436383ed0162)) (q (w 0x2eae2bf85710a02 0x21145d6c2431665 0x2ec604587c7175f 0x9c414e830d0529) (w 0x2c406480e69767 0x2ed605889268193 0x2b45dbcb55104d 0x1c9a5ddc2fb1773))) (q (q (w 0x2cfe59f8b570afe 0x239c41386211765 0x39a5abc0c7019a 0x2d5e0aa8b571772) (w 0xcc45d9c29d104d 0x2d5c4794bb985da 0x2eec4894b578d2e 0x2bb41b24b5796ae)) (q (w 0xd940ce88a486cb 0x2b8a0cec66d118a 0xd96056828904ee 0x218434b819d11e5) (w 0x209c1978962833b 0x1b6c39c85611772 0x2d6c04284d70dbe 0x67448986ad0c82)))) (q (q (q (w 0x1e743158b5706ca 0x21842f18845118a 0x22c3e388d91762 0x2cac0e240859612) (w 0xcbe01f84f8833b 0xca450f80ed05de 0x2bb40b482131462 0x13e602488a486cb)) (q (w 0x145a2b0c1a70389 0x2e24413451782d2 0x18ac1b28ae390c2 0x21821b2c8c50f3a) (w 0xd9447986ab1666 0x21821b2c90b0f8e 0x2cce0568b03176e 0x3b21b2c62b06ca))) (q (q (w 0x8bc1098a1f065e 0x84e57681691462 0x1a4c4308b2d1225 0x2b8a197c8f30d56) (w 0x1e74315832f0426 0xd94599890b118a 0xca2109c7c70c56 0x772197c2f102a6)) (q (w 0x136c26e803f073e 0x32450f80ed0266 0x2cec5c08a3116da 0x1a54479886102aa) (w 0x1e7417d89130d26 0x16c48588c51116 0xd24202898c80b7 0x2d4c02d41dd869e))))) (q (q (q (q (w 0x244a02dc7c70426 0x1aac34a88f316ba 0x242c109805b10c2 0x22c46c8845010a) (w 0x5ec0e2405b9612 0x154c4524085838e 0x16e584808b00b6 0x190c32282f90e51)) (q (w 0x56c076408b8bfa 0x84e1b1851c82f7 0x1b720cec19d01d5 0x284c452436582ca) (w 0x286601f8a18931b 0x145a571c0cd01cd 0x267406845178466 0x251c3738001003a))) (q (q (w 0x29dc4f34b338dba 0x2d4e2dd851894ef 0x26b413584f70c0d 0x131439383e90196) (w 0xf6452084dd0906 0x1ce40458b330082 0x1f6436d86df0d92 0x28c459d87d30ebe)) (q (w 0x13de28b816901da 0x16d42d083f91691 0x1f2c31082710cd6 0x2b8c11e87df0f9a) (w 0x5a453b84f7065e 0x1fb435f86890fc2 0x2e343f387eb165a 0xcbe3d2862b063a)))) (q (q (q (w 0x1f4427bcb890f99 0x2cb43f6432f865e 0x1a8434387d10a2f 0x1f743d287eb065e) (w 0x26b60ad8a5c865f 0xcaa53bc29d0f99 0x16c43e5823d05b2 0x1a243f081690cd6)) (q (w 0x1f8c59687ed0d7e 0xb663f587e70a82 0x1fac16c86870a2d 0x145e2a687d685b3) (w 0xb643e886a10fce 0xcbc3ee87a50fd6 0xb66584805b0f9e 0x22d443d878d1301))) (q (q (w 0x2c945c38980865f 0x2c2650f884c95c7 0x1974510ca210a25 0x13c45ce4b338ade) (w 0x2e76277892696af 0x2ec61df83c50bd9 0x101a27fc4ff06a9 0x1df25dbc339066a)) (q (w 0x2eee1448bb984ee 0x2ef61df83c309b1 0x2efe24785830cbd 0x25325cecb9d0a05) (w 0x271a5e0c63b05c6 0x16f433c49c7861a 0x2f1602483769787 0xb645d68bc11749)))))) (q (q (q (q (q (w 0x2f1e1798678974b 0x23e4475869311fd 0x2f2e0b2832a9793 0x21dc4c04bcd8482) (w 0x172433c4bcf8f12 0x13640aa84c48b93 0x1cb439a83e309be 0x292c5768a270e4e)) (q (w 0xfac2034bd19676 0x2f561a4884c97a7 0x1e2a5ebcb891039 0x261c5dd4bd9969a) (w 0x1d1e1c287469777 0x1c0412645918b22 0x2f6e3558bd6849b 0x236c349848d119d))) (q (q (w 0x19843318557178e 0x2f7642982dd0c76 0x1a4c46d82f31345 0x1ca423c845d119e) (w 0x198c36483ab17ba 0x2dec5c28bcd0cc2 0x1e0431d885305ba 0x23545d188a910de)) (q (w 0x2e8e16c8ba51782 0x2e9616e863b1299 0x6545154bdd8f5a 0x2e5c5ee4bdf86a2) (w 0x2e5e16c8ba30f72 0x287c205812d0011 0x20ba5d1c3491426 0x20aa5eec27704ea)))) (q (q (q (w 0x8644c04be185d2 0x18dc31c848f02a6 0x1984333832b064a 0x90c2f78be1179a) (w 0x1eac419882d0ed2 0x1bec36d4be19056 0x2f7c5d188308df7 0x2e8e5ab882d0ed2)) (q (w 0x2c405c84051739 0x20b43b48b571746 0x197c23e848f1066 0xd3c5da44058f56) (w 0x18e42818409004a 0x17ec2fe865b0c6e 0x250441e8b57080a 0x20b43b482e70fe2))) (q (q (w 0x210441587ab1066 0x2e5c16c883717c2 0x1214349883a880b 0x10144f18667108e) (w 0x20dc16c8be11082 0xba416c4405972e 0xc9232dcb971056 0xc9a5cec22f05ea)) (q (w 0x2e744c0815305ee 0x11f441d8693108e 0x20cc4168769090a 0x7745e84ba3979a) (w 0x1c9c41d872d02d2 0x2a3c42386390d26 0x21045d18a890cc6 0x20b42be85770b12))))) (q (q (q (q (w 0x25520eecbcd1066 0x1eac4208bb58486 0x15ec3f84bd19056 0x20dc1d58ba31282) (w 0x2cd25d1c82b0f56 0x164441d8be1846a 0x18dc31c83a70d26 0x2a243318a8f108e)) (q (w 0x20f45e885e31746 0x20b416c865b03ba 0x20ac3d588371066 0x2a220eec405172e) (w 0x2e3c0ee4405890a 0xb8c33041dd972e 0x13c4360465b8c76 0x9d43be4b8f8e46))) (q (q (w 0x287a5d1c277172f 0x140a5e8ca13025a 0x8443904be389de 0x2f9e1a4881297cb) (w 0x2fa610b82110381 0x136a375c6eb0e79 0x24b2096c12d0272 0x1244184beb89de)) (q (w 0x2fbe4a0889c97db 0x2fc631d84850cc5 0x19825e7c8b1179d 0x22743fb82e1124a) (w 0x154c2a488a117de 0xb640ee863b0a9e 0x15242a9889c97df 0x2fd62498a8897e7)))) (q (q (q (w 0xff61fe82770c29 0x7742a98bef1061 0x2fbe2be8aae83bb 0x181a5fbc48514e5) (w 0x9d43c1455d8aba 0x18745874bf984ee 0x2fee2c28660961f 0x287a5fec47d0cc5)) (q (w 0x300605b8bff82b6 0x300e2818601080d 0x248a496c58b1259 0x17ec2814c058afa) (w 0x15f45f78349180f 0x302e265894e9813 0x1b32606c0c314f1 0x1b0a366c3530e0e))) (q (q (w 0xcf2361c0cd0196 0x249a383c27b04fa 0xa5a607c3ef07e2 0x2faa608c2710542) (w 0x6cc4f94beb8af2 0xa9c1848293052a 0xfc05a80ec93e7 0x304e1ae8420807f)) (q (w 0x14640d086e306c5 0x1c6c39146e38a36 0x1b5436d4c1586c6 0x494095813500ae) (w 0x26fe13c89be982f 0x7b212bc26704ad 0x9fc5564267830a 0x99e10d8266955b))))))))) (q (q (q (q (q (q (q (q (w 0x264260cc71906c5 0xb745694c1b856a 0x307e0ab8326983b 0x3086405863b104d) (w 0xcf2611c54d1061 0xa1c537827704ea 0x25be4b7850c984b 0x309e21183b306b9)) (q (w 0x30a630b86470c29 0x30ae13a829f14c5 0x137a616c169143d 0x121c617c3d902c6) (w 0x30ce060882e9863 0x2aea51cc5311471 0x12dc26c4c358802 0x30e61ef84de986f))) (q (q (w 0x17ba61dc4ad1061 0x15442f84c3d8b02 0xd8428c4c3f87b2 0xd841f484309883) (w 0x2b7e1ef8ade9887 0x1462622c63f0ced 0x18fc4c04c478c02 0x19f431e8aee9893)) (q (w 0x1082625c5c115ee 0x15c45a54c4d87e6 0xbd411983289697 0x312631e8c48989f) (w 0x2822628c2470651 0x18f433c4a09835e 0x1462629c5e915be 0x37a62acaf70bf6)))) (q (q (q (w 0x10fc21c8147013a 0x51e1ec84dc81bf 0x9ec31381b10535 0x3166173832498af) (w 0x197a537c0c314dd 0x170452b4c5b8bf6 0x2afe2968abe94af 0x295629685c114a9)) (q (w 0x317629b836106f1 0x2bda067c093019d 0xf7462e4c5f85ea 0x11543184047808e) (w 0x318e0cd851e98c3 0x274a632c15d1285 0x2602633c3d90a6e 0x1982634c5c50b7a))) (q (q (w 0x254c4c08c6b8c6e 0x15cc63549538466 0xbd417b898098d7 0x31be25e8b4298db) (w 0x27f2638c44f161d 0xcac192821502a6 0x140a639c1c5179a 0x12c44c04c7598b6)) (q (w 0xf6426c44b18972 0x31e6121832498ef 0x31ee120816b0655 0x31f6176814b0661) (w 0x19841d584790e45 0x18e43314c7f8cc6 0x29ea641c4791903 0x2bc3604c85815a))))) (q (q (q (q (w 0x2c405c86bc990f 0x322e05680ec9913 0x32362bb818d124d 0x323e24682e90cc5) (w 0x5a4648c48509b5 0x11e424487269927 0x130e39a84c2992b 0x26024b4c44712d1)) (q (w 0xad460e4c978b8e 0x18dc2bd86609933 0xfcc22384229937 0x301e6038660993b) (w 0x20464fc0830be5 0x2b4e1568ad29943 0x328e17389410fe1 0x1f3c6518ad31055))) (q (q (w 0x15342a9883d1082 0x2c5c42188310a8e 0x2c5c611884295a7 0x24ac61188409947) (w 0x2b4c4228b171086 0x20f42a3883095a7 0x2b4e58b884315a6 0x10e2611c5d30a49)) (q (w 0x1b7221cc4cb0c42 0x137c26d80890276 0xaa44da4ca5841e 0x1ae43888352936b) (w 0x27ce31389f2994f 0x32a623d84b309b1 0x32ae08c811f09bd 0x25c2640c4811901)))) (q (q (q (w 0x32b606c86290892 0xc2403d80d70531 0x95615c826504aa 0x2e3a14cc5c10a35) (w 0x12cc26d4b8f89de 0x180c2824caf88f6 0x32ce30085029963 0x15dc3304cb58816)) (q (w 0x29a432f4cb78c6e 0x9dc15789969973 0x194431083f8932f 0x874110818887f3) (w 0x11142508c12843b 0x17ec33b422187e6 0x32ee1b084b70a32 0x2c1a148c9a70521))) (q (q (w 0xb4a4b7c61912de 0x9f452149a784e6 0x32f631a8a7c9487 0x23e0e7808f03a1) (w 0xa5a65fc27b067d 0x382660c27b0362 0x17a42b240e1827e 0x9dc3bd413f95be)) (q (w 0x1a9c4864187830e 0x15f454d45e98d22 0x13b4296850495bf 0x331623181069987) (w 0x108c21080c10679 0x214c34e88d8998f 0x332e1a889469993 0x2172381c7030e51)))))) (q (q (q (q (q (w 0x17a62f488630d1a 0x333642e869910c1 0x3334353869d1215 0x214c11e87fa999b) (w 0x242c342890c999f 0x334e17389b099a3 0x269a5cbcb970505 0x2dc4a44cd58c9a)) (q (w 0x335e2be89e29293 0x19e266cc63515ed 0x3822e5c2f50b96 0x16144f140e1814a) (w 0x33760d7829699b7 0x298a50dc27b1435 0x123426f4a6384f6 0x9d43bd4cdf82ba))) (q (q (w 0xe414b4ce184ee 0x309c2124ce3806e 0x33961ec8cde984f 0x76e2dd81db0ac9) (w 0x51614b81450525 0x249a01ac03503a1 0x278a673c347069a 0x13b45304ce9924a)) (q (w 0xf6c26e4a618a62 0xf6c0b584de99d7 0xfec06d844299db 0xd6047803499df) (w 0xd74213408f8352 0x298e0078a6299e3 0xa0a298c53115e5 0x1492579c9831772)))) (q (q (q (w 0x2dc5164bb98356 0x14dc2e08cba99e7 0x6b4187829299eb 0x2a9c03d430f84f2) (w 0xec1b44cf78612 0x25ee671897a86d3 0x305625b84b31829 0xa4a67cc62901c1)) (q (w 0x10d267dc30104f2 0x14dc1b08c47988e 0x235c1f988e499fb 0x4fe2f5813e99ff) (w 0x232c00980110ead 0x340e2cb850c9a03 0x702682c1eb05a9 0x2d4a683c5390486))) (q (q (w 0x1c7638e872906c6 0x1c725a9c185036d 0x1c761f583ed0d8e 0xdaa421cb171085) (w 0x9cc5ee436b8076 0x2b264618ac897bb 0x2e62567c835159d 0x16845cf4b998b3a)) (q (w 0x34262d1850a973f 0x290a677c62919dd 0x2e7c2d44a438c52 0x2d9e31f8b668b53) (w 0x29d251bc629146d 0x9ac0ec4a7585d2 0x2ff631c8bfc83b3 0x29fa52bc52d14ad))))) (q (q (q (q (w 0x345314a7f85c6 0x4f6671813c94c7 0x2202dc1b900b5 0xce46074009805e) (w 0x30ae0078c2a981f 0x329a637c63f18dd 0xf0c60a4ca7866a 0x2bbe1e18aee982b)) (q (w 0x2a5a322c6451725 0xbc3614a978786 0x12c61e184b08d87 0x339a5c9c3c518d1) (w 0x15445824c69866a 0xb0e2a282c2960b 0x4fa652c4fd1949 0x2e1c5b2413f877e))) (q (q (w 0x254e123895296cb 0x149a3a7cb610e9d 0x149a673c3c9079a 0x2b3a685c0390076) (w 0x3436329864f0ca2 0x30aa004c3390011 0xcdc60a4339801a 0x30262a18c08982b)) (q (w 0x2e8a615c3bf18a5 0x174c2b64ba384e2 0x2e82629c1eb0b36 0x2a1a2cdc5ad0b36) (w 0x2b453c45ad84fe 0xa8c30e8c60950f 0x162423c89809743 0x18d465b89e30cc6)))) (q (q (q (w 0x1624244866698c3 0x3446299892c9a1f 0x1ba636f86e901a1 0x2aaa689c4751535) (w 0x19c3a845698ad2 0x19ec10c86769557 0x345e43a82889a2b 0x32d268cc485081d)) (q (w 0x34762a38d1b8692 0x32d2559c0891565 0x25b45cb4be797ce 0x9141188aee972f) (w 0x2ba60588ae89a3f 0x2a72690c0b917bd 0x129458c4a9d84e6 0x9cc1424d23893a))) (q (q (w 0x23c434989089a4b 0x1a3c40e4d279222 0x1a3c42b4d299052 0x26541444d2b90c6) (w 0xbd436180e6932b 0x152c4504d2d8642 0x154444e4d2f91f2 0x1f92697cd2f0a8a)) (q (w 0x14b63f187e70a5a 0x34c629985451201 0x34c447b853911f1 0x16cc009452d8a5a) (w 0x16d42d080129a63 0x34c62cf8d309a67 0x23ec484857d121d 0x16b60d585ac9a6b))))))) (q (q (q (q (q (q (w 0x71235cc6b90d95 0x25643f346cb8092 0x242269bc7ed0fca 0xda255ac7e7156a) (w 0xab44c14d3992d2 0x34f617486609a77 0x9cc14480c10e7d 0x34fe17589e28e7f)) (q (w 0xc6a6a0c48d0ccd 0xa7c1414d438cda 0x351e14f89629a8b 0x8ec4c04d49902e) (w 0x2b3c1ad88169a97 0x278c33088cb0c76 0xf2c1c383cd05ce 0x1f6a6a6c38f0722))) (q (q (w 0xab44c84d499a92 0x354614f89909a9f 0x232a6a9c629129d 0x18ec31a8acf06b6) (w 0xe441e58387079a 0x2be440b4d55871e 0x35665c488169aaf 0x148a6adcd55102d)) (q (w 0x21426aec8bb0c4e 0x1fe44638d591a9a 0x22fc1c785a71732 0x28cc6734b998ade) (w 0x64c11a89eb1176 0x22dc2a4856f0ff2 0x18d469e4a3390a2 0x356c69e4ce78ade)))) (q (q (q (w 0x28cc5cf859b10a2 0x2e642b788bf071e 0x35646ab88c31a92 0x28ce1a485088b37) (w 0x12dc4e28c7d09b5 0x2e66224894e938b 0x2a3a63ec2a10515 0x35262428d3d8692)) (q (w 0xb526a6c16b0d91 0x1dfc03b806f1096 0xf2c2228d529ab3 0x30c2534d538792) (w 0xe3c1c382a1050a 0x18a451244a784e2 0x356e17287f8944b 0x129c3354d5f90a2))) (q (q (w 0x22fc34f864d102e 0x280c53c44a78b36 0xb4c2cd80770cd6 0xa22501c64d04f2) (w 0x280c40b4d61813e 0x1edc0b4832905da 0x22cc4288227094e 0xf342fc86a10d3e)) (q (w 0x129e2cd88bf078e 0x89c2538b951069 0x1a8434388cb10a2 0x22fc1e383cd0bf2) (w 0xa8414144a78b36 0x205c5cac2711407 0x129c17488c69ac7 0x255445f86ab10a2))))) (q (q (q (q (w 0x21446b187b7044e 0xf1c1e685f90d56 0xcaa355c59b117e 0x1fe4113816905ce) (w 0x12341758a889acb 0x214434a88cb1acf 0x1edc46387f91aca 0xafc48a4d659166)) (q (w 0x2b3c686835b0d06 0x2b7459a82ed05ba 0x98412e88510d62 0xe441e58387079a) (w 0x1edc4638227071e 0x17e43558d651166 0xf341e3859b117e 0x129e57c8d63094e))) (q (q (w 0x205a21bc0c7086d 0x6140da44a7894e 0x166e2788182836b 0x19aa355c9911085) (w 0x17f45a148bf8c9a 0x359608c8a4a9ac7 0x191c6b4c6230d05 0x1ad46b5c3cb079a)) (q (w 0xc7425385e305da 0x58c1944d6d9aae 0x129c12188b31ada 0x129c1218b909167) (w 0xf2c5514b91906a 0x35944554d6d8792 0x13ac45784750942 0x52c1e383cb1ada)))) (q (q (q (w 0x359623a8d64878f 0x2dd445b8a571ab9 0x22ac45788951aca 0x357c1e384510896) (w 0xc741e48acd064a 0x193445984a70486 0xf341e5835b1196 0x18fc1d08ab8878f)) (q (w 0x11043db48958c7a 0x205c2538b91078e 0xa8444643c7918e 0x43400780a503da) (w 0xbb40dc807900ee 0xe3c1c382f3159e 0xb4416987b70722 0xbcc567864d04f2))) (q (q (w 0xe1c1768d6b1196 0x2ed455cc391071e 0x1cfa5c8c4a7102e 0x17bc2e088bb18ae) (w 0x354c33580e10ade 0x35ac46584a70942 0x1cfe326827905a6 0x2d5c05685631a59)) (q (w 0x15bc45b82891a42 0x21a41de866b16ea 0xe1c1798acf0c9a 0x129c2a78391071e) (w 0x292a1decd571186 0xef61de8475016e 0xef44578cef1095 0xf2403b806f0796)))))) (q (q (q (q (q (w 0x1cfc45582d10efe 0x2ae407182790c9a 0x35ac46582f3159e 0xbb41c8838f070e) (w 0x230c2a782431166 0x2e446ad84a71aae 0xef64638817078e 0xf1e1498cf90521)) (q (w 0xef439fcb8910a1 0x47c08c84da877b 0x22be157893690d3 0x205a459c2af0505) (w 0x56c19443bd877a 0x1dc037884a918f 0xba45da477f8efe 0x2dc2498cb89097))) (q (q (w 0x27c53c4ab9877a 0xe3c03b810d1723 0x170458388ba99f3 0xf241c8856f0bde) (w 0x153c46586090bc6 0xf266ab88c3094e 0x33e408880a71ac1 0xa2a03bc38f00ee)) (q (w 0x29e456740a7855e 0x160c24a86668223 0xbb463c88509177 0x2b3c14082d310fa) (w 0x278c319863b1196 0xe3c1c883870cc2 0x230e1de84a700ee 0xa041698d0d0d5d)))) (q (q (q (w 0x19642f183870582 0xc94176831d00ee 0xef46ab84a70486 0x33e40f8820699f3) (w 0x1bc1c8831d04d2 0x3c0dc85e300f2 0x230c2c287f90ade 0x82267cc3bd094e)) (q (w 0x7c4037838700b2 0x15bc00780790722 0x129c46185850ff2 0x124c45541f1877a) (w 0x232c54482890182 0x21440f8828110fa 0x7c61de807719f2 0x3043db8ab91155))) (q (q (w 0x197414487b7817a 0x7c613b81f1077a 0x15bc2be8a21116d 0x2b406087b71156) (w 0xef425381f1169a 0xbcc6b488ca83e3 0xc9417689a7106a 0x90c03b83cb079a)) (q (w 0xf2e2538b8910a2 0x2b3c3fc82731ab1 0x21441e582dd05ce 0xe3c1c883871712) (w 0x1de0f88077077a 0x1fe43bf83c9040d 0xb741738acf1a1a 0xef41c78391070e))))) (q (q (q (q (w 0x9a4121807703e2 0x129c2f18079063a 0x22da037c06f0372 0x19842b7857d0a1a) (w 0xef403784a71aaa 0x199a037c8170e7e 0xd8421840778b06 0x1bc6a287da80f3)) (q (w 0x28e2037c81704e2 0xdbc28c41f18afa 0x66c063829084d3 0xe3e59e843a870f) (w 0x29721c8c3df1735 0xaac4dd43bd82d2 0xf2613c82968557 0x13721e5c6e701a1))) (q (q (w 0x314a1e6c4db073e 0x129456444a78caa 0xe64166473f893a 0x11a603784690022) (w 0xc0a03dc06f00f5 0x1bc09e430380de 0x94e0378252827b 0x2a423bfc06f1379)) (q (w 0x1bc18447b780de 0x94603782508613 0x2222009c06f0025 0x1bc00847db80de) (w 0x95e03782568023 0x33da3fcc06f13e5 0x1bc12a481780de 0x20d60378d3084ab)))) (q (q (q (w 0x2682428c06f1a65 0xa043c5406f80de 0x222625288108503 0x22ae46d868511b1) (w 0x23ca45bc0e105a5 0x244a461c6850d1e 0xa42461c8c31492 0x26860cd88cb85da)) (q (w 0x1a4447a49bb818e 0x2b407349bd8d52 0x288609b80ea93e7 0xa424dec9bd1a55) (w 0x10fa524c0370072 0x228201dc0370076 0x1852548c5530a9e 0x4c3a04ab984f2))) (q (q (w 0x2ae63298ab89737 0x25ea629c2430655 0x1a4c485497b8362 0x9e44e14cf78d12) (w 0x33e605680e89387 0x34ae1ac85b30a1d 0x34b600880130ee5 0xe6400880130679)) (q (w 0xf8c26c4d3186b2 0x44009878a9a67 0x18543838c4c9aa7 0x1c1e25083f3088a) (w 0x355600880130ee9 0x185265fc27d197d 0x12746804d5787f6 0x34c42884d59894a)))))))) (q (q (q (q (q (q (q (w 0x6bc65f85289ab7 0x15342a0889c9abb 0xc4413c829a9abf 0x23e42a388a09ac3) (w 0x12946a94d659abe 0x35a66ae86149aa7 0x2b226b5c59d0a25 0x6bc01a4d6d8b42)) (q (w 0x11a625184689adf 0x1a0a6b8c55717c9 0x6a40e84d7389a6 0x338c3db877e83a3) (w 0x35d60d885288f6f 0x74a6bbc49f1591 0x443d841d384ae 0x16942cb8ac884af))) (q (q (w 0x35e606c89be8b2f 0x5b60b8816d00f5 0x282212ac1af04a9 0x167c2894a098552) (w 0x35f623a84da9af7 0x129412bc01304ad 0x360606082cc9aff 0x24c24bdc00f12f5)) (q (w 0x1c8433b4d8385e6 0x17d428647219a2a 0x323e31a8c8e9b0b 0x235a6c3c0bd0f05) (w 0x55c26d4d89926e 0xd2454a8a269b17 0x33063138cc09b1b 0x363e33585ab0d69)))) (q (q (q (w 0xca21dbc3b706b9 0x364636e8b23045e 0x1e126c9c2e91511 0x365601780331516) (w 0x307a57ac3c115e9 0x155c2824d9785ee 0x57c36e4d9989de 0x9045914d9b829e)) (q (w 0x5860b08cea9b3b 0x13bc17786fb03c1 0x78630382c70596 0x1ca40a7815f0d91) (w 0xba46408c9b14a6 0x33ae05e877a8df7 0x86c0db4d9f98fa 0xb420dbc29b05a2))) (q (q (w 0x2c8a6d0c29b030a 0x8d45264da38dce 0x36840db4da585ca 0x19ac2d186b4836f) (w 0x2d4e10d8b529b43 0x146a6d3c6370b21 0x219a337c5fb0cde 0xd841bb48678682)) (q (w 0x36ae21988389b53 0x180433d89a10a39 0x1dd24d0c4310bfa 0xaa463e8983017a) (w 0x9c415482869b5b 0x1bcc0d14daf8186 0x1d2c2e74db18d7a 0x184c65f8a369b67))))) (q (q (q (q (w 0x2dbe2598b6e997f 0x10220dbc279036d 0xb9452949d793ae 0x3dc046813c9b6b) (w 0x23631480d901f2 0xcaa07cc4ed1a21 0x2e746cd83271b3a 0xffe23783fe827b)) (q (w 0x2222688c1370865 0xba45fa4889893a 0x2c061218b0097eb 0x14ec1b084371341) (w 0x26866b18432886f 0x358e13882a90505 0x366e28d85fb1685 0x1b6a6cec9830ee5))) (q (q (w 0x325664d8663192a 0x26a26dbca791015 0xbcc4054db98692 0x36f61a885069b77) (w 0x2582670cce10511 0xeac2844dbf84e6 0x228a6e0c34f1526 0x370e44f89030a7e)) (q (w 0x318260ecd251839 0x55c6a64c6198f6 0x8d417283249a9b 0x371e5ca881c9b8b) (w 0x3726120815f0651 0x354a6e5cc0d1055 0x1d1c2c94d53893a 0x37365bf804a8e8f)))) (q (q (q (w 0x210a6dec1951b79 0x29e441b4dcf94f2 0x81c0f3877c9ba3 0x16ac1398289017a) (w 0x202c3f78823044e 0x24c46e28acd0652 0x374e0b18bf5104e 0xa246eac0bd0ef9)) (q (w 0x36d43f78dd7955a 0xbb46dd864d04e6 0x20645fa88271ba6 0x92a6e9cb9502c6) (w 0x2240338c2b0e02 0x2e546e987cc8e03 0xa2a615cb95101a 0xadc3184dd3856e))) (q (q (w 0x26446dd4dd98c32 0x37760a0810c9bb7 0x19e26efc2e9064d 0x366a6f0cb931892) (w 0x2e544064d9b8b82 0x30ac0618bba9bc7 0xb743f84c2b972a 0x58c6ef47f1900e)) (q (w 0x258613f8960900f 0x208a6f2c0c31ba5 0x377416a4de78d32 0x18d45af4de985a2) (w 0x1d9c6124b5f9116 0x29fc6e54deb8186 0x31de25b8c769b97 0x20726f6c9911075)))))) (q (q (q (q (q (w 0xc9a615cb951856 0x37c60b18def85ca 0x9cc4c18dd50509 0xacc5794dd58566) (w 0x37d65ca8c2b1be7 0x37de1e283c30cf9 0x361e4c18d870515 0x37e64c189990ef5)) (q (w 0xacc4c189990eed 0xca404484de9bf7 0x8443804dfd82d6 0x362a380c32909be) (w 0x151c6c64d8b8976 0x37e61598df89b1b 0x150c2c083d91581 0x361e1598d869583))) (q (q (w 0xb5410e81410635 0x313210ec1e7155a 0x33d44094dff86ba 0x380641088231036) (w 0x380e15e80c30515 0x282c103825b00b1 0x278212dc5a103d6 0x170462a4a0b8a8e)) (q (w 0x381628688ea98ab 0x37d4703cb951051 0x260c4cc87569beb 0x19e2705c2b71c13) (w 0x189c38f47018e02 0x38362da866a8e3f 0x26045c984ef0ac9 0x2420445659892)))) (q (q (q (w 0x12ec5a04e0f9b16 0x2d0662783291bc2 0x120e24183d509bd 0x38462d081eb040d) (w 0x12dc4ce83cd06a9 0x384e5b2800501a2 0x352a70ac47d179d 0x1b443984d4b9936)) (q (w 0x16fc1b883e3009a 0x103c26f80ed0106 0x385e10a851a8da3 0x1b2457787311a65) (w 0x386614f87a89a67 0x1ad270dc7a50516 0x29043d94e1d8bc6 0x37d457f8e1c9c3f))) (q (q (w 0x6e46fa817e95ff 0x388613882889c3b 0x2b420783431a11 0x1efc52287b29a13) (w 0x37d457f87c31256 0x36fa70ece1d015a 0xfa43dd8e238c52 0x3896056840907ce)) (q (w 0x1eca713cdf51c35 0x121c68487bf1b1a 0x38a66a387a89b1b 0x1f1470e8d8d1c4d) (w 0x37d457f87c30f7a 0x37d457f87c30d32 0x3b400e86d095ff 0x91c5a04d8d9336))))) (q (q (q (q (w 0x644a34b418652 0x1b9c06880eb01ce 0x290425b83df1646 0x313c26d84df15d2) (w 0x172270ec2f702d2 0x1cac39386d90c7a 0x2da22e4c3e30e5a 0xdc42e44b698dce)) (q (w 0x2dc4cd85bf01da 0x2edc6c584df1bfa 0x17260b48b6f1bee 0x137c2e483d51681) (w 0x5a45b78df7176e 0x17260b48b63090e 0x20c6d14b6f95fe 0x2dc07380ed01a2))) (q (q (w 0x13f426d84df096e 0x368e17b816915d2 0x2bfc0b48b6316de 0xb941954b6f890e) (w 0x9c414f82849bfb 0x38ae6a387e89c4f 0x2cb458b4e2d904a 0x38c611e83289c5f)) (q (w 0x1302719c1af06d5 0x19ec1178b6d0dfe 0xf2c59146ff8652 0x39c0ac86ff05ee) (w 0x351c40e43cb82b6 0xf2c71ac7e10dff 0x10245348a4b07d6 0x22c46c7847515d2)))) (q (q (q (w 0x20ec32680b70f12 0x351440e43cb965a 0xf2c3ff8db50fc2 0x56c596883b04e6) (w 0x207257fcb6f15fe 0x2dbc57f8e3795f2 0x1c066c5870095ff 0x137a5b7c8070f8d)) (q (w 0x17245b74e398742 0x1f1a2e4cdf515fe 0x18a44704b6f97ea 0x197a470c29b0c4e) (w 0x15dc32f4e3b8b12 0x5a45b18da29c7b 0x154c0e34da3890e 0x368c5b74e3f8092))) (q (q (w 0x17266fa8aff0b92 0x1c026d1c29f104d 0x19ec25983c3176e 0x9cc6d182828e03) (w 0x36c3ea4da3908a 0x390e14a8e419436 0x39161fd80db0879 0x1726336831d0b91)) (q (w 0x391e31582f30d55 0x103a374c02f0dd1 0x6fc56e4e4995ca 0x10040624e4b81da) (w 0x33541448e4d813e 0x9cc4c882a3104e 0x393e17982ed162e 0x39464c889631b75))))))) (q (q (q (q (q (q (w 0x363c3df81930f4d 0x1e9471284751b42 0x1ea4326829f0512 0x9cc18e8df50f8e) (w 0x6342438e0e9c4b 0x2c8c38a86e71c26 0xbd450f8a3115da 0x13f40b48ae105ee)) (q (w 0x383e14480ad02d2 0x38940b48b6304e6 0xc746fa8e4f1ca2 0x384e33685c917ea) (w 0x394e413829f0fd5 0x121c0b48e1d0da1 0x1f6400dc0ed0036 0x1b460b48b630b92))) (q (q (w 0x1b4414f88150035 0x2d8c7098289015a 0x39441398e2502d2 0x37d42e48bf51c9e) (w 0x1f3a00dc31d0cda 0x1da4138829f1c1e 0x394400d87ab1b76 0x19b418e8df505e6)) (q (w 0x2be4579401b8b92 0x19b46fa8e1e8da3 0x1f0c2438163063a 0x37d45fa87c70d32) (w 0x392a579c31d0cda 0xa24707c0ad02d2 0x2bcc00d85c904e6 0x387656c89049c27)))) (q (q (q (w 0xa8c70fcbf5104d 0x384c7174e258da2 0x120c5a04e1395e6 0x29a433d84b302d2) (w 0x1d7c24386990fce 0xa2405687d90fa6 0x384c5fa87eb04e6 0x1b44579801b056a)) (q (w 0x1efa241caf31c5e 0xfb468486c1031a 0x362c20487c31b22 0x121c6e48027159a) (w 0x1ebc3ad899b02c6 0x6e40bf80ad0f6a 0x2fd43e3801b0b92 0xc743368df50906))) (q (q (w 0x386c0568a688da3 0x58c2438df10e02 0xc743368df50eb6 0x5fa368c01b0da2) (w 0x19b46fa81b91c1e 0x6c24186d1063a 0x29a438044838b92 0x3352380c169090e)) (q (w 0x79404f806b0636 0x81c06283bb00b2 0xca2035cd470416 0x1c040b4893d03f2) (w 0x120c0b48b63016e 0x6e2e4801b0da2 0x38521ddc71509fd 0x2a245e68c9b091e))))) (q (q (q (q (w 0xbdc17a89c90ffe 0x2fd4479448391e6 0x6c336831d15fe 0x2fd41e588f289ff) (w 0x207457c87bd0797 0xc743368df50036 0x158c574899e8b93 0xa246d080ad08ea)) (q (w 0x64c0c5864d11d6 0x17243ff84830322 0xbd46fa87bd15f2 0x20ec139881d05ee) (w 0x19b418e801b05e6 0x261c5ec419189fe 0x13fe00d8e368907 0x13fc3de83cb0ffd))) (q (q (w 0xc743368df50036 0x1b6a0c8c1911b8a 0x354440e43cb82ca 0x6c0c88e3489ff) (w 0x6464c887aa8037 0x119623283ed020d 0x228a2e4c627149d 0x160466146d18a96)) (q (w 0x195454c47018326 0x267e133899b872e 0x14ec1b086750a3d 0x13cc4c049c9886e) (w 0x17bc28c83a107ba 0x170429b8c6f0be2 0x1a6c00d4a4f86c2 0xcdc19d85189533)))) (q (q (q (w 0x12fc62f8a4e95e7 0x253225fc2431886 0xb9c66d4a4f85d2 0x2d0611e8c3c95ff) (w 0x2a5a07ec04f01f9 0x32cc2064bd987a6 0x317e0d481ce987b 0x14c0cb80410051)) (q (w 0x10642587a88053 0x14e01680310389 0x2ea602180491751 0x90c68381c70342) (w 0x1cf42604c6f8a72 0xcd419d85029967 0x336e60088a49987 0xd922b0c0850ac1))) (q (q (w 0x6040e1436582a6 0x2e7436d86e102fa 0x2a6471241c3979a 0x341e24d82569533) (w 0x2e6a684caf9103d 0x1b0c2194b9b8022 0xf2e0a983ca8867 0x140c05880b9171d)) (q (w 0x2c61a48543196a 0x22922a1c9f90f7d 0x18a45034d9194ae 0x66c6c888e7140f) (w 0x1f1c13882a1157e 0x36465fa88fd1216 0x19e2707c57d12b1 0x170466b8e0f063e)))))) (q (q (q (q (q (w 0x14b440f88230c6a 0x36466c888270a2a 0x101a707c48f1c75 0x14045d583eb08ba) (w 0x2bdc5a182f718de 0x3246374e138742 0x1c9c5d586c10796 0xe84709863f0e46)) (q (w 0x17c42f781a1033e 0x17046908abf1672 0x231447e890b0486 0x135c3f5879d1116) (w 0x2fd428a852d0036 0x2e544134d919b22 0x2c02709cbf50f8e 0x322c0bf4b0185ba))) (q (q (w 0xbdc5d48bb50642 0x38c18e8af70b96 0x90c2f785f10742 0x31ba70ac5c10a72) (w 0xca42ca82f70402 0x6841e587430656 0x18fc28d87270d76 0xe8470a85fb0c7a)) (q (w 0x90c2e085f10bde 0x222c462890b0a72 0x384c5fa87eb0f3a 0x6c26b8d9109f6) (w 0xba466b43cb9532 0x1d0e5ca881e8b2b 0x1582595cb2b01d5 0x2f3459186f509f2)))) (q (q (q (w 0x153c12188c50f3a 0x31be17a8a99121e 0x2ba417c847f18d9 0x7040c686c10012) (w 0x39c063829b0336 0x2c8c17b82ed016e 0x6740218ae11672 0x90c2a782ed0642)) (q (w 0xc8427c819c9b23 0x209c139862718de 0x241417682f3108a 0x2a64487854f0486) (w 0x242c1218e13118e 0xf2e1e58bf50fd6 0x2b8a628c16518a1 0x208a58ecb6d163a))) (q (q (w 0xe1c4d04c6f9aa2 0xbb42fd86730a36 0x358c41343878b82 0x19ce1e58bf50f8e) (w 0x13d439c8c891715 0x146c6cd86df0db6 0xa4c03d819b00fa 0x239c3148aa7061e)) (q (w 0x1e7c462888b0f3a 0xc3e2e489050b82 0x10bc00e8a6b0a31 0x39c07682f90196) (w 0xfa40ad80b7133a 0xe1c33b84bd1343 0x24142e08535061e 0x209c72982730b92))))) (q (q (q (q (w 0xbcc17a82f7108a 0x6e400d84d705da 0x2a6448788c50f3a 0x56c05b80e6861f) (w 0x18a41e480c7070f 0x268447343c9853e 0x2114337819b0792 0x2bdc585867d0c7e)) (q (w 0x23143ce85c10a6a 0x19cc1878a99121e 0xf261e58bf51216 0x734145803d19f1) (w 0x22542f8403d844e 0x153470e86790bde 0x231444584d7114a 0x19bc56c867c8cdf))) (q (q (w 0xca40a989050036 0xa2a337ca99121e 0xf4337842b1636 0x6bc3138297018e) (w 0x9c414f83c9120a 0x242c339830f01c6 0x312201ec3cb17ea 0xf4413429785f2)) (q (w 0x15bc2f7403d97ea 0xf2613c8a02861f 0x4a214bc5fd052d 0x57c19541298752) (w 0x210c1e488248753 0xf2e1798a990f8a 0x33bc21d80dd1335 0x12fc12b836b0f76)))) (q (q (q (w 0x128c24d84e709c2 0xe843358c4907c2 0x17042f785f10ade 0xbb400d84d70a2a) (w 0x90c3d782790c9a 0xbdc17a86d90e56 0x119a21dc7b50eb6 0x103a233c3eb08fe)) (q (w 0x119c5c984910252 0x1ce414b8b8b0cee 0x12fe49481298dbe 0x19be3da87af0eb6) (w 0x11fc1b88b930be1 0x2b4525899d05f2 0x66c5bf804b02fe 0x10ac1f480e10536))) (q (q (w 0x3fc3d7875b0cde 0x1f0431387a50a9e 0x1bd40af843b0ac2 0xc7409e832b0d9e) (w 0xbd454c801b09ae 0x90c3da875b05ee 0x153c176827919aa 0xebc2f9413d8f4a)) (q (w 0x2e4c24885bf0246 0xa5c5c5867708ce 0xc3a1d7c6df0e72 0x11d423f866b1726) (w 0xdc06e807a8877 0x19be2518d0688cf 0x95c0bf810b0189 0x2a84337866b0b6a)))))))))) (q (q (q (q (q (w 0x335409e82e50f4e 0x2a6400d8401063a 0x12a09ec64d05da 0x2a4c545808506de) (w 0x2cc08d80cf0d82 0x2e5409e40858176 0x212067c3cb007a 0x1eaa042c6e70d9e)) (q (w 0x33e06782f3172a 0xbe4090802100ad 0x33a010c3e9133a 0x153c28b40cf9a8e) (w 0xdbe2a781c4827b 0xb4018875f0486 0xbe421d84088a2f 0x12fc2a783e9010a))) (q (q (w 0xbd400d84d70656 0x335407f824305ee 0x193440787cd04e6 0x2c8c17682f31016) (w 0x375a042c8150eca 0x21221dc64d04e6 0x1fbc1728db502be 0x1ea417687cd0876)) (q (w 0x202c6ea82f31016 0xbcc01e80cf0f52 0x16fc6f040858796 0x17cc12b85c508b6) (w 0x15bc2da85a10bde 0x1ed43d7875b0cd6 0x139c2708e44819f 0x126c33781eb1bd2)))) (q (q (q (w 0x292c3dd8629019e 0x1e9c08e8119029e 0x37246e283250652 0x9e4326801b0486) (w 0xf2e6a387a4819f 0x189c48140cf819e 0x12fe300840c8877 0x19ce248834f1879)) (q (w 0xf40428b95019d 0x1f142a787a4819f 0x33c6a38b95112b 0x86c0da40cf9532) (w 0x86e3138d74836b 0x35824cdc6231385 0x12846a949c38c46 0x2a9e0dc8dc29407))) (q (q (w 0x35e255cc6231571 0x18346ae4ad9854e 0x2bd60198af48c1b 0x25ea58dc2a11331) (w 0x189c12a497b84f6 0x1ede15487b684ab 0x76a0eec1b903b9 0x189c6b441db8c86)) (q (w 0xcee19d8b8e8c87 0x98a12dc38d04b5 0xb45d442638c46 0xa61a6802896ff) (w 0x352a5c7cdf71bc1 0x2ef46994ba985ce 0x2b663148ad8987b 0x1eda4bdc62712f5))))) (q (q (q (q (w 0x15d40ed47b78c46 0x28263138a0883b7 0x1c1a519c5471465 0xefc5bf47078c52) (w 0xa605a802896ff 0x1c725d4c22b1751 0x178c067471d87d2 0x21463c83ca819f)) (q (w 0x33c3d582db0bc6 0x361c3e240cf972a 0x19cc5c74c898fd2 0x16d42a0825708b6) (w 0x2dd433587bf0ade 0xa2470880ad0cde 0x1d6c3d787a704e6 0x322432680850036))) (q (q (w 0x19ce54c85e3007a 0x29e405e821d0ea9 0xc7410ec7cb04e6 0x8f4121864d0cda) (w 0x32264c985e3007a 0x90c11e814f0ce6 0xc9c11382470466 0x33c2f18085064a)) (q (w 0x341e0f38de899f3 0x34ce54c80cf1049 0xc740dc82bf1321 0xc6a6a5c0cf1532) (w 0x95c16a82d10212 0x19bc33585b50406 0x1e94339824f04b6 0xca40a7815f1a96)))) (q (q (w 0x21400d866d063a 0xb943d3864d019e 0x178c01e827319f2 0x150468d87b28407) (w 0x2dd433587bf0ade 0x29e470880ad0cde 0x193400d8203044e 0x33e417287a71a66)) (w 0x101c5e3007a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,3136320309993406652420),(8,128657491853459),(9,128657491853475),(10,131952268165232),(13,123153825833025),(16,5435901201037370804061388436307984),(20,454903697558937605),(21,10872832007),(26,101166412513432),(29,1108004270019068039),(30,1135039056016220225),(31,22542136057861),(32,6715299458700697673769),(35,4169428079253632917521),(37,9740205143287027277828),(38,9740205152083120300036),(40,14228750533),(41,57177826205703),(45,66498742336049359281422377),(51,14942214005766452543494),(53,2832539045185421941822098421772814459996405909),(55,869292046204256390),(58,1080969475564830879),(59,563012082002927676),(60,463922444504809545),(61,95668115996806),(66,72540235158825964208119832),(69,123314971882583162079371284),(70,65289927187904619238072468),(71,828762948092846232),(83,12953264276),(88,153825576474953506718171306422704174997510),(100,382823562593116179),(103,6752080350258483699736),(104,1252047977422446610),(111,609131789255712101706524459157),(112,117658147291287),(124,563006585048506409),(126,65288783422205408773832849),(136,1053962173263544378),(138,864785694038827049),(148,95043005391671121643456576301857273867022248727150598),(150,53332488216599),(152,69827175915551),(158,92367097831529),(159,1360499281025226840769628169463433708523732998),(162,9076626847213796245663),(163,508960090515644448),(172,22541666254865),(176,53332622778385),(182,869290396399902854),(186,123158188531864),(187,76776013998561125484421298),(189,35735805788168),(191,1116998271979683988),(195,105565130121280),(200,101165270777880),(206,40877614981350712323733611348555407368),(209,1324083581899038754),(210,1324114368627277863),(211,1324114368627269666),(218,100067035119783),(219,619044377066954497796020174998),(225,11601828991243265179531853938050192905417196109830),(232,828762948092846216),(233,596756921190862108112477814918),(236,3800295016303744548899),(237,4169446102449913290797),(238,66498742336049359281397801),(240,91300464917759903246775568175559845587993152691765254),(248,4612194981816908292169),(257,463035518559859526934636904472),(265,98531291685284252786163750),(269,127006882062499),(270,5152351067382506221353320573141032),(272,9335079445721561866444),(283,3837125451857222836232),(292,1582186420220897410657437207363590),(294,122105640140007374858846224),(296,58337570702943275355152518),(297,1085464828586475654),(298,69822587350213336656715910),(300,7121298991500185829529),(301,1139539910891774121),(305,5172633488774475981678352253993110),(307,128654404575399),(308,33249297426094276479590409),(311,1787960941326123026),(320,1008909132882002016),(328,855785096552431766),(331,21103989379940171804984614402153119750),(332,4685981958661636636710),(338,869295345141883030),(341,136903694672041),(353,4169419062158102487081),(358,9224480020230516654214),(359,7010605019007892512914),(363,1148520721598988442),(364,66498742336053757865033852),(367,138550947848237),(380,46734747738132),(381,571989590349651988),(382,193137991266184144307630505990),(385,869299743993495686),(386,138001259675772),(388,869299743725060230),(389,74355948497810652570968233),(391,1067415241476603952),(407,564532698138107373520033136656),(409,10872832067),(412,9076761955202013356184),(413,250093812170447533423001124868),(414,108312768168070),(415,13355991186),(416,116009349562502),(421,16107708528),(425,11953868503918762827780),(426,11953940561512800755716),(427,11953940565911115702276),(429,1148548761762881719),(430,15302492357),(431,4990044740971051716564142931869744),(433,179226167279687),(434,119686534126683053747281926),(435,179227241136199),(436,1753287),(437,1884359),(439,4464620998986635198472),(450,14942340130748496445506),(451,46733606461462),(452,112710814679174),(455,67103352950434535405985812),(456,62128917282833),(457,120407396073606),(458,129203489095814),(460,128657491853447),(466,490942942623146004),(468,35738154827793),(471,6378228128968148191288796535735924056515727929739047015153670),(475,15302434957),(477,8052374134403834237166280541282329),(478,4169401045560368406553),(483,57430765657770610398552216),(484,12550856857),(485,100615514816536),(486,53332622811168),(496,12396644407632368042000),(497,12396716465226405969936),(498,12396716473473078755344),(508,140202431144114),(510,137455464046739),(511,963886882651070610),(513,3837377677628765667349),(514,572025878663045180),(520,125908645748947),(537,15620193723154022133408868727414456324),(539,455617247499285297355916238921),(540,9408852906269715611846),(541,1117028509555818598),(544,508942496181854233),(562,10404346509174138716187),(563,968374536876777616),(564,42041906578236107189073669304379392162),(565,995415926722871430),(577,15033598048),(595,1085496718316232877),(596,138553499295956),(598,4169450606599229481008),(600,2150175607069896720337866078683142),(607,445906946349367316),(608,12913153249393756520478),(609,14462814860124271362078),(610,12913288357382577635358),(617,1008928926708973726),(618,1144037465621479582),(635,12953387048),(636,1134975278569955337),(638,6510207008),(639,123157853053024),(651,756671265435557895),(656,74356870862036485904154771),(662,1080990369708310633),(664,463926291855884326),(673,68914380091249301876342808),(686,549500184615862322),(688,88859885123836129285840904),(689,292756517445337105),(690,11601929385436524732351451853645749638099435126790),(692,1067482317055287474),(712,2271899778577775274351287710793772),(714,572025879736918081),(715,9150670558377631498360),(717,3726467505962992566307),(724,9335119983066211024940),(726,1040434329870999715),(735,46734680629268),(740,8523251547150365376681),(741,572024229798092847),(742,13503521126143666995246),(743,13503584177088541573166),(744,13503584176538450182190),(751,1080995317913796782),(752,1144046262788374702),(756,136897654292544),(770,140204712001632),(774,127005875396777),(801,1126026914529992873),(802,50033483800596),(813,8389492795),(823,9335106467319728242712),(832,16040960191),(853,12349014074),(860,9777071615334374490116),(861,14352044320389790793794),(862,14499438098204019703812),(863,139105066270805),(864,14647012050793696116740),(865,1764762774112797123438590556241924),(866,14794766178158820032578),(867,15089733908562725355524),(868,15089787958356128956422),(869,3837251556495415623705),(870,9777152703221035737092),(871,3252489),(872,1116958685332807721),(874,3219725),(875,3350797),(876,14351918195407746891782),(877,14462598659850004201478),(878,14610172612439680614406),(879,14794640053176776130566),(880,1769946542816641042),(881,149741523498488979248837703033949887004678),(883,3252503),(884,25994783020972103023345680),(885,2875671),(886,3219739),(890,3252519),(892,3350823),(893,2535494342074613157971242221117446),(895,15033770080),(896,508963389520060457),(897,11252991316006586122306),(898,62129386938416),(899,76473782476090278030008454),(903,10872832079),(905,139096677548128),(906,3252549),(909,3252551),(910,10323015092612445390802234088533407480576980598788),(911,130857387352233),(912,2576168110887181895000464695066690),(913,14610298737421724516418),(914,571992890763747369),(915,14499618272979467206722),(916,15053020595190753755202),(925,1139532766214004890),(927,9335169522662314254456),(928,10872832072),(929,15302074468),(930,94568872820780),(931,2515296122368746757360160516620332),(935,21103969166864883309640132546888278022),(938,92369849565224),(939,139648849559678),(940,125355198398564),(949,837765198806908986),(953,126454710026342),(954,117658617004118),(955,116559105376340),(957,105563989098560),(958,12215140498),(959,609123930057148854766536884358),(961,136350314676344),(965,123156175143008),(984,89070643593240),(987,9408663734191557648528),(1002,138549337931900),(1005,8043699254927503499411),(1016,9297996777242667491372),(1018,127006882062505),(1020,69822587350213885338714246),(1027,68725986828350),(1032,1053962173263904832),(1035,532372554352735999789439778950),(1047,102265454215226),(1050,1067479020399337635),(1057,12483231802),(1061,563012080190693401),(1064,1139541012483776675),(1075,8117526748223207784582),(1076,53332622680085),(1077,65894279507321682803384404),(1078,986391133604241542),(1080,135802438246554),(1082,990909029164671124),(1084,549497985189953586),(1086,1148524020402372762),(1088,140200283398314),(1090,8191327264458147020934),(1092,9335106465120168443968),(1094,470473738999737561901631340694),(1096,21104029971996478267050501359605760006),(1098,9150341748867803717656),(1103,126455112474729),(1109,1121512863904530516),(1111,117110941827225),(1113,12953469081),(1115,75565759788164616591442071),(1117,68727060668476),(1119,139104060407995),(1121,136897654390880),(1123,35738289045529),(1125,828762947891413055),(1136,57430728741757866698653782),(1162,2023608),(1163,1080989267109290089),(1164,1080990366620917865),(1165,53332421566496),(1166,62128917159968),(1167,454914145604223049),(1168,2271823009066154195719340926566406),(1169,68726725025851),(1170,1876077),(1171,2150158270771006118228631549427716),(1172,1458197),(1173,16980517093),(1174,4612154448320548675625),(1175,486445391383207977),(1176,53330676531259),(1177,105009870544956),(1178,828759099802067089),(1179,117110337847449),(1180,117110270738585),(1181,14295687321),(1182,436884902144081945),(1183,12349489173),(1184,16175112365),(1185,68725987065888),(1186,14295572633),(1187,193140408490553001469529890820),(1188,68725181661209),(1189,68725315903508),(1190,68727664713788),(1191,9076798002144061595846),(1192,1126035161471426738),(1193,170159960631519699615196763131395841441798),(1194,35738154827801),(1195,572010485164728352),(1196,4685981960860727042096),(1197,38387564223371075928989737),(1198,100065961246871),(1199,14295646361),(1200,1139545959749345443),(1201,1507511),(1202,53332622934081),(1203,53332622876737),(1204,136903627808952),(1205,14161477780),(1206,14295695507),(1207,9372067517708566831302),(1208,9076770979996407218326),(1209,1121531561441165465),(1210,136905708183705),(1211,15772459181),(1212,135803981725849),(1213,8523359633541422145688),(1214,16711606420),(1215,12950091770787864870978),(1216,2150158270771006118235229424582662),(1217,1507491),(1218,122610177499282),(1219,1335444),(1220,101715093749800),(1221,139105066459262),(1222,9297717482045074227220),(1223,954858789118541908),(1224,1532088),(1225,12550742169),(1226,139104060407956),(1227,12953264275),(1228,12349284499),(1229,1148520721666203798),(1230,47834460618772),(1231,470473738778327091771545469074),(1232,149741523498481552817859910327394908708870),(1233,69827377741886),(1234,7010591510957722460310),(1235,137451705688218),(1236,544992186539212836),(1237,9076626847213192241302),(1238,508942496047669273),(1239,68725651243067),(1240,572025878931275821),(1241,117109935120537),(1242,1040432130579177608),(1243,16980418733),(1244,1062952328209211555),(1245,828762940978290711),(1246,136897654161472),(1247,9076667381809868628118),(1248,436895897998401561),(1249,1148520721598955670),(1250,477900472245684997228256264279),(1251,9408708773487305965718),(1252,3732416491514145155935816598937638),(1253,9297996750854388424749),(1254,1126002723462176941),(1255,8412724196295184293984),(1256,7932955736791659724950),(1257,4685981960860727042128),(1258,68725651243059),(1259,609133602681357503401523060756),(1260,1139527261474259028),(1261,468414498119122961),(1262,51682885672982),(1263,139653010940059),(1264,499958389490360388),(1265,69827377856572),(1266,4169450606599229276177),(1267,4169450606599229415441),(1268,563000536660934676),(1269,544994935452770340),(1270,9408947495606859260073),(1271,990912329042010308),(1272,88515048620092),(1273,81915763957782),(1274,1108018015256764614),(1275,1139531116543770772),(1276,563017031214735420),(1277,756671264898981928),(1278,311984466277949301900057903110),(1279,12953542809),(1280,121506639339666),(1281,1139539363417989216),(1282,4612172464368527048740),(1283,7932928714643804045465),(1284,1040432130579177622),(1285,4464612024227000295492),(1286,554002134774620196),(1287,37782916828106975730958372),(1288,9371513465539636961300),(1289,328785314464317460),(1290,128655344099495),(1291,508942496182001709),(1292,3837138964855463813125),(1293,9076653869361651851427),(1294,16980418765),(1295,328785314934104084),(1296,283744370790965256),(1297,436889298781020180),(1298,7932955736791659724953),(1299,454914145604149268),(1300,454911396825079828),(1301,3837377677627759034388),(1302,454916894383218708),(1303,1121531561575383193),(1304,436884899660742676),(1305,4464598510128509558820),(1306,4169419070954866581540),(1307,7969961829224420925593),(1308,486445391383535689),(1309,35738289143833),(1310,35738289135641),(1311,125908645748885),(1312,508960090381426720),(1313,968375087236694163),(1314,3726625148992582090772),(1315,4169432588350818648072),(1316,104465954168967),(1317,50583374045204),(1318,53330676514864),(1319,68727664713793),(1320,12433456811741953523718),(1321,292766964148150304),(1322,572019281996062790),(1323,4685981958111746515017),(1324,62128917061677),(1325,16711688370),(1326,508942496047669280),(1327,53332488618009),(1328,463926292795432998),(1329,74356833941526190025367704),(1330,9076766473646993752159),(1331,8449117752996987011141),(1332,67626139820052),(1333,255045572327589054522597621764),(1334,454910297112125460),(1335,972894630655230105),(1336,1728660),(1337,68725651284027),(1338,563003284097548308),(1339,106115288596520),(1340,1532052),(1341,12953395348),(1342,68727664812092),(1343,8389402683),(1344,74961665948361059875356820),(1345,136904701575352),(1346,53332421566534),(1347,1531925),(1348,69827377725500),(1349,47834460635158),(1350,67626139820100),(1351,563000536661000252),(1352,131949516365865),(1353,50583374045252),(1354,31435797966661147397750805),(1355,2576128491667288936085706539925510),(1356,136897721180225),(1357,69827377856604),(1358,1126029112211103917),(1359,35735805804564),(1360,1058450378587562157),(1361,8191327264457341984921),(1362,855784546460819582),(1363,136354877743145),(1364,1058443780578132131),(1365,13540261456164526620678),(1366,1126004372998037667),(1367,563017030879158357),(1368,9408965512754617630815),(1369,468418894219214865),(1370,9150666049826107293801),(1371,3726625148994528288776),(1372,140201826934967),(1373,1876180),(1374,495453140528439334),(1375,572019281996062758),(1376,4169419077551936512045),(1377,100058309795849),(1378,292766964148150297),(1379,1121528261026644032),(1380,1117021365079736440),(1381,7083986620201862242329),(1382,508942496181854240),(1383,1053962173263855674),(1384,1507475),(1385,102261628313658),(1386,137455463973027),(1387,1067415241073754160),(1388,968380035307593881),(1389,1116958685869711401),(1390,436884902143983641),(1391,572025879736918108),(1392,382828510462550021),(1393,17614096571487847502423012084151386128),(1394,1507349),(1395,9335119974268373672000),(1396,50583239335955),(1397,283744370790965268),(1398,436871705521192977),(1399,2576128492272046993798200480104454),(1400,9224362949183414984863),(1401,60480119693379),(1402,3763460089245669244944),(1403,572024230469492798),(1404,2039991),(1405,684609272277508120),(1406,16711606450),(1407,572025879736623149),(1408,4686036006802416951337),(1409,1116985076766376001),(1410,4169419077551936348201),(1411,9372054006909886062790),(1412,7083837977222755590164),(1413,572019281995767867),(1414,116559172534421),(1415,16711876791),(1416,864783497633628281),(1417,53332018872345),(1418,16711680064),(1419,16711630906),(1420,128657491853494),(1421,12282175635),(1422,17614197983535865760860709009420877840),(1423,18611139252880031170941630281695674372),(1424,2271892346101135253292025345753104),(1425,119688341966159519812812806),(1426,1677885447),(1427,16712130686),(1428,1080992568060772464),(1429,609123930057148783290159931400),(1430,69823350923289),(1431,139103993372892),(1432,74357719596867471739789348),(1433,8449171795641484419092),(1434,436884902009765913),(1435,12953510066),(1436,4685981960310971211824),(1437,53332421550100),(1438,83015275585556),(1439,7971266780119782930207345771823140),(1440,4169459613798752591917),(1441,572024230469492830),(1442,4169401045560368373785),(1443,16913473660),(1444,1053962173263708200),(1445,119687825596956837415600194),(1446,1212563),(1447,11275272232),(1448,756688310215057473),(1449,126455314186407),(1450,12953510036),(1451,486445941138989091),(1452,17046863998),(1453,69826572148783),(1454,69825498406943),(1455,138546988474418),(1456,8523825231),(1457,2147688455),(1458,136127071398036826470888273034426607255556),(1459,572010485097603098),(1460,119989060580864306060607496),(1461,427859558866821140),(1462,427877700808679444),(1463,9297843630117667479576),(1464,3837251552646923583513),(1465,14462679751585358856222),(1466,1139548160047939757),(1467,139096677548096),(1468,1139516267297636416),(1469,292766965087723561),(1470,53330676506672),(1471,237708971094752496350132379657),(1472,436883800551792660),(1473,139095737892943),(1474,292766965087592473),(1475,5704802324),(1476,1581239),(1477,105784551419031454325391380),(1478,1116998271979683861),(1479,21103786568222931218296436754846187526),(1480,12550627475),(1481,2576145827663652890332513010057222),(1482,1499289),(1483,14295695542),(1484,9076798001594171441305),(1485,128657491853384),(1486,571992890830872617),(1487,1139541012483776624),(1488,136904298651801),(1489,179),(1490,68725181521979),(1491,954829648503144489),(1492,20771013044145257318815120054573842438),(1493,1260140483612286810789112826616193675690033156),(1494,508942495980527641),(1495,76169189383025538523013145),(1496,62129655578703),(1497,138551418626172),(1498,508942496047636505),(1499,6174711875),(1500,1108016365720379555),(1501,1491092),(1502,6510313551),(1503,563017031214604365),(1504,8389304379),(1505,572024230469525566),(1506,3837251568591855493145),(1507,572024230267854907),(1508,1026889991790035040),(1509,292766964349345809),(1510,292766963879583761),(1511,554629177676250378731163729936),(1512,328785314866995220),(1513,50583642480708),(1514,864746659497156672),(1515,15033966688),(1516,172882219891447854267765631997889447329798),(1517,16174817376),(1518,1466426),(1519,3837377677625946963973),(1520,3578961117263801163801),(1521,486447590608248900),(1522,277332120402588647808542720049),(1523,6715101288771416137748),(1524,499956736397221924),(1525,481942341511651369),(1526,837701419279785993),(1527,4612235519711112863829),(1528,563003285440004155),(1529,125352446599209),(1530,69827377668161),(1531,563003285440045115),(1532,16644464760),(1533,563017031214399533),(1534,68725584339004),(1535,328798509677617172),(1536,382846104863318041),(1537,3984965149814021595204),(1538,563012082606809147),(1539,4612172464368527114300),(1540,4612194980717128228937),(1541,77078097811945552831226054),(1542,14295720089),(1543,262469585527588075253608267780),(1544,1107986124788408470),(1545,8412706208291128754380),(1546,38387305919409498479984711),(1547,1025940459859831897639683445871024984561860612),(1548,215510050996295),(1549,16711639209),(1550,828743703685767229),(1551,436884902144081951),(1552,138550948839547),(1553,1108018015256764582),(1554,972894629849628806),(1555,1026939476592181396),(1556,1148557009912217778),(1557,1008911880922800255),(1558,3578997148809330630676),(1559,508960090381426753),(1560,508960089911664705),(1561,959368986084155450),(1562,1876053),(1563,572010485164728400),(1564,508960090381090833),(1565,56219220062686855853195312),(1566,1416249784221313715604778705854924835998793734),(1567,4169459609948582707241),(1568,4058752127208774099017),(1569,463922444504834121),(1570,69826371108955),(1571,4058752127208035762198),(1572,2576170576490284032236265043787782),(1573,172882219830605574496700169146098136514566),(1574,990910679707459780),(1575,572019279445483552),(1576,508942496181723153),(1577,508942496047636512),(1578,4685981958661636407358),(1579,1040435979809480854),(1580,562985691710357549),(1581,68726725304412),(1582,4169428079254102941704),(1583,828762948562657443),(1584,1416267478073626072373962707948508976198696966),(1585,752161617890566214),(1586,68725987065881),(1587,4685981960860659884105),(1588,2150185509078721673959301611405318),(1589,68727060914236),(1590,21103644591356310488466182758950109190),(1591,131953946075248),(1592,136904298897591),(1593,171519594474287088917853276868329018032134),(1594,4612172464368527310916),(1595,4685981954812607651913),(1596,508942496182009897),(1597,436884902009708561),(1598,12282175636),(1599,980486294547367123758996799548),(1600,8389353532),(1601,68725987041340),(1602,12953395221),(1603,119988322720105807885680644),(1604,463044586462800394275632193585),(1605,81915763957768),(1606,1393944954803470532306562123364968728857985028),(1607,69827377766465),(1608,563003286044188704),(1609,4612122919273994133529),(1610,170161456154991821848579477339871432015878),(1611,172881887523589297107181947861687311925254),(1612,9187316311155169304637),(1613,68726657876013),(1614,1121517267924459668),(1615,4169450606595940687881),(1616,508966138500227081),(1617,102262165545018),(1618,119687235224564391571881990),(1619,207996898847158477818741964804),(1620,69825498669136),(1621,53331683155989),(1622,968391031162069145),(1623,69825498669088),(1624,486445941139071012),(1625,15052975561944064507934),(1626,3984965149813551693844),(1627,68726658211900),(1628,563009333223923732),(1629,38387453524891685003911241),(1630,69827377766460),(1631,972895729294401689),(1632,1040432681274597526),(1633,59380608049219),(1634,10404391531424638001170),(1635,8117540287063797284998),(1636,1121512863769985088),(1637,16783227644741282626526855608829870089),(1638,136897520074816),(1639,7822284272946888998961),(1640,1121528257067319408),(1641,572025878931316781),(1642,139100973129882),(1643,572025879736918076),(1644,572025879736934462),(1645,9297717506237014548505),(1646,74357461130824696754151574),(1647,68725986951193),(1648,12886114368),(1649,1107986675685277831),(1650,563012082338439193),(1651,130300651741249),(1652,125902605230140),(1653,864780199165861952),(1654,436899746289295377),(1655,999917328065290387),(1656,8412706206641659936916),(1657,454916894383218713),(1658,4685981958111478079561),(1659,140202833051760),(1660,56521968048932127643238424),(1661,9076667381809868628134),(1662,4169459613248057319446),(1663,1117008714118381652),(1664,1144042962843959422),(1665,16175161573),(1666,9224430485583491866778),(1667,75565907348601459247964306),(1668,16711975012),(1669,15973802119),(1670,140204578537530),(1671,563005485268705340),(1672,423386199232077855),(1673,121504558719084),(1674,69827176415279),(1675,120960574849172),(1676,563003285440069652),(1677,3984965149813551734804),(1678,4464598510128509558804),(1679,21103786607843360405955800021114101766),(1680,3837377677625947004933),(1681,1139539363417989302),(1682,12550865044),(1683,1116961984874414176),(1684,136901412503648),(1685,125908377247917),(1686,1053968771273293926),(1687,131956697014313),(1688,1053968221517553861),(1689,4686013488805622325272),(1690,9298276037813899034733),(1691,628946083992408995423637078056),(1692,136903493476536),(1693,12953395363),(1694,4612140932572992053308),(1695,69827377856557),(1696,68726725287996),(1697,7084410011900531949695),(1698,12282380457),(1699,1499305),(1700,4612140935321771122748),(1701,463035518559859526934636863512),(1702,123616244075262640916799494),(1703,12953542825),(1704,12550856873),(1706,1053962173935091798),(1707,1126035161202704531),(1708,9372085528807870210174),(1709,128658230165717),(1711,125352446664809),(1713,12282306713),(1714,131956697145449),(1715,69827377766445),(1717,139103993372868),(1718,76473708743158827383627896),(1719,1040432681274646680),(1720,277332120513269112250800029745),(1721,5172633493308538213648956292317342),(1723,74962034905764931726647416),(1725,129207985799341),(1726,121502545199136),(1727,76473192162267170082062360),(1728,75566940483363176556175494),(1729,69825498456123),(1730,16175194341),(1731,136350784495736),(1732,9150413820758177284180),(1733,572010485164548127),(1734,277327888645634573858154684436),(1735,628950013739552857666486796461),(1736,12354458135183916812257543214399433183868190325413090529845254),(1737,69827377725505),(1738,14361993223),(1739,572010483352567839),(1740,499958389490360356),(1741,4685981958661636603942),(1742,126456186421350),(1743,864791744641966144),(1744,628950013739552860415534530752),(1745,138549807513658),(1746,53330676391977),(1747,20771682447852075387847992645631098924),(1748,3837386685926861209608),(1749,7896044184760928911382),(1750,963870936913879126),(1751,117110270664857),(1752,163421989308510949497330778116),(1753,14462814868921438257198),(1754,35737148137504),(1755,12215025722),(1756,4464575992130372706340),(1757,837769594772398143),(1758,3837377684775725506565),(1759,139104731414715),(1760,3837377678728411848740),(1762,35738289020969),(1763,15033639008),(1764,35738288988177),(1765,7859177750649753051200),(1766,5354813648654648176182131672875017),(1767,9933094970),(1768,116558165344314),(1769,16711360660),(1770,102816552394905),(1772,136904701575321),(1773,828762395517657151),(1774,119859586490514),(1775,68723839320096),(1777,12886155328),(1778,16711852185),(1779,139104932511856),(1780,9224353924389826543762),(1781,972894629849907353),(1782,123157651128378),(1783,35738289020960),(1784,53330676531245),(1785,12215197849),(1786,139653010686105),(1787,8523472958),(1788,105564458917952),(1789,116559575195732),(1790,35737349496864),(1791,8412706208291262996684),(1792,8855473100954839015521),(1793,136903493230745),(1794,129757405282400),(1795,17046904958),(1796,139650326012030),(1797,139654688088190),(1798,1139548159443837101),(1799,563017030409297997),(1802,2765521095472337307060643700161447110086172678),(1803,4058752127208773902383),(1804,101716168212504),(1807,1135007170179014721),(1808,1499284),(1809,1139528917319114935),(1811,12282306708),(1812,11342643224),(1813,136351723749416),(1814,16643981352),(1816,508942496181887008),(1817,109413689270439),(1819,16711942240),(1820,490945691871977504),(1822,563017030812082268),(1823,4464440855001540362265),(1824,5111776351606322749727233556013180),(1825,5111776351606322749727234160140412),(1827,1121497470808367167),(1828,101161244467268),(1830,85222352920661),(1833,138550881255464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc2b785410bdd 0x96c3378b750cd6 0x8cc2e28d4b0f4a 0x193400d87a70406) (w 0x33e417285e3007a 0x29a433d42039a66 0x21400d84d71716 0x1b2439e8a4b0bc6)) (q (w 0x53c2f180851bee 0x25fa127c1b90a2e 0xe8420684c1066a 0x17c42fe863d0c7e) (w 0x37dc33e86790bde 0x95c2e2824e84af 0x6c26b854f1496 0x93e0a785e3010a))) (q (q (w 0x19b432689930439 0xca408c811d049e 0x178c042803d063a 0x34cc67c82e5019e) (w 0x3224194815f0406 0x33c2f180850406 0x11fc2488b8e8233 0x90c6f987cc8407)) (q (w 0x1ea440582db064a 0x46406785e3010a 0x33e5ee8282810b 0x2c201ec5e30079) (w 0x2c62be891f091e 0x158a08ccc010109 0x38541d08c49016e 0x2bcc38285ef0be2)))) (q (q (q (w 0x90c0dc85c100a6 0x6c26b8a99010a 0x10c2029c2f505ee 0x158c17c8b1d15ea) (w 0x23dc59c8b8d07d2 0x14b402988b911c2 0x2a6412185e3063a 0x335407082f505ee)) (q (w 0xb445a9808501c6 0x6e401e82710c9a 0xc3a029c11905da 0x2a84402421d8486) (w 0x128c24d8dfd1592 0x14e40ad821d0cd6 0x21412189030b82 0x158a10ec03d0c9a))) (q (q (w 0x38541d08c491252 0x170457985ef0be2 0x135c54c82710372 0x1c1417a82f70036) (w 0x93e2a78243010a 0x102c17c83bb1645 0xfa45c682578ac6 0x3654382824f11c2)) (q (w 0x14c27d821d0a9e 0x38c18e80e10232 0x6c54c80850486 0x19341688b5319aa) (w 0x6e4176803d04e2 0x31c1c3808480a7 0xbb40298629036e 0x14e01e864d0372))))) (q (q (q (q (w 0x20fa070c0130599 0x14c4218769049e 0x2a41ff405385e6 0x9c420086150233) (w 0x335432680530c4e 0x228a10ec2ed007a 0x26c374424f9802 0x5645c38d9104ae)) (q (w 0x2dc5da8c01070e 0x6e428b82f505ee 0x153c12180850e0a 0x158437a83648137) (w 0x26c127419d833a 0x9c4042821d0856 0x26e02986271532 0x20cc2a78bed0339))) (q (q (w 0x189c04d88430ed2 0xbd417980530a2a 0x9c4042824305da 0x14c220808480a7) (w 0x26e5c68a1e80a7 0x14c0ceca991049 0xafc6ed88c6843b 0x90c029821d0c56)) (q (w 0x214071831d0372 0x67454c8e2b00a7 0x138427389d6833b 0x91c14b421d88ea) (w 0x26842b78b431a6e 0x14d423a847f0cd6 0x1f7c3f28a4b0b82 0x14c2f1866d0fb2)))) (q (q (q (w 0x2d8c627803d0c9a 0x21405b8b8702b6 0x2564410424f833a 0x178c2b78d471232) (w 0x35540f587fc84af 0x11d4251849b1496 0xcac17282570cd6 0x67405b815b0036)) (q (w 0x9cc17682d1010a 0xbdc127803d0c9a 0x351c40a86d884af 0x5c24880570da6) (w 0xc7c11e8121024a 0x3fc1278257048e 0xf417682f719aa 0x2dc0768b63189e))) (q (q (w 0x93a12bc08502b6 0xe1c02987df019a 0x10bc33e424f810a 0x208440d8c550b82) (w 0x93c6a385e31232 0x2140ce838704ae 0x19f45b68296849f 0xbb4628825795ee)) (q (w 0x1f9431485c1036e 0x193402987cd0fb2 0x56c5b18c4f007a 0xe1c06380b7170e) (w 0x274212dc24f010a 0xc7c0944297853e 0x313c00d84d7048e 0x2dc5c3815b16c6)))))) (q (q (q (q (q (w 0xeba094c2f7010a 0x170409485f10106 0xa5c40a89191042 0xbb417b8cd501fe) (w 0x6c26b803d0bc6 0x3b45b18c4f04e6 0x31c05b8b8702b6 0x10ac042819d070e)) (q (w 0x95a127c25b049e 0x31446a388210b82 0x313c12d824f1bee 0x2dc5c3815b16c6) (w 0x4646df424f810a 0x1f5a12bc4010233 0x1f8c2a08cb50692 0x96e3358b750ade))) (q (q (w 0xb943e58aa108d2 0x95c21581290656 0x1f643e68c570c4e 0x2dc127801b00a6) (w 0x6741c380c702b6 0x3fc3268273010a 0x95e01e82ed19aa 0x207c48b8c9f0ac9)) (q (w 0x255417287ef136e 0x8216ac8150bc6 0xc7c11e86db0daa 0x19ac2b782d5048e) (w 0x292c17c847508fe 0x3b45b18c4f07d2 0xbdc05b8b8702b6 0xb440eb8cd501fe)))) (q (q (q (w 0x351c40a864d04e6 0x2140ce82ed04ae 0x1144094021807a 0x1fbc4db8917075e) (w 0x84094832b05ca 0x3fc12b8d47102a 0x178c17682f719aa 0x313c01e801b09ae)) (q (w 0x2e1c0ad80ed16c6 0x86042819d016e 0x2dc06682031495 0x1f7c10e825a8253) (w 0x19343e687cb0c4e 0xa7c3138cdc83af 0x8762b78be68407 0xa2410e806b0cd5))) (q (q (w 0x1fbc4db881f122e 0x8f409481d70406 0x846288329044e 0x313c5b18b87018e) (w 0xc740ad80b7070e 0x38c2f1866d0802 0x674042801b00a6 0x93c01e864d04e6)) (q (w 0xf614f85c88043 0x1ae3e78d471015 0x2140298129965a 0x26437440218042) (w 0x1a7c48740538266 0x84484801b17ea 0x162428140859532 0x8434f89088267))))) (q (q (q (q (w 0x1be43a941d78036 0xcc018851c843b 0x264458587aa849f 0x255c3dd42578f86) (w 0x1ef40b1848d12d2 0x1ee43e282570d4a 0x2e8446b4257810a 0x19b418e8df50186)) (q (w 0x95c1388085050e 0x1acc2278a8284af 0x96e32c866d063a 0x96c3528c8f0f79) (w 0x2143dc87c50f82 0x2e846c4425784ae 0x30ac1388257010a 0x95e12b81b9063a))) (q (q (w 0x1eca12dc61d0875 0x2c3c22387bb19ea 0x1f0a16ac69b0f7a 0x1ec216ac2d50d32) (w 0xc6e142830f8182 0x1f044b4827112f6 0x1ee43e287c705aa 0x37d216ac08504ae)) (q (w 0xd96336831d1742 0xb5430e897511b1 0x30aa12bc08504ae 0x6e418e82570d36) (w 0x21416a8d8905aa 0xce418d425784e2 0x2c3c30e8271088e 0x2143dc87c50f4a)))) (q (q (q (w 0xd961b282d584ae 0xd9446b8daf0fd1 0x95e042825705aa 0x1ea216ac9410f7d) (w 0x37ec3ee436584ae 0x21412b8818875f 0x114c12b8dea8777 0x309a12bc3650776)) (q (w 0x30921ddc9b30c26 0xc746fa84510f36 0x95c46b80c30cda 0x1ea2042c365010a) (w 0x199a12bc2a3056e 0x21443354365924a 0x1036538842287ff 0x95c3e282a11049))) (q (q (w 0x195c0094085810a 0x10ee698842084af 0x2dd2234c2410751 0x2fc3c144c18c9a) (w 0x139e24c8d76817f 0x3aa296c58918d9 0x323c40e456182b6 0x19be06080148acb)) (q (w 0x208a339c0c10ee5 0x2be42b28cd70d4a 0xed40f382088acb 0x342417485648df3) (w 0x1ff64b687d48acb 0xde22b2c565168d 0x2d82428c033005a 0x2aec2b248c78c6a))))))) (q (q (q (q (q (q (w 0x245e17387ee91c3 0x2c6248ccc7111c1 0x2ab469586550cae 0xbb453c80c10efa) (w 0x208c57f8c790fde 0x2b143f7491f8f9a 0x247c4a087cd12b3 0x1594042891905d2)) (q (w 0x25044ac491f91c2 0x2564580882292b3 0x210c48c87cd05ba 0x24662b28085123e) (w 0x113c15a89150c61 0x1f5a227c8e11232 0x377a48ac5370a72 0x13cc28c491982b6))) (q (q (w 0x325a4acc557123f 0x137465d83d107b6 0x12dc1b0853f150a 0x25ee32b8d3092d3) (w 0x104428885670c2a 0x208430c85230a1a 0x2074139816912d2 0x204c40787651036)) (q (w 0xda417b82f50f9a 0x24f2208c447118e 0x10444bfc81d05d2 0x195c30a441195f2) (w 0xbcc49e881c9327 0x210a4d9c2dd1343 0x21420889d1965a 0x104622788e10aca)))) (q (q (q (w 0x2074410816912d1 0x204c40787651036 0x231c17b82f50f9a 0x361435948c792fe) (w 0xda446386190a46 0x1ace587866d063a 0x185432a86571ab5 0x1acc1f9861b04e6)) (q (w 0x210c58789b28d67 0x159404284110d66 0x1e2a208c44f11c2 0x169428546b38182) (w 0xaac51f897c8b4b 0x231e51f82868557 0x210c64c82ab1341 0x238422784111836))) (q (q (w 0xaae5a38565010a 0xf92208cbf5121d 0xdda227c6d90e56 0x10c41f783f118d2) (w 0x14640cf86750b8e 0xd84276854b14c2 0x1e6404280491182 0x246404243ef91ca)) (q (w 0x243c47d83ef0acb 0xde21f7c2ab1146 0x238617a82f7089e 0x23821bbc34706ed) (w 0xddc5e6832b0486 0x1e640ad854b0092 0xba404284d71182 0x25a65da808491c3))))) (q (q (q (q (w 0x10b427881c30c0d 0xbdc31a80cb0d86 0x9bc43c41c385ea 0x70c33b80030b9a) (w 0x1584065842f085a 0x2f3459180670ea2 0x18d44608799110e 0xbd417b80850582)) (q (w 0x56c04241c385d2 0x152c0e188e084df 0x25a404288e50092 0xfbc2b288fb05d2) (w 0x1fa415588a3121e 0x79c16741c38556 0x139c21f8cc701b6 0x300446b8cff088a))) (q (q (w 0x3e41b588051542 0x228c3cd80850a2a 0x243c13c86290856 0x300404242cf8556) (w 0xedc37c835c87df 0x129c2738c4d198e 0x9bc4848a53100a 0x235c67f844512d2)) (q (w 0xba4167890307de 0x1fa447d890f0f36 0x70c21582ab1146 0x243c042891905da) (w 0x70e15588250556 0xa1c060808f0f05 0x26e412e8d3484df 0x3044f187830ade)))) (q (q (q (w 0x104446b828905d2 0x23ec1398cd3100a 0x70e15581c3121e 0x243c04282dd1475) (w 0xaac0e1884305e6 0xbd417b8c608387 0x23043cc888705d2 0x70c47888070fd2)) (q (w 0x3544155890f11f6 0xb7449e8084859f 0x243c167884305e6 0x209415581c311e2) (w 0xb3e55d81c38556 0xfbe11a89550109 0x1e0c69582571559 0x95e53c80c11542))) (q (q (w 0xfba216c6550c29 0x95c402890f05d2 0xb3c15581c305da 0x1ca20e1c2ab0fd2) (w 0x243a12bc58f0af6 0x70e0e182ab0aca 0x210c1798a3d0109 0xa5a0e1c1c3059f)) (q (w 0x11e412b43ef818e 0xa7c138826e885f 0x104446b808501c6 0x1e0a0e1c2ab0386) (w 0x11746b8426f8182 0x10464f18a890756 0x70e15581c31049 0x6d471b85291c01)))))) (q (q (q (q (q (w 0xb4434d86990c5a 0xbb457c82731bb6 0x2062155c3690c9a 0x277c54c888507e6) (w 0x1d9c4ae869b0c5e 0x19b457c8cd51bb6 0xaae07182ab05da 0x210c15582b51c8d)) (q (w 0xaae04281c305e6 0x5a425b81471bcd 0x2be4409881b103a 0x2a6446a44e78d36) (w 0x159651e88428ac3 0x139e0e184e70109 0x183c324864b0875 0x15ee34d81c28877))) (q (q (w 0x841218add119d 0x25846c045618ac2 0xec139864d0512 0xee223861b07e6) (w 0x186c2b083f31b7d 0x110449888ee8ac3 0x70c2bd85611086 0x1a6404284e70556)) (q (w 0xec2b244418386 0xaac2738a990fba 0xee22080850386 0xaac0428c1b0ac9) (w 0x75c46b403b8076 0x7120ebc03b0386 0x295c48185270336 0x19ac0bb89090486)))) (q (q (q (w 0xda447282730d3e 0x1fa42a580850092 0x75c25088fb1146 0x70c326866d0076) (w 0x2e346164177859e 0x1fa445180e3063a 0x71647880850076 0x20920bbc03b02ee)) (q (w 0x5dc01d81d79a8e 0x8f40ad8dfc82ef 0x128426088050557 0x1a7c484819d11ae) (w 0xec0e18177010a 0x12dc6be8da0859f 0x193416788f102d2 0x239433681c3063a))) (q (q (w 0xb3e0bb803b010a 0x285a220c0e31605 0xb3c42184e785e6 0xec0e1869f1212) (w 0x142c20e843a8ac3 0x20142d88b75132a 0x67446b84a10ac2 0x5dc01d869f1212)) (q (w 0x360c47841778386 0xb3c421803b02ee 0x19ac32689d082ef 0x12842108221076a) (w 0x5dc2158cff088a 0x1a7c484802111ae 0x676042803b0386 0x131c39d895d1109))))) (q (q (q (q (w 0x2cbc21d8d310e0e 0x12842228421033a 0x242401088d719fe 0x1e6c04280e30d3e) (w 0x70c0bb842b0076 0xec0eb803b038a 0x2162c48bce8077 0x28920bbc23d0fcd)) (q (w 0x2dba0cec2710542 0x2e543dc41c3972a 0x387c40c41c38386 0x2dcc39041c38386) (w 0x1ee20e2cb610e4e 0x19b418e8df50036 0x75c34f87c283af 0x8865ca80210386))) (q (q (w 0x84110869f1045 0x20620e1c1c303ae 0x8863dc81d7972a 0x2c3d841c38386) (w 0x28e40fe8db8859f 0x28a408d8a92883b 0x11f45e9411b8692 0x142e4c888368877)) (q (w 0x1c9a2b0c2e90f8d 0xb9c4e545658ee2 0x34122bdc9410fe2 0x323428145cd8caa) (w 0x186e21d833b0a0e 0x2c72361cd471045 0x158c33c867b1b32 0xec2a48a2b069e)))) (q (q (q (w 0x18fc3a385048df3 0xd3c37c85fb0c7a 0xca40df822f1456 0x336c3f5463f8042) (w 0xb6c6d146f985d2 0x393237cc6f905d2 0xa241768cd501c6 0x1d1e37c82730e0f)) (q (w 0x3b417282e90c7d 0x1d1c05b8b8702b6 0x23e445e87e7156a 0x6c31580210d3e) (w 0x18fe37c8c350076 0xb6c3a3c69f1081 0x21e634f86c28fe3 0x8437c87f10c7e))) (q (q (w 0xeb402b463f8036 0x1b540908125075b 0xbdc66a86db01fe 0x2dc1938ae105da) (w 0x1f9c5e68b9d02b6 0x7cc34f8795117a 0x1be631f801b0042 0x1a7c4018a530fcd)) (q (w 0x18fc00d802102b6 0x2cb43a346f98df2 0x1be600d80210df2 0x1be400d802110f1) (w 0x20420e8cca8df3 0x48404c81068e8f 0x1bbc60b805708fe 0x41e36c86d30dbe)))))))) (q (q (q (q (q (q (q (w 0x124417c84650249 0x294c570810688cb 0x1b7c3778465070e 0xbd419580ed0102) (w 0x2d8c37c8bf5118a 0x56c05b832705ee 0x1d1c1aa41078c7e 0x66c4ce89c9003a)) (q (w 0xa5c148890511ce 0x1fac7298921007a 0x1c543778465020e 0x2044138b230dbe) (w 0x31c17682f705ea 0xcac5b180ed118a 0x2dc5fa8387064e 0x18fc01d802102b6))) (q (q (w 0x18ac22041078df2 0x9cc08344418076 0x18d446241078582 0x2fd4422446596c2) (w 0x41e37c810705e6 0x248412587710e05 0x18fc0838a3a8497 0x1de2478076820f)) (q (w 0x2edc31b83a70d89 0x2ff43318667151e 0x27540c189268c7f 0x1dc4a9418397fa) (w 0x2e1c5fe80811242 0x2a1c1958b6301da 0x27f401780e68da7 0xb0408386d30ac6)))) (q (q (q (w 0xbe5438aeb150e 0xcaa369c5890ccd 0xbe01786ef841e 0x18fe17f863f0e19) (w 0x1be652785fd1291 0xbfc4fe85650e11 0x31bc34984fe8acb 0x1f8434987e689ff)) (q (w 0x354441444ff89fe 0x13fe24284ff0fda 0x6942e7837304d1 0x1bdc3a8871506aa) (w 0xe1439180190306 0xcd407580e715d2 0x15945478061026e 0x163c2c581fd03ee))) (q (q (w 0x13fc33186670bf6 0x8d41608bfd1936 0xbc083823d0476 0x23c200cc6ef0656) (w 0x2be4488402f9c6e 0x24a407640619052 0x6962b582668307 0x7de43987851301)) (q (w 0x27ca00cc15b0031 0xba400c4269818e 0xdce23689848033 0xba405b84930249) (w 0x194c4d380ff02b6 0x6417681071192 0xe1605b894a8033 0x13fe00c8bc11085))))) (q (q (q (q (w 0x254c2b2cbcb1301 0x1c0e03b8bfd18d6 0x1592384c0191015 0x1c222b2cc9b1752) (w 0x1da438147099782 0x342381c82d1066 0x20c32e80eb15d2 0x1a0c2dc85f10bde)) (q (w 0xa6a386c42b0996 0x1ec06387cf035a 0x138426789dd03ba 0x188c20084af09ca) (w 0x2a4c05c8354899f 0xf7432e857d01da 0x17c42f783d70106 0x20e426786830b72))) (q (q (w 0x91c3818ad30e1a 0x1c5437386931082 0xbfc03e81650e16 0x2a9427f80e313fa) (w 0x188c13882ed020e 0x6441987690e12 0x4dc49480e68173 0xbfe3848271025e)) (q (w 0xf846a286cb0f9d 0x1dc2f887270e5a 0x9c46518bfd18d6 0x1a4c420882d1066) (w 0x85410782e909ae 0xbfc05c805d0432 0x18fa02ec7090032 0x324203bc485020e)))) (q (q (q (w 0x2cd410780770276 0x20c075407782d2 0x85414d89fd018e 0x20f4276851b0336) (w 0x16e42eb857b107e 0x12bc09d86830d6e 0x1dc56984df1926 0x17441d8169090a)) (q (w 0x41c18e87691066 0x18ac00c865905da 0x1c24311827109fe 0x1de54887e680bb) (w 0x211a02ecbc100b9 0x20464540839782 0x17408380828173 0x18cc52740198032))) (q (q (w 0x290440940198032 0x20e45681f680bb 0x7de09b813b13b9 0x134a17fc12f15d5) (w 0x21121aac14308da 0x23ca1ebc6470ca6 0x1a1c41344cf8d0e 0x1a1c47344e58032)) (q (w 0x1396272882289ff 0x27f22bdc1371319 0x5a42b1857b0dde 0x390a2bdc8c50f3a) (w 0x642bd87eb1ca6 0xbb408382790c46 0x133e00c84cf0d0e 0x133c05682790511)))))) (q (q (q (q (q (w 0x133c3438844899f 0x492267c01909fe 0x15ee05b84ff890e 0x335407f88ef02d2) (w 0x1394267890b1082 0x133e176801919ee 0x139600c8689104d 0x31ca31fc68911cd)) (q (w 0x1fac121854f09f2 0x15ac10f85df007a 0x1e7413985e305a2 0x1a24341890f118a) (w 0x188434784cb09ca 0xf5c17681070c7e 0xc7435b44e58032 0x2d143f544f98bc6))) (q (q (w 0x6447984f91836 0x180409f463f89ca 0x251c00e840b0bfa 0x2e1c26284dd028e) (w 0x1b7c39c8b3b01da 0x2dc27f881c827f 0xbb466a80ff09ca 0x2072205c4cf0c7e)) (q (w 0x133c272840b02d2 0x13e657c84f88817 0x15ec31fcc530fc1 0x9cc6a28cd501fe) (w 0x13940ad84f905da 0x351c62987de89cb 0x133c272840a89f3 0x51c001804c8817)))) (q (q (q (w 0x2cec09f84c503be 0x1ce436e86cf01da 0xe03386fd0dbe 0x20ec0b48c5300d5) (w 0x6420588450d12 0xa7c720413f899e 0x77e1388621052e 0x33dc0ba84a905b1)) (q (w 0x64200831d01c6 0xb0441382ed03be 0x2b454f41df8032 0xa5c14f80c7050e) (w 0x2ed43f5440b84e2 0x239c41381df0816 0x77e09f801905da 0x62e0c5819f03b1))) (q (q (w 0x7662a281930381 0xb32205c6871045 0xa5c14f8a1b01b6 0x41c55286bf0c42) (w 0x4407040db84e2 0x4940298386899f 0x22f43f380b70ac6 0x11d420580db0d0e)) (q (w 0xc74071817505b2 0x1a2416080190802 0xbb4177840b01b6 0x5d40b4860482eb) (w 0xb6652e87ee82eb 0x168416c44e58b6a 0xb641fc8b1885b3 0x20740b4866b09ca))))) (q (q (q (q (w 0x11d402e42d98d12 0x20740b482d907f3 0x13fa16ccba30d12 0x2934073824700a6) (w 0xb62272c0b702d2 0x18fa16cc1070d7e 0x314c06d87d909ca 0x36e17682d90d12)) (q (w 0x36a16cc3eb0811 0x4fc177817502b6 0x56c27c40db83be 0x36c40d868711c6) (w 0x6441340db83be 0xa5466d8e52827f 0x9c400c82ed018e 0x4fe09f8623070e))) (q (q (w 0x133a0bac3e91625 0x87c2ef41df8732 0x2c4c40e421f8ad6 0x46466a44cf87d2) (w 0x133e34484ce8233 0x13961f48b130c09 0x56c6a38b130c7d 0xfa426784e50d12)) (q (w 0x229206dc0db027e 0x270445244cf960a 0x4fa2b5c7eb09f3 0x1bac262457b8e0e) (w 0x197659d8ae901a2 0x98c22183e71625 0x1a0c07385df018e 0x200c2578aa1139a)))) (q (q (q (w 0x181417280b712ce 0x41c35f86230d0e 0x39c5c0865c84c7 0x20ec05b848712ce) (w 0x41c34483210af6 0x36c16d80db027e 0x9c416d880a8af7 0x15ee06d857b04e6)) (q (w 0x17c426e85b91561 0x464311881c8bbf 0x10ac20086891076 0x36c1768b1305b6) (w 0x36e09f857b07d2 0x20a208cc5350a35 0x2d9209fc10701b6 0x9b411a8a1f03c2))) (q (q (w 0x22c002800107da 0x1b2437480530fda 0x3b40638081052e 0x1e84176832b1462) (w 0x41c474888f1192 0xbbc0b4827101b6 0x294c404400185e2 0x16629890d0b56)) (q (w 0x1fb2029c1071051 0x1c4c5da838707de 0x23a400c891305da 0x4fc13880db020e) (w 0x335400088468117 0x5a405b84ff01fe 0x244c176813f0116 0x606d81070032))))))) (q (q (q (q (q (q (w 0x2022045caf9027d 0xb946808847153a 0x23d424d84a305b6 0x2704453426d8cd6) (w 0x4fc1388d450fda 0x244c35f800104da 0x41c17680db0032 0x1fb46a3813e84db)) (q (w 0x8645284005800a 0x17cc2f7834f07c2 0x4dc03e8cb51a36 0x150408480e700f6) (w 0x23fc26b890d1a02 0x363c2d585b503ca 0x9cc168856916ea 0xb94423880919aa))) (q (q (w 0xc7448882db016e 0x1e8c46487a105da 0x9b4334856f0d7e 0x41c00c80db1226) (w 0x22c0008321063e 0x19ac23a8a4a8003 0x244c35f800500fb 0x406d81070032)) (q (w 0x2dfa002c0b702b6 0x15043f685f30586 0x16c441488ff1a8e 0xbe440487130ade) (w 0x2c4c03e80ed133a 0x24440fb80b705ca 0x6406d89130d7e 0xc7c00083e9020e)))) (q (q (q (w 0x20a2000c0050642 0x22c000400595f2 0x1d8200cc3270003 0x772045cce3053e) (w 0x9c404540db93e2 0x15bc2c58e048117 0x4fe18882928213 0x1af20eecc791141)) (q (w 0x56c00c41f7831a 0x9b661888a28033 0x209a161c57d0ccd 0x1664401431f8df2) (w 0x209a190cb9f0b52 0x20d428943e9922e 0x13fe09686e887df 0x242c349856b11e5))) (q (q (w 0xc7c6a387eb159a 0xc7e00086f902b6 0x102c18f456b8d12 0x15ae2b5881c8817) (w 0x39c5258ae909fd 0x91c2b58815090e 0x102c53c80ad0466 0x102e0ad80010652)) (q (w 0x1a1c272826311c5 0xc7c20582790622 0x8cc00142638032 0x39c1948c51025a) (w 0x1f643af84871496 0x2b3471880b70fc2 0x1a24160800104c6 0xc7c083840b1a8e))))) (q (q (q (q (w 0x2b34035400382b6 0x6416d80011082 0xc18f868702b6 0x351c029c0530007) (w 0x1a7c4868acd0fda 0xba4489815b0002 0x98e08380030032 0x232457484ff070d)) (q (w 0x1f424381070006 0x3724117890d0b56 0x14c6a387ed159a 0x202413188f50652) (w 0x2dc1728913060a 0x4083815b05d2 0x211a000c0030032 0xc00c800105b6))) (q (q (w 0x11146054001820e 0x1c8c31c8c7e8007 0x14e53281468033 0x228a03ecd310b49) (w 0x16d46b6410799ca 0xc162be88d084c7 0x204a18fc27d0a41 0x1a3440e882319ca)) (q (w 0x2be44138e2d0d1e 0x254468343879c5a 0x9cc53c80c11b02 0x38b434283868817) (w 0x13fe000881889cb 0x208a290cb851929 0x250a2b5c15b14ba 0xb044fe857b8276)))) (q (q (q (w 0x169640a87650cda 0x16944058c210a41 0x5a440a8765101e 0x24f459a822b0476) (w 0x2aac2e74521903a 0x1a4c2b545a5878a 0xfa61f487ef0a42 0xe310836b0005)) (q (w 0x1472290c12f1441 0x338a2b5c3610a76 0x9c43c182cd0546 0x18160c98e3e8b53) (w 0x28120bbc23502ed 0x1afe0c9865d8b16 0x64c3e846df8a92 0x1982373c8590fe6))) (q (q (w 0xba42348c810a5a 0x2bc076452d8c6a 0x4ec04489fc8dd7 0x29fc63284df09fa) (w 0x2a2459a820f16c6 0x1bbe0b482e9091a 0x29e237cc62313d9 0x152c49646fd8182)) (q (w 0x19f41078c488e07 0x8e40ec47078cee 0x1c262228c4c83b3 0x1c2e04f80a10b99) (w 0xec46d80010f91 0x1c4e0b18dfc8e1b 0x35fa3a3c5bb123d 0x25642c84751893a)))))) (q (q (q (q (q (w 0x1dc633086630756 0x363a09fc623027d 0x9d466347858c9a 0x1e8631283f30c2a) (w 0xc944f185e70821 0x104631a89a30cf2 0x1cba3f8c2f305ba 0x18dc71e472f8e2a)) (q (w 0x161417586669007 0x20d615b89369013 0x1154318861d1019 0x1a146fa4839856e) (w 0x21ce1a48a92908f 0x7c42f44879890a 0x1134549885483e3 0x12140f8885b1bb2))) (q (q (w 0x37d4336884710c2 0x20e4426834910ae 0x214a0f8cc3510b2 0x25ea0f8c1f11bca) (w 0x12341b245e98caa 0x211e04f82d29073 0x2042365c53f0d95 0x147a447c5b30b3e)) (q (w 0x77a470c5c30342 0xd0421049178c16 0xe640098011067a 0x247e57387f28733) (w 0x22ec4c089530751 0x20221d4cc6b1902 0x35421f4809891a 0x2c5442f40d587f6)))) (q (q (q (w 0x22ee62d8504887f 0x24a670783490c35 0x21fc2088693120d 0x16244c082f105ba) (w 0x1e4431d8b7b0cc2 0x23dc65b88b910fe 0xafc4408906925b 0x79c19382830a5a)) (q (w 0x3043e0877302b6 0x20fc1398a790186 0x11a465b8c81125a 0x18ac45c887f0f22) (w 0x23dc17481b9063a 0x31f4410492d9202 0xc9c37787c10186 0xba4629892d11da))) (q (q (w 0x260409a8126925b 0xc9c6de820f00ae 0x1ca436b84690656 0x293c33385fb0b12) (w 0x1e4449688d30926 0x7cc2a488b910fe 0xba447b8c81196e 0x1f045ca88208f23)) (q (w 0x20023c8c79102b6 0x152417487910d7e 0x10bc330479191ee 0xfbc1a0442f8cc6) (w 0x1954696487f87ee 0x2e543e048b98cae 0x24b642d88f78002 0x2202377c6ef100d))))) (q (q (q (q (w 0x200441f8d8103ce 0x314c17282db0512 0x241434386471202 0x258c15087c10dde) (w 0x58c31182710f26 0x24b44698d470fca 0x36723c9c90710b6 0x234c14f8e270182)) (q (w 0x216c3c984d70036 0x127468387729103 0x200441f864d0f0a 0x5a41388db5165a) (w 0x6c4698df50f82 0x135c33688810fca 0x220657c879310b6 0x2204496c0c11c41))) (q (q (w 0x135c3c9801b11a6 0x1bbc482401b90b6 0x19b46fa87c10036 0x6e42d84d70f26) (w 0x1a7c1768acd1201 0x20fc400864d155a 0x1e444828b2d1b6a 0xb423c8c15b120e)) (q (w 0x79c45c8189051a 0x20fc4008d2b1322 0x56c1388b2d1b6a 0xfd420b887e851b) (w 0x1f9414687908f27 0x1dcc483801b11da 0x240c71080c30f82 0x23a146c85b15f2)))) (q (q (q (w 0x30c3b9828d053e 0x40e1428d9c42 0x216c14688d30ee7 0x2c6c3e0428d920e) (w 0x24b41464791851a 0x216c3c8800111a6 0x2ed43498900851b 0x23b406187918f82)) (q (w 0x1f9414682e90036 0xa843c847c190b6 0x9c43f287c1050e 0xa34174801b11da) (w 0x298c339479190b6 0xa7c71380031ac6 0x6c47689050f22 0x23b4344828d0c46))) (q (q (w 0x234a001c28d0036 0xe42d800311ee 0x6e173858b180d 0xf1a001cb890005) (w 0x33541688d4716a6 0xa361388b950c9a 0x2b7a339c48714bd 0xb8c54447918926)) (q (w 0x2dfc07647c18926 0x20061708bfa8fcb 0x197a41fc2391431 0x208242dc63908f2) (w 0x124c4f440038006 0xfcc22484229043 0x5b407882a490ff 0x2e4c38385f081e3))))))))) (q (q (q (q (q (q (q (q (w 0x122c26e816102a2 0xf646548c77096e 0x5862be8cb882a3 0xa96180827905a1) (w 0x193412889cd02d9 0x200631d880084a3 0x7b210ec21d0ba1 0x11d433587850ad2)) (q (w 0x9e403982d112ae 0xe44e187a30c12 0x18a43c3861d006e 0x2c3c5877b02d2) (w 0x1cc3b5829d001a 0x1d9c524807100d2 0x7b4632879e83db 0x34005878b096e))) (q (q (w 0x1cc3b589c30f46 0xdc01c807100d2 0x7b63b386290f0e 0x7b43ae82a71be9) (w 0x1a4039876b1386 0x292401b803900e2 0xa843ae41ed8ece 0x15bc10545699492)) (q (w 0x89c34f879f13c6 0x1d145da832b0f2e 0x2c006815b1b6a 0x15bc4ad87968ebb) (w 0xba43cf866b0d3e 0x28041c580590eba 0x1a400589a7021a 0xa7c3b0853d00e2)))) (q (q (q (w 0x1e8c006800b0ef6 0x182401b80391386 0x15a452486270006 0x7b414e861d0f36) (w 0x1a4039876b1492 0x1dda086c76700e2 0x37bc3b141ed8ee6 0x3451d82ce8ad3)) (q (w 0x43414789908ebb 0x1c403480730ed6 0xba43ae410d8ece 0xa6c180877b05da) (w 0xe4006800b04f2 0xdc01c8c11006e 0xdc01c8c10851f 0x1d8c49780028ebb))) (q (q (w 0x168c2d58d0b0f1e 0x1a0645f856f0d02 0x12940ef85cd0ad1 0x1e5c3408a01093a) (w 0x263c0ad808b159a 0x19343ae82cf0002 0x1c4034828f0f3e 0xc043bd82ed00e6)) (q (w 0x3400582790536 0x1dac08680370072 0x1d9c039807100d2 0x22e3ae876680d3) (w 0x2e8c14d82ed1479 0x3401b808b059e 0xde03487670072 0x1d9c5d1829d19c5))))) (q (q (q (q (w 0x1d9a01bc0370ede 0x28f416740399712 0x2c3bd82f30542 0xc6452487a3001a) (w 0xdc31180710072 0x1d9c03980690582 0x362be85ec8017 0x29a01bc5410be1)) (q (w 0x11f416c40398186 0x1c6158828a80d3 0xdaa039c5811471 0x175c001408b8a2a) (w 0x4362918002814f 0xa147c5290005 0x149c00142cf8a4a 0x148e295800286d7))) (q (q (w 0xa292c6270005 0x189400145278c32 0x14ae30f80028a53 0xa0d7c1af0005) (w 0x176c00145698ba6 0x175e2ee80028ba7 0xa0d8c1b10005 0x6cc00141ab8356)) (q (w 0xd7e1af80028367 0xa2edc515113d 0x1fe400145dd9662 0x187e54180028c33) (w 0xa312c9b50005 0x315c00146279846 0x1d7658380028d03 0xa2d6c5ad0005)))) (q (q (q (w 0x282400144a7894e 0x86e10d80028ec3 0xa321c6430005 0x183400141d383a6) (w 0x1d8e6b780028c1b 0xa12ac2550005 0x25bc00147679982 0x6de28a81b68ed7)) (q (w 0xa3b7c515154d 0x172400147878fea 0xf601e80028b93 0xa101c2030005) (w 0x2ee4001471f8e3e 0x1e5e4fa80028f1f 0xa37cc6f90005 0x145410f40038f42))) (q (q (w 0xa3628a828c843f 0x11d45018d930fa9 0x1d5c26b8395198e 0xcfc1a084450872) (w 0x232c62a44398016 0x14ec2e08cfd018e 0x8e42f7451586c2 0x1e7e311877c8f37)) (q (w 0xe543cf8ba301c1 0x2c32383890726 0x1144501839881c3 0x2ae43be47a189ae) (w 0xe241c98395159e 0x1e8e00587570682 0xea43a080491241 0x83c06680810aca)))))) (q (q (q (q (q (w 0x320407380ed064e 0x219c056815b12aa 0x2a244f184750756 0x1ddc387802b0666) (w 0x336174800b0002 0x1ddc21c86ef0f15 0x1f5406687750002 0x36d401f83ac819b)) (q (w 0x3fc3aa86d50242 0x33543be8d470db6 0x83c17682f70102 0xcac19380ed159e) (w 0x219c056815b165a 0xac1c9839508ea 0x43bb83890e1e 0xbb466a43ad8016))) (q (q (w 0xc9c567843981fe 0x2b40ad8b2d024a 0x2c1c48393072a 0x2b3c711877c8acb) (w 0x5a44ab8b2d0eea 0xeb42b288671406 0xd041c48393072a 0x2c06680010eee)) (q (w 0x2b420d838e875b 0x12bc3ba8bdd0512 0x5a426d8957165a 0x1ddc1ca833f1406) (w 0x1df21c7c00b0002 0x1dd43a08a570a4a 0x130419087090eb2 0x1d146df88bf0f0a)))) (q (q (q (w 0xe5459682e5159e 0xd041c4833d0726 0x43bb866d063a 0x11d41c743218016) (w 0x18ac06683ad0642 0x3860708756819b 0xe4c0884321819a 0x44600583950712)) (q (w 0x219c088847514e5 0x44600580010eee 0xa6c3a28a15040d 0x19843be856f04ae) (w 0x1e7c36482c10c76 0x2040638ba30f46 0x89c10782ed05fe 0xcac19380ed01ce))) (q (q (w 0x2b40ad82e91902 0xac19983950222 0x2c06687570e1e 0x1a3c53f878a8057) (w 0x2c9c1c485a91a1a 0xac01d87570f06 0x30a2015c77d0016 0xd0401587d51746)) (q (w 0x2c315803b0eae 0x2041908ac88103 0xe4c1ca802b0faa 0x7b2015c00b0712) (w 0xe241c983950f42 0xac3d8866d1bea 0x384040c00b063a 0x386353875c819b))))) (q (q (q (q (w 0x44625d813109b5 0xdaa098c30511a9 0x64c51941ab8356 0x217413c8b3683db) (w 0x9cc52d42579046 0x1ee005807a860b 0x94a181c00b0605 0x2c3bf42538016)) (q (w 0xc2600583088643 0xe221c7c00b1109 0x2c23543898016 0xd060058340875b) (w 0xe4a1cac00b0729 0x2c19e43938016 0x11ae005886c867b 0x3092166c00b0599))) (q (q (w 0x2c30c45658016 0x186600588168b53 0x1ba384c00b198d 0x2c6c0406f8016) (w 0x74e00581d28ebb 0x9520b6c00b02d9 0x2c20542558016 0xe00580028817)) (q (w 0x3c23bfc00b0f25 0x2c12840f18016 0x94612b88408017 0x95e1f985290c29) (w 0x341a1a5c34b10b9 0x265c00a400f801e 0x1e0e061887e802b 0x1f0c01d84e51219)))) (q (q (q (w 0x18ac15d82bd10ba 0x32c07442bb8372 0xaf606b807a81d3 0xa023c2c2a90b91) (w 0x318c28a428184fe 0x14562e0853506c2 0xcb403780d70521 0x53c19347938572)) (q (w 0x9ec30a479f85e2 0x15a42b6427b8a4a 0x56c6da47a18c92 0x46e387bc8f47) (w 0x371c37f8b508feb 0x1fe4056817a8ff3 0x226c6e387bd0092 0x20720bdc6ff0fc2))) (q (q (w 0x2e2442b47f9853a 0x215a0bdc81d02f6 0x1a74479481797ae 0x1392433c17b11e2) (w 0x230c478486d8372 0x219c42b817b0076 0x149c4a8800e82f7 0x21fe4c186b290cf)) (q (w 0x173a182c3051085 0x9e409f48818432 0x30c4a688ce910b 0x23d431a8c7d113f) (w 0x5ec1508271138e 0x22e63ff817b05d6 0x1ffc0bd82eb113d 0x227e13882a1050e))))))) (q (q (q (q (q (q (w 0xc0409f899f0549 0x18ec31a883b11ea 0x34c06b889f0c66 0x9c4150817b1172) (w 0x6941cb8d7281a7 0x3e470241a584ce 0x1f82133c7ff02f6 0x29c03d8267126a)) (q (w 0x1adc2fa85f70bb2 0x69416b83550d06 0x266c09f819d01ae 0x37d441d86230622) (w 0x5ec32c86330c76 0x34c13882a11c6e 0x1ffc1738660827f 0x34c42b813f02f6))) (q (q (w 0x20743ff817b0212 0x3f60b880fc81a7 0xe741a9872f07c1 0x1f840d483e88213) (w 0x19643ff86b30f46 0x34c3de8001119e 0x4fe0bd8bd710ae 0x5c63f08e2707d1)) (q (w 0x34c3de87a30ffd 0x4fc0b88bd710ae 0x2f5c42b817b0cb2 0x23aa09fc0d30f7a) (w 0x4fc47a89b119d2 0x215c3ff817b05ce 0xa7c01a413f97ae 0x5ec32c83e9006b)))) (q (q (q (w 0x34c3de8bd710ae 0x5ec32c86b1027e 0x1f8209fcbd71c6e 0x215c3ff813f0f46) (w 0x34e06987bd17ae 0x199c5fe8da70cc5 0x226c5478349068a 0x34c0f988b110ee)) (q (w 0x5ec24985e302f6 0x2ec494413f919e 0x1e2c048889b144e 0x1f8445888770f12) (w 0x197c2b789b911d6 0x18d437f8941139e 0x233c2498e3711e2 0x215c13082e31076))) (q (q (w 0x34c0bd813f05d2 0x67c38c82128123 0x24434a88f482e3 0x5ec09f82e910ae) (w 0x5ec5e088ce8123 0x215a0d2cded027f 0x23bc46780210ff2 0x21f2048c1a50122)) (q (w 0x2ab4140878b1722 0x23d432980d3060e 0x24609f883b0122 0x233c04887f510ad) (w 0x212c49c87bc8123 0x1bfc04887e102f6 0x18fa09fc81d04f2 0x1bfc6e387bd02b6))))) (q (q (q (q (w 0x5ec09f883b05ba 0x214330413f902e 0x3204234863b0f3e 0x1bfc3f082e9196e) (w 0x2943c5408582f6 0x194c0db8aad134e 0x8bc17680851076 0x56c174832b064e)) (q (w 0x1f840bd80d30c46 0x65421940a58dfe 0x23744d4817d152e 0xf9c1f983430c0e) (w 0x162423a84230852 0x278c65b8bcd1512 0x13b445888770f12 0x18d42e580910f7a))) (q (q (w 0x5f637f87e102f6 0x69642b82e902f5 0x6de048829d10fd 0x23d441d86531559) (w 0x8bc176852d010a 0x56c1958cb7064e 0x30c35987bd05d2 0x34c45888770f12)) (q (w 0x1bfc3f0817b0122 0x6de0db881c810b 0x23ac042821390ae 0xbdc227837a810b) (w 0x10ac54088910686 0x2a2422c858908ea 0x18d42e5817d13c6 0x215c0528bcd11ea)))) (q (q (q (w 0x12440e8b55034a 0x4fc45887890f7a 0x1f84475853302f6 0x1bfc31580851136) (w 0x21463e40a58122 0x21601780a5103a 0x4fc477894101a5 0x1fc41094085810a)) (q (w 0x2960bd808510ee 0x215c0ad8a1f1135 0x1ef405288f50d2a 0x24437f87e10186) (w 0x296056813f11de 0x260c0c481b1057d 0x30c3598bdd03ce 0x21404886ff01a6))) (q (q (w 0x6dc31580a51076 0x2ea2017c483005e 0x2a2423c84891b2e 0x136c04484b0810b) (w 0x333c46a409189be 0xf041e28518814b 0xefc12185f081a7 0x5ee29e813f878a)) (q (w 0x10c40bec60101a5 0x232401d884e834b 0x84e2a68bb0836f 0x18cc32386771191) (w 0xba133c3c3078a 0x1a3c01742818d46 0xb5e34d802e854b 0xba1a2c697005d)))))) (q (q (q (q (q (w 0x1a2401743558d52 0xfa634f802e87cf 0xba214c455005d 0x114401744338942) (w 0x1156352802e88a3 0xba23cc4e3005d 0x128c01744838d26 0x127e24f802e8913)) (q (w 0xba250c4e1005d 0x132401744a38996 0x1326266802e8963 0xba265c4e9005d) (w 0x1114017444b8896 0x126624c802e888b 0xba24dc49b005d 0x5bc01744c7898e))) (q (q (w 0x5ce0b9802e82df 0x12a2017c4eb005d 0x135c26944a989ae 0x134e26b84d4899b) (w 0x116226ac4d70d69 0x135c255445989ae 0x115e26b84568957 0x1ab2270c4d70d61)) (q (w 0xae407e44d789ae 0xae61738be081fb 0x1e7a271c53911c1 0xe2c03e44e985b6) (w 0xc60188db080fb 0x2ef2070c69101c1 0x1a7442744eb88ea 0x1766460803b0a5b)))) (q (q (q (w 0x143445e856f0426 0x18c19788931256 0x17c032837d06fe 0x25843ae432f8702) (w 0x20c454852907e6 0xefc1ba84310692 0x18c02f83c30782 0xe041bf837d00ca)) (q (w 0xcbc44985d90a8e 0x2d842fe86411066 0x9c440a405f8512 0x18c133805e80c7) (w 0x15bc275866a80bf 0x1a1c1f388bd0426 0x17c46486471126 0x17c34288c880c7))) (q (q (w 0x17c03188c080bf 0xf0c0be807880bf 0x18e02f88ad0a76 0x1961e183c10349) (w 0x2d82031c0631125 0x264446488330c82 0x14e43ec82b50d0a 0x5f603188c100be)) (q (w 0x18c0d2c6991181 0x22b4032817d117a 0x17ec069406380be 0x14fc449406580be) (w 0x4fc45e40d380be 0x232209fc0d3034a 0x17c1e18b430d16 0x230409f852c82fb))))) (q (q (q (q (w 0x1940be413f8fb2 0x5f642787d901a6 0x213c0be86a11179 0x5ec34388bc82fb) (w 0xf0c1e286771192 0x5f402f80d300ca 0x13f2032c7d9027e 0x265c38740d382c6)) (q (w 0x194069884f1a76 0x25b433988a8827f 0xab469d83bf0e1e 0x1ed403280d3109e) (w 0x34e1408065827e 0x1f644c1829f1029 0x111438487050486 0x8445483f30866))) (q (q (w 0x34c427806500c6 0x232202fc05f0a6a 0x2e0c032805f07ce 0xb5c460405f80ca) (w 0x119402fc06500be 0xefc533837480c7 0x1772032c3c50782 0xa940db40d38326)) (q (w 0x22d209fc8c106aa 0x224c2a68065001a 0x231409f83c5077e 0x232424188bd00be) (w 0x123426c400d80c6 0x231400683c3077e 0xd8c3a3400d80be 0x1cdc39a871b0e4e)))) (q (q (q (w 0x8b42f8405f801a 0x2b9465c40638b86 0x1e9c00087f280cb 0x5ee00087a8827f) (w 0x20320becd471019 0x11c430a41a5853e 0x4c04041b788de 0x16bc109c8110022)) (q (w 0x4c19e851084cf 0x287432586490022 0xd8e0068946865f 0x29aa1bec00d13f9) (w 0x3436e437f801a 0xefe00687228703 0x19a1e0c00d0db1 0x3436d4067801a))) (q (q (w 0xf1600686c88787 0x1c9a218c00d0e51 0x343624465801a 0x11c600686ba88df) (w 0x2cfa275c00d15c5 0x342c844fd801a 0x164600689808a5b 0x2eaa2e1c00d1645)) (q (w 0x3437145d9801a 0x17de0068c0e8bbb 0x254a31fc00d1895 0x346344673801a) (w 0x92600682488d13 0xbf2347c00d0e39 0x340f042fd801a 0x1a4e0068d4c83c3)))))))) (q (q (q (q (q (q (q (w 0x312219dc00d0675 0x3437d4697801a 0x1a7e00686e88d37 0x2ea2351c00d1241) (w 0x3405846a5801a 0x1aa60068c6c8163 0x92a227c00d089d 0x34493424b801a)) (q (w 0x186e006861a8d5b 0x2c821d4c00d0751 0x3438346b1801a 0x1ad600687708d67) (w 0x54235bc00d1695 0x342174151801a 0x2160068084885f 0x225a006c00d0031))) (q (q (w 0xe8c02b40199482 0x126458c4017802e 0x8641d446bb893e 0xcac09785850bde) (w 0x168410346c585ce 0x30c4c346c983d2 0x136366804c8db3 0xd4c366c715077d)) (q (w 0x9c429286148db7 0x1b8e2c586668dbb 0x492374c00116ed 0x356a37dc103015e) (w 0x11b426946ff9a06 0x126c244821289a7 0x126e31d86648913 0x2552332c58b13d5)))) (q (q (q (w 0x2062382c2e9044e 0x351c40c47078622 0x1c6605681208e1f 0x1dda38ec63b13f1) (w 0xac45684723932e 0x1ca61718c808e4f 0x432397c2f1183d 0xdc4084473586d2)) (q (w 0x14242f98ca1003a 0x16040c98239038e 0x41435641098a82 0x8641be41058206) (w 0x2b0444b43718bde 0x65c1a685068e6f 0x12bc4b284a28ee3 0x1c3e38787dc8f13))) (q (q (w 0x1e2e17389b111a1 0xb4236fc2e70dbd 0x24ac46c43038606 0x1b163628c588f3f) (w 0x147a3dac53b1881 0x17046238c551376 0x1ef615989988a3f 0x1ab23ecc4651b65)) (q (w 0xfb405d8403031e 0x1f86203840f07d6 0x1b1c23f84910861 0x13c401180b3080e) (w 0x346c2848be30c02 0x12462a383490a06 0x9c40d7814503a5 0x27842f285a4828b))))) (q (q (q (q (w 0x276c1ba8139042e 0x2a2c53085191472 0xd8427683491886 0x1a8c05c828883a7) (w 0x17966a388288173 0x18a4184830b0c31 0x18660608cf08617 0x1b1e2ac85570f69)) (q (w 0x35646bd841f16b1 0x1fc619785b10cd6 0x140c6de834f0d59 0x200c5ab865f0bf6) (w 0xd4425f8dbc8feb 0x9dc6ab44bf8176 0x1ffe705870c8ff3 0x1362237c46f0e71))) (q (q (w 0x168c3354739810e 0x205e4cc8758902b 0x1e9239cc73909b5 0x20764c487ad055a) (w 0xefa050c0a1108d 0xfdc1a0471b8e36 0x5cc0b7807a9067 0x13c112846682df)) (q (w 0x1d8430685c906d2 0x8963c386250e3e 0x73402782710b51 0x95615481af04aa) (w 0x244c452851511cd 0x272457b44679216 0x225c46a88cd0c6a 0x66c22888db11b2)))) (q (q (q (w 0x18ac4e3829109ae 0x2afc46f4515944a 0xc222d4c8e311d2 0xaa42e4c331126a) (w 0x25e422b460d81e2 0x994196830b0642 0x18ac13882a90c1a 0x119c4a585a884cb)) (q (w 0x2b455d82550552 0x66c0e580f50a2a 0x1bc3c9832d01ae 0x3c413882550552) (w 0x11445ed83450896 0xaa42e482650502 0x3cc0e640f181e2 0x3d615487930522))) (q (q (w 0x24241b085370a3d 0x2f6c45188e51222 0xaa4214844b068a 0x31f20e6c0f104aa) (w 0xa5430e8457017e 0xaa451281cd01e2 0x2fe07a81a904e2 0x3cc037c06f03a9)) (q (w 0x2fe15480bf01ae 0x2fc184832d1269 0x1e4c0e740bf8552 0xaf407b40f18552) (w 0x3ce0b682a901fa 0x72c02783090661 0x5b415480bf01f6 0x1ba07ac0f1035a)))))) (q (q (q (q (q (w 0xaa407a80d701de 0x2fc07881ad01e6 0xe24255839880df 0x1d0205fc3950726) (w 0x70a06bc2a903a2 0x13c3db88a7126e 0xaa4071827101ae 0x285206bc06f109a)) (q (w 0x188c341835b0c9e 0x1ef406b40ef843e 0x3c6027807a81af 0xb44169837301dd) (w 0x3be329831104f2 0x11b4269899b021d 0xfec0558cef0282 0xaa4046844b01b2))) (q (q (w 0x33ac045877b0157 0x1bc1388203052e 0xaa431480d91356 0x6746d6406f9b5a) (w 0x13c0b980fa81e7 0x5240458aa2809f 0x6b40d7804f00f6 0xaa42258cbf140e)) (q (w 0x13e0798dad01b2 0x281a03dccbf1b59 0x36b4154807b1c66 0x28dc06a834080f7) (w 0x18a406c89ab00f6 0xb3203dc2a91b5a 0x26ac309860f07f6 0x36b4154862901b2)))) (q (q (q (w 0x110c3c485e481ab 0x1dcc06c862901aa 0x1bc6d6807b0892 0x80a037c04f090e) (w 0x1bc3bb40d584e2 0x1ec22482a91356 0x1be6d680d90c52 0x1bc13e80bd0155)) (q (w 0x3042037cdad01e6 0x18a4037808b035e 0xb22037cdad01b2 0xb1a03dc2c50bfe) (w 0xb3a055c6030bf6 0x119426140d98b72 0x3d61b4852281e7 0x11ca03bc13d00ed))) (q (q (w 0x111400140f7836e 0x33ec1e388708007 0x9bc53d40fb84f2 0x3f63f482ad1306) (w 0x17ba087c49d13dd 0x25b43a2413d8376 0x5265728d188283 0x5ce3f78af91009)) (q (w 0x50209fcb95027d 0x1d720a0c29f1306 0xa7c14380c314c6 0x6ee1f9860b04e2) (w 0x1fea0e5cc8f08a1 0x1f2a0e6c13f1276 0x5cc31581410136 0x4fc3fd815b0fee))))) (q (q (q (q (w 0x26e0e687a70fe6 0x68a09fc96b084d 0x50628c851d042e 0x17b20b9c4451899) (w 0x170452a850306da 0x2af40d741cd89da 0x111439a41d18336 0xe9c1d0837a83ab)) (q (w 0x26e5c4809a8407 0xe9212ac55316e1 0x26c3f74265891e 0x4ce099861a8137) (w 0xefa13ec60107da 0x1742148c6370c72 0xa5e2818be309da 0xe3a15ec0c30819))) (q (q (w 0x47407342c592ba 0x84412442c7823e 0x7407642498bda 0xdba012c353004a) (w 0x5ac61c42c99b9a 0xb3e2af855c859b 0xc261f984450845 0x301a044c0890d61)) (q (w 0x1332185c57d0a82 0x110a0a1c46d0286 0x161c2f6432192ba 0xcc611f89e4865b) (w 0xd4e1f5847f080d 0x151c1a48bb70fc1 0xcaa1adc58d0af2 0x140c283820103fa)))) (q (q (q (w 0x385a100c4ed0a8e 0xfac356436f8432 0x8021b9c40707da 0x4e403c420182c6) (w 0xfc4033838f886a 0x93c0a080310dee 0xe561b08519042e 0x7e60ff81f913d5)) (q (w 0xf0a0ffc36d0281 0x13720abc15702d6 0x13720b5c13b03fe 0x33b41ed81ff88ba) (w 0x1d342e185ce8733 0x181c0c08530874b 0x1374230845f06da 0x13b425a816b09b6))) (q (q (w 0x6040a0416b8a8e 0x117c1b686070a62 0x19d433884db09ba 0xe9437a816b0b4a) (w 0xe641c184ed049e 0x7e419341418a8e 0x80456081410652 0x6062598c4482d7)) (q (w 0x68a0ffc1ff09bd 0xe0e2bc89eb031e 0x202a1ccc36d0a31 0xe963e687a91baa) (w 0x5ac26e86750989 0x14c4530851b06da 0x1cf40b18db50402 0x1c4c11d822b078a))))))) (q (q (q (w 0x5ae2768547049e 0x5ac1a383830b21 0xe0437a81631b6a 0xcd4389822b0476) (w 0x13b42a3824f0402 0x7fc0a0839882d7 0x11920a0c54709da 0x1bcc04a8097059e)) (q (w 0x7ec0d180310242 0x1d2c4404031831e 0xc44f5857908ca 0x13741b685310a32) (w 0x5ac6cb813b026a 0xcd456084ed0282 0x36d4100834d068e 0x8ac17281630a8e))) (q (q (w 0x1dc2018cdf10e26 0x163423240958a8e 0x23c18740978af2 0x11143dd41419c4e) (w 0x32b43ee416b8f72 0xc6a0d1c7df0f4a 0x18a414f82711436 0x68c02787b90f76)) (w 0x4f85da 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,9224362946984592326752),(2,17047691390),(4,3136320309993406652420),(5,9334921798841735159961),(6,119688268305301607599849532),(7,9224353924389826568355),(8,128657491853459),(9,128657491853475),(10,1080970024313888880),(11,9887819639268466335753),(12,7821928447343231402016),(13,4612154448318535573549),(16,69826572361793),(18,97926090784102505085403161),(20,454903697558937605),(21,89070240276505),(23,8191345279406278180960),(24,36573806527538610280341549),(26,100616656699544),(27,4464621033075522535472),(28,14295769241),(29,8523808833),(30,855784546461098086),(31,22542136057861),(32,6715299458700697673769),(35,4169428079253632917521),(37,9740205143287027277828),(38,207996898847158481117142654980),(39,490279567455420176048700325912),(40,14228750533),(41,4990005140191114753832524116992032),(45,66498742336049359281422377),(46,819717261098713120),(47,7119405576766486559378405677662274),(48,17046683768),(49,4169432591649823121453),(50,828731058161418325),(51,1823983139865886726),(52,68725584338964),(53,12482723880),(55,100616656592982),(56,16711688340),(57,4169428086951019880493),(58,1080969475564830879),(59,131952670613609),(60,463922444504809545),(61,279256166205571098),(62,1085496168426414285),(64,1139499775965519937),(65,529870376669163829950157144080),(66,2576175533992469877549477258436614),(68,277330608654923735874344075313),(69,1630311),(70,65289927187904619238072468),(71,828762948092846232),(72,17614238565688953697295518918458474502),(74,4464566983281044987909),(75,14499631789826468495405),(77,1409068),(80,1126004372997841043),(82,8855392024066247000113),(83,140203907735654),(85,445890451997155354),(88,20771479596515615055783863879001645062),(92,29577594657422015279583664424739872774),(95,9298131907777987231841),(100,382823562593116179),(102,139099093745729),(103,1507386),(104,1252047977422446610),(105,609138434252056355708401459241),(106,100616656568422),(107,100616656592968),(108,135251071197286),(109,4462655055600683461754910040096809),(111,609131789255712101706524459157),(112,9187586562871839432806),(116,391826912818913288),(119,77077876279861737312895079),(120,783719254499467401),(121,311992929976338370547667189790),(122,1108016364579504230),(123,75566940523918666772398258),(124,563006585048506409),(125,58337681401428164979507352),(126,1117009818529234984),(130,262466260354309245034119086084),(131,9150148076491640676377),(132,36574175462419535453593641),(134,135255903748198),(135,1139531116745236676),(136,572024229395660831),(138,864785694038827049),(140,4464621033075656900646),(141,454911396825079841),(148,837739354041679897),(150,53332488216599),(152,8855464092652247294036),(153,170158465473180467546736421825231422799876),(158,34156213174255427399245861),(159,990909029164712084),(160,7859141738348361744408),(161,122609909063777),(162,74357830065706170340933734),(163,508960090515644448),(164,828731057423163460),(168,314470925970250367427659972614),(171,14462684238689358585862),(172,22541666254865),(176,4612194980716792684564),(181,8006571527915635900440),(182,106114550341785),(183,95668317397088),(184,970576426671518795110937862179),(185,990910129817288800),(186,53332153114649),(187,1080956273908129837),(189,100065759371329),(190,12886286400),(191,1116998271979683988),(192,69826371133531),(193,97858682560520),(195,105565130121280),(197,463903200232415267),(200,101165270777880),(206,118210252169369),(210,105565532790848),(211,1324114368627269666),(213,1071965574308061286),(215,100616656707686),(216,100616522457190),(217,100617059360870),(218,100067035119783),(219,135254628515995),(221,1126017018992451753),(225,116556755902488),(226,172883715394664809134922252139825038114846),(229,8006846278831738691649),(230,38387564223371075929284681),(232,6752269531131325251685),(233,311992325771710000214114377734),(234,9076870060287720210528),(235,14228332628),(236,508962286250303526),(237,4169446102449913290797),(238,8854761450292044595241),(239,9224480051020600803506),(240,11145076283904078092395981117620753546623336972294),(246,36573990994972750305927209),(248,136902083813440),(251,973051398690409051113929097220),(252,4464575992128761897005),(255,53332421509152),(257,490949539156008968),(265,9335106463470297022591),(269,108863933407334),(270,10884146518071693852718),(271,131957435752551),(272,14227767320),(274,828762948092764262),(283,3837125451857222836232),(292,153825576535775970380410001822637191462918),(293,18611342099258987767647473687058432016),(294,122105640140007374858846224),(295,57181517660167),(296,131948912050234),(297,132503030833310),(298,4464440851153048338457),(299,1126018118638256230),(300,7121298991500185829529),(301,135801967935590),(305,9335169524311380041848),(306,563009882509910036),(307,76473302901284455145013375),(308,83023127379993),(310,9150125554644139286593),(311,1117009816449097848),(317,1126015367845797990),(318,20771297054827670959625499527681720324),(320,16980123744),(326,9334908288042920239207),(327,135253219131494),(328,1783494180170465346),(331,906210194015879852349821845550),(332,4685981958661636636710),(338,17114800224),(341,62126769414169),(348,4612122903328390979609),(349,1121528261027111024),(350,120960776315033),(353,563012082607030332),(354,67103352950441142543147160),(355,51131384537110),(356,43866978312270149264300195031229333520),(358,508960090381361169),(362,1085462628153458712),(363,16980582496),(364,50583642480660),(367,138550947848237),(380,46734747738132),(381,571989590349651988),(382,19345137664821423367127046),(383,34636696854548),(385,9224241334399142281360),(386,136902150651962),(388,990910129816895584),(389,4612231016111485255740),(391,959355791273533464),(399,9076766462650938220691),(400,609133602644441523650286543000),(406,4169459613797343404077),(407,16980599013),(408,4169450606599229251601),(409,10872832067),(412,9076761955202013356184),(413,30529029805961730265759748),(414,13221773458),(415,13355991186),(416,14161297554),(418,17114341472),(421,16107044928),(425,6107603012),(426,16711688288),(427,11953940565911115702276),(429,299614436462303205959789813766),(430,15302492357),(431,4989883792747345456834043454193712),(433,21762362033678585266511876),(434,125902470742076),(435,179227241136199),(436,1753287),(437,130855172620390),(439,468430992672546863),(440,20937633113324120518495975431647395846),(441,2150163224646783453100124716187652),(443,3837377673230048346120),(446,38083487868848175575072774),(447,31133492715769044853112836),(448,1783450743219552262),(450,68725315903513),(451,1148556451497967641),(452,13758644370),(455,3800421137436625125407),(456,62128917282833),(457,14698168466),(458,141574580437447696382658189272319711641604),(466,100059450769432),(468,309519164411012166692842487814),(470,121510733242538),(471,116558500888616),(475,15302434957),(477,8412688192240398573716),(478,4169401045560368406553),(479,1783483732595408962),(480,1751925545827958790),(481,1765436344710070278),(482,1841997538375368710),(484,12550856857),(485,100615514816536),(486,53332622811168),(491,140204577882170),(496,12396644407632368042000),(497,12396716465226405969936),(498,12396716473473078755344),(499,17114832992),(500,16980516960),(503,1031444174590025891),(508,995395580791103520),(510,137455464046739),(511,9335178522164785946787),(513,3837377677628765667349),(514,572025878663045180),(517,1126035161068560557),(518,120960776315028),(520,38388006918186353922916412),(526,36573806527532013210443821),(534,1108014715043799218),(535,123315045836203088490758189),(536,1837526928123854914),(537,139103053717600),(539,455617247499285297355916238921),(540,139100770787355),(541,68725584339012),(543,12885884992),(544,756686109782056985),(546,119311441764448),(549,119311441272928),(551,277327586008310771481005129734),(552,119311307055200),(554,16712081504),(556,1117012018962038881),(562,1769972933713297474),(564,35738154770449),(565,120409073926299),(567,1580821749363736642),(568,1751958535203815490),(572,14967054432),(577,17114734688),(580,9335106465118758625376),(584,36573990994972750306099206),(588,121510733455456),(589,563009333223718971),(591,121510330736736),(592,14967087200),(593,140202699579488),(595,1085496715363328102),(596,138553297895521),(597,1135028616763637857),(598,4169450606599229481008),(600,140202699612256),(607,3837377681477190623237),(608,1139536614571597997),(610,12913288357382577635358),(611,122610245099616),(612,122609976205408),(613,14564335712),(615,76166901937214207715287081),(618,1144050660901650529),(619,1144052860462170209),(624,1144052860461776993),(625,508963387439702057),(626,140195785932825),(627,572019279445581869),(628,4362559519),(629,2150158272886626212480041504374800),(635,12953387048),(636,9297717512835426492441),(638,973055026870090689722576289828),(639,116560446890009),(645,116560581263418),(651,756671265435557895),(656,34636696854536),(657,1108016363505762406),(658,16577388646),(659,16712130662),(660,16577650790),(661,17114783846),(662,277331515939669833294700625964),(673,68914380091249301876342808),(688,1134990673343651864),(689,292756517445337105),(690,118761551495316),(692,132507192090726),(693,4464575990481239482406),(701,563003283963379743),(712,262470491963644309505084358662),(714,572025879736918081),(715,9150670558377631498360),(717,3726467505962992566307),(722,311994743918519630106273644550),(726,842268249416818790),(735,46734680629268),(741,572024229798092847),(742,1058448728716058778),(745,140203773485158),(747,140203772993638),(748,153825742628452979832212521878988984991748),(749,92367097765991),(750,18278994567686642974684595030203695110),(751,42374213577169033840686215346713395232),(752,1144046262788374702),(754,17047036030),(756,1130529414847176891),(763,32039744327097051387052036),(770,36573732614434585961635865),(780,8412706206641659936915),(781,170158465473148278385631907805168402481156),(783,136903694680166),(787,1108018015256232038),(799,21103786600415719469222205375257903110),(801,1126015367845847142),(802,50033483800596),(813,8389492795),(814,4612154448317998538788),(818,4612231010613926928420),(823,1080981019430133872),(825,20771479569276702250084003486514790406),(832,855784545454309478),(836,262473817026188621641226010630),(839,1260133678297417650244413267080431723813584900),(841,15089873537195483340806),(843,314473947251642101741538902022),(845,309507981847180723676328042502),(847,3173047162755119988752),(849,277313379838514095941922979846),(850,2535524052635556007099489067450374),(852,2576128490155725788161253572739078),(853,12349014074),(854,262470491963644302907209203716),(856,277330608654923735874344075280),(857,2576138394884965890809283632824326),(858,170161456459292349969437142606721501855788),(859,14610330273066020192322),(860,9777071615334374490116),(861,1053963823135244384),(862,14499438098204019703812),(863,4612154448317998538793),(864,14647012050793696116740),(865,16107511920),(866,309519165812969222643309191174),(867,4464603017027879886921),(868,1139539910153576611),(869,3800358068347996520473),(870,1463728159052103746),(871,3252489),(872,1116958685332807721),(873,563005484933161020),(874,3219725),(875,3350797),(876,14295523481),(877,262470492258837264976979705860),(878,137453047832678),(879,4612231009511999381545),(880,1769946542816641042),(881,563005484933021741),(883,8412580083309285474341),(884,1139479982474174489),(885,17593863921672),(886,3219739),(887,68725986828313),(892,1148550408412930150),(893,3394471157977940434963),(894,14295720083),(895,132506520862933),(896,508963389520060457),(897,4612140935870721400873),(898,97315168198681),(899,1148534466031345748),(900,990910679573217442),(901,1058448728380317843),(902,1144030863786180673),(903,14227767336),(905,53330676416557),(906,3252549),(908,671069331974733836),(909,1472735358306844738),(910,563012082606768187),(912,2576168110887181895000464695066690),(913,954869234747514964),(914,571992890763747369),(915,16711688339),(916,8389353531),(919,436884902009856031),(923,64077237858652898934136877),(924,53332622934033),(925,1139532766214004890),(927,9335169522662314254456),(929,15302074468),(931,508965588745117766),(935,21103969166864883309640132546888278022),(936,9335106465120168116248),(938,92369849565224),(939,139648849559678),(940,125355198398564),(942,9224480039473044013205),(945,828762948092756070),(947,828762947690086502),(949,9372067517708432359526),(951,136346489118761),(953,116556756066369),(954,117658617004118),(955,116559105376340),(957,105563989098560),(958,12215140498),(959,1031441426817589397),(961,120960709206169),(962,7010587004609315938406),(963,108863933456486),(965,68916593709546993598603309),(967,1108016361559580774),(968,572025879736918101),(971,1108018015256494182),(973,4169459615997977010217),(975,1085493418505764948),(976,9335137998565373460582),(977,35737148137497),(984,89070643593240),(986,4464607518428148457545),(990,11342651539),(992,69827377668155),(1002,138549337931900),(1004,311994743918519654298616873006),(1005,8043699254927503499411),(1010,1947311891208212450101384301453332),(1016,9372085526058553942142),(1018,170159130148033018572295523929235346571270),(1020,137455464013971),(1022,1135024216435081340),(1023,9372067502308356718657),(1024,68727060521005),(1025,68726658211932),(1027,68725986828350),(1028,68727060832301),(1032,1053962173263904832),(1034,1139548160853319900),(1035,1026921880983117924),(1038,101709120864280),(1040,68725181480980),(1047,102265454215226),(1049,14295916706),(1050,136903493304473),(1052,125902470783036),(1055,4169432559761368489989),(1057,12483231802),(1061,563012080190693401),(1064,57179973951495),(1069,68726725288027),(1075,619045283134116394514420883558),(1076,53332622680085),(1077,65894279507321682803384404),(1078,140199074922521),(1081,454914145738465353),(1082,990909029164671124),(1084,4612140935321905438793),(1090,1148520721666203814),(1092,9335106465120168443968),(1094,470473738999737561901631340694),(1095,8744788135112649056320),(1098,9150341748867803717656),(1109,1121512863904530516),(1111,117110941827225),(1113,12953469081),(1115,75565759788164616591442071),(1117,4612172464368527310884),(1119,139104060407995),(1123,1031443625975152818),(1162,92366560895079),(1163,9224425999028509573298),(1164,68723839320089),(1165,53332421566496),(1166,62128917159968),(1167,9335119974268372779052),(1169,68726725025851),(1170,1876077),(1173,16980517093),(1175,486445391383207977),(1176,53330676531259),(1177,105009870544956),(1181,14295687321),(1182,436884902144081945),(1183,12349489173),(1184,16175112365),(1185,68725987065888),(1186,14295572633),(1191,9076798002144061595846),(1192,1126035161471426738),(1194,35738154827801),(1195,572010485164728352),(1199,14295646361),(1203,53332622876737),(1205,14161477780),(1206,14295695507),(1208,9076770979996407218326),(1209,1121531561441165465),(1210,136905708183705),(1211,15772459181),(1214,16711606420),(1217,1507491),(1219,1335444),(1220,101715093749800),(1221,139105066459262),(1224,1532088),(1225,1108005918950777010),(1227,12953264275),(1228,12349284499),(1234,7010591510957722460310),(1235,137451705688218),(1236,544992186539212836),(1238,508942496047669273),(1239,68725651243067),(1240,572025878931275821),(1243,16980418733),(1244,1062952328209211555),(1246,136897654161472),(1247,9076667381809868628118),(1248,436895897998401561),(1250,477900472245684997228256264279),(1257,4685981960860727042128),(1260,1139527261474259028),(1261,468414498119122961),(1265,69827377856572),(1267,4169450606599229415441),(1269,544994935452770340),(1273,81915763957782),(1275,1139531116543770772),(1276,563017031214735420),(1277,756671264898981928),(1279,12953542809),(1282,4612172464368527048740),(1283,7932928714643804045465),(1285,4464612024227000295492),(1286,554002134774620196),(1287,37782916828106975730958372),(1288,9371513465539636961300),(1289,328785314464317460),(1292,3837138964855463813125),(1295,328785314934104084),(1297,436889298781020180),(1299,454914145604149268),(1300,454911396825079828),(1301,3837377677627759034388),(1302,454916894383218708),(1303,1121531561575383193),(1306,4169419070954866581540),(1308,486445391383535689),(1310,35738289135641),(1312,508960090381426720),(1313,968375087236694163),(1314,3726625148992582090772),(1315,4169432588350818648072),(1317,50583374045204),(1318,53330676514864),(1321,292766964148150304),(1323,4685981958111746515017),(1324,62128917061677),(1325,16711688370),(1326,508942496047669280),(1328,463926292795432998),(1334,454910297112125460),(1335,972894630655230105),(1336,1728660),(1338,563003284097548308),(1339,106115288596520),(1340,1532052),(1341,12953395348),(1342,68727664812092),(1343,8389402683),(1346,53332421566534),(1347,1531925),(1348,69827377725500),(1350,67626139820100),(1351,563000536661000252),(1352,131949516365865),(1353,50583374045252),(1354,31435797966661147397750805),(1355,2576128491667288936085706539925510),(1357,69827377856604),(1360,1058450378587562157),(1361,8191327264457341984921),(1364,1058443780578132131),(1366,1126004372998037667),(1367,563017030879158357),(1369,468418894219214865),(1371,3726625148994528288776),(1373,1876180),(1375,572019281996062758),(1376,4169419077551936512045),(1377,100058309795849),(1378,292766964148150297),(1379,1121528261026644032),(1380,1117021365079736440),(1381,7083986620201862242329),(1382,508942496181854240),(1384,1507475),(1386,137455463973027),(1387,1067415241073754160),(1388,968380035307593881),(1389,1116958685869711401),(1390,436884902143983641),(1391,572025879736918108),(1394,1507349),(1396,50583239335955),(1398,436871705521192977),(1399,2576128492272046993798200480104454),(1400,9224362949183414984863),(1401,60480119693379),(1403,572024230469492798),(1404,2039991),(1405,684609272277508120),(1406,16711606450),(1408,4686036006802416951337),(1410,4169419077551936348201),(1412,7083837977222755590164),(1413,572019281995767867),(1414,116559172534421),(1416,864783497633628281),(1417,53332018872345),(1418,16711680064),(1419,16711630906),(1420,128657491853494),(1423,18611139252880031170941630281695674372),(1426,1677885447),(1427,16712130686),(1428,1080992568060772464),(1429,609123930057148783290159931400),(1430,69823350923289),(1433,8449171795641484419092),(1434,436884902009765913),(1436,4685981960310971211824),(1437,53332421550100),(1438,83015275585556),(1440,4169459613798752591917),(1441,572024230469492830),(1442,4169401045560368373785),(1444,1053962173263708200),(1446,1212563),(1447,11275272232),(1448,756688310215057473),(1450,12953510036),(1451,486445941138989091),(1453,69826572148783),(1454,69825498406943),(1455,138546988474418),(1457,2147688455),(1459,572010485097603098),(1460,119989060580864306060607496),(1461,427859558866821140),(1467,139096677548096),(1468,1139516267297636416),(1469,292766965087723561),(1470,53330676506672),(1474,292766965087592473),(1475,5704802324),(1476,1581239),(1477,105784551419031454325391380),(1481,2576145827663652890332513010057222),(1482,1499289),(1483,14295695542),(1484,9076798001594171441305),(1485,128657491853384),(1486,571992890830872617),(1489,179),(1490,68725181521979),(1491,954829648503144489),(1494,508942495980527641),(1495,76169189383025538523013145),(1497,138551418626172),(1498,508942496047636505),(1499,6174711875),(1501,1491092),(1503,563017031214604365),(1504,8389304379),(1505,572024230469525566),(1506,3837251568591855493145),(1507,572024230267854907),(1508,1026889991790035040),(1510,292766963879583761),(1512,328785314866995220),(1514,864746659497156672),(1516,172882219891447854267765631997889447329798),(1517,16174817376),(1518,1466426),(1519,3837377677625946963973),(1521,486447590608248900),(1522,277332120402588647808542720049),(1524,499956736397221924),(1525,481942341511651369),(1527,4612235519711112863829),(1528,563003285440004155),(1529,125352446599209),(1531,563003285440045115),(1532,16644464760),(1534,68725584339004),(1535,328798509677617172),(1537,3984965149814021595204),(1538,563012082606809147),(1540,4612194980717128228937),(1542,14295720089),(1545,8412706208291128754380),(1546,38387305919409498479984711),(1548,215510050996295),(1550,828743703685767229),(1552,138550948839547),(1555,1026939476592181396),(1558,3578997148809330630676),(1559,508960090381426753),(1560,508960089911664705),(1561,959368986084155450),(1562,1876053),(1563,572010485164728400),(1565,56219220062686855853195312),(1566,1416249784221313715604778705854924835998793734),(1567,4169459609948582707241),(1568,4058752127208774099017),(1574,990910679707459780),(1575,572019279445483552),(1577,508942496047636512),(1581,68726725304412),(1582,4169428079254102941704),(1583,828762948562657443),(1587,4685981960860659884105),(1594,4612172464368527310916),(1596,508942496182009897),(1597,436884902009708561),(1598,12282175636),(1600,8389353532),(1601,68725987041340),(1602,12953395221),(1603,119988322720105807885680644),(1607,69827377766465),(1613,68726657876013),(1614,1121517267924459668),(1618,119687235224564391571881990),(1619,207996898847158477818741964804),(1621,53331683155989),(1623,69825498669088),(1624,486445941139071012),(1625,15052975561944064507934),(1626,3984965149813551693844),(1627,68726658211900),(1628,563009333223923732),(1630,69827377766460),(1633,59380608049219),(1634,10404391531424638001170),(1636,1121512863769985088),(1638,136897520074816),(1640,1121528257067319408),(1642,139100973129882),(1644,572025879736934462),(1647,68725986951193),(1648,12886114368),(1650,563012082338439193),(1651,130300651741249),(1653,864780199165861952),(1654,436899746289295377),(1656,8412706206641659936916),(1657,454916894383218713),(1671,563005485268705340),(1672,423386199232077855),(1673,121504558719084),(1674,69827176415279),(1675,120960574849172),(1676,563003285440069652),(1677,3984965149813551734804),(1678,4464598510128509558804),(1679,21103786607843360405955800021114101766),(1680,3837377677625947004933),(1681,1139539363417989302),(1682,12550865044),(1683,1116961984874414176),(1684,136901412503648),(1685,125908377247917),(1687,131956697014313),(1688,1053968221517553861),(1690,9298276037813899034733),(1692,136903493476536),(1693,12953395363),(1694,4612140932572992053308),(1695,69827377856557),(1696,68726725287996),(1697,7084410011900531949695),(1699,1499305),(1700,4612140935321771122748),(1703,12953542825),(1704,12550856873),(1711,125352446664809),(1714,131956697145449),(1715,69827377766445),(1717,139103993372868),(1725,129207985799341),(1731,136350784495736),(1733,572010485164548127),(1734,277327888645634573858154684436),(1737,69827377725505),(1739,572010483352567839),(1741,4685981958661636603942),(1743,864791744641966144),(1745,138549807513658),(1746,53330676391977),(1748,3837386685926861209608),(1749,7896044184760928911382),(1751,117110270664857),(1754,35737148137504),(1755,12215025722),(1756,4464575992130372706340),(1757,837769594772398143),(1758,3837377684775725506565),(1760,3837377678728411848740),(1762,35738289020969),(1765,7859177750649753051200),(1767,9933094970),(1768,116558165344314),(1769,16711360660),(1774,119859586490514),(1777,12886155328),(1778,16711852185),(1780,9224353924389826543762),(1784,53330676531245),(1788,105564458917952),(1791,8412706208291262996684),(1793,136903493230745),(1795,17046904958),(1796,139650326012030),(1798,1139548159443837101),(1799,563017030409297997),(1804,101716168212504),(1808,1499284),(1811,12282306708),(1812,11342643224),(1814,16643981352),(1820,490945691871977504),(1823,4464440855001540362265),(1828,101161244467268),(1833,138550881255464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68e41482f30749 0x253c100c48311a9 0x206c22586210946 0x22c02787a90346) (w 0x68e1f487ea809f 0xb3e0bb87ed1362 0x128406389f30845 0x209c314894f12e2)) (q (w 0xc6e22283f307d2 0x242c411829f0519 0xc22146c08b0636 0x18a4219897104d2) (w 0x1114146880b108a 0xfa446c42698116 0xbcc134828d91aa 0x179417680311362))) (q (q (w 0x9a611e8031059e 0x804167c445129d 0x22c13486210946 0x120a100c23d0062) (w 0xfa447342698062 0x238c13488e91362 0xc9c11e804f0402 0x13e0188a530656)) (q (w 0x13e027841d0655 0x93c200877303a5 0x26c414641d389da 0x1b12100c03114ae) (w 0x120c46c88d5014a 0x21bc10088db07ce 0x93c018831d03e6 0xe52052c54709da)))) (q (q (q (w 0x330c2f9818f07ba 0x151c11e858113d6 0x806276809514c2 0x162c502818f0729) (w 0x297411d890b1106 0x13b404a8a610656 0x9a60278a530a8e 0x4fa146c675086d)) (q (w 0x1f9c3378433053e 0x29401882691046 0x294c100854703a6 0x394c14640a5809e) (w 0x120c1f48913104e 0xcd41ca8179014a 0xc433289a90686 0x13b404a83610a32))) (q (q (w 0xc9c0278a5314c2 0x2962a3832b0476 0x63c0fe8cc30729 0x151c195823b014a) (w 0x13c04a8a5314c2 0xe3c227404f89da 0xdd4505858d0bee 0x151c12785190a06)) (q (w 0x140a052c36109da 0x63c01880a50b02 0x151c2768519042e 0x151c4ed8a6106c2) (w 0x13b42a3850706c2 0xd5a04ac4ed012a 0x1a3a052c3350d9a 0x4fe2768349069e))))) (q (q (q (q (w 0xabc0e9cba30505 0x197c31c87f483fb 0x1ce468a8c3c8403 0xa3636b843084d3) (w 0x98404d431b80ae 0xd5e65b859084c3 0xd24690827d080d 0x159c086436d8a96)) (q (w 0x13d40cf829886eb 0x1a42378b8a8533 0x19f409786b28707 0x179c68f8245028e) (w 0x1241bd85011c7e 0x15fc2b8854f07b2 0xe5625c8d10871f 0x17ba0edc4f303b5))) (q (q (w 0x106c05f43998b0a 0xd54254896d0516 0x12aa05fc2b11306 0x1f321c4c3890726) (w 0x7c43d643a79586 0xfae4d787c6878f 0x2c521f8cce51099 0xeb400740bf817e)) (q (w 0x29e4329875d03ce 0x18ec2a143ad84e6 0x14421fdc2db0f8e 0xad615a86310832) (w 0x25d415a83fb0f85 0xeb458b868d10da 0x18ac05f803b164e 0xe1e3158386856b)))) (q (q (q (w 0xad41c389750f49 0x18ac05f803b164e 0xe1e27287a4856b 0x30c5378413184d) (w 0xfee60287bf056e 0x266414382750711 0xfec3e382b70186 0x30743e34389962e)) (q (w 0x114c20d862f07d6 0x29fc66843eb88ea 0xec1f5838907f7 0xe2658b868d0c56) (w 0x25d42b083650f8d 0x2c9c1d684750712 0xd9631580bf0076 0xad41b28bad07f5))) (q (q (w 0x2c9c34683ad162e 0x2fe31580bf0076 0x136215ac1691481 0x242c1ec84b7090e) (w 0x26a1b2c8a50d4e 0x43df43899282 0xfae4198708875b 0x242205fc0bf0135)) (q (w 0x4419f43fb95b6 0x15443e144138026 0xda41b544198f66 0xdae31385690a52) (w 0x216220dc6d111f5 0x2c5220ec8ff0076 0x2352214c90d0076 0x24ac45244358d4e)))))) (q (q (q (q (q (w 0xabc4c18014886f 0x2bbc60a84e28887 0x12dc25d85dd09e6 0x17041ec83df07aa) (w 0xe5460c44538a72 0x18f434b851908ca 0x19dc0d085fb0bfa 0x6042298d9b0cfa)) (q (w 0x17041ec83df07aa 0x8442f643958a72 0x10cc33542118be6 0x2a404f842687bf) (w 0x114e2198cf08153 0x5c1d184630519 0x49426d84df00fe 0x5e0ae80ed0256))) (q (q (w 0x1f2203fc2e90585 0x496315803b0d1a 0x1ecc0928c2f0f85 0x26a092c7ad091a) (w 0xfcc1b4412b8b4e 0x43a146c6430f0e 0x168410985030686 0x10cc1ef8e0d0ade)) (q (w 0x117e31482ce88af 0x1eca230cd7b0135 0x26c22b816b14ae 0xfa43e185c11682) (w 0x100418e84ed0a5e 0xc3a231c03b0386 0x70c12187a50b5a 0x15c24b812288cf)))) (q (q (q (w 0xf0c36b8733029e 0x1194218847107ba 0x17bc59c85f30b8a 0xd1c4fb80ad08ce) (w 0x141428180270686 0x1964200875b0f5e 0x116c04d803b0a82 0x10c60e1873b01fe)) (q (w 0xf7454b86a90cf5 0x119c22943d387a6 0xf760e183f509f6 0x17bc2f985c507a5) (w 0x10c42fd84ef07ba 0x1d6c3d7847902d6 0xec2a081c30802 0x43a1eec45b0136))) (q (q (w 0x70c27d83dd06ba 0x84c2b784630f66 0xf7c2d084331c1a 0x43e0e1831d0136) (w 0x3fc22b82db0155 0xbcc33d84af0e76 0x10cc70682130c82 0x70c18e83df0b42)) (q (w 0xf7671487a48157 0x1ecc1e985f30486 0x19e42de80ab02d6 0x1eac32082f316b6) (w 0x1684109845b021e 0x1ebc1ef8e0d0ade 0x10cc200831d0eb6 0x26c01d85410386))))) (q (q (q (q (w 0x1e9470c89908157 0xec0e184010212 0x2ae05584e70f56 0x2ac087c3e90f85) (w 0xfd42ce82668157 0xc743d486dd0a1a 0x17040e180ab0f7e 0x8f43d9854d0bde)) (q (w 0xec2b785b10136 0x2ac3df83e90f86 0x2ae05587bf0a1a 0x1eac1798c7907b9) (w 0xb6c08780ab0c9a 0x2ae055864d0f56 0x50206cc0d90cf1 0x1a6a087c1c3053e))) (q (q (w 0x278c2c787af0eb6 0x2ac3e382e7173a 0x43e3d4810f0f4a 0x16443e1857705a9) (w 0x1ebc0a7815f0752 0xeac087809b0eb6 0x18d4331848113c6 0xc3a0a0c0ab0f8e)) (q (w 0x26c0e18a791372 0xbcc3d5856f021e 0x5041958327044e 0x43e05587c713c6) (w 0x18d42e582f50821 0x1f1c3d7810f0283 0x2ac2b0410f8156 0x1a4c19540ab821e)))) (q (q (q (w 0x50431a8085085e 0x18d453e80aa810b 0x1bf40e1410f85d2 0x16ac26a415f8f62) (w 0x57c007849d117e 0x19b418e864d04e6 0x2ac01d862b0386 0x57e04d810f0f8e)) (q (w 0xb940af82db0f55 0x58c52983dc82bf 0x38320b5c0ab02be 0x7ac08587db0ea2) (w 0x2ab416882d3019a 0x43c3e382730c9a 0x24cc0e1816b0136 0x2aa066c15f0156))) (q (q (w 0x3343d582f31262 0xd3c5468e0e819b 0x57e14f8762821f 0xa043e480ab0f59) (w 0x6ec30a40ab87ce 0x33434387c882d7 0x99e10a837c8377 0x1eac1888afb0bbd)) (q (w 0x225406687c90c8e 0x6ec3e182430c56 0x2ac0b18d470f4a 0x6ec3e1824316fa) (w 0x6ee0558d470f4a 0x6ee0dd8b890f59 0x1eb216ac4fd0785 0x1a743e483ab819a))))))) (q (q (q (q (q (q (w 0xf4e0dd87c50d0a 0x14940dd43dd8f52 0x10463cd809a8377 0x13aa217c3c50e61) (w 0x56420482f908fe 0x26dc04d42f9816e 0x19e033824c8863 0x9362b785b10821)) (q (w 0x1f621f7c3ef0135 0x19843318557092a 0x104631d82e30e52 0x2f0a229c9970fa9) (w 0x44c26d44578c7a 0x44e2598b671676 0x118e406806f0fa1 0x26a102c2050135))) (q (q (w 0x2aec47c41e583ca 0xd5420088a1145a 0x119e05b800110ba 0x10d469d866f14f5) (w 0x34ec00a443588ce 0x334221ac4350f86 0x10d442e862b0076 0x21e461a88f888cf)) (q (w 0x10a415288e31142 0x28bc233862b086a 0xaec30b886d0f86 0x119e31584350852) (w 0xaec233897311a9 0x10a443687c30c2e 0x26a15dc4350c56 0x26e404d4207840e)))) (q (q (q (w 0x119e1a4861a886b 0xd2e46a80010695 0x1f0a021c043046d 0x8de411834b172a) (w 0x1f0a1a5c44310b9 0x9d400a44439166 0x208a00ac7c30886 0x8bc0e3444398fa)) (q (w 0x1b3c26f81570096 0x1ac4280835108ca 0x2a3c63d8bfd001a 0x200c0878d490cce) (w 0x2a5468c400d890a 0x97c04d404b890a 0x97612e809a838f 0x26a12fc5b10135))) (q (q (w 0x82c04d446d8b56 0x11be2da809a8417 0x26a23cc5b30135 0x7cc0f742098412) (w 0x79e0f3809a83df 0x26a24bc59f0135 0x7cc2db44a18b42 0x7a60f4809a8953)) (q (w 0x26a0f5c1eb0135 0x2a8404d41e383c6 0x94e129809a896b 0x26a25cc88d0135) (w 0x21ac04d425984b2 0x4560f981148987 0x26a266cd2b0135 0x130404d44d3955a))))) (q (q (q (q (w 0x13662e6809a8983 0x26a205c40b0135 0x98c04d44e592ee 0x7ce0f986e684c7) (w 0x26a273caa90135 0x223c04d43ff87fe 0x13ce385809a89d7 0x26a253c4a70135)) (q (w 0x16b404d400b8016 0x14063bf809a89eb 0x26a007c00f0135 0x1fc404d451590ce) (w 0x1476364809a8a33 0x8da04dce0d0135 0x2bf4406451f8802 0x14c6315803b0c22))) (q (q (w 0xed61da83b90841 0x1fb21dcc3550a61 0x17944de87c91096 0x79c6f445318772) (w 0x210c171871c8a6f 0x105c1f7841d0a6e 0x184c1aa862b0eba 0xfbe53883f707ea)) (q (w 0x25f4315803b1a51 0x105c4be880c882f 0xfbc30a441786aa 0x2c522a1c5310a6f) (w 0x2e94489455d86aa 0x18ac2ae82d70076 0x1d5c1f78ad48abf 0x236c06180c10a62)))) (q (q (q (w 0xec4898b270abe 0x10a416b84170aba 0xfbe22a862b06aa 0x9cc46d8de50a85) (w 0xec59382d71226 0xd5421483ef1086 0x1ffa20bc4550c56 0x18ac01d84170802)) (q (w 0x18ac1f786aa882f 0x28e05183408a63 0x1854286865709d5 0x2c343c8841d0146) (w 0x218c0f882730c56 0x14c43168a790802 0xfbc42184550852 0xd5420b88610c56))) (q (q (w 0xee429b40a385ae 0x28c42982830c5a 0x9cc20b886310c2 0xd5421483ef1086) (w 0x28e31582d708aa 0x14520f8c3ad10b1 0xa9405142d78ca6 0x1f1c5a2890a8147)) (q (w 0x1fac05186850d1a 0x1a143e3886d1bca 0x210a1a0c62b1bca 0xec59383d70816) (w 0x290445243ad8c56 0xeb416d83408773 0xeb60608b4c8683 0xb5a1ebc0c3061d)))))) (q (q (q (q (q (w 0x29fc05142d784ea 0xac3d843418682 0x102e419861487df 0x210c139865305ae) (w 0x18ac01d8b270682 0xd06520889c85af 0xd841bb8a8506ad 0x207c40983a70a66)) (q (w 0x1d94407881b0f52 0x209c234872f16f6 0x19444a84357870e 0x4600883ee86ef) (w 0xd5e31583571085 0xe1e307800f1065 0xd5e1ab82e9104d 0x49441182b51025))) (q (q (w 0x209c1ab848d0712 0x1a1416b831d0146 0x111c04580de856b 0x185206fc3f3193a) (w 0xad21abc653070e 0x1a1405f82d701be 0x2c9c1bb83570146 0x2fe57c862b0076)) (q (w 0x21b406fc1250f8d 0x18ac342831d017e 0xfba05fc8350146 0x2fc13a82771bca) (w 0xfd420a83fe817f 0x18ac01d8004824b 0x296c58a4005817e 0x1ffc002cba3000a)))) (q (q (q (w 0x4fa05fc62b0076 0x25f43d4413f86a2 0xad66708dd30002 0x22ac11b8c051b9d) (w 0xec00288db0d1a 0xad667082b50c56 0x37a16bc0051575 0x338400280a309fe)) (q (w 0x18ac386868512fa 0x234206fcce1000a 0x261c40b41f183e2 0xad406f82b705ae) (w 0x14062407180e2 0x2292038c0e300e2 0x1fa06fc84d0d3a 0x2b4403842b5891a))) (q (q (w 0x260c39387b080e3 0x265c5e087d485af 0x1a744c182d70e46 0xee216bc071000a) (w 0xd46051848702c6 0xd441abc2e317e1 0x1434682370146 0xb5c1e380bf0d0a)) (q (w 0x6411b435180e2 0xd4446c848d02c6 0x1a14002868d0146 0x1c416b83c7017e) (w 0x381a00cc62b0d56 0x2062038c62b0076 0xac4051c80d02f6 0x1400c82a3056e))))) (q (q (q (q (w 0x66679884c800b 0x2ce1f680b30811 0x15b205fc54908cd 0x4c008417b83d2) (w 0x7a636187e68023 0xa8e3d98001112d 0x236215bc53f1881 0x1de216bc7c70002)) (q (w 0xb6019802d156e 0x1a9c019c0711629 0xae43f640718d1a 0x244c315803b0bca) (w 0xec3e484550d32 0x1434680710c56 0x1c43538b1480e3 0xbfc02286a280e3))) (q (q (w 0x1161078a1f01da 0x20a215cc2e714a5 0x2bc07343519712 0x2d540bf40cb8196) (w 0x1fb40718a11015a 0xdde03888290bca 0xa2209cc1390989 0xf921d3c6111316)) (q (w 0x56c1bb4087810e 0x3a605780e88773 0xee61dc8bdb10c5 0x64c2c582eb141d) (w 0xddc0ae83b8878f 0x260c675828486ef 0x38fc1068066850b 0x1432033c3db04aa)))) (q (q (q (w 0x38629380e106ea 0x1daa106c2e70d7d 0x16421bac0711a72 0x15c42bf863f0a42) (w 0xdc4e98245037a 0x2afc1ca81810342 0x3201bc52f0b82 0x346a006c5490002)) (q (w 0x1920dec54115ca 0x8f43624245890a 0x304015830e8773 0x29e427a830f8186) (w 0xf96187828887b7 0x3c1f243ff84e6 0x496307812487cb 0x72628e81c909cd))) (q (q (w 0x329a1c3c3f5070d 0x14142818197031e 0x105e17386e2882b 0x81a20ec0c316a9) (w 0x9fc2f48303038e 0x26ba0e3c51303ce 0xc744c4420785c6 0x15f424982008607)) (q (w 0x2d5c10e81a68403 0x64c0ec8be917d6 0x2cc10041a78b02 0x8061578e0883b3) (w 0x876056811d143d 0x12c203819504f9 0x260c187404b890a 0x10a614482bf04fb)))))))) (q (q (q (q (q (q (q (w 0x111e1bb884b1219 0xd4443185e50fda 0x381c3e444559226 0x2b45ff445588aa) (w 0x381c3e4817f08cf 0x17943f6862b063a 0x345a262c8a700c2 0x5740568a4108ea)) (q (w 0xa0452383431446 0x131443188ff0a92 0x229c024806108aa 0xddc48685e50fda) (w 0x13ac01c87c889d7 0x13ae262886311b6 0x1ba40248a470501 0x13ac1a482010f92))) (q (q (w 0x229c22a84c510c6 0x17943f688ff0a92 0xaac28c420180c2 0x804431800111b6) (w 0x11563e48377121a 0x11ec2f985570149 0x29041ec8c3f148e 0x57448e88a70092)) (q (w 0x236c28c82391432 0x1154140820109f6 0x1f241bb890d0a9e 0x18603085e50fda) (w 0x1f2422a89c10501 0x229c03085e50fda 0x10cc20640619c0e 0x1f22052c0c308a2)))) (q (q (q (w 0x218c4148b95088e 0x1fb4030891306a2 0xaa411240618bca 0x8961e885908403) (w 0x28b2019c1fd0065 0xd6c24842a9815a 0xd6e152803286a3 0x10941bbcad50679)) (q (w 0x17ec36d8502884b 0x19743308495032e 0x320464d858b082e 0x111e37787a4832f) (w 0x1fac2238a770fa1 0x2161738084888f 0x1fa422ac07103d1 0x131601d885e88f7))) (q (q (w 0x203440c80211045 0x1f7460487d68043 0x13ae0f487eb0fc6 0x45611a811510b9) (w 0x1f72017c44b005d 0x191227fc7d10002 0x15e42824515816e 0x15244fd44ef89de)) (q (w 0x6ac29483688a33 0xfb453641ab8f1e 0x6de31481b68a3b 0x178c5ed84c51a4d) (w 0xb5c43044c580e2 0x131c162847285af 0xec2a98812858b 0x1dcc5d3447380c2))))) (q (q (q (q (w 0x195c5cd44c78076 0x20c2216c42d00fa 0x1b74138842d0e4a 0x14942a98a910712) (w 0x131c1f9803b0a7a 0x15242a9889d00c2 0x154c44c80610076 0x10b623980610076)) (q (w 0x2292290c4751b25 0x9e44c9452987d2 0x9e45e3883084f3 0x16e403e8b9b07ea) (w 0x2a441b4810d0f2e 0x1494216842b0aa6 0x18d401d853d08e6 0x9e603084c700c2))) (q (q (w 0x9e401d8553086d 0x153c2a988a100c2 0x1b7213cc0610076 0x2272216c3f50c96) (w 0xec2a9854904f2 0x359c1c4427980c2 0x10de548806117e6 0x213421b8bdb1521)) (q (w 0x229221bc2790aa6 0x10dc54884738d42 0x10de13c8553109a 0x1c421f86a1121d) (w 0x228a263c43704f2 0x3334484453181be 0x10dc13c85310aa2 0x245445044c7898e)))) (q (q (q (w 0x106a298c1b90a7e 0x209220dcd2f00e2 0x10dc5fc453380e2 0x43412d85328a6f) (w 0xb84421425b86d2 0x96c12b8d410cae 0x165c26285f50a6e 0x1dbc263856f0256)) (q (w 0x96e21b841b00e2 0x1432170c1b50ad9 0x96e21b841b04b6 0x154442682b106e9) (w 0x96c29883fb04f2 0xdd2262c4370836 0x106c13c84c5158e 0x96c298843707f6))) (q (q (w 0x2e24412425b9576 0xdd621783e284f3 0x96e21b825b0835 0x20921fdc8731145) (w 0x3024451441b972a 0x114424c8422885f 0x11dc089443787ea 0x11de25180608227)) (q (w 0x112251c48300c1 0x24641958897150e 0xfa446c82e90f02 0x1840e1823702b6) (w 0xc92022c2370906 0x5040b281530d46 0xbcc4378781064e 0x1abc2f1883705ba)))))) (q (q (q (q (q (w 0xc74315866d0cb2 0x70c07180db0386 0x190416e866308ea 0x276206dc83705e6) (w 0x506192893d0486 0xbcc0a082db106d 0x820a0c8d9106e 0x5043ee81539a8e)) (q (w 0x23641f4831d0582 0x31e41d780aa8283 0xbcc46c89d90282 0x50449e81c28283) (w 0x37440a0c2db05e6 0x2f456280aa82cb 0x1e7c26a82e502ca 0xec315831d0cda))) (q (q (w 0x13cc244416591b2 0x20dc0b284c114f2 0x1e7c26a88d90282 0xec315831d0cda) (w 0x206415080c482cb 0x261c04042dd82ca 0x9cc0b2828305ba 0x59646c8141106e)) (q (w 0xb761ce83a10a11 0x287c07580930d3d 0x6fc0c140938092 0xb7404983e28307) (w 0x137c1e0872b0306 0x19ac23a89571b16 0x8dc4ec846d02d2 0x90c11a822f0482)))) (q (q (q (w 0x70c468864d0f02 0x2364336825b02ca 0x24e0a0883704e6 0x2b4616856306e9) (w 0x24bc06943758512 0x15bc23685f50c52 0x11d425b88bf119a 0x19b412d84df09ba)) (q (w 0x23340db84c281a7 0xf3416e84b70326 0x206406983750736 0xbd417b8cd505a2) (w 0x135456e85e305da 0x19343c0831d02d2 0x18ac0b281c311a2 0x2364336825b0076))) (q (q (w 0x24c0a0883704e6 0xca421c812281a7 0xe8c14480ad02b6 0x9cc2bf85f3073e) (w 0x313c17b87e4836f 0xa24056815b0652 0x34c4ec81b704e6 0x59446881c30126)) (q (w 0x50441b866d04b6 0x7ac2b641b791b2 0x15bc2dc866b0912 0x4240db85f30be2) (w 0x234404980d313b2 0x19b418e825b02ca 0x50441b864d0076 0x36a049c70f11b2))))) (q (q (q (q (w 0x1abc2f184e1008a 0x196401d862b0cda 0x1e2a022c31d0126 0x11602280931576) (w 0x11403086ef0905 0x11438380608127 0x27c077888481a7 0xb4c713829f007a)) (q (w 0x1f7206dc65304e6 0x56c40c80db18a6 0x8dc022806105d2 0x301441b40d381a6) (w 0x2344049823701a6 0x1d4c01282968127 0xf541e083c50e22 0x17bc25682f105de))) (q (q (w 0x5a41218add0be6 0x1e04387854113ce 0x11403083e7106e 0x17ac16d8b3481a7) (w 0x191c335847509be 0x1841f38169106e 0x2364069856f008a 0x5a4566870e81a7)) (q (w 0xa24050877681b7 0x28617684d304e6 0x3be09d886905fd 0x11403086470141) (w 0x236411b80d301b6 0x2364022806107ce 0x18404988d90d0e 0x235a049c8d1008a)))) (q (q (q (w 0x24e04980a1800a 0x320465b8d0f0635 0x7e53a8127003e 0xf9a049c0930441) (w 0x1140308a5d02c6 0x1b12069c09305ca 0x236411e886f0f02 0x234404980d30a82)) (q (w 0x8dc02284a281a7 0xb9c0cb40db81a6 0x49c34388d8824f 0x21bc29780db0062) (w 0x2344049804500c2 0x18437c80d3046e 0x36e0698237008a 0x114093c68700c1))) (q (q (w 0x36e06d88188283 0x1f740a086df11b1 0x2344069823701b6 0x1cdc15240d38126) (w 0x34c46b807111aa 0x11403088d10126 0x8040af40459576 0x8d42a786c48127)) (q (w 0x1f61c6807c81a7 0x18206dc25706d1 0x129404d414187ce 0x1f1403887c28137) (w 0x11e424b801082bf 0x374264843c82cb 0x12c403040dd8c52 0x6de1ce844e832f))))))) (q (q (q (q (q (q (w 0x70e11782ef0645 0xaea100c04510a5 0x1dcc022422180e2 0xa5e002841a84b7) (w 0xf215dc0451991 0x18a418f403d84e2 0xce342803285a7 0xe1a16ec5990f41)) (q (w 0x1a84100431b84e6 0x3e13f800e863f 0x19e20a2c29f0289 0xfdc30c427f8c6a) (w 0x7600e804c8647 0x1b6a026c30101f5 0x153452340fb866a 0x43e247810e86eb))) (q (q (w 0x35021c3c54f0f35 0x14214438d85d2 0xdce5db83728737 0x1a3a164c54f0591) (w 0xba41d4439f8c02 0xe0e5c383828747 0x1821d4c65300c1 0x188403043af8c46)) (q (w 0xf3632780608783 0x1821f3c65100c1 0x1a4403043f78a56 0x10a634280608837) (w 0x18221cc68b00c1 0x1a54030444f8cfe 0xc4618880608907 0x182053c0a700c1)))) (q (q (q (w 0xc3403044978baa 0xc1e1838060861b 0x182256c5d700c1 0xc5c03044b189a2) (w 0xc5618a8060862f 0x182189c31300c1 0xa9403044c18ba6 0xd161a28060854b)) (q (w 0x1782030c68300c1 0x19b435744c38cda 0xc663368318898b 0x135a263c66d09c1) (w 0x19b426a44c98cda 0x29c27687b489a3 0xed46ff44d58b72 0xc4403044d787e6))) (q (q (w 0x61c14344e18752 0x138410f82d0830f 0x3774168421f8622 0xa1e0f5839709b2) (w 0x14540ac82fb05a9 0x218216acb5b016e 0xd21cbc85d07d2 0xec201ac1a90186)) (q (w 0x16342458055068e 0xf34209810c80ab 0xf1a0d4c3f707ce 0xebc30a43b18a92) (w 0x138600888108827 0x199a279cd3d0545 0x7b4452451585d2 0xb3a0f6c7eb11fa))))) (q (q (q (q (w 0x112295c4770782 0x14c606680458002 0xa2a028c41f00a1 0x9f60dc8e5304fa) (w 0x36bc413453384b6 0x14fe49d88268a6f 0x119c5a8454384b6 0x14cc3f585430f8e)) (q (w 0x15642c945338076 0x9601285090a0e 0x2292283c4d3061d 0x141c53c45338a66) (w 0x14241a386a88a0f 0x25c01d854709de 0x25e17b82f50786 0x25c0fd87190511))) (q (q (w 0x1b0c11d83e9195e 0x141c17282ab0656 0x9cc66a815b01fe 0x1d9440783a50c9a) (w 0x351c4098dbb103e 0xbcc176853304b6 0x119c06640978372 0x1f3c71080ff8186)) (q (w 0xe96179825b1062 0x13c07380c70d01 0xb9452987d70fc6 0x3884056830f09a6) (w 0x19345ca80cd02b6 0xbb412d803b074a 0x9cc07f8288809f 0x13c40987cd1b76)))) (q (q (q (w 0x13e299825b012e 0x134c0f5846b0425 0x9cc3268cd505a2 0x7ae1ff825a812f) (w 0x2b3423680ff1141 0x33424e815b0cd6 0x7ac4c386d9001e 0x14cc326804f04b6)) (q (w 0x7a2007c04f1b8a 0x37c419283e9047a 0x12741f241eb85ca 0x7ac139846d117e) (w 0x193412d804f001e 0x295c3ef43258a66 0x351c13d87d70fc6 0x81402c806d1a86))) (q (q (w 0x79c5788329044e 0x334040821302b6 0x257c0b983230942 0x7a4268843307be) (w 0x26c1ae8097064a 0x9cc00781eb0636 0xec315831d0c9a 0x3e027853304b6)) (q (w 0x114402cc1290199 0x10cc1c583f51826 0x12841ef406d84b6 0x257c02c40818c92) (w 0x204109809b0c22 0x134412d831d00da 0x16601d862b063a 0x1641f4893100d5)))))) (q (q (q (q (q (w 0xfa40ee405983d6 0x1ae418893105b6 0x56c5968acd1081 0x10cc2118451019a) (w 0x6e4220406d87d2 0xeac63e880a812f 0x29c40368931012e 0x3c02c806b01fe)) (q (w 0x13c299825b063a 0x13e1ce80fa801f 0x1ff202cc44509ad 0x794168406b9306) (w 0xa9c4c1845280db 0xf341708522812f 0xdd2066c3f70982 0x9d41f741298092))) (q (q (w 0x1520eec0e304ee 0xea4283405587a2 0x7ae0ae84da83cb 0x207a102c11104d1) (w 0x774144426998fa 0x9a613487bf05a3 0x6e4170c413057d 0x207a191c3a7063a)) (q (w 0xc8c3f183259a8e 0xc3c13a8983024a 0x23f400780050186 0xa8440f432384d2) (w 0x7c405e87591306 0x2f618e82690646 0x1b61d4831300d9 0xc740f8c74303e1)))) (q (q (q (w 0x2272189c93b04d3 0x9ac1658117143e 0xfc2ad80cb0d82 0x12041c085910cc2) (w 0x8bc12082f1092a 0x1e344aa8a3d0cc6 0x56c17487e310f6 0x81a08bc0bd0c76)) (q (w 0x2272165c30908ea 0x237c3f182cb08ce 0x2f43778269022e 0x104a08bc3130f7e) (w 0x3882165c6330c6a 0x19842b78435061e 0x9c44aa82270596 0xc4c3df80bd05d2))) (q (q (w 0x9a408b883d0636 0xa4a05ec325103e 0x36d405e4117862a 0xd0447c426982c6) (w 0x3c0b18475024e 0x349441e42cb91fa 0xb2c15980c314fe 0x23e2134c2690fc6)) (q (w 0x23f400781270556 0x2f413487bf0dde 0xee2165cbc904d3 0x21ec3c682cb1abe) (w 0x9a421988fd017a 0xc4e06183ba8597 0x10cc47e8a890595 0x2f4172847504d2))))) (q (q (q (q (w 0xb2e49d881e84d3 0xb2c18ac9550f7d 0x2f417287e3046a 0x246417b86a4846b) (w 0x255454484950902 0x2f4172887b0f1a 0x72c2114323801e 0x1efc06182b312d6)) (q (w 0x3c13482350646 0xc8e52684508397 0xfcc0ad8b3d0879 0xe9c30a43258782) (w 0x1114194c6ef11fa 0x1efc0ee80ad064a 0x72c1e083f30596 0x297409388f8864b))) (q (q (w 0xc9418486ef11fa 0x56c13480bd05ca 0x9a60e582cb0f7e 0xf04134832908ed) (w 0x1efc0ee81cb07e6 0xc3c71342698596 0x25b43ac43098672 0x72c14f83af0672)) (q (w 0x207c13482350596 0x23f20e5c31d03e2 0xcc03888f91012 0x2f40e588fb06b6) (w 0x23e411e82e5062a 0x2f40e588fb00e2 0xcc5c488588067 0x17041cc4033903e)))) (q (q (q (w 0x9cc03640bd8a6a 0x50e0a1821e8397 0x1ac20f8c3110969 0x198c26f86370742) (w 0x12346a08c7b1906 0x36f4099421f82c6 0x2032099c60107da 0x31f4409423598fa)) (q (w 0x11c4378819884d3 0x140c5f1802309e2 0xd242a38d1d0a12 0x6e1a4801a8047) (w 0xda41e78477005d 0x101c147835f08ea 0x7041fb84030336 0xd242a48db91456))) (q (q (w 0xcc2c081ec805f 0x21545ea8a928333 0xb2e05587c683db 0x6c218ac1410fd5) (w 0x2345518ceb0116 0x203413882a1140e 0xcc0f684770896 0x20aa046c2010926)) (q (w 0x30c11a41ed85c6 0x2132046c08d046b 0x21243b6832586da 0xc4426943298926) (w 0x30415f877b0683 0x9cc1d482890506 0x2c54084865b1056 0x10fc3d683290402))))))))) (q (q (q (q (q (q (q (q (w 0x234251885d0afa 0x504430408d8066 0x192046c08d0653 0x1fa032c4930afa) (w 0x47c549407f8926 0x209a1aec3491452 0xd7e63c82ed033a 0x243a1aec35d1149)) (q (w 0x239a1b6c35b00fe 0xd7611b807f06ba 0xd74629811b1149 0x46e11b807f11ce) (w 0xdcc360811f0a39 0x5bc0178195031a 0xb6c422827300da 0xd241a986b70486))) (q (q (w 0xdb4248857f0ae2 0xd7c3ce88a51116 0x46c11b803300fe 0xdb403f81990066) (w 0x2340a084a3046e 0x13ca017c0330402 0xcc16582e90926 0x2341008001005e)) (q (w 0x1b624a86d2805f 0x46e41687690b21 0x202c2748b7b0b21 0x11a46408cb7181a) (w 0x203c3b282e900da 0xbc04680331276 0x5bc0a0853e82df 0x9cc1cd416f805e)))) (q (q (q (w 0x66642587c4832b 0x15140cc820d0009 0xd4e1528d268333 0xd761d4831b0c29) (w 0x6641a9435f875e 0x666046803302de 0xdb61f383cd0021 0x1ec21b9c71d0f55)) (q (w 0x4244d384d30152 0xea4188834308ea 0x212c1b9830b0cce 0xba4200857d0082) (w 0x9c41ae40418066 0x32042c840a9875e 0xc9c33082f10aee 0xdce31d82e900da))) (q (q (w 0x9041b9835d1081 0x220c174832b045e 0x56c6da81dd0f2a 0x128c3e18823075e) (w 0x5bc01981990082 0xe6a020c08d005e 0x56c0ee802f1b6a 0x2340b780410596)) (q (w 0xd760a0890e8333 0x2eba1b9c7a30595 0x504251890b0152 0x104165808d005e) (w 0x1041b9819902de 0x2d22017c08d02de 0x34f43eb40418942 0x23624982e90066))))) (q (q (q (q (w 0x8040b7c93b0f99 0xc5401787d1011a 0x1c743e7408d805e 0xbc405c40a98152) (w 0x1f3c4aa8a3d041e 0xcc3af80a906be 0x77427f839b02b6 0x1f44174808d0f4a)) (q (w 0x2360178315005e 0x14643af87d30771 0xa9425187e903d2 0x23401787d10066) (w 0x8a017c02f062a 0x151c601843b091e 0x2a4c23140238692 0x103a046c4930692))) (q (q (w 0xd2404687ad016e 0xcc42684930372 0x2a61a48e48811b 0x1dea05cc1ad022d) (w 0x389c1d783390182 0x6660be802e822f 0xba05cc3af0171 0x8c15141ad9a8e)) (q (w 0x1fc41340238afa 0x8c3e2407f972a 0x1b0c03f82cb0f5e 0x40dc82a50946) (w 0x1bc41340238402 0x8c0cc407f8856 0xfea011c033005e 0xcc1ad88e50926)))) (q (q (q (w 0xbc41ad890e85e3 0x6e2a3801a85e3 0x6c06b43159026 0x6640178033062a) (w 0x16040de40d785e2 0x1b0c26a810c862b 0xda404a83f7062a 0xacc45288e70692)) (q (w 0x66401782f101ae 0xa946c340958066 0x1bc40940d7805e 0x6c01780950856) (w 0x35c03f80330332 0x8c100802f012a 0x1fe15287c480df 0x6c15140958002))) (q (q (w 0x8c03782cb012a 0x66410080010066 0x8e15981d28037 0x80400d80010156) (w 0xc4a00dc02f0332 0x6c017806f88a2 0x35e0028e2c812b 0xbc0dc82a51c59)) (q (w 0x2540d687a88547 0x6b652e86c2812b 0x79409d81371b55 0xbb45b181730786) (w 0x11d41a1833508ca 0xb0c185806d064e 0x18ec31b8233048e 0x27e419585fd0c72)))))) (q (q (q (q (q (w 0xc2209bc15b05d2 0x128c3614233875e 0x128c0d64137826e 0xa8c174815b026e) (w 0x6c019802f0332 0x664017827d012a 0x1f1200dc1410036 0x2b22017c005052e)) (q (w 0x12645644095879a 0x25c4134137893e 0x58605b8160812f 0xd1400d41998926) (w 0x6b66a788428037 0x2132151c3b51825 0x2cc25f82f1817e 0x21842498549021e))) (q (q (w 0x1db4424843f0fa2 0x151410643098402 0x136c09d8acc8617 0xb2410b859102ae) (w 0x17bc14884650d9e 0x200c557885b059a 0xbc0878517176e 0x12141858c090afa)) (q (w 0x209c0abc2430a8a 0x178c27583090402 0x1ac210bc0330036 0x137c69e8c8318f6) (w 0x2edc401816305d2 0x209c1008485021e 0x6c18482170f9a 0x134c6cf42178066)))) (q (q (q (w 0x20ac1d883a90622 0x21843d6849306ae 0x6c019843f0fa2 0x121420b42918402) (w 0x133c11b4309805e 0xbc184890f00e2 0xa44100801b0066 0xba410f4309842e)) (q (w 0x2edc15081490692 0x3210fc157090a 0x2edc10f875b05d2 0x242006c48502ae) (w 0x9ac2cd8dc10ab6 0x239c0cd818d16ae 0xf0c0ce82930d7a 0x70c176832b18f6))) (q (q (w 0x211449882db09d2 0x58c25f80b30792 0x152413883af090e 0xb5c150888b0f3a) (w 0x6c0198309001a 0x3610b82910402 0x1e941e48bf70f9d 0x80400d800d0fd6)) (q (w 0x208a006c2170522 0x18520abc82500e2 0x372c00d419d87ee 0x85e00688610f5a) (w 0x8bc2c88135003d 0x200c1958c7b1a1e 0x58c17488071902 0x26bc405401f891a))))) (q (q (q (q (w 0x6c606848d05d2 0x4d63d48217001a 0x4d609a893b0019 0xbc0af8ac10f65) (w 0x1524106801e82bf 0x4d43d7875b02be 0x7e10b801b0066 0x7c09ac53f0f8d)) (q (w 0x5bc3d2401f801a 0x36006801f02bf 0x43c03481590d61 0x200c05b89c10332) (w 0x7e246815d09be 0x80418d82e10505 0x20ac1d48273003e 0x12342a483c714fe))) (q (q (w 0x6c4248b15087e 0x43e019800d01c6 0x137c401804f18e9 0x40c0f0404f90b6) (w 0x1bbc00d41038c02 0x7862c5838c82df 0x43e006816f021d 0x5be430839b05ad)) (q (w 0x2d5c28281030d79 0x13a41e18a0d1962 0x40e2a482db16f6 0x8360248b2b04a9) (w 0x834012848b1c71 0x1c543a480258206 0xbb41c083c50306 0x314c1958bcd16f6)))) (q (q (q (w 0x211416d893109d2 0x774445879d06be 0x15240b4803f0002 0x14487801b0066) (w 0x40124103875e 0x15240b4803f03ba 0xb5c081816e804b 0x3443081dd01c6)) (q (w 0x43c4308da5021e 0x1bbc3f541038036 0x6c00681030fa2 0x9c41508284801b) (w 0x43e6f187ac8207 0x5be21481271211 0x704164818d0d71 0x2edc16d813b04ce))) (q (q (w 0x30c456682cd097e 0x121c52689670166 0x8dc121851702c6 0x100401781270a92) (w 0x43c006801b0066 0xb6c1398c3a8383 0x19a420683230512 0x90c01985490ade)) (q (w 0xfe433542178186 0xe9c0618c7d042e 0x5fa10bc01b02c6 0xebc1e9421f861e) (w 0xbc10b87a9045f 0x3408781c10402 0x1f0c0618442842f 0x7041008127042e))))))) (q (q (q (q (q (q (w 0x2b0445141c1801a 0x7046d2801a842f 0x2eb4421410f821e 0x706002873f03e2) (w 0x704335895104c5 0x38c1cd83af074e 0x410081dd001a 0x706087843f000a)) (q (w 0x7020a1c14319a9 0x10fc00d82430e26 0x2c220e0c00d02de 0x18ac0ae817f015a) (w 0x43c00d80e304c7 0x13b408c42678382 0x18410c82150982 0xe4400884af06fa))) (q (q (w 0xe9c23a849d03d6 0xdc2030c2ed01c6 0x184335856f13ce 0x3bc16d839b075e) (w 0xcac28b82010136 0x7740b48acd0486 0x341d382670002 0x70407180330a92)) (q (w 0x92030c10f0036 0xbb40c187170e92 0x24c45268469078a 0x77416d81c3170a) (w 0x3352012c16916c6 0xc440158b290216 0x9442081f10682 0xe6c441809b075e)))) (q (q (q (w 0x40ee8201024e 0x6c019806116f2 0x70400683a70cb2 0x17ba012c10f01c6) (w 0x8e43808581034e 0x36945bb402b8a92 0xcc0e080250056 0x102012c00d0036)) (q (w 0x2e543e6402b88de 0x7a2020c0250f4a 0x25440154061824e 0x13fc1cd83af074e) (w 0xae3e881dd01c6 0x2d41b1809116d1 0x1bec00b82ef194a 0xb6c51e8b850656))) (q (q (w 0x2d242aa81f10f9e 0x11d424e8a410722 0x7a448e802b0cd6 0xe9c093839b0136) (w 0x774071875f0fa6 0x10427f800d02d2 0x5e01287d10036 0x5c0308a590fa1)) (q (w 0x3600d800d004a 0x59c0aa82490be5 0x9c07d804f07aa 0x150463a88bb1006) (w 0x3200bc57d10b6 0xad4019402582fa 0x1452013c0250036 0x3522015c201090a))))) (q (q (q (q (w 0x320c044404185d2 0x58c1748a4d09be 0x16240208485176e 0xae100802b0aee) (w 0x320c107813b0495 0x2934403894319da 0x1624246816305d2 0x1060dc838d0aee)) (q (w 0x1ecc02080c304d1 0xcc013802b0082 0x9e012800d0036 0xacc4528ae51459) (w 0x1f1c00d80330402 0x1f1c29b800d004e 0x1bbc013c00d004e 0x802015c0250036))) (q (q (w 0x94006800104fa 0x304a000c0270056 0x9d419e402788b2 0xc8439d402b84ee) (w 0x22c01383c10962 0x245c21340278036 0x35a020c9f710ea 0x348c01340618372)) (q (w 0x4940e48013033a 0x7741418289061e 0x351c3d480a30136 0x34030862b0046) (w 0x60128001074e 0x361a011cde51b0d 0x9b2012c00d0442 0x9e012801b0852)))) (q (q (q (w 0x9c1008e03042d 0x6c0068033004a 0xef43e240258002 0x6c012816f0852) (w 0x243a012c00105ca 0x2292013c22103c2 0x9c2c0838d1582 0x6c0068033004a)) (q (w 0x162c6a040258002 0x9e1728031114a 0x6c093838d104d 0x2e418b80f08113) (w 0xacc13881450f0a 0x162c413409187ee 0x49c01380910112 0x940198001001a))) (q (q (w 0x49c36140278036 0x1bbc3d94089801a 0xf44134091914a 0xc46f8838d05da) (w 0x7fc09d85908137 0x17e46f883cf09ba 0x2934113822b0476 0x162c2bc879d1116)) (q (w 0x29c04d856f0b1a 0x9c04480910062 0x58c00680330d86 0x6c012800105ca) (w 0x96000801b14b2 0x9e2c582eb1a81 0x1baa018c13f1625 0xcc40188415003a)))))) (q (q (q (q (q (w 0x27ac0c78503123a 0x13b42a0858102ba 0x9c0448860803b 0x9401980010036) (w 0x30c0c381ce8063 0x40409040898566 0x7fc3448591015e 0x7ec04487ad02ba)) (q (w 0x8042dd822703f2 0xcc42f685f30422 0x63c02a85031472 0x21243b684ed13d6) (w 0x10fc01985810a8e 0x2032044c84d07b2 0x1eb46798201051a 0x2182048c3a71bf2))) (q (q (w 0xc404480911012 0x340008025109a 0xd42000c01b0066 0x10e4000400d890e) (w 0xc62c5849a804b 0x235a044c41b1145 0x106c4878c090046 0x9424181e90112)) (q (w 0x2d3c019801b0002 0x22601388a48047 0x12c453783b30955 0xf0422487831732) (w 0x24600082af0036 0x22204dc4830001 0x22600d8033004a 0x9c46c809111cd)))) (q (q (q (w 0x89c0e7819b14c2 0x2241ec8a390be6 0x6c04d81e90b02 0x9400082af0116) (w 0x8e01180330a5e 0x8c044c0270fd5 0x8e012801b0066 0x243a048c41b0001)) (q (w 0x120c48540b581f2 0x24405a87010cca 0x401280230326 0x123401840238066) (w 0x6c012890f05d6 0x2d3c0d680710066 0x1c448780f90002 0x243a018c0250066))) (q (q (w 0x2460f4841b1012 0xc4048841b0169 0x94000801b0066 0x164409d807a8063) (w 0x21142dd81f5020a 0x17b42f9821105be 0x26440a381ff0662 0xf64014818f00aa)) (q (w 0x57400e82ad13d6 0x1e743e3888b0fd6 0x7a401385810a5e 0x8c000801b0906) (w 0x760188033004a 0x3e424187011215 0x40198025003a 0x162c0d38386803b))))) (q (q (q (q (w 0xc3401e40238a92 0x121c1a888a48053 0x209a018c88b0f3a 0x7400d88090052) (w 0x9404d81e90002 0x6c01980250112 0x26c21c890a8053 0x316c381407b8002)) (q (w 0x26c450858b091a 0xcc014801b00f6 0x106c21c890e80f7 0x1ec00d88090002) (w 0xcc01284ce8113 0x8c00d807b0052 0x74014807b0112 0x394029401d8066))) (q (q (w 0x265c3aa4023818e 0x14e04b87c68053 0x39a03dc0250002 0xa54063815d127e) (w 0x209c1d7830d04e2 0x6c012807b1766 0xc1c12c40258002 0x76203dc7dd106e)) (q (w 0x5a044c48d0a92 0x5742468a4102c2 0x12e1a4804a802f 0x5b2048c63b0f55) (w 0x22bc03d88370396 0x260c1eb407b97ba 0x2e62be8244816b 0x1ec06bc2e30585)))) (q (q (q (w 0x64203dc48d0172 0x7a403d82c305c6 0x418e881d0906 0x6c246801d0066) (w 0x134c391407b804a 0x22bc41b83a9060e 0x15f412280d717ba 0x12341578483002a)) (q (w 0x1ee41eb8288802b 0x134c24187c30112 0x1eac1d4830704e6 0x543d7875b040e) (w 0x6c017848d00f6 0x400e8033004a 0x2424002842e802b 0xcc07e88d70906))) (q (q (w 0x7400280250036 0xab4223407b8002 0xc743c080168113 0x22424181e900ca) (w 0x30ca00bc65901c6 0x260c14589910cb6 0x120c0f4857d002e 0x6c019807b0112)) (q (w 0x400e80250cb2 0x242200bc01501c6 0x1ee00e80050136 0x41a04ac3e70129) (w 0x9403d801d000a 0x8da03dc01b002a 0x264662409b8906 0x1b5437680570246)))))))) (q (q (q (q (q (q (w 0x13c2c483e30e5a 0x288c57680e7025a 0x250c2468207007e 0x15e2a48cdf02ba) (w 0x15c0568b551b6d 0x1234103809b0802 0x664520804e8133 0x57401f80990afa)) (q (w 0x5c03d8549091a 0x400e8025002a 0x55a000c0330036 0x401d843f1712) (w 0x5e12d884c802b 0x2dc0ae84871b19 0x1db4006884c8037 0x96c00a80331092))) (q (q (w 0xc2006c0010802 0x3400a80330d42 0x7635087c6801b 0x3417584050001) (w 0x80411a83aa801b 0x960068001001e 0x209a018c15f0fb9 0x3435088d9083a)) (q (w 0x5f200ec025003a 0x1aa012c001001e 0x1a8446c804f855a 0x321a012c00d004a) (w 0x3ec12a8a23033e 0x24bc4d4858d077e 0x19f2035c54917d6 0x8a45f282ed15de)))) (q (q (q (w 0x1563028055041a 0x9c40358525109a 0x10c5f58caf101a 0x7cc3e88549007e) (w 0x3401988490eda 0x57400a8001001e 0x1faa03dc025003a 0xcd403540998d42)) (q (w 0x93c657803f1352 0x57400084ed0a5e 0x2292035c0330326 0x209c138852500aa) (w 0x222c0218beb195e 0x1ac2a486a10f3a 0x9403d80990326 0x54019801d02ba))) (q (q (w 0xca006c00d0002 0xd2a006c00d004e 0x760068001001e 0x19bc07380c70ecd) (w 0x208c14e8b55015a 0x743e1815d00d6 0x7a4000800f10ba 0x5400682370802)) (q (w 0x2f6c006c033004e 0x34000800f072e 0x54140890a802b 0x34000800f072e) (w 0x162c69f8000801b 0x130a006c033001a 0x9e421f40158446 0x96000803b003b))))) (q (q (q (q (w 0x9e01980730019 0x1134021ccf30f8d 0x187c34e836511ce 0x10fc1588033004e) (w 0x37c00080250076 0x4012803b0576 0x10fc34e804e804f 0x9400080270076)) (q (w 0x10fc0128355169e 0xc12013c0010076 0x401d843f1002 0x9e0068027004a) (w 0x2c1402acb891025 0x10fc00680270066 0x10fc1aa80010076 0x9601280010076))) (q (q (w 0x9e000800f1099 0x1ea2035c9970ef9 0x1df2039c3dd0c52 0xab469d881912da) (w 0x9a04ccb8900f7 0x3c406402780aa 0x351c051409b8002 0x3c3e88df90802)) (q (w 0x16040e640b98002 0x942f18d650066 0x36206bc00d0002 0x149414682ed0c66) (w 0x35c04d803d035e 0x3c3e880b90402 0x26201ec0270002 0x160401382ad037a)))) (q (q (q (w 0x13dc0128033001a 0x2c14084403d807a 0x9c01e8193146a 0x9600680250066) (w 0x27e200bc0170001 0x18d4006803305d6 0xa5c006c001004a 0x9e2398df8804b)) (q (w 0x6e000801b0755 0x9e0f4802708e6 0xcc6fc82a914f5 0x6c3508042807b) (w 0x7a40198027007a 0x1fac35087d08037 0x7a4000825b0036 0x6c18f88d88037))) (q (q (w 0x694054401b83d2 0xcc12d87d1002e 0x5e00d84850002 0x5a013c3490291) (w 0x3214513403d80aa 0x6c2428033007a 0x9c3eb403d802e 0x6c01983030087)) (q (w 0x10a02ac03d002e 0x5c01e80550112 0x5e00d86590066 0x13a01ec56f0869) (w 0x3c1cb87eb07d2 0x10e0f483e90002 0x1dea02acbdb03d1 0xd43bd4099861e)))))) (q (q (q (q (q (w 0x246201ace270182 0x1dea04dc80d1b76 0xf41f740a98dfa 0x26c17486fd13c6) (w 0x41d5800d101a 0x340f4825d1a8e 0x1be03780550086 0x94c10540b989ee)) (q (w 0x313402c80dd076e 0x166006844507e6 0x1984113803d0f9d 0xba44aa8b2d061e) (w 0x431a800d081a 0x17e201ec06f0086 0x339c00040d78996 0x36438280d681b3))) (q (q (w 0x13b43da85b9007a 0x7741cd80590fbe 0x2e43e88521001a 0x1f5c01980010086) (w 0x1bc0f4847b0f4a 0xda410d821e807b 0x14841cd8059007a 0x1e9405c87d103ba)) (q (w 0x10c0f48455001a 0x1f4201ec06f0002 0x1be03781e917b6 0x114403785210579) (w 0xf60008043007a 0x26444c182e31865 0x2034021ca7b055a 0x18d401989f91a8e)))) (q (q (q (w 0x13a037c001007a 0xd4406404f8502 0x3a01ac06f009e 0xcc01a804f8b2a) (w 0x7b201ac03d0002 0xec21f406f85d2 0x2e601a84f68077 0xd405c804f0fa1)) (q (w 0xd60008033007a 0x209a01ec5291141 0x204a027cb890502 0xedc10440b9943e) (w 0x35e00684210546 0x47408f80b90f51 0x401a89e31536 0x12e205cc0330afa))) (q (q (w 0xc0402685c10366 0x31c418874f053a 0x340738a1f16c6 0x1524000831d0372) (w 0xa7405a404d8066 0x47408f804d16aa 0x18d44f18a9b05c6 0x2e4019857d0002)) (q (w 0x2afa026c04f006a 0x42e089eb027a 0x35a027c0330a92 0x341f5831b03ce) (w 0x2e65ed8822816b 0x260c33740d9809a 0x3645aa829d17b6 0x260c137404d809a))))) (q (q (q (q (w 0x3660028b55053a 0x1340068005104a 0x15bc027404d8072 0x37632688bf04f6) (w 0x182403a83190535 0x6140f1820b018e 0x35c1db8a1307be 0x6e4006884d0546)) (q (w 0x10841cb85e3006a 0x400788610866 0x49415f80dd009a 0x1dec1d5898304ea) (w 0x103405680c30182 0xe5c31580350372 0x3c430800d0866 0xa3a03ac04d0002))) (q (q (w 0xda400081d5002a 0x295c4068525088a 0x1d42228855109a 0x178c019800d0102) (w 0x40078861072e 0x2d40374015809a 0x431a804d13f2 0x46898033002a)) (q (w 0x1d600a80330afa 0xba408e811f1611 0x11444fc8a9b0756 0x18d401a804d00ea) (w 0x54019857d0002 0xeac05a809a80eb 0x20602680150002 0x404085211019)))) (q (q (q (w 0xdea040c04d002a 0x215407480870d12 0x1640248a1f0e5a 0x212442e884d08ca) (w 0x2c9403a8549009a 0x20c202cc033006a 0x5e402c8b2d08ce 0xfac65b806d1902)) (q (w 0x103405a80ad00de 0x5400083ab0066 0x21e0408035009a 0x2d60ac82fb0b21) (w 0x1364588809f050d 0x81c408882b0caa 0x11d424c849f0a42 0x340408271010e))) (w 0x5402680350372 0x818002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867902),(1,9224362946984592326752),(2,2039852),(4,3136320309993406652420),(5,9334921798841734996012),(6,1867821),(7,125352849408065),(8,1053962173263577153),(9,128657491853475),(10,1026937821351321696),(11,8412670122311719493672),(12,7084004641198850965529),(13,8412670128909795991592),(14,16643981376),(15,37782658542155948567633945),(16,1080980471687856255),(17,40878122108445610698264905320493146133),(18,15302074488),(19,6788964824610383765577),(20,869287097932128296),(21,1614003),(22,55531041792007),(23,8053424152),(24,92364614205464),(25,1867876),(26,125358620540968),(27,21103948884453163779499441867626586118),(28,14295769241),(29,12885942392),(30,68177237901384),(31,22542136057861),(32,626473226376195468948147830932),(33,959372834844418109),(34,14227611673),(35,4169428079253632917521),(37,2535558722513586158556376673361926),(38,125358621335648),(39,8412260295296122937385),(40,121509726691477),(41,138551418126360),(42,106110389059624),(43,20771641883030450122160410758710763540),(44,20828851703888190114425262964325913377255391961108),(45,66498742336049359281422377),(46,819717261098713120),(47,7119405576766486559378405677662274),(48,11342381100),(49,4169432591649823121453),(50,828731058497036373),(51,1349347547130015785323133463859855702976831494),(52,68725584338964),(53,106115087220889),(54,68726255362108),(55,105565599539261),(56,2040049),(57,139102650564632),(58,1026937821149929568),(59,131952670613609),(60,463922444504809545),(61,106115087278164),(62,132506520821965),(63,684616420646715416),(64,8412688192239257460832),(65,529870376669163829950157144080),(66,38388006895668355785924614),(68,9298028309592723431464),(69,1630311),(70,8412580081657132523584),(71,828762948092846232),(72,837753101964238872),(73,12282306662),(74,1130539859603079288),(75,138551418364028),(76,959372284619038866),(77,7084387493899240710169),(80,116556286296108),(81,116561118937240),(82,139102516355168),(83,132507191197798),(84,959372286296866880),(85,139098422247448),(88,20771479596515615055783863879001645062),(89,6174711827),(90,172881056492385940738784938606127883649030),(92,106115086811232),(94,38388007003780587916230701),(95,170161290082639321332046295835908593729540),(100,382823562593116179),(101,47830903496723),(102,71335294218790557849731174),(103,1507386),(104,1252047977422446610),(105,309521583996649845228229173254),(106,100616656568422),(108,959372835783901228),(109,1126017018187104358),(112,1121522214585770086),(116,47830433685512),(121,311992929976338370547667189790),(122,1108016364579504230),(123,75566940523918666772398258),(127,7858984081568635035689),(129,105565398442048),(134,135255903748198),(136,572024229395660831),(137,69825498669141),(138,1080969466973888553),(139,529902719198411212615589019712),(141,460545734469137488663927832592),(147,16980516990),(148,36574175444392491486617625),(149,132507057823788),(152,8855464092652247294036),(153,2535558722513143427688659610312710),(154,138552760303640),(155,9150639024383072338016),(156,12913288357382577635351),(160,16979574880),(161,2821384590859673944454538919272256649443467361),(163,508960090515644448),(168,314470925970250367427659972614),(169,1080980471687749759),(172,22541666254865),(178,8744788135109963817004),(181,9224480039473379688617),(184,970576426671518795110937862179),(185,990910129817288800),(186,53332153114649),(187,1080956273908129837),(189,9224444023324233981996),(190,12886286400),(191,1116998271979683988),(192,69826371133531),(197,463903200232415267),(202,527420492074815530376144363564),(203,122610244370528),(209,1085459877495308328),(212,1130534362044940390),(213,130853226438758),(216,100616522457190),(218,100067035119783),(219,277327586008279246283613536262),(221,9334876743599846637592),(226,172883715394664809134922252139825038114846),(227,71335072925421716334993452),(232,6752269531131325251685),(233,184),(235,14228332628),(237,508965588677648429),(238,12013019161),(239,9224480051020600803506),(242,7859168762142262829100),(244,16107044904),(245,53332622934041),(247,1053944579064422445),(251,973051398690409051113929097220),(254,1581209),(256,14228652116),(257,490949539156008968),(258,172883715394664807623691199646945159692294),(259,8389361723),(265,9335106463470297022591),(269,108863933407334),(270,5497548608867060228121),(271,74961259993865907405520961),(274,17614238560735380040744109782501294086),(279,1139511321240256536),(281,64685390486609711858696257),(283,16107864176),(294,76473302878702678085271593),(296,131948912050234),(299,1126018118638256230),(301,14228119617),(303,139104127590444),(304,132504104607788),(305,475419755578365027279826133017),(306,563009882509910036),(319,69827377872958),(320,16980123744),(331,10268639276),(332,4685981958661636169763),(338,16711139424),(341,62126769414169),(347,4058747620859629346857),(348,562985690569449504),(350,120960776315033),(354,5071147160726861759037939098255456),(355,51131384537110),(357,83571205996568),(359,9076798001594171441248),(360,9932644377),(361,968378385838825619),(362,172882219850897889735917340519628510797830),(363,1135023667216056444),(364,50583642480660),(366,1139543212647858278),(376,2141041700349022460908760742206654381979385860),(380,32039670535600664717017113),(381,571989590349651988),(382,19345137664821423367127046),(383,34636696854548),(391,117108861214785),(392,105015911309438),(402,31904007450130133774236080146934341638),(404,864760406009970752),(406,4169459613797343404077),(407,16980599013),(409,10872832067),(413,30529029805961730265759748),(414,13221773458),(415,13355991186),(418,12953043040),(425,69277286531168),(430,1116961985142915168),(435,179227241136199),(436,1753287),(437,132506923090022),(438,1130515666857607233),(439,468430992672546863),(442,4464621025926817808392),(443,1126035160867315858),(446,38083487868848175575072774),(447,31133492715769044853112836),(448,1783450743219552262),(449,2535563672762512243093092331405332),(450,68725315903513),(452,16175112236),(454,68726725288001),(455,172883549261455172962130883881838143807494),(456,62128917282833),(457,14698168466),(458,314470925933356875981236019206),(459,864759305693036608),(463,153824911901508053462608626762461172776964),(465,37783101124391132689842182),(468,16845856894),(469,105563317854232),(470,1745043),(471,16577388670),(476,37783101295528469560926214),(481,1765436344710070278),(482,1841997538375368710),(485,100615514816536),(486,16846250110),(493,7859155241446165454892),(495,1139548160517644384),(496,12396644407632368042000),(499,16846119038),(500,16980516960),(504,7084112736386806186009),(507,16576921702),(510,137455464046739),(517,1126035161068486818),(520,38085775508343431981654062),(524,1080947480499396632),(525,16711688318),(530,75566940496893220112990354),(534,1139531116543664230),(536,16980418604),(538,1062952328209129516),(539,986405426651365472),(540,16980123774),(543,12885884992),(546,119311441764448),(551,16846282878),(552,119311307055200),(555,69826572542014),(559,8191322759758202986592),(560,129207985799212),(562,1769972933713297474),(563,671076481015029785),(564,35738154770449),(572,130307497500716),(577,16174817406),(580,9335106465118758625376),(584,36573990994972750306099206),(587,132507192090750),(588,121510733455456),(591,121510330736736),(593,16174268512),(595,1085496715362746412),(596,9298240007368015970349),(598,131403384602726),(607,3837377681477190623237),(608,131407411134566),(610,1135043461646909567),(611,1135043458425151585),(612,1135043461646377057),(614,125908377247788),(616,1117024661869158497),(624,1053962173263904920),(625,508963387439702057),(626,15772459052),(627,1058443780108345388),(628,4362559519),(634,842266049990410284),(636,9297717512835426492441),(638,973055026870090689722576289828),(639,954868685393428505),(640,1031441426817392684),(645,116560581263418),(655,16107044949),(658,16577388646),(659,16712130662),(661,968391031161602144),(662,277331515939669833294700625964),(664,116558434132033),(688,1134990673343651864),(690,118761551495316),(693,4464575990481239482406),(701,563003283963379743),(712,262470491963644309505084358662),(722,311994743918519630106273644550),(735,46734680629268),(748,153825742628452979832212521878988984991748),(749,92367097765991),(763,32039744327097051387052036),(799,21103786600415719469222205375257903110),(825,20771479569276702250084003486514790406),(832,855784545454309478),(836,262473817026188621641226010630),(843,314473947251642101741538902022),(845,309507981847180723676328042502),(852,2576128490155725788161253572739078),(854,262470491963644302907209203716),(856,277330608654923735874344075280),(858,170161456459292349969437142606721501855788),(861,1053963823135244384),(864,14647012050793696116740),(865,16107511920),(867,4464603017027879886921),(869,3800358068347996520473),(878,137453047832678),(880,1769946542816641042),(887,68725986828313),(894,14295720083),(895,132506520862933),(909,1472735358306844738),(912,2576168110887181895000464695066690),(916,8389353531),(931,508965588745117766),(935,21103969166864883309640132546888278022),(954,117658617004118),(957,105563989098560),(958,12215140498),(968,572025879736918101),(984,89070643593240),(986,4464607518428148457545),(990,11342651539),(992,69827377668155),(1002,138549337931900),(1020,137455464013971),(1027,68725986828350),(1028,68727060832301),(1034,1139548160853319900),(1040,68725181480980),(1047,102265454215226),(1049,14295916706),(1052,125902470783036),(1055,4169432559761368489989),(1061,563012080190693401),(1064,57179973951495),(1076,53332622680085),(1092,9335106465120168443968),(1115,75565759788164616591442071),(1119,139104060407995),(1123,1031443625975152818),(1164,68723839320089),(1165,53332421566496),(1166,62128917159968),(1167,9335119974268372779052),(1169,68726725025851),(1170,1876077),(1173,16980517093),(1181,14295687321),(1186,14295572633),(1206,14295695507),(1210,136905708183705),(1217,1507491),(1219,1335444),(1224,1532088),(1227,12953264275),(1234,7010591510957722460310),(1238,508942496047669273),(1247,9076667381809868628118),(1250,477900472245684997228256264279),(1265,69827377856572),(1276,563017031214735420),(1279,12953542809),(1289,328785314464317460),(1297,436889298781020180),(1299,454914145604149268),(1300,454911396825079828),(1312,508960090381426720),(1313,968375087236694163),(1314,3726625148992582090772),(1317,50583374045204),(1318,53330676514864),(1321,292766964148150304),(1324,62128917061677),(1326,508942496047669280),(1328,463926292795432998),(1334,454910297112125460),(1340,1532052),(1341,12953395348),(1342,68727664812092),(1343,8389402683),(1347,1531925),(1348,69827377725500),(1357,69827377856604),(1369,468418894219214865),(1373,1876180),(1378,292766964148150297),(1381,7083986620201862242329),(1386,137455463973027),(1387,1067415241073754160),(1388,968380035307593881),(1391,572025879736918108),(1396,50583239335955),(1399,2576128492272046993798200480104454),(1401,60480119693379),(1403,572024230469492798),(1408,4686036006802416951337),(1413,572019281995767867),(1418,16711680064),(1420,128657491853494),(1423,18611139252880031170941630281695674372),(1426,1677885447),(1430,69823350923289),(1433,8449171795641484419092),(1436,4685981960310971211824),(1437,53332421550100),(1441,572024230469492830),(1447,11275272232),(1451,486445941138989091),(1453,69826572148783),(1454,69825498406943),(1455,138546988474418),(1457,2147688455),(1461,427859558866821140),(1469,292766965087723561),(1474,292766965087592473),(1475,5704802324),(1476,1581239),(1481,2576145827663652890332513010057222),(1482,1499289),(1483,14295695542),(1486,571992890830872617),(1489,179),(1498,508942496047636505),(1499,6174711875),(1501,1491092),(1503,563017031214604365),(1506,3837251568591855493145),(1510,292766963879583761),(1512,328785314866995220),(1514,864746659497156672),(1516,172882219891447854267765631997889447329798),(1517,16174817376),(1519,3837377677625946963973),(1527,4612235519711112863829),(1552,138550948839547),(1561,959368986084155450),(1563,572010485164728400),(1577,508942496047636512),(1582,4169428079254102941704),(1583,828762948562657443),(1587,4685981960860659884105),(1600,8389353532),(1601,68725987041340),(1607,69827377766465),(1613,68726657876013),(1621,53331683155989),(1623,69825498669088),(1625,15052975561944064507934),(1626,3984965149813551693844),(1627,68726658211900),(1628,563009333223923732),(1630,69827377766460),(1644,572025879736934462),(1647,68725986951193),(1648,12886114368),(1678,4464598510128509558804),(1680,3837377677625947004933),(1688,1053968221517553861),(1690,9298276037813899034733),(1692,136903493476536),(1693,12953395363),(1695,69827377856557),(1699,1499305),(1703,12953542825),(1704,12550856873),(1715,69827377766445),(1717,139103993372868),(1739,572010483352567839),(1745,138549807513658),(1746,53330676391977),(1748,3837386685926861209608),(1762,35738289020969),(1784,53330676531245),(1788,105564458917952),(1808,1499284),(1811,12282306708),(1814,16643981352),(1833,138550881255464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x45448a7900dd 0x11d4061804d002a 0x1e2040c081057a 0x1a241a385f7097a) (w 0x36a42e3819f069a 0x427687b514c2 0x21e02480330a92 0x30402c81790ef5)) (q (w 0x1b41d5880d015a 0x320465b804d08a2 0x400a80330102 0x11440dc862b02fe) (w 0x16601a804d0102 0x164037821b0151 0x3a40438369101a 0x111442a884d0092))) (q (q (w 0x11441d580150eda 0xd4000804d0102 0x1c3708b5e80b3 0x20c35483c30196) (w 0x32dc6408b6305ee 0x24645e68b9d00da 0x19641748b2d02b6 0x1ba003c0010066)) (q (w 0x198c2708087094e 0x11d424c849f01d2 0x215442680590092 0xeac003876d10ba) (w 0x34040844508a2 0x5431a8035009a 0x13401d80750002 0xc9401940078002)))) (q (q (q (w 0x412d876d1092 0x5600382010926 0x543e8808d0401 0x4003825b0756) (w 0x2459c82f8802b 0x3b4073818d037e 0x52c16a8b5b05f6 0x1db4424805b1056)) (q (w 0x2dc2a08d2104b6 0x41d582010066 0x17bc1188696806b 0x1db44248b930e9e) (w 0x32422b86ac809b 0x13405b814d05fe 0x2d5c65a845b069e 0xb0445f856f123e))) (q (q (w 0x1db4424800d006a 0x5642a08d2110c2 0x96c00a8397016e 0xeac00382010066) (w 0x2f5420740358002 0x96c05b803508ea 0xeac00382010066 0x54c3e840358002)) (q (w 0x541cb85e3006a 0x56003800104b6 0x1a4356846502e1 0x2cc17840359496) (w 0x12fc2c4876d1092 0x4019825b0a92 0x2a6c00382010926 0x96c10083970926))))) (q (q (q (q (w 0xca026c001000e 0x2f7a02cc0010f22 0x40c010405b8176 0x412d804d0bc6) (w 0x1f42026c015000e 0x1c12d804d1bf2 0x25a00ac0150002 0xabc01980650502)) (q (w 0x1c00a8bdb046e 0x19614088a4809b 0x290c06a85c103a1 0xab4062809d104e) (w 0xa043f588e714f6 0x400385411452 0x13416580b7002a 0x5403280550066))) (q (q (w 0x2a6c2be805480db 0x124c00a80010066 0x6342ec406d80da 0x11fc0328a450922) (w 0x2e1c5928d21002a 0x2dc019806d0a92 0x2c7a03ac04d0596 0x80c0c6807507da)) (q (w 0x289c68e8a6d06f6 0x1941a48049148a 0x5645928d21002a 0xcc0368549170e) (w 0x19602682cb016e 0x1d60008adf0065 0x2daa02cc05900c9 0xd40e28721029a)))) (q (q (q (w 0x2edc16c8a270676 0x2dc592838515d2 0x2a6c2c485770c6a 0x15240008059097e) (w 0x194249803300da 0x1ecc05980be806b 0x12fc01a87af0eb6 0x1942498a9b0b12)) (q (w 0x4026806d0a92 0xa0400a40358066 0x27e4171850a809b 0xcc1568bdb11aa) (w 0x236431a80150fba 0x401a8007009a 0xa7429289be809b 0x1ee416380c71032))) (q (q (w 0x4c4026804f1536 0xcc4fc82e3106e 0x2f6c46a80010c6a 0x1c00a828111b2) (w 0xb8c41b89ff006a 0x2f6c46a803313f2 0x5414088d90c6a 0x560008035000e)) (q (w 0x340028281121d 0x4003825b087e 0x4cc0584035802a 0x1f1445183490a8a) (w 0x242423e8799110e 0x1c12d843f17b6 0xd401980150002 0x197a026c0151c5a)))))) (q (q (q (q (q (w 0x96c21f8bdb1a6a 0x431a8659000e 0x1401a804d002a 0x540068297001a) (w 0x3400a80070142 0x12cc55986b0800f 0x1c00088691956 0x1d940258812802b)) (q (w 0x12140198549176e 0x265c3ba4035800e 0x9c4188ad9086a 0xd415389c505c6) (w 0x196400684c904c2 0x12143318a9b0ade 0x9401980070c6a 0x2fbc00b40258002))) (q (q (w 0x18d420080070066 0x12c42640178002 0x21243b6843f0a92 0x100412d8033004a) (w 0x9600b80070002 0xcc451854b0095 0x1c3cc8887002e 0xcc5f7851e804f)) (q (w 0xd600380010c6a 0xa7418082d30f61 0x81425b87bb0f52 0x1d6c3d5804b086a) (w 0x16242bb856f17de 0xd41308bb71536 0x152433182e3001a 0x18d424280170066)))) (q (q (q (w 0x2edc00f80070002 0x1c2428033004e 0xeaa013c025002e 0x940138849003e) (w 0x100412d80070066 0x3400280170002 0x100412d801c802f 0x7600680050002)) (q (w 0x1aa00fc9830051 0x82012c2af1306 0x8600085e30802 0x8601080250f51) (w 0x13f2012c017012d 0x265c417402783ee 0x9c1e140299306 0xe445db80b30226))) (q (q (w 0x2d745ad805b090e 0x7401980070a82 0x2c014802d0002 0xcc00682a7004a) (w 0x100412d81030042 0x1eea005c0210002 0x6ec0398395186e 0x5c005875b0f8e)) (q (w 0x740038487176e 0x82005c0210002 0x8400583cb172a 0x12ec37280d08017) (w 0x5d40f5802701ce 0x121c059815d016e 0x15040058d210226 0x400e8033000e))))) (q (q (q (q (w 0x13445c48765101e 0x7400385e30c56 0xab40e9401d8002 0x96c00c801d0f9a) (w 0x401980070802 0x665c4800b8016 0x2c00c8d470fa1 0x4200825b003a)) (q (w 0x2c350851e8017 0x13e400b80528033 0x100400b800b0036 0x203400cc019000e) (w 0x76000840104b6 0x740818acb0755 0x5c005801b0032 0x1c000840104b6))) (q (q (w 0xd9c1a3871a8017 0xf64019837906ea 0x1ec3e64017800e 0x1f440ca87ce8033) (w 0x198c02187cc8037 0x1c24680010c6a 0x6340338014803b 0x32bc08880af0d5a)) (q (w 0x15c01f84df16c6 0x18d4005800d02ba 0x32f42a4848d00ea 0x1ea401980070002) (w 0x7454d85770b12 0x1c24680010066 0x209c406800b1032 0x660058018802b)))) (q (q (q (w 0xf6400b85bd0bd9 0x1244118151071e 0x2d8c2a486a11026 0x4019815d195e) (w 0x1a844114017800e 0x5745b18017006e 0x1c0198019002a 0x5640687a90002)) (q (w 0x98c1d540179712 0x40038d470fa2 0xe400ac015002e 0x5e00a893b101a) (w 0x5c00a800b03ad 0x4647800e802b 0x203c00a4007800e 0x260c199400f800e))) (q (q (w 0x3c00bc29d12da 0x1c00a884910de 0x1441240078016 0xea007c007001a) (w 0x1c006800101b2 0x2c00680a1001e 0x1e27d8001800e 0x30ca005c3890001)) (q (w 0xa2c4c8898314fe 0x3e0718089001b 0x4492804313c5 0x161469f40158f9a) (w 0x5400783448033 0x144c0e3833c801f 0xe241d6856f1082 0x12346b38a9b14fe))))))) (q (q (q (q (q (q (w 0x29fc12840158002 0x17418e80150906 0x200ac15d091a 0x278c2b7801d8a1a) (w 0x2e2012c2eb0043 0x120c4114027802a 0x2a6c10e89e28053 0x2d6c39480b4805b)) (q (w 0x160c2b981c71016 0x2b43be802d0ade 0xeb45dd87651026 0xd1400080270032) (w 0xfc2007c00f002a 0x13d43bd40158dde 0xb0437e801b07b6 0x26a00dc0e30136))) (q (q (w 0x6c0dc82bf1322 0xb44670401b81c6 0x3c012801a804f 0xb61b682568037) (w 0xd6405384c10951 0xfdc2868511021a 0xff41bb40338002 0x13841f3803587ea)) (q (w 0xfdc28884cd09ca 0x5442e40378002 0x38c01b40438dde 0x13641c80008097) (w 0xcf4001844f0355 0xd6401380c100a2 0x4019851106d2 0xe175804d0f9a)))) (q (q (q (w 0x9e00082eb1071 0xbac0018ac51019 0xe007801b0096 0x1f40d480db0219) (w 0x261c3ea400f814e 0xfd407b401b875a 0x12e1f381970932 0x14441b483590059)) (q (w 0x3a016c0010066 0x209a007c00107ee 0xe43d440038006 0xeac01b40338006) (w 0xb40158510806f 0xeac3d680370002 0x208c580880a8057 0x29e44a2880d0f9a))) (q (q (w 0xc01580c30712 0x212016c0010066 0x1bfa01bc80d0eca 0x13600080c3086e) (w 0x20343b280d30f99 0xdc026804f9046 0xac4a2803b005a 0xe8a016c0030066)) (q (w 0x90c195814f16f6 0x1363fc8424806f 0x1f3441180371015 0x29e4037880d0eca) (w 0xac4a280c30712 0xde00080030066 0x43413b8275067d 0x1461fb80a7001e))))) (q (q (q (q (w 0x20940288945009d 0xcc015802d006e 0x334698402b8006 0x4d2016c0010a26) (w 0x2001c0030056 0x4ac000402b8b46 0xde28780008067 0x2027c3590001)) (q (w 0x11e400040538b5e 0x166288800080af 0x14b202dc59d0001 0x2ccc000405d800e) (w 0x19e495800080cb 0x2035c4cd0001 0x10c4000406d9a62 0x1ce6b5800080df))) (q (q (w 0x203acabb0001 0x1c35a407b89ca 0x2062808000800f 0x2041c8150001) (w 0x11840004085865e 0x23612f8000810f 0x204bc24d0001 0x231c000409b81c2)) (q (w 0x27e0b28000813b 0xa000c07d0001 0x94005407d9712 0x2660608098804b) (w 0x1f42050c0250989 0x15c01b40a7843e 0x388202bc06d09c2 0x27c00e40a98132)))) (q (q (q (w 0xf9c1fa86dc813f 0x2c62738056815f 0xea418888b70d01 0x5cc07a84ad03de) (w 0x1494009806d093e 0x9c40d88189015e 0x130412b80f48027 0x14940218013079a)) (q (w 0x2bc0d880b1001e 0xee43d6401384e2 0xc43ad87c30832 0x3c04984010026) (w 0x9c405781b10162 0x4e49d80a10152 0x2184018c0ff02fd 0x28649d87eb114a))) (q (q (w 0x24ec04f40a98126 0x242c15587c6813f 0x9c400780af013e 0x4c49d88610152) (w 0x26a001c00300fa 0xdda009c2b11a72 0x4341b483f30ff2 0x13c254856706da)) (q (w 0xec0388059003a 0x4c0028b150c56 0xc009c52712ea 0xcf420f89868007) (w 0x23404283ad0cd6 0xcf2038c08d006e 0x13441568d3b12da 0x1f6001805900ce)))))) (q (q (q (q (q (w 0x8e41a18ad7006d 0x204c41183d90252 0x19c03b80710f9a 0xde3d4807d0006) (w 0x1c441182ab1019 0xdc14080ab07d2 0x1b201bc8250006 0x7402c805b006a)) (q (w 0xc1fb8035810a 0x77a01bc80f006e 0x14c02d8271085a 0x1f62928085003a) (w 0x1f4a04dc0370006 0xba40ad809318a6 0x5c00588491106 0x2e2401b40179116))) (q (q (w 0x861738020813f 0xdc00b809f1092 0x5e04d888b0f5e 0x2124029805b0021) (w 0xdc2168b89003a 0x1f4a008c0170136 0x21940498077178a 0xcd419b8271001e)) (q (w 0xdc00188870f5e 0x3e01b807d0022 0x3c29380350026 0xe4078002801f) (w 0xc008c93b001d 0x4e01c800e8007 0xdaa00bc0710005 0x19aa01ac2dd036a)))) (q (q (q (w 0xd41094037810a 0xac0008037093a 0x4c00789450006 0x3c052801309a2) (w 0x30c02640018006 0x214007844907e6 0xae00083f70006 0xe4a01ac05b0199)) (q (w 0x2141fa83fd15aa 0x104029802c806f 0xdc03680c3010a 0x3c4a2803507ee) (w 0xb940bb8a4c805b 0xda401a802d1112 0x3c015894500a2 0x400980170006))) (q (q (w 0x4400180010282 0x429389748003 0x1e92000c075001e 0xd0c02c400389fe) (w 0x32e40328820801f 0xd0c03940118926 0x5e41984268027 0xe0a015c2af019d)) (q (w 0x1ea4016c0b7070a 0x124c5df8a9b0ae6 0x2d0c09d8b891032 0xd6000863519b2) (w 0x4ec2b985830059 0x18d457b8b431536 0x17c2016c0010926 0x5745798b63072a))))) (q (q (q (q (w 0xde00085350b82 0xada01cc5bf0659 0x10600080790c02 0x1644577812f028d) (w 0x161c2ba823f0c7e 0x319c42885f100c6 0x42e0818107b2 0x11741e28cb2809b)) (q (w 0x2a6c116823f0276 0x18d405e8af71686 0x2f62028c0010b0a 0x104023874709c6) (w 0x1704579836118ba 0x7a2023c0010092 0x3406240538346 0x224141828b04ee))) (q (q (w 0x9d404e400d8cb2 0x1d419e80c30aca 0xabc00f87bd00b2 0x288a006c00d003f) (w 0x29fc3d4880b150e 0xaa006c813001a 0x154006c00d14fe 0xb45cb88188057)) (q (w 0x343e687a9055a 0x2e200fc01f0056 0xb1458c402b801a 0xb3c03586bb0c12) (w 0xd45dd84450102 0x11c028881b00f6 0x1d943d48b43095e 0x3431a808b1026)))) (q (q (q (w 0x400f802b0a72 0x209400c8004801b 0x360fe802b001a 0x3441186a1104d) (w 0xa04026806e803f 0x14d4409880f104e 0x7e000801f001a 0x7c412869d104d)) (q (w 0x3c094400d801a 0xb8c53e8344803f 0x1f346a7880b1842 0x36a2015c659001a) (w 0x34014400f801e 0x7c00683448053 0x204c3d4802b0052 0x7c21c8826803f))) (q (q (w 0x209200fc1fd001a 0x2e2400f800d0836 0x18ac32c84c6801b 0x218200fc00d0076) (w 0x3400f802980ce 0x18ac03884c68057 0x269201ac00d0076 0x37c417688271ca6)) (q (w 0x2b404c80e7018e 0x340dc816905a2 0x1faa01ac03500ce 0x18ac03888a50062) (w 0x7c01580350076 0x1faa018c00d0756 0x89426f404d9b4a 0x8ac11d8d97195e)))))))) (q (q (q (q (q (q (w 0x29343af87d30fae 0x127427085551b4a 0xb940b48475094a 0x7c1d58035009a) (w 0x20c00680310056 0xd4018804d010a 0x341d5801f0056 0x389c04780988057)) (q (w 0xfa401288608063 0x2032012c00d0056 0x840054035801a 0xa7c0184021804a) (w 0xac1f48021104e 0x3fc00d4031801a 0xc4010803d00a6 0x178c01583e9004a))) (q (q (w 0x7c03382d68037 0x5f200fc00d0036 0x6c2988021801a 0x4ec0d082fc804b) (w 0x171c33b851b04fe 0xbac132805d0c02 0x5640348a9b0812 0x2dc24987c11042)) (q (w 0x18d401280030a7a 0x21243b6801f072e 0x178c00d82010a62 0x3400083ab0076) (w 0x1224009840e8007 0x10a009c4d108ea 0x4c335401b801a 0x4e16b8085011a)))) (q (q (q (w 0x213422f804710a9 0x203429a876d0116 0x12bc000800d0076 0x218431a801b1686) (w 0x4006885d00e2 0xb41ca8cde8037 0x80405b80130002 0x217401087d10036)) (q (w 0x18ac1d588490eda 0x4e00680030076 0x320408d8d510ec9 0x15cc2c18af30746) (w 0xbd417b8661048e 0x3364174832b05e6 0xec29a85c10c6a 0x368a00dc00d0002))) (q (q (w 0x402280711616 0x56c00186c30036 0x6e00683ab0026 0x210453c84350131) (w 0xc9c113856f05e6 0x18d4174832b0cc2 0x7e00680711216 0x1f3c2b78435014d)) (q (w 0xbcc33082270486 0x18d466c82e90656 0x56c00f801b0c56 0xc00983ab008a) (w 0x7e000800d0076 0x1c400f80a1104d 0xeac00980450036 0x4e006803b0c56))))) (q (q (q (q (w 0x170404b808507bd 0x4006803b0a6a 0x102423f84648037 0x41f0839f0e5a) (w 0x240d082f8803f 0x7c5098bd10d96 0x17c42f780390aea 0x2dc14c8159107e)) (q (w 0x218401b801b0402 0x843e88019022a 0x1db442e85c10a6a 0xc1d5803b1092) (w 0x2600680010026 0x340f481150655 0x240ad82e514ba 0x341d580030026))) (q (q (w 0x34005885c8007 0x217401380288013 0x45a004c009001a 0x128a009c00d0006) (w 0x3442e80030012 0x1c400a88608013 0x5aa00cc00d002b 0x21401a83af04e2)) (q (w 0x3400c880910c2 0x1eb400a80088033 0x62c3564015801a 0x50a00dc00103b6) (w 0x32c00d882b0622 0x1db442488551236 0x57401f891d0bc6 0xebc4048861010a)))) (q (q (q (w 0x6e006800104e2 0x288c024802301d5 0x6c1f9808b109a 0x1f4400a8035075e) (w 0x24001815d0032 0x56000800d0f5a 0x39c02f813903d5 0x24742438a411676)) (q (w 0x8040ae80b702ea 0x1eb44248003002a 0x2c5442f80090a6a 0x203200ac00d0002) (w 0xc045852b0026 0x4e000800d002a 0x14ac024800f10a9 0x4c3e8808b109a))) (q (q (w 0x2429a87ad0006 0x400a8b1510be 0x2dc0084009801a 0x343d680090402) (w 0x3400a80030652 0xdf2007c2d10013 0x42fd863b06de 0xa0c2338e528023)) (q (w 0x77403888a50512 0x1faa009c0090dde 0x317a00ac003024e 0x3c18788271ca6) (w 0x541728a4d044e 0x369452c81e90dde 0x7a409380090026 0xc0098da514b2)))))) (q (q (q (q (q (w 0xbb40f2400f8012 0xc53f88070f56 0x3c03887c70012 0xf442bd85908027) (w 0x37c431b822b0476 0x29f4641832b09be 0x1ebc0b1848d0f66 0x4c172800f0eb6)) (q (w 0x49c3e140158012 0xb940018a4d047a 0x543e380090026 0x1b1c02e400f801e) (w 0x1254339881b0027 0x13a4103880f1246 0x8cc0f288131016 0x2d8c195808b0a56))) (q (q (w 0xbb41748c8102b6 0x2400780031232 0xc0f240158002 0x67c28d40198012) (w 0xe0424a86c106fe 0x13a410380cb0822 0x2264425803f0482 0xc43287d71062)) (q (w 0x24641078c8116c6 0x24174815b0656 0x4a00dc0010bb6 0x81c49183a3092a) (w 0x1f4c3e787df09d2 0x4e00082e91902 0x6c00984670511 0xbb410780150032)))) (q (q (q (w 0xba4195891916c6 0x14ac004815b03ba 0x4001800f0116 0x2411988268027) (w 0x4c001808b0a56 0x560008071001e 0x6e00183110031 0x2e146d481b706f1)) (q (w 0x14ec1958b7b0482 0x4629804906c2 0x209c00d884505b6 0x14ac47380150fd6) (w 0x4c452879d0116 0x3c0ad800300e2 0x7a2009c0010012 0x3c0018a5d0946))) (q (q (w 0x4c172815b14a6 0x8cc3d440138012 0xc045852b0012 0x6404840158002) (w 0xc9c62982ed000e 0x2ac2b08c810f5e 0x22c29587bb06c2 0x14ec00a87a50006)) (q (w 0x3c16580090f66 0x169200cc0010026 0x18dc3da856b0342 0xd8429d80070bf6) (w 0x138c1d140078002 0x11a400c814f000e 0x1eec1b080150f4a 0x22c3d98c810a56))))) (q (q (q (q (w 0x15843ad87af0006 0x3c00982cb0156 0x8ca003c0010012 0x10200ac0090006) (w 0x125434d80f30432 0x11a40a780110cc6 0x543d282b91b8a 0x14ec3dd8c810f52)) (q (w 0x326c04587b30a56 0x1d6c3d78003000e 0x3c05585610596 0x1d400080090026) (w 0x400589088003 0x12344518a41000a 0x1140ad8071121e 0x4002802f0012))) (q (q (w 0x2e0008060800f 0x77402780950815 0x240228825075e 0xc0008005005e) (w 0x21c09b80168023 0x114002830f0022 0x1c0048001005e 0x15c24b817a8023)) (q (w 0x44035804b012a 0x20941d781dd0066 0xbc0048045000e 0x340018001000a) (w 0x1c5da8908800f 0x243c174800b169e 0x14017804500e2 0xe32002c0010012)))) (q (q (w 0x1e004801d0ade 0x114001822f0145 0x2e0068009001e 0x3c005800705ad) (w 0x41a94007801a 0xb9c4d680070006 0x1fa002c0050012 0x1400180070002)) (q (w 0x4001835c800b 0xc1528007000a 0x2e8c1444001800e 0x3a80010186) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4012,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1094,Z2117,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1280 121),(R u14 Z2339 14),(R u128 Z3246 128)⟩,⟨⟨(R u14 Z600 14),Z4158,(R u14 Z600 14),(R u14 Z600 14)⟩,Z1580,Z2560,Z3550⟩,⟨(R u1 Z825 1),(R u37 Z1880 37),Z2766,Z3921⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4045 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),(R Z2164 u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),(R Z4110 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u90 Z1423 90),Z2367,(R u128 Z3305 128)⟩,⟨(R (R u14 Z673 14) u142 142),Z1609,Z2639,Z3663⟩,⟨Z924,(R u37 Z1908 37),Z2788,Z3937⟩⟩,⟨⟨⟨Z156,Z4061,Z156,Z156⟩,Z1199,Z2221,(R u57 Z3118 57)⟩,⟨⟨(R u90 Z476 90),Z4126,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1447,Z2404,Z3321⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2658,Z3769⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2811,Z3955⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4077,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1223,(R u37 Z2284 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z541,Z4142,Z541,Z541⟩,Z1509,(R u128 Z2464 128),Z3388⟩,⟨(R u14 Z773 14),Z1773,(R u37 Z2716 37),Z3900⟩,⟨(R Z1046 u5 5),Z2033,Z2856,Z3992⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1127 u82 82) u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R u7 Z344 7),Z4098,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2343,(R u128 Z3293 128)⟩,⟨⟨Z641,Z4162,Z641,Z641⟩,Z1584,(R (R Z2567 u58 58) u178 178),Z3608⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 Z1890 101),Z2770,Z3925⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4049 u27 27),(R Z61 u130 130),(R Z61 u130 130)⟩,Z1183,(R Z2169 u122 122),(R u121 Z3041 121)⟩,⟨⟨(R u65 Z431 65),Z4114,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1428,(R Z2378 u78 78),(R u128 Z3309 128)⟩,⟨(R (R u14 Z677 14) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u116 116),Z3670⟩,⟨Z945,(R u37 Z1912 37),Z2793,(R Z3943 u27 27)⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,Z1203,Z2253,(R u121 Z3136 121)⟩,⟨⟨Z494,Z4130,Z494,Z494⟩,(R Z1471 u157 157),Z2411,Z3328⟩,⟨(R u71 Z751 71),Z1726,Z2662,Z3817⟩,⟨Z1001,(R u101 (R u71 Z1997 71) 101),Z2821,Z3959⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4082,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1233,(R u101 Z2310 101),(R u128 Z3198 128)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4146,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u14 Z1516 14),(R u128 Z2478 128),Z3427⟩,⟨Z777,(R Z1813 u100 100),(R u101 Z2736 101),Z3907⟩,⟨Z1056,(R u57 Z2067 57),Z2869,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4037 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1139 7),Z2145,(R u121 Z2941 121)⟩,⟨⟨Z387,Z4102,Z387,Z387⟩,Z1388,(R u14 Z2347 14),(R u128 Z3297 128)⟩,⟨⟨(R Z651 u69 69),Z4166,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1592,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3632⟩,⟨Z876,(R u101 Z1896 101),Z2776,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4053 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z444,Z4118,Z444,Z444⟩,(R u90 Z1433 90),Z2383,(R u128 Z3313 128)⟩,⟨(R u7 Z714 7),(R Z1653 u94 94),Z2650,Z3696⟩,⟨Z958,(R Z1931 u166 166),Z2797,Z3947⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4069,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1210,Z2262,(R u121 Z3143 121)⟩,⟨⟨(R Z519 u27 27),Z4134,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1495 u94 94),Z2420,Z3359⟩,⟨(R u14 Z762 14),Z1732,Z2666,Z3824⟩,⟨(R (R Z1020 u82 82) u116 116),Z2022,Z2832,Z3984⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2322 101),Z3226⟩,⟨⟨Z579,Z4150,Z579,Z579⟩,Z1556,(R u57 Z2497 57),Z3488⟩,⟨Z801,Z1831,Z2754,Z3911⟩,⟨(R Z1075 u69 69),(R u57 Z2080 57),(R (R Z2884 u64 64) u184 184),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4041 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1149 7),Z2154,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z398 1),(R Z4106 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1392,Z2356,(R u128 Z3301 128)⟩,⟨(R u14 Z664 14),Z1603,(R (R Z2615 u59 59) u179 179),Z3644⟩,⟨(R Z885 u26 26),(R u101 (R Z1904 u69 69) 101),Z2781,Z3933⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4057,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1195,Z2217,(R u57 Z3111 57)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,Z1437,Z2389,Z3317⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1677 1) 37),Z2654,Z3754⟩,⟨Z970,(R u101 Z1939 101),Z2806,Z3951⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4073,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1219,(R Z2274 u100 100),Z3158⟩,⟨⟨Z529,Z4138,Z529,Z529⟩,Z1502,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩,⟨(R u14 Z769 14),Z1755,(R u37 Z2706 37),Z3868⟩,⟨Z1028,Z2028,Z2841,Z3988⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4090,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1274 121),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨Z596,Z4154,Z596,Z596⟩,Z1568,Z2511,Z3506⟩,⟨Z811,(R (R Z1843 u44 44) u164 164),Z2760,(R Z3915 u100 100)⟩,⟨Z1087,(R u121 Z2102 121),(R Z2908 u116 116),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4013,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1106,Z2126,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2340,Z3263⟩,⟨⟨(R u14 Z605 14),Z4159,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1581,(R (R Z2562 u58 58) u178 178),Z3551⟩,⟨(R Z833 u145 145),(R u37 Z1885 37),Z2767,Z3922⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4046 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1174 71),(R Z2166 u122 122),(R u121 Z3038 121)⟩,⟨⟨(R u65 Z422 65),(R Z4111 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u90 Z1424 90),Z2369,(R u128 Z3306 128)⟩,⟨(R (R u14 Z674 14) u142 142),(R (R Z1627 u28 28) u160 160),(R (R Z2641 u113 113) u116 116),Z3665⟩,⟨(R Z938 u27 27),(R u37 Z1909 37),Z2790,Z3938⟩⟩,⟨⟨⟨Z158,Z4062,Z158,Z158⟩,Z1200,Z2222,(R u57 Z3123 57)⟩,⟨⟨(R u90 Z482 90),Z4127,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1451,Z2406,Z3322⟩,⟨(R u71 Z746 71),Z1712,Z2659,Z3810⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),Z2813,Z3956⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1224,(R u37 Z2291 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z546,Z4143,Z546,Z546⟩,(R u14 Z1510 14),(R u128 Z2467 128),Z3390⟩,⟨(R u14 Z774 14),Z1787,(R u37 Z2719 37),Z3902⟩,⟨Z1050,Z2034,Z2859,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1128 u82 82) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R u14 Z2344 14),(R u128 Z3294 128)⟩,⟨⟨Z644,Z4163,Z644,Z644⟩,Z1585,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3609⟩,⟨Z865,(R u101 Z1891 101),Z2771,Z3926⟩⟩,⟨⟨⟨Z88,Z4050,Z88,Z88⟩,Z1184,Z2170,Z3052⟩,⟨⟨Z436,Z4115,Z436,Z436⟩,Z1429,(R Z2379 u78 78),(R u128 Z3310 128)⟩,⟨(R (R u14 Z678 14) u142 142),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2646 u113 113),Z3689⟩,⟨Z947,(R u37 Z1913 37),Z2794,Z3944⟩⟩,⟨⟨⟨Z163,Z4066,Z163,Z163⟩,Z1205,Z2256,(R u121 Z3137 121)⟩,⟨⟨Z497,Z4131,Z497,Z497⟩,(R Z1472 u157 157),Z2414,Z3351⟩,⟨Z758,Z1727,Z2663,Z3820⟩,⟨Z1002,(R u101 (R u71 Z1999 71) 101),Z2824,Z3980⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),(R u101 Z2311 101),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4147,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u14 Z1520 14),Z2483,Z3430⟩,⟨Z778,(R Z1814 u100 100),(R u101 Z2742 101),Z3908⟩,⟨Z1058,(R u57 Z2070 57),Z2875,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4038 u27 27) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),Z2148,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z389 1),(R Z4103 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1389,(R u14 Z2348 14),(R u128 Z3298 128)⟩,⟨⟨(R u14 Z653 14),Z4167,(R u14 Z653 14),(R u14 Z653 14)⟩,Z1594,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3633⟩,⟨Z877,(R u101 Z1898 101),Z2777,Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4054,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨(R u14 Z447 14),Z4119,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u90 Z1434 90),Z2385,(R u128 Z3314 128)⟩,⟨(R u7 Z716 7),Z1659,Z2651,Z3742⟩,⟨Z961,(R u101 Z1936 101),Z2798,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4070,(R u14 Z264 14),(R u14 Z264 14)⟩,Z1212,Z2265,(R u121 Z3144 121)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,(R Z1496 u94 94),Z2430,Z3372⟩,⟨Z764,Z1734,Z2667,Z3825⟩,⟨(R Z1021 u116 116),Z2023,Z2833,Z3985⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4087,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2325,Z3227⟩,⟨⟨Z581,Z4151,Z581,Z581⟩,Z1557,(R u57 Z2499 57),Z3500⟩,⟨Z802,Z1834,Z2755,Z3912⟩,⟨Z1076,(R u121 Z2093 121),(R (R Z2885 u64 64) u184 184),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4042 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1167 71),Z2156,(R u121 Z3028 121)⟩,⟨⟨(R u1 Z402 1),(R Z4107 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1393,Z2358,(R u128 Z3302 128)⟩,⟨(R u14 Z665 14),Z1604,(R (R Z2616 u59 59) u179 179),Z3645⟩,⟨Z917,Z1905,Z2783,Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4058,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1196,Z2218,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z458 14),Z4123,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1438,Z2392,Z3318⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1678 1) 37),Z2655,Z3756⟩,⟨Z971,(R u101 Z1940 101),Z2807,Z3952⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4074,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1220,Z2276,Z3168⟩,⟨⟨Z535,Z4139,Z535,Z535⟩,(R u14 Z1503 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩,⟨(R u14 Z770 14),(R (R Z1760 u66 66) u100 100),(R u37 Z2710 37),Z3895⟩,⟨Z1032,Z2029,Z2843,Z3989⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4091,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1276 121),(R u14 Z2333 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z597,Z4155,Z597,Z597⟩,Z1569,Z2541,Z3519⟩,⟨(R u1 Z814 1),(R (R Z1844 u44 44) u164 164),Z2762,(R Z3916 u100 100)⟩,⟨Z1088,(R u121 Z2106 121),(R u57 Z2923 57),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1123 u82 82) u94 94),Z2135,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z342 7),Z4096,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2341,(R u128 Z3291 128)⟩,⟨⟨(R u14 Z609 14),Z4160,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1582,(R (R Z2563 u58 58) u178 178),Z3555⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2768,Z3923⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4047 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z424 65),(R Z4112 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1425,Z2372,(R u128 Z3307 128)⟩,⟨(R (R u14 Z675 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2642 u113 113) u116 116),Z3666⟩,⟨(R Z942 u27 27),(R u37 Z1910 37),Z2791,Z3940⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,Z1201,Z2250,(R u57 Z3124 57)⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z4128,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,(R Z1468 u157 157),Z2408,Z3324⟩,⟨(R u71 Z748 71),Z1723,Z2660,Z3811⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z2815,Z3957⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4079 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1225,(R u37 Z2294 37),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨Z547,Z4144,Z547,Z547⟩,(R u14 Z1514 14),(R u128 Z2471 128),Z3424⟩,⟨Z775,Z1788,(R Z2722 u181 181),(R Z3905 u27 27)⟩,⟨Z1051,Z2035,Z2862,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),(R (R Z2142 u58 58) u170 170),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z365 71),Z4100,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1372,(R u14 Z2345 14),(R u128 Z3295 128)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4164,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1586,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3610⟩,⟨Z868,(R u101 Z1892 101),Z2772,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4051,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1186,Z2185,(R u128 Z3085 128)⟩,⟨⟨Z440,Z4116,Z440,Z440⟩,(R u90 Z1431 90),(R Z2381 u78 78),(R u128 Z3311 128)⟩,⟨(R u7 Z710 7),(R u128 Z1641 128),Z2648,Z3690⟩,⟨Z948,(R u37 Z1914 37),Z2795,Z3945⟩⟩,⟨⟨⟨Z164,(R Z4067 u100 100),Z164,Z164⟩,Z1206,Z2259,(R u121 Z3138 121)⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,(R Z1473 u157 157),Z2415,Z3352⟩,⟨(R u14 Z759 14),Z1728,Z2664,Z3821⟩,⟨(R Z1017 u82 82),(R u101 (R u71 Z2000 71) 101),Z2829,(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),(R u101 Z2317 101),Z3211⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4148,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1553,(R u57 Z2490 57),Z3443⟩,⟨Z790,Z1819,(R Z2748 u113 113),Z3909⟩,⟨(R Z1072 u69 69),(R u57 Z2074 57),(R (R Z2880 u64 64) u184 184),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4039 u27 27),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1146 7),Z2150,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u1 Z395 1),(R Z4104 u100 100),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1390,(R u14 Z2349 14),(R u128 Z3299 128)⟩,⟨(R u14 Z656 14),Z1597,Z2594,Z3635⟩,⟨Z880,(R u101 Z1899 101),Z2778,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z451 14),Z4120,(R u14 Z451 14),(R u14 Z451 14)⟩,(R u90 Z1435 90),Z2386,(R u128 Z3315 128)⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1666 1) 37),Z2652,Z3752⟩,⟨Z964,(R u101 Z1937 101),Z2799,Z3949⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4071,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1213,Z2268,(R u121 Z3149 121)⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,(R Z1498 u94 94),Z2432,Z3373⟩,⟨Z765,Z1735,Z2700,Z3854⟩,⟨(R (R Z1022 u82 82) u116 116),Z2025,Z2834,Z3986⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4088,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2329,Z3231⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,Z1562,(R u57 Z2503 57),Z3501⟩,⟨(R Z807 u78 78),(R (R Z1839 u44 44) u164 164),Z2757,Z3913⟩,⟨Z1077,(R u121 Z2096 121),(R u128 Z2887 128),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4043 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),Z2158,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z415 65),(R Z4108 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u90 Z1421 90),Z2361,(R u128 Z3303 128)⟩,⟨(R u14 Z668 14),Z1606,(R (R Z2618 u59 59) u179 179),Z3651⟩,⟨Z918,(R u37 Z1906 37),Z2784,Z3935⟩⟩,⟨⟨⟨Z141,Z4059,Z141,Z141⟩,Z1197,Z2219,(R u57 Z3116 57)⟩,⟨⟨(R u90 Z469 90),Z4124,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1440,Z2394,Z3319⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),Z2656,Z3757⟩,⟨Z976,Z1958,Z2808,Z3953⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4075,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1221,(R u37 Z2278 37),Z3178⟩,⟨⟨Z538,Z4140,Z538,Z538⟩,Z1504,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3385⟩,⟨(R u14 Z771 14),(R (R Z1761 u66 66) u100 100),(R u37 Z2712 37),Z3896⟩,⟨Z1041,Z2030,Z2850,Z3990⟩⟩,⟨⟨⟨Z334,Z4092,Z334,Z334⟩,(R u121 Z1277 121),Z2335,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R Z1574 u27 27),Z2547,Z3524⟩,⟨(R u1 Z819 1),(R u37 Z1873 37),Z2764,Z3919⟩,⟨Z1089,(R u121 Z2109 121),(R u57 Z2924 57),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4015,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1124 u82 82) u94 94),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u7 Z343 7),Z4097,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u14 Z2342 14),(R u128 Z3292 128)⟩,⟨⟨(R Z625 u5 5),Z4161,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1583,(R (R Z2565 u58 58) u178 178),Z3557⟩,⟨(R u65 Z851 65),(R u101 Z1889 101),Z2769,Z3924⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R Z2168 u122 122),(R u121 Z3040 121)⟩,⟨⟨(R u65 Z430 65),(R Z4113 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1426,(R Z2377 u78 78),(R u128 Z3308 128)⟩,⟨(R (R u14 Z676 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2643 u113 113) u116 116),Z3668⟩,⟨(R Z943 u27 27),(R u37 Z1911 37),Z2792,Z3941⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,Z1202,Z2252,(R u121 Z3132 121)⟩,⟨⟨Z493,Z4129,Z493,Z493⟩,(R Z1470 u157 157),Z2409,Z3327⟩,⟨(R u71 Z749 71),Z1724,Z2661,Z3816⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),Z2817,Z3958⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4080 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1227,(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4145,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1515,(R u128 Z2473 128),Z3425⟩,⟨Z776,Z1791,(R u101 Z2729 101),(R Z3906 u27 27)⟩,⟨Z1054,Z2064,Z2863,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4036 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1137 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z366 71),Z4101,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1374,Z2346,(R u128 Z3296 128)⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4165,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1590,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3613⟩,⟨Z871,(R u101 Z1895 101),Z2773,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4052,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1187,Z2188,(R u128 Z3097 128)⟩,⟨⟨(R u14 Z441 14),Z4117,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u90 Z1432 90),Z2382,(R u128 Z3312 128)⟩,⟨(R u7 Z713 7),(R u128 Z1650 128),Z2649,Z3691⟩,⟨Z952,(R u37 Z1915 37),Z2796,Z3946⟩⟩,⟨⟨⟨Z184,Z4068,Z184,Z184⟩,Z1209,Z2261,(R u121 Z3142 121)⟩,⟨⟨(R Z514 u27 27),Z4133,(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1494 u94 94),Z2418,Z3353⟩,⟨(R u14 Z761 14),Z1729,Z2665,Z3823⟩,⟨(R (R Z1018 u82 82) u116 116),Z2011,Z2830,Z3983⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1256 u26 26) u27 27),(R u101 Z2320 101),Z3225⟩,⟨⟨Z574,Z4149,Z574,Z574⟩,Z1555,(R u57 Z2493 57),Z3446⟩,⟨Z791,Z1822,Z2753,Z3910⟩,⟨(R Z1073 u69 69),(R u57 Z2076 57),(R (R Z2881 u64 64) u184 184),(R Z4000 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4040 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1148 7),Z2152,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z396 1),(R Z4105 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1391,Z2350,(R u128 Z3300 128)⟩,⟨(R u14 Z659 14),Z1598,Z2606,Z3641⟩,⟨Z883,(R u101 Z1901 101),Z2780,Z3932⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1194,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨⟨(R u14 Z453 14),Z4121,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u90 Z1436 90),Z2388,(R u128 Z3316 128)⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1672 1) 37),Z2653,Z3753⟩,⟨Z966,(R u101 Z1938 101),Z2803,Z3950⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,(R Z2270 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,Z1499,Z2435,Z3380⟩,⟨Z768,Z1737,(R u37 Z2703 37),Z3866⟩,⟨Z1023,Z2027,Z2837,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4089,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨Z595,Z4153,Z595,Z595⟩,Z1563,(R u57 Z2506 57),Z3505⟩,⟨(R Z810 u78 78),(R (R Z1842 u44 44) u164 164),Z2758,Z3914⟩,⟨Z1080,(R u121 Z2100 121),(R u128 Z2894 128),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4044 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1171 71),Z2161,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),(R Z4109 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u90 Z1422 90),Z2366,(R u128 Z3304 128)⟩,⟨(R u14 Z671 14),Z1608,(R (R Z2619 u59 59) u179 179),Z3661⟩,⟨Z921,(R u37 Z1907 37),Z2786,Z3936⟩⟩,⟨⟨⟨Z155,Z4060,Z155,Z155⟩,Z1198,Z2220,(R u57 Z3117 57)⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,Z1445,Z2401,Z3320⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2657,Z3767⟩,⟨Z982,(R u37 (R u7 Z1962 7) 37),Z2810,Z3954⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4076,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z540,Z4141,Z540,Z540⟩,(R u14 Z1508 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3386⟩,⟨(R u14 Z772 14),Z1765,(R u37 Z2714 37),Z3899⟩,⟨(R Z1044 u5 5),Z2031,Z2855,Z3991⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4093,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1279 121),(R u14 Z2336 14),(R u128 Z3239 128)⟩,⟨⟨Z599,Z4157,Z599,Z599⟩,(R Z1579 u27 27),Z2551,Z3545⟩,⟨(R u1 Z821 1),(R u37 Z1879 37),Z2765,Z3920⟩,⟨Z1091,Z2112,(R u57 Z2925 57),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
