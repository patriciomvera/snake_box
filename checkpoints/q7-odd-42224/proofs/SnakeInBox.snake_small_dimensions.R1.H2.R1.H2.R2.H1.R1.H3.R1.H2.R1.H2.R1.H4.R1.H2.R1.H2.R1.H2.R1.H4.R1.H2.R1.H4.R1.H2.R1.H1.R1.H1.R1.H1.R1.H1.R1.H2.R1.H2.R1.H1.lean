import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (lf 57349) (lf 94905178124557991190806554) (lf 1585320401457348688) (lf 3506497)) (node (lf 46731190542357) (lf 1728707) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 12819112095) (lf 778319) (lf 17114783927) (lf 131951596797976)) (node (lf 16040452267) (lf 119311441666201) (lf 3227913) (lf 136352327729216))) (node (node (lf 581639) (lf 1581245) (lf 1603340847750594628) (lf 3244363)) (node (lf 84022336846697872777953286) (lf 98531217821735768159698950) (lf 69826572574827) (lf 3219847)) (node (lf 8265006124671624773776) (lf 1728595) (lf 8255135803) (lf 131951865233436)) (node (lf 12953460881) (lf 6241869907) (lf 3227927) (lf 16644595832))) (node (node (lf 24740957921293) (lf 96114251527134608856825886) (lf 9076870068535266394278) (lf 3359067)) (node (lf 119307817394327) (lf 128107668906183) (lf 62129722499121) (lf 12482723847)) (node (lf 1450151) (lf 1531274456545771540) (lf 14093884496544365527102) (lf 17046683692)) (node (lf 1499191) (lf 53332555767885) (lf 3359011) (lf 123159530176596))) (node (node (lf 927837191354318982) (lf 11806208975238779568176) (lf 13282196226605860028488) (lf 3424613)) (node (lf 51131384569877) (lf 1925315) (lf 2023651) (lf 16107233392)) (node (lf 59926672416781) (lf 1540278906820018198) (lf 3195139) (lf 109963645616186)) (node (lf 1107989974220161190) (lf 69825498701915) (lf 3309873) (lf 16107044964)))) (node (node (node (lf 286739) (lf 9224227823600260169882) (lf 6913040483) (lf 3227973)) (node (lf 10182981044251920580612) (lf 55531042054213) (lf 15772442795) (lf 3482023)) (node (lf 12819095703) (lf 1827023) (lf 9372063017957162926262) (lf 102265050841116)) (node (lf 1450033) (lf 119311307448473) (lf 3211535) (lf 1597519))) (node (node (lf 1630343) (lf 35738356244527) (lf 57731273482279) (lf 3178833)) (node (lf 118209782161559) (lf 8486466157489704943750) (lf 69826438324327) (lf 3408255)) (node (lf 6644097059) (lf 6107619411) (lf 17114816699) (lf 12885426220)) (node (lf 1466419) (lf 6376087579) (lf 3424537) (lf 123158724870216))) (node (node (lf 9887797121270329483268) (lf 106115691372703) (lf 9076870067985174806694) (lf 3342685)) (node (lf 972861642219094152) (lf 8560226109437932765320) (lf 13577312605488242360368) (lf 1105987)) (node (lf 1400875) (lf 121510599237781) (lf 2089185) (lf 109963377180726)) (node (lf 31339772698647) (lf 12839366271999406669900) (lf 3227943) (lf 136353669906516))) (node (node (lf 3288473609) (lf 1441187619047669808) (lf 16712081641) (lf 3408231)) (node (lf 10478164998020038606868) (lf 5436448837) (lf 2056403) (lf 85772107743256)) (node (lf 11068532865973856059404) (lf 9076798002144061571270) (lf 3260675) (lf 12483067962)) (node (lf 9076653868811560468630) (lf 69825498701855) (lf 3359035) (lf 136355548954736)))) (node (node (node (lf 1409359877) (lf 33539064438813) (lf 7181459491) (lf 3293511)) (node (lf 14295441557) (lf 97926090784102505085681668) (lf 62129722662989) (lf 3375481)) (node (lf 106113677910169) (lf 62128917192781) (lf 25233924152) (lf 109961632350236)) (node (lf 35737416605713) (lf 136904298930329) (lf 3326223) (lf 14362894422))) (node (node (lf 40133852209157) (lf 69823350956087) (lf 61029808365639) (lf 3391829)) (node (lf 1253401) (lf 44535120453641) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 56628540137507) (lf 14698586323) (lf 2089087) (lf 647212)) (node (lf 3959840803) (lf 14967070931) (lf 3244315) (lf 136352864600136))) (node (node (lf 647185) (lf 140200551866543) (lf 57731273498697) (lf 3342687)) (node (lf 50031738724379) (lf 745549) (lf 1007715) (lf 1695879)) (node (lf 58827831877675) (lf 990909030104334484) (lf 2040049) (lf 123157516910646)) (node (lf 11437260579666835947558) (lf 14832853149) (lf 3260715) (lf 126458199326806))) (node (node (lf 1543675923) (lf 869299194305052832) (lf 1925227) (lf 3359083)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 1728691) (lf 105563317338136)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 3416479) (lf 13087801408)) (node (lf 66524816023577) (lf 140202833862871) (lf 3277117) (lf 66524816023577)))) (node (node (node (lf 1105927) (lf 12685107357) (lf 13134568226422340206660) (lf 3457353)) (node (lf 30238650343447) (lf 1630279) (lf 13429734148749316948012) (lf 3473785)) (node (lf 106113677861009) (lf 62128917192721) (lf 2056315) (lf 117658213859356)) (node (lf 11216124826914795126800) (lf 9150593986187843141784) (lf 3227925) (lf 15435874371))) (node (node (lf 13490069641) (lf 69823216705583) (lf 13208364209916567371846) (lf 3539285)) (node (lf 1261038683667218440) (lf 12101424440460528091144) (lf 9372026984762365821102) (lf 360455)) (node (lf 10847144912193109417990) (lf 51132995624981) (lf 1720444884832075870) (lf 819244)) (node (lf 12550856883) (lf 1810525) (lf 3440925) (lf 15435874383))) (node (node (lf 1433745) (lf 9371810785588483047582) (lf 66528037642341) (lf 3490145)) (node (lf 120409073885339) (lf 1695949) (lf 811059) (lf 15033491552)) (node (lf 15704998059) (lf 52232641470487) (lf 1974465) (lf 136351656640566)) (node (lf 11437260579116744491030) (lf 14832803997) (lf 3440941) (lf 126458870415456))) (node (node (lf 3422740499) (lf 680003) (lf 7449960547) (lf 3244399)) (node (lf 6375596055) (lf 15906480325) (lf 16712130775) (lf 117657945423896)) (node (lf 11879702699) (lf 119311441764505) (lf 3547567) (lf 123158187999296)) (node (lf 67623924883483) (lf 1843297) (lf 3375425) (lf 67623924883483))))) (node (node (node (node (lf 155653) (lf 9224227824150620029098) (lf 193520556818512) (lf 3522881)) (node (lf 46730922074117) (lf 1859779) (lf 16040960235) (lf 3408241)) (node (lf 10671579287) (lf 909391) (lf 16577781975) (lf 136349643374616)) (node (lf 12819226791) (lf 136903762043033) (lf 3178765) (lf 139650862661696))) (node (node (lf 1122439) (lf 1548445) (lf 1603340847951945796) (lf 3260747)) (node (lf 84023517438318590189256710) (lf 127008023060679) (lf 69826572574823) (lf 3416479)) (node (lf 8265006124671624741008) (lf 5839167571) (lf 2089211) (lf 136349911810076)) (node (lf 16174817457) (lf 8255152219) (lf 3277079) (lf 17047249022))) (node (node (lf 24740957888517) (lf 106115691405495) (lf 8781695141208057757862) (lf 3440987)) (node (lf 119307280507017) (lf 119310502125705) (lf 13577312605488510992464) (lf 12483354682)) (node (lf 1368201) (lf 1531270608053633044) (lf 9408965512754617893054) (lf 102266795671606)) (node (lf 31339772796951) (lf 53332555767837) (lf 3457315) (lf 14227898452))) (node (node (lf 1187857) (lf 11806208975238779568176) (lf 16175145191) (lf 3457381)) (node (lf 51131384569869) (lf 1925339) (lf 2023635) (lf 16643981319)) (node (lf 11068316686594672508940) (lf 1540282755446259734) (lf 3219847) (lf 13893058618)) (node (lf 1107989974220161174) (lf 53332690034719) (lf 3359031) (lf 16643981412)))) (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 7181475939) (lf 3211591)) (node (lf 10182981046450943836164) (lf 55530236715013) (lf 1941613) (lf 3359091)) (node (lf 14966579351) (lf 1958095) (lf 2039929) (lf 105563585773596)) (node (lf 35737416622125) (lf 136903762026649) (lf 3244303) (lf 1695939))) (node (node (lf 1122313) (lf 69823350956091) (lf 61029942616135) (lf 3211601)) (node (lf 118209782210711) (lf 1646665) (lf 61030076833839) (lf 3441023)) (node (lf 6644129827) (lf 5839151123) (lf 16846250171) (lf 548908)) (node (lf 3959873587) (lf 6107586587) (lf 3490073) (lf 13422592072))) (node (node (lf 13691388045) (lf 140200686117047) (lf 1908841) (lf 3244383)) (node (lf 972865490711134344) (lf 8560262138234951729288) (lf 13577312604388730732592) (lf 1597575)) (node (lf 32438747504683) (lf 990910679573217476) (lf 2089153) (lf 12214460470)) (node (lf 34638307680279) (lf 12839366271999406604316) (lf 3260711) (lf 139652204838996))) (node (node (lf 5435957257) (lf 1441187618913452080) (lf 16175145161) (lf 3424615)) (node (lf 85837127663780156267462668) (lf 6241787981) (lf 2056371) (lf 10200907800)) (node (lf 11068532865974057410572) (lf 8191327264458147414166) (lf 3285391) (lf 126456320278586)) (node (lf 35737953558553) (lf 105784551419033653416149022) (lf 3522875) (lf 35737953558553)))) (node (node (node (lf 4630585349) (lf 35738221912093) (lf 15772475619) (lf 3342663)) (node (lf 14295474325) (lf 97926681079912863791333380) (lf 62129722662957) (lf 3408249)) (node (lf 88521223381137) (lf 53331750395921) (lf 206716307046456) (lf 10469629980)) (node (lf 62126769446957) (lf 136903761928345) (lf 3457297) (lf 15033983072))) (node (node (lf 40133852274697) (lf 69823350956079) (lf 61029808365607) (lf 3424597)) (node (lf 1261021641035644936) (lf 44535120437257) (lf 110621361578709332567638062) (lf 10201653272)) (node (lf 56628540203047) (lf 14698602707) (lf 69827243663455) (lf 14227767340)) (node (lf 3959840787) (lf 14967070875) (lf 3277083) (lf 14228774996))) (node (node (lf 385055) (lf 140200551833775) (lf 66528037642343) (lf 3375457)) (node (lf 10404368998033204142098) (lf 876621) (lf 1007699) (lf 14228185172)) (node (lf 10994520702001000833058) (lf 990910679573102740) (lf 2040033) (lf 12214632502)) (node (lf 11437260579666835947542) (lf 15101305045) (lf 3309867) (lf 131955757547606))) (node (node (lf 3422724115) (lf 1597507) (lf 7449976939) (lf 3178861)) (node (lf 2080595991) (lf 7315496973) (lf 1126035161941164210) (lf 13087473688)) (node (lf 4228243495) (lf 123709622509781) (lf 3449251) (lf 109964048269376)) (node (lf 1531963) (lf 140202699612375) (lf 3326269) (lf 1531963)))) (node (node (node (lf 73735) (lf 1548475) (lf 1603340847951945826) (lf 3490121)) (node (lf 47832447000599) (lf 56630687899719) (lf 16175177933) (lf 3506553)) (node (lf 123705863905425) (lf 101553901283135817486237712) (lf 8523833451) (lf 123155772080156)) (node (lf 11216124835161333678096) (lf 9150593986187708924056) (lf 3277077) (lf 15436636262))) (node (node (lf 13490135177) (lf 69823216705567) (lf 13208364209916567371814) (lf 3359063)) (node (lf 1261038683667202056) (lf 12101532526851584983048) (lf 1974385) (lf 1105964)) (node (lf 12282355879) (lf 46734814781461) (lf 1720444884832075838) (lf 15435874348)) (node (lf 1466517) (lf 53332555817045) (lf 3473693) (lf 16107044943))) (node (node (lf 1302663) (lf 1581121) (lf 62129454227529) (lf 3514795)) (node (lf 119857371906203) (lf 1679555) (lf 679987) (lf 1106020)) (node (lf 33538393350187) (lf 47834326425623) (lf 1843393) (lf 105565599039546)) (node (lf 105015642742935) (lf 14832738461) (lf 3457325) (lf 131956428636256))) (node (node (lf 1220629) (lf 811075) (lf 8255299691) (lf 3285391)) (node (lf 6375858207) (lf 15906480269) (lf 16712130743) (lf 123155503644696)) (node (lf 12819243183) (lf 136904298930391) (lf 3383707) (lf 12885721152)) (node (lf 94905178124558541550665770) (lf 53332690051153) (lf 3408193) (lf 94905178124558541550665770))))) (node (node (node (node (lf 286725) (lf 9224227824150620029082) (lf 193520556802128) (lf 3547567)) (node (lf 46731190509573) (lf 1613893) (lf 15906726059) (lf 3441009)) (node (lf 12819095707) (lf 1712335) (lf 16577781943) (lf 10469343260)) (node (lf 16040583343) (lf 123709622493337) (lf 3195149) (lf 13422362691))) (node (node (lf 1237127) (lf 1564735) (lf 1892455) (lf 3293515)) (node (lf 84023517546408279781031942) (lf 7896134315035445444742) (lf 62129856897071) (lf 3359103)) (node (lf 2886000675) (lf 6107603027) (lf 2056379) (lf 12214255660)) (node (lf 16174686353) (lf 6241869851) (lf 3326231) (lf 116561655005256))) (node (node (lf 42334217805837) (lf 140200686117051) (lf 9076843046387410583718) (lf 3178845)) (node (lf 720660063086346376) (lf 128107668906181) (lf 13577312605488510992432) (lf 12886007872)) (node (lf 1450121) (lf 12544200348022960848916) (lf 2089209) (lf 12214362166)) (node (lf 34638441930791) (lf 53332555702301) (lf 3522851) (lf 126458065109076))) (node (node (lf 1140957193) (lf 1441187619047702584) (lf 16712016103) (lf 3506533)) (node (lf 10478020865789331144716) (lf 1053962173398220994) (lf 2023603) (lf 16644104312)) (node (lf 11068532865974057410602) (lf 119311441649815) (lf 3227907) (lf 116560715481146)) (node (lf 1107986125593821334) (lf 69825498701911) (lf 3424567) (lf 131956831289446)))) (node (node (node (lf 1589382) (lf 35738222026797) (lf 6778806307) (lf 3227975)) (node (lf 10537345173) (lf 55531042086981) (lf 62129722712165) (lf 3391859)) (node (lf 14966841503) (lf 1712209) (lf 25233924200) (lf 10469531676)) (node (lf 62125695688749) (lf 136904298930377) (lf 3260687) (lf 14228676692))) (node (node (lf 13745036271621) (lf 35738356211759) (lf 61029942616103) (lf 3195219)) (node (lf 819742003801809030) (lf 44535120453701) (lf 69826438324271) (lf 3506559)) (node (lf 10699552943005631823907) (lf 102157552558725185994768402) (lf 16846119099) (lf 1597484)) (node (lf 3691405347) (lf 104576584825608357357961242) (lf 3522841) (lf 126457259802696))) (node (node (lf 253969) (lf 105015911309471) (lf 62129454243941) (lf 3277151)) (node (lf 1269787) (lf 8560262142083443769480) (lf 16174948529) (lf 13422878792)) (node (lf 32438613270563) (lf 990910679573217428) (lf 17114800353) (lf 116560447045686)) (node (lf 30239992635415) (lf 12839352759550854397980) (lf 3309863) (lf 123159664394326))) (node (node (lf 5436219409) (lf 12953575601) (lf 16712016073) (lf 3506535)) (node (lf 10478164998020038557708) (lf 6241755205) (lf 1859795) (lf 100065759117336)) (node (lf 3288719399) (lf 9076770979996205891734) (lf 3326211) (lf 131953878499386)) (node (lf 66524816023607) (lf 105785658228184424664121374) (lf 3195197) (lf 66524816023607)))) (node (node (node (lf 4630618117) (lf 1423171021246398492) (lf 128658297348290) (lf 3408201)) (node (lf 1237015) (lf 112163609419970) (lf 59930162339885) (lf 3424633)) (node (lf 106113677893785) (lf 62128917192777) (lf 206716307046456) (lf 13892812828)) (node (lf 62125695672337) (lf 9150593986187843240136) (lf 3490065) (lf 819267))) (node (node (lf 9740205138888510980100) (lf 69823350956063) (lf 56631493189671) (lf 3473749)) (node (lf 1261038683667218452) (lf 57729796874249) (lf 110621361574202983892762670) (lf 10469212167)) (node (lf 10846928735012479320070) (lf 981902380739748034) (lf 69827243663423) (lf 14362001452)) (node (lf 1499315) (lf 14698569883) (lf 3326235) (lf 14362001487))) (node (node (lf 9961593105864873607174) (lf 140200551833759) (lf 62129454243913) (lf 3408225)) (node (lf 10404369013426501148690) (lf 876635) (lf 1007667) (lf 14362001415)) (node (lf 10994736881380318601250) (lf 1761367) (lf 2040001) (lf 126456051843126)) (node (lf 11437233557518980268054) (lf 123709890928797) (lf 3375405) (lf 136353804124246))) (node (node (lf 5570207763) (lf 565315) (lf 8255283307) (lf 3309933)) (node (lf 6375596059) (lf 14027432133) (lf 17114800375) (lf 109961363914776)) (node (lf 7449468967) (lf 119311441764553) (lf 3482023) (lf 116561118134336)) (node (lf 34638710399027) (lf 8265145767599913156766) (lf 3244351) (lf 34638710399027)))) (node (node (node (lf 188423) (lf 12685107357) (lf 13134568226422340206660) (lf 3162443)) (node (lf 47832446984211) (lf 98530627489893313900199942) (lf 1957999) (lf 3539321)) (node (lf 123708011454617) (lf 132506252353737) (lf 8523833435) (lf 10469802012)) (node (lf 12953460911) (lf 1794139) (lf 3162391) (lf 16107724912))) (node (node (lf 1155085) (lf 69823216672815) (lf 13208337187768711561254) (lf 3424599)) (node (lf 84122774184073) (lf 12101532530700077023240) (lf 62129856913489) (lf 12214255623)) (node (lf 15503646887) (lf 51132995510293) (lf 1720444884831944766) (lf 16107044908)) (node (lf 1548437) (lf 53332555816989) (lf 3522845) (lf 16643981391))) (node (node (lf 1433735) (lf 35738356260913) (lf 66527500738633) (lf 3375461)) (node (lf 1286173) (lf 1794253) (lf 1666398938913718322) (lf 15435874311)) (node (lf 59927477723179) (lf 1540282755446358086) (lf 1144050660901912768) (lf 12482797626)) (node (lf 135802505322663) (lf 1826911) (lf 3522861) (lf 136354475212896))) (node (node (lf 46730922074131) (lf 1614019) (lf 7449960491) (lf 3309935)) (node (lf 10551960982613777399830) (lf 663631) (lf 17114783975) (lf 10201366552)) (node (lf 11745452199) (lf 123709622509721) (lf 3178761) (lf 126456722931776)) (node (lf 94905178124558541550665754) (lf 1585320401457348688) (lf 3440961) (lf 94905178124558541550665754))))) (node (node (node (node (lf 548869) (lf 9224218816401005428890) (lf 1859683) (lf 3195205)) (node (lf 10182728842672787832836) (lf 55530505183301) (lf 16040943787) (lf 3457393)) (node (lf 14966579355) (lf 1695943) (lf 16577650871) (lf 100066027552796)) (node (lf 8781505959783715651750) (lf 136903762026697) (lf 3162383) (lf 13423370312))) (node (node (lf 1368199) (lf 35738356244535) (lf 57731273482311) (lf 3342667)) (node (lf 100615985504407) (lf 8486430125394151096454) (lf 69826572574767) (lf 3383707)) (node (lf 3422871587) (lf 5704933395) (lf 17114816747) (lf 12482723884)) (node (lf 1080969475564880016) (lf 8255168603) (lf 3375385) (lf 117661166649416))) (node (node (lf 9887797112474236461060) (lf 106115691372719) (lf 9076870068535266164902) (lf 3277149)) (node (lf 7969714099905612644488) (lf 7969930299079227113608) (lf 13577312605488510795824) (lf 1597447)) (node (lf 127555161342088) (lf 1531274456545656852) (lf 2089201) (lf 13087719478)) (node (lf 34638441930775) (lf 51132995575837) (lf 3211559) (lf 131955623329876))) (node (node (lf 5435957261) (lf 1441187619047702576) (lf 15638257865) (lf 3359079)) (node (lf 10478164980977407000588) (lf 1679437) (lf 2056419) (lf 17046757502)) (node (lf 11068532859376786292748) (lf 122609976631495) (lf 3252619) (lf 117660227125306)) (node (lf 1107989974220062870) (lf 53332690001951) (lf 3506487) (lf 136354877866086)))) (node (node (node (lf 872488965) (lf 35738222026781) (lf 7181492323) (lf 3260743)) (node (lf 117108525703317) (lf 55531042021381) (lf 59930565189677) (lf 3252619)) (node (lf 88521357631641) (lf 53331750395977) (lf 206716307046456) (lf 13087506460)) (node (lf 62126769446959) (lf 123709622395033) (lf 3293455) (lf 14362001475))) (node (node (lf 40133315338245) (lf 35738356211743) (lf 57731273252903) (lf 3375445)) (node (lf 963857191877664902) (lf 40136939708425) (lf 69826438291503) (lf 3539327)) (node (lf 1368103) (lf 14430150867) (lf 137454792966332) (lf 13422362668)) (node (lf 3691405331) (lf 14967087323) (lf 3195163) (lf 131954818023496))) (node (node (lf 385041) (lf 140200551866551) (lf 66527500755045) (lf 3318163)) (node (lf 32437539397651) (lf 8560262142083443753096) (lf 8892402629997261095088) (lf 1105999)) (node (lf 58826892337187) (lf 972894631594852500) (lf 17114734785) (lf 117659958689846)) (node (lf 34638307581975) (lf 14832853205) (lf 3195179) (lf 14362116182))) (node (node (lf 10035389090457605734408) (lf 12953460897) (lf 1117024664621465800) (lf 3178857)) (node (lf 8117414157133615939724) (lf 5167947789) (lf 1859763) (lf 102264782405656)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 3350935) (lf 136351925076026)) (node (lf 66524279136281) (lf 105785658223678075989245982) (lf 3244349) (lf 66524279136281)))) (node (node (node (lf 4630683653) (lf 12953559227) (lf 57731139264581) (lf 3424585)) (node (lf 30238247673875) (lf 116561924366530) (lf 13429734148749317144652) (lf 3449251)) (node (lf 123705863938201) (lf 53331750363153) (lf 136905708339416) (lf 116558702215196)) (node (lf 62126769446929) (lf 9150593986187843240088) (lf 3195157) (lf 1597540))) (node (node (lf 10268844169) (lf 69823216705591) (lf 61029808136231) (lf 3490133)) (node (lf 10330428896601853558792) (lf 12101532530700077023300) (lf 140203907735783) (lf 10470088732)) (node (lf 10847144907794593103878) (lf 1744981) (lf 69826438225983) (lf 15033172012)) (node (lf 1532083) (lf 9224371956933029675162) (lf 3391773) (lf 15033172047))) (node (node (lf 1187975) (lf 9371810785588751483038) (lf 66527500755017) (lf 3440993)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 811091) (lf 14362402902)) (node (lf 15704899755) (lf 52232641470535) (lf 1974497) (lf 131953610063926)) (node (lf 11437260579666835849238) (lf 15101304989) (lf 3391789) (lf 15033204832))) (node (node (lf 1812127763) (lf 581699) (lf 7315742763) (lf 3211631)) (node (lf 4228112407) (lf 14832738501) (lf 16712130791) (lf 116558433779736)) (node (lf 7449600047) (lf 136903762043093) (lf 3514795) (lf 117660629778496)) (node (lf 67624193466427) (lf 9371954918371161129118) (lf 3350935) (lf 67624193466427)))) (node (node (node (lf 319495) (lf 12953559197) (lf 1603338648727339076) (lf 3195211)) (node (lf 47832447049751) (lf 98531217785703672605851654) (lf 62129856929895) (lf 3187075)) (node (lf 8264866511433774596240) (lf 8855446076609906966672) (lf 8523833403) (lf 126454307012636)) (node (lf 16174686383) (lf 6376104027) (lf 3211543) (lf 16643981379))) (node (node (lf 24740152582149) (lf 69823216672799) (lf 9076870068535266394310) (lf 3490135)) (node (lf 119307280507029) (lf 12101532530700077006856) (lf 62129856716849) (lf 12214919222)) (node (lf 127005875364007) (lf 1531274456545771588) (lf 1720444884026638398) (lf 16643981356)) (node (lf 12617924756) (lf 51133398294557) (lf 3522847) (lf 117661971955796))) (node (node (lf 1433759) (lf 35738356228145) (lf 66528037642313) (lf 3391845)) (node (lf 51131384569883) (lf 1794243) (lf 2056439) (lf 15436144742)) (node (lf 59927477755949) (lf 1540282755446358038) (lf 3187075) (lf 13087752250)) (node (lf 855784546461073558) (lf 53332690034775) (lf 3178801) (lf 15435874404))) (node (node (lf 46731190509587) (lf 1630403) (lf 7181459499) (lf 3342703)) (node (lf 10805829787) (lf 647239) (lf 17114783959) (lf 126454038577176)) (node (lf 12819226795) (lf 136903762043081) (lf 3211529) (lf 131954281152576)) (node (lf 94905178124558541550600218) (lf 193520556818524) (lf 3473729) (lf 94905178124558541550600218))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd616682cb05ea0a5a1e2c5d107860f122ebc4050ae6195a130c3230685072622c850f103a09a206fc6030c6e143a027c02b001e004c016802f00d20254097804d009e21840e781c901be09840b545d5854611122e8c3c3068d173e2cf84298d4216ba130c429042609840b185fb0b771a8c2eb44298852107224bc4d7068510a6168842910a509be13781468853125c225846b0852124c2a04497828e125c2af85130aeb068c2a0455f8926116421445418dc21e740064497892e144e3b886c50019125e13784778dca11863d0800c84df0e4c13780ca8853108c2dd8166878b1014196c84b0c610b4636d85d0839b1cbc1ac873281bf037c0b5c72d0d7600320aec8150d25055641285b681bf0134027802d10c207240e78095005e00ac002800300020cb4051815502d6084c06f815d078a158c2e38137039a10a4168841d8de61acc00642d1881204bc0358069005e004c01582d1089a10741e4c65f0ae21a0c26541cd80d600bc0168011002600ac28986310c6a15c42ba86550cc607342048420839b073437e43c5809e00142e7886510c507e629281b7040d07363d58095080a04720b5c095025e0134027802d10c2073c0e681c90002000c19680a302aa0374034802f00c601440088013001e00ac0038005078a096c13085f90bf617f42bd85710ae61a2c2db85d70d2a03b40b583a508ee218c16b85630c3a188c2e3855f0ad604dc32286730b6603540fc84970812172c2ea83c907f2192c23087030aa21c02230c54108c218b2325c44f0a1d18b6065812100b6176e1ac85d98f1a00322eac32309b90c7618e82cc8a8321ac3d2449784b6125c25d85110baa15043d545d5828e069c02e85d18f2e0032230c39307121f2221ac6d30f6601821e2c095025e0134027802d10c2073c0e4800100060cb4051815500d200bc0088013001e00ac0028435074a218c2b185c7026e118421483c50b971024249844d02d616ec20e44618002013c0028095025e01340168861039e07340e48003065a028c0aa802b001e004c008802f00d210d41d288630ac6171c09b8051000e0f0c19184610812172c23b82d70c4615ac2d980d503f21374345857b0c5e0d0a2e5c16b084216ee2ec859d8d2e19822b3c75f0d860032230c6fd0f5604763eb811d071e032a21ac0ed0b7216ec2b985750c66176c0b585130852124c1e2c59d05a30b443b985590f5d0b461ac8775086a1f1a08ec77b023a1f5a0aac069005e00b4027804d0022004c007802b000a000c16882d3078a084406a81550b6619ec2e843c588c215c42fd8261078911862db85d701da0bc40b543c585ce11840b585db0aea16ec07683b9078a0f1c2b386f10ab61bea2cec6f50de21c0421ac46b0869159e2b387870f521e9414a838501220d4a2b3c3590f821dd42a6c38f023a032a230c49505e210a407685b90ae618cc1a3432d809a013c0028003000216742cf85a10b46157c2b185670ad616bc2e7862d0c9619e42e5860f026e219406a886303f20544108802d00d200bc0088013001e00ac19680ed0b7216ec2b985750c66176c0b5849508c1150623687e288c30254230442988521bf2289c3230689118637e8347085110d60d1814688531eac1adc7c306b302441c480c8865b0134027802d10c207240e681cf00d601a401780510026003c015800700060bc41e283c702d617542eb85d90af615c42b9863b0cce1a2c35286830d2619841ad842909ae0cb421083590a7a10d44338438886b10b4288866f098e1182214c095086a0fac26e8409086610a42a085130dfa1534436886b90d60e2c3d8486d90d221ae04880c88a9b1f043e5854d0f9121a61c983810fa9219e26584b2886b0d741f684dd086614ea1adc04d009e00b443081cd005e01440038001086a0a741ad84dc90cb0b54068815490c7187c2d78051009a001c00180d502a20b5a430c0050006000405081350b46217e33d85ca90bb210c329485b820e036a42cc4e5037d178e11b853c8b4f02d4252c5e30d4e169a24fc4a5093e215e02a82d70b121a8430f485583c2079408480ae90a71b34428c78700190f561ea834c909f0ffc426c6010cb3196c32c484b8d461952424c32f06d91a064218680905b20b4352466b8d2e19aa423c711108b0f0c1ff48438d4e1a92420c52509e520fe34b8694907b10ec41186909077040c05648398946131241bc3e507fd20d61ec852e90671aac2f2c6970bc9104e0da813d03c211142238413030a12e2418c35f105f1aac31ec6970c7920b635385f890570cbc1b448298d161372413c055006a161c34f857c8c2710ec26c81d48b23184c2b7c0550ade164231bc5790d3915de2bb8636904b1a8c2fd48238d4e199a410c6a70bc5207e132881d8d2a1a5c2fe481b801601542b086a10b11159600585670ac920662bc8602902f0dc404a81d2902b1a8c3184813889e1eaa408c4090835203e00582d70aca1a3c310480d8812113c405c50f10131a4c2b8865f0835201e3518692900b01540cc85870d3e177a401c463027a051a400c7610ed21d94144833e8fff055c170c2e100191ff604d83608ff7027c1f3822f0ff30d7c26d81d28fef0c441e284048feb0ef41ef83fe8fe71d5422987568fe31fbc3ef84530fc11fbe22c844f0fc91d4e3a984590ead1fb60c982628fd71afc36281ed0dc9) (ReplayFast.packedGroup 6 0xdb41b7833307ed0d4e1a88353065e0e62313c62705ad1de6245852e8b5716ac32d869b0a2118de0f281e3030618da2ebc3150a2a175c34a477189a60d023afc099012e206a318c2890c611d1e1ee83708e5b026c0e945ad853610f22d4c6970b5115e62bc85ac8b13162402a470f83e2064c06f46f385361b6620484388da702440df46b7812606fa345c81904cd1a0e40f85108c3b143430e88108ccf21342024661862a101232fc20f04c9192e291863b8dce1e8c00646218c420b5a319c4eb037d18c620484188c5b02a41b646238726145a307c28908b6108a24bc497083d176e14483468bb3064c13545b9844a07822d7c0a903c515ee03d80f08ad70b5c2b586228ae7124c0b345718a2a02d434d865b0b55158e0da81e48a9b02a40f24483803a007c0ea44018d4e18ea1e2c0a700c1067e0cf80608757128c1f2853e874b065c1adc31909950d66154846705490d1624184b9030a0604101431f80d209a216cc47308f21062083c10707660fda166c32306bd0936204843a83f7147c0fd41f989aa14f20aac6970c65040611b81d281ff035c1268204809b128c261402f8a0e078a016c2a306e1000e30f82d6800300b420e8001012a00bc03180110026003c0158003009a023406281150a2501364298359009a1adc36286d30a9a03fc36c404d86b201342ec868b01ff17441e180fe809b1c3c1c781010019000e017885304b60134285809500d20044009802b06b2000c04680c90702055410581f90da61b5c13086310ae206fc34981b50fd614420fcc08d01920e041ac85d904160234006879104c218c42b881bf0d2606d428881ed0e8d055604681f902fe055435f41f9811a00340bf874702ab088c028c1b5037d013e11181be800700ac04a835900d600440098003071e013c35b86d3078a1b62027c003005602541ac806b0022004c325868a800700ac04a835900c60554001804f0d6e084c35d404f8d16082c065820f001a0b7c3af81b70a4a014406d804e800700ac04a8359009a00040088013001e000c36580290d6e039436d82f50b72119c2b986df0cc219ba001c02b012a176c001868a82ff07b42de4003809a025400080690022004c00780e50b7215cc3198261000607b4006827f05021e443a3850706d905563c582d8822f1d1c00641018ee21534165846b063d03fe34180e681430f9429e405181fe013e1028207020205fa026c02f0056214c04a847706b20e4c23682cb0c5a0b3433340078aa61de2001c15501c90006016841d005e214c04a802b005e013c20086f3011a031408a850b03f200040e081ed0fd61dc40064001822e025401586f3011a03241c08359002600bc035804f080200b4028804d000e000c00080a10b3e168c2b1856b0b5e183c06983ab07520e9432986550af615c431d86310cbe0d143df835d053e19bc1ad4117812a00ac379808d018a045c38ac6d90e1f1e4c00641f9812a00ac1ac802f009e10040fc86fb8f1a1b4c00646f3809e1a9635b868b8e1e0032200c401011a0324429839308ed100638786b70e2a1c44391839308da0d6433343a587520e9420041f983f20d16027802d009a0044009800300020984051859f0ac616bc06983ab074a0d12339c13b00c105fe0bf80608b9700a42e545b78d4616da027c02d009e1072333c517059e0bd20aac15504d5172e1678516860b107c0d3c68b0cbd047633d860e809f19cc22581a70a16047412d804f012a00bc0098305004e1b3423584670db61b8436f84090cde197432f857b0ae2199c349843b0a1e128c3f586e7036a14040f24305805e2144339846708d604740348013001e00343cb872d0f3a172c3cd42d985b20c141838297058d172e10985ca8ce70254035802f0022004c01586730d9600a436683590da60bd41e2838f0db119ce017867310a11a2e2b886930a1919ce04a806b0022004c01583590cc6192e1c7800d0f1a0f143c945bd84d613362fe84618ae61a5428840df81be09aa0d3c02f034e1184366846d0dc91186428846d08ed069e04a802f00560b340d342cf89ee13e415442cd8d9600a436686e506b20e4c17a41a7805e2144015800f00260044031802f012a04742de825b08c203741c982cd0196069c02f855302410b361c983590c96145c26684f709f20b3c166827d055116f60a3802710a2051c013816b0426176c3398393071e21a43ee8323078616f41a146838c661a5c2dc4673828e009c331411d805a047420e466f8812113c20f4663801a0b2e13e827f0595192e16c878b060a0c1c14b82c88c6b04ec31a82470c7313940f346378202018218fc27d04fe0b6c3c5831f058d18d612381de8c5b0c1418382cc8b7b18e407681cd8af216f208ec02f10a60254035802f0022004c015811d039a1ca230ec8070cbd15d60ce8060839b153439b83c50399047604a806b00d2018c0088013001e00ac08e455f8d0609be351865e83f30574288411d819a0474137846b08ce11b42ba87710f3a1e6c3d082210abe172c0a4821103f21d7a2bac5750c3a003437086df0abe172c0a4821103f21b0a30ec20b04421dfc2e5877c8aeb1b94006426f84de09f413f82db0f161dc416582c9071e156418f426f823a09bc00680270d8a051c2ba849308b20f24211426f801a009c362826f0dc904761ac811d078a1f0a301c3310699)) (q (ReplayFast.packedGroup 6 0xf3c1a6468786321a1a460c09b0e5a136c1af48bf84ca17e42008843117b0d7c26980a091770a641b148b98926131245bc815068122d621c866d0cd61714355835d1167134c453480186460cdc40048b189ea148c27942f7869a0bdc14a48af88da145a456c267099620ae2e085fe834b13e41bb882a82fb05f40ab419f834a067a163c285058d16e609785b88c4b0a743038620887f13942778467087d0f1631282f70c8504fe12381e103c604fc1e248ab86520cac40748a9835a06bc2b048a787ca14e2452c41909ae0cfa419c4fb0a2d127e26584c506320c4424f4595846e06ac3c488330e59034606885949147212c29e48a18b4a194244fc1b1081a137244ec4d70879226e041856490f718842068564903b000c43e887b10ad19d611b853a85af0b5c33a44ad895a14ea095c8290256080235ec27904ea0cfa241c4830d79124640e8262805b140c01643f7896a21bc1fb442390de108c2488002913302540f1487d847e08f42c4457181ee15c21e5c2ed07951d1643e81ab0e89225e1dd83fe912b007400d80b891270f8c1ff48918a92151c3ed488f85fa0c0c264488d85d60ba41a3488b84461c12444c67d07ed221e140828309e5220617e83010805191618883c107f90bb61a082ed06850f2e2b5864707950fae44085870b1a191432683eb064609841a082ed0795221644083ea910709e413a834281f303e405a4881864a0e7c1a04595864a0eec1f0859490ff0c0c180853890fb09e413d88288477147c1f4823a8473147c11c887b894e14ea211c86f08460a3400148798a3e089c0d582650bf220842f48843020207440fd81fd0f0614f429d8097013205d409283a901a604dc42f85b290ef12443104875845614f23c1c22b0f0521ce251853890e3100c25f853e90df1234436c40b083521ae19283bb068108ee11d853c8d031a0426248698456197a433c7050e6e1cd4191878a90cb007400d80b6904f08cc11a85688c2b09bc30a481b8a3e08ac050481183c2079408480ae8f37106c3c8c55f09891e2e04083c306811e2628f80a08f07147c351475f8a7220bc1ae46d187760f0431346cb8a3e08ac13186c7905a1a8a353c317061e1a5a351c4a30a751a862b48607053d1a7e204843c8d2f0f841f488568d1f0c9c1a0468d8aaa15143c146898926183a343c31110ad19ee1ee83fe800f1554003459185fe164415046718326132a32dc64f0e0a083438444f789ee13e43e8464f841e084c393458b80820c5c2c5464389d20d32320c56f0ca118fe139861110351896274834e8c3f13c41a844438886138422344b984fa0d42209c50508250c1e18384b8822f1afc08b400d8dae003230dc6df0c350d66183835885cb1b4417246118d9e18422fbc0190bed09fe014827e84e71b2413942cf860e0b3a154c30705510a9618382a4854f0c1c15346198da21862150c2ff05410a7e17f829e853b0bfc14e42a184ee0a8214fc277053d0a7613b829c85cb1b2c172400d8f22003230dc79b001918663c5800c8c231e2400645f78d8e003216fc2df001909fe13f800c84e709cc00642818502003216dc2db001909f613e800c85070a0c006456d8bee15b22f9c5f70be516d62fb85b48b4b17dc2d242d78c9e0b5a02ac64f00a918363278610801719ec00545c98d1e17222d0c68f0b41166634785988c0f1a3c30640038d42000a2b0c6a10ac1181635086068bdb1a842f645978d42165a2c2c6a10b09161e34f8586825b181409640fd8c0a03f22eec6050bb9185e34b861689bb1a8c26e458b8cb6162a2e2c65b0c7d170e32d861a8b1f1a242c7406f8d1201ba2e0c6890d0d16fe344861889031a9c24045958d4e16522c9c6a70b25137634684dc890319c424043ad8c860eb22cac64107590b5e31282d6825b171409645938b8204b22c7c5c3025903f62df80fc80df164c037458b8b2a01ba02ac58f00a9161e2c380548ad3162c02a400b8ad2002a2b6c56d0015175e00e875e868b0c0c30f430b88be175a17ac30b06890b2e16582f48b97006c41344b984fe172a25ac44f10210d6613f8358820306ac0804135803e04d209bc01f026d04e600f813889670c0c259431b85fa0c6a149c275052512c618184b087ef0c0c25a43ef86020fba1f5c30107d50fb618083ec852309d41484035803600d2150c02105410a7e010829e853b008414e40a5803a0292051c01d01450b3e13f82ce815f009405740ad804a02b2184c30907ed0cd61408334852b09f414a4487861612e220ac28308290fd618483f4855309fc15442a584fe0a92153c27f054d06060c08486820f0c24083483b804a20ea126c4a30499218e191809b06bd16362c680548ac31584005486187ba150a2f5c6050bd517a635385e890531a9c41448518a56080a30fc2d70962187c35086769097210c34840ab8a0e02ac0f1476381520daa361c7630d852096229850c903f036c102480786760cfa1b7c6d707ba0dae1b584e306dd163633d858c852f09f414b478d86461e34288433b89ae0cec20f467386460d022bac1e303c2029c33942478492091c0304255834215d2129c25304aa01823d9c4010d211e8e269833e8f430c8c1b046c38d860182243c48702ad1e7619483df06b9182634786088f2f116428647938076051a34ac6950d2e1a122c0c68f0b011e360ae833e8f0f) (ReplayFast.packedGroup 6 0x25164a287e108ba1eba4a3c24f037207a24a2c45f08b21eaa4a0c13b00c114a629489409287164415d4941837213ca49fc02500520db249ec025004e077a318c7d70c621f6249dc0f7017124e6097822503bd235e46b82648c3319441f740398c3200e212ac61904a9079e30c81e691ab186446a413f8c3204fa0cfc619033d091e30c824684a7186412945758c3215d231bc6190c6d1e1e30c87868827186420940618c32018249bc465106524d61dc852e8b9f01dc06985cf01490bae1ff82eb080524ce1ec86a4926306e40f2492f8fce11a43f245e587ca17922afc6310abe130a493c223124d24b60f7872c85ef0a0417b450f88b2143a495c3b90ef116962d286d09253122c0b34927811a0142492c4d310e51dee19183e50ef5248e0db86b6924302541b145af8a0e16ba48fc2270cbd24760db85e69237055c1014919851219ba478c1ab11e1245e0f885bc922b113c30e44818d2609bc25a43c988b60c541e4438d8fbe12043eb437b871a0dec1524913862a130a488c0f701691e463c888f6921f14ac294848691e308dc0e8468f80fa1a3a404c8090a191e46251879089c3138421c40ef851223c206cc0d901dd243629e81770a71214602a867c8eff14b406c8204890b121442845e7811a1dfa252c0b9094a075a17ec2fd0bcd21e60f5887889c309dc27043658a0a0d92482c5290acd21fe01380290885207643f881c83430bf40d043eb86020faa24fc88f093d22fe1f288be91c309d448246a786021a9a46cc30311b11a1e17e868691570c04470463f8bee18fa34bc3010d2d138618084e08de709e4455463791fe18da290c44d0de5034629080d08c631144318462d8a0e18b22c8c0210b21231604986fa8ccb023420e4577836e159a1acc02906b10b3e01482ce855300a415442a780520a9a1b0c29b064610242288289083e197433284010b8615dc1b082bb06860254015862580f603222eac46d00760b2a27ac09b0169130627a863a89031eac22a87ce83431304240419d8802208c46283608157090c0dc81e08073119c282813d054600e422281a1033a02aa01cc13d08ce00e42ea44e187ca0f84312403989de138409e84670071242e28c852e8ebf124c0c684c4815713bc05542a580520a92055c2470156018222ac45509461d7a3bbc7770a251c2e38381eb0e151a7e228869e92130c5c2024907862e100a2d6c451081216b2482c2870516203a481c3e50142134c1ae410983ca04240f04901821a0dc2456c31511590bde17b834e91ff009401381e491f7114420482890b3a107a44ec89d06c122de09e81e4807323ec0f081470072091a3e5c233095e14ea003c00708391e6e191877b878622da003c00711f9188e11b8788800f12fc00381eb0ef6188c27d81168c47236c3a686230f8a15143e5873309461f0c204844d09261e6a42ac1810a85188e47286228ef7239400685450ef51dfe10c81be8ef707ac3bd877e8d8f1b1c133477f8efe13ec2a987508eff22bc1c687148ef718ec25f8777036a13ec168851706ca186a3bbc1eb022d1dd629281b704360812346c5510ead001e00384bf8aa215021bfc5510f8d0b0e2a887da800f11b425f8833071a13ec1bf81b511b6062416185550cd619b43ba868d0eee145c00381930e6d1dde3bb874183261cd228bc3230a2d1a363a081930d191d062a287408a2f0f9428b84a3025e20c23bac77503261cca336c77d03261cea335c77b03261ce228bc4a30f0219b433580950d56078c11283aa858711b427d8517027a051c16188548edf15542a8877e897f1dbc47e8551097d23f62aa8512897f07ac25f48fb8046009c0a348f990fa16241f4853c91ef1024226841a8edf15542a886f10ede1c0245bc8b707fd23d61f2840110860b340e380a08cdb0f9425187810cda19ac2e286ab11660d7a0ecc1ab046e07623c0c409089a10ea3b7c1930dd512fe39281930ead120634384bf0901040e10d82210ede08ac3c040af820602ba160c4410582112242ac023027a119422284e709de221a1b2c4650a2e04f40da81e5004a188c1b288f48c4704f40da81e5004a119442a8623054a23d622288f389ce221a45ac21b037d18e6156841e865b0cb41fe41df8c72077a3afc29b07ca22d426884d70ebd228e0f685110462228a223c50308ce0a8c2234211842207f2478c34309ae1062405c4d9101523be1de83e107fd21ee205887a83cf06840ce824700c2029c0f348ed8152141c1bc8848827f141409f449b827a14140f043db87b6126c29748eb80d6100a474c53d10ba0ffa1eac09307a9239e03e80830ac11a0635184a30d01239627c837e8c2b106430a82b691c7138c1a748e187ce0f7c42b48df89f622ba46ec233046a215a46dc46d070e145a46cc4a70942215a45bc8b70ca90dfe1bf88ae8db3113425186d8849b113412646f389461bca45ec29f0f39143e0f6850e86d30c5420140ad86da0da408580ac8bcf12fc343851b0a7517962f385e50b8a1aac45e48d7909a100a46ac36b06da1e1c278810d015520c60f081e5044a0254418853e9057161c2c18046898f09a441584c6865b0cb419f48cb8a36232a469c32306b921de119818f04d11236246887691a3196420148cf865e0d2a466c4a30d4614fc28d86969197147442b48c9850e0ada463c08d037d231626b84389187))) (q (q (ReplayFast.packedGroup 6 0x776288869b0cb2203424581dc8a2f05d40e8449980d6101216bc80d0cde0a3416b849889df159c234c07b06c111463d1853a86ff007400f81d686c306dc45a432d85d20cfa17bc1b710810b1e17d804a858713c427281170aee09fc28f837107ba228a15dc5911191078e26e85350875077649a83fe821f08c41158742817f02fc31d40c1861a0b1a05fc0bf0192030427d88af126e20cc1538469100e043c49381e30fb21f043d487cd0e6e0b0c0ee84930cd209bc31841e388d2112c27d850b036a115415d83e50b72078c3e287ad125e0c8c1e182890659078e27d837f07ca06d4422851703c6195a15dc7d10f7e1e9c3e984a3062a124c2af40c985760322060c513036a02fc1b08023006e0aec06085050efa04f42ba810912ae018215dc03b0046024417b40c186c213bc283803b00560aec23b8451001a186c1f2844f0e220302277c0bf06c200ec15387af005613bc15dc7dd0fb21f043d487cd0fae113c14d82890a1a0aec2df869889df00ec42344518f561f7a1b0c1b5017e03241b08505027a1e04084819f08a2119c13f841288a31c540da8505027a04240cf877d054a104c2258563012a11dc00684ef07571a4428640c981220324012828104fa0d3a1b0c0bf06c20eac283871505520b2c225800d08ee143437d86911086206c34d865908020f941668845012a0324046879b0e110eae1b080bf0ee60aa42f38715001a0f941d587e70fbe1f143f284510f2d0eae1f281b50c4a1e943e487c7104a0eac34847a5836a145c3f487f10a1a1a44421881b12aa1db2312c1b50fc61f0c3f087f10646128c41288310d2204bc41188430876134443945e788d60b2a1b0c0bf11aa0d8438a44518d361964422889686c3141c47d83e506c21f9c3ef87c50f5a117431243618f560d8422784510f610d861b080c187ca06d43d887a50a1a1a4434d88430cb2206c42287610bce030247dc5070019235638a80bf054e1ebc4234897924e1c7a423c00d08ee186c168884710a51896144850d0d221a4c2008815059a098404a862486c30d8437d47ab8fc61f3c40987aa8e2f24941af471188ae0a6c38b44ef87ca1004421835f09a613ba060c71112be115c060487580460322409c4571025211e227881385360f9438bc7170a191e06012802700b6017449e893104ad1c5e060869088ab115439d45b98e2e1c7c40987208183100449080c08757128c41188430f0216e41d548138a2e1c72403c4fb0f5f02a446a44558e6a1cbc22a873c8efb14143b9c0a904fe23521dac3b506691dbe03684028c930f8444b463d89e209fc31640bf817e18ea290c677096502fe05f871483bb11a43eb85210fb502fe05f839312b2077431e877d0ee611543b7463d8c360e2c1c9863d06ff1e9422a837e8c7b06d41c984fb070625542a88567021e206c28b86ab03c723ec3d741dd87060032087c38d0fc102fe05f87148183210c49c40bf8a2625640608095004a02a405f8477021e0e24493800d0df60f9416684010c7a194c35588450f36201a087c395001a078c1f2850d12da196434d40c188ee25640608813071200ec0ee87c50fa20f944b9850d089619243b5810f103621d438f464987ca211c3cd41dd818225ac01d838912e61434225844f12ea043c0ee871d0f86192443ac85d108907764b8876710ea194a087c1b5011a044c062810f129a25040ee890092eb211c3cd87ce92e71a4434d88430cb225cc4938971100e206c422876492e71a6c32c884712e21e6e10d805100f61a943cd86fa92e31efc4228718908f06d42f34813818206d44ac8395012206fc0f18847102625ae1f2800c908f1f4428686911086206c10d876a902725640f1850d01821a4420088231086204c4b582250456077c3b387610ed204bc2d6481381820e540da80911169078e0f187ad08ba1f7a0f1c457102503060da89590a0e0de41c088ff03c60a9c060884707ba0a041b84847844a211c3e287a508ae143434888430a7a147c4aa8764908f211c38f83c311d2147c4aa876a908f25c435686ab0cb220fc2868457108d25c629e851f12aa159a4b7c3c312c3258428640c1836a023406049398802208c1ae84d309ae14f449c843c92db12e41dc83fe92d714f428f87610ece0a6c48144b9850212e2089c0370226031243ac84310e925a616687b30a21250649e894103bd240612b817b82f6051a3e5c53b0f9612a434b48758a3e21d2060c0a90a0e23fc0f181e50182060c06280370502240403049678a22212c4034965841606fc04886fa92c71c8c1c5871684f309dc13c878f07ca0d724b0c69b0cb20ffa4afc71f05361c424aec01d00420d8a4adc5a1104d256628281b511fe04f42b181e1021202a4061819f05060d640c282e1090d255e141818506b125560da88ff0a4a221a324c81b0ed113be1f2813d0a0a028429c8225093a078427783588c1b192433f83cd05aa12c22e6c60d0b99254e1ff82eb0776000a469c23504c91a861f288d285ff0bfc35049519086100413b89030f1d253e00e80210f421b52403c71910361c222edc28904de205440385da865b0c5419640c181822532416c65f105a206a4a6c1130c6d079e09e81e6823301ec062411182320444030419f833e200a4a5c3f50a851106232846d054d0d6622483590881244e22f8912929313bc09e827f0889) (ReplayFast.packedGroup 6 0x19641ff83e5080a1a4c40a868f0d3a15e411a822b046205c4035806d017216f405282150bda167a0b8c5110d3619644408233046a08ac2c685f1042a16f418588048297052c23b415b85660694256414b82e211040f886830a2211b4348869d0d36210c40c865904d2056c108814b0426064c39042118c9218c41e183c10e1a0844390414b83e2144434d86590c921a4442186310d26205434e88190d7a10140a583110421056e22081f10a221a6c32c86490d3a20641348691108618c4349826f0af211b434181710572084c0af818b03221c340ad83b90e3a0b5c196851b081614f420d83e908ba1082196c3c10d2e157a0adc4bb03e2144434888430d36196434e88190d26056c2cb871c857312ec22081f108da05c40a583c30e09052e0f885110d3619643248691108618c434988150d3a15e440c86bd02961dcc20286690102174444680bb056612b20b8c1710ab9052e0f885110d36196420287730d26205435e869d1032192434888430c621a0c0a586bd09a60cb427c4171888205c40ccc1f108ed05c623b81990782110423684bb01ba1a0c28886910d3a1a4c34d8843103215e413786590c6209a415c81710a66057c0c5834507d215fc29d84eb0b261a5a275c47905a21086210833d051e172c05d43458a7a13ac268834482e309a431883b907760f0423684bb0ac214f429d83e902e2201418f80bb00f6020c03e833d0c660afe395852f0e72122c43d842085731104288869d103209a434888430c621a4c137868303320eec1e0846d0976037402282ab07360ae4299815f03160afc1f483fb0afe16442c9c27b0689164629d83e507d218c43e588570b2211e4168828908ba18522bfc4d1068a232a15fc5110d22210c349826f097614f426882bf068b09d42108794857f144434888430a7a146c28c853f07760f041a281dd05a10ae6288869d103209a434888430c621a6c2e185790d060f0423685610a7a028429d83dd07d20fec0b88805063e02ec05c833d012a0afc15c845d05320dac3e745618e5613e20ccc1990afe1aaa0ccc4410ac216e40cc857f0bf9066623684bb08ee056e334826904ca0ffc1f284050ee6192431885110d221a743498579102a1a3c35e84ad05a60ba4446833f0106136c26984d70a7605c40cc85690b7e172c0ad85a10aca02e42c98131014916e632b857f907e144423b456188ee1444349859705a113e628f851b0a3a08542f9862689d72204201853d0636146c4a9862a895b0c6c31586290006161c28d84ac88db1b8c2d58894861708d411881f10a221a7440c88770d36196434988150af20ffc202868f06160f9418c88270b42029405c80b50022172a108c269032e084216bc5110d2609bc3488843096a0b5c245890b0a791106022841c87b705cc21d4393894218820d2c53b034a14f2198c8eb017105860b080e481b30f4406c430787820c4420242c391b216e41618574859f128c466853f0587063c1fd84c6842321dc13485b907d221c20d2c3e911b105362b0857f0069052e0cc853a808b011431d406f844e01ba085c1930d95011638a80450a25034619888c2811f0a041a64045808a023c05fc38b0191023e02280c9008a02fc1bc8117001a023c270823104ca17e4410884312a20dfc31885e108ed023e0478045066e083c2bb8964811f02fc0228379022e0cdc047896303da02441b08966811f01141c483d9011e088c0df855d09d6187c1ed82948147028c27c88e5034a2124085830905ba0f3c14a88ce819f11b401d8393115e0b3c1654045808a1bea051c441060d01160228512810f124c340407188b6124c18a8670808b011413f807107261752038c8530aa205ac16883c90a81011602286fa80df133432f40458a2618942708231017e02c4038820b0446086c04387bd0f3e1b8c39185670e7e147c0d5882d0cbe17e42ff88210bd2210c0688101042207ec11d80cf029605340a880a30b3e168c00185610b1a01141898001032201ba043c0bf00e2082c118868280e308c405884770a221a443498821102a0b0c0e98071012a0f0c043835512a21a1a043c6a5010e0032038c2310a221a44421863110420dfc34d86590d26205434e88190f361af43b9866900e2179c38842c38352231c161479b8d0e09d43c64711846219a43b981d100e223bc1348711080901c60e8807103a51df6251853e8ee70fa41ff419984d210140b881988e2305b40cc46878462144434888430c6220841bf85e08abf0f0429f855f068919a6134806d0809046608c83408bb71174286459788ba176a270c1ed08ed11460c98661109a099a161c1a909b606fc03d834107861a92043c2230586231a038c63100e20d0426984e10a76168c0ba858c80e318c403880a30b3e168c2cb858d010e05d400b84508c630c0c180853e8793124c0c983c90d11189605f81168bcf084c13244a9840612a410345e187ca07b4118851111461a4434d84d509a6146c28e88210802210c32c81d10ff60d7429f840302ea10dc2dfc68709620d1433f83130add16e646c88cb0a7515d629f853d0a3a23622afc87104d113861918327014512a608280da85fb21ec20f419980da015417e85e103310b5e204844f07c21444349826f0d3a20643488843104619bc144828d09c214ec35187cb09520b5c299c19104d1138628d853309c1)) (q (ReplayFast.packedGroup 6 0xaa4429838f0076042c3f8850d0d2609bc168814f82d6150424984b48297086c297848b096904ae13f812a823b0474087412b86fa141c31687810501047622b850d0d2609bc48c82d0821f040c23b410b88d60c7203cc0010a62040c38186eb00f21bfc2ab87010dfa14140da813d03ca025425d810b0dea119c209829905461be43cb87b30f41042e22c850d0d2609bc34440798002040c03c81058aae1c0203cc7030dd6114c37e819300f1040e2a9800081db119449b837b082502ce14082f680fb0b8c295881e80f3124c3c840018a62096c19b800080cf20bc0fc40438296159a000c0010e2900ae1e58770800311040228001043600ac2b3851f045601e404083c311d20c041f080670eee01f402184be80fb154400383650e7a1cbc39d866110ba1a8a033c3c3010208ac033865e80f3086c2b3822b0a3e088c105888b00f21c2c2a883650e421c7c0c986c680f3088c35a870d0e26222c10d85670456147c10582650bf2180441085e91086196411d853b0c9201e438381ab020223c404b81fb03fa05d4092815101a616c42d985b50aca1634368808302d101e610d85670416222c111855106ca1c84085871e8057000422081990416088c10d802b0786020403e8079044a08ac081810f0a2206d43bd869d0ece15e42838899016901f6236873f02e21a0a015c7230e1207c4115868280031104000807d0055010e107851f0786053c0c9845104ce17e42fd85fd0c02210c2db88150b52196411c80ed068e0c1c021804104ea06942e5801d016501f63bb816b0296159c25f820d04561ddc0c982670bf2210c3c183650c3500ae000844102d600ac118822b0ace06dc2928139022d00ae015807981020f0c2f3806782d2019a015c02b0ace147c10682650bf217ec2fe86010bd2210c40a85a90cb218c411d87890c9201e40e0805100f602d42e781fd03fe136c0d9815104e60d042d280a480f3083413286010cb219242fe85a9112a147c2fc88430a761e2411d86310bd2208403c868d0356040447881fb03fa05d40a8807d012e034c05d85b30b6a16340b48033020a1b4203ec20d04ca17e42f480790d1a06ac0fd8151104223c4092851f108614ec0ba81fd0c02196432485fd0b5222543c4823b0c62020c03e80d3025616c42d984050aca163418b81058f1e23943c24079841a21e408b402b897e0d8403d8211038206dc292819304d217ec2fe85ff0b7616a42e080bb005601e40ad806507720474297848b074a059c2258149040e041412c818302f501e603d85fd0b5202d404c86010cb20c1c32485f9108618c403c852500ce0ee4297848b04e60b0a108c4bf06c201ec292819304d217f430085a90cb202ec05a80950422056c18c88eb07720f94297848b098e128c27b861b022e04f4498421180f617f42d480b5012a180432c8307112a17e44218631036e149403383b90a5e122c1398117059e13ec0f281e9827a186a033c6010cb2053c03341b180a21c92095c5e907760f041e1807b010601f419c80510e8a1b4431085650b6a06c4069812a82d317f430085a90cb2126405d415b832e0c643338268829f0fa43b988e90caa20543b8414b836e149409cc4fb0f02221a033c4050c9217e42fd85fd108620542d4806680f3007400d801f0949019e44a863101760d1c3b8888d04ea056a023c1b7007b01ec0df4001888206640a58441008a11b4000807908ee0f041e183b9046608d411582250a221a7434d85790bba1964440803d04ba06442c38583008e02ec0bc80670acd011e112807b0106011c09c80678a4a06dc101852f0292122c0b4403d8a221a742ee857907860ee41158225029e00f403d80bb00ca084201ec231044a04e4031869b0cb21a742ee85790a4a06dc08e82030a5e00f40338065090a100c05c817d02ae0f9404a805f024603c438387190a0e07a20a7c5110d361964440869d0bba15e41e083c3077208cc11a822b044a053c05d8179042304742b34179801e20aa0a7c2350466161c2c183b9044a01ec0418047023a04e6028810e823b14940db82030a5e05244944079800211040a5847708da08cc11a822b0462089428886910d3a1a4c34d8699104615e42ee88150cb21af434788810c920ffc20283e50a6e0c3403c8909062606440358067017602e404180a50b3e168c302800311ce217c08e8471029e104414e81670916123c149833f09b6163c0bc8439027105e622585670a4a06dc101855d0302055c0bc84ce80f3144434d865907fe14dc1f2840511021a4c40a868f0d7a1a742bc869110461a6411982350462209c2c485a10b92029405a80b90106239c2e582b30d4e0ac415a833f029e104421c84db0272163a000c73f029608ac10883b90aba12ec1dd83c1078611042368233046a144434e86930d3615e4137865911020ae40008069057e02ea000c441029608ac11a823308da08441e1855d0976144434d865911020ae4349826f102a1a742bc83c1046216f410a85610bde17cc30485a105ae220c05a80bb0da200cc475800107ca029403c832709ba0d0c205829285af0ee444083c1077611b415fc08300fa0cf42b38525057d0ae62c688050be208542de4211888211b40a5873f02e308d411885110d3a1a4c34d8579102a1964347888107fe10141f28171010202d405d80a500d6256a0b8c5110d36) (ReplayFast.packedGroup 6 0x1b543a788d70bf218040a583e110861964150853b0fee181c1c940f9854a14c404384650825021e28f838d01f2116c10684930326021c45687d88273154c298825b0a4a086c0db892302721ddc38a800d0d4a05ac42983e5062a084c46b417182061bea0a5c1ab08b60c5428f865f041e17e42fe88d7104217a4421861707c223c408081fb0a760adc04b812509422382087c879041a05aa085c1030f8103e622a87368087010c0c2402186e220ec1db401b8042006c15e40eb8462026c45f40bf836e086435b408f821e14c412d841d017e1f243728091008a0e141e9808e817f107405f810f0df5030604983d904460d3427881be8057023435240158042007c21e400f821e03040f885110d22003c00a80eb005601ec34e881901f201440d881710216063c0c98199029506c63ae851f0e8906662888691108618c44108693010609bc39387390a3e040422c833b113e175a0a5c1930361042e075826881f3082c3f6888a81d708ac2b34015801e043c06081f10a221a7440c88690e4e193c2ec400f821e00540078469005703040f885110d26205434e857910ca220c06081f10a221a7440c81710d22210c3188693102a15e400083f9005603e2007c00f036e0894118849b022d005600781b7021e03040f885110d26205434e857910321a444218081030622544418095002a18c4134819903261c94072c505116d0056060810f03e2144434e85790306025440c822504621dd4066802f0e960054072810b04d5005611880c1021e07c4288869d0af2060c04a8225005e1d2c3ba80cd046a1a4c40a8081112a206443b81cd01d6065c12e81930b12161400a40eb8216245a007c21b036e043c06081f10a221a642e08693102a1a44421800107f202c419b800f01d618c40df807b0c3609cc015816881d7086c29281b70a1614c411282310eea03ac09e870710761c941eb819304c614ba09ec507127a221a075c525043606dc1018775015e0ed4017850905ee01262448414805f149410d81b7040606cc49e82e0801f043c06081f10a221a4c40a869d0af22064348884301022254441800f046218c40cc400f821e03040f885110d262054040869d103209bc12d800f04d2064c024866d07721dc40b4400f801e0d54060810f03e2144434e85790306025434988150102220c05d8895103221dc0db86990b820734348884300020fe441f84bb044a08d43ba80cd005e1d2c3f9875509460394264806b0279039611a80c103e2144434988150102220c34e8579112a206443b81cd0d22210c00083f9107e065c12e80ea801f030408781f10a221a74040869304de205440c825b001e09a40c982b90093149439d814b0cd5003e060810f03e2144434e85790306025404080bb112a206443b821b0a4a06dc0e68225046a1dd410180cd057e065c12e819301ca03a400783b9078e14bc02484850b0606cc3a58586857f149410d82250182043c0f885110d3a15e40c1809501021a642e08693102a2064135821304c614bc15cc3b90ce61cd2131c525043606dc10184bb091612140d987f310721d520d9c17d03bd010e298825b0456010a0c2c231022d030606081850bfa20fc288810e830b06cc0c280c102d6064c13182b1841a159a0d9c1b3123a0ac20d9c1b30d490ace348851081e7210c41080f501e607e40e942b1836607943744179803605e2154c3030b7d0a76440895281470ddc051417980ca05e213dc27b10f50986115882c83cf14140f3423b89ca252206cc21d01b108ce01082fe81ff06e407f42118a0214a2103c3d30e2907fe280894683fb06d408b41e58cca0d820d9c1e1030a040c23b80c10366030428841e1842605aa0d9c69d1032098c0d2c19302d506161188117034a061411586ef124e1c220c2c185021d0696118811701ba043c1158225018206140da849b0e4e196c3b5819308a6037a0c2c2250182061200ac32304c20bb40728015009106160dc849b02d60b4430d8493101904f62c6864d027a221429c818511b20f1c44680e705e6132a075c58d0c9a04f44428539030a23641e380eb068d061619283bf075903ae17780ea827b134c0c240f98a7a03e409e419f9152074a0ccc0c102e200041fc8081030621dc04d80990b1a1934442853d0aea0f1c3b8418585da232a0c1c081016905c60cb826882a3126c39d402b8a361474015413d8a7614f425383ea8057134c015412b8a0e153208ec71d04261ce2085c2130e49042613a827b083103b6249844d0f21030603c8103033101e603c810309c2045a042c193117101e603c80010a620cdc12d81b5023a054409580850a0a04f43c081e1021223cc1ac818504ae018401b819f02e1021612d8531000203b409586dd0f721e643d682a90fa20e3c01d810b0fbe1fbc3f2850d0d261a6440a826f0b82249c38f873b0cda021424980c1099503b609581b50306141409e878103c204244798359030a018401b819f01da11da0c1c7e70f5a0e4446f417b8d161a720a8c10f055606d40008531066e096c09582a502a2141409e878103c204244798359088a0614231825702e3121c48782e3066a13ca0a8c6dd0f721e643ef87d105121174493850d0e3e1a4c40a826f010b0c8c130833f010a01fc1e383bf05f9047603c8103023a05420b4c6a3109620920a8c00108ee1094298825b0256)))) (q (q (q (ReplayFast.packedGroup 6 0x11b408785110d3a1a4c34d88190af220541378659017602d418f80990136151c39e87db02be062c435858d0b0e193431483ef08060bac18d82b501de0b42075c3210e8d02be00080af0c75039e4278264815f018c057402186660fcc01040af815e0612047c0330062023a057c0430d0502960da88fe80cb088c29740438086000431d40438086018e0f88184808703ac02181b7036a029402181b5036e13940318567044e0662021c06501d61514073811d044a041419180ff0086144434988150f161a6c32c830711021a742ee857901ee0fe41aa825d041602c43848775015e00bc000864b044a080c0a483550e0e08b404d80b902f2219c2b9871c823b07cc32d41058a921c6c109873681ff057411540e7800203ac105864b00ca0c8c1aa818501ee1444348869b0d32100432c85c1129e035c440817109760c1c073850109fa03fc0fb81f50452089c3a288290eaa1fcc207815302a2162207fc56701ce1404075818500ca144434d86590416035c0b8830711021a742ee857901ee037412e81170002192c1128203029208b404d80b902f205ac2b982d081cf03ac0328001044a082c325818502e2144434c85c10d221524191835504ba098403180e703ee08340fa8829080e13cc07f83d1076214bc2a1848b093a1314229813881ff0d5419b833481cf0894105864b06aa1524130856680c703ac031820d044e1c92031c7430a92018c2b340d78a921c52032c0eb01ae01940db81b5014b02942b3406581ae03ac032871904261cd2032c2250366035c0758065014b083c113870680cb159c07580010a92035c07f81050a2a1a74349869b0af2205432c80650ea21c1c04083c3030621142b8886b0d1e029445083ee80cb03ac00082250a92035c12e80ff0eea041410580cd0c96151c28a869d0af2073434988150d36196403280e70d3217044478895045a08bc39b81530b1215bc2f68651042a0204422886b07dd039e28a86990b820974447869d0af2225434d86590d2609bc000864b0416084c383871b045a08bc0a9856f0cfe1c7424983f70109019644a80010342224439087bb045a08bc3c580810786211419280bb01ce0fbc0328640820b151c08284590239041639082130e7903fe2a2804281af03ac06b820d044e07f41128735000206c439240d78002089432580d7036a03fc09e876681ff035c0da85010002089407585490c96082c3bf80ff030204144a54181844a07ec06bc0d709fe003206bc0d70acd054e18c83a51256101206bc5490a8a11dc08b8063844a000432581b70a8a1dd406b80eb04161dfc101825d04b608b4117846d021e06042a183f50e2a082c0db82030302144434d86590d3a15e40db85470416080c3ba80d70efe02c42a183dd07fe0ee4297848b090a08d417d817d0432054c03188eb024615ec05d421982ae017414141538b12144434d865907ba0ffc1dd86990b821a4c13782f706ce11243f88153021221b414e41538f2a1f8424f87de81d7054c1aa818501d605742888693102a1524150415d8646151c448815d0e410546455829c81d70614111822501d6144434e857904c602d403d805081d706142a485110d3a20640b882a501ba054410c83550a221a44200894f0d32170434d86590d3a15e4410869301ee142c1918001045a026c08788630f4216242b782770ca20adc18380b5017222ac04180eb0b9611d423d8912856f026c40a832307d60fb404183a701d50a962888693102a0d54150c5bd0326219a082c223036e0412131c1b50a022262130c2030eea1dfc06b83f510a908d617288868457151c3f44219832e16f20aec51102ba1e2a0a9c1530a8e1f4c2a287d50e8216f20a9c153044e061410c822503f612ec3a9870f0e4908661128227034207ee0da81b3800206c6325813c8343151c3ab41998a8a1d620c2c54508ed054e0cc8566800b01542e9858d0c9a15a42c080bb10d606141f7815306d2001401a4199844a02c40cc81a10eea0696057802e834306dc2918225027906660b8854508ee045c0d2817e830b1634326886b0176220c1f7840306d2172c009834309a6135c0d041718a8e1502087c10f0f7903de07b80fb12d103ae47388a901d613720a8c5d90e49052e0f88510827306d40a841298982221a087c7b71102118432b410b8766216a082c181040503ae09481d4801f16ac05a40018002003c2ab854081831bec03cc0eb018201e40b58103841a03e6352891d0acd03060f08079818201e4341800681830894115823101821bdc3b280f90e99030611880c1001e040c2ab8756820708ac11280c101d603e400785570ed903e649e89270eea0b7c01780a701b503ae0078105018314c412d804500021bda051c1b50b5d023e0e881d3026604c42eb404380861c8a043c525043614ba003c00708ed010e109873e800f010c472800680cf026c03340078086028c2a98387010e023c058800701821c5408b816b001a1a9410980ea8147021c0818043011e02c4003874d0f7e08c404d85530216019e1f28066810f010c27d88db02e1019e2f2872d00ce2302021c47702e214c42a980a30aa215040b885530086023c09c8567010e1e9c3d4881b0d5e2064397820d0326099a043c55304b603e43bb8087084a1c54087826102961f3a087c10f022d052e18a851f04c2083c32f87b50f1e) (ReplayFast.packedGroup 6 0x13540d681af035605dc31f800b01e201a4035859b02fe02d420280e100e502be15586cf02e610dc2e5806900d6132407f4035814a1c5403381ef0a221a4441084011086022c34e8579018e18ec155809b06aa1a642e0869b0cb20c8426d892d03aa089406883e706ae00d405a80b9002201a40358405015e186c09880f70772135c190869304de1a443678019033a0d4414286db05b2106417886f2815f019c057849d096e1b6c3708459099100d60b980a503de144434e85790d9e00642c3857d016a02e4008803481a302940f785110d22208426d892d013607540b983290656135c190871500ce1004421869301161a742bc80c70c760aac1aa869b0cb209bc1b180d1085e04c419880db0c7e041c05b80170201041e05281ef0a221a4c13780130203107c36d40db8d920064488893b00220532068c225055602940f785110d2609bc03386c90d9e1b7c14f8607015e12dc37086db08b2123420d40af89fa016c2a1887f07ea0b1405740c7814a026c1f2811d06be136c26981d5114e10dc24e86df08ce21fa045c0a50136009c27384df0a32148c37388a707ca047424e835f0582136c30d843703a9019e38a80a5018e10740f785110d221004033808b0c9600a4274802509be0db436b80d1014a017402d805707ca165443186c3086a14b41e282e481a30294293852b0dce16542b3406780ce0294063841d03de144434d86590d3a15e438a8029004a06cc03d84f50149022e04586d70e2a031c20e80a503de144434d865900ce00a4012867b06d5022e03380a5018e10740f785110d36196434e857910321a4420088210e2a017402d80570d921b3c00c809b011610d406d87fb016a02e4202801100d603440eb819f04d205b42c440d1814a017402d8057044a089c361857701a2063c0dc40ff8a8e1b8206dc0db0d8903c63648019048217d405a80b90022159206dc0c7083a029403381ef0a221a6c32c87150a9620dc373408b818e107438a80a503de144434884010201019e05280c7083a07bc288869d0af22064348840110421c5407f86d7034201ec08380f10e2a1b5c03d80a501360ee402e805b00ae1b2400c872d00ce06b40d781ab0c761b0c05c80110016166c0fa84350116180c06e80e101b609943ba82450d8907d600081dd8a961b12083c3b9014a190c37d886307ca192a078c715018e107405281ef0a2203fc36b81a100f60ee4348840101e2180c37d81018002218c36283e5027903c611280c7083a02940f7851101fe1b5c0d0807b01360ee4348882100ae041c08081b9043a03c4163852e8373016c0c0c0db0ee904060528567044e04040abc13d0d89041e05280c7083a07bc28880ff00b61b5c04d869b0cb21a742bc869100ae048c08380b8827b152c31d41078dae100438a80a50a961b9c2ac83e5023a08fc11e86e111d604f41b4823281ff00a4012836b07ba0ee43488843014a017402d805703721bec00086c501fe24fc27f86e70612041c2ac817105c61b843618157030106e6014802506d60f74349826f0d22210c41080a500ba016c02b8849119e140c27f82850c361b9c184810702e20b8c361815703f214f429f81d109a2021c216848b08321b6a0abc4df09ca017411281570411068634e8579014a07bc27a40ff80b600a401284e30a961e1a063c1a10df61c5401480270046009406380cb01fe045403d86a5078606e4286844b028e068c1658944837300a401286930d36205432c867303670dbc1ff40c783421bec38a80a50a1607040148023004a1fac28886930d36205432c81b3018e01ec04686a5108a0f0c1ee867306d61b5a0d9c05b00ae048404680fe8363117436d41978db6116437040a58d7e017405281f3032e140402d81b104ae24f20d8c6bf004a009c0ef82250d7e065c27d86e5014a1404373851f0a0a186c0b481998ab21b820cbc6bf03fa23fa052c6bf014a1afc012802700b6015c02e86c303fe141427d8507032e090c26f86e50dce144c36b861b03321c5402283e5083a07c410d81dd0db50666372861b03320f4c0d2841d03e2021c245880d0db506961c281a1812203fa0ccc0790df5065e49e86be831f017410e8835040612140ab418388be14320c0c50309fe186c3be86e682f30c541f2840280eb191446c8075098905c628f85e282bf208440b415d83de144203cc00100f1056e00b829282a709fc476415188c608ec24d414985ca09f4140834a827b100442187168273147c33a411d87ca0d8a087c21f012603c2082c35f06ba027c11940758a7214fc0b788ca80e702d405c8011011601d4039882881ff009443a4065809e0a5417c852300c9013e049861f009d03de30d80ef889e0b42057c3af06a10206197837307a9018e0af84b480870c0c42884b2800b06ac113892c8003000431d8063015e0014158816a800b00043258005015e082c12780b10372081409e81a4800b03dc0f981850a9203bc02180ff00021ae439b87050e621c941e184cd010214440ad82690d221a74349869b031e15e440a8659030613d404c800481ff064c07f40f781de03740f98185008603dc07fc4cd04d103de05780430326063c0cb86b90e561cc410a87250bde17c4288858d0d221a7404c88210af2074c05a81af035a226a077c18500860684288869d103209a42348001015e15240c2850b0086)) (q (ReplayFast.packedGroup 6 0x152412c818f00fa246a00bc00b002e156c36240178016015c02e805b002610d41b9832f127e13fc3738081005200941b5810b07ba02940e0825b1146096428f87750d85004600886c480270cdc008851300f2002c2a4863a8023156c005c50b0052008c38a80670016004437d801307860084142802700321434349869b0d76205432c802d0dae0e54339807f002e1b6c20287f5015e0c34370846b059100b637d83810d9a0a2436d402780221bec38a80130786037400580a50a16070402d8057004600943f5804502421444349869b102a196442283dd023200a401283210646012c36b402180221bec38a80130786002c052850b038200a401280210fd60114288878d0d261a6c36b88150cb213fc19f80eb1089008600886fb0e2a004c1e180190a1a1a4c40a826f067e135c0804019804e008c22581470346065a009c6a50016023405281c10a16004c3f585130a221a7440c800b00ba016c02b86bb0032089c1b086c28033040c13240138d4a002c08a8023004a023406240118016019c1c4805b00ae008c012809100220114062812107b20192008c2210016024403383790dae0e243668715014a06fc2bb81b10a1a1a4442186230279002e0338715014a017402d80570052009420e81ef0a221a6c32c800b0dae004431d84ff002610d4197837506e21b341ee808a802700040ab401180b6015c02e80a5004206bc0d684db09aa002c36b841d03de144434d86590b861a4c13788150d3a15e4348884300ce1c5400c890d0a7a08fc0e583310c7e004c0418011002e10d41ba86cd036201cc4a1401380ba016c02b80b70062004c366834306ea10d200cc05b00ae0174052802100161b5c20e81ef0a221a742bc86911086019c38a8029004a0f741f4802d086a0cbc1ba83710d9a140c30d8019014a06bc0d684d5016a02ec0e58031006614ec257863e8033002c36b806700ae017402d802d086a0dd4366802907ba009419783710a06186c38a83e907c20294010841d03de144434d86590d2609bc34888430a1601ec01a801907720d4c1428072806b005c0394019814a06bc0d684d50d921b3c00c88a9080a0c5c187863f10fa203c255853a805b1c540528021035e06a420e80670a160cdc035839b007a000436280a503de144434986990b8209bc40a80688043107405281ef0a221a4c01086fb00021b1428580670736002c36b86911086208401380350ace04f4478851f027205c424e83dd005a13b419084e305821374219861a805b0094016861b0946066201ac715083a02940f7851100421bec03580010d8a142c033839b00161b5c34c85c10d361964348884310421b243678019036e149404b808f07720eec043854b0dce156437082f5006a02e4201831900ea026411f81d28173009c1fd804d088e1b7a047c715083a008437d850b00ce0e6c05281ef0a221a4c40a868f00021b1434c85c104de023a04bc0a503de144434980010d8a1a642e0826f102a122c04383b90d1e023e234806880d7000411086c4809713fc1b84021814a10740f785110d3a206402e805b00ae0084025851300d6082c132822704361b0a035c05b00161b5c03383750d9a0cbc052841d03de144434d86590d3a206438a8029004a01ac289832f014a00a401283b907fe0f741b884ff0dce1aec11885e71265012e010804b0e2a029420e81ef0a22088400586d700ce0dd4366832f0d36196402d8029004a01ae035837107ba0c24045c36901fd01ce33786da80d702940f784df0a06186c36d87791019012e38a80a5083a07bc288822100161b5c033832f0d361964014802507720d241ff83dd10b20dc2010c3cf00161b5c052841d03de144434e881900b6015c03585130246008413282dd00ba016c02b816b0bce083402586a501b21b0a010c0a5038200a411882270c76241427f802080d70b7400586d700ce0dd4285805b00ae01ac08f809300e501ae38a80a5083a07bc2888221073a0b7400586d700ce0dd4366869d0af21a44410802700461b24367806b0d4a022c03d80b50176025c01886bb0db6117405786e1034609c40a3822508c6023c30d40af8d361964349826f0d9e006424987f704f6106a045c50b00e70a541a9406b85ba015c025810e80d3009c0118069028e119c23586db029e186a034c6bb10d61b3c00c818903461b8401a86db0926125c20d84cb05d20a3c13d403588b21b6a005c0a5083a07bc288869d0af2002c03d84f48017029420e81ef0a221a742bc809b01721c54052841d03de144434884010136142c033835507320e5c01a835f07be0f9c3fe882110861a74063863b066e0aac40c800b0e5a075c26c81ad035e01a403580ef020e18fc18f81dc80d70a7c2e6813680d30aac0528029004e05d409986df053e13f4233860b0c0e110c302806880171c54052841d03de144434884010136142c033835507320e5c01a835f07be0f743fe88211086022c063863b066e0aac112800b0dbe0a7c27e860b0c0e150c302849d00d312dc37082ab014a07bc28886990b821a4c1378029004e1b243678467088a1b6c2038459091a041c20c84c305d20a42005c715014a10740f785110d22100404d850b00ce0d541cc8397006a0d7c1f387fd1042210c34e8579018e18ec19b86990b821a6c32c88230d92006407786db0812041c05781d50c26) (ReplayFast.packedGroup 6 0x1774073816502ce038c30680c7007e15b2060c0f70182177c0cd40e78e7a156439440d3825e073c45d802281370f94348840112ba0d5413c869b0cb2210c04d8233020a1e7445982eb11b1026e1f2869b0cb20da2016c3e501360574348840106c60a6441081ef009601240ea812f0022210c1af84d3114e1274011823d047e257434d86590d3a15e419880550cfa08cc26b869304de05e422584b108e6106c01687e08023012c1f2801103de026c288869110421004421804906be0d8c0ea84d3086e229a024c4db03960d7a008c5310a1607041aa8011009608dc118822501a61a44024850c81a7034c19185310a1607041aa8011009608dc118822507ca10044118843059a1a840e381cb039e144434980e703c6012622780490ed1039e2688431114d034e0258231046e14c428581c106aa004411280a10093149403d81b70406012403484f281431d9437780910201012e025810680f7086c110875a809703fc0f7832300960f9403d86530d22143405086a90d5a171416686a10386109c26e851f013d02861f28623013f2114050407b81fe07bc02583e50802210c35086230a7e0284215896e809701ec28f804b020e0c8c07f81ed03de144c05083c30ab225142868693102a0d04234880080f7012c08380ff03da23d4348850d0a2615644a2404b81fe07b40f781070a260aac19b83e506aa00a404f8401108623d413c86a10c4614fc28e851b05320a7c24e82210c16008c050800307860b9c02581bf00f6050c33982970592055418680e6813f18bc07f81ef020e0c8c04f851f01420f0c2778340814303e437481e50ddd027e07f81ef020e1a4428686530c5e0aac19183e506aa028435786a90d5a17ac2e28279059a1a8404f809d03860a7c26e860b0c0a10a408783bb07820f0c00180d308fe102c10080f90df9043e1a0833f07fa105c174815a820f03fc0f781070d5620fc286810b8df6040c034841d00ea0b441a7845d0712214a083c62302021bec081c091083904061b0856681ff0acc1f288430142144434d86590a3a20841bf8355080209e429f851b0ff2027c0fc81d102ea134c1ae84370552100a07bc3e50edd03c640a826f114903ae0018520815b115c1ee8961015903a641284930901039e32b83fc81cb184446e40e18c22232a06ec61111f1036e30888cc81b3184441340d58c22215a068c61108450336308856a8007184400140c78c2215ba02ac61100a9030630885868177184431040b98c2215a2007c00f0a25020604882070101029623580a4816f0fe42ae40b587f20c22059c11b0e2902c61be8714815f0e3c38a40ad87e21c52053c55b0e2902960d1879280cf14dc1ff401780ce005a01ac031006a02b204bc4d11011024e0bb84b2811f02441c581bf09e201d41a7408b832605ec286406780ce00dc030407d84da01f4043c0a703bd020e20088231139002e00580b28103002c25c405b8016016a03fc00b022100e6005803880fb002c12a403d801600f203bc00b110d01d6005827c80e7002c141406f80160b7a036c00b0cc501ae00582e080d3002c14040618016091a02fc00b04a501160058060801f002c12d8005083a14c402282db05be0b8403780c0800b01a402f8477001e001202fc50b00bd01a60058281050607ac0f881fd08ee001c458863a80bf001c017c1850c75003e0178510800b002c31d80010df6003c25c80730009003e03d800f0a21001600580010df6148c16f84b907b200142b38577043612a43ff805f04a20602002c00b00021bec10389330772148c140827f000a003427f8887035207f4113891f01ce17e41ee815e800b000437d8933000a052c280869d022e206448f400f8c22000437d869d0af200bc007820707721a6c32c83ff103218ec03a826501f617dc135816f080a01b42c6864d0b1210a449981cd01d202d403b83a907de03540348004801f002c00086fb0c7602c403584b903e6003a017c02f00ea002c00086fb097223140f086a480eb000437d807383c224ca017c00b00021bec34d86590d3a20641408283005e01cc25c82071266099441b8869046200342b381170a0e0bda039c1cd1032000403d88c50d4a21a407482650ace03341128774805f002c00086fb0af220641dc84b900f62314352886904ca02d42b38225046202540178116800b002c00086fb03e20a0414182f70ace052c348869d1042210c40c800503fa221c291863b103621a410386a5012612e2007c00b083a06ec03d863b05020a0c2b3890500e611dc0f88887042213fc08b800d0136003a039c00b025101be1fc8385040e0522035c00b0ace148c2a5851300021bec25c807b118a1a942a2847703e201a4443806f03f901a60f8850109fe045c00680050136169a024c4250091019e0a8861a80cb039430d405d8936186a02dc1e70c35015e1ac861a807300e430d404b887e186a01ec13f0c3500d6151861a806713f430d40318a06186a016c4630c3500a6233861a804f141430d40258892186a011c4430c350086212846e8033109415340179006186a008c4250a11002e00586e50022144c00380138a8a18ea008c00b0aaa1b92005c05700ba016c0098435001600440d286b28023002c02b805d00b6004c21a8011014a07b428880170dae1a4441080050d8615dc12d80a50382017402d821b0a4a))) (q (q (ReplayFast.packedGroup 6 0xef402c4003805a1174286869b0cb2000c1de889280071174286869d103200b401285e703e207b4020818b042601841458287051209d434d86590d2609bc0e686911046102400c843908760ab420180f500de000c05d85c70b3204d4004808902c212d200cc45d0a1a01040c58061050e09d434d86590d2609bc0108019055a100c1f4806f01d50066010845d0a1a1a4c0308275050e01040c5869d103200b401285e703e207b413786911086100403780030cee12cc481811700321072012c041031600b4109845d0a1a1a7440c8061050e09d434d86590d2609bc34888230042102412f802500b6234c07d8403055a10e425a848f000619dc049402588ba143434d86590d22208c204804f004a010a02dc40908ba14343488823002a018413a804103160644143869304de016603780d4808300b4109845d0a1a1a7440c806108121a4441180150d361964010826700be010434f85ad08760ab415780250806162c07d853700ed010622e84090a1a1a44411802d04261a7440c826700be05fc030828704ea005434d86590d2609bc2ee8021096a123c02c80030b8e19dc02d812502c6010406a80e501f6024c2018043855a10e2016c45d0a1a1a7440c8061050a0a24033802d03161024348882300be010c134402d80c20a1c144827508121174286869110461a6c32c869304de00b421c82ad080a013c1e6864700de0332027c065080900b6030806705120a14016804300c21174286869304de1a7440c8021004a09a40318264808707b40f8811700321bdc37483d9009d009622e850d0d36196403582d508121a44411801500e6172403c80430a6e14d411883ff08060e8415688290d3e049c012407988ba143434d86590d22208c20483e300f20ffc20183a307420ab441481270d3d01ce33c80d9096501ae484831700cb0e7c201402d80421174286869300c209d41438067051210243488823002a1a6c32c826f0d3a2064035820d00c600b40398003019a19dc32384b304d20f34032407981f608bc20182ad004901de0638618805b07b4016406b80421174286806104ea0a1c14484090d22208c00a869b0cb21a7440c806b00e7123c22e861c805b07c4016811680d7000c066806b0cee191c0c884b3079a1dcc06a406788ba1434349826f00421a4420088430d361964204882300c209d41448287053610e43ce85ad02ea019c037c48f0969019e00180cd0cee191c25983cd00ce240a035c003019a19dc32384b3079a099c032c90901c90186204845d060900b600c802c80bf05dc1ed405b82e604d202cc3bd08ba143434d86591212102434888230d2609bc010840507fe016413a841e80b31254247840908ba18e402bc409002a1a7c21c81750d2e12cc021867707c6000a025c19506b500fe11f803e809308b428b404583da08bc0e4403f813203cc1f480fc807b172405c40378812128c36c8419055a130a012c439087a05d409a402380e6009200cc00d0152141c01f8381004600640f48562804700f400680a90a0e01141b8810d007e0de41c180370df601bc23b8023016a1a9402f808d0225008e006803f0702214c01b83c30046003401f837900f202a4283804506e206d403280ad0c750116006850709e213a403b403f801a09fc034862c806f00f40068507015202c431e812b027607a401b8637008a00fc08680190ec500de01b80b3019500f6051800c8047005c2894021904a1a54038401780420514025803700c202f406180a9012a050c03d80450076005c02c8075001a01ac4298457053614343488401033a12743d081870df6056447180aa8043008c02c8021002e03bc0d382d1029e24640528852804704ec0a0807f0046076c1108270804700f41258225025e016400b863b01de0124011403d80b604ec03f814100ad0086010803d0df501ee1248086807b00f40a0807c807b01ec0a3812f002e054c006885300b200f404a809100b501ee1c4806c8043008403d8389019101ee010846b0f8e1f0c02c80170f2e1a4c13784b509261cca010c6fb002e0164285807b0c76153c010407b802e00644768853001a020402c8813002d016e31a807f018901662aa847680af06f4138404b828600dc03081de8093128c0b4850d09a220f201fc03b015e032a01ec29b08ae020c1d5401780b6005c0f48027007a01640da805d0256092c0358073090e015a01ec1b5007900b637b86ef017e1ba2008c04b0462144c00880238ab21502008c0230a1a1a642e0869b0cb20044025823d047e08dc1f285310a1612ec04d80f707fe0c641dc84cb016e122c0168525042e14ba016c72709261da2011c02d0022012c11b8231044a0f9401f81c70046194c04f810a8047112c1f2840110860b341af83630142134c14c88a7093a008c292807b036e080c035817c807f0044025823d047e0f941aa85110d221a6c20088430cb209e44ae803f114e134c28e851b06ba0124483829f0c160bac001404985d6038201fc5110d3619641f2804b047e08f4008803f009212f4201404987ca1a44200895d06aa09e4258804911a21a6a024c67f018e19e430382a9062e22f201fc3e50a221a6c32c83ff009608c411f823d0a221a6c32c83e50d2210044ae84a1018214d4024869308f21374191847d0022112c24e80d30d3a04b423982d31042075404e835504f2) (ReplayFast.packedGroup 5 0x62006c0130002001c25d805f003a0b42005c6990b821a4c13786911046004c00080070976017c1688493006d001600780a7000a003c16880130926001c005800d022e06d448a803a801b001c00982d10926045c48a803910a5002e00b8116800b005400080070022001400685f700150076253875e8017004c00382d1092624540e080130002001c25d805f05a2124c018841d02ba07bc348869d0d261a644108843007e09bc2e0841b0096101c206800b003a1d8401a8764803b23c411c803c800b003c00a82210002001c00984bb00be1434348869d104215e4002801d003e1ac40ec81ef0d82011c43240158002001c00882730bee214c00680150059006634b8402802b004c00080070976017c1688493101a03b447b818d032a19742ce882310861a14126804d038a0c4406d4005800e0b4400984930976017c000850d0d2609bc08480190d32170402580050d22210c04b886f01a2207402980dc800f11dc000800711f9004e00985408007088420e810300d2000c03a8011069e0de400640138ab2003e0078000800b0f0424a80488007000c0fe86d28007005c3a64001827a144c000816b00860b440178005002611641098003002a07b4010874900e21a1441f8182804306d402e8225011500560c984590426037a001c00310a5001601782d1000205ac10980130042001400a4021802600bc000816b00860b4432580250052008437d40298066084c1e1845901161434112869b0d3219642e083ff009e0162012c0e905a100160f8841c8003144c01582d1000a142c0b5804300ae01042a0805f000200a402d81170326124c28780450d32170402c83a5101a143c349826f0d222084405886f09060092000c6fb00021072015c513000a05ac1688057005603e4028820d022e089c02a801380821502002c16b0086144c009800500ae144c168806308ee1bec1e4806080c7023c23b4061819e214a024c28d01e1009602480248027004c02087e880bf0b4422c8540805300a4028403586ea008401a402384fe008a02dc7770de21bb40f6870280b311640424035865e00d202bc2230d4900ce019863a80ab07b40c984910a1d013e24e88610c75010e06b863a807b00f409b40418a8e18ea010c389004100661dd8018807707a40138810805b0e04010402981220012012c05511110016002841c804300ec014806c80330f844b040158326116406f400984de183a001c45d0042143434886930d36208c137865900c209d4143802d0082062c0c880030012005416a804f055a015a00ac40908ba005402c40098812117428686911046005414382750d361964349826f07fe)) (q (ReplayFast.packedGroup 2 0x6c00382d10026124c00280010bb61a4c00484bb00be0c5434c85c10986127400580110006003408b81e9004e008a008c00705a2004c24980050bb61a4c00486fa801b0b440098493062a12ec003805f0002176c34c85c109861284006804b0d2609bc084869b0cb2170c348800b0d3a00440f7803f0576) (ReplayFast.packedGroup 0 0x16b001e029c00780050026001c25d805f05a2176c18a869b0b86)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h44 h58 h59 h62 h64 h73 h82 h84 h90 h92 h122 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1473,(R (R Z2459 u16 16) u64 64),Z3618⟩,⟨Z453,(R u101 (R u65 Z1703 65) 101),Z2722,Z3826⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1973 7) 37),(R u121 Z3038 121),Z3956⟩,⟨(R u71 Z1171 71),Z2258,Z3353,Z4076⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u126 (R u90 Z1539 90) 126),(R (R Z2566 u18 18) u58 58),Z3665⟩,⟨Z514,Z1791,Z2808,Z3868⟩,⟨Z808,Z2064,(R u57 Z3124 57),Z3976⟩,⟨(R u84 Z1225 84),(R u37 Z2281 37),Z3425,Z4098⟩⟩,⟨⟨Z261,Z1577,Z2642,Z3733⟩,⟨Z579,Z1852,Z2875,Z3907⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2140 u44 44) u58 58),(R Z3237 u59 59),(R Z4016 u86 86)⟩,⟨Z1341,Z2340,Z3477,Z4133⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1627 u16 16),(R Z2673 u20 20),Z3778⟩,⟨Z671,(R u101 Z1899 101),(R u121 Z2936 121),Z3932⟩,⟨Z1092,(R (R Z2194 u44 44) u59 59),Z3319,Z4053⟩,⟨(R Z1389 u92 92),Z2385,Z3550,(R Z4154 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1499,(R u57 Z2490 57),Z3635⟩,⟨(R Z464 u26 26),Z1726,(R u101 Z2745 101),Z3830⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1999 71) 101),Z3050,Z3964⟩,⟨Z1182,Z2264,Z3384,Z4083⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1555,Z2598,Z3689⟩,⟨Z529,Z1817,Z2817,Z3882⟩,⟨(R u1 Z827 1),(R u57 Z2076 57),(R u121 Z3144 121),(R Z4002 u86 86)⟩,⟨Z1235,(R u37 Z2291 37),Z3434,Z4107⟩⟩,⟨⟨(R Z270 u5 5),Z1585,Z2646,Z3749⟩,⟨(R Z596 u92 92),Z1867,(R Z2884 u64 64),Z3913⟩,⟨Z1023,Z2156,(R u128 (R u126 Z3293 126) 128),Z4038⟩,⟨Z1349,(R Z2350 u62 62),Z3501,Z4137⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1631 u16 16) u64 64),(R u84 Z2691 84),Z3786⟩,⟨(R Z675 u16 16),(R u37 Z1906 37),(R u121 Z2940 121),Z3939⟩,⟨(R Z1101 u18 18),Z2217,Z3323,(R Z4059 u114 114)⟩,⟨Z1393,Z2392,Z3589,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1508,(R u57 Z2506 57),Z3649⟩,⟨(R u90 Z482 90),Z1734,Z2765,Z3858⟩,⟨Z790,Z2025,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3968⟩,⟨Z1196,Z2268,Z3390,Z4088⟩⟩,⟨⟨Z156,Z1560,Z2606,Z3708⟩,⟨Z546,Z1825,Z2829,Z3895⟩,⟨Z932,(R u121 Z2096 121),Z3211,(R Z4006 u86 86)⟩,⟨(R u57 Z1253 57),(R u101 Z2313 101),Z3445,Z4111⟩⟩,⟨⟨(R u7 Z306 7),Z1594,Z2650,Z3757⟩,⟨Z609,(R u37 Z1875 37),(R u57 Z2923 57),Z3920⟩,⟨Z1032,(R Z2168 u122 122),(R u128 (R u126 Z3301 126) 128),Z4043⟩,⟨(R Z1363 u59 59),(R u126 Z2365 126),Z3522,Z4142⟩⟩,⟨⟨(R u1 Z389 1),(R Z1653 u92 92),Z2700,Z3801⟩,⟨Z704,(R u37 Z1913 37),(R u121 Z2944 121),Z3945⟩,⟨(R u7 Z1139 7),Z2222,Z3331,Z4066⟩,⟨Z1413,Z2414,Z3602,Z1413⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1532 90),(R Z2562 u58 58),Z3656⟩,⟨Z499,Z1765,(R Z2777 u62 62),Z3862⟩,⟨Z801,Z2031,Z3105,Z3972⟩,⟨(R Z1205 u20 20),Z2274,Z3415,Z4093⟩⟩,⟨⟨(R u84 Z186 84),Z1568,(R Z2615 u59 59),Z3715⟩,⟨(R (R Z571 u16 16) u44 44),(R Z1840 u44 44),Z2856,(R Z3901 u86 86)⟩,⟨(R Z942 u20 20),Z2124,(R (R Z3232 u59 59) u64 64),(R (R Z4011 u86 86) u114 114)⟩,⟨(R u121 Z1274 121),Z2329,Z3454,Z4122⟩⟩,⟨⟨(R u71 Z321 71),Z1604,Z2658,Z3762⟩,⟨Z635,(R u101 Z1889 101),(R u57 Z2927 57),Z3926⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2183,(R u128 (R u126 Z3305 126) 128),Z4047⟩,⟨(R Z1367 u59 59),(R u126 Z2374 126),Z3530,Z4148⟩⟩,⟨⟨(R u1 Z401 1),(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37),Z3821⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),(R u121 Z3028 121),Z3952⟩,⟨(R u71 Z1158 71),Z2253,Z3339,Z4072⟩,⟨Z1467,Z2435,Z3614,Z1467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1495,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619⟩,⟨Z455,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3827⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1974 7) 37),(R u121 Z3039 121),Z3957⟩,⟨(R u71 Z1172 71),Z2259,Z3372,Z4078⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u126 (R u90 Z1545 90) 126),(R (R Z2567 u18 18) u58 58),Z3666⟩,⟨Z515,Z1799,Z2811,Z3875⟩,⟨Z809,(R u57 Z2067 57),(R u126 (R u121 Z3132 121) 126),Z3977⟩,⟨(R u84 Z1226 84),(R u37 Z2284 37),Z3427,Z4102⟩⟩,⟨⟨Z264,Z1580,Z2643,Z3737⟩,⟨Z581,Z1853,(R Z2880 u64 64),Z3908⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2141 u44 44) u58 58),Z3263,Z4034⟩,⟨Z1344,Z2342,Z3483,(R Z4134 u114 114)⟩⟩,⟨⟨Z334,(R Z1628 u64 64),(R u84 Z2680 84),Z3780⟩,⟨Z672,(R u101 Z1901 101),(R u121 Z2937 121),Z3933⟩,⟨(R Z1097 u18 18),(R (R Z2195 u44 44) u59 59),Z3320,Z4055⟩,⟨(R Z1390 u92 92),Z2386,Z3572,(R Z4155 u114 114)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,(R u57 Z2493 57),Z3644⟩,⟨(R Z465 u26 26),Z1728,Z2753,Z3833⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),Z3052,Z3965⟩,⟨Z1184,Z2265,Z3385,Z4084⟩⟩,⟨⟨Z141,Z1557,Z2600,Z3690⟩,⟨Z538,Z1818,Z2819,Z3883⟩,⟨(R u1 Z830 1),(R u57 Z2080 57),(R u121 Z3149 121),(R Z4003 u86 86)⟩,⟨(R u57 Z1248 57),(R u37 Z2294 37),Z3437,(R Z4108 u114 114)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z1586,Z2647,Z3753⟩,⟨(R Z597 u92 92),Z1868,(R Z2885 u64 64),Z3914⟩,⟨Z1025,(R Z2164 u122 122),(R u128 (R u126 Z3294 126) 128),Z4039⟩,⟨Z1353,(R Z2353 u62 62),Z3503,Z4139⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1632 u16 16) u64 64),(R u84 Z2692 84),Z3787⟩,⟨Z677,(R u37 Z1907 37),(R u121 Z2941 121),(R Z3941 u86 86)⟩,⟨(R Z1102 u18 18),Z2218,Z3324,Z4060⟩,⟨Z1400,Z2404,Z3596,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1514,(R u121 Z2525 121),Z3651⟩,⟨(R u90 Z485 90),Z1735,Z2766,Z3859⟩,⟨Z795,Z2026,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3969⟩,⟨Z1197,Z2269,Z3395,Z4090⟩⟩,⟨⟨Z159,Z1562,Z2607,Z3710⟩,⟨(R (R Z568 u16 16) u44 44),Z1831,Z2830,Z3896⟩,⟨Z935,(R u121 Z2102 121),Z3225,(R Z4008 u86 86)⟩,⟨(R u57 Z1254 57),(R u101 Z2317 101),Z3446,Z4115⟩⟩,⟨⟨(R u7 Z314 7),Z1597,Z2652,Z3758⟩,⟨(R Z621 u5 5),(R u37 Z1876 37),(R u57 Z2924 57),Z3922⟩,⟨(R Z1044 u5 5),(R Z2169 u122 122),(R u128 (R u126 Z3302 126) 128),(R Z4044 u114 114)⟩,⟨(R Z1364 u59 59),(R u126 Z2367 126),Z3524,Z4143⟩⟩,⟨⟨(R u1 Z395 1),Z1659,(R u37 Z2703 37),Z3810⟩,⟨(R u7 Z716 7),(R u37 Z1915 37),(R (R u121 Z2945 121) u122 122),Z3947⟩,⟨(R u7 Z1146 7),Z2250,Z3333,Z4067⟩,⟨Z1447,Z2420,Z3604,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u126 (R u90 Z1533 90) 126),(R (R Z2563 u18 18) u58 58),Z3658⟩,⟨Z503,Z1773,(R u126 Z2793 126),Z3863⟩,⟨Z802,Z2034,(R u57 Z3116 57),Z3973⟩,⟨(R Z1207 u20 20),Z2275,Z3417,Z4094⟩⟩,⟨⟨(R u84 Z187 84),Z1569,(R Z2616 u59 59),Z3716⟩,⟨(R (R Z572 u16 16) u44 44),(R Z1842 u44 44),Z2859,(R Z3902 u86 86)⟩,⟨(R u84 Z948 84),Z2126,(R (R Z3233 u59 59) u64 64),(R Z4012 u86 86)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2330,Z3455,Z4124⟩⟩,⟨⟨(R u71 Z327 71),Z1606,Z2659,Z3763⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1890 101),(R u57 Z2928 57),(R Z3928 u114 114)⟩,⟨Z1078,Z2185,(R u128 (R u126 Z3306 126) 128),Z4050⟩,⟨Z1384,(R u126 Z2375 126),Z3531,Z4149⟩⟩,⟨⟨Z440,(R u37 (R u1 Z1678 1) 37),(R u37 Z2714 37),Z3823⟩,⟨(R u7 Z725 7),(R u101 Z1941 101),(R u121 Z3029 121),Z3953⟩,⟨(R u71 Z1163 71),Z2255,Z3341,(R Z4073 u114 114)⟩,⟨Z1469,Z2437,Z3615,Z1469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1496,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620⟩,⟨Z458,Z1712,(R u101 Z2736 101),Z3828⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z3040 121),(R Z3961 u86 86)⟩,⟨(R u71 Z1175 71),Z2262,Z3373,Z4079⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z2594,Z3668⟩,⟨Z519,Z1813,Z2813,Z3880⟩,⟨(R u1 Z823 1),(R u57 Z2070 57),(R u126 (R u121 Z3138 121) 126),(R Z4000 u86 86)⟩,⟨(R u84 Z1227 84),(R u37 Z2285 37),Z3430,Z4105⟩⟩,⟨⟨Z267,Z1583,Z2644,Z3742⟩,⟨(R Z593 u92 92),Z1858,(R Z2881 u64 64),Z3910⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2142 u58 58),(R u128 (R u126 Z3291 126) 128),Z4036⟩,⟨Z1346,Z2344,Z3486,Z4135⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1629 u16 16) u64 64),(R u84 Z2682 84),Z3782⟩,⟨(R Z673 u16 16),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3934⟩,⟨(R Z1098 u18 18),Z2205,Z3321,Z4056⟩,⟨(R Z1391 u92 92),Z2388,Z3575,Z4158⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z1502,(R u57 Z2497 57),Z3645⟩,⟨(R u90 Z478 90),Z1729,Z2754,Z3835⟩,⟨(R u71 Z751 71),Z2011,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3966⟩,⟨Z1186,Z2266,Z3386,Z4086⟩⟩,⟨⟨Z152,Z1558,Z2601,Z3699⟩,⟨(R Z540 u73 73),Z1819,Z2821,Z3885⟩,⟨(R Z833 u18 18),Z2086,(R u121 Z3150 121),(R Z4004 u86 86)⟩,⟨(R u57 Z1250 57),Z2299,Z3439,Z4109⟩⟩,⟨⟨(R u7 Z304 7),Z1591,Z2648,Z3754⟩,⟨Z599,Z1869,(R u128 Z2905 128),Z3916⟩,⟨Z1028,(R Z2166 u122 122),(R u128 Z3296 128),Z4041⟩,⟨Z1355,(R Z2354 u62 62),Z3505,Z4140⟩⟩,⟨⟨(R u7 Z344 7),(R u128 Z1641 128),(R u84 Z2693 84),Z3791⟩,⟨(R Z678 u16 16),(R u37 Z1910 37),(R u121 Z2942 121),Z3943⟩,⟨(R u7 Z1135 7),Z2220,Z3327,Z4061⟩,⟨Z1401,Z2406,Z3599,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1525 u26 26) u62 62),(R (R Z2537 u81 81) u114 114),Z3653⟩,⟨Z493,(R (R Z1761 u66 66) u114 114),Z2772,Z3860⟩,⟨Z796,Z2028,(R (R (R Z3078 u44 44) u58 58) u64 64),Z3970⟩,⟨Z1198,Z2270,Z3397,(R Z4091 u114 114)⟩⟩,⟨⟨(R Z164 u20 20),Z1563,Z2610,Z3712⟩,⟨(R (R Z569 u16 16) u44 44),Z1837,Z2832,Z3897⟩,⟨(R Z938 u20 20),(R Z2112 u73 73),Z3226,(R Z4009 u86 86)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u101 Z2320 101),Z3449,Z4116⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1598,Z2653,Z3759⟩,⟨(R Z625 u5 5),(R u37 Z1885 37),(R u57 Z2925 57),Z3923⟩,⟨(R Z1049 u5 5),Z2170,(R u128 (R u126 Z3303 126) 128),Z4045⟩,⟨(R Z1365 u59 59),Z2368,Z3527,Z4144⟩⟩,⟨⟨(R u1 Z396 1),(R u37 (R u1 Z1666 1) 37),(R u37 Z2708 37),Z3816⟩,⟨(R u7 Z720 7),(R u101 Z1932 101),(R u121 Z3026 121),Z3948⟩,⟨(R u7 Z1148 7),Z2251,Z3335,Z4070⟩,⟨Z1448,Z2430,Z3609,Z1448⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u126 Z1536 126),(R Z2564 u18 18),Z3661⟩,⟨Z509,Z1787,Z2806,Z3864⟩,⟨Z803,Z2054,(R u57 Z3117 57),(R Z3974 u114 114)⟩,⟨(R u84 Z1213 84),Z2276,Z3422,Z4096⟩⟩,⟨⟨Z247,Z1571,(R Z2618 u59 59),Z3719⟩,⟨Z574,(R Z1843 u44 44),Z2865,Z3905⟩,⟨(R u84 Z952 84),Z2135,(R (R Z3234 u59 59) u64 64),(R Z4013 u86 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2333,Z3458,Z4126⟩⟩,⟨⟨(R u71 Z328 71),Z1608,Z2661,Z3775⟩,⟨Z652,(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩,⟨Z1085,(R (R Z2191 u44 44) u59 59),(R u128 Z3315 128),Z4051⟩,⟨Z1385,Z2382,Z3534,Z4150⟩⟩,⟨⟨Z444,(R u101 (R u65 Z1692 65) 101),(R u37 Z2716 37),Z3824⟩,⟨(R Z728 u16 16),(R u37 (R u7 Z1962 7) 37),(R u121 Z3036 121),(R Z3954 u114 114)⟩,⟨(R u71 Z1167 71),Z2256,Z3351,Z4074⟩,⟨Z1470,(R (R Z2456 u44 44) u64 64),Z3616,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1498,Z2488,Z3633⟩,⟨(R Z461 u26 26),Z1724,(R u101 Z2742 101),Z3829⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z3041 121),Z3963⟩,⟨Z1177,Z2263,Z3382,Z4080⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,Z2597,Z3670⟩,⟨Z525,Z1814,Z2815,Z3881⟩,⟨(R u1 Z825 1),(R u57 Z2074 57),(R u121 Z3142 121),(R Z4001 u86 86)⟩,⟨(R Z1232 u86 86),(R u37 Z2290 37),Z3432,Z4106⟩⟩,⟨⟨(R Z269 u5 5),Z1584,Z2645,Z3746⟩,⟨Z594,Z1866,(R Z2883 u64 64),Z3912⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2143 u44 44) u58 58),(R u128 (R u126 Z3292 126) 128),Z4037⟩,⟨Z1347,Z2347,Z3500,Z4136⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z1630 u16 16) u64 64),(R u84 Z2683 84),Z3784⟩,⟨(R Z674 u16 16),Z1905,(R u121 Z2939 121),Z3938⟩,⟨(R Z1099 u18 18),Z2207,Z3322,Z4057⟩,⟨(R Z1392 u92 92),Z2389,Z3578,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1503,(R u57 Z2499 57),Z3647⟩,⟨Z479,Z1732,Z2760,Z3854⟩,⟨Z785,Z2022,(R (R (R Z3074 u58 58) u59 59) u64 64),Z3967⟩,⟨Z1191,Z2267,Z3388,Z4087⟩⟩,⟨⟨Z154,Z1559,Z2604,Z3707⟩,⟨(R Z541 u73 73),Z1822,Z2824,Z3886⟩,⟨Z917,(R u121 Z2093 121),(R u126 (R Z3209 u122 122) 126),(R Z4005 u86 86)⟩,⟨(R u57 Z1251 57),(R u101 Z2304 101),Z3443,Z4110⟩⟩,⟨⟨(R u7 Z305 7),Z1592,Z2649,Z3756⟩,⟨Z605,Z1870,Z2908,Z3919⟩,⟨Z1030,(R Z2167 u122 122),(R u128 Z3299 128),Z4042⟩,⟨Z1358,(R u126 Z2361 126),Z3519,(R Z4141 u114 114)⟩⟩,⟨⟨(R Z360 u16 16),(R u128 Z1652 128),(R Z2694 u114 114),Z3793⟩,⟨Z702,(R u37 Z1912 37),(R u121 Z2943 121),Z3944⟩,⟨(R u7 Z1137 7),Z2221,Z3328,Z4062⟩,⟨Z1404,Z2408,Z3601,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z1530 126),Z2544,Z3654⟩,⟨Z496,(R (R Z1763 u66 66) u114 114),(R Z2774 u62 62),Z3861⟩,⟨Z797,Z2029,(R (R Z3102 u92 92) u122 122),Z3971⟩,⟨Z1202,Z2272,Z3413,(R Z4092 u114 114)⟩⟩,⟨⟨(R u84 Z184 84),Z1566,Z2613,Z3713⟩,⟨(R Z570 u44 44),(R Z1839 u44 44),Z2837,Z3898⟩,⟨(R Z940 u20 20),Z2117,Z3231,(R Z4010 u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2325,Z3452,Z4118⟩⟩,⟨⟨(R u71 Z319 71),Z1603,Z2655,Z3760⟩,⟨Z628,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z3924⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2181,(R u128 (R u126 Z3304 126) 128),Z4046⟩,⟨(R Z1366 u59 59),(R u126 Z2371 126),Z3528,(R Z4147 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 (R u1 Z1672 1) 37),(R u37 Z2710 37),Z3820⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),(R u121 Z3027 121),Z3951⟩,⟨(R u7 Z1149 7),Z2252,Z3337,Z4071⟩,⟨Z1451,Z2432,Z3613,Z1451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1538 90),(R (R Z2565 u18 18) u58 58),Z3663⟩,⟨Z512,Z1788,Z2807,Z3866⟩,⟨Z806,Z2061,(R u57 Z3118 57),Z3975⟩,⟨(R u84 Z1215 84),(R u37 Z2278 37),Z3424,Z4097⟩⟩,⟨⟨Z259,Z1572,Z2641,Z3722⟩,⟨Z576,(R Z1844 u44 44),Z2869,Z3906⟩,⟨Z961,(R (R Z2138 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R Z4014 u86 86)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),Z2336,Z3467,Z4132⟩⟩,⟨⟨(R u71 Z330 71),Z1611,Z2664,Z3776⟩,⟨Z662,(R u101 Z1898 101),(R u121 Z2935 121),Z3930⟩,⟨Z1091,(R (R Z2193 u44 44) u59 59),Z3318,Z4052⟩,⟨(R Z1388 u92 92),Z2383,Z3545,(R Z4153 u114 114)⟩⟩,⟨⟨Z447,(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z3825⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1971 7) 37),(R u121 Z3037 121),Z3955⟩,⟨(R u71 Z1169 71),Z2257,Z3352,Z4075⟩,⟨Z1471,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3617,Z1471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
