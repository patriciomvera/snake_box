import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3342687) (lf 548869) (lf 548869)) (lf 106113677893777) (lf 1441187619047604256) (lf 1071983720075411622)) (node (node (lf 918820095555379332) (lf 12886007872) (lf 918820095555379332) (lf 918820095555379332)) (lf 92919941079177) (lf 14832738445) (lf 974899)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (lf 3288719401) (lf 999917878962077846) (lf 1148555359906676926)) (node (node (lf 102814874558611) (lf 15033172047) (lf 102814874558611) (lf 102814874558611)) (lf 12416524441) (lf 9298167940976811278492) (lf 3309867))) (node (node (node (lf 2483101701) (lf 3457387) (lf 2483101701) (lf 2483101701)) (lf 15235113123) (lf 1728707) (lf 16846282987)) (node (node (lf 2214731789) (lf 16912539772) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 6510223377) (lf 8523800663)) (node (node (lf 84023517438318590189256710) (lf 13087719478) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 864788446912512144) (lf 15101272279) (lf 3350935)) (node (node (lf 990878240020267148) (lf 139652339056726) (lf 990878240020267148) (lf 990878240020267148)) (lf 9224227823600260169882) (lf 9371954918371161129118) (lf 3391803))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 11611185285) (lf 4765294601) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 126454038577176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318390292621) (lf 14698569875) (lf 17114833147)) (node (node (lf 18143619768329) (lf 123157785346106) (lf 18143619768329) (lf 18143619768329)) (lf 417829) (lf 14967070875) (lf 3211543)) (node (lf 14966595743) (lf 35738356211759) (lf 1859683) (lf 3211591))) (node (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 127005338443943) (lf 1794243) (lf 1144045712696983758)) (node (node (lf 1220629) (lf 138548935098396) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 990910679573217428) (lf 16980599005)) (node (node (lf 119307817394313) (lf 14227767363) (lf 119307817394313) (lf 119307817394313)) (lf 105015642742935) (lf 123709890978005) (lf 3473693)) (node (lf 53328528777233) (lf 106115691372719) (lf 1892455) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (lf 123708011454617) (lf 12953575601) (lf 7047274537)) (node (node (lf 9961593105864873607174) (lf 1695751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 101716168335497) (lf 663631) (lf 811091)) (node (node (lf 954846693886673028) (lf 13087637548) (lf 954846693886673028) (lf 954846693886673028)) (lf 3288702993) (lf 5973401685) (lf 2072801)) (node (node (lf 981871590655615122) (lf 16912449615) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (lf 3020202019) (lf 5704818693) (lf 1941613)) (node (node (lf 5435957257) (lf 92369177608216) (lf 5435957257) (lf 5435957257)) (lf 129205167055019) (lf 123159329751244) (lf 7986667575)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 14564368537) (lf 3514795)) (node (node (lf 2214846487) (lf 138553901154406) (lf 2214846487) (lf 2214846487)) (lf 483357) (lf 53332690051153) (lf 3244351))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 12101532535097922191368) (lf 7449960551)) (node (node (lf 5570224147) (lf 94568469331996) (lf 5570224147) (lf 5570224147)) (lf 130303739125901) (lf 51132995510293) (lf 17114816747)) (node (node (lf 10330573015638421454868) (lf 12885450816) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1499191) (lf 53332555817045) (lf 3375385)) (node (lf 12819095703) (lf 69823350956063) (lf 1925347) (lf 3408201))) (node (node (node (lf 684626317392527492) (lf 10201653272) (lf 684626317392527492) (lf 684626317392527492)) (lf 6715398561535624495238) (lf 1679437) (lf 7449976913)) (node (node (lf 1946361877) (lf 102265856147496) (lf 1946361877) (lf 1946361877)) (lf 11879702695) (lf 1761367) (lf 69827243663455)) (node (node (lf 7969822190145161576596) (lf 15033172035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 828762948696850582) (lf 139103053766813) (lf 3391779)) (node (lf 53330676293657) (lf 140200551866551) (lf 108203214782563847118798886) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 3422871587) (lf 12953460897) (lf 15638257833)) (node (node (lf 1695889) (lf 14228185172) (lf 1695889) (lf 1695889)) (lf 8560118009301034123428) (lf 1712335) (lf 2056419)) (node (node (lf 17044108140563) (lf 117659287601196) (lf 17044108140563) (lf 17044108140563)) (lf 97318524526761) (lf 5973401625) (lf 3162371)) (node (node (lf 88521223397525) (lf 117661971955796) (lf 88521223397525) (lf 88521223397525)) (lf 138001528610971) (lf 69825364418591) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (lf 3020201989) (lf 13758931077) (lf 8389500973)) (node (node (lf 82209907429036952849055752) (lf 105563317338136) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417261) (lf 5704933395) (lf 15571026104)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 6376104027) (lf 3211535)) (node (lf 6375596059) (lf 1024065) (lf 12986944728738600517712) (lf 3408193))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 56628540137507) (lf 876621) (lf 7449927727)) (node (node (lf 12013707411) (lf 10469531676) (lf 12013707411) (lf 12013707411)) (lf 1062946280693907620) (lf 12544200348022960848916) (lf 16846119099)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 11437512780695877238806) (lf 68725987057749) (lf 3490073)) (node (lf 1318945) (lf 69823216672815) (lf 15772442787) (lf 3539273))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 7315497029) (lf 1657385143260479568)) (node (node (lf 5704458261) (lf 11274936360) (lf 5704458261) (lf 5704458261)) (lf 12819226795) (lf 103367511432038939215151126) (lf 14093884496544902529086)) (node (node (lf 1269787) (lf 16912449603) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 123709890863261) (lf 3309863)) (node (lf 88521357631641) (lf 140200551833759) (lf 131407277777095) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3506535) (lf 1597603) (lf 1597603)) (lf 11476967587) (lf 680003) (lf 7449960547)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 8560118009301034107016) (lf 6510223437) (lf 1859763)) (node (node (lf 47830836387863) (lf 139649520484396) (lf 47830836387863) (lf 47830836387863)) (lf 97318390276241) (lf 6510288921) (lf 3252619)) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (lf 1126004372998078634) (lf 140202833862871) (lf 3473719))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185315) (lf 6912925767) (lf 15906726061)) (node (node (lf 11879456905) (lf 13892780056) (lf 11879456905) (lf 11879456905)) (lf 7315234853) (lf 14698586323) (lf 8389615707)) (node (node (lf 7896026205551422750854) (lf 12482895930) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12282388627) (lf 16846135515) (lf 3326223)) (node (lf 86441664369572614550798358) (lf 11658900736126495326236) (lf 15101321437) (lf 3522881))) (node (node (node (lf 1677860873) (lf 3359103) (lf 1677860873) (lf 1677860873)) (lf 96218610196643) (lf 1794253) (lf 110621361574202983892762670)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (lf 1062946280693858444) (lf 121510330785941) (lf 8389615709)) (node (node (lf 119307817394327) (lf 138551351017536) (lf 119307817394327) (lf 119307817394327)) (lf 105015777091735) (lf 68725987057693) (lf 3277083)) (node (lf 53330676293663) (lf 106115691405495) (lf 129757943185572) (lf 3260747))) (node (node (node (lf 112710479126669) (lf 12214919222) (lf 112710479126669) (lf 112710479126669)) (lf 10920940888539839889416) (lf 14832738501) (lf 1657384043480219696)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 119311441649815) (lf 115457101795695841518534718)) (node (node (lf 10404369013426501148690) (lf 14227767375) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12416639129) (lf 139103053717661) (lf 3424553)) (node (lf 123705863954585) (lf 1581121) (lf 1071984270166999238) (lf 3277149))))) (node (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (lf 123705863938193) (lf 106115691389105) (lf 1908841)) (node (node (lf 918828891648401540) (lf 1597447) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716705222823) (lf 15906480269) (lf 1007715)) (node (node (lf 117108525670533) (lf 102266124582956) (lf 117108525670533) (lf 117108525670533)) (lf 4362477615) (lf 999917328870719638) (lf 2089213)) (node (node (lf 120407060603027) (lf 15034081376) (lf 120407060603027) (lf 120407060603027)) (lf 864792845495894168) (lf 1826911) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 8338730055520019054755) (lf 1859779) (lf 16040943787)) (node (node (lf 5435957261) (lf 17046683655) (lf 5435957261) (lf 5435957261)) (lf 102815948431523) (lf 663569) (lf 8523800631)) (node (node (lf 84023517546408279781031942) (lf 12214460470) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 123709622509721) (lf 3449251)) (node (node (lf 990879889489035404) (lf 126458870415456) (lf 990879889489035404) (lf 990879889489035404)) (lf 532539) (lf 9371954918370892693662) (lf 3244349))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 774711505958748292) (lf 5436383241) (lf 139104127393965)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 130304007577771) (lf 8043744303020015894674) (lf 16980599019)) (node (node (lf 48930482233367) (lf 126456320278586) (lf 48930482233367) (lf 48930482233367)) (lf 417813) (lf 14698569883) (lf 3227927)) (node (lf 10671579287) (lf 35738356211743) (lf 7181492323) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (lf 127005875314855) (lf 1925315) (lf 1076488969238724782)) (node (node (lf 1677893651) (lf 139648446742556) (lf 1677893651) (lf 1677893651)) (lf 4228243495) (lf 972894631594852500) (lf 16980484317)) (node (node (lf 119309428072601) (lf 14228676692) (lf 119309428072601) (lf 119309428072601)) (lf 7010591510958326464662) (lf 123709890977949) (lf 3522847)) (node (lf 53330676293661) (lf 106115691372703) (lf 61029808365639) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 12953575585) (lf 860201)) (node (node (lf 1187975) (lf 1105999) (lf 1187975) (lf 1187975)) (lf 128104447402121) (lf 647239) (lf 811059)) (node (node (lf 954848892909928580) (lf 11543371820) (lf 954848892909928580) (lf 954848892909928580)) (lf 4362477609) (lf 48934106603545) (lf 2072769)) (node (node (lf 981886983952621714) (lf 16913129596) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276715) (lf 53332690001951) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (lf 3020234789) (lf 11953868503918561476612) (lf 8389501035)) (node (node (lf 3288604689) (lf 94568200896536) (lf 3288604689) (lf 3288604689)) (lf 129205167022243) (lf 1728595) (lf 1908953)) (node (node (lf 100615985504407) (lf 123157516910646) (lf 100615985504407) (lf 100615985504407)) (lf 417811) (lf 15101272217) (lf 3547567)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 1024059) (lf 53332690051105) (lf 3277119))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 12101532535098593296392) (lf 8523735147)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304007577741) (lf 12544200349672429731908) (lf 17114816731)) (node (node (lf 10330573011789929414664) (lf 13087801408) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307581975) (lf 68725987057755) (lf 3408153)) (node (lf 14966579351) (lf 69823216705591) (lf 1859747) (lf 3424585))) (node (node (node (lf 756683911430455428) (lf 10469212167) (lf 756683911430455428) (lf 756683911430455428)) (lf 8486285992611741450374) (lf 6241787981) (lf 7449976881)) (node (node (lf 46731190542357) (lf 105564391079976) (lf 46731190542357) (lf 46731190542357)) (lf 12819243183) (lf 65427317907527) (lf 69826975096895)) (node (node (lf 7969822186296669536392) (lf 15033983072) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 123709890928845) (lf 3178789)) (node (lf 53330676293649) (lf 140200551866543) (lf 108203214755541699262988326) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 6644097059) (lf 869299194036617376) (lf 1908905)) (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 8560081976655523119240) (lf 1695943) (lf 2056403)) (node (node (lf 30238247673875) (lf 123156845821996) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 6510288981) (lf 3187075)) (node (node (lf 88521223397517) (lf 123159530176596) (lf 88521223397517) (lf 88521223397517)) (lf 102816351084699) (lf 105784551419033653416149022) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 10773096719422698307588) (lf 14295801989) (lf 7315497005)) (node (node (lf 9731940489) (lf 10201096216) (lf 9731940489) (lf 9731940489)) (lf 3020251173) (lf 6107619411) (lf 2056315)) (node (node (lf 118209782210711) (lf 105565599039546) (lf 118209782210711) (lf 118209782210711)) (lf 3959840787) (lf 104576584825608357357961242) (lf 3244303)) (node (lf 4228112407) (lf 368669) (lf 12986944728738600517664) (lf 3440961))) (node (node (node (lf 1677795333) (lf 3473789) (lf 1677795333) (lf 1677795333)) (lf 56628540203047) (lf 12175328519692063703106) (lf 8523735087)) (node (node (lf 14161191059) (lf 13087506460) (lf 14161191059) (lf 14161191059)) (lf 8707655931444491223180) (lf 12544200349672429617172) (lf 9372081034554964132026)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 11437512784544503480342) (lf 53332555767837) (lf 3522841)) (node (lf 18144022470681) (lf 69823216672799) (lf 15638225093) (lf 3162443))) (node (node (node (lf 86321394720901) (lf 11543085063) (lf 86321394720901) (lf 86321394720901)) (lf 22542605918217) (lf 7315628109) (lf 1657385143260479536)) (node (node (lf 5704491029) (lf 13892911144) (lf 5704491029) (lf 5704491029)) (lf 16040452267) (lf 103367511405016791359471638) (lf 14093884496544902398014)) (node (node (lf 10404224882845128286226) (lf 16913031292) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526455) (lf 139103322218653) (lf 3326247)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 128108608413863) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (lf 12013838499) (lf 811075) (lf 109412288176133265261609002)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 1400875) (lf 663629) (lf 1728691)) (node (node (lf 47832447000599) (lf 102266795671606) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 123709622509781) (lf 3285391)) (node (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1126004372998078618) (lf 140202699612375) (lf 3506487))) (node (node (node (lf 1105927) (lf 3391859) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 98531217821735768159698950) (lf 139104127639725)) (node (node (lf 14026940553) (lf 116558433779736) (lf 14026940553) (lf 14026940553)) (lf 59926403915789) (lf 14295916691) (lf 8523833451)) (node (node (lf 1253401) (lf 13893058618) (lf 1253401) (lf 1253401)) (lf 12550824099) (lf 14832853147) (lf 3457297)) (node (lf 10805829787) (lf 1564735) (lf 15101321433) (lf 3547567))) (node (node (node (lf 2751602697) (lf 3383707) (lf 2751602697) (lf 2751602697)) (lf 100616656707747) (lf 1925325) (lf 140203773485287)) (node (node (lf 12013756563) (lf 117658213859356) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 121510599237829) (lf 8389501021)) (node (node (lf 119307280507017) (lf 139650862661696) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 68725718556749) (lf 3326235)) (node (lf 18143888220177) (lf 106115691405487) (lf 127558517031076) (lf 3342667))) (node (node (node (lf 112711552868493) (lf 12482723847) (lf 112711552868493) (lf 112711552868493)) (lf 10920940892388331929608) (lf 15906480325) (lf 1007735)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 999917878962176198) (lf 17114816751)) (node (node (lf 87421711769747) (lf 14228774996) (lf 87421711769747) (lf 87421711769747)) (lf 106115288604825) (lf 139103053652125) (lf 3457321)) (node (lf 88521223381137) (lf 4362592305) (lf 1071984270166999206) (lf 3211615))))) (node (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (lf 106113677861009) (lf 106115691389089) (lf 860263)) (node (node (lf 385041) (lf 1105987) (lf 385041) (lf 385041)) (lf 97318121824393) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 702645114753925252) (lf 105564659515436) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288703017) (lf 1777753) (lf 2089185)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 53332690034775) (lf 3391789))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (lf 1351717) (lf 1613893) (lf 15772442795)) (node (node (lf 2214731785) (lf 17046757502) (lf 2214731785) (lf 2214731785)) (lf 129205167038635) (lf 6510223377) (lf 7986798679)) (node (node (lf 87421443301523) (lf 13893025846) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 14564384921) (lf 3482023)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 4362559533) (lf 1843297) (lf 3309885))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 12101532535098593296452) (lf 1135037413930401964)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 95119232770189) (lf 1744981) (lf 16980599003)) (node (node (lf 18143619751945) (lf 138550948364346) (lf 18143619751945) (lf 18143619751945)) (lf 303125) (lf 9224371956933029675162) (lf 3277079)) (node (lf 12819095707) (lf 69823350956087) (lf 6913024035) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 3539327) (lf 92919001325701) (lf 92919001325701)) (lf 127005875298467) (lf 1925339) (lf 1144045712696787118)) (node (node (lf 46730922074131) (lf 94569274638376) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 990909030104334484) (lf 139105000063196)) (node (node (lf 6789122479188201341064) (lf 14362001475) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552530086) (lf 139103053766869) (lf 3178785)) (node (lf 35736342700049) (lf 105015911309487) (lf 61029808136231) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 12953526449) (lf 1908967)) (node (node (lf 1302673) (lf 1695879) (lf 1302673) (lf 1302673)) (lf 128104447385737) (lf 778319) (lf 679987)) (node (node (lf 954848893111279748) (lf 13892943916) (lf 954848893111279748) (lf 954848893111279748)) (lf 3288670225) (lf 6510288983) (lf 1843393)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 69825498701855) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 14295867589) (lf 7315742765)) (node (node (lf 5436088337) (lf 100065759117336) (lf 5436088337) (lf 5436088337)) (lf 1053937981860438178) (lf 5839167571) (lf 1908921)) (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 1008925627905638552) (lf 3227913)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 532525) (lf 53332690018337) (lf 3350935))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 12101532535098593280008) (lf 7449960495)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (lf 130303739076749) (lf 12544200349672429731860) (lf 17114816699)) (node (node (lf 10330573015638421454856) (lf 12885549120) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503578662) (lf 68725718605909) (lf 3424537)) (node (lf 14966841503) (lf 69823216705583) (lf 15772475619) (lf 3457353))) (node (node (node (lf 756688309476966532) (lf 10470088732) (lf 756688309476966532) (lf 756688309476966532)) (lf 8486322024707295297670) (lf 7315529805) (lf 7449944113)) (node (node (lf 1677893637) (lf 11274838056) (lf 1677893637) (lf 1677893637)) (lf 16040468655) (lf 65427317907479) (lf 69826438225983)) (node (node (lf 7969822190145161576584) (lf 15435874371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855784546461073558) (lf 139103322218709) (lf 3211559)) (node (lf 87045020344130017658339344) (lf 140200551866527) (lf 108203214782563847118569510) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3424615) (lf 1335443) (lf 1335443)) (lf 87650737709102135901454371) (lf 565315) (lf 1925227)) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 8560118005452542083208) (lf 1827023) (lf 2056371)) (node (node (lf 47830433718291) (lf 126455380754476) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 53332287332377) (lf 3195139)) (node (node (lf 121506840682651) (lf 126458065109076) (lf 121506840682651) (lf 121506840682651)) (lf 138001260044443) (lf 105785658223678075989245982) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3506545) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 954875284410613892) (lf 13429788191944845393964)) (node (node (lf 10805715085) (lf 13087473688) (lf 10805715085) (lf 10805715085)) (lf 3288703013) (lf 5839151123) (lf 8523849851)) (node (node (lf 6715326495144419672198) (lf 12482797626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 14967087323) (lf 3260687)) (node (lf 6375596055) (lf 1024045) (lf 12986944728738332016672) (lf 3473729))) (node (node (node (lf 2751537157) (lf 3506557) (lf 2751537157) (lf 2751537157)) (lf 88858040197222780681601030) (lf 1695949) (lf 69826438324327)) (node (node (lf 10403111059) (lf 10469629980) (lf 10403111059) (lf 10403111059)) (lf 1062946280693907596) (lf 119311307530437) (lf 2072701)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 101717107957911) (lf 68725987057741) (lf 3195163)) (node (lf 35736342749209) (lf 96111964126363120197550110) (lf 15906709701) (lf 3195211))) (node (node (node (lf 95117487743109) (lf 11543830572) (lf 95117487743109) (lf 95117487743109)) (lf 57727112224777) (lf 14832771277) (lf 1657385143260282928)) (node (node (lf 5704425477) (lf 116559507521576) (lf 5704425477) (lf 5704425477)) (lf 12819226791) (lf 103367511432038939215052822) (lf 14093884496544365527102)) (node (node (lf 10404368998033204142098) (lf 17046683715) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 139103053717709) (lf 3375401)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 131407143526599) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3359083) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 1614019) (lf 16040960235)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 10994736874783114616866) (lf 6510223437) (lf 137454121795762)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 14564384981) (lf 3293443)) (node (node (lf 990879889489084564) (lf 126458199326806) (lf 990879889489084564) (lf 990879889489084564)) (lf 1126004372998013082) (lf 140202699612319) (lf 3522871))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (lf 11611218085) (lf 963883583311200390) (lf 16980484301)) (node (node (lf 11879587985) (lf 117657945423896) (lf 11879587985) (lf 11879587985)) (lf 90673421184014633310388236) (lf 14698602707) (lf 8523833435)) (node (node (lf 18143619768341) (lf 116560715481146) (lf 18143619768341) (lf 18143619768341)) (lf 12550824083) (lf 14967070931) (lf 3358995)) (node (lf 10805829783) (lf 35738356244535) (lf 15101321377) (lf 3227973))) (node (node (node (lf 2751668233) (lf 3408255) (lf 2751668233) (lf 2751668233)) (lf 127004935774371) (lf 1794255) (lf 131407411994799)) (node (node (lf 14161240211) (lf 123155772080156) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 119311307415701) (lf 1711436586065690716)) (node (node (lf 88520954912905) (lf 1695811) (lf 88520954912905) (lf 88520954912905)) (lf 105015642841255) (lf 68725718556701) (lf 3375389)) (node (lf 35736342732825) (lf 106115691405471) (lf 129757540286628) (lf 3375445))) (node (node (node (lf 95118293049477) (lf 12483354682) (lf 95118293049477) (lf 95118293049477)) (lf 10920940892388331913224) (lf 13758931085) (lf 974947)) (node (node (lf 86321931657349) (lf 138549740404776) (lf 86321931657349) (lf 86321931657349)) (lf 1450033) (lf 999917878962176150) (lf 17114718399)) (node (node (lf 102815008792731) (lf 14362001487) (lf 102815008792731) (lf 102815008792731)) (lf 12953526441) (lf 9298167940976811344076) (lf 3506473)) (node (lf 106113677893785) (lf 4362592289) (lf 1044962122311188646) (lf 3277151))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863905425) (lf 12953575609) (lf 7047274537)) (node (node (lf 647185) (lf 1597575) (lf 647185) (lf 647185)) (lf 128104984289447) (lf 1695823) (lf 1007667)) (node (node (lf 954848893111279762) (lf 11543273516) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362477613) (lf 53332287348821) (lf 2089153)) (node (node (lf 120409073868947) (lf 15436734566) (lf 120409073868947) (lf 120409073868947)) (lf 8254873627) (lf 69825498701915) (lf 3375413))) (node (node (node (lf 78582687194285503361908741) (lf 3211631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766563) (lf 5704884293) (lf 9224444023324234498218)) (node (node (lf 3288473609) (lf 85772107743256) (lf 3288473609) (lf 3288473609)) (lf 102816082649251) (lf 123709085556881) (lf 7986798647)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 15101272277) (lf 3490053)) (node (node (lf 2214846491) (lf 139653010145376) (lf 2214846491) (lf 2214846491)) (lf 483373) (lf 53332690051161) (lf 3326269))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 12101460473105837752328) (lf 1957999)) (node (node (lf 1812127763) (lf 92369446043676) (lf 1812127763) (lf 1812127763)) (lf 130303739125925) (lf 51132995624981) (lf 16980598971)) (node (node (lf 48930482233353) (lf 139650460008506) (lf 48930482233353) (lf 48930482233353)) (lf 169328146415636) (lf 1810525) (lf 3326231)) (node (lf 14966579355) (lf 69823350956079) (lf 1892579) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 10200743943) (lf 92919001391241) (lf 92919001391241)) (lf 127005875364007) (lf 1053962173398220994) (lf 1144045712428351662)) (node (node (lf 5704425491) (lf 100066832859176) (lf 5704425491) (lf 5704425491)) (lf 11879702699) (lf 990910679573102740) (lf 2089087)) (node (node (lf 7969714099905612644488) (lf 14362894422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552530070) (lf 121510733455517) (lf 3211553)) (node (lf 53328528744465) (lf 105015911309471) (lf 108203214782563847118798918) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 12953526433) (lf 15638257833)) (node (node (lf 1433745) (lf 14227767303) (lf 1433745) (lf 1433745)) (lf 6789194545579406164104) (lf 909391) (lf 13651140118577370775602)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 4362477585) (lf 53332287348761) (lf 139654889996480)) (node (node (lf 85837127537679366701088780) (lf 17047347326) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 138001528610987) (lf 69825364451415) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (lf 2751766533) (lf 117111747289221) (lf 8389501005)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (lf 1053944579064422562) (lf 6107603027) (lf 1777849)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 1794139) (lf 3162383)) (node (lf 2080595991) (lf 532509) (lf 53332689952801) (lf 3375425))) (node (node (node (lf 1140924421) (lf 3416479) (lf 1140924421) (lf 1140924421)) (lf 56628540153895) (lf 745549) (lf 8523735143)) (node (node (lf 10403094675) (lf 105563585773596) (lf 10403094675) (lf 10403094675)) (lf 792728653582860428) (lf 12544182333624451366932) (lf 16846250171)) (node (node (lf 10330573015638421438472) (lf 13893107776) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512784544503578646) (lf 53332555767885) (lf 3473689)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 15504007331) (lf 3490121))) (node (node (node (lf 756688309946753158) (lf 11274616839) (lf 756688309946753158) (lf 756688309946753158)) (lf 1384489) (lf 6241755205) (lf 7449747505)) (node (node (lf 46730922074117) (lf 13087604776) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 103367511432038939215151174) (lf 14093884496544902529118)) (node (node (lf 7969822190145161560200) (lf 15436636262) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 123709890928797) (lf 3227943)) (node (lf 87046201075363972919820304) (lf 140200551833775) (lf 128108608643239) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3457383) (lf 1597587) (lf 1597587)) (lf 11208532131) (lf 581699) (lf 7449976939)) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 8560118009301034123400) (lf 1958095) (lf 1859795)) (node (node (lf 30238650343447) (lf 138550008840236) (lf 30238650343447) (lf 30238650343447)) (lf 106114751766697) (lf 5973385241) (lf 3227907)) (node (node (lf 121506572181645) (lf 138552693194836) (lf 121506572181645) (lf 121506572181645)) (lf 855786745484361882) (lf 123710025195735) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3539313) (lf 13221798021) (lf 13221798021)) (lf 11342749859) (lf 1630279) (lf 16980484331)) (node (node (lf 10805715081) (lf 10201194520) (lf 10805715081) (lf 10805715081)) (lf 7315267629) (lf 14430150867) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388643) (lf 14832853203) (lf 3293455)) (node (lf 6375858207) (lf 1024029) (lf 12986944727638820388896) (lf 3506497))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (lf 88859811084653856798556166) (lf 1679555) (lf 69826438291503)) (node (node (lf 12013723795) (lf 13892812828) (lf 12013723795) (lf 12013723795)) (lf 1062944631225090188) (lf 121510330785989) (lf 8389615725)) (node (node (lf 101715631349911) (lf 126456722931776) (lf 101715631349911) (lf 101715631349911)) (lf 105015777091751) (lf 53332555702301) (lf 3244315)) (node (lf 53328528793625) (lf 96114251527134608856825886) (lf 129757943185604) (lf 3244363))) (node (node (node (lf 95118293082253) (lf 12214255623) (lf 95118293082253) (lf 95118293082253)) (lf 10920940892388331929636) (lf 15906513101) (lf 1657385142991847472)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 119311441748167) (lf 14093884494345342271550)) (node (node (lf 10404369013426501156891) (lf 17047249022) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416639145) (lf 121510330736797) (lf 3408169)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 131407143526567) (lf 3490139)))) (node (node (node (node (lf 1409359877) (lf 3391851) (lf 1409359877) (lf 1409359877)) (lf 12013854883) (lf 1630403) (lf 15906726059)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 10994736881380318609451) (lf 794705) (lf 8523800679)) (node (node (lf 84022336846697872777953286) (lf 12214362166) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 864788446912544912) (lf 119311441764505) (lf 3326211)) (node (node (lf 990879889489084556) (lf 138552827412566) (lf 990879889489084556) (lf 990879889489084556)) (lf 1126002723126591642) (lf 8265145767599913156766) (lf 3359035))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 11342749829) (lf 1035941177349128326) (lf 16980484269)) (node (node (lf 14027071633) (lf 123155503644696) (lf 14027071633) (lf 14027071633)) (lf 97318390292645) (lf 14430134419) (lf 8523833403)) (node (node (lf 13745439023113) (lf 117660227125306) (lf 13745439023113) (lf 13745439023113)) (lf 837769598262853778) (lf 16846151899) (lf 3522835)) (node (lf 12819112095) (lf 69823350956091) (lf 15101305049) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 1925327) (lf 140203773485231)) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 990910679573217476) (lf 16980599021)) (node (node (lf 119307280490633) (lf 1695939) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 105181121531399715726917660) (lf 3391773)) (node (lf 53328528777241) (lf 140200686117051) (lf 129757942939812) (lf 3391829))) (node (node (node (lf 112711552966797) (lf 12885426183) (lf 112711552966797) (lf 112711552966797)) (lf 101716168335525) (lf 15906611405) (lf 974931)) (node (node (lf 117108525703317) (lf 139649252048936) (lf 117108525703317) (lf 117108525703317)) (lf 3288719405) (lf 972895731106496662) (lf 17114587327)) (node (node (lf 120407194837147) (lf 14362992726) (lf 120407194837147) (lf 120407194837147)) (lf 12953526425) (lf 8265136760400524181660) (lf 3522857)) (node (lf 123705863938201) (lf 35738356162593) (lf 1071984270166769830) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f25abc3251551292e29d8b55033201f45254b558a7214ec1cd4b539282251c2c4893e96a301dc0cc49f990b627e23bdc3470ef609da5a7c12909f92d3631485de969712b42664b49892e124c2ff4a5386ce0d940958a52968f191c3784b458a6e14d427d4b43821e0daa1f1c3e307c20272517c049009617fa1f8c31d145d0fbe1f783f101392d0603380c0967f19fc2664b3d895a13ca59dc49f0cf12ce62e385f8966f043c27e493790fa0272101c6cd126e080a59ac10f0b0613f2599c62305592cc611f85d8965f08d415182ce965b0a8c1114b2b896616142774b298d6a1bca593c07703f6068a388c8470e22001a3dec8430f792c96089814a8e5b210c3964b238fd21f1a3f6c5b30e471c8c3f64a3b86de28ea590c4ff0a0212f42d04b1f93561a9c4984b1d93421aa44984b1b8a4213f24efc9c30ee91f6e1d8895a88a71f6c22947898a2a03c42a8814f13be1e2258cc32506a12c5e2bc84e0962b12842254a3786d20d9c17a8a3696271b3c5504b11900e16da587c60508522c342f585e704a219244dc4b0d8b8617144dc4b0b8aa21332580c04d16012c2634284cc960f045c0898718960b0c941a347df8fbe112442787c89607017424f844c8f131e243ef8a33868e1a34266477b94661dea580c24504f52bfe08d86a9069d2bf630985da95f7104c57cc31b0626027257bc1df0b6d1d363a68845100e2bd628c8ae2958314645604753908a1d32395c72b0ea51cc6398808895e701fc16b47258e4a1dea578c26306c91de6422877895df11f42ee4aed81d62b02575c709134d2ba613e89bd880226f43bc4ae7893e07a4226840115cb26f43e54ae3893e16da570c13106d11f5e3eb845295bf07a456ec30b00ba09f40a78adb8ef620cc3a74ad993be1f7a56bc12f09fd2b562d5814895a70ddc1b34ad181e22b3e28a81e90291062e06a818a959b0e04565c5250d612b2636086c7128e0e8c385895a958f04bc1b34ac183be2b02562c42509a52b0e28b8ac180ba053a55fc37506cd2af611283469577183c2ec4ab981e2133a55bc3bb05fa104a0aac155051d2ad612d83648fb310b42ee471b88a61c6c3ec4ab380fe0b620c5c1c303151d464068750956326f43a64aaf854a0b5a549c5c70c1e2a4a4ecca99047e0a542ec85db08f600bc21a41f983f22762556c60b093e112a555c12f06d12aa6353824f06992a9634e83a109722a92553c399072e1b44552c1c303112a8e127860904f11fa642d87e895430cd41ec839a8f571cd441487aa953f184c54ec23f05292a6e05e809c953308fc21985da952f165c25e84fa952b04ac04e4a93846e176242cc85910b61e1a548c6210d392a3e08084e28fa7098c2fd47138e261f4c2294a8d8c9e162437a4a8b90921c52544c61d0cca0be41798398950f1a8c1e2864f0c0e26c2542c0a7014a1002541c1c70a82168237bc4ad09e11bd637b867b0de92a0634086870de529fe17b82ed052d1f8642287e094fb1a8c1e5834e94f729c404e8a7982fa0f9c1cd4a71854229c253bc31508260bd414b4a758c9e19c2539c6910dc91f563ea845294e30f941cc4a6f82fa073a536c3eb07da0272535c2a3073d29a607f8a678af212dc27047478d8e1b344d647218e8e114c39087da94cb0a9c1cc4a3d87b628f2531c5890de529860dd8a4987360e7c0df8a4894bf0fa41b34a5d84be0f941b14a5b8d2e138252cc3ad0746240a52bc297042e0a6250dc5510b6d204650d881094ab0f641b34a5384be0272528c9dd099d293e1d888c2949b0eb41d8891694970cf419d801a94930bc404e4a47846e0a52522c5c70bad290e31f85d88ebf213c3af4a4184b60cdc1b44a3f8f220d1a104c2090a5605b251ec3dd013928ee12f83e106d528e61758a37837e027251ac31504be0a5a519c7250f1928c63ef884f105928be18a809c945b12e427047238e46201a515c4ad099d1d5642487548f0b213c3c24a0b94161f7a4b1c963003528a6448897b0139289e25d80de944b24dc43e801a94471bbc510c9ff1005287e34c85da943b26fc3ba4a1b90b620aa50cc1490f271e4c42d8748942f0224229873110921f5250ac36506d2072409b4a138d2e13542ed4a118a4e283e2b784e0901720344054a0d8a521ac2426c84d1417213c4024a09896e13fa503c9c7105928164ff882a902b211440a479d8e561e72501c6130bb1280630186b093ff216c42c49fd902a211442f49fb8d8e1a724fcc8110bd127de2e389f58c1e17ea4f9c1c301aa04d24f8c5830ddd27be2e385fa93db15e437249eb90be1e5e422879693d3217c4f3c8450fd9279625c869c93c7093c2f447918e561e424f0c4b709f5277e427874a93bb1ca43c749db81f212ec27049d9840e027241cc8390d1d275e11285d893ab1a9c2f4868b06a1274e03b82d893a31f1439cc0890e421ce24e7c077013927362ac85b29397087413647e5884a133a394c7290fc9272616c82d504320aba4e3c84f10992716260869c9387216c40849c18f5e26fe42d8792937b21143d94719800e022438a88490e611c5e00387190e2d1ee639587b89377213c3ef49b9800e114c38b88430fad1e2e391878a936f06141cf49b5909e1e224d9c38d05a9080e36486cb08cd07d610181f50139118e231801a9363093c2f4868b069926be12986510bd1155e24e85570b6d) (ReplayFast.packedGroup 6 0x27440a0822d0c162ab413e8bdd8efe1f425edc305129a25243cc87970fea217c37986f10b0e16bc32584530c66182c33c4bd780ba29f408b8515176e27440778bd697b32f2c0a74bd7829e2f2c5564bd58a9e16da5e9c6a30496194c1a68bd193d61bc25e7c70b11612f36305867297932f241d1894497930e8c49e8bc9115d2b9e02e830b0c162b9a5e5c7690e9d2f2638487031282251c0f483c506162f0a5e3c49d142d2f1600b80190ffd2f0e20087b30f6e1d4c5e0c7cb177f202c5dec51500ba182c24f8ac317771134264c4c90b6d2ee631486789623077c2a9851516222bb25dbc3cb0d460cb453e8ba906992ed600c801714492ece21b8bb180ba2ab25d7c019002e207259fc0eb029e05240288057175e154c2db84d3091210545d48b3f06992ebe4b48981134e2ea45cc4bad80ba14645564891803222425d4c24b17512eae385870912a92ea61238b06974f052c3c98a7c974b10a42694ba380ba052a5d0c0eb0e161c244aa855303be2b04588c49f0ea62c425cfc779105d274624589d108752e7630685c71737176c2ec847b08692e66351834c972f23c44768718972b070c06a8138972701dc1674b918d2613821b1c31906220d8a5c7c3d906e2104c57c812b16652e3618b837b08252e2e1518b6f00312e2619e8b63002d2e1e19e8b550aee060400b86cf07352e1625d84de97070f7c1ee85a0970326d43ca4b0f8da21512586c5c90d392b7e19e833b08c12a860c286d115412986194832b0e2d289e513848105aa11f42724a2788fe11ec27248d38da2234c1cd49cb866a0fa4366839892ef018c060431386260c6c4b74973867a289a4b7ca3d013a25ae0be839692cf14ec36888ef91de258e19d839e92bf05bc0b2851f0271252e34d84e492430c941a74909864a0d32477c6d108c2234c19e839e91a7061c23048b592f60a8c152800f1123005c42048878d360cec441c41d09c921b615082a30fee0272040c0310101216e4a782a5001e253c15182a5002e2092427c6a71619212628c8ade908b024c53048438d522e0200dc899003520ee450883a906721a4419483190f220c2412c88110492106448896290432254410481f913a207a40ec86d1039205e4528816901b21c440647ff90ea1ffa233c88d08cd1eb601d87ac883f012c20f483f85f22c3a41ec049139510f6249843c887f124c21f47f7911a1fda21dc48b082e10ea233c88708cd006600c8466801f003c2334017802e119a00dc96b003520ee4b9801a906722d400d48319242006a412c94b003520864b3801a903f25bc00d481d91a6006a40bc97700352036477801a8fff242400d47f792be006a3d6c88300351186230801a883f107c00d44218842006a22bc4570035107620e801a8847108c00d471f8f5a1c7a3d3c7ad0f4d1e0e3d687828ee71eb43b9475b8f5a1d6a044c7ff0111001e3ff80068edf210c3b7474390861d0a3e1c8430f851f5642487d48e2b212438a47bb909220920dcc7bb0371032e3dd80ca8eff1eec3bf47cb908a1f2a39ec84f0e791cde4278736842b213c10a47a1909e1e82399c80d0e65009e40680268fe320343f847cf901a1f3a39dc8330e7502c641980b08feb20cc41847cd9066205a3b4c8330f99186e42d861a8a67216c299472790b61c9a347c83d0d1d1d8e41f868e8e7f2104347473d90761a3a30dc81d0c351cee410861a8e6f207c30d45338fea14ca399c7f70a6508563b4821483731d8c0dc40cb8e7e032a393c73d019502c639d80b081131cdc044471d8e660222013c727004d001e38e80068e3f1c7c0034b0f8dfa18743324b0d884e2c3a525c461149520a6185882894a70dd45294adf8c162b7a583c03f160d2b763058adc93b3003c4ec4a7b866a29ea20dc41b16192bb62898aec9513125c5444a61813229825c0c50b17052cce19a8366935f1a9c4d74aaf8c762aba538c33514e1297619a8a5c94fb0cb453e4a3586de28d2104c37f041109560208254823f00fc08f42578082095a32cc48f0cb1165624685948b2712342c9442b882a10aa02fc03d00bd10ee021843a824700fc0914121807e0482254c3e9170110d620e843480d701140354069808a01a2037c04500dd124624884a8826f011c09b4139808e04e209ac0470269272e17789ca84d701241354663892e198a134c04904d109b6024826c8b4312542d044c38842130a330c4970cc1199624b86648ccf125c333459f892a167a2d1c4950b4510f620f843c887f107c21f406d808a01b2179c2f316652a0e24a8a8293e7011c4f94b83895a046c278439d873a0222545c00715161d025c0c6cd0e011cd6378867306021bbc33981b7061a0f5639a83d48e2b1c540034b7f80c60a3a5bec24f04f12dee33886790c960c3450b4b798b061c023cfc85b0f3d28e605e8a3896ef067c06781a296eb04c41b34b7388ee030241cc85b10712dc6151839896df1b3c1cc4b6d871a0b3a5b5c13306cd120623f848105a92da6023804906d92d9e097850086c724dc04e8335008e01241b14937927624da5b2c33516c71b3c152839896c30edc1d588cc908f16442c78a168e5f1cbc0444765811207b4397c72f108e1d925afc23d0bbd0fde047808d07ed2d76127864f0bd920a6180830d0f570f5c39ac7ab01110e764148734872f0e7434a839696b718a436e4b5988fe)) (q (ReplayFast.packedGroup 6 0x9ea622c98b0032003c00b883a9887160c379489192f622420edc05703b6053a620c3050616241261fc3d307a21cc261ec225167d2f7e33c8bdf094a1cc22afcc2f099a1c6c2af464d8e2a1c5c398864d0fad30ee2a485b2987300fc01e814c8f4b1084211869c800f001c3d24c37891212342da47f9893a153c2d8471b899a11bc267455f8e361fe42af4c35883210542674c33923230c631f86e4985f12bc29884cc8a6712bc2a485870a6530b625684b118572a2c091472f835606b437941ef8e5e07ba614c48f091a1bba609c6bf0b1a304a5efc6790ce612745ef4c278d7e0f34612c6530de129ce53985dc82ff23cc0bf4c238b6e110c2694c218c8e17ea42cc58d13a105fe0078019002e2032058c0b110b205fa60bc1df0aa6127c5f14c0d97f219da39fc60d179105fe4a2817f135a1c1c165417f928a05fc165c3a312b105fe4a283271186265c078892f1142262c1b9870d134a05fc17e830506020c3448b873f068e0ea4112841311c20f841f1807705b20b3c0d1819f0c720b2a39fc5150d7e0c9c078898912e2227c3c3878f0f2227fc3a887cf0e521cfc02e8ac3155a075c4e8855715f70eec209417f8e1a26944978373128a1afc19388c3132e03c4450898b02fe30341d38347122e08945f889a90c0e193c34f8c2117de1bbc1dd8c1715f5308643087f5093e19da60bc8a10b0616244cf8b6b026610fc34d8502981b145435f832701e226244b8889f0f0e1e3c3c6879113fe1d443e787290e4a1fd45e2873f00ba182c5618aad04f6303460b87c5087505fe4cb88c3125e0dcc4a2832701e222844c5862918420e9c1a383a9122e089447086410c7205fc20983e107c601dc16781a3033e0b2e15780cf001a04220bfc2cb15f2068c0cf80cf02fe003c0844c218f1a1fd460fc60b16751cfe60c86bf095a1a845f98589099a1cfc37783cf079a153c30c8a16983b193c34f86ee983716d433786f4983312bc2a484cc982f075c39c82e30ca6305633b85af0de9304e1e786f2982328143394be58d8618dc372485990b22f9449e4891801e22425f2c70b0746254242cc0b110b22f92607c10f06d908b64a7822c975f003c5d74c05807e00f40a54b7784562cfa42cc70b180a2efc48e89330d7e2164182890516ee1aac5d585150e1622045df87030e12183431f8957087e0174327869f0dca1a4c3628bfb12a6162421c87818f021bba5fdcbfb09fd2dde3858859060a2ddc4824859977e1afc5d585150e1603c442c86ad0c0618344ab805d093e193c33b882b106e27fc3bf872b0aae09ec0a58b43877609145a14ba1886e191c2fc48598e1621645bbcbab0a2a1c2c5bb8ba1119d30363c687f50f0e27fc303864f0d3e19dc2d786ee96ef253c31f86e50d221b0c36285d70bb200dc11c8825002e01fc5bb4c058e061c241d18941180a251a605c7af13fe1bd2602c1e906163014301860d1286193c5e04c0581e2301452c4c098b1a048a603c3c707921c72602c63f0dca1a442ec82251091300e35f83bf14c530060f481dd11b92ffe4928019001e005c4184bc3861607a45e14bfd8fd21d225e0c49f0cee20dc41788350e562f025fdc1330b4213ea5f1cbe30ced2fe6405883497ef1454075855309992fd617a826a97e71afc5314bf18b8e18342ec4bef8d7e155a5f6c5f90bfa0bdc3324be597ca22ba5f5c6ef13d213ba5f4c5490a9e114a5f3c6290c8e19ca5f2c70b074622c25f1c835101616da5f0c05b17b52f7e32587d49793171c3b487f50cf219dc31486470bae17e421284370889298e3508a628aaf1a7c32786f081632f2405889971186155c4a24bd7887a17f23d0c11b095a14543c3878f0fd21d4439487a0976b1f2c4174b81848a09e256ac0f1068e1e34392805d154603c41a3878f0f1a1d443e787250a2a2f1402e860b158609e455681d7049627423d0c84315aa13322abc9590e0e1c344d289ad131225c444f87a1074e155a3d0c51507961afc351832d15520d344d4824500ba171c30685fb0bfa191c21b86f10f032ab43acc7cb10bd155e078832d07961afc5e985150d461e543cd89bf0f2e26d43d089bb0ea2155c42f8347178a1bcc3788227045e16342c3864b17ae05d42d58ba681632f24058870b12650e260078bb4853b2e041a3417581120e743c08759053a05d41c44bdb8b0e163450b4bc580ae079c0a74b3f80ba2f122abc55303be2f4c28a86a30e921f744018b3f0aae16cc2db87970b0e217c378864b0b1a129450b4bd7829e052402b8b0681632f245e78bd701611c9e25881130e4d2f16305827c967f14542d281df167d2ede0078bc490b30e9c48240b18e162eac0588bbf10b225425d3c4b10999216619686bf17a603c4351851500ba2e9c08b811b176e2aa44848957048a18fc30685c70bb217ec1128647068e21643784bb780ba145443f87990f2e2edc3b4885f03ce2ab4378864f13a12f5e1e58bbf8e160aee381895a845b006400b800f104902c6196870b17561c0c4a8887f12922534482851512b60c1435186bf17a608b45db8aff155229f41a68113048e0174305849f17ae2efc39287f5016209f415d8678977f127c28a88090e9e21842db8ac30de215242a780ef0c9626e25dbc7990f361da43a88bbe845b0cb435f8bd30d460c144a6894910fe075c0f3873917b62bfc5548a7d176e) (ReplayFast.packedGroup 6 0x1a3c26381489a63170c3e387cb138620bc2f48677048a0bf418382911a5f08f44814d27927224d443d8d21093e16342c489431a4e1ed469489d1088a1f2c41786770ce20c2c183862911d234b64818d2b847a2fc2694c3c706061002693c7690fea111433b830313a1348624f858d0b12193c329864b13a22f6c2a784270b6e330c2224d15893e07a41878059177619dc32786ed1927250c2008bc90f692eee41b882f106a1cac3e5880b1776053a1ffc6b107fe3036306894287ff1c0c4a3870b1266348468a891b0e121ac4684894110fa178421f83ff0b062d4c6578501127a04bc4578cc71a350ffe43e85e1087e1a7c327849f078e0f24301887b126a24e41ff86ef0d761af46068683142e184c474830b19ee33ec41a8439101624fc2da87f903d2324a606c1eb061e30342da43ff90c6218440587f50b6a0ffc33b4d218d62348468d4d25896e137a691c64f0aae1bd435d8bda9a43345448d87030e121c2c49986b10c0634244a3894110fa0c2c3068943087e193c34f8d0d19ee20ac41b89ff0f721bd4679858316ce22ba68fc6bd142d3456358860d0e06251c4a1870b12660f1435187090d62180c684887d087e343468a864f0d46206c40a879d10be155c37a86870b060d3c68ec10f0a01345668a864f0d46180c2f4824f1a37184c4744d15878a1a0c2ab886510c2184c3ce87cd150e23a2686c9470c9e250449f8b53151a10e443188610fe21f342778d0b8d12179a684c7090e1624cc3818947128214143588d091a2a342c48d8d1b1286193c6868513127a1c0c4a386a3141232bc08785830dea21943ce89209a37141468cc60d0d61345e2e6869c9a2703fc1d788cc9a1f0404271802f02d5342e38487030a0a1ac468489411a26342c28c85131a1e22bc49e85f3025e12dc1b484fd06720cdc0e6841f0b4204042b284e09a2b251c4a083bb078a246c6858d1390fa10fc6874d118d7a1bba687c5050a32144c649c8af192624f2686c87d087d342e28285190a2622bc49e812f192617cc1b54d099282143449f4bc7894a2f1a683c11b1a0b143c57f868d09e1340e278868514c534062fe821718fd33fe01b843499fb10e42f34cfb99e219da67cc4011382248267bc49f0c1619da67ac9bb0999179624f805d0cee2f2413d8aad0bca250a679c1e90801336e24f867919b620da678c8110bcd33be3278a22821b179c40c88150fe2217c27786851905041e083800b021933b61928ce919d7091465c4007800e0ee2674c3510f26052a673c93d19cb14a44574ce38aa612b426684ef13761faa670c22504562fc431f890299bf0c1459f4cdd875a240a66dc77f167d33660f4830b00ba127c305814f0e9e1d4c3fa87b3100e19dc20086ed0b69335e303824f0c9e0d4464b85e899ab26bc5834cd3896e1a72668c291052a02e40344cb59276159465a4c8d88723232667c6910bad333623c85de99972aa44e0840099931fc440c4cc78c0e0c2c0f48bc10c9e1c0c4a34cc593d6155a573c51915cd330e3b4880899830c2c59f4cbf847232f61208462997724ec31b863d071132e62e385fc996f1a6c2704cb58aea0e22659c7f50f6932c61d58932995f14744f04ca185de3282528c0ed14a2053c3a589b513760d1c0128ab894a300840118a50995b32ac41d8b7186762dc2655c33d03020e6a652c1e9194a32a620087b71016329e24f85b4994b0b741878b0699472bfc63e884299430874156459d8da20fb42ce8700993f0c941e2834e9937326c3868c9d875e256252ac33514a929465288346993726942a981df0a2a03ac30988fd15c6203c3958ac29933093c55485ed192f1f343cc4c958d0e1bc254ac37107c60d941b382671529324e0978a0899230cdc19c841c991f046408a8718865f0cbc1988714991b1a9c3048c8d0d161a245548c7d09dd3236353824f0bd6206c40c879d0fe22aa434684ee8fdb14543f6884299171bbc644ca050ce1321e43e86ab0e0e1c344a389410d6a14542a8805d093e18344a1843f0c9e1a7c511858316a6140427d810f095603c456c8b0a990b1d4c4034c838d4216243774ba18d421fa44ff84ef17421bba640c51309a630642138a1698ff17f42fc82f704d12b6656c814a98fb1fc43cd4c7b940a19da511ca230b6131d638689a29457142c51546198c1617845f886290c3131a628a855118d21b723efc517082e106420a87df1571315e3b487e29697142c5a54bbd8a2a12940f38a1a8c33145c02e8551093e31d436e84271096215c428885310aa1cac3e587f510162ef455686790ce216c462b81d70602274439884ad0d5216143ea8619107131e62a884ad0d42162458584f1027a16ca63bc3cb065a2fcc4f58afe90b3127c30586dd10a2214c42a87cb0fea202c55686790ce216c4180830d0c9e216263ac551093e31ce36e844d18e31f2c4284c6f8a2a2c2a636c32d07962aa44f58bee98d70ed44814c6990a21f842694c678636274a632c4b1099d318e21d844a86670ccc258873c98c306a40a54c5f8d1217aa1a5c34b04f530963ea8c3f184a285a62ec3cb0de1316e2098b6b15f1156e2ad8c598c5e1b7262bc30d015a19e262ac489091a16c2629c419082a132a628c489091e19c2562c6290db62b142ee4c4f921621cc4838a16989b01640a74c4b869a2ea41a74c4980fa00e2623c27d041e))) (q (q (ReplayFast.packedGroup 6 0x22bc1c088e90616182c064810f02a233e449081e30f3223343fa8cf70c9e250c533893d0a262f22064c01f14a222bc1c088e90c161c2c499830b1a42246c1928703128e0f1435187090d5a33fc357894110fa0324289893d096e282427e843f0b06296c68186470bf609141a687990e4a338413b40c9803e2944457838111d2182c385893306161c0c4a38cdd1a42246c1e287090d5a33fc4a0849f0d5e324c0ec81e303d6233406487990fea33dc3278bc9128503260e888af064a251c35184e9128221f443d89391212248455482450496250c38e87430242030c06280c91462340c32385fb0d2e173c27e8423150601f407e81989463160c2d584fd0d2e12dc2fd893d0c8e13345188cf69927182c1858325128e0f144a0849f1996324a528cd2112360c9438189470e1624cc1e286a30e12007c3568cff1282127c3578935127204ec0f485190706344c52c8ce5127a349c50c810f09fe1404255858314a216d4401880f137e1e444848347041e329250cca191241349e43e8d269a6313fc27d81cb1a5b033409a4ce58e1624cc3848703003e348452c813b07061ab467f86af10fa3394693cd15087d344e384870b12661c0c00f86ad19fe1abc6894d218e121c2c4998703003e1ab467f86af128e25041bb837911d222bc28c8cd91a27038407880e9127a299c4664cff9282127c4a3893f16a6143467f88e90616182c689891b06f222bc0f4805d0b6a347e3fc88069a2725044a3849f127e2d4c2868cff11d2182c18586a110fa10f443d893512720f146638d0d0f2e250c48482450bfe34263238d038dea281467b4cff8d420e041bb88af123607a408d83c50b6a2484673c79d101d339625b84ff195e072c2d081350aca03342704cb58aae1a0c2f3466f8cde2f1c35d86f094b7007c357870b1266173465a8d1314b5331e3d98807105e217c20086f514c607640f586530c961af450b8bdf178e11cc2d84cbb8f361e5c3f8885f1a051fe63bc8753029e1a3e1a2827c8cdb140427f8b210d3607345b545338b8e116c31b83ff97e2036e67f85d6803f1c0c4a3870b12661c244a08d09003e32ec1ff80db079216340ec8ca71006203c4ff87b90dea19b420043ff803e0ffc3558d090e121c2c4998703128e250424e853316a6149428e88af127a07a4302860b0a9e250c47485b70b8e34544078cc712061ee418384008a671c244a0849d07fe342438589330a661fe42da893d03d23392299c01f07fe1aac38589330e06251c43e8803137e27fc299893d0a3a10f4302860b128623a42e3868f0bf914ce40189ff003e0ffc3558d090e121c2c4998703128e2504673893f095a14ca673c6050c1614cc4a188e90cfe1a142e38cc70de532ee00f83ff0d563424384870b12661c0c4a389410a5e161c24f8ce71006201468f89bb127e147449e86050a9212bc4a184cb0b8e32ec21285d699cf16d42d881e90a92339a68fc4b30d42161c35e87e913fe13c46418a63021e193c1dd83c51286246c5d081738d320d9a06dc01f07fe1aac68487090e1624cc381894712821b5424f86050c16250c47485c701b61aec32581731a2a240c1838675105627fc641893f0a4a331c45781e90f85345631f8d2a8f871004659867482e718a43168d2c81b7250c2e38941093e251c43d893512721f5c38987d50f86208c0b98b530b12149428e843b115e24f40f48cc709922f6c32983031a52036c3da44c983d2127c187805908021ecc3db87530f96202c0a784c9088d331e1dd83c51236098c1b5821189f217f20b9c5c710fa21ec49c81730e6207ac18785b51006203c4df89ff0f721a3c20085fd07760f1421e891b09f20daa0b9c3c70ca60c0c37a886101b71fd433a83ad0c69007e1ff86ab1a121c2438589330e06251c4a0887b126a24e406d821103b207a40f181eb115e1494294893f127a127c256853318f61c74398872d0eaa007c0b987d498f70f1c329830318f61bd2299c54f084e1fe4263ca0b099505ce35086bd0a9216c440187e90a661bdc0638172803f12b424f86bb0c96320c42e886310c226ec3e787f50cee131c185844d099e007c02f4211893e08424f7c6bb1a3d08462da8803101e20244df89ff0efe1fd410886470c9e250c4f782450d1e23a418582770cf22eee112862917e11dbe25684ee8d1f0914131891b0d460f14540834c842316d440487f5100e1f2c33b82fd06160c1c47489030d1e013433b830b11d20844226468f847a0a62263c677061623a4108c425098d036e1ff86ab1a121c2438589330e06251c4a0887b126a24e42c18b530a4a1474457893d03d2127c68a8d210422109434789430b8e175c2ed862919761b8c36f8671097a15145dd869d00ba036c10d88e9047e2892347c427084a24e449a887b0e12250438189470e1624cc0f48d151a42127c34f8cc711d2131c41588371776270c3dc84411a52179c2e18bda898f19dc33883070c522d7c4814211927224d443d870912821c0c4a38d0907fe2d4c28e893d0e1624cc29288af03d21aac68a8d21093e161c2c68d27198e23a410887690fea113433b804d098d0846474869f093e07a443d893512721ed440488611a5216dc38e87310a9e1dbc3ea8d230d76170c1dd83c5123634c4226804d042217a44e1882b0cee131e17e83071a5e0a62108c74f048a09541b58211021e) (ReplayFast.packedGroup 6 0x14342f2891b0d5213a400f8945128e2d4c35a849f19dd2c8e59184f48eb31d6452dc70d12811d6628484ad087218242f2891b0d5213a400f89450b4a15443ac84cb084e296a606c5050a562504294893d095a007c4a286090bca246c35484390aa21d64265842709d2296e52d87ef09de1c1c5a94a5b928210e430485e51236093c354887b126a24e43b487cd0bd617b42e18439093e2ab4328805b0f02213e68985b08f03162c2c28a168eb312b44a084390bca246c354887b126a24e43ee87e30fd2270c3b484f31656047424f884f088919ae3e687e28bcb007c4a285e512821c3466e458f8966163c350864f08722faa2f2c66b0bca1d644578c0d0f0203c449e49cd89aa324434e478199ca24cc4e688e90c161d64457805d093e13142f28939126a34343eb87bd181a1e041228a5b01da0d1413c877d0f9e10ac2264d0d99ca24cc38389470c9634344e688e89a5710942724a678c0e194433b45e58b4a17942748759115e296c00f89450aaa18bc24e8d2b10aa202c2d885b716a607a45334d2b803e251436e86b51a8119ae00f89450a9617942c286b90f0209143ac88af14b6127c2d88803101e20144ff877f138e1b741d889331a561c1c4e6894711d2320c02e866b04f5303660688e9003e251466e89cd8bca1e0413189430d4a0ddc2d284e90eb222bc52d801f128a1c1c4a38b530d6a193c377886310c2202c3fa8d3b139a18a431888cd1a6a240a643c6b50c9e1bba606c01f128a35042d285e509d21d64457801f128a303449983731a8e24f4643852d0d61351e49c89351a1a192c3eb87bd0f0209143ac88af14b621ec262805d093e182c6a2874f0e4a1da413c844d004a10aa6a2cbc5029e075c6704d0d8bca1624350801f128a1ad452d86ef10c6202c24f860b0b621b6c6454ce18ca6192c50b4c0d803e1b9c2d283f90e1d1e06670878093eb12b40788b0a8f0334344fa88e90bca1d644578a5b19ca24cc02e8c0d0e0e251c35084e908721e02686c9f511d217942748759115e296c00f894510fa10f402e8d0d0d3217f44a186a5087233743c0c5a5003e2514383894716a61ad432787809a1b27d447485a50bca13a452d801f128a0d941dd83b112661c1c1f089470d42182c68689430bfa17fc2e686649a8700ac019829498f300bc01b829493eb0ddc30985a50bca13a43ac88af14b6007c4a2887d19ca24cc383894716a627d442e886313761fc44058c79139a24f4466849f194e16c40e885471a861a6419c833713b228926a1ca1506d203ec06a819c9a83251c69fc70719b927d6350801f128a1ad45948c830776191c327836512861a644fa4d3d8c2608f41484d3b893e181453a49cd83be273269cc6110bfd1f4e37e82f907e517963e985e5127934de62b844c8fa724fc672893306e614743588613127e3394499870d12821c1c4a383730a3a1ac424f8603096e007c4a286b50eb222bc52d887d11d201743068943087e193c34f89e117f6160c29a86ef09be218c21287cf0899179600f894519ca24cc38689410aa21c1c4a386b506e61d644578a5b10f624d449c849f0fa617942ad86dd0c5218ac318866b12062d840788d3511d20c341808bdb144616c433f8cf599ea20122f2c759115e3394499870d1282007c4a28707128e1ad43e982fd093e15441b98a5b109621542f289ff101623a42db861303a2104c1dd85571286098c148823d18d51f4e49f8ce512661c344a0849f003e25142a88707128e1ad43ac88af14b634dc36e88530bca1fd447486790cea184c3e94d3799ca24cc3868941093e007c4a285510e0e251c1b98759115e21ec49a89390c5218ac318890316c203c46958d3511d2321c02e8d37044a2cfc3c487770ef2079c0eb89bb105e320432986769a6f0dcc49d887d17e2176463389430d320f8c3278c5b03a22f0269ac613062e08f414c8c670bbe00bc0344d2b803e251431889030c52182c30288e91a56250a3e9c6050c8e250c2e387d28bcb1c344a0801f128a21544058bbd10a21f2c42b877f10a6154438389470d6a21ec49a8939190e127c305805d0b62113442c84270c5617941808bda8bcb1fd430585e48eb31d64699c70d19ca24ca5d0c05b0946349c5da86768eb3296c00f894512821d6429286ab0a5224fc49e8551095a33944998707128e2d4c35a86a1093e16c451188030c9e250c2e38ba099f7181421c865119f50316062811e9a4f181421c844a9a4304bc56b85010d361bfc1b3475986f21ac43ac8c0c909b1b7442685b08eb30de43588941003e25141d889330e0e251c35a87589a271c8c2774cff8a8e156427080ff1199296e52d8ce5803e0ec44a24a5b92661c344a08ce5115e3384282850d127e04bc358860d14b5339600f8945076224cc38685191281338600f894506e633761d88932994b1e343928cc09547017419286a7049e2a8c674822f1927089c5834a678e0e24ca3acc5a50e0e1d644a3869f0c9e043c097893f16a610e42868c8313d213d23acc01f128a1d640fe8b608eb3178452d893f0c061aac21c8373003e25140b6870d0e0e01344a089470a1a127c32786b508961d646414a5b8a4a0dcc49d887d0e1a1c1c21f866c94a30cdc132836c946310d431e847901931b9434885d8803f1c0c4a3870b1266348448d83c50d461c2400f86ad19fe250424f86af14a2)) (q (ReplayFast.packedGroup 6 0x27c60578d1311d1178e28e86b10e0e184421f8d4a8a970df466e41d38bca246c19285e512361aa43ac81170bc61d242a58aff0f361fc44f8814b029a03840eb81d3035a25044668ca309e224f42558a1093e314443ac454b8bca152c48d45e38bca246c3ac89bf15fe152e1e183d31a9e24ca057c0af128618342f2891b0eb2152c08d86a909d202bc4a18ce5126621f443d893512721c344a0850f087a017467680ed01c627c42c5860b0bc61e643cd87250ea205340f38719068a09e238cc24b048e1c622f1c5e512361d642a5811b0d52178c52d835093e31d642f2891b0a961aa408d80af128613a443e89f1127a10f467289330e1a2504287805d19da03842f18a5b06a21e643cd87690fe2202c27884ab093e182c2d8844d0a8e34aa52dc0af1286152c274887d087a33aa4f8c5e512361d642a5811b0d5213a4057894310fa142c078843d00ba33b242cc273029518660e581348a9727c43568ce51266296c3ac805d19ca24cc49f85e5123604ec00f894510f624d449c85a50a32186425b851d0e0e251c6a5860b093e1ad43518437155a1f1c3e887cb13fe1cac403882f0a9621642d885b70c5e18ac2c6858703ce30922a5c5470db6152c2aa84e10ce203846a24619927a1d6428c805d0bc602bc4a185e51236007c4a2887b126a24e4305849f15aa08942e385db0c3210943428d37157127c649f85e3015e250c67289330eb2179448d801f128a21ec49a89390e1a25044f8851d127a1c1c4a386b50c32089456a49f1815e34644a146f9844a176a101c9bf13860d442f5810f086e13fa057c5e512361d641278609192e24fc02e86a7003e251443d8935127202bc10185050a3a148449e8941093e178c56a80f1044e08bc67486f9177a335458389c3060220ac53346f99006203c4e1872b178a33522f1c5e5064a246a101c5e512361d641278609192e24fc02e85e110fa10fc10187750fba09ec13c830d06021be419285e28df3043c27f84ab044e354a2f1c5e5123602bc3538ce51266335c6a74203815e179448d824f0c121a9c6728933138635442f440af815e179448d8759049e182464b893f00ba178443e843f0d4e3394499868b0d06178c649820304f61dd44df89ff06a2043c28085830e0e355a101c93910f6179448d87590bc221f421f805d0c12093c64b893f0d161a0c05785e3192627c44dd85c50d121704353813b12760c341808d5306a21e5c42f86f91aaa24f425b89e11a62160c0e584e3026a10b406b869d0406355e37789469aab179448d868b049e1d6435383510f2e217c2e2868300ba3394499887b126a24e428b870719d2251c6a48c3f0aad1be62f2891b0d16093c3ac86a70bc221f421f8609192e24fc34485c5192624e443d805d0d0602bc2f189f113760c341808d5306a21e5c42f8ce5126624d45048501127a160c28b870719d2251c6a48c3f0df1354e3ac85e5123624d449c810f160e282449e851701de10a426749f1849e1a9c3ca877710ba0d44554827b021e045c41489f10a01324e2e2868b0bca246c3ac824f0c12325c49f805d0d4e007c4a289351272141428e8521127a250424f8c930f2a1ddc3e4880506a22aa413d8279089a2ef416f8025160d324e00f89450d121d644dd8c92815f179448d824f0c121a9c6728933015e17b46a8c64f1a9f1c1c4a34c9381e231ba057c5e512360c9430487590bca246c02e824f10361dfc13c827b10321f3c3ce8c97127e178443e843f0d4e0d44554810f015e141428b8a09127902be16f85e512361d6402e8935127211242258025015e324a64bc6a70236144421c8d4f09e61a343448351192e17aa6a7c6a70fe61fbc3ce87cd06a21a2c2f54d058a2a15442d94353849e0d4c2ab4b53803e251435a86e70bca246c3ac811b0d5213a44a08b5314c62194431879d0fe234126a6c72b10c928863798a210b65352e25b851d195e282469881cb09c227ae29a85a086a727ac1a94c1198221bc250ec27b143a0d4a6a4c0e501de1c526a3c679176b2ed4226434b8e561dfc1a5814c9a83155c3278c109a7f1fd43394bd18d4617f42fc82450c8e2f444844c0d81fe139a3acc8af0eb223a400f89451a7e0e046068d138c261ac2606c3810bca007c4a285050a4a14ac294893f128224f42a884ad181a132c3098425076224cc1da8b61120607f418b823d171a34f42ed82f50b8e172c1364c0d8a5224f400f89450a5625042a889471a26179448d86a30d6a1f743f089ff10a2201c37786dd0cd23032689c5250a562d4a686c6110d6133be0fe80ff02d130364a0801f128a1414292852916a624f42a885b08eb322bc00f89450eb20dfc66e4be797e22f9c2fd4be19376132a3acc8af003e25143ac893f0a4a34cc4a08c0d0d62180c2f2891b10f624d449c860d12861a9c127849f19ca24cc38389470d6a193c67f862b0c5e33bc67b882b106e26fc4ff877f12121bbc13d83d117c133fe35a86dd140e29d2677c301061a0bf400f89450d6a179448d887b126a24e4315862f17b61bbc5b0886503fa1e7420983bb121130362a8893d096e33fa3acc75912861794137887d09d210f430685c71a3217f463f8529001a085c5cd4759803e251466e84390bca246c35484e9003e25146068759127a1c344a0850d0e0e251c5a986b519de33fc255864f17d533be38687071282) (ReplayFast.packedGroup 6 0x2dea268c4d11901157e246855e9783182c5e0464d891e193256ac32515a934d61be8d349743182c5d04c178a2e305a250c519094133862478ce0978f12245e34781891a1e0238cc0410e31341e3548d0693631a9c4d84cfb8d4a33ea66bc6a319ad323e01f8c8e99331a9c64c4847891a211a5f5c6a117d52f6e2468bda9a171a9468544238d2e108a18ec36f0639163e35e858e985b00fc6164b9790de2e5a5c5c33b171528de6b28a3698d70ddc6354baf8c1e2eba18ac36f0629299e1808a6693eb14544fa472786621c9a443c33d110d234e36888d296ff0c645bf4d0d86ee34323e9c3770fa5369e1d88cb093a3010c4e84845811a21125dbc90d176d0e2649d838894ef1b3c53b408188fa020221fc04b087d36960d1819d00fa060440b4d93931e003c6c94da387620eb461989ac9b4308741354d9f8efe09da6cec065153e366e14c82e904d92f865f087c8894312840f3844b179605322a5c54b02713666152839e9b2f127c302844495632ac40a44d95849e182464b4d93931e006400b88169b231ecc2004d8f80ea002c01b802d057e0b1c1cd80c1090a06540c44d33839a14f42d04ca38b12328a67cc3c519f1234e0c3833d002a002c23288d31a660e7a685c7e91386342c2794d8d84c636026c5c63f05b136261ec833506c9322664486f496ff08ec5bf4d818c1e32e2697cc9113c928d602388811b0234ba50ac4091ac11f962e086890fca176a4fcc9f910050c5651a825f062a3624016829081b317f42ff869901b227366b28a1487ff171c2fc8bed08b618741ff443d8b8e14b421e85f917da188430e85d7086627326c4c08f00d228d26c3c4250c5231a26c2c33504be0f941b2442389be138401a80cd084534de69b84ca9b071a6c27d4d8188120daa6bfc6130bc535f6034808f04d935ee314863117e208f44804d798c0a193c0864d77801a00ac6a180350532176c17485c704d9287e01a8a1e9aeb173c12e85fa9ae712fc098850298d731ac3584d7183020682391c72309e935be1b481c906c935b635a86ee9ad709b40068d6980d2295a3b1c4f30fe21d8a6b3c04700920daa678ccf10ce1356e54c84331ab617242bb8567001d3596023804906d1358e1488295063d3586148802d052d357e11e89049abb0c64031823b05312ad619b8ab49ab72a64081869709c9317e62f84f296272044339496f855a26da09bc0d5026d0c7619a83d906ce0d9412f825b1aa20c5c18e809d12de070c58982ac940f281c36e46578d3e0f1c32b86f09ab318a433a4d57847e0a6267ac1e30aa633d26aac5070aa2162435a8851100e217c36e85b10cd2320a6a9c9170e0624626a8c3f70825353e4a8870b132d35165d589a49a670bc41564d2f808a012414b4d2b8b1a1bca67accf50b65346e31f85de89a3106420a84d09a0b07a45774137838604da676c0ed00a6053a675c33704ca0da2672c06b02d92f5e0b4802b02d928be19b841e852b0a4405c82948fa7098c30887d3145e0d941b58699008e2f5a66ec0f301d222ea517c611145e098c17c8ae1193b17f45b0c04b08792b861318c92945f098c3088d39145e10f2548c3b71939036619c836505f21bf41b480d919262a4433247d384c61f4c53fc33915c11f4e30886b118d6098c5b08295052e29fc1318c930bfa13e41b4836b066e0cd4204841f0fa608ec046831e99271a642e683650dfa1992635c2630c2234e42fd84f90d320da25d7c5c7047e08dc20f85fc96c318443588263169201145b084f906d20dac34c83370bf6107c41f86fd05f200b4031802905220f8c332831f0c460b5a5b0c04504c618445a48d390bfa1a4434c85cf06d20d943d281c905f2018c04e48d791ae2eba263c4c70b612d4e40a885f10321fc435084ef0d0a1bba086c4390d4214342c4810d0d061a245f54a9b83762a6a577c05d0a32053a53bc6c70da2311252dc2f105ea088a241c48315dd0cfe00c833e942313040678544867f005c0078467067e1e9242cc85906a127c658486dc926b151c2db487d893e16c243dc64f0bd11d661bd831d062a0f8c04e812b06d51796097851f1411152e0b781bd02d50fde10081f301390a7605380a90cf1074e011842a815f02a405285b4803f02bc474801f128a152c0e986ab13e1074e0e9804d015e23a41fb829d1a5d0fde00f8945015e23a41d8893307ee0a622f1c51d0d6112ce25b851d09c1074e00f894519ba007c4a280af11d2074c1fbc31718d50a7600f83b51289074e6a7887d0bca1d6409d80af11d21c341be829d127a178c49f81d31236046c35489411422007c4a2887b126a24e435a858916a60eec1e8841303a205343a487530fd227fc40384f1190616d4259864b178d0a763868941142202bc474837d0eb2007c4a2893b10fa21ec49a89390aa21c1c4a386b5053a104c0e880f1029e2d843a5875303e608044e38807013a1b742ad8d05177a0b6c3158bda853b179448d8707128e1a8c05788e906fa1d6409d893b10fa0eec2058a5b07ee29dc04e81c519aa09146498299044a0c94078829d1211324e3ac813b003e2514034802b005206645b04a778bca1c1c1fb8a5b081602bc474837d0eb204ec17a8a7719260a4266ac291052e324e016806894b702bc68d4a11942202bc474837d0eb204ec2f2887d0b4a1454287893d0bc624fa508cd331281)))) (q (q (q (ReplayFast.packedGroup 6 0x1c3438389a5135a193c30289cf05fa0bfc12c83bb147a102c03c82fb139a1bc44158683138617a412282370c260a5217dc8610fea127c53a4079801a005453b839100f2067c0cc857708ea2d0408442598676004c6a88259054e0e6417d86cf0cc1273e532898b0676004c11b86130bb61764386847b0c8a2694232861f17060eec51e809f139d29963148a03846e280a4e7c64f0d4e25c44c4889f001a19cc608882b0d06270c4ff85e7135e2a346918437133e11a465782370c2610d42ed49cd9316296c48b833b00260bf4184870d134a27345328d50939b25c44c4889f07760f7c4d68a75093a348a176c5cf139e09743088b490bf60bb44e683770cba245c1d689588cbb173c19d86c70d3a1c0c363833b0cb9273617685cf04ba18442fe85fb16920cec00a8c9d0d8e1ac434e8dd309ee1c0c4e6865d95121972705c5e316c137c62908b60993b0bb44ac89cf12c70eb448b42ed86fa173c12e86110bfa17ec19d87070d62374c4b184f70d3a1b3c6f882ed011e33524b1c5cf04ba327232ec5cf06761a4c37285370af6006415589630c4e19741cc817d07e938260d98148944f27fc4df8b57144e24c256dc05d0a2e09ec56d814a9c0f0ec44a84e0589220302701c49f0ce1380642e86f09bf712042be4def81e2154428a86dd10ae21443c887e1146529ae382857c94b7004c0068a6b0546296c6f74df986e636226f8c6cf0d9a1992629cb350de50bb61768664982b0de45554b8b98a6039c38a4b2d8f6620bc60a8400951703d40738a8b0189296e009800d14d601fc52d8b8a939f097459644858aee1212424c013001a29ac151833b1092149c4e786930732296c6f7c2391bae0b5a6f1c3b111f9377e1d889a8944f1ad42ab48499bde0cec1518013001a29ac42480ff0a52273c3498399073e296c1ac8dd705a90d660e28a3905d6027405c816702de0d645ca4849802600345358df117162dc43488def05460e5c09b869302fa273c6fc86cd0d9e1acc6ef8dfb1092289c6f147d9847219043ec4de39be6378c1d889ac9bc7378c1e28dff876224ba6f1cde70f5e27fc5318b2f8762267a513ca511be60ec44d68de3133d21266ef8def1be22dc434886cf0d9a0a8c1cb8693139e004c0068a6b171605f46fc8dfb00fe0bf45138b2f059e03841128dfd076221226fec30b11f137ee5b089531bc218345f64df995f2289c0c886af082537c61518a5b1be208e416b4df791fe34144624df58d6a298a6f9c3b1134937c6009800d14d6375a6f7c4b70a3a273a6f3cde70801375e31c8dd69bdb26946f5c3b112a937a61928afe9bcf07a45274de58d3a2a2430084b716c1296e1518013001a29ac19d807f00ee006451e8a6d0ba2258c36781c514f60fd452d82f9059a189a6f1cd79135137864aa895b1af2255a6efc013001a29ac36385790dca190c31d80189bbb23f41d888ea9bb70ec44ab4dd9876224726ebc6410031373647c88f71b9a23ea6eac6cf0d39273e1518013001a29ac19d8dd50472172c52d8dd7085a006431c896305ae07144e74dd78b9608e426f85dd0aee18e400c4dd5802600345358b8b0aee10b426f484991fa21244614dd38a4a2d826e8c95b0e0a25526e7c05b162937366bc88fe9b9706740d080b501052e661e58b989b93168404681c100d6059a6e3c63f0d8a1b92535c1850da22b7c5354dc581e213326e1c0e5174d3706186830117b519a633486530b6e16c40f38bda9b7f1af42c386ef0cd216c26dec6c717ca1b9431e8bfe9b770f6c1cb4db980fe0b526dbc185033d36d62a884d29b6701f416c4db183ce015c0a64daf9376271c4f84dab937628ca4b1c6cf12c5318e2bb856717fd2dbe15082ce969f1b4456ec1850735187e30f8b6e943b01cc0d149bd897e2d3a211c39d0e8a048a1d0c335096e28246578bfb008e2a0c36889e50a6a0e841108422894f01740a64483845e089c38b434b8696269428b80f109060894120823915ba32b441d81d114ee06042b8807f033d120e5b283351142262c25389bd0d2229dc24185710c822bcc55982e7072a07d40cf49bd93160e6c65681850862003a253c4a70d2229dc3e0c6410bb9129e5b283351142262c53d839b195a01dc0c2800f0ae2190425384848f270d2c4d2860b0616017428b84c51312227c4b8892f0e0a26b41e286a30f8207540f281dd137a287412587390e621f143c98429049e182c02e89a918c62cfc3bf877d0fa21d44224814b023610ea3c9cba9065e052c3c9834e98c7089400e8b9c943b1a8c13d87750eee26fc4ff89bb069a1a1c3468a810de2192c2af49bd81ca03bc09e8a1c8f83182c185805d0a2e10044de87b3049e092c12387530f96053c0a680ef1a92046c58387c10946318a1a5c60b0616017428b81e917862f041dd86471b5624bc1e283bd069626b400f880f0d9a36b65bc8ca69b57182c0f4830b1782191c02e85170746007c07887f91902201c4d68ca70b0612a250ec71914392cb619d85cf046a2cb24dec9bd04f5327e3518c9e984309146104da9830a068266cc185161d331e34b85d68cdf12243374c258d4630922afcc350abd132628b84c897430c345d044a180b21282640c51919b130b620c8c2c98d71844635472781ca1c9a469c01111a51b2636686c90d960e22628c589198d1cd66148734984b30a46124b7b98a2) (ReplayFast.packedGroup 6 0x21b630683470c7e275a3fbc99b17f6012c2e3860d0dc21b8c34e85d9148a1be601b8c908dd719fc078851715b237122bfc569094f0ebc46e44518a3211421d0c4b301f6040c418841f0741125e4ce84b31329114622883451901125649789270af2232a228ccc1092a038c0f4830b0efa1de43a8880b0f6630dc20086eb0b6a129422844958d020d1c3c787511a09124e2d9846b0b69121e36386e488bf265c47085770ace311222ec5790aca15d446b4455933e12cc4cb4451879207a461c86a10d46301c3a18123094d0c1e19a836885572ae41a384250df100a601489cf0d3e1a8c5a48986805338740148e0e813718441c08a0c8123162465d4029805235e44e7408186ee1ac2014c2ab12fe00a4034c381173100a64bf8c9d139e02044c582ab092e00a40348c6b06ee261c048870913050246302864f1172253c040898b0c7e0242034c0290c5222e4249849512fe32bc4bd89cf193a253c4ae8889090e24941e280690a0a14844c181e9093e383c32786050ce232243e1882b106a1634187830313fe202c39c8d230b6e11445f4406989261254706402992fe0aac249849500520ddc3578e0c805325fc4e78c9d129e383c2f0864f0c0a01a4040898b0e12260c24f88b909261254657897b0a2a07a44e7809100520bf433b8099106a263c40589350dc9024624f81e90556026c22f890d060e02641dd898f077e2ad449d82ad066a0e62014c495092635cc155808113161c2465789cf0dce1174048845517f61aac0148d690fed00a6155823b053200a416c44558102262c155845d08aa1a4c1d1893b0dca21b4446857e80d302044c5870913060aac24f88b9193a253c0f489cf0136024449283c500d236cc355809905fa35ac66a409999661002034cc9d124a0aac040898b1172253c384898303d2273c249809b0132024424a850309f6043c09a86ab00160054034826d052e0bf467c4c9d81021c2c4c549cf8102273c4c5498f8102262c36086c7131e0efc49d4b8d8872365a3e2c71f0f890e260fe8b8c81030ec44a7838901021c344c143898762253c1d583888103383c64e82ab0762253c1be8d1309261254657897b1c1e0ec44a782ab012214943098cc50c5218c4486823d062e34d42ef808105b1331624f86050aa233fa5ccc5251a250e261c4898e91e70a0c16742ab855623ca5a4cb49124913be21c84ee96930aac47982630c222d22596c5250a011b2603e81a08713117c22e84550712125424b86c907be1c0215dc37103fa104a155c2bb124a0aac4c5870b0e06253c4c78b2d1c1d0aae70782bb124a0ec44a78707131e1ad41558a27998a2d5a155ca2710560ec44a782bb124a1c1c4c7864f0d6a093c35386071c36260c192895d11120f441e982ab06a2335c3cb85c310be30742c38bc714ea19dc176c62f1b810aae1dd894f0e0e263c70d8983057624942498495021e2e6445c82ed02360aaa5ccce1b130638441bf81fd08260bf467b4a278762253c383898f0c9e1ad415d8925049e1a9c70d8983064a124c24a89bf13fe289c1a88c83021e25fc280852505da22e215dce1d1c2e385445c8493092a32bc4bd80f10a2a38644a7870b06e6262c1d58551003e295408782bb1b5e1d2c5d142bb9c32253c385898b1c2e385445c8493092a32bc4bd83b5121a0eac00f8df9048a0dcc52a810f01e235cc137809b0c520aec5cc89871b42181c16882fd15b5386670b8e151172124c24a8caf12f638644c78e1f81e2320270cc7030e0e386270bce1712fd347e0f4830b0c16017468f8ca69c3b260c70dc7090e1a38664c583b1129d385e24a84971c2e263c38187070952369c4c54e179c32262c3848e169c330ec44a7870d1c2f260c15d8d79130d385624984950a4a2d9a708c45508ba117c46b8e11076e262a709c4830fad384622a845d08be235c38583af129d38366d984fa97f32fe465342ed924a0f4402e89250d4638341768e0f8576261a176c11b064a1414176824f12f603c46744e0d8d460c94282895d1112124c243849512fe32bc4bd80f115aa08bc11382bb130e193c1278ce9160e0c340f38bc09b9708741344db38926026424a8db2996732cc33b42bb8c1a0aea596c3c50616181c32783b116ae262c3cb870910be2cb44c14db38a0212fc09a4c11824e0da25ccc24104721fda546c2c5073d223611d8db290db223404c80910fee21b411a82d0865b0cb45cc49cd821e140a176c5291b2a22e215dc493092e2ce2155c50112fd08861bb829080f30bb403c89cd04421c2c4a742218e160aec38586c705562a3411042ab8dce1b1c19d85d105560e6433386370c4d2e0e6f08952939b01e4176822313992d062b48cd88447088c501c5cb1405088e5a089870d8e1c244c1809b01321b9c1fc822307ea2dc41d6890c844708dc249809b092a0cec006825b17060a8c1118697182232766bc897e98230ddc27d8c150d5633425c1c25b06ee0962333c2f90ccd2d061fc8b410c6e08825a0c6c7151b15ec532c63d0dc90a9e6bc89108443296c363833b001a005400c81850ad20e7c6e5821d054e088412c89e5070204224e6c079139e296c4e649cf8e06263a4e6c0790e060bea4b1c3ad12010bee1d6891880f3172c17d807912b10bee4c58a5b12c5096611b86131ac501e64c58a5b122e299417689a900260c741be892f0d4e)) (q (ReplayFast.packedGroup 6 0x84647482630c220ddc61e817f0dce04ec6528c6b15c2007c1d18a3504c629fc3878315192619942fe821109f20cdc1b58a1508c53296350899f0762254c6fc897a91d300a461e82ab0d4223dc47e83b1076e0eac1da88eb118e23a44728373066a37e41ec8d6504ce0fdc62d4c3d827630f41bb861104c632946584ae184c60ddc6358611066a36145708210996305fc61e83770c2204ec1318c9d0a59329653f8baf8b8e2ebc4ec8cd0993b147470580d8987b0aac47c82ab02fe1a8447b851d11ea30f438588ea987b0aac1d083a3075a151c47488e50df31b1c618417f8d4605fc37c870d1872247237cc6a30df205fc49380f10556239c34f892d0cfe19ec4958c3d125e31d62a88c6f0fc221446bd86dc987b1a8c0bf8a658d3e24b415588e70e1624741d68d151201114601a8031034105fe34f817f055611424ebc68101e215fc4a7c67f0a2e37120bfc9d705561be468688f511f205fc2a383a111d60dcc68c43a18a2a19fc6e287e1100e07a4571417f8c1a0aac68686f90d3e1a8c35083a10dce1ac41b988eb0e1e0e8c47483350d8e171c34e84bd0a6629940bf46f98d3e1a8c35082ab0742253c37c892d11ce18442f1837d123a30f42b78c63875e232a61ec6f90d460aac473869f0d420e8449686110bc60df448e894f098a1b9c38786d5075e125237cc94f0d3e1a8c35082ab074212dc37386f9087e32bc29a85b917f51be64a782ab1a1a1be4386856f11d62c6e1d788c68df31b9c34f82ab0d461a841d0894f096e18342f183730e1e159437086e30b8e2fec5f88a450d3a012c37c494f8d3e1a8c35082ab074212dc26f894f125a239c30885e306fa247458d8c398e1237fa58dc6a30556239c34f892d0c22178c1be891d096600d425b86e70e1e0e8c00f86c716362e662e3869c9637034419d8830929f1a7c4a7870d16362d264ab87091bbd2c6e4a789d78e1a0aac38489d695b318442f149d793ae18446ee49d781021c246ee494f8d3e1a8c15586a10742253c47d83771afd273e1d188e8929f183434f86a30d420aac1d084b3096e137c01a86e70bc602041b9870f11d6171c24b83a3009623a464889fa88a323ec1bb8d12874323dc4ce8d0d12510d6e1d4801e86ab261c4ab42ab8742114434f895705561a844a9860d0bc612dc2e386a3123a253c3848959139e2c6c1ad83550bf61a7431089d70ad6158411649d7896e147426f842d045a1b446d349cf8a3a1c244ac85c70c1a178c24b804b096e165c2dc84b309be00d42168c91045a1a743678cb0931f1c9413c494f805211441d0805d05561a7c4ab86a3123a1a844a985c70c1a14742f18497009610dc25b86e712aa1c3c24f851917621f443e5872b100e253c27e8583194e16c40ef8547119e12cc26f80fb020610b4648882517ca1a743628018929f043c1aa814b0d3a03843708b90892f28241ad85fc87430aac26286a10d461a7c373813b129e0e8438683731316267425b851d0bc610fc5048caf17f6011c29f8535076e125c26f88df0206174c697498b8b8e183468c85e31c1610f402485fc874300a434f86a30d420aac4a786e710f224b4494860d0a3a1c342f1840d080e0edc1d583b51196007c48088490742318c5c382a50c7232fc168494f929e0dcc385892e929f261c30685e30e16267a155c6a30d3e253c155892d132a0dcc63a8935130f1c2c4d442ab85561b9c35089910d46249c4a7837308a2183468c83ff1306353a155c5c70c1a261c28a82ab0dce2ecc1ff42ab81e219fc34082aa930f253c38686a3129e1b9c30683ff16c2114449583731a3235144c1c4f912ff29544bdc3ab003d253e22886a10d3e1b9c4ab895312a203c443f894d0b8e18344a7895517560ffc4ac805d0a2e182c21b83b712f61e3c3c687510f9e1c94561814b0892112c0d48425094607bc2ed8301187925ee0148681076e233c1a38da7076a08944828bf1173a18e4320800f0b2e158c4aec4bd19b1253e30685c712a203c433f86810a2a0ffc02e8437155a0aae3e887c90f2226ec15549358aa20eac02e86eb121b007c0878a54842308441b4457f93ba0d1a2b9c7430186048a228c3b108a21a8434f85730afe26944cf89a9075e2384486894f01c203c422a490d844a08ac48b8bf10c7219046228597097a3364436457f8ae6114434f857f0e12268a2bfc4510d421b9c2bf8935121a3494384899301e2171c30685db044a253e3408ca5068d243622886a1121924d649a85210c1a291431f893b875a244a49ac99b1be2149c492c60d07fd15fe22886a10afe2436384899a8aff1144351857f0e1224aa2bfc4250dce15fc262867f00ba145c3058ab90b8e183429987e317da1da421b844891131b1c436c3a3003d15fe228857f0e12264c25b84b3006a006c19b85cf0d3a1b1c1d189408aff1144384899309660ebc07d88dc8ae71144350857f111214142a384510d421a7c33f86810ae6268c4cd851d132603c46e287e7075a1e4448985c710d915ce290857311730ebc46d4889934a14844cf457f8a8e1a8434f857f0e1222844cf89a9075e23842b785710ac6265c62285cd0c1a16e402e86eb021e0eb458d8917097e18e465f85d88fef0ebc46f457f8a8e114435086a30d3e1b9c33f868113462694495857f075e23742bc899301e2145c6e287e7075a1fdc3c889130d2e) (ReplayFast.packedGroup 6 0xb2c2fa8951120a0cd41f489cb14e22ccc1cd83651b4204dc2f78cd289d704ec21e8707095204d436a83b1059617d44a8833507d2178c6b4443d895204d406c88ff087a26641d8893512b510f606c843d0d5613aa2f8c6a5134113ae36a83ab076e1f6c649801f11c6296c1ec8aa116ca364c2bb842d175e2e1440b443d8b4a04d42f180d913421a944d581350d62229409d843c895304d406c8aeb0d021c0c383895911fa07a41d7851911c2347c2c184eb133e12a46af8bc3149a0b2c276c3bb069512a628e85e313c210fc2f884a9059513ae28c805d09da13ac0a68bcb17591a0606c8aeb11fe26b43408bbf1abe017428c81e9075e0c2c305849f11c615e456487f90dca20bc5dc4aeb9af62bac4d64d7b8e0635ae38289a49ad30d9c09b839a8d03145406c88a5135a2efc56483af075a238c1d18919003e1bfc03b86811b45357e4cc8703132d356e10b82689aa3310459f4d2f93521a9c4974d0580ba09ea67fc575045933e64a986a512ad060e0c180de98b7043c5044b99933e1a944d44b8f8fea19d226bc69709ae17725c4c6290c62357c5f84b87867a006a32ecd310965186630c84fa805300a432e43f180520fc259ac0291bad0d66014835894b700a452d484980522122590c0291aa12a6e0148a9a8eb300a43ac433f80520cfa18ec02906392be60148d5a8cdb00a433643f780520fda54ac029152929ee0148c5a801f00a400740178052005a536c029170d294e0148b88949300a457c436380520d8a189c029062500660148018947b00a45c743e380520f8a51cc02914710fbe01483ee946f00a453649d78052294a4aec029146d23ce0148b2083f300a40fc47c58052292237fc02914f5100e0148a3c813b00a404e41f5805207d209ac40306fa25742fa81350cb71c0c61e45f58d821b34165413592ba100c1be87030596100c1be837712ba1c0c66a86a7026a0a0a21dc7c5087516763f0880715c50a0e6ed89a8826b00a44ae87050d5a1abc201837d06ee1c0c5708a5b19a22a4409a82830762196c2ce882485070a0c2cec23b0c822cd2141c029114201fc22d8a5b195a20ec37f8a6d097e13f418c80cd1ae2151c23f845f156608944eb413580522b8452d8cd1152204ec14183b10cb6209403e823b11e608b42cd8185097a13f427d81350b3a06f42fa8199129f00d42ed465b867a12fc5cc4283805222844ac89a5129e196c2e682a50bf60a0c13f8b9311e629b403e8cac929f31142cd84bd09fa3364087854708be2b443a589bb129d23ce32d85cd054a23cc2fd4cd59bb224ba668cca507622da265dc91d0d4e255a5b4c91d0d52254a4aec0d908060df44ad87db06ee0eb406c89310d4e26ac68a89188807036409d895d16d20e0c2018707192724641da89ac880704ec5b4838312ba0364201801f07561c1c4d64405844a2b52201c13b16d20e0c06c84030d221b343a386cf0da224c41db8d930d4e238c4d5807f0d5a1034202864105a910161508dcb0cca17ea201c02902762da41c1895d01b2324c65d83df080a100c4d688a5076e28f4471807714b63344659838d033e066423f803318cd334622b806d0302030423a819e997704ec5b483830e0e2dc4649813b16d20e0c4ae80d9135a24c41db86a70d52238c4d589a11956205c22d86af0d5a1c34206840f19660a846e586650bf61a5c34c839b13e62a0c27e4cb380fe0b3c2408cb18066068a649c02902762da41c1895d01b2324c1ef83dd07b6101420189ad114a24c41db809d0d4e1aa44718077135626846588d93030a12f40cf85470ace26644eb82250b8e2e4c1c5869c99630a9431c82d499271c1c6494ca5925e1aa44cf4c9380522dc406c89ad114a24c41db86a711c626ac655881700fa324c6c98185072e0e6c150869907ee066401980350c1a176a649c02901b22dc4655881700fa2294152831318eb09041674b6992ba0dcc1658b69187b29344ac83b512090b2e00f8da705952da6014895d06e62b8452d80d9066a1f6c1f48b690d9a0e6c0c28a3519561e943568b558c822d521a5c3b111fa0d2c4cb4baf820610bc2734b5584822cd621885de95c32a4447083b1119d1f6e3ed89ac92bb04ec4ae870b07052af60148b55002e003c23387a492bb03645df870912b929961d3801e86b70d6c467495d8daa03641d68d530052036436a83a3003e1d1c1d783ad14e229941f483e7114a238c4d3809d00ee25744cc851518661a0607880d911c619fc3408547142a15a46e28d930fce2abc3c88abc92bb00a44718a5b114a1b543a385790dca257431d86430342364c07d810308c129961d1801f066a1b543a38b6916e21b541d683af0746007c3a3839b12ba2d5450a8d53146b00a45b28b89001e1e9250ac7030af6238a4aec6d50e8e1b943818d530c76190c47181851b2523a62bc845d054a23221d0c60f175d0aae2cb895c8423052459a8ca682ff137c01a84e081b31a8c06c817f042224ba0bfc6a301b205fc35089290a3a249c078852112560aac473869f125a19fc33d8c74842303643518a6481b30aac34f80d911f60ddc1d0821113510e86014869f07620edc1d5895711be007c19a8d650639084634f80d902fe1a844ce8521134614744ca870b12ae0e8c1d683a1003e24542a386f881b305fc15586a1027608442908df111ee0ddc308826301b1))) (q (q (ReplayFast.packedGroup 6 0x15e46064a5f8d9a381a527c2650bf90fbe6b283ef13ad291e12d8a468a6708fc0398038887b125c38284970a6610f237dc52506f2348221ec43d0cb60de4292843f1a41196e3818a4e8bef2c34585443d99f21c0c21e453381b214cc2fb88b106f2149468c45f7892e14cc06c87030be614942fb45338c1a14ca2fbc3790bea0b2c5708c3d07620fa419a8cad14be03f403085f68a67125c29980d911620de450685c71a321c0c6e985f90df61bf41658ae119560cd432d839b030a130a61cc5130a1a264252fcd6507de0d941b38267025602722fbc1fb02dd14ce24b8703149e0de43588a0d06f21b9c2fa82cb15c20ec41f4833514be22841b2839b025614cc0c285f70b3e1c0258fc4cb0c522e62340c30b19ed14ce1bc834905962b8461e8681166632ac37f815902a6130c5258b26892f125c50a873f0a662c7c38487da963f285439f85330d4630e250acb1f0d3e1a8c496473f92b61a8c48e45338c1a1cfc3878ac9075e238c6d18a150af215a42998d928e7f183435180d9115a2c74292870f0b8e0e8c00f86c71c221a7419e833b1062376c29983af11960eb46ae873e9c2312dc25e853317fe0ebc31e88cb1aba121a58ecb1d0d461a8449448ad918a1a8c45649d98c1e2762707c06517ae05ac51c8033051d13de308843e892f13dc7078497149e14ac708895b0d42254c09782cb15c230f452d81ff02d22f5c70ac0f71049384627b8e0f092e384452745e5825e17942f14e118a561f6c1658ae1187a0ec435081ff14b6267c097816917ae03dc41d4e0f8e1213da687c8c50d4222f2527c0d90be513de27b870e8be7293c45845e5896e179468785f3145e3052706c8a512b62b241d783ad0746238c48c894701fe15e4703cb270dfd37de4a983af075a0e8c46d8911003e03fc2bc8b270d8e0cd46b286fe89ef125c06c84f71bb217c46efc5251bbb04bc21f866c8be317c434f86a113393766462869f118113de68c860d0dbe13dc4c5cdd307fd13de2e3860d1a32036446288b10d420e8c45e88af0d8e0cd41ff84f70d391b7e68c85291315125e06c8379118a22c434f86a1118222f41d883a31bb2230c457835707ca1ab435785c7092e17ec2998664892f12dc2e384971bb628bc34e86c30d8a1b7c5858a449bb705fc21986e31489376645883af07620eb41d188a7118622ac45786c7066a0e6c52d8b6519560614419800f0c8615ec243435b86b60ebc1d188cc9baf267c1d5893e9b67265c49ec3ab127936260088009002622841d888249af725446b0c3b1132d28961d18a249abf25441d1893c9abb15a42bd8bfe863b0dbc18e80491b11329631b85dc993b1a6413185fd1ac228ba5ddcd3109c52ee61f4833506d92ece12f809c975f06740d081bd016a082a517c339145d146e28d8b0b1a492e662128a44970b003c00b801910412d6e00b800f0032006a585c433085a119c00b801908392b6600b8019001e207a4e5c5cb0d3924d621686410bbd1fee2bb8bae8ff30cd452f473f98622402082c0cd02091bae61889048cb71b3432d468187620e8c66a89450e8e196e19a869c89d7011c02584fe887b0ec45cc41358e2a1fec2ca40d981b213ac39f843d026a17be3408dd0887b32ec3838b1e826b036409a843d09d61cfc30886eb0d6214142f7867b126a1c1c5c4895101e2196c3fc8c68926b169436a80d9027619fc33d870f133203c42a88b0b076e1f844718c9310a22d6c69a46eb8dd6178c3838b6889d717bc36a843d026a036433f867b126a1c1c39f8dd109d6254407885150aa22c2c1d583b515c20b2c2fa87e1120a0cd41f48a5b19560e6c4288d65104a05f436e86ff04760d8c31489d289d71c1c09d84eb1afe33e249ac5ef087a0364452873f12b60eac00f83b7063a238a2f8c5f113551cfe1d885ef887a04d406c85ef0e7e24d4381870712b234bc1d68d5307462b8400f86111142171c11e87930bb22e7421886391aba00bc6228a37053206141618396926b1cfc06c843d135a24c45df86a713560eb468a8d528e7f03642f78d5f087a04d439f87030e0e25641d68d530c26228457082cb0bea0fa46568d5d0dfd1fe621287938b8e08f42ed473f81b22bac4d68bbf093e0eb46a9861303d2036456485150cfe18fc11e85df084a2ae43f088070b6e151c6d145ef887a04d406c85ef0dd61c0c6528ad91a5d1bae49886a70d5226ac56c89a08bdf04ec06c8135087a17bc38184eb13521a946bf899e8bdf35fc4d086a5135613ae686861104c6327221ec0d909d610f42f786818e1a12a638389a6887b13ac21e867f0cf612a438386811c0e03c428a83b10aa22c2c48e87e70fc21a9c3c8885112ae2c145dd86dc8d0312a438384eb087a04d41d8891d16d21a9c2f1860d12ad12a6275843d026a036433f88ff12621a9c4d58519095226640788b0b0fc618341ff8769176512a606c89310d52268435384a9135513ae21e813501b213ac381870712b223f46528d2f0f2612a46af44eb81b22bac21e8135027623fc4d68931177e1a9c35489ab13420c2c28c860b093e12a44cc80f11bee1cfc3a744a98a3a346221ec0d9095210f427587070bdf0ec46e844eb887a12a436a80d9134e1c343ed443d89521b5409a843d0e0e13ac1d8855111d60b2c02e83e91666043c37544eb827610f438384a9026a13ac36a83b1076a) (ReplayFast.packedGroup 6 0x10e444c8969130214141a4813b0016237407986130c0a193c2c781730036088e061833906d20d9c12283bb0bda204c40c881516a626ec3f8885f0b221c6c59e86f1023e1aec390417386ea01940b28a9f047e097c14c831f147205ca0b1c525133610e42948993112e25a41ba8505021e049c0ad8b3d0fde279c3e687f510be184c0b182fd0c0a193c2f386770d06170c251849b0cae211c60e416394ae0a6411f801a801714a402f88991c460dd471a816300160ce4566836902ca05ee12f828b050202740bd80df0d2e2e6a0b1ce2306ea290402f801b00ca01ce309816280bf149471183751a1e017c0a98a4100e605664ab8d7912a501ce29485250a0a01cc4ca899d095a162452188df01fa03dc40f40739af214945b48e2e80bf14946878b8314ba14a42928e231a1e141402f8b1f1af2056c09581270a4a0dd42828e2b11b6078c2a9861304b22ad4410823f05320bf4302849f0c9e2f8a02fca5d02b204ac0938047021e14a42928e2306ea343c282805f132a267425682830b1213c43f489e71006217c601801f1b0a027443e82230a8e287440f405f94ba388c6bc815b0256049c023852506ea14143558259156a208402f835f1539017e00e889312fa0dd4137813b06ca275c122809f00e608fc14c803905fa2ecc2128c070c0a127c327872d0cee017c5da4bb385fa181424f864f0cee20ac4e189ff0bd21a0c2ab4259808e0d8414b82eb013a0c6412c8a9f104129762928d0f14ba2e0a0f8c0f319c5058e1ba81651c6a058c0f88e331765297629485251c460dd4687850514ba0ce41b383bb1c7238fc4ca899d1c62237a71fce390a4a38f66bc88b89c730dd419c836706d2097c0088e35013a0f9c4364a5d9c460dd452085290a4a141452e8e3d00ca38e258fc995133a2c7c46f4e3d9042210458f881c9c7338e4436431f8c260a6405e870f087a0c7a71cce2306ea059452e8a410a52149428283351aca0d9c1dd8a391c722084420881d1c6316247184e39847e38de309829894bb388c1ba8a4114ba0dd45128a590012019471c83110476097c1474a5d86ea38d419a8a5d1c6e0f9c6b2809c9c7703f407b801a9c73019407e8e3502ca07c404e4e37866a2afa441c421110538d603381fb02c919ee0f8867a9767359c5d9836a9c670cd41ae83f305d60a5a621c4ab0d0a310c28146e98d061ba42f44e318aa6078c51086851485388e6878e230a4a2e0a711cd0f1c46269c7188df29c03170c32a873d1c0138c643686c7066a23e44d186090a4a266c21c852913260de444c8505075e0eb446e8913159a296c37f8bf500ee043c09381530c9e066459e81850fde130c3e6869d0b82179a711cd0f1c4638c43ed4bf5866a0c1c5fa83669c630a0c2928d79165d388e6878e2306f221b46e882fb114a2b2471483e5066a29e404e8a5b00ee09ac1b4812702a62c9c2b4857b1b2632fc5574e239a1e388c717c3af11be1494716cd7911b538ae29489909c530cd41cc83651c4f0bbc6d04e239a1e388c2948525132235e44ca4e238746007c1d68d0f0a4a388c26283350d8e29e448a837914b629c46b2826b013a0da409381530f4a2c9c2b4857b09862c340074e239a1e14941d1801f075a388a712c2a50c4d388e6bc833506f2359426286c71222296c53886ff04d60da40938153164e15a42bd84c3161a2e12710c0ad0ec938760f881989c3715ec6c94e179c36385a5a8c01103022d4404e4b478d7e2d1a70dc36d043a0e6270cc5690339385e1b6839905de09aa249c5b3092615243ea476f8b121dba6efc03f00862cf44494dd983b216ca58ec3e70d8e027403080b3163a1e926e8c3af11c5368e1d788d89a5f0ebc1d688c89a2f23dc47a88c7163f162458f4d0f8a52374c4924cf5875a2392668c64b17d132ee40185b0872305f419a8d650dfe02741c8826706c92b360ac8acc989303dc07e883a96d303dc07e8820963f12b45214b1d830206620b1c163159b07ec4ae4acb8d86345a527c5cf149d2a3e0c080de948703cc67a467f801e006433f4a358c5218fc6208678942b119c51a498b86ea098c1b5498388662a3a456c2630eb11b7e1318759052d196e365859b0e0117d623c857c8be310cc1ffc2410bb9060e10281f7013903660c180d90e1a1c1c2fa83ff1bb217c46ef8a1487ff060c06c87070bea1c2c386860d1a32196c29285e3115a230c4c183fe8cb734643068b1d1a1e1b7c4c545f586fe0dcc456449781fa312221ec23d1485060e21e8497030617d465d4183830610f406c86110cb622c41c08acb16d119fe00b88328cf707ec04e465b8306184421e849701b20ec46688703159a230a0c1c43d030632ec24b85f587621c0c69741839b46125c21e85f50cb6334437387031ba223ac305849f05962b8461e8a5b12b2149430685c718fe10dc70b8d7b0aa2144c33d8769088a10942ed85d70482190431c8825045a04a425f833d01ee060a33dc67f0cf6214c3f18b1f0db9385e25b80ff0d3a138c19e8433104938463fa86809c0f292c66c4ddb8ace2c2a19fc63b067d368e24b843d0bea0ec41d1801f0e0623f418586e715d6127c47e860b187a2b8452d860d0b8e31fc21b8c750bf6191c37e8677195a20bc12087cb0bb6109421984450a2635ea63ac26905de0ba417a8cad00fa31d2690c60d197133463818cd0981b)) (q (ReplayFast.packedGroup 6 0x131e5b0888885f70f1432786f510ca21843ce87cd150d076636380f7067a0604655839f054a0a845218199033a01fc2b4801682f30bec61c86c7027605e4618854703b1124e19e81811b32005a0eccb61124a131c44981d885f704ec253851309d21b1c0bc8a5b1862151c0f587ad03b1063e0c78b5683b30f144c281d883d71b1c61885690af601f41208aaf001d07661e2830b0c16124c24f887d1a0607640f58c7b10062014325839d137e26ec3a28c9f09a2039c090418f8c9e1e5c42f86f482f30c2c1e283ad121621cc4838a9d0c16124c681849f122a07640f586530c96183439c8bc917d2202443e40c58016249c46580c5001633542c4886d031e24a2062c51300162a3c66a82fb077604ec3638963125203142a38dbd18622f940c2839b072e1a6c19d8cd9055a025c2d140c5895a0bec1dd86c719560f2448f887710fa200c40287e913761bdc26680e701ea03143a08715041a20c41d6890102f230c24b1c2fb031f063c4b14a8f99aa0eb4480863f0746007c36386e51aba1724152830b0eaf3424313418f8c7e1b1c52d84a70dca20c40bccd5d048201f455740a38aa603cc54f84cd0eae1c7425881e102f216dc051818e94af32541a646c986461a6c59b834e8d1f03f436440a9815216da253c0f714ad07c629481f089270c2c65441f1892607c4253895483e3124c282800b151e233c2928dd312a616244a881f108721a3a54fc0f3146613342588482951f124c2828a8f0a4a345a547c49300160ebc6e985250a0a232c46d83c50b12323444488de892714a4249491b893e2dea396cb0b09c9124e005849312aa14944cd8dd3125623e448d88891345124e6e98525092624946e6468f9112255a249c00b0d1e149448e8dd30276254c4a8887f129225340c68505124a255c249872c8d1f374c2928505151e1a3c5978d7b078a0ec439689a911131834336468f951e374c29283c50a0a1a3c4c88589191a24944ca468f953e2224282868e930b123c1858d028d1f2494263c3c5075a12b42c48c8d113625b44c289151862151c305830b093e314442784c70ef21f84220868f09992a7e54e892513392a761e28b570c9e38443cc4a8f8a4a24a46e98d79124a24b2546c5b31c4216c252ec0fd1c29295e19e81290445291e21b8dcf0ec9290e0df83f49403090421a491b864a0f1421c86090c9e32623f7c1851c31124e1e883d30b12093c21c86090ede1fbc3f487690f9a200c6e785ed0eca30fc32a84928e5b10e45ab8c7d0edd19b62e38c7f0bfa003410b8b9c8caf24a46bc892c8beb060406f81990d262a32299c07d0346066401c853b0be90bee1e283bf1235088e25f8a8e8017088c0058e0d0e1d05ce6e78780823f0a846d0400b8016275c005872d05f6088c00589990cda2684111895b001601344d384ad0a0e0de447f89ab140226344ba88a3069204ec21c8173093e2ab469b884f0f8e1f2421384290b1616143f489c3137613cc26680e7023d0bee111895b1ba2002c1bc82fb0a662d8449245338cae04bc29980fd02d50bee111899912b6002c6e883791356269c32b866d05f605ce1d6817285f7290c07e88170746251c52d82fa94872684283816b02de043c0e88439167a1fa44018ae282e7151c2a889ad159230ca08fc41b023e05cc2f544978482125a50ec9c313fe17a43418c1c8447002c11189d786ea344a3fbc4f70d610fce07f8b16860f011c0248093012a359c18383f28caf049c07b816a8c030a9c48a422384461c3a2f2c5c3108d088e111895500161cb41bc83af11ba0e8c1d689411226195c52d8e3a8447088c00583791a320de46ee8b828447088c38745d5866a1bfc03087a48447180400582230baa002c39645d586f228342f285d510d9096607f82588bab17546bc87f68bab1b1c2bc8c0d0baa1b922f2c3791bed088e1bc85e504451806387837900161ac4300860d0cda3732300c00b0c021cb61bc8d188c030de435886030cda180444d896d130a26544ce83a30a0e12b41858589003e290c19a86c711be359453c8e2907760f94628809d0ef2279c0fd86f7021e0c1c580816c8e4335e44c8460190da38f41bc860101fa03dc1d68721054d18061bc86570c0119b621f8379025e19b2390c3350d8e296c6b287a48caf0cd43638a5b14f229c46b28e29013a07ec58e816e8c030eb4153459d959613842b28cfe8987150c2614533825e19b4675841e89470eec300849b8c8e1bd20f1c4c51596078c270431f82fa3872145c12f02d605a405b895c84b315e45c886e4844704bc21f8a0883c7117446c417b866a385a0b9c74104921c520b1c5871875054e34d8a2f15ad01ce53b87c48017343c711800b134e26ac29289a106ea256c29489990a0a058c471807302a603f407b8a41102d01ce21c852913321414039810f02b62cf43f787690c26049c4528375148e205c54f836106be275c29984251b2d058e25681e301e6154c2ce84cc80e70dd45208529114a38d40398065102e0ce40bd836882bf083c2f5405f846a0a3c18883190139002e711837500be343c4d1895502c62904292899b0a52264c256843912d2260428283490276002c070815f1c76184c302864f0b1e05cc111810a82e7350c0198035048a0a642ef85ed05fa18a4589400b8a52017c4c98e2306ea343c4d1895502c62904292899b095a) (ReplayFast.packedGroup 6 0x39c6324259891e123437a41f18fea19da0f1c25d0bf907861c08d1282b30c445b74029805225546f981590052002c0f88955075a244c1d183af1282280446e4159805205646f6418f878a063a0acc029001605620c7c5a305f505664aa88f912560f141d689130c7e063c4d1860d17e229141208435074611e42438940805300a438740f9896610fc65784ff039627aa014c1e101f2078c005891d005207c412c83cb12660564363891b1306171c412821d867a1a720acc1e301f205620f0c02909761a4c34d869703c603e4005891d03e20d641dd83cb1266078408084d9104a2e0c1cc86e5043a37920f0c91d079624cc1dd84b90d261a6c0f084e70dca11ec30f822c8ba3202c1f9c5890a1a21f21acc00b03c603e412cc8eb123a063c1f9895683c312ec25c86930d3615e42ba88cf0766241442d81c481f300a40f1800b123a07c425b8259079624cc1ac80f9020207844124359896e12cc2b28575045a0d6425b89830ba2209212cc1e303e200a4534825901f20404412835b096e07862e581e084b3078c47581f1005229a412c835a8ba304a46e489bc8b3b26fc4ff8c531241096625985650aea08b40058a69119e12dc12c891c894f2c3419e882484b30d641d9825912090d662e881e084b3138c0c789570b3a0cf44fe882483c7078c12c8ae0867f212434d8693097212ec21083990ff60a940074259867e00a40f181f107620b2c526884901fe22841ac84e109c615dc2b38a77092609621acc8a1109203fc34d8693097212ec21087fb00fa003c1528399073e0d6431c89b2867f00a40f881e3149a21b407f84b709c613ac253884904b3260c20e41e38016078c01481f11636273c5008cf483c7078c01481f100160964436833f075a34bc1d783c511b6162418582fb11be235c48d875709c205fc07c881c8eaf1b1c22e88e90b9a18ec3ab48d78d8e1a6c25c84bb038a23a415286e50c86235a0e2c399038a0e7a1f9cb610ebd0cfe36383f3181a15e425c86e508f628041d6833e9403303436385790dca11ec1f984b9140218ec233433f97ca2eda12cc02903e2002c43c86d5098a0eb448083af1196125407f83f304b228045c884b90c860cfa500c3f304b221240ec84b90842190c31d800e8ec31afc6298a7c83c7002c0f880290ec229a41d68a9d075e0d6c53484b71192237c48d81e301f2040440e41e3896e246c25984e303c6117419e881d13fb00c401b8aae9237173c0f0476194d2318a0f0c33b13f503ce53684e0818b1a6455e40298e1e03144a880f312a600a4005891d079624cc47583d107a604ec0f089570016131a3afc60d0b8e34043a2cbed0c6e2fc20f0c5070b121b1c43f8949129a093c30389f9105628042a385490dca30c43148c4117bd03ce0628029001624741e583d107a607c407985830dda26f42c3858312a224cc475891d10fe25244a685130c16127c0f089570c1a222421b89fd10121d843c687e30146233c3a28905188208ac67b8b05106e20bc07a80e70efe1f2c13b8dcf0e3107862898325126621fc4a4894d0bc2093c21f8501021e0d443ca87990f361d7c4da89bb0fea202c67b80a31882233c52d81eb104903ce06289510052002c48e83cb126623ac1e883d310fe25244a6813b03c2255c289860b01e6151c2a9854f0a92121c314891b105e20d43e5880b194e291c44440f392a223ac289849f150e03ca0f0c24f03c1280640187dd0f0e16c454684a5153e1c724fcc64f1439078630386c7093e07842a38487186228d44828c41106e08ac6cf41e1893e144c3278a2301e61a0c4fc402980521c3a0c7c5a3031d03ce289887c805303144a880290aa623ac005891d129225340798a010b1a168c4ab8513093e2a240f0860d111210dc4fe87990f1a1f8c4848b0512c608bc38c4a8992ae25444758513093e16dc543c8090c1a222421b89fc940303140058a008053031446780c5001607c40148a0192a2144c475891d031e127c4ab860d0b8e222421b89fd0f3221844848c210de900a62c1858912a626f44a885130b12254c2c188eb123a168c24f89570c1a222421b89fd0f32218401449fd8c161da43fa8445146a2e62014c5c70c1a24744848029048a24cc5a385fa930b024449040c5875e03144c28de2938b33844f786f0930b03144c288c693631bd437986bd19c12616062800b075a23944e78a5b03b207ac406496381ce2e9a37bc51315c503161d780c4838b07140c441798616193c6058400818b07c4062817912c626141d888e08b47168c37b8687155126162c1858911b626f41d688c9153a237c31f8bf1048208e440e496382f203141d688c90746007c1d888e10d8e0bec46f87ad8c1a171c31f8c310bb2175c23c8a008def193c30385570b4627f44d8417982f21c3a336c33d138905e64368179018a002c37b85891322129c54e866d13291bde0628179078a002c0c78995098e0f140c78995094e19b6306866d0e8a16be1d6890e8b471e5c42f87990f9a093c30386e90aad05e60bc80c510da0eb42c4800b0b4624442d6ca5b03b207ac41045a3953a0f141d681f10016129c18585830b46183444480290f3226fc3d784010b5e16b437b474594b607ac20f46f78c162f22014c60d0b8e1b1c48486c9048a17ec0148a89083e175c01b8bf08b47245452d81eb103d05e643681790189))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c3458a610dca0e643eb86290536192c39b423393761b1c0788901066a0e6c1cc8185046607a428a84cd0b6e12ac407869d0e5618945678ca1181d08ce2a386e50c3e18f45db40058746007c1dd86c719560f1c1e483c5000a044652d808503d620c2042c6c70c86296c19a8b650736061450a404f937630644da86c714020d1c2a3854f06461a1c34586e519c20e64614862905361cdc50b40058746007c36389bb01e21b5448589010e720cd41cc8e1f11ca01e41bb8d85055a18545f484d0800328c40f4851501e20ebc1d6800110d62354468800510ca21743dc87910e561e746948401159e053c187825d044a0d04010804f0cde232a027c4010616231c0a7804d05fa0ddc71b400583d2234446a886b0a2a00143d888050802058c18787c2800b07a41d1801f11a22354435851501e226d44dd8c19000a232c1928a1902262c140888085061e129420087af0f661edc4df875310160d340a78bc50b6e083c027854f0e2e1c543eb876d04ad0446078851503d2286408b8113064a132440687af0f6626fc3a9834d029e083c01080a78e221dac119400583d2145407880050692145407889bb183226d446888d510d607a41d1801f150a044446387d311be193c2ab86f50d0a1aec2c6871b142e127c30283030131000651883a3003e029c000886510ba218c39589bb10161102337c443069911060f4851501e2053c36389ce84bb03c45828440800328c4078851503d209741d1801f014e0004002c30f08021ecc3a98c4c800303c428a81e9000a00043374005807e286443b400183d2145407884170002000c0028415123e30d41928a19022e1f743f387e3137e1ee43c8872b0ed20d346948401160a053c1228271172e0bf4112804d0526127c30184448cdf09640f485150cde26ec4e0480d8a2a03c460c825903d234a450e880c9383145407886c703d227043d987b70ea6274a4e0c6c704ea20360f48d2904b2145407884cd0d0a1bc4379864b0b1a1342264c259061608bc0888cf31382312a12eca3103d20e8c00f86c7014e1454078800b0992203412e886510ba218c39589bb13a7202c0a789cf84ea07a428a89fc901b0cd452d81e9013e0c3c37f8401002200246b287b306ee1d4c5e2880c84bb09641a481e90a2a03c412e8417000630d43ee87e70fc21fa43dc872b100e1dbc6948401159e306c2c6842284bb09640f4851504ba19be3d888050cdd1f0e54486558a9e12742db425d936a26ec12e44c980521d4c3d9840106161d5c437425d8a2a03c41d1801f066a0d2405386c7150a0894088825d06ee0c1c37f83190c7e274a110c61104c6088212ec51501e21b1c12e82758a8e30c212ec4cd09561a1434e85570b8e23ea088c51501e2306412c81e9061608bc1138cf30f661ed43db87530fea202c567814f04ba09d42a3854f090e18a454686730222291a053c3ad1216241c0f483a3003e14540788e1f14d224041928a190caa26d4264834710ca1ee4395879d1a5210040a7834d014e273a32ac1e90a2a1ec43a58655150d1326078851503d2286408783251946244408b890b10e6241c4da89bb068e306426485470a9e121c3148a8d010a0c3c25284010f861ebc327864b137e2fa41a6877305f52a3667089c5151a26c2264c90b10e61454266868518861bc421b86530c9613242684a6991ca21cc48381e90746007c363851501e20d2419a837714f20c1c6c2809d013e2a1c4dd8441044a2a7448a8a6910ca1ee43958401029e0bf40268e3694d3242c439890703d2145453485470a9e121c3148a8e953b0ddc30882631ac52a3e3278d230dea2a3618185a90f852a266948401138a163460d4a69899a2d2c34289110aae1bc45348914950f242c43989070f62201442e866f9a5210040b18c1b0b1a27143378bd4888307a428a80f1136a26ec1a38a8510ca218c39587f110162b3c220814e84bb097461684cc950b30641a38a330d0e2a042a786f114db16346704a698c8e31aa523c71f19a128d62e485d89463002c1d788a7075a22ac1d18a31003d190e2bd86430dc928c63638a5b186207ac2bd8569092620ca50ec54f13891fbe36386e50c8618ec33f81850fde068403b82c9041606fc1cb4a01936a36aa4fec0f118451956542814e84af1aec4df89ff069a1bc432a825693d71bd42afc6850d76157a4e7c0210887083c58344418d1a0ca41958ab900461c543a08443088216d43b78c08916b15ec2b48891116a18ec16a4419883210544b08ab9116500a601f888f15a2219a005c00b00521f6a396c425044a2d320f1c6930da21b3c39641d98c22173c0f1400b8052002c4ad83af075a0e8c4718919128e296c0ec88e983d6205a2d1c00d11d100a601489550b4637ca4dec64f138627fc65a45a3801600a44aa83a30b462502474c6130702367246bc5c9194921262e486371661168e4aa83af075a168c46e81d91225168e1d783ad07462374489894114b607ac00d40298b4600a429481e08ff735e449445a38e1e1fec2d185251ba6254c4928de08b470ebc014800b0b461fee0f080288b5b1b1c27f85010d362a0c699839a8b4721b46e985a3075a16b46bc892511bd16b62928dd30b5a1d5e309863f047a07ac51885de8b5b249430045a38a4a236c2d684d9875a24421acc5c90c6e176217dc20f04ad09762c68dd881cf) (ReplayFast.packedGroup 6 0x1094012807110c6218440580af01aa044646781df15c503563638955014e121c31487f5044a21fc4a4894d0c26176c61885c7120a255c15a82b30452193c33a873b0e3e127422940af884a089446b40718a2a133434285570de2013c05789570c8e247440189bf069a09144fb4051844a1b5428a80f10456241431f8bf112ae193c03884d300a210941c288d714e60d6c053c57b0ad208b2038c64f0c0e1f743f189c313fe1fd42ab86f50dd209c467b405184561454078887f129213346e1868509061bc43d1886307721d4456040218002254401088eb001622c44aa80f100a21e1c3c789bf13fe1d44394880b015e029c48e8325001622c4490811712aa03c40578553119e153c2a385151832328c4a980711266121c363887f12922f9431e822d030a12f42a285831362079c653407190fe252435f86f300e216ac62640a78aa6233c2a389ff0daa25244a68377009e1acc35f86bb0dca24cc5f4833500f236143d380a7077102be28a8c1910fe25244a684cd0d0a1bcc378858d0ca6192c5e385b703ce1342028c8eb001622c44aa86d50a2a03c41a38b0506461a1c3468327123a24cc1bb8d85009e21744dd8a0117ee151c467848700f20144053c2b1010f1b1c5f2863d12de08b2028c32712661b1c375404f94c61bc42ab89530c8e31ac4ab402180022544027802107660e9c4678051126501c63788a6d0de501460008951009e0cd436383050562002c45889550a2a03c402887851402151c243862917ca18f4116818511a60e6c1cf83e505360ab415e800d00e204240d040518eee2cfa027c00b1162255443f891d064a328c56a4021801622c44aa851501e200844998327068e1e1c3c789ff0ea21f3c6098c2717de2fcc5e289d11761008628a80f10d8e0cd401083470f0e1e3c4ff8729009e133425586850d3a155c2e38956809f09d44824021866a1b1c482851501e2220402786ff119e077c2a9802114021d2c0ed404f8d8e0e1448286d5110221fc4a4809f004207440ef88cf0772190c52d80770f46013c5308493003a1e92010c6c7120a21fc4a4827506560ca4343851501e22804510874b100a21742c3858d029e16dc3788051093a1932001c4b11071000638780011b460004001802107760f141df8927010a007a010c0010042357a014c11b13090086000800b000600844c986c70eae249c19288bb03d223d41858ccb0f5a2652010c0030d8e190c0008993066a02145388a79145201dc01088f506ee0c6445a86e50c7622440c2804f073e02dc163829904420a3c27b86ab132a0d842d687208043000400588bb13263204185899319e61ecc3bc83451981000e2d780018002000c1dd83c5077e24ac00f83af075a237404289128007002c00088bf075e0eb41d18913003e000c3d8879511ba1b1c3218899005224ac192808703a207940108569030a013c05786e480431b1c52d889912d226045ad84930042118c47c801d1895021e36384011bfa00842b48c3080431b1c52d889916b6124c010823b08c500a646e86c70c86296c44c86ff00ee00a40e8804f16b6124c65e80208007000400588bf0a2e000a010c6c714b622645ad8493155e01f4231400583d6118a001c9bb136a00041d68913075e0e8c00f86c7001622fc0788969130200144958325160a000c43287b90e561e7464f834d0226083c01081e504ea225c4b4898109a6009462580a6804334a4200814f061e0084583400381e226ec46e86c70c86226444b8969000628640e881e503aa021c2a386e50c762d6c0c2804f015f01f416488ee810f03c426684d30d0a12bc378842719c1000e07888dd0d8e190c087811b133609d44dd86c714b61334001868500fa1bcc00d8583067a124c11185691421001600083ad12260ebc46e83a3003e1b1c321800b117e03c444c86ff00ee001443287b9005207440278b5b0c762abc24382250a8e2802027c5691b6d00a620082fd1bfa08f46c54005875a244c1d788dd11320e8c00f86c70dfe01dc32180f104ea000e4dd8a01099a08942558685155e1bcc5ad8583168100060008a3103d21454078800b0006219442e88630e5626ec4058029159e053c20c810f078a0eec1d1801f075e0eb402788cb1c3e231c19a8ad2800700041fd83ad075e0f241e283bb146207a41d1801f0d8e1454078800b000a1fac3a58805105a00a4567814f186e043c0438c070e86000c02788cb066a0d9c1bb8c81118d000e20b80030ede048a027c3bb0d8e32ac28a81e902c60f1c1e483c50222013a043c4a5015e03542db404f8a2a240419a836706da0e641bb8ca111ca185402b8c4f178e2f52002c00107f60eb41d783c707920f141dd8a3103d20e8c00f86c70a2a03c400589bb0832001446488cb066a0e6c541804f094a021c3a787530fea201c2db85b501ab151c3768d590dc9021e28a8acf178a043c56988c6809f0e8c00f86c7066a0e6c5388b7110d61454078804f044a387c46383770fa60c1c1b381370386035404e8363103a062421f80630532150c35584fa800b00041e283bb0746007c0028877010a21ca002ca310746007c00083bb0d8e32ac0058515137610641e280f1000a021c04f84a50466296c32180851062007403e8257044a2abc6ae8bff030a0e6c0cf869b0416070466c4257937630644da86c714020d1c2a3854f0646)) (q (ReplayFast.packedGroup 6 0x48e08880710c26050c1e28b2f024637fa0b4c07107f205a41c085f282d3044403883f9031217ca0a3c5d91736190431c800e82871484358412380e20ddc1dd83bf003e0cd4091836680e304443848070824b0ebc453411f866a0d9471483970d9e047c650407182221b9c26280710762228409283ad122e0fe41658ae10276050c1c185c70c1a0d2c1ab83e50bf6199441f845b08ca2fc41198cbe824b0ec447e830b00e2044426283f9118614ac0a38a4d15c20b2c0ff8a5b189205a4497860d0b8e05e42fd864703aa043c49087970386217c31486f117e21acc120883b195a049417c8b5083ab296c624816703aa090441d833d0be907562e3860d17e2176c320802f0869070e3cc87f5179905e663a826914ee0bbc17486411b7105a652d8c4903fe14ac4508379038605bc12b8571107629dc03086fe828f14ac45083bb077e0f1400f892f06f20cd41b2836704ce0994095812703f220ec04e806102de0ebc07e88e0828734646f8892481971b446554071822216941fc8169076223f444f8971131222844d4830b031e181c327892f06f20e8c461801f01e229341d78ae1053601c42348a770dfe027c0f286830d0a050c12680cb03aa100404c87b508da34fa0a1c5e91036204c3dc877f1376100413d81470e35032e185860703ca1a14343844f01e2193c39887390e3a1d54400817703e20d1c11782270906032c239846b08de19cc644882d0b2626ec51540cb81e2193c13a859302f21bd4432885d019626ec0a18dc484eb2d2c64780cb0fcd07c63c3878f13fe1ca437a855f0a16164a0f2c64f0aae3504430846d03e101c61d680f10c9e0c2c0f286b30d061aec35e86ff0e261f5404f882304ea093439881d502f206d428b807084eb181c2f48635162507961d686070616155c6a088650f721dfc20081d503ca09d4117822706820ab4398824d1a090ab63dd87150c6a12c4700429b876205a447e89a9031e24bc1fc837911860e8c00f8ae1149a131427642758c0e0c2c02e827c84bb0a8419042578ac615c4119c4930d9e005a0b4cde302d20fe414183f9031e33520b4cde307f20a0c0b481110b4a0c2c303864f0746007c19a83b101e2145c02e8233031a0eb448b8a5b17ea043c56d814b048a1d243a5836513fe26ec1dd89eb0aad08ce1fc8ae082d31b9c1fc830702220ec4461852b0746007c11983ad122e0ebc47081ff14b605a40b781270baa20ec3488a77048200bc3e042338466312452d8a4c84670ebc470412386ca043c12281228447366c63c41db80ce05ba0e1cb27072206720e0c52b1a3106262958d1282eb14ac3848d191351058e256850909dd048e32786050a1210e459e8cc90bd9044637384c507f2000206fc47b007103564df89ff065a308437840c983022ebc6b880df00fe1a4c2608492806300c421a40c5807e108a054c9e91501029e25f813109f9021e59e8bfd029501c6558840080a31d4c6c8404f8c2618fc5af400180021c3a010c51501e230646e18e12801b03c428a8551140220140f380a90f1100163178ce080030034010800b00022554002835b009e0324475404f86b6089411589050c7e2fc44ab86071162254428a80f100a2151c05388d7084a134c3f18769160500164588005119e013c47586c7044a0eec1d986eb015e184c36383b3120a058c21e8b7108f20312027c8cf12a22c444aa40058d8e0eec655800500e223aa002c8810456014448280a714b60012006c00112a225540278553119e00841dd800d010e23aa006c00112a2002c4aa804f0aa6233c2a4854f0a8e008436a88b10a2a03c443f8949129a035449980b10d7e0c9c1e583a7079a0f3c0e88347120a1e1c3c7863f13fe1d440068bc50292090411c8ce10e3a2094641857281ab2f944aa83bb001622c4078887f0d8e121c31e822d030a0e6c1918335068e24743d08ad4809f0004010800b12aa254445880f10a2a2804402804f11d60444064c3bb010f01c449983a7120a08f406a80c880e3184c36a86c7195601e44128849047e029c04386e4809f254445880f112aa1454500874b178a013c56088ce809f254445880f1140221743a583bb10fe25340278933064e0f2c61383cf068e1c743c787430e52370c5a581231745013e45880f114021ddc02787e70f222c1448e80851aa1013e3638cab1162134c212804f014e30c46a8404f9102235c65f8d50804300044aa800b004208944a8804f0a8e154c467805111d601c449983a701922412006c8810dca1b14361822d00fe2bcc55982e7055e0054006810903462a6c0d040c98c2618fc064407192aa013c2a988cf0a8e089436a848700f2021a028c2250daa09bc1158905186218fc5f28dc70d8e08b40588af315660b9c05e8320809f0d044aa800b1162145443f8949129a0144475807112661afc1d383a903121f743f089bf0f3e27fc4038c13184e1bc402786f30c9624742c38bc714fa0d3408985b7041e079c0ba4189920a23ac112851501e2134c21281638c26346a038c00b1162255402888eb0a2a01c43f088070222089436a807902c6121c043c6c70c2618dc618863d045a06144698825010e1a6422885da810f18dc31e822d030a1b1c618839f010e0bc41cd4163844a035605380af8c260d62038c00b1162255402888eb068214540788c19099a134c6e186850d12) (ReplayFast.packedGroup 6 0xa425b87091afe0ddc6a5843f09ee171c68a8a9914b2013e48d83ce8053079404c8085031e01c421e886d03ba013c0e0861316c21b9c07c85c71a2a2a6410e8029127503e602781c1077e0eb4014811b122603e411e86f9015e1172027c4d9009e08f437c842d015e15945c241dd8c262d846c6808103ba0eb419f41dd809e136c37c40f983ba03a413440998132063c038813b0dce0fe40f28709080203e443644018a3a0e0c22a43cd9a3210fa0f2c1e5031d0266042818f00e2026443643c58d261b0c36283cc8133026447b85110e1223e40f488f711f216245b086e71b9a329c30685c70bf20f144014099813207921e2c9ff09350266384809903d230042bc86f91275026604c830b0c1601740e086c715d2014420082250456046c3d987b50ea61de43fa814f088203a41df8335067e18fc37c84d7161a11721dfc65712550266185860b00ba2594449899b03d2127c2118ae719022ba404c802501c6089c327843a826f236c4658d9511bd02160c7807102761b9c1dd83bf078a007c0428613026e079438484b701f2352c21f85c712362a641e7c9fb067a107a09bc3f901b204dc1e7870912562d8430986e70cae171c54c821c879f04ec1e741378dce04da042c071031e0efc00f813b0dce0fe404281e50a3a03e41c1870908ab346421f8d4a81f312dc28e86c7066a27ec2e3843f01f215b422a408580e2063c1df8085003d10f6384818e879f1b1c1bb83351ad10cfe300891283cb1b9c1fc80d9026f1c240004085878a0eec09d86e701b20fe43848001010a0ebc45c81e5087a231a042c0851256239c21e8928810b021409b41e58e12237209bc3350d8e15e40f286e5073204dc30f8ca106d9047e19a811f06cd063e0c783ce83eb35e44cf418f8762063c0888353067e265a0c7c3b106a6265c293807102760fe447e81f5125e063c4d483831a3107d61d883a3003e0d4c4cb852707f20eb40fa4493896e13ac5048caf17f604c429a853f1a4a05fc20e8c91139503e625b84eb066a10fc07c8a09195e2fec06685350da234940bf869d0b96107223dc60d0b8e17e46808c7f0bb2176c509833b08f5121e368869c88f7187434e84738da22c2a235c5c30bcd08760ec8bed10621b3c10e4455896e2a5c586851a843b12ec10e40d58d460352220c30b0b8e183402e860b198209ec112824517cd0f9e06c8000823f04dc08f402981b200a21e7c3f90dce1c3a19fc52707f20ebc470856f114230f419f8a5b079e12ec41d8103047601f422081a283eb245c0fa8ae087930f2427041f58ade228419f8a5b07ce0f941e781f5013a12ec03b883b0087040c0d1403d808600f4225443d8b120caa19fc33f0879114607d81030035113e4ff89bf0ec10146028814c8883068451c8b6c887b296c1e7442386162eb45728cf2883316d4661844a879f15bc50783c989be05fc07d841c83831464288899a82eb160c68e415190ca1e740b441258c9e18142f34101806e1072038c6e707f204941e381e100e204941e4817507f20364373800b0e120fe437383c701b21b9c1fc800b020215bc570410181b21b9c1fc800b076226a430685c7020213a45b083ce8203070445089db098a267c22a84b71a4a04040a8841d075a13f448b859704722cd45f843cf97da17e4680861d17e105d606c86e707f2002c1bc83b102e90f2609280d90dce0fe40058709024a01c437383f9078e0ec447e83c9031e24ba1e4c8a10bc2036437383f900160de450683a3003e0cd41d68917079215842b58a77188a2c3431c84bb197e135a1e4c9db066a0f3c20c83ef0cc2199c31183c906cd10664ed8335079e0fbc34b84190c72389220cc4b91616139c0808421031200621f7c4df0ba61a721e7c6930d9e1b441e6cb0b09bd0f2634b8693067e2a92038c12501b201c41fc86e700160ec43848996878f14ac1dcc0d9001504961d888c301b201c445d8125074622bc38480d900e222ec1fc83ad075e22ac4538a5b07721fba092c57902490ee607d810310650e462198242819303241b0c5770ace08ca1acc99f025e230a084c181071a04240198b9286a7036403840dd81ba130a125c00f00321e920d4c1a90e5e1a1c1a741b193fe26fc329824b14ad06be4ff89bf036206bc540834e868312bc39942f988b20be2196c0f517150cae28c8d1e864708fc2d1418f8d3e063a12cc25913890c863258668860f03642ce42f9811a363a177c69f06a50ba61b786de85cf359c53d42bd87a22f4a15ac69f13f10ab634f89bc85570024707429b94b6369213ac23f1aed09a606c8a1880bf004c02f425786ea0fba0fcc5c713b1058e352816283e30cd453c41e58d8e0e6a0eac60f0f25070e2b48dc68313172c3ec417981b224820b4c0d91211050e1778dca82470c4404e411187f20b2a038c1110e12048c038861302221b9c1fc83b11352171c5268ae1059608f43c98bf108f618e45f68c450ac60aac5b0412382221c24038816902460ddc09d85e1087e01c43098111098a0fe46ff83c502f2148454b8a4d15c208f40a3869709fe13ec69889f30b7a16e40ce412382d201c430981110286048c0bcc51701e204ec0388613098a193c3028b2f095a10e42c789bd0e921f744158c05075a2ae420c871b084a0ec44c48917047a177c3f286290bce19cc40a8b53061e0c0c42f85911389))) (q (q (ReplayFast.packedGroup 6 0x256a109c5510d461ad42c484ad00e2046c3f6884307a60f440f387f30fd61cc43ce89bb18de03bc109445598ee2472220c6cf08e510f61868301142d108e52d807f00ee01f42018883110e105e5a78a5287fb192423543fb854a0c4c16a43f387ee0a846dd43cf8c262d7a1e1c90518822dda1d3c7c717590d6e0148999003a231211ac6f1036e1bba10cc7030e12002a067c2190066033c48283a7076a0ecc49988cf01f601e441240cf806608d441280cf01a203ec570835b0d8e0e7c16386e50aca15d442d4219806622041e783c3043215e42b28575119e0d6c11683b3120a32fc06780d1031d08665f28c310dca2414121863d074e0ecc10c821b045a24cc4db88ce878700cc1e143cf80660f041e1cae1187a03ec11c882487831a4436186c5161608b42ba863d078a1aac2eb42df938626fc3278607049e2752132c6ef0dea0b7c4f740018a1e16242d286a109d2203c3f987d10dce2d841f9849f1af2329c2a3895703be233c1e784f1023605041e0891d07863434475860b089a00042128264879f219434286ef0c8e183459c43c18b12203c2878ca703be233c6bc895703ce075c1f98547093e13a45b085a50d421f4443f8949021e046c0a0891d079e0eec2e383c0879f1b9c06f8a5111d6182c000844d084a139408180fb10490f0e6bc89570b12203c2878ca703ce075c1f9849f0d421fcc43f89490d2e1a6c25584f1021e046c0a0891d07820eec3578366878321943e886f51362191c23785f90c061132132c6a110ca1fcc26f84e70d2e12ac25d810309e22094087811b123a09942518a50819303ec064405f84b6017a1cec0290e162412111c02f044505ae2a5816a861f0fa41ec89ad00522562181c1b502f10846381821084971354663421180c6378a06fc3770c22098c57886990bf9018e1fc82cb07f22b84366821101be0fe409d8a5b0496149c18780c90606002411d807d02b20d94031800f054a0b3c18c8a3712d60272031c23b00fa0564004842f0aee018c4a581a3108a0272064c33d01910d962b38da88497037c1258210869701f42198038861f040c187424b94b61b3411e8613126a2be414a830f06821a6c25c824a8683138c6ed84e0861f03ec181c3b110750a5631c8a3484d30ce45ba4211803a3582091c29502460a42107c237052107ae23f8644838714641084135882e10546cb896c822315dc2b38b5a81bf1c0c526401d8052007405ac3a3128e0eb448c83af11c60fe43ed8ac90c86296c0e181eb0466205a03dc1a1016a067200ec703076200746f1802901be2f0c575401d949a04441d788e101e2037c38289a503d2145403d892f04d2046c00e899e80f722843668385066a0fa437f81f1169e2d94656839b00f6311200ec4e901be00a438289a50a2a07a407883af11c2227c4b88a4d022204ec134811702260d0400e823b00fa04d46f382fd0606190444641358f5e1ec43db89bf136a26ec4058169160a3064653820f02690c0e0f4851501e2037c1348117113e25c44c4802905fa0c0c18782cf0e722c1c1528801073a3114582852f041e16540b48ce7194d0d0606f8705134a07a428a80f104d2043c5268111075e238452d88a10d9a32b441d8a37067a12fc03b83190d3a12fc11e85c705b210fc32085030b3608ca031c063047600e2197cc4704f60934647429387d20d9206fc0df00520ec44d68ac907760ebc1d683a311c624644a38cab16e223a206fc7030762037c1d1834081bf00a41d880f107760fe41e780df0d321a6c1fd83fd15c20b2c61e8335125e0a4c08d81490e9626d4582832f15d50a4e1d880df07f20b2c19a892f15c20eec61e83fd07f61a6c34c83cf01e235ac149834b0e9626d4582832f844a0cba1a5c0f115850a4e1fc82cb187a2b841d883bb195a23f411d84c50052037c19a892f1ad60f0c1e083fd07f61a6c34c83cf01e20a4c197c753100e1d3c3fa84c5093e329c37b83bf0b06151c3018cd9028d0a4e47e814f133e262444f849f00b21ce44008613028e1764297865b0c5216543238bf90ce9037e1d888a1077613141fc8ae105960e8c61e8b4f07320e6c65682a5054205f4622809d05260d2c03dc07b0322037a149c3b111420fe457082cb07760e6c0be8c3d07320a8404e809f195a2d3c1528c4502e20ff41e78989113e00a449783c107861c74149832e879f14546b5432f925e03c40a4811b079d0a4e4978971113e03c43a4874b0e4e26d4582822509060cbc47e883d00c60a4a1e7c92f01e2053c02683cf101e1e44582822500ba0cbc47e883d05270c643098292879f35ac4c4889f013e1ce44008325079e329c1978595068e277460c43cf9ad60a9415086631b590cbe112832e873b07a43c7880b0e5203c4014839c877f19dc2da864716f1092e233801704950e761ce87fd1832165465343418d821b344a2407b80f60ddc1b1888d08ee25da06fc07700c60ddc1b1823b01be2aca19fc1ab1c110cbe3208bf084273524197873d0cfa084c1a8421d8d7215341a041e598521ad44c441dd85ca1bc20c7c6cf1b3101ce0d0819d00fe01dc03940f99ae201fc11940db83a22b0a018c47d0061031e06d85d88153296c40f4099802200244194091898a232c24a83c880e3046c287858900e1021607180c7029101c60488aff0152341a014c18f00e204ec373809903ca) (ReplayFast.packedGroup 6 0xeec1de87f5100e24dc36683be81330264202c01300220024104c8250052102c40b40998e0e116c22c80950cca110c04c82090c1a2272104c405041221a2202c0a90126012c01d80130012011c0088d9500ba225424885050a3a1484420801b0b42127c281869709561c2c45085511a6e109420285dc892302a46ca8895114a093c02588851116004c00480470022282428088410b06145c07882b50eea117402d83011545026604a845b0cca110c22c80a90126012c0248013008e17fc03782090132365444a84910e1a23ca248c0a91b2a225402e80930096004c004804700221414290801b0b42127c2818697198e17642128225089a2f741414209914a024c02580450026002402380110412006c2d08d79165a2252221c04b0092180c30385ff113910ee301804b0092182465c889c88171c0c6c44355832a0e5a141c05d16f902a6054870b050502a6009800900222094054838514490a0e05483ab1141041e02580470a3a2822054c879012a024c0458049002600240238011126e0cd45dc88a506da0f64014882480df01bc4d1870d169101be03788c106aa0a0c4d480a9020e0edc46f81fd0756250c1da89150926066429d85a5063e296c0c0881f08162d6444e8a3d149211fc56c82a5059e00b41bf895e881722745248493020e169424e82d505b215f4150802d08ea030404e435580de12bc460406f820e1294385810713520edc1da88df122a01bc23f8355132a159c31c8ad886ab041c0378629094a26a41d58943076a24541db88df092604ec2a385a5113a13145ac853b0e0e0d541f989ab03321ad436e843b10a101be08384a513520eac4a183b5122a0edc46f84930276169444e849d06aa01bc221857d0a762a841f9819907fe0e6c1cf8407081220f469e849108150ffe34c8adf006a0ffa037c107135212941da8915076e237c1d58943093a26544ce8707092604ec2d2889d1136116423c8475079e23ec21f840b00de1a4434985dd0bae08943558ad517f624b2205c40b0812100c16c80c1048201b2037c4b1087e0f3c52d8e291956207c1208b551566319c2ee86ab082201bc34b8d310a6512c652d84070d5a32ac5aa881e894b255c141801d075e26542bc88de820f12944d4810709620edc1d583b511be250c48a84c10927296c44e84928983296c44e8d710346207c20883f7097309045b744b1894a0a0a257c0d90b4a0ee2251c23b02b106460c883f286ab265400e895709461c1c4d54107820e03642d283b9135202a61d583b5076e250c48a88df01ee03f4054410786aa26544b6889b1182041c00e851512ae1c2c38389a913561ad42a883ab076a250c48a84a308762144403882f0ab61b745de887d0c5218ac1908d3517b623ec1808cf68877296c460801d12ae1454070896d11361e2c3e587e109a628cc4b18025044a10ec47d831d0c260c5c1be829904ea35f4148443b844e10ec5d644a39aaa1f844fa43b98e160ee21aac4a312860e8c1d583548947128c48a84af076a26a2257c4a3122a1c2c1d68956894b1c2c4ab80290e0626aa251c4a311be12941d78956894b128c46f83b7130d128e08180fb0151127652d889d06c215dc2b3881f15b201f41fd449b86c2067215dc3d9057512560328d56841f096c107449380ee01f403f8403103e110c655447387ee0fcc150819305a9119e25b851f09c106c61e881b088ab154c57b404380fa010a223c3f3033d110e36886cf15b1086638582188803013422643c5876a25621dcc70300150bee1658c3d14b6297417d43518da208b217dca5b0346067403e818110490b8e2e38aba8387036425e84fb152e166c0054089823603c419280d90fba1f9c4df87e90f221cac6f48351167a0d1c0a58149067e0b8c052808908721dc40e1427f897e04a427f427397ae3392126c185034201cc03e8ade82430d441a681b30241070e13982fa81d3169437383e708ce254c6bc895716c222c444086ab0e1e171c5f6863704962914565843309b61374648888708aa24ca057c525182a1a6c56b40798ca209342f6405b80b6013e186827a80031c2438180010c1a184c074807880031c0c02788eb0e1201e407485c7080200045b082250e89013e3818081009e0ee42d28baa809f020448e8703013622c45d58709078a013a03cc3b911d61d7c2008b60809f34642e38519093e0d244ad873f153202bc21b8b61096e01e434e804f12660f2c23987490f8e070c3cb81790d92160c2d88ca70a8e05046928425088d02be2e38d8117da09fc05743b98772256c4aa8957087e35e46a5895280030ee4458805d12aa182c4ad80e90b8e10044a98b61000217f43bf8b8081d325544ad8957087e35e4249895280f30d2437385a50772352c21f840111d6147438784f71162146435184b7129a2524401880f13fe1e443958079119e077c074814919da053c02c844307a22c1c58282291a2a2412221c10f09fa160c4ff89bf064a1a8c37a834d0ca6110c1a344738796113a0e1c0d90a3a12dc403885f00f2233c0ef80e9038501e636a88810af20f2403c8d751266191c35f8c5c88030ee4239834904de1002239c51d096e24742e3860d09260f14387869d145e05fc21986e30bad11be320863904590f1638786e1078911ae384870307cd119e28e852107cd03be0778ba488bb182468243e787ce)) (q (ReplayFast.packedGroup 6 0x25542ce88dd01520c64255859d11ba0d3c240894114b6264c1a9895508220c4c160841d02fa066471d88bf01c2069417e80050aea1ad425188f9130225a444b860709b637e44958325057a093c3bd822f044e073a054c5750b46264c1a98955090225041a780a905860c4a054c481128202a41a7857b00fa264c1a98955031a006c00284b90abd02a6240894113260d4c4aa818d069e00145b18b4f0c822d6a002c34f0812001200dc48112820d3c4c9835312aa15d436a83b711ba296c3568407081e10342d580a90af6006c5a7818116b2294c03f8446815312044a0834f059a15d436a807d059e0a9415085ad16b22d3c50f80a88b5b0d3c03e81a3088e00ac0be818501262dcc5ad42cd869e12044a08a5b0aea1b5416382cd072e06040c2801b16b232c22d5c99306a62554206840f080e1ab42ba83b711ba12044a0834f063209041a78a5b0af6006c5b18b4f030232ac5ad869100fe175c23c819e86330d3c16c8ab300fa15ec18c4417849e11720e7c41700ae09ec3ba82df056a043c2c181ce882f0d4c0f78b0705be1d245614319869e296c03e80770036025420b431186320c4404941558306097c0aa8a3a8b470edc46e44a3894623742cec3b70ae9128e1a783df12aa0c5c0c684811282128c1be80050825128e1a78a5b07ee0fcc0c081930946006a24dc181093512061d58574813b0d3c52d857b003606041b0807b80f602740ce43df876215d21edc375024e1fe21e6c33918210816152863905ad076e10281da86e30de429283cd0df50d3e2ba83b5122504261c0809b005b13046e98532800b237404a820107ba0f6c52d8077021200140cc8b51071a006c5c98481005a3812002c1090a8e237452d857507be269c35a8095013e0f6449583bb0daa38ec22888bf13260dc41c5838f000a319c3148b590dba14dc42589ff0aae06d61de869c800b0c9407085750d6a1a8c4b48897044a00cc1a3801b0f0e1e3c3c580cd01a626fc4ff872910a20d3c57f8b290de21b740da899b0b06001427e8505185d0dc65c98dfb00660dc2084c8dd012a01dc52d82010346111c71d84510211165e189841d058205f422345958982374c28f4493892627940e2459396c2102a2c4c09507350a26122828915f60d322bdc33b170d15d657580291a8915ce57a8cc3175915b602c8b1487ff14742f184f7141107763f489c318bd071600a82a314b607120b4c1dd02d1002600483fe832300240c84473801211ca223c009088d0fee00483fa849b002412643f380120fca211c009084515ae004867a8203002408041238012048a039c00900e50f2600483c881230024048451b8012146a2b2c00914bd15860048e06830700240c142e980120ba21f8c00907e1157e0048b20895f00243ac43f780120fda242c0091921118e0048cbe88c30024257445780121e92210c00915bd10760048a488807002420e43e3801211821dcc00908c50e56004842086e300244b3431380120c4a14bc00908ad084e0048a3c841300241f1414d801228e2083c009146d02a60048a4a813b00243e240958012100a049c0090139022e0a9812f06e22f5a028c3bd0922176a025c00908ea11fc03e817d032a292465982d913660a841ca839305f20272024c42f0909011e01f8c2a808b163439785b280771aac26840138a3a004630c84fe801302a40098011001200ec08388210d52053400d804510761c2c1dc80511065011601d8009002600440838821029a006c0228297104901161fc86d51b1100ee00480130022011404a8093011628a421a8209029a024c02580130012011c0088707102e00ec419804910421494479404980260024008814d003635e4024403b802600240088707102e1c2c41d86b5029a006c2a880a90d46127c289809300962214445803b008e084c02488210c9e288c47985830d56140c663862900df281c69d4049809201ba171c2e300dd088e2f08222826b178409a40df81be01ba08fc5e1023d04de2f0813688f711ec03740d581aa01ba2a6cd8d00dd0886110806e83b3076403743238bc20c8a2a5c5e117e915162f08e2882f717840bd45439a0201ba263c4c700dd14ce492806e8a3f2224037451b915a01ba278c5e119f113be5c4806e89db327403744eb931601ba0eac1d500dd138e527806e85d30ba403741f983f201ba04dc09b00dd136e2f08e2687430e8403744d9973a01ba26bcbd100dd13465f6806e8993291403744c39a7201ba260cd1900dd12c663f806e895f2a5403744ab97e201ba252cbc900dd1276549806e84cf099c037426184c201ba249c5cf00dd098e131806e8923183403744438c2201ba21fc5e1107909ae2f0826a84db1784136443b8bf601ba205c5fd00dd10162fc806e877f173403743bd8b8e01ba04cc5e1087d014600980090022209404c830b00ba10ec0284297809201bc6bc82118e0e205a024c04b00923482022c0450c7a19041de88a0808b011420240998026002400880290422205a022c14d008a225404c887100260024008801b08b61c1c04a804b009222943328d791a722272022c707013221c41be814d0126012c0248045008e23cc38586ab11420a5c18b83bd876a21d20a6c01300120044386882500521c1440b40518a2202a408d8029002600240088817012a024c045849f03d20534028874f0ea6) (ReplayFast.packedGroup 6 0x116c2328233102e01f431c83fa801300242cb801b032200ac6c986d1030a111c03b807d08421622015ca5b00fe067c0c0817d102e00cc659802b05b20a8423b80c10125006e0048a5b05360fcc0c981810036090440b400980960fcc004847f1b2614dc29a806d0ac2123c0cc406d801211fc6c98aa112621044314804b07e616fc4cc8569135a151c52d838501c2065c2dd88c501b20c9428a8daf0afe1e543a58777100a08945de80a905860a84332806d11fe0df469e861305120a62036c57f0a2a24c419280d912ea228c137822f10b215b40a181170a4e144422e85bc8013012c1f985bf133215a44d68a5b00da319c04a80cb072e0b040cc80e10b7623140048c67012a032c18b88ff05fa151c1b48515082e12ac6d78607105a2cea036c04b07e6296c11281cf058a0eec04a83d900ee24c416a819907160e3c0708033102e03dc06980cd118a2c143c389bf1bd226840da8d9308ea030411e806c836b14d4281809903690b160258397058a11ca025c1850096364a239c1cf08e6104c0cc85c708f200260048d928097296c0c0804b102d171e52d81990066205c3568ccf1955105e52d862905fa073c18d83170b2e0c4c20e809511fe0a9416081f302fa15a40cc89ad01c218bc31584ab0c0e136c6fc8931064a093c3bd8009082e16ec46240098da2002456e44178b7e26642a38d93082e0da22dfc5770ace364a20bc26f003a256c4ba88a3044a319c04a802109561f9c3bf80cb05fa0c4c26d8df9082e24c2065ca5b15660b64168807d054a205c0658d928aff14542a880f11bde1a1c2bf8b088b7b12441de843a80af036458c404f80ae013a2b4c5691c350ade33b82b70ce116ee07e80f7102d0ab632789c31a160ab45a185ec8b7302541cc45af94ea28145f745ad92a200a44cc87031af516ae0f48b6080f71b440c2807a8b4b04b421145a38a82108a2d0c22b060a167e59f8bdd1759167618685708b331ef429144b58872127c3e787f11a4e13cc27a8053096a162c38b8520899b13142354089895a1424266400b8016022221ec00b087909960058264865f002c1974581801626e2010c00b0041031600580c487ab002c1ea457d80161d92051c00b014515ee0058be88aeb002c691457180161c622b7c00b0f5507be00581ee8adb002c6254563801630fa2afc00b142d14f600587128a5b002c3ea44538016114a295c00b0e71149e0058ba88a47002c3eb452180161c72288c00b1051106e005841a89bf002c583426b842e09aa25cc54d04c629fc5b043c187822b24254c02908d71c2c23544a3893e193c69d82b70ced0f0656480290e160f02247c07701291236455801d12090bfe32882ff0ced113e29a853d09bd035635180d486f71a8c227403b8e0e00ea0d4c1ab03510a0e304828283631a8c0d840718d5201c20d7c6a3035d05561bd8154891714642b640798c0e01e202dc60b00b5049634f812483b70dec0ed44898b4a1c3a105c5a5041512062d2858088a316942be442f8b4a14b2211c5a50b41081e2d2859e800b081c00244118ac60012207c523000910362de800487cf166400243df8b7200121b4c57100090d6e2b7800483ff07fc00243538b7600121a7c5bf00090cae2958004849b1c3400241e98a4200120f2c52700090706382800481d311fc6664063847a0b8a005c0e9116e018c478848d091e122c06c834f000a002c4c481c10e0e26346b688630f9e2eb20e0c34f01d222dc002806311e21234195894c81d303a40e08353076225342488707141a00b20e0c37f129a07041d8898883830dfc4a680290499018e07486d503820e041be88b7129a00a4031898c83830d4c06c835b116e1b541a78005038225e428a83de83830d3c221848d0916382c2f1897d0382079427a810f0236248c13183690d32102a0f2c34f000a1fa44f3880310be30dc0f281e9131a1c1c4a643df869e001436a801d0aa2253462a8707100626344ff81e486b70d4c22180d907bd0d4e06c80e906a60d6c47883810c260f7e1ef86b086b70d6c4c68029129a03a4304848f091603641f388610f9a17b4122824f124637e41d5893887cf1b540f2435b81d21c1c1ad43df891a122c24485050a521494295897912fa00142a884ad109d0d4e074835306b70ec44a64353869e001445b80e9091a123c245848901b20d4c47885190c12017422587c713fe35b4383898c86a70014309835312f20df42f1870712fa35e44c64353800a1464246848f091203642a88707131a1ad4511434f8e0a1c344c6802912990cfe384800a8633035c2fb40e9931203a4166c70900090936381898c81d326242d2800b8e161c0c00540c9880a134430e84c88017036400580e906b600a41d883ad07460ebc3ed8d53003e238c36389ed0af2190c52d80c90c76364c40b810304990afe24c85550b6d03a638783e712b60364005800501d200020f1c33f1a550446081869314ee15dc21784e481ab1bc437783d1108d02761e580d4800b0f7c4aa8575076e0eac46e8941000a0d3c04e811106c20a9431c846306260b4204ec005069e296c228842303c6068c04e8241003506962888d26800b15d46f58005095102a618982ce803707cc1fb841d16dd0016240894113260d3c1a98955003602a42ce88dd000a06940e784730825073e15f8312834b12044a0899306a6)))) (q (q (q (ReplayFast.packedGroup 6 0x1a7203ac6b70d72148a001c331000501be1128ac4808b11c4236844c80270efc6ea400d8176245c009800d0255004e05d8c3c801b01144808105064a02ec48b8075120e21cc38389190d6a003435686af06fa239415e8013121e14542a880f102ca24440c1806f086e127c56a8573044e08bc09381e709bd03ce3038b5c80df27fc03882df02ea3072009c00d06fa239420386af0d5a1c1c48c8045020a02ec48b813b00de03cc0bf8013021905fe25b804512020c9408280bb122e1ad415e8075120e10dc28c849f175a1f1c3e883070f221cac1e9804b0182089c1a28bc509be049a060cbad0fa21e44025877f00ba182c2cf8b0504f20c3406040f38e0e01145b080708183038c2b84071877a101426885430c3a12aa037c8e5008a240403a8c6d003e0a9c022810502760264009c4b7002634c4079400d82fe2394006890f0e0e2464022890100ea04143098af91c16178c48882a700e231dc1de81d9080a13441dd801f0ffe1884655400d8176245c38389190d6a041403a855101e200342bf8c6900de08942128050801b01d405d8917008a2404082851901e2184c0c189ff137e1c1c48c890710e615441d5801f0d6a0c9406c86290c5e18ac0608a03036a08940068a010e9620140f18dbf184906d617185d90bbe1a441118cab0ffd060e2a887870fba212c5828db50e5a27c20bfc707008a24041928105123202ec48b86b5057a05fc487826f00ea146402e81b50a3a12dc0c184c101c202641a08a09195e11940e58422836b01144808075020a24441538b6118ee130423d801e83070c9406c851d0982093c04c8c5b19d105fe0228901020a02ec48b8075120e21cc28a80f102ca127c56a8227045e049c26f8bc5190a2ef2093c05d0c160c9406c814b19d21d3c127827109221292022c0bb122e01d4082813b120e21cc093890f091a14542a8870706e6246435a83ab01b203c41db801f11920c746fc8a5511ca0914087860b00ba052c3a4874b0e9e1d4c4ff89bb138e36bc3928807008a30642ad862b087a09ea093c0bb187a245c1db88c906e61c1c03a817f024e026428e84b70bc6282465781330846119429f844f168a0d040cb83ee82ff0dcc24883bd0982382c01d854d080a138c30e84ab072213220b2c515001627d20aac24f00ad054e24884c8821b0eac481410580ea054c082890f115604344728155120a0dfc383802d120a1c1c48c86b50aa2241c439869f0c9e01bc317862b024e0264289849f0a4a288c2c18dc10a022d9c67b810f12020b7c415406f8d6a01ba0aec8530fea34ea0aac3b102a5047635487e91386077459585eb023a106a0a6c6090872093c35484ad09961f743f187e9138607743b48b2b0bd6047422284490b8a170c24c80550b01041645581530daa05340828918829b054c0a68029120a1b9c0aa824d0a52026409389e11412119c0e58b45084505561bf85290981054e48b839d1aa5053607f812b876e2322086c0bb021a01a403a8c3d024f1c1c1538918821b02ec08481058e0e293448240758382093403a40bb8e060e7448c4075923200a448240678756104c1ec801e80bf05fc08284e0806709543b98452800b017c292837500be04bc520800500662b5c13f83948067017c1ba80bb15560264131400580be0dd405d80670516057403a814d00660a6400284f716cd001603a806700be06fc002810d15ae12f437d8422821b01d4033814d06ea017c05d828b02ba00cc27b8298817701d402f812f06ea0d74155815280cf01d402f812f06ea05b45eb806702a62aac12f810d04c5001603a805f025e0dd420780bb02a62aac12f8263000a043604981cd01322d9a002c067000a05b205dc05f081e01d4097837517ae0aac002835d12b901d602f8525025e0dd456384eb0d36026456b405f8116254c1d6810d06ea022c4a983a3127e1fe4095805f07b6208419a82570d9a0fa44888b6506c601d411d88b905b22da456e856508fe2e1202fc10d0116254c1ba833704b60a4c02f893f074a244202fc10d06ea0f3405d82571ade2dfc02f8820821b022c4a98029134102ee032806710420cdc12b408b86ea022c0978a3b036a060c0aa408b82ca275c093808b01760cac383823f046e0434410416586ea28ec0c181b502da06d40b2832a836b022c1ba828100ce08241b541659476060c1ba81650e0e0dd452a801f148202ec0da83a902b506d62dd8d7916d1056e71688e282ab14940b6410d9af2205a045c9d706ea022c104840900ce0432045c375011604ac0ad83f1021b1aac14c408b957e0dd4045810d051e0a640aa835f0d5605b20cbc035090904361f881f701160dd40958165095e0a1c34c894f095e0a1c34c84850bb5022e0458285095d022e0aa8339066e01941088339066e019405d810d10421494045410d8c9e1814086824c8177146c110851b06ea02ec033828d09da118205dc44305d1012625d8394807310cc03e803906ca0814007864100922bcc55980bb04b9065636680f71956041c1f583ed03f62d420a1c1db012903362418520815b02b42be85b2815b02b42d940cb877a1762056c0ad0b6103061dd809516521bc41a6809f0c2e0b945ed406d83861692004c6d507560edc64989470012238a025c22f01da2c12015c3170c260df411e82d1052210fc255401b832a0fca004ca5b0012) (ReplayFast.packedGroup 6 0xc9412782df02aa335c17787751056212c3cb85c307a6016c67b825b10be3704132413789fe140425e81bf0845041600e80c911c613a401488cf1c5a0932064c6d50e0e2b8202fc05f00e31b54570405f8e0e093447186b5003a01c446c88e30c9e229c06c809902b6127c28c851d13c212dc504858300be151c5114071803a238c32786b5034e231c45380d90182234443585150756154446680711196093c24f8cc50442288c31582ec80e337e41ec833514aa136c08f8131154d007606081a7118e23444358491003a01c445383bf0e0e0f0c12688e3086e382c35a822311b101c600e80c10982124436a8dd307862b8200ec0c1098212441de81a7118e089400e8a0d0656374c305802d038e1c1c2058647119e09141858681173e09da00ec8a7077e0ef424880c109820074383807111b2382c10880c880e3030438388e30d6a09341de849109820074112850511a221ac1da80f1075615442bf824104722804466862f103a201442e83d9064209a464188da803b03040d385431ba6382c45388d9003a01c438388ce818303041bf83be8183030408283730749041606081a70e0e0e0a060c8e30052233c12681a7118e03044718029119e0dcc4658c6d119a229c28c813700ba0264127832501b2081446c80f119d2043c35784ff0a021a6c34984bd020a0e6c1ee8422840b147425b820513c228240088d3109c2110429a8318879b089c26f4071914e238c01488cf034e231c468886b00e210dc38588e10d6a088c12640c191c600a44678373114e232c19280d911c600a446781a7118e2344038824d086e14645d687c70fa226fc0d8810d0f221cac060804b044e0d1442c8bc509bd0e864088d3a834f0efc12681a7077e0f341da81d50c260efc1be83a1079a23641da82c5053203642a8870711c61ad43278d130a0a056c24f8cc5144618a40a4858306ea280c017881d013235ca1e6c3bf06fa184c38383a10bc6382c0ad83c3877a130401d820709550efe467802911c60e963818ae087430e841d1c33f11c10e861da823c873b14643a6814e830f110419e8973030e17da1a6c185032a0c741a683e2872b230c00e89968557182467e426b84d60aaa1c8c99f0d6a26821c7caf5190a2bba18bc4370f8e2ab209bc137114d0bae17882eb04f503e6636801e80f701ec07c40d38d2e034c4a7839484df0c5c2ec400d84de003200dc01b00190a26144800c83ab075400641b5836a00320cac19500190e2e2f8800c81f303e40064039807200321c4c493001907160e2800c86230c44006438789360032031c06300190ac65b1800c8087010c00641eb856207aa1c2c3fb00190dd61e7800c86d711bc006436385620f0a1b0c38900190d2e1a5800c82b30564006435f86c20032091c12300190a5614a800c80e701cc006418f831e00320a3c14700190d761588a4c869b1a3c00642338466003219bc49700190cc61588c3c863b296c006431b96aa003218bcb3500190c4e5b8800c85f30be4006418983120032183cd3d00190c0e1588ca085e7118c00642e785ce0032174cc6700190b9642d800c85c7294c00642e1883a003216cc3130019084e109800c85af0ac417942d596ca0032169cb27001901de03b800c85930b2400642a5854a0032168c2b10c890b3e31c800c858f0b1c006407d80fa0032151c2a300190b1618b800c84870ac412140838562020a161c9c900190b0616b800c85570b4c00642a785aa003203fc07f00190a86320800c853b0b64006423b84760032120c2410019039618d800c810b0394592402581e21a1435d84cf0e360094042429b8ce214b42af8827053a349c32c4293854200320dbc1b7060509ee167800c815714f4411863480131b5400487da814b15f405280ab04f509be150826e852333dc02d8dc10afa1952147c28f0e062312147c029179d0a36618800c8323184c47e40a98cf20b84338401b94b6006c10083f707e606441508181032602a4080894b09ca1a4c2dc41d38896074c222428983fe0b2c17d8a5b08220da41198824847308e400642878032003c00b841e810f142c04342038d4e080a142cb9f19ed0a062748b610dce13142994271849a1c1c6bc89ac847b08f4006425187f213141db88a7117622c41288cc503aa0ed4006426f94de024a12fc4f70bc509762c581ab0b69096e2aa8c5884af1714124887a84ab12e413183a084a318a43188d350019088e2a88519175a15cc3e487cb03ae271c403882f0ab61b7443e862b0642161c21e8cf68443154435a860b00ba146413d87770efa1de44e3880b105e156c36e832119ed084626a86ab077a10cc01d8405090a188458640c9877a0322103c61d0809081628e84b7177501c6248807083ab184c1be831703aa08f414c802f09b105263148631005700ac00640eb83be03ac22a8c85029107de2a886dc83bb2f846cb41cf8e46329a0e6c4390f9e122c3528c970236094412984b4838f0ef42488404837f02340fb81cb04e506e61f58398836b1a6c34984bd097e0e645b88457054a2d5400741af8a0e132a0d3c70b11c105fe20a8599085505d60ba85b682ef161c68841758a6216d204ec6bf013902162c084530e4e1d6c1c38085034e05da086c1d707a60432095c4bb096e04e2093c541038e081a086c117035e16340dc4105838e168a05dc5cb0676)) (q (ReplayFast.packedGroup 6 0x3e65a7801c81cb068c00e40d5859e0e2a064c335090d02e62b3801c815f0f2c1bd40ad858a104a051c5c502bd020e2138580801f0cf419d800f0136020c412409b8e0e0002041c3b1001e0cec19e80010e0620ea03dc0c912b1003e0d3800f00021c1c198406b83820002007c24100fa03f403581a3033214ec1c982c108fe0b3c0074071862208ec13d406b834e07f403581fb0ad601ec4ac8001020e0ed4149835500e101ee00081fb0ad6041c03d835506ba0a4a03dc06b0ad60d74038c07d052609041a682c10542003a036c029001101ae0d3856b05521a5434c806b0c4e07f419882ce80d715ac32f8000805f0a4c5c884e707320404175402d86be01ea00dc0d9036e06a4653400d83fe0072000c01b078e1c2c03580010036149406c83c706fe0cac2628009005a00bc0fa83b5065614940fa85510c9e0dfc282802902760034432885d10c621843bf89c70f9e1fc440587f5026a377c1d583b703ee007c00e862b03fa084c3fd824f144e0f441e98291015900be0048d79072100363278c1d1906155c2c1899f12ca224c6eb83bb005e0edc1098413003a1fec07282d902b6043c006406b80360cac0048001078e0dfc29284c5005a019c1958525098a0cfc035806d076a09c2036c99f0c623312035c08b0646184c1bf82c5047a0c1c5cd82990b96058413682f50825006e03680010036002436a84c5005201c40418491005a042429983bd06f22d841e283b7003a07fc051836b028e026c0a982390482023c080806b025203dc0b340a383fe1b5420882fa81370ef4248800900520dac0a380c71ab6116c33285bc810701b41264071803601b404c86d50002002401480830a1209344a981e1078a01c404d840d16cd01c603888ea8107093400080830aba00740ff854700121b5401482fa81370de40f08099038604bc057836b02da09cc26d808f016602e41354083813209340f080090daa000401488eb078a020c4a9827f013601c648e83b718da00740388932813700a436a84c506f204bc56b8b670d3610341458bd70512042a041c02911d621fc4a486050c9e1a7c35a86d5027612b421c858f17422fac2c88083123a0de415687dd1096258c044855b01ea0d0c20d876315160b2c087820d0a95020e256864f0d3e1ad419280f3102620544e3873d10be156c2e180d480e30c740ff81c304fe0dac41280fd048201f416081a306d20b92036c01b0daa12241bf8001098a00b4000801b00120264036864f06fe09fc34f85510d6a144c662849f0c5218c4511858309f614046c1802f0d2604b417083ab076e104c00f801d012a0c74174824108ad01b61bf84c518721a7c2a886b50c9e331424f8d790c0a18bc3158a2312ca16342c3852d0ece00bc0368a1b0c6235e4449896506fe1b54014813b076e375c0f68213013e1fec0a4827300ce043c0ad406d8c9e1ad4401880913fe1fd42ab8ab70ced019e6bc88f68037006c00084c50952002200dc009005225641268009005225641bf8001098a00b432780990d3e25c444f813b0a26127c6bc899f00d204dc47e810f06b224bc127832518da0b7c02b8cd70eba1dd43c387dd100620ac3cb86830b86299c42f8557183a05dc1e980a305210006036852900360004385806d0a52019c00d8001049a0dfc00484c11af202644cf84b7195e282413f8ad7025a260c211853f107624bc05d80f880030024014800112b101b600d80090052353a033c01b001200a46a7801b001200a4294806712b223ac1c0809b0fee0b346bc895307fe01b40b540678e16006c47e809b003609c4034899e80370024014801b0a522544195837f0a4a38ac6bc802c80371b5400480290036019c4a8807106b607fc17d4067849a006e004801b00ce0424034872080cf1b54244806706fe1302033c01b11ea00244b0888f0daa12241bf80991af2264409b810f025e056c493406580ce0ed4170402f83fa020a00dc01b0daa1224032837f0982026465781bf08462d140178083876e007200dc6d509120194004801b00ca04ac0418138805f03fc01784e68257151c102802f0ab20072017c37f01fe07f4677816f09c228b4017806b011a02e4059812b03360aec0c5413980121ad409c86dc810701941db8083003904e600485d110a9020e1bf86310c5203fc0fe8cef02de020c2bb8567027201f40078199070a062a09cc0830ace04e418e838700920ee41a041398316066403b806a8107010c65b8a2d172206740e381c50315006e1bf86b50daa23dc2608083183a21843fa801b1a75020e1bf84c10c0e193c35a808302721b7442987f51c0504e62ac82050b52169c00e842514ea03fc0fe882f02de1f2c200408386fe1b5400dc631076e007467780ff1bae0c7400d8213070e04e4410807d063d01960048065010618c40a1416b84be32ba0a1c3b70756007400f836101fe050a041c6b50dba057404d406581160dfc2a38559040a276c00e80ff03fa33bc25981db02d604e45ca80650392066c1b0847d010508162a3855909ce03fc00e41c780920f220d3c0d904310416081834a816b0f041464009816a2efc00489ac81930c143188c1e818314345c6401d803a0e8a02fc1c103ca16ac299401d8182069c46388d110d6007402f80c911c600a4467810511b6149404c824d026e043c0ad812f1195056e32786b501b2) (ReplayFast.packedGroup 6 0x3644a4887f00d617bc458864f0d6a03c402e83310a2e0edc16583ab006a0044053814b021e02dc1dd85571a82219442e86db0efe26ec04480391b86311c02340b7866a003400584c505aa05ec1b683670da2136c3568073028e08b41cb824102860a5a053c5170d6a1d243a5874f13fe26ec39287f5167e01bc39a4035803a1d244ff8234803b145c02e8c6115850046180830d07aa07bc2ab8d4d15850036005801109220cfc54882cb06620ef426284c7001a0184368815f097a02ec412824100fa014407e80351162060400e85250b2a14d40ab84fc801b0044262800b098e13a448e800d09220cfc54882cb06620ef4475887f06d601cc0a38153018e0894018810108f22b540a188b101ee0602008c00d09220cfc54882cb066225641de84c50a26127c008836b00e6051c0a980c7084a00c40808479028606140c081d101c2286c5058db480230cd422c86d102be0324063839f0a6e0b1c16482a301a60602006c491067e2a441658331077a131402f80dd001a04241b5815300e6051c0638101006211e40a180a7081a0612006c4c50016124419f805f09822a4419883bd070600440068241016e05bc0a340dd898a002c263833f0596017c26085ef15220cc419a80dd06ae0f942de883f026a12ac17980ef8286063a06ec491067e0b2c19883bd05aa2d84202840b04ce04d2040c0810d39032e25681ae810303741cd406988d62562008c33101dd002e09182cd06620b2c54880691162064c06586130c0a145c0058377010217bc0f48353069e254c256843901e61f7455c84250bb6177c34b836b02be2c3a005c099059a0cc41658a9112b222c443f891d01fa170434b800b12a607a4698801109f6050c1ef840d02f9002e192851701e20364256800b023610e404486d90ec5049621c8a2b0cd60492091c33f12b2064c30983b515220b2c14a8123029a057c188836b045a01fc14e4123867e04ec19f82cb020e048c19a81290735048e19f82cb020e01a44ac812312a62a441da80cb013222c428a80f10326184c48e8183137e03f434b8699073e0e6c17883bb025e024c0bc831100ee043c14e8503025a0daa07ec4c50bb62e6c0a38425006200d407e4123916221fc274816513ea24743f08377066a355408381291ad101a619f806b00d2254c28384ad0326032c30989590aa210e409186290bbe10940ee4123866201ac034895312b2141c06c8551019610e4256849f109e16142c585831af218141c081930c26252443f8a910596041c0c689bb138e132c0fb84250d060dd40148cf106d61a64323815f00120e7c0978129087e048a0c6c49f087235e4302850710261f2441683fd0182109c0c64193847a0cfc19840cb8c260cfc4ac84ef077a131406588b100d60e040f080690aa2144c24f8dd312a6101425686470326014426c8425092a132c17e8b8f0fc5032e19f80cb03270cc411e40cb8c260cfc26280cb00a213642128031006a03f4198836a81fb25641db851701e20b2c0af8181003a151c0b781d109a6282c57a40f781fa03dc412418d81520a6a0c5c50f0969061e0c68480803b066400e4185833e00720c0c1a1003905f60ce801c82df104400e416d83e6007203bc077003901f603e801c81fb03f400e4103820600720b5c2010039059e2bc801c81ef03dc00e40fb81f6007203fc07f003905862bb801c82bf061400e414d82fa00720a4c1930039050e0c0801c82771b9c24441398dce1b4a09bc6e7084504d6373866480131c04004412f87da0022096c59b001104ae37e800882530fa400441118e0e0022085c6cb0011041e3668008820b14340a640f38d420ab2077c28915c103ae25d818681ab145407540bf86760e22002c00504a9002e285800a817b003c1b140b785f62b82047c6a50555023624883c281171a7c12b4073847209ba038c6a713c501b634f80f280c31b44336404386760712000c371000100e628b80ee805f022c18a402d8b920352002c0050a9a13a45b04029847a2bf2007c06d0e060ec41fc82cb075e0074016800f075a0c74624802f05a601cc0be8093005200043a3810a805f0ec41d683af07f20b2c016802f003a003c18e8c49005200243a3810b032a15ac41d807d063e0664049818500c2311423c8336805f0fe416583af003a00b400783b1075a0ac4017830f125d00be1fc83ad075e0074165831d0762116c2328233107601f4152802d001e063c0be8071005e3124169808f05620d241fa8a6b063a116c23282331076312401c402f875e00741d683f9059600b400782b1020e0002016c3af003a0eb41fc82cb063a0ec41ca84c5025200b441d807d022200bc22f82a50086025c046817d03e20e5c0cc81071485010e1d683f905960ec41ca84c5075e00bc22f82a5003a0c74094802d107601f40388038805f0eb41d7801d07f20b2c18e83b1072a04a4016883b00fa010c0d0802f016e02fc05e831d025200b441d811100fa0d941528393071a311417c8104817b0ebc00e83ad07f20b2c18e83b1072a04a4016883b008600bc05e807d025a09ea017c31d072a04a4016883b00fa068402181bb012604ac65b802e8073090401c412d87620ebc00e83ad07f20b2c18e8395025200b4120883a82570e541fc820b03c900b619e802c8253040c07d883a82170a4c0dc4109897a032207fc3e70011))) (q (q (ReplayFast.packedGroup 6 0x11a010c3d51bea04a43578b32802b004400085ad004223ac0298023104a005426e80cf00a1014e00085ad0a3a2d840088491077a102c20281e50a5222c44a984e3043e085c48e847b00a217645098933085a187434e8c77021608b2011c011000216b429488b103ca0cfc2198051048201ec5cf80bc802b004424880010b5a14745b083bd080a102c17b833f002a12ec25883390d3a188409a810b161608b40a980530541008600085ad0a3a2d840088491077a102c12284050c8e008c0f2849f067e00840198671123a20ac4df80568047182c475833f0662008a029c05302a5016e0088491000216b428e8b61077a101432381e5093e0cfc4ac80a90cee13bc18088ea808f1dfc023405389ca18740f54047800216b429488b100ba182c008827d044a0142019c26301be04ec09584c28047004400085ad0a3a2d840ec8443077a2a64412833f12b2018c1b583ab00c224ca010c33f09de2562008c0010b5a14744a984390c0a13c40f2849f067e256429488b10a0a252443f802102320454011801109160694295852100a6050409f87bf0e2e074c15f8803101e270c3c8832901460d1a008c023000216b429488b10a3a254c08c8011069210e430284f103ca127c19f89590a0a252443f87c70f961fa44e1882f16560ff402386470bce19c42f686770b8a18bc21e8032808f00042d681e5093e14a4458833f12b21414302851d09e2254c21c87c713860ff43f48b2b004604640088d79129221fc02d855f00b2079c023841880b71f2c40385550b62011e6d385830013041c0948008804700042d6851d12a610e430284f103ca127c01186510f8e1f2c4e1882f0bda0b7433b4023800216b428e89530872181427881e5093e0cfc4ac85291162141406081a5175a1094011814111d6011c41588350fd2270c4058b2b07fa0afc0bf404785fe016c0544021800216b428e89530872181427881e5093e14a44588505008e00843288d0b0f8e20ac0608bad05fe02a421288eb00b718a41ba404783ae162c0e74021800216b40f285291162181428e895308721284278849f067e2564282894910fe14ac3df80210f9e1fc4405818b034a13cc27a868d0d0a011c40989c704b6074a023c0010b5a14744a984390c0a13c419f895903ca14a44588505129221fc1fe80a30f020afc12d8145147e215a010c87f0a561efc00880010b5a079428e89531af210e430284f1093e0cfc4ac85051292206441a83fd075624cc08383350252008431786710c8e0e6c09380088043074c3c08b22802300042d681e50a3a254c6bc84390c0a13c424f833f12b214a44588505129221fc48e811b192e073425082530f3605e405d8179036e1c8c12e400d83be0e3a005c4ff039604da000c001098a0ed40344001808e1704006800b11d603644a4887f099a256400888b100d61544289849f0002254c256843900b6213c1d589bb0b16161404480cb12c603d41a28343084e1cf403a86b70e2e10f405384528003003404c80470d2e170400588eb0c0e149400084fb123a160c192824f040632ea008c4cd12b2003404c80470d2e170400588eb01b2252443f80f100ba145c01085ef0c9e1ad41db83ab0021008628b805d01e2181c4a4887f0aa2127c1ce81d700421a1435b86b90dae34dc6d78427105a10f459d4021893e154428b80f101b2252443f806f0b0601e44dd89c7140236bc315825b004101e628b805d0132252443f874b00b6052c4e6895280db03c4036406f8aa203c42d8884d100a18bc315806d9376008450040118022254c0f484ff09f6043c2c1814b1a9a1bba008c64f006a145c02e860708723654092808f1742021c00884290101016e28987eb0f92058c060842700f1011e262846b001623ac006860701b2252443f8959008e2474192824f00da1544289849f014a2d5c0aa81b300b602dc4a984ad08720414427842708520eac03c811d0a2201bc3ba834504ed016e24f85130aa2093c662864f0d6a0af4317862b14462f6c6e0828500b502de2748047123a002c475800d10fe2564127806d0a26127c052815516ae06cc2a880b70eee20b402d8a67017502de0aa8b570366093c192860701b226ec0378963075603c41a281210a221d043a18277065a1ea43ba85c507ae270c4d740a58aa2181c3ca87990f360edc03787250fea202c0788a670b62286c0d680a480db17bc00588eb001a02644ac8047123a03244a980d303d201b41da89c7049e0c9430380d9129221fc32786b5144e0eac15e83d30ab60eec49980710b86037408780b709fe140443288630d361a4c2c1877f0736016c0b8821d0abd037651383bb07a6193c12780d9129221fc0aa82df0f2e1dd442f805b0dde30942c1852f09f6360c1b58693097e0c4c1cc882505ca090421885dc81a7036440d88150f3a217c0aa810f016d032603689c7064a003400588eb01b2252443f84ad087214242f7864f0d6a0af45d08beb0ab6179439e40bb875615ba036c00d001623ac04c80d90f2a204c42e8155021e02dc4a9843900da17ba05bc1e90a02160c64380fe8103277c197406f937636bc0378a00808f2564023813b0101029e67d878304920a7c10a40798872181c40987c907fa01e40b94081801600341da84c5075624cc083833502521a7404085450d5a06d2023c34912b2002c475800d0c0e) (ReplayFast.packedGroup 6 0x31a008c001001e1244126802106e61ac421784e90a0a044400283490022004c00f8327002e1afc461807901e2182c02e801b044a08e4120834710761e3405280928037127c02e860b01e2036402884ab084a18a402d844d1a8e1f1c3e887c9060227fc39589bb03c6052c07380c4802f1244126802106e61ac4217897b002712441b986b1077a0f6416a8a5509f200ea008c001001e1244126802106e61ac42178997002208e41208841026225fa008c49100420ef40a3809112f5003e0008009001e0932004c49100420ef41bf86b10b2a374c01d808d08b6002411f8434801f000408880210022003c1da88c301e21454009851f11fa10dc2d04013925e0004248802106fa004c11f827503f201442558261006210c4168806b08ca018c072401380020a044cf8971113e008406c8491077a13641128237160a20ec3c3878f097e26fc4ff809d0e52202c00d801f18320cf40a1869d00261acc53b802d08d20e5c1dd816900ad003e010800e8023008400081d50a3e10dc00b801d118622a430585510d6a144c24f83ab003e0044120805109561094314807b08890076010800103aa131c274851f086e03c4011889f12e224bc47e860b175a01f43e387d103621cac00e4023800203c435a83ab003e004412080511b0e12aa008c491002201bc150807f052e054c03a814308f2061200bc0210002075428f843709220ef44938997117623d435a860b093e146402e8bad0f8e1f440868791127a012c00b82410956051c04385470045005e0108bad0fa21dfc02e860b12c2124426c806f044a210413c859f01861672008c491077a004419e833b0806107c0144011877a00440778061002d004624883bd00221b3c3688073050e100c014c02909610046008845681230cd41ec80f880df00841de806e810f176c2ec84250c5231ca03dcc710db901be11c8b9a80c703a422840578776021c04a402382be008c024c16b02da025403d402180de0082021c167016900de15082cf18890086000870b0002012402188c300420ed41d582a1059e007c33f86d1014d008600080490086230c1da8153085a12ac01b84910002012402188c3077a024411c85431066382c1db83ab0d5e101c07d801f00420b8a024c491077a0dcc70586b102220234202803b00ae119430e8009049600dc24285f680870004088806300920ed400080430c52093447e822b060a023e3058cda808712441de837d1c16010c358404980c612441de84ab02a600dc02482430a86085c10d8e0b16c216f435784b719a611043108139026a14e429f8a2d012e34b427e40498956054c01b8491000209341de837d093a178c70586b100920404202803b08ca18842fb833d076a007c4978c77133d018e2488001077a018c15082cf0122023c05384410da201441438542811f007c35f80010122124412683bd12f624bc47e83cb011d029e053809109220ef405f84b1083e018414340a7886609040284091892208f41be8e0b0119018e2488001049a0ef4255838b00c6054c11c8543085a040402484371c162d84357809119a6110400f83ab014e24ba048c0d101ae0cf465b84fd003e14d40c383ab0122029e47e80af074d0296122898e814702cc13d409f8456337a049c3bd14fe164a02bc3bd081610141338621026900161b78004809f157c02b8247009d01de03b8208811f135c04e851900ba0c5a03bc0770585011e1b783d9008d022617082a680eb05b40b582e1012a024c1498075054d005600a8412810f027c12c403380fe00ca042c077041100ce53b8032810732dc0cb8d24802b005404a4081968a002e00584fa80fb146402c81e717b2122a02dc05903ce01f2023cd8514aa016c0de804680fb053c5e5844c80f7024c149839680f31c2c47e407582920e5a037c09b000101ae0b6804680d31c7c2bd400f876a265a000c00f0001007628a805d003a2b5404280cc80b70b141b7841280230cec008402382be008c0c2809505920e5a01cc51501e20364415882d13fe26ec500817712c6134c01c82290105015e2af8581022636c2029c16100fe0392023c16b0125010e202861d007500ce03b807d012a0c4c41d833d02861622016c30305ae10ea011c0770309005603b80e480131244103815280030cfc00085ad15220b2c198800901f6040c41281890029002619f833105962a4400480010b5a0084011822d161605842734023805a1b3c0218049094d008605c8a2c802b0cec00886cf06a10046151804302be0e7a004c33f12b20eac19f80010b5a079428e8b61002214a44588953002a046c48e803311d6043c49980090c52014c0118153104a13740754009800216b429488b10a3a254c00a811b123a043c0088933066a0cfc0f28b61006623ac3058119093e256443f8057008e0c341ea80210ce2191c02d88651bea04a40838009024e0e6a02dc33f12b200042d681e50a3a2d8400885291162254c00a811b123a00cc475860b093e21fc4a4810f023204544998057008e0c3401086710c8e1484241805d0efe09e412285bc804320ac4ff8020808f00042d6852911620cfc0f2851d16c200444a980150236247401988eb00ba182c24f85051a8e011c59d4057800216b429488b1067e079428e8b610022254c00a811b123a00cc475805d0c16127c282830100b6351c023c837084a)) (q (ReplayFast.packedGroup 5 0x2c4460b8c9b073a23f417e804d06fa08f414c4007800a03c4385892f064a25c444f85190c0a127c6bc80d907f2004447e805d18da093c56a8ce9045e089c08980068023001401580110c52007c1e585ae802f001428c8605093e193c06c86b500320edc014802d00ba008c00b87df0aa23314511862b006200fc0208877064a33a2018c0050a32193c6e0806d105a33da00bc0050032008c35a85190c0a2584447892702b60c9415e8113002e1d243ba8787178a0a0c02583cc8047001435a85190c0a127c32780f112c2223c493815b064a0af408b80230b8618ac1d08070805b001435a8519093e193c06c88e710de23b447a80f10aa23314511862b0b1a161c296802d17b630942b1825302a100b60f38059073900a6008897a803b0a8403a401585ce0072005c005013200541b9800b00520ed419f81f48053001404c801506e6002c38581f51af20edc0148dd7003b007400240298e16011c6eb401d87b2047a005ccaf096e14742f1800b010214fc04183ee802b001400a8099003a0ed40144015800a026400e8015076e00a638581f4802b001404c801d0ff60c9402181f50d6a35e430288bd12ca224c28c8dd7002a00440338a27057a056c1e981130032005c3a48775178a03341414017800a093c32783251386005c2e180708033001435a825b0c5e057200bc005056a03640108dc1045e1dea008c0050c260df4162823d00220c1c2098299087e028c04a4015800a010c6bc81f51bae224c30286b50c9e1fec06c80e101da038c1a2801500ce0a0c3ba8777138627fc4e3807102ee096c20d4015800a184c1be82c5047a004400b8015060e104c14a80b905ea0064136402382260364076813d00421d243ba880302ea013a010c0050c9e270c4ff808b02ee160200ec4b70a3a020432e401b813e23f200bc31b0312014c07d82968027001430287c9100a20b442e80050d3e193c0bb849f1a7600f433b82ff0c6618b418485750abe2f6c0d58ca6802308f4035804902920562007c0050c9e127c1828676801b0014327837306fa24bc47e824f04560c1430382770ef220bc24f82b680130df4056400580021c2c000849100420ef400483730d62004c248800906e61ac402f8005001e00341db88c3162201e2006c00f004233744cb88bb11ea1564006400980120ecc00740098012008400781d50a3e10dc1268011076e230c47e8bad17962bb2008c00f0042265c45d88f50ab2077c2b9400f801e124401083bd00020dcc35880110027374c202803b08b6187406340118002003c248824d06e61ac40028021077a00441da88c300f208ac18285a1011e10dc314803b08b6) (q (ReplayFast.packedGroup 4 0x89411582b9046208a4415883703221cac3f280250c36000c0348038800f0014302849f0c9e002c06c83f90e16001c4598867118622ec35a80190a2615446628251144618ac454858d0b0e3704296852319ee1d9c415882d106a26ec4058963076e286c010848303da015421480f50142009a003c70b093e002c00383730022265c00480d507522432004c00500161c2c008899701e235e44cf8971113e001c1b98605093e193c06c800911fa005400f86bf002e34ec2d78c8b106e0eec2c1872b01b6007200bc00500ba03c428c8605002e153c238804518ae134a00bc0050c52036432780f10d7e00d428c849f002e0e3c51181d10b0600c430a801d07c2102403b401d800a026420982e705c21a6c0998502802f001419380f101b2151c2a480b10156074403585c317822b0c16d830d0e9614844da833309060d1a00ac00506e61c2c6fc833507b2024401984db16d600dc0444011800a002c00383731af20edc0048011002e03c42a883ab071e007c0e8833507b2005200bc3b706e61c2c4c88db3066a0f6404882d505ce00744484011800a0edc00383731af223dc47a8cc5075618a400f8075066a0f645b5806480130dcc3098047058a08f4017820f052a01ac1578009010a09ea003c0050e1618143278017132e03c400381df0aa6) (ReplayFast.packedGroup 2 0x4088809b049a001c1da8003051e230a001c00700160ecc0028605076a35e4385899f001a000c5328009003623f43bc882f001d00266c2806b07b20cd42098b6b07e1000e00285190c0a0ed432780d9113e25c44cb892f002603c419289b513760d1c60c84a30566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h26 h28 h30 h36 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3757,(R u1 Z7 1),(R u1 Z7 1)⟩,Z798,(R (R Z1631 u28 28) u64 64),(R Z2646 u123 123)⟩,⟨⟨(R Z295 u69 69),Z3910,(R Z295 u69 69),(R Z295 u69 69)⟩,Z999,(R u101 Z1940 101),(R u57 Z2922 57)⟩,⟨⟨Z481,Z4000,Z481,Z481⟩,(R u56 Z1189 56),(R Z2221 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z631,Z4118,Z631,Z631⟩,(R u124 Z1440 124),Z2379,Z3524⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3806,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z336 7),Z3936,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R u36 Z2029 36),(R u57 Z3011 57)⟩,⟨⟨Z515,Z4037,Z515,Z515⟩,(R Z1233 u120 120),(R u124 Z2255 124),Z3328⟩,⟨⟨(R Z703 u94 94),Z4146,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1499,Z2432,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u114 Z909 114),(R u36 Z1822 36),(R u114 Z2798 114)⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,Z1105,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨Z551,Z4058,Z551,Z551⟩,(R u30 (R u26 Z1293 26) 30),(R u101 Z2317 101),Z3424⟩,⟨(R u71 Z740 71),Z1558,Z2488,Z3644⟩⟩,⟨⟨⟨Z178,Z3884,Z178,Z178⟩,Z950,(R u101 Z1898 101),(R Z2853 u120 120)⟩,⟨⟨Z440,Z3978,Z440,Z440⟩,(R u7 Z1139 7),(R Z2166 u122 122),(R u128 Z3187 128)⟩,⟨⟨Z590,Z4085,Z590,Z590⟩,Z1384,Z2356,Z3455⟩,⟨Z773,Z1584,Z2594,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,Z803,(R u128 Z1641 128),(R u36 Z2657 36)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3918,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1004,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R Z490 u90 90),Z4004,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u56 Z1198 56),(R u36 Z2225 36),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R Z647 u69 69),Z4128,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1473,Z2388,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z869 26),(R u36 Z1727 36),Z2753⟩,⟨⟨(R u7 Z341 7),Z3940,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1064,(R (R Z2058 u100 100) u120 120),(R u57 Z3015 57)⟩,⟨⟨Z523,Z4042,Z523,Z523⟩,(R u57 (R u26 Z1244 26) 57),(R u124 Z2265 124),Z3337⟩,⟨⟨(R u7 Z710 7),Z4160,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 (R u26 Z1506 26) 30),Z2437,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R u36 Z1842 36),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z402 1),Z3961,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1112,Z2135,(R u121 Z3142 121)⟩,⟨⟨(R Z569 u28 28),Z4065,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1341,Z2330,Z3432⟩,⟨(R u71 Z748 71),Z1563,(R u121 (R u114 Z2519 114) 121),Z3653⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3896,(R Z189 u100 100),(R Z189 u100 100)⟩,Z964,Z1905,(R u56 Z2862 56)⟩,⟨⟨(R u26 Z452 26),Z3983,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1161 71),Z2170,Z3225⟩,⟨⟨Z595,Z4089,Z595,Z595⟩,(R Z1391 u123 123),Z2365,Z3479⟩,⟨Z777,Z1592,Z2616,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z825 1),(R u128 Z1652 128),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z322 71),Z3922,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1018,(R u101 (R u71 Z1988 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z494,Z4009,Z494,Z494⟩,Z1209,(R u36 Z2232 36),Z3317⟩,⟨⟨Z679,Z4132,Z679,Z679⟩,Z1489,Z2401,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z881 26),(R u114 Z1757 114),(R u56 Z2768 56)⟩,⟨⟨Z360,Z3945,Z360,Z360⟩,Z1076,(R u57 Z2074 57),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z535,Z4049,Z535,Z535⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3384⟩,⟨(R u7 Z720 7),(R u30 (R u26 Z1513 26) 30),(R Z2456 u64 64),Z3615⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,Z932,(R u37 Z1876 37),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z421 65),Z3966,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1124 u94 94),(R Z2142 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z575,Z4070,Z575,Z575⟩,(R Z1365 u28 28),Z2341,Z3437⟩,⟨Z758,Z1571,(R u121 Z2532 121),Z3660⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,Z971,(R u37 Z1911 37),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u26 Z456 26),Z3988,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1169 71),Z2193,(R Z3233 u64 64)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,Z1426,Z2370,Z3505⟩,⟨Z785,Z1598,Z2626,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3791,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z331 71),Z3926,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1022,(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨⟨Z500,Z4016,Z500,Z500⟩,Z1220,(R u36 Z2241 36),Z3322⟩,⟨⟨(R Z699 u94 94),Z4139,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1495 u94 94),Z2414,Z3577⟩⟩,⟨⟨⟨Z87,Z3833,Z87,Z87⟩,(R u114 Z897 114),(R u36 Z1773 36),(R u114 Z2786 114)⟩,⟨⟨(R u71 Z366 71),Z3950,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1094 30),(R u121 Z2096 121),(R u57 Z3111 57)⟩,⟨⟨Z545,Z4054,Z545,Z545⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3390⟩,⟨Z728,(R u30 Z1524 30),(R u128 Z2464 128),Z3619⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3880,(R u36 Z159 36),(R u36 Z159 36)⟩,Z944,(R u101 Z1891 101),Z2832⟩,⟨⟨(R u65 Z428 65),Z3971,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1128 u94 94),Z2150,(R u30 Z3168 30)⟩,⟨⟨Z579,Z4077,Z579,Z579⟩,Z1373,Z2345,Z3446⟩,⟨Z768,Z1580,(R (R u114 Z2589 114) u122 122),Z3666⟩⟩,⟨⟨⟨Z288,Z3906,Z288,Z288⟩,(R Z994 u28 28),(R u101 Z1936 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,(R u71 Z1175 71),Z2205,Z3237⟩,⟨⟨(R Z625 u5 5),Z4114,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u124 Z1430 124),Z2374,Z3510⟩,⟨Z791,Z1606,(R Z2641 u123 123),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,Z799,Z1637,Z2647⟩,⟨⟨(R Z296 u69 69),Z3912,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1001,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨⟨Z484,Z4001,Z484,Z484⟩,(R u56 Z1191 56),(R Z2222 u123 123),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z632,Z4119,Z632,Z632⟩,(R Z1441 u90 90),Z2382,Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,Z859,(R u101 (R u65 Z1704 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z338 7),Z3937,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1054,(R u56 (R u36 Z2030 36) 56),(R u57 Z3012 57)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,Z1235,Z2256,Z3333⟩,⟨⟨(R Z704 u94 94),Z4148,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 (R u26 Z1501 26) 30),Z2433,Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z911 u90 90),(R u36 Z1831 36),Z2799⟩,⟨⟨Z387,Z3958,Z387,Z387⟩,Z1106,Z2112,(R u121 Z3136 121)⟩,⟨⟨Z553,Z4060,Z553,Z553⟩,(R u30 (R u26 Z1294 26) 30),(R u101 Z2320 101),Z3425⟩,⟨(R u71 Z742 71),Z1559,(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨Z179,Z3885,Z179,Z179⟩,Z952,(R u101 Z1899 101),(R Z2855 u120 120)⟩,⟨⟨(R u26 Z443 26),Z3979,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1146 7),(R Z2167 u122 122),(R u128 Z3198 128)⟩,⟨⟨Z591,Z4086,Z591,Z591⟩,Z1388,Z2359,Z3467⟩,⟨Z774,Z1585,Z2606,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,(R u128 Z1642 128),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u71 Z319 71),Z3919,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1006,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R Z491 u90 90),Z4006,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1200 56),Z2227,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R Z651 u69 69),Z4129,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1484,Z2389,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z875 26),(R Z1737 u50 50),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z342 7),Z3941,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1067,Z2064,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z525,Z4043,Z525,Z525⟩,(R u57 (R u26 Z1245 26) 57),(R u124 Z2268 124),Z3339⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 (R u26 Z1507 26) 30),Z2439,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R u36 Z1843 36),(R u56 Z2808 56)⟩,⟨⟨Z410,Z3963,Z410,Z410⟩,Z1118,(R Z2138 u58 58),(R u121 Z3143 121)⟩,⟨⟨(R Z570 u28 28),Z4066,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1358,Z2332,Z3433⟩,⟨(R u71 Z749 71),Z1566,(R u121 (R u114 Z2523 114) 121),Z3654⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3897,(R Z190 u100 100),(R Z190 u100 100)⟩,Z966,(R u37 Z1907 37),(R u56 Z2863 56)⟩,⟨⟨Z453,Z3984,Z453,Z453⟩,(R u71 Z1163 71),Z2187,Z3230⟩,⟨⟨Z596,Z4090,Z596,Z596⟩,(R Z1392 u123 123),Z2366,Z3488⟩,⟨Z778,Z1594,Z2618,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z827 1),(R Z1653 u94 94),(R u124 (R u114 Z2688 114) 124)⟩,⟨⟨(R u71 Z327 71),Z3923,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1210,(R u36 Z2234 36),Z3318⟩,⟨⟨Z680,Z4133,Z680,Z680⟩,Z1490,Z2404,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z887 u50 50),(R u114 Z1758 114),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z361 71),Z3946,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u30 Z1081 30),(R u57 Z2076 57),Z3105⟩,⟨⟨Z538,Z4050,Z538,Z538⟩,(R u57 Z1254 57),Z2299,Z3385⟩,⟨(R u7 Z722 7),(R u30 (R u26 Z1517 26) 30),(R Z2458 u64 64),Z3616⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3877,(R u36 Z156 36),(R u36 Z156 36)⟩,Z935,(R u37 (R Z1888 u5 5) 37),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z422 65),Z3967,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1125,(R Z2143 u58 58),Z3155⟩,⟨⟨Z576,Z4071,Z576,Z576⟩,(R Z1366 u28 28),Z2342,Z3439⟩,⟨Z759,Z1572,(R u114 Z2570 114),Z3661⟩⟩,⟨⟨⟨Z284,Z3901,Z284,Z284⟩,Z973,(R u37 Z1913 37),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u26 Z459 26),Z3989,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u71 Z1171 71),Z2194,(R Z3234 u64 64)⟩,⟨⟨(R Z620 u5 5),Z4100,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 Z1427 124),Z2371,Z3506⟩,⟨Z787,Z1603,Z2630,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z845 65),(R u37 (R u1 Z1678 1) 37),Z2722⟩,⟨⟨(R u71 Z332 71),Z3929,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1023,(R u56 (R u36 Z2023 36) 56),(R u121 Z2944 121)⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,Z1222,Z2250,Z3324⟩,⟨⟨Z700,Z4140,Z700,Z700⟩,(R Z1496 u94 94),Z2420,Z3578⟩⟩,⟨⟨⟨Z88,Z3835,Z88,Z88⟩,Z902,Z1791,Z2788⟩,⟨⟨(R u71 Z367 71),Z3951,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1095,(R u121 Z2100 121),(R u57 Z3116 57)⟩,⟨⟨Z546,Z4055,Z546,Z546⟩,(R u121 Z1279 121),(R u101 Z2311 101),Z3395⟩,⟨(R u71 Z733 71),Z1553,(R u128 Z2467 128),Z3620⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3881,(R u36 Z160 36),(R u36 Z160 36)⟩,Z945,(R u101 Z1892 101),Z2843⟩,⟨⟨(R u65 Z430 65),Z3972,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1129,Z2154,(R u30 Z3178 30)⟩,⟨⟨Z581,Z4078,Z581,Z581⟩,Z1375,Z2346,Z3449⟩,⟨Z769,Z1581,(R (R u114 Z2591 114) u122 122),Z3670⟩⟩,⟨⟨⟨Z289,Z3907,Z289,Z289⟩,(R Z995 u28 28),(R u101 Z1937 101),(R u57 Z2919 57)⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,Z1177,(R Z2217 u123 123),(R u128 Z3239 128)⟩,⟨⟨Z626,Z4115,Z626,Z626⟩,Z1437,Z2375,Z3512⟩,⟨Z795,(R u30 Z1608 30),(R Z2642 u123 123),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,Z801,Z1638,(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u7 Z305 7),Z3913,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1002,Z1957,(R u57 Z2924 57)⟩,⟨⟨(R Z487 u90 90),Z4002,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u56 Z1195 56),Z2223,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,Z1447,Z2383,Z3528⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,Z864,Z1712,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z339 7),Z3938,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1058,(R u56 Z2031 56),(R u57 Z3013 57)⟩,⟨⟨Z520,Z4040,Z520,Z520⟩,(R u57 (R u26 Z1239 26) 57),(R u124 Z2259 124),Z3335⟩,⟨⟨Z705,Z4151,Z705,Z705⟩,(R u30 Z1502 30),Z2435,Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u36 Z1839 36),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z389 1),Z3959,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1108,Z2117,(R u121 Z3137 121)⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,(R u30 (R u26 Z1305 26) 30),Z2325,Z3427⟩,⟨(R u71 Z745 71),Z1560,(R u57 Z2503 57),Z3651⟩⟩,⟨⟨⟨Z181,Z3886,Z181,Z181⟩,Z958,(R u101 Z1901 101),(R Z2856 u120 120)⟩,⟨⟨Z444,Z3980,Z444,Z444⟩,(R u7 Z1148 7),(R Z2168 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z593,Z4087,Z593,Z593⟩,(R Z1389 u123 123),Z2361,Z3469⟩,⟨Z775,Z1590,Z2613,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R u128 Z1650 128),(R u124 (R u114 Z2675 114) 124)⟩,⟨⟨(R u71 Z320 71),Z3920,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1012,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R Z492 u90 90),Z4007,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u56 Z1201 56),(R u36 Z2228 36),(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,Z1487,Z2392,Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,(R u114 Z1755 114),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z343 7),Z3943,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1072 u69 69),(R u57 Z2067 57),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z526,Z4045,Z526,Z526⟩,(R u57 Z1248 57),(R Z2271 u100 100),Z3353⟩,⟨⟨(R u7 Z714 7),Z4167,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 (R u26 Z1511 26) 30),Z2442,Z3613⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z924,(R u36 Z1844 36),(R u56 Z2810 56)⟩,⟨⟨(R u65 Z415 65),Z3964,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1121,(R Z2140 u58 58),(R u121 Z3144 121)⟩,⟨⟨(R Z571 u28 28),Z4068,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1363 u28 28),Z2335,Z3434⟩,⟨(R u71 Z751 71),Z1568,(R u121 Z2525 121),Z3656⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3898,(R Z191 u100 100),(R Z191 u100 100)⟩,Z969,(R u37 Z1908 37),(R u56 Z2866 56)⟩,⟨⟨(R u26 Z454 26),Z3985,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1165 71),Z2189,Z3231⟩,⟨⟨Z597,Z4093,Z597,Z597⟩,(R Z1393 u123 123),Z2367,Z3500⟩,⟨Z779,Z1595,Z2619,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3787,(R u65 Z31 65),(R u65 Z31 65)⟩,Z833,(R u37 (R u1 Z1666 1) 37),Z2700⟩,⟨⟨(R u71 Z328 71),Z3924,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1020,(R u101 (R u71 Z1999 71) 101),(R u121 Z2941 121)⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,Z1213,Z2236,Z3319⟩,⟨⟨Z682,Z4135,Z682,Z682⟩,Z1493,Z2408,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3831,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,(R Z1760 u100 100),(R Z2778 u50 50)⟩,⟨⟨(R u71 Z362 71),Z3947,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1087 30),(R u57 Z2080 57),(R u57 Z3106 57)⟩,⟨⟨Z540,Z4051,Z540,Z540⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3386⟩,⟨(R u7 Z723 7),(R u30 (R u26 Z1518 26) 30),(R Z2460 u64 64),Z3617⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3878,(R u36 Z157 36),(R u36 Z157 36)⟩,Z938,(R u101 Z1889 101),Z2817⟩,⟨⟨(R u65 Z424 65),Z3969,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1126 u94 94),Z2145,Z3158⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,Z1370,Z2343,Z3443⟩,⟨Z764,Z1574,(R u114 Z2579 114),Z3663⟩⟩,⟨⟨⟨Z285,Z3902,Z285,Z285⟩,Z986,(R u101 Z1933 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u26 Z460 26),Z3990,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u71 Z1172 71),Z2195,(R Z3235 u64 64)⟩,⟨⟨(R Z621 u5 5),Z4101,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,Z2372,Z3508⟩,⟨Z788,Z1604,Z2632,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3801,Z35,Z35⟩,(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1046 u5 5),(R u56 Z2025 56),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z509,Z4035,Z509,Z509⟩,Z1225,(R u124 Z2252 124),Z3325⟩,⟨⟨(R Z701 u94 94),Z4142,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1497 u94 94),Z2424,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u114 Z903 114),(R Z1813 u100 100),(R u114 Z2796 114)⟩,⟨⟨(R u71 Z368 71),Z3952,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1099,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨Z547,Z4056,Z547,Z547⟩,(R u121 Z1280 121),(R u101 Z2313 101),Z3401⟩,⟨(R u71 Z736 71),Z1554,(R u128 Z2471 128),Z3635⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3882,(R u36 Z161 36),(R u36 Z161 36)⟩,Z947,(R u101 Z1895 101),Z2845⟩,⟨⟨(R u65 Z431 65),Z3973,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1135 7),Z2158,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z583,Z4082,Z583,Z583⟩,Z1378,Z2348,Z3451⟩,⟨Z770,Z1582,(R (R u114 Z2592 114) u122 122),Z3707⟩⟩,⟨⟨⟨Z290,Z3908,Z290,Z290⟩,(R Z996 u28 28),(R u101 Z1938 101),(R u57 Z2920 57)⟩,⟨⟨Z477,Z3997,Z477,Z477⟩,Z1182,(R Z2219 u123 123),(R u128 Z3246 128)⟩,⟨⟨Z628,Z4116,Z628,Z628⟩,(R u124 Z1438 124),Z2376,Z3514⟩,⟨Z796,(R u30 Z1609 30),(R Z2644 u123 123),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3760,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z802,(R u128 Z1639 128),(R u56 Z2654 56)⟩,⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1003,Z1958,(R u57 Z2925 57)⟩,⟨⟨(R Z489 u90 90),Z4003,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u56 Z1197 56),Z2224,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z644,Z4123,Z644,Z644⟩,(R u30 Z1457 30),Z2385,Z3563⟩⟩,⟨⟨⟨Z61,Z3820,Z61,Z61⟩,(R u26 Z866 26),(R u36 Z1723 36),Z2748⟩,⟨⟨(R u7 Z340 7),Z3939,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1060,Z2052,(R u57 Z3014 57)⟩,⟨⟨Z522,Z4041,Z522,Z522⟩,(R u57 (R u26 Z1242 26) 57),(R u124 Z2261 124),Z3336⟩,⟨⟨(R u7 Z707 7),Z4152,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u30 (R u26 Z1505 26) 30),Z2436,Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u36 Z1840 36),Z2806⟩,⟨⟨(R u1 Z398 1),Z3960,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1109,Z2124,(R u121 Z3138 121)⟩,⟨⟨Z564,Z4064,Z564,Z564⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2329,Z3430⟩,⟨(R u71 Z746 71),Z1562,(R u121 (R u114 Z2516 114) 121),Z3652⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z961,(R u101 (R Z1904 u69 69) 101),(R Z2857 u120 120)⟩,⟨⟨(R u26 Z450 26),Z3982,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1158 71),(R Z2169 u122 122),Z3211⟩,⟨⟨Z594,Z4088,Z594,Z594⟩,(R Z1390 u123 123),Z2362,Z3470⟩,⟨Z776,Z1591,Z2615,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),(R u128 Z1651 128),(R u114 Z2677 114)⟩,⟨⟨(R u71 Z321 71),Z3921,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1017,(R u37 (R u7 Z1974 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R u56 Z1202 56),Z2230,(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z674,Z4131,Z674,Z674⟩,Z1488,Z2394,Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z878 26),Z1756,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z344 7),Z3944,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1075 u69 69),(R u57 Z2070 57),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R u57 Z1250 57),Z2276,Z3382⟩,⟨(R u7 Z716 7),(R u30 (R u26 Z1512 26) 30),Z2444,Z3614⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3875,(R u36 Z154 36),(R u36 Z154 36)⟩,Z926,(R u37 Z1875 37),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z418 65),Z3965,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1123 u94 94),(R Z2141 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R Z572 u28 28),Z4069,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1364 u28 28),Z2340,Z3436⟩,⟨Z754,Z1569,(R u121 Z2529 121),Z3658⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3899,(R Z192 u100 100),(R Z192 u100 100)⟩,Z970,(R u37 Z1910 37),(R u56 Z2869 56)⟩,⟨⟨Z455,Z3986,Z455,Z455⟩,(R u71 Z1167 71),Z2191,(R Z3232 u64 64)⟩,⟨⟨Z598,Z4094,Z598,Z598⟩,Z1425,Z2368,Z3501⟩,⟨Z782,Z1597,Z2624,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3789,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1021,(R u101 (R u71 Z2000 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z499,Z4015,Z499,Z499⟩,Z1219,(R u36 Z2238 36),Z3321⟩,⟨⟨Z696,Z4138,Z696,Z696⟩,(R Z1494 u94 94),Z2409,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3832,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z894 114),Z1765,(R u114 Z2784 114)⟩,⟨⟨(R u71 Z365 71),Z3949,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1091 30),(R u121 Z2093 121),(R u57 Z3110 57)⟩,⟨⟨Z541,Z4052,Z541,Z541⟩,(R u121 Z1276 121),(R u101 Z2307 101),Z3388⟩,⟨(R u7 Z725 7),(R u30 (R u26 Z1519 26) 30),(R Z2461 u64 64),Z3618⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,Z940,(R u101 Z1890 101),Z2824⟩,⟨⟨(R u65 Z427 65),Z3970,(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1127 u94 94),Z2148,(R u30 Z3167 30)⟩,⟨⟨Z578,Z4074,Z578,Z578⟩,Z1372,Z2344,Z3445⟩,⟨Z765,Z1577,(R (R u114 Z2588 114) u122 122),Z3665⟩⟩,⟨⟨⟨Z287,Z3905,Z287,Z287⟩,(R Z992 u28 28),(R u101 Z1934 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z467,Z3991,Z467,Z467⟩,(R u71 Z1174 71),Z2198,(R Z3236 u64 64)⟩,⟨⟨(R Z623 u5 5),Z4102,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u124 Z1429 124),Z2373,Z3509⟩,⟨Z790,Z1605,Z2633,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3803,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z851 65),(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101)⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,(R Z1047 u5 5),(R u56 (R u36 Z2028 36) 56),(R u57 Z3010 57)⟩,⟨⟨Z514,Z4036,Z514,Z514⟩,(R Z1232 u120 120),Z2253,Z3327⟩,⟨⟨(R Z702 u94 94),Z4145,(R Z702 u94 94),(R Z702 u94 94)⟩,(R Z1498 u94 94),Z2430,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u114 Z906 114),(R Z1814 u100 100),(R u114 Z2797 114)⟩,⟨⟨(R u71 Z369 71),Z3953,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1103,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨Z548,Z4057,Z548,Z548⟩,(R Z1282 u90 90),(R u101 Z2316 101),Z3410⟩,⟨(R u71 Z739 71),Z1557,(R u128 Z2473 128),Z3641⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,Z948,(R u101 Z1896 101),Z2847⟩,⟨⟨Z436,Z3975,Z436,Z436⟩,(R u7 Z1137 7),(R Z2164 u122 122),(R u128 Z3186 128)⟩,⟨⟨Z587,Z4084,Z587,Z587⟩,Z1381,Z2353,Z3452⟩,⟨Z771,Z1583,(R (R u114 Z2593 114) u122 122),Z3708⟩⟩,⟨⟨⟨Z293,Z3909,Z293,Z293⟩,Z998,(R u101 Z1939 101),(R u57 Z2921 57)⟩,⟨⟨Z479,Z3998,Z479,Z479⟩,(R u56 Z1186 56),(R Z2220 u123 123),(R u128 Z3247 128)⟩,⟨⟨Z629,Z4117,Z629,Z629⟩,(R u124 Z1439 124),Z2377,Z3515⟩,⟨Z797,Z1614,(R Z2645 u123 123),Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
