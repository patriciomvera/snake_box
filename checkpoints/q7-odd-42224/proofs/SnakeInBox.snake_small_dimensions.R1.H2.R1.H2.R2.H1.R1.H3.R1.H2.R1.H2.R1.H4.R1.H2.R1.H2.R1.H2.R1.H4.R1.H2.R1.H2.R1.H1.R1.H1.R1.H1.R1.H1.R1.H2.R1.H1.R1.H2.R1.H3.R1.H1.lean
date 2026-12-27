import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2459922 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550679928886) (lf 286739) (lf 286739)) (lf 7449468967) (lf 9224371956933029675162) (lf 3227907)) (node (node (lf 2214731785) (lf 139652339056726) (lf 2214731785) (lf 2214731785)) (lf 1126004372998078634) (lf 125909316706469) (lf 3375425)) (node (lf 14563942553) (lf 141300197630113) (lf 139104127639781) (lf 3359091)) (node (lf 1315106069256880132) (lf 15906480269) (lf 16712007896) (lf 13892780056))) (node (node (node (lf 1122437) (lf 12885549120) (lf 1122437) (lf 1122437)) (lf 4362477609) (lf 139103053766813) (lf 3244303)) (node (lf 10403111059) (lf 35738356211743) (lf 131407277777095) (lf 3195211)) (node (lf 10478164998020239958042) (lf 1613893) (lf 140203773485287) (lf 3408255)) (node (lf 56628540203047) (lf 14430150867) (lf 17114816699) (lf 13892812828))) (node (node (node (lf 1630343) (lf 15301640259) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 140202699612375) (lf 3277083)) (node (lf 954848893111255172) (lf 106115691372703) (lf 860261) (lf 3539287)) (node (lf 14966579355) (lf 4765294601) (lf 958515) (lf 12483354682)) (node (lf 89464347826474012186542088) (lf 14564368581) (lf 140754468946140) (lf 116559507521576))) (node (node (node (lf 918820095555379332) (lf 2031695) (lf 918820095555379332) (lf 918820095555379332)) (lf 93696104730989123407757334) (lf 6913024035) (lf 3326251)) (node (lf 118209782210711) (lf 35738356260921) (lf 16040960235) (lf 3506533)) (node (lf 106113677910173) (lf 1925327) (lf 1859763) (lf 15436144742)) (node (lf 128655344124075) (lf 999917328870719638) (lf 141304358887615) (lf 15302230116)))) (node (node (node (node (lf 1106053) (lf 13087752250) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 6241869853) (lf 3293443)) (node (node (lf 10805715081) (lf 139653278580836) (lf 10805715081) (lf 10805715081)) (lf 35738222026781) (lf 1044961022799544484) (lf 3506497)) (node (lf 32437673631771) (lf 1153027620231053472) (lf 139104127590573) (lf 3449251)) (node (lf 15369314469) (lf 909391) (lf 8389615707) (lf 126454038577176))) (node (node (node (lf 13221601413) (lf 125357211287616) (lf 13221601413) (lf 13221601413)) (lf 106114751783081) (lf 1135028616763703500) (lf 3457297)) (node (lf 1286291) (lf 34638576148511) (lf 127008828350631) (lf 3457357)) (node (lf 990879889489084556) (lf 5704818693) (lf 7449976881) (lf 3539327)) (node (lf 127005875314855) (lf 14430134419) (lf 2072701) (lf 126454307012636))) (node (node (node (lf 1677795333) (lf 2031683) (lf 1677795333) (lf 1677795333)) (lf 12550856883) (lf 6376103969) (lf 3178789)) (node (lf 30238650343447) (lf 105015911309487) (lf 136904835916005) (lf 3342687)) (node (lf 1318945) (lf 180326886850568) (lf 974899) (lf 1105987)) (node (lf 128104984289447) (lf 12618104422856248672326) (lf 69827243663455) (lf 16644374568))) (node (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465887019158) (lf 1053968771944571074) (lf 3473719)) (node (lf 1253401) (lf 35738356228129) (lf 16846282987) (lf 3457383)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 8389566549) (lf 16912539772)) (node (lf 130303739125901) (lf 119311374647448) (lf 1153061709118554302) (lf 17047060606)))) (node (node (node (node (lf 1597587) (lf 117660227125306) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 8389369941) (lf 3449251)) (node (node (lf 1204243) (lf 16913465468) (lf 1204243) (lf 1204243)) (lf 1423205656064114716) (lf 61029808365639) (lf 3227975)) (node (lf 10404368998033204142098) (lf 565315) (lf 1067481769849749676) (lf 3391869)) (node (lf 15369281669) (lf 1958095) (lf 8523833403) (lf 92369446043676))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 1135028616360984732) (lf 3326231)) (node (lf 1286297) (lf 69823216672815) (lf 1071984270166769830) (lf 3473749)) (node (lf 4228112407) (lf 125908377182341) (lf 1657385143260479536) (lf 10470088732)) (node (lf 1035927981128999046) (lf 12544308438262509879364) (lf 14020088513050138345532) (lf 11544100904))) (node (node (node (lf 2751668233) (lf 14227767375) (lf 2751668233) (lf 2751668233)) (lf 1458340) (lf 193520355475488) (lf 3375401)) (node (lf 47832446984211) (lf 140200551866527) (lf 128108541542568) (lf 3473761)) (node (lf 18143888220177) (lf 745551) (lf 811091) (lf 1695879)) (node (lf 1044931881915957384) (lf 119311441748167) (lf 69826975096895) (lf 12483657786))) (node (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (lf 35737953558553) (lf 59930162274341) (lf 3391803)) (node (lf 1261038684137005078) (lf 96716463925156082222497824) (lf 1941613) (lf 3285391)) (node (lf 864779649611399312) (lf 7315628109) (lf 8523800631) (lf 92369177608216)) (node (lf 1062946280693907596) (lf 6376087579) (lf 141304359002361) (lf 13087719478)))) (node (node (node (node (lf 2483101701) (lf 138550948364346) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 8389369885) (lf 3383707)) (node (lf 1237139) (lf 35738356244527) (lf 108203214755541699262988326) (lf 3424585)) (node (lf 120409073868947) (lf 1614019) (lf 8523735147) (lf 3506557)) (node (lf 56627600613411) (lf 6107603027) (lf 16980599003) (lf 105563585773596))) (node (node (node (lf 581639) (lf 14227767363) (lf 581639) (lf 581639)) (lf 1466419) (lf 8523604055) (lf 3473689)) (node (lf 1286277) (lf 106115691405487) (lf 7047274597) (lf 3408215)) (node (lf 12819112095) (lf 6912925767) (lf 974965) (lf 1409159)) (node (lf 31339370061861) (lf 1531287651155091524) (lf 141304224768221) (lf 11274838056))) (node (node (node (lf 1207006482650996740) (lf 15301640271) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 93694038668630720082395158) (lf 6913040483) (lf 3506473)) (node (lf 84023517546408279781031942) (lf 9371810785588751483038) (lf 7449976939) (lf 3375461)) (node (lf 35736342700049) (lf 1679555) (lf 2056419) (lf 14362402902)) (node (lf 1342130966160039970) (lf 999917878962176198) (lf 14093884496544902398014) (lf 1409103))) (node (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 94905178124558541550665770) (lf 107598678058756990325784612) (lf 3244349)) (node (lf 10805780631) (lf 11806208975238511067168) (lf 8389501029) (lf 3457393)) (node (lf 1351717) (lf 15906480325) (lf 141303956185305) (lf 105563317338136)) (node (lf 7449485359) (lf 16846135515) (lf 141304291885248) (lf 117659958689846))))) (node (node (node (node (node (lf 548883) (lf 139650191573046) (lf 548883) (lf 548883)) (lf 7449600047) (lf 1810525) (lf 3252619)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 1126004372998078618) (lf 130307766132901) (lf 3408193)) (node (lf 14563877001) (lf 106115624206496) (lf 130307900350637) (lf 3391859)) (node (lf 11611218085) (lf 1695823) (lf 2056315) (lf 116558433779736))) (node (node (node (lf 11074084997) (lf 13893107776) (lf 11074084997) (lf 11074084997)) (lf 3288670225) (lf 139103053717709) (lf 3260687)) (node (lf 12013756563) (lf 69823350956087) (lf 131407277777063) (lf 3244363)) (node (lf 10478164998020239958028) (lf 5704884293) (lf 140203773452463) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 14698586323) (lf 16846250171) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 1499315) (lf 140202699579551) (lf 3391773)) (node (lf 1237015) (lf 140200686117047) (lf 7047258153) (lf 3359067)) (node (lf 12819095703) (lf 180326886850628) (lf 1007735) (lf 12885426183)) (node (lf 89464347826477860678582280) (lf 14832804037) (lf 139105000063196) (lf 117659019165736))) (node (node (node (lf 647185) (lf 2031823) (lf 647185) (lf 647185)) (lf 93696104730988573316399126) (lf 15504023779) (lf 3359031)) (node (lf 6715326495144419672198) (lf 35738356260913) (lf 15906726115) (lf 3359079)) (node (lf 106113677910169) (lf 1794243) (lf 1728691) (lf 2031623)) (node (lf 97318390292645) (lf 136903762043093) (lf 141304358756543) (lf 15436447846)))) (node (node (node (node (lf 1204357) (lf 12482895930) (lf 1204357) (lf 1204357)) (lf 16040468655) (lf 68725718605909) (lf 3326211)) (node (node (lf 11879456905) (lf 16644882534) (lf 11879456905) (lf 11879456905)) (lf 68723839311931) (lf 1062975421309026468) (lf 3522881)) (node (lf 32437539397651) (lf 1153027620231053472) (lf 130307497500845) (lf 3187075)) (node (lf 125905424130181) (lf 1712335) (lf 8389615675) (lf 16644243480))) (node (node (node (lf 1351813) (lf 126456722931776) (lf 1351813) (lf 1351813)) (lf 106114751766697) (lf 995415378645057692) (lf 3211543)) (node (lf 14295474323) (lf 69823216705591) (lf 1071984270166999238) (lf 3375445)) (node (lf 1302559) (lf 6778560517) (lf 7315726385) (lf 10200743943)) (node (lf 127005875364007) (lf 14698569875) (lf 14020088513050675347548) (lf 16644276252))) (node (node (node (lf 22541666230281) (lf 2031811) (lf 22541666230281) (lf 22541666230281)) (lf 12282388627) (lf 23623090268) (lf 3309861)) (node (lf 47830836387863) (lf 105015911309471) (lf 128108608659625) (lf 3375457)) (node (lf 35736342749209) (lf 180326886834184) (lf 1007715) (lf 1597575)) (node (lf 792726454291169416) (lf 12618104422856248672278) (lf 69827243663423) (lf 138549740404776))) (node (node (node (lf 1187975) (lf 17047347326) (lf 1187975) (lf 1187975)) (lf 100617260679318) (lf 1876069) (lf 3506487)) (node (lf 18143619768329) (lf 35738356162593) (lf 16040943787) (lf 3506535)) (node (lf 725166411895472272) (lf 1679437) (lf 7852564565) (lf 17046683655)) (node (lf 130304007577765) (lf 136354006204568) (lf 1153061709118423230) (lf 102266795671606)))) (node (node (node (node (lf 106662426886276) (lf 125356808634426) (lf 106662426886276) (lf 106662426886276)) (lf 12819226791) (lf 6241820701) (lf 3482023)) (node (node (lf 1812127763) (lf 17047683198) (lf 1812127763) (lf 1812127763)) (lf 1423205656265465884) (lf 61029808136231) (lf 3342663)) (node (lf 102815008792731) (lf 581699) (lf 1135037413527748780) (lf 3416479)) (node (lf 1026915284316102788) (lf 14027440332) (lf 8255135803) (lf 11544002588))) (node (node (node (lf 73735) (lf 1695811) (lf 73735) (lf 73735)) (lf 797232803100295312) (lf 1826911) (lf 3375385)) (node (lf 14295474329) (lf 69823216672799) (lf 1071983720075411622) (lf 3490133)) (node (lf 6375596055) (lf 954875284410613892) (lf 202317522370608) (lf 11274616839)) (node (lf 1035927981531652230) (lf 1531274456545771588) (lf 114852565098911132447113276) (lf 100066832859176))) (node (node (node (lf 684626317392527492) (lf 14228774996) (lf 684626317392527492) (lf 684626317392527492)) (lf 1499191) (lf 23623090208) (lf 3408169)) (node (lf 47832447049751) (lf 140200551833775) (lf 136355080093864) (lf 3490145)) (node (lf 35736342732825) (lf 876623) (lf 811059) (lf 14227767303)) (node (lf 1044931881915941000) (lf 119311441748119) (lf 69826438225983) (lf 12886310976))) (node (node (node (lf 1302663) (lf 16644735060) (lf 1302663) (lf 1302663)) (lf 31339772715033) (lf 107598678076773038304280644) (lf 3522875)) (node (lf 1261038683667218440) (lf 11806208975238779568176) (lf 7315742821) (lf 3375473)) (node (lf 2885984291) (lf 7315496973) (lf 7986798679) (lf 11543969816)) (node (lf 1062944631225090188) (lf 104576584825608357357961242) (lf 141304359002305) (lf 12214460470)))) (node (node (node (node (lf 2483134469) (lf 139650460008506) (lf 2483134469) (lf 2483134469)) (lf 3288719401) (lf 68725718556749) (lf 3195149)) (node (lf 1269907) (lf 35738356244511) (lf 108203214782563847118569510) (lf 3457353)) (node (lf 981871590655615122) (lf 1630403) (lf 8523735143) (lf 3539325)) (node (lf 30239724216359) (lf 5704933395) (lf 16980598971) (lf 10469531676))) (node (node (node (lf 1122439) (lf 14228676692) (lf 1122439) (lf 1122439)) (lf 3959873587) (lf 6376054815) (lf 3490073)) (node (lf 14295474309) (lf 106115691405471) (lf 860263) (lf 3424599)) (node (lf 14966595743) (lf 98531217821735768159698950) (lf 1007733) (lf 12214255623)) (node (lf 26940786647049) (lf 121510599237843) (lf 141304224653533) (lf 13087604776))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 93696104730989123407855654) (lf 7181475939) (lf 3522857)) (node (lf 118207768879251) (lf 9371810785588483047582) (lf 7315742763) (lf 3391845)) (node (lf 2214797329) (lf 1794253) (lf 2056403) (lf 15301640199)) (node (lf 102816082665643) (lf 999917878962176150) (lf 14093884496544365527102) (lf 1695916))) (node (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 94905178124558541550665754) (lf 107598678076773038304034852) (lf 3277117)) (node (lf 14563877015) (lf 11806208974138999439392) (lf 7315693645) (lf 3482023)) (node (lf 55528088969251) (lf 13758931085) (lf 140754200363224) (lf 10201096216)) (node (lf 3154468903) (lf 14832853147) (lf 141304291852480) (lf 125356540198966))))) (node (node (node (node (node (lf 548899) (lf 105565599039546) (lf 548899) (lf 548899)) (lf 11879702699) (lf 6241869909) (lf 3260675)) (node (node (lf 10035244966473436856328) (lf 16644866148) (lf 10035244966473436856328) (lf 10035244966473436856328)) (lf 1126004372998013082) (lf 1062977070778040516) (lf 3440961)) (node (lf 972865490711134344) (lf 140750441922736) (lf 139104127639725) (lf 3424627)) (node (lf 125905692598437) (lf 647239) (lf 8523849851) (lf 117657945423896))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 4362477585) (lf 139103053717661) (lf 3293455)) (node (lf 10537345171) (lf 69823350956079) (lf 128108608413863) (lf 3260747)) (node (lf 14832345243) (lf 6778626117) (lf 1076488969238724782) (lf 3473791)) (node (lf 88859811120685952352403462) (lf 14295916691) (lf 16846119099) (lf 117658213859356))) (node (node (node (lf 13745036271621) (lf 15435874371) (lf 13745036271621) (lf 13745036271621)) (lf 1532083) (lf 1004422578034032798) (lf 3440925)) (node (lf 30238247673875) (lf 140200686117039) (lf 7047258153) (lf 3277151)) (node (lf 14966579351) (lf 1477237857080344584) (lf 974947) (lf 12886007872)) (node (lf 89464347826477860678565896) (lf 990910679573217476) (lf 140754468831452) (lf 125355600674856))) (node (node (node (lf 647199) (lf 16912449615) (lf 647199) (lf 647199)) (lf 855784546461073558) (lf 15772459235) (lf 3408183)) (node (lf 7895918115861830975622) (lf 35738356260897) (lf 15906726059) (lf 3408231)) (node (lf 106113677893785) (lf 1925315) (lf 137454121795762) (lf 2031751)) (node (lf 130304007577771) (lf 136903762043033) (lf 140203773386943) (lf 2031788)))) (node (node (node (node (lf 1597573) (lf 13893058618) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 68725718605853) (lf 3350935)) (node (node (lf 11879587985) (lf 138553901154406) (lf 11879587985) (lf 11879587985)) (lf 68723570860061) (lf 1062977070777794724) (lf 3547567)) (node (lf 50031738724379) (lf 140750441808032) (lf 139104127393965) (lf 3219847)) (node (lf 11611185285) (lf 1695943) (lf 8523833451) (lf 138548666662936))) (node (node (node (lf 1613957) (lf 16644571200) (lf 1613957) (lf 1613957)) (lf 97318390276241) (lf 1135028616763703452) (lf 3227927)) (node (lf 1745043) (lf 69823216705583) (lf 1071984270166999206) (lf 3391829)) (node (lf 4228112411) (lf 55531042086981) (lf 202317522370664) (lf 10201653272)) (node (lf 819750800968704134) (lf 8043744303020015894674) (lf 14020088513050675347516) (lf 138548935098396))) (node (node (node (lf 1677860873) (lf 16913031292) (lf 1677860873) (lf 1677860873)) (lf 12550824083) (lf 193520355475488) (lf 3211559)) (node (lf 47832447000599) (lf 140200551866551) (lf 136904835915945) (lf 3408225)) (node (lf 2214846489) (lf 647245) (lf 1007699) (lf 1695751)) (node (lf 1044931881915957412) (lf 12618104419007622332438) (lf 69827243532351) (lf 139649252048936))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 104465886920854) (lf 59930162520133) (lf 3522871)) (node (lf 31338296188937) (lf 35738222010401) (lf 15772442795) (lf 3539303)) (node (lf 864779649745649816) (lf 7315497029) (lf 8523800679) (lf 17046757502)) (node (lf 792728653582860428) (lf 6376104027) (lf 1153061708313116862) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 8389369933) (lf 3514795)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 1564735) (lf 108203214782563847118798918) (lf 3375433)) (node (lf 102814874558611) (lf 680003) (lf 1957999) (lf 3441021)) (node (lf 1368103) (lf 1728595) (lf 17114833147) (lf 100066027552796))) (node (node (node (lf 188423) (lf 1597519) (lf 188423) (lf 188423)) (lf 864788446912544912) (lf 6376087639) (lf 3408153)) (node (lf 1253509) (lf 96114251527134608856825886) (lf 1908841) (lf 3539285)) (node (lf 6375858207) (lf 1026932878448541828) (lf 202317522337840) (lf 11275395112)) (node (lf 1384489) (lf 1531287651155091538) (lf 14020088509751603462204) (lf 102265856147496))) (node (node (node (lf 756688309476966532) (lf 14362001487) (lf 756688309476966532) (lf 756688309476966532)) (lf 31339772698647) (lf 23623073824) (lf 3424553)) (node (lf 84022336846697872777953286) (lf 140200551833759) (lf 136355080077480) (lf 3514795)) (node (lf 2214830105) (lf 12175328519692063703106) (lf 679987) (lf 14228185172)) (node (lf 1400875) (lf 122610110881943) (lf 14093884496544902529118) (lf 1409091))) (node (node (node (lf 1433735) (lf 138552693194836) (lf 1433735) (lf 1433735)) (lf 35737953443865) (lf 107598678076773038304280612) (lf 3178813)) (node (lf 10330428900450345598984) (lf 11806208975238779568160) (lf 8389501035) (lf 3408241)) (node (lf 3422855203) (lf 12249124504285601103884) (lf 7986798647) (lf 100065759117336)) (node (lf 1062946280693858444) (lf 14967087323) (lf 141304358969537) (lf 13893025846)))) (node (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (lf 4362477615) (lf 68725718556701) (lf 3162383)) (node (lf 1466515) (lf 69823350956091) (lf 131407277777123) (lf 3490121)) (node (lf 1286173) (lf 1728707) (lf 7449927727) (lf 3359103)) (node (lf 56628540153895) (lf 6107619411) (lf 17114816747) (lf 13087506460))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 3691405347) (lf 8523603999) (lf 3522841)) (node (lf 1745053) (lf 140200686117051) (lf 7047274537) (lf 3473751)) (node (lf 10671579287) (lf 963883583311200390) (lf 958563) (lf 12214919222)) (node (lf 89464347826477860678582308) (lf 119311307530437) (lf 1153060609606910172) (lf 11274936360))) (node (node (node (lf 112711552868493) (lf 15435874383) (lf 112711552868493) (lf 112711552868493)) (lf 93696104730989123407855638) (lf 6778806307) (lf 3195179)) (node (lf 118209782161559) (lf 9371806279240076607646) (lf 7449960491) (lf 3424613)) (node (lf 4362346521) (lf 1925325) (lf 2056371) (lf 15301927012)) (node (lf 129205167038635) (lf 972895731106496662) (lf 14093884494345342271550) (lf 14228488276))) (node (node (node (lf 927837191354318982) (lf 16644751446) (lf 927837191354318982) (lf 927837191354318982)) (lf 94905178124557991190806554) (lf 130307766132963) (lf 3277119)) (node (lf 119307280507017) (lf 141300197744817) (lf 8389501005) (lf 3506545)) (node (lf 55528088969221) (lf 15906611405) (lf 17181909224) (lf 13087473688)) (node (lf 7449468971) (lf 14967070875) (lf 141304157634752) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482797626) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 8389369947) (lf 3285391)) (node (node (lf 10805715085) (lf 138553766936676) (lf 10805715085) (lf 10805715085)) (lf 1126002723126591642) (lf 1062977070778040484) (lf 3473729)) (node (lf 1269787) (lf 140750441922720) (lf 139104127590605) (lf 3252619)) (node (lf 11342749829) (lf 778319) (lf 8389615723) (lf 125354526933016))) (node (node (node (lf 1155205) (lf 117660629778496) (lf 1155205) (lf 1155205)) (lf 106114751783085) (lf 139103053652125) (lf 3326223)) (node (lf 1253523) (lf 69823350956063) (lf 131407143526599) (lf 3342667)) (node (lf 14832378013) (lf 6778691653) (lf 1144045712696787118) (lf 3506559)) (node (lf 100617059377319) (lf 14698602707) (lf 9372081034554964132026) (lf 125354795368476))) (node (node (node (lf 22541666164741) (lf 15436636262) (lf 22541666164741) (lf 22541666164741)) (lf 1466515) (lf 1144036915530023070) (lf 3522845)) (node (lf 47830433718291) (lf 140200686117023) (lf 860201) (lf 3318163)) (node (lf 14966841503) (lf 1477237857080344584) (lf 974931) (lf 1597447)) (node (lf 128104447402149) (lf 1761367) (lf 2089087) (lf 126455112319016))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 104465887019174) (lf 15772475619) (lf 3424567)) (node (lf 7896026202252887867526) (lf 35738356228145) (lf 16040943843) (lf 3424615)) (node (lf 106113677893777) (lf 1925339) (lf 8389566565) (lf 16912449543)) (node (lf 130303739125925) (lf 136903762026649) (lf 1153061709118554334) (lf 16912842876)))) (node (node (node (node (lf 1204359) (lf 116560715481146) (lf 1204359) (lf 1204359)) (lf 12819226795) (lf 6241820749) (lf 3416479)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311901) (lf 1892455) (lf 3211591)) (node (lf 10404224882845128286226) (lf 1597507) (lf 1135037413930598572) (lf 3375485)) (node (lf 15369347237) (lf 1827023) (lf 8523833435) (lf 139648178307096))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 1135028616763637916) (lf 3277079)) (node (lf 10537345157) (lf 69823216705567) (lf 1044962122311188646) (lf 3424597)) (node (lf 6375596059) (lf 125908377247941) (lf 1657385143260479536) (lf 10469212167)) (node (lf 1035923583082487942) (lf 1744981) (lf 14020088513050675216444) (lf 139648446742556))) (node (node (node (lf 2751602697) (lf 17047249022) (lf 2751602697) (lf 2751602697)) (lf 1466533) (lf 193520355475488) (lf 3227943)) (node (lf 30238650327059) (lf 140200551866543) (lf 136904835899561) (lf 3440993)) (node (lf 4362346527) (lf 876621) (lf 1007667) (lf 1105999)) (node (lf 1044928033423917192) (lf 12618104422856248573974) (lf 69826975227967) (lf 12215222326))) (node (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (lf 35737953558569) (lf 59930162520101) (lf 3359035)) (node (lf 1261025489527685128) (lf 35737953509409) (lf 16846250155) (lf 3359083)) (node (lf 864779649745649808) (lf 5167947789) (lf 8523800663) (lf 85772107743256)) (node (lf 1062946280693907620) (lf 6241869907) (lf 1148555359906676926) (lf 12214362166)))) (node (node (node (node (lf 872488965) (lf 16644522042) (lf 872488965) (lf 872488965)) (lf 16040583343) (lf 6241755165) (lf 3547567)) (node (lf 5570256915) (lf 35738356244535) (lf 108203214782563847118798886) (lf 3408201)) (node (lf 120409073885339) (lf 811075) (lf 7449960551) (lf 3473789)) (node (lf 30239321546787) (lf 5839167571) (lf 16980599019) (lf 102265050841116))) (node (node (node (lf 319495) (lf 1695939) (lf 319495) (lf 319495)) (lf 864788446912512144) (lf 8523604059) (lf 3424537)) (node (lf 1745049) (lf 106115691405495) (lf 7047274597) (lf 3359063)) (node (lf 10805829783) (lf 1630279) (lf 202317388120112) (lf 1409031)) (node (lf 26940786663461) (lf 1531287650685304900) (lf 141304224768237) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 14362992726) (lf 1155085) (lf 1155085)) (lf 34638307581975) (lf 1859683) (lf 3457321)) (node (lf 84023517438318590189256710) (lf 7084410014100092207262) (lf 1925227) (lf 3539297)) (node (lf 4362346525) (lf 1695949) (lf 111830139851395718072385586) (lf 14362001415)) (node (lf 1342104577880973346) (lf 119311441649815) (lf 14093884496544902529086) (lf 1597612))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 1531963) (lf 107598382910851810972958756) (lf 3195197)) (node (lf 1261038684137005064) (lf 11806208975238779502624) (lf 68726792478821) (lf 3441009)) (node (lf 2886000675) (lf 14832738501) (lf 7986667575) (lf 102264782405656)) (node (lf 4228259887) (lf 14832853203) (lf 141304224751809) (lf 116560447045686)))) (node (node (node (node (lf 4630814725) (lf 13087801408) (lf 4630814725) (lf 4630814725)) (lf 35737416572945) (lf 139103053766869) (lf 3211535)) (node (lf 1728659) (lf 35738356211759) (lf 128108608643239) (lf 3539273)) (node (lf 10478164982626875817996) (lf 1859779) (lf 8523735087) (lf 3383707)) (node (lf 56628540137507) (lf 5839151123) (lf 17114816731) (lf 10469629980))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 3691405331) (lf 105785658223678075989245982) (lf 3195163)) (node (lf 1745029) (lf 106115691372719) (lf 7047274537) (lf 3490135)) (node (lf 12819095707) (lf 1035941177349128326) (lf 958547) (lf 12482723847)) (node (lf 89464347790445215167578120) (lf 14832836821) (lf 140754468946156) (lf 13892911144))) (node (node (node (lf 112711552966797) (lf 15436734566) (lf 112711552966797) (lf 112711552966797)) (lf 93696104703966975552176150) (lf 7181492323) (lf 3309867)) (node (lf 118209782145171) (lf 1581121) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 4362346513) (lf 1794255) (lf 1859795) (lf 15435874311)) (node (lf 128654538801323) (lf 999917878962077846) (lf 141304358985967) (lf 14362706006))) (node (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 855786745484361882) (lf 128108474425509) (lf 3350935)) (node (lf 10805780617) (lf 141300197744801) (lf 68726792429645) (lf 3539313)) (node (lf 1315073083908046852) (lf 14832738445) (lf 17181909208) (lf 10201194520)) (node (lf 4228243495) (lf 14698569883) (lf 3195139) (lf 16644489270))))))
set_option maxRecDepth 524288 in
private def p2459922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8840de853513860d0c249888e912f16543b6884f0aba15f44bc88970bee1ebc3c7883102a627b62098454913b165444983b9064e15ac3b6884f0aba15f42c085b70bee094441881790c32183c34b89c30686223c22c833908f2220436f83e50c261e3c358827507661f3420989790f5d1b6e06f826a8d5b0a2435643b98b2a0ee444946a38d460d52356c15305e918662b586ad0db6275a1dcc4b50b36165440d855d077220c444e857904a205e430c87cd11461e3c05887af13d7055c4f4c41313cf24f44e948a382ba279a30cc4b510d61db442785830aba156c45184cd038e0264447833f04d60f744018881047618624f3c22104ea01440e280f713cb195c37d863891ab235435649c78a1a1fa244ec4b50b2a15742bf889d04a205e44e3489d864e227436f86130d620ecc20185c4913b157444e89e382f209424bbc45908e522762ca83b9106212d4193856b10d6213c2cb85c5080622744eb87af0d5a055c4bb43b9896a0c9c2b58595109e1db42ae85f70afe09440bc802b138e171420189d30d5a1ac430786130d2e1b7c23c8459111e13343e6834b00a20ee43c749c7864e15ac3b6884f09e211ec36d86df0c1e184c34b86b1076e0ecc1cb888108260f941a587af0f1e25e402887cc926714344e447018b2e16542ac89c68c3315cc19c832708b224cc38086190d2a0d0a4f0c0dd07b9277e19384c108f527760ae80f093b70f942c049d98826274a4ebc47913ab15441db49d3864e0eca4e8c0dd04d1273e1f2857e939b05544e5c05101ed27262fb85c49387165443585970ab2270c1a18337138f12bc25582150a4d270e2ac8321064e270a4e2c4cb090d270e24288888d4b20c42fb88928c0f0d5430386a4938308340f049bf8daa18ea4dec8b30c6d26ee2d9854b08e926de0ee81f29347268c0c589b69373090c13549b7839e121c2448379004a0cca4dac4c7069126ce06e826a936315d40ce825a935f00d401b825e91b7153c2a488da935b15cc28d84390a6a0f2437986b78e3e1ada4d5c09b13530fec08d4181848a09420bac175030119f631186f10cf9269e09d808d00f926962ad83c50b2e166419783689347062c198848893430a8c179499f91761c3a105c08d041601f24cec51b0872176a4cdc70d0bfd26661128536913f16142d641718ae20a8c28d84bd113d05b60b6806d02e10206041808105f1265e1cb83ca8bbb11642b684968bb717742a185da932b164413c49938a92153c2ec49918b160a5c2d788c505ed263e38a86af8e121aba4c6c571055609724c5c54f0b5d262628d852c930f15642e149858be6244a350c6a106a9260e2f885c093030b3c168807c92ff0aac41846318c620d54306c60d0d4d0aee15c82ba92fb10e42ec497b859a09a24bcc2510152228a4bbc60f12b125d62cb859906d125ce2f9830712e30b14163807c923b104422a46e3923a1b8a4b7c2b704d115ee2f8857a92db06140e9496b88c612124b4c18f12cf142424346438e26190a4b2c4630911258e0d481ce92c3162c2d7495f8df61c5a4aec22b0306074a4adc2c30bd12566366845492af07b40f7838100c10aee15d807c92ab1b7c37d86b092a7069c15f826c92a31b5438c494f920a11324a6c209129704e403e46478c2e191a4a4c22900f9251e37a89458e261b6a4a1c2bd0505184630886ce928316fc2e28597115924fe1cb83b68c7f1c3431f493d88aa241648286ac927708ac0c181ca927314242df465d8e1a197249bc22b039524d60c187e0907720ec0094933872e15ac2ab49318abe0f12497c75510a601f236ec7090db9202640487410025236e46d82f2925b1c7417b492b8baa24a647c86ca924f120c12849258ac21222491c8bb0ca124860a0811a923f0f8c2bf491d8e3e1bca48dc2ab0bb1198e331871f0c65246603483550c3e1c34350491784ce09ac0a180e4922b10942e049138b2a16fa488c4c90af9243e46282fa921b113c485c6890da71b54369490987ce1602483c44f0e231c44482c7130d99240e1d083dc92030f042c048ff91861bd247ec8f90de5236e2eb871d91b61c72373c7090dcd19b630b866c91f7104c0ab844e91f31c7c38e48f78dce1c2439148f5848609a2479c59b0ac923c623184cb095923be30c86b7079523b621c844e91d7054c17d48e98866175246fc5590b2e166446f48e78e46199e384866691cb090c0d48267095e12c423382170a4d237e2db88df06d1238e39188e18e121aea46fc32f0909237627885be91b71c7c34048d9896a15f246bc3a107b12356389863491a710742d748d18e02155a02dc05b03e9233e349862780d2183431348cd8832113a359c4110769185630a86b2919707840f848c782ba231a464c8c505e9231e17a85af118b1a0c461c7130e2123061f3857e917f1c7c37148bd8d0222ee38f86629173004c0d788b7813209aa45ac00b032522ce38486848c07001c03485ff0e1a187a300c0070c061802458c6fb0dbd22be1d383e08d17185c34548ad883e108c1b448ab8e261ab2454c06d00de0b5a453c00706aa180438386a2914b060c12848a3830e004a450c813101e0c9c1d8436586ca004a44fc19d04de125c2a9825a8773029c00943b3876614fc1dc489d8842109c1b4489b8342147424b489981a610ec15083cb0aaa097220bc41708a9225e05380b50025) (q (ReplayFast.packedGroup 6 0x1c124cdc1971409250e19483b2919f17dc2bf48b9882605544e6884f8c6e2842426c5370caa1bda425c385119e0c4a423c26f04e21dc241dc83b0f25210e2648463107f12242438379066520ee14487d0906f1a1431b89ca906b17dc2e08307061a165410482dd00db01b4119481f8ae2096a3f8c41902ae04823ebc21d09ea24623ddc6270d911e762d082808efb16844a1474b89f21f1208cc5a506c604641268286823304641b1474780221be238fc1db067601f2014c02900c11c4e00886fa8e1b15d4505470b801e22e2384c5771335004e3b480128e0f1cb438347058eca1c12381c73d0e051bee3a286fa8df31d5441d46f18eb21be2377c7610de11ba639886ee8dab1d7437446c78eda1b52361c7350d8d1afe39c86c2874716641d143698ea20da2350c74f0d4119fe018867e8637010418d430f8e920c3a0d9c03f03650cf61c6833c867f0e3419f433b8ea21afa189c38506260cea1b4c74b06d100360068368802300441b44013909a004a383c77d00251c1642580128e071fc400946fb903e004a37cc83f00251bc642380128ddf1e7400946e99086004a36ac84f00251b1e3dd80128d871f5c00946bf906e004a350c835002519fe3a3801286c70d8c009431b8636004a187c30f00250c7618e801286b30d6400943198632004a18fc31f0025182e33f860a80d31b1c03440078d8e001a302c6f10c09193e383864e8c5b1c1c31646918e0e1a42346c70d0d4117fe38685fe8cef1c3433b461b8e1a186a30ec70b0c39196e346865a8aaf1c242ab46998e121a62310c7130c4119c638986708d531b5435f469d8daa1a721bac6fb06e9021637d80848d371bec37c46298df61ba2312c6fb0d35137e38f84de87e71c7c1f945578e0a155a310c7030aad137e37784de87e71b0c1f943758d520dd2042c629010901a631280688c3b187403446098c4201a2003c609000d181630280068c17182c0034a0b8646282a311c2210c45228e26388a2945b15cc51648b9802222e2502c0351409268e00689a293af15ac4eb49918516264244cc5771131282618b8a08941b15ac50649df8ad6277a50bc24904d1226e2ba889a87470e8c50b49b78a0a26da4c6c23b1319069601b81a481ab00d406a41a3806e068a21fc387087d0cee01c833a81b300d406c40d7806a035a4d3c2cd14d5082e1c8820a87270e3c4d3433386320cca029c03b00a50e2e1c5839281cb00f407240e3807a038a0d9c20d036506be01f81ae8a4b0e4429241ad807e06b2519c03f0365111e1c78446875b0c741d6433586320cd2293c3910a4d11a618f8468888b0e3c222433d86360cf20d8c03f03610cfe18d833e81cf00f407340558076015250fc211146522b62ca88ac935700ec50f4125824a26aa538c51b08b2125a537c185102529b650385ae93370e5c06683ca850b0a14034462b81ae001c4cd862a94d716842f74129820e04a22ffc5ff000d29a60f081ec94cf06740e0494d886617ba339c68d0ce519be38f866e91a302344a646618e3e2342306c5a305010d560ec83550c1a1982532c43307b10006088800103b1298e070826894c315742f54a5f87f20fd42f54a5d86fa0dfc0f84a5b81ba0f7a132c03d007e099251bc80d146d296612485a303ba0a0252bc2bd0bd929560c2848c94a701bc03682dc94a3145429a467d8b0a16ba311c21b04460ad615a867d00d10a16378862284ff0a142ae827e949f14542584a4d87f20fec1414a4b903610e44084a498186097a523c0db07b529161cb83b494870e441c684b094830b0415f807c947f156c2f344e98bda17ac1c8855d09d2099c0d48524947b15341d84a3b872e0f32218c463095510b6218835b085928e606183da946f1d0403e4a35818610cc1ed4a3389d6077a518c39d086a0f22517c5850bb128b625d833914570d0c1e486b70d291aee06681550796113c308c6110d7528a61ee83df074e111a513c88f0aea200a512c8810aee200a511c4cd0af928861158304943f022401080ff00a528762c58a1b883216ba353c6a706a9262e2a0898a943303d44de82fa942f107c200494b84d609a4109894a942b1acc4c785ae9427157c2594a118d9e1152507c5670a9e154c2d986df08e928361cb8327076e25542394a0b89760ca45048499092a067c28b88a69413117c23088a68d6715a435942f184e20a5c11d82f1117a27ea503c54d0769281606480c50c0525de1938976940715a42d98a01931e0ed24ffc5ad13fb23fc29b49fb819a15dc12e49f9899e12224fbc339093127d6117822700f9269636f847292bf055422a49518b561b7e4af86de8c77254431d49758ace237e27c85ac915b1db442783b910ee02b405f80128c6f1c2431b463d928216544358597109e0ee443b88ad11be26942bc88928c2f185c31e461f8c3e01a24a0c59510d6213c4ba89c70b2a213c43583b9128221da4f9c33908b2125232bc6850cce26c2309c6130cad27c60c187e89173157404c88b904d6084c13449798bee15f21dcc595077225e444449ef913a071232ac7090ca9270e0c4825092f31574128818f0fd122ce4858454877313041dc489d916619521dcc3b902f2225e2ae82508c3305741a582f90c1f22cc34c43b9864e186430786f50d9a1a5c329889d0b2a224c1dc88970f9a15f42ca889307720c9c2db85f71062) (ReplayFast.packedGroup 6 0x57413a822115260be414a88f5150a037c0158808914717dc00083d11146275c3f64ab981c2111c1ec4ab78da61bf255ac0a90df529d620983b493af2a1c02885f7098e29d4414832706961a5c455894513ad29d62fb8a85031e1f4a451c3d1114629d2559c26904d62ac610981ae955f118c2648486955b16440344aa989922a6e1f4858095132a2453c4a998b22015a451ca8711452a4e3428637151709d454d4a898d0a18dc32a81bd032a09ac06189dc94f309d453c4a8782f22a16121825094ff063c1284a7584ea08842f8880302ba0a745454a6b895612bc10a852692ff175447183c892cb101420786a68ceb13c428a852e87a31dd41e88674924f0fa42bf46758afa12d412189650cea1e1c49385c492fb0ee42e046758cea278c29b894713bd259611080850ee519d627885c487a31dd412187770bee17c43bc878f0b220a741e887850ade10e42ec87270e4a1aa4369869b132e030c134826b04260b6409586748e87123c0d7467584421dd4121877f0e5619d406a862d098e114c29a815f0a3e182233ac0910e0e09440c6877287a317dc2f882430cea278c1e846758ef208843c78243091e146c25e80570e4a1a6c29784f10ee609442e1818d0e161c1a1e8c5f70be21e2426383c70ef208843c7877f0e561dec1e887870ad60c9c32f86fd0dc21c9c29b853513ae11e426c84fb0a3e1ac42a286250bb20d2c0278a128cbf0c9c2b5869d0c2a0d0c4e989d7076e0c4c202840f0db2151c34788f90bae146434643d184861e0439684630992160409986b10cbe0f442b285b704a2121401583210e0e0ecc05484130edd197e26484630be2090c38084af095615940d5852707520c742708191090d04ce23186250d3614dc29a84f10a2a12142558321066e0d0a034c56f12f9015e2b6851b0bad0006099805710ea1e3440c889100d20002320c6990ded0a4e262832713ad00064178001112a1da4433830d060e25c411787e68253103c509400190320aac2c88571047609cc43287670fce00044d8888d122215f444384b500a225941a586950d2e189447c88ab0252176422489d280d3224441785f5112a0aac2c88571047609cc43287670fce00044d8888d00a22594263834b0d2a1a5c31288f9115604a42ec84490765000611d82730556164454385710cd622ec33389bf0e861c8c4bf85d9087a187403482850cea197c32082930001015e099825300ae201440b85f7150229aa389c00d14fd015e02b8712941707643f2427d801a282a0ecc863153e2a4a088c069050a197c32081d9022209f2389c8730e261e2a509c437087a24624bfc04b02b603da40ec051098e07123a1c6cb0ce11c4e13988b90cf51a4e50983e08cf72a9c3d540578266015c542467990a62a7c53a467182aa27b2303c00d15310fc61cd83b4832f17dc2f8883080af015c129883500ae1f4a097c5f70fa504a631c89ca81d7196c34f4057810a015c2fb85f112fd015e04285f700ae2092042c5c50b821574042830d03d60942042c5c10b321714286850510462a7c389405784e617dc2f88831032e03ac45c823b04e616445438821103a1d0c3cc812f13f626c402883f10446272c31986390cde021413d805702510fc60288273131a03244258aac825f16442b8823b0cca19ac33386070ce226fc391864104f6176409783f1151103ae11d82730b222a1c2b888210e8605540a6815b050a01a431386410cbe1a4c00089fb1362263418980c501d626d434a866f11f209ec2ec83f1022100062c886650cce19c4391827b132a17642eb83f109ba00020cbc23b04e617dc2f888310b222a1c41087431552065c45c8292832f08ec13985910ae2208440e87430cf219ec348860713f626c44c6825b062603140cb8601008e2ab607b8a8d1369181e33586670da61c8c2ec85d7086e14643038aab881e1152554c155029a056c14986770c3d2a1e2b8819b0a3e096c47385d6950b094c3bc85f7106a1e0454241338266205c14b878b108e2a9c54387aa954f02e4054870495032034540413382662a9c40c496586420c9c44384c9031e2592553c2970f1a211c54e8a870f592a7605c8a918152004a546c6250c7104ce4238a9d02662a444068777151a2a0654f8a80951b17c440d815d05462a32548ca91154b02e40548706950b2a7c5424aa381521be2544c111018a03c253cc15d05f104ce54e884702661e5c406880f0eee054c5448a9f0be2206c151862b844229e417c4133953a211c11d829715221dec39587810ede2a241448015153e17c43c785710b2208844d08681117619bc47c898d04b609ec2ec81330126065c21c862a9543001c32f81d8953f17042e285970b3214340064a9d8fa21dcc548c84715212a6e0ae89ca9533004435f4a9784420be2549c5c10b8a165c2cc850d1415248e4d8892303792a264238a8915261e343bb87830ede0a2454285f10f1e104c0ab82211166268254ac6d308a92a4e5488809048e09440bc88a295230a5c547c15d151b0884545c83705f12a263c588170f560a5c543c153106e1ab2542c5c10b8a165c2cc850d150700443834a818b8217142cb85990a1a29fe008880894fb00443744a7b82a60a5c3568a798d121b4c4f64a7780a226d253ac5c10b8a165c2cc850d0e8d266e0cd899a94e710cc2274a6b900a20d440c4a0b8022))) (q (q (ReplayFast.packedGroup 6 0x2cb210ac4af095608540d64b5f87c20f64071857902860c1a5aec6a90cd52d6e47e8534925724ac2254b59831e249453f447f84861324542819108fe03043858564965f1ea405c8b2e96af1e5405c870296ab15a42088b330b552bfe1c28aff0c820d22475c22111d52d4e13982750fd92d462b48b2d0e222d325a7c15b12392d360aa891c966f09d42b48411166d2d2e27c84c300a20c9c5a24b49855608ec55688e713f52be626385ab0e2a1c5c38c86990d361b4c4da85370a5a112c10d82230a362be25a3c5f50af92d062b484110b561c5435786dd16812d162b48411168716ac1a586990e292ad6542802b15692d062b48a8502f211d42a886b2967f0b0c2fa8306967b29041834b3b8d5e1b744eac9d508e5231e2b48411118d2ce611d82ab1362239c54c4b378b160a2c0ae8221121e16ba1d5c3ab048e159259ac10d07312cce38a86af07652cc638a86af07612cbe3d480a90ddd016e117805a95470c1c186822f12e10e6e05c8aa2848309041cd8620965b162c14688d29657116c23942a98476032415446018d4611743004b298e5e1e6c48c425784ae070a4bec68d056225f448c4b0784a2091c5834b278556175a0acc21f02b20bea592c5190bad2c8e02883489643090c1288b1f8322063c58ec6bf01521e4a58dc38708952c661238702962f0c5418883b096170e242964af788ba2c2a56ccad915ee24623adc85910821d6c48c4b15874e1592589c6b70799266e12d899b04b9282e0ac860885530aa412e432d94160cb427d868c9623219c006801100252c3e0ae82f48e8f214c3a34a838b32165c3c0800d15050546025815101ed2c3611087d285630acc158861e961705ec23a4b0981522c1e05c8808960b012c0ac80f695071e042cb859915052c0e144815705e900660de801903852c0601a803301e92bfe1c4853484070c7418f856483ff086c0ff8203037a11c42974201843614d429b820108e206f257ec38708a52bee207844a95ef0c5418883b687e7052c14d82f487330e64202843707e52bce1c483870ba92bc618a83170cc10abe2c8843d055d261e2c882ad12fb147c2eb432d941611ec196868c810b261c245400180021ed43e087cb0f9202143d9897d0b8a17042cb859914f614343d84a7b8f7e2bc24bec7710bee1edc4238a7b09b51ee628a84ac8ce7063c28488970b85155e2ab87228cbf22cc35644db8f2204a63d88129048e02e4361412984a2063457940858f6a090c3e087710cbe021426d8af50afe090c3e0877107d20f1c4be815d0251197e12187b50cbe136e2b584db0f89197e2fb87b70be21f340ae8af715ea090c094c73309b61f140948afa89b729fc3d841298aa2155414e815d0f721ccc3de83270982197c57587290e421c9c34586731156251436982f7132a274c2398453044a087426d81288cbf13041938551053a16443dc87bd04a205e423c865f0dc12bd61448af495f70a7419384c1076e1aac35a86b1115623e434586250d9a2bac17b834308a6089410e8af9887a212a57bcad108721c9c369844f08262bd63c88a8500562bce05486c295e3003400886c295d70a7454c42058a3625fa000c001040a2baa577c15d106f20dc17a4aeb95d62002549c22104ea057454982fa95d72bac43a4aed956e14d2575c78d0fce2a140c7818d110e004c05487ad13d305544f44a9185122a143f387ad07a30634548420580020f441024ae78a3615b42ea4a0b89e6116c23a42fd873210141da42af855e1762102ca0b0ffe1e2c4398205105a1f94121825100561d944318aa7031e1c143d5888501320554209856b09862b9c2cb85990b6e1c2c135826904fa06ac17e8a4100bb01744654ae78486094401587050136027c0c7888502f2218c2e184f10a0a143413e84010866113c3668565128a115c23a42058fca0814442878b05be205c4398aa70f562b9c2ca85fa95d315bc43e4ae7844209d4144815305f61a2436986831156190c2b588630b861414286827d082629d4090844f072a041c219840095c323f429742058fca218c0c785090b8615642cb8599091609f41bd81f303ea08140f043d180020f4457087f68e8f00343a34ae5853a1ab2571c5150bd12b863c1880f15c219e43ee4ae18bee17c4412887704ea057414e822105f21a1431b865500a2131c56742c1861a0c1c16089f495bf2b6c43d4add8966217a56dc39714e929f60068a7c95b300d401980f295732ae41ee4ad7880a246256ac4b50992205428d8abc95a70a9415386089587104c45189cc9513251434b48a38c6a20d645589d287a3228c00083d1106a02160428a890af920d63f6808510690f461e887eb0afa2a04544c5c5150a120c0c9c02b03250f461e88a8915852b462c8829d00d12b3e12181c3032a09ac06180f2959b13842924acb84ce09ac0a18ac781320392544c2210b8215744a0829d04ea2a142be8179096a2a22561c5c50b82165c2cc8aa90a1a1f3a554c7f5001a00443814a8f84ea2a3a4ebc18d04a1228e2f885f700020f4445187eb100a206c11089d71022292c2b78ac710262aa440a84bd15852b26369844e958f08842618ac2958b22ac53a4ac382ba090c13a8a8502f22b0c061826904d60a540ca82f9113a06f2561c39713ba2b061e58abf8d6e18ca4ebc5f713ad2af629a86ff1577185c4e549d7900a) (ReplayFast.packedGroup 6 0x1b8c29a4bff8bce17a4219829517fb114c48582f897f710cc2f34be5898e14d256ac15d02ae1ddc540c0b30f2d236646c809d150213c456a87770afe23041f2880f10220e5c2e28be508062fb636688ab07692f962e285bf08060ee45ebc43908952f1602885350266070c4da849310292b5623f880504ea2a042788bd717ca2b544074a8188fe201411087d117f61ddc2bf88c107ca203c4088ab70f2e14dc54086f517da100c5e24bfb88fe201413a815d0442014429b8bd98dfe185c07b447f8bee2f6423f4bf98a362624371c6e3092911fe2fb847f17c6249a5fbc2c50a492fd628d892a97e7100c45588a097df14542f349e3892a1bac37386a90e460f242a68b6892e702744a4c9e308e911fe2fb847f139e1dda23fc5f71292247c4b984f108fe1f440c18b7d912e16fa23fc80f08fe204c1938979096a17dc3da80510b8a100c584c9d3159b1ac4312834a88ff03a44bc85f708fd25ce2fb8949123e203c074897912e62b34409847f899e1ed413987eb161211fc2ad85be959b25e425a809d16fa133440a89770dba1bdc4c48bf292e717dc4a4891f101e25e425a809d159a204c5be84cd102a25cc36e897696fb0c9c4bc84b5013a1ed413980510fd62a140bc8b7d08f52b362678baf08fa1ed42cc83a704e6159412187ea92e71bdc36785f712f212d4247898910360ee44b9879702aa104c22684330bd6179c1628acc92e720343a08bed0b821344210842717e21c4c4b884e10bd125264bc84b50bee0274406874117de1ed426784cd1026205448f8459101e0c9c4f4879717e22f9427884730dba1bdc4c4881b12e625c44a44be5901a17142df8421084e2f925f9c98510352cf65f88b3d148225260b0894906092fc60b3823106192fbe2fb857f172f0f8c5cb4bed97da17042e28599175d2fb64068421084e2ebc38985970b7d2fae12f8be98cc603ca5e2c8ab0cad2e6610b8524971f11cc5c1c95507612e060a983b511aa03c232bc397075e0274450448184420a8c32b89a0813b02745e6880f0ad62e0a04ecbcd101e15ac409856910322c245f1881717022ebc04e85f70b762f1204ecbcd101e15a440c8599090215ac4098b09102e2f8c5c08741173220142e0857d0afe24441fa83f708fe0cfc2b283e9013a2e3a5cccbe30eee2e043da8275179a2e5e4078b0915ab22e43cb4481979a203c2b588130ad2206424085090fa112065e6880f0ad6204c23188150ad22064584879717c61ddc40b8b810f6a14f45cc85f70be22b54402881b0902055413a8b9717cf2a143f54b99979a203c2ac85690b7e206256acb810f6a12f45e6880f0ad6204c2b4881916121e5c40b8be30eee14f429c85f70be2201440d8157044209d428d8ad5172e12343f5802b173202644044be58b2e1c4a5f1c0b517c3029c4044bdf866200ac2464bdd867220425edcbab0a5d2f5613a8bd4956f104c0ab8ab697b31f444d7cbd7150214144d74bd78b7e17142cb89ae97ab05741108051098e03dc31c86370d361a14367853505f2174c2294abf87962afc0784bd3897a067428d825f1716125a5c0cb81102d2f4644d8a0497032e042678bd097032e045e8c8130ad62f3e4078bcd817e02b440449af901a107c4d74bcb8b2a15925e4c15501e12406480848c970306241288561013a2e042444bc7852a1b2c47c806891cf150429d88e696bb0ce45ae48bd936222f417c4b97897a088428d8b96978b05b40004bc38be215f25e0c6a90dd52af625e822104ea05745478abd052a145428d881b07722efe2f885e891cf26c44738056977b133c2be4bbb89c216fa5dcc18710112ade22a8ab70a6d2ede0c187d0976b17c42bf4bb38c4a1b425d8c275044220725d7c80d0a02141c3894bad917e1262578c463095d27be4f782fa935f108c389462f80a20d2a302c2a1029e0bd206bc8bb15e226bc12f825b0c0a04c431780d696df0a2c5b74bab8d361a1a500c569083a28045964ba99176096a5d3c3e311ad2e9610681de849b093408a8282974715b419c8439092a114c36986ea9743050c0714b9f864e15ac19c893f0d6218941a14b9d830606025cdc02b01812e5e2b6819d05462e5a5ccc24311ea09ac14a8195172f0be424b86290d0d25be124896e825b0484091812d00b2186c30f4b9391721f2a4f3c41302aa2e4c4008b9513ce1f2a5cac27311712e4e209815513ce1f2c5c98b91972211525c9c41302aa09d4417824300a2115436586d70d9a23e430b88ab01de274c061888704d2132414a82c3056e223444a8a9910312e4655d86d693cf133c4f38886971f0f845af8b8d826e038a5c5c6290cd12e2601683348c07011c07b40cb81ba240a063c0cb018e180a5c3c23d047e17fa5aec575097e2e1c2a9855113622d741e44b878aea067413784990dda1bac33686a9136215541e4490f921e16d25c2c4f109f22e0e3e8881314fe063c2b0824709162e06016880896ff01442b484f916960c9c2a5847316fb2a241a54b7b8baa2de647e852c96ef1d042bc85f5103616142088b4b1026132440a833f0a3615b4495843314960f642b18a7f0fa12dd644f88ff0a5d2dce5b187d096e318dc3674b6f851e2db6584879696d722c438b85ac96d315bc21c85d496cf16b447f852c96cb09cc5a44b63831e2a125b0c4110ad216bc38a86af13a52cce2b4841d1666)) (q (ReplayFast.packedGroup 6 0x35421e8439102a038434386d108aa103c099884b14260d0c34c86f70a6a14b411084f109e61ed43e88813034b06145574133854a087417c40e18c4a1a6c1a18535043a212a06ac43d0872146c28f85191096284c207832308aa2ecc1a140cb82ba08940268bd90a6a146c2e9881505f2186434383270266204a04ac29112fa1fac2de85f108fe20142c084b51036032c40a84c9099a204c3da822101c202540af804f08a61b5c36786d10cb61a6434d81c5069611c429b40958b7a17c440d847f100a160425a8291019620542648813099a1ed44be87eb01c2075c28c8221054a0a9c39f88071016025436686f508a6112c29b84fb1232101456a880e812b11fc40285bd0be2206c39f829110162b4c2c084b5019620542648813099a1ed44be87eb01c2075c2e7851904420a941538295100e251404a853709f6246406a81a508a61b2c36b86b70cb62a1c04e8479103a07140de877706820654518826d01ba20420d2c47f1806201206ac64f0d22154422e846d08de06940de86510cb21adc34e86d306860d2c2298313008601440a483cb0eee030c082409588fe20142de85f110361cfc148880b15a6193c31686910b0212d406588150992204c26687b512fa1fac07081d70b9e14642e58221054a0a9c37986ff0dee1bf435b865b0d321b4c229844b029205740ab87770f2e305c18980950aa211741e581a50186070c0218104812b25143f5809d0e7e201c40583ed09f624641f786210796025406a43ed848625ca0ebc221054a0a9c04e873f100e202c5f283ed15da1bd437b86fd15a6251434c86d30d22114c0ae81570eee1e5c60b831316d2152c2c6858f123213ec60c40e184420a94153809d0e7e201c40585cd0ba62f9437986ff0dea1bdc32d89450d3203840278a870389038630f8c110cba116c27984df15ee075a065c5bd0be2206c23f880505220a9414a897d0fd6160425a809d101a1d0439f88071016123c28d856d067e032c2198a4b174e0f7c1ec880f01ba03842b1877704ce2af40ca87b5099e069c409807d08921164193807f1426125c27986e5128a2caa065c741091e0cfc2b6851b054a0a9c25a809d0e7e201c40583ed0baa16342c78aed0a9624642248813099e1ed41108be518021bf419c86d31022114c57d815d01952bb60af822515da114a1f6c7270e4a1b4c34d845305d614d2148c5bd0be211fc4028581096a206c04e87410e7e201c40582910f6a13342678815067e204c28d856d08b226741f68225043a112430487270e4a1b4c314869b092e14b40ca84f31812284c19083270896203c201894787420f12304c51b00ae176c2c68a128893116427d83251312251c23943ed8a36027429a86f30dfe1bd447c868b1156015c2ed82f90a9a10cc2248ba711410a464be87eb0b7a17c423f88050b0212d440d874104420a4440984c9102a0cfc28d856d133a2f9437986ff11f21a2c2ed8a790866296c3bb429188fe20142de822112fa1fac2f88581096a206c39f88071016302c607851b0a3e146414882f90d0a1a1c34486990d361b4c29b845508a613ec1f68439087a304c60842918b7a17c423f88050b02206c4be87eb1816303c28d85190a3e088425a873f100e202c0a7815d02ae057c3bb87970c121a4414882f30d0a1a1c34c869b182e14dc18984fb00d219de2c789188523202c23f8805029e16f42f8881b0b0225f43f585a91816303c28f873f02be187c33b8157052130661928472982f0d0c1938c158166203a608c4391426212c1928342981f088425a881b0bb610cc5258be50dfe1bdc345869914f20be43bb814901ba0f7c082833700860d22605c2210e521a2c17c8c0382ae2db24bec5bd0be211fc4028581096a206c2d4873f10160a8c601848f099213343da822112fa1ca4392868b0d360be44d08535029e055c0af851f0c3e19dc148497d8442204c40d8c0b0a32088415185710e7e201c4058c110bb201a421e8437181e15c434f86ff0a6e13ec4be8c138d46013c34883131369304628c851f04420a8c39f8807101617242c78c0f0dae1bfc2298537029e057c27d8918981f1a2c53c82f90eee055c05887969817206c1518571013a14d42ed85d70de61bfc37a84331496153c2a688bb0d1622ac12e82f9018611241ed83a11141300e2de85f11036205428d847f100a0a8c2b88581096a1d0419f899d1816300c05b8ba70eee10cc0ae85db181b24a42294c0b8a3615c437686e70cda1c8c02b85db0a9e10cc12e80c307bd300e4078c030a360a8c2b884b5013a1cfc403880b1136125c0ca819d0f6a133c40983271812015c2ed854f0a9a163421983df018609743328669117622ac312868111420d2c20780811425302639087270e4a251434e869b08f20d2c29a8c0782f2010c602c2190395300e151854b08b2015c40987290e4a133c336862902e21ed24cec81b0a362044525899d06721c9c39286a90c520f245f9c55109292e66233856481971ddc065880e945b03344d7c9fb0aaa0f2a4cdc3cb0a9a01a246cc5550a8e266a017c02f066516f604e88d90f6a288c2be857f102a12d42678813135e1ddc46083e5101e20441938339072e0d0c516869717e616f24d7c8d90f6a15f426788130fa2060c58389af0f2e27a440745bd91b21ed451184330872206c4a085e70bd616f42708b989803) (ReplayFast.packedGroup 6 0x104450a4907920e16ba530c8f9145d295617a89bd01e927ce38885ae935b008401581ce933b024c40c84f90ade12d4266881508b20ce45fc499b897626224cbc155119925f60498b85103125ce5db87b4920b133425840bb8bc2085c16c40ab89f20c9c5aa405b95f210643cb80bb01562022012c4cf045606140e9805b091a009402941a58fa213c426384bb0f6a069440a467789f213044ff465d8126206438c86d3169e1c5434c871b0cb61c5c20885f51036161404e873f100e202c5bb84c700a22d2c225834b15f2204c19184f50cba086c509465d8d36131c5e24649902a12d40498819013a1d04267833f102613e422c863f101e235c1d0843308a61b344a288c308e616d41908403078918fe27c8977123a1b4c370462d89760ce41a446218da6112a30ec5ab0c331c4422545dd8832104460a87968b9b18441e445cb8822172c407447f8b5e1c3c38a87190d6e1a6436983cd06921154061804308fd172e04988190b7b106454045bb896e29c22dbc56f0a3627ca2c7c4f91025137e0ae822104ea0bea238c471145d11fe0a4810488e3238c1e7446f8e8210642088797101e2f7c055831e88db227c15188c888bb243c2da8221044a087438d817f0d161924302861c889309c405b87768803206c1f7c5f50afd0fb65308268877b22ac359437197820f3a196c9f506090ba61ee83d9028a0b9e04c80e28357176c47e8be481ab1a1436786f70e460be42ed8069029e057c28f85190b1e246429b83710895034e33586670d521c8c4cd40cb9216114a049c09308fe201406587eb04e22f8c3bb40cb88fe20142de85f10126032c40a80d5096a034c3a0833f0af2203409580dd01be1ddc13a87b517722a12095c3df07ba28a42b1814714c5034e40d856d01a6267206ac5bd0be2032c40a809308fe20142c0812b01aa1faa069c2e901a504ae25d881b0ada09c4151877707ca267206ac0cb102a16f42f8847f0b0212ec40d856d0126201412180d504ce09ac14a8143133a0b641f280df04121ddc13a87b51772073206ac5bd097617c440d856d0a36024c23f8805032a03543da822104ea2f943bb86f307ca22fc40883390935035612188a50fa1034e25d881b0ada146c408899d06722e8c17385511359032e06580930b7a17c440d847f100a0274406873f100e202c06a857903561c04095881309820cb43bb83e507ce2044525880f0ade0e5c1cc834101a612ac535851509ae2bb448c858f080a24aa069c47f100a16f42f8809301aa15e40d5832d0eee1584069412b88c616f42bc85f108fe20142558a6b09c204ac24283e706620ef43bb88090aca09c412587ea865b203413a82710f6a23943f541ab8e820cf41eb83e50eee09d413887b50fd606a44dc412b88c60d74280802f955e00bc24240d5812611fc095880481a7035412840cb812616f42f8881b08fe2014153843d01961b2c36786b711f21a642ed851b102a034c095c581099a1ed413a826f0eee1fac54280d580562f82069c81b087a201415385db0a36205428a857901a60cb425684c108c6204a069c81b087a201415385db0a36205428a80d5102215bc034854d01a503561f28777151e09c43da81a90fd5034e095874110220cf41e584ab0186034c2b087eb03560b6413440cb88fe20140a785bd0be2206c21e84528127024c26084bb098e204c40a87b50fa214240d240a385f22eac299409587ae12ba049c5bd012a15e423f88050be2206c04e873f100e202c05180d5029e05740ab815f0eee0f941f38811101e0e5c1a083990c3e18fc06580930d190e66152851f043a2d6c2ed4341881e0c8c57d810f920a0ec2049c56f0b1e101422586cb0d6e0e644cb8093021d032e1cb809d0b1a14645b487210e4a22ac34d80cb076d03862c6867681ab114c36586d70d9e22ec47c868b0cb61a6406a85150a362054196819501c21ed411081bd05f205e41518be6865b1d0425684b108c60cdc409833d06860f8c193880e85230e5c1e440e1832a06a43f585710546264c12d40d588a61b5c34581330da21a6c36786990d9623e445f8aed0bb614d415182a7043208843f587b50fa2035402180e08317030c47a40e18a6a08843da852d0e7e201c405834b06420db40658291101e204c1f184f3102224642c78b6881ab07440e981950352061440a85dd1025032e29a82210f6a0c8419382911025028e2de80950af211fc40285f110361cfc403880b0866292c1f283e30eee203c0ae80cb01aa0384190832710260cb440a8463090a12242788baf0b7616dc29683a708022f642b2805101461ed40c58808865b0c9c40983230642202c403873f0b7a17c440d847f100a057406580d50ada2af43da82910de61bfc5ec88bf0d160d04099849508be284a148c52d09e229543e840e19016201c39f85bd0be2206c04a8a4b07c6203c23f880507ca1ddc0ae85790196035421b843d013a038455e87b505221894458869b069614d40218219043a074c3e8861f02f20614196881285231ed42b6815d0e7e201c40586870da21c9409984550c3e103c346860908be0a5415187eb07da0d2c02183ef092e22fc37985350a5a0864279829103a50fbe31c819504da030c07843ed88be1a5434c88bf0dee125c29a852d032a086427981cd052329bc3e841d7868612540e2c8bf0d29038640588070e7e)))) (q (q (ReplayFast.packedGroup 6 0x1cfc4058411072e12ec1028b47100a2dbc2248a3b04aa03442d7854b0932071422f44498d721af4461862514910816408881b1496161410241b796561fac2ba80931032204c25c81b713b6204419c8909101e104432b8b730d56095435b8a3a836f12e422c8b2b0fd602742c781b71022267419c881b0a660c9c4078bcd089220120dbc093103212e404e83e5036e2dbc402857f0bba17d44c5881a836f024c40c84b90e82123c19f809d05d6203c5d385dd086616d44fe898b0e32206c3698bcd08a20bbc40241a58eee006c3da81b7034914ce2398a8906850bae26084f9064e02742088b4b0b6a15444d241a58b9602740d28805168e2f344be85f5096a1334267880f136a2054409895512ed06960498819034a2dbc59587eb013a1cfc403880b0c0a2f1414f82eb05f60894299858f0b5a16d42c48abd882a2af2175cb2b0fd60a7c049881916de027439f880710160bac0af853301af12d42c780d68a670274049881915021cfc403880b0b02242422f83e5101e1a6440884110d9e112c2da84fd175d0696049881916de2cac3f5809d0e7e201c40587150e2e1c6434c86af0dba1a6c36981a5178a0a7c5e7858112122f641f2880f05d6057c4088411072e14cc22583b10b0e0c8c5d74bcf813a12d426684cf102a204c4bb8bce97b3024c40c8909123a203a299c09310322dbc59587eb013a1d0439f88071016035c33b8533096a12ec40985150b0220541f28463067a12aa5e2c2f502ae1f443cb8183160d172e40d81b90b952eb627884f90fa2204c0c184868b1f024c2c788188b972eb44be80931032161404e85cb0b552eb638b869b1759163e267858e8377133c2c041b983721abc36781ba83730f9440883e7101e0e5c0498819082202741da41b78eee006c3da86830d0a1a1c34488ab11861a6434d86d3149220140dc8b470bea133c0db857e8373024c40c881b03722eb62c08bad099a20525d6c4bb12fa26225d1c4cd0a362052524c09310322dbc22f49b58afe2ef40db445f8126206404e81a50bba16d20d2c093103213c427c88130312133c0d2848d155e1604190881507ca2f741a14375902a0f941a2c4cd0b0106ee049881903730f941f38a4b101e104422541b7812620641f283e710222e8c40741318b1216ba06bc53713fa27fc37f8407082a161c3458a48819f22ac1d8401b8eee117c40883e50afe1ddc22f881107ca160404988190bba04c45d68813096a06d459587eb013a1cfc403880b09f213444fe85b5091e0864110822304361c3c38a87170e32201447c86990dba1a6c36985f50a5a206c28c85850ae2006c50989b480372bdc45d832506ea11ec239801b037606e40db855301ae0d1412f80cf10952eb640984b5036a2cac3f580931032027439f880710162dbc40285f5103613442c2857109f2123c2d5870f0e2a1c5c38c88f90d321b7434d86d30a6e14b410c8223043614644da843d1426212c1928345037611ea4daca2f08a20a540a483028263024c40c845f10220f942ee8581096a02742648815026220142fa881b12fa262e2c285ab11fe2622098c45f10220f942c08b2b0fd6132440a819d0aea024c40c85dd096a027439f8807101609bc1108b6f13fa13d427e89b5131616bc2a5858914921a0434288bb117e195412d825f1136070c098804f1231292617982fb0c0a0a7c0af8918936b0884137819d0aea1c3c38d871711761a2c32d869b05f618140e1801915a605240af80430c3e04145c38a4888bf117c40a8b2b036a1d041e3833d11b6204c4da80b7101d26d604989b5103128c6409809310320f9c40789b5872e2d2a46dc4c908c6085223fc4c90b01117e59587eb0aee024c40c809d0e7e201c405819d097e0ce422f880504de172c5b7847f07ce203c1cb80d10b5e262c2a585870b12126437686e50d1619b4455860513620ec414f83231232087c0af82fa81a30e5c19c85770e1e1c5435b88bf0d5e0f345188499076203441948323141111fe049881908be201459587eb033a12fc19c85cb16de15dc04e873f100e202c11089fd09fa13d446d85af08fe1c3c2a88bac91b70ce425f854b0a9a126460086eb0d3a26d22e5c0930b9620622dec411101d1206151826f0902146c11088da88bf024c40c845f101e16f422f880f178a2f362fa88c0978b2cac3f58577078e024c40c881b149616145fa470d917e126a22fcbc5072e0ce425f8b2b0fd615dc1e3809310320274208870d07620c8c22f86bd07920fbc5254bc587ce203c1cb8093103212fc38686b288bf0ce425f8b2b0fd606742bb873f100e202c31286290932126c22f89b5867226d428e804f175e2ee62e6844a975f10ec21a89188e1b0e5c19c8b2b0fd615dc39f880710161aac35886b7117e18941e68a3101a21c341a14b7388d6116432b84990c521ac2595cb73102625f45428179179a203c19389df12aa2caa5d1c4110cad2e163708615064e2caa5bbc4f90a6d128e2ae859d0b3e099c22285ed094614921f6c13702760fb2196c16702c229041964b5b909e03da4fec9fd0b692d2e19384c109f211ac1d7809d0822228435886af11621c54239854b0b552cae049881915f710441d94aed87aa09a256ac1490c7d0a9615282a712312b4e25e851d0a692a0627a8a80957b08743eb89191503161c2d64a718a3e146448c4a6f872e) (q (ReplayFast.packedGroup 6 0x15fc2c088130bea267440d41b787c606da0a6c14d102207fe1f181fe829b006c049881916de05740a68b2b0fd6027439f88071016033407a86350c6e230c34286cf05ea0a7c1128453073a10d40cd439d8b5a16d45408589082a2462100c225033713f43eb414d8402066c40883e3101e2cac3f5801b0192053407a86370d9e024c48e88188403006c0a6819b10222cac3f580c9008e1ed40498819013a06ec40981ff101e104407a86351156160445084b50b1e0c9c2a68b4483ff011c3da801b01d22cac3a081b78b02133419f825483372cac3f5819b0aaa15dc00d80c9029a10ec56080f483372cac3f5801b0192016c319814d01e9016e59587eb0aee006c06480470f6a22ec35b89fb05420acc09a8805103617d4511881506720f3a023c0931032100440a839d0992204c27c801b00b6014425a8b2b0fd603342bb8047036e09cc04e873f100e202c32881ff029a0804334871713f6097c0cd861f056a161421c8b7b0b56146420384150d19080600d880b0e7e2cac3f581b7008e016c1ce84b50802205426488130126206427c81ff029a09cc06680510ca2027440386130c4a22c434d834b15ee14dc19582010c3e17fc1cf85d30c6603ca2e9c0cd0aee09cc45d86b713f60f2c21c862283ff09cc06680510ca203d431986390c6e22ec30986250d361b3c4fd834b0a5a114c0ff85d308760ad2328c15b0446181607a85d58a6e126e34d8638873b2cac3f5801b00b603342bb83c7008e100440a81b7100a09cc04988190e822d1c40d8a4b0b0a25f41ce825f032a131c19e8a4f16f50e7659587eb003609cc0db880500b62d1c40d845105660f1c52580cd0aee024c40c873f100e202c028839c89232dc407a439d8b0a19ac33389bf0d521b4c39180f507962da40ad839d14e2105422542b1828a038a02dc811036e201400d80931032027439f805100b60f8c407841105622d1c40d858512fa2be2158c401102a006c0498819096a13245bf881280b7006c200881500a206dc40280931032027439f847f0afe160440985f5096a206c5bf84f90b0a016c4074047965606dc4028401102a15540238811056225f42fa881b0aa6153c00d80e90126206404e873f0922203c1d083e304aa11fc2c08337102612d40288af9080614cc19083c489232cac3f581b7100a100440a8555008e2044158897d0a9e006c139809310320274208865d0b550ac604988191222247c4098b4b101d011e59587eb003603341e385550a9209cc39f88071016124440d8a4b07961144360861701e6011c0258b87056112460db880516561fac2a982390802205400d8273013a17d45a38911096a204c028897d01e618d44a2894888c322ec45f825f0932030c19b83dc88032cac3f5801b04e6067425f85dd10222e5c59587eb003609cc0ce84bf0bba2044028848f0e820cfc24886510d56070c0e08223043605e43e884610cae1002230c0c307ba158c1ca865902f629fc409440180362cac3f5827308c215d40db880517a61002248c46116561fac0ce84bf0aea06dc40288bf092e146c200446189362cac3f5801b04e6067425f85dd102201442478741067e15d40db88050aa6152c248860508c2070c32888bb11f2097c06183df08660fbc2ea465387420ba22eac5d51035118659587eb0aa6067400d82730aea123c3a0833f097e1774408855108c21814405873f00a2152c24d84910ca622ac111821b17d6196600d8b2b0fd60274403880b01862814481880f06520eda329c19d0aea09cc33286530e42097c4d881c30186032431188e907bd1816230855316561fac00d8273033a12fc2ee881100a215d40498819100e202c1f1880f0c0a199432986970d9a097c4d881c303820d2c5a781f7003e2812302c093103210442a5809d118625f42d5449b96561fac00d8273033a12fc02885750c0a126424d85530d7a070c32c869d06911af60fc8b2b0fd6006c25f8051036e1cfc40582230a361af4334862506911af60ce857504e6097c4d880c90569195e11c82508c0b12fc375869d1646006a2eec575019a0ce42ee83cd0aaa154412f8b8b093117762ba86c10d7a19b4314825f0aa612622e5c247101111be13988d888bf10442274451812620642c285c716561fac00d80cd0aee0f1c52580690e521c9c33686a9135d06de11081b68893057403480f50c2e1ca21bac5550799095e2ec8929089d09561d083e305d106de2638b2b0fd6095c00d8051036e024c40c815d04aa081427884f90dae204c3e88455031e11bc24342578036014459587eb04e6057453c86850c6e03da0e2cae10bad06de00d8b2b0fd6024c40c84b5036e2054264881309f209540e2420584e6081212ac22100a209cc0ae85370dfe081630b865b04ae03d20e2c1b7102a088404988190992204c27c84b5038a1a1c34d8536838b006c59587eb044209cc04981c5103106de00d8b2b0fd609cc11084b5033a01440e186550d0a06da0e2cb6f05e506de00d81b70373057417d41b781262dbc40c41a580ae146c57040d19186194a00dc77700361ed40d28093103202740688815099a06dc40881c508fe118c1f381b9101e2d1c2088397100a2dbc0c48bad091216d41908b30838b28c42c041b786ea03460db84cf13b606dc068880f07ce06ea068c811067206dc2678b2b0fd615d40498819013a) (ReplayFast.packedGroup 6 0xe441c785e68d77104c35d473f8a361c3c45f870084c708ec15582628e03116425b84968337089409085b1021a066a36dcb9d0ee504f609e80e48d8308ec14589b1133e16ba35ec02102091996252833e8117073404581ce8bc3288c0d485e08c93106448346058b0a286a300c24b0db517862b0846704ce178429345d38352133448284ad07ae158413540fd899a160451181a91486090c13582670ba603f41eb89050bc2239207ec1a9048609ac01e84cd0b02245c07e833d12c612bc0c385590405174e0d48243116d16f612282828b1f1e8453e45878b8a170c2bc87008a47043c225445d867215bc21c89e30a9615444bf443590c61404283827c881b166c2d28b108813167c58a439f871a0e3c1c88a3f07c10e761b186f1063600f445742eb940e16aa15ac58709ee16b212fc409086e113a105c45b0c0104c6206813083ff148c16285e8836f059c0b0807c829b059418640d785860c1c18283ed041502761fa8a5f17ee179a049c01b102d016e4d8819d0aa6125a023c5f5144608ac5518183060a26ac1628a330395006e59587eb0036016c1388805008e1ed43e8822b030609442e58021004e25740e581ed099a06ca02dc09300b6171c02387b501ae053425a84cd0b1e15e440a85f9008e1ed400d80e91656024c40c809d0e820e74408898b036e16f20a6c0931032053402180470f6a097c5b781ff1009097e0a68043008e1ed4049881904be0ad440284f90fa2204c115896c856b016c00d8b2b0fd60a8c15a805b16561fac151814d0086011c3da88bb05d608644d0868311560e7c0ca81cf008e25ca1cfcb2b0fd6016c2b8801b01262064130825b019a155440886b30d790bae0a68043008e1ed45db81d284bf011c3da80931032027402d85850b5a1c64369870f003603a4595874104be06dc175880e84bf024c40c805b0b0a171c00d8b2b0fd6204452580cd04bd0bae0498819086a247215ac681161d07fe4ae87d081af011c3da80d70126206402d8585013a15f425a858f17462d9a06bc0931032011c3da8b6f100a0e7c0498819008e1ed45b7880500b6171c0a6804316560c14186813905ba084c49d87d080b7053402180470f6a2cac0498819101a1d0440d805b16de20142fa8393061a0c144b880870fa2060c49d8a23036607b202dc81b008e1ed406b88050bea016c2be8a23096a133c2c78815102607fc4078b850ba507fe59587eb0aea17d400d80931032027448f8811019a0ce44ff85370a9a2c4c379405b9036035c40285f500b60bac408405b808e1ed440d88050bea15f426788131446205422c8b2b0fd615d42c784b504320534021801b013a03342ee8339032a072c0bc84750db21adc1ba88bb029a020c00d8b2b0fd61cfc405805b13f607dc15a40d781ae08640a68043008e1ed400d8b2b0fd6024c40c809d0e7e202c0ae81ff047a1f440c18b0703a61e5c25a84cf0b1e10644098a0f009211720ffc80b100e1cfc04e809310322cac3f5804701ae0534041801b02ba18143da81ff053e0a840e2861f0e361c6430d86470da61f440c18b070f2e10640918049082e01620ffc0931032006c0ae8b2b0fd6027417a89fb0d06204422881ff101d181633288bb11861a0417a81c5854207142038abc838b16bc2da85890335035e0498819013a071434180d708a2203a06bc01b02ba0714342863716561fac06b83e31022033407840d78b02011c3da8b2b0fd6024c40c809d0e7e201c40580d6838b06e400d414d812620640e2880516de053400d8b2b0fd6057417d86850c6e181440880cd01e918160498819038a201400d815d008e1ed45b7814d0c0a203c1f186c1099a1922360c0931032006c0a681c5100a2dbc30286bd901e19761f185808c0b0574200c2fb0d120f2e369891c85d7011c3da801b01d22cac3a081b7101e0bac2be425f8ae222ec35b88f907960f3c5b48555066e145412f8195092612c440a41c5808e1ed40e2839f84561f421c9c231045217d44b88307072617ac2f6859d144614920e2c0470f6a053400d80e916561fac3a081c5101e06dc40880cd073e206c2fa8b47061a12d42c781490c090e7e3a08b2b003603a402387b5038a203c0db88110fd6033421c839e838b05340498819082210042fa881b0b0a071418181490036024c40c809d12fa03dc31d85aa838b2cac2fa881b012620642c280470f6a0a540e28a530cba074c4be818916aa0c9c409465d803603a432cc02100a5100602387b5029a006c59587eb012620644068741060a0c3414a8149027219644b8808901ee18cc31a88bb1156251435985550a8e096c0ca81d1099e100232cc295008e1ed400d80e91656206c16e806f0426071432bc1cd03a2008c02941c596561fac2b880931032161402387b5096a163c5d181c48803174c409414d808e1ed40498819029a104420083b313a60c844098623899e062449289c28803006c35a8617080203da2e9c0470f6a027425a84cd0b1e25dc40a42eb808e1ed40498819099e0baa228c8c311561044536443b9156230c5364435803610060aa8b6c85d70bac409414d901e086402387b5003603a459587eb0e82053440281b71022033420085f514460c3440a814901ea2a3431644018036204459587eb019a086440d8a4b073f114414a8303029203d431b86cf08a50e7602387b50376))) (q (q (ReplayFast.packedGroup 6 0x2fc37486fb051e292a118c5a1059a17a20e3c3cb0a3a288c2be84b501ca08c4121857d150a071c537826b05aa2b1a118c94f15da2e7c41582710ff90396076851d0796039411843718dba1abc19389d4846308c427c895306e2006c2c580ab0db6214c05e87a08db7283436d873114770c3418282c5036d283601d803f12761ce2398c731008e1e4a4a9ca4b051a006c1b8c5a1057a1d0436d830484632ef43ae885b008e1f82076c51d177a03b43ae885b110e283428e8bbd01da221c51183cb105209c43fd8abd15822b82076c51d0afe15f425a8a23079608c451d8ad501da253c58387ed105611642ca83e91612254c219844506e2051c5714b07944603b44a785950afa12d413887fd08b215cc19c8b9f0fee2c1c28a85e90bce051c2228b09883e1702583c8dd0dc5253e41382710ff103b62ca857f0afa12d41f18ae108662bb44b18af901da253c4e9444d8d9e113257cc32716112bb63fb827110492b862ca89538bd6179c10b895295ab165428e8a2304862af451f8ac112a6179a560c57f048615f41ea826b038e2a1255ec2430b2a15fc53782d5158e09ac01f8a8d040602fc1f443ad875a1592546c0ad07d129be1218a3f11ea13a4527c145158d28ee118851d0afa288c1e5888d149228ec43f8a850486071c0c3826b01be004a51dc4b5173e21d4185c0ad017e004a118c51d0afa288c1e580e506160b141638a3b0ed2219c4b88bf10f5a279c43a8231061a02b40448a330026061c0e54a3b8afe15f425a8a23177a16543a08a0d0b8216fc01d803f00d61d8420184f106fa24ec288836709c2179c219844507c624bc2b5832712ee2cec37086cf0d3a1134076834a946314545fd430b8a3a03941e5830b04520c12185ca231462171c185894110ce011c3f3430b944628c42bf857d096a1d042f585e90866145451d888d100211641b8887f07c6110c43a807d13ce08c43d681b706150dc62ba8339019a0dc424a4a3b8e822832518c0750ed216542f4895397761492072c2c301ca128e01e81c9807e09b2072c2c30afe0394274838f039215f2072c2c300ee254c51f855d049617ac1ea80e48393128c11881c900fa051413644a3858613a42bf857d06160fb4518855d15da128a518c2c306160fb42748a230afe256c29283671476111236dc22b0e720e4a1e5c51d177a1e1c51187890afa12d43c0872d07961e342ca85c10b7e28342788a310ef10f2e28e8bbd0f0e288c3c483cb0afa12d43c0872d0ace1b6c3bc8a0f07261e0c56a830c941f02b405f87068797147451187890afa12d45de878707961e342ca8a0f0ef217042df84f11463165422c8a3112ee1e0c48f841f0f0a15cc19c86e30a2a27f2371c6e30a5925de2b5897694631b8436e86d30dee14dc29682ef0a2a2fec2294a0f8f021cb4506c595177a0e4c4c285c1061a0c141be813912e20b0c5f88a0d008e1442506c37d06ce138421585e7123e11124fec5e90bce051c22243cb8a3a2ef43c384f90ace288c3c484590afa12d42d88783123e1e142b9833913fa16b42c1854d0b16006c1e585eb0bd210cc28a83c9178212521e5c51d177a1e1c15e83cb0ef127f627c84590e1e1c5438b88bf0d321b7434d84990692205c29b8195180d16c62b384110b6225da28ec5f10bea14743c6877907961e1c2678a0e87971b6c260856709f20f2c3c18711017a1dba36dc6db16dd22de0c3831c8e2310640ab8710879710444fe813d05de0f2c38c45b18dbe04f228ec5b10a3a22da4ccc03d007e09aa28eca0d1509145e2b384f90b5a1c5436e845908e60c9418889770e2e1a6c58587190da626645b38a4b08a6145c28e87a30e5e10cc5d78ba70f49283612181c7030e060c13580990d7d22de2d884cd099e15e425a85f50be2292445b8a0d04e2278c52787fa941b1d14414882b067e13e422c82510ac6091c17486fb104e02fc50688248b6317d42f88a31149222dc53785b095130a343cc45b1951220942b485b10d9a2d343cc80a901721bea544c0bf14fb02b437d4a6f84e2278c53687f7017e02b43814a6d82ba15a448e84510d99293e27c827112da292e0aa84190e231154388813c916f060c45b4a49900209c44174a318b022a140c3818314621afa51fc1a705a6099a2dac2cd0b6a28ee1ea88f49463003c056809f01320fa447a80fd0bc60cfc1f041cd89f22dac40b4023839a008c0e845b58b420b3412489a704ce09a40d383d30a4a139c2b245b1882222ac46189d307660bac414832109e212340c287d2827b16d429d85b08143028409e40bb835212b4133826b028602ea50ac1950e0123fe47f85aa9027055c2098812941f06241288561048e1224016870693ff104421c89f18d9e112a4f1c18116dd25fe1cb897e8d770e5c35d49db85562ab24e1c56709f22dd24dac7dd135f060c54249ab848a267e5ce8251133b00ac58e497f883a25224bec6d501521e9a4b9c59b0b7925b63ca80a916ad155e2c88ad10476155a4b1c4030b8125764f88a8492ab10643b749498ad2285248bc7e70be21fa2474c8250bee21d2353c4f709fe1a9a46cc3c5015a0c6245bc7d304e21f3a450c1831639205e2b384f908b212dc23a481397da113a408c56914dd1cfe27c85850e7d16ee2b685ba900f106412b47d78826095a3dac56916591cfe2d5856d0e7d1e5e12386fa8e83) (ReplayFast.packedGroup 6 0xd5c5d388531172163c05480e307c2158c5fd825085cf1d443c08051151a1fd45fa807910d6295c3a0880d15ba08ec35d885705ce0e7a35dc577019a2faa093c1b506be01ec038836106ae10e45b286bb0e12024c2c788e1030202a44ff8bcf10ce103411985c1024e0c325fdcbcf0fb52a365fd835706be0d842bf8c010b1e2fd41c6838f1172214c5d38a8c980302a405c833a97eb2fd43fa827317f71e043a8c7511182214a3a8c9cf10ae0e5c3a8886b0e8215742c1859510ce10445fc8bf710b52fe62b4832709f20ec44c7c98f0b551d461cb835f06c20d5c21c845d10be10c442d856b064e148c209875097eb0e341c78bf510ae24fc3ed8bcf15092fde53f87da97eb0f1c2bf8a8d8fb62a145e780a715192fce0d684b287530e3403c838f07512eae5d58534886313242184be397c621aa1d4c3df0752038a5f6c71d00d12f9e1af836106ae0a3c4f1858f01522f3a5f1c07b00f20e3c1c885ed0e82168416b4be181860f3a5e2c2a314c11d46058858e8e3f0e3c1ab8391178902963a8807900e202bc05281250e3e0a1a5efc29716052f761228079024a0a0a5ecc15f0c4d2f4e0ce8258976f02b45db4add8ab20e341c88195033a2b7240fc23b103d2f3e0c6833a97372e6c54249a79682214a4a8c567082225444bb45cb86be0d841c783570722162c2c285cb134e21aa5e4c38d00f60e442b08243095628ca218c38d072210c25e2c295052e144c2f742f182a60bc24d0c9a11777231444f4bb7817e0cea52bc38f0722295a5d7c55f07c12b5656a8882975b0e441c7886b0be2179a5d1c143034e01f25cfc9df0982152636e86f70a5909862b4856710dd0966130854904b12e5e3458a7893cb01440e189e501e5154e2a9854504b52e3e37b8534971707c40f684f102f211d25c3c88509f222425c2c59b12292e062c2806896ff131c26087c496f320c422e882a88e31f0c3e587b30f8e1dc421c8339019a11c25aac7c316aa1f1a5bac4f908f52dce1f2833c96db17c42ca8b5d8b7e0df42e045ff8712187c2ff822100312d5622e87cc903f0aac40f4b4b81722d2a3cec2bd0f39015619f83e08043008402a42eb9156230c1754b4b81521c0a08bc5a5022e0a0a306c4e50c19291e1d48a46968b222415187fa94c32c3c5308680967b17e42bf4b3b8832055c21c82568b4f080c1b283630b4d0f463f383d115092cd60c6801296630a5414b85eb0b42024a331c0f50cc609823dcc1950f712cb62af84848337162c0cd46518096194231fc5690c7d2cae1378b5c838f15cc0e346bb8aee1aea04ec59f013918662608b7e8ba713342e945138b4216742cf85ca8a1f10442b485850b5e10e430c42e38a1e0d74289419b8512066a06ac43901a9071617181c4962715a4589463f897618fa594c56b16751b0613786c08aaf15bc2ab432586220c9257cc4c115f10bae2b482ea8b6312e42d8409d86ce0272538c38914e119de2b3867688df0e1c5d74315862a11ba516c5771459016e2ba805a818f00d406348bd84de22f2509c38714250f362b983cc839b159c0e6473f8ace1cfa388c28f0e2111462b48450962b17d45514b058f3e2ca2569c1b50001252e4cc894a943b0a3450e45b784362b4a1f6c4b70b6d0b5616a83ec82b309d40ac4a9184ea2c122c9c59316691fc614787f08e17002c38545dd84e6177215ac567056925de25c897684c715c4131484b85162a4201cc03910951c4e05e839a8ccb02c455246078fb6181a2e5c80d0e2509f6431827c8b4700fc332440d8b4610321bdc2450b9500a61bd8028867f010419f4ae390d600345714b13883a2e02067c0cf0d2d2c2e0cb85c0961314142df4b07819a2f22360c58b052e1b022eec19d097e1772571c86b00221b1a56ac45d10f12b3634282f8958302a405c86c691d709d447543cd8d6e22fc5f983cc957b2de42ed405f80be232a537c4cb15e1298e28085be82b713042c284f90b56187438a87170e3210f434c869b0da614b422a85190a3e056c6084a158b0a13e420a840714e22dea017c463095629ac1ae84e1005d0cf6020833c85932904531807c834f09240d382c904cd284656683b0941b109c2e249f78ac60f624eac5f7167926b654c895388b21c946048629142924961828307045206da22ec4bb0a3611723cbc79712a6249407241d3804226b401681d30912081c2318a32924b133c0c38251005a24924a9c79712a627a405f8aec92a702e44a9479793aa1e5c3e9437182aa15ac209837114211e5e3cb88a493ab09c43e78b191149254e3ca82710f31253e12b853b0a9a204a1e5c08b079524fe1d480df07c1174e2e985808eab057c22a47318c220f3a36dc4b908b227da192c3250656229a32cc7450e7a09c439645b590461e0413887f48a3b0c9c2b58478838f0ce4193856b097211640e343cb8cb2073a0e3c1c70931050e135814304cd071e37288ab127d03b6016833281cb20a413887fa81570f2c28e8bbd0afe288c07680e5015620a413881c70ff5145e3d380b912f9071e0ae81c707d202b405f86d4838f0f8c2da886f00362dbc2b48411123a162c4f940ab81ca03b428e857f0afa12d451183cb038e0f8c36d85b50036162c05588250eaa21c40ae8b6f067e0e6c28b46db89f2159c576841101560c9c2a5854d171d071e07684f901ca0f2c0e380ad017a)) (q (ReplayFast.packedGroup 6 0x5cc00f885f05e61fd41518481071a0e444828195001601c40e98263101901c621c80d2803f192c005c17306c2208c2e3801f10ce12041c6835f00f601e41c78857174e214c005812707ca0b6c0dd858107be0f6442d84b5099a036c2b1855b0ad60c9c42f851b12a62bac406802509e21f6c14185c3014a046a012c54912ed002e42b836102e612041c8800b00e2174c42f84bb0a3613c429686f311f204940124071801613c43c0838d071e215c5d3885302e60d8441188330e9a0e0c3fa85b505460574206851b097614b455e80a30de61bf421e8225043a23e436986270c1211541a789648017215c1ab817309021034247851b0976002c12188a50fb5002e240878106c2208c0ae817300f601c43fa85b50546002c1d4857901c60864519865681c72eac17c400b86c212041c6807b00f201c41c783e107b2038c2bc800b00a628cc0e7c1d1039e060c11a440d8f020e341c78857174e214c1b0882302ba05cc240839110be10c41798905099a216c3fa85b5032a12ac19384c10546157c1f080c304b2198c334866b1176013431286d30d020d0c2298133087a00e21abc48106ae288c42f435789760e341c78ba710a605cc28d83611046007c433848106ae2ef442d856b064e254c575880d081a16fa1b0c01f10ce12041c6838f0bee198442b8ba710a62ef44bc885b096a15ac1b0829509e5198600f88670bee1204511885f0c9711740b945cb8bee2ef2279ca210fb50d861b0880d02e6007c43385f70902288c42f851b071a0e3c5d38853064e26b21b0c01f10ce0d5c20681250399074e00f8357081a05cc2e3886700f601e416d812517ba170a0e6c5f70b7d05fe112821d09e613ec5094173803e219c435859517590496122848106c20d5c5ce825103121442012c80d104601ec03c85c715d60b64012885e812f057c11282fa80532294288402589020e341c881a904ce1584259401f90c60094240801f10460e3c1c8886b0bea179c3ed855d1149009604b802508ba215a012c585012e12041c6838f174e214c01281bb0206216a012c38d071e2e9c4298585012e007c411848100e20f94081885b099e049427887db030a08ac012848d005207d2092c4bb082215a44c5410389f2254204bc481003e208c419874d071a0e0c1c7885f0862133442d8567168e1604435809710ae2e9c1f288530f0210440ad4097803e208c24084cd168e21ac2c2843110b6159c27c80970b5610445db8852812f120400f8823099a0e441c684ab168e21ac21c82f30fea15c42b08559120a1c3c47c8a2f052a0aac406848106c22e745d28280803f1f6c3a0848110c6073416f85a9071a01ec03c838f07222e7416b801f10be288c26684ab0ab217bc2fc401f8e8207343fa8481173a203414b858b0476040c42d856709f216b4387866f04f209ec38a86dd024a20cc3a68459096e205c2ba84730cc2007c0b98097000f001c325817e820712040388863099e1d040e6818903a616042e581cf0206014a2e5c481099e06245e48250890304943df439f8bf2288a0e6c1cd10b6090c5fb41cd8b960e7c42f8a8703990e7e179886286e30ce41e442f3824a1efc0d484cd148508fe1f283de837b13f409e4125824a218a0bac22105e5049e1c6838f07ca296a092c7db06e2208c093838d06be0d841c7835702ea219c2f8886b024a2a145e7818f015a24fc054885b10a6215c2c7856b035b0e5c21c8812824b049c0ba88670be221ac1b88823044201ec03c87f505b609bc2b881ad10be12f40ce8b390a36024c2cd85bd024a216c38086e7171d04960928672835b049c0ba88670be221ac1b88823036a0e3403d8391035a12cc2b08251179e029c5ea878082eb0dc4411822110661d341cf87f504de1cfc235843110be12f40ce8741090221ac38f82f30d021a1445d8655136206f400c823d047e05d4003864a8e830d7c1b08357051e30042c7473f86e2208c1cf87f504de088442d8be70ace13e41af836106ae2684435871f05e61a0c461813d083210442c780bd10a50e7e1c6835f06c20e3c1ab8a850b962f9c5e780ad127e02a4429885712fe163a1b8c7db06e21fd45428243024e17d443585f710ce161453f8bcf10b602b426184f9134d0dc609385f710ce06d41c6807b0722094c1cf885f0862216c26384f90fb60dc42b08bf286e30d7c1b0835704a22f3c05380ad01521e0442983710b1d0e7e3ed819d073e049c2fa886b0bee219c1af836106ae1d041288a7f179e216c05680a90e7e214c209858e8e830d7c1b08357048a20341468b390b1e09cc332439f84a6049c2fa886b036a0e3403d8391073e15841228247101a06b419d84b310be2ce413980b50f010e7e09385f510d617dc4338585073e217c218885b16c2214c3ed8251015a2f3a1cfc1270bea21ac2fb88670b0a1f6c53f825110b605e40e64127824e208c54687f517c60a8c1108bf5073e215c21c87510f021d042bf475194f21a0445d86b714591d06093882305460e7c42b843904422fd4419874d07060f9c42984c708ba06ac1cb839901aa217c28c86670d322384218889910b60c9c2b5834b0a460d040278ad685cf05e44f741278ea21e0454687f5036a01ec03c807105ce0e7c42b812716ca214c0498181015a02f45e7816b0d7708cc186439f8ea21e045468bf5071a0d7c03c8361071e) (ReplayFast.packedGroup 6 0x103614788c8876f1e5453787ad0f4a0a8c3f541ad96e60f940d6826f0fee1e543fc843911f61b2c36686b7115626cc19c87fd11b60eda0d6cb7307ca10340d682a30fee1fe421c88fb0d9a22ac56b83b7876e1fea0d6cb3f035a14ec473886d17da2a5a473c53b02ae104c2b58257087221e401788e710f506b60ab81ad10da10e4065c0cb152f055c54b41ad814e02d40d686f0967f055c3fb87f91677104c21c844f0dae1a2c54b440d96e60f943ca8a6f0e5e1e7c3cd87a5054610e41cb8b2b0f52236c3d3856b098a0c9c11080d50a4610345944b15829e2f62464c8c90cf92ba61228a7e95bb063437c4ad7805e11743fe4483890616fa54fc24511e51fae21c84110c422e020d3c6b10a96069a360c3270fc104ae151829d0fd503ee20885690d8101a608780fb00d2090c5128345067e04ac452892c94b705bc082401f807a00fc03980750946007c16c492d95461f8a034ca2501f615fc2fc8a2501f602c405b80690f3220942098ad708fe1f5c41488270ad60c9c21c83970a4501a651280fb1486006c14e8591016224b423f87d7153e10e403487210e4e22ac3698add01621e8c3d383b7872e15ac19383b6925b0a742c8833f02562d54496843900d21c9c35486d314b62b760ab845294b71e8c52d89b2925b0a7443d87a515d608840ab8289125909b635b8be104d92b5e19f8b79104e04ae06e812a957b26641014aa388ba1f7a3ebc0dd0256029c05a831a81f703ec087c0a7016a1b1a07dca25021e2a8c5bc8439048626641f380a7016202d407d88f5052a1be410186e90b061f5a136c8f90d6e22fc1e4854d0aa2176413684988b93152c2e48496956311641938b8308f11f5e0ab87d695470f9454fc0a7016a1bc2546c249003e2ac41344a6f8f560f9c3d1420d84920a04133820d035d296e19c87a894af10e4324c157051e1922521c243133229062cd80a7016a080a4d9c43905210eee20f8423077626cc2b28369001a004418f4a3b8bf61702517c87f15a22062514c14f089d043e0878a24944f02dc4394a25814e02d43824a1b8b3616fa4ffc87513e7161459d410f81620f9c5b983e5005e043c4188827104a1e644148439072e104c2b583270a45043e0588b7307ce00bc1f289f3110221dc3d78889072e055c209856b064e043c22a49f387ce090c4f989f58fba09440c680a70df127ce1f282431332029c05a80fb11ea0a5410186e90de2160c20984390c4201a22f0c1a916e613342f046218c421c9a017c4c9005d27be581871d15a127860c3870493ab25fc12849b38b2e2e624d6c8770ade21b24d3c7af0ade1e924d1c0ad017e080a4c7c82704ea1f0a4bdcae91125217e4bd85ea849715840d4885f0495262e2118948930300b42444949801a25224bfc02b0e0925ee221807c92e305a40b1807c92cf22542b8880092b722542b6888c92a722542b7887e92a3167c22085e6929700740964185830a259a4a4c0110e0d24962808606922b003400886d48ce71e4433987b092131324578485b8b2a2efa0e4c85b0391239614a8515086617b246fc90b05f523461108be4915f289c435c56d0ae21ff2433ca250ae215bc3fc48638f1e15c43ba485f8996268a42dc3271349215e266833e8bc312bc258856104ce085c2f04853936612944f048338f1e15bc3c246618cc215b42b7887a90471e3c2b687888a4310444a444678a42119c259480d8842109c55447f58842109c13e47db8a02122a125c1a9049629ba3dfc5430a721e864f984548f0310842e047518846107c571424b84960c6a198c00d00221bc2197c331065e0da400883188e9b004400686ee8e8317cc48a448d865e142c246473f849225ea38fc617018603d2093c411024d081e01e804107b907262a1853911bd035e1618b3f060a023406b855d1332099c10382c881af0b0c4ad85eb01ae0f540e4432d865a0b02380c94112291b9e2e0850508421d1a339c4210a0a29ea330c661111d10362788403081909b60ca829504d919862b988808caf21dc2f888748c97110445745b58fee15d443845878b0e16d2226ca770d320554226460982ba032c17a45878aea161a2dac7fd0aee21ea2c3c5730ff1155e219845285630ac41ec45498866241a279c5430a72286a005c00b174512060058a3a88eb002c492443180162752164c00b059110360058586808f002c023432d80160cb21c9c00b072504ae005812a836f002c0db43a980162a8a1c8c00b16290b0600582c0801b002c0064011801600421c7c00b153d0e3600589f48707002c5204361801623421afc00b13010d5e0058970869f002c4a5433b801628a215dc00b05750bfe00588e480fb002c03e42f388222fe216dc00b149a004400683690405098e21985da846b00b41e241d3883e108c13e41a7916211ca0b9c1a90ba6133412481a70bc20252093c98f0d65049626684c90f89036e17f826881a7184c0e04095812a09aa057c4c308e9028e2cb8b0880f714545ed4079884a107c211858e803f0924135400b8016218c0b9856d0ae2217c17987f48017218c005817306c2208c2e38481071a01ec03c83910872007c42f843105e61334255885b0fea0b6c22b855901461e040528853064e0e5c2b585230aae104c40687a1049a02bc19d40a3803e217c17987f50016033405140a5899a2422051c3611046))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3421e829505461dd447a85410a1e1e1406f8665173515061478a28887b01a4001878d0ad206b451441d9800607644fb815d04ea224420885690a8210f40494541940e1f9221ec28b0cce19f20ecc0690006076421e829d0fca2e7404944778c8618d221ec78b02ba224420887eb0cf5076603480030f161f2433d8891051e114434188ea8357006c040c2430b3602044b9413388260a740ae865e800704cc03481d9000609c413a840f150a00ac21e811d0182026447a8295035610cc21c8477135e03f43ef833f127d11de3d8818f13d21f1221ec27104ea1012207c7970f65101626d81f983f225b2040c09b0101089634486d30fe9000e0ec806900060a54151829d0036166c12289730222047404d80810182275c3e74111848a166c4b9809b16ae0206542801f000b00ac10140038266001400140438c6e2b32002c15d044a0be43428637009a03da001c13303b20204202840f082610f42c8815d00861a0434186850cde23e4455863708ee0abc2eb8987160214645388ad90006001408840438b22057458782f9043208842a084db12da198c2ed89650e52185c33680f7103e010c0ca81cb005622822edc79b015202e4187454183f22bd221ec01b048a104c54780e0873302a4188c0b9040503864cf84da8103057407088b30102291c3aa40e181c2006c0ae88b315ca0c4439780a9017219fa188c0e1003605742c88257087a10dc3fa86cb0d9a23e445585d707660c441918a7083f32a144d7899c8223150408840e182ba0e640fc85db01c2020c5ad4a4796e203da2edc737173a088439941f9887a176c12b86cd1156242a070c39902ba1fd436586cd11f222ac23b83b312160c4412b85d7086e07e407047f582ba1152331c035006600dc331439982ba0e622fdc9730486026c4ea41d983b20a7415182950ffe024c3f28a590b3625cc51d83fb0fea10ac2fd8b5c83b304cc0ec8a4184e209d43ff8a398f92090c45287e483b31f940ec87ab082604cc0ae88b30f56057417c8ae50442024c503cb9d0f91242e29d8a0683b317ec051c7e503b2028c3fa46238c2e2a2a252c90b05e90dbe1b7812c826701a43c581330ee219943b781570826115436688ab0766276419086230f0d04ce034813304de1dd4121878b036a27fc2d48251005619940b6876f018206ac04c809f086610e447a826b0f0a084c1f081af0952129454f85650afa16e4569413380d227fc0998413145319943b749ff852a0a8c3ba824311ea094404c802b0e0d04ce034872b0ef61dfc332876f02ae06ac21b843d08aa1b2c36b86cd11f21a2c45582f902660ecc11280e1864603824fbc0690f15092e231824b01751a8e28c86a292cb175c4b285d893e317045ae8a4d0855259621e8a70929f109c210894891c32c544b248b788ca121a44cc4270a1a170a413cb9d0fd101a6034810e8fb711943ed422d89961222030c50503ba26dc0f7822d00c10f662fc891e80d302dc034414587b22e9c48181bb028a111c1ad841f100b2e244a3472388062f5a38ec3e51679199e54a871880d301a42e443d990ae1602034c47b00d20a8c51280cb014e02d418d80b10dd206ac21984390de20f944fb83df07b2094401e88b68c4310cc29145db887a28a22e4c0a7016a1be223dc0a70b9111de1c483870bb501a606580690f9e229405a8b1882e3159c137822109f226820a7c26f0546053c0b8440d88ee14f423d43b7946a176208dc28102360a1a11cc157051e0bd20d6c1570832103206ac7e705161f42065c0b7019601a43f683b701aa28940d68b3c81ab032c41281ad01aa08e42198439104e291c2e4c0b50df508e62098745093220142c886210bb1035606580b10f31032e0d6806901961ecc06a8239086610e43e18a470b9118ae581871d1531172605a86c284731f0415181ab8826055c4a740cf89820c9c067834281c329c407085d681ab032c0588790819706b406a81ab04de0a8c06584330872172454b886d0d02291c45d82390fba2b7412845c982ae0a8c137862a873322cc17c434191ce0942065c26f0546055c065413f91660bda08dc13f023506ae03480a7016a1c0a06ac1ad0162035421984390f4a291c0afc0b50dd1053e0d583410a9e26c206ac0b10f4627c451281ad0f361e7c397826f0546053c3d2839707321ea423f85810f4e088425a856b01aa199c470889902bd0e661518b2a829f1e6c3cf872f078e08840a743418a3612f402b81ab11ee016a0d5c6670e4619a4314819d097a172402b415f84de0a8c464832703560d040af8523080a29c20b8c2a30a36176c39487250cda18a40b8414f84de0a8c26388c90356053c0af83990a36146401c862712ca112c36586cf11f21a642ec8343064603824f8c069136702c43ca48fb831e1f9211cc2390ac628e412e48e7831a1bba36dc19d0db506b605b81ac919308845fe4499848a29020d6c0b100d206b43f687b7104a1e6441683e516e6209c464853d0ad620a446d882b033a0ce425f89b317821262464c43908262b6c35789f0876f0aac402824504a21f4c0c680a70df506b60588069035a1ecc3e087910546104c0ab87c907ca1f0c21c839704ae14ec40941ad816201a451283e5035a0edc47382a304de2322473c7f710021fe42c2856914ad232646489ff10d923260ab84130fd62cec43f47eb8ad2) (q (ReplayFast.packedGroup 6 0x101209fc15d027e03f43c8814394ea104c49e413f8c9a1f1a095c5c705be0a5414e81aa82230a54151812b12e60604015809b0e05002e06e8a8f001604fc00185710286171c16f8295022204aa0a1c0dd0a8e14e41108a7510261ad42e88b96811700341014023930220fa005c0030ae2171c16f800b115e1ffc011839f0f65008e06e80030a8615c400588010fea25b2005c0030ada151c2a285430a72171c16f824305ee22444bd888b09321f240d4860104ce050c4f0800b01260b641458705042e08244788023110a2e1c25a81c8801706a4005808b099622145fc841d0cf5126617b800301ba150c44887f50cf50bde12180030a86171c16f813f05ee0e7c3e580e10dbe1d2a17bc13f0486000c2b685430b8e0b7c4ad87c70fd6220c153c5f9177904fe06e8a8f01ba090c14a82690186099c0ca82750442131c4f240dd81ba0a9c00185710b8e0bdc45788670ffe0f941a287b3093208840958093027e25b217bc2a7144a000c15385c701ba15b45218093053a1ee4110867c81bb0a9c00185710ade15b42e382f712f6222c3ff80dd048626e44e881a9052a1e6c3e442f7854e000c2b885450a8614e42e382df05ee200445786df0ff613e4260832708e61b7438a872f13650bde15380030ade171c16f871d054e000c2b7856d0b8e0b7c11084a90dbe0bdc11082430ade0a542e789d110fe21e44eb84c3138512a616f86bc854f000c2b885c70eea208c3c58853000615c43ba85c710660a9c4ff84a910450a9e15380030ae21dd43c5878d0a82171c12189991046150c049829d0b4e26da153c0030ae21dd43c5878d0a82171c4118543075e09dc33289b7052a0a9a33ec09305be007c12180b1027e19f224cca430e7a1262429c0fd0ee112a62a38539044212a40498a29027f0a242098157027d12a62e382df003e19940c0802b075e1dbc060860109ee12a449f8433102517862f083448e3b1af407e871d0f851e6e1108a2505ef0b7c35e84c705be090c00f82f7016219f236fc5f912210bde121811d05ed1af638e86608cfb269c3d483e50b021e6c42942f785ee0a3c33e42f785be0bdc38e887e85ef0b7c00f85430e5e1c6c34582f702921b7c06e83e50d7a1604053831d10a51b7e2a183af067a00bc54281790dbd26de3b780fd0ee20884397871b0d16055c17b42a781260a9c3ba48d384761644469881e80c326dc013806080b3132c02c486b8972281a005c24900151d062ca874084b315c412c447190d611c20adc56702b5033e2b580ce8497132c1254a078ad62ac2012c4bb004927ce2b789f280c30d74030414587c60512105c3170415214e1f288528017266400549ef853a27ba36dc5770db519ce1be867285e30a24178440f96a6103a116c463045913ce14784f2839b166c0e6418584862c6202cc4630309007600e805893ef054c07847b98f722a120a7c7c3029e1fe24ebc28f0a8202c40afc0a702bd0f2e2678189079519364d787e289c7138c2344259917623e412c85d7032a145448241a38a3229c434680c90c9a068c12e499f896e146c27c858516cd267600d859115d61ca4390868b11862b942ed88f789f22dbc2d643ed80ae23dc1f6499383ce06024b2c51109ca0914143809b02351a9e2cd86a6923b141c30348e3848613dc24f8aca8d4f120c0c041a384b208f40d1460b8c161a9a31dc1530c761cba0a5c14b141519d631b8655159d12b655786750959234e13c81770345231e542818d12f90a9e12482a704a122ce02881c28c7718ec07848a19642145a3fac28f11d6231439747eb898203843f547a189821e823f5c56909f21faa3a5c5690f8a1d2c5bf87eb864e16b459487148f73029c0ec47a18ad20c9c27c8b6b16e91b7e2b488790f4a0c9c39786df16e91e6e05a80a706391cbe2b4828f11a519f63f38a85014e2cd2205c40b0b5d19de0158099018113de54f8181013e00ac18e443d93c21f22153c8f5013200ac33280c083b307640c18187830e1afa0ecc7b1031a1b0a099c8bb11f2207c3dc85d681b3060404940038b8e0b7c1d7800301b201a43c681d9054e10f412382450036004c09980b90f5910f62e382df075e000c06c806903b20a9c3c6843d003604cc27b443d8b8e0b7c1d7800301b210f43e58631973a1f9a21ec5c705be01a41d7800303b20364153878d087a006c09985db953a1eb22d3c251015200ac2d3443d8b8e0b7c1d7800301b2091421e841309ef1eb405482ef04a110f62e382df075e000c06c80690f1a0a9c0ae87e7048a29fc44388350c6a272a177c02b00250a9e3c682df149209d412187cb114a1f9a06cc5c705be0ebc0ec800300d215a42c2841101b20a9c2a085af0e321b4c21e87710bf211545de82ef0cee1e1a21ec5850a8209bc5b087750f0e2d8c3b942a781b210442c285690b8e0b7c1d781d904e209d40ae840f04861e84070c28f01c22dba06cc5c705be0ebc21e85db053a024c15382a301b2057448e436d848a2e7412887c30f6600ac13480df0d85036612284110b0a15a436586d70d9a23e430b88ab11862bcc58b83f10cfa16ac147825100562c7c17e8a4513ba0ecc4be80d906da13dc318465f813616f22edc5c705be0ebc21e8569035a10442c288c70516024c12282510056197c26d82250bb5197e5ce8b1c8bb7088453c450f91c6264a21ec00300d2) (ReplayFast.packedGroup 6 0x57407183370a3600bc43840d1840e032c01b8111003e171c00587c10356024c1f180bd0f220a240ae8b7f01a21ab430486850d1210cc34c86d311ae115419b840301ca0d0a068c3490cba08742d1860101a1081e0658111151d06ae1f183a1040e09142cd89a2803f044401b80cb003e024c54787c308722b440ae8c0c803f166c0d582df0b8e091400f824910ce0d240ae8bd50f86033421c8071145a1844229424986921ecc12487f8803f007c4d141ab81d2171c16f81ab0692219c00187c110da09260ae8439119106ae04082cb003e2b1c54688e3153504ae1d083e3049223cc23181aa822300dc0958110849702f43d54037849600dc136c0bf015a1c12125c037046b002c43942098c461c6a0b9c2710ffe053e12180ad13a900de06585c705be00dc0a7820902e608d413685c705be2ef41ec824b10ea256c001423582ba21fc5178439181905ce2e382df046a05cc136c96700060f6443a4173899e16040b9826c846b171c4a9800310ea1da40d64209829e00dc06580e90b8e1f2c11a820901260a741528967000621d412a833703910a9614e827502ba212c41b426d8b8e256c001887507c606aa11ac0cb04ea053c01b887f0412024c517829d16921ca4400868b10962c3a104cae90fcd053e01b82f7029d06b6267858103120f0405f80ad063e12220a7c14f056905ee1d0820702f506ae1d08207067e05ee4818ba7157202641fa8947046a0c620a7c1ab006e032c1f1814f01260a740bd87c313e6136a0bdc27505160a74577414f87c60cf40bd88db01d20824238817b04120f8c2e38867069216140a7843914c20a3c0d6414f87c605ec2e38867029e21ea104c3e3067a0a8c3d987f900a2057410488db0ff9082621c8339097e05f20bdc3e3067a05ec2648463095614541f18209017a2ba43c9420984122ba43ef42098b0a10e45b48929132d05ee05e826d07c6171c330815d054a1e443d2817b04ea0822152c28f054a0bd434486d306e3106422a42a585be27cc4c7426d87c611ac450815d052a171c330824906e20a9429f826d0f861f1c21c83390b9a265a136c15d052a171c33088f515d2030c3f187df00a212fc07a8439067209b431942a5851e0a9430287c30e36014438f88f486e3171c33082df04ea263c13487c708720ce40618731132d0b6606682d8826715c409943558442118c2648051098e2ec40e18179032a12b216cc8bb0d6e0b621a4c2df04e2103a153c433174d06ae01b85c705be0a9c0d5430b8312060217bc5c705be0a9a0d5c037019606ac049829d05160bdc3e0815d04ea20da17bc0030a8e161429041ab80162ba43ee40e58642251a06ec8f9117616441db898c8087010c07a4037806e0c2c06e403781ba171c16f803707b206ac07280e116dd039643c80cb087215bc2e382df05ee2d140728a6085ef21e406580dd03561f1417b80bd0f4d0bde21c856f054a265c07e853f0d96220c35b837085b30dd44fd41ab90f21614065827500a20b6414787e1118e06ac3fd42d98196014413a88790ade16140ae8439035629843fd829511ea030c07a86370d9e1f8446688c681c3091407042b58b8e0b7c59e421f846a23620e4c22114ee183c53c41ad817a09d43ca8051035500de01b817b01b905f62298bb3069105ee14781c0826302b405f86e8806f03742e382df07b204c401b80dd019605ec2e388670f861ecc21c8271178905ee065817b02fa0b7c3cb85c710ce08240b8417d85460ad20bdc2df0f2e159c152817b0ff104c601b80dd015a03460ec8a84806f032c13a80dd00a200dc06883e3074204c415a82a30ae205745308a3514a904c613a8567026205ee15181ac826301442b385850fe61fbc39d81310c91034602882750b0a087c17b80d102fa05ec16c81c885ef20f40d587ee85b306ac15ac0bd0f2907262e388670ff221543ab81c8854b161452b4037806e03742e382a4826328d409842a585be0f6201bc0dd006e070605f80ad01a702f437440d18ace13e45d880d1113d00de2b38585006e295c41e40378196159c2c28a87006e0e1c324403782a6131402882750382030c09880f5006e034c31c41c1848623d41358295032a0bd444e81c0843f159c27c8bbb11d504c60a982750ace161452a8a1901ea087c31a88c3026216b210ec3e307422e9c55c835b07ea2012104c43914c105c605e87a482630ad409884ff054903760b885c705be03742b6800b073e21c206ec0dd02e305c406541c9854605742b38a5514c211b406284370c1506ae15180cd089105c6005887510de1f040b88b7f09f208844268bb081bb06d406582df00061d4c428887510de16142b384f903561fdc57682a30fba060c5ce89e30126267447b89a108da1c3c10e80dc8357000c43a8567036a171c16f8243073e03844cf887082e305e443a886f0f822a143fb817102970a3c0a1c7130f4504fe0bb81fb06a9032e09f80b7001604fc06585c705be1fdc2b880688197002c09f8a27001604fc06580b70b8e0b7c3e085e1028621c2065c13f144a04fc0da800b0b8e0b7c06580b7135a0f943eb41438ada01a209fc00b141e1e0a002c26904a2128c06f800481bb052c45d866f0c9e234a005c00b01ba000c29c85470ae225b40a98142801704fc0058a38835302a44ea413f84a6002c06e80030a72151c2b6813f023a))) (q (q (ReplayFast.packedGroup 6 0xecc04b894a814303a400b829511ea028406188650ece05740d48819053205ec0d5c01707a106a614a85bc82e3005c432876710020a7c066815d02e205ee3d689f7082618d431b864311561a1436781230766025c20b894a82e3005c54e415982e20a5c14a800301d205ec1dc81590ff221f40d1c5f111ea293c2f5415982f605c414a829702b106865ae8a5f0855022e008808a82b3068400183b902b201840dc86850c6e090c13480c3035227dc3d541a180060ee43ff85f110b617ac2208b6d0b7e138455441598be205620bdc01702e20a5c43f8295100223d406f82ef150905c6049817b052a005c088824502e217c40c3c97302ff060404d897e82f7005c3188a930f9505ce209812082e30a042f48b5d0b8213ac16d41118b2a168440c4035870e05ca00bc003006a005c2ae858302e2206c14c829b0006206c145876d022105de3c887c3072e28020b8c03501260a6c14c80170b0605dc59b828b0ad2000c3de873302ba104448385af0e2a1c6435786d3169e0a14362817110221f0a0b8c569078e05c20bbc017052a05dc01a80930516157413480c3147e160c074817b0156114431a89dc82f715a42d482df0bfa13a40ae84110a9105de01a8093052e05dc59b87b282ef005c14b855d114a1f3a0b9c3850522215200bc03501260a6414d8297002e000c40182430eda024c2c5828b022315a42d4815d082216bc48387150e321abc369817311020e5c0884173882221a43b58569078e1d5431386c902e30bf421f41119402169c3d74017806a024c14b82950222005c47a80930b160a2c0b88a85013200ac40886f082e323d41d780e901be2e6c47a80df023a090c0a2415991ea17ac1ea857e802f0a6414b828b06921fcc0ae801712d90446049858b051615a42d482df02ba104448384330bfa17aa01ac295006a0e1c0ae81590f3e0a3c0884159800621a42d0874f048a0934188413387fa248201ac003006a0a3c09985a1029f2b043d74133806a04cc12282950506026c14787930dd206344f1414581722d5c1328202826700d40a2828f0266104405c8ae912fa228c5454145852a093405c86be806b057401a412d80561b1a072c27106921ffa01ac569052a000c07480e5083a00d41388275010604d40968714826b10742b4872f0b0616f408381210c8a04b63578a4506d9020e3f487e501561ec201ac29501ca00d4341808303ee0bea041c01701c900d620e86431186048439781070b0616f200bc41d002e0bec34188ab1186242c3974017826a00d420e812d0e361c5430b86470d5e03dc09183b30106005c1b7412d826a00d420e872f027a242c35a86170c8e03dc0918083002e0dcc09641358c76153458940e581ca09d4099c9ab09b5039607281f7080104ae228868281cb039409a811188a21b3422f40e59356136c095856904420bec34186851156230c31b80e51502044456c412b952226f40ac40e58ad20392088c41b037903962c4840a81bb2bcc2c288648197082c23c40bb8b320042042c00f00121c1a038c25b04ba06840cf8a0480c3088451c40458b36170a01bc0cd087201c200ec61b0039007e1218acb00ee084c56388f4801723bc36540038006002c01b80cb0b8e0b7c0ae80bb003e03941d0814f0ffe0a8c2b88045110a092c0c480610126164411d828915ca1a04344866f11f20374369827b0bb2041c21983a308aa10d420183c1010901862cd8a3b03a60f0c3ed40458016007c072814f0ffe06d405d88610ec6212406580610126092c11d85910ae20a8c0ae828915ca1a043428689117619bc47c86990da6263440f82790bae097c062817703f613741928aa10c56105c26081a3008a0d2a030c0e5003e00dc00585c705be166c125811d0fca060c51d806103a503960058234817729040654003801621f42e3897b000621cc21c80cb02e6053c3ff82a3019a01c603889fb0a1e28b200fc0cb00162f543e4400b8016007c01b85c7028a007c00580cb01d202ec1e5803f035903461df85c08177007c0058111019602ec04982df01a21e5c072848f026627bc095887882670b7c3cb896d169205c2095c15d0b8e219c2c889ef05121ab442a883d0eae1fe430486810d1205ec21b88f90da60c4c2eb84170d221a8a072c59115aa02b405f86f107da1bba068c33d0b8e26bc49684cd05fd02ee5ce8181015a061a005c01f0222032c05d81890302024c00580d110e208b4016884281a31c4c3d1862b136a0d2205dc01f0222032c2e382df01a203940498591001621bc3a9885110720574095887101761e5c3fb8133066e1c4c2b887a302f708ec26085910d5a0a2434086850c1222ec33788f90d3210dc40f898d132a175c1a180c502ee14641924133828613342c886ad05121a043048259026610cc0618bae8177288c26682430ba60bfc25380ba8257130428d80570e4e1c94369869b08a6266c0bf853481cb2e7400587dc81a3007c06580e907d20d14005886d08ba21c200fc01f01a200dc072800b0f820f8c1d08111019603a42e380bd025605ec3c8809306921ecc356857101ba1a02072c01f01a200dc07280cb04ea044407485c7017a04ac0bd8255067e1324231896910762c3c34286870caa1a6c1aa417b87c605ec23f833e82570e840958a9f04aa118c19f40e58196034413a81110b8e002c11084c70392) (ReplayFast.packedGroup 6 0x1ec2f3407187ea2b82010c003008a0ee409a8245011605142f885bf0b822db402c83af05be03a4010842b07d20fd41fb857b0bce2a7c23e849d09a1008616782450be216fc2e08b6d078e05b4215836707ea0fec143807106be077c0f481e5071600840474145808a04d400183b90be2170408e85bf00b200145478672826b01640028a8f0f9101660228059075e03a409a817b00060ee400e85f10b7e2db40a2809310760a242828a230b1e110457041458be2000c1dc85bf0b822db41d78a23177a09142718409085504d6022805900060ee42f885c1084216fc278840316da047c49c8505122a057422a832709822ca4367411f823a038605c8b1c80b3007402c8093051219ea02cc04500b20b342fd4059808a0ebc07487ff154e1eac0a984130fca0fac22a89e90dae221430b805913ee0cfc06180e1160e21f2070c7ab0fca000c1dc89e9110a24e407085e307bd0386122827702fd037e1d3844107b502be27882ea808b011400e80af01260a242ed40af800a18c454787ca809708840ce84bd117a2f4c2a981c3047a012c5e840a38b56152c0574045803a0a2c049804501c20072022c005151d0076001801d008a09d4072895d0f990116001801d008a053a041c827103500761d780e901be028c13a811f003a05ec050401d81be03a405180ab04ea007408e80e5023e1f0c1cb827102ee020c166801a823f037c05180e904ea007408f8a6d13d202840928bc2823f037c07480a3015609d4072811f14da02842f8857f07aa2b82096c4f9121d04ae0a9880110fe2c1c4de82f48243243417a411f848623d413582d3035d045e27b84e30b7d020e20e856904ea054c00180e9076a280435780930e2a04d404140df9482028e00e804582a600142098044803b007413a80e90cf602ac26d4071801e00241ce8368803b007403887ab0be2000c002815d003a0ee417a86890da606a42e04071803a01c42f8867a810315dc16c4071803a000c1dc85c10b7e100c27880a300e202043398221098605740dc86870d121a6c369852f0a2a29cc2f34081800a288c57084330c1101c600183b90b8210842018b5d0b7e0014038891502ba138417a85e70d1210cc564407180060ee42e0842116ba16fc49c8924809301340248070803b00742ed401f803e06ba030c2cd04cd01162528454803b00140ae812b05e9005e1218998800b037c001801700c222541dc8295008a0a2440d87e9048a0a044c980df05c20014022800300c20b7c00b8895052a0a2440d8081100603344fb86370d9e18d4455864305420a7c1dc87e9173a1f344b9810705ca21a43b585c308062aac1d98151023e007430f40df800a0f1c0018061052a0ebc074817101be09d407287cd048603f4133888f032a071c44483e90375037e022811d00c20a5400183af01d2037c40d8297100623d433b8a8481bf01140028003002e018444a829505be25cc0408107100603340b9404580c2000c3d78017112a0ee402287af052a037c40d8297025a200a022c00300c2005c44a83b90eda0a542e184270316108440d8ae3052e200c54280a900560d92002c003002e018444a804507720a5400281170512206c3f4824513260a0208bc003002e018408b8894800b000c00b8061112a22041dc8295028a048412180048243104c0ae8003002e018444a829510060a5c0498973020e04820a2c003002e018444a8045022f0ee414a87af022e094c096c2430152051208bc003002e018444a829510060a5c04980df848a045c30689c715c50116030800311020a5406f80170006018444a8295077201142e182e110060a5c40d812d0f5e1fa45ce88b90f9904b61228a4d0772061c140404580c2000c4408295008a037e47a80df025a2a12022c003002e0574030889507720a544018297012625cc02281070806062c3d781218242190c4ac418b848a22541408a4d030f109c57181dd0fd105c60308003112504860a9812082b3114c026815880c3000c074801700c209d405083b901ca0a5412182690247094404580990879028644880ab0f95018603080a1048a090c091818a8143028400183b900c20a5404581710f560a240c380928353100c22a417180060a5405083b902e106860d085c0834714d422985151299022e2f8808a8317062c0494151909e05420c5c289052e1e520bfc00307720ebc049897313e217c40bf412380060a5405083b903160a5c0d182430ffe17c4091885a8347000c1dc829502e1062e0498003052a02841dc824502e305c42f88aa682b31eec21f40a1802e018454e87ad051220643f38b9d172501860ac8061014105ee1f48bb4811717a42e08a5f16ba022c2df41718bd217045ae85bf0842022e270808a81e313ac108852480c3000c1dc83c7052a03a40b881a300c205740dc86850c6e03c414a818b02e30a540b8817b0be21ffc14b809312e6041c33d817382ba27dc23b817282f705c400183b9072e0a542f585e9086605ec049829702461e540a989f7157e18d429c8ac482f709144b9828107fa2d74275808b86d2022a0b8c00307720e5c14a80cd0ffe17c442d85eb0866048c3ca88130ad61fec49c87ce824717042df84e11019028600b88650ece05641e3829502e223d406180a10b3e16740888b1105320dac0ae81ab0f5a27dc20986350c6e190c45586850246)) (q (ReplayFast.packedGroup 6 0x2cbc08e846b01d2023408387fd10ba1d7c2fb8155037215f425a832713b21aac35a86b10c2e22c40d9855d0b36250407f8251114a0d0440a836b02f21f1c0488593019609cc30141b38bee17042df8b5d0856138c1fa83f7036506e608387fd0ec221ec0e28adf04e61aac3e386b7008e06ec38441b38aca01541238ba0833714143a640ff8b32165c3a6408d835a222c07f8883165e06bc4388107011a17dc446816916a206c41858814811b03fc59781af01d20474441819b020e0c14046816b00ee28cc438816981d2041c3fe83cb172a1f1a07fc1af10e2066c3b081c901fe1e240b4830108ea27a43d441698fc603fc3c481af10e2066c3b08169036e1ea418281c9020e060c07c888b008e17dc5ce8251111e223440a85630b0a06e20b4c0ff0356071a07fc1c90336041c3b0897104521f8c0b48165030602d407f8957036624ea0e4c1c9035b1e2405381ac83932cbc3e381070ffa09cc0d78ac310e1071e0cd806f00ee05aa0e2c87b15be235458341bb8872223a0cdc19b035f02b40d7419b86060c1c43881c511062cbc0e381bb111a222c2fa888f020e1ff442e87e314fe2ba40cd8247102a1c3c38a8719035a1bbc15588bb0d5e1b4c3c480150d662d3c18a41c590e20c1c18181bb111a2cbc44582190bea223c0e281c78f8e08ac3f141c589f215a420e85850b561c5c34d84c30a6d06e61468155037106f6080857e837717dc44541b9882615a4408890710f610cc02a41af817e1bba083cb2f048609440dc811d035e090c128802b018202643268106835f090c12880ad035d061e36e81868373029c0d7c8e70fc506b605a86ee8357047459741a98bea17aa0cdc7b515d220520c5c0ab0039061e2b384f9098211ca0bfc945118626ea0bdc463138905de186830502d20aea0b9c5951305039e04c80e681f303e404c8b8c82db0da4006801106320c741e24141809e088c0e1411b8b222c9a083c243156503c64a288ab0525032625f88b28103033435b8081079a23941e740c596a21e62045c439072e1c241de86b88017002c476407f934a16aa030c5690875012e2d082450406026c04f82830aca0b3c27681df15d211a200cc0190b42123c12282df0162029c12881790056011410186e9007a00ec035807300ea104c0b7810507ca1bc41cb886b0daa063c0ef836708ca0eb2022c24504a200ac05380b10b420a1c08d836707fe15942348203031e011200cc245003227d43c1401981d2006413a80ab0f8100663a98839091e091400e81b500c205b43fb85b5044200640458295059e0b44497807f009629e2045c5a1050203c42f4405b82ba022a025c4bd0d021a1445d88bf0caa2f4c12d85531136016c06480c5047a17fa00cc01d044212f424781b502da1fdc030883910a20574083829505f21a0434288bb117e195400c804a820f000c0ae8657048a007424787dd04421684140828303b603c408385ef028224bc035817305f60a3c1cc87a282e71a0c32187f1028505c62ee886c82db1684166820c80c309140ca819d00c21fda0acc5c102a7107c4c5401f8486007c5654151800621dc002878e829f0ec435588bb04b60a5431085ee828b0ab413c81fd0bad04fe4568b0a826b1654034412f805629f2095c35b06ce1442088c3e3128d0356001812f0fc9028606a87d280e3090c55e401d800a0074050801700e21f042f8859516da16fc2e08505083e29ea038c0a1002e007403d80050be216545118b6d0b7e170428280710e8d034644c86e70b7d005e00b80d1017e02b436140f7821a1064279813d04b613f427a813e80b3140c45b40178142034400e800500b22e74049884b002e1c4c0d680bf015a004c374808f0da9016605080d1003a03dc002876910022e74389805901261eb4144812b0c1219742198857174d03de05080d10b8e0074002811101262dbc09a81830e2605740a780f70af2051414b823b05ea1a0434488bb0da627ec1b887a4828b1e540a28a4b09e2240207bc15d0b162dbc0dd834501ed053e0ae858b16de2ef451180f78b0e051414b823b0cc60bd434086850d1222ec33786370da627ec154825b04f609e407b8afd0f4a07ec0868158828b1e5404787fa826b03a4091c3e30cba215c3294111973a0072068c00510ea1f0400e800503062e744f18093073603443d140e589f221ba068c153000a20e43a988510832115436b86cd0d16191c46183f303360bea050c005012f09b44394059852e024c2d082451345008614b8a1d118a08e200ec7b10fca0164010801d014217c400b81ad012d02863d8801d00b202842ca8243002e268a050c0210fca2ef404bc7930fce1f84147808f89f2292a02cc0590f61022e5288bfe80b301643f2801d00f717c42ca80d11769016601087e50f261f9c3e7828f08321f643ea873702ba03a43df845514961b2c36b86cd09e213e445f868b11861f8411c81b90796062455780590a5614a40ca87e30a7a125a02cc1b9012e0712010c005017a1f7200ec7dd000b000c010801d000a206c144814e800b008400187e9000a2e7454787cc80430074074802104e209d40728243080a0a2414780930142044439f82cd0245011600780090d7d00860108145000601141dc801d026a17c42df84f10b822db402c8005012620ec14489390a0a1e443d3858f02ba088426183f505f2) (ReplayFast.packedGroup 6 0xec01e83e70166296a0cdc595176a0f940cd414f864e15ac22c81ad0aea104427c81030a6600942a785830a9a124c0a741b980ea01ac01f803b039d0216004800f00061b1c3b281ad04a60d2400e405f968e1d92024c35b00e60124222875900321cd43b2835d00ea017c042816f0bea02ac5de81350eba011429283390bce16543b484c103531d945de875d09f204d402281ad0aee00fc01d80810db21bcc40b8179180a14da0b7c76500ea010401f876d0a4e11740b7405f80321cd41ae835b0eca01d4020803f00be068e29381e502df24143b0405f8092006439a87650bea06a45de875c8093006439a876500be17d409a80490e5a0f940d5413594461d92024c76500321cd402f85f5177a1d74260800f0012247c37c83270ad600fc01d804508b2012423c8179126e1afa024c1ad0012003c3b2805f0bea01d41ae8525038a202411d80450aea006439a8bbd0eba130448f86f9064e03a405587490e9e1b6437088bb0d3a18541a589d900921ba414a8a0d0bd21da42c1810280bf1d9400c87350012003c1ae835b00ea01cc020803f007600f43b68527088e0cec4828ba707ca011437c80850a36017c2bc81d104561ce202fc009001e006439a8765177a1d744f480250dd213e450687688033003c004805f0df608840d6826f098e0064028816f00d601d40398005125e1d941f1813482df01ac03a8073001e002402f86fb003200144978051098e08840d6826f008200f448181358eb2010e0d680cd0006002400786c700ea01cc035815d01ea010c31c8637052a0a5c34d86cf146e16840d1401980be01cc035803b007a1cb400c81050cca05ba00cc1b506ba0d6c3b281ad04a601d402083e707ca06e43ae88db008a14940d6800f00121bec3ac857700e6111437c876500061b1c129807501f617bc00c82d681f7002400786fb00061b1c0d681350b421da407d88088373003c004876507ce1be400780090df603ae05889eb0dd1017e3b280eb00be1cb4064875d03560f940d4c76506b601cc22287590012003c5e686f90b8e071c0d482bd101206e40eec3970822162c5fc41c7872e160c1dc82f30ed103263b285f506ba0d6c03a89110afe14941f289fd0aba29fc39c405f81d21d9407581ad04a60104004800f00be1d7406482550df218640dcc9850ed103263ac805f0eba03ac1ad8765035a01d4039806b088a032411d8a37057a16840d440c9835a03342bb8051098e09cc3b285f501e618cc31c88bb0d36097414a85ed035214542ca81b90ed1017e0d682730eca03ac2fa81b506ba094c03a80410012003c46d80450a4a0714404823b00be26c414a85e90aba29fc35f405f835a0674139835d00ea002400786690cd6184c4df80c9139a0864374805f0d7d071615e85a10bd106ae1f7876481d70d741ad876500ea149c0ee80eb038a1d84264875d035a1d840d5808504e607743b685710eca01d4039806b0e921d3c0188447038e1d64066843916ca00dc51b82b3039a1da427c815b0ca228520d5c7650eda01cc004800f088e071c3ac843902ca0f9c37c856b064e0e5c2918403082227243b441658012003c3b2803d007606b42b88105035605943b486e90b0a159c27c84190c3907160e281e50e5907163b68765035a01d4039806b0082002401e800f04e6077c3ae85dd00a21d640e283e30df2111c1f08b391172157c1ca8a37039a1da42b4841114220c8458f848a838b06b42ee875900e6010401e833a81d701d41ae852703ba1db41ad81ad008200fc258804503ca021413981df0eba06b42ee875900a209cc0398041007a111c1f0855f165a121c1908179069603ac0e241e58eda1d940398041007a111c22e823f0eb1077e0d6819d0b761b944a286ed0cda1d9403a807300d6002440f8a37039a1da440b817906f609420eec041007e12d425e84b10ec1074e25a8041007e12fc262876115e21d720e4c2450ef906c620f81b0838f010401f803d0d2507160288a66837717cc2e041b989f214b20d9c8990b822c2421083688363108c1b441af945628c40eb41ad8e7a00240c28998835701a42bf40a38e321b84051419b8be227f2084c8df08a9041e208896081ef055c1b840cb861a0c1c11782ba80d317dc2f88068811b166c2fb85c080970d5c42f4045811a20ac001888f035e21c400287890ec2032c05a804b0089032e06580b7020e1ff4046882b0f1209c440a8109111a162c1458297047621744228b0f0d021a0c45d866f118609e413d81ab01ee1ea2084c7e3011a20ac001888f0b2a222c2f880cb0b8216fc5b6841f0335032e4388109111a06b406588830a121f8a065c88b011a20ac001888f000a1e2444685f10b2a258c06583970ad60c9c1d886af0d9e06ac08687a8821321c45978109102a162c2b4808d10560a2c2d687190da61044086c15708a90426046882b020e1ff440a829704762174422875f09e206b4446828b0b1615a420885af0e1e19bc13d8b2f02ae04340848201132106b6445808d1056000c44785f1122505a62c8891a81ff09143ce40cb939e21ea046c08d1106032c0c787e28197023444182510ac2091c377802d0912032c267888a8197023444181af10e22cbc0d68107036205a4445409184a21584011408d8fc606bc4388b2f011a22340d689d90d5e1b3c5a6408d911606b40d788710ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x11400980d30df600c43638bcd0e0e09cc02881030bba033436a823d09f20da401b8295057a024c11d8be913f500de2cf85e90a2a14b424d80f28063003c00480450026010c06f86c303a606b407586f10aee1d943a4874f0062161422e8439019223042b384f90e0e18745bd8273019a00dc20384150a32147c32882b31231011602181ad001e002406f80eb0de215dc3b286c300e6011437d806911821c1c139803716ca0a540498a1b011a2e140d889a909ca09fa034c00f0012011437d804301be03ac37886c30eca06b4020803f0d8e25045e687070bba08f40d881ba808b0024007804301be1b0c0e981ad04de000c11080b30d8e25045ff851511a2038c37e8b310da6155a021c1ad001e002406f80eb0de215dc3b28045002617dc03480430e0d011606f8009001e1b0c0e980eb0de21d9400c81ad008200fc06986fb0bea1b1c2b8858508ba10e402280c9066a159c27c861d08062dec28a81e503d215e449840eb8eca010401e83e31205034e004800f0d86074c06f81ad04de088406980b305f61a1434386550d36234429b84d909f203240ce85b7028202cc06982fb0d121b4c004800f0eca01043a48031021210542298433174e11bc37840b38012003c0ab815d0dd202cc38340d38012003c14780d281bf002400786c30eca006403a807300d624bc075833301f61bec00186c70be2037c3788397001e0024009856908221bec0028707076a1abc36780f701621ba206fc00f00121bec00980050e0e1d9400186c70032010401f803d07ca037c1ef83dd06d210cc1ca84d7047a0ef407840fb8eca01cc0208009007a003c2fa85f70d8e004c07d870703661bc41f2833a83671614208839708ba2fe406440fb8012003c3b285f50d8e17dc00985850ad210440d6857100e6010401e861901161b5406486f10a3624ac19d84330af20f8459684f111fe266a078c7490e9e00c436686f508a6112c2db88e081d7003c00480f10e0e01ac03a8073125e1d940d980eb139e1bc2075c00f00121b0c0d6857701d60ce40d6819d001e002437d80030d8e09bc0e9822101f602c4374815708262ffc22a85150e1a1b2a075c009001e1bec07580c883670024007806b00ea01cc49780f10e0e006419986c30eca06cc36a80c9139e1bc4004800f0eca0e5c22e86c707de00240ee837b0ac2003c05886e9082601d40358101049e0c34245823309e21424009858b051a280a0eec07500d629fc08086ba836701ac03a8073125e06cc3b2800f00120f943788397064e15ac0e98019035a010401f80b10dd2104c1d886ab0d621abc45f869b0d9e1b6c5eb86c7038e08f41b48101061a0c1c10c82bd0126077400985bf0b8213c41fa8bef0a6106ce2bf876481e3002400786c304961bc407886bf0012003c00c833300d601d4039892f008200f40c78a7f0ac215742b1837b091624e41f084f1002610cc20885690b161872078c00f001201ac03a8073125e1b54004800f035a09cc56186e9064e01440e986190696004c34b80f102f2094435f855d0365092e1e380e9124e1d92064c75d008b0324022417b82f6011200fc48f003d01562478054822f123c08b424987760112017c02f008908fe4b58044847b119c0224125824a011204ac095008907fe0ff8044846b210c02240fd81fa011204ec48f013908b6535804484532414022421d9446011210ac47f0089084610a8044841b123c385420b891e1342103c4a100890806264804483fb132c02241fb899a01120fbc48f0a4907a6259804483cb12c402241df895e01120d4c4ab0089069e24e80448347127c022419b891e11a20b7c46300890596247833e814b123c26940499222011200cc04900320de41be876500ea01cc03580a5125e04443ac804302ca05ba021c0e9035a094c004800f0df61964042822100a2074c021416f8ed201240d6876500d601d403980a5125e00641be837902221d64066838109e20d74020803f02061d7417184c10ace04d43b0816f0e6a09cc02880f30c6a18e44a2869b0a6e14b410c85150966115c5c5899303c105be3b2816f099a2d1a09ac1030eba13040748765035a002400785dd08ba0ce439a86c7015617d40d441038eca06b4004800f019201142ee845d0e6a1b1c267805e81931d94020803f121102960248019014a066c3ae80050e8a00fc01d85a90c320b8c49d8734814b0064285873880930024007835b0eca06b412980410e5a012439a80b70df2029409a83e50eb2068c3ae80c911b6040a0d1c39703a60064278814f03371da40b2c50d0e71053e193856b08222fe40d383b0826b1cb4004800f00921cd405b86f9014a0d6c0398041007a06ac3b6844707be1d6421c81ab0eda1d9402081e50ec200bc0b2875c814b002400786fb003213c40e98221156e1994374404986b61d9403a807300d6012449783e7014a073c0d5810383ca0112024c76506ba0d6c03a8041007e068c024876506ba0d6c03a85c70bea06ac5de813507ca1d742928759038e27f2024c009001e00643b284f106ba0d6c03a86fb0372000c26684cf0d8e0114292875d12ee066c2b583270dc21da430a8411147a040a00cc35d06b61d9403a8009001e006439a80490df6000c36380850e5a06e425a84cd099e0114292875d03361da427c81cf0df2053c31f82ed0b61073e3b2807300d6) (ReplayFast.packedGroup 6 0x2a92031c773000a1f4a01ac18912690036430806310a20034432838900f6033c01a8411022e2c6c3de86cb0da223e434d80dd10d217d44688820806b033c03d84b500c621440068865070a01943de841116361b2c36786b70d32019c01a40cf8a8e0034432806310a2104458d83bd0d9901ee006886500c621442088b1b0d9a22ac03d85470d6501ee2be806310a2003443281370efe04642c0406580c6214410e8bbd0269018e05680bf0d410036067877f00c6019403d8821001a21842fb8bbd123e2164428811113d215d40fc40cf814e02d4350407b80ca0034430800310d217c407b89cf0efd01963de80cf00ca00341c2886100f620842fb89cf0efe29dc34a869911f21bdc031838707122b9c296886909e2261203dc0cf10c20e24001822110d214d4320807a819f12fc031406590c2018c2a58543020a1bac34e86e511560194434807b8be200341c28067939e2c8c3bf4065801a15342c1853b000620842fb85c1123e100c1da8850801b2154031857300ce003442c8459020a1bac35480cf10a2218422e807b10d10036084806710c221540318389099e1ef422e88690c7a01942f886f311a220844c285c116ba140404e800c821321845e18869000625e441040cf870e0e1414840678976018a032c573070e0e14084406390c2058c434859506a60d441a6806700ca018c0b985f1080608742df87bd09e205a442884c7019e01243ad40cf8ad60c9c1c280cf0aa214ca0b4c40306a60d441a6806700ca018c1c38385016e10943bf844d1609058e0b183870712218400188210bee0944542818112f215743f9880b096a16fc2b8859109e22dea0b1c163070e0e140bc8861000620842fb821d12f21ef425a816910a223043bf805115fe05f410c817782920c320b4c389070a0c9c5cf834309e2272434b84031069058e1a9806300ce0d341a880650eb6000c4108861029f17dc02440eb81d60872051c4f9014505162c881448283159c0bf4117822e07ea07dc5f501f5035e2fa80d6820704e408140f781d203da08dc571023500462b88168801b004400686a0826f16a4002841110422c6c2fa86cb10d223e406e41358222216208cc387070a0f9c1f2885110aa10441cb8bb8822f0e241c284b5099e216427c84590dc504461c4838508b212e419381d682131adc45f83c90aa204161c28389092901fe004816100fe01c415c8304820704dc50b4053861a01fc1098053039503fe137817481f7060415e80ff0b420c142f481e3143d03de0da818a81eb064c12840f188aa2ecc53b40cb801203c40b180708013002406540f380120cb2025c009009503c6004817681d7002408b40e38012087a06fc00909ed034e00484808193002423a40b3801210c2042c0090591011e0048046810300241c9407f801206da03ec009075101e6004839080eb0024101407380120b02038c009071901ae004831880d3002418f405f80120d8a022c00906c9010e004831c8083002408c403f80120d6201ec009070500ee0048360806f00241ab4031801201f2012c16f0402122200fc009030a080a00bc00906b20d8c1b2827d0012007c00186c7003a0c7c18e801700262f2c2ca80050df203a41b2831b00e20dec0c28025006e01e4378822105e1007e004801700260c7418f8271030a000c5e586c6802f03a438280030d8e005c13a80ab0d85005e00480030d8e1c1400286f90b5203a418f835906320d8c18d8017036a00c42b386d5007601c405e842f0222007c10080490bbe06a2018c5a900061b1c00b803100770024381831b063a03a400286f90e0a000c01b86f1019a16a43638017036a0c7c0ae80510bba03d410882010c72088426386d50d362dda01bc3e3003100c600480030d8e001437c835900e202f428986e904122872012c00906b20d8c1b2817304f9006615883dc801f10442b484c1064e13e40a7854d0aa201fa004c00f00121d9401881b500761c1c04286fb0032010c1f786c6803300c43b2800f001206d401d8707010a1bec01f84cf0daa00dc0d6825300ea01cc03580410af200642e3851b08ba1bc412a892f004a13c427c80130d7e286c16e8a20803300fc3b28579001e002401881b500761c1c04286fb006e12d40d685750d8e02ac00c803d01d61bc419c81350102004c3198741160e1ba200cc0190b3a167c1b4403d8eca00fc2bc800f001200c426786d5007a13c427c85bf002500f6004800f0d8e00f40188765007e01ac03a8073125e133c36a8025006d00f6004800f00621d9401f84cf0daa01ac03a8073125e0c9c2b5803b07d202ac2bc81b50e0e021437d803708b212d40d68575003214544a881c506d2024c2ce823b0bd20a5401e89770a661b642498ba8807b1d9401f8579001e002401884cf0daa13e40098b090d7d00ee004800f00621d9401f8037099e1b5422c84b5035a15d403a807300d600ec1f283e70af21bc4497845d06720c9c0e38397035e1b1a01dc0310eca0024007803f099e1b5401b807500e601ac01d803d020a052402186c703562ed40e780130c7e24ba021c009001e00dc0398041007a171c22e833b0de100fe0078009008600c401f803b03a208ac35f4043837200c201bc0310eca01d4020803f03f608a40ef84e70a4e017c0dc40318086037c004800f0d86074c07586f10eca00640d68041007e)) (q (ReplayFast.packedGroup 6 0x1e4a02dc0d502ea000c00281690fd21f743d8822100a2131c07a87e10222131c028822104ea057416f853700b613c42ac859d0b3e168419780a105ce122a088c17502d21ec413a87e502ba1bfc37b868b022229e410287ce81eb05d40b487b1098e088406a87e709f204cc29b40d58b52035407a87d3000605d407480630fba1c040b487b104ea25043f287e902ba05cc5b685bf0806107c0bf860709c225942f3885b107610cc14a812081eb16a406a87e503161f8408f879301ea1ec410e81910fba276435888b1029625dc0bc84f116f9064605680bf0d7d03d60ba811f0f26062c3f080f500a2064405f87dc813f0c34529809e8323104c57c40f5836a047c3f2818b0b5203540ba80e90afe06442ae859b1282094407a87d1116a1f3c5b280c107c61f7a0c8c5bf0b822d742888367077e10aa0c5c7e50b9616a406a81910f26006c0ba87b103161f3c13985c10b7e05fc20f819391721f720c5c7e50b5203540c5857c8323006c2df85c1084205fa0c5c01b09062a1207ac24301e905fe280891c81c303843c9406d82e62db4036898482fb02340e6837d00d905d63b980a7016a1afa06ac7e50fce035448b416d8bea2a8c3f441698fca000c07b87e882c710cc30e415b8006043a0a5c459097214720a3c04500be00fc217816c828711743634061883a01820a0c3a5008504ee05680bf007d04de08781508267188c37f4103832e250458487510b8103462b182470031020e0418877015a02fc3634083821e1e3c0028831010622240c48ac103021ebc40d80d1112617dc5a8889481a322245de889281070c9c087878f000a020c44a86a5010622541dc80d10d6222c42df84f1112625dc10e408395821ebc599808281a32b043d784130765027e09c816a812b262447e8a98805f00bc3ee406d8a220d9c215402f90e600bc278806d10ee244c43a80e5031e09443898561048e172404a406d805e13c42e4871300da21d4072818f14fe15841238095891600b4060406d8006209438987a30b921e0c01784f100da203c2e285bf0b2e1664201855d0e8e09440c68155012a1be43fb809900e600f4117834e805f0344081802f104a000c43b891310ea0e6c38887a2805f034401787c103062884115805d061900be43985c90f06034403681b504e61fdc121857d00e62a140c686f9013e026447a826b069e00ec15f87430346021c01781f109de232a081c873020621dc00188250b921e0c099821904561f042be84b50baa27340a14133820621dc001882510e617243c180d100da203c182830d00ba05240c6818f03061be43e080a90f4604cc43a85c50b7e100c1fc85970e8e00f404a87f682670984146889f15761c6a08ac2c305aa01c41824105935e011a081c0d11226040c43a405d83ea07bc0438104807b0d7418282bf00ba00f2082c1390209034608188750b9204543c1850d0a0a1d1c2cc85c107ee0fd4068850900da04cc37c824704a222940f58099026e171c0018825061a0c1409c816b00de294c13585650e86068a09bc8770bce2f2c0cd81a6826703443d1815510e61704201806d101e063454287f7004e025443b85eb0bce045c10b88251152078407b823703d9045e03c82c5007629a204ac2ab08aa1b2c36b88f90c2e2a6404a821d0f8104562be88728207040c2e48782820701b440787130f46032e1468a4a8137230c4ba409584e6272a03fc28d011d01b6036882501961e0c1228a7f00fe1e8c04a826110de01b441280090fee2e740c087c102f209cc20c80a3137e2732004c2b700120c140818070812b091443a81150b32286c33c83fb050e079c128406d822e0914128887301f620945ce87c100da16842f582cd0fee09bc14a85e70a2a171c0c6818f0136045404a81e70081026e437814b044205d427c84c317b501b60a3813700da04cc04d82310fee16842de8295048a2094574886f10e62e742be82510f8212d4389817904de1e8c11c828f083203940a08682826f01b412281c9028e04dc14185a5088e04ec004414790ea04541fa8678826f01b40e48877056e1fdc2b8829508661614004807f0292201c3d14133904a045e0018876822b21d42cd8114813717942d08245050601b6036809a822b21d42df8b5d0a0a1d1a036c11500d9026e04d8132822315f425a86748213250449c4105841e00c204ac8750cae286a036c0b90df100be12185648037225c0c481110c7a000c44b81090b2a16642cb855b0322063c00d87b714f617dc2bf804902ca01b200dc897031e044431e8003020a05e408485950aba156409b847b161a131c3bc8051003608040178485066e0cf419083470d3e196c40e81bf16a6065404a85808037044431e8003112e04dc23d8779098e063c58681910df6166c00d8179022e08343f64137912e063c0c88111021216542cc85970ab617dc024857f02ca181c036c03f014e02641f483e1088e051c036813b0605003600688a6826b00340ad40c7801a031a093c00d0d1904660068a08822f08ec155819d04e6248a088c8fb112d013e35586b111f218945568039930e0abc1a1834b009e00e2036c07700d904262ae825100560424056803e8213165c2cc818f0c0d04162cc85970a0e142430340dd823a01ec59087e10bee1f9c067c4f909862d0203dc0a90172019437d40678ad2049a032c0b1000a) (ReplayFast.packedGroup 6 0x2fc00b40c7818e20a205dc78d13ce176a03ec0fd13921704060807d013a02ea08cc40f0ee9045e1458a88822b054441240e781ce03e41eb83d307aa2d7a005c1150015040e081800a820b041400541098212002a079c0f300150026004800a80bb0174005405980b2002a088c48d001503fe510800a808f011c00540fd871e002a038c071001503ae49d800a81c307ac005409d8a0a002a04ac22b001502160f9800a80fb143400540798306002a03bca7f001501be03c800a80db16643c0406596b2002a027c1db0015012e0f6800a80831634592402b80722d742e0857d0082012c100802b013a2522025c04101f6233c1f480390f0e01940ff804b009e01cc03681a106ce01dc03e8087022d013e01c804f0b81010601c85c10082013e4a78b090ee501062be8783009e1a9c020404f807a1dd43c787770556218c2be84b5007216fc2788963012a08740a787710f0e0c9c02783b280cb11ac01e8775007216fc27880850ee2199403780eb0f1e1ddc1558064810b15f423581b5041501de2be803d007217041fa87810b7e0d9c0c681eb0e0e0c1418683ab0272066c0d3816b0bce294a039c5c116ba10aa020c18102fa0734046818d0a1a079c020842a80df041403640398072002a032c21d096e025201cca830a1a00e43b8822b00ca27243c54065950614342cd85970b72253c1bf8a5d119601bc03b820f02d60c2201cc03d0eea00e42ca878f150614342cd87770f0a276c3c5872713921b4c391403980721e2c07a857e8073006c2ca878f150614342cd8777007a218c01c89790f1500e61e38787098606d410584d513920f8c2018783106a0c9c34b8721007100f63c580f501c20194467814f0f0e2a1c07e855d0b2e166c54180ff0f060fa4039800b09e200f4113822f010903fe0a98933001503f63c580f501c201940a78a870f0e2374039878300162c240ac407381ea277c370800b0da603cc039876f029227b2032c77901fa1dbc05e80650f0503f63c580f501c215f42bf84b5048603743b8800312821e3c07e8783049205ca07ec221156e13c448940f58be217dc3c780030ef10386070878700c7018c00540e18f1615f406e846b041503764d7800a81b313c4064848a81af2e7400540d5825e0942069c889000620a2066c509001503260c7800a818f00143c340b3831a002a04fc57508c10206574800a80c7006c49c405b801e1e1c1d78189099e024200ec01d0ee1015e23d8778802f02dc0568707002e1bea029c3bf0afd00de01b80bd015a02fc1df8146806f10b405480b9007e017c2144035864e161427c8bf90b5615440c38714801b0554248800c805304f446280fe800f00d405c80a900d21b5418d8045000e004c01485f5010600dc0fd822c806f13e428d800b135e1c4c5ab841102360bac39040298b1613e405480b9036a2fc4064821d052a00dc25b8083034a08640ec814d00a5001e05c80a9007e011436a85f7000e17042e2855d0051001e0598b4b0bee08745f880c9006e020c2c8829500ae1c9431485bb033e1c844a288ab0aea116405480b9061e19fc0da84030e2615ac1208943000e052a01ac277006a1eb409887a7001e1e8a01ac7ab0bee04c401780350b7e1574452800a806b13c42fb821d0f4e00d40b985c10f5e157428d825102f22e7a01ac13106fa10ac09585f702be08ac4d78a21020a027a015c59714c5003620c895e801705d4074800d0fca002c2fa806303221f72005c7e500561f3c00680d50fce05d407487d50e6e1fa42fc800b04e61ec4070841902aa115436588f900b61f740408135024600d43ef818113b61f4202dc00f16a200d406c400b80162c7400580b90f25002e01587cf0fd215c400680d50bf21f9c0ba841902aa031c02d853f0ace15a43f087dd01a61f7c06684390015034e3f283e3042a11544948080818f05d40aa80d50fce1064333405b81aa1f9c20c87e90b0a05d450e85ab012613e40c080350322064c3d8402b81aa1f9c00687e502ea03a40c887dd00c617d43f485850486094401580dd01520762015c24302ea03a40c887dd00c6016c128802b01aa1f9c3c980c1051a0264050c96f0125016e06a87e702ea03a402d80630fba028402d87d302ea05a43d8808f844a137a02dc05b0fba02f43f2805b0fba03543f381750f2610640aa808f08aa292c3f086cb0d9e13c447c8699010203f4100823f0f620c84263862e810303543f3800d0fca17d43f4858502da05941538ae680b703543f3800d0fca17d43f485850ad210442d787190da603543f38175001e2d3459087e0801b016c3e980d50fce05d43f2800d0f62031c3f084f9001e1f7448f821d15461fa4040830501a60af43c980cb0fa1031e3f2800d177a1ec2006c7e50222031c360804906460ca4263817500a2003433880e0801b03543f384110ad2016c3e981750fca1f5439b86cb0dae1b3445f865b11560bac1f88a4505fa0ed427a87df0232151c00681990afe125c294851b03861fa413980d70f9d031e088805b0fa61f94263817500a203543f387d50fba03d448f86d70d9a1b3c36887df0c2e251434c869b0c5a01243f0856709f22bdc19585370432086c11180c702ee03ba088c4c702ea014406a87e706961a5c34c88ab0d9e2bec07ac0d50fce1f7407a80a18832028207ac7dd02ea11540aa80a1817a))) (q (q (ReplayFast.packedGroup 6 0x23403e85c1000203cc054816100da156c07c831b088e0f82004c0030026145c0aa8017002200bc20980150126035c00487c500ca1fea00ac017002200bc00980030a2e104c0aa800b08aa1b3445583b306461b5c30b86cb11f2047442080e90afe0fa41e3857d0b2600540928b9100a203c413980ef066e0c4c3fd80c30d1e090c5cd8269024e24fc14a851904c500561058a99052a03fa009c0e9002e0044001857f07d215f4005802f019201dc031808100922a142b182470176024c28d856d01ce10442c58055086624aa005c0e9002e0044017857d0026002c56088890f5e0424040806b0175002e0098011000615f42bf80e9002e00bc03780fb0016024c07c83e90032080400a8517023a2d44443894100e5006607480170022000c2bf802f0afa0064037800b07d203e40a482df003a082c06480770212158c05d80550866110c22780710d9a0c14057805c8027005c008802f00060b7c074857d003a0064009401d8806104409f80ba8033000c0828082802b2544103864a8027004400b802f002604a44f487908027005c008802f00a22be2001c003002620bc02b8017002200bc03d809b012600540408828802b003c0174013802e0044017800300ae018c414807b0159000e0018017002200bc03d8013002a02d400e810f014e02d400b8b6d02e6017c21540158026005c008802f000a01ec0a8876f0f1a244c0ab8063007a2db42ca817309e202743c3801912920fd452f85e71662145410b81f7043a1dc408c82210986011a009c017002200bc03d841100260a3c03086cd0219004e00b8011005e00140af876e8023005c0088015003e05440108013003204541218ab504a21e6406489e901a5004e0108015002e007c0a8801100261fdc474839b04862a1406e87a300ee05e43e08155083221bc1308a950145004e2fb80210022004c400896d004a060403540258192003c3fd40138bee005c01b8021002a090c54280dd00ee02cc0128013013225bc06d8000804b003c36a851701322d440504021802a005c00f80110eea1e0c07a878d0f1e090c03b805b0b0a1e1c0678770803f005400880170bea17c400c80dd004200943c1878d00f6275c3b78027012606042d082cd0166197c00f40278ad2104408387190da60432012c017000a21d43e0839b0f461064147808e8043005c02b8825105e2ad404d8a85012602cc2d082cd0cbe030200cc7ed0fee00143ba401581d200542fb85f102b6015a00ac0b5014e004c00880b5030a029c00b8077004a1722008c017003200440498081030202cc00a80570bee008405385c90026009600786d480431e0c3c6800f0f0d005600c8011012619940c080b30102035c122801705be00e42f885a100ea029c32f878d0ee201fc090876f052a0a3c27c80288023006400b801100ae00e42f880150f061e3403d856900421dba00ac017002a029c37c80a7016200640088057007217c400a801d082215a408b81070e321b4c08686e8803b029c0094011802a006400b85f50bee199400e85c9021e029c2c880130636010c374828d0f6a204438786f111f20f945328010803b199400b87070f061e3c3c6876f048e1614146825100ee05e43d08786802b08ec00c8253002e005401680b3017202d4013876f0f061cac3bd80f50f1a15a42c5828d0f6a1c3c38d87150cde23e434586dd003a015c2fa878f10c60aac02d8995028a09ec54c80410ee2075408580251542131c042878709e22bda00ec15101562f7a00cc067003a001402980190172022c056c9e90f31026e00280c48117019c00e85f7001e27a42ed406784a6014c00c801d00ce00140598517105217dc0c0888700d72d440494067816602040498251005a02cc01280b901d21584244848b0af2059427880cd01a202ec208858b00ce0bac1cb86cd169a1e9200ec053003202cc01680e904a6005c00e886f00ee00942b089f909121f042bc816501a205c200ec01700a6006405c87a30166094c235801d05be060447480e50196024a029c253002e091c05480530f46055403b886f003a0b7c12888e900f210643e0806584e62e4200ec15501d2209408a8aed000603dc00e865708320a3c08f405380ca091c128807700a62e5428b4065800a02a400789e90f3217dc3d6401981d2094c00b80c10e2601ac18d804300f617d42fb86c70026022c20885690de200642bc8065006a1b5203fc0c710dd014e06480790f89011e5ed82f88073000c09b8017802e046c01c80bf015a0efc1f786fa8073005c0b980b70072046c06a80bd015a02fc05b801701f60944098807701260bbc507807f0da900e605e80ad017e005c08d8563048606141bd801301c6283c09d805f0df601143748047051a162c1f185f50d860cc413985dd160e012431a809b0da9005e00b81230bee014c091811b020617dc056891f016e27242e080fd0aba160c01c86f1017a094421c813101c205541828bc708a5048e0958179019202cc0918037016e02b407182ef03b21b54363805f007e011438380bd07c6159c2c786f102aa106447686d3014504ae0c083af012600dc1288713015a02dc0988563017e283c0aa80e30d8e004c0c283e30b2210642b882ab04ae10e4378412381660502090c9550f19046616f88470231047e2b382210259008601080ab8156211a08dc2df002f) (ReplayFast.packedGroup 5 0x1c0da80a50f160704005c0030bba21f41d0801300a209cc0b2800d01860f84015804b006e011c13e40078026002c00380110016035c0498013004a1e2c5a8809680270064001845d02ca0004022856300260fac174887c800f00e40ec81c1000e00d401d86c3007e017c00f827c803700e400380688007000400a8003003500760168029064213c45a1401b80361f243ff801310e6008413988b90039006e0098873112215a4208803d0086035c03c80410cf600b404984f10642162c14685b30e2a1abc57d4003809a006c2e1803d00060ddc019404180f20102013c0270091005612180448007000c00a404d819a0052025c0c9002901260318014808f044400a404580ee005200dc01b0029010e0fe8014808305ec00a403d82de005201dc091002900de02c80148047008c00a402d89120052014c4870029007e2678015803e004c00a401f8002008433d89e90081004e000826c802301e404a80ff061a00a4016801f010e022400984e5002100d601c8007008900c600087fe801300a400440218032005a004c24500120084038803100760c22010c021006a00da004c021001200f201bc037050501060008884807b013c1404033878603b2002c005002900b6019802d0061001e05c80068077059c00340398152001a01bc113000d00261678008806b0b440044033858e0022016c2c5001100ae220800880530af400440278be60022012c5f5001100862d08008802701e4009401f8076017200ec0010cf500660008a24802f00043c54015800221ca009c0950095004607580951382012a007c0011059002e00087c880130004449400780021eaa001c0c9019a122a000c011001206f400b8011005e001c2b58009014e000c0008665016a1ba420989cf0de20e5c1da86af0d9e01bc5eb810e8013000c0008007002e0044017802b001e1e32003c0010006005c008802f000e15842ae8563048e0914121857f0afa024c005802b0f0e039c38380090f1a012401685690b160fa406c816300a9002e0088003000e15fc1278247002e02d44e781010daa1bc411a806f0285001e000825100ee02cc3c380a70da90006008857d01d2005c017800104a215740038009880610442e080ba800f000c0008181012609442ae80110afa0024235800b002e00bc07480130b7e170457c89e900a2001c33940138ad600d405d40018012005c008802f064e15f425a856b001603a40bc80b300f200044e988350d621b3439088b108f2103422b8545062e116c00984f90175004e06f809315f2112c4c384fb00660134509400181d2005c00880030afe0fa42be800b0b8e00bc20184110176)) (q (ReplayFast.packedGroup 2 0x425f82730bba27341f5887d0c6618d44558a75072a15542a8809e80130034005802f0ad210440038003097e06d4009800100960084004801b014a0144049858b0039002e00181c1000e06d40008021014a002a006c003000e06d400980250f160294139800d10e622e4025801b004500360018013004a) (ReplayFast.packedGroup 1 0x4010811b000900060078015003200c400180130002009c448400380060024006800b005e15a4003819d002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459922 : (runProg 6 (evenMask 217) (s2459922,get4 s2459922 0) p2459922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h22 h36 h44 h48 h56 h60 h64 h74 h81 h90 h92 h94 h100 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459922 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4048,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1148 7),Z2325,Z3321⟩,⟨⟨(R u7 Z339 7),Z4146,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1495 u94 94),Z2577,Z3614⟩,⟨(R u74 Z585 74),Z1652,Z2784,Z3833⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1941 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3950⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4068,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u56 Z1200 56),Z2365,Z3385⟩,⟨(R u65 Z424 65),Z1559,Z2626,Z3663⟩,⟨(R Z675 u10 10),Z1712,Z2843,Z3882⟩,⟨Z935,(R u121 Z2093 121),(R u121 Z3144 121),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4091,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1254 57),Z2420,Z3446⟩,⟨(R u74 Z488 74),Z1585,(R u56 (R u36 Z2659 36) 56),Z3724⟩,⟨(R u71 Z746 71),(R u36 Z1822 36),(R u57 Z2918 57),Z3908⟩,⟨Z994,(R u74 Z2158 74),(R (R Z3207 u94 94) u122 122),Z3990⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4126 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1366,(R u57 Z2503 57),Z3525⟩,⟨Z538,Z1607,(R u101 Z2729 101),Z3782⟩,⟨Z787,(R u101 Z1896 101),(R u121 Z2943 121),Z3930⟩,⟨(R (R Z1075 u69 69) u81 81),(R Z2222 u123 123),Z3246,(R Z4011 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1163 71),(R u48 Z2333 48),Z3325⟩,⟨⟨(R u71 Z365 71),Z4157,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1503,(R Z2591 u122 122),Z3618⟩,⟨Z602,(R Z1656 u94 94),Z2797,Z3861⟩,⟨(R u90 Z905 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57),Z3955⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1213,(R Z2376 u112 112),Z3395⟩,⟨(R u90 (R u74 Z472 74) 90),Z1565,Z2636,Z3675⟩,⟨(R Z702 u94 94),(R u36 Z1727 36),(R u56 Z2863 56),Z3886⟩,⟨Z952,(R u121 Z2106 121),Z3158,Z3975⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4097 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u121 Z1274 121),(R u48 Z2439 48),Z3488⟩,⟨Z499,Z1590,Z2675,Z3757⟩,⟨Z758,(R (R (R u36 Z1843 36) u40 40) u44 44),(R u57 Z2922 57),Z3913⟩,⟨Z1003,(R Z2191 u44 44),Z3225,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1390 u92 92) u123 123),(R Z2537 u81 81),Z3577⟩,⟨Z546,Z1612,(R u101 Z2740 101),Z3789⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),(R u57 Z2952 57),Z3936⟩,⟨Z1112,(R (R Z2271 u100 100) u112 112),(R Z3259 u123 123),(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4057,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1171 71),(R u48 Z2341 48),Z3333⟩,⟨⟨Z387,(R Z4165 u60 60),Z387,Z387⟩,(R (R Z1525 u22 22) u26 26),Z2606,Z3645⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1666 1) 37),(R Z2802 u120 120),Z3874⟩,⟨(R u90 Z910 90),(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57),Z3960⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,Z1225,(R Z2381 u112 112),Z3430⟩,⟨(R u90 (R u74 Z478 74) 90),Z1571,(R Z2645 u123 123),Z3712⟩,⟨(R u7 Z722 7),Z1758,(R u56 (R Z2882 u40 40) 56),Z3898⟩,⟨(R Z967 u81 81),(R Z2138 u44 44),(R Z3182 u64 64),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4114,(R u36 Z161 36),(R u36 Z161 36)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3508⟩,⟨Z509,Z1595,(R (R Z2696 u100 100) u120 120),Z3761⟩,⟨Z769,(R u37 Z1879 37),(R u57 Z2926 57),Z3920⟩,⟨(R Z1021 u92 92),Z2198,Z3230,(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4135,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1400,Z2560,Z3591⟩,⟨(R (R Z569 u10 10) u44 44),Z1627,Z2753,Z3823⟩,⟨(R Z810 u112 112),(R u37 Z1913 37),(R u57 Z3012 57),Z3940⟩,⟨(R Z1126 u94 94),(R u37 Z2291 37),Z3291,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u48 Z2345 48),Z3341⟩,⟨(R u74 (R u65 Z415 65) 74),Z1555,Z2618,Z3654⟩,⟨Z644,(R u101 (R u65 Z1692 65) 101),(R u56 Z2808 56),Z3878⟩,⟨Z921,(R u57 Z2070 57),(R u121 Z3137 121),Z3965⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1235,(R u48 Z2388 48),Z3436⟩,⟨(R u90 (R u74 Z483 74) 90),Z1581,(R u36 Z2650 36),Z3718⟩,⟨(R u71 Z739 71),(R u36 Z1773 36),(R u57 Z2914 57),(R Z3902 u22 22)⟩,⟨Z981,(R (R Z2143 u10 10) u44 44),Z3187,Z3985⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4120,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,Z1362,(R u57 Z2490 57),Z3514⟩,⟨Z519,Z1603,(R u37 Z2703 37),Z3775⟩,⟨Z775,(R u101 Z1890 101),(R u121 Z2939 121),Z3924⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2217 u123 123),(R Z3234 u64 64),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4141,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1469,Z2565,Z3601⟩,⟨(R u74 Z573 74),(R Z1631 u64 64),(R u56 Z2764 56),Z3829⟩,⟨Z864,(R u101 Z1937 101),Z3095,Z3945⟩,⟨(R u7 Z1139 7),(R u101 Z2310 101),(R (R Z3314 u112 112) u120 120),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4049,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1149 7),Z2329,Z3322⟩,⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1496 u94 94),Z2580,Z3615⟩,⟨(R u74 Z587 74),(R (R Z1653 u92 92) u94 94),Z2786,Z3835⟩,⟨(R u90 Z901 90),Z1958,Z3105,Z3951⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4069,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 Z1201 56),Z2372,Z3386⟩,⟨(R u65 Z430 65),Z1560,Z2627,Z3665⟩,⟨(R Z678 u10 10),(R u36 Z1723 36),Z2850,Z3883⟩,⟨Z940,(R u121 Z2096 121),(R u121 Z3149 121),Z3971⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u121 (R u90 Z1265 90) 121),Z2427,Z3452⟩,⟨Z493,Z1586,(R u56 Z2660 56),Z3733⟩,⟨(R u71 Z748 71),(R (R (R u36 Z1839 36) u40 40) u44 44),(R u57 Z2919 57),Z3909⟩,⟨Z995,(R u74 Z2161 74),(R (R Z3209 u94 94) u122 122),Z3991⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4127 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1367,(R u121 Z2516 121),Z3572⟩,⟨Z540,Z1608,(R u101 Z2732 101),Z3784⟩,⟨Z790,(R u101 Z1898 101),(R u121 Z2944 121),(R Z3933 u60 60)⟩,⟨Z1103,Z2252,Z3247,(R Z4012 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1165 71),Z2335,Z3327⟩,⟨⟨(R u71 Z366 71),(R Z4159 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1504,(R Z2592 u122 122),Z3619⟩,⟨Z605,(R Z1657 u92 92),Z2798,Z3866⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4074,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1219,(R Z2377 u112 112),Z3424⟩,⟨(R u74 Z473 74),Z1566,(R Z2641 u123 123),Z3707⟩,⟨Z705,(R u36 Z1728 36),(R u56 Z2872 56),Z3895⟩,⟨Z961,(R u121 Z2109 121),(R Z3179 u64 64),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z158,(R Z4098 u60 60),Z158,Z158⟩,(R u121 Z1277 121),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3495⟩,⟨Z500,Z1591,Z2677,Z3758⟩,⟨Z764,(R (R (R u36 Z1844 36) u40 40) u44 44),(R u57 Z2923 57),Z3914⟩,⟨(R Z1017 u92 92),(R Z2193 u44 44),Z3226,Z3997⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4131,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1391 u92 92) u123 123),Z2541,Z3578⟩,⟨Z551,Z1614,(R u101 Z2742 101),Z3791⟩,⟨(R Z806 u112 112),Z1905,(R u57 Z2954 57),Z3937⟩,⟨Z1115,(R (R Z2275 u100 100) u112 112),(R Z3260 u123 123),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4059,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u71 Z1172 71),(R u48 Z2342 48),Z3335⟩,⟨⟨(R u1 Z398 1),(R Z4166 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1526 u22 22) u26 26),Z2613,Z3651⟩,⟨Z628,(R u37 (R u1 Z1672 1) 37),(R Z2805 u120 120),Z3875⟩,⟨(R Z913 u81 81),(R (R (R Z2058 u100 100) u112 112) u120 120),(R u57 Z3124 57),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4082,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1231 u120 120),Z2382,Z3432⟩,⟨(R u74 Z479 74),Z1572,(R Z2646 u123 123),Z3713⟩,⟨(R u7 Z723 7),(R Z1760 u100 100),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3899⟩,⟨(R Z969 u81 81),(R (R Z2139 u10 10) u44 44),Z3183,Z3982⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4115,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1341,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3509⟩,⟨Z512,Z1597,(R (R Z2698 u100 100) u120 120),Z3762⟩,⟨Z770,(R u37 Z1880 37),(R u57 Z2927 57),Z3921⟩,⟨(R Z1022 u92 92),Z2200,Z3231,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4137 u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1402,Z2562,Z3596⟩,⟨(R (R Z570 u10 10) u44 44),(R Z1628 u64 64),(R u56 Z2754 56),Z3826⟩,⟨(R u1 Z817 1),(R u37 Z1915 37),(R u57 Z3013 57),(R Z3941 u22 22)⟩,⟨(R Z1127 u94 94),Z2299,Z3294,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4064,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u56 Z1189 56),Z2346,Z3373⟩,⟨(R u74 (R u65 Z418 65) 74),Z1556,Z2619,Z3656⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),(R u56 Z2811 56),Z3879⟩,⟨Z922,(R u57 Z2074 57),(R u121 Z3138 121),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1248 57),(R u48 Z2389 48),Z3437⟩,⟨(R u74 Z484 74),Z1582,(R u56 (R u36 Z2653 36) 56),Z3719⟩,⟨(R u71 Z740 71),Z1791,(R u57 Z2915 57),Z3905⟩,⟨Z982,Z2144,Z3198,Z3986⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1363,(R u57 Z2493 57),Z3515⟩,⟨Z523,Z1604,(R u37 Z2710 37),Z3776⟩,⟨(R u48 Z776 48),(R u101 Z1891 101),(R u121 Z2940 121),Z3927⟩,⟨Z1051,(R Z2219 u123 123),(R Z3235 u64 64),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4142,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1470,Z2567,Z3602⟩,⟨(R u74 Z576 74),(R Z1632 u64 64),(R u56 Z2765 56),Z3830⟩,⟨Z868,(R u101 Z1938 101),(R (R Z3099 u122 122) u123 123),Z3946⟩,⟨(R u7 Z1141 7),(R u101 Z2311 101),(R (R Z3315 u112 112) u120 120),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4050,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1158 71),(R u48 Z2330 48),Z3323⟩,⟨⟨(R Z360 u40 40),(R Z4155 u60 60),(R Z360 u40 40),(R Z360 u40 40)⟩,(R Z1497 u94 94),(R Z2588 u122 122),Z3616⟩,⟨(R Z597 u92 92),(R (R Z1654 u92 92) u94 94),Z2788,Z3837⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z3952⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4070,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1202 56),Z2374,Z3388⟩,⟨(R u74 Z467 74),Z1562,Z2630,Z3666⟩,⟨(R u74 Z685 74),(R u36 Z1724 36),(R Z2855 u120 120),Z3884⟩,⟨Z943,(R u121 Z2100 121),(R u121 Z3150 121),Z3972⟩⟩,⟨⟨⟨Z152,Z4093,Z152,Z152⟩,(R u121 (R u90 Z1268 90) 121),(R Z2430 u112 112),Z3454⟩,⟨Z496,Z1588,(R u36 Z2663 36),Z3754⟩,⟨(R u71 Z749 71),(R (R u36 Z1841 36) u40 40),(R u57 Z2920 57),Z3910⟩,⟨Z996,(R Z2164 u122 122),(R (R Z3210 u94 94) u122 122),Z3993⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4128,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1388 u92 92),(R u121 Z2519 121),Z3574⟩,⟨Z541,Z1609,(R u101 Z2736 101),Z3786⟩,⟨Z796,(R u101 Z1899 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3934 u60 60)⟩,⟨Z1106,Z2259,Z3257,(R (R Z4014 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4055,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),Z2339,Z3328⟩,⟨⟨(R u71 Z368 71),Z4160,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1510,(R Z2593 u122 122),Z3620⟩,⟨Z609,(R (R Z1658 u92 92) u94 94),Z2799,Z3868⟩,⟨(R u90 Z907 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57),Z3958⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4076 u60 60),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1220,(R Z2378 u112 112),Z3425⟩,⟨(R u90 (R u74 Z476 74) 90),Z1568,(R Z2642 u123 123),Z3708⟩,⟨(R u7 Z719 7),Z1729,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3896⟩,⟨(R Z964 u81 81),Z2112,(R Z3180 u64 64),Z3978⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4100,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u121 Z1280 121),(R u48 (R (R Z2457 u40 40) u44 44) 48),Z3500⟩,⟨Z503,Z1592,Z2682,Z3759⟩,⟨(R u48 Z765 48),(R u37 Z1873 37),(R u57 Z2924 57),Z3918⟩,⟨(R Z1018 u92 92),(R Z2194 u44 44),Z3227,Z3998⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4132,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1392 u92 92) u123 123),Z2547,Z3579⟩,⟨Z563,Z1618,(R u101 Z2745 101),Z3792⟩,⟨(R Z807 u112 112),(R u37 Z1911 37),(R u57 Z3010 57),Z3938⟩,⟨(R Z1123 u94 94),(R u37 Z2278 37),(R Z3262 u123 123),Z4035⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u71 Z1174 71),(R u48 Z2343 48),Z3337⟩,⟨⟨(R u1 Z401 1),Z4167,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1553,Z2615,Z3652⟩,⟨Z631,(R u37 (R u1 Z1677 1) 37),Z2806,Z3876⟩,⟨Z917,Z2064,(R u121 Z3132 121),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1232 u120 120),(R u48 Z2383 48),Z3433⟩,⟨(R u90 (R u74 Z480 74) 90),Z1577,Z2647,Z3715⟩,⟨(R u7 Z725 7),(R Z1761 u100 100),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3900⟩,⟨Z970,(R (R Z2140 u10 10) u44 44),(R Z3184 u64 64),Z3983⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4116,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1349,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3510⟩,⟨Z514,Z1598,(R (R Z2699 u100 100) u120 120),Z3763⟩,⟨(R u48 Z771 48),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z3922⟩,⟨Z1023,Z2203,(R Z3232 u64 64),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4138,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1411,Z2563,Z3598⟩,⟨(R Z571 u44 44),(R Z1629 u64 64),(R u56 Z2755 56),Z3827⟩,⟨(R u1 Z819 1),(R Z1931 u40 40),(R u57 Z3014 57),Z3943⟩,⟨(R Z1128 u94 94),(R u101 Z2304 101),Z3297,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4065,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 Z1191 56),Z2348,Z3382⟩,⟨(R u74 (R u65 Z421 65) 74),Z1557,Z2621,Z3658⟩,⟨Z652,(R u101 (R u65 Z1703 65) 101),(R u56 Z2813 56),Z3880⟩,⟨Z926,(R u57 Z2076 57),(R u121 Z3142 121),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1250 57),(R u48 Z2392 48),Z3439⟩,⟨(R u90 (R u74 Z485 74) 90),Z1583,(R u56 Z2654 56),Z3721⟩,⟨(R u71 Z742 71),(R Z1813 u100 100),(R u57 Z2916 57),Z3906⟩,⟨Z992,Z2145,(R Z3205 u122 122),Z3988⟩⟩,⟨⟨⟨Z289,Z4122,Z289,Z289⟩,Z1364,(R u57 Z2497 57),Z3519⟩,⟨Z529,Z1605,(R u37 Z2716 37),Z3778⟩,⟨(R u48 Z777 48),(R u101 Z1892 101),(R u121 Z2941 121),Z3928⟩,⟨Z1058,(R Z2220 u123 123),(R Z3236 u64 64),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4144 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1473,Z2568,Z3610⟩,⟨Z581,Z1641,(R u56 Z2767 56),Z3831⟩,⟨Z880,(R u101 Z1939 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3947⟩,⟨(R u7 Z1145 7),(R u101 Z2317 101),(R (R Z3316 u112 112) u120 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1161 71),(R u48 Z2332 48),Z3324⟩,⟨⟨(R u71 Z362 71),Z4156,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1498 u94 94),(R Z2589 u122 122),Z3617⟩,⟨Z599,(R (R Z1655 u92 92) u94 94),Z2796,Z3854⟩,⟨(R u90 Z904 90),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),Z3954⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4071,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1210,Z2375,Z3390⟩,⟨(R u90 (R u74 Z469 74) 90),Z1563,Z2632,Z3670⟩,⟨(R u74 Z691 74),(R u36 Z1726 36),(R Z2856 u120 120),Z3885⟩,⟨Z948,(R u121 Z2102 121),Z3155,Z3974⟩⟩,⟨⟨⟨Z155,Z4094,Z155,Z155⟩,(R u121 (R u90 Z1271 90) 121),(R Z2432 u112 112),Z3458⟩,⟨Z497,Z1589,(R u56 (R u36 Z2666 36) 56),Z3756⟩,⟨(R u71 Z751 71),(R (R u36 Z1842 36) u44 44),(R u57 Z2921 57),Z3912⟩,⟨Z1000,Z2170,Z3211,Z3994⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1389 u92 92) u123 123),(R u121 Z2525 121),Z3575⟩,⟨Z543,Z1611,(R u101 Z2738 101),Z3787⟩,⟨Z798,(R u101 Z1901 101),(R u57 Z2951 57),Z3935⟩,⟨Z1109,Z2265,(R Z3258 u123 123),(R Z4015 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1169 71),(R u48 Z2340 48),Z3331⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,Z1516,Z2594,Z3644⟩,⟨(R Z620 u5 5),Z1659,(R Z2801 u120 120),Z3873⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1222,(R Z2379 u112 112),Z3427⟩,⟨(R u74 Z477 74),Z1569,(R Z2644 u123 123),Z3710⟩,⟨(R u7 Z720 7),Z1755,(R (R u56 Z2881 56) u64 64),Z3897⟩,⟨(R Z966 u81 81),Z2117,(R Z3181 u64 64),Z3979⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4102,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u90 (R u74 Z1322 74) 90),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3501⟩,⟨Z505,Z1594,Z2688,Z3760⟩,⟨(R u48 Z768 48),(R u37 Z1876 37),(R u57 Z2925 57),Z3919⟩,⟨(R Z1020 u92 92),(R Z2195 u44 44),Z3229,(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4134,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1399,Z2548,Z3589⟩,⟨(R (R Z568 u10 10) u44 44),Z1623,(R u101 Z2746 101),Z3801⟩,⟨(R Z808 u112 112),(R u37 Z1912 37),(R u57 Z3011 57),Z3939⟩,⟨(R Z1124 u94 94),(R u37 Z2281 37),(R Z3263 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4062 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1175 71),(R u48 Z2344 48),Z3339⟩,⟨(R u1 Z405 1),Z1554,Z2616,Z3653⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),(R u56 Z2807 56),Z3877⟩,⟨Z919,(R u57 Z2067 57),(R u121 Z3136 121),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1233 u120 120),(R u48 Z2385 48),Z3434⟩,⟨(R u90 (R u74 Z482 74) 90),Z1580,(R u56 Z2648 56),Z3716⟩,⟨(R u71 Z736 71),Z1765,(R (R u56 (R Z2885 u40 40) 56) u64 64),(R Z3901 u22 22)⟩,⟨Z971,(R (R Z2141 u10 10) u44 44),Z3186,Z3984⟩⟩,⟨⟨⟨Z247,Z4117,Z247,Z247⟩,Z1358,Z2488,Z3512⟩,⟨Z515,Z1600,Z2700,Z3764⟩,⟨(R u48 Z774 48),(R u101 Z1889 101),(R u57 Z2929 57),Z3923⟩,⟨(R (R Z1044 u5 5) u22 22),Z2205,(R Z3233 u64 64),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4139,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1447,Z2564,Z3599⟩,⟨(R (R Z572 u10 10) u44 44),(R Z1630 u64 64),Z2758,Z3828⟩,⟨(R u1 Z823 1),(R u101 Z1936 101),(R u57 Z3015 57),Z3944⟩,⟨(R u7 Z1137 7),(R u101 Z2307 101),Z3303,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4066,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1199,Z2361,Z3384⟩,⟨(R u74 (R u65 Z422 65) 74),Z1558,Z2624,Z3660⟩,⟨(R Z674 u10 10),(R u101 (R u65 Z1704 65) 101),(R u56 Z2815 56),Z3881⟩,⟨Z932,(R u57 Z2080 57),(R u121 Z3143 121),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1251 57),Z2408,Z3443⟩,⟨(R u90 (R u74 Z486 74) 90),Z1584,(R u36 Z2657 36),Z3722⟩,⟨(R u71 Z745 71),(R Z1814 u100 100),(R u57 Z2917 57),Z3907⟩,⟨Z993,(R u74 Z2156 74),(R (R Z3206 u94 94) u122 122),Z3989⟩⟩,⟨⟨⟨Z293,Z4123,Z293,Z293⟩,Z1365,(R u57 Z2499 57),Z3524⟩,⟨Z535,Z1606,Z2722,Z3780⟩,⟨(R u48 Z778 48),(R u101 Z1895 101),(R u121 Z2942 121),Z3929⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2221 u123 123),Z3239,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z334,Z4145,Z334,Z334⟩,(R Z1494 u94 94),Z2571,Z3613⟩,⟨(R u74 Z583 74),Z1642,Z2770,Z3832⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1940 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3949⟩,⟨(R u7 Z1146 7),(R u101 Z2320 101),Z3319,(R Z4047 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459922 ok2459922)
