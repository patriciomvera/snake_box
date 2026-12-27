import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 24741763391523) (lf 1646665) (lf 69826438324327)) (node (node (lf 42334217674757) (lf 105564391079976) (lf 42334217674757) (lf 42334217674757)) (lf 128104447402149) (lf 53331750363153) (lf 3219847)) (node (node (lf 117108257235091) (lf 116561118134336) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 136904298930329) (lf 3260715)) (node (node (lf 120957017735308) (lf 15302574166) (lf 120957017735308) (lf 120957017735308)) (lf 172627352436762) (lf 1892455) (lf 3424597))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 647245) (lf 141303419314353)) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (lf 96218878664867) (lf 5839151123) (lf 3178765)) (node (node (lf 30238247673875) (lf 14362001475) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 123709890928845) (lf 3408183)) (node (node (lf 12819095707) (lf 15436071014) (lf 12819095707) (lf 12819095707)) (lf 175926223011888) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 7231862348606289805445) (lf 15033491552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239321546787) (lf 6241755205) (lf 3080313)) (node (node (lf 5436088337) (lf 12080144436) (lf 5436088337) (lf 5436088337)) (lf 1062946280693907596) (lf 990910679573102740) (lf 3375385)) (node (node (lf 118209782145171) (lf 116561655005256) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 105784551419033653416149022) (lf 3408193)) (node (lf 10625756967207516225552) (lf 680003) (lf 136905372803273) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 10201096216) (lf 40134926016521) (lf 40134926016521)) (lf 127005875364007) (lf 8707854109071898083468) (lf 210015244632158)) (node (node (lf 3422740499) (lf 109963377180726) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 119311441764553) (lf 3178789)) (node (node (lf 119307817394327) (lf 15435874383) (lf 119307817394327) (lf 119307817394327)) (lf 12148048020) (lf 9445746397716005191888) (lf 3408201)) (node (lf 123708011454609) (lf 125907840311429) (lf 16175177957) (lf 3359091)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 24741763391493) (lf 1477220814650114056) (lf 132507192058031)) (node (node (lf 13758505101) (lf 11274936360) (lf 13758505101) (lf 13758505101)) (lf 128104984289417) (lf 132506252353741) (lf 3285391)) (node (node (lf 10268876933) (lf 126456722931776) (lf 10268876933) (lf 10268876933)) (lf 91880723694654925561987088) (lf 9150593986187843240088) (lf 3457325)) (node (node (lf 2214846491) (lf 14362329174) (lf 2214846491) (lf 2214846491)) (lf 4362575917) (lf 61029808136231) (lf 3359063))) (node (node (node (lf 4630814725) (lf 1597575) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 876623) (lf 9445818464107209818288)) (node (node (lf 1302663) (lf 11543371820) (lf 1302663) (lf 1302663)) (lf 26941055131685) (lf 51132995510293) (lf 3260687)) (node (node (lf 47832447000599) (lf 1867843) (lf 47832447000599) (lf 47832447000599)) (lf 132503030800529) (lf 14832804045) (lf 3522871)) (node (lf 14966841503) (lf 1441187618913386528) (lf 136905372803303) (lf 3408225))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 56628540153895) (lf 6241755149) (lf 17181909208)) (node (node (lf 11879456909) (lf 13893009460) (lf 11879456909) (lf 11879456909)) (lf 3288719403) (lf 1540282755446358038) (lf 3490073)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834789) (lf 53332690051153) (lf 3522881)) (node (lf 106113677910169) (lf 1613893) (lf 9150666052579048063176) (lf 3309933))) (node (node (node (lf 92919001325701) (lf 13892780056) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 778319) (lf 17249018049)) (node (node (lf 84672462880915) (lf 117659958689846) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 123709622509721) (lf 3211559)) (node (node (lf 7969714099905612644488) (lf 16643981391) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146124410372118) (lf 9445746397715736690848) (lf 3539273)) (node (lf 2885984291) (lf 8412634141899923931268) (lf 16175177901) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 11274616839) (lf 1204359) (lf 1204359)) (lf 10773096719422698307588) (lf 128106595147913) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 123156577386536) (lf 918828891648401540) (lf 918828891648401540)) (lf 1044928033423917192) (lf 8265082710607389065360) (lf 3416479)) (node (node (lf 117108257235077) (lf 13422362691) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783085) (lf 6376104027) (lf 3309873)) (node (node (lf 6375596059) (lf 136354475212896) (lf 6375596059) (lf 6375596059)) (lf 106115691372719) (lf 1612349146650951718) (lf 3490135))) (node (node (node (lf 11074084997) (lf 1695751) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 1695949) (lf 811059)) (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 59926403915789) (lf 12544200348022960848916) (lf 3408145)) (node (node (lf 84023517438318590189256710) (lf 16107044931) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497320592) (lf 1826911) (lf 3473723)) (node (lf 53328528793625) (lf 106115624206496) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (lf 88859811084653856798556166) (lf 14832771277) (lf 2105581)) (node (node (lf 11879587985) (lf 15302295604) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 119311441649815) (lf 3244315)) (node (node (lf 18143619768329) (lf 14227767375) (lf 18143619768329) (lf 18143619768329)) (lf 1387141674136125460) (lf 1585320401457348688) (lf 3227973)) (node (lf 12953329817) (lf 11953832472922519257092) (lf 7315742763) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 15302066200) (lf 110512261177481) (lf 110512261177481)) (lf 10920688686960707141640) (lf 1827023) (lf 141303956250849)) (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 123709622493385) (lf 3326247)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 13060772241828601151522) (lf 3260747)) (node (lf 6644097059) (lf 56630687899719) (lf 15906480301) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 12080021511) (lf 1597603) (lf 1597603)) (lf 99517413499043) (lf 7969930299079227113608) (lf 1657386792661942320)) (node (node (lf 385055) (lf 136350717116456) (lf 385055) (lf 385055)) (lf 3154485291) (lf 5839167571) (lf 3514795)) (node (node (lf 14295670933) (lf 1597519) (lf 14295670933) (lf 14295670933)) (lf 132504104607919) (lf 1810525) (lf 3473717)) (node (node (lf 10805829783) (lf 16644866168) (lf 10805829783) (lf 10805829783)) (lf 105565935485086) (lf 1071984270166769830) (lf 3195229))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 5436448837) (lf 3080313)) (node (node (lf 2214731785) (lf 136350985551916) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307602444) (lf 990910679573102740) (lf 3211543)) (node (node (lf 100615985504407) (lf 1032259) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 53332690001951) (lf 3244349)) (node (lf 53330676293657) (lf 140750441808032) (lf 132506789388457) (lf 3228003))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 127005338443943) (lf 13758931085) (lf 17181802716)) (node (node (lf 1204243) (lf 12080627764) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 118761685827734) (lf 3178785)) (node (node (lf 1261025489527685128) (lf 15033172047) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148048020) (lf 1585320401323032608) (lf 3260743)) (node (lf 15101075617) (lf 125908377215173) (lf 1941613) (lf 3441009))) (node (node (node (lf 7379454313395251101828) (lf 10201579544) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1333091880732508168) (lf 62127843418185) (lf 1157561459784024256)) (node (node (lf 46732801122309) (lf 13087801408) (lf 46732801122309) (lf 46732801122309)) (lf 62125695672361) (lf 119311307448473) (lf 3506473)) (node (node (lf 10604470418) (lf 131955623329876) (lf 10604470418) (lf 10604470418)) (lf 104465886920854) (lf 129757943210148) (lf 3178833)) (node (lf 11476967587) (lf 127008023060679) (lf 69826572574827) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (lf 29139809902627) (lf 44535120453701) (lf 69826438324271)) (node (node (lf 1207006482650996740) (lf 11274838056) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 128104447402121) (lf 62127843385361) (lf 3227907)) (node (node (lf 12147925139) (lf 117660629778496) (lf 12147925139) (lf 12147925139)) (lf 62126769446953) (lf 136903761928345) (lf 3309867)) (node (node (lf 120956615032972) (lf 126458199326806) (lf 120956615032972) (lf 120956615032972)) (lf 1414163271698956314) (lf 61029808365639) (lf 3473749))) (node (node (node (lf 2483134469) (lf 12886007872) (lf 2483134469) (lf 2483134469)) (lf 125905692598437) (lf 630851) (lf 9445818464107210014928)) (node (node (lf 1302673) (lf 11543273516) (lf 1302673) (lf 1302673)) (lf 11678351531) (lf 1744981) (lf 3162383)) (node (node (lf 47830433718291) (lf 14362894422) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 15101305045) (lf 3424567)) (node (node (lf 14966579355) (lf 136355548954736) (lf 14966579355) (lf 14966579355)) (lf 175926223011872) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 1105927) (lf 1867783) (lf 1105927) (lf 1105927)) (lf 56627600613411) (lf 7315497029) (lf 141303956185305)) (node (node (lf 5436219409) (lf 13087703092) (lf 5436219409) (lf 5436219409)) (lf 1062944631225090188) (lf 1761367) (lf 3408153)) (node (node (lf 118209782210711) (lf 117661166649416) (lf 118209782210711) (lf 118209782210711)) (lf 417827) (lf 123160269275294) (lf 3440961)) (node (lf 10805829785) (lf 811075) (lf 136905372803241) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (lf 6715398561535624495238) (lf 1695823) (lf 210015244632158)) (node (node (lf 10134659219) (lf 12214460470) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 136903762043093) (lf 3227941)) (node (node (lf 119307280507017) (lf 15436734566) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 8302034753247350751392) (lf 3424585)) (node (lf 8265006124671624741008) (lf 125908377182341) (lf 132507057823949) (lf 3391859)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 29139809902597) (lf 1477224663142154248) (lf 131957436039342)) (node (node (lf 11610988677) (lf 13892911144) (lf 11610988677) (lf 11610988677)) (lf 792726454291169416) (lf 132506252353737) (lf 3293443)) (node (node (lf 12147957909) (lf 131954281152576) (lf 12147957909) (lf 12147957909)) (lf 91882494582086001678942224) (lf 9150562459341049888920) (lf 3522861)) (node (node (lf 2214846487) (lf 15302656096) (lf 2214846487) (lf 2214846487)) (lf 4094074925) (lf 1612349146651181126) (lf 3408215))) (node (node (node (lf 78582687194285503361908741) (lf 13422362631) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 99517413499013) (lf 745539) (lf 9445818464106941382832)) (node (node (lf 1433735) (lf 13892943916) (lf 1433735) (lf 1433735)) (lf 59926672416811) (lf 1531274456545771588) (lf 3293455)) (node (node (lf 47832446984211) (lf 1867971) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607889) (lf 14832804045) (lf 3359035)) (node (lf 8191210140627843104918) (lf 141300197744817) (lf 132506789404873) (lf 3440993))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 30239724199971) (lf 7315496973) (lf 16712007896)) (node (node (lf 10805715081) (lf 116560312827956) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 1540278906820018198) (lf 3522841)) (node (node (lf 1253401) (lf 131954818023496) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 53332690051105) (lf 3547567)) (node (lf 123705863954585) (lf 46734412161093) (lf 8855486620552901755048) (lf 3211631))) (node (node (node (lf 110511187370117) (lf 116558433779736) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 909391) (lf 17248952545)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 26941189365801) (lf 136903762043081) (lf 3227943)) (node (node (lf 972865490711134356) (lf 16644694136) (lf 972865490711134356) (lf 972865490711134356)) (lf 170427993604118) (lf 9445746396616225063072) (lf 3162443)) (node (lf 3422855203) (lf 8412670170696942895236) (lf 132507057627309) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 11275395112) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 128107668906181) (lf 62129856716849)) (node (node (lf 253969) (lf 15302197288) (lf 253969) (lf 253969)) (lf 1044931881915957384) (lf 8855378520966094717072) (lf 3424517)) (node (node (lf 117110136316053) (lf 13423370312) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 6241869851) (lf 3375413)) (node (node (lf 6375596055) (lf 15033417824) (lf 6375596055) (lf 6375596055)) (lf 106115691372703) (lf 128108608413863) (lf 3539287))) (node (node (node (lf 13221568645) (lf 1105999) (lf 13221568645) (lf 13221568645)) (lf 6641602578041397330052) (lf 1679555) (lf 679987)) (node (node (lf 927837191354318982) (lf 15302230060) (lf 927837191354318982) (lf 927837191354318982)) (lf 90671650296583557193433100) (lf 1531274456545656852) (lf 3457297)) (node (node (lf 84023517546408279781031942) (lf 16107724912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855301943827497287824) (lf 53332690034775) (lf 3522875)) (node (lf 53330676293663) (lf 140750441922736) (lf 128108608430249) (lf 3539297))) (node (node (node (lf 1630343) (lf 1032199) (lf 1630343) (lf 1630343)) (lf 88859811120685952352403462) (lf 15906513101) (lf 2105565)) (node (node (lf 14027071633) (lf 126455917625396) (lf 14027071633) (lf 14027071633)) (lf 11879702699) (lf 122060287959238) (lf 3277083)) (node (node (lf 18143619751945) (lf 14228774996) (lf 18143619751945) (lf 18143619751945)) (lf 1387137825643986964) (lf 12986944728738600452128) (lf 3342661)) (node (lf 15100813465) (lf 11953868503918561476612) (lf 7449960547) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 1333091880732508196) (lf 1958095) (lf 141303956250817)) (node (node (lf 29138736029701) (lf 136351656640566) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446959) (lf 136904298930389) (lf 3375401)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 12752183462) (lf 130307766132901) (lf 3293515)) (node (lf 6644129827) (lf 98530627489893313900199942) (lf 1080994217999302828) (lf 3473785)))) (node (node (node (node (lf 873787397950718084) (lf 12080701492) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905692565667) (lf 8560226109437932765320) (lf 1657386792527724592)) (node (node (lf 647199) (lf 11275321384) (lf 647199) (lf 647199)) (lf 3020251171) (lf 6107603027) (lf 3547567)) (node (node (lf 117110136283269) (lf 1695939) (lf 117110136283269) (lf 117110136283269)) (lf 106114751766697) (lf 53332555817045) (lf 3506485)) (node (node (lf 12819112095) (lf 1867902) (lf 12819112095) (lf 12819112095)) (lf 105015575691422) (lf 127558852591782) (lf 3244381))) (node (node (node (lf 11074183301) (lf 14362001415) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 6241787981) (lf 3080313)) (node (node (lf 3288473609) (lf 11543756844) (lf 3288473609) (lf 3288473609)) (lf 97318390243469) (lf 120960776315028) (lf 3227927)) (node (node (lf 118208171548823) (lf 1597566) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 69825498701855) (lf 3277117)) (node (lf 53330676293649) (lf 1597507) (lf 136904835899593) (lf 3260771))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 127005875314855) (lf 15906611405) (lf 210015244632158)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 999917878962077846) (lf 3244321)) (node (node (lf 1261025489527668744) (lf 15034081376) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482916) (lf 141302345490649) (lf 3293511)) (node (lf 106113677861009) (lf 117111478853765) (lf 62129722712109) (lf 3457393))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (lf 1333091880732491784) (lf 62128917192781) (lf 3162371)) (node (node (lf 10182981044251920580612) (lf 109964048269376) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416605713) (lf 136903762026649) (lf 3522857)) (node (node (lf 14832328845) (lf 136353669906516) (lf 14832328845) (lf 14832328845)) (lf 104465886920854) (lf 127558718357668) (lf 3211601)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 69826572574823) (lf 3219847))))) (node (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 29140078338083) (lf 44535120437257) (lf 69826438291503)) (node (node (lf 9731940485) (lf 13087604776) (lf 9731940485) (lf 9731940485)) (lf 128104984289445) (lf 62128917192721) (lf 3252619)) (node (node (lf 14295408787) (lf 123158187999296) (lf 14295408787) (lf 14295408787)) (lf 62125695639569) (lf 9150593986187843240136) (lf 3391789)) (node (node (lf 120957017686156) (lf 131955757547606) (lf 120957017686156) (lf 120957017686156)) (lf 172626681348122) (lf 61029808365607) (lf 3490133))) (node (node (node (lf 2483200005) (lf 1597447) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 876621) (lf 9445818464107210014896)) (node (node (lf 1433745) (lf 13087637548) (lf 1433745) (lf 1433745)) (lf 11678343330) (lf 51132995624981) (lf 3211535)) (node (node (lf 30238650343447) (lf 15033172035) (lf 30238650343447) (lf 30238650343447)) (lf 106114751733905) (lf 15101305037) (lf 3473719)) (node (node (lf 12819095703) (lf 16107159664) (lf 12819095703) (lf 12819095703)) (lf 1441187618913386528) (lf 128108608659657) (lf 3342687))) (node (node (node (lf 73735) (lf 1867911) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 5167947789) (lf 140754200363224)) (node (node (lf 82209907429036952849055752) (lf 109963242962996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1062946280693858444) (lf 52232641372183) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 123158724870216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 417811) (lf 122609909481630) (lf 3473729)) (node (lf 12953329823) (lf 1614019) (lf 132506789159081) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8486285992611741450374) (lf 663631) (lf 17249018097)) (node (node (lf 10403094675) (lf 13893025846) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 119311441764505) (lf 3260709)) (node (node (lf 119307817394313) (lf 16107044943) (lf 119307817394313) (lf 119307817394313)) (lf 170427993702438) (lf 9445746397716005191840) (lf 3457353)) (node (lf 1335331) (lf 8412670172896167502018) (lf 132507057823917) (lf 3424627)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 29140078338053) (lf 1477224663142137864) (lf 131407076245678)) (node (node (lf 13758472325) (lf 116559507521576) (lf 13758472325) (lf 13758472325)) (lf 1044931881915957412) (lf 132505178546321) (lf 3326211)) (node (node (lf 14295441557) (lf 136352327729216) (lf 14295441557) (lf 14295441557)) (lf 91882494649641645491191824) (lf 9150593986187843141784) (lf 3178801)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (lf 35738221977645) (lf 1612349146651181094) (lf 3424599))) (node (node (node (lf 9463472261) (lf 13422878792) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 876635) (lf 9445818463007429755056)) (node (node (lf 1433759) (lf 116559775957036) (lf 1433759) (lf 1433759)) (lf 33538393350181) (lf 1531274456545771540) (lf 3326223)) (node (node (lf 47832447049751) (lf 15435874371) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 1810645) (lf 3391803)) (node (lf 1318945) (lf 141300197744801) (lf 132506789404841) (lf 3473761))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 100344827939109294114897932) (lf 140754200363224)) (node (node (lf 11879456905) (lf 117659824472116) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 1540282755446259734) (lf 3162395)) (node (node (lf 18143619768341) (lf 136352864600136) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 53332689952801) (lf 3178821)) (node (lf 123708011454623) (lf 46734143692805) (lf 9150666052579047833768) (lf 3244399))) (node (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (lf 22542605918217) (lf 1712335) (lf 17248952513)) (node (node (lf 29138736029715) (lf 15302311990) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622125) (lf 119311441666201) (lf 3260711)) (node (node (lf 972861642219094152) (lf 1032271) (lf 972861642219094152) (lf 972861642219094152)) (lf 1396146124410372118) (lf 7181492323) (lf 3195211)) (node (lf 6644080675) (lf 8412670172895966150788) (lf 15906676941) (lf 3408249)))) (node (node (node (node (lf 1335443) (lf 11543085063) (lf 1335443) (lf 1335443)) (lf 99517145063587) (lf 128107668971721) (lf 1657386792662171728)) (node (node (lf 385041) (lf 126455112319016) (lf 385041) (lf 385041)) (lf 1044931881915941000) (lf 8855446076609906966672) (lf 3449251)) (node (node (lf 12147925125) (lf 647235) (lf 12147925125) (lf 12147925125)) (lf 106114751783081) (lf 6376087579) (lf 3391797)) (node (node (lf 10551960966121102983190) (lf 15436906598) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 105565935550638) (lf 130857454854342) (lf 3359067))) (node (node (node (lf 10000375941) (lf 1695879) (lf 10000375941) (lf 10000375941)) (lf 8412526040113757855906) (lf 13826097346) (lf 203416228479026)) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 119311307415701) (lf 3490065)) (node (node (lf 100615582834835) (lf 16643981379) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 69825498701915) (lf 3178813)) (node (lf 35736342700049) (lf 140750441922720) (lf 136905372803301) (lf 3162467))) (node (node (node (lf 1122313) (lf 1106046) (lf 1122313) (lf 1122313)) (lf 100616656707747) (lf 14832738501) (lf 1941725)) (node (node (lf 14027202705) (lf 131953475846196) (lf 14027202705) (lf 14027202705)) (lf 11879702695) (lf 999917878962077846) (lf 3326235)) (node (node (lf 1261025489527685140) (lf 14362001487) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11363464594523139899412) (lf 1585320401457348640) (lf 3211591)) (node (lf 12953329809) (lf 117111747322053) (lf 7449960491) (lf 3342703))) (node (node (node (lf 6198790635083801870468) (lf 131951596797976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920688686960707141640) (lf 1712209) (lf 141303956119745)) (node (node (lf 46730922074117) (lf 12214845494) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605737) (lf 123709622493337) (lf 3424553)) (node (node (lf 1270064574955216914) (lf 15302557780) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12752183446) (lf 128108474179749) (lf 3342667)) (node (lf 87650737709102135901454371) (lf 98531217785703672605851654) (lf 1957999) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 125906229436579) (lf 8560262138234951729288) (lf 132507057856689)) (node (node (lf 647215) (lf 98967589650476) (lf 647215) (lf 647215)) (lf 7181017131) (lf 5704933395) (lf 3383707)) (node (node (lf 7822230218758660702340) (lf 14227767363) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318390276241) (lf 53332555767885) (lf 3522869)) (node (node (lf 14966595743) (lf 131956831289446) (lf 14966595743) (lf 14966595743)) (lf 1581121) (lf 1071984270166769830) (lf 3277149))) (node (node (node (lf 13221666949) (lf 14362402902) (lf 13221666949) (lf 13221666949)) (lf 8412526040113757855876) (lf 7315529805) (lf 3080313)) (node (node (lf 5435957257) (lf 100067638165556) (lf 5435957257) (lf 5435957257)) (lf 130304007577765) (lf 118761551593620) (lf 3277079)) (node (node (lf 118209782161559) (lf 13422420040) (lf 118209782161559) (lf 118209782161559)) (lf 450611) (lf 69825364451415) (lf 3350935)) (node (lf 10625612834976808763408) (lf 565315) (lf 136904835899561) (lf 3359079))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 100617059360931) (lf 14832738445) (lf 25636626542)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 122060220711062) (lf 3277089)) (node (node (lf 119307280507029) (lf 1867855) (lf 119307280507029) (lf 119307280507029)) (lf 1482900) (lf 141302345441489) (lf 3342663)) (node (lf 123705863905425) (lf 125907571875973) (lf 62129722466349) (lf 3482023))) (node (node (node (lf 24740152582149) (lf 98967321215016) (lf 24740152582149) (lf 24740152582149)) (lf 97318121824421) (lf 53331750395921) (lf 3187075)) (node (node (lf 10268876947) (lf 12885549120) (lf 10268876947) (lf 10268876947)) (lf 62126769446957) (lf 136904298930377) (lf 3195179)) (node (node (lf 87971266199692) (lf 14228111444) (lf 87971266199692) (lf 87971266199692)) (lf 172627352502314) (lf 129757741613220) (lf 3375445)) (node (lf 93469629776035) (lf 8486430125394151096454) (lf 62129856897071) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 1477224663142154308) (lf 110620845065368920025317422)) (node (node (lf 11611021453) (lf 109962437656616) (lf 11611021453) (lf 11611021453)) (lf 128104447385737) (lf 101553901283135817486237712) (lf 3260675)) (node (node (lf 117110136283283) (lf 15302393920) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446929) (lf 8265118743802991411352) (lf 3440941)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 4362575925) (lf 56631493189671) (lf 3539285))) (node (node (node (lf 4630683653) (lf 1105987) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 745551) (lf 8892402629997261095088)) (node (node (lf 1695889) (lf 109962706092076) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 46734814781461) (lf 3244303)) (node (node (lf 47830836387863) (lf 15033983072) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 1843421) (lf 3506487)) (node (node (lf 14966579351) (lf 16644030584) (lf 14966579351) (lf 14966579351)) (lf 175926222913568) (lf 128108608659625) (lf 3375457))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 56628003282983) (lf 7315628109) (lf 17181909224)) (node (node (lf 10805715085) (lf 12080242740) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 1540282755446358086) (lf 3473689)) (node (node (lf 7895918115861830975622) (lf 15302459464) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1482805) (lf 1843297) (lf 3506497)) (node (lf 15100813471) (lf 1630403) (lf 136904835670185) (lf 3195245))) (node (node (node (lf 92918464454789) (lf 10201194520) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 647239) (lf 17249018081)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 136904298930391) (lf 3309861)) (node (node (lf 720660063086346376) (lf 16107823216) (lf 720660063086346376) (lf 720660063086346376)) (lf 170427993702422) (lf 9445746397716005126304) (lf 3490121)) (node (lf 2617548835) (lf 7822338331541218279556) (lf 16175177933) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 128106595147973) (lf 1974385)) (node (node (lf 13758734477) (lf 117659019165736) (lf 13758734477) (lf 13758734477)) (lf 8560081976655523119240) (lf 132506252353681) (lf 3350935)) (node (node (lf 99516071190661) (lf 12885934144) (lf 99516071190661) (lf 99516071190661)) (lf 97318524526761) (lf 9150593986187708924056) (lf 3260721)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 1423172670715232300) (lf 1612345298024710182) (lf 3473751))) (node (node (node (lf 10000343173) (lf 647175) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 1695903) (lf 117659287601196) (lf 1695903) (lf 1695903)) (lf 59927477723173) (lf 1531270608053633044) (lf 3375377)) (node (node (lf 84022336846697872777953286) (lf 15436636262) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855234388183685070992) (lf 1810637) (lf 3440955)) (node (lf 35736342749209) (lf 141300197630113) (lf 136904835915977) (lf 3490145))) (node (node (node (lf 1237127) (lf 16643981319) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 14027432133) (lf 140754200363224)) (node (node (lf 14026940553) (lf 123157382692916) (lf 14026940553) (lf 14026940553)) (lf 7449468971) (lf 122610110881991) (lf 3195163)) (node (node (lf 13745439023113) (lf 13422805064) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674136125476) (lf 53332555735073) (lf 3195205)) (node (lf 10805780625) (lf 46734412128261) (lf 7449976939) (lf 3260783))) (node (node (node (lf 92919001391241) (lf 123155503644696) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 1695943) (lf 17248821441)) (node (node (lf 46730922074131) (lf 126456051843126) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622121) (lf 136903762043033) (lf 3309863)) (node (node (lf 972865490711134344) (lf 1695870) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015642742935) (lf 6913024035) (lf 3244363)) (node (lf 2886000675) (lf 1630279) (lf 15906676909) (lf 3424633)))) (node (node (node (node (lf 1597587) (lf 11543830572) (lf 1597587) (lf 1597587)) (lf 125905424130211) (lf 8560262142083443769540) (lf 1657386792662171696)) (node (node (lf 647185) (lf 131952670539816) (lf 647185) (lf 647185)) (lf 1400875) (lf 8855446076609906933904) (lf 3482023)) (node (node (lf 14295408773) (lf 1695811) (lf 14295408773) (lf 14295408773)) (lf 132503030849705) (lf 12765570287955625000986) (lf 3424565)) (node (node (lf 10805829787) (lf 16107995248) (lf 10805829787) (lf 10805829787)) (lf 105565935550622) (lf 130857454854310) (lf 3178845))) (node (node (node (lf 11074117765) (lf 14227767303) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 1679437) (lf 2039929)) (node (node (lf 1140957193) (lf 131952938975276) (lf 1140957193) (lf 1140957193)) (lf 90673421184014633310388236) (lf 120960776315076) (lf 3178773)) (node (node (lf 118207768879251) (lf 16644595832) (lf 118207768879251) (lf 118207768879251)) (lf 434227) (lf 69825498701911) (lf 3195197)) (node (lf 53328528744465) (lf 1153027620231053472) (lf 132506789388489) (lf 3195235))) (node (node (node (lf 22541666164741) (lf 92369177608216) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 15906480325) (lf 17248919773)) (node (node (lf 7674638256168252833928) (lf 136351522422836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819243183) (lf 122060287959190) (lf 3522847)) (node (node (lf 1261021641035644936) (lf 14362992726) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3227975)) (node (lf 15100813457) (lf 125907840344261) (lf 7181459499) (lf 3375473))) (node (node (node (lf 7379382255801213173892) (lf 136349643374616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1333088032240467976) (lf 53331750395977) (lf 141303419248833)) (node (node (lf 46732801155093) (lf 12885450816) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 136903762026697) (lf 3457321)) (node (node (lf 10671579283) (lf 126458065109076) (lf 10671579283) (lf 10671579283)) (lf 12282282134) (lf 129757943210180) (lf 3440973)) (node (lf 11208532131) (lf 98531217821735768159698950) (lf 62129856929895) (lf 3539321)))) (node (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 8560262142083443769480) (lf 141303419314385)) (node (node (lf 9961593105864873607174) (lf 100067101294636) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994736874783114616866) (lf 6107619411) (lf 3178761)) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 1567305453124927564) (lf 3359031)) (node (node (lf 10671579287) (lf 136354877866086) (lf 10671579287) (lf 10671579287)) (lf 1441187618913386528) (lf 130857387475110) (lf 3211615))) (node (node (node (lf 13221798021) (lf 15033171975) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 5436448781) (lf 3080313)) (node (node (lf 3288604689) (lf 105565196386356) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907620) (lf 120960574849172) (lf 3326231)) (node (node (lf 100615985488019) (lf 13893173320) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 69825364418591) (lf 3375425)) (node (lf 10625756950164884619280) (lf 581699) (lf 128108474212521) (lf 3424615))) (node (node (node (lf 40133852274697) (lf 105563317338136) (lf 40133852274697) (lf 40133852274697)) (lf 127005875298467) (lf 15906480269) (lf 25636626526)) (node (node (lf 1812127763) (lf 13087719478) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 123709622509781) (lf 3522851)) (node (node (lf 88520954929289) (lf 1867983) (lf 88520954929289) (lf 88520954929289)) (lf 12148048020) (lf 123709622460577) (lf 3375433)) (node (lf 123708011454617) (lf 125908377247941) (lf 1639370194860736556) (lf 3539313))) (node (node (node (lf 42334217707533) (lf 100066832859176) (lf 42334217707533) (lf 42334217707533)) (lf 92919941079177) (lf 62128917192777) (lf 3195139)) (node (node (lf 99516071190675) (lf 13893107776) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672337) (lf 123709622395033) (lf 3244331)) (node (node (lf 120957017735316) (lf 123159664394326) (lf 120957017735316) (lf 120957017735316)) (lf 172627352502298) (lf 1062977070777794724) (lf 3391829)) (node (lf 1351717) (lf 8486466157489704943750) (lf 69826572574767) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f400d81fb16c322ec5afc38b137d2d1e12a8372937f26fc32041fb927625bc4d986590cd2269c33689a50cde264c21a808f05860b140fd82e9063619043f687ef0fe6266c34886950d2e15e42be877f0fb21d941e483d70966253c2e6854f168d2d7649d896f1366196433489a711b20cdc21a80eb029619043f686910e2a0d441c588bb011e0b0c0c082c501ca0c44152800d133604741ef857c96b7082413d477187120e82344c42f0d121dc25acc11f15892d5e04782c48d030cf40908125000e19fc34086a5013e2d56122836496a70f5427084b685b70b6c0fd82a496a3067c0bc4b4d80c619045a68156969f19040aa8b4d8fea2d2e3d886c896930ddc08f8155073e27443624b478c32101c2fa83ef0b3d2d161c5833713e91ffe2d387fe83bb2ca411482910af215ec22b803307cd072e0e581dc968711fc2054b41827a0dda59fc3f90b4a166a59ec24906c926fe4df83509677011c02483689673092413949e1866a0e344f04b37962e115421a4b358b6a19cc3234b338c7a26fc1a744c18a4613cc260478981ee0d5a11ec8010f1108d611a800d04792cc60ed8325076d2cbe2de8b2d84520a4235bc0d1016503ee00380fb0cf61fe435b4b2b845e086c00d4a09941212da594c22907c615ea593c5950b362c96171860a964704e405947ff842e15e23b5c7ff10021c4a18bc317016501ae03583db08390cae4e483d5096d0c661958319016519f633e876b085d2c862fd8b1f8a6e198258ec337070e0d3a58dc7fb0cfd2c661ff85b307f52c5e32c85e708692c5605d80b9074d2c4e0d18542962312642644b0f881202f42034b0d81ee0d4431984ae961725e43358972961307440e989048f031fc43c04b078bf61852582c3f909b92c0e3b6842e9603046456d4aff8716227a57bc33715ed2bf648385e112152bee1c588a095f31cfc34e872b06fd05a60e9816895ef27cc1aa4af58a6e197a579c10b06b92bc634e87ff0cbd2bbe2e0864495db040c1ae4aeb8b8e29a24dac841124e26d2574c93710a226d2573c5c515cb0a4c0fb829495c70cdc1a94ae184ae02ca56fc31f04460a5256ec10d15b714b425d4ad9842e0a4256bc5bb11252b562818aac95a708641b04ad184320d6a567ca7906ad2b362f4865894cb14045324acb952a107420f83d709291d6635e87d10eb12b2631d8ac78d2e1fca562c3f909b12b0e3a483a89583087c1ad4ab7956e2a3255fc6650c8d2af62f08578957713dc3254ab98cd2191a55bc41f083a0f5424a4ab5866a2ace4f9835295630cd41a94aaf89f62ab633486489557077c280816e9553006c553c3c5078e1072552c33506c92a8e12b8a9a95430b5c0cdc19b01652a7e3338904953b09541bb4a9b87220dc254cc31504ae0a4a54bc6970e312a56236846f083d1c263ee870895270c5405949b5936a2a4610a835a951f171c3254a8d883e107422783ec9517156434a87aa9513272432c4a87893212ba53dc50314f527c61d3874993e21d22542c63b133d2a0e1118a7095031ae438bc7fb0d9d1c163fe87048e0f1c5c3f8870694ff03fc1ae4a7d8d221fb431f4a7b8b76192a53cc9bd0e8129de27c810102d929d61ec857a94e71fec37e4a718bde15e2537c3d70af929b64e387ec8c9f140c3274a6b8cca193a48fc91f003529a627e8a6494cf2314113894694cb199c3274a638a0613e44bd4a619072254c0594a5f844e0d6a52ec90703be262a380c6d30fa21c0252dc8d10b6e235252cc8bf0cd2235a52bc50309da261a376c7d10dd929562d1864494a728943d34a518ae60d6a527c5ed0afa115432c4a4d93ba1bca525c4e30c91292638f88010d81291e2fe85f7148b027c21786a50ff61db2521c37306ee06940a34a418b6a191251fc523097528f62d1864693c327841d04a3b8e8e1ebe3d887ae947313ec3254a378c2e196c51aca250fad28ce083835c94630e9c500ca010ffd28463a48a110cbd1efe3f887be945f044c1ae4a2d8a4613d425d47298d361ca2515c5ef044628a62de8578944f05cc1bf4a2590021ffa511c303074d288632e8a1f8f7e1fc44024a1d8fe21fba50dc5a70b2d28660cf80e70289285e2fd8616942b0874118801a942714c432d4a118d36202a507c5971291283640287238fe21c8a505c6510aee28261ef8434940f1324502c8050f1b1fc43c64a0383720e9a500c8010e7d27fe1a889fd8d361c724fdc7150ffa1b0a3f0c7850e3507760ee80b28d3f1f8431a4065813e019435187f90d3d27e608c836093ef021c16246ad8eba1a3e04f868f0d5927d6103834e93e71c744f8c63f0d361fda4f7c3c9095d27b62f2822d0af127ae075835c93d306e41d147858d321e124f3c2c5058207e415249e589f619223dec8010f79278e17a8249073e27861b289df8e7e2776400871e93b7006c13280e306ed27662e1864693af18fc4eac3a313a71fbc4e8c7f10e85273e003809f0cfe1fec3524685800e1a0e3428682939b0cd41a849cb8d361d224e4c5290869271e3fe877e938b03ac1b049c3800e10bc34187e90edd270634a8716937f1fb44dec7fd0e29075e35187f90e19071e0eb81c7016526ee2d6825b052526e6124858d136f18c41b249b586b60d7411280ff003526ce2978434936304b429c84c90c660d9a4d7c3d9096d26b645c89a313570e244d4c2fd0741) (ReplayFast.packedGroup 6 0x2cb60368b2c980f047c602c53109ad300e1148578980301c41494533893e14cc2634bff810e073c0c247518fd21d425fec2cb0c2d2fee03982928fdf1fbc3f887d897f3047c1f784ca97ef101c263823d0ebd2fd627384d68fc30d443f084ac94d7170c53547758eea10ba5f9c0f702b627ec1a84bf1866e0e1c1a84bef83f625f25f6c4e109752fae240840a83370ddc1ba82e103352fa629684be951711fc3208a8b0fdd2f9e07b815a97cb140c2e38073083915be2b6856f13850e7e19e839f13be2f4a5eac05517a92f8e0928121139d2f860318bdf88fe103238ac7150efe0d4c5eec63309592a5e29884dc8def2a5c37b4bdb8cea2f66273864897af090c2c74bd5847e09e25e9c12906cd0c46190831101651316262840a96c30c240ebc1d7013d2cae2798a158cea1922362c7f10d89282e4c9866f121d28264cd89c9951219444b7893b03f625f44e4843510aa282c1ef8a090afa12fc32180eb134e285446c8337020a2cac5b04a15820e2852365c33716651a6e34d86ca97a313cc324471f8b7a266a352c6a5013d1a7638f869d0e7e0e8a544c99b12de24ec0fd897d086a17b45444bcf81d626fa195c1fb12fa13e41954bcd82320d725e5c3c908112f262b5844f096d2f1e0d18178974716bc32241fb83f62e8a5e1c08f05852b1e56386f683f707ec49d885506ba040c5e146978d2e1bda5e2c6670c912f0e50a899a97831e1c4e583a4977f17c45ab4bbd8fd618fa5ddc2d305452ee612d837293b7005407189db06ee0b841ba468182b6055402e8680976f114c228865894db126431f8a6d09592ed61398ac995921bda5d9c37701c60d724e8c9d104f51bd63f886f4976308b41b04baf88b215f2364c5a10af11a6636486990fea18f25d6c66513b12eae13d83a713a3274437a4ba988fe06e420683a7174f27443b14ba583fe0d6a3b7c76f085d2e8e1ad81fa974306e45cfc3031707018c13d815b0dee1f743634b258c8e16542cd8665164929be09e84d883f72e0c0fd46918a9605520fdc93b12de10d446c81fb134e29bc348899a973b03dc5cdc1b902a92d460738b509733140c3244b9585560df25b3c4eb0c9129be1c38b67136719a4487469191b20cdc537834f0e2a1a443a081fb134e26cc3348665121e26945ca889b172f0c0c1d04b9583f6269c4d98665134a19a448788d9066e29bc1a787150d221d042de8a83135222ea4d9c93b12de26cc32c4b938b7a191a5c7c2f507412e060dc8b7296ff13bc3244b79879212ca5bac4fd164f16ec3224a6f83f6269c46c8337127625bc21a81ff0af215f42da85bd08b2115444d820711761a54487838714de0d4438987150d3a1a443958741164d2dce031815a96e314043244a6f81d603dc43c82c3058a061416981cf06651a56334865883f7236449d896f086a26cc0fd8695121e19043f686910e2a2e0c5b881ff14de266a5b8c337069e0d4c1c580eb01ee22ec43c8b69811e2d8e0e881848d2b24ec4b78435170207ec46c89f30d292c9e04782c3058a0a5c1748383075205cc0d681808d2b0e1c49d896f13660cdc21a8b1d06a207fc07586951176023c162818505d22dc234ac1ff13ea226c4cd84a78b7e15e20fdc93b12de26cc46c8b63131218dc19b84a3086a215425383fd0c761fac3f687ef0d3a1a4434a872b0e2a1d0c3d58b8303f6243c1c38b1d06a207fc0758b7911762dd44d489a4962f04f41ba44a7927625bc21a8b81129e23645b18989127625bc4d98b73121e2c5c4d2863f0fe61a5c3b287ef0d2a1eac3f686910efe1c5431b8337094610d432c866f132611fc59381fb07de101c1e4899b0afa2dfc0ff84a706a507ee4a7893b12de26cc58b89a50cb219bc4c9847f11b20cdc5b481c5171e14c4589855702fe07ec0758b9183fe0d4a5c7c4d309ba04ec2874b698a86134c26e850f02ba058409b817902fd2c9e4b78b69080e0fbc5934b6987922da25b9c63d070e24ec4b789b3066e10d43f587ed0d3a1a443958715163a0d440ff80eb16e62de445d89f51136266c5c6c5a70af12e2e0478184971305041bb4b8781ee12ba5c2c9f316392c5e3368b16970724ec4b78435170317b44cd4b7f92de169c44d8b451176023c5bf8461079215d425782c501d60ebc0c24b7f892e029406a89e696ef096c5a04b6d87ae15da5b1cb6d0ca20cdc5bb80eb16c52df6044818096c718f43f686910e2a1dfc1a98a8703fe0f245b14b7796da194c3288337127625bc21a8b77070e0e2c48788bb011e06141d781d1058a21e40ff8b7b81ee2aca5bbcb6d0ca6194419b893b12de10d45bb863d0fd61fb434e86910e561c541a78b7503fe22ec5bcc08f03060b0c0b9829707052dde19b8b79121e26fc31e80f70fda21e434881d10e2a2dda5bcc637073a18f433c89bf0fda03dc34888790e2a074c5bbc34f030a07fc22c8b6296db24ec4b7843516ce2db407580f710f226cc5b7890f16e619625bac9f5069e226c0ff899b0b7215e25b9c93b12de26cc21a85e708be17c44d2818511760bf45b8c1ad15852dbe0e8865908be06125b6c93b12de10d45b38b6b866e26fa0afc15f05152da62bb899a96cf25bc49d838b117626cc5b2c5f10cb12d8e2be899a865724ec4b7832b08692d762f6857883f724ec4b789b30cb219a44d388d9066e06b4075885516ba21e4086810901fa)) (q (ReplayFast.packedGroup 6 0x2be41d081730e820604382807b05712e8645388b1174222da57cc2f507122be41d04a27867a22b44b9891385ea0e240dc83a112261cfc075872b144e05fa4e2c1ff13891dc617a877098db19642f88ab698cb0cf46328c5e98d719642f88c698032319e00b87e496b32d640aa4c6592760d92631c0631685304e32c85f1104b0064412493b848a24ea5f1c5ed13312c6619e837d06fe197c14d8b038a2a0e5a55bc019002e1f8a54fc669153d2a9e2dd890693b7017402b833d13ba1cac1b28863127709045e449378bb21962499c1571492317a497c3cd096524ae23386ad07ed249e2d785bb1329248e2d1891f8af6246e2bc845707cd246614d837c92270e8c39f874313ba1cac362815502b6015c031805d122224f44538863067a2f24120836491f319942d4864491bf199c52a8870918719a432c8ab9076a0ee430e82d707362296051832e910b047c6304863867a0a641be41499112220c4e740e7833e039c0a4483986360ec241ac33510520d444de872088b70ce419d868481af116c22b84be80cf019c06b4829866a0d9a412c0170fe120061e284be8ffb005c3ed47fb95962a9a3fcc01113b5006e426801a8fcf21043f347e5901e1f923f1c8510fc51f7640f87dc8fb7208c3ed47d190361f423f8c839123d1f3e41e87ce8f8f21243e347c1908a1f023ddc8550f751ee640987b88f6f205c3db47b5905a1ed23f4c46f163110d641a84348f4720cc3d1473d80861cf21e3c053078d0eee41383ba87ff11bc1ff43fb88de0fea1fec46f07f91ec641a87b087ef119c1fb43f588ce0fd21f9c46707e50fde1df83f687eb0efc1fa43f3877e0fca21ac8290869006600c8434801f003c21a4017802e10d200dc93300351f9e493801a8fcb218c00d47e3926e006a3eec8df00351f6e47c801a8fa3230c00d47cf9246006a3e3c92f00351f06495801a8f7724ec00d47b9910a006a3dbc8a500351ed6489801a8f63246c00d47a39232006a39ec82500350f1e1e3801a87770eec00d44338866006a1e2c3c500351a3639e868c8de31cf437846d58e7a1b5235fc73d0d7d10be3d1842e813f1e8c04f40078f46001a3adc7a30eb51ac63e886b08d0f1f4434347998fa21f3a372c7d10dc915c63f485708dd71fa437546e38fd21b8a35dc7e90d751d5e3f487568d5f1fec35747958ff62c0a33fc7fb0cfd1e463fd87c68e9f1fec3cc474b8ff61d3a39bc7fb0e6d1ace3fc86b28d271fe434946cd8ff21b320fac74b03e906563a581948df71d2c37d470b8e961c2a36bc7f10dad00ae3f8802a8ec71fc43b146b58ffa1ad2396c7fd0e591a9e3d886a68eef1ec43c847678f621d9a355c7dd0d551dce3ee87da8ecb1f743e046df8fba1d9228bc8010a2d18d63f386348daf1f9431a46b58fc618d22b8c7b90ae11ace3da85708d631eec2b846af8f6e15c228bc7950a2d11363bb844c885f1dcc21741f58dbe07d20cac6d70329031635880c48d571acc06246a78d6a0312351c6af0189027e355809e8d271a8c04f468b8d4e027a015c6930055001e34580068d0f1a1c003468d8d1a001a189cc1306252a9e5538ab693b7005c4ed4bc9808e2f8a0eec00f03b91db6235876c8adf0f0c2b74b37878a2cda546caa71519019602280648a4314845e44b6f8a5e2dba630c4eb158901ae27c806a96330f1c58c4c5f867a0d9a56fc5b915bd094e0248252825f011c0974251809209422b8c3c30ae1121e232848687a30ef41e8460788d6181a2a0c4690a810f4e1de83d287ef012c1fb43f580960fd21f9c04b07e504ce02381328263011c09843e7878a0f9a03cc04d00f101d6026807480ef013403b449388da124a24bc46d092d12462368490892b11b424a4147809e051a0a4c04f02910516027814484cb0144132426380a2098a133c05104cd150e238854287cb0f141f243e9878a0fa21f5c3c507d5182e239860a8a8b11c42a243ff878e0ffa1fdc3c707f51836239860c87fb0f1c1fe4b1388e22c4a50cc04f1431317626e895698b70fe42ca4c59893204a42644c578b9e196a62ac6bd0d531aa404f4c5382622c6e0038b1b0d7131460b981808cff19fc0034c4f8e5a1ff44014c4d81d605fa625c6150c3617e41828a44989317d41734c478fee0dfc399c74b0e6531161bf8c438e261cae400872a9543034455047cb830203940c246e182820dd233dc007042219ec3fc86e08d3f200434f4683847e0da21cbc175000e1a0c3684395872e02b41ca476d885e181c3b687fb0f951c3e51287ea8dfb1c3c3e886dc8d9f1fec36786fd188305d4002829e8eff050c1ba471d8fee1fb43a587fd0e3a1dfc5eecbdd06a130fe27484d6987b04f426a4a7d852e07fc15f471581ee29f438a45e58bca15fa61dc53f0a7a291261bcc37013d100e2a88403098d30e604f81bd186f1a8c3fc86d8986b0294051839a986711c42368568986308fc1b244db87f2136a617c67d0e9930b611f8249167e22d2354c7d10d5130ae24283050c3130a60ff828e984f0cd459e4c25879211d41f7841a87db0f141f64c2387f2134a189c6270b2e0c4c1314c2186a61bdc1394c1f826e135a60ec49909592b861ba837302722b8260dc135183303f40b34c1787260e440594c15840e224a609c05100a61672608c3251525303e09e816e981b01bc06b4c0b8932132a604c5b70aed) (ReplayFast.packedGroup 6 0x22e418181b9134626442f4866b0cb1218e151887718e622e43b8873f144a1cac4ee874510c6269a639c2a311ae2c66568876186ba0d3608a81030fc50a8e1518335070e1d846468c7318fe20dc48e8951115a1dc4103873f069a27743958a2501e62c644be4c738e2626f44ee874117a62cf43b883a3074222bc45a81b9060622c463988b6991b0e1c42c8c8b8ee21d044de89f498ff03dc1a84c7389ce23e23b0cc8b054e0e1c19a8c730cce19943b0897d18fe1cfc4ee872b144a317c552837d06fe197c32e8121024a091412085d50a2a1c060ba8701053d1d861c3833501ee0d4438989bd13ba1d041d181b90ec2264a645c869070e0cd4507866510ea0c0c1d0873f0e821cac4de837f06a231360b98c4c9633317c0908b1901263192644c5af190f13ac3224ba980c60c0c5d447d38cba0e1416785d5013e1f4c30349138dbe1b1a151c2a31226216c643808b022a0612643cad118e32bb43f24c6b88fe016c1e6840c941f10c4635491398e6199c3328913003a022c0c280eb022a230446388cf11aa06e418183a70e7e1d0c4ee86c518ca01740ad49138cca199c489864318ee06e46418303074e1cfc4ee8c770372320c18183a70e8e1ebc3a187630d8a286419e8bd3167a31c41b2823f141d320e46a8ad115da006a507c73f0e861d1c51286c50ec61ebc32e85f519062d6450784eb0b2e260a641c597133931de4678ad115da1f9a50cc8cb15a22bb43f849138cca199c1538c770e421c9439389dd0e461cb434b86df16961ddc39f880518fe28644c989131349286619e83630cba197c2358531190606e429b853b0a6a0e9c18082ef060623544c2884b013e1aa438186d3190a0e142ea829f03ca006c081817f1432135a642c17501ba04840aa4c8388d620fc492898f060617fc2fd85f9074e06bc0da809f0d521a3c38187a10eba320c2a08775093204a426583f500c60f2c23c840c99070cf428a8385053e09040f4827298ff25cc489897898ef2fbc19e8b3d17a619943338c5f06ca2cec08f8125047e091463b8c7f0ec206e41d38301060609bc4958965126226144ce893b18c203d44a5815b079a1b1c36f84088ec30cf41b2824518be049408f8b3b167a2f4c492895912fe26344c78c61060625141d38063036a053463286a912560f343d084090ebe1d8451289c70cbe12cc288854098ff199439f87430e8e289436287630f5e197432f85f50a6231fc0dc84d7130a260c5ac85970b5e250a640c47b148931fe33384d712fd31de4b9897912e225dc0dc830318c20e9c4a0873f0e86018c51287630cbe2d0c29883ef09a931ce32c8a890bb217c42f48c77086231cc3244c77867a11c4236846f12ce159c181895b03720e9c39f89dd18bb317c5e9811f18b931ce00b801900360c0c63983c7067a317c5e98b3d06ca047c3e787c7047e139c26e859f0a8602b43054c738e4a277439187730e7e201430d83a70cbe11d40dc85310ace1f9a637c22b06b52be62ea8817800e1c0c14f44318cb217c400742a3854610c440b885a886310c444e8817822a061401b836088630cf41b187710e7e1d0c3a389dd0d8a1d8c3d78bd3167a10c43338665102e2be446c8989132626844d2811503722d640bf894f14322c4c1fc8c7109a92be63b8873f144a1cac4ee88630e89205e3b8873f144a1cac4ee874510c625f2218c7710e7e289439589dd0e8a218c54442a3854610c405380af119202440c28181020605e2151c33d05462164430880d0ee21cfc4ee8a25102e199c63b48178ee21cfc512872b13ba0e2419e86591512176457c8c5f18de037c0c7820916310a8e40b82a2944f19942d48646902f0cf440b86670cca288c39f87430e8a1d1c4ee872b144a1b143b187af17a631c46398863114e289c45888b718fb06e45ac4c7192fa26244c989a509d606e45ac894e90c70e24431833d167a2f4c62f8b3b0cba197c090812518e1205e32c8a89102e2774391873f100a1dc432f853118f2179c2298567144531e600b80190f6d205e19e8bd3167a317c59d83650242049411f8245102e22b445788b509ce22c40dc8c7b09d6288c63c88a698f716a42f3859b002e00641e34c798e7e1d0c3a38a250d8a1d8c3d7865d16b217d446fc8b70b52165a40bc7710e7e1d143958a250cba31c432f42a391be0a8c0278053102e0bd41c4833d07421cfc4ee8bd309b220f246fc85905ea0e2419e83a10e7e27745128b3d10e6237c63bc86f10f2317c32f8af9032614dc29a89e381be0e7e0ba8a8102610a8e32486670cca0cf41518a23113a232c46788d50e7e1d0c3a382f5071206e44ee86c50ec61ebc1cf89e318be2d6446688d3023e31d663088c496b3018c23f8b73081a12a42ac42a386c60cf4511873f0e861d144ee872b144a1b145e98b3d054631cc4c48993134206e41fc8b5901d605fc50c8b1309a931ce19e8b3d17a6317c59d83650cba197c08f8121024a091463888af18c222d2638c46b05ea0e2457c837d02e6145414e818102ea01ec36987170f321aa43cf860700ba06d435584850a810a8e511873f13ba289c15181fa9743176430d4a238ee222c445b89138372288a151c33d18be2f4c1b2811f047e0a8c457891312fd0a8e26b85311626150c32f817f030202b4051880b01d6040c1518091139610cc0fe81ff0ee22e82637c2f50712))) (q (q (ReplayFast.packedGroup 6 0x197c03f8080804703dc19e8c8f12d2213c49a88b9056227743958a2518be2a9432f865d0242090429a85f90f5a017418281b7090a01fc3cc86c30d8e26f435583530896008c4e147ad8a6a2a941208c5f024a048419e87028f330c14242807f0d8e1dcc30d4703813e1aa438186d3053e1a8e0ba8384856303dc4b48935067a1b04389877d00fe0d4c0ff82030416266463282b10bde1c8c402865f0afa152c5bc444d92f621dc486866f1322269c33689a3067a1e6417c802b0bb617744cc844d13ba28945e98b3d18be0d9432f8987133e047c11f8531167e143c26b444d8d821d7c226805d036e121403f86a301d601ec0c2444d867a323c4b4884f126a020432f880b0e522f4c59e8c5f06ca31944c3899f024a08fc02b892b167e2d0c4a640818a6a14ec522407f80ba06dc0ad402b85f20cf46478969109e24d441a89dd144a317c1b2865f0cba048412085350bf200ac07580f5029a053c0c28c650d1a01ec24287750d5614743d685588057317c090807f18ca0824015407f85f201740db848502b61b1c355807f00fa270a015cc5f024a319434780570eea11ec28e8081079e00ac226483585f20cf46478969109e24d441a80eb01de03d40c2817f00f605cc60987210e5a0e1414d829d0d1a1a145074c1398be31940a6814f090a1a8a507c7250e46201432f85350a761dd4345847b00ba06dc35548358fae1b0417c833d191e25a449a88350412080415881b718ca1c8c402865f0a9a186a41ac6f3067a323c4cc883510161ca45e98b3d06ca261c4cf823f167e2534499c06304f520d63eb86f30d8225a449a865f04e609ec30d824100ae1534158479991ae2c6445c42b182b6055402e8bc8818b0a8c50780c5056220d43cc8a8891bf254c2188c128f330cf449989db0e2627743958a25167a2a9432f865d047e17d4628879911be22d23cccaa5048a317c0928121067a2cf41c5837d06fe0a7430387990a2a1b4c0ba4c61915622dc2f3893698a324cc19e89db0e26289432f853113ba317c08f8b3d17a61c64384871b0ece1cac32c85d918c20e2c10382f906fe314415c4c61915e22d426e8c6117ea0fbc4538c631161276e5a288ab0cb222cc2f68937801e31e2499c6950be217bc489c95f08620064442c0170f8120d6158890101ee23f447b833d0e7222841c58207168a20d4389871913ba276c34b8b3d1212191c2d4890b05f209ea158c33d0cd22a7c3328913136624044858c8f056223ec4998bd3167a317c4818885121124ce07b88fd11ee20843908723190a26f44e38805036206dc1a9865f0d4a080c105854b0cfe1dae24e84ac85630cf464780f700c624cc092812905622cf45528909047e241c2f785a30af2165c0ff85f506a61dac32e42b180c620843928723190a1b7c40281b7168619742fd892a818b031449b82b09743235446486590bce1ff249bc36311851ff600c8017001e1f42158c0c5121e0ac44828913067a1ff448586590bc2241a3fec8a105f21ff45e9890309ce15ac2b2893708ea14c430d8a350cbd1ff645082f90e4a1c8c3b988050cbe14c42b3847517421962158c90f1226228448087fd11fe0cf4158890b192a2cf41b28909047e19642f3800f18f5325645f88ff0e4e1c8c5a588050cbe14dc64a8b7301d6061432c845f0bc20d8400c800f046d3256481864909d623ea158c8fd11ee208419e82f9191e0ac23fec8ff0cb22a243fe890b0bce324e00c8017001e1f6a489c33d0cd22a7c3328901104223dc47e88a11216243c17c8c8f0ffa0ac66428bd3167a317c1b289031212047c090824118c223ec031847f1226324c34b87730d5609ec158861a992711fc3d686c7100e15645b9865d0a36147407a85f91385321639287270e461b7c5a587af100a2d6432f865d11f614dc2fa85fb120624241fc85af0b291ff619e8c8f05f223f447b8821036206dc34787fd17a62cf462f8c65120624ac484811f02a2082463088fb168609ec620c6fb0ed11ff617c88fd11ee1c943918773100a197c32e85350a9a17e43ba85dd0c35031606288bf14b2232434a873b886217c400c80170fa1031615382bd0cd2031448042bd8cb21ce41dc82bd06b51ce632c85f111fe10c400c87fc818b19a454f8665121e242c39c873b067a323c47e88f7104231045e98b3d18be240c484811f18c223ec031847f12260c146428b7301d605fc0c2817300f60dfc39680c4990b1b04363872b0d560dfc628c07b18a1244e0318c5f024a319449580f51225310619e87210e4e1c8c649872d16962014369837f0cbe064428a8c848e770cf464788fd104206c40db86a9013e1a3c36987030eba1cec5e98b3d18be240c1fb8909023e04840a88c6111f62d0c3af872b144a0dfc32f851502e91cee39087230e5a20141bf837d0cbe197428a85d518811ce619e8669121e19944858c8f153e23f44108c91071e0cf464788fd11ee208439c873b0eae324c5e98b3d18be0d9448183f71212047c09082410d0a318402b80f511f6244e0ad89131685324e39387230f5e201432f865d0a7614d42fc86a90d12121428e8558992306c40db838f0e6e1a92647c2450bfe0d94639ca0d0cb9283e1b1885f0cd2218c46140358cb20dfc0b9817f030200d422f80170239218e4348a0e85470a8c4bd887710c603dc1c38bf1137a1d043b883a10746) (ReplayFast.packedGroup 6 0x332466588a107162d145f9871300c6289447d8ccd96862c9c4844ccb8cd23312664c9b3153e19a46648b45198a2282664c719198e24245a188fb08fe2f8a663c7190ee61c4c51285fb0c32153432d4cc591fe17bc2bb8579007e086c3ed8017011e1f2a5d0c0f716b30c0c15e4b498e7e28943304a2387ea131a15ecbf1070e326a151c02316b20a8c5d08b49057a288a30ec5b5120d0af632382bd0cb20d6c1ae8c6f0c3a179c2b9803b077208dc47f80189693218c5a48cc499070bd44594b499692191c324865906b60d740ff85730076331c27e8cc919960bd46414ccb87421d0c37a827b00c6251a664c389190731842f48c82998f141c5fcc5c1132d2d2632484e70c8e19641ad835d0ae603ac01d839d17f217a42f38c61046e0bd41c481f700322d240dc895a998b23c4661c659197f179c62842a396b2008c1518cbe998316ec4684cbf8cb232ec46842a38546288c30782bd18dd32f637d869b196d31be323865906b60d742b9803b0be608dc22f81f706ee2d440c04a23917a236c461c2bd11850a8e4318c6f14460a8a65dc5ed0ffb23243fe4cb784f609e40ff823f06be0ddc075811f02ad322628385af13062bd44c642a3860619642ec8a891912233439d889d0ee21cfc3a28a250ee62bd432f88cf0a620a8c2b34c898cb20c0c1ad864706ba07fc2b98c890e861bd4139823f19630dcc1bb81a5028f038c0a34c898cb21dc445989138be2244a63ec8a715a232c263bcc9703f5288e181860f0cb217645448a230e7622741c48771192e1d144698773191223145bc861b119e11d4273856a8e77232439d865894470d6c324835d03fe139c27580eb0076288c3a186c50dea09ec1398063047e25141bb811f1735288e1d38a23037231da637c65918a217b44764c5191ca006400780170fb92de618181b918fa0e9a5acc02310c619a4333866516b2242c46a89a5131e2fe44c28af51016272c5118c6f16f12fe64858bf9129632e44cb4bf9931e06e446a835b06ba03ac01d8b7316961d1c5bccc8314452d66334802310c62d6446d8a9f136629645bc89090bf62fe448185370cb620243bb8b11023e0dd41bb82e104ca07dc1ad4bf98cd22fe448341438286150c2694bf98cd20d6c10e82310fb6050465a4b79953e26cc3348b7912062bd44d98a9f0a6e19a440487771622047c1ba837705c20e6412f81a103020d6c1ae803702061f6a5bccba50cd22d0c5bc806311f52de63348907153e19a45a188fb08fe23fc2d18c6d0c96134462883770ed208fc37d835b04ea08b417c88a096b3218c1818b5916f232f45fc8cba996b0dd41bb82e104c92fe61818b79197a2e945fc4cb38b4615e25fccb79060632f465a8cb70b5e32cc39f8743047a289437a8cc109322fe442a8cbe97f319742fa8273047e0ddc5fc8598998320f465fc273047e2ecc5214cb78cce250c4a28cb7129d32f633388cf11b2233465bc537142232ca5bccb79196e32ee5d28cb70606199c659873f0e86289436286f504e608fc1bb811f197a2c9c65d8992997b263465dc9eb173532e62dd84eb0c9532de18188d911a617ec32e8a0119652de6181866716f2262c6598c7d1686251a63ec7470f5e1d0c3b186c518f932d6181806304f61a5c3a28cb38cca199c51183a70372233c63b811506b92de633385a3168632cc5bc81ff0af60f241ad8ba9119d32ce2d1893f118a31b432584d106ee097c328835d0aee00f4658c1030f692de62d183030cca199c031827b0df21a5c37a87670e8a1f645bc847f119e288c654c22d06b52d66181866711d623d40dc83a70e7e1d0c3a38a250d8a1d8c3d78b2716b223bc4708ca9195f2bd44744ca98b5e19941fc8a518b2a29442cd4ab787f22cfc2ca8a5185c6182a431ca51156e32a4438886310ea32162da864690c721b443188590c92191c51e82f90b7621cc432850707e221e424c8c84995b196c655ca05098d32a655b864909ce13ac437886510e2191c43188590b6a28f443a887305f211fc43c8ca78bf61864652c7d7194728945934ca18a36327e28e8774993b178432c4c9b937a1d041d04c998bb217d430b4c97874232565008b26991b1d141d04ab7866e19a4332885f10f221d41c383030742323439f8741144a26f45938b1d10e607fc4388a718b4629c2528c85b156e2942642c5fb164e202440387770ee6131c30c8c7b8a6211d42b34a5194a2216a63cc48108ee0202528c64710e2294432c4ab7956e2172638c5f90f2931b62d18b2498a30fbc20383c9182719442bb4be38dbe1dcc5bcc61b0c3217642fa85770b2a0f241f78406956f19a442f866510ea21e4333886f141e1cfc3a18745144a1bd43b98b2710e62adc57a886c956f2e945a18ab710c92d0e27585af0c952c9e2fd865c956f19a442f866510ea0c0c43c866710de11fc1398619047e17d42fd837710e621c42cf85a309a2192a507c77110b20d6c10c822b18e120d6345875707e91a4609484990e261c6c11e8b4b0f0a316434884ac8f5b13ac59347998a3a0202363cb430ec62012151c4750c3503162d7859680470a8c062802308951aae4b586590bce0ac2226c69704f5112e4b5865917c60ac60078ab6805725ac2188c6c804721dc4b4884f12f624d4486833d0cde19b44d389911346323c22680f700462d14389871b005628945a585db0bba)) (q (ReplayFast.packedGroup 6 0xe941be85570ab21e6430a4c098c86222c4098c6d09a20ddc328835b06ba097c2bb823102060f123ccc30705e617443cc4bf987120d6c1ae887b0076040c56887b89783224c3218669110219441ad8577045a0f2443d84af05fa2f025bec88f1972224a5acc49915ea14dc40487770992047c1bb835b06ba07dc01d8b1982061ee20cfc88d033e215a538c5e10aed285e00782bd80320a8e00b87b8833f0a8c44080f7033e2fc438d87850e2608f419b88111112192415e88870fbe2244273888f093212b425783cb079a224c51e889507e2131c2658511024615bc34f47df81ee329a15ec0f717e21c4c51284eb09fa223c66b8890833f0e1c333819f11210a8e1518897166a224a151c813111619a4649887b057a1924323833701ee0a8c44387df1122139c4478893147a225444d85fb142e1974405873313fa0df41548354942f12644498a3d112a0fc463f87130e3208f43b984c718f629c23efc669142e0cdc3348647057a204c4458c9310f60a8c443847f01ee29c43eb87df144a27f41aa8c15147a2254593889a94e318644498a89147a17ec44a42a38cd203dc2dd85af182a22541aa82a3142f0ba41dc42bd9116204c1c583b50772322443d42a38e321dcc50b40e587260c62011c02305460af4072467d8ee61c62225c5fb0cb50396225887712f6235c07b80e5134619b4335890d194e26420cfc1b917e503964bd887711e6235c07b8b59121a19bc4c889a7066e25ac32882b11332067c17482f911722d5c047822f043606140c080e50fc5067e4bd887711ae067c07b8a710cf9067e428896b03fe081c2be88b908b20b141d5831106ea067c0c0467d86a6308438d823f169619f2538c87712f6235c07b8a7103fe15f422c83e1030a0604072811c94e30d4c38c8cc70d2e267c49988df129919f633e8154946f155c309866093b7126c28d84ac922725ac2f682b0869b0f5c60442bd889623cc4b582bd121a0d741ad834d0561237e1eb85a50aed0d36428896b069a07dc1b98377182e2d445be48638bf628da15ec8f312d60af44d1866b1322269c58c88b90ee21cfc5128af5130e1944158899910a2218c2d085b707fa143c0a148638af215dc10e8459069a061215ec8f3057a2662350c23f0b2d0dee05680a306650af63078877073a25ec15e88b907121dc435081ff10ee0c0c3a187630dea1b14307896b12f60d84075865103f615f41588c9707920f5c4cf894d00c6102413c815707de08fc08f837b0b3e1b1e172860a8d430c0c1c487710e861bd4499894d0d42169463b899e8d430c0c3b887430dea24cc4a6896b0ca215dc1eb82b0857b25ac11685ef0afa0ac422c82c3058a0b4c1528333002a028c0bc81808547008c151886b11ce0af446586a10d8e2404323886312f22cd44ba4863919625d446f88ad05f2081c2d185bb12ee250449986f50fb2285a363c86b0d8e25e464e8974904b003c41246c7919625d418183870d8e295443146c78606237c4568207070e1b1c49989410f5a13f44b8897303720ea439f8a2515ea2a22363c3870d8d218e5448c9712ed1a8633486670cca24044b9897d12f20e1c18181b9192e0ea44bb8741137a1a840ff8207115a1ce653889748d432c7448042bd90d60af432386a112f216d44ba46c78d2e3232350c86b057a237c3078c6e857b19a43338665120225cc4be897903720c0c1d3873f0e86289436286f515ea2c9c4b88977168625040318cb68547008c43182a30d8e0af448987390c8e1a841038cd30b6a22da350c9db0e361c645a5869719062fe44ed871b16961c6434b8c8301ee251c031827702ae1a844764c8381ee16d42dd88f11296018c13b81570d4308fc33ec11f06ed020e15c82b501060a7433e86a08e731ce46418907159a23c4426896719270ee41da8c8987260c42641c5b50bde1a54485491390c6244c6418c8905f222ca644c86301ee1b1c4898c8319a62b8c38c87730d2e1c4c3238cd304e608fc4998a250c1e196450b85d91512185c2fa8c930c9213f42758c889927172c470882d0b3e0fec32484d106ed320e36389130c8e168c64182f91925320e32385a31906081c649c8b513b61c4c5128b271175320e32385a30b76276c3898719144a1a5c4998949164e2a2250bc6590bb2285c5444ba191fe324a489c6c71996244c32c473995721ce215ec6c701ee2e8415e8cd519a2320c1c380f719a2334c64d878899a316d42dd88b712962fc417a820708992fce5f98bf0857b1b1c66882bd05ea336666a88b299af2bd40fd4cd58cb217a42f889670862005c00c801a889b1c64031844c99a7081c4594cd1857a0ba417a8ccb116e22ac2f0862d0aee113c49b4ccb8bde1962664c047008a055a15ec0f705791b1e07b86690cce1994363890b131e329e5f8838703722fce53c83a28d8f19a45d088db17e6241c3218a9f0cd2208c4d986670b76168c47d890907fa018c2fd8143120614dc1f886c70cb5050e0a184d897e719a45f982f91142332c4834bf393662a7c3348bf3120e16ec2d188fb1212309623f8ca697e719a44838337153e26cc3348cc91206126429b8cd1199622841c58b4517e61c4c38d805500c608f43c287af11f6131c5c38c250aad334654f89b30a6e12643348ccb11422d143898cc7047a289448484c7199f196c1f785f50b29332619b89b30cd2) (ReplayFast.packedGroup 6 0x1e6e46d866f11d5070631e87eb144a1fdc34d850919922df43f689c713961cac4ee81c10f361dc432f865d067a317c59e83650a22048412282410e061a942fc8717188705d43e94509978230840aa41c18c7a1fdc34d8cc90fd628945be87f30ee61fb44e389fd0e5627740e088bd118222fc19e8c5f18ca19bc336865f0cba0d940908003119e235428885f9048a1c0c2ee86a4838333245128b7d13ba0cdc1a98a170406082c63281c111b619b44788b190a122dcc6044035804618f43fb89fd13960d8c01a877102a622743cd80eb030a023c3fe479b8c7a1fdc4e58b9b0fd6289432f869b16361e6a5cdc301036a0e9a58dc1af032605523cdc63d0fda271c3f58a250cbe14443fb89fd02a6230440c865d16fa1a6c4e5842d119e19ac46a8b190bf21a9435485178f2a1e842a08a6d08822a1a288c49b0a2212b2216ca2516fa06e457a8b9b16e6056c1d3805705de1aa435e8133081f0014604415381ee2fc201ac0230c7a1fac5128b7d0fe61dcc3fa8153006a206445f866f0cda233c46a850b163210b4075818500f6103c35281b70d4d103e46780eb02fe05cc28b88c1144a2df420745178936146c29a851687070d0c10081e9071e0e0a216c63d0fd6289458c88cf0a16230440c8b7d0fe61dcc3f689c70fee1a6c4ed807f0d4a103e2ee889d119e23045be87fd086e023c3ca81810bf22c4c5a8865b09ae14dc466403586c618f43fa87670fda271c3fb89fd0d361bec3f580f7066e0d4c101820b142e332401a81c1012a024c02e815702b602fc06086b30d3e12b4257840f0882102c13c858704a61ba43a786af085a147a359c499093a161658d8132881f18f43f689c70fee1bec3f58a250d3e12b4257844107a21d343a8879b0a3e10b428886b30cb6161413c41c19992285c5128b7d0e5607045b981551842302458c865f0cba18143e98515081d30860c9865e98131a4c352874d0cfe127425684af0d6311041e841c1942e28945be8bc10382230c36d86dd0d0a197424e86050c061ac434f4bc1831a197a461cc37038100d631e87f70d3603dc66487eb066e285c4fe83530416080c5128b7d0fda271c395850b13b601fc01a8b7302aa230c58c865d0c0a1f4c207c0df072d00d607b863d0fee1a6c03f87eb144a142c664833713fa0d4c105820303fe2d141b18b7d0fda271c37d840f1782197401a86050cda242445089070b4233125e0c9db142e1a4c04f86a511861c34377867f00c60c3424e82790d3e12b4129851d0ab715b43ca440f81ee18f43fb869b00fe1fac512850b066e285c4fe83530416080c0ff8b4516fa1fb44e38b19081e156c2844b7d88d611a432d4a1787820f0c34f455b808e2d34415450993b61a9433f849d095a14742a587950bf2196a207c401142e2df42a3857d079215e454384b30b4a103c2a581430cb617ec4c1415386c618f43f689c70fee1a6c37d87eb144a1fd431b81531782206446088c7117e19bc33688cf0a1e142446a850b0802130c58c843101d603bc07a818500f61a9c352867f11a2156c44e82f9040209cc11f8243167e234a353c05d060a1214353443182aa056c03f80570d4a1aa43a586bd086204ca5e0c63d0fda271c3fb89fd0d361fac512863701ee0cdc5a2835317ce2dcc0ff8203041601745e08c210cde22844838c0911f52f062a3850f0a162f0458c8c430cda228448385b71989310e45b8c09132d142e29d865e82a718f43f987730fda271c3fb86fb0fd6289431b850b1032230446388bf0cde19b4467850f11aa06c40db8b190d4a310c07780f502a619fc468855b113a0be4100827a9887231c46089db11a2156c44e85dd85f22fcc2ed85dd0f292fce30d861708f631c258cc5ff0cb9156e2f787fd07ae023c2bb841508c1142e31e87ed138e1fdc4fe869b0fd6289431b80f7066e2d141a981ff0406082c5f98c210cde19ac2ad88a1120e17bc6628b190b9a23ec2858b4d023e0ddc2c984dc984322c44c5850f181317bc58c4bf38a8e06c403f850f1782197401a86050cda242445089070b5633125e0c401142e2c645bec5ef114622a440a88c2963315f42098578942f210c4ae892911871a943a5867f0863127425684af033f14741e840358cbe1974234854b096612b41e483bd093a067c2be85ef116e205401a419f932e210c01ac5ff139d008e011888d1132067c01a889b10fe2c6442b84310cb20af42f385f1112e21ec1c486ec886306e44488659057a2edc22f856b0ace060427381a30a890af64458a16806b22340cf887f16322204461888d16320cf442b888d10fa03dc4458659006a0e2c43d84310be20af201ac351188600d258cc8570cd2199c33288811122226c44b81b90f322c6443e42a391160614569808f01160a8a5acc5f50b2d1b5e36b880496332fe4376c33d07461cfc4ee872b144a317c1b2837d06fe2c9c32f865d0242049416881ef0a2a05d412886ed0da51e6607b83a5870e2fca0cfc19f112e199432385b51125067e0cf887d111a215c30783a5111631bc1ae8ad108622c621d2c6671122226c5ac8b7d110e19a444086671122226c0dc8bf913d61e6432588930b462254593880b13960e9417e8ca910f51e66334888117f2199c448847f113606e45ac888f110620444448bc10c66224c6048895164e17ec4058809100e272c39987af0ee6)))) (q (q (q (ReplayFast.packedGroup 6 0xd400280228b070f242be4005800a153e32c8383870615062f085ed0a23259c00c800f0f2d0e0e4cb895f0bce00640078884833f17a42c1400583f6001407580f713d6067a104c7711139067e32c818508be1ff2002c6410fd628945be8b190fda271c3fb869b0412332428486a50d1e1e941c186410fee1a6c3f58a250a121fb44e387f30ee6332458c8b7d04121a94218819f0a9e18cc4ed8717000a05d40dc85dd14e61cac32f865d06fe0e142a585f919220a7c1018714870710c45be865f0cba14442a085f909320e0a5cdc33718fd1e7e17c830311411b660da815a806b008c01a879f0c721fdc4fe86d901d627ac42d8b4510b20614045808f10f321a463446d990f2217c337886f0cda21d431c87eb144a142c58c87f30ee61fb44e387f713fa219c406886113b61b6442d8337168a0d4c42c81ff10e2080c10585ef0afa0f2425784b3093a147433f868d0eea1a942fc8c2a8db3217c337886f0c721fb44e389db0db12c3e1168a238bde15f2507c23f03fe09ca36cc85f0cde21bc33688750c721fac512850b16321fcc3b987f50f5e1d9c433880d10c218dc32f865d164e2bd42fc8a0f13e20c14309869301021b6428e81bd0ab1283e43688730a6219bc50781f502fe2d4426e84d707f2143a507c5d910e619bc437886910ce20344308019086e1dbc040875707ee21c410e857d11be0f24587886493e3186c5f984850d491e860fb83728f3f18f43f587f70e56272c4fe877110b21e7c075818502fe022c04781730f42216c19b838706fd1e864348ad318cd1e7e5f88a0f10b51e7610c8b5700311e6e139801f04f107d608181150fc900d601a89eb03e91e5e00b801a8e9b09ec0ff83608e6b0b3432e46d1942e0cf446e46cd8a361552358c047008a05620fac035004607d40fd46af88ca11ac30c4689887610e425945838bde265a28bc30313e1111e23284690aad103e23d851d0c36110c259438388821e520e0c47b0a3a1542002c00500020d140e041f58c7a1fac3fb87ed0e5628944e5869b138e2df46648509086207d41ce865f0cba2e6c2888383081e10b43028603088e15043cf87170f2a1104319849d188511062568441095d111e2188499150e12b422084458d121e7428f442d8a221a4c35487970f42150424c8a87095a110428f440f973610c4512850919922df44ee81b9085a056c02b8c6487072df431b860f163217e433c86a50d52151c28b41f58c7a1fdc34d81f500fe0e0c104c63d0fee1a6c02e815b018202fc0ab807f012a1fb44e384310fd628942848cc90fe61dcc37d861b04f2186413d85cf0bf6079c1048633067a0d142578253005219fc374420983ce10c451289dd081e11143c8867f0052082425984470bbd1116374879f18de094a207c1e7093a048434f82530d5e1ba20fac6b103ea0e0e10089050cd6242a100c66f0cda263a0fac63d0fda271c21887eb144a1fdc34d850919922df439589dd13b607d45b9815502b6015c63282010cba2bd4167860307060e143198343068a12b43468c9e8707276c15bc0df02661ae438b8174840310c45128b7d0d4a1d345128b7d0d161d5c35486bd047a103c09984990a6e131c34f865b0b060fd20fac63d0fda271c4ed84310fd628943fb869b0a1233245be870b0e560d1c0fa865f0cba152c30282cf0c060b3425984ad0c6612743e9837d02ea1b4436986cd0d121cd41e7844508860e3c3428201056d07d631e87ed138e276c21887eb144a1fdc34d850919922df411e86a50d161d5c0fa8633067a0d0c1a284ad095e19fc28e854b079a1e543cd865b0c02288a0fac63d0fd628943fb869b0a122df466486a90d7a1a9438b86930e6a1c343f689c713b610c439589dd068e315c3178499093a05d46468133169a055c02b867f190623ec48183830df6326c0fa823f0486242459f890699370a6c0f7830d04e5320e3368c82991b2df4644cb3d0fa5320e33f81e506b60d7401d8c7b8206006a62bc9db086228945be84ad0d3e14742a587950ba6196a358c63d0fda271c21887eb144a1fdc34d850919922df44ee8b1918ae31ec5a78b7302b6015c63286b08e9b0d0c1a2867e8d631aa435e86930e9a103c0998a6d0d622a1a207c431081d31ee31e87eb144a1fdc34d850916fa332463bcb19118531c6458822d131531be5e9865f0a22150262bc63d0fd6289458c87ed138e10c43fb869b0a122df462b819e88630f041de84ae833f056c02b8b7319921a4c3a689dd18ca10c4536819f150d315e31e87ed138e276c3fb869b19921fac512850916fa2c6435287170d261cd43f987730e560d1c2a78633078212742ee8175071e0dfa55bc5a5156d153e4ed8b7d095a12bc28e854f0a960ef46258c570f2900d601a81fa98db06bc1d1479b99921a4c354874d0d7a0f4400080570266055a353c2ef0741156e33689a4838318f43f689c713b61fac50b87f70d3633243fa87670d4a1a2c604867f0eae018c5a6847f081a102c24e812307960fdc2ad869e806b008c31e87eb0fee1fd44ee8a2513962df401a81c101d603dc07a88bd1182317c6328b9b029a22fc337866d119e23540c2807b0d4d070631e87ed138e1fdc4fe869b0fd6289466485090382017403f815702b606d43cd81210cbe144463688bf0cde233a636c9dd066e0d4c50b820304162f4c33f879f0a81) (ReplayFast.packedGroup 6 0x27a26b0c6750c9933761228241139d0da609483f11ac2132c319862f06d233742c74d618f261e3c394876506d218c42c74d5f8c66132a6aec65f14a615526adc12907e2302a6acc11f09ad355e07780f50cfd353e19a89cb13fa1ca46a783a098e7166c2ca823f0bea31cc5524d55821a12e26a9c5c30ce619326a8c5bd0c95353e1b2826b069d35362d1864a9a9719c45204d49835a059a6a3c6a50d1619fc22d80ed06a1127e24f853d0bf60fc46564d458b8e2aea6a1c5ff0bf22912583c47f160d35062d8859c9a7f0b941cc4d3d89d62a3a69dc1ff19d5287e5938a1f0b2134e606d812e9a6f0fc420544038f5e100c2554d3581d612ea699c47f0aad349e3d987ab1396349c1d44d318cc228d46874d2f847e0bf44f04ce789b2339c6704d2d8c261972695c01f02b534a6391880515e9349e37a86c502b60d2c13d4a3b9476155a503c377023e281c3304d2584b60dda68acd150aed348e1cc83749a3f17bc68f4ccb8bfe0bcc66586609a4312642634d1f844632ca68ec62f0b1512f625e84bb0a520fa2640c4851901346e2da8577089e1836316862305b21832643c5c1190d34665008a029a2f166c0fb82629a2b00fc1f34691866a03dc3488c7e9a2716c432349df874e277c4144d1194760e9a687c47f0c312e8e27b8ba29a1b16ec3234d0b81f2273a431c53710c5327e20085070c911efe2c587bf100a2c7a549cd0b193e305c0e28a930765342e0ea8325077134263bb871a99a7168c6694d0789e619125e8c66717a1341637d89328a8b15840ce85449a071a7c3894d018b6a33fe333864699fb199c5b84cfb8b7615da67cc21d06b533de0dc830300c6056c67ac6c50e860e9a3e2c3f10f8933ce2f08b370aed33c659e8cef93be0e9a3e1c7770f8533b6292865899d70c0c4994ce989c6134c26c8ce7834e150a55ec5b9157933960d983a299c71dcc3a24ce189c6134a194cbd319a2316218bc329062d1dbe1f987570edd1ab62c6858b048e1ab41f94cdf84922cf42c88cdd8eca1c92591cc1706e60dd41308b22824f049c09189ce99b70cfc1a0867e8f8b1f14318862f167a334426347c58492163c3e287c30e521ddc59e8633098d185632d8a350c29335e36287aa99ab0f242bb42e38966276c1e58a4484c7166c2ca82e304c5334e27386448ba30df41bf85d102ea1b543ba4a698b7629a2668c7770e4d332e51a8618998f08b4118821d198b2bb43db4cb7822a1f72653c10306c1291e30d8617090a11ec5234a0d867a2bd45068bd2993f305c1da4c9d918a16bc4694c7b86b60d74115821918f5326e19e8b3d192328345934c8d8bea188a641c70f0c7927de19089f698df12742574c698e1e197a633c18b032615525f9cbf30745315e08a81030fe1310e1a2849d0d6930ae16882cd04e52fce0c4837e96ab0cf45aa4ac3867a04941b34a738c5e163a3e4cb1914891dfe0b9817e8e1b2fcc1d846038c061972385c5f90cb91b661d8877f0621142608181150fcd10be23284690aa1103e1e083bd09550bfe59d881c856711942358614854716942bc407b999210c4522402392ba24a44218a448007008c002800300f6225c32c85e7057901ee320800311361fac5128b190fe61dcc4418811111219642ec82bd086e2edc2f8887b0cbe197429885f90ace224429a80810a160bfc4f84003911a215c44586410fee272c4fe80030cda19ac440889102a606e443e83a713ae0ba41c4887b054617a408181150f3a1ee2001c857112e01ec440866f1136224400180eb01ee0d7443e40038c821fac512850b16321fcc3b987f50f5e1fb44e387f713fa1a6c44188111112276c159887d17360e2c0018485036e056c2ac80bb0a3a27c430c85f9061310bc3e485de800719043f689c713b61fac512850b16321fcc3b987f70d36277435286930e1a0c2420787950bf2186432d847f0a9a000a159c35d06b6040c08a87b9043a224a001cb190d161bac0ad815500ca30ac001833d06ca0a66593825080f7225c42b86410fee27f438589cb1022054c43e850901d603bc07a82a3030a0d8443d807b03fe0bf41c48a7315860acc0da829905360522284c39d112e19043f689c70fee1a6c4e587eb144a2044444863711362c6428486790cbe151c2168b150db130ae34580650d7600040108a8702652fce4fb8c1681cb0ee407283b496b7015c5ad4be1836a1a2a585c27b03ce09e2284c7f70d361fac512850894e706bc1d34a0f941e165a4eac33d06fd22161298278904b03bc4e1479785a21a2a002c023000a21ac3cb88250cb121e632081b913a91e5e43c88cb0c761fdc4e5879712f22c2c3368901070e27a23cbc8cb0c761fdc4fe8b45115a1fd43b389cb066e1e5c50c89010cde25cc01a8a7306a607fc4ba88850af929ce0758b8a94330c0c1c383a08f2f18ec3fb89fd168a1e5c4564879868e209401a887912f22c2c33689010c8206e43fb89cb0ee20e9c45682e916ae08ac50c4879806a25f44a8891d106e21e445682f90f4a240433789730c8225d43f587f70fea289437d87671632142c442857d0aee07fc118821d04e609ec49987f100ae01744a080d90d161694342824312ed22161e483d717c2250243ccca912e920964ba85ed00691e963a487708f2f17c401ac9531049001601a80050cb217742f688708bbb21a40078878800b)) (q (ReplayFast.packedGroup 6 0x256c4b78e5f1192398648b883108c60cdc2858b1d17e20e1c1bf802507420e8c06e8da49cbf25bc4ad846f08e22bd44ab8dd91cc20d6a72ec96b0c721fdc4b383231156272c4af85b90ee2222a72dc24906d50c8e1c1896708da11cc47f832311160c9c72d4e0f8442383a191c96b064639664728a6d047e09244b18e5588de11cc2cf4a6d8c761fac4ee8797867a0d92191c8ff12ce1e5c336895714da232431f87f713fa0e0c4b3846d08e618a41918b45115529b64b38383179a254c4f58a6d0cda35f23cbc8ff1caa21a472b895b0706259c237846d08e211cc6ec8e591cbe23243cb8e5d1155398610c822b0f611e5e31f87f713d61bec34d886900fe254c434838312ce245c418846308da11cc33686290c7e25bc32c835b06ba0ba43f587ed0a3207fc01d8bb516b628944e387b11c260794285865d0d0a1e5a72fce5912a623fc1c189671cbe22ac103866d1afa1c5272fc8ff0706259c23684731cbb0c8c72dc66d0c51396647f846f08e2134c26e84e1023e24fc031838312ce11b4239866d0c5218fc17483230fee22ac37d8b4d04f603ac103835d1191395e23684711c8939564b386410fee27f4336896708da0e0c2398629064622ac5798b451191394e08f84dc9ca308fc5da4c3383be30ca727c9fd16392a5623780a708da13dc20b8a9507b601d2726c0731529392e23784730b2939261bb80e30f61391e29780189c8b19bc0ec8e438a4e159a720c217042617ca6fac9951bea262a6cbc2170b7a365a71fc4fd09ce0fea3f7c7ef0c2d38f64ba80f710e12ce60d683a6949b293459c4e3b82160d6271cc6db037d38de12f837293f727ec0aa4e3593ba28944148e33980e197a718c2d90c1538be20780f10cfd38b607b88769c570fdc70d4e29956a23ba713c8d5060621f2712c8910606263a711c905121623ec48787bf121138862f880189c332244443888f1c32225270fc8d5164e234a657ccaf11d53876277850307f5386e0308bea9c33225c3df889a9c2f13dc4d74e1581ee12b2709c0ef0ed5184630885ff0ab215440db8080958f190456389329c231c3c57a4cab99562bd2661c66d1c16330a707c08b058938360db805d02b130ae0ff8c2a9c1714bc6284e098d521af40994e0792f236f45774dc58b822aea68dc20b04061a1261bcc37037d31e604781809897201432f4b59847e2d62604c06f02cd178e2f18d1a8edf0efc3b745eb878217aa3e4c431181112c65be87c885670acc62542e389620b8a216c4690859291e3578a46923711a463c43eb92360faa6a1c46b1a8532062328c8099bb012466e4127808e049a61dc4691875020623480808ff72a543fd4b2d845237123b7c4690edd04fe008813e8d67003448f45eb808e1aca002c2690009052640881488337373c0cd41dd965a077218fc5eb063d1fe600587f880db16fc0364dc78b7e371a1a6c5e3069924ae025892a9aeb17846ba4c578232315a0fac10b03e931860cf8c609c0b19b45664937915624da158c96b0561366e0288d9a8fd3014c3f443ff80a60ffa1fec05307f905ee0b9817b070a0a5c1604e0383761a2a700c68f194137fe1c688ba9bfb01a4597829505aa099a6fdc47f080d37e61f8894e8d3b1a74552436984920da26fbc8c50f7e23326fac9470f7e2602194c5370651347611e87bd1a3a132a6e2c5bf07ba01b46e2857e9be7096c6f64da7864a369a6f8c1170fc51dbe29b85350edd2cb62df8b2c9bdf045c08287d097d3045c5f44ded8b4e166a6f5c52f057937a61e484069bcf013c02984d89bcb289432e4de38b7a2ae26f0ca9904ae0c546f080310519290e6e78a4287f7014c1fd4de1814a01dc54c4ddf8a6e34ca6eec52f0cb1376e3348a928f7f17ec3df4dd982821372017c22506be00bc14a4dd7890206ec2ac4dd586ee06941b9462b83521372229c6250c56114c06984909ba701dc5724dd1822a370a6e7c04f00a20dda6cbc28d1b2e0cc2539ca730995373655c890080db01b41ee841a9b9717d46ca4d3f84b6165c1b98377034a34fa6e4c6050cb9371e03682290529371622984949b8304546e04dc382061f026e0c22506b132de576835b06ba085465b46d795ea0cf436b4dbf8bea16626dec66512f136ee332898e9b73240417e88ac9b6f241c17e88b29b6b19a4332890a9b6719a43ed4db18cd224026d7c7db0ce6006a6d6c50b0d4936ae57282669b5317bc2bf413f982e02cc09f837489630f041de84b09b4f01c414a4da583760df40f482c9139d368e2f08b370af90166079805902b5368612f83769b3f01e40b74d9d82d600bc0b74d9b8b260ff26ccc00b002a08e26cbc28d019a0a42363c6c706e5365612d85b10b2d364e2d8859a9b2319643218b249b1f16c432547bf87e214dc3df862f19593636634863a8d6f065c35b459d8b660fe42ce42dd85ba0b840fe4baf88be2eba6c5c89f040e21fa6c4c3351665361e09a83769b0b11fc2a84d83864a0c5460b80b306f304e41bc4d81827a139426c4d7f8bb235f628c86589af704e40b74d7982e206640b646eb8dd61a2a6bbc073052935d62d085769ae716844f6445d83aa117218fc31f16ad35c61138abc9adf03ac259445d838a02ca048c17f02fa11740484d6d83a20ee26b5c02107a535a627f84f10005359e19a834e9acb138c6a2864b0b620ff46744d639402) (ReplayFast.packedGroup 6 0x256c67f80330b7a257a017c03308de11cc0178288815f16c451c402f805e25bc01983230f7e24fc2e380af1576254a057c32312de20e401787bf127e050c434814511ca126429b80b1015e2c8440487770992047c69141458a6e31645028b20828700cc2e385031c9900be237847112ae00bc27784d2814f199c5ec402f92ae118c4b78323107223fc72f85810bf60514191866712b600cc69e893f08fe21a40dc802f05d2087a017c47108de37640198d3d10d2199c4ad81b919c2254c05381430c8600bc6e987b0805f00cc017888a843f338c1d34145907223940198d3d10d223fc333895b03720c8c307846f016202bc053847109ba134c08f81450c86002c00a807704ce0a4c14882e90662087c4ef88c891171e64464446388c600ca41cc95f1bc600ca231cb9312bd01b6036896b12de1fac5128033064611bc2398b270513258c2d8859480db0a2446483230fee272c03688ff13562e62144c06d11fe0e1c19187eb144a00cc23188e5051225ba231c32300da23fc3fb89cb07420bcc18389fd0fd627746b38463139913161c689a888db06cc6d2406d92de01b43f58a2500660c8c05880af07360a26593896304b639520b2c68d0eb901b603688e50fd627742378471067a059462e886882cb01b4472846d0fd6277444588c91052047c44588c900661fdc4fe87eb144a1fd4191846f08e620e44e680eb17d205941d8828912de1664593896282cb0c8c0198073127e015408f87af0ece11bc23881ad03be05944ad84d508fe34cc26289569073222c4648033071622ac0e8883897d307440b3488b911600ca236c06d0fd62774236488b952229fc3d886e7844a259a236c23f0f2e2392036c6370fd628943de8033064611bc236847112de2d1c37389630bf60dcc225823f0b22257c4458c331bb2134c3d8806d1c8a143c1f18be8986711b423889570a6e39144ad488b8dce258c4b78b1712ae14dc1f8895b127e19bc27f8c328dcf2ee4019420f800e1b9c10740338066222a48bc3f1098d20c627784d488c7009448b883108c60e8c4148aa501b6062c61ec1e7139d158e4fe8b44806700cc4b585631cb12e7e4f98b4496eb320c57a4563806625ac19186410fee1bec5ba89631caa08fc2b188c906b607fc13982f9173322ac654895e8ac72dd44b18e5504be08fc019896b12de19043f58a250fee1bec4fe856311fe11bc2368471168a22ac722895b1732376457a8956973302c415280af02f21ec40458b9903fe00ec139818305d219544f34b99858617bc4af4b75806625ac191896f152b190465187ea93f31afc650402d82fa00b403c49d383a20ec2375c6eb04a5158e4e9803312d60c8c181826908da11c432085170fee06b44e586fb07420e1c46485270ac635a449f8af310d2001467581ff13f1274e019896b06460c0c32087f71396274c1d0838715e623224e9c03312d60c8c181895b13a621a2360c1ad000900ce5cc86c11ca61b047258033173e21a4237847119c2254c5ba87df119100ce4b789571c8639841348a951a4e24fc019895e9597289422540338a8e0c8c307846f014e11b461e80331595349e73085371c8621a45ba88c90d820c8c6938e4a952b398472186c104d20c8c23784730c86395c54a8e49127d395e7308e430a8e395c28c86c104d202bc053866903c6000a693c1b90606018c6938d329cc3394c3604e5796ea232472188690d82199c334895b11fe25bc0dc85370aaa1e9c3d9872b144a272c4fe8e609ca7199c4ad4e4b8cd223fa721c6c11c86190c2818501127e256c4b7832308de11cc724c7bf0b2a258a721c96f0d82199c325895b12be30f61918e4b0b76258c3df893e973f11bc23884ef18792dd613480b112be392c5cc835b19f20d741188b7497330c8c4af8e4b12c625bc64d88e496eb09947244967821e0d62360c6c111922bcc3238e6916ea256c4b388ff10d206e436088c906462e7c49f4b7592ce23fc36088c91732074c4348b75035a0c8c5cfc35b06ba07fc0758b9e973311b42388e4292cf259c4348b9917b2255c72b88e51ca62e645bac93f16ea257a5ccc96710d2395c472895b12de2e6450689569733259c72b86c1119211bc057847115da051426e496792ce2e644ad4e578c92399443489670a06256c72b893e9ccb1b0446486490c8e09a40a583230c1e11bc2398aed06ba0d6c08a87b103ee33e4521859f09d6172a5ccce57173224fa72bcb7f12ae25bc73583229ca70da472f46c188de11c472b84d308de11c472b8ce112a62dfc43480f712de13ac49f806312be392c4b186c11ca6055a360c32319461b0272bc96f0646255c72b895b1cca24fc735c7bf1cbd399673288ff157239a62dd895e9caf399472b88fe9ccf06b40014e6592de397c1c383231cc70c0c64b4ce399c61862725c5a31c95397e4b18e4b0b46257a4b3c50118650c8e4af8967064611cc23683830b6a19943114033882e00cc03a4e5d9aae1a92191c96b06460e0c4b3846d08e6189c311866d0cd6256c47f82e90c520e1c46489d315e621a24e9c63b13a6280a314c74907410c8e4b583231cba11b41c1847312ce19ac31482e90c761fdc4e5846d08e20e9c0d68e429cbb25ac19186390fd627745128e5d1cbe23944ad846f08e225bc57a89571ca6317a730ce6112dd397e31c87f713fa272c3f58a250e56))) (q (q (ReplayFast.packedGroup 6 0x12c605883a9d7b1a2c17783a69d633ac444642a98c7a1fac3fb872b144a272c4fe82a91d7e226a154c2a91d6213945a28ea995ea22ba016cea91d7a00b44be4ebd9d52023475e88cb09ca38463208e1111993af6754808d0c7a1fac5128ebd1d7f22342728af5111d3af6046863d0fee27f44e587eb0e563aa41c38eb1005b04342968e8d005a3ae65a8817e9d63254448e8837066e00cc58e8bf106fe0e841058e7a9d0f00cc58e8bf10742082c74342a9968a22ea104c63d0fee272c154820910f90aa631e87f713fa272c3f5872b1d6221ec19b8b1d06fa0aa41d04eb18c7a1fdc4fe8eb90c7a1fdc4e586a70fda271c4fe87eb144a00cc58e87710a162fc45be865f0376080c40a854b1d613aee0dd854b0416080c758ce2f0d493a4631e87f713fa272c3f5872b070e3ac41d083a31112220c40883371d213ac631e87f713fa3ac475cc20b01f20d5a754c08d0c6e128c282813d1d5203ac07e81091b423ade3e88eb59d5a2daa759c38707122272758c3370c7a1fdc4fe89cb0fd61cac4df834f01e200cc421895d12523abe23683a09d5b0e1c3e84eab83661552754c08d0c6e128c282813d00593a9e1c3887c9d4b35d42f083e7007e1b22016ce8d06ee0dd40b382610732028c0d0802c811b2bcc0464d938a6e1dfe57a8a0516210236046825b0efe364c27284f907f637b44cc4e01944a2bd22d6c25b0b5a166a6c9c25b16821dfc4bd89910a0a16cc3bf89870932269c29b825b0b360fbc655477f84b638746c9408d811a38043bf4ea3947a199474d4ea1944e3a6c4494e019c3a38045138e9b1335380670e8e01144e3a6c4c54a79943229e458e4e019c3a380474fca271d362342700ce1d1c023a72201c499100620244e3877708053a7651389071d37168c5284e0189f6140c74d8189911e223424c8537110e20444418889144e225c23f8ccb066e0e1c57a880b1006202439986b50f5e0df41bf85d71a6615440c481bb1c013a6e27d850306c6052c5138e999d2e250c4c2830308fe28643a08745137a1dcc58e861b03fe176465989809d2f0e1c19b853715ea202c40489cb13fa1ccc3bb86a7006628645f981bb12ca212c4bc86a916221af469c8bf09d2b2bd440589cb13fa1ccc749c03307423a465f88b1d1d1f03c407c846c9d1b058473f4e8b81fa04243e74e8194022bd23bfc77f02ba3a023bfc8d7121a269c4c8808d130e3a2c2968337070e2bd440589cb0e6600cc1bf81ad0efd3a2e46b890d1132269c4c8808d130e213c49a896912f6342e24c8337070e2bd44058803139627f439986b50d4e00cc5f8834f17e607b40dd80f11a15023609e84ef011a3a0607e81091d013a2645c8e85840e3a12743c0f108d93a1658e8a790ee13a0e0c280410a5e0f92046c4ef11ae243444c89a71322213c49a8969027a023406c80e902e6380e19b838706fe1cbc395872d13821cfc401834f0d4e0e8c2858d1b1c050236277813d011a3a066d087e2811b13bc09e8ce1011a39fc0c2408d811a0ac273fc1cf033539f60a080e91626376225ec35f044a12f2734ca9106ba39a41ad4a43802a290a73dc0dd08d939e629485dc9cef02240c24e758bb217bc3cf861a9ce717b400c46eb80921baa738c679151139be2728bee9cdb096c1b84a3984b628e2735c087119139a601d87e29ccb096c51c82929cc3150c26e4e5f81d6059a72cc1db039202ca72bc229042e1f8a72ac4e515b9394e0b58171027601bc0594e4d85e60e82725c0dd01f53926007801700321f02723c5a30b3539160e78e4382ce388608480fd0fc537c618b89ba9aab14b46aa4ad984aa2b62042c229010a01026edc3031a1d07762d381dc92a701a46ce816d12a600ec1454dd38c9616c42e383fc9b7f061404782b09b4b148c6d1c3df096d364611f83ef1b7d360e3b888b89ad303c468d46e18dc21f8a693c1ff1a470ba414647e98b3e1fa42cb4cff820a37c2679c387121d338e1c3890099c314bc1584c938a52304262ec5ed182d316612b80b2986707fc58e4c17801e005c00c87ce9823005c00780190fcd0f8e007823287bf0f8c1ef8be9886a005c00c83c49733005c00c800f0f8d27ee4fd8352967f0d341584a4384be290a25cc11f02b10f6e1ed84b8966f0f7c25f4b2587fa134a591c04f00a20dc2570c3c908190ea617e81b907512aee2948ba0947706e451d83a2805f00bc7234aa1805e3042549c02f1c411c36017870c8d6f00bc35b4a39805e360a4efc02f1b4526a60178dda827f00bc09f496f805e36424b5c02f15251176017845c92c700bc679495f805e2c8a18bc02f062d1e76017879c8db300bc36c40e5805e03924adc02f1925003e017800e802f00bc00b4311805e0c4200cc02f0031255e0178c1692a700bc550493f805e2b8247fc02f1649066e017819a863300bc18c48e5805e2cda0e5c02f039502ce01780b2838f00bc0e3416582ca0fda464c17902f922ae4fe8b90807b12dc01e84ba911719a44844869819e035414948398b62168c44942918a460a4425b47b1875a0dd226dc4e1135d11ce2758aac88e32d0c47d446f83fe32ca231c02b06631494158432387f216bc2cd429187aa0ac2144c3c9170d099e2f78936828b014c5544143933e261c4a68b3f133102c6296897a80db13ac26d4033870e0e8a017c02f12d601b4320402f805e) (ReplayFast.packedGroup 6 0x272c4fe82a9009631a42348537119a0cdc1c38e929afb097469c80731afa0ddc74682551c8535f66be825c98b32c8c62c83709afb01cc1bb82551d1a059c07580fd02123ada69cc02d1a7209726b4c65d1b9218040404d398946141409e8d391a9303ac07e810906ee095475b87e29a73128c28283fd0c55340e6c6899e99571f1c0348167035a3572315c13d1b9e0dd41bb8e8d05c2059c037862b016527be32087f7139602561ae80ff021e1f9c568809484bb2bcc016825d13de243427785031206388c615c759120d27be12e802d13de233c4c98991131a0e1c6158665190a262a63ccd03163930ae4c78e25192d2f7633285e90cb22e3e2978c1093df097401689ef11ae236446984ef0a0637dc5bbc8d516271d6446849ef84ba27bc4d384fb17dd27be12e802d13de226444a84ef0a0613ec4478887111a2a5e29b849907e232aa500ca01006529f64de89c717b927be12e838713de29f4545833715ea202c4e589fd0e6600cc1bf81ad02e62a5c27d8eb0952f298c28280b1021a05fa545c98709f625c253ec9ef04ba0e1c0168a7d0a06295c4b48935109e0cdc74a4a7d89460d8c0a58505151629f40238d9310752a2e74284a31306252445a853715ea3a5c2f484030cca35f253ece8511360cdc2518af509323a5c40588030d6a19944e589fd0e660f0c642803307422fc458e895d1d1d226e457889b164e261433285e90cb214bc60b49ef84ba0e1c01684ef1d1213b41fe813d11362a5c32f489b866e202c4e589fd0e660e845cb834f06fa0ba40cf8a7c8eb31994642474b87420e8c1808c3685530efc1e089210a6e131a12ec25d120a243c31e87f713fa1fac512802d061a04f427683fd0552228473f84dd17422c4c2978c78855322045a288be84bb3b0c154816102ba04e409a804f0e96236444d863d0fee27f45a288bb11922c74045808703fe1eec059825d054207f23a5c2a9027a1d54154813d0e960aa40b0815d0a5a3ae2154c2a91d851c5e05c8c3686570cdc1c380330d4e35a2154c2a911b21c5c44d863d0fee27f45a288bb0c6e2a2c19585048e2f39bc154c2a9005a0d8c0a5875909f219043f5823d151627bc44a887d11122044443888f10f60fc429b8717099927be3fb89cb0fd628944f74a8b8a5a043427c8bff1cfe0614045807902cd27be3b88ea88eb30aa43a5875596ea223a3a5c02d0c7a1fac5128af50c7a1fb44e387f713fa272c3f58a25119a20ec4aa897113062c74285803317e2197c6e48eba8e2f18ec3fb89cb0fd628941c68ce501c21af46728661074618140dd86a88d4717842db857885530ddc016837505c213b41fe862b073108262728eb304120aa446545ad871a2e3a172c2e50fd1094e10e82310fb508ae11587e6812b1dc4458408d8a6e2c42016caf3011a0254482890f005a2ddc1294095811a1a8c4c988cf0c7a1fdc4e587eb144a1cac41f8959005a052c3ac80950e2e0fec2d6898f066e00cc58c8d688e2f096c09e8b891b421f9c1d1810900d23522351c08d005a1a8c46c8b771c211b6e08487d08d47023401686370c7a1fdc4e58387012a1a8c5bb83fb0b5a39c2351c63d0fee272c04a87eb144a096c5bb83fb1bda1a3657a898089030094725409584b601cc2d9829305d20e82016c08d005a2414487809512021394129cb7512050256046802d120a243c31e87eb144a025424088fa812b00b40468905012a243c44088bf094618f43fa87670fee1bec4fe87eb144a208447b88fd0c6e16042008505120e130c19b850b168a26fc1a788a101e203e410185ef1a361a34129875d1c561a2a04ac08d005a2414487863d0fd6289404a890109ca0c3204ac08d005a2414487863d0fd6289404a848189da0c3657a8902812b00b4440809509460234482863d0fea1ebc3b386370a0a23ec09e86a3061a120470d855707de2a5a351c02d120a023448783f78c7a1fac512850a861b00b4482808d110223ec45f890f0c7a1fb447b882111fa241c25186370a0a130c04a89c70fee1bec4fe87eb144a16045a288a10bde094c34586a5013e24ac38b8711061a07fc1a58d1b0afa12744f7430d8c7a1fdc4fe8b45066e1fd43b3835301e203e434283f7176a0c3423f8a8b0952101a1fbc63d0fd61cac0f781f10d3e126c35142539632242c32e8c2b0d9102560468905121e18f43f689c70fd608f42c083630296025420084ed120614dc24c8ec116220fd40c587550eba1d2c35f8d39025e1104543800107a1025625189050c7a1fd43b387f70df618dc2c083630a0a23ec26183f7012a02fc0308e1b1616094c13c43f7920a23ec487863d104223f448384a30c6e141426187f50ece1fac51285810a1606f436d86dd0eae1aa41fb8b190cbe242c2a68de91ae900b6046802d1d87233c1c3863d0fee272c44886a70fd61cac41f895902960cdc0198d6997e61d6e1d080bf186d094e12983f70eb61bba3acc387119d00b6046802d09da1d6470888d88eb300b41c3832b011a18f43fb89fd13961fac39584f91d62023431e87f7139633943f5823d09da10042c08363029635a444785371d822c441fa875901c334e409780e1137d35a6276808d0c7a1fac11e87f713fa272c20085810d4e00cc02581b3037620d4760895512421a2c58e8d6917e13b0629b8d20906b119c41a4ebf944a2bd4490404b808e)) (q (ReplayFast.packedGroup 6 0x264431d88cf120a224441f8959029617da186c29703f9012e025812f921a18f43f58a25061a0074097404b95e6012c25088ba93870e341038acf0b5922ee025897b1132235c427893512d20074685815d130e202c097c13d025d1b3643e881111062224721404b8096042c31d86cd009603ac3f587f7144a27f45f882a88eff17d433046cd827a007431d86cd0fd518ae31588d280972bcc31e804b10fa204444188890e3f1fdc4fe877e809718f457987eb144a1c7c154801d15b6012a154caf51199012e3f5823d08f2012c15487f7144a2df40ae477f97e238ac58e447988f2232a38fc7eb003a04f4366ca25025d18ae423892d12c205722fbc7eb0fee1cac4e5832a8943043400e84a3094114e63b888ae8a672bcc46b419b88f218ea065c13d02da05ac065819a894325ec05884ba88f31fdc4fe89cb0fd61cac6718eb084bb030c2ab415d870e0cdc4e589fd0e663a1a097cc050cbd021668588d6805b14d4366401d805a097400e8993121e2684097898908f202140ae810901fa2a743dd40858a06253c1f884fb12fa128408f816318161e3c36f871f133604e409a885515b21eec1148b2f052a0dbc18b893f134a02141e48dfa89432a7442a8d39150201a43bf87ba88f3007423c8af311b111e600e890f1326269c016825d025e26244d0847912fa13e44a78533021a1282299c9a70c7a1fac11e89a112fa13e44a783f10a661fcc3b987f50ece1ef442a811f026a04e40b184cd0996347429c86330c5e163c11f85f703fe18ac59987bb071a0c7445d45f79342253c1f8885512da24e4429828b05d20c5c4d2847f148e37ec2fb8d37088630bc6b5462b83fe08846ff8b32894318f43f5823d07e214cc3fa87670fee27f44e587bd07e225b449c88530296368402a840908162c745f88439005218ac25080db099518ae2b780fb03ce163a23cc01d121e269c31e87f713fa272c016825d025e0ffc25185051cf611e218ec21305160c3c18e80b288f3243c0398da1027204d423c87bb168e18ac45d838d098a0e844d282e915cd18ae12a821305160c3c1cc4479827201cc42a8b2d133504be27784ed134e0ff431c87f7139618ac09e8d49027a2a7473e87bb14c601a40b381ad07450076097801d04ba00b44c6847909de25fc281894507e2270c55f898f0bf60ddc11f8a210b2111e6277897f0a0625141f884fb12e6210441f8925023e04d409c816318161e3c3c687650ee620144e18d9705d20c5c4c785fb0b1618642b6848308f2372461d844a9b2f2b9414a87e70452262a4e1c5bd13151dfe1bb825713850076097825d005a0074085835f044e140c2778bad1be90076097825d005a00740ae8a9d0efe042407e87c68eff140c3bf8c25821203f43da87bf175a006a3bfc4ef1d15007600e811f025e13ec277802d0efe25dc6c989828eff00740b18139026a013c09784fb0a060974612877f12821efc4bc85c3062e2b9414a87f1045225d23bfc537023e1dfa612c163027204d4027850309de3a3c6cb8b470f9e250c7498c2505293a4e1148980984b0ba418b8c251309365e027836f05260b5c18b80b3063a26046cb8b2f0f9d3a3e2de8980803b04bc28184ef04ba00b400e8909120623ec3df8cab920e36d45c9401d84ba32ac00e4e8992f236f44ec4cab86ee095c0088d39138702cc0bb80e883e737dc46a401d84ba04bc54e84fb09de00b45318e8911a6211c496896112ee260c3e383370932364c29b8af5003a32ac40588030a3a146c39986b506fe0df42eb81f301be270a744c12f04ba2a7427d850309de2a0403487cf0fe22a5c3da4e7f90121ddc7604e6f8f7e006a6facdf5132d298e7568eb3001201a4531830f04421d6e12b828a825f0974097875b1cde04d40ae8e7f06bd39be3ad812f04ba39bc07f810f153a1f9a737c12f04ba39bc3ad4e7f842a08943f34e6f86be089c4c5475b825e24144c8802d131a0974467863d0fd608f4737811f027a04e40b1897f1cfe13e44b98b110a7e241431e87f713961fac512883f12b2052c1c380331b921d6a6e3c3a3074202fc1768c36965b0f740428b2d062e371a73fc97f120a2644467863d0fee27f43f587bd047a21044a283f10996347431785fb0b1e263c11f831718660a2a737c9910c7a1fdc4fe8e6f1cf639fa738c1091ce139fe4c8863d0fee272c73f80731b41070e69c81c29cff264431e87f713fa1fac39585050903128c41f892502960cdc1c38b1d06fe2fc41be81e9090139be31e87f713fa272c27683fd1cde39ee0758bf09ce303f43f34e6f953a39f43f380691b4131a610a82250fe12a2e10a82250f9d04be579812e950339fc0b3462b821618aa097c02d025e2a042988537120604f427683fd09b92a060978d8d1219298e03481091a72059c0e1c1c3016504be6348e6f11ae25ec2728a8b005a267c531894d07e214dc1b1814b15ea0cdc1c3880b10121ccc3bb837f099a14cc06f818f02ea2a040974e6f9ce204f46c684690a6e39ba738cc691ce213b427c8b7512e139c66c6853708d214c401683fd09ba39be4668e4b90762484721c337070e26fc599863d1c5700941c383370fd61fdc39589cb06fe00cc73d83a09bd318f43fb89cb006536860b38d7d835a00ca69cc06f039e059a634cd391afa047c6348d9314ad31a669c84ed0c7a1fac3fb872b047a) (q (ReplayFast.packedGroup 6 0x13946178a810a6e291c6c688d68b5b0f7c25f403980720fa20cdc01d0336241459d850309de25fc70e85ad19832bcc46745ad928a23ac44885ad131a098c4c54b3b833602564828991112218f43fb89cb0fd61cac41f895902960254366c32b119d066e0cd8e1d0a0613bc366888d1d42248a3e2caf310f91b360cd8503003a1b3427788db1c3a1f1453bcaf3117d1f1647d890312023a7453b890884c7168c13146cd8d9a387428184ef15e61f1244dc977144e3a6c4ba47c5913614dc3e28a4795ea31e440547c5918a1f1474f88d292df34a459d489b919a0cd464588af182e0e1c2f8852f113625bc4c146cd89de23a45798a4711cd066e579819b11020efe366889883372bcc00e819b11b622fc104c90d0c7a241c3f589dd184e2424552823f0fee27f45128b45114217bc32e8ba10bea14bc2cb86590b4219e20cdc19b09da08246608970841313b45968969126a213c0428a5683370824465819b12f508261df82090627235c00e899911e60cd464588b9109e24d44b485ef19c20ac40ae802b101619e432e85a11aea1b242fa844f0625322e1c68c8a965f31e43fb479b8fea1ebc5974209803a1e6c31d87f7041231e44624209803a1e6c31d82091a073a4446842098fd628943fb83bf0a0a007463c8cdf0b4235d42f08ea50af2113c32e82090bea0c4e10d831299bf1fcc3b9867911aa11fc73a8cdb8cb2334629787fc98f30e1c6a7479b8c7622f440e88dd11c61c7a1dfc01d077e10042768c790f3533065ba897a98f330bc5ba88d7133e34a4613479b8f36260a617c8f316ea23a21dfc01d029614142618b11185e25ec1df8976985f00745888505098630960a58c050c7a235c4cf8c2713ba1c8c39f8805109e24d432f82b1006610dc0dd8d68980b1fdc18f862a965f375c63386a50d161f7435d800102612c4645e8ae791e62b5e40e88dd11c6390a2d6c33507e2309c66f89dd0bf61cfc4c785ad17ba22c2567c797157f2d6432e40c1818230da53bc3f1184e33447604923910e223c54b889484c7098c2cd800d03ee248a523c8bd103a23744718d0a84bb02fc12e49d59236101a4dcc36506ce04ac66e49b78bea08fc2cc495381163a0a420c17313a91f763f689c7081e1fac4ee867f19b612741b380db09591e6e0a5879b09da295c47483bf111d1e6e4708887077e25322f2c3610b1f08c410e87b8899708c43ee425384a60d82240c64113310efe31e831f8fee1bec3f58a250f7a27741248b3d1cb626e44db858f0682197c023846b0c0a0efc29d81310d721af466d86a906021e6a18ecbb1071221ea18bc2f5176222e2065c13d1b02032c54e8a7685cb00940f380fa803b0074504412f8436288a070c6df0fe50076579801c80972dd44c0401d803a012c0708d8f1aa204bc4c541459aa22342097c04b025e01cc00e804b15ae03846a88a6b1be904be00e8add003a012c0708a8f003a012c0708acf15ae04bc08f8d51130214dc57a8d93101225dc3bb814482db170c18b414596222b9a097c5e507fe05b454e81091d161f1c1e28be518490386025801d025e264446780e10c7621044a98145120a1fdc4e5825b10822afc18f81391ce237c418e898f098a22c20a2c25b108201a40378377026a04e43f380b305ca2d1a070c12f1322233c482863b0fd61fdc39589fd090200740258ad7025e25fc4c6884101c205144c5431f9afa05c2070c01d009604bc4828991119e25cc6c6853f093218ec3fa87670fee272c3f5823d06c6052c4a283f10996047c55f80550816262c18f83a301c2030435d8e38863f233c4828a47071a19e418f88b0957f05b40b780eb035a0e92387c6390e1e112a53bca7702220f1a097c12f003a012c55f8acf12a6096c5968377130e047c6c98add12f52cb67088aa78c761fac5128af5154d254e12d813d14de2e247368a9d12a60f1a56bc0cb01fa2b5a18bc31705252b9e26683f112812b7e08887e29503261c54088cc957f012c567801d157e05144cc88d115b3257442189291c852b5e09e80cb14de2a7408483c6828b01cc2f285bf15b22aa40a2810907fe35e45964acf815202ac1cc8b228bcb04d407e816c828b032c537810901fa051218fc2230b722b7c18f85e500d20f9a55fc01d07fa29bc56e8abf1c22235a55fcaa70a6e340c5538abf16ea253255fcaa707e22dd457a8e7f12f52a9e4c38a8192aa392a0f9c1f311a5298e3df87b48943128445a4a479d66088c56e85ef0cb214bc518c57d1443003c1f349ef963a1c4c4e0872b0e860caa45dc33718f1012e579804a83132b441ad835d007603fc3f3404b83122414467804b003a22ec6a6898a917722443248dbb131a0e1c731418995e606222fbc3890823331c1ad4189809600740c484111a9a241a208c01d0c9219943258aa707fa388c53789028313007456e804b003a192c208887d117616bc2fb818891771924332864b11762b5c70c48bb8c9629bc56b83fc8823007402584111a9a192c2d786490cca0d8c0a588bb1d32234245dc5af003a17de09e8a6f1b360dda208c4110bee211c496896111a625dc68589828bef1924332864b0bee23546608df68bef0e1c7318dbd130a212c49889651a15104632486650c9604f40658a6f01d60ff4208816f035a0e947138a311c3d128645788a70f7e22da025c04b112224144c889ef0096) (ReplayFast.packedGroup 6 0x32dc45e42df91e62b5c46d422b871a1fdc4e58ce50fd628941d083a305da0bec34586a50456152c32f422b8fda271c3fb89fd0e3a03e4717845b040a0d3a04acad306b228cc115404b809602544c5419b8a122bb41158358812b02540258891003a23ac0cd82df1a9a326c4c642df931e36ec520409580960252129cc071b19057639f8a25195d052664086070eda1f5423e868e8097066c56e804a818b0fbc70d404b829229dc02581491102007446d819b0c3a0b7c48180c5121623e448482490bb5031646d89011102094c484815d11f616bc24c80c5047e2a9439387230eee20146678ec0818b16bc062859b0bea0fbc65642df803a066c02581490c3a057447d8323029200740cd804b0c3a057447d888105be236a0aec15d0802220446d825308fe242448385a304c60fbc3718725100e2a945ac86608c3b220446d85310a6e240c0ae8c9b0c3a242461188fa8c3b100444088db193611fc48489070b46098c1f786e30e4a201c30e46e38dbe1dcc2038e7519a918762d188db157e2a922c3cd29105114e64ee823d144a14e2191c90b1b6a2bba16fc25312120c8c11f8b11154905764858db50c3a19120a4c15d003a012c0cd82df0f8a14c429b888f10fe22340a58587106a20e44438c23112e2254648854b037614dc29d8811111220a4552824f049a1a2c0a486bb0dc61e1c4e589fd098a248a41cc587112e210446e872113ba26f439f84c510f6224c41c85ef186615e2420c401164920d643f85310a6e0d1c41a8841111d25be6a1865c91bb21fc420cd591051161e33288f90c8a170459242df82ba1f14025815d003a21fc0cd8587112a23e444a88970cbe202c4e584c510f61ca416f823f15490b7e44988390bde165c2bb82bd1c62182c22c82de906b277439f88408b0f0574446801d10fe0cd402588111112066c0a58835112e17ec330880b100620244e589fd0e521ddc2628829154a093c12688dd036606ec34586bb0dc612744918ec10b0e1ad2491c131000203c41088ab0893b126424e813082932044444868b0d761dac0a4813101f230723b5c0f10ed523761a388419d4e0e8a41ac88d0cca160432285c107fa248c26c865f023e202c39488288f9b043c00d47018bf60c0c1d3821f0e7e121423d8a251ad118d618185fb16920e9a315c6651481176e588879682bb0574025819b0bb618d4405865f15ea14c44b88af311961c044bc8e0711f218ac4bb4701965e286231ac33d13961ca459e897711f225e450c8af31195176e025815d0336176c31a870115e62dda380c5370e022bcc46647018e021d5657988d08e03326c181853119722cb439289dd0e7e1dc41d3854d0e02042c66383588e03234c46285a317c50b7e16f82c08c6b176c29b853b0a6a11a40ae814b066a31e4405865d0e221c043668c5f0f2e2d5459e82410eaa18d41e0849d073e380a3aac5d30c0e15c43e64701870e0cd4645872113ba26f4396873f17e2359c1bf837d0d4e03c410185d50e011c461c383351916286453c8c8f0bf21cfc101820b13ba1cac50b86cd18be0dfc1be80df102d18ae29885811649176e025815d03360cf432f880b0e522cf42ed8c7915e6234c47c88d48bb7197c405872918be047c19e8b3d16aa1b3440487770ece272c1818a19074e06b40d981bb0c56230446385db119a3b044dc8c6b106918ae085816a8bb70c0c46088c711a6176c63a45e587f6098a2edcb3b08fe34c40d981bb199617e43478ca11b0a2bc43d34539954a3b046c8866088df119c23589551d82281433043bf92de20ea129cc270bf61c8c402866082bb012c00e88e7003a2bcc0ae88bc8413176c640415d91c6237440e8e8502ba227c40588ed0bde1d644788b2714f211bc4774137893a1f82025c04b1102066c483890d0c7a1fac512865f003a236c29885371206307c10488bf0216094a042c0c3013e34b4388830a809704dc3aa8137010a012c4c3810b13322bd440589cb06c208b46c1404b809618ec3fb89cb0fd62894085865f0a6e0d841168538826f021455b83bf026e224a18ec1bb05f60e9a09bc8990c7a1fac395810b0bca042c09b80e9063a21021dfcab7077e02143158998951b2a3401f841c8c57042c0cd862b0a622ec445c8771165f1cfc4ee8b2d9ab2317a588c7231895284612487968d43087411887e28c57042c5d888b914221dc223cc9dd144a38cc62f43bf956e066c31d87eb13ba36346038c5e8627087411887c6810b0c4c3aa8313077e25a449a884f12f602144c343bf86262cb218fc7eb144a2bd44c14313877e2adc18989990c7a11e455b8d0306270c7c4bd84c30626309218fc63d063e2cbc465431f8296130c31e831f0fee007435086a30c551a86261863d0fd628944ee8c2f1622301429785ed0cb219e432e85a10bea1a843cb4c2f965e2312588c63d098630147528b2f19bd02f605e8558956f007443f8c2f16211a8e1fc85a5156e345c3514c2f803a23cc31d87f7139623b40858bb10ee2227a588c01d16212cee1818d111a65291e4c78dbb190916362b6858c8d9b011c024836a8337291c4828891033613ec4c886410fee272c3f5872b107e25640a58bcd0d9912462bb844f09210ace23f82b2948f066c27d8a4709ca2a064818b751219132e10e84ca948f066c27284fb179a291c3aac7551131291e00e819b09f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36ac4344145828a012c0038d51120d08ae0a2804b000e13bc2818e1d12062eb41258e228083042417d81610081073e2278495039e05ba0ddc3350986052c1ca824e828b2bcc16f804b000e08ac0a282df02960cd40dd82df066a001c025801d0296130c3258395070e093e30e87130e7e2fc401983a101d606b4174817102d60134141811f1ca620a439087230e5a20141be865d052e3122115c4ef0a06387411588cd118a2bd440487771d820fc4469824b8b6223fa115c4ef02960cd40ddc3bf037614dc24c858715ea11bc36b812b10160f0c4e589fd0e662fc407c853883770e1c19a83bf12aa248430e87130e7e2fc458e803319ca0e8407c80f1037611b4397872d0e46200c414824b154904b61f5857e8083042402040078096001c480897b08fa254448e88371c86232a003c04b000e116c00382df121a18f43f58a2515ea012c09681b386962282096c1b31205001e57980068127289457a861c800f0b7c003809311ae2dd419e88cd0c761fac4ee825306cd030e042865c81270b7c02580c30126261c2c3812b025a08ac29b884f126a25a414789dd047a28941278aa51d8219842c4899f0b4e266230ec387066a27743958a2510520dfc1cfc50b0cbe037c28a839e8127030c16f80070096052c049822b845622e22edc53b1d5514e61c380331d5e2c7217dc0690442254a042c3a70ab20b34042409393320e3426180930a3238d4489871301f607fc6b34093871a213c49a8969066a04dc049873f19ca0a3a049c335071a04dc427896913ba28944148aa505f61d043a38a7d0f5e03e404942fb8742339417d82ed18aa04c2049c23f109e24d44b48c670126092c1268dd7028504de07881368497024c098824b18a9030e55382df0c761fac0038e34804f06ec1d380c30ab1001e0258007004e232c23eca9114fe1fc46348966804f001c025802708b722fc5488a7f0dce1f6a013c02700962b04003802700962344217c5ef0446334407d4027800e012c013834116ea0f96466810b15da2a2c1ac402785be001c02584ed004e0d0657488d6842335c44cc40278eaa130c025814b04220f94013851901f60cfe1ad8cba804f18ec3f58a2516fa277436687f50f5e1fb44e3840f18ce116c21783650c660cfc1a084ab095a009c049445b8fea1ebc3fb89cb0376375c1d382fb114d10be5be845b095a10bc24e445b96fa036c098842f8d7a1aa4168865c87cb18ec3f58a2516fa277436687f713961cac261814b044e299c44e833d07120e841be8d8d13ae0bb414d854b0f35084631d81c38fd6277462f4007800e240441b891d12a2390c4bd4041844201a404580410012070c4a94007800e0844025834b8696241a04cc0f118dd024e343867f0d7a04c404c80931b590d2e2f7822301f60a662978ba08423001c025822b154e0844003804b045708ac4cc41c383860f941878bbe8457088c2f78ce101f5084626182df000e012c0a58ad90c761fac4ee8aa510521fdc4e582a7066a09a42f782230456079c14c89bf19ca03e4078813104221b9435e42998fd6277436687f50f5e1fb44e3834b01f614643b58c67096604c401487dd0d7108ae3f589dd154a20a436687f50f5e1fb44e387f713fa272c512833504d20d4c07c80f101f614642178c6702621ae435e8e2f04961aa40dd83a7010a156207dc5790cb216e433c400785be0cd40a58007120220dc48e897b115a0e3431d89bf0fd61fdc4ee89fd1052359c06d8205041a03ea003c2df0096116c00381b30a0a240c483890d0c7a1fac11e8ec10b7e14dc51289dd154a198429c8589121106ce486863d0fd6277419a88290986243431e87f713fa1fac512882111ee052c1c589bf069e03e407882050d0e1af42858130800f0cd40038505077e01cc0d9863b12d224d452b85370b0e04b4095828f13ba08f4512824f154a3b0433085b304550a3e1c687130e7e27346b383a101f2081417d82ed139d093e29b89dd047a289429c8aa51d821984115c589133d06ce19a83bf071a1fac3fb861d1d7e272c2e2822b098a2592003c4c30296001c4cc838d066a18ec4eb89bf0fd61fdc0d980f901e227744fe86cd1052359c09882050d7224a433f400789860e34134814b049e0a3c49a884f1346131417e873f0e8227844ee8a25137a20a44e68d6701f203c410280070d0e1bbc35e813101320a62147c38d0c76176c3fb86e3051d093e261838d029617842dc824f051e18ec4b4884f10a2267c6ba86c90ffe300c1e281ff01b2359c38989c113ba1d0c4148aa519ca0e8409882fb05963152147c7eb0fee27744e589fd154a0e846b3823f1a4d093e2dc838d0e3a093c6b381ff1579093e42789690b721784261838d02961c4c4e0828f13ba1d0c0348829154a33941d0824f05f61a2c2bc86bb08f91c7631d87eb0fee36244ee89cb03fe2a941d0823f1a451b8e4e585a7098a267230ec7eb0fee27744e589fd154a0e846b3823f05d230a22edc38d066a18ec4eb89bf0fd61fdc0d981bb01e227744e586cd10522a942628131049e259462a428f909e0e3438989c113ba1d0c4148aa519ca0e8411f824f05d20bec345828f0d7608a423ec217026203643f1445b914222e445488151146390a16fc2df0096007422d84ef0a06387447488ed11c2239c7518a9711dd116e6a888ec85bf007402582df0647) (ReplayFast.packedGroup 6 0x1e1c4fe8c7f139a0ce432f88db0cba14ec17d85ff1102082c032424f803e012c3078007004207fc48083490a320ccc440838b1142093c483400d90462e840478bc316ae0b4c1528015001a04740c286b703050cce0ff8269040e241c45085ef174200145e18b5705a60344199434986922414003885f104223dc47e834b11020e2c1af877d0f0227743958a250f56142c58c865d05f6197c2fc88db0a6a320462f8365024215640f381b70e050d7e450888103fe03dc25983c9120e16f46d4434b83fe03dc1038907114217bc65989090696160c259434b99461df200fc04b120a2404003885f0042243431e801f0a3a146407b87ed138e276c3fb869b0fd628944ee860f0cf21964194888115ea2c9c4818909075208fc12d8aa511b50ca610389070bde228200fc0f70fda271c4ed87f50f5e1fdc34d87eb144a208447b88fd183a240c32f865d164e14c429d85ff0bf224240a48559036e0b8c00f88fb02ae047c58240d595ea0bec48188db18620ea2010c04b000e217c4828901004203544408cab1102001c42f890500420d2c389871b13ba28945a587850f5e0d7c46d8335000e217c48280f700420a3c28e89db06520d94481823f0753208447b8b270cbe197409b89090a9617d42ce815b00be23ea1afca2505f50a3e4ed882111ee23f432f865d0a7617fc2fc828f190223ec2ac81b705c50d2e003885f01ee2b8a17dc65d164e17d46ca890881ab012c003885f120a240401080d505cb30ac48540d58096035448041378cba04dc32f428f983a333448140d5800e217c482802101ee0cdc1a987130e3628945a587670a162c645938af500fe24ac484890318c611c2010c0f7104223dc486863d0e2a1fac3fb87ed144a27f434d89c706a62ac431983390676197c57a8b870a76152c5f3815500421612032c07f1a8d012e025800700ca21ac4b981b9051e36f44bc80330e7e289457a865d12e217d44ba85b50bc21eb4311862501aa124216fc7010c690a3e147806512e6001c43581b90096338c019873f144a2c9c32e89770bea0b7c44686ed1b2a239a16fc973037200cc39f8a25164e25dc53c81ff0e710b2e0948586851f001c032886b115a0e344b983a90e861bd439f8a251b7206e40258c9715ea19744b885f50596239c14782690dd90b2e4bb8d951d0a2232147c8e7066a21ac4468207138633ac678894112ee1a8c71e409382a627043a184c480cb024c0258065148e262a032c60f000e024c437804b070e054c38989c1144a1d0c59383a1098a263471288b11a3e262a00fc01f01ee12b4259849b0cba17fc6a1812d07960192049c7df0125075e0eb830a84a7147423d855884430e9c4b7853b146d04de29d8d42812704dc1c3804b000e024c43a86650bd2051432c4093812607fc1108871049f17bc514422183fe215c4388e630bde32cc4394093963a29e43898857144a024c110885c826f0e1c025800710b23a1442b8137175a21d2110cb270cba372c43941458a5e177209bc2fd098a325c39f8873144a2bd432e861d0bea365442e412d803e03dc02e806304061f22025c007009621dc4c887df12f504ae19d81368097001c025886f12e618f43fb89fd02a5012e003863d0fee1fb434d89c7009604ac1c388790c7a001c433871e81f7088c2f780fa82570f041de891d170e2182025c047106e2e7440640418a6a197a00ec0251052036c0254007800e007446c8bcd00810076003801d0082266c27d83df1aa903fe0308cdc815f293459e401d800e02bc4be8cf3134e007447a890f13262b7419a896d1272214c272863d137e26243f587f713ba08f44e589fd105226c46b3812b004a012a057c00703f5012e1d083a3154a02fc1658c3c80832fbc003c007009604b40208007009602bc27d8d5113150106003801d009601040a28a6b1ba6363c1278221119e03fc4c54221803a012c020814514d6363c003898d131e2414475883f12b2052c19a81cf870e2c9c64b880b060e0bcc4e5873307462fcc61b40af800e02bc4c84041800e012c020812d936a233a07fc5bd044e3a8c35981cf0fce03fc1af4041803a001c48281450096140c70e8253116201044c585bd0bde088c09640419c3a140c006804104423a8c0e74253870e262c751898d172636ec17e8c96839f16f46fe4145800e26440038cc1015f001c482801d11d618f43f589dd107e25640a58829154a0e1c31e87f713960e841d182cb017e062c61b4007828a001c025801d04a6240c14784fb015e29ac6e981cf1c450a3e0a2825315010a0e2d3857a84a7395400341f387e2169c4cf4145800e012c00e814504a613ec0578a6b1ba606ec0e781f302260d7c11384bc84a7001c56e8007145e001c025814509ca0f945ba88d6828b001c0a2824b89f62b72115c8f111d21efc47041cf89f601cc2e38be5083e0f5412541bb9ba6339a0a2c14515ba001a0a2c145000e128c272814b070e06ec058810d0b5a26620ddc335077e18f44df87eb0fee277475f89fd154a20a46b380db05c9051600e8ae6800f0514025800705be08ac5358d8f12ee25e423e88cb037625c41ff85870f7e047c4a080730b8e2f940e7841e8377051402580071196240416f801d0c96338c0dd422b8a06250427789711c3a3a243df889a828b08ac0a2424f80e6171c5f2841f089e092e24a80a501aa)) (q (ReplayFast.packedGroup 6 0x19405b8679010a25a449a884f134600ac45c82fd03720e9c39f87410e861d1c51287050d8a1ebc016825301f6146432c85d9026e0e2403e40fb83721d1c3d78253005a1cfc51285db0ab212144b7402b99c200aa042c6790372275c31e82fb0fd61fdc3fa8a2513961ebc01680850a32147432c838918c2145c11088a3110603ec49440858372275c1c4863d0fea1ebc0dc85550a6e15642ed87ed138e103c3fb89cb004e00b41d387eb144a2df432e8613010a0b3475e87570d76061c031891b0ba60cca0c3c63d0fd628945be86a50fda271c207831f084a10e40a483f30695050e5768e68816f065c0a18187042101f615c82b500fa02dc14e829b104a056a0c3c197028601940dc89d70c7a1fac3fb8a2513961a6c1c481b9074e2df417d82690c1e197c32e853b059a075c58a89eb02b5050e03281b9032e001c0a1889913ae18f43f587f7144a272c1d38271030e14c429d8537062e0c7419c8892862f2044444860f07120bbe39a81d684e301940dc8143113218f43fb89cb0d361fac51289d70c1e001c200850f030e14c429d8537111e0e241d388111112197416684d703ae047c58a8158830f363444c40c38bb6030a0a1c0650372050c3d387b30f5628944e58a1d074e18ec17a8187032e001c32f85310a6e0d220c3c0650372050c3d987ab143a18ec3d38a250d360bba0a1c06503720bec0c3873f0e86289436286f5143a18ec18b81430a3a0d7c180827086bf253432f8537130e24d432e8d690bea0d7a0a1c065032e061c39f8a250e861b1450e863b062e06e400385550a6214dc0a182f506930ce44cc4143830e1d0c50e863b02862662138c05d04f5050e03281870e86287431d81b90aaa14dc29885590bb6065c39f89dd144a1b1437a8317126a1d04382802d088e0bec307800706720d2418f807f00ba383407a80ef04e208fc0a18a11048616121a4c43f087a0e2415c431f890e1dec3bc87950c061a4a18bc1b905df001c20080630a1e056408f865f0a6214dc26b8986830f01940dc82fb032e001c1d382e905ea0bbc18083170a32147418f81870a6214dc19c8349100a287431d88b90bd21e743b043498a6e06e417d860f0cba17d44a38349126a261c6b4835f933e16ac62d4349925218f43fb869b0fd61cac3f6865d0372111c29d86a90da61a2c35d86a50a6e00b40408d690ba6310c0ba87d3067a0d0c0998d5702a90ce619c85b7069a27b449b43398a1e229c4a18d731649061e223860f0aae121c3bc8693030e142c002880503c6287405280c70c7622e42f489e6863f001c0328197062e147428c831f0752197c2a4899900c618f43fb87f50d361d9c5c084a908190c7e00384010a1e018c0dc83a70bc20ce432c865f063e001430f80d309210c5e0dc83a706020bbc016844705f6183c2ed85550ab21a2c34986a50a6e11d43ab87790692121c1f98423084a10e418b835f029219741d4c805143a12021afc999069718f43f587ed0f7a271c25984ab1aae18bc5eb431785ea0ba42f0834b0b6e189c2fa865d100620144e38a1d062e12ca1a5c94d114e18f411687ed06c2271c6b7434983720bec1d3830105de1a2c35d84750a6e100403184770a1e0c7c1a4880b100a1a6c3948a1d02b6056431d80f501de04cc49a8c64869324a432e806303720bec18082ef0d161aec29b891b0ba62664199c63d0fee1fb434d86fb1886056c0ac8277026603d449d431f8a6e06e41d3830105ea0ba417d85e106720ccc4c38921115e18f46b48d73063d0ce60dc880b100a1a6c50e815b062f18ec0758316866714c40dc82fb0cba17d431385a107fa135408f815916961fd431d89351ad2267a17dc84f0d321ac20cbc00d00ca065c43e82fb06532eb446888cf11aa21f40dc85bd1456227475982fd0dda325c45e8d3f11a508861d3830704410bee00688cf00ca065c0dc887d11ae275c468842f1d65065e0cb8065001a233c16fcb1311aa09a471381b9118220645018b790e7e231411e82df11a6327452883ef07f23b04466419780ca003446781b911ae18f43fb869b032e03ac5b988c50a2e23543fe834d11a1065e00688cf00ca06e446b863d0fee272c003826905f6146419483a704d20ba417a889d0bd21ff4001808f0306279c0cb80a503c50bee31e87ed138e1fdc4e582690372384c17d83299c4e0e9a17dc60f0fea1ebc0dc85550a6e156423a85db005a1fdc4e587eb144a1cac4ee88c71032280c01382e905ea0bbc75e889d0d521aec2f486d302ea19742fa862705f604cc19e8c8885f71fdc34d81b902b2018c52d88c4851f194c002424f8cca177429781b38bce196206acc9b10e50196032800710e2001c006885b06b608740fa4065801a001c1ae885a8097350c32d4021921a007e31e87f713fa2b8a006c04b0042007c006890b03fe241c57e85b50af1003602580071202217c486863d0fee27f45cd804b1202001c010801f00ca035428c81ff068e081c194800d11410196003885f120a03dc486863d0fda271c3fb869b0fd628944858a7d0966384c1e4865d0cbe14ec03280d591020e2c0d94065904223dc47e807f1a36241c3458d750c0a242200fc00700962414010885f120203dc307801f049e019428c851d0a360ccc440833717361c4c38d89dd144a2d2c06a406581ee208447b88fd14fa1b0c3d48803051e) (ReplayFast.packedGroup 6 0x7641483a3139a00746b341b5836a0c1c1d343498cba197c2ff842c841f1fac3fb8a251396083c32f431d808a1c5a0c3c18501161f8a06ac0d5030e00b4180c6671725061e06a802d0cce0c044ca818713b2265a180c02d0cce344c06a4187805a0c04468838709462574421866701aa2bac5b88bd9128e21c471e8981093e12641f88ca30e261df43c48b0d088200a40c3430181aa0e7456088b31b6e0e2464b406d835e01b20e7c33518fd035601683491a020d2406a802d09460c7443e81cf02960c020e7c4a3063a21f444b88891022199c2a388570a0229540e78894863b29a43338897065a03bc44a8c9705fa0c7443d434981aa224a1a2c0170f8d0356016811501a90cce32c87fd0be23aca08ac4fd1789035606a802d0666045219cc1ad0a4e000a199c14b09460c062938003035a1e6208ac02d0cce0454194875901de235471388d30602325a194c4a3065a3404194432d8cce0c741c485270cb217b449b43298cce03bc29386590bda150400b800f00320c0c64b87c6863b17bc116831f1461045608a802d0cce183c1c18ced1c91045606a802d022a0c740168667132e0ca41c488b3063e3922194c303005a0e8439f89dd144a317c32f811f025214c45fa8980863f14945b2431d8296199c46888ed132a2f6452181ec822b00b433385810b96191a06ac31f01aa045401643178bd209c6293865881df09c452a40d5805a199c25180ef062e0c7406a831f99fa00b206ac87501aa217218eccd30bc90c5e016866716e221c2180c301113a149c39d4301854e3aca077c02d0cce2dc432480ef1c7e21cc74d887085f7063461b42df835e2f8215bcb0b11090ad66598c990b2d0a6e1be81ef04a109c671f8e9a846f168c5078cb284432df451a86ae803b062c00e420f8d4e0e8c0c6874a83db37441ae41cf866e073a0f5cb470dc1075e19886aa833f01bc0b8419b887611120cbc5b914e1061e2fd8b271016202440387330eee1d94605858b0c6215bc06f837e82eb03f436d4137843a08c400d41338932245a07dc6c71a8103be01680ef022a21d2077c02d0cce2f644368bc509fa21941f8849910ae219c430880d060617ec65187d702660ddc503811f0a7e03bc60582470f1e1d9407d41338bf60fc411f8a1e822b19c4642887081f70fc42fd849f0c32185c2c5843d090615b452240ef8bf60fc460587c30b2102f6113858e80db06d435240579cce0e9a017c9dd144a2b3a016c027073a128c0068057119d009e1ce84a3001a001c013805710b6206446080bd11ae03ec31e87f713961fac0dc806d005a03bc07a802f041e12940f581ed0d3d03ee1ce80070946003402b885b017a235c31e87f7139606e401381ff04d20e9c03682e91c4e22742f480c396ae1ff205ec39d000e128c006805710b602f4194887c817b015c1ce84a3001a001c16f885a810b04841cb402d8c7a1fdc3f689cb138e01b4218802c80db06e44f482ad074d00b60dc87f50f5e00b43fb89cb074e1a6c3f58a2502b62c54017851d0442197c29d811480cb21941f7840a80af2e94013c39d0946009a023c0471c1100be6ae84690fd61fdc3fa8a2513961ebc0614027804e065c03d8027032e0194003806d005e015a03ec0631289015e475889105ea015c0d6807c80af0e9c3a186f504f6017402b873f13ba24944ac8c64805f0d741ad850903ee37541b98399014a078c017800280db01b4458407d971e000a03dca910a120d72036cad10335009e03e8065032e009c0dc838907461cfc3a087430e8e1cac51289c70d8a1ebc5be850b15ea00b4036836306ba0d6c0758155023e0adc1bb837f070207dc3198345053a0a6c25689f9026501b60dc838907461d1c3d7802d0e861b14358873f144a197457a850b16fa1cac4ee806d00f60cf462f879706fa0dfc168829d13d604840ba815b0da61b5435480bd010a017c6508883124234f4488407b91e232fc09b406d83720e241d187470f5e00b43a186c50e7e289432e850b16fa1d044e38b1904a627ac03d80850dda32dc43f402780fa01940cb802700da0d740758085046e2b045d688b6816f040c05b4085837201fc1808cf480db06e418383a70e7e1d0c51286c515ea2c9c32f853113d6056c0aa807f00be047c0eb8887112a01b4447402780ca065c03e80270a36147428c808504e20ad40c380fa822b2df417740fb8372001c0018103022a03ec39f8743144a1b14358819f01a2078c056837b065a199456640fb81f627a20cfc2fb033e19643ce866500350bee32e85f50cbe228c45b8ea91ad2199445a8c870b52114a07dc35b0bee318432c80fb0cca31ea15ac35d032d09c6138873f0e821d0c51289c70d8a2df4285865d163201ee2fc807a84e306e44f483a7060609c214dc103022a0eea138c18717f102de08a801a810b27ac0cb4027837202144f580bd162a02dc01340bd8e861d1c36287af017a056a11bc87b112e19942f482119bd61962042c1870109075e1ae8a911b822bb41e38c7d0f9e13ac26a418786ba2a441ad8ac100763312042c1b9010a0e9c4f48bf90bee0c0c630835d06b600ec07d82191b8503ee11b88b7005e03ea042cd5d0a761d1c3d789eb010904de4788e0b01f7199432c40b799ae056a042c559005a1cfc3a08743144a271c36286b116fa056c2598689077a101409b831e80fb))) (q (q (ReplayFast.packedGroup 6 0x16c07f40c1829a030207dc501000d030604f80c1030e215c06a886b151e192c6c78bc510ca170c439886f0376063443a40c1830e215c42d80d510d6138c27b83fb01f6217443885bd018221d433285dd18e6178a060c0d510d603ec42e84f310de13dc27183fb018221cc1f58ded1a5e216207dc4f709c60fec279886f175a21d4060887304b603ea0c3c85b030e03544358e7910e20e1c06a886b0c5621d418181c710de398c4398a5514321d143b987430dea06d42fa8651046d06d668781b4838f0e1c333864510e2352c2d188751cc621ca0dace1710c9061e42d80d510d613cc271886f10da2bd440589cb1432093c43a409f813e0e740da81c712f6044c0c341c7829a06d604f8bcd10d506363df886c830f28b4003414d873a050e67e80068183138c27b886d0f7e219204fc0d5005a024e02b81d71345022e19e89dd0e5628943cb837d0cba0b442ea829b0c0e1bc43ea40578092015c07b808b00ae0354024884f12d2054c3cc838701260cdc38981af0e5628941be837f1632197432f851500da17e43674057813e01240a5860f0946030431e802d152a1fac3fb88d313ba28944e5865d0bea022c29380570286053462f83e51179050e251860f0092052c04f80c10c7a1fdc4e5802d0a4e015c54a88d307463acc1f588d080af389c02b40c1813e035446b409f80ca27ac045c0490c7a1fdc34d8cc9009218f43fb89cb036a1fac51287ed138e1a6c01685470691019606a806502862262032c0490296128c18180650c7a00b404587f680cb00b403280490606052c25180d511e6326c4cf809f130e149c00281ad074e1cfc3a189dd144a1b1437a87970cba08fc0c3409f80ca035447980490606052c25181290a4e001462f81ad19dd0196024814b094600b404f80650a2d027e01680d500920c0c0a584a310a2027c0608527000a06b40e383a704c21cfc3a18a250d8a1bd432e81878bea061c4a68b73138a24ca0c3c3f90b3d0306428802d00920c0c0a584a30a4e00140d681c7074e098439f8a250cba17d44cc859f0732165a04fc02d01aa0124181814b0946267c593880b0117272c1d380658a4e1b02024c18700921cfc3a087430e5628944de8a1d0c7a035443b889915d2235c1c3835e8093061c06a802d0a8e012404f863b00ca1fac4ee8335144a2df43668a17070e0d2a032c60f030e03540168547013e0124032808b15e618ec3f58a2513ba1e5c62f865f0cba387c11f811f0a6217d461f87e88093022c06a802d0a8e01240c3809f103a238c31e87eb144a2c6432f82fb070e0c8a045c0d5005a151c0248187013e01940e98527073a0e5443f8bbd067a26ac43d8813102222244ee872b144a1e5c58c865f0cba08fc17d85f51d4e042c0c2817f15a62ffc04581730f720e146538177052e0aea04fc2f3070e00cc1d08e4d017e0ada032c04910ba0cf406a8877030e00b42a388570c761fac3f687f50fe6277451287670ee61e5c62f8b19164e08fc6108873013e0c1c03283a6813f2894433880d013e1aa437786bd164e127412881f10d690196433880d01820c7430c85f50b2e167c2d98064830f00b42a384a30606063464d81870c761fac3fb87f50fe62774512838113961bec3b387730d9a2df41d381ad1782030418e861b04f607fc1958e3b143207fc2ec88d311a20a8c2be8ae111890cae2938004830f06341ce8049072a0354016887710a20cf40e9852706561cfc4ee872b144a1e5c32e823f0bea1014085818502fe05cc1bf838507120a5c45c8bff15a6061c653817705770aec17380b28657183c4d68a1911ae042c6df418d86060124016854701aa23cc40e88e310ba18f43f587f70e5628944e586fb0cbe2c6419583a7031a22f418e810b0e99061e710818685370cf414d8796880b035438888d6879f0f3c2594381944a2c621a0ca250323064432f42f391320d0443b40498702012439f87410e861cac51289bd143a0bcc1c38a1d0c7a0d7e1af80d5109e24d419b8bf1163a197c1be837f01f207a420242f381aa18f4299404980920e1c06a802d0a8e01241d0830705e60adc1d181ad0c761fac3fb872b13fa149c19b8bf1189a0dfa212cb7d102a107a15bc3a3109e25a415b40498702012406a8af311ae183c31d87eb144a197470f85f504b62d043f4441f85f6197a024c41f0e9200b42a38049070e0e841d18b97060e0bcc4448811056f30dc17d83370cbe313c5f94049870210941d083a715e63a9c3b8802d0702109420f83630a8e18ec3f587f70fe6289437d877316fa01245938b190cba2f042fc80c1063a186c15b86e90f22177c21b87fc884b183c5798e26883f0e04016854701aa2264427893512d22bcc46b8387143227bc19b873f0e82080c105872b144a26f41bf865f06be10160c88b0287d7169c54143e584b6286c4684381805a151c06a84a310ee149c31e8867101a1fac3fb8a2513962c6432f83e505f60e1c1c4838085f70e8c1d080bf05f50f9642b800306062ce21e1c66d12c504b62fc8610808b0114096414988d605221e0cb230db1030623280c0877f19ac18b41bb89c606ea0ebc66b03ad0ef60ed8c0882eb042c0ba43a98a46324a01cc45900710e662d283fa8703216c560885886bf03c419dc33b06a10126022804910220c0c13c43498cbe2c6c1a4434b8fd61fdc4ee89cb13fa) (ReplayFast.packedGroup 6 0x51c1ba408b80b2262a042c39d0265019606a888c80b30454019c02b006624d4427894d00ca235c1c38337010a26440dc89e90e7e1d043a1872b144a26f4362837f06fa142c32f805901de14d41cb81e91639021604980850115024e019806511ae0e744bd8093001903be07680df02a9021629184df1b460212058c3431231022e019802b130e021403288d7070e0bcc4c881d71346015c045897b1172148c2f7846305620f7c6d1808f0aba1182045c08b0066019446b8387010a0fec4c3894d0056131417e8c970e7e267c0958df311e5022e019806511ae2534015889900c61dc417a820713a10196042803300ca2644013897b016204642d64065810a00cc0eb89a300ca25ec291808b117217bc11683610afa029e25a8da2811700cc0eb89a300ca25ec4a6802b07120bf41d087430dea04640da88991a760d82042c999006700cc0778085014e06ea042c15b006600ac042808b175a0fec0c681cb070e05740e38165060e0cdc4758bd313ba1c8c39f8805098a2c9c4588d1f131905961c3897f11d205940dc869d047e37b20aec38707f637cc0b2815d1456061a0b2c97f130632544f4415d898a1cfc3a38a250f5e05740dc8537164234cc4a4415d99462632045c033010a16f407786671a0d02160ad803304d200ac0b281f102ba183c0e381f3070e0cdc4c581b913d21cfc3a189dd0e56289475f86c505fe0dfc657850b0cbe016428a869d0116317c126808483e723344678a0d11790576134818d03960e1c4c581b913d21bb40ae41f187f62eb40c681cb070e262c4f4873f144a2c9c57a865d130617d412d8d408397231446781b90552294c0f941c791c223144a182cb128905965e880ee82b72f34077c0ef00660e7406a88cb03e20942077c03301aa034e6e08aed15221fc2019c03302b6034c06a80ef1119034e0ad803301a603be07784e3039503be2718da481a7056c0698759073a03bc099c0d5063903be1ce866701de0354465816512f1034e0ad8759005600cc0ad80a701a6071c4bc8973060611fc09981b9043e0fbc2fd8e9b12ed071e02b835d19f202da0adc89302b608dc019825109c623e40e34237805600cc0ad8997046e251c2718adb01d633dc4c54237932e015c4ba415b814e00ca069c94100ae252a019c02b00661d6406980d5111a0aec44881b902b5034e11b82b50eb2063406988c5128625147408a18831b23544c2898f070e0bca069c24f070e28640698e630e7e1d0c3a28a250dea1dcc57a818d13190ad611b8d01056a0aee2798da4856b03541fd839d11960a6c74d816599c6059211bc75905762f3411b82b4857734041948bd107f60a6c74d832d02cb398c4bb415b911e224429b888707f6225c70c8d330b4616543d38a250efd034e1818063124220ec4bf81b908fe04cc5d48cf71756087c01480ed040617ec0b240338056251c15d80d501a600cc447888d1d4e056c44882f39ac62bd20adc66509e6148c18082bc8067034c15d815b006606e44678bdd1d0a22c2019c8d100661cfc51282f313010c7600688ca860312242a2852082b7018c06986650c1e0aec06a897509e6148c0ad81ad0aca14c432f880b13961dc466c415b8a4619940ad803306660e8a069c2bb01a6265c180888f11223a9c183c47f0a6e28ea180c981049e286439f8a2505e72bd44c540d38576035433380d310fa22342798523060206b42b285310cbe202c4fe82f317e10c0627983a505e703ac51f40d38576018c12889970a4613cc333830301a606b42b285310cbe202c4e58a1906660e8216ccd1915e90aee5e6825082b7148c27987430d8a34d40ad40d38a4613cc33383a70e7e1d0c51286c50cbe056c29880eb0aca1584260844f01a6124a15bc0d512e508de14d80d5111a25c411b8972856b03544a0429b81aa25e2128c0d512e9093e46688cf046f14dc0dc8b3a83e723346ef88ce83e30c0400641cb9a9a071e1fe8ce8830f1284458412b830e07cc0c3812b07e2267a0daca331cd1065e01c84be830f04a40c3418d8606168c0318ceb04f207fc11f82b4830f277411e8d5f17a504ce1818c63174e280a095c12913ba37944db836a8183040456f402b818221dc015839d000e13d456e411182220f6a04fc03f078900ae04f80c111ae0e7443b800712f6015c4d181870cd604ac0ff8abd1132081c01588b8825703040c3897b00ae268c04f88d7073a21dc003866b0bc2214458e8713144a04ac27f85b7091618b431182d90bea072c5098568825703040c3897b00ae268c1ce8877000e19ac2f0812b0b722af40cb8c0307ce122431686230c1a09f40c681331bd904ae060809f11ae21dc1ce800712f6015c4d18b1d0e2627740c3866b0bc2226409588f3184e267c2d08ea50d9212243118d17031a04ce27483fa8257030404f88d710ee0e74003897b00ae268c1c38b1d0e261cac0c3854712d224d40da863102560ac421b837f06fa144c2eb8444825725343898a2512f6071c317871b0f0a1c4c11e8969109e04ac25583c907960f346ba899f026614f42b741b58182027c46b8877073a001c4bd805713462c743898a25030e06d40e3c98709d204f433585e114de135c1fe85310b423a943318489191906d6060897b0932030404f88bb11ad063633588510c12072c198856a830f03044cc414d8bde03fe1ef857c80b7)) (q (ReplayFast.packedGroup 6 0x22d43348117020a072c3e342f385de267c17982b911a60cdc075830106a21c4c38d872b144a2d2c3b3887313060ae446983370a8e21244d081d70a160c1c6b28894860f260c0da82d9133a01fc4958c6312920f545cc430185de09c44848aaf133d0bce15c88d3066e03ac1a88713144a2bd450442cb8cd20b2a177c2b911a60cdc07589bf071622d408b81050f8e26541ef812e85db14bc5cc415d82ba0a541148c1b0f8d057612a815c85b3265416c89090bc219b46ee8b9885c314b42f0866d0cb10b6613882b911a6258449688471c85036e06d8c52859f242401689a0859b0be45ad42cb8cb217b45cc42c1863e2e6215fc52517310aee28185ca857326541ad8aed06250ade1dc83b507262a8215ac66f13190aa602c89768543005409a8cb485372684015888a852309c4484428d821a0612138c02b13410946111831b109217bc7078b570e1a0afc22e82a10689011e4958249008d093e26f8a3e81db03b419d40cb80e61394065424d840e0be41aa87070571091e6ce8d9e81bb075c012837d06fe19742ea81e901ba205a11cc1d7004a317c3cb837d0cba036c0f38af8846f10d400c800f002e0f1425b421f8a5a084e32c84bf01ae003c1f4420f8bfa091c2c841fb840e09ca0fcc4cf07f503d607a892e83e736d432341e39a12356a006c00d121d071e29b84cc822b04544354033867a1ccc394803306c906460c8837e837f19b44ef41bb97422aec2f684bf004215f2099c667001a26ca010c1bb037e04cc01d81ff038e08d4010823883af0df4167865c804322fc07581d71b6a00820e3c1c703c624340dd88bf01d607fc450863b0fee07c64fe838b06ad078e0998caa83af14b40e5ca930cb104ce0ff80eb037622fc0e58133120e2bdc48685bd1726354425a8c12839704cc0dd88bf15f6071e01d8213020a1f6a099c133037f06ec45f80eb03fe0f7c5d083370a5217b46d185770cb2190c559890c8267183c0dd88bf007603ac0ff8235047236640fc810d066e0d4c4de87ed152614b45d0863b0cb2023c486866705820dec0bc8133030106ee01d81070fb6087448341b589c612da0d7c02b117219a4450418d8c32186c2e78308830f064c4144165867a2f4a0aec2170519031e0c180c702fd056e19a89be80e301c420d406d80da07ea0a9c3370fc104ce06881e2819f146400240bf88ce34844aa40b781ea0f3a036c0b7005618f43f689c70fee27f44e587eb144a1cac016854700ae01b40a98c6d16fa0e841d1865d1032230406780bf059a051c0588e5c80db00ac31e87f70d3601b44f58cc880db02dc015863d0fee272c09983a100ae00b43f58a2504d20e8c05f81af0a8e056c0ae82ed16fa1fb44e3872b00da1d3c0a38165084610ac28f840e82cb02c46ab415d96fa0efc40a82ee82b702fc31e87eb144a1fb44e3884b0cba0b344f58147885a197a099c0b7005618f43fb89cb005a128c0a58339074502de05b802d00ae265c095c5270cd619641c48c60819f033c46a411b8cba197c168842c81df0f3420440b780ae00b4077838711aa02dc44b8389158222da05bc02b005a18f43fb89cb01de015c251814b0a4e00141c481ad18c222dc1d3822d05d20d843ce80b680eb34542bc40598056015c02c854700ea046c03a802b00b204ac31e87eb0fee28944e586a70cd6151c2938acd084904ae03a82f50c5200aa08dc84b12ca083c31e4075823600ac31e805700b2151c03a411b805618f43fb89cb0fd6289402b80590a8e0e845be82ed0236212c20f411b8fee272c1d082e90fd628945be83a3010a01642a385e10cd62f0432e8dc70bea20442dc8624822b015c042805910ea03be2f080d38cd609c2042c08512e9033e33583171139024e1c388d480eb1fac3fb8a25139601d2045ca7f0f9a0d62042c02b00ae01642a38871108625744cb866b0c7a1fac3fb8a2513962bcc4688527159a22cc1c68dc717820e8a03ac65d07420e8c16680bf17820c2c37e81be80cb004400487e480b30e74003802d10d500ce1be823f061900ae018805900ca00cc1ec807511722c3c46b8387005602144c882f30116261a03ac03300ca016403a808b8a5a136a03ac03100ea235c1c6802b0066019402c808513220bcc4c340858a4613c44d74075806201d44c88065006600ac1c482f3130e138458040758062019401984f105210196019803112f6015c4d18b3f00b32664018c0330062351406a8aeb01a60212018c065006200cc03a805900562d0c0498891112a225c0dc808b10fa2804593408b89ee19241ae8a330116046c3dc409380ca00c401980930f5a194c26d409380560164019803100ea262c4cb830314061cfc5128b271329022e3298b53003100c6049805900622244447802b1d4e0bca018c065006600c45d185af01160f64609408b806601946e28997011600ac1818a030e7e2894346403180b200cc0328dc50056024c0a583ff0062033c448888f112a225c590880b13963a9c4f440cf9316265c015830314061cfc5128af5164e260a049c03300ca13dc580403189ee16ec01840758cca321a032c03300ca32e412840658056016415b808500ca03544b88a0d11cd0196032814b06b60d74658809303ee0994513829b01aa0c0c16c8970807b00f425b83d517d100c61ec841d082e033c03a803114e9024e65880ad05c2) (ReplayFast.packedGroup 6 0x4c0278599004e0124416812b00ca0da441e84d9003a21440b08369107a02a4029804f02cb139c730412b90aa007442880a900a601340098009009e004455587e70a861efc418883c80932db44224043803a21440298051008621242d4859a8087007442a802b0b0200443078851002600246d785e31089007600e812b10450076009800900220584024881b0c7a1fdc4fe89cb0fd62774413883300863ab400e412b82ca012440d82a903b205a40098011001204ac3f881610092206c31e87f713fa013402781cf02ce203a0b4c1d90026002400880a9071623243db808f08690596009800900220584024881b0c7a1fdc4fe82a901d62fc44e6882307161edc337852704b904ae009800900220584024881b0c7a1fdc4fe82a902ca04ac0758bf1139a208c1c587b70cde09c20b2c01302c218f43f589dd055213d426f816500c904ae154801302c218f43f589dd1bce20f40e1804d009e05a2024c2a9015602a4050804d009e0124530812b101e13d408981688257058431e87eb13ba04ac0b2c1651079070e0b280648093012441e812b8c7a1fac51282b90395012625182a90026002400881c30fb601b40e5804900b204ac42641c38386203c15481df02c20d8c05580a90cde0e6c1da41c382c218f409481c2855302a431e8a1d100a0aa4009800900221f9c009800900222bd43dd42b98cbe14c4029804f09b90aa6154883c856b02a4154c053009e398214dcde710790a4609281b1169d0a1e2cf884884e314b412ec6590be210d2128c0f7137d093e3ed821f80561eea0e5c013001200443dd41619b9e207a02cc06d00b1012e0db8556804f072c4cf804b004e26340b089090cde2dc20e5c1cb01d6087c15c8b6b11a5072e013898d02c2242433781cb0095087e013898d043e009c4c681610cde24220b0c2b911a60e1c025814b004e26344d0899517320aa429284f51b45012e025889502c226f43f6825c82c3009c4c68161133a093c1df88b4849f0ae45a288d282c30ae4469825d0fee272c4fe8161143224220b0c2b911a60584013898d0cde0b02025c24f1212012c15c88d3004e2634496884704a219ac12e89a1133a1fac3fb872b144a272c4fe8337070e2fc458e84c501b90946128825d0fee27f4138425d84ba2a12138c2b911a62c740ff8abd1329094615c88d304ba267c4ce863d0fd61fdc3958a25139627f42628027131a148c17982b911a624b4423833717e22c7406e8a88849f012c013898d04e2093c29182f2849f09c402582b911a609744cf8873004e2634424825101d60cdc31e87eb13ba093c4c18bd312d623ba128c2b911a609745b5899e809721cc013898d12ee01b4484866f12ee0944439825d0096267a138c0270569097631b8291004e263412e8bd112ed097643982b911a603dc013898d0cce26541288bdb130612640a9851905950946013898d043f0afc17941c180e604f41838aa31cb105865a288b480530ec417483110272059c5ea8370804f0bb4014899f0536009c014899f038225dc0b084f704e22424165821e8383070443980290602267a0b0c029133e0704439816112ee01b45568908838300a44cf81c10a8e0bbc01381cb96de2e620e0c547000d06360e8807309da05c2014c0291329058601384ba82bb088c511412d9cb205845514029804e00a44bb8b37173100a62a382cf0572234c01488950c7a1fdc4fe8027168a22d415c88d30bde19645cc808f030a060c0e883af075a2d444398b5706ea03dc0ff8e2880530ae4469802910e603dc31e87f713fa05744778ab103fe04b40368909071622d418d85ef16ae2e620aec12d005221cc03689090572234c1c58251116904b6014887300970ae4469863d0fee27f45cd40298a8e001c15c88d3004e128c31e87eb13ba18dc2a381d10096059c014811f105223ba025c2d9133a18f43fa876700aa01cc4a4847f081a0f245cc85ed0afa0a1c2bb402980520744424816702e204e42828aa10b7e0572014c849027a0ef454e8aa31cb204fc0b380690f8d009e4d081cb12ee0aec4cf80eb05b2267431c87ed138e276c3f987730fea1ebc3fb89fd0616009c12980290096265205dc0bb16c1012e15382b911a6258449685ef031a2e64174833717222d5a014c1cb0572234c15d899f05b226744bb8639061a009c3fa87af04a6012c07587ed138e1fdc4fe87eb144a2584423847f090a152425984ad0c662c64345875107a200a41a94027838206dc0a581cb12ee0aec4cf82d9133a18e43f689c701d6012c2a584b30a9a06b41868547004e276c3f987730fea1ebc3f58a2506160a9c4b0892d108e001458c8b6113e21864221812c8383072c4bb82bb133e18e43f689c701d6012c2a584b307920c2c439810901fa1f1c097899480970c340e589770576267c07582d9133a18e43f689c713b61fcc3b987f50f5e1fac512830b054e258449688470382012c242825d03190c3615d83f7133d0b8e2fc82e30a3a350a185c2bb133e0ae407588d3116a0c2619b8b5e860f13b460742bb839625dc15d8873060301b448482cb13290bce15c88d30cb22e642f8838b11690aee18082f305b2151c003865917322ae432485ed05750c0618085bd13290c062a38ab9000d0bce2a382ef039625dc439806d11150bbe334800683970bbc4cf82f30572234c1c3838b1212)))) (q (q (q (ReplayFast.packedGroup 6 0x8fc13681fa8507274c1b881390155066e2fa85fb0546066a0fdcb270cba0a8c2fa819b857215f44a2818787de2f2a0a3c34b132218ec3fb89fd168a22c43f58a2516321fd43b387ed138e1cac4ee883f124a326c3cb865d0cbe09042fc818701ce2ac40ff826d131617bc2be82a3079225142068483028d039e19b80f901e2205c581838480bb18ec3fb86fb01ce22c407b8b4d128a01740ff898b0bde0a8a02ec0f70c761fdc34d815700ba055437d87eb144a20fc4ac827305e22f0446140e785f207ea05cc02d120a080450589730696264444880e710de18f43fb89fd033623ac5cd890506962644437863d0fee1a6c3f58a2501ee0a0c0aa815701722f0441f895918ed0a0e1a589910c7a1fb44e387eb144a03dc41f811f15462c641c58c21116204ac18d83b100ca02d40a3419b86962244073886f12e600b4482820114160d8414180f70696264431e87f713fa2ac40e782af03350a0e45883431315066e07b834b132218f43fb89fd156207fc0e787f30ee61fb44e3892512b2262c1a1828311620f24156832b170e12cc30d85f90936066a1b0ca9513210cae15782ad0c2d039e1a58991005a24145058201152a039a0eec3ab06f2072a0c6cc830cb9039e4c8863b0fd627743fb89fd13160d0c16580e7031a077448f81ff042e1f9c1b088eb026a0caa1b0c8b1043f0e2c6c4418d847e096c3cb88ea81cf0d0c45882cb07162414039821f11d60cd41a189cd069e03ac0ff8b09031a059c1418da701ce0f74048402d92e600b44c9435f8272013a1acc0a31cd50d461eb8cfa869718dc4c9802b153e0d264c58c11067317b46ee41f383e616f44cb405f80be2faa0f9c39d03e50cb611e87bd14e50c661da82d5033203440274311821e29fc00d4307864a303215bc4f904b9002600482b6838300240e04029801200a2096c0090259027e004809e82db00240b6424f80120ce211bc0091cb1087e004832c83970024550416980121c320b2c00913510586004896a8257002422e40e580120c1a069c00901c902ce004895a8157002418840a980120f12050c009155101c6004843280cb00244ab4053801224fa028c0090631013e00480b2809b0b3c2bd404987160cdc29689bf01d616b44cb40438a5a153a013c8db198623c200ec009073a00743f280070866010c3f8805700360e0c069401d801210cc013801d0561009e31b821e803b00241ce806d0fe2009c00e806d18ad010e2a384f5075208da013c7d10fb601b43f88eb5001203ac00ec52d1001004e537813d09d23982008c5c5091a01c2004c01d00a2004c0088009004e16f43e0402782ca2ae4028401d8086058400980110012007401387cf00a201243f381cb13ca28343f2402780a2014c02784e309b10076004801300220074013824f0cd20142021c01300120044028812b1b65009e0098009002202843f280430f6a01443e0802716fe1f3c0098009002201243f38051009a16d4032801a809b191c028404380a2010c00485030c9e01342dd83ec8143028405580a914c2002400980110f7201440b081690f9e0d243d681c30f6a09241a587d101ee058419a806300260044004806d0fb60d4417482790de627745524351877206b45b98a4906c90d2e004801300221ee40b487cf00a20d243d687b500c6070c0b08249190a006c05080ab0152298403687db19521edc19782f904f21be45a583b9035a27ac5b941698026002400881690f6a014468683498026002400887c0809b012402880430142014c026864d0832170424a41698986052c0248c9f00a101260288013001200441a484e709e613f428087cf0f6a1f940b487b900921f021a4c051142a0592028c01d10a1009e4228051004d0a862c082a0868b2e34013402f805e009a1a1c3eb004d0a0e141802686773a6c01343399472009a199ca1b004d0cc65dc8026865b3994013432b9a4a009a0eec1dd004d0ca63f48026864738dc013431f8b02387a18ecd73004d0c5e5288026862735d4013430d9a26009a185cd4d004d0c1e4af80268603237c01342a38546009a179c5810ff10bbe562802684c30984013425984b2009a176c593004d097e12f802685b30fe4013425b84b6009a167c5a3004d0b2e2d38026858316c401342bf8b66009a15dc5a5004d09962c082648573167c01342b58b36009a154c58107fd0a6e2c085c8850f16041fe42719376009a131c5a1004d09762c085cc838728f401340658f7e1eea028c01d10a2014c0288e46808721142f680428093100400e885102c20d8c029826906d2098c42440438026002400881c30fce01244098043003a21440b080a100a6013412e883d04e220b42e387fb0a060194506885484e3070c12e883d0092204c009800900221f9c021884d003a2144055805300a2215430587bf1a82212212ec2b5038701244098169803a004c004801102d2093c00e8b2b10a105a600e88510026002400887f102d21404032806d104619d45c9884482d30074428812b104635842de884480930074009800900220124127412b80260024008812a82cb004c00880090fb604ae00e821e8093010c42680ab00a601443058049050e00744288165101e04ac41685bb1089059600e885102c202a4029804f108a16ec4168369107a05940b0836905350126021884d0156182c0b0805300a2) (ReplayFast.packedGroup 6 0x22b45a880eb0306023c01a409b897e03ac571409593920e743fe88cb0a52368c32c864304e219b452c88d504ba17ec26d88cd19062c7a028c05101a500064578001048a011c61680ef114d008e0d6812b02aa047c54d400d801a06f447e400d801a008c138896d012a06e44b4409585061922006c095001a231c04d8a91013a2bb43d1409d812a00344638dc1013706ec444802308ce25a404d896501aa23f43348b7f16ce219c49e8c630ebe28940d980948047257405f809d12ca06ec4b4802312aa02542dd893d0f7e25b205fc1bb12d225b401580be813b06ec04dc96912ba16d40dd89690cca2a241e1802b11f9008e0e48955037a23f4138802310ce025e1518648804723f413880950852109c210809d0136025c110826d127a08044448b930045088647e82710c9106f60dd80d4812b25b42148097013a1084213809b004606f4463809511120b2c113857b068a115c12f40958852025c04e8421084e026c0118221012a23f2110c429012e027421084270136008c0de88c705fa0c744b24095837a231c04a896504420be465488a885fb088418182fd11120d0c454431d86260c7445483df12a20e361c48058808f119c023428d83a20a32068c5c501a10c1e0ed8306822313e408840078cda001a1c0c5470a090dae2a3850e86d3151c28643658a8e141a1b1c5470cf10d862a384968697151c24a43498a8e150a016c567005907860f0802c839b073401641df83be00b2198c4e900590cae2af802c8617123c01642f18aba00b2173c5250059074e0e9802c8583149c01642af8cee00b2156c4f500590a8e280802c851319ac016428389ce00b213cc4f3005907660ec802c84e319bc016403d805a13c401e40078cd6001a12fc019002e003c3d141bd837a07260dd896881c3038431f41bd8c6e097c0de81c884db13f4016425f801a070c4ae4249858207ee55c86470cce001a0dec9690cea23f406ac02b12d902fe55c88fc801b07ec4a8800d111206ec4b4895d017e219c0368de311f902fe0dd896903f6254400688890b7a29940e481bb172625a2006c1bb12d2245404d8097105e11a4235846708ca09244aa80bf09321e4c3c7823d13fa1b7c3b287730f4e035449e820117ee102c2c8800d10ce25741e6824304da18c41a980f1095233f43ac8687005a259436e85531bb606f206ac469049202fc3c589c70f2627f44aa8499037625a406a88fd0cd22b544338e150a322d1445486590bde2572124c1bb12d2092412f81bb08e625a2124c1bb12d211ac2338465127a09c43348b7f10ce03dc031840b0ebe1da43de89fd0d3616440068b730c6206b41a98249040e238c05988a884e306ec4b4825f91fa035606a896c840311a4233846500c6102c3af823d0f7a131c317800c83f706ec0fd802d12da25a4279802b142a23f20fdc1fb0f4e28945be896c83f711a42328551037625a42a381c90a3211a4235846500862a2432c85d90c2907263348006837725b40dccc8316f906ce234844b12d903461938bfa801b119c235858a800f0034003802b14110036006890707be06ea053c179009e03440c04007800e003455d8007001a241c2d680a70375001e0168007037237a2003c02d000e218440688671c85067e19d8e1d0615057e11b825702be2a8a03ec07d04e1062639589dd067a0d941be823f052e0b9a0a3c1db033d01ee37b8356805b01ec01689050056264a016c02d119e01ec4c8866906b62e3c32c8ab90ae6262a03dcb8f00f5014604381c900a102e61248a6c812b098c1e1407b812a241403d8147182101ee5c78c1100f617b44c5407b931600b44678095120a01ec44880b90cb20d6c0ff835d007633e46388e710fce0be4437800501c62b1c3d88945176a23ac1248300828f263c10081b2817300b4467818906b902560a3886f00da25cc0c4814710de01b44b9802d119e02e404a88b0828f02e40a388b0831300b408c88ce828f00b40c488ce817301ec3d2889080f700b403d88ce807b0ea401e402d817200b41a5814707be262a0a3c8b1028e26420cdc06500a5063630582b882fb08dc0b74147875212fc19b838b179d03fe2ff8bfd154902e61a5802d028e241407f80b911220c6c5df8c1081ff0d2c0168147120a02e444882231315032e06582871b0102e64c880b90c761fdc4fe8269068e0ea432c8337182203fc1a980eb0b5a023c0c28183075e07145df8d9902f103fe0ff80ff131505ee0758352828f00b41a58991070e0cdc5e7852d0b5a262a05cc5f1182100b60168348810f034c1d98391046d01f6198806f00c9017603283b6805b25cc1a58991005a2414505866d040202e431d87eb0fee1cac4fe86fb066e2d14458814711d601741a980eb01ee21bc5848029075601945ff80870cae05ec0be405d8696264431d87f713fa2d14458898b0bde07fc0a388eb120a1bec13489f700ca07ec03e805d10de2c244e9802905d202ac7388279027204bc12f805502de15e4209825c80bb07ec1a589910c761fdc4fe8b451162262c2f7820b040607fc0a387ed138e1fac512818d0bf601742be8c210bd60a2203ec14711d60d2c4c8863b0fee27f45a288b1131617bc0ff89f700ca1fd43b3828310de06342fd819b054601f20c6c34b031a26420fdc34b132218ec3fb89fd168a22c44c585ef03fe1fac51287f50ece)) (q (ReplayFast.packedGroup 6 0xc841d783ab1c620a5c16d825d00060ae419b83fb0c7604ec3f582470e5607e40d581730709033600b8019001e02a41c582670af901e64e48079002e006400780a90af615f41c185ef126e2a5431d82cb0fee158c15e40c3860e066a03ccb6b066e01e204dcddd0127060c0c28b510f6101e607585ed0afa0f8422a83d7175e010c00e89c90c6e01e455e8345050e37740c18185025607141388b5103aa0ebc0e8863b06920dac55184d500ee1fac115828b13ba08fc3cb407981d6024c2f685790afa0f8422a83d7175e010c00e89c90c6e19640df827104ba18ec3f587f713ba1cac5128a1713fa0d3c01280790136030c001814b01ca0bfc6c581910472317c0588af501b5030e51289dd075a030c11b80e51b1619742fa8188818703ac31b836b030607145a8834906ea135c6c583fb0f2e08fc15c80ad8bea197204dc0a50256000c05183b1186a2bd404d888f168a22ba04dcb4105da004a03cc3af075638c40018079019a05c40b38381023e134458b82b90d06362a03cc079065e05c40b382d50702134415c4095815a2292049c5ed0af215f41f0845507ae2ebc021801d0c6e06fc32c82c505860c6c0558321075e38c416d825d00f2000c15c83fb066e04ec72f89be80870d6c02180931742220445f85ed175e15f422a863f0fee27f45a288a10cb20b14161800706f60b4c1528015014d024e021801d06b6272402485e10af218ec3f587f70e5628944fe809300b23acc4ef80070c42030a049c8cb106e2474446833719c62c745f88e8501b9012602488cb111a25e43a48a188087024c55e89c9174217b40214093957a00741ad89c9009200d44bc85ed152a0d12024c05900ae024a021c34500432a54485401d93920f7c010857d0bda005c00c800f003a2e84021833e804305341ef81ff04be080429484bf0412041c024802110fa0cdc02188811d4e2cca010c2010a520f7c12f84bf020e00840218def07be097c1008529097e041c0a680210086044c2b986590cda2354251809504e2368c0ff809b0802272409781f7113a0be4563885b09ca0fec46682b90a6e17d46984107843a041c0384021840214a41ef84bf004219043fb89fd139607fc58e82010a520f7c25f8771113a04bc6f74209840214a46d181130ae6190c32c420187be097c089857303fe026c0a689c9002e006415e801d0fb6010c3fe822d145e24dc2ee81f10a5a19620f8c6690cda0ac428881bb85f22b1a089c09b029a0f7c2bb857b037617b41c185ef0caa19440ff82bd126e0be425f81130c8e17745638912813705341ef809b0aee15ec0dd85ed0bc2195412f821d002e368c1e387b5062e13dc100803c81370f7c0f8857d04be082404d87b5002e14a408284be813707c410483df0afa272410e8019025e231429488a7066e0e2c04d84bf11f603ac4df802a84130f7c2be825f029a128c15d85b70b7600f4110821d003214a4104425f8076003c29484be844300f42dd85b705760f7c2be814d094608042948071097e041c104c65906c6010c04a42019392053400b82bd0a220ac439e83bb003a17ec3ed80430ffa08b449b82f90c7a1fac3f98a250ee6112c58c850b0c2e186429a820883e305344e485d90bda0e0c2f78655002e006400782bd126e368c3da82f9057600f427088630f9d06be5d080170032003c00e414d87be27240a685770af62ca42f685e10caa39041138017097e32ec00e8043004105361ef89c9029a15f42f680170032003c00e87db14be010c65d414d8b720b2c2de82270a5a0f7c4e484bf009205340aeca9511a905360ff80eb003d01264e488d700562434021c3df068e05740dd8043009215f40a685ed12260af45cf893680930f7c29684bf021a0d1c0ae81bb0136010c02480eb139207fc2b9865903e2226443b8cff025e06bc1c582f9089a0d5a0f8c1ff003d06ce45587f682bb0f7c0ae80490c1e14b425f80eb036615dc2bd85ed0ca2390449b833717262d7c67f41b387be14b425f815d01d6010c0d9857d0bda097a0d9c105022e03ac10b8cff06121eda024c38307be15dc021852d097e15f401d82e113460414024801b025e22da021c09b00860b3a04dc3df0a5a088425f80eb056e0f7c29684bf01d608842be803b0136253419b81050f6a04bc4df838b114d026e1ef857d03fe14b425f80eb1b46128c4e48347057616fc2db803d09b610540d9809b08c208044d189870bf637740478b1f035e07c44054201868e128c0d983df0401026e04d82b0856f17b42f7825f92260c2449b422187be14b425f86690b76045c08287b51ce61962021c2210cd20f7c4e4852d036a010c3df8c5d0cb108861d482791b45072601a85ed039219a46ee41c9911a00d44bd852f039209747028b9f115907264bd81c9006a17b42db83d7040315f40ff809a839327241a381b3006a21ac0e482010b6e02fa100c5ed04ba001c6ee41c9939216d433485bb16fe25e44a0864912e206f63df82a283670f7c0d981bb8aee15ec2f685ef037300641f141b38a5a06cc2f685e10ca200d42ee8da313ca0ada0d9c9c90cb219a4138866d04ba02fc6d184db09f221b443a887701ab14dc38740bf92f6027654a89788137272405f809d0c761fdc4fe809b111a25e464d88e6817f14bc2968034813b052c32c863b0fee27f404d888d00060cdc5a287b106a6) (ReplayFast.packedGroup 6 0x268c23f85fb0cba202c40387330ee60df458382ab0c31015e00088d70086088c45c838b066e24d400e8229042e01c406c804d01b610dc0ff89c90aee116422a83d7089e196400389a300ae23cc02d887700f20d543898a2515ea018203cc0eb16c5018600689dd0e5628941bf837d0a16197c32e8b270a2a0a742fa83330eea08fc35f813106d9016e46b897b029631fc348836b0e2638d44c340578186378409f81d50f95009e021822303fe007401388cb115a011e19b838b1665009e4e48027008e0b2c2dc815c808f013406d89c90aee0f2422a83d70cb2231433688d508fe18e43f587f5144a1d9c20383ef063e0c5a013c63d009a27240218229042e01c411181ff0fd61fdc4fe804701d603dc013857708b211541eb844f0cb2001c19b805700b62bfc1a7405b81863784095818480af0cdc1a7838b005e2a5445b4027844607fc16585b9004e2a5445b821f11e1011e19b81b30085009e165828106ee04d454a887480470134000887d1132377402181ff003a223419b80230ca618e43fb89fd066e0d4c1a780eb071607445c5887a80472dec42b40018086000457680bc8003003403c80a9019a015c021822d043a08c40ff802311461edc06c8a7f10b2018c31c87eb0fee1fd44ee86fb0ece24cc13b823f1766227c19e80b906ce2b0c5e98263116e0c140008cdc804701e405480cd1392015c02181ff0046009c02380d914fe016c563885d10ea02e4131405b801a06ec31c885d10c21fac3fb833d13ba289437d8bb50cbe0d9c13d819300b5011e10e823103fe0f1c26580b9176a18fc11f87eb0572289405640278152010c10e835d004e018c0fa4027819a009c31c8cbd0fed009e06680a90802015c021821d0462089c0ff802704ba18e43fb86fb04ea08fc5d98373078e0e440c6402385f2011c5648022808f010c10e806304de18fc3f589dd0f2e011c1ae8027062221d2013c04d0cda009c32c404790ba29fc26540278cda01440a2402385ee0bac17c82e90086011c0118a7f026e132c33680868047013401185dd00c221d2011c043043a08c40ff863904ee1fdc11f869b004e01c409b84cb03e20d7406980eb0045009e1ce8bb3004d011e00681ff067a02e431f827704c61fac3fa8137126227743b380d914fe0d9c43a8129024a24ec02380ee819b010c10e87608153015c021822d044e07fc05486a1113222e44a682bb0b6e268c17c80af013223ca057c33d015d02a60218227139202a444382bb0b6e2a5444b40a980860874118804d139202a433685b701571ed46ee80168153087411880a914fe1ed40668136815308b410e8231044e07fc054813712960aec05c809911e102a605487e510ca0aec64d809910b902a632087eb01521b4405580cd952a0aea055c00d0c821fdc37d869b0fd6277441588a711c20be45ad833d06ce1e5c120827b02a2053c34040a986ba2a5415d87b5114e038c17c8e5106ed01e602b8043043a08c4113801d139222344bd87f100f2250415d85b712f2326c473809985e60d7203cc043044e00744468231043a1fc453f886b045a22b401a804d03fe06ec4bc80618cda377202bc043043a01342bb8aed013d01361c189c9008615cc2f085ed002e003c00c83c7062e17ec00e803500ae1f6c2f789370bb2013465d80bd05f2018455c86a080c31fbc31c404d808615cc2f085ed002e003c00c83c7062e27241c185ef0ca20d1c1198b93152a244a021c01d1392010c0158079066e02ac0308099017603742f683830bde005c00c800f019a0af449b80a9040e0be42bd804d0b761ed408385dd16fe19240de8c16820f03dc226835481bb00744e48043005601e403080bb0afa15e432c85bb08aa288205dc6690265026603089c9008600ac00e80351b62293a030c0430562244c2be83d7129a15e422a83c9175e2724015890d015601e419b8061071606fc32c88b91346097413882c5058611fc1d78e31052e0b6c0c082b902e60fbc1c284070dbe1cc2030c0430562244c2be83d7129a15e422a83c9175e10dc03c801d015622644e4802b121a213c49a897b037e19644d1825d04e2018407580f716c621da030c00d0176026419b89db095e1264030875f0ec61cac51287d903222c642e882b280c30cdc03089ff101502ee3be8783144a1b7c57a8060815701e402189c9157a02ac6f189130562268c2538345175e37744a6827108fe17ec19b865d1016201c39987730c322c1c17482c511720e2c5ca40ab9392010c015890d174216f45ae409b94b22e4c46b407986b62724021802b14b232ec66d4043803a0d6c03c87fd197615f41eb88c50af20f245d78043139218e43f587f513ba28943b380ab04c60b2c46a887d013622f43cb865d047e17d415c83ef07f6101c204847908fe018c05d409b918a18e43f58a2510fa1fd43b383c90ffa026c03080db84e2377205dc33110b5018658c850b08fe101c20680611255026e46586390fda271c3fe845507922a1c075809a81570d6c03c89c90c721fac02181bf144a0c7a03cc00d00860e7400e89c90c6e01e40df80cd0bda2ebc2be857907920f5c22a865904e202ac1c58815116e229c23f86390fd61fd43f98a250ece1ebc3b9850b1632101c20680db04ba17ec13480bb0c31036e0068815059621ec0318061125630e46ef40ab8c6e0b14161831b0156))) (q (q (ReplayFast.packedGroup 6 0x1c644ee8b4b0f0a1a5c5088c1d00421ed4470801705ce0bcc4a181411bb203a4013c1a3069100860318b7302ae09dc25680f50316090c2f5400f800201343348cda800f000431b89c90062013402181b9000e29646ee4007808600740008637139200c405d83390371000e000804d06a10006021801d139200040038003043a085c10d800f121a228445f8b9f1101003e75980591196223474288ac800f2724000804303fe00741178231000e00ac759863b00b21fdc72788ca800f008448640038006000402689c9035e003c4868071004e220400e8901008618fc3fb89fd000e010c11688a1005e29fc42f402f809a27240d7830111f618fc3fa87670fee1bec02181ff00c606ec13b890b047e098c18981870569001e48681ff117e08cc19b8b7b000e217a013c001121a010c0ff8026801f0004001890d008607fc0078881004f088c11380219142011c45f400f8002000c486801d120227240d78071009a010c0ff8269001e22fc119833716f6217c4f98007866e0d4c075852f011e19640c2800706c6074a007c001121a27240d7804303fe08b44508269086e18ec3f589dd1422236c150885f001e0d34010400f8c761fac4ee8a1111b61fdc37d8a25050e23ec49982eb05ee23dc410865f0cba14c43008dd91876240a001c9c9000206bc038804303fe0074001800f04d200bc013822d009222b417a83890ee2325c39f874312f2277437a834d142209ec4a088e700c60a8408a404980da2bcc08a4027939200040d7807100060074021800f005e00ac13488cb009208cc31d806d069a1fac08a828713ba2894297808f02ea060c0c28a110cbe05dc0e988bd0a6e009a007c0bf1196003c43e40bf844e08b4446838d10f500be57689c9005609a400081af003a232c024806d04c60c4c08a863b08b2115447281750fd60a240c18185144a00bc57a8177117a23341a48e8d183d003600686ea817b003416f40b9801a0bea022c00d008902ce0068c38815b003438f40a9801a2d82049c00d1a8d02260068126810f00343564083801a230a03cc00d0f910186006808280af00343474035801a1a92011c00d0d15007e0068bc88007272401580030085003e02c82231d65000e0ff8b848003010c0ff801d0002008c134800f000600d415887fd03720cdc5bd85dd13e60d4c07581d10c761fac3fb89dd0df628446288057005202cc5a880650ca6031a001c00f00460074000804d00862724001806103fe377414781ad00f2007c08f87b1066e0d4c38989bd13ba1fb431d8a1111e5007e00f8877066e27ea03ccddd075a001c297826901d6022403c87b10f42021c5a88233006e060a044ce2d12f501e631d809d0fd603dc4ee8a1110b90186001804d1392003c011801d008607fc03080891bba001c03c80be811323cc5088721137a2ac45a280eb1172023c6708b6280c3000c02680db1392003c01182690086007402b811f027a01844bd8987093214dc264878d100a3774003844b13450186001804d01b62724011804303fe18ec3f587f7144a27f4044853700c1022619b8b4506a622bc075808680c3197c4e44003809a036c4e4800f004609a400e80010086235c465863901721fac45e823d0006015c08f813d011a233202bc37706ea0e4402b4003809a036c4e4800111ae007400780230c721fdc34d87eb144a1ef405c88bd10b62064460843704d214bc6ee80030cda0eb43d8812b11aa0dcc08f82c70bf6112c11f8e0d0b1a0202007c02304d20074000804d00c2003c180809311ae231431c87f70d3614bc6ee808910b60a3c03181ad09721ec2044c0e503a20224051c0a30309024e026800f06020184011801d0002010c0ff80a9129a25ec13481ff19c23774049803b015a039404480a2815b0a3c08e80e30f61028e05181d50006060407e81788127377400389a3066e021c45c838b05f2041c0498876815302a419b8b330c760e2c3fb88ad13fa05ec04340a98c7a1fdc4fe8337168a0d4c07580f7010e2164297809381ca074473b40878a5e37740478092801f01840118269003a000402181ff006a005c00c800f05621ff40dc83370c761fdc4fe835301d603dc3f280e503a20d62030c02304d20074000804303fe27240308035002e006400782b10ffa06e4628809f0e7a0eec19b82a70626144431d8c8f156a1fac4ee872b144a1e5c62f865d0cbe090461085f901cd01860118001009a272421b80db0602018446b88c1103222f446286390fd61fd44ee8a25005e1d9c62f850b15ea197c131811f119a14c429a88d509ba03144b74061809a0c0406d8023003a010c0ff89c900c201e44738d890c7a2ad41c587eb01d622b4017808f0a5e15d4131818508c207541b0407981b60cdc0ff863d0fd61fdc4ee8a250da227f417f835301d603dc07880f90a162d1403c889f10ba14bc5b440798f2e317c57a824118a5018619b80db12f624d442788f3129a33846ee80071346323c03080eb01ee21dc0e8807902fe023c0b988b9071631144fa4061801a0d4c389871b13ba28943b387850f2e197428589db047e17d417180c50571016e58b80138726004a02bc1f704c9009e00988cc8047008c02680431392005c00c82b1057a027c2bb82cb0b722a5428840238002013402189c901b6008c11180271172235c19b838b00ae0b2c2df85b9129a) (ReplayFast.packedGroup 6 0x1cac51289cb015a197c0eb80b8801f0c3c3ad4009814a00445a08013001e017400d8073023e04d40048031007e00ec3e786390fd608f401b403f8036014a018c01100d6072c149803f0b8a00c201fc05d042e004c0078009003601cc08f80750c721fac11e8981181602346fc400984e2077c004401b802200fc6c3801a807f004403581cb001e128c0098637006203441c082af1ad900c602e8217012d006e096801100d6072c1498013001e128c03a863700ba006c0188065076100c61148031082a0e04185829a8037004c31c87eb144a006a01bc08d0f75006e3e780750f762bd4593804700350046008836f00ba09f412b8237076100c601b80668023095c11b82550026003c251863700ba01d405e816f00760dd403280fd0062027c1e38071152a016c288804700220e02007c00f00fa014401f806f0fe100fe0078051153208dc009863700ba01d4114803f007600dc05e80bb027204f40e5804f05520a4c033836f16620bc41c080110091014603e8a990026017403a80cb00a20164114803b017a047c09c81cb009e0a4c11f836f16622604055809b129d01f602e81f715ca072c035c39306f1016604c805100b20ab4149823f018201d406587cf0f6a004c055811f00fa02f202cc051018201d40658a99046e004c0398d7b023e072c57282930f6a1f3c11f80aa80a301d406582a901822a6411b84f900d635ec05081cb15c9003e007805900a1025e009807513362a544cb40598186043402c4051801e16fc4ba4049855200fc01d897509f204440638147083211441a5400f80ba0a0414280130c6e01d40288097013a08a401d8037053602f409e897d12e22dd40ef804902e201940078c0c813b017400982810c6e01d43f8821716820a6c4b8897d16ea011a04bc01300ea2e244b8897d16ea011c04e40518182025c06987bb002601d431b805d042e0a6c307855b00a1034e04b80c100ea0a1c6c0805d01a61f3c10b898081a7034c08680c681a72dd400940c783be0ab40b840c1826a040405e409780ba00fc12f4073954605f2009c09700e6004c6f1894680e7017403a80730382171c6a28a7b0a060aa4546409780ba025c06040538176051c1c88052817b2a8c11b8166812f004c4a6807300df04d455182371831004e02e807508020a1c04b813d154601bc11b816f02ce13bc01d801303d5025e02e8097026a02f4060ce57133102f604b80c102c604b409c81350802017403a82a3018e034c1148217003602f43e740d3812e04e4060812d02c6031c03a82a3019b03144c040c7839619cc0b6836f076d03164cd87bf132d030605280c10187076c0cd40c180ba05c401d80970272072c09a840100ea030c0b287e301822b92061c1711aa6017401d8097026a1f8c10b899881831f8c10b829a812f2a8c11b806f02de017455182370182025c1b8827d04e20eda04bc09700ba01bc0328999042e3912060c097154608dc037816708020e0454e80c0812f01bc04b82a280df017413f806f00ca0dc204bcaa3046e059c5d68a9d00ea017401d80311d1603f4737405d812e017400440bf8f7e251a05eca630f75017602e815e81570fc41968bbc812f02ac12b80970272072c11b836f0761025e04b80ab04ae08dc052816e817708dc0a3835f02d502ae0ee828b014b01bc0cd409b96ea09c204bc097013601941d5806f05160a5412a836f0c86391204dc12d06ea04e40e583b0812f09c404b83250756014a04bc66d00ea025c31b812d07620194037829500060a6a03ec2871b02040403e4097812e0266192819a812f0704039812d076235dc145806506de16fc12a83bd0c721fac512898115ea00c203ec7cf16ea1eea03ac25b16820394052824f00fa182c194405d862a08da02cc07309f205c2026c00311a1012615781df076d00861388009004207340e583b2808f0c9c02382af0765011e15780208087190c0fd400f855e003a018c10901fa1eea012c387066e1fac3fb872b139627f41be83a107462c745f880ed059207a405e80250d0900be2e3826d0c99008603281e10011005e0018974801f0c2c195805c800f081c17c89331882318a001c9c90086000431b80310006089c2de81fb0135000e0008637139200c40268043003a001c118821d045a000c00b8881057a19a41ae864903862cd4143800e802f010c003821d000608b40008637139200c402681ff002e0b940a188fb0c1e1e7c42f806300420b3c19d857707de0f242048d050ed100860008637139200c40218007043a005c172822d0f3e08c43ed81ff015e026446d40178086001c10e8003045a08c4000804d003a2724334835d03862cd43248659050e003c00b8511126e1ed417c85fb05823294687400f80e2036c53f80e306ca13741a481a9012a06741d84007800218dc4e48031003a001c4658901001e0724167400f803a000431b89c900623732003c0010c6e27240188007117e000431b89c90062007405d804d0cb218dc0188298800f010c003821b000600040268669001e0842001c001009a010c2dd80030aee005c04f400f809a000434a801d001e15dc22a8074801f003c00080070eb2013434a8669008608bc10d81ff13920b3c010802f0092011c5bf8144809319a417380970bb9011e29785110f7e305a017c6690155008614383370a3203dc1a987130e36)) (q (ReplayFast.packedGroup 6 0xac4ba8a4b1302006418680170c92282427b80be80570064006803f10e2007c4cc830d002e02b42ec800111a2191c50485c7066e251c63f867d160d0066006803f10e2007c4cc830d000223440178019128e260401d897501720084476401f800223440068005182a1b2c449800111a2007c4388005182a003405685d9073a2664055899705f200ac324802d12ea13dc4a38933000e01ea016c0ab132e0be400088d1125203dc3c4871b0e322d2c3c2869700fe276c49982cd128e2d9c4c08499008500ae4498005133202ac4cb82f9003e21c400088d1182a0034324827904da25d405d8946803f224c01f800500022e7c468400d80020134002c08d015900060008011120e00140548e4880030044483800504e20004006865901322edc22f81d9005a0612006c2c1000b00144cc802b132e0184449801f06ba0d6c075810b1ba201d40ff887103ca0be432087eb0fee1fcc512869b0df61dcc03f827300ba282458c850b0019007e002899900560184449899700220d1c494884300b21fdc3f6869b0df6271c1ae80eb021604646e8887112ea0794148807f00c6019c01a801f0e6e0b341c7803280cf018444980590fd627745aa401f80f2007c5a6406383ca07fc04582f904e62d6c563824500f1018654881ec80570044015890680bb265c17c8a091252210c2fd80710c3101660028480806f14ac0478184800b00142978e48800b02ac4cb80a70022241c1ad835d0206016444982f90cd20464085887103fe03ac55c8005035a07140ea804f00ba23b41c8803680bb02bc4938b83128d00b60ec810300ba00b201fc03f1331016611282150f8100460088a0880a7018c0708bde80a3075c0c8809280230144421892900222342028cbcd00b101361c5804c805719b4001860f016100760598082802300440154017815601aa008c01100da007400b4039964e282201bc05106e500c60c789e280230e7442189291412019c008863a804f009c1ce8a5d152200c401b8a7f03961f040d28069021e059a013c8d1004e0e7452e827107720e2c04b402791a20e7452e800911da00fc13889990772014c04b815b01d60182007c9470c1e21c431f87f713fa009c19b807306a605840ff8651012e0284052809b025601dc007402790e2251c4cb806f0c7601cc3fa876701d638f42968085004e058423f8637097e12ec1e4803906d22f7c203818500aa0fbc1d6812b168e376404f800e810b14b40cb818280e701bc1ce8007061101be4688dc111a22a4457687c080c30ef40e88d6d02ce072c1da806903420242003c0f7000d010e17c83370716054c5a2824d08921c64384806080032824144804300e600041d4865880930dcc1ba82610091000650480430002241c02cc05912e9000605580008087010c06d80ab00023922021c60f070500fe01f82a3141202ac07d804300de029c27785030cd2000c4a3898108fe031429b830d11260be470087a70fae36146bf861a8087010c13480b7007e13bc07d82a30a0602ac50486690006251c4c08537010a197c20185190cb202360468e48810b14dc25181d107720ed404a82d70cbe013c20180c90a32028a021c04d007e13bc15185030156010c4a3898111260314124404385462824055808509de140c0cf80bd0b7a010c32340bd910e1efc447403f8c6e2ab401f40b78496005a054c08d01b5009607f80a90c3500460128010816724ac63180b2802727744148125154a079c512870b02360104258865d0a3a02dc00940bb866e041a05cc1e3039d02ae3ac860f01560b94307867301630e0c056cddd1c9101460288374815718dc1ce875900cd029e03a835d0822374201fc00300cd001e1538006801f003c01f4095854e0252014c029007d02461538090814b383c01f40a182d200fa04ec3c1007d026e4fb803e81330a9c2f94097863600fa047c08f007d02362f8803e8117086401f406b8c6e07cc03540878a6a3632037c06f132d02160018996810325d472a898080fb02cc129402b805618ec008c387002101d6568803e80e7179c0d740718f7a2b2c2fd847f090a11ec29b853b010e15b4040876f041d01be53f8cf9026e022a035c9a500560b92033c99b0056241a029c3b5077230d40d282d7009d00c60ef805280330a0c5564015866e311c31e401385a2007a003c007002d002e1c583350c7a1fac3fb89dd0e5628944fe8c5f06fe02c432f850b069e037c28a820d072d001e0038003179a2342003c01300ce14b4200803f068e006401886690cda000c25d84bf079200e40c28183051a071409581d5075e009c5a8836902f21374005801507de0a1c03b823b00d6001c4cb406b84b20a2a003c47f080e1d9c3fa864110ee001c44c40318a5a000c1094019868e004c033852d020a00c433480030cb201ac00c84570bce06d4066852d0cd2196400c85e708be000c186823500de2eec04a81fd05aa029a037c3b907660b74095406b820a045c3e04031807e03ac184803080cf004c13881d9000639242968659176e035c22f802d020a01765e3818080b706c409283410a76065202cc06d0109014e13883b480a30c641d940498332013a00dc25b057e006a023c4e105b20bbc26981a7069100fe00188b2807709e4324403784e20ee2018c0031331006e1c9806503963002009c003120d004619b87eb0fee) (q (ReplayFast.packedGroup 5 0x1ebc19b838b06120d3c0798007040a26040288537090a012a004c00111a200245cf8892801b002c47680050cd226643368997141200340a5863b0fd61fdc512869b002625d429680171126025c0078015076206b40ea81c5009e316412b811f02aa05640758055097e12ec2098292802f004c00286691332000446882711412003431d87eb144a19b44cb8b190a160cdc3f987730fea1d9c3fb869b13fa1ef41ce89291086005c1a9807f0416080c02b875d0032006c06a85fb00e20fcc30c826b0b21006e4218929073a001450482710cda265c3348999001a0004468863b0fee1a6c3fa87670fe61dcc3f58a250a162c640098017066e27f41a9820b040600644a3807f00461a1402b875d12ea08f41fa80471302048c0e3401980fe015c3a98b4d00a62dcc04483d3003a110c5834017802625d429680050cd22664138800d001623b43368997141203ac00b83ad03aa12fc25d83c900a6251c270898101aa012200bc0eb002625d401b8e48802700143348999000223441388a09001a18ec3f58a250cda265c58c850b066e1fb44e387f70d3627f40a5800b11da24a442180f706a6004c4498097001e00541d881ad03aa07140aa811f18b10056593801a801f002c47680050cd22664336899704e2000400788d0802703dc251814b00fe082c101804500462f9c34281ad019e1daa006c00b11da001433489990cda265c1388a0910e200345ba8080801b21c400488930c761fac5128b190a161fd43d787f70df607444948843010e0034014810901fa1f04191809d01aa2602006c39d00ca02d403e896e80170014334899904e228241ce800111a22dd44c0800b001a0c24003c14b0002234407580071c7900360058005141219a44cc827116ea0004468863d0fd62774512838b18be0e7c00a400b800a2824334899904e22dd44c0800111a219b44cb839d1252210c005863b0fd61fdc3fa87f313ba289402d87670ee600344ba803918be197432f8b1900821c2c71a811f029214c427084dd128e0fbc631805f13aa25bc2218024801b00143348999000223441388a09001618ec3f689c70fee1a6c4fe87eb13ba19b44cb8929108603dc5588a6d18be004c0f3812100fe06dc695867a801700145048669133209c45ba800111a20cd4336899710e20204138863d0fd6289439589dd0fda28245ba8a6d0072317c2858b1900821c2c018838503de0a7c37f86bb0ae2310c0984005803e00140b088ec800f001c2968bed128d00160028a09002e003400088d11252210c005400d802e007c1ce800111a2009c010887111da0cd4002800d04a225d401e8947000e26fa00bc01f1332) (ReplayFast.packedGroup 1 0x600040088906800300040028669133219b44cb827114120e7446889291086002c476800d001221c431d87eb0fee1fd43958a2513fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h28 h29 h31 h44 h50 h52 h58 h59 h64 h78 h92 h94 h125 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z865,Z1818,Z2817⟩,⟨⟨Z266,Z3984,Z266,Z266⟩,Z1000,Z2029,Z3320⟩,⟨⟨Z470,Z4070,Z470,Z470⟩,Z1199,Z2268,Z3522⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4141 u50 50),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2594,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u37 Z1873 37),Z2903⟩,⟨⟨(R u71 Z319 71),Z4002,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1050,(R u57 Z2080 57),Z3372⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,Z1222,Z2366,Z3574⟩,⟨⟨(R u71 Z745 71),(R Z4161 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2674,Z3754⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z919,(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z343 7),Z4020,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1126 u94 94),(R Z2169 u122 122),Z3432⟩,⟨⟨Z535,Z4105,Z535,Z535⟩,(R u57 Z1251 57),Z2404,Z3615⟩,⟨(R Z782 u14 14),(R u37 (R u1 Z1677 1) 37),Z2690,Z3789⟩⟩,⟨⟨⟨Z160,Z3946,Z160,Z160⟩,Z961,Z1957,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u1 Z401 1),Z4038,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1172 71),Z2251,Z3488⟩,⟨⟨Z579,Z4122,Z579,Z579⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2482,Z3653⟩,⟨Z804,Z1757,(R u126 Z2790 126),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,Z876,(R (R Z1842 u44 44) u52 52),Z2839⟩,⟨⟨(R u78 Z288 78),Z3988,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1015,Z2051,Z3324⟩,⟨⟨(R u78 Z477 78),Z4074,(R u78 Z477 78),(R u78 Z477 78)⟩,Z1203,Z2272,Z3531⟩,⟨⟨(R u7 Z707 7),(R Z4146 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u29 Z1502 29),Z2613,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,(R u37 Z1880 37),Z2909⟩,⟨⟨(R u71 Z327 71),Z4006,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1077,Z2135,Z3386⟩,⟨⟨Z503,(R Z4091 u50 50),Z503,Z503⟩,Z1227,(R u126 Z2372 126),Z3579⟩,⟨(R u71 Z751 71),(R (R Z1632 u28 28) u64 64),Z2678,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z926,(R u37 Z1914 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z363 71),Z4024,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1132 7),(R (R Z2193 u44 44) u59 59),Z3437⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,Z1293,Z2437,Z3619⟩,⟨Z790,Z1712,Z2694,Z3816⟩⟩,⟨⟨⟨Z181,Z3950,Z181,Z181⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R u126 Z3303 126)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4042,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1182,Z2256,Z3500⟩,⟨⟨Z594,Z4126,Z594,Z594⟩,(R (R Z1365 u28 28) u59 59),Z2486,Z3660⟩,⟨(R u1 Z817 1),Z1761,(R u126 Z2794 126),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z887 u50 50),Z1854,Z2862⟩,⟨⟨(R Z296 u69 69),Z3992,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1020 u92 92),Z2059,Z3331⟩,⟨⟨Z481,Z4079,Z481,Z481⟩,Z1210,(R u37 Z2278 37),Z3550⟩,⟨⟨(R u7 Z720 7),Z4150,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1584,(R (R Z2619 u52 52) u59 59),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3918,(R u65 Z64 65),(R u65 Z64 65)⟩,Z910,(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1095,(R Z2142 u58 58),Z3393⟩,⟨⟨Z515,Z4095,Z515,Z515⟩,Z1232,Z2382,Z3594⟩,⟨Z765,(R (R Z1653 u92 92) u94 94),Z2682,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3934,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z940,(R u101 Z1933 101),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨(R u71 Z368 71),(R Z4028 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),Z2205,Z3445⟩,⟨⟨Z551,Z4114,Z551,Z551⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2456 u44 44) u64 64),Z3635⟩,⟨(R u78 Z796 78),(R Z1735 u50 50),(R u37 Z2710 37),Z3823⟩⟩,⟨⟨⟨Z186,(R Z3954 u50 50),Z186,Z186⟩,(R Z991 u28 28),(R u101 (R u71 Z1999 71) 101),Z3307⟩,⟨⟨Z450,Z4046,Z450,Z450⟩,Z1189,Z2260,Z3506⟩,⟨⟨(R Z598 u92 92),Z4132,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1388 u89 89) u92 92),(R Z2511 u50 50),Z3666⟩,⟨(R u1 Z827 1),Z1773,(R u126 Z2799 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3903,(R u65 Z33 65),(R u65 Z33 65)⟩,Z895,Z1866,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z314 7),Z3996,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u29 Z1025 29),(R u57 Z2067 57),Z3337⟩,⟨⟨(R u78 Z485 78),Z4083,(R u78 Z485 78),(R u78 Z485 78)⟩,Z1217,Z2329,Z3568⟩,⟨⟨(R u71 Z736 71),(R Z4155 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1603 u93 93) u127 127),(R Z2643 u113 113),Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z914,(R u37 Z1906 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4014,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1102,(R Z2165 u105 105),Z3424⟩,⟨⟨Z525,(R Z4101 u127 127),Z525,Z525⟩,(R u57 Z1244 57),Z2389,Z3601⟩,⟨Z777,(R (R Z1658 u92 92) u94 94),Z2686,Z3769⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z950,(R u101 Z1938 101),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z387,(R Z4033 u127 127),Z387,Z387⟩,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),Z3469⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4118,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),(R (R Z2461 u44 44) u64 64),Z3647⟩,⟨(R u78 Z800 78),Z1752,Z2753,Z3828⟩⟩,⟨⟨⟨Z190,(R Z3959 u127 127),Z190,Z190⟩,(R (R Z995 u28 28) u52 52),Z2023,(R Z3315 u127 127)⟩,⟨⟨Z460,Z4066,Z460,Z460⟩,Z1195,Z2264,Z3514⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4136,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2589 u113 113) u122 122),Z3689⟩,⟨(R u65 Z843 65),Z1799,Z2808,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,Z866,Z1819,Z2821⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z3985,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1006,Z2030,Z3321⟩,⟨⟨(R u78 Z472 78),Z4071,(R u78 Z472 78),(R u78 Z472 78)⟩,Z1200,Z2269,Z3524⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4142,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,(R (R u29 Z1472 29) u61 61),Z2606,Z3712⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3910,(R u1 Z41 1),(R u1 Z41 1)⟩,Z903,(R u37 Z1874 37),Z2906⟩,⟨⟨(R u71 Z320 71),Z4003,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2117,Z3382⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,Z1223,(R u126 Z2367 126),Z3575⟩,⟨⟨(R u71 Z746 71),Z4162,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2675,Z3756⟩⟩,⟨⟨⟨Z88,(R Z3927 u50 50),Z88,Z88⟩,Z921,(R u37 Z1911 37),Z3095⟩,⟨⟨(R u7 Z344 7),Z4021,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1127 u94 94),Z2170,Z3433⟩,⟨⟨Z538,Z4106,Z538,Z538⟩,(R u57 (R u29 Z1253 29) 57),(R (R Z2432 u109 109) u127 127),Z3616⟩,⟨(R u78 Z785 78),(R u37 (R u1 Z1678 1) 37),Z2691,Z3791⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,Z964,Z1958,(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u65 Z415 65),Z4039,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2252,Z3491⟩,⟨⟨Z581,Z4123,Z581,Z581⟩,Z1341,Z2483,Z3654⟩,⟨Z809,Z1758,Z2791,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z878,(R (R Z1843 u44 44) u52 52),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u78 Z290 78),Z3989,(R u78 Z290 78),(R u78 Z290 78)⟩,(R Z1017 u92 92),Z2054,Z3325⟩,⟨⟨(R u78 Z478 78),Z4075,(R u78 Z478 78),(R u78 Z478 78)⟩,Z1205,Z2273,Z3534⟩,⟨⟨(R u7 Z710 7),(R Z4147 u50 50),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u29 Z1505 29),(R (R Z2615 u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨Z61,Z3915,Z61,Z61⟩,Z907,(R u37 Z1882 37),Z2910⟩,⟨⟨(R u71 Z328 71),Z4007,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1080,(R (R Z2138 u44 44) u58 58),Z3388⟩,⟨⟨Z509,(R Z4092 u50 50),Z509,Z509⟩,Z1228,(R u78 Z2373 78),Z3589⟩,⟨Z754,Z1641,Z2679,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z928,(R u37 Z1915 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4025,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R (R Z2194 u44 44) u59 59),Z3439⟩,⟨⟨Z546,Z4110,Z546,Z546⟩,Z1305,Z2439,Z3620⟩,⟨Z791,Z1723,Z2696,Z3820⟩⟩,⟨⟨⟨Z182,Z3951,Z182,Z182⟩,Z971,(R u37 (R u7 Z1974 7) 37),(R u126 Z3304 126)⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,Z1183,Z2257,Z3501⟩,⟨⟨(R Z595 u92 92),Z4127,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2487,Z3661⟩,⟨(R u1 Z819 1),Z1762,Z2795,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,Z1858,Z2869⟩,⟨⟨(R u7 Z304 7),(R Z3993 u50 50),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1021 u92 92),Z2060,Z3332⟩,⟨⟨Z482,Z4080,Z482,Z482⟩,Z1212,(R u37 Z2285 37),Z3563⟩,⟨⟨(R u7 Z723 7),(R Z4152 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1585,Z2630,Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,Z911,(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4011 u50 50),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1097,(R (R Z2143 u44 44) u58 58),Z3395⟩,⟨⟨Z519,Z4096,Z519,Z519⟩,Z1233,Z2383,Z3596⟩,⟨Z768,(R (R Z1654 u92 92) u94 94),Z2683,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3937 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z943,(R u101 Z1934 101),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨(R u71 Z369 71),Z4029,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1158 71),(R (R Z2217 u105 105) u123 123),Z3446⟩,⟨⟨Z557,Z4115,Z557,Z557⟩,(R (R Z1312 u28 28) u58 58),(R Z2457 u44 44),Z3641⟩,⟨(R u78 Z797 78),(R Z1737 u50 50),(R u37 Z2712 37),Z3824⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z3308⟩,⟨⟨Z454,Z4047,Z454,Z454⟩,Z1191,Z2261,Z3508⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2580,Z3668⟩,⟨(R u1 Z830 1),Z1787,(R Z2802 u117 117),Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z897,Z1867,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z315 7),(R Z3998 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u29 Z1028 29),(R u57 Z2070 57),Z3339⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,Z1219,Z2330,Z3569⟩,⟨⟨(R u71 Z739 71),(R (R Z4157 u50 50) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1605 u93 93) u127 127),(R (R Z2644 u113 113) u123 123),Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,(R u37 Z1907 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),(R Z4016 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1114,(R (R Z2166 u105 105) u122 122),Z3425⟩,⟨⟨Z526,(R Z4102 u127 127),Z526,Z526⟩,(R u57 Z1245 57),Z2392,Z3602⟩,⟨Z778,Z1659,Z2687,Z3771⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z952,(R u101 Z1939 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1167 71),(R Z2221 u123 123),Z3471⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4119,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2467,Z3649⟩,⟨Z801,Z1753,Z2757,Z3829⟩⟩,⟨⟨⟨Z247,Z3980,Z247,Z247⟩,(R (R Z996 u28 28) u52 52),Z2025,Z3317⟩,⟨⟨(R Z462 u14 14),Z4067,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1196,Z2265,Z3515⟩,⟨⟨(R u78 Z687 78),Z4137,(R u78 Z687 78),(R u78 Z687 78)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2591 u113 113) u122 122),Z3690⟩,⟨(R u65 Z849 65),Z1813,Z2811,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,Z869,Z1831,Z2824⟩,⟨⟨(R u78 Z284 78),Z3986,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1009,Z2031,Z3322⟩,⟨⟨(R u78 Z473 78),Z4072,(R u78 Z473 78),(R u78 Z473 78)⟩,Z1201,Z2270,Z3528⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4143,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2607,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3912,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,(R u37 Z1876 37),Z2907⟩,⟨⟨(R u71 Z321 71),Z4004,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2124,Z3384⟩,⟨⟨Z499,Z4089,Z499,Z499⟩,Z1225,(R u126 Z2369 126),Z3577⟩,⟨⟨(R u71 Z748 71),(R Z4164 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1630 u31 31) u64 64),Z2676,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3928 u50 50),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,(R u37 Z1912 37),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z360,Z4022,Z360,Z360⟩,(R Z1128 u94 94),Z2188,Z3434⟩,⟨⟨Z540,Z4107,Z540,Z540⟩,(R u57 (R u29 Z1254 29) 57),(R (R Z2434 u109 109) u127 127),Z3617⟩,⟨(R u78 Z787 78),(R u101 (R u65 Z1692 65) 101),Z2692,Z3792⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,Z966,(R u37 (R u7 Z1962 7) 37),(R u126 Z3301 126)⟩,⟨⟨(R u65 Z418 65),Z4040,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),Z2253,Z3493⟩,⟨⟨Z590,Z4124,Z590,Z590⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2484,Z3656⟩,⟨Z811,Z1759,Z2792,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z881,(R (R Z1844 u44 44) u52 52),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u78 Z291 78),Z3990,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1018 u92 92),Z2056,Z3327⟩,⟨⟨(R u78 Z479 78),Z4076,(R u78 Z479 78),(R u78 Z479 78)⟩,Z1206,Z2274,Z3545⟩,⟨⟨(R u7 Z714 7),Z4148,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1511,(R (R Z2616 u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,Z908,(R u37 Z1885 37),Z2911⟩,⟨⟨(R u71 Z330 71),Z4008,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1087,(R (R Z2140 u44 44) u58 58),Z3390⟩,⟨⟨Z512,Z4093,Z512,Z512⟩,Z1229,(R u126 (R u78 Z2374 78) 126),Z3591⟩,⟨Z758,Z1642,Z2680,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,Z1931,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4026,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),(R (R Z2195 u44 44) u59 59),Z3441⟩,⟨⟨Z547,Z4111,Z547,Z547⟩,(R Z1309 u28 28),Z2444,Z3632⟩,⟨Z794,Z1727,Z2698,Z3821⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,Z973,(R u101 (R u71 Z1988 71) 101),(R u126 Z3305 126)⟩,⟨⟨Z443,(R Z4044 u50 50),Z443,Z443⟩,Z1184,Z2258,Z3503⟩,⟨⟨(R Z596 u92 92),(R Z4130 u127 127),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1367 u31 31) u59 59),(R u57 Z2499 57),Z3663⟩,⟨(R u1 Z821 1),Z1763,(R u126 Z2796 126),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z892,Z1861,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z305 7),Z3994,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1022 u92 92),Z2061,Z3333⟩,⟨⟨(R u78 Z483 78),Z4081,(R u78 Z483 78),(R u78 Z483 78)⟩,Z1213,(R u37 Z2291 37),Z3564⟩,⟨⟨(R Z728 u31 31),(R Z4153 u50 50),(R Z728 u31 31),(R Z728 u31 31)⟩,(R (R Z1601 u93 93) u127 127),(R (R Z2641 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,Z912,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z334,Z4012,Z334,Z334⟩,Z1098,Z2158,Z3397⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,(R u57 Z1239 57),Z2385,Z3598⟩,⟨Z775,(R (R Z1655 u92 92) u94 94),Z2684,Z3765⟩⟩,⟨⟨⟨Z141,(R Z3938 u127 127),Z141,Z141⟩,Z945,(R u101 Z1936 101),(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R u71 Z370 71),Z4030,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1161 71),(R Z2218 u105 105),Z3449⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4116,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R Z1313 u58 58),(R (R Z2458 u44 44) u64 64),Z3644⟩,⟨(R u78 Z798 78),Z1749,(R u37 Z2716 37),Z3825⟩⟩,⟨⟨⟨Z188,Z3956,Z188,Z188⟩,(R Z993 u52 52),Z2011,Z3309⟩,⟨⟨Z455,(R Z4049 u127 127),Z455,Z455⟩,Z1193,Z2262,Z3510⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4134 u50 50),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2583,Z3670⟩,⟨Z833,Z1788,Z2806,Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z899,Z1868,Z2898⟩,⟨⟨(R u7 Z316 7),Z3999,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u29 Z1032 29),(R u57 Z2074 57),Z3341⟩,⟨⟨Z490,Z4085,Z490,Z490⟩,Z1220,Z2340,Z3570⟩,⟨⟨(R u71 Z740 71),Z4158,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1606,(R Z2645 u123 123),Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z916,(R u37 Z1908 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4017,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1115,(R (R Z2167 u105 105) u122 122),Z3427⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,(R u57 (R u29 Z1248 29) 57),Z2394,Z3613⟩,⟨(R Z779 u14 14),(R u37 (R u1 Z1666 1) 37),Z2688,Z3784⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z954,(R u101 Z1940 101),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4036,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1169 71),(R (R Z2222 u105 105) u123 123),Z3472⟩,⟨⟨Z576,(R Z4120 u50 50),Z576,Z576⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2478,Z3651⟩,⟨Z802,Z1754,Z2769,Z3830⟩⟩,⟨⟨⟨Z259,Z3981,Z259,Z259⟩,Z997,Z2026,Z3318⟩,⟨⟨(R u78 Z467 78),Z4068,(R u78 Z467 78),(R u78 Z467 78)⟩,Z1197,Z2266,Z3519⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4139 u127 127),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2592 u113 113) u122 122),Z3707⟩,⟨(R (R Z859 u89 89) u113 113),Z1814,Z2813,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,(R (R Z1839 u44 44) u52 52),Z2829⟩,⟨⟨(R u78 Z287 78),Z3987,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1012,Z2034,Z3323⟩,⟨⟨Z476,(R Z4073 u50 50),Z476,Z476⟩,Z1202,Z2271,Z3530⟩,⟨⟨Z705,Z4144,Z705,Z705⟩,(R u29 Z1501 29),Z2610,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3913,(R u1 Z44 1),(R u1 Z44 1)⟩,Z905,(R u37 Z1879 37),Z2908⟩,⟨⟨(R u71 Z322 71),Z4005,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,Z2126,Z3385⟩,⟨⟨Z500,Z4090,Z500,Z500⟩,Z1226,(R u126 (R u78 Z2371 78) 126),Z3578⟩,⟨⟨(R u71 Z749 71),(R Z4166 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2677,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z924,(R u37 Z1913 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z362 71),Z4023,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,(R (R Z2191 u44 44) u59 59),Z3436⟩,⟨⟨Z541,(R Z4108 u50 50),Z541,Z541⟩,Z1288,Z2435,Z3618⟩,⟨(R u78 Z788 78),(R u101 (R u65 Z1698 65) 101),Z2693,Z3811⟩⟩,⟨⟨⟨Z179,Z3949,Z179,Z179⟩,Z969,(R u37 (R u7 Z1971 7) 37),(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),Z4041,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,Z2255,Z3495⟩,⟨⟨(R Z593 u92 92),Z4125,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2485,Z3658⟩,⟨(R u1 Z814 1),Z1760,(R u126 Z2793 126),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z885,Z1847,Z2859⟩,⟨⟨(R u78 Z293 78),Z3991,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1019,Z2057,Z3328⟩,⟨⟨Z480,(R Z4078 u127 127),Z480,Z480⟩,Z1209,Z2275,Z3548⟩,⟨⟨(R u7 Z716 7),Z4149,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1526 u14 14) u62 62),(R (R Z2618 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3917,(R u65 Z63 65),(R u65 Z63 65)⟩,Z909,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z331 71),Z4009,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1094,(R (R Z2141 u44 44) u58 58),Z3392⟩,⟨⟨Z514,Z4094,Z514,Z514⟩,Z1231,(R u126 (R u78 Z2375 78) 126),Z3593⟩,⟨Z764,Z1652,Z2681,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3933,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R u101 Z1932 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z367 71),Z4027,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1145 7),Z2201,Z3443⟩,⟨⟨Z548,(R Z4113 u127 127),Z548,Z548⟩,(R (R Z1310 u28 28) u58 58),Z2450,Z3633⟩,⟨(R u78 Z795 78),Z1730,(R u37 Z2703 37),Z3822⟩⟩,⟨⟨⟨Z184,Z3953,Z184,Z184⟩,Z976,(R u101 (R u71 Z1997 71) 101),(R u126 Z3306 126)⟩,⟨⟨Z444,Z4045,Z444,Z444⟩,Z1187,Z2259,Z3505⟩,⟨⟨(R Z597 u92 92),(R Z4131 u127 127),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1384,(R u57 Z2503 57),Z3665⟩,⟨(R u1 Z823 1),Z1765,(R u126 Z2797 126),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3902,(R u65 Z32 65),(R u65 Z32 65)⟩,Z894,Z1865,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z306 7),Z3995,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1023,Z2062,Z3335⟩,⟨⟨(R u78 Z484 78),Z4082,(R u78 Z484 78),(R u78 Z484 78)⟩,Z1215,(R Z2299 u61 61),Z3566⟩,⟨⟨(R u71 Z733 71),(R Z4154 u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1602 u93 93) u127 127),(R (R Z2642 u113 113) u123 123),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,Z1905,Z3052⟩,⟨⟨(R u7 Z335 7),Z4013,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1099,(R (R Z2164 u105 105) u122 122),Z3412⟩,⟨⟨Z523,Z4098,Z523,Z523⟩,(R u57 (R u29 Z1242 29) 57),Z2388,Z3599⟩,⟨Z776,(R Z1657 u92 92),Z2685,Z3767⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z948,(R u101 Z1937 101),(R u126 Z3198 126)⟩,⟨⟨Z386,Z4031,Z386,Z386⟩,(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),Z3467⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4117,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3645⟩,⟨(R u78 Z799 78),Z1750,(R u37 Z2719 37),Z3826⟩⟩,⟨⟨⟨Z189,Z3957,Z189,Z189⟩,(R (R Z994 u28 28) u52 52),Z2022,Z3310⟩,⟨⟨Z456,Z4065,Z456,Z456⟩,Z1194,Z2263,Z3512⟩,⟨⟨(R u78 Z626 78),Z4135,(R u78 Z626 78),(R u78 Z626 78)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2588 u113 113) u122 122),Z3674⟩,⟨(R u65 Z840 65),Z1791,Z2807,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,Z1869,Z2902⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4000,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1046 u5 5),(R u57 Z2076 57),Z3351⟩,⟨⟨Z493,Z4086,Z493,Z493⟩,Z1221,(R (R Z2353 u14 14) u62 62),Z3572⟩,⟨⟨(R u71 Z742 71),Z4159,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1627 u28 28) u31 31),(R (R Z2646 u113 113) u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z917,(R u37 Z1909 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z342 7),Z4019,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1124 u94 94),(R (R Z2168 u105 105) u122 122),Z3430⟩,⟨⟨Z531,Z4104,Z531,Z531⟩,(R u57 Z1250 57),Z2401,Z3614⟩,⟨(R Z780 u14 14),(R u37 (R u1 Z1672 1) 37),Z2689,Z3787⟩⟩,⟨⟨⟨Z159,Z3945,Z159,Z159⟩,Z958,(R u101 Z1941 101),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4037,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1171 71),Z2250,Z3486⟩,⟨⟨Z577,(R Z4121 u50 50),Z577,Z577⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2479,Z3652⟩,⟨Z803,Z1755,(R (R Z2778 u50 50) u62 62),Z3832⟩⟩,⟨⟨⟨Z263,Z3982,Z263,Z263⟩,Z999,Z2028,Z3319⟩,⟨⟨Z469,Z4069,Z469,Z469⟩,Z1198,Z2267,Z3521⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4140,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2593 u122 122),Z3708⟩,⟨Z864,Z1817,Z2815,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
