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
private def s2305139 : Store4 := (node (node (node (node (node (lf 155653) (lf 7896134315035445444742) (lf 3473729) (lf 155653)) (node (lf 10268876947) (lf 122060220711062) (lf 3506559) (lf 10268876947)) (node (lf 6644080675) (lf 127558852591782) (lf 131952670539816) (lf 6644080675)) (node (lf 26941055115281) (lf 3187075) (lf 15033172035) (lf 26941055115281))) (node (node (lf 7231862348606289805445) (lf 6241755205) (lf 3490133) (lf 7231862348606289805445)) (node (lf 100615985504407) (lf 136904298930377) (lf 1695879) (lf 100615985504407)) (node (lf 30239321546787) (lf 136904835899561) (lf 16643981356) (lf 30239321546787)) (node (lf 1387137825643986964) (lf 3211535) (lf 136352864600136) (lf 1387137825643986964))) (node (node (lf 92919001391241) (lf 53331750363153) (lf 3228003) (lf 92919001391241)) (node (lf 972865490711134344) (lf 69825498701855) (lf 92369177608216) (lf 972865490711134344)) (node (lf 1333088032240467976) (lf 110620845065368920025317422) (lf 1032244) (lf 1333088032240467976)) (node (lf 21072592938) (lf 3244321) (lf 117661971955796) (lf 21072592938))) (node (node (lf 14027071633) (lf 1531274456545771540) (lf 3252619) (lf 14027071633)) (node (lf 12819095703) (lf 7181492323) (lf 136349643374616) (lf 12819095703)) (node (lf 3288719403) (lf 3080313) (lf 647232) (lf 3288719403)) (node (lf 1630403) (lf 3506485) (lf 136354475212896) (lf 1630403)))) (node (node (node (lf 1204359) (lf 1477224663142154308) (lf 3178821) (lf 1204359)) (node (lf 954846693886673028) (lf 119311441764505) (lf 11274616839) (lf 954846693886673028)) (node (lf 1351717) (lf 136904835916005) (lf 12214255660) (lf 1351717)) (node (lf 62126769446953) (lf 3260675) (lf 15436636262) (lf 62126769446953))) (node (node (lf 581639) (lf 114362968211596) (lf 3473751) (lf 581639)) (node (lf 1253401) (lf 9150593986187843240136) (lf 14362402902) (lf 1253401)) (node (lf 30239724199971) (lf 132506789159081) (lf 548916) (lf 30239724199971)) (node (lf 1387137825643986964) (lf 3178773) (lf 14362001487) (lf 1387137825643986964))) (node (node (lf 385055) (lf 132506252353737) (lf 3506535) (lf 385055)) (node (lf 10671579283) (lf 123160269275294) (lf 10201071640) (lf 10671579283)) (node (lf 128104447402121) (lf 1974385) (lf 12214460470) (lf 128104447402121)) (node (lf 12819284126) (lf 3326247) (lf 131955623329876) (lf 12819284126))) (node (node (lf 1812127763) (lf 14497259716) (lf 3449251) (lf 1812127763)) (node (lf 35736342749209) (lf 15571132580) (lf 100066832859176) (lf 35736342749209)) (node (lf 7449468967) (lf 3080313) (lf 15033172032) (lf 7449468967)) (node (lf 11953868503918561476612) (lf 3424567) (lf 16644866168) (lf 11953868503918561476612)))) (node (node (node (lf 873787397950718084) (lf 128107668971721) (lf 3490121) (lf 873787397950718084)) (node (lf 30238650343447) (lf 119311441666201) (lf 425991) (lf 30238650343447)) (node (lf 29140078370853) (lf 132506789404841) (lf 647212) (lf 29140078370853)) (node (lf 132503030800529) (lf 3350935) (lf 1032259) (lf 132503030800529))) (node (node (lf 1630343) (lf 778319) (lf 3342685) (lf 1630343)) (node (lf 1261025489527685128) (lf 53332555817045) (lf 15435874311) (lf 1261025489527685128)) (node (lf 100616656707747) (lf 7181459499) (lf 1695796) (lf 100616656707747)) (node (lf 170427993702422) (lf 3408153) (lf 15435874383) (lf 170427993702422))) (node (node (lf 927837191354318982) (lf 5839167571) (lf 3342703) (lf 927837191354318982)) (node (lf 2214846487) (lf 1585320401457348688) (lf 10201194520) (lf 2214846487)) (node (lf 1044931881915957384) (lf 132507124957392) (lf 123157516910646) (lf 1044931881915957384)) (node (lf 21475368992) (lf 3195179) (lf 15302574166) (lf 21475368992))) (node (node (lf 29138736029715) (lf 1761367) (lf 3187075) (lf 29138736029715)) (node (lf 53330676293657) (lf 56631493189671) (lf 109962437656616) (lf 53330676293657)) (node (lf 16040452263) (lf 16712007896) (lf 16643981376) (lf 16040452263)) (node (lf 125907571875973) (lf 3359035) (lf 15436071014) (lf 125907571875973)))) (node (node (node (lf 4630814725) (lf 13826097346) (lf 3260747) (lf 4630814725)) (node (lf 84022336846697872777953286) (lf 123709622493337) (lf 1105984) (lf 84022336846697872777953286)) (node (lf 125905424130211) (lf 136905372803301) (lf 15033172012) (lf 125905424130211)) (node (lf 3557187619) (lf 3514795) (lf 123158724870216) (lf 3557187619))) (node (node (lf 22541666230281) (lf 1827023) (lf 3408225) (lf 22541666230281)) (node (lf 119307280507017) (lf 53332690034775) (lf 16643981319) (lf 119307280507017)) (node (lf 6715398561535624495238) (lf 69826572574823) (lf 1867828) (lf 6715398561535624495238)) (node (lf 104465886920854) (lf 3195163) (lf 16643981391) (lf 104465886920854))) (node (node (lf 10805715081) (lf 5839151123) (lf 3359091) (lf 10805715081)) (node (lf 6375596055) (lf 123709958062288) (lf 123155503644696) (lf 6375596055)) (node (lf 3020251171) (lf 811059) (lf 136351656640566) (lf 3020251171)) (node (lf 581699) (lf 3375413) (lf 14362329174) (lf 581699))) (node (node (lf 46730922074117) (lf 1540282755446259734) (lf 3383707) (lf 46730922074117)) (node (lf 10805780625) (lf 1612349146650951718) (lf 117659019165736) (lf 10805780625)) (node (lf 35737416622125) (lf 25636626526) (lf 14227767363) (lf 35737416622125)) (node (lf 1630279) (lf 3350935) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 286739) (lf 8486430125394151096454) (lf 3506497) (lf 286739)) (node (lf 14295408787) (lf 123709622509781) (lf 3539327) (lf 14295408787)) (node (lf 2886000675) (lf 1071984270166769830) (lf 136350717116456) (lf 2886000675)) (node (lf 62125695672361) (lf 3195139) (lf 15033983072) (lf 62125695672361))) (node (node (lf 73735) (lf 7315497029) (lf 3539285) (lf 73735)) (node (lf 118208171548823) (lf 123709622395033) (lf 14227767303) (lf 118208171548823)) (node (lf 30239724216359) (lf 128108474212521) (lf 1032236) (lf 30239724216359)) (node (lf 169328347856932) (lf 3244303) (lf 13422805064) (lf 169328347856932))) (node (node (lf 110512261243017) (lf 62127843385361) (lf 3359079) (lf 110512261243017)) (node (lf 972865490711117960) (lf 69825364451415) (lf 10200907800) (lf 972865490711117960)) (node (lf 1333091880732508168) (lf 132507192058031) (lf 12214337590) (lf 1333091880732508168)) (node (lf 21072592922) (lf 3277089) (lf 123159530176596) (lf 21072592922))) (node (node (lf 14027202705) (lf 1531270608053633044) (lf 3375481) (lf 14027202705)) (node (lf 14966579351) (lf 6913024035) (lf 10201579544) (lf 14966579351)) (node (lf 3288719399) (lf 3080313) (lf 1695808) (lf 3288719399)) (node (lf 1613893) (lf 3522869) (lf 15033417824) (lf 1613893)))) (node (node (node (lf 1335443) (lf 1477220814650114056) (lf 3342663) (lf 1335443)) (node (lf 1237015) (lf 136904298930391) (lf 11275395112) (lf 1237015)) (node (lf 24741763391523) (lf 128108608659657) (lf 524332) (lf 24741763391523)) (node (lf 62126769446929) (lf 3285391) (lf 16107724912) (lf 62126769446929))) (node (node (lf 1122439) (lf 1695823) (lf 3490135) (lf 1122439)) (node (lf 18143619768341) (lf 6376104027) (lf 15033171975) (lf 18143619768341)) (node (lf 56628540137507) (lf 136904835670185) (lf 1597492) (lf 56628540137507)) (node (lf 169328347742228) (lf 3211543) (lf 15033172047) (lf 169328347742228))) (node (node (lf 9961593105864873607174) (lf 8265082710607389065360) (lf 3539303) (lf 9961593105864873607174)) (node (lf 1220749) (lf 122609909481630) (lf 10201096216) (lf 1220749)) (node (lf 792726454291169416) (lf 1657386792662171696) (lf 13893025846) (lf 792726454291169416)) (node (lf 12819218590) (lf 3408169) (lf 136353669906516) (lf 12819218590))) (node (node (lf 3422740499) (lf 14497259668) (lf 3473785) (lf 3422740499)) (node (lf 53330676293663) (lf 15369535652) (lf 11274813480) (lf 53330676293663)) (node (lf 12819243183) (lf 16712007896) (lf 1867840) (lf 12819243183)) (node (lf 117111747322053) (lf 3473719) (lf 1867902) (lf 117111747322053)))) (node (node (node (lf 1089541) (lf 8560262138234951729288) (lf 3162443) (lf 1089541)) (node (lf 47832447000599) (lf 136903762043033) (lf 1105972) (lf 47832447000599)) (node (lf 24741763391493) (lf 136904835915977) (lf 1695788) (lf 24741763391493)) (node (lf 131953275027600) (lf 3416479) (lf 1597566) (lf 131953275027600))) (node (node (lf 1122313) (lf 909391) (lf 3277151) (lf 1122313)) (node (lf 1261025489527668744) (lf 53332555767885) (lf 15436144742) (lf 1261025489527668744)) (node (lf 100617059377319) (lf 1957999) (lf 14227767348) (lf 100617059377319)) (node (lf 1396146124410372118) (lf 3424537) (lf 15436734566) (lf 1396146124410372118))) (node (node (lf 3288604689) (lf 6107603027) (lf 3375473) (lf 3288604689)) (node (lf 6375612447) (lf 1585320401457348640) (lf 13892780056) (lf 6375612447)) (node (lf 1044931881915941000) (lf 132507124957360) (lf 15302311990) (lf 1044931881915941000)) (node (lf 175926222913568) (lf 3260715) (lf 126458199326806) (lf 175926222913568))) (node (node (lf 46730922074131) (lf 1540282755446358086) (lf 3219847) (lf 46730922074131)) (node (lf 53330676293649) (lf 61029808136231) (lf 11274936360) (lf 53330676293649)) (node (lf 16040583343) (lf 16712007896) (lf 1032256) (lf 16040583343)) (node (lf 125908377247941) (lf 3391803) (lf 136355548954736) (lf 125908377247941)))) (node (node (node (lf 10000343173) (lf 1679437) (lf 3342667) (lf 10000343173)) (node (lf 84023517438318590189256710) (lf 136903762026697) (lf 1597575) (lf 84023517438318590189256710)) (node (lf 125905424130181) (lf 132506789388489) (lf 1867820) (lf 125905424130181)) (node (lf 3557187603) (lf 3547567) (lf 15302459464) (lf 3557187603))) (node (node (lf 40133852274697) (lf 1958095) (lf 3490145) (lf 40133852274697)) (node (lf 720660063086346376) (lf 69825498701915) (lf 16644104312) (lf 720660063086346376)) (node (lf 8486322024707295297670) (lf 62129856897071) (lf 15435874356) (lf 8486322024707295297670)) (node (lf 12752183462) (lf 3244315) (lf 16644694136) (lf 12752183462))) (node (node (lf 11879456905) (lf 1744981) (lf 3391859) (lf 11879456905)) (node (lf 12819112095) (lf 123709958062240) (lf 15302066200) (lf 12819112095)) (node (lf 7181017131) (lf 679987) (lf 548928) (lf 7181017131)) (node (lf 680003) (lf 3391797) (lf 15302656096) (lf 680003))) (node (node (lf 46732801155093) (lf 122060287959238) (lf 3408255) (lf 46732801155093)) (node (lf 123705863905425) (lf 130857454854342) (lf 123156577386536) (lf 123705863905425)) (node (lf 35737416622121) (lf 210015244632158) (lf 14228676692) (lf 35737416622121)) (node (lf 56630687899719) (lf 3375425) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 9518817198302440767492) (lf 8486466157489704943750) (lf 3522881) (lf 9518817198302440767492)) (node (lf 10268876933) (lf 119311441764553) (lf 10200743943) (lf 10268876933)) (node (lf 6644129827) (lf 130857387475110) (lf 11275321384) (lf 6644129827)) (node (lf 35737416605713) (lf 3227907) (lf 1867843) (lf 35737416605713))) (node (node (lf 188423) (lf 14027432133) (lf 3359063) (lf 188423)) (node (lf 118209782161559) (lf 136904298930329) (lf 14228185172) (lf 118209782161559)) (node (lf 56628003282983) (lf 136905372803273) (lf 12214255668) (lf 56628003282983)) (node (lf 169328347856916) (lf 3260687) (lf 14227767375) (lf 169328347856916))) (node (node (lf 9731940485) (lf 62128917192721) (lf 3424615) (lf 9731940485)) (node (lf 1269787) (lf 69825364418591) (lf 10200973336) (lf 1269787)) (node (lf 1333091880732491784) (lf 131957436039342) (lf 12214362166) (lf 1333091880732491784)) (node (lf 21072527386) (lf 3227941) (lf 15302557780) (lf 21072527386))) (node (node (lf 1543675923) (lf 12544200348022960848916) (lf 3408249) (lf 1543675923)) (node (lf 14966841503) (lf 13060772241828601151522) (lf 11274649640) (lf 14966841503)) (node (lf 7449485359) (lf 3080313) (lf 14227767360) (lf 7449485359)) (node (lf 46734412161093) (lf 3359031) (lf 15436906598) (lf 46734412161093)))) (node (node (node (lf 1597587) (lf 1477224663142154248) (lf 3424585) (lf 1597587)) (node (lf 30238247673875) (lf 123709622509721) (lf 360455) (lf 30238247673875)) (node (lf 29139809902627) (lf 128108608659625) (lf 1597484) (lf 29139809902627)) (node (lf 91882494582086001678942224) (lf 3293443) (lf 16643981379) (lf 91882494582086001678942224))) (node (node (lf 1237127) (lf 663631) (lf 3178845) (lf 1237127)) (node (lf 1261025489527685140) (lf 6241869851) (lf 15033491552) (lf 1261025489527685140)) (node (lf 56628540203047) (lf 7449960547) (lf 13422362676) (lf 56628540203047)) (node (lf 1499191) (lf 3227927) (lf 1867855) (lf 1499191))) (node (node (lf 1433745) (lf 8855378520966094717072) (lf 3244399) (lf 1433745)) (node (lf 87971266199692) (lf 1843297) (lf 13087473688) (lf 87971266199692)) (node (lf 1044931881915957412) (lf 1657386792661942320) (lf 116560447045686) (lf 1044931881915957412)) (node (lf 175926222913568) (lf 3424553) (lf 14228111444) (lf 175926222913568))) (node (node (lf 84672462880915) (lf 14295793812) (lf 3506553) (lf 84672462880915)) (node (lf 35736342700049) (lf 127558718357668) (lf 11274838056) (lf 35736342700049)) (node (lf 16040468655) (lf 2040040) (lf 15435874368) (lf 16040468655)) (node (lf 125907840344261) (lf 3506487) (lf 131956831289446) (lf 125907840344261)))) (node (node (node (lf 4630585349) (lf 8560262142083443769480) (lf 3195211) (lf 4630585349)) (node (lf 47832446984211) (lf 123709622493385) (lf 12214255623) (lf 47832446984211)) (node (lf 29139809902597) (lf 136904835915945) (lf 14227767340) (lf 29139809902597)) (node (lf 3691421747) (lf 3449251) (lf 116561655005256) (lf 3691421747))) (node (node (lf 22541666164741) (lf 1712335) (lf 3318163) (lf 22541666164741)) (node (lf 119307280507029) (lf 1567305453124927564) (lf 16107044871) (lf 119307280507029)) (node (lf 127005875314855) (lf 62129856929895) (lf 14362001460) (lf 127005875314855)) (node (lf 170427993604118) (lf 3490073) (lf 16107044943) (lf 170427993604118))) (node (node (lf 5436088337) (lf 5704933395) (lf 3457393) (lf 5436088337)) (node (lf 2080595991) (lf 1585320401457250336) (lf 116558433779736) (lf 2080595991)) (node (lf 1400875) (lf 132506722107568) (lf 126456051843126) (lf 1400875)) (node (lf 175926222913568) (lf 3309867) (lf 131955757547606) (lf 175926222913568))) (node (node (lf 46732801122323) (lf 1540282755446358038) (lf 3416479) (lf 46732801122323)) (node (lf 10625756950164884619280) (lf 1612349146651181126) (lf 13892911144) (lf 10625756950164884619280)) (node (lf 8781505959783715651750) (lf 210015244632158) (lf 13423370312) (lf 8781505959783715651750)) (node (lf 125908377182341) (lf 3440955) (lf 16107159664) (lf 125908377182341)))) (node (node (node (lf 11074183301) (lf 5436448837) (lf 3375445) (lf 11074183301)) (node (lf 84023517546408279781031942) (lf 119311307448473) (lf 13422878792) (lf 84023517546408279781031942)) (node (lf 92370051022980) (lf 132506789388457) (lf 15435874348) (lf 92370051022980)) (node (lf 450611) (lf 3383707) (lf 126457259802696) (lf 450611))) (node (node (lf 40134926082057) (lf 62128917192781) (lf 3514795) (lf 40134926082057)) (node (lf 972865490711134356) (lf 69825498701911) (lf 1032199) (lf 972865490711134356)) (node (lf 1384489) (lf 69826572574767) (lf 16107044916) (lf 1384489)) (node (lf 12752183446) (lf 3277083) (lf 1032271) (lf 12752183446))) (node (node (lf 14026940553) (lf 51132995510293) (lf 3424627) (lf 14026940553)) (node (lf 14966595743) (lf 1013431976446263456) (lf 126454038577176) (lf 14966595743)) (node (lf 10994736874783114616866) (lf 203416228479026) (lf 1597504) (lf 10994736874783114616866)) (node (lf 811075) (lf 3424565) (lf 126458870415456) (lf 811075))) (node (node (lf 46732801122309) (lf 122060287959190) (lf 3441023) (lf 46732801122309)) (node (lf 2617548835) (lf 130857454854310) (lf 15302197288) (lf 2617548835)) (node (lf 62126769446959) (lf 210015244632158) (lf 14362001475) (lf 62126769446959)) (node (lf 98531217821735768159698950) (lf 3408193) (lf 98531217821735768159698950) (lf 98531217821735768159698950))))) (node (node (node (node (lf 1597573) (lf 1646665) (lf 3547567) (lf 1597573)) (node (lf 14295441557) (lf 136903762043093) (lf 10201653272) (lf 14295441557)) (node (lf 11208532131) (lf 132506789404901) (lf 426028) (lf 11208532131)) (node (lf 62126769446957) (lf 3252619) (lf 15435874371) (lf 62126769446957))) (node (node (lf 319495) (lf 13758931085) (lf 3424599) (lf 319495)) (node (lf 118209782145171) (lf 136903761928345) (lf 14362001415) (lf 118209782145171)) (node (lf 56628540153895) (lf 136905372803241) (lf 524340) (lf 56628540153895)) (node (lf 1387137825643986964) (lf 3326223) (lf 14228774996) (lf 1387137825643986964))) (node (node (lf 253969) (lf 132506252353741) (lf 3457383) (lf 253969)) (node (lf 1270064574955216914) (lf 105784551419033653416149022) (lf 100065759117336) (lf 1270064574955216914)) (node (lf 97318121824421) (lf 131407076245678) (lf 109963377180726) (lf 97318121824421)) (node (lf 12819284142) (lf 3260711) (lf 126458065109076) (lf 12819284142))) (node (node (lf 1812111379) (lf 1531274456545656852) (lf 3424633) (lf 1812111379)) (node (lf 1318945) (lf 15571132612) (lf 11274715176) (lf 1318945)) (node (lf 7449468971) (lf 3080313) (lf 14362001472) (lf 7449468971)) (node (lf 46734143692805) (lf 3408183) (lf 16107995248) (lf 46734143692805)))) (node (node (node (lf 1597603) (lf 1477224663142137864) (lf 3457353) (lf 1597603)) (node (lf 47830433718291) (lf 136903762043081) (lf 1105964) (lf 47830433718291)) (node (lf 29140078338083) (lf 136905372803303) (lf 13422362668) (lf 29140078338083)) (node (lf 132503030849705) (lf 3326211) (lf 16644595832) (lf 132503030849705))) (node (node (lf 1368199) (lf 647239) (lf 3277149) (lf 1368199)) (node (lf 1261021641035644936) (lf 6376087579) (lf 1867783) (lf 1261021641035644936)) (node (lf 88859811084653856798556166) (lf 7449960491) (lf 647220) (lf 88859811084653856798556166)) (node (lf 170427993702438) (lf 3277079) (lf 1867983) (lf 170427993702438))) (node (node (lf 1433759) (lf 8855446076609906966672) (lf 3285391) (lf 1433759)) (node (lf 2214846491) (lf 53332690051105) (lf 109961363914776) (lf 2214846491)) (node (lf 1044928033423917192) (lf 1657386792527724592) (lf 117659958689846) (lf 1044928033423917192)) (node (lf 21475369008) (lf 3457321) (lf 123159664394326) (lf 21475369008))) (node (node (lf 1220629) (lf 118761551593620) (lf 3539321) (lf 1220629)) (node (lf 53328528744465) (lf 1892455) (lf 13087604776) (lf 53328528744465)) (node (lf 12819226791) (lf 2040024) (lf 16107044928) (lf 12819226791)) (node (lf 125908377215173) (lf 3522871) (lf 136354877866086) (lf 125908377215173)))) (node (node (node (lf 2483200005) (lf 12175328519692063703106) (lf 3244363) (lf 2483200005)) (node (lf 47832447049751) (lf 136904298930389) (lf 524295) (lf 47832447049751)) (node (lf 10773096719422698307588) (lf 128108608430249) (lf 14362001452) (lf 10773096719422698307588)) (node (lf 434227) (lf 3482023) (lf 117661166649416) (lf 434227))) (node (node (lf 40133852209157) (lf 1695943) (lf 3375457) (lf 40133852209157)) (node (lf 119307817394327) (lf 1826911) (lf 16107233392) (lf 119307817394327)) (node (lf 127005875298467) (lf 69826572574827) (lf 15033172020) (lf 127005875298467)) (node (lf 105015642742935) (lf 3522841) (lf 16107823216) (lf 105015642742935))) (node (node (lf 5436219409) (lf 6107619411) (lf 3482023) (lf 5436219409)) (node (lf 6375596059) (lf 1585320401323032608) (lf 117657945423896) (lf 6375596059)) (node (lf 3154485291) (lf 811091) (lf 131953610063926) (lf 3154485291)) (node (lf 565315) (lf 3260721) (lf 136353804124246) (lf 565315))) (node (node (lf 29138736029701) (lf 1540278906820018198) (lf 3359103) (lf 29138736029701)) (node (lf 123705863954585) (lf 1612345298024710182) (lf 116559507521576) (lf 123705863954585)) (node (lf 1450033) (lf 25636626542) (lf 1695811) (lf 1450033)) (node (lf 7822338331541218279556) (lf 3522875) (lf 16644030584) (lf 7822338331541218279556)))) (node (node (node (lf 13221798021) (lf 7315529805) (lf 3391829) (lf 13221798021)) (node (lf 100615582834835) (lf 136903762026649) (lf 1695751) (lf 100615582834835)) (node (lf 1368103) (lf 136904835899593) (lf 16107044908) (lf 1368103)) (node (lf 417827) (lf 3162383) (lf 131954818023496) (lf 417827))) (node (node (lf 92919001325701) (lf 62128917192777) (lf 3195235) (lf 92919001325701)) (node (lf 972861642219094152) (lf 53332690001951) (lf 1106046) (lf 972861642219094152)) (node (lf 26940786663461) (lf 69826438291503) (lf 16643981364) (lf 26940786663461)) (node (lf 12282282134) (lf 3178785) (lf 1695870) (lf 12282282134))) (node (node (lf 11879587985) (lf 1531274456545771588) (lf 3539315) (lf 11879587985)) (node (lf 14966579355) (lf 123709555343520) (lf 131951596797976) (lf 14966579355)) (node (lf 26941055131685) (lf 2039929) (lf 13422362688) (lf 26941055131685)) (node (lf 1614019) (lf 3473717) (lf 131956428636256) (lf 1614019))) (node (node (lf 10182981044251920580612) (lf 118761685827734) (lf 3473791) (lf 10182981044251920580612)) (node (lf 2885984291) (lf 1071984270166769830) (lf 126455112319016) (lf 2885984291)) (node (lf 35737416605737) (lf 3162371) (lf 14362894422) (lf 35737416605737)) (node (lf 127008023060679) (lf 3440961) (lf 127008023060679) (lf 127008023060679))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4840858140891f0c24174448b82b20702243c30f06d511e60ce8157038111d60ca8471034a17fc1f344738332066c1c34471832a06c2008c4b700211186256846088bf121c22f445d8976117222dc49908b5115e249845688d312942bd445589521152227c4b3089d111e25f8446887b122c21e4435891e10d21fcc49d07f10fde11b83f68433128410c41e180620782102c2370409080611b8200840708dc10141fd845e07640fe421989360862007c00f0431001e0038218801b003410c40118b160042230c5830021117e266801088bb163c008445b8aba004222bc52b002111562bf8010889f162400844478b26004221ec4ef002110d6286801087f315d400841e183c200420efc1df00210e3e1fc838e87930fe41e44005886a00121c4c44f07110b9623082e4878b11841e243ad88c20eb21cfc473073d0e0e2398382809711c4025441f88d2107a206c46908190e8e23a83a287e711d41f9442b887a10aa208c43d0821110622b8454887f115c223440f88ae103a1aec45f06b9107e22e835c8747116c1ae42e588820b921cfc43f05c9012e1cf804a871b0e8c0254005871a00121c4c38900090e3e1c78004880f009420f42e383ba0b8a1fbc1e10ced0d060ce81b08133009404c412f804e04ba172c1dd05c90b261198340858f08c416341e983ae07a20fec02903f90276012809c8137009404d41f783be07da126c2350499092e11a824a849f08d41274139805e04e209dc02f027508e611c82c8868b08ec1a242cb84720b2a102c1e1040908060f08200868f08ec1a3420383c2080a06fc23901bd0fc60ff82fa87af0ebc1d2c3a500950f46002867907550e0e1c1800487770fcc23a847a82eb0ccc0ba43a7880e0fda1c2c47907e1017e02f865a839311e41d341c7818e00141c283ba809f072402781c6878718d423143b987ae113c1e1400388e60ee41e880c7000605721edc6b703490d9e03d836707b50efe025839f08e20efa204c11f035d0e061c08408874b113c1d246c7832a1a12362c1ff04f51b0e12882608cd306f40dd80a10cd11b0612882768d7f0c6c17346bd856e09f222cc11b05d10ae612b82b904e5106e0d2845904c10dce1938372842f106c10b46238166188c0d246bb832e069206dc1bf037a05bc06d46b980f602ca109c2a70656010c10942e385c20b8c20b441f8122023430443db87b6107c0d386b786b6098235ac28b06dd0ede04981b0876711a41d9439b87360eda359c29706dd0f9619085ea87430e84025439d87ca0e741fd81d0879f0b7c1128268872f0e5c1e7460b8c1605121e6c46907991ac618382e88d5f05140e9860b8c160f32356c23f01e2083c0e986ab8c161032354c0a504fd0e561ca85ea8d4f01ec07880ac8d3f06240e743958a82065c34f81a3072a17dc2b9852307261414352c32106d90e4e1ed839307fa1a8e0bf81ce8d430c7c1b5469f872a17dc2a0810905d20c8428281110a451a7601e80b28d370a941b74395872a150234cc30d05d11a5e05381be8d2b01ec131461f8c3e19ea233c1350d110e560cb85730a461a542fa8365030e119c1ca83ff039d1a5630f86210346141408485eb0d270c741744691832e1062300c1310375106630083688717085c1c584188d1f048c0d743b5887a0ed2346c60b076503ee0cb862081ef03dc07d468b847e0832344c0a5037d1a1e0ff830b06011a1609381ae8c0318040d24683804a009c0d94617832a185a340c127028111de1b28601034509be14b826e884b01ec0d543a988f210921bfc3210236053a03fc00500fe0dfc23883a8882711dc23c83d8831f063c02843818702104c10b467f867219f615e837a8cf7065c0d1467988e60e0a33bc205062e080206fc0df059109d612882748ceb01ec0d2835b04c517e623285f88ce70fec1ce83f1038519c615e83788cdf0c941b5464d86561932194c3290cdb054408381528cd7065c0d3466982660142333c08704d5199608c814e8cc7193c0d54661832a069a32fc01103be0784109465d832a06ba32dc16b01b7036c0284659826206fa32bc32b06e118761288262880b1874202465586c617ba329c3ab0ca311cc1dc4367872611941b3464f8bfe0ff22bdc57b0021193615083728c970a9c14e85ca87a70ef422783d28c930a9c14885d6878f113c1e346378c6e073a323c30906d5191631a84368c870a1c1b7433b86760cd420ac04b042e0e8423984148c830c641b5463f86120db230bc617039d18f6201843b887a10ea31dc29f06e118e631a84528c6f0ddc312c62508ed1116234844487df0e6c1f7463588f211da319c44508d211f2318c46908cd18be18682fc8c5b0adc1ba462b88fa0fa623483e88c5309d4213c47d08d2109a313c0f103a5189623c83fa87c70e6c1f1462387b611d41d8445987320f8207dc0fb00a10e9e22c835c8723012c1c883a68c4304440d1461f87c618761b3839b08dd186e0f18262884303c40e843998732108230cc29f06dd110e23c84428c2f06bc30ac3fb0c2711e41f24611864e0db2307c3670c1b0744233860b88d20ffa304c00500960e0c23983a0870f00141c2c3870709181e0ca81a48c0b0e6c202460388ea107a20bc005042e0e14230841687bb0e541ee460188ca17fe23a83da8bfb0c4409a815083df07bc13445fb830e073a2fcc3610ae1) (ReplayFast.packedGroup 6 0x8e224cc0eb03a11006220840083230a1c13d418f8322063a225c5ff0c0619d2203c40706b20d5c342834f04e5101e09382f7089611241f7842b0d0a0d6c13941b383f6082c0c0c1e305cd05c613380c503ca10520a1c03d024e1a0424c81b30286044c0c0840682730c0417d8171027118e6145836a869f10ac1f6433b8c720d3211ec34f0696091411e833a8c570674338862b076d1afe29683130a751ade0ce86850c56160a347c33306a118761e183648c1b0f0c1bc40d981a2036416945a783a2033c0e1459f833a1a3a2c9c1db03ae097a219c6830929002e005843309ee13041b4846f07c610f4273458981da0e32219c00b08660da423783e30a6603ec28a44d386d203c4306445f880a1a8a219c00b08660d8c23783e3098a03ec261438b89a6001c1c5443380160d9423783e30c0a10f4293842f8d46141a0c1c1830312142a216c03901da02ca1c5c4d308bd0b1e15882d284c708b4119834c84430984110826285570e2c21782b480970aac02583a5085a10cc16382510c3a098411082b48aaf01a404e83ab0ca2031a271c30b0d6d12a607481d082f705ec0e7449381d2036405642ab84a60aac130443d80f61aea1e8c3d10139107e069837886eb08cc1188374878f076c0ee81c8868b0b041bc408f867a0dda005c00b011e140a066c4f501990c3e19982fc851f107c23e4091833a07441fd8613070a18d41a081af0382070c2c1837906ee0234048816902060abc063812f078e0ef2113c07b0c6d023e27384f7011e1302066c007001e003421e408f89d601ec35d83e107320f641d48197091213cc1b780cd09e2050427d828b09f20944130826303ca079c27e863f09fe07ec13982770556023c17181c8828301ec36c40cd80f61aec1ec8635051e0a8427c86df09f5002e00580cd0ae205fc29040cd8a7e065c27085cb00f606942ff83fd039e15c2062c25305620982044c1ed0d7d00d60b98344801700d42b284d5028217242e28533032e169c18c82e905ce007c28a811d0952002c00780c50112089c06641418a6617140c481410c8e0c3a0a0c1890a2a04440a084350b2a15fc15085c10b8603c40ea83fb0c6a1b7a187c3950b1e171a0a0c3970b1100d601a84e309260c3c1b6814102221b7418c851e8283065c25083e107be0ed41cb85570d96065c25083e1076a0f7c1cb855700f6166c01e8141015e164c2a9455780f60c6418f85570b3e00f40a080af0b27047c04581be861f138c187856b06da0c242c981830d99164e1b683090b260444366c51d032e12841ec86350b06148a2c9c36d06120c7c0cb84a107b20f7c31a8397086a16742c183948937158c24d430f80f61b4418786d70d9a01ec36b86dd0b26109236bc319063e147c2cf86bb02fe04440a246378dae1aea187c30f0d9a18da36fc671072905161ef803d02891b76088851a861f18dc0bb817f0a3e144c1aa82e7044a0c3a011c025004602ba31bc07b0c6d1b6e08884348db31aec07886d78c9e074233bc23f0ced1b561ba81f90da70ccc17d450d8a1a160c2b646d180f6062431bc5930d75124e249855d8a4e14f431b855d0a7918de18c85388abb14e41ca82e70aba08941a88355066605dc31b46cf863215aa366c17f0a351b2e19285e68927149c27181890d96124c34f83fb07fe18d41e686cd0a6e1b3c150852d040200f40a18541023e163c29d837706660c0c18485388d9f0b6c15b837907291b3634f83fb0c6a1b2c29a86710a811576298855c8d9715040c4858f0a76143429684b30a6e0a2c32385388967062407881d3080610ec1ff840d076612ca364c6710a9d1ab617d86ad06011ade0ff868705f61ab60b8834489c7131426d84e309be1a2e18c836c89c7138c264467986ea196e213827289c7062427181890612196c08482e88cef0ce41a684530ce718d42c1421785620acc10b465b8cf6164e2ff83fd039d138e26e84e30b1f073c2c5c6250b05162620081ce8b070ce41bb457f851e1a820d0c31305f900d60d080350ae105161cb814488f3001c23c457b85760b0420a4475807203bc0594435807a051201ac1a1099200d4293430f800e10d201ac56500f615842ad819d0a16044407d847507b20f7c3098035072e1a142b6836d061e15bc0c181448aeb0954130455d801e003400384568937003c006800708b5048e091833d035e083e3158376834306842e584e1041e01ec35d85ff07fa0f4e3518520841f14fc0d0c20f032a15741e984a1094615e42d285150d4604441fd81a10c260e1431a8077093617321e9c3d90bfe184c1fe83b70d0a1a8c0e881cf0a2e147407881890a320f4c28f455d898614ae35183fd0bfe1882250c07b03490f4e145848682bb031c1e9815c89370d0404684a1008e126a286c31309df0a3c1b544cd807a062435643d5847a1052002c00507aa0572107c4c5033a0dbc28385330d460fec1ff84030c260ecc206843b076e1a1429a853b051e0a2c296853701e2083c29e84b7861e0db2259c0f1041d10d6006800f08690fc606386530135097619983f0841f00f411f869d041e097416b44a982fe19cc0e7449b833a126c1a0445f801e003422f449b893606ba252c03d0d15126e091849a894306740e081c306f2056424ec2af038d11e6007800d08b900d601c8035033a184c1c281af08f2126e09084068933)) (q (ReplayFast.packedGroup 6 0x19a603b81ce8ccb1bf40fb801f0d6116fe15e85b38ce2109c13a40cf819e04d42d985bf05120a7410086eb0bd1193e31a8670862304d418883008b7f04d434485b30b96178415483170b66175c12885f7057a04d418081f9013916ce09a87170e05033e2d980cf0b7d18f625b821709f9033e38b80cf096e085c2f540cf8e2e033c25b82170bb518ee34f864f0cf5033e38b80cf067712dc10b8538819f1c5c06782d1896e15ac10bc3090d59033e14f82a70c7613e427b8251057a13c424484ed09e612dc280823f0676065c338848308f612041d383a3087607040e1833105aa0b4406780f3042d18ee14f81ad015212dc2da85d50d3e0ff42ff867b0212123c2e845b5832e0af43388483090218141f183a7085605ec0e8869f0b4e03cc2da84b50b920e9413a83af0dd21aea31cc671090618141f183a70c4b07440e786bb0cf6188603a807d00ed02de05b80de8bfb020404284548b7f16cc2f085710bee140c2eb8671090618141e945bb8c4a19c2080c251032e19c4241847b0c0a0f8c1d383a302f6074435d81a30b4e040407980750cf916ce149853f0ae2140c2d7c521072704441c943bf80ea01da1c9c3930cf5064e0cb81c307ea0e141f983dd07f611ec0d1817b03a20d141df871481bf03e406d40a7814e01b406f81928aef07cc37e456380ce01da2abc6210a1506e609a81b88a970a2433340a3817a030c051804100a114c6033807e862b02ec042808108b904de0c785fc80bf04dc180404582621992010c11b008a008200dc03f003602fc02f801d02950c161b883150656080a134c1f304d10bf608f81f90e1500c6182803105f9086606a8556801b042433d4007801a001c007846083eb001c08e41f383ea07cc10c800d001e077a044c08907ed09ee101827a89eb061c313422b81e218f40e8418f8456063a003c22b000d0036115800c801f08ac007405f8456017a1c7c22b0cd1036e11580da81ef08ac07b4051845601420fec38f03f9017602e806302a10a1614281ee88170c6431c440183fe0c4c18042358bde175c2d086870bd108ae11a85bb04560da211dc3150c7508de20081d2846b08ec35285ae845714c411a84630c6a08ec115854b046e16fa115c2350ac611bc30281cf02fa062c1f184630c261bec115860680ef03ac03b42378b0616cc09a8236871f0e3c205423b847613d224fc1fb04e508ae00b8577093e08ac0e884710cba019406880fd0c1108ee11d85628e5f1874338472786d219cc231423b847616ec11a81890e5508ee11d85628b6f039c005423b8b7e08ec11a85138312163a200c401069908ee2d98727061216ba11ac5af0b6e144c11d823506320d42396c0790741144e28985b7046a08ec1a8472b880a073a289c5bb06c211bc2db85630a2618142d7831d0d4613d211bc23704760c12394c19d035d1c9e11b823b05f50f562f283d50bb5016e08c832100b50a2e150828b04011c962e2807b09b50f061e080f48e47164c03a83828e4314f438fc18909cd1c7627d81890bbd1c6e2b4856f0abe15cc0dd856c8cb713ec27884f90cb613fa38cc53d0b0614ea364c6c90aa11c5e14982a70401196e28081bb0a090f0e039857481630f0c338409d8cb619c201cc09d01de00e405846ef874a0ebc04e457b8cde17221dfc115021a0e1a187c3bf01e9099623e837884c7047c187417184ca05c2025c231009508f6131823c848b08cc377422d845a091223cc2310af507c608d81f081b700bc06d43f78b7611e2018c03107ed08160188204840700c4101471581e60e3210bc391042d1c4e11f8208873b0e7432e47118a5a06ec29a43d58b3606ec2e842ed8752110c1ea827683e30c8c0f882ec8e1f04d4375c30d0601111631a8376840300c41004241857a0b520ddc3390889064e0538280829b090407982d681cb0394140402f805a00bc0df405b829a016c0c940e1826a0bf40dd81bf01c21baa386c33f06ed0a3e338819d051d1c2e19982fe8e1315940c385148e0f0d141d0413b8cda04ea132c1db03ae099203bc0f3038203fc0b08608806f01dc01b80b2829f04dc0df401b817a006c060405b829a016c0a74035806a06ea382c135062a0bf2381c31506011c0618a8370888b07ec15e844506ae19e237fc60d06c50c0e18b81ff06051bf618382e683d300540f446fb832a068a37cc62508411bde1ad827685a70de432282d28deb022c13e407980e601e41c1413f832a18141f183ef027e073a107c30105f6047c199820f0cb91bce1908370827f06bc09f81a28de3039c05d447387420e341c1847300e2069212bc25705860ce40fd86788ddf0cf419b84148d1b074434680b08ddb0c5418146eb82e6072a319c5830c660be2374c06501311b9e0fd820c8c2f01bc13542d5847e0b520c8c11f030e185a071c27f01c60642372c3e908fa19c231ec63d05a918a60df808b0c520dea19dc33d02fa0cec1bd46e384a209ca1eac35705e9091612283d48dc30c641738225068f0d541a8816d068d13be19284ee8dbf0c0408381388dbb0c541b646d98c7a074a33ec07d0c11111617a844508fa19f236bc3090c710b2e14b836a81bb0b6406e82ca8da307241ec46cd863e0b9a365c0f1031200f405983b307fe074a203c1fb080d1856342861503a5112621584488d03062421a4239850e09ec13f80e381c6) (ReplayFast.packedGroup 6 0x181406781cb001a096c15480df0ae6010c098809f00b6111c29185fb039e17d40bb832880b707c42f5400d85260a442fb820306c211bc30280a504e6029432c80a70176111a004c00d0012072c016c36d0642176a009c1bf026601b2004c00d0396033c00480b50cb2004c0428081089d004e15380130023021404083f9037618440084013852617f2004c0090116003414f8293019e004c2e385bf0ba5004e00480b90142027c016800d053e0a9c0e5801300b616540dd85c9064e063c336815308d2046c2e2405b857a022c2d940138172028404f802d054e0a4c009805b0c0211542cb81510192054a0a8c11b0ba103260bb818f0cee175202dc02d036e05440b5818f0ba2016c1bf845480270c842e840098396004c0df813300120394036c051019201b2082c7110a79004e0e5800d0cb20a7c14980cf07aa14ec25885870b62171c2e9844f032e09442df82bd0ce2004c0b7848308f60acc15883a70746070c0e08331020a01a420b43d5801a072c32c829f054e0a4c05b803f08aa11a404e83f881ab120421586e281330f542f3400d813215a42f080cf0bba072c29b836508c60ea406a808b014a028405c85cf001a0a742e18275058a15a41b2846f0c0a118c31a84ab0b5602a40e8870d0dd111760e881cf00a605e4187400d8b9e178429b836508de0f8c2318443075212b42cc81fb04ee0bb41ab833905ee177c08f818f001a052a06ac5e106ca11bc1f180d501be17841b2846f0c0a1174021813088bb17841b2846f07c6118c1c282a90503096c25585810152065c33d81c30d76070407f853081ab0d9423783e30c0a0a4410180d501bf01bc35d40d58cb2029c23080bb807e04c205bc0df017502660678099016e0adc15e8567014a0a441018280816f026437f8570813302dc22e853f0b960a2422f80cf0bde192c2d081fb057a06b40548671032e120c24083a70856070c13c82b900d2035406386530131117628280a50dfe08c415e845c8a0b02dc2828291053a1cbc2e045058dfe0af411882b7019e080c140845d8a6a115e253857d062b065c20c847706ca0b4e00b819708c611bc1c28605038607442b181ce826302ec07381d081cb010407c80ba816f039405b808b026216fc324413181ca0a441b2846308de0e141d4860507c60764014860d04620af429a81970c4902de0e580e500860b4c0df80b702620c52169c1cb008606fc09880b7017601bc040808508ad039606781cb04b60aa405280e504e701bc0408085037e04c422b845c81cb096c154820301c906f637f85ee82df113c01f80bb01ce0b4a072c0a5005e06f40df80b702de02ec02080e500a1072e06781cb04e615c414982a70ace1c6c1e9c68b0ad509ce0e580cf04e6178c2f085dd07a61a2c2ed43db8da219ea1e9c5df0e3a163a139c1cb019e09cc29f85410a760a4c15387110ab909ce1ca81cb019e09cc28184ff05260a9c14f84f909e213dc04ec2bd04a207ec04e43178bfe180c1ed4273839609cc18b845f0ce2120c30283e3074e0f4c14f870288bf175c14f85c0862f09cc0e58317054e19242dc858d0972065c31c431784b606b405482a9062e00942df84a6862f0e4c28b819704b619c412885b5090611ec1d1860507c60e9c0ee868b03a2073c35d867b0b5a1882139c1cb052616ba0ecc1d903b615f415e827283971cdc39983170396029423381cb014a0d8c231863508be1c520e5c1cb0e650cfe0cb81d102f61c8a18bc5410a0a0d9423783e30d0d072e1ca81cb019e06b4054833f053a0da423183a90d2213fc27384f3091213c427c81fb057a0c5c13c469188de181423186350d461c5219fc1cb067e119e39784f8867f033c1b284630c6a19c41b284650c0611bc1f1860508c618d429a84a70b5217042e9867b068a074435d83790e1a1a4218bc36308de18142318635093201ac1d7849906f6074419f80f307490c4618d82e8839706fc06781bd02de0a4410180e5039505ce0b98030829f05fc0ea40cf819e053c2b485730d5a119c39c414f819e1cec2f1853706ca11bc30284630c6a0e1425585ab0d5a02a418b814f04020c442ef819703a2023c391414f826a029434b814f08c20744042803f0de11cee06786ad072a0d942378605062e118c31a813508ce080437586710ba114c600b8530862f04d4021831702a205dc0e747398e5e159a356c6ad019e1cde275852706ca11bc1f180fb0a151cd633885668d5b033c35687338a6e0d94398c46f0c0a13ec0bd8463070a12ac2d580a9032e0744391c5a70dd3073c029830e80d71ba404c806b08311b8e15e86e28e1718d4338857c8053009401486c1094d1c0e38184f68d5b1ab4067870b09ce117c283470b86ca118c23783850c6a18141f187230e161412391c6870e060a2407d87158ce2145a058c369016214d2385c4f7051219c427c47038b4a15e4251819703a219ec35d81c3039e04542b146ad8cfa033a1dfc1d10cf61aec0e78115077d19f61b2846f07c619f42a085050d0f03ec291467d86ca11bc302867d085e139a33ec36508de0f8c3028463070a19f427281970cf607040af81ce8cfb0d9423783e30cfa0d94237860502f6119430183e308c618d40e8867b0d460d1435d837506f203cc086848d059e1a1a348c0f3059e045408686878e460e8233ec11500fa06aa22bc69108ad))) (q (q (ReplayFast.packedGroup 6 0x80c022827f06f2022c24183ef08e103560538728817f0394035802f017e035424183790ce20adc2e080df0b9215ec24381310b8d037e06f869e81ab067430283ef0d0a171c243869f0b9102fe072802f01aa048c15e8535056e02fc30983fb085d048e06a82bd05820aec11880e50152065409f848306ee048c099802706821ca42cf8685024204dc1ae81db04aa0fc40c94137865a0b24172844c8267065429583e70c2617fc1f983fb0d761bec0e181c102f601d4086832f02b9048e0ca852b0d3e18ec091833707f6043408a8613070a0f1c013834103860704034800482630adc177827a81ab03941bc80d50905046e1008032820f197437182fd06f5040611782330b521b8c213837a816302c425340fd8d8e0ce41f4847d06f50396004852507261422050c255083501ae03584eb0012028206fc3fb0c2602fe37a8340814f0fa4132406b814e01ac05f836508de0356302813f085d02fe29f8521032a14aa042c1ff0616138c36f831080d70024042403f83121b6416a4027804a009c0da402f80d615a427d802f053e00fc2f0409f85ce0894125406b805e0a7c03582890133159c397857080d700bc144829f00d6119c281406b801200bc14f8289013e037c15e80bf0dfe14fa028c1f304d900be004802f0ad2014438b85370aa213ec03585dd0066176a028c02f005100fe1b2846f0c0a118c1c284ab0b5602a419f8536805f026438b82a7052600bc27b863d008900be04c82a7001200bc14985430e2e149c2af85670aca0b44028856c80670c24019402f805e1c5c1538293007e17042ca82bd080e171c25b82170b8900fe06a867109061204302842b0d46076401f40d58a6a0e4c28b40bf8ce204fc24140b5867614ea058c6e50d0500be149854f005e153204cc09909d6029e05a85028133002404c80a18a86149c2b8836508de0f8c0ca85568133026429980a70b95026633e8098813f1564397854e813316bc29f40858a4a02062ac807f892a15142a4831480d71b1c30983fb00b31a8c28c405584c60dda028c1fb0d8e0d3c371404589e213e404e84fe807f141c2468511020100ce09c8301020e123a017c525092a15142a4810080430ccc08f82fe80270cbc23c4011802e03f403f4009872a002401080130e021bcc00885da80371bcc29c40118042004402180090042016400986f306e60262008c0090cce002401080130cae00240108013005e0164008808b0de6174415e86710b7e12042e3842b04ea04ca008c11b040a02fc32c80850bfa113c0ef82130021004e01080090026178429b803306c612b400d803f0ad211bc30284ad0102028409b85df008317ec28c403f826a12b401f8041037e027c050846100a205cc30040338026178429b836308c611bc1c283e30502002401080590026173c2ee84ad006601142ed40338012004c2b485e10a6e170c37f82c504a20d8c236841108de181423183a9035a02a42cc81fb04ee022c0408033041a07440358055075a0f02040c0bf018201bc07386368027004c004802101aa00bc00d8135010206fc2eb808b0b7e199c2e5408181620d8c23186350ce2039200dc135014a1aa434b81b90cb2006c0f0405980b20204098413384f207ec2ca40df8bae037c29a40d5804200bc00480d5008a17a429c85ad095e161418a4131814a01643548659010a0782022c04302360c8c02281f10cbd046e04f8081017d035600482030d52199c06a8105816214fa06ac0e5057a06f407280d50e5e168206ac0e503f61cbc33880d50b9503962eb80df8b52115a06dc1050a7501b6036851c819f19ec1ec83dd070a0ffc19f40c9832e0f6a010c00906de0082036c5170a1e06ec28f4021804200a62f083630a6e1cc42b440218042004e2b8836508c618d439a800900250086014806d004102ee08886630d45008601485cb0a0614fc25c858d0b72002408080210bae120c009c0a5002502d6273848909da13cc18a402986c602d4014806f08c611bc31a83e30d76016a05cc33306f502d6052800906c602d4231402986ca00a4273848909da13cc05bc46f07c602e2014c36508c618d405b805b001209ac014405b8ce214d2014c4630752016c01481d908de18d41ba802081731aec169867a80b7016c29940b788c6002405280b58c6a004a036c0870012096c03640a780b60d8a02cc0a5017e02f402c80da80db09ac2e5405b88de0f8c3028463070a1c0a010c1970c0a0f8c1d383be80271af41bc400d85760b1a004c0cf039600242f185730be200342ec805b002602d404280810cb2111a009c2a70b4607ec14f85cd0026022c05c86c10852103c1f285eb0142027c25f8045088e046c1bf8153036e063c1c785f50042078c38940138cb212fc07280b7007e004c223405b8012150400485730bc617dc06781cb001a17642f8805b0b9a0a742d180a7010e01b2053c5f706ca118c1d485f10b9a0a742d181fb057211ac220846d0822110c04580a1017209e413b82ed057e0d6c1ab82f7023e029c2f885a303f612fc2de8591097a052c0bb818f0bea08fc11e8713066a1b9c111838103d1029e084847680db0d9423183a903f60ae4236841108de0f8c302844303f616f42c884bd015204c4019820b041a19ec35d821d003201b412c806504ed01b6171807f01fa0bda02dc0090ae617dc1b2846f07c6) (ReplayFast.packedGroup 6 0x18d438480f10022163c33883770b820ccc023854d008604f404840478b8e1c141c984f6808715340ca84d509ee044405d86810c2a16542e380850e4900b60088001005a1364023851909b201ec21e819707b20f841ee8385076a0e641ff81c10386055c2ef84ab0b56184427d817f085a07340748391074a10c41de804900860982024c25304aa031a023c519008b10f41ee83ff0bf5010e11082ad056900b60a0802c805f0b04122402d802200042618393098200b430884de805b061c2fd858f07f6137431a867106ee029c1998705098d0046000801109c217840a085ca8053066c04e40118002004426c85c300370d9423783e308790046000836508de11941cd86030022006c26983650002134405b401b83b6075c2bc86950995004601284a30d4e1212000c001072900262c1858f0906062c0be8605074e07442d3830e80030044004802d0001002600885e1002214dc0088569001215441b284630c2612ac2d580a908e219741b2846f0c0a073c0e8816300a6034418740118022006c0008009005e159c021829f04760dcc18280290e35010e0088099005f152c00d402b83f60c342f7401180360004004801100560a7c11d8373060a009c01480da8057006c333801b00220a240824011803618640084029853e010c1958213042a07ac0174027860a038a008c0110cce006a008c0270036096c14480a90022021c02885e88023065405883650832118c23786130e160f8c32e84710df6019400840278012020200dc02900361594000802700560dcc2e487010b8e1594384858e80570a4c2e08533032a145433884830c0a0e9c0e781c102be01aa00dc02b003500be127804d00c604ec02e401b8036000401386f30ad500ae00d8001004e0a4c15385670c221b7438d401b80520004013802f0e02006c102804506e6011c29a80430656084c2df82150116089412780f90181006e0008027005200bc004801b06e2065413880a9009e00aa017c0a905260a9c38b802f008f14d4296805b090210ac37181fb016900ae05383d907f61aec0e881cf00de039c0bb80c3017a00ac0a4808b014611c41f383e907e611f40e0837702aa05d2022c0a9005f0654058802f057a094408b867102020a3c04a848303ba18141f183a70d7601f404d402f832a02c42d4857d014e0f641fd86bb0cf6074424c81cf00fa01d4079807707ea0fcc1f4847b08e2015c32e4027804e15942e585a50af2128c18a8532804f009c2938027005215c41b284630c6a19c428580550acd009e01480a9004e14fc24883630c1e1cbc231846501d603cc30986350c06067437f82cf0089009e01480010152009c03f85b90b1a12e429080a10c6a19c40534027832a02740138117012e1cbc0178520804f009c0238520804f065420c807d004d01160d78049036100be15e84b90b1a16e40228613075218d4017865d0dc60dec17985ef061a17a2053c1950c260e1431a847103860d141bc8069055e0fc2050c3d907f6181c24c80750089026e0e886690cf5011e25c858d0b72065404e804707f612640224047832a027425c85b90c2618d4238865d01360ff42018317087601f4023409b839e12640c2817907ae026a023c11f097216342dc80d9008e015c095814d0469027603a80a080af011c04d812907ad009e1b184630c6a0dd4309865d08e2009c236843b08ca180c23786050b26037c06c809b008e0ebc09483a501e6074c02b82d680ff183c16786fe80930dd403f82610092039203fc37500ca026c024c3af074a05a41bb404787120e0c1d7809b0092011c383406b8cf6104c33840558ae20d942318613032a11c4138857106ca11bc1f184630c6a125c2ad80a90832068c03e8075021e0e241d78345013501161ec83fb0c0e1bec0e7807d021e06140bc8608805f0af430983a90c6a041c32e86e306f60bcc2f7402980520004004802f05260a9c2a785530a8e153431f809d0aa900be379855280530024292855900fe150a000c0010bb600a400084fb0012154401780450c8e1adc2ee40458c82177a014c001005100ce1fd86350d91000601786670002149c035800109d600242a1802f00aa01142b380330ade121c2b6812701a900ce2a1856509d603f42b680330abe0c4c12880a7023e19741f683e9085611f436a86e2814f0c4c0d08301066607e433c4045801200bc035800100aa00cc2af80bf00020024017806b00aa00cc2af84eb014e150a019c04509d6150c07e823f0ada15ac184803303f2048c1f5847f0cba098c1bd405589d6150c15b82bd0ace011435b80550ada1b142af405589d6150c35b823f0ada15ac184803303f2048c1f5847f00a9048e207818104110156184854300aa197208bc6e508e1041e30983a90c6a041a05fc66f0add029e07e856d0802047c053865c808b15bc367836a800302fc004806b005e000427382b7057a13e408b85010246184c1fd8044824713a437a8470822f121c1b5832504f5000605f84e700d602fc017800109fe121c280837909061814022c5fb09c9000605f84f7001213a40ca806b091213cc01780a9008a140419c837b090611ec240860507c60fbc21585fb08e21974096812b03a203ac079838d075a0f1407280010dc60bc41d140018136000403a81170cc1039612882550135037e03a8574808b13dc177836b064a)) (q (ReplayFast.packedGroup 6 0x6c26f838b041e1b8200dc00909aa00c4263829709b20a6c1438201003613743758191098500c614d828704020a5c26c861109be006c26e8135006900b6016836b09b6190418484df0a261372016c00909aa0a5c14384d909ae19c424186050d46130a011c69b0001006e143829b09ae06ec2674015833a184c1c286350e5207041bb8169065e015416483c908a1000e018801500f6006c00a8009006212e42dc843d044e01140cb83d901d20e1431a81c10386023c1bb8379055e002c19b8002802b00c4054834904b6008c1b2872708c611bc29d86130c6a18141bb83330036005401680ab06820194292402d8c1e008a00ac7210029008e004853e803700c41b2846f0736008c018836508de181401684630c6a1194301839b001a0b3400d403180a2003416680310bf6073c0e88511091a14240c5817d033a0c3c03b807280c718140e74055833a01543944031806201461fd83fd07fe0e1431a85ff0c62018c318836500a2002425c858d032e1aec33d83790382070c03e80ff00d5018e00483650a7d00c6004800d059a00c40e7818b02fa018c2fd836308c618d4039c375091a017a031c1d1097216e403c403180c601cc004853f06920d8c231863506ee1c6419981350d1200c2039c073080a00341668075039e074434f818b02fa13cc2448079861e01740cb837900ef0eec2d340758e3e073a039c00d059a002428184b90b1a16e429f869f019e065c1fd83fd021a04541c286350bfe070c1bc805100d7035c24e4065826a18bc29c4063801a0b3400484e106ca1344242846308de18d4302808f00bf0de402ec1d1039e014c02e4027850e009a028c075009b066c0d2401b86f2124c00d402d81da062c0e9401b86ee0de419e804a801300243528009005a179400d86110bcd00b636e80088037003429c825b0b5a12bc004864d0d361ad42cd84db0e4a174412b825103f619cc1ec841d084a19d411080190099002e074802c8013014434580510036003412d84e7001202a4005400989ce14042798489059a13041528647001213fa028c4fd0037003400d804385420dba00dc01b008602a412d800b8016039c1134043801a096c29c8043005e14f4390858f0a75010e18c840b04020ba4173801f03ee1b8408d805f0239006e0358043003500be028864680370034017806300ca006c035c69b0019006e26f801b098d019636b811a80c7003434d84da805f003434d836f005e0a2c26e821709b50176069830e80af03a42c440558382040c09740518516085a004c1970011013e18e82e6809b0ce42c18483090211fc1d3842b087e1b0417a835905c601a40e1403b84a2127a01ac0350dd900be017804309bd00be00686b509ae0dbc15084cf03f6094426084d1099612140c483390ce6114c02681bf0c52022c162802f0d820494214843f0075013619c81fb023e18ca021c68b09b500ee0fd833904ae0d341a582f5043e090c1708414805f0ce40fd86c108920be2006c00d04b6004429b402d81da0e8200ac5b703a5003612d801100021314017800104b60044262800d0086139a006c00104b6004400a84c501e214bc29484910a0e044c08584210a720fec1ff8403070a18d41d9843b0ce20ddc02d8345001a00b434e857f0a5900b60398079038e0eac0e181c5033a059c0164039811a071a016c0390741005612d8014804b009437740158022005401684e70076010e30885390a6e14f427380f10642141c0c380910b1e1494070853a8077004429b8015005f03c4307853e805b0054008853701e204f4016802f0e4214f40ea84b307f618d4296853d00b6160c1bb87190d7e0972017c50702fe1a8c1fd83ff0c6a0f3402d84ef086a14b2016c015002214dc078853f06ca11bc302814f0a0d006e35b84dc802b004400084c480270d9423783e30cd500460088013003600542b781090ad60c64174401b800200442b480130992159403d801500360acc158802d09d6065c21e83d907c2184c31a83b5007500b6088850a803701ec24b855b0ac20c5c1d8843908f6010c21183e30942181c0cc83790a860ddc160804d067a13ac08a802c802b004400085650992006c2b840138022000426485690aca005421283d907c20e1431a802f0ade004c30884ea80270ed403d84970ab611d402782b3032e07041bc837702ce004a027c07b076a11d41cc80c5092e158413083c306b60de41bb82c10386070406381670ca20e82017c001099210941ec86350ad2005401784eb009e06540268542809f00bc27585690002132403d8015084a0f8421d83d90c6a0e6402182b3018a0ed4309803b8ce201342b38543081200ea017c5690002132403d8015084a0f8421d83d90c6a0e6402182b3018a0ed424b855b08ea00ba01dc4970ab6160c1bc8377005e15b41678333060602cc01d855e8087031424b855b0ac20de41bb82c1067a0cdc021822d0abe0b5c0778170809b0ddc2c183330e0a15b2017c377005e0de2021c6c30a1a159a00ac07b092e156c2b8836506ce118c23784650c6a0f8c1cd8603034e19841ad819903360de4338869505820b3c35c80ad002a0f42016c47508e500460088001005a13542e180f1008617240e883fb0c6a19c41bb85c10666171418c857f06a20d4c031809e808f024c08b4043800200b426a85150b8613d41ff83cd07f6) (q (ReplayFast.packedGroup 6 0x56005836508de181423186350006000416681cf06ea05e400a84b500bd00562378605039e05dc231863506ea074400a8001059a107c1bb845d0666122418e83528023118c23786350c0a004200ac00b00020b3425785ad06ca118c23786350c0a146c22e841f03a100461bb81cf03a20594029841f031a0ee407a40018002003426a400b8016005400882850012006c0058015002200642f080650bad006614a81ee802b002c00485cb000617cc04480118bd2002600a80110012190c03640158016005414d86a10032006c03285d0803300442ed40158022014400d806500121702008c0430017006c003853f0b4212e42c6819700161784078842107f60ffc1c286350766070c0e0834506f200dc15d80110a4205640e3401180e201a4056400b8032005400d80070a7e172c00880030be6002c2818197087a0f641f083850732070429082cd0a7e172c03d85b90b1a056c2f4804f0d26078c00f869504ce07dc129821b0555002e003853f0036172c03d85a1003209c42dc84b90b1a00f40cb843d0c460f641f083df01d203b43098385076a0e5c0e081c3015e01a4290815b02ae05640058025028619441cf80490391005614182690029009e0cf848a8033001c00c8520804307cc11480cb04d9006600a80070032009c01085f303e6013a010c019000e005410085d70b42006c2fd81870b1e0fec2f780210e1e1562013c0070a7e005400d85d70b96000c128843d00f617cc1f0804f0732186a00cc0070a7e168400d8503007a1a8c0bf81110c1500562f48007800e006400a86b5004d0056003801b002a00a43088201006200bc015802d006601ac0cb8551076e184c1fd80408067173c2a7803501e20e7408f86ea805708043878035006600aa01ac5cf0ba6162c21040338bf60fec2018635087600cc07882bd0cfe0b542ce40338ce61772014c007002a0c841658018802b001c09e801b005200d40198349005a00ec0cb85db01e210841fd83ff0c260e1431a870b076610cc0e186c9068a0de401b82af073a00541a0812b007100ee29a85370c561492019c13d0062176c0788421012200ca01ac2010c2200c42ed842107f618d42c1867106ee174c19981350dd900be296853701e2016c3228034805b151c2968597008e1662014c6b30033001c352803e800f001c00c8029001200b427b40298032001c014802d850e09a2014c0190d1600a4004806c805300bc00480610b91006627e80190052001c01f8287090e00b2014c01b000e00642f380290b360a1c135806f0d96176a014c5e70006171200cc6b5000f006c02a800709f2002427b801900c601d200cc007001213dc03b84fb01e200a2003c2010012011403680190aee001c210803b07f6193c2cb40078dc2001a01dc03b00ca00f418c805907f60ffc31a840d03660ddc36985dc807700f42be84a70a6a173c0cb80f108421a341fd83ff070a18d41d981c306f20d1401b82af00d2071c10c81210739006601880190b2e16642dd869e8063175403285de803300ec34f80190a260fec1ff8635079a19c401885dc808b1a2c0228077852e09a2022c0090402011410b806080c70a5c32040618a26171a014c4f909f60af427882010a02196c16a830905f610dc31a80b88033062401e857d094e173c078823f0052133436586af046e0064038810d067207f202ac01b0b36002402a806109f213dc031807589f6019637c867080c70a5c03280cc80c3018403180f10a6e0e4c28c406383a20fec31a80630ba101b6008853280cb091c06e83ce80c300f400485c5052e018407382db056e0de424186050d46146a030c06103a1015602a85e700ca13e427d806b847e0af411540658ba21a7c1fd863500c719c42ed40558012015427384f7052e018c07382db056e0de424183e30c2e1aea031c2970c2e18da02ac03d007e179c14b818900aa039c16d82b706f2018c2414061852e0ffc1d986170165015614b81d307f60ffc31a83b306f202cc15b806f05b60b64137822500c20932028c0090b85011600485c8807f00242e2403b8a6a14dc15e80f1007d00d629a82410a6d00b61018238805701b428c4021805a00ac016802103f617ba016c093005900c63408109091d00b630983a90dee0eda014c189094a1aac31340218126184c22280210369006e00d84e10052000414c86668053006c29f85cb000617cc016802902121a4c28181110a4100a600d802d0b96000c2f9853f09c2000425d867b07b218d401482a3063609241aa835102da0ccc07b862d05b900a600d802d0b96000c2f984e1000200a418e8693009e11640fb824706aa0d441a38147006200d43754029803614fc27080010b96000c2f9867b07b2184c01685030052156436385ef060e1994358824706a21b7c0188035851a0802014c01b0a7e138400085cb000617cc33d83d9070a00b416685b90b1a00d41ac802907ee086c0e181c1055a0cc415540298b420f6431a85cb008a0d5c1f0839907b20ea42dc84b90052097c0f181e503ce1bf42f7803b05860b8a01ac01b0a7e138400085cb000617cc33d83d90c6a00b401a80458bae0a3405286a904fa080c15b83070cca0df4123868e806b006c2e582510036032429f403189760d0c07b82de805b17a400dc02306de00b426084c500121354143829b040200c426384db0642) (ReplayFast.packedGroup 5 0x10ad60e5425785850a72002c0048003000e0012004c4af0b0a0e54007836300120032005c00b001a0d8a007c5eb001615aa006c19708c611bc1c286350c0a00441bc8019002500260cb846308de0e1430283e30382073c0e8867b0d76006c0b080ff003a005c1c340058b8a000600086a500020d7c1ca8009000e1594000835f072a0024293800106be0e5400484eb000a00ac007800106be0e540048197000a042400a81830abe003401184c8801f009c000c0010ae20014084861f0a4d00061ca800f000e0004299401d8052015a009c02900b9004601480b6801f0e5400580050212187a006c07b028a06a2002c395000a002c003856500260ba418f8005072a002c2af800f000a0e5400584eb001a004c174831905d6078c00283950016008c2b784c908960f2c0084013800a00b2007c395000a002c2b8832105d100361ca80050016149a002c00d0e6e0034003839506c6118c23783850c6a0f8c0008533094615e427b81970cf61aec1c98004801b003c349800d0729003e3498007072a00042e48727003d003600f87270add001e0f982eb00260424003802d001a187c273400d800e07cc136806f021200b4006836908de18141f181ab085d001e0078207072a0d7c003800c801f07cc173800f03e60e54296819704da157c03784190015003e0f982eb003a009400782690422008200ec01d04d900960f982eb023a004e0f982e703e60bac18e8025064207cc1ca826d005a004c393853c802704240378012805b0e5400585708057003c0fa40298ac200a400585bc805316f430e8374801b07cc006402783da1b3200fc699003d0096186801e8003000c000401f804a13fc01385ff08ca007a013c51d01f614ea012c56d004a007c23783e3004d007e00f8654804f14ec33d81090d261792012c01f0bde17b41b2846308de0e1431a860507c617ec29d85870962065c35d867b000a0e5200fc35f0ada002c2f8401b80e20132002c019002e07040e18377065e03fc0338004802b0f4c2b7400d84da003417540118a16060c36d400d80de149c084800d035617fc2fc400d802215ac00684eb0a4e01bc084801b0356157c1ef8397002900462b7856b0aee004200dc29b0d410046370849a801b004400e800c803307040b38376802b042404384c9030610d2008c1190ad50036041845a80070e54005836508ca180c23783e30c0a118c31a8385001a0b3421e84a906ea073c0e88377092214a4283805302ca000c013872c8007012c1bc40018006002c000801106ca118c23786350c0a05ec16680728023000c0bf872b0015000e00a800b06ca000c00082cd0021)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 5 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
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
  have u128 := (R u126 (R u125 (R u94 Z3188 94) 125) 126)
  have u118 := (R u126 (R u125 (R u94 Z3193 94) 125) 126)
  have u110 := (R u126 (R u125 (R u94 Z3194 94) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1813,Z3617,(R u1 Z5 1)⟩,⟨(R u78 Z467 78),(R (R Z2222 u105 105) u123 123),Z3885,(R u78 Z467 78)⟩,⟨(R u1 Z821 1),(R (R Z2644 u113 113) u123 123),Z3995,(R u1 Z821 1)⟩,⟨Z1194,Z3318,Z4089,Z1194⟩⟩,⟨⟨Z87,(R u37 Z1910 37),Z3713,Z87⟩,⟨Z525,Z2266,Z3920,Z525⟩,⟨Z919,Z2688,(R Z4014 u86 86),Z919⟩,⟨(R (R Z1309 u28 28) u30 30),Z3384,Z4111,(R (R Z1309 u28 28) u30 30)⟩⟩,⟨⟨Z184,Z2029,Z3769,Z184⟩,⟨(R Z597 u92 92),Z2392,Z3940,(R Z597 u92 92)⟩,⟨(R (R Z994 u28 28) u52 52),Z2829,(R (R Z4033 u90 90) u127 127),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z3471,Z4132,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z2140 u44 44) u58 58),Z3854,(R u71 Z369 71)⟩,⟨(R u71 Z748 71),(R u57 Z2499 57),Z3957,(R u71 Z748 71)⟩,⟨(R u7 Z1132 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4068 u96 96),(R u7 Z1132 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3569,Z4150,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1839 u44 44) u52 52),Z3632,(R u65 Z25 65)⟩,⟨(R Z490 u90 90),Z2253,Z3899,(R Z490 u90 90)⟩,⟨Z864,Z2675,(R Z4000 u86 86),Z864⟩,⟨Z1200,Z3323,Z4094,Z1200⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1957 u110 110) u118 118),Z3721,(R u7 (R u1 Z101 1) 7)⟩,⟨Z546,Z2270,Z3924,Z546⟩,⟨Z928,Z2692,(R Z4020 u90 90),Z928⟩,⟨(R (R Z1313 u30 30) u58 58),Z3412,Z4116,(R (R Z1313 u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z2054,Z3791,(R u7 Z314 7)⟩,⟨(R u78 Z626 78),(R (R Z2432 u109 109) u127 127),(R Z3945 u96 96),(R u78 Z626 78)⟩,⟨Z1006,Z2859,Z4039,Z1006⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z3506,Z4136,(R (R (R Z1602 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3861,(R u1 Z398 1)⟩,⟨Z764,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3982,Z764⟩,⟨(R u7 Z1148 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4072 u96 96),(R u7 Z1148 7)⟩,⟨(R Z1737 u50 50),Z3575,(R Z4155 u50 50),(R Z1737 u50 50)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1861,Z3658,(R (R u65 Z34 65) u69 69)⟩,⟨Z499,Z2258,(R Z3903 u90 90),Z499⟩,⟨Z875,Z2680,(R Z4006 u86 86),Z875⟩,⟨Z1227,Z3328,(R Z4101 u127 127),Z1227⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u7 Z1973 7) 37),Z3749,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z571 u28 28) u44 44),Z2330,Z3929,(R (R Z571 u28 28) u44 44)⟩,⟨Z945,(R u37 Z2719 37),(R Z4024 u90 90),Z945⟩,⟨(R (R (R Z1364 u28 28) u31 31) u59 59),Z3433,Z4122,(R (R (R Z1364 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z2067 57),Z3825,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z710 7),(R (R Z2456 u44 44) u64 64),Z3949,(R u7 Z710 7)⟩,⟨(R Z1021 u92 92),(R (R Z2906 u118 118) u128 128),Z4043,(R Z1021 u92 92)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3519,(R Z4141 u50 50),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨Z443,Z2170,Z3866,Z443⟩,⟨Z777,Z2610,Z3987,Z777⟩,⟨(R u71 Z1174 71),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4076 u96 96),(R u71 Z1174 71)⟩,⟨Z1754,Z3589,(R Z4161 u127 127),Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3666,(R u1 Z45 1)⟩,⟨Z514,Z2262,(R Z3910 u96 96),Z514⟩,⟨Z894,Z2684,(R Z4010 u86 86),Z894⟩,⟨(R u57 Z1244 57),Z3337,Z4107,(R u57 Z1244 57)⟩⟩,⟨⟨Z158,(R u101 (R u71 Z1999 71) 101),Z3759,Z158⟩,⟨Z581,Z2383,Z3933,Z581⟩,⟨Z964,Z2811,(R (R Z4028 u50 50) u90 90),Z964⟩,⟨(R (R Z1388 u89 89) u92 92),Z3443,Z4126,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z2080 57),Z3833,(R u71 Z365 71)⟩,⟨(R u7 Z723 7),(R (R Z2482 u110 110) u128 128),Z3953,(R u7 Z723 7)⟩,⟨(R u29 Z1028 29),(R u57 Z2927 57),Z4047,(R u29 Z1028 29)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3563,(R Z4146 u127 127),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z455,(R (R Z2195 u44 44) u59 59),Z3881,Z455⟩,⟨(R u78 Z795 78),(R (R Z2619 u52 52) u59 59),Z3991,(R u78 Z795 78)⟩,⟨Z1184,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64),Z4085,Z1184⟩,⟨Z1765,Z3613,Z1765,Z1765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1814,Z3618,(R u1 Z15 1)⟩,⟨(R u78 Z473 78),Z2250,Z3886,(R u78 Z473 78)⟩,⟨(R u1 Z823 1),(R Z2645 u123 123),Z3996,(R u1 Z823 1)⟩,⟨Z1195,Z3319,Z4090,Z1195⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1911 37),Z3715,(R u7 (R u1 Z89 1) 7)⟩,⟨Z526,Z2267,Z3921,Z526⟩,⟨Z922,Z2689,(R (R Z4016 u86 86) u127 127),Z922⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3385,(R Z4113 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z187,Z2030,Z3784,Z187⟩,⟨(R Z598 u92 92),Z2394,(R Z3941 u86 86),(R Z598 u92 92)⟩,⟨(R (R Z995 u28 28) u52 52),Z2839,(R Z4035 u96 96),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z3472,Z4133,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2141 u44 44) u58 58),Z3858,(R u71 Z370 71)⟩,⟨(R u71 Z749 71),(R u57 Z2503 57),(R Z3959 u127 127),(R u71 Z749 71)⟩,⟨(R u7 Z1135 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4069 u96 96),(R u7 Z1135 7)⟩,⟨Z1712,Z3570,(R Z4152 u127 127),Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1842 u44 44) u52 52),Z3651,(R u65 Z31 65)⟩,⟨Z493,Z2255,Z3900,Z493⟩,⟨Z865,Z2676,(R (R Z4002 u86 86) u96 96),Z865⟩,⟨Z1202,Z3324,Z4096,Z1202⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1958,Z3722,(R u71 (R u65 Z115 65) 71)⟩,⟨Z547,(R u37 Z2278 37),Z3925,Z547⟩,⟨Z932,Z2693,(R Z4021 u90 90),Z932⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3424,Z4118,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2059,Z3792,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u94 (R u78 Z695 78) 94),(R (R Z2434 u109 109) u127 127),Z3946,(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z1017 u92 92),(R (R Z2881 u52 52) u64 64),Z4040,(R Z1017 u92 92)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z3509,Z4137,(R (R (R Z1603 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3862,(R u1 Z401 1)⟩,⟨Z768,(R (R (R Z2592 u113 113) u118 118) u122 122),(R Z3984 u96 96),Z768⟩,⟨(R u71 Z1163 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z4073 u50 50) u96 96),(R u71 Z1163 71)⟩,⟨Z1749,Z3577,(R (R Z4157 u50 50) u127 127),Z1749⟩⟩⟩,⟨⟨⟨Z35,Z1868,Z3661,Z35⟩,⟨Z503,Z2259,(R Z3904 u90 90),Z503⟩,⟨Z876,Z2681,(R Z4007 u86 86),Z876⟩,⟨(R (R Z1232 u86 86) u96 96),Z3331,(R Z4102 u127 127),(R (R Z1232 u86 86) u96 96)⟩⟩,⟨⟨Z141,(R u37 (R u7 Z1974 7) 37),Z3754,Z141⟩,⟨(R (R Z572 u28 28) u44 44),Z2340,Z3930,(R (R Z572 u28 28) u44 44)⟩,⟨Z948,Z2806,(R Z4025 u90 90),Z948⟩,⟨(R (R Z1365 u28 28) u59 59),Z3434,Z4123,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u7 Z342 7),(R u57 Z2070 57),Z3826,(R u7 Z342 7)⟩,⟨(R u7 Z714 7),(R (R Z2458 u44 44) u64 64),Z3950,(R u7 Z714 7)⟩,⟨(R Z1022 u92 92),(R (R Z2907 u118 118) u128 128),(R Z4044 u50 50),(R Z1022 u92 92)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z3522,Z4142,(R (R (R Z1631 u28 28) u31 31) u64 64)⟩⟩,⟨⟨Z444,(R (R Z2191 u44 44) u59 59),Z3868,Z444⟩,⟨Z778,Z2613,Z3988,Z778⟩,⟨(R u71 Z1175 71),(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R Z4078 u96 96) u127 127),(R u71 Z1175 71)⟩,⟨Z1755,Z3591,Z4162,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1905,Z3670,(R u65 Z63 65)⟩,⟨Z515,Z2263,Z3914,Z515⟩,⟨Z906,Z2685,(R (R Z4011 u50 50) u86 86),Z906⟩,⟨(R u57 Z1245 57),Z3339,(R Z4108 u50 50),(R u57 Z1245 57)⟩⟩,⟨⟨Z159,(R u101 (R u71 Z2000 71) 101),Z3762,Z159⟩,⟨(R Z593 u92 92),Z2385,Z3934,(R Z593 u92 92)⟩,⟨Z969,Z2813,(R Z4029 u90 90),Z969⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3445,Z4127,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z366 71),Z2117,Z3835,(R u71 Z366 71)⟩,⟨(R u71 Z739 71),(R (R Z2484 u110 110) u128 128),(R Z3954 u50 50),(R u71 Z739 71)⟩,⟨(R u29 Z1032 29),(R u57 Z2928 57),(R Z4065 u96 96),(R u29 Z1032 29)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3564,(R Z4147 u50 50),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z456,(R (R Z2217 u105 105) u123 123),Z3882,Z456⟩,⟨Z802,(R (R Z2641 u113 113) u123 123),Z3992,Z802⟩,⟨Z1187,(R (R (R Z3235 u31 31) u61 61) u64 64),Z4086,Z1187⟩,⟨Z1773,Z3614,Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1817,Z3619,(R (R u1 Z18 1) u5 5)⟩,⟨(R u78 Z477 78),Z2251,Z3895,(R u78 Z477 78)⟩,⟨(R u1 Z830 1),(R (R Z2646 u113 113) u123 123),(R Z3998 u127 127),(R u1 Z830 1)⟩,⟨Z1196,Z3321,(R Z4091 u50 50),Z1196⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1932 101),Z3716,(R u7 (R u1 Z99 1) 7)⟩,⟨Z529,Z2268,Z3922,Z529⟩,⟨Z924,Z2690,(R Z4017 u90 90),Z924⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3386,Z4114,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u78 Z284 78),Z2031,Z3787,(R u78 Z284 78)⟩,⟨Z599,Z2401,(R Z3942 u90 90),Z599⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2856 u117 117) u127 127),Z4036,(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z3491,(R Z4134 u50 50),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2142 u58 58),Z3859,(R u1 Z389 1)⟩,⟨(R u71 Z751 71),(R Z2511 u50 50),(R Z3980 u86 86),(R u71 Z751 71)⟩,⟨(R u7 Z1139 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4070 u96 96),(R u7 Z1139 7)⟩,⟨Z1723,Z3572,(R Z4153 u50 50),Z1723⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1843 u44 44) u52 52),Z3654,(R u65 Z32 65)⟩,⟨Z496,Z2256,(R Z3901 u86 86),Z496⟩,⟨Z866,Z2677,(R Z4004 u86 86),Z866⟩,⟨Z1205,Z3325,Z4097,Z1205⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u7 Z1962 7) 37),Z3742,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 Z2285 37),Z3926,(R (R Z569 u28 28) u44 44)⟩,⟨Z935,(R u37 Z2712 37),(R Z4022 u90 90),Z935⟩,⟨Z1341,Z3425,(R Z4120 u50 50),Z1341⟩⟩,⟨⟨(R u71 Z321 71),Z2060,Z3821,(R u71 Z321 71)⟩,⟨(R (R u78 Z700 78) u110 110),Z2435,Z3947,(R (R u78 Z700 78) u110 110)⟩,⟨(R Z1018 u92 92),(R (R Z2884 u52 52) u64 64),Z4041,(R Z1018 u92 92)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),Z3510,(R Z4139 u127 127),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3863,(R (R Z436 u89 89) u105 105)⟩,⟨Z775,(R (R Z2593 u118 118) u122 122),Z3985,Z775⟩,⟨(R u71 Z1165 71),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4074 u96 96),(R u71 Z1165 71)⟩,⟨Z1750,Z3578,Z4158,Z1750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1869,Z3663,(R u1 Z39 1)⟩,⟨Z509,Z2260,Z3905,Z509⟩,⟨Z878,Z2682,(R Z4008 u86 86),Z878⟩,⟨(R u57 Z1239 57),Z3333,Z4105,(R u57 Z1239 57)⟩⟩,⟨⟨Z155,(R u101 (R u71 Z1988 71) 101),Z3756,Z155⟩,⟨Z576,(R (R Z2353 u14 14) u62 62),Z3931,Z576⟩,⟨Z952,Z2807,(R Z4026 u90 90),Z952⟩,⟨(R (R (R Z1366 u28 28) u31 31) u59 59),Z3437,Z4124,(R (R (R Z1366 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z2074 57),Z3829,(R u7 Z343 7)⟩,⟨(R u7 Z716 7),(R (R Z2460 u44 44) u64 64),Z3951,(R u7 Z716 7)⟩,⟨Z1023,(R (R Z2911 u118 118) u128 128),Z4045,Z1023⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3524,Z4143,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z450,(R (R Z2193 u44 44) u59 59),Z3875,Z450⟩,⟨(R Z780 u14 14),(R (R Z2615 u52 52) u59 59),Z3989,(R Z780 u14 14)⟩,⟨Z1177,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4080,Z1177⟩,⟨Z1758,Z3593,(R Z4164 u127 127),Z1758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1906 37),Z3707,(R u65 Z69 65)⟩,⟨Z519,Z2264,Z3916,Z519⟩,⟨(R (R Z911 u86 86) u90 90),Z2686,(R Z4012 u86 86),(R (R Z911 u86 86) u90 90)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z3341,Z4109,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z161,Z2025,Z3763,Z161⟩,⟨(R Z595 u92 92),Z2388,(R Z3937 u127 127),(R Z595 u92 92)⟩,⟨Z970,Z2815,(R Z4030 u90 90),Z970⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3446,(R Z4130 u127 127),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z367 71),Z2135,Z3837,(R u71 Z367 71)⟩,⟨(R u71 Z740 71),(R Z2486 u128 128),Z3955,(R u71 Z740 71)⟩,⟨(R Z1046 u5 5),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4066 u96 96),(R Z1046 u5 5)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3566,Z4148,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z460,(R (R Z2219 u105 105) u123 123),Z3883,Z460⟩,⟨(R u1 Z814 1),(R (R Z2642 u113 113) u123 123),(R Z3993 u50 50),(R u1 Z814 1)⟩,⟨Z1191,(R (R (R Z3237 u31 31) u59 59) u61 61),Z4087,Z1191⟩,⟨Z1791,Z3615,Z1791,Z1791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1818,Z3620,(R u65 Z23 65)⟩,⟨(R u78 Z479 78),Z2252,Z3896,(R u78 Z479 78)⟩,⟨(R u65 Z840 65),Z2674,(R (R Z3999 u86 86) u90 90),(R u65 Z840 65)⟩,⟨Z1197,Z3322,Z4093,Z1197⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1938 101),Z3719,(R u7 (R u1 Z100 1) 7)⟩,⟨Z535,Z2269,Z3923,Z535⟩,⟨Z926,Z2691,(R (R Z4019 u90 90) u96 96),Z926⟩,⟨(R (R Z1312 u28 28) u58 58),Z3390,Z4115,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z2051,Z3789,(R u7 Z304 7)⟩,⟨(R (R Z621 u5 5) u14 14),Z2404,Z3943,(R (R Z621 u5 5) u14 14)⟩,⟨Z997,(R (R Z2858 u117 117) u127 127),Z4038,Z997⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z3503,Z4135,(R (R (R Z1601 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z2143 u44 44) u58 58),Z3860,(R u1 Z392 1)⟩,⟨Z758,(R (R (R Z2588 u113 113) u118 118) u122 122),(R Z3981 u90 90),Z758⟩,⟨(R u7 Z1145 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4071 u96 96),(R u7 Z1145 7)⟩,⟨Z1727,Z3574,(R Z4154 u50 50),Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1844 u44 44) u52 52),Z3656,(R u65 Z33 65)⟩,⟨Z497,Z2257,(R Z3902 u86 86),Z497⟩,⟨Z869,Z2678,(R Z4005 u86 86),Z869⟩,⟨Z1215,Z3327,Z4098,Z1215⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u7 Z1971 7) 37),Z3746,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z2291 37),(R Z3927 u50 50),(R (R Z570 u28 28) u44 44)⟩,⟨Z940,(R u37 Z2716 37),(R Z4023 u90 90),Z940⟩,⟨(R (R (R Z1363 u28 28) u31 31) u59 59),Z3427,(R Z4121 u50 50),(R (R (R Z1363 u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u71 Z330 71),Z2061,Z3823,(R u71 Z330 71)⟩,⟨(R u7 Z707 7),Z2439,Z3948,(R u7 Z707 7)⟩,⟨(R Z1020 u92 92),(R (R Z2885 u52 52) u64 64),Z4042,(R Z1020 u92 92)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z3512,Z4140,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨Z440,(R (R Z2169 u110 110) u122 122),Z3864,Z440⟩,⟨Z776,Z2594,Z3986,Z776⟩,⟨(R u71 Z1172 71),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4075 u96 96),(R u71 Z1172 71)⟩,⟨Z1752,Z3579,Z4159,Z1752⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R Z1888 u5 5) 37),Z3665,(R u1 Z43 1)⟩,⟨Z512,Z2261,(R Z3909 u96 96),Z512⟩,⟨(R Z887 u50 50),Z2683,(R Z4009 u86 86),(R Z887 u50 50)⟩,⟨(R u57 (R u29 Z1242 29) 57),Z3335,Z4106,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z156,(R u101 (R u71 Z1997 71) 101),Z3758,Z156⟩,⟨Z579,Z2382,Z3932,Z579⟩,⟨Z958,Z2808,(R Z4027 u90 90),Z958⟩,⟨Z1384,Z3439,Z4125,Z1384⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z2076 57),Z3830,(R u7 Z344 7)⟩,⟨(R u7 Z720 7),(R (R Z2461 u44 44) u64 64),Z3952,(R u7 Z720 7)⟩,⟨(R u29 Z1025 29),(R u57 Z2926 57),Z4046,(R u29 Z1025 29)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3548,Z4144,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z454,(R (R Z2194 u44 44) u59 59),Z3880,Z454⟩,⟨Z791,(R (R Z2618 u52 52) u59 59),Z3990,Z791⟩,⟨Z1182,(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64),Z4082,Z1182⟩,⟨Z1760,Z3596,(R Z4166 u127 127),Z1760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1908 37),Z3708,(R u65 Z71 65)⟩,⟨Z522,Z2265,Z3918,Z522⟩,⟨Z917,Z2687,(R Z4013 u86 86),Z917⟩,⟨(R u57 (R u29 Z1253 29) 57),Z3382,Z4110,(R u57 (R u29 Z1253 29) 57)⟩⟩,⟨⟨Z181,Z2028,Z3767,Z181⟩,⟨(R Z596 u92 92),Z2389,(R Z3938 u127 127),(R Z596 u92 92)⟩,⟨Z971,Z2824,(R Z4031 u90 90),Z971⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3469,(R Z4131 u127 127),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2138 u44 44) u58 58),Z3841,(R u71 Z368 71)⟩,⟨(R u71 Z746 71),(R (R Z2487 u110 110) u128 128),Z3956,(R u71 Z746 71)⟩,⟨Z1077,Z3052,(R Z4067 u96 96),Z1077⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3568,Z4149,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z2220 u105 105) u123 123),Z3884,(R Z462 u14 14)⟩,⟨(R u1 Z817 1),(R Z2643 u113 113),Z3994,(R u1 Z817 1)⟩,⟨Z1193,Z3317,Z4088,Z1193⟩,⟨Z1799,Z3616,Z1799,Z1799⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2305139 ok2305139)
