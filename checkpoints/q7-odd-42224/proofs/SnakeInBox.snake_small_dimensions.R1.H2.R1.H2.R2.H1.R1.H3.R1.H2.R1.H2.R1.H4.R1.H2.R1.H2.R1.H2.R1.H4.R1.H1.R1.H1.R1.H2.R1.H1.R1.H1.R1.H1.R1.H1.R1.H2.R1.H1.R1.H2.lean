import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128654538793122) (lf 6241820749) (lf 3490073)) (node (lf 1543675923) (lf 846776247694688404) (lf 128108474179749) (lf 3490135)) (node (lf 3959676955) (lf 1035941177349128326) (lf 7315693645) (lf 12214919222)) (node (lf 3557072931) (lf 1744981) (lf 16980599003) (lf 125356405981236))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 6376087639) (lf 3440941)) (node (lf 5704458261) (lf 16711590057) (lf 1071984270166999206) (lf 3457381)) (node (lf 1279072873855746060) (lf 1794253) (lf 132507192058031) (lf 15435874311)) (node (lf 99517145063557) (lf 990909030104334484) (lf 1153060609606779068) (lf 136351656640566))) (node (node (lf 22541666164741) (lf 132503030849705) (lf 1585320401323032608) (lf 3391803)) (node (lf 30238247673875) (lf 105015575691422) (lf 136904835916005) (lf 3391859)) (node (lf 2214846489) (lf 15906513101) (lf 1007699) (lf 116558433779736)) (node (lf 88859811120685952352403462) (lf 119311441764505) (lf 3195139) (lf 14228676692))) (node (node (lf 1302673) (lf 12550856883) (lf 15504023779) (lf 3195211)) (node (lf 1253401) (lf 5704884293) (lf 7449960491) (lf 3473789)) (node (lf 1335331) (lf 6510223377) (lf 3080313) (lf 117659019165736)) (node (lf 10920940892388331929608) (lf 16846151899) (lf 3211529) (lf 14228774996)))) (node (node (node (node (lf 1597573) (lf 136353669906516) (lf 1597573) (lf 1597573)) (lf 7315218469) (lf 139103322218715) (lf 3490077)) (node (lf 10134659219) (lf 170427993702422) (lf 1062975421309026468) (lf 3342687)) (node (lf 102815008776339) (lf 7047094341) (lf 139104127639781) (lf 1597575)) (node (lf 2751766533) (lf 1531270608053633044) (lf 2072701) (lf 138550545711156))) (node (node (node (lf 13221798021) (lf 138553766936676) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 123710025195735) (lf 3391797)) (node (lf 3556941829) (lf 136351657132200) (lf 1908841) (lf 3408231)) (node (lf 2080595991) (lf 1794243) (lf 141303419363565) (lf 16643981319)) (node (lf 810740302977712260) (lf 52232641372183) (lf 210014909087838) (lf 12482895930))) (node (node (lf 1677860873) (lf 3691421747) (lf 9445746397716005191888) (lf 3375425)) (node (lf 47832447000599) (lf 21475229728) (lf 136904835915945) (lf 3408249)) (node (lf 6509830169) (lf 8707854109071898083468) (lf 679987) (lf 126454038577176)) (node (lf 127005875314855) (lf 136904298930389) (lf 3293443) (lf 15033983072))) (node (node (lf 1433735) (lf 12550824083) (lf 15504007331) (lf 3178833)) (node (lf 1261021641035644936) (lf 6778560517) (lf 16846266603) (lf 3383707)) (node (lf 6644097059) (lf 1080978823360118928) (lf 16712016089) (lf 16107503656)) (node (lf 11342766217) (lf 53332555817045) (lf 3244303) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 1351106279309082636) (lf 139103322218701) (lf 3309863)) (node (lf 1220629) (lf 855784546461073558) (lf 61029808365607) (lf 3473761)) (node (lf 2214813717) (lf 1477237857751449668) (lf 139104127590605) (lf 14227767303)) (node (lf 55528088969221) (lf 119311307530437) (lf 208915598884956) (lf 12214460470))) (node (node (node (lf 319495) (lf 16644964472) (lf 319495) (lf 319495)) (lf 16040583343) (lf 1843297) (lf 3522869)) (node (lf 117108257235091) (lf 1414197357163462698) (lf 8121032807) (lf 3539303)) (node (lf 12819112095) (lf 1679437) (lf 132507057660081) (lf 92369177608216)) (node (lf 56627600613411) (lf 1540282755446259734) (lf 210014909087838) (lf 123157785346106))) (node (node (lf 756683911430455428) (lf 3959873587) (lf 9445746396616225063072) (lf 3506497)) (node (lf 84023517438318590189256710) (lf 581699) (lf 136905372803241) (lf 3506553)) (node (lf 2214797329) (lf 909391) (lf 2056371) (lf 98967321215016)) (node (lf 1384489) (lf 1008925627905638552) (lf 3416479) (lf 15436636262))) (node (node (lf 927837191354318982) (lf 169328347856916) (lf 59930162520133) (lf 3424597)) (node (lf 10268893333) (lf 117111747289221) (lf 16040943787) (lf 3539327)) (node (lf 11476983971) (lf 5704933395) (lf 8389615723) (lf 102266661453876)) (node (lf 15637749925) (lf 6241869909) (lf 3490065) (lf 15436734566)))) (node (node (node (node (lf 4630618117) (lf 125359358771296) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 6510338139) (lf 3424553)) (node (lf 5704425491) (lf 12282306713) (lf 13208337187768711561254) (lf 3228003)) (node (lf 6241394709) (lf 876635) (lf 7449960551) (lf 15033171975)) (node (lf 55528894275589) (lf 121510330671253) (lf 141304224653501) (lf 123157516910646))) (node (node (lf 1368199) (lf 401449) (lf 12986944728738600452128) (lf 3473719)) (node (lf 117110136283269) (lf 9224218816401005428890) (lf 66527500738601) (lf 3309935)) (node (lf 14966579351) (lf 7315497029) (lf 9445818464107209818288) (lf 10201096216)) (node (lf 56628540137507) (lf 999917878962077846) (lf 141303956250849) (lf 136351925076026))) (node (node (lf 9664831620) (lf 12282405043) (lf 6778806307) (lf 3408201)) (node (lf 118209782145171) (lf 1630403) (lf 7449976939) (lf 3375485)) (node (lf 123705863905425) (lf 1958095) (lf 137454121795762) (lf 13087604776)) (node (lf 10920688686960707141640) (lf 8255135771) (lf 3514795) (lf 16644595832))) (node (node (lf 82209907429036952849055752) (lf 103915996995733) (lf 13134568224772871192612) (lf 3359063)) (node (lf 14563877013) (lf 1630279) (lf 7315742821) (lf 11275395112)) (node (lf 1351717) (lf 14698586323) (lf 1007707) (lf 13893009460)) (node (lf 3959808043) (lf 6510321749) (lf 3375385) (lf 16644694136))))) (node (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 128655344124075) (lf 8389369941) (lf 3522841)) (node (lf 1812111379) (lf 1499191) (lf 1062977070778040516) (lf 3539287)) (node (lf 3959644179) (lf 5436399685) (lf 8389501005) (lf 12482723847)) (node (lf 6778298403) (lf 46734814781461) (lf 16980598971) (lf 126455917625396))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (lf 11879702699) (lf 52232909938719) (lf 3457325)) (node (lf 29138736029701) (lf 16711590041) (lf 1044962122311188646) (lf 3506533)) (node (lf 2214846491) (lf 1925325) (lf 1080995317913600174) (lf 15436144742)) (node (lf 125906229469349) (lf 990910679573102740) (lf 1139548160517701820) (lf 138550679928886))) (node (node (lf 1677795333) (lf 132503030800529) (lf 123710025212113) (lf 3440955)) (node (lf 47830433718291) (lf 21475229728) (lf 128108608659625) (lf 3424627)) (node (lf 6509830175) (lf 14832738501) (lf 1007667) (lf 117657945423896)) (node (lf 96218610196643) (lf 136904298930391) (lf 3227907) (lf 14362001475))) (node (node (lf 1433745) (lf 12282388643) (lf 15772459235) (lf 3244363)) (node (lf 13745439023113) (lf 6778626117) (lf 7181459499) (lf 3506557)) (node (lf 2617548835) (lf 12396644407632502292496) (lf 25233924200) (lf 123156577386536)) (node (lf 10920940892388331913224) (lf 14967070875) (lf 3227913) (lf 14362001487)))) (node (node (node (node (lf 1204359) (lf 138552693194836) (lf 1204359) (lf 1204359)) (lf 3288637453) (lf 139103053766869) (lf 3522845)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1062977070777794724) (lf 3375457)) (node (lf 120409073868947) (lf 5436383241) (lf 139104396091621) (lf 1695751)) (node (lf 6778331173) (lf 12544200348022960848916) (lf 68727732019293) (lf 102266795671606))) (node (node (node (lf 1105927) (lf 16108011622) (lf 1105927) (lf 1105927)) (lf 11745452199) (lf 123710025162911) (lf 3424565)) (node (lf 5704425477) (lf 136351522816152) (lf 66527500755045) (lf 3424615)) (node (lf 6375596055) (lf 1925315) (lf 132507192107185) (lf 16644104312)) (node (lf 1026913085091496068) (lf 1540282755446358086) (lf 25636585582) (lf 13893058618))) (node (node (lf 2751602697) (lf 3959857203) (lf 8302034753247350751392) (lf 3408193)) (node (lf 47832446984211) (lf 21475229728) (lf 136905372803301) (lf 3424633)) (node (lf 270353) (lf 663631) (lf 1666398938913718322) (lf 16107372568)) (node (lf 127005875298467) (lf 123709622493337) (lf 3326211) (lf 15301640259))) (node (node (lf 1433759) (lf 1482805) (lf 15772442787) (lf 3211601)) (node (lf 1261025489527685128) (lf 46734412128261) (lf 15906726059) (lf 3408255)) (node (lf 6644129827) (lf 1728595) (lf 140754200363224) (lf 136350717116456)) (node (lf 15637749927) (lf 68725987057755) (lf 3260687) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 16107880534) (lf 1597603) (lf 1597603)) (lf 1351139265060618276) (lf 139103053717709) (lf 3326247)) (node (lf 1677893651) (lf 12282405033) (lf 61029808136231) (lf 3490145)) (node (lf 6241394715) (lf 1477237857080344584) (lf 1080994218402152652) (lf 14228185172)) (node (lf 3557072901) (lf 121510599237829) (lf 1711436586065690716) (lf 13893025846))) (node (node (node (lf 581639) (lf 16913399932) (lf 581639) (lf 581639)) (lf 1450033) (lf 53332690051105) (lf 3359031)) (node (lf 117110136283283) (lf 1414197357163462682) (lf 66527500754985) (lf 3211631)) (node (lf 14966595743) (lf 5436448837) (lf 9445818464107210014928) (lf 98966247473176)) (node (lf 30239724216359) (lf 999917878962176198) (lf 141304224751857) (lf 125356808634426))) (node (node (lf 139277) (lf 3691405347) (lf 1859683) (lf 3522881)) (node (lf 84023517546408279781031942) (lf 680003) (lf 1117020816129425576) (lf 3539321)) (node (lf 6509830169) (lf 1712335) (lf 1859795) (lf 100066832859176)) (node (lf 26940786663461) (lf 6376104027) (lf 3424517) (lf 1966147))) (node (node (lf 5435957257) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3473749)) (node (lf 10805780631) (lf 125908377182341) (lf 9224444023324234498218) (lf 10200743943)) (node (lf 12013887651) (lf 6107619411) (lf 8389615707) (lf 12080144436)) (node (lf 15637815465) (lf 8389369947) (lf 3211543) (lf 1966159)))) (node (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 7449485359) (lf 6510338135) (lf 3457321)) (node (lf 46732801122323) (lf 16711606441) (lf 13208364209916567142438) (lf 3375461)) (node (lf 6241296397) (lf 12175328519692063703106) (lf 7449927727) (lf 15033491552)) (node (lf 99517145063587) (lf 990910679573217476) (lf 139104127525053) (lf 125356540198966))) (node (node (lf 1630343) (lf 3288670225) (lf 1585320401457348640) (lf 3506487)) (node (lf 810731505810817156) (lf 139100906021045) (lf 7047258153) (lf 3342703)) (node (lf 14966841503) (lf 7315628109) (lf 9445818464106941382832) (lf 13087473688)) (node (lf 56628540203047) (lf 999917328870719638) (lf 141304157634784) (lf 138550948364346))) (node (node (lf 13691363460) (lf 12550840499) (lf 7181492323) (lf 3424585)) (node (lf 118209782210711) (lf 1728707) (lf 7315742763) (lf 3391869)) (node (lf 88521290481808) (lf 1712209) (lf 2039929) (lf 11274936360)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3522821) (lf 16912449603))) (node (node (lf 11879587985) (lf 12685058213) (lf 13134568226422339960868) (lf 3408215)) (node (lf 14563942553) (lf 6912925767) (lf 8389501035) (lf 12080021511)) (node (lf 2751766563) (lf 14295916691) (lf 1007675) (lf 116560312827956)) (node (lf 3959775267) (lf 6510321741) (lf 3408153) (lf 16912449615))))) (node (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 3288686629) (lf 8389369933) (lf 3277083)) (node (lf 3422724115) (lf 30239992635415) (lf 1062977070778040484) (lf 3277151)) (node (lf 6107389979) (lf 4765294601) (lf 132507057873125) (lf 12483354682)) (node (lf 55528894275619) (lf 1531274456545771588) (lf 16846250171) (lf 16107601972))) (node (node (node (lf 11074183301) (lf 16107995236) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 6376054815) (lf 3522861)) (node (lf 46730922074117) (lf 16711491737) (lf 1071984270166769830) (lf 3539301)) (node (lf 2214846487) (lf 1794255) (lf 1080995317645164718) (lf 1966087)) (node (lf 125905424130181) (lf 1761367) (lf 1153060608667254972) (lf 12482797626))) (node (node (lf 2751537157) (lf 97318457376912) (lf 123709890961617) (lf 3522875)) (node (lf 30238650343447) (lf 2621488) (lf 136905372803303) (lf 3252619)) (node (lf 2214797329) (lf 15906480325) (lf 811091) (lf 123155503644696)) (node (lf 100616656707747) (lf 123709622509721) (lf 3252619) (lf 14362894422))) (node (node (lf 1695889) (lf 12282388627) (lf 15369789603) (lf 3342667)) (node (lf 18143619768329) (lf 6778691653) (lf 16040960235) (lf 3539325)) (node (lf 2885984291) (lf 132506252353741) (lf 25233924200) (lf 125355600674856)) (node (lf 97318121824421) (lf 9224371956933029675162) (lf 3162383) (lf 14362992726)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 7315267621) (lf 123709890928845) (lf 3211559)) (node (lf 10403111059) (lf 170427993604118) (lf 1892455) (lf 3408225)) (node (lf 102265185853586) (lf 7046995977) (lf 132507057823949) (lf 1105999)) (node (lf 29139809902597) (lf 1531274456545656852) (lf 1711436586065690716) (lf 12214362166))) (node (node (node (lf 73735) (lf 136354877866086) (lf 73735) (lf 73735)) (lf 12819226795) (lf 1008928926708908190) (lf 3473717)) (node (lf 5704687637) (lf 1531963) (lf 7047274597) (lf 3457383)) (node (lf 10805829787) (lf 1925339) (lf 141303419347177) (lf 16912449543)) (node (lf 1368103) (lf 1540282755446358038) (lf 25636585566) (lf 116560715481146))) (node (node (lf 2751668233) (lf 3557187619) (lf 9445746397716005191840) (lf 3440961)) (node (lf 47832447049751) (lf 21475229728) (lf 132506789388457) (lf 3449251)) (node (lf 6509830161) (lf 647239) (lf 2056419) (lf 136349643374616)) (node (lf 6715398561535624495238) (lf 136903762026649) (lf 3350935) (lf 15302418532))) (node (node (lf 1695903) (lf 1387137825643986964) (lf 8634112179769926238370) (lf 3375445)) (node (lf 1261025489527668744) (lf 55531042021381) (lf 16040943843) (lf 3441023)) (node (lf 11208532131) (lf 5839167571) (lf 2056315) (lf 138549740404776)) (node (lf 11879653541) (lf 6510321755) (lf 3293455) (lf 15302516836)))) (node (node (node (node (lf 873787397950718084) (lf 136353804124246) (lf 873787397950718084) (lf 873787397950718084)) (lf 1351139265060569100) (lf 1826911) (lf 3375401)) (node (lf 29138736029715) (lf 12282405017) (lf 13208364209916567371846) (lf 3514795)) (node (lf 6241345557) (lf 1477237857751449608) (lf 1135037413930598604) (lf 14362001415)) (node (lf 6778429477) (lf 121510599237781) (lf 208915598770268) (lf 116560447045686))) (node (node (node (lf 1122439) (lf 138555109113976) (lf 1122439) (lf 1122439)) (lf 401455) (lf 53332689952801) (lf 3408183)) (node (lf 117108257235077) (lf 9224227824150620029098) (lf 7047274537) (lf 3244399)) (node (lf 10671579287) (lf 6241787981) (lf 9445818464107210014896) (lf 100065759117336)) (node (lf 56628003282983) (lf 999917878962176150) (lf 141304224751841) (lf 126456320278586))) (node (node (lf 106501) (lf 3691405331) (lf 6913040483) (lf 3547567)) (node (lf 118208171548823) (lf 811075) (lf 1117024664621465768) (lf 3187075)) (node (lf 6509830161) (lf 1695943) (lf 1859763) (lf 102265856147496)) (node (lf 26940786663433) (lf 6241869851) (lf 3449251) (lf 1966275))) (node (node (lf 3288604689) (lf 169328347742228) (lf 13134568226422340206628) (lf 3490133)) (node (lf 10805780629) (lf 954875284410613892) (lf 1941613) (lf 10201653272)) (node (lf 15235113123) (lf 5839151123) (lf 8389615675) (lf 13087703092)) (node (lf 8560081976655523119240) (lf 53332555767885) (lf 3227927) (lf 1966287)))) (node (node (node (node (lf 4630814725) (lf 16107962464) (lf 4630814725) (lf 4630814725)) (lf 3154468903) (lf 53332690001951) (lf 3522857)) (node (lf 1677893637) (lf 16711606425) (lf 127008828350631) (lf 3391845)) (node (lf 1279039888104259596) (lf 1695949) (lf 13503516619794991923246) (lf 15301640199)) (node (lf 125905424130211) (lf 990910679573217428) (lf 1153060609606910172) (lf 126456051843126))) (node (node (lf 1122313) (lf 401425) (lf 12986944728738600452128) (lf 3522871)) (node (lf 954846693886673028) (lf 12685099188) (lf 8121032745) (lf 3482023)) (node (lf 1318945) (lf 100344827939109294114897932) (lf 9445818463007429755056) (lf 10201194520)) (node (lf 88858040197222780681601030) (lf 123709622509781) (lf 141304157569248) (lf 1695811))) (node (node (lf 9961593105864873607174) (lf 12148170915) (lf 6913024035) (lf 3457353)) (node (lf 6715326495144419672198) (lf 1859779) (lf 7449960547) (lf 3416479)) (node (lf 123156108132504) (lf 6510223437) (lf 25233924200) (lf 13892911144)) (node (lf 89464347790445215167578120) (lf 14832853147) (lf 3547567) (lf 16913031292))) (node (node (lf 7674638256168252833928) (lf 12685058197) (lf 130307497681093) (lf 3424599)) (node (lf 7969714099905612644488) (lf 98531217821735768159698950) (lf 68726792429645) (lf 12080701492)) (node (lf 29139809902627) (lf 14698602707) (lf 8255266875) (lf 117659824472116)) (node (lf 7181131819) (lf 8389402717) (lf 3424537) (lf 16913129596))))) (node (node (node (node (node (lf 1335429) (lf 16107864148) (lf 1335429) (lf 1335429)) (lf 7315267627) (lf 123709890978005) (lf 3391773)) (node (lf 1812127763) (lf 170427993702438) (lf 1044961022799544484) (lf 3318163)) (node (lf 10404369013426501148690) (lf 5436399625) (lf 139104396091627) (lf 1105987)) (node (lf 3557105701) (lf 1531274456545771540) (lf 16846119099) (lf 136351522422836))) (node (node (node (lf 13221666949) (lf 136354743648356) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 105784551419033653416149022) (lf 3375413)) (node (lf 46732801155093) (lf 100067639099544) (lf 1071983720075411622) (lf 3359079)) (node (lf 6375612447) (lf 1925327) (lf 1076488969238724782) (lf 1966215)) (node (lf 125906229436549) (lf 52232641470487) (lf 8255299679) (lf 13087752250))) (node (node (lf 22541666230281) (lf 1466419) (lf 141302345474257) (lf 3350935)) (node (lf 47830836387863) (lf 2621472) (lf 132506789404841) (lf 3375481)) (node (lf 270361) (lf 15906611405) (lf 811059) (lf 125354526933016)) (node (lf 127004935774371) (lf 136903762043033) (lf 3260675) (lf 15033172035))) (node (node (lf 1302663) (lf 12550824099) (lf 15772475619) (lf 3457357)) (node (lf 1261025489527685140) (lf 5704818693) (lf 15906726115) (lf 3359103)) (node (lf 2886000675) (lf 132506252353681) (lf 17249018089) (lf 126455112319016)) (node (lf 11879653543) (lf 1810525) (lf 3211535) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 7315267597) (lf 139103322218709) (lf 3227943)) (node (lf 7748434236364146507923) (lf 12282388631) (lf 61029942616103) (lf 3440993)) (node (lf 119857371898002) (lf 7047094281) (lf 139104396091597) (lf 1695879)) (node (lf 55528894308389) (lf 121510599237843) (lf 208915598884972) (lf 13087719478))) (node (node (node (lf 188423) (lf 138553901154406) (lf 188423) (lf 188423)) (lf 16040452263) (lf 1004422578034032798) (lf 3506485)) (node (lf 46732801122309) (lf 1414162721943142426) (lf 57731273498665) (lf 3506535)) (node (lf 10805829783) (lf 1053962173398220994) (lf 141303419347121) (lf 16912539772)) (node (lf 30239321546787) (lf 1540278906820018198) (lf 25636487262) (lf 117660227125306))) (node (node (lf 79790579942186610048679940) (lf 3557187603) (lf 9445746397716005126304) (lf 3473729)) (node (lf 84022336846697872777953286) (lf 565315) (lf 136904835899561) (lf 3473785)) (node (lf 794657) (lf 778319) (lf 2056403) (lf 138548666662936)) (node (lf 8486322024707362447494) (lf 136904298930329) (lf 3391749) (lf 15435874371))) (node (node (lf 1695919) (lf 169328347856932) (lf 1876069) (lf 3391829)) (node (lf 88520954929301) (lf 125908377247941) (lf 16846282987) (lf 3506559)) (node (lf 11476967587) (lf 6107603027) (lf 1024123) (lf 100067638165556)) (node (lf 11342749833) (lf 68725718605909) (lf 3326223) (lf 15435874383)))) (node (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 53332690034775) (lf 3408169)) (node (lf 3556941843) (lf 16711606453) (lf 13208364209916567371814) (lf 3539297)) (node (lf 2214764557) (lf 1477237857751433224) (lf 1957999) (lf 14362402902)) (node (lf 6778298373) (lf 119311307415701) (lf 141304224768237) (lf 117659958689846))) (node (node (lf 1237127) (lf 3288719401) (lf 1585320401457348688) (lf 3424567)) (node (lf 117110136316053) (lf 9224227824150620029082) (lf 8121032805) (lf 3285391)) (node (lf 14966579355) (lf 7315529805) (lf 8892402629997261095088) (lf 102264782405656)) (node (lf 56628540153895) (lf 972895731106496662) (lf 141304224686305) (lf 16107651130))) (node (node (lf 630797) (lf 3959840803) (lf 7181475939) (lf 3342663)) (node (lf 118209782161559) (lf 1614019) (lf 1925227) (lf 3219847)) (node (lf 123705863954585) (lf 1827023) (lf 1728691) (lf 11274838056)) (node (lf 57727649128487) (lf 6376087579) (lf 3482023) (lf 16643981379))) (node (node (lf 5436219409) (lf 12685058227) (lf 13134550210374361710628) (lf 3539285)) (node (lf 10268876937) (lf 1026932878448541828) (lf 68726792478821) (lf 11274616839)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 1007723) (lf 12080242740)) (node (lf 1400875) (lf 68725987057749) (lf 3277079) (lf 16643981391)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136354475212896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7449468971) (lf 6510338079) (lf 3391789)) (node (lf 3556974613) (lf 12148088985) (lf 1071984270166999238) (lf 3424613)) (node (lf 1279072873453092876) (lf 1679555) (lf 132507192090855) (lf 15301927012)) (node (lf 125906229436579) (lf 972894631594852500) (lf 1153060609606910140) (lf 16107618358))) (node (node (lf 1140924421) (lf 3288670225) (lf 1585320401457250336) (lf 3359035)) (node (lf 1237015) (lf 16912982202) (lf 132506789404901) (lf 3359091)) (node (lf 270367) (lf 14027432133) (lf 1007715) (lf 13892780056)) (node (lf 88859811084653856798556166) (lf 136903762043093) (lf 141303889133792) (lf 14227767363))) (node (node (lf 1187975) (lf 12148170899) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 7896026205551489900678) (lf 1613893) (lf 8255299691) (lf 3441021)) (node (lf 123156108083344) (lf 53331750395921) (lf 25233924200) (lf 116559507521576)) (node (lf 10920940888539839889416) (lf 14967070931) (lf 3383707) (lf 14227767375))) (node (node (lf 1204243) (lf 12148056213) (lf 130307766132933) (lf 3473751)) (node (lf 1269787) (lf 963883583311200390) (lf 8389501029) (lf 12214255623)) (node (lf 55528088969251) (lf 14430134419) (lf 16980599019) (lf 123157382692916)) (node (lf 129205167022243) (lf 68725718556749) (lf 3473689) (lf 117661971955796))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16424e0c0d7077126fe398818f0e8d26f60c78824937712dc2b149b9884a1084461438387060e124dbc43706060eaa4ccc0ad133126d62b785908bd71adc2f549b3875212624d8c249128126be3d8841b0f5d23661b688d90ac126b61198538870715141c184769357035c1da49a986b20d54252462b8ade18aa4d3c195030e1d924d2c4bd09621d9a4d1c4bd0df126861ee86c6933f0d641a9853a933b0db41d7499b88c2127a4ccc62b04e1262e2b088471315265e2b789958db616424c9c0bf076918ae31583e387c616424c8c0bf131f10541da498d834a12124c5c909127926262b785ac8bc71b142f148d991b20e124c3c8c701d526161e183b4930722341c3466f8ac21b2436e866f015a25d449e46658cca0c6a4c0c0a71121251e4a380ea92ff1154257893512ca11d2448c0ed112209c24bec2490515211620583e48db71b6c422856089e313c429b497b90c61582301c60308e911761b682e50712089c239445b88b61174427486784a20b0c43388e692f309241374977818a03042e2496385ca258a4bac549070d242e485838691cf032414446a185f61262301c8e70d4117f636685fc8bbb177430145e78bce01724b9c89101d924ce49985628d9f153c36740f98a9e0e6c07c83a08d9f114419f839a8c371b3c30d45d78bae186a111c223040525c60a788e88c331b3430c496f897e12124b6c0a1029125ae12881b7128218540f0496983c6259e165885f90be1862331c6630635223e447866e92cb238430b496388aa11ca4b0c0d7076d257e0d681da92bb054c073495b87f225524acc4770a8a0e224abc2e511b92556172838c829305244a9c04d01d925462618484929f029c1c4494d8962158a49ec93d0ac1252e49e856492930bbc24446018d2a1802428c54d08c621442ce49478586175642f85fc8b2718ac31685d50bae1b7c35085930a7e11d24a2c3c71199250e23084c31251221e0ab8886928306dc143493f8952065423d493d908609c249dc58f10e20b1249cc02f00620a2a49bc4750a7e163a49ac4af036e076a47fc1b7096a077a0afc15f0b3e0d0c47f4933908609ba497c40b125d24c620783c9074519e6053827487bb1ba433c408b81160f74087492f86f20e82496c1a505e6121a495c51f0a650df6214837d076524a60ce8484848309040384927891e16aa492c50508c6120a491c0b5073d2486125826e923f115423a491d85120a1c06581bb0372171248dc6d70b8123f62b7858e87c71b3436f415f8b4a1684283850f11f905760ae806102bd04de09b83e3085924661b683ac80e70c4c0398310922f029c1388549071124562bd82b09227150c2d649118a7e150c23b885d04dd243e25e8564921b201c2db880092171b7c338c6cd0ce124262a18590920f15342d1490588ca1212304c661063517662ec8608910322042b04903883616b2480c553073923fe2bf88fd8b020cba47dc88d071123e623084828c0f1b7430348f791b609d247ac50b090923ce1f3859c91e3112422888ef8266056a314c345068616722e8c2750ba218a2476c6a10abe1b3e2eb86ce91d715bc27f858e91d3194c16648e78d7a1b82472c455095611da471c85d08ed089e35086bd0ce504c6113813100e1182e2ee860a8c471af4311469d908a1a72470c6dd0d39237e1bc839c91bb0db41c4488190c20b2a329c6531102157a30fc6dd0c3d188631586cd0c4109b6161826d11b7210432548d990a61b2246bc5510b451f063e0801491ab1c4c3f0807091a70dec04748b18c421a7e366869e8f4f1e9c38280148ba3174445848d185460a7c3b548cf912a0b12466c4c10ad5232e453868a8c2b219430a463388ca121a2efc6330bbe232632488ac918f18cc37485f8918b1bc442b887a9187017418d85e70dae1982452c8a50c65230616f839e917f154c1c88486917b132c2b548bb879222e6207839c916f21c416646938d2a1a4a45ac43b11671b6c36e868c9163192c16648af86ee0eda456c147058d22ae32682c68dcf229437348958b562254373463d8bba18f2454c3f9029e10ea453c6e90dcd22962ef8649058d1aae35586cd0dd9228e2c1855891431b34365489f88c2130c25041358d4e1b1a046c135011a037244ec41b0875226e0a382cc91331bb431bc6cd0c6d21561618855071919f637686cd0cf9225e1bc8558912b1ba432446318bba18c2449c37707652246314888f8dba17ea35fc54b0b221afc37486d8911b19d4317488b81620dec1ce488988061642443c15900e1195e35f854a8bdf195c2e6c05d0b9a17ba442c18704dd220e0ca826e91031774369487f8562163c10382c490fb063c137487b82a60b1a33ac5d90ce921e6125827090ef054c439487590e20b1a439c2c70b2221c6325886f8dba1b6a436c69b0d4f1ba4353486b847221a60db82c3050e219e32488658dd218ca431c2c710c31b2c42fc6cd0c991716000805d0b821b5c2f345c3800217142e1485d8c5a216e35e86a090b3092413848578bba194a42ac64b10a71b74337485188121044197484f80020c6c2e186c50cc52136207859c9097175431548498b1e157c423c6db108b1b7436448438d92210636e8628907f1ecc3d682e507090cae1958014907b06dc24b883b8a8e0a1a20ec0cd083a20e61d685490511105e1f68417087520de41284ab1055) (ReplayFast.packedGroup 6 0x63c46d826e855f00241574a1b8a16226e15e85a48c9f062c11c81e30bae193c44d4a198b66201a50bc4770d4a1a8c318867504e615244a74a15941a21e2509c62f0cea253a508c02f005a03a2507c87902a6283646d82c693eb27d41db4a0b85f2145c24f4a09830e17424f0c1fd13c1281e1668a058c92229c4f84a0188aa12bc23a49ed809a08e40c589ec92db02841fc8a0112d9278642289e094071a9423b4a018bf6214c4aa46818ef21a024ffc18b08e90c5e172831693fb1e4c009800900221a1a4fdc8570f1d27e60a982c70c9a17f44b649f78c96214c4f949f581b610b41d949f381420fe41c349f18af6240a4f7c461098212124f6c1e30bae193c3c749eb92061e5a4f4c49f094608bc29149e18e6e278c4f049e7813602bc42749e585ca11da4f1c24b1395278639a82970e65277e1b0835d13a927762d9874a93b706dc4ecc4550931275e25d82e512b11b3600486cc8bdf00242f749d58832107c461423b81da039c023891e80a708ec029821493a7004432a49d186e20e1a340c0130022002434049cf913216aa4e6c8410c961e3a4e5c78f1393192c4e3c841110927160538270933313844bbc05d0d72109a3c7c239058907f6141878f03fa211437a47dd84a214741a682868f4f004c00886988d9b004c00887a6855f004c36641fd8f1e0abc0fe87550ea61dac2e4c731014209440a388ad0c92192c326865110ca214c2fe869311ce03b43b083c30ec60fe4220830b071907f63c787dd055e1e3c4bb87370e9a094411c82c50c9221944a087490c7e1f043288693114e07f43a283c30e860bfc1b68287035a26620c4c0ab00aa0b9c02281890b912666453857b0b56145c25384530cad07f639c83f9029e110421d835d04a215ec48a85ab083207f418d4977908a1e3a1a6c1b3069917be00980110d290d360d7891e85fb0d342f782fc855f1e3c15787530fbb211439a457d8142254a1ecc4c108c2121c242834505e90abe3ee87550eb61bdc3ab873104a222b405081470c92192c326863f10a617f407380ed0086012415781fb12290abe06080a104a2172c48f81f9055e0ac41ec85410afa0e1c20086648fbb21143a787dd0e9921160508147058e19342fe89528fbb1cdc11c8251058a192443289410fb31d243eac74b0fa316cc3e6c4c50ad51f16262874a8f1f1eb43a0875f101620243ca878f0fbe1efc456814704721924326865110ce21942fe86190ffe1f041e18801009a0524075809d00f21f1448f407980a60d8403c47c98316078a3c7c75f0e8222b40a382390c92193432888650bfa18643e0804d0f1e1f160d7817b03b11e3e3ef87bf009a03b4075878f013a247a3e0c25103660a1a3c7c05300f20d6c1b08801121a11423bac75b0eae17123acc54f073903de07b81f48e771f1c3f387190b8907a60d6828b017e07a407e472f8ade1b1c36986c9114e215c4378989058e0b142c8812707a60da403a87278b9a1a2238fc2490dba09c438dc8410c691c5e2c3810b08520f92389c4630ab11c3e126824f0b851b562c386d5056d1c262a7839e8dbb092414446d784920a1a36ac10b06511b3600886c08d8b0b5c1d046c384a221aa00ac72700291ade38d86b68d5b1cbc35646998dea1a6234ac72b0d291a1e38086868d031bf434046c18e261f02333c7170ccd197e391865e8cab1c7c32a46478df2191a35ec58110890cbe387832e85b300ec16c42ff86aa0bfa180c35506010bf61a682d105f90cbe384832e8027004c197400980120cba008c011065d00563ea80148d6f1f2400a46ad8fba005234cc73b00291a563ec80148d0f1e3c00a46818eea0052333c7c50029197e3e880148cab1f3400a46478eb20052194c32900290b6616c801485b70b6c00a431f863e005216bc2d700290b7616e80148b97191c2e546138c8e184a02ec68700b9000634380008b8f1adc2e3445f8d8a117a307c6c50c1d17d636285f48c131b5c30445c18dae17022edc6d50bb5007e32a801e8c3b195430e46258caa18922a5c6cd0a95173e36685ce8cb71b3432d45e58dba17922e4c6dd0b91190636e864080f31a5403c465d8d2a1a022f8c6950cbd0cf635e833c8bdb1af435645e98d7a19722a5c6c30a951796360854a88bf1a6422f433d8cce0cf203cc5f100f101762f6805c8bb7179402e45d38bd2017200fc5db003d173e2e9801e8b93173c00f40018b9200022e3c5c70001172e2e58000923f00bc4bb431b86a20c6a22dc2d508b5057e16b815e8d9f1034367485185ba2142422c3791089246e255891e8a3b094414441c1806207020dec0310379033e01780ce837f00c40df445f85aa117a213c3510a390da61a78426809f00b402742fd80660bf21b1c34b06c5034e01780d281a300bc06842f585ae0bd2028c03500a1073e1a9836881bb00dc06e40df806e037a01cc039039d073601c81cc885b0d5c21642f785ae0bda291c3590a4514961ac852488db0b74236442f86ae10ba17fc2d905fd149e1ac852686030b64180413786ae04da046c037011917ae2f5805c8dd3000448d85f28d67100c4cc4661849e09340c685c28b83170400046458caa191231fc6e90c7d04c603d81308b1b15bc36d858c8caf1ba432b431b8636147433086d70d65270e1da855309411b2e45386c687c71b2c2b783e292eb25d4138490b9216)) (q (ReplayFast.packedGroup 6 0x8e4358422788aa0db435182e507ce11cc11383848ce719cc3d946a385f60db422a82e508ba11cc34d86a307ba17c41d783ab06220c4c20a835b01c611241e787368ad312042b486738a161eda30bc1870ce622122b4c5690f5a1ecc24084f50c2e1a9431888bb0ee20a8414b87550f16062c11c897f15ad22ee0ca826f0ce719e4569461785ca12a423d893f03162b043b845698b6a103c24085690c2e16843d582bd04fa22ec4988379068a1b3428387b68c2f1eac2a785810afe0e6c1a286cc890316d44a484810f5a0f24207859d0eb209f415e448189021ecc50989170ee20a8415182970eaa1cdc3c5818b0472028456a87b50ce624d430b88e113ad245e48b8ad78f6a2b5626287b692db029c4b64917959a1154254818f05ca11dc35286a30c6219d448b826f15a71cdc124829d0f152b462248acf826610ba566c75509a21eda509ca130f65223e44780e695970a9415187550ee22b260c7871b836e0924143871b04dd284e2da8a8d0f5e284c39b8ac3879e15aa55fc6570c4d284e17280a1028e237433b85dd0afa039c3aa80c905361e2a4f2c36d070220fa339c67310b612a422a89e492931eac2cf85a50b0215fc20886cc890316d43d58abf10a212043d68a130eaa133c24281a3057912062da87ab10a20f24207859d0a9e25241cd84810ad5284e2da87ab10a21edc265848509062a340bc82df0f5e0db4561877115920a7439b8a130cf12b263b881d10f160924137862710ca0a9c1e788cd12821ed2563c62905e92aee2da8a8c92931eac2c0857f157625243664ab58f56102c55a4ac58a16167c0af854d09052b0e1518737108a2b061508754957f1eac55f85810afe2aec36684110b492afe2d0859f08122aea55ec40f0b6a168255dc7ab0a1214443664ab988c2128a357c2fb0d5d2ace3d883bf15652ade2ab839c956b104c3664ab3935e10ea558c4cd11e92abe2a586de9557050c1634981911a09c2139c153130108ae1df889282e308ac0b84243833209ca0b8c17104010906121824094c716e42b584c50601285e02185c4935b210442989168bd317a4419496d831e285c2a3854511f609ca2ffc415027a11322f4c96d095216e426284d1099620bc3b68829009a0b9422a8aab0f4606dc2be84550bf217ec2ff86a711c2175c2f4849708e60784531851709ea26b2555c2e501420a5c3c48a17831e285a4b6c96d0eda1344419496d955620a44b68820955b180434980e7132210ea555c4cb10652aa609780dc954f17b431c4aa587362a8e1ce8aa1804e0bda384c40d06ca114204ec70906861d62020c041013a03b254fc5430b552a761b98375109d2a6e0ff817689df13bc27485389533198c21185d2950f094c12a85c08d63062c4bf46af896a1abc2a3854512822a1c1d546af836e126435886af0c7a19744a0854907552a5e2a9839e916f22dc2ca4a95896a0bec189831505be0d6c241853308a6145c24a4a93952213fc42d86e10b1d282e1ee88a70756282c2d44a9189fe27fa547c4a3093e08bc0e64a8d878615aa545c389111e03a2544c4730a8a0e12543c65d0c752a1612f825d0d292a0e26e865690ef0fdc43b4a818a2e14ca365c6cb0ac129fe1b8838894fb1b2c2d6412382460b1a53dc2210436076a091c123056529e610d831a94ef0944062828894eb198c22c85c294e7100c4cb4a71846e0b12537c251128129b627d858e947724e437f4a11942228ec4614a6b90c20b12534c17b035e076a533c287069a0a22532c1510ba5298e1ad804d062d2986020819103c5297e3fe8013001200443564a5d914e28842264a5b82a6218a157c7e1055d07f60fe8a59897a29123d3c5810afe1cfc00487a694af142c2ce4a4d847229324e9c9d314ab142c28887f500260024008801493a720943f6850f002600244e94a538f0a142c3c046818afe16043404a5182a623a2527c70f0cc529360a388e88f4f1cfc2bf85810f4d292e0a68440949305e40ed4a47829e0b1a522c55f148727ec369401783b6005c0f04a41805e00b40754a3f866a0ccc1c64a3d85b60b742ac434b86960d3c21f4a3b85a60b3c1c44a3982820b1a023c04702a203b251bc561146b1b4c519c857115928c611f8151059528be0a0812b01cd28b61b783d3070d1ba637480d2945715ec09585ac824f049c2d649e186a20d3c2d4490785a60b5432b45c9920e12220fec1fd0eaa1d7c3b6876b13c21d4c51582510e6215ec2e488ad0c92192c43288a710a6147447385ad017e1d8420a844d076a1d8c1b589f28c8f1d743234a2b8b661da2514c517094127863aa89e1052e1d42513c389071a0db43b083c307f21d8a50fc20d08ed27863af87310df2029c43c86270c5e229c33a89e10ed2287c3e8856b0602132c3b282e5129e0dac2a0836d0ec20ecc510c4150b59287e3af8731014e278443c862f0cea1d7450f876307861d841b6838905be0b943b284cb0a1621442414a1f8e62287c3af46478012004c0088646941f15ec2d649e18b6a283c3b141fd83fa27843d1880b0e9e1eec41a8a21144b0a5c3c44a238dce27c2510c0a710f218bc300814712a5287e0538a0e93c327843a68845101128763fc85a50b42141c28785810bdd286e07f841507c915f60a3857c943315fc28485a293c307f44f08795052e28643d6877b0496201c50d88030f1e) (q (ReplayFast.packedGroup 6 0x11c3dd87050e061ebc17f80c9107e06b40db87b5094a145c2b788ce8e071edc238804d03be22cc3c580470f761e943d488dd0f5a25143d8815307ee19cc325864d0ca2214c2fe86190cb61a4c38180eb03c211041b0834c928b16e454648dd88e201340ef80470f760ddc1df856b0b721ec40a986730c92193445385fd13122644075483f83c21854146470388e2029417380e906260e2457688dd017e0be41b583b70f5d077e56b84a908e222cc3c587030f4a1ea40db87b709961ecc026883f10ae18f430e8a31050e0a340ef81e104a609540628191046e171241fc4a90f6e132c3d98455008e1eec3528a908e3706dc12486d7138e18d22c9c24910ae18c431e871b0589162e251849f035a145c4e786d688e31cdc2388ad28acf15cc2c843eb8b22163c19d83eb0cc511c639b88b30f16011c3dd82a30ee2092423885670b161edc2dc87b10b260b1c324864b10ca210438dc28703a609ba2c9c56f04921c6c14381d304de189c42588a70dbe164a38dc56f0c6a18dc43786ed0b27164421989888b170b14459878b0492192c420887d04de1ecc2c5817911661e2c0d681b70f6a11844f784a10a521eda2c5c64910ca22cc36b878a88e31cdc151877108e21ecc2c987b5030e162a2c9c0470f76251446683cf079a26dc3d6458b85461dc4459871b0f1511c6459878b0492011c3dd84bb031e21f4313862f0c5a212c35386750bae216c36f883f079a2b842c5859308e21edc4e28af7836e23fc18284988b172b8416f80470f760f9c1cd836b15ee11d42c5865695ef011c3dd853f08e2163a570c47708aa1edc4e2c7cd0f6920fe23780470f761eb417284770a8a11543db87b5098a15ac1e7883f07ee1ec2459c8b3052e1dc2459c8b305361d52459c7b7138a1eb414e8737008e1eec57b87b102a62b841fe88b295c32b8414e873715ee1ec40a9804d0ad6132c3d9818f013e25ca57bcae1138a1eb414e8737009a0f242b584cb0f66063c57ac09f028e25ce4b9827495e702441f3839c95e309d413780a30e1d2bbe2f385d30b821c3c04a827095d70fdc4c149c5938a0a7439b49c5808e1eec5758983814e260c37286df0c6219c44ba4983814e24242c889c50a82260a576c0470f7623741c687af07ee0f0c3d84aeb808e100c3dd4ae987ce26d2573c631032a19e2559c8fb04e9198613a866104e122d645a85908bab0b1c2ea80ea9167011c3dd856f156622cc2c84ae5882a2b8e453898895c31edc14e87370b721ec40a9829b052e1d543b8804d013e03b42fe864d10f513de27b88fc955b2ab4371493f927e1a32355c5b90f6d126e355849a95bf020406749b78f5e0db43d883f7135e15bc2c886d90dbe1b8c1ee86710d2626dc1c2467d8cfa262211dc23b075519f633e83b095bb0ff44da4633899618ca56dc87511f92b662d0852d0b45011e02385b30f6d2b561db83b30272022406e496d92da21ea18bc63b0c6e1974376831694d327bc509ca13090528062bb8a0094cf0db41d54a6186ee0e6a500c579118527de233855893e7102c1ce43e991ce15241d6422781920fd2023c3e90e6e1edc11387b1008e1344150829b0ee21e2c124856b10f6192432588651082239c4e287af077e1eb24f3c23912d127962658483067e275e29e85330452149a023c2270f621d541f4873702a6011c42ac2390599011e02382970ee21d541f487370c9621040c3809f04e9185e0c78a0087eb21ec32483dd114e0c5e1d6823b8a82240a023c75507d20a9c1fa87b30f16011c3db84c50f6a06dc25483e904761cda13bc4f50d4508ee11387b110f6193411c818b0c32076a023c3f50f661e2c11383e90e6e011c27a87b110f61924325864d10ca23842fe861904721ec40a987a50f5212ec0c581db14d2298423a81e3036608ec2a380e30511011e2b583f50f660fa439b87b7044e1ec402382770ada21ec324864d114e196c48185ab0f5e145c1df85330f5a0d6c02684bb062d09de11387b107d21cdc0a9859d0b3e09dc2ac823906d60e3c16189f70f59011e1f487370a9a167411c818b044e1ec40a987a50f520b0c324864b0c9a219442985fd0c32010449a87b508ce2ad43d680a113e6011c2a48a6687eb089c3d883e90e6e054c3db87ab0996142c562827b090a122c11c854d08c60b7c52b83e7156a1eb4050885487d31edc11387b10e0a1c0c3d287a90c2e1ed43e883c7079a0a94151829d0f5e0bfc3d687550ee21e2c1b6824915aa1ecc25d82e510fa063c48886270c5e18b432b867510b6116422b89e513ae0fa41fa89e695ab1314285846113de2b2e251816d151d185e3db86170f5a0f3414e878b0ad6132c56587b28c2f185c569c2a50ea9185e15186170ee12a2e3148a1380520bd230bc29d0f16092430b862710ca25024bfc14f015a0b344b6c8db04e121f6124887c929302dc15e493f90a60e1a339c153059515a62bf859e844f16d42b482270f5a0f242b542278ad216d42b583cf0e6e19cc3c5829b052e1d543b882270f66245e25d82e512d919ce2b485b50ad60f3c39b8a8d0f5e0db406482270f660b9433987710dba253c33a863a8ce716d4546856b079e1cdc3d7836d05421d54026848181422a2a113c5b50ad22a3411387b50e0a0bfc240850b0a1211844f442278b6a15a454687af090213d433984ad044d22ee053871e8d47) (ReplayFast.packedGroup 6 0x24de316884b10b61b7c49b41dd8442086c0ee4b1d8dbe151c34f84749637219445386dd163326442d64b17935e157a4dec769137a1e1258ac71b0f3d2c4e2b7890295ff0bfc253467d8ec61d843b687530ece1cc420d82fb019219f24f5c9eb0f312bde3c0879b0e36208a571c4bb1049245e1e382fe91ff0b1446d887c91af167c1a385a0918f235c1404895908221bc48482709127102c20989fc8f9302a438746918b860faa1a0c53b068214d22f4c84711d513be364856089db1414242446d8bd617dc069444390f62b8c3244439912a0b1a0bec18d02fa170a147c50d0a0a297a145c9131281078625d87c881bb03ac463828c81b71fec3ed85e90ad612a426584c509a20c04414882f0eda115406d878905460a5c3a787a3000a202c17281e10d4a062c23b400586ee224c56a813915fe001406e40db8ad6132c41484c5105e1154268876d060212a42f480bf031e0a2c3d180d70e9e245c40583771126036c147885b08ee0b7c1cd844307b627d2147c35b082a0ddc34888ff01220e741f384431042054c21c40db8ad613443b684c5105e132c41484a90bd202fc14587a3053a036a145c18f08aa09240db828b0c6a18e447085d70bda2bdc23b40db8ad613443b684cb1052063c13584c5105e0c0425485e90ab61d3c1538917009a036c06c828f10160ddc449846d09da18b447f892101221ee404e8a7489db0f840c784550bae216c0f1847704660b7c277839b14be1034216446d90521d3c48b880b06ee01340c7826b105e11542ac809f11fe175c42d81e30c2e11dc11984f505be14e41cf84ed08da001c05d48ff8c5a09d22f4cb13115e0edc405836b0ad612a426584c509a220a4417876d08aa0b942f4874f053a0a8c3d18789049221f40c786271222195a0f0c1b7009a18f430e8941051a23fc0f08253032208fc11b891e96271f341804a29835a28a254dc24912d904ee09d842c93cb14344f2410b8016042a45cc377117111ae2358a9a95ef12d457b43f588360fd2580c2cf1601277e1a789de913300c444c4a99869e2a624dcc34f137127561a789d4953b0b4c54e41fd83a207f203cc14d00f11dd637b877494c700ec531410b8b0e042a4b1c4ad12c525be230896e9537099c54d42fd80660bf238bc37f0e2d1e2e285878a9623142452a46cd8f561b322f7c7f90bdd29d62c28a74860300ec18047b9808e1ee23d7c1a70f5e120a460c0911181229645286d6961f06dc25a865c8dab20241bb8814845b115425684748217042c134800f000a0cb436a822d05712c360e48ab989862ae2534c461093e27a419184e514d12c2e2298b09835a128a525c469038e12824ecc4ad13b10d861b08a4a960f0d8421f46a1895a11543504b0589ee0faa581c5410ce52c0617182e9109d08ee20d823a826f04dc1dd4aff873e0e741a182f695fb146c2d5493f829e0fe449f4af981422be247ac1a311e92bee41085b310392be6201890a95e70e741cd80b305ad08b61168200927f24fc21d4aed8db21642570c0a3008603b245cc3bd11712b5e1fe88738ade053c4394a0d941a09d2569c26305b12b36007800503512b06056809f0e810bfe01d82fe916b106c0a7856f07fa22d253eca7d0ac12a961bb83bd081e2a92548c7f90a1214442f74a8d8ff2143c28385ee94eb160c2c38a5e94db004400480ba9463092449949cf8a8e1a7634e856287db0fb420c843a938f115c53a49c581ae0f0445746038c0623aa2b3c3f30acd26de27a83e70b49186e0ed861b0ac526be42388fc930b2424137469d8d3a11d249dc3f90cdd23761ce839b01220b7c47182748c1f183c2e948cf857a1682459c09704e11e2e25f88f888e3063c23d42738a3e119c25040e38966157a052c54311cd011e052875508e222cc3c5827305421dc412480e311761b74023886501cb192443d40e381c6039450682708f6315bc49d47af85ea0c8c4f246ab86ee0efc1ce43ad8ae229b2139c8dd0f5e09cc3d889850d562a32139c3ad08e2233c3b888b30f1609241394985814a2b3246ec8b30f1611c406483ad119e22ec3b848cf814a2b021d6c7ad075a011e459878b0f5a1ec4052875508e2011c3dd82a10ee2092446587af06ee027c38f8271017e189c57289849197032404f871e8bf303242ea43ad814a1d5423888b30f160a843b8815304920eb41df87af019203ac2fc886511cd0eb6238843111661e2c0a988cf0f5e032446580eb06d617e41ee89af0759233e1bb88cb88e202943aa82a10ee2054c465864b058d232e459878b0492011c3dd884110de15bc3d24899836606bc2e247a9827203723d2c27115e6164233fc2df0735197606482fb0cba0ebc2a4854505162a9c24c465d8d0619fc31e85ed0516151c24c43e992061bc4377863d0cba0fa2052c23901491c160a9890301d6177437847038a920eba339c5ad119610ea1a6c377077e08ac4578ad502720e740efc3db08590296238804d03be22cc3c580470f761e943d48703096a12ec3db87b50f661c144a287b102a622643d683f70ce61924325864d0ca2219442985fd0d2603ac0768441014a0c241b08385069a1524143489983be1c0c3db84b50f6a12ec3d988dd0e0b118423888b30f16011c3dd87050f5e0bfc06484a3093e06b428b856f0b562264146483f81920bec4ce470388e201340ef88b30f16)))) (q (q (ReplayFast.packedGroup 6 0xb5a385c0110026002432f46e188ca1562366c93704dd1a8e20884090bdd00ee01b803b076d1a76400831d103118ce0b681cc8c57103c1f0430d861a11d2310c4bb095a1d9a2f4c3790c8d00161bb8005076d17161d185bb88fe16722ccc7a90765154e2a984f50909003e0078a6c8b2f003c5624241801e0902004c00f0011004600780108027003c0094131801e04c20afc00f02bd14ee00788508a5b003c4434071801e01c2253c47905be0e8a21ac0a712b904ee23082ef0ab216142c385ee804f0e6c013839c81b309842c1855908c2119c234843307360e74013869505ee036419083b502760a42219c40b082617ba1f0c39b073a18a4550435990ae0b1a1abc3e10ab10d56315826e86a70be4457433d8996251219ac96508ed0c9e41a88210786205a06dc5b901b50c9621d8335087d0c76172894e862f106c18b42c185c20e1215bc0c91175082e17d83aa8407058c2e24171880a1652032c7c904e9003e10587ed02e2003c3fa835306b2019426885370a6608cc2d988710ff9019603282b70ff901be0268af480cb05c400787f500de01941a983590582131410142c184161fb43ae87f1056b12bc22a82b4856f05c400787f500de01941a983590b66091429c42b58ade2a4a105c065001e1fd41a9835902e2132c29b806f048a05c410582a10ef1082e3fa817106b20d4c00784cb0a6616cc3fe85b90fd20d541ab820b0fc208ac3f2841b054a110c39f421391b625e2105caeb054a1cfa101c2450a6d05c60b887f906b20d4c00787f50a6e08cc535856083d7061c13a41718ff205c43fe81eb06a6003c1ac87f50b6e14e411984a914d6157a0f5c7f9095215740f586d2840308e44b841eb8fd2079e42b8a4682e31fe40b8856f0fea12a40f3875d099a1fb427f884883cf15bc254855f0d9221bc2c881e708061f820f3c4a90abe15bc364886f0b220f9c3f482390abe1b4c42b835306ae0b3409e844b0796079c39f41718862162400787f506a60d642dd81710a7105ce0db828c82e31fe4254806f00ca05c43f684cd048905c62f4855c81170ff44cb406d84a20a1a007c32509ea01b43fc808b0952003c5888b170ff9003e045806d001e1fb40c587f90fda12a427a835506b208e42af810f0da61b243f8861d11c2076c4ff81ad08a6129a045c06d0ff2003c04587ed097213d40c58239021e157c3f886d3135218744af408b801e13d41928b1102e21ff2036c00f09ea1fd4192832700da1fb44e9808b051d05c611c87b08117132c0e8806f00ca091411c8433133d01b600784f50fea01b4262808b052e1fc43bc861713f61a92045c4c50fe208e4358879280db11bc193831d0a2a16cc0e8806f00ca0ada007c75d011605c43fc8173001e13d4192832703d61ff44e985970b3215843638865035a01b40e48201021e1fc2036c32500de01b4193831d0f260b04143824704a20ad436641eb89ea26bc0f541f7847a230a0f5c5610ff105ce3fa808b03d605ca0f3c147110105c604587f509a205c43fe85b302e7079c4cf417189a213d41a98359054a079c39f853b0b722c9a045c7f502e21ff4193831d0a2a13d404587f902e616e43f482a5164a1cfa0b9c4cd1655022e3fe808b0fe213d421a41718fea022c3f8800f064a0c9c4e9817102e61e4c3d5825109ea15ec1018779054207dc3fc420388aa0d541ab819512f2189c3168865114e195c42d86d705120dac23a848f017e16c41dd83a70fc905ce3d5808b0fe213d414981730ef108060ca82930ef107de25587ab04a215ec2af86c70da61b2431f885711c20ac41628205123505d60a3886682e711540ca84ad10ba11d20b8c4f503ee160c0ba877904b60ad40b981710ff107de27a82bb0ef205d60ca81750f2625e4316885b045905d614d87f9021f12ac08741738b06115425581730ef2096c15a806f00da0a4c1604173832a1a720b8c06f00da0a6c160400f8fea0c94037832703ee082c4e98203040205c40b9816f02ea13d4007875d0316084c4d487f1067a2384364875d00de01941a98359048a14ec2d980e30ff10cf6037806512361fe42d982b7848a267a109c75d0316160c27a83270a5a0adc3f886210ff20cf42d082130c2e258c3bc87e1052e1a8c44942138d4a18940c5823904250cf615d87790c2e22c419e46218eba246c47086c901c50ade1aa8359094d003e00787f10117131c4d4400f8b0613d4037806d001e12a426887f90c421de415d8ad90502022c14982b68c430654087c8ed1235003e27a800f0ff216cc4cf829b04661e4c1508779032a25e43108212801f003c2c184f500de01b4255855f0d92238448d81950ef20aec149810f056f0b0415b410f864a01b4087420b89ea1fd4193831d0ffa2ca428a820b0ff210d647e86df11422532105c32700de08040b781f709ea01941a983590c66132c16f820b0ef20a843ae8245047214ec219c5b90fd2053c1fe88b68417132c27a8b2b0b721fa447e86d90dca1b8445386310c4a0cf43ae829b04161e4a19ec239030e084a105c56f15fa1ef438587b112f22b6c2d58989047a082c28c8433086a0cf44ea4b2b933e08cc3d84b298fea0c9c18e87f10a2a0c9c25f817113512c9e3f48b2582a62b6a42ec85d1241144e0ce851296470f0c17f4871858a21c44754b2191b6216230ac61512692c7e411818f0f05) (ReplayFast.packedGroup 6 0x14fc181819108ed21ce523864b0ca2210434988a908360a8c3be868d815a2162184c14f0f1a1e543cb83f908360db421d86730d161a5c34685770af20f74453885710a628242d782cb070a0bec1708a7880ff01fc4308809106a0fe4439418990ea26d203fcb4b10c21fdc3eb880907f2053c03f881508360db445486730d161a5c2a1886507ba215c49f841d059602ac11f8b3c80ff21845998b4b10620e940a7880907f2038452386490c96193432886190d2622a42208361083e214c40483f90472062403f88270976062c1c1407f90121f5c3fb850b00fe2c2c184830f12de0e140bc83711132076203fc50b0e561ca43eb87f7002e20b44b789af02f2067c0d3831f03b601fc44c4b4d805e00c41464b3390c220243c3814f16652d2e04c8b4992b61e825a1c76b0ec21db420d8b429477106c2b086c710ca0f744538a07107a1074481823b122616bc2bb8579050e06cc51d8155156528665758a190a9e2d1e2c0873f07412d1619d83d3138d001e2608006927300bc18b8938968715bc53e4b4182aa28ea59fc5af0aee0c6a585c9a5096a20b24d9c2510af601b458585e4907b1a9c43281b709660a2c0b9883b13650f6612d88a2802f1a9c43281b712820a2c0b9883d04a60954095851b01a217cc2fb80170b81001e2308a8f0946001c0b683d8967b0a1c14480cb11312cee28b81ad0949075602281d5150e0a1a51dca7d122616bc2bb8a3b06a225da524c2ed08ed23960d9831a86ff1924145c865114e0a2a09bc4b3026d0b4617288e4826f1b4c30e86c7114e1a9c43281b7128205cc41e883b09320954489802f06a2146c168841f01a217cc2fb8a87002f17ac11f8016811f0dfc09b808e90d306dc16588690c9a091c30c8a490501026614c8098967302c405a8014960b065413a4aff8a2e2bfa431c8630abd17163ac85c481330a7404c4ac5880629c437289b4957f092c55f49ab858e192432588a71082244c13748b78e1e2c120d8c63110ae2b1204cc09901b31d8c52c881e81330a5404c8861105a1dac39487d70fee22dc3c381b10702053c24e883501b21ee42bd82c70c92229c4f885ad102a1b5420a89aa893b2ce456e40d984c20e0459d88150daa035c45788a3093a036259dc41b110a1e1a59cca710dc906c643081b10ed523de0c388f70f1d06c60d88808966f145c2d74b358da6157a562c7e30e2a1f0c53440998132207c595876294f71b4c538c8570c6229a649b88b394d2093c459493794e229ea20bc325082e230a373c5870ab10cce43a8adc8133026406b86e6813302644308809116e0ccc373c86106b22052199c48d0665116e0c7892086670c0445741b18ba21e1a04cc09908360a541c0893708361b9c2b04099852a0e0404c8ac51029026614a88b701ae2cd437d87730eee1d443c384b30ac21b1c36486d10d4e214c349814f07f222a41f68441082a0ed41dc836b05f20e1c1c2809901560ccc22d8499092a06c428c884e966b24ec2e8876a966702b41fc82c712ea192a2a5c54b0c8509962ab826512c1236e46d82c69663058c39d4b2f8b8218340de46e78dce1b42596c8a707ba262459688168dcf1a4c4544359829e1b9c17d823b029e0d643414b2d85f608ea362c2db0d8927562d58afd0a3227522d3c53f0b4e125a103c20708e92cae2598a4487c70f8c2ae4b298116205a476c40311d92afe55f8920964f22d440a49759082214c4ba4b25902a0f343ff4b0785a20b4c3e1841b07552bae2d185a10a1616fa569c41b0d8e229c1ee8a07120608ec2d785770af2053c5594ac58efa24ec3ff4ab38da21a4c369885705960c9411b82fb063522de14a88b69543159c1d688550cca04fc0a585cc93ff22d43b047e588061f9245bc299116d05360a68b06916f22dc4ff877f0fce1f1c38c87631527158436988570c6229c45338a6914f70b1c536c13f0296174a534c17d00c9299e12780971279282620d8a66940f229c1ee82d104761f0a502c02f0066267438a49ff916e2186430856080cb0194137486190c2291a4adc4bd040105fe1fc885312b60e0c04c80ab02fe170a4fdc343135d255640b89f10f750e0e17288e110a60e0c4aa49f78f1614242df859e8287050c21d49af8f16142c17a802912dd22de14a88b693530aec3dc8239140d22de14c829d116d267e0c782e5156521763b0875f0836217242fc31b14e2217c53d48db91b624824b8c4c114d12216442878e916f207c45b88150f0e257c3b54965940a291a4afc41b029e08e416688858c92192c45388411226221249bc787101221761b6885c9247061c25d8a9309fe151c366490b84722822476c0ad0ade1acc2a4890a810b15bc1fb85910dca18c436c88a704de09d4042824d015e17042f3841f131122de1e3876b078e1e1c1e3881f078220242e8c239030e053c05685d09163066c0d08694912715fc4fb47f188d21fc2443c31300e6013a42ec0ad127d214620987f98012004c3fc47fd85e6248a3fcc0110d3119560048011002619523fac40d0bdd1fc60e584a28fdb132418047e989b229e2089c2c702260aca3f2c86f13691f8639f88f88f931424244479388261e4a3dec4b710491eae39f848684cb099456947a9877a1cfc53046678012004400986668f27004400480130d6d1de600981a88ebb00240d4473f85e60bbc19780110026)) (q (ReplayFast.packedGroup 6 0x291c45286490ca2229c34989030b5e05342bb8221082d077e0ef82a50041077e0ef8861101110b623088f483bf077c1dcc29f0041077e0ef824390c21e1a0efc1df12760ee2057c0af05da23ec1214143883e050a165c17912f101de0aa82cb00ee1102121c0af0485107604d8a7e8773053c436435f86a20d3c2d743098d1a212c3268a4683bf008415281de83bb06940ee41df81321e5401081df060f0a7c3b741df92761e820eec19d0d0d04e6387818104dd03663c787e50c95008606c80210132267c09c876281b3008406c413986061e6209bc6ab060208ac1db813903bd01fe0d68afe804301fc010886880ff008409b807f15ae239203fc09900421e4412489c9148d01463ed856f120d008604c80510ea601fc09b81dd00421d84454841b0ea61bdc3ab875b029e291c45286490c96194443288a710821a4c36e89030b5e032c06685770af208844bc885902c6006c2e187750cc60fec1af843c80430a8c010875080a3014409b81dd01320c1c184437f84a22504432891686130a8c3be876f0836291c324828b10e50c1e18180510132257c3cb4051826e0a8c03f81dd026e0ddc04c80510ede291c324823b10e5091e2bd8b190a3908ee432828b132205ca028c09903ba01fc09b8303047500861bb814f058e1924325886510821b7442c80bf01220ed4355839f07b610b4030813301fa0084028423b877212344428415060208aa09bc099048e0c1c5a18137164e20d209bc30901c204dc11d8ad7102d08ee20d856114fa1b1c2a1856f10ca0f744538a07050e24e43fd841d03662d0411d4307848e20f41bf83068477106c11d437f907a091c2e8807f03ba256c40a8787083625943dc878f06fe053c4d480b708361ca43eb87f70b061e3c324865110ca1a4c3c988a707ce10cc48185af122610f426b857905120a1c06681b310e91e4e1ce85a10b460de43c94875884e0c6c35d835f0b9920f604c8b4b0ea5091e123883d10d32b5c3b6483d848e20f242ec865114e0a244c88988907b256c56b8834848f21d403f81dd0ba2026452c83770f421e1c05b839d086620f4413885d105a119c44983d90f7215ec523864910ca229c510824690bb053c05b87a10d8712bc361483d86ee02dc1ce84330afe1ff454287128d8708e4361886905761ee2183c76b0ec21bdc3ab875b060d04de09b80e3107a1b1a3c8c6ff0f1a1e4424e87a28d1f0f9c4cb45d190ea026418187a10dfe1e343c88a928b4f13042308acb13d214244f743338c6a1bac36e86d70b5602fc0d685171385064618b86dc80ff01fc04c81910ea61d7c0a7885d11510b2609e82c885c30db41b880d0846f026c4e8419180fe07740a785d1032208dc199880a846f053c1fc885d031223920c8c191046e0a8c3bd4237948e19240e9c865136227da0c8c14f10ba06444bf417f829e0b2c34782370ba6179c17e817e8323053c42e83f903a603842d987d105461e0c0db841b083e105437d87730efa15ac25484cb0f020b840c88aa70b4d074e0e98a470c920a2c4fbc8050d171f4440341d383a61a2c4bfc2a30f0919b6172866d16060e1248bc6490f1d1a2e0e983f9029e1f44151878305161a2c21d41d3829e09244bf89ab03a622922e8c07f01321e542e886ed85461dba1dcc79d0fa21e7a1d9c5b311790b863b986fb091a105418083b9076602fc1b581730c6a18ec31b88530d261bb41c2836105c22752472c2a30f1121ce3c187d10f09001e17f80068b2f24e438a41d58b66165a03fc14f00fe21ca0bfc4bb02fe0b9431a865903aa0c4a436c8090f0e2176056883996420b1a3c9ca8d0b7d1abe11e82ca8323115425781b7074a25040b98255017e03441dc85f305f22a1c24c886d0322292221bc19f034e1a52123c2470aae264c14443cd84420a1a09bc13701c50c0e12489ca83bb0c0c1e681dd01b10f1e2058792875706dc35043938836053445383dd10ca20e448189130b5e10dc066828704420fec50041dd86060f341e0809903ba1d6c3ab86f70ea61dac3b083078836053c11dca7d0ac2150c36386d30da221941ee88570d260a1c20e82cb029a0c9410c8a0083bb026418183c1079a2d240ee823b147622d441a423b965220520eec09906060f341e08b4910ba02dc42e814f078e106c35788e50756053c20d87f70fae1ca44d48393104e12ec3c786490c9a194443283dd114e1864349841d0476240c48985af029a10fc1928b3d060e28040c881dc872728641c984330afe27da1d5c41b121e29f436385410aee15e41ee88a7140e0eaa472cb0b105a2b4c2b2485d878e106c0a7885d0f0e1dcc4878a7d0d8e15042bb857907ba229c1d5c3ab156616ba42ec41b0d5e053c2c988a50d061a5c37881b3160e0fb41928b3f12050f1e4ad881486070264181885d122e20041e3880d06da23944cfc2a30efd24fe2c4881d15f6165e265859691cb1d8c3cc8801015a21644cf86271032219400389b11035217618180d88d1f08fc0a582ca8cdb19b4338868f086f229c43285ad0516244c2d784370aee15e4143835d11c90c0e1818875078e2174454c2a30ea121d60a7887392f61daa181c099060601fa184c7a3116a1e5a181c917078e0c240a788730f7e1f7c3ff841b0d5e201400388030976291c324864b0ca221941ee88a711c21a4c20e89030476244c0a6843f167a) (q (ReplayFast.packedGroup 6 0x1b5c2628b0891f70c8c4f246c39636189a06cc8ed01b21d4415186c291eb0db42b78af891c7192443286a710761262454c297053a1cca44cc14114c9224e05682748f170ac4393c167037d1ba659189708dc7007438746c3846e1cc21d4c1250131005e324864d10ca1a9c145861902e6276c1d480168d5f1da406c8832803f01540cb8043003e280a34fc1a30839082617284550c82238410482b08d3b10442ce46738b3a113c2c0842e8ad3287420884090bde2a342b4441d8b6e1072104c963041211da336c8eb09fe1b7c34f89628bb320b425484ad104e20c42db850b0b5e14ec4c682f506460d944eb45af8b6e1334285853b0905166e2db856d0af61ee415d8a1d0b3e1024546458982961aba278c421102911b61e289c0887b0db4105441d8a1614ec55842c186da0b044dc4109821201c209ac55d026a1a82184c8b10ed5031606283090ec60e0403b877f00fe1d141508a37103d0c26062807f108a1d120fec865114e01b451485aa82ff067c48240c580fe0e0403b817f018a1cca0bfc0c500fe05fc430874c82ff031414b82a115ae05fc0bc807f07021d3c3988735083a0aec3c780470c9205741288865031607f44a083090e8d107603f82a10e622b5c3a7817f0e96075420e434b8d260d2a20ec18b0e8d05fe1c0817f15ae01fc062874e870700bc2364361809a12f40f1417f82fe0d841c1841d054221143b1441d8706207c51b817e87f31c9c1b44383818a05fa1b0c17f00ee1dfc062c3f90142054c163864b0c9a194442985fd0d2603121aec50709e105fe03f80770e661d2c20e817f05421cc20bfc74507f205fc13e83f903aa1d1c25d83830c96291a0bfc5b30e8a1bcc39c858902fe0aec3c7815d008e07f43248651029e15ec2cd88a70d2619cc2d584410a2e0d6c299836106ba13144ea874882ff1d1414b81d50e6a1d1c21e87490fa21d140a786f30e721cf41e884bb070619b41d2864b083e05fa21ec14f03aa1d1c14b87350ab61b0a20ec07f0e9a01fc43087448613166c44940c5871a110418580ec80ef01fc06280770e822004184880a83ef0eb40fb43098ade1f7c3df871110f6110c324864b0832229c420886f0b5623f44da84d9067619943318af10302064c2e5870f012a25b203bc0c500ee0c2411b882087ef21bc1d6841c846f051c0c4c40303110216324864d10ca17f414380ed035a00f40fa407780fe1d143a783f7136a1b8c34986df0ce21b9442b86d9114e15bc37987390e7a26242d5841f058a08dc03b821b010a10f42f3441d9082225413883ef149d05a642c809912f103162d7807f018a05a43a0420f832a24820b4c80102a6027c485875f05362a6c3ca411d81920642062c5af00fe0c2420e85890e8a2bec40e826b028e0af41568583014e242c3b1829b0f32092445d88590c4e212c432864d050e0b0c11a80a710b218b442d862f0cea176430080c50182092438c87c70fce22445708049123e17ac0c081b902d2181440d843510321a74172836f08f2041c107811c886b295c4fd878a883b01fc18485af127e162457d8745014e20640ca82750c5a216c31786750d3a0b942a2838d136e11e2184c30900fe054c05382c712da1924325864d0a861524124824d049e229c42088530bfa240c2d6894f0cf210d420e895d083e0074374489393de1d22184c5af00fe2b0418488f70e6a185614d87308b5f16bc40f880907f21852434c649114e244a3e4c5490639185603f85af0e9a207c40480a712ea192c43d45af80fe16bc2e8ca370e8916be03f85610da6215c49d887b0e8110d616982cf0f7e253c39c441d805e1c4421a86f28133006c36e80810131026e04d8981083913be47189788407012c44c41558c2a25020a1c1810b82179c0aa823d1101026616282c70dae01d410c820280ff00840a185d10b5e050c277882101321e64010807f10d11cee2b78865114e1f9436e83a7131101fe3e4873b103601fc442c6270c921b644bc82c5041a23f203fc2490ade219445386dd131221b440683a70cae114c03f486d86ee217239dc7190fce1cec363894c8e7715bc43288a70e761f9436e898915fa157c1d3872e90d30a9440f42eb85d602ac1c5483d950e247203fc865114e1b5c03f85aa882f15bc20b47e58492219445386570dae12442d5473b90ca229c49386d689df050c01085d100420a940a1881f01321e64010873b096212dc40d8819103a1184558817912f22104277473b8492157c51886c70da6219442b86310dba1b5c16282c704e202040b18219027e01d4054873a8f9309241e08561101a1b1c369886510ae18c436e86d70196033449e82c5058e25e400d821900ea2cc22d7c021054a16ba3c9c6490c9621944d94791931a0bd2359c4630f9116be0a1881f028600842d785d1853e1dfa2d7c143100202643cc8597849202b449e457786f227ca1dcc4c3090d090e23289288287008415283b90286090a216c4c70859050e01082a50285077e5518a60828716bc2bb824903be050c43085970fee1f5c0a68814828703841d2837710c21f5c394814f114a291c32488650dba1944349864b108225e442c81630036024404b85c1073a17cc1f3814301a116be2bb824903be0e041e0859710c21fdc3eb814d164915de04c88610f4110f60c981810b81105e12486b2829b106c0c880cd029e) (ReplayFast.packedGroup 6 0x6ee0a380a101cd06ae36386d310ca215c31886dd058e21641d48978830b15bc36388a70b561b2443786d310ae03142188185058a086c3974185936a0fbc1ff856f0ac21b1c36988a710ae26242d582c5084a086c0fb40d9945e28b4508407382a22202023c7d70e521fdc562401f818a0e0400f8047099e01cc2dc8417083a142c2d781a505ea0d940f6853c80e701cc00f8047099e03141c080d90b6a2aec152829b030a06ac37487ae83570a842da86e90f0506162da86e90e9101ce023801f018a0e0424681bb0b7201cc20e850b0b5e069429d818480e7031402381bb067a007c14d82a500e606ac193845d056e205a22ec073003e0a9414d823703550c9e00f8073054a0a6c0d587a3003e03140dd804705360cf447a8796837701cc00f8047099e03140dd8abb054a1d2c4478327003d06ee039801f018a06ec053829b10661e7c2b782b710b2204c33c8626837701cc00f82a5053606ae0d5874e80e7123400f8047099e11bc06283810dda16e4150807314a616bc29d898d030b23ec17a4073803e0a843c482a5046e1cca023c01f018a105c2da8073030a208c41282a509a20a6c3a38abb0f36203c064883f0d0618f436e851d0f02011c2c182bb0ca9061603980c5082e007c26482a115761e04152829b101e1d1c15b879a80e7031420b85b5003e1dd436184d105362aec03982e505fe06ec05389ad0c6a11741248859030a0a1c317862d102206b433a885b09460e34229854d07ce167427a819508f11176053879712ae0cde57386768377031400f84d115760a6c3fc87e5033302b40c2c859111a255a039c0c5082e007c36184d115760a6c152877508aa12b417288a9014e26b431a86a90cf619645028073049220fc45d84ef050e026c3f187c3033206140dd85c3123e2264024889080e7281417284ad08aa1e343cb82fb08ba10f424a80730622146428d8337137122a617284ad08aa1cd43c9c19509dd1b0e3ba84170d861e4a3d7c811056e1e723c9c0c5003e0a6c3c988a907862aec3f684c90f5e1e72454c79f111f0adc40947f9854a1cd23f2c5b510221d0c2648ac28d871234062877505ca0c043c989ad0cf61b0c3cf883f10260f0c3d7c2e5135a18d405388590dba18bc05f8675076e0dac18e4793803e0a943a54775818a105c00f86ed054a134414d8abb05421ccc3b7877d0192051c050888f12ad1bb600f82a10f091b0e14d801e8cf31f941e1836b1635105e062801f01b20a9420b874f01b6188414d82b70f4518861508788888b1b0c42c4417846e007c15282a10e660a6c0d540d981b220cc20b878486672b941994417803e105c193c29b0f3d06ae20b873481b30a8400fc0c50702036400f8445000f0c9c003401f8356031406c87650dda007c3a880a70c4218bc316867510b60b944ab8761157612a44d389588c43269c33c401f8dda03840d58765018a03642da8381088a02f40238793052e1f443a987670c42115412880a1028e15ec172801f0412192c31a82c314ee01b428e823d046a06e406087748f2706ac06286ed0eca0f0c3b082e5028e028451386770bba039c06482970ea51bb60d580c501b21cc414e8753079e1d9422287d10ece115431082e505461d444d384ee888b06ac3b443278b6a1e4a0d5c845064d02f62c182bb04b616842cf88d70812141c0088009002606ac05e8280866b1e1414b879e864f031406c8381064e0cd41358007088a0f3c14e87d104d61bb439087ef0f9e208c58f879d09760b9443e84ef0c4e18bc316884b0a8a115c43286750bae216c32686dd0dae11c4025c1b305ca08e40f085010586012c09288c3015a23fa376c71b096a1e6c0c786b185ca1154262c4770d4a18c444944458702031406c8327066a09ac22280078b6a132c285833d0a760bfc242848300520bd419189e5000e1fc40d444458e7a1ce437980c501b20e043a389bf09760b9448884450c4e18bc316867510b611c423b84530a8e151422a87490fa213141e1809b070a02bc3a18b45141511165608274866b0c9c06280d90b6a11141e788bd01b203141e787d1066a0a8c3c14335866a1bb20aac23903161ac40aa84f504a2167c15d8046866b0cd415187808cab167c2d088d70a0e102432a4335896a0b9419a46ed853a1bb2222c327018a03642da83810e6611143c9c4cb0a160cf414b853b000e1ebc2424445818a03642da83270e6623dc39b82390e7a1ce43a384bb05ca22a439a818b066a1d243e884c516460f0c3a1836d04a21e4c161813d029604fc22284f508f61a6c35288650c4a19ce59e80550429111633984110812111449587f88ce716742a687a7093e0d9429086730a7a018412248f78b060aec2cf85a111ae141c20487f8866b115411c818b066a24d2193c327015a23da374c6e9119923fe1f8838a91cb21f431388650dae06cc47f85ad0b5608fc09589768d5f001c1e188cc864f25fc3a540d9864e0364472874f0eda1206026818715e90c9e06286af01b2036c1b683a511ca1d3c3b683810f12013414b87a3161e0324417800710520b9424040db8ab610c419380db102d239606286af01b21db447283cf0ff61f6c39685b9053a1e8c4818829119a20bc4d8863510ca21043248a689207036406286af0eda239414e87a3079e036c17f84bb05ca063c43e84ef0c4e114c22a8865105e))))) (q (q (q (ReplayFast.packedGroup 6 0x6be0a780170042015c0c4807f0072115414e81af0ed21db43a985b9081e06cc467840f0b7215fc2c087590c8e03d438441b3881e160c4d3884d12f213d428785070c5a191c42d83790cfe11e20d7c07f007206cc2dc84af031e115456487a3035e103c3dc88dd0af60dac55f41af8f46103c2c181ae83672b243cf41af909a2374287850706f227f20a7c021054a005c010807f0072053c0d78823022e20920d7c765091a0a7457b414f802e008402b818900fe00e40d781b30b721f3414e87670f3a1c843f7814e83671da40c487f30fa61c94571818f0ade29c437286f111fa159c2d584fd09ee217a0d7c0170042015c0c48039053a0ad43a981910ec21cec44241898f020a940c48789007221cc03f85b5053a1d443b78039036e1e141d480f10efa06bc3b8806d0c7217b41d541af8b0609dc42640f1917203c44574189854a0a2c3a841178b721f3202bc0210072015c08b807f003e05544034117803e00e414e87951006045c40581af003e21f40e98626822f007c14e87950fbe1c4408b81af029f15bc43e85930c4e1b94378886509ee239436e4117803e1c6c0d74057802e015c3bd4039879e01fa010c017022e00e43a781b3002e00e43a7811700421cc43998747003e1d040c48745042a1d0c20d814f032a26aa10ac29b069a1fb44ee856a831316d40c4856a83ff0ddc45c8abb0fda2b520b4c2490ade189c36c89790f4a23f40bc855280731ccc08b80210e62007c3a086150e6a05a40c880390e8506462b7837703222c6c1f38aec832315bc1bb86ab012211120b4c7450e9613442dc856a822f00843988733003e1d0439e87390de60f241df87450e860a6c0a6873480731ccc39e87390de61cd40c88b13019a1bc442b86310c7a05a2010c733004200e43a7811706061cd208bc11703670ecc3a541178faa06cc3a2801f0e821d2408b840b06020d640ff8742822f1d1c257801f0e821d2c2d98116836716d42b584a90366007c3a085b5081e1f6408bc74703a226fc22a88dd0a9e167427a86170d4a215c318862504ea08e410a8117058500e601087330e7a1ce43798039093a1d120ffc37713e900e601c81b38e9605562dc88bc807315bc491874680431ccc00f874107920efc3a2895f0e85005e1358057002e20243a680b7052a0a7c468802100fe20c4151883502aa209c40480b700421e8403f8831054620d401c83e7080e10342f784d70ade1f5c3c786490c962194453886f131216ac2ca89090a060a1c4a081b3063621b42784039901202dc395888b073a1d641d18901086e155c1bc82f30e7e0a0416d850512de0afc0ff846b09e608bc01c42a38aee103c2db8a8d0eb221320aac26b00ae005c3a6828b11a1005e15182a1052e1d0439a873105c21d3c0aa8745002e1d2c2d984cb148e0bac2b54017854605543a282e10e9e0a5c39a82a10e621cf439c86f30e8e1d2c52382eb0fa21d24257801685d7194434986490e7a1ce437983bf07261d0a0aac2a305c21d3c1508731052e1cd41e485b5081e0bac13e87590ad605542e2874682ab05543e2874885d716842d2854f0f4e0d141cd42e185460b8456b874485c30a5c151873505421cc41e482e10e9616e419e88cd0e861d2417d81b7096a238c3c742e185460a843988747051708e443841af854a1d7a0c4c4d10e9500861e5802082e702e40598698820f12e4522405594e61d3a019c0330062126201fc251122a07ec0fc86490c9a219432a860d0c22170402e80ab00aa065c176803f0b9d0346170865680af007c3c386e30f42034441a8107003e0314418824f05761ee4128859b0fee1f5c394843100ae048608f86490b120b1c162813f046a173402e86890d76184409086f10c7a191432a41218b5616b4213831909c213741b4891506da152a08fc25110ca18fc453806d122a16ac11084e10caa109c082c6130d75015e128878f0c92192c432863f114e181c28e806d0f82245415985ab0b5a04ac0d784e102060414213831b0d6a1aec20080570b861734055814b0241041e00f80c51062093c15d87b904a2166c3fb872906fe1dac34f882708aa082425682e50c9618d437582c7058a147457e812714da17d417086570d36287c4b140d1803e1b8c3d087f70fae1ca43a68787020e1ee446880d104a215bc0c48889027e052c36c86e510ca18fc453885700da24542d582c504322662083c01f0dc61e843fb87d70e521e1c1568019003e1d343d088d10fee1f5c39480d18ade06242018889027e052c36c86e50dbe2194453828b10ae19c44a081730b562bf449b82550a3217d417580d0803315bc06284310312100c444813f02961b6437286df114e215c30586710b5616b4162821b0bd601742f386850c0a1ae4213831909ba0da41b686bf04aa2a1c08380ab0716006408f42eb8bce0db432c82eb13711b8e00f874d052a1e1a361c1c905211aa6094808707051a0e3c3890b0ed519ee43288a7153e239a33cc009002628f233bc125024e150c144465584a215ec3c5806c8287064c0a141f7846a07da1a7c34f0ca9082625682088cb32d3441e4327859e0c9a1a8c35110e9195616a8b448ad316dc32a44ef8b6e23da22ec2d5138d093e2db85688137093c04d43b988c20ee220bc1d116150f1e20783c6851f142c14743a99646298a193c0650dc609c215bca870511) (ReplayFast.packedGroup 6 0x6642328487090a1cfc27a837911fa0e7436c8865038a03dc29785310482055c22841c5802e00843c381ad038a1b5c3d041c188c613b20d9c4070fe90666057888b0d29062601080170f0e1dac0c3809a82d7026c0108017027b1e1c0ca8826820b04ec2c181048223107441841038b060af204dc0210e9a005c03f809b022200843a6803900fe026c20781030b0620c409dc5b714ad02be17980ae8207008400b874d00fe026c08181119062041615e824e8207026c01080390e9a01fc1e585831062033e20785b707c221341bc8a8c8137008441a856f002e1e1c3fb87290fae026c3d0824912f20d54313884b07e6101443288a70c9a1b7c36b86dd131216ac16388fd044204ac26c814b1185026e010809b05321d32057c0b50745026e0108835002e1e1c3fb87290fae1dac2b78a710dca1bc447e85910ace16ac19d84d90cc62734459404b82760c02022c461097e25bc24187f1005300a416b4039802e00843c3874d00fe20c401c809b106a01140bc841d030e1daa022c021013620d401c88310e9a01fc2db850b0a760114266841d0b5e263417a832306ca14f429989d703ca012c0578ab8808b008400b87870e9a01fc4048831013620d4449862710ca00e42db850b0a761dac02287a1136220b425f89af12de0d942998acb009602be1e282fe808b008400b87870e9a01fc4048831013620d44498627114e0f7431f85b70072142c23787f70fae0a0c02285470a7e02bc1f3859d0a9e15fc2c08583022217bc3dc881506620acc15883d509c605ac33185f508be10f417d8425133a040c06740af8a8a18bc33a80af1011011601080170f0e1d3403f88091062026c41a88930c4e229c2db80390a1604141f3859d0a9e15b42c181110f7220541b68044820b008400b87870e9a01fc4048831013620d44498627114e16dc01c8105102a0f1409e896102220c042b68434827b008400b87871012224c317867506d602ba088c3c501ae16dc2858961076a0c0420a84bf135e16c41b28a80820b008400b87871012224c317867506da02be05683868137008400b878711da2022023c193075a083433182c50e1e179432540398042005c3c38827032a00843a680170f0e01fc4048831008e00e43b582990f42026c2db882d098e1cac449862710ca229c36b81ad015e0414229853f04e6128428b8521009616c42968365082a17bc204844c820b02bc00b80210f0e1d3403f88091062026c449862710ca011c01c876b05321e8436e80bf0dae06b4316885b0c5e19d44538249104e0b942db882d098e11e427a8105102a09cc08886570ada02b4479838a82231cac1b58541076a1054214842b0b6217bc120851706810416010874d002e1e1c40480390ed60a643d08199104d02be00b80210f0e20243a6807f00721dac14c87a1104e0f140cc881481370084404804700721dac41380170f0e1d343eb883505321e840ca856f049225e41aa862710960fbc1ff8865114e193436f86d70b560b1427b82190635015e09e8854809716dc395851f0a4214b435184508073008400b87871012209c0c7889310961934316885b0bae18bc33a862710ca1fdc39487d709760b9423d84c50a8a115c01c87a10dae012c36e40398042209c00b87870e9a01fc4048831097600e441a818f05ca131422c84570a8a224c3168911109619342eb862f0cea189c45385b7008e1cac14180570136035c17284bb047207840ed803d058604f407e809107160f9c228844d06ce105421580710b62085c21381050381026e40a80ad12ad015e3a684bb031e0b9426284590a8a151c449862d10b611ec425864d0c5e19d431383dd0e521f5c1e2809b07120e1405788150b8e0d3c2fb891915be08e409282c2808f00844138057106a04443d08021002e1e1c3a68809091a1154023807f0bb20b943c941118042209c010874d0532011a02bc021101200843368826808f008400b878710121dac0c784af0d6101162bd8abe8073005c0108787008e2022010c021054a011402b80170042062414e807f0072055403f8039022216d4466882a8223044401c882b10661e7c26084610ade064417f858a835f055441941898042011401c818900fe05543b44189802e0084022811100720a7403f81551629053e2a785850b0e04a639f839a822301fc01c81550f0903c624d85aa808b008402280f1054a1d92078c0450042053c414803901e2208c3e8882481e3005c01080570312011403f814f105216d414e879b049200e44d888250c6a210432080f10f7215ec15989b10c6a2104124818710d6044413a40f18b062134283818713a609d40488576808b008415280170042015c0c4814f007206bc14e80450eda1d9c3e8876880a7189c09e8a5c808b00e40c7807f00a61ee42bd824b1242189c432863f056603c42dc87cd0f3a1b5c36e8087025212ec0c789210c4e16e43e687ef0c5a175c1258907008903c6125818f1242189c31f82b310ca18b42eb89070fe61e7c36b86dd010e04a45718045808a08e40f14045808a080a029c18f00fe06cc2dc83a90f9a20bc3f787cf0f3a160c078824910fa213440886270c5a13d443286230dba014c11c80cd0ce506ce0c788330fe61f4c3cf85b5081e160c124887d109a0f84313862d15c613d41bb88650c46216c40986dd00a611c406682e91679)) (q (ReplayFast.packedGroup 6 0x205c20d80e5965a039209ec0f1003e202c1e481af0071045e0a7818881e3005c09e811702aa03c20bec2510519055614d8155077e0ddc150817d02a60ccc2b787770ede1bec3b9887b045e1924325804310ba21bc1298255075a1a420bec3bf0f3206443bf415585360c640aa81d3054205f20e9c1530ade074c43d87970f861c54324864b0492036c56d88a5114e21bc4b6801b02c616ac04a85c309b20faa0bec56f0ede1df4064841b07d10556406879911960a843bf41378a1a120a078c117027a15bc01c801701c203c409b87b902fa05541bb834d0602130423081b510f619240fe8753009a08ba0dac79904761d8a0aac2ff054a06d40aa417d852e077c56b877e826f038409b817d06ee0d3418084c108c20a9c12d85590b0a161c39f839f04fe121a0bec13705fe05f40dac4c108c2233424f8acb0b7a14a44f7417d81c219f40da81d301c2084c33e413784c205f41bb803b0982118414b88cd0ab216f42c285870e7e23e41cf84870a1a00943bc403b86ee00ec1308301026e22bc11589f501120f6c2c38a61004e156423282d682fb0bfc0be81b184c2130423088cd093e16f4294851f11f21cfc0c6c587112d05f60c6829c81e3045c09e8039002e0efc17f817d0f7203c415282eb02ab06d443d84430c92106c432879714de2042078c28b05fe0bac07881550886106c14b877c82ab03c40aa417d877e0bfc0be81b101c2085433e41b18982118424f8acb151e121424388bf04ce06c210ac17d077e06d40e983bf02fa084e0da871502a621ec324864b0ca221bc3498212836b20343cc8b0f103506c627285590b0e1cfa0bec1b105c103c618c856f01e2074c43d88110f861c54324864b114e210443785ab02fa14641f540f1863215bc38c87c7101a206c17d84b5042a08fc28d81b501e108fe0a88141009a22642ed866902fa18bc42585f10dbe0c4c18a88fd06720d8a10ac4b5009a061c11f41b1877e063618c8215031a22d456e876103621b920c6c719031a1d8a170c3bf05fe0b84175c4c108c2127c28b856f028e10e2170c3bf053b051c16386490c961934328886f0bfa1a4c5208155042715bc45385ab13120ff45038b130b2a110440884d915fa277a0aac2970efd045e01c813d0426045c00b83c9053604140aa879e83bf051c0ef4213827a00e408b83c902aa005c3b487f30fa61c940c6c04d031906261bb837d0e261ea208bc13d002e062415082130f06045c3c2421385361dbc0e8829d04261df20dbc0c9036d0a362ef88e6847707f448b4199879205520c4c13d0072005c0c483c902aa0662109c0c905f6051c1638649036f21941ee82e0833306643b483c9098211842b7879f04720b143248865114e26242d584150a2e127c25082ff035a0ddc4c9828c83331da41e4882b0f3e12d40db865d10260ddc11d88c8831304f401c83c902aa0a5c3c2413d827a005c11b8188827b00e400b813d003e066414d81050f29066600f875f009a1efc3ef8711031905f6578817d012a19820c6c147013e2bd444880ed031a0baa09ec13d0332084c161c01f0ebd084e04d85b9067a1abc00f87950ffe2c3c4024199852e06620efc09f1429036e109887a807300e406d8317105104160a3809f107100e606d803905f20efc0c881050f360bd41a5410580720be41df837701b6005c0c880e1020a077c161834f0f310b0e1d4879e820b00e417c83bf06ee15bc06d80170586041414d875b0dee1d5c3b1887b045e192c021884110de22dc3d2434f82a60cce04f83fd155a2b7217cc0db002e0bd4199880f05f20d2e14d8764868306540b5433381b60c5e0ca8316863315bc4f087e70dde054c1a5431782d6005a082c2f501b600e40ca8105062e045c14d8766862f0a6c3b4430391fa2c7436642f991961e6a17ac2f501b508fe2b782c7135610e44b4864b084a146c11f884115e2174a17ac01703a2269c03742eb8bfa1c3c32689368587071400b416b828e027c50640db85861e24175801701c200e40b582c30f120a5c0ef82f9077e0ddc41484bb01b620840a988ab05db01342fe865b0292230418940db874a036a123c8a710ca091a06dc0db106505ae161878902d60bae150876c82d70b0c00b88170072013417687a301920bac41080a582d60c5c05242eb902e2c3c175882e85db0b0c51242eb822e20ca161c2770f020bac01c82c306ee0efc00b80e1009a0a5c0ef82ed103208be0a9822e85db0ea441242c385860bae150876485c31c0c47342c3802e01344078147052e17e43cd42b5804e2bca152c76303a61d82151c77d0ede1dfc06483f4853b1e143a884d112890a2e4ff876284ef005c4758a330dc908be22189910ba908563e188b50f8d080e25d89ec83c7062c4f341178792045a0efc3bf0009076e1df8377045627d419083db03bd074e20d84428073005c01c8077003e202c40181d30ebe076c40284c905361e5412488cb0ffe0f0c441856f0c4e210419941db832a041622a84ad0209074e00b801f100607160c7806e8333007c3bd418995ae20020b5c0c90e0900e601c813d803e0a843bd410589fe180a04dc01f100d00e600f880b10060a2c3af40218192219433d8b3b0519005e00b80210e9a01fc01c809b106205ac09e840f020905ae01088351062026c0bc874d00fe00e41e5872b031205ac26681c10366) (q (ReplayFast.packedGroup 6 0x1c55d84a900a60f0c3e885b3002e03840238297003e02f44028795009a1ee411c896a80a7005c003805315c601bc1df814706ee013440e8a470baa193405f835305d901be422880680a7001c010801701c2014c153828300dd026e1bb8aa5081e0e6c1a2889a80df120419a4053878616d404d804786ee22e4552840f073609f41a285a4800f008400b804700a61ee40038761003e1d7c0378199031901be3b4800785fe01bc00380f101460624026850b0b66132c2bd878f0c92193435388a70cb62a542d5881b0a2e266a051c77d101a21ec32685fd014503c640981891039001e003809b0b6a0f24207808d109a142423789d306f20e6c23f856a811b153c2bf8581025101be037808d099616cc2858297009a051c2bd82c70baa192432686510c7e229c2fe86930b5627ac076851704a2032429982b3101a0d6c08a8440811b05f4037c06f000f0664003406f852e03c2029c58300a61d8400f875f00de1d440468763023a1d4c13087690b66295c1d9841308160e3c3898646811b007c3af85830b6a103c52b876880df0aec0ea876880a7014c0a4808d0b06013403785b314ae0f9c0a382c70c9a19442fe869301da027c3be889d0efd02362c185b5081e295c037c4810f09014e15d81d505fe0a5c2d3879f10262c3c41540478042005c02387b9003e014c03787610ebe06342d984310792103c046857f0b0205ec323406f80de05a40a38191058e192432588a71082116c40789f1103106463be89650efd063e03b877a82f70d9456886ce82d30134029806f003e05ec0ef877a80a701bc0298785103a26f40a988da80a701bc04d840f079216d42bd8785137a236c029892080df01bc0b48761031b1d8c0c4c153144505a60268147052e05a44b285d501921e620bec81d12ca204a0b4c0a5101d03c63b488130f3e01340648147130e1472037c06f052e05a402680f102f7051c2bd82c7081e0f242da86490c9a229c2fe85ad01da10540488449126215dc3ac836505ee2134283800882d31d840be875281e30a5c02688130f3e032407840db828e029611c896703c101be00f875f1006013425d875f0c9e200a023c06f014a036c2d981470b06011c2408761011a055620d809f148e21a44b640db814a0552007c58301c216d41e4840f109a036c1bd837902aa143c283832f001e002400986c482ab1da43c281c510490296037858305762af414b8155014a16cc46b859f0b42051c283840b0c8e199c02680c90472251a052c583057601bc55e829702aa20743b48813009a032405241558f361d4c3cc84bb009a054c0f1406f82aa007c3af806f0ef505560708297003e1d7c3ff8795161e20140aa83d10d15055607085b5017a201a0a7c301069900ee1bb83bf0b0609844518461060200ec20781888293007c3bd8077000e201a08dc29b0f2903960ca841b013e25cc13a80430c5e18b4300869310b6039c19283ed087e030c22e830f061611da06dc5b50c55028e04f814880df200c0c7806e811b1d8c3b483c9081e21341f0850f0a0e17a2037c06f0ebd011e3a88781007312ec02681e28043046c01083a50072011c3d08017106a03943fb87290fae053c40486d5011a1e1c1248831099a05541de881f02a6110c20c896d01b62b6c04a80a30302172c09e4155849221740b4408d8072011c41a80e5002e00841d2811b029e202436a81510c92229c4c484150c9621bc0d180e111fa26d441884f507ce1334242896f091607042a683010e7e0eec04683e482a322b400b414f906a08dc00b414191fa26d419d83d30fd1008601c80470f42039440a82ff0282005c41884cd119206dc01082fb1059050600b87a101921dac02680f1828e1752023c039106a05543c38047074a03c44048039106a05543c3801701ca011c0ef8ad70f72207c130804a81e3005c3fb87290fae03c44c183ef07fe053c32586eb058e0b144c4814102a208d41fc40478072205400b88350fee1ca43eb81550f0e15bc0a3809f02d60b1c324864b0c9a229c420886f112a17f44c4827111fa159c20280e7074e151c02341558526046a0a7c0a7135a0b9c1fb411b80721dac00b8147007220d43c7864d0c3217f4325886f0c3e08e402687f70e521f5c02085d501da020408d413d8a0613ec332404b86ee012c0d981178b0a1c4a025c3bd06ee29840258116823723f44da83ad0ace140c08d86650b9605ec0ec8167042103c62b78877002d039601c883504ee209a06ec5db0cd20d8a01cc017007203c409e80dd099e20840a980e101ca0a6c3d1801f10160efc1a6856b05420c042de878908c2229416381ad0c9612844208529059627ba072c821102e03943d1811d0c410396410881708360bfc58680e5105d0376078813d0072005c3b680dd029e1ee40aa87a3003e202c1df8377048e245a0aac57b009a20840a982c70baa192405f88a7052e1e2403b85ad077e0ddc4c7414f8eda03840a7801f10160ddc1a683010982118441982a704b605542ac414f904209840a784c108c227e440583bf06ee15ac2ac85bd02ab16142c3828f0fc1053e00f880b077e00ea06ec01701e204f4410803901ba23144aa40dd803e202c410881705fe01340a9814f105e130423084a3035a05543d180c901b9055623084c103620984419815511f20634147415585de0e4453a8558829f) (ReplayFast.packedGroup 6 0xe5c047403d8076005c0028021000e007c1bb800f01c2103c1de88b9004e02ec134804a807700140078787002e008404f8583003e001c413819504ea20c4425864d007621ec40f403b877a033a01cc005001e1e1c00b809f028e1a0a00fc00f057a001400f876b0042003c3c38077101220c42db87f70fae005c2c18039104e16bc545841c8073051c053819505ca2bd413a89ad009218bc31685fb0dd619d442d831d071a1f244ac85410a8a0dbc20084ad08f213e4136823514f203642d8401f800a003c3c38481002d003e00380050e521f5c0108017001e207c0a98039007e00ec1bb82930f42007c41381a3007a1ee42bd8251115a192432888650c7e229c123869300da0ac415985ad0b56087407f841509c2277c35e844115220f9c46383970b9100f62c1825b15d60a0421983990d65007e01e87b90af6001401f82930f420744007881f0fee1ca43eb801702a2192432688a70cb616b420c801e807b001401f80390076096c0108583002e003c40f8153000e1cac39487d701c2291c0ae864d0ca217f43498831007a0f9c20984330876110426b841506b6277c10b80410502068445881f103da07bc02d835d00fa042415c404186ee02441ca899301cd00f632685fd0c92229c12d80210b06001401f803900760a4c3d081d1002e003c40f81530fee1f5c50e85a315b22a34297810b06120a0404880b901da039c0428695007a010c024854304a607d448f81c715fa20b201fc0050072003c40f8017000e0e943fb87290fae00843b5803b0082011c01f87b8808f0ddc2c1825b15d6045c2194041800a005c3b5804d001e207c0a980a5104d00e600b8005001e207c0108007074a1fdc39487d705761ee42bd803900760ddc523864910ca229c01f876b05261e84036851d0b5a16ac0d680bf082a145c44f8301077500fe52386490c7e229c023864d0bfa2194328857b02a6013411c8953008201e44a380930fba00fa023c57b0202107c48982b2807f0e0c06981f90be60ac412b85c08077001400780c5101100e6002802105761ee400b800f103e054c3fb87290fae209c52380390c921934328876b0cb61a4c1f682930f42007e2bd88a70b5616b4432811f00da14742568afd092614640dc80c1003d003e0108005001e00140108007074a1cac01d803f10121b5420783bd11720ad404682790dc100fe01d80050042005c42280528077001401082bb0f72001c00b80e1115a1924453803b081e0ddc1de8aa507360cfc1a288310b6e1c24478844900f6105459b85388077005c456864d0bfa192c4298649114e18fc0028827028e15ec00383a50fee1ca43eb880905ca028442281bb01da0e24024854906e20ac41598209145600fc0fc86a8800f00140108017102a00ec3dc8189103e003c003803b0579001e01d87b9000a20540038965103d001e0028021000e011c029c76b0d3e20c2023c005002e051c163864d0bfa0084003804d0afa03b44048091081e20c409d854f0afe2d1a01dc007000a005c40a80210b0600ec40f81530836011c57583e70876079c34b4047800a00ec40f801702a6001c40a82ff0fee1ca43eb802105761e1c0a6809f0f421a0c5868359105900ee01d80050f0e005c04f8147000e0084341816b02f20442003c005104e005c40a80070f0e011c40f81530fee1ca40724047800a00840078007057a00144138815000e1e1c02388090042160c00b8005032a051c04f8af504ea18bc316860110b6039c06487a104c220c42db884d09ea2a341bc88a308a60c3423c4047802e0db419b831c800f001c0028815008e207c20d80170526089c3d04047800e001400b88150fee1ca43eb803b0f7215ec0a382930f420944064886711ce08d411e86370c76190c3008915056603ac07381fb0202020c50b403b8042001415d800f849e20c2003c005002e1dac1018826800b005c0708021000a003c01d8047077e0a6c1a683010fa2001c3c281050f3d011e1df829b03fd00ee0038005002e00ec14d82a3008e232c082877c808f1dbc3cb81550f3100ee003800f000a008400b83c90b6a00ec268856a80770a6c3cf881311961e1200fc9df16020c42007c0050042001c007801f031e2aec2688806801f001c002801f0ef6005c3ff809f0236032438f4007854200160108007000a003c00f875f077e0ecc3b4400f800a001c010801701c2003c1df8377008e014c153803b0f7215ec1d9804d103a054c16385d50c9202fc4538a210769014e1df85b51576103c530808d0b75011e00380050042003c1df83b3002e038402380530f7215ec14b834d0602130423081b510f619240fe879e80a7011c1bb803b07b20d342308300808f0efc2da88b9081e09f404685a0801f00140108149000a0084007850b03aa0a5c15d827b0f7227bc00f879506fe2012007c06f002d00160038021002e0384029800f000a1d4403b83bf01b6014c3b4400580a6005c010800701c2007c3af83bf0ed21f4418082970009003e2da83c3008e007c007875e808f0f0c2da80470585014e0038021002e0384029809b017a028c1df80db8fa20a9c18081da817b026c0108053000e005c07080a3077e1f4414b814e8147026c00b801f009a200c40081530149026e01080530b66001c00b83c3014602f4007c00f013502f600b804d003e036c40140a38042)))) (q (q (ReplayFast.packedGroup 6 0x1b4c364885710de02ea05ec09b105a02343b384170abd02ee02d8aa0811b02343698857053e02ea046c09b0ac220b202ac09b105a023402a8748811b10c403f403f800a1ed401f808d103602fc3ce82510f9e1c8403f857b14fa1d242b08419083e054c36386d110ca229c34982870b56088426c831b06a20cec220409d8ca6291a046c82b004202fc3ce87b5017a20bc2db803f09ea1d24062884d079602dc04e80ce807f1ed4430881b018a02fc3ce80bd105e156c01f8823011a1d2451a8565134a1a7c415408d881e0f2c05b888b015e0e8c04685770cbe04ec39f829f09aa14240bf403f817e1e7405e882f081e094406880b70e921584363886511ce20441de803e81a302fc3ce80bd105e094445c881101a21d2447388650d8e1582068c40f07960e8c16f829f0ece12e42af86c911c2062c23d40cf8b0215fc38540c9946a157a000c0011009031640280c18042000205fc0bf052a1d2205fc09b146e20b205ec7ef0f9e1c8405e80778aea094403b40bd8aea09442af80bd0dca164405f863510ca19043248112817f15d42af80bd0dca163c2c8833b04a20a1c05f86490c7e0acc15883d5043a059c26d86090c1a12f40df40bf84a20a242ba858f0b220cec16282c7024a159c0fb40bd84a2215c31e8645058a0b1c14382b10246086403a81d70c1e1c9a01fc3770e460ad412e803f104611940468558807f00fc42b88b9016e02ee4568748817311844a8408981de022455440ad865e004c004801105ae0b6c1cd40ab8aee00e2053c01b15dd029613a826f0122151c25340a38ade1b1c36986c9114e215c43789890b5605041624007800e1d02050c40b10a1026e2ad8004812b193445080938ac20012047c8610009021e4218274810b160c2d0408386420cb428a407d9342158a03cc2390ed101de36386d30d9218fc42b886f10fd01be17d84b1093101b612888e680b708d4162405594b61582029c73f026d01360ca822c8097143c34e40499622274c2838824808f273c4994043832e11d201cc32f002219e2010ca370009000600285611486000200fca130909000600c8007003e1da4000829f0f09000600285610d92214c36986310d8e229c35387690fe61c943e980ad0cde299c3468893009200e449e840107e205e433182df05ce150c2a3824d07720004415861109622bf428c81bd092d007e0108007000a006400f850b0b6e011c025804d0eb61bdc3ab87550af6158436386d30d92229c42b88530b5a16ac16282c7082a145c10d823300ea14e429a8365097e191c180876709ae15fc021813b0ea60f9c23682c10ec101362db850b0d3e16bc15e815e809716dc28585830276167c1f384110576012c33787508097142c2db853b0b5e13343c840218096008400b876c8097008439687db0ff60014003804b0f4615840d5829f0f11012e010872d0ff6001400385610da61b2442b863110a60b14163823514da012414a8788809302b41938038800f00140038a590e61011e2c084090275001e00380190e96007c2db850b0a761a7c2d784cd131a057c15e8583158d00f609c85c2803300643a08017100600143df87110fbe00ec3bd8195007a00fe36989ba807b215c31882c5058e019411a8a6c80770a7c3af4019803200fc3cd80050076165c3c0403b8032007c002803f0f36005c0108829104a1fac38e843100761ecc01e894d008709442bd86c70da621944538857058a0b1c11a813f14da17d428e806d0b561244068403b8b060aec2b440198032010c00f8431007500f62bd8251024100ee00284b70abe29ac36386d30d921b4443288a710ae214c47085f1169a0d7c02382c6803300fc02180190ea600ec18340198e6a010c00f800513761b4c00c803d0e650066002874b003226ec36488e10da6215c363863f09de1cdc2bd8251023e245422a84ab058a081410340198e7a1ce4379874f0ade001444481850db2157c255811f0031010e0838004807f010c01f801705321d9201fc043000a007c2b086d30c6200fc52182950da217c436488e110a61b4c42b86c7114e29ac16380050df60d7c2188047808e04fc0a582e5096e012411a8a6d05fa178c188888701ba02ac51f404785ca255c08c88d8808700143a380430e6626ec369803d958200f2021c005008e157c36988570f1e010a024c963041a0b42023c4b900870a4c39840418016000c34c403b800a02b401d403f815a2c1201ec631160900ee25b82e50abe1b2442980398712152449e402194e6001200fc07f018a1d0200bca590009003e2b784ff096e2122003c055000b005c00287d70e521fdc0078787000e1ee42bd824b003e207c0a9887b0c92192c32686510c7e229c42085fd0d260acc48a85ab0b5a2b8401c84e1043e10644ef84410042059449040218b860fec331401f800a00ea003c005002e03840108007001e007c01e803f103e054c2c1878700822bac20584331522118c04f859f0d0616fc558817902d50106002800f0f0e005c1a08826807f160c1bb840f077a22e42d1839b004e0d145528a910e2e02ea01ec005001e1e1c03b803b804220c400f824e8073025404380e6803f003c15e8021003e005c002800f0f0e001c3958583028e027c01c803b007a207c43d816b0c9a05e42fe80e7017e20c4266850b1562122c4b7855508ca0bcc1808a3d115e) (q (ReplayFast.packedGroup 6 0x44627f8195060502e62ab825f0171019e06880668217214c4708a888203064c01e40e182a2167201dc807007603843af8b2b00090386002803b09620a7c06487408077001407087410222017c01a87bf00761214080801f03460d0c3af81e10146079a01dc4f50a16202c58b84bd0075038608880e10216202c1508809034600040c5c4f502a71b6c47e40e18ebe08e400280e1097a2942088c09b0222202400788028223006440588070316054c0f681110afe078c0f041ed900e07b4405875f01a2026c404880305761eb40f080ed03c61e54033c06701b6034c05e415382a6026c4bd88088317200c04d88090972062a0f6c09b1012200c25580c90031079e487800483c3001440581db146e00620edc02514ad07660e58b348223201c486859f0b42235c28381d880ef01dc2af40e1897a076c070801903c2044440541db897a001c0ed818b9006157c369861d031608e41b041e382f605740d741e18f7e077e051855e83b71efc088890f0146202a088c025029e04420ecc17b055d075e0e586d283ab017c06d81c1124a14142c284f3159a05bc001414d83821eaa059c5c30361021e03180410a71009604380250166005c08e81a301821d7a08ec0c10ef502ce2bf8581035e0cc404380250b0615b408e81790166092c49080c10c4e212c3df863f114e193415882b30b5a16ac16283d709c229e2006c14d001903a60a680e880e70534039413d829a04f20e9c14d109d03760a680dc828705340a141cd829a07da0e5c14d14e107260a68a6c838f053454e41c5829a230a0ddc14d0c1106e60a68664836f05342e641b5829a179a02ec14d00b906ce0a68662836305342e9411d800a021c0bc80250b0602cc49088410d922532059c0c10f5902860b2817e810f0014043854d004a02843af8ab1100d028601280c0810f01542a685110366121202ac5810afe06ba012c5810afe153439f81b1014212a4043857f0b021cfc2c1854f02f2009402a8413074202cc00281b50eaa1d4412589328167067c059811c836b02840d9c4a9148901562bf85810e7e0094008801300a902862bf85810e7e153423789d3090500962c0857f0a9e009400484130741021e2bf85810e7e15340438483090e24b4288850b0a260282043c57f0b021cfc2a680870363295424441af8022004c0048054810f1334267857f0b0206940ce81a3010e06bc20980a180220152043c4a90afe160c0438413156a10cc05086810496027c4a540878afe160439f854f074200143c2809102f2021c2b041af8afe160439f854f074202c400a41ab80261d720d0c547050a01ba0ccc3df06ad06460b2815f0309063e0a885a0831b00c459740538642014a09ac4ad026901fe225807e8313113c03f4185889201fa0bfc45100fd05660ac807e82af055c03f417d885201fa0bdc40900fd05ae203807e82d30ef403f4167888e01fa0b2c36500fd057e206807e82bb104403f4155879601fa0a8c40f00fd053e2db807e829b026c3fb85610d8e229c1af414b841626844a6400d8492157c518894b0d8e1b4c4328857001a0a220a2c2250c6504a62328128823f15bc4c485ab075a26d447e83d306760c6a076c57b115a1924326811f114212ac2af40e981da03a40a2891e81b30364131855880ff026c40f807f0ba1029631888e10149026609f82c6801b003404c4149816e02ea0a0c3770ab1043e1338269002900a60ca810e8007000c01440458006011209dc0030d8904e60018af2826f000c120413180060b5a094c00305b9048e00183288243000c16d411d80060c7a08dc003026101c60018070822f08940e640a781d602fa039c0a7047a01ca056c4bd1265029e12585610da618c4137818110ae24f451c805b014d015600180210d320c7c194832b00fe02b402a408585760212056c43107960f1c05640b98b320eda000c0b9000104563618000808b0114000411394960002088c4350001042e216800082132ae40004107891a275a080c8f9000103fe139800081fb25bc00040f1891a2692077c943000103ae0e3800081cf072c00040e58a42000206dc51f00010366234800081a7072400040d1898e0002067c4c30001031624684d2817f129400040bd89420002046c48d106d01a6246852480cf119c000405f88c20002020c48d0a4d00de2468300806b12fc000402b891a1352001c005017a000c37e85610e0e1c3401581aa801b0494163400380be01a4033800d11aa000c51b86f5079602dc01a803701fa0a7c37c85610da6215c02b400d87020232005c3810181000e03f897b001a0104001800b02a61ada00ec10f003a11ca05ec701000a1c1c386802b017a0a5414c86fd0df229ec4d1855e817b00140068a370081023600680030016015606086c080030014000882f0f9e012e05185608003015440d80bd018a20ac00080551036160c426840f011a0f2c025813b0a0e1c2c01fc37907c1000605f803f011a038402a881b019e0af4000840f0b49033e415803f0f061ed404680e100aa206c283850b0a1e1c2c4118409041e065431388a7000215ec46d85ad079617fa046c09b011a20b205dc37707820e72046ca370e9100fe062803f011a20bc15d80bb010a02fe02a881b017b16dc41540bb811a20bc207805510350236046876704721ec404687670fde1f3c3908503017a) (ReplayFast.packedGroup 6 0x4bc04480bb01bd002e0a7805b003e05442d2802700aa059429e80d10016001429c80e50076001c2548a4c80770554038401f8032009c0a781db0a16017c01a815d02a2007a013c005029e009c0ed815103c600ec060811d0e221efc042806d0ebd00ee013814f03b60544060803a804f053c03c81af03c6143c2d2801901c2040c03c81af0a1e053c04d801901c2153c0b28107018a078c0f985390082018c0358027029205a403e4027829e009c0aa815b03cd01f60b2850f03c6053c0508185026604dc043815a80f3053c191850700aa0062036c5070646118c03e404f8aa21672023c04f0f11002e002800b0eaa0aec3b686f70eae011a005c00b0ebe023c069815100da1d4c063814f03b61d9425b85630da6215c14a88ad0e6101b6047800b0ebe034c0a880ab02d205543b0873100da05d443280790d8e053c0ed89bb0ec902ae063800b0ebe023c06980ab016e1cc40a8814f03b603b43b240ab82a22adc3ac83a3018e053c07086290155034e15682be805318d4432886f0c9200a2065c15101c201543ac80f9067e032a055c5070155033605b802102e5009e1cd802705ee0c840b28191159e05fa065c0f502fd031e00a8768813313340e0403d8a0600f404c40c3849a042200ac09b106200543c2829f0e9622b432688a10136158441840bf87820ddc530888b004e04c2042c1d701c5020e098839e80e301c4050407d899a007a003c00510c2001a02dc5070a1e06ba003c005000e1d3c3798739008f158436986c910ae21bc014c05b058e04fc03e400780521e9c003850f0e95001e0148005004a1d1c00384b70aba15b436388a70b56145c2d684150da6215c3d381510e96053c0b28539031208cc1644029800e054401487470e96053c52b4029800e0544002846f00521d2c0a780e109ea141c28781af06f2011c39980850e6e15ec52c873101a200fc25b81690aba0bfc363863f114e032c2d587350a2e034c05f4047800a065425b804680531d2c00284ab0aba1b24470845508de001c0a780e1031e13d4283850f08e606bc16f8029010609f439940a582a2168a04ec0150f09023606088068117004c004801105b101f6162823d075a06dc2b3813d02e206e2027c6fb01361e1c3b9804f096200cc02ec6c910de1b4c42b86c7114e15bc58b8989058a26d416381270a060f4c0e6404f80661dcc0514033813615843c3402d811a115425b8239046a022c0cb8183041a157c36488e108e6115425b855f0d8e1a9c01986a10da217c41ee886505f60b3c171805d005a0c5406e807d06c604ac15b866a805b12dc22a855f0d8e0f7435382cf0d42017417d849510ca00b4027807d013a02940d083ae813b15241d3828880fb0bec10583b106ea170c06681b0809f00b417182cf05f612dc0e3804f1532082c1ee86c71375013e01685e30b86013c061807d075d022e045810505d20b8c167823504720bec22a84b713761b1c36486d107ba1a9c47085f10066246c18a84f9013a013c4dc82fb04160ec41b980c70389027627c82e3059e17842f1809d15320dcc105408b88aa12dc0458476820b023417183630cd60b3c11a8455096e26ec36386c90d4e229c47080331236037404e84230af216b202ac05501c103663b08731138a1d7a04ec4f90a0206ea046c4b70139017617d8495044200cc046818d0c220dd402e83af0256082a065c2510af60acc50d8a0e81770ddc0b4839c814b137c541409f8a5603da04cc5710ae606ca046c495093208840de403f8816160401f4083925e020a045c8e10d9226ea039c42f00fd01be40580b50d590056037824b002a1e7c039874b015a0a643b4407380de1f4c3928072802b01bc3e98725002a01cc3a540158016201c00a883310c2054404580bb0301022e037824b13961da439287d3001a12a4005880701222ce443c81610c4e212c432864d050e02641628589035a086402e82330c2203dc0df819d011901be0058807002a20cc43081510fa61c943db810f011601bc12480cb020a272c00688130e961da425487bd0176090c59c406f90c2005441987b70016201c087879f00de204c052815106ee0e742c189c5167200dc06c406f8f3e01bc04f874b0ac21b4c14c81c880df1edc087808b0fa61c942b08a67127a1b1c36985430a8e093435388a70c6207240e58b0504ea20940bc819300022bf40c6806e821f2184005880702aa029651b874a8117005441985830016201c43081510116209402483790736009c23e810f0ab1022e27a80151066002c403886102a211bc0ca808b0da60294364408b8f7a157a00ac08b002a1d2c04f81470ac21b4c36488570c6221bc166827504e2150c106858e802b005403bc769097a157c0e486d2802b002c403811102aa1a3c057888b00ee005404881610fa61c942b0898b14ce1b4c364840507e60426318886f04ea0eb40c981d280ef002c403811102aa02bc44583a311be02ec09d873f05fe1584363886505321e7c1248077038607a4038c15902ae01c203bc19d08d604243db84b100ed044641287bd022107b61bd81208393215c3c787688303032c40940ad830e02b200cc0210031032e2b086d304921f4c39288570c6218f436e80cb04e209bc16282c70152060411a85c30391079e217818883c305540a8888a814f017c067892d014e048a0d1c05f0909))) (q (ReplayFast.packedGroup 6 0x2740088023011e009c0aa8099014201ec54b401b853e008a00cca67132a262c2ca80a900790056063800b0ed900263c4800b0f09001e2b08a67127a1b4c06186c88003010c04d80010009000e012801a8003001c430800b00320bfc03b802302a20554042800b03c2017c0468009002a0004044800300b90026046802302aa0cb402d8123014603ac03880088033008c00381e102aa0544012805f06ee05040a480bf04ce0af4052801502fa0f941da80d5021900560338075035d0026291822901ed001e02f8007000a0024135801f003a1db44f187bb0032027402f80350092005200ec00904d6027400f826b005a007401a805f0092007c01189c501ae0ddc1da807d04ca0664050808b0352039c018402d803e09ac01183c1003b054c17f84f50039007e14c80228013008c14a8773001100760438acd0089001e00387d70f1a007452c8756803b1f6c2b782d505a6008c14f87730492014401f862709ea25e40bc80008037019c03a8038802b01640d580a0802300cc00a4007801209ac02f8005004600443d1872d001a12a404e8049003612f43b68079000e05e400789790d5a189c0588865004e1b5c00f8a5e800f055402f8381012e02840038027111601bc075809f0225006e39680090492024c49e86c70da6219442b86310dae1b7455582c512f2086404081428023008c004800515ae006c00e8179002202c40418753097a0132008c00504d6009c04e815500be00d402489fd012a03fc06d806102da014c343801111150076002826b013a062c043401b803605e44bc862710ca00bc014401b803a025c27a88fd0db21b94432802f0035007600284a903bd002604d8009005a012c41a829314b21db2007c01d001d029e094800e8093012400740318062003a04cc099001d0096012800e8147029c00740a1829a003a04bc1a3001d016602c800e812b2494007408d819e003a000c001001d017e02f800e811303bc0074035806a003a043c0fd001d0116022800e810b02bc007408383ba003a03ec7fd001d01ee39f800e80f324b400740758a12003a038c19d001d01b60d2800e80cf1444007406585de003a030c2f3001d0176241800e80ab12140074033899a003a016c789014600ca00cc37900310026016804b0f1220d43a78833053e1db425e8201001e02dc0138155053e017c01a814d034e067c02a800901fe036c08b8010805b012c51b8834803f06b407f40178abe211c574400f800a007c00780168013057c0044017805a20a400b87810f961c740028093132e299c36986c9080a0fcc318886f075a06cc0808064809b08e42af88e90da61b24318886f03d604644c24029800a00a40064017800a005c51b829f0e8d005e00b8764803f007c02688290f1200843a780050e5a1f6c02e800d0f46018414c876c80c30764002405d896e0012026c01f011e0014020c00b0139007e00f802d802e0254523800b018d007e002801f005a29143b6402d853e007c01681470e9d00b64318004803f001425b882880271f6c3968012803b1f6c396819d0eda004e25e81d88023001c29a81670a6d001e005834700ba018452f84eb09ce13a400f8829000a13d41f3801300da002c25b87db0e5a157c36386d30d922194453885711c200b40d680110f46019c026891b003a1e240c180068023010416282c70b1208d433b81b4800f12dc2af86c911c21b4c2ee86c70d4e1f6c22a813513b2125c2398817060a146c16f816906ee0e7c0088091016e1e8c0748006805b002c25b855f0d922384038803708aa246c239817905be00b4026881700ea1e22016c4b70abe1b4c42b802d058901d60b48377073e004405b80cd017205da038c0d101fd01b6005800500ba01843b68a430016007c4dd882880c3001427a83e70b19004e414880b096e0b9408586c90ac5004612c8558801305ac0aa80b70012004c0088121010501760b5804280b705ac46f401d88aa0072016c23d0059016601a81d480ab07b409c401f88de007a029c1e50289013e054809703a501261918052806300d423180db017900be017803112fa1bfa021c0c1000a01240648043000a1efc258804b80960012024c0070092010c00b875f0e221efc027802905321e52014c01b0dca1bc4014856f0b56092436b83cd091e047a00dc8570c6218f416282c710b225e436e86d700ea020400d81250432058c059404f853e1dea024c00500861efc388803a8087202c047800b01190106143883b00862a1a01fcaaf0b1d00ee02e855e804f0de40aa816b0739007e024828f1065006613086e68017053c005817b03b6006400f815500470084003401f829e002c0bd81db007e053c005817b03b60062005c14f004e016c00f815100aa03840b2854d0a9e160c005803b00f60184036804100e201ec2d28323009e056c035812d00460e8446982f102620af41118245033603ac0bb4023872e0d24011805880e323bc0c2406d80b6053c00f80e10b0605442d2815512921d62030c00b0076016c00f8151029e013c013806d00c203ec065406d823604dc097811480c301ec122806b02b500ee005805b029e007c070856d02a201540b2802702fe06240b48415085e01ac030803b0a660344122403b800a145c36585a88017053c02d801f02a201540b28027013614f429c80d101ca00ec00582aa8083) (q (ReplayFast.packedGroup 4 0x7400080030122011c00486f70eae03c43b6855f0d9221bc44a8567080a001a004c0230002002439687db053212c400687a28013008c0008011000602c405a80a7012212c42af894b0da6150c318884904ea13d40bc805480070004011808f02aa026c013801903a20024012800b03c2054404280bb07462adc4808021005604ec032807b000601540b7816d09e601a4118806300d60a440e780f300e5002600c800f0012004c00080190966005a004c001011e006425980170011003e0118001011e0064259802702aa222c04283a3027601ec00f8187047200a4056861b049606b4007846b0f7500a6000818709660132010c09b0551007e0008023011e05541ce836b07460b7c05d801909661df42af814b05f61b4c368841510ae17c4188835b00ae01fa00cc019003b023c0204019800200841c08037003a1d443b686f70eae03c42af86d30d9218c443780290ea6036400f83e70031007e011808f02aa0214011808f02aa222c00f8161027500a63ab86f700521d4200ec0010046023c0aa801d02f201c4036804703da0e741f3802d096200bc14c87a2805f157c36986c90c6221bc4c2402d80020a0c12489790c4e219401783550fb612c4006401f80460004047802702aa0e8c1ce807b06d6135c0a583e3084210140278006803b) (ReplayFast.packedGroup 0 0x10c002800116560004001808f0036005437b875701e200ea001c0011656))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h31 h32 h36 h44 h56 h58 h59 h63 h64 h92 h100 h122 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4133,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1072 u69 69) u86 86),(R u14 Z2347 14),Z3437⟩,⟨(R u1 Z389 1),(R Z1339 u122 122),Z2583,Z3722⟩,⟨(R u14 Z602 14),(R Z1814 u100 100),(R u22 Z2772 22),Z3906⟩,⟨(R u22 Z869 22),Z2117,(R u121 Z3137 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4151,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1148 7),(R u63 Z2394 63),Z3530⟩,⟨(R u14 Z453 14),(R u92 Z1435 92),(R Z2642 u123 123),Z3780⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1891 101),Z2839,Z3929⟩,⟨Z904,(R Z2168 u122 122),(R Z3207 u122 122),Z4047⟩⟩,⟨⟨Z155,Z1215,(R (R Z2461 u44 44) u64 64),Z3591⟩,⟨Z496,(R (R Z1604 u96 96) u127 127),Z2675,Z3835⟩,⟨(R u32 Z764 32),(R u101 Z1934 101),(R u57 Z2924 57),Z3951⟩,⟨Z943,Z2253,Z3319,Z4086⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1274 121),(R u121 Z2516 121),Z3663⟩,⟨Z546,(R u36 Z1723 36),(R u37 Z2716 37),Z3877⟩,⟨Z811,(R u36 Z2029 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3991⟩,⟨(R Z995 u28 28),(R u101 Z2316 101),Z3352,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u22 Z1083 22),Z2358,Z3456⟩,⟨(R u65 Z415 65),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2592 u122 122),Z3757⟩,⟨Z637,(R u36 Z1830 36),Z2784,Z3914⟩,⟨(R u22 Z876 22),(R (R Z2141 u44 44) u58 58),Z3158,Z4032⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1165 71),Z2409,Z3564⟩,⟨(R u14 Z457 14),(R (R u92 Z1442 92) u96 96),Z2647,Z3786⟩,⟨(R u7 Z716 7),(R u101 Z1898 101),Z2887,Z3933⟩,⟨(R Z911 u86 86),Z2188,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4054⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1239 57),Z2482,Z3614⟩,⟨Z503,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2682,Z3859⟩,⟨(R u14 Z771 14),Z1957,(R u57 Z2928 57),Z3955⟩,⟨Z952,Z2261,Z3325,Z4090⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1280 121),(R u121 Z2529 121),Z3689⟩,⟨(R (R Z570 u28 28) u44 44),(R u36 Z1728 36),(R u101 Z2734 101),Z3881⟩,⟨(R u1 Z827 1),(R Z2060 u100 100),(R u92 Z3098 92),(R Z3995 u56 56)⟩,⟨(R u92 Z1004 92),Z2330,Z3385,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u22 Z1097 22) u30 30),Z2369,Z3505⟩,⟨Z440,(R Z1393 u123 123),Z2607,Z3761⟩,⟨(R u14 Z653 14),(R (R u36 Z1839 36) u44 44),Z2796,Z3921⟩,⟨Z880,Z2145,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u56 56),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),Z2435,Z3570⟩,⟨Z470,(R (R Z1469 u30 30) u31 31),(R u36 Z2655 36),Z3792⟩,⟨(R u71 Z739 71),Z1905,Z2901,Z3940⟩,⟨Z921,(R (R Z2195 u44 44) u59 59),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4058⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1248 57),Z2487,Z3618⟩,⟨Z515,(R u37 (R u1 Z1672 1) 37),Z2691,Z3863⟩,⟨(R u32 Z775 32),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3981⟩,⟨Z970,(R Z2271 u100 100),Z3331,Z4094⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2547,Z3710⟩,⟨(R u92 Z575 92),Z1756,(R u101 Z2742 101),Z3886⟩,⟨(R u65 Z849 65),(R u57 Z2074 57),(R u57 Z3110 57),Z4018⟩,⟨(R u92 Z1011 92),(R u14 Z2336 14),Z3397,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4147,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1135 7),(R u63 Z2385 63),Z3510⟩,⟨(R u14 Z447 14),(R u92 Z1428 92),(R Z2618 u59 59),Z3769⟩,⟨(R u14 Z665 14),(R u37 Z1885 37),(R u63 Z2817 63),Z3925⟩,⟨Z884,Z2161,Z3199,Z4043⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 (R u22 Z1193 22) 32),(R Z2457 u44 44),Z3577⟩,⟨Z486,Z1498,Z2662,Z3824⟩,⟨(R u71 Z749 71),(R u37 Z1911 37),Z2909,Z3946⟩,⟨Z932,(R Z2221 u123 123),Z3307,Z4062⟩⟩,⟨⟨(R (R (R Z294 u69 69) u78 78) u86 86),(R u121 Z1265 121),(R u57 Z2497 57),Z3653⟩,⟨Z535,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37),Z3873⟩,⟨Z802,(R u101 (R u71 Z2000 71) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3986⟩,⟨(R Z991 u28 28),(R u37 Z2296 37),Z3337,Z4098⟩⟩,⟨⟨Z360,Z1320,(R Z2566 u58 58),Z3716⟩,⟨(R u92 Z588 92),Z1765,(R u22 Z2760 22),Z3900⟩,⟨Z864,(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63),Z4024⟩,⟨(R u22 Z1025 22),(R u14 Z2342 14),Z3432,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1073 u69 69) u86 86),(R u14 Z2348 14),Z3439⟩,⟨(R u1 Z392 1),Z1341,(R Z2588 u122 122),Z3724⟩,⟨(R u14 Z605 14),(R u36 Z1819 36),(R u22 Z2773 22),Z3907⟩,⟨(R u22 Z871 22),Z2126,(R u121 Z3138 121),Z4029⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1158 71),Z2395,Z3531⟩,⟨Z454,(R u92 Z1436 92),(R Z2644 u123 123),Z3782⟩,⟨(R u7 Z707 7),(R u101 Z1892 101),(R Z2856 u127 127),Z3930⟩,⟨Z905,(R Z2169 u122 122),(R Z3209 u122 122),Z4048⟩⟩,⟨⟨(R u36 Z156 36),Z1227,Z2463,Z3593⟩,⟨Z497,(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),Z2677,Z3837⟩,⟨(R u32 Z768 32),(R u101 Z1936 101),(R u57 Z2925 57),Z3952⟩,⟨Z944,Z2255,Z3321,Z4087⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1276 121),(R u121 Z2519 121),Z3665⟩,⟨Z548,(R u36 Z1724 36),(R u37 Z2719 37),Z3878⟩,⟨(R u1 Z814 1),(R Z2035 u56 56),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3992⟩,⟨(R Z996 u28 28),(R u101 Z2317 101),Z3353,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u22 Z1088 22),Z2361,Z3458⟩,⟨(R u65 Z418 65),(R (R Z1365 u28 28) u59 59),(R Z2593 u122 122),Z3758⟩,⟨Z644,(R u36 Z1831 36),Z2790,Z3918⟩,⟨(R u22 Z877 22),(R Z2142 u58 58),Z3166,Z4034⟩⟩,⟨⟨⟨Z88,(R Z4158 u56 56),Z88,Z88⟩,(R u71 Z1167 71),Z2415,Z3566⟩,⟨(R u14 Z458 14),(R (R u92 Z1446 92) u96 96),Z2649,Z3787⟩,⟨(R u7 Z723 7),(R u101 Z1899 101),Z2889,Z3934⟩,⟨(R Z913 u86 86),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4055⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1242 57),Z2483,Z3615⟩,⟨Z509,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2684,Z3860⟩,⟨(R u32 (R u14 Z772 14) 32),(R u37 (R u7 Z1962 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3956 u56 56)⟩,⟨Z958,Z2262,Z3327,Z4091⟩⟩,⟨⟨(R u71 Z330 71),Z1288,(R u121 Z2532 121),Z3690⟩,⟨(R (R Z571 u28 28) u44 44),Z1730,(R u101 Z2736 101),Z3882⟩,⟨(R u1 Z830 1),Z2064,(R (R Z3099 u122 122) u123 123),Z3996⟩,⟨(R u92 Z1005 92),Z2332,Z3386,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4143 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R u22 Z1098 22) u30 30),Z2372,Z3506⟩,⟨(R u14 Z441 14),(R u92 Z1422 92),Z2613,Z3762⟩,⟨(R u14 Z656 14),(R (R u36 Z1842 36) u44 44),(R Z2802 u86 86),Z3922⟩,⟨(R u22 Z881 22),Z2154,(R (R Z3183 u30 30) u58 58),Z4040⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4163 u56 56),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2439,Z3572⟩,⟨Z476,(R (R Z1470 u30 30) u31 31),Z2656,Z3820⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z2906,Z3942⟩,⟨Z922,(R Z2217 u123 123),Z3301,Z4059⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u57 Z1250 57),Z2488,Z3619⟩,⟨Z519,(R u37 (R u1 Z1677 1) 37),(R Z2697 u100 100),Z3864⟩,⟨(R u32 Z777 32),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z3982⟩,⟨Z971,(R u37 Z2278 37),Z3332,(R Z4095 u56 56)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3712⟩,⟨(R u92 Z578 92),Z1758,Z2748,Z3895⟩,⟨(R u65 Z854 65),(R u57 Z2076 57),(R u57 Z3111 57),Z4020⟩,⟨(R u92 Z1014 92),(R u14 Z2339 14),Z3424,(R Z4124 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4148,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1139 7),(R u63 Z2388 63),Z3512⟩,⟨Z450,(R u92 Z1429 92),(R Z2619 u59 59),Z3775⟩,⟨(R u14 Z670 14),(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3926⟩,⟨Z892,(R Z2164 u122 122),Z3204,Z4044⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u22 Z1194 22),(R (R Z2458 u44 44) u64 64),Z3578⟩,⟨(R Z487 u78 78),Z1533,(R u36 Z2663 36),Z3825⟩,⟨(R u71 Z751 71),(R u37 Z1913 37),Z2910,Z3947⟩,⟨Z935,(R Z2222 u123 123),(R (R Z3313 u96 96) u127 127),Z4063⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u121 Z1268 121),(R u57 Z2499 57),Z3654⟩,⟨Z538,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37),Z3874⟩,⟨(R (R Z805 u78 78) u96 96),Z2011,Z3052,Z3988⟩,⟨(R Z992 u28 28),(R u101 Z2304 101),Z3338,Z4099⟩⟩,⟨⟨(R u71 Z368 71),(R u92 Z1325 92),(R Z2567 u58 58),Z3718⟩,⟨(R u92 Z591 92),(R u36 Z1773 36),(R u22 Z2762 22),Z3903⟩,⟨(R u22 Z865 22),(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63),Z4025⟩,⟨(R u22 Z1028 22),(R u14 Z2344 14),Z3433,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u22 Z1077 22),(R u14 Z2349 14),Z3446⟩,⟨(R u1 Z395 1),Z1355,(R Z2589 u122 122),Z3754⟩,⟨(R u14 Z609 14),(R u36 Z1822 36),Z2780,Z3908⟩,⟨Z873,(R (R Z2138 u44 44) u58 58),(R u121 Z3149 121),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4154 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1161 71),(R u63 Z2401 63),Z3534⟩,⟨Z455,(R u92 Z1440 92),(R Z2645 u123 123),Z3783⟩,⟨(R u7 Z710 7),(R u101 Z1895 101),(R Z2857 u127 127),(R Z3931 u56 56)⟩,⟨Z906,Z2170,(R Z3210 u122 122),Z4051⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1229 u86 86) u96 96),Z2472,Z3596⟩,⟨Z499,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z2678,Z3854⟩,⟨(R u14 Z769 14),(R u101 Z1937 101),(R u57 Z2926 57),Z3953⟩,⟨Z945,Z2256,Z3322,Z4088⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1277 121),(R u121 Z2523 121),Z3670⟩,⟨Z551,(R u36 Z1726 36),(R u101 Z2729 101),Z3879⟩,⟨(R u1 Z817 1),Z2051,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3993⟩,⟨Z997,Z2325,Z3382,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1089 22),Z2366,Z3500⟩,⟨(R u65 Z424 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2594,Z3759⟩,⟨(R (R Z646 u69 69) u78 78),(R u36 Z1834 36),Z2791,Z3919⟩,⟨Z878,(R (R Z2143 u44 44) u58 58),(R (R Z3179 u58 58) u64 64),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4159,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1169 71),(R Z2432 u127 127),Z3568⟩,⟨(R u14 Z459 14),Z1447,(R u36 Z2650 36),Z3789⟩,⟨(R u71 Z733 71),(R u101 Z1901 101),Z2896,Z3935⟩,⟨Z917,(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4056⟩⟩,⟨⟨(R u36 Z161 36),(R u57 Z1244 57),Z2484,Z3616⟩,⟨Z512,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z2686,Z3861⟩,⟨(R u14 Z773 14),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3957⟩,⟨Z964,Z2265,Z3328,Z4092⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1309 u28 28) u30 30),Z2537,Z3707⟩,⟨(R (R Z572 u28 28) u44 44),Z1732,(R u101 Z2738 101),Z3883⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),Z3105,Z3997⟩,⟨(R u92 Z1007 92),(R u14 Z2333 14),Z3388,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4144,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u22 Z1102 22) u30 30),Z2382,Z3508⟩,⟨Z443,(R u92 Z1423 92),(R Z2615 u59 59),Z3763⟩,⟨(R u14 Z659 14),(R (R u36 Z1843 36) u44 44),(R Z2804 u86 86),Z3923⟩,⟨(R u22 Z882 22),Z2156,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4165,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u32 (R u22 Z1184 22) 32),Z2444,Z3574⟩,⟨Z481,Z1495,(R u36 Z2657 36),Z3821⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z2907,Z3943⟩,⟨Z924,(R Z2219 u123 123),Z3302,Z4060⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u57 Z1251 57),(R u57 Z2490 57),Z3620⟩,⟨Z526,(R u37 (R u1 Z1678 1) 37),(R Z2698 u100 100),Z3866⟩,⟨(R u32 Z778 32),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z3983⟩,⟨Z976,(R u37 Z2285 37),Z3333,(R Z4096 u56 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3713⟩,⟨(R u92 Z584 92),(R Z1760 u100 100),Z2753,Z3896⟩,⟨(R u65 Z856 65),(R u57 Z2080 57),(R u57 Z3112 57),Z4021⟩,⟨Z1019,Z2340,Z3425,(R Z4125 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4149 u56 56),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1141 7),Z2389,Z3515⟩,⟨(R u14 Z451 14),(R u92 Z1430 92),Z2636,Z3776⟩,⟨(R (R u14 Z673 14) u30 30),(R u101 Z1889 101),(R Z2829 u56 56),Z3927⟩,⟨Z894,(R Z2166 u122 122),(R Z3205 u122 122),Z4045⟩⟩,⟨⟨Z141,(R u32 (R u22 Z1196 22) 32),(R Z2459 u64 64),Z3579⟩,⟨(R Z488 u78 78),(R (R (R Z1547 u78 78) u86 86) u96 96),(R u36 Z2667 36),Z3830⟩,⟨Z758,Z1931,Z2911,Z3949⟩,⟨Z938,Z2250,(R (R Z3314 u96 96) u127 127),Z4082⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1270 121),(R u57 Z2503 57),Z3656⟩,⟨Z540,(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37),Z3875⟩,⟨(R (R Z807 u78 78) u96 96),(R u36 Z2022 36),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3989⟩,⟨Z993,(R u101 Z2311 101),Z3339,Z4100⟩⟩,⟨⟨Z386,(R u92 Z1326 92),Z2573,Z3719⟩,⟨Z594,Z1791,Z2770,Z3904⟩,⟨Z866,(R u121 Z2102 121),(R u57 Z3123 57),Z4026⟩,⟨(R u22 Z1032 22),(R u14 Z2345 14),Z3434,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u22 Z1080 22),Z2356,Z3452⟩,⟨(R u1 Z398 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2591 u122 122),Z3756⟩,⟨(R Z625 u5 5),(R u36 Z1825 36),Z2781,Z3913⟩,⟨(R u22 Z875 22),(R (R Z2140 u44 44) u58 58),(R u121 Z3150 121),Z4031⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4155,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1163 71),Z2404,Z3563⟩,⟨Z456,(R (R u92 Z1441 92) u96 96),(R Z2646 u123 123),Z3784⟩,⟨(R u7 Z714 7),(R u101 Z1896 101),(R Z2858 u127 127),(R Z3932 u56 56)⟩,⟨Z910,Z2183,(R u63 Z3225 63),Z4052⟩⟩,⟨⟨Z158,Z1235,Z2475,Z3613⟩,⟨Z500,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z2680,Z3858⟩,⟨(R u32 (R u14 Z770 14) 32),(R u101 Z1939 101),(R u57 Z2927 57),Z3954⟩,⟨Z947,Z2259,Z3323,Z4089⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1279 121),(R u121 Z2525 121),Z3675⟩,⟨(R (R Z569 u28 28) u44 44),(R u36 Z1727 36),(R u101 Z2732 101),Z3880⟩,⟨(R u1 Z823 1),Z2057,(R u92 Z3096 92),Z3994⟩,⟨(R u92 Z1001 92),Z2329,Z3384,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4141,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1092 22),Z2367,Z3501⟩,⟨Z436,(R u92 Z1370 92),Z2601,Z3760⟩,⟨(R (R Z647 u69 69) u78 78),(R u36 Z1837 36),Z2793,Z3920⟩,⟨Z879,Z2144,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R Z2434 u127 127),Z3569⟩,⟨Z460,(R (R Z1468 u30 30) u31 31),Z2651,Z3791⟩,⟨(R u71 Z736 71),(R u101 (R Z1904 u69 69) 101),Z2900,Z3936⟩,⟨Z919,(R (R Z2194 u44 44) u59 59),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4057⟩⟩,⟨⟨Z162,(R u57 Z1245 57),Z2485,Z3617⟩,⟨Z514,(R u37 (R u1 Z1666 1) 37),Z2688,Z3862⟩,⟨(R u32 (R u14 Z774 14) 32),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3958⟩,⟨Z968,Z2268,Z3330,Z4093⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2541,Z3708⟩,⟨Z573,Z1755,(R u101 Z2740 101),Z3885⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z4017⟩,⟨(R u92 Z1010 92),Z2335,Z3390,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2383,Z3509⟩,⟨(R u14 Z446 14),(R u92 Z1424 92),(R Z2616 u59 59),Z3764⟩,⟨(R u14 Z663 14),(R (R u36 Z1844 36) u44 44),Z2806,Z3924⟩,⟨(R u22 Z883 22),Z2158,Z3186,Z4042⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1187 32),(R (R Z2456 u44 44) u64 64),Z3575⟩,⟨Z482,Z1496,(R u36 Z2661 36),Z3823⟩,⟨(R u71 Z746 71),(R u37 Z1908 37),Z2908,Z3944⟩,⟨Z926,(R Z2220 u123 123),Z3304,(R Z4061 u56 56)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u57 Z1253 57),(R u57 Z2493 57),Z3651⟩,⟨Z529,(R u101 (R u65 Z1692 65) 101),Z2700,Z3868⟩,⟨Z791,(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z3985⟩,⟨Z977,(R u37 Z2291 37),Z3335,Z4097⟩⟩,⟨⟨(R u7 Z344 7),(R u92 Z1315 92),(R Z2565 u58 58),Z3715⟩,⟨(R u92 Z586 92),(R Z1761 u100 100),Z2758,Z3899⟩,⟨Z859,(R u121 Z2093 121),(R u63 (R u57 Z3116 57) 63),Z4023⟩,⟨Z1023,Z2341,Z3427,Z4126⟩⟩⟩,⟨⟨⟨⟨Z61,Z4150,Z61,Z61⟩,(R u7 Z1145 7),(R u63 Z2392 63),Z3528⟩,⟨(R u14 Z452 14),(R u92 Z1434 92),(R Z2641 u123 123),Z3778⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 Z1890 101),Z2833,Z3928⟩,⟨Z899,(R Z2167 u122 122),(R Z3206 u122 122),(R Z4046 u56 56)⟩⟩,⟨⟨(R u36 Z154 36),(R u32 Z1199 32),(R (R Z2460 u44 44) u64 64),Z3589⟩,⟨Z493,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2674,Z3833⟩,⟨(R u32 (R u14 Z761 14) 32),(R u101 Z1932 101),(R u57 Z2923 57),Z3950⟩,⟨Z940,Z2252,(R (R Z3315 u96 96) u127 127),Z4085⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1271 121),Z2511,Z3658⟩,⟨Z544,Z1712,(R u37 Z2714 37),Z3876⟩,⟨(R (R Z810 u78 78) u96 96),Z2026,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z3990⟩,⟨(R Z994 u28 28),(R u101 Z2313 101),Z3341,Z4114⟩⟩,⟨⟨Z387,(R u92 Z1328 92),Z2579,Z3721⟩,⟨Z599,(R Z1813 u100 100),(R u22 Z2771 22),Z3905⟩,⟨Z868,(R u121 Z2106 121),(R u121 Z3136 121),Z4027⟩,⟨Z1067,Z2346,Z3436,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
