import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2287748 : Store4 := (node (node (node (node (node (lf 57349) (lf 7084346957107568115856) (lf 1648386740299874350) (lf 139648178307096)) (node (lf 11879587985) (lf 35738356244511) (lf 3162383) (lf 1491011)) (node (lf 88521223397517) (lf 8560262142083443753096) (lf 3440961) (lf 17047347326)) (node (lf 3557105701) (lf 119311307448473) (lf 3506553) (lf 3557105701))) (node (node (lf 73735) (lf 12148056213) (lf 2039929) (lf 139648446742556)) (node (lf 46731190542357) (lf 140200551866543) (lf 3408153) (lf 116560715481146)) (node (lf 6375858207) (lf 1695943) (lf 3293515) (lf 136354877866086)) (node (lf 8486285992611741450374) (lf 745501) (lf 11275395112) (lf 8486285992611741450374))) (node (node (lf 79791760605864921497911300) (lf 16711688373) (lf 140203706269886) (lf 139649252048936)) (node (lf 47830433718291) (lf 1581217) (lf 3309863) (lf 136352327729216)) (node (lf 53330676293661) (lf 5704818709) (lf 3277149) (lf 53330676293661)) (node (lf 95119232770189) (lf 140202833862871) (lf 1695879) (lf 95119232770189))) (node (node (lf 1302663) (lf 855787295844155546) (lf 3195139) (lf 12215287860)) (node (lf 1261025489527685128) (lf 127008023060679) (lf 3375413) (lf 16107765832)) (node (lf 7084274890716363292816) (lf 122060287959238) (lf 3457383) (lf 7084274890716363292816)) (node (lf 11745452199) (lf 565285) (lf 92369177608216) (lf 11745452199)))) (node (node (node (lf 286727) (lf 3959840803) (lf 16175145137) (lf 12215091228)) (node (lf 5570207763) (lf 69823216705583) (lf 3293455) (lf 14228570196)) (node (lf 846764701413228692) (lf 1925325) (lf 3227973) (lf 16107864148)) (node (lf 99517145063587) (lf 136904298930329) (lf 3416479) (lf 99517145063587))) (node (node (lf 1122439) (lf 12953510069) (lf 25233924214) (lf 102265856147496)) (node (lf 29139004465157) (lf 9371806279240076607646) (lf 3195163) (lf 16107651130)) (node (lf 12819095707) (lf 53331750363153) (lf 3227987) (lf 139654620758136)) (node (lf 1333091880732508196) (lf 696349) (lf 12080701492) (lf 1333091880732508196))) (node (node (lf 147336437276676) (lf 16711688345) (lf 17114734817) (lf 12886310976)) (node (lf 118209782161559) (lf 680003) (lf 3424553) (lf 14227767363)) (node (lf 53330676293649) (lf 14497259668) (lf 3318163) (lf 53330676293649)) (node (lf 846773498580123788) (lf 1843297) (lf 14362402902) (lf 846773498580123788))) (node (node (lf 1695919) (lf 103366643761306) (lf 3293443) (lf 109963242962996)) (node (lf 1269787) (lf 1646665) (lf 3506485) (lf 14228774996)) (node (lf 2885984291) (lf 122060220711062) (lf 3285391) (lf 2885984291)) (node (lf 35737416572945) (lf 1612353545167495206) (lf 102264782405656) (lf 35737416572945)))) (node (node (node (lf 1335431) (lf 29140480991253) (lf 679987) (lf 10469629980)) (node (lf 1220629) (lf 106115691405495) (lf 3195157) (lf 1966262)) (node (lf 2214846491) (lf 128657491869900) (lf 3424585) (lf 126458199326806)) (node (lf 98967322140834) (lf 778331) (lf 3441023) (lf 98967322140834))) (node (node (lf 1122313) (lf 12953510057) (lf 2089087) (lf 11274936360)) (node (lf 83418980840616371454885892) (lf 175926223028256) (lf 3391773) (lf 109964048269376)) (node (lf 35736342749213) (lf 5839167571) (lf 3539285) (lf 35736342749213)) (node (lf 8560081976655523119240) (lf 69825498701911) (lf 12483354682) (lf 8560081976655523119240))) (node (node (lf 112161729937549) (lf 1116998272919339160) (lf 16712081601) (lf 1695916)) (node (lf 1253401) (lf 5704818693) (lf 3326251) (lf 1966147)) (node (lf 106113677910173) (lf 52232641470487) (lf 3490145) (lf 106113677910173)) (node (lf 3288719399) (lf 15101321377) (lf 15436144742) (lf 3288719399))) (node (node (lf 2214731785) (lf 103916399665309) (lf 3416479) (lf 117659824472116)) (node (lf 120407194837147) (lf 1477224663142137864) (lf 3522875) (lf 15034081376)) (node (lf 1351843) (lf 119311441764505) (lf 3359091) (lf 1351843)) (node (lf 132503030849709) (lf 132506789404841) (lf 10201194520) (lf 132503030849709)))) (node (node (node (lf 2483200005) (lf 1387137825643986964) (lf 8121147479) (lf 123155772080156)) (node (lf 29139004465171) (lf 140200686117023) (lf 3227927) (lf 12482797626)) (node (lf 2080595991) (lf 647239) (lf 3162443) (lf 16107962464)) (node (lf 10846892702916925472774) (lf 14967070875) (lf 10201653272) (lf 10846892702916925472774))) (node (node (lf 40133852274697) (lf 16711606441) (lf 1720444884563640382) (lf 123156577386536)) (node (lf 117110136348821) (lf 12953575613) (lf 3277089) (lf 117660629778496)) (node (lf 18143888220177) (lf 102157552558725185994768402) (lf 3473751) (lf 18143888220177)) (node (lf 102815948431523) (lf 69825364418591) (lf 1105987) (lf 102815948431523))) (node (node (lf 1187975) (lf 1414164371814629402) (lf 139654621561024) (lf 15436447846)) (node (lf 10330320810210796666888) (lf 1630279) (lf 3260721) (lf 13893173320)) (node (lf 123705863938201) (lf 12618104419007622332438) (lf 3506533) (lf 123705863938201)) (node (lf 7449468971) (lf 1925351) (lf 16644104312) (lf 7449468971))) (node (node (lf 5436088337) (lf 103915996946589) (lf 3547567) (lf 136351522422836)) (node (lf 1286173) (lf 119310502125705) (lf 3326271) (lf 1966287)) (node (lf 29139809902627) (lf 123709622493385) (lf 3408249) (lf 29139809902627)) (node (lf 132504104607917) (lf 1925291) (lf 123155503644696) (lf 132504104607917))))) (node (node (node (node (lf 155653) (lf 3959857203) (lf 140203907735783) (lf 92369446043676)) (node (lf 1543675923) (lf 69823350956091) (lf 3211535) (lf 13423263816)) (node (lf 86322065875085) (lf 181425459019842) (lf 3522881) (lf 117661971955796)) (node (lf 2751766533) (lf 136903762026649) (lf 3539321) (lf 2751766533))) (node (node (lf 188423) (lf 103366241058964) (lf 25233924214) (lf 11544100904)) (node (lf 29138736029701) (lf 140200551833775) (lf 3424537) (lf 117660227125306)) (node (lf 10805829787) (lf 1827023) (lf 3342667) (lf 139653412798566)) (node (lf 1384489) (lf 794709) (lf 1409031) (lf 1384489))) (node (node (lf 110512261243017) (lf 12148088985) (lf 17114800369) (lf 12081004596)) (node (lf 47830836387863) (lf 12953460897) (lf 3326247) (lf 139650862661696)) (node (lf 35736342700049) (lf 1531270608053633044) (lf 3342685) (lf 35736342700049)) (node (lf 6936768500368374268044) (lf 123710025162911) (lf 14227767303) (lf 6936768500368374268044))) (node (node (lf 1433735) (lf 104466222637226) (lf 3227907) (lf 102266661453876)) (node (lf 1261025489527668744) (lf 963883583378350214) (lf 3391797) (lf 136352864600136)) (node (lf 8265006124671624741008) (lf 999917878962077846) (lf 3506535) (lf 8265006124671624741008)) (node (lf 8781505959783715651750) (lf 23891312676) (lf 11543969816) (lf 8781505959783715651750)))) (node (node (node (lf 286739) (lf 3959840787) (lf 1085498367650955440) (lf 102265050841116)) (node (lf 1812127763) (lf 69823216705567) (lf 3326223) (lf 14362787926)) (node (lf 846764701413228684) (lf 1794255) (lf 3211591) (lf 136353669906516)) (node (lf 99517413499043) (lf 9150562459341049888920) (lf 3359103) (lf 99517413499043))) (node (node (lf 1237127) (lf 12282405033) (lf 3080313) (lf 105564391079976)) (node (lf 46732801187861) (lf 1581121) (lf 3244315) (lf 136351925076026)) (node (lf 14966579355) (lf 1513254010252492816) (lf 3277139) (lf 14966579355)) (node (lf 1333088032240467976) (lf 1567305452923551772) (lf 1490951) (lf 1333088032240467976))) (node (node (lf 95118293082253) (lf 16711491737) (lf 17114734785) (lf 1409091)) (node (lf 118209782210711) (lf 1613893) (lf 3457321) (lf 14362001475)) (node (lf 87046200935750735069642768) (lf 118761551593620) (lf 3342687) (lf 87046200935750735069642768)) (node (lf 846771849111306380) (lf 6510338129) (lf 15033171975) (lf 846771849111306380))) (node (node (lf 927837191354318982) (lf 104466155389082) (lf 3318163) (lf 12080242740)) (node (lf 10404368998033204142098) (lf 1477224663142154308) (lf 3522869) (lf 14362001487)) (node (lf 3422855203) (lf 123709622509781) (lf 3309935) (lf 3422855203)) (node (lf 1369121227842846736) (lf 1612353544697462822) (lf 105563317338136) (lf 1369121227842846736)))) (node (node (node (lf 1327238) (lf 169328347856932) (lf 203417570656306) (lf 13892812828)) (node (lf 15944596496403) (lf 106115691405487) (lf 3227925) (lf 16644489336)) (node (lf 2214846487) (lf 13758931085) (lf 3457353) (lf 16107880534)) (node (lf 1368103) (lf 745555) (lf 3506559) (lf 1368103))) (node (node (lf 22541666164741) (lf 12953510041) (lf 69826975096895) (lf 13892911144)) (node (lf 99516339658901) (lf 1441187619047604256) (lf 3522845) (lf 12885549120)) (node (lf 35736342749209) (lf 5704933395) (lf 3359063) (lf 35736342749209)) (node (lf 1400875) (lf 53332690001951) (lf 12885426183) (lf 1400875))) (node (node (lf 253969) (lf 1116998272785121432) (lf 16711950529) (lf 14228488276)) (node (lf 18143619768341) (lf 11953868501719538221060) (lf 3178801) (lf 16643981379)) (node (lf 123705863954589) (lf 52232641372183) (lf 3514795) (lf 123705863954589)) (node (lf 4228259887) (lf 15101272273) (lf 1966087) (lf 4228259887))) (node (node (lf 3288473609) (lf 103916399599773) (lf 3449251) (lf 123157382692916)) (node (lf 120409073885339) (lf 119310502125765) (lf 3244351) (lf 15435874383)) (node (lf 11476983971) (lf 123709622509721) (lf 3391859) (lf 11476983971)) (node (lf 106114751766697) (lf 128108608430249) (lf 13892780056) (lf 106114751766697)))) (node (node (node (lf 4630683653) (lf 169328347742228) (lf 8523800679) (lf 126454307012636)) (node (lf 46732801122323) (lf 105015911309487) (lf 3277079) (lf 109963645616186)) (node (lf 6375596059) (lf 778319) (lf 3195211) (lf 136354475212896)) (node (lf 127004935774371) (lf 14899962010) (lf 10469212167) (lf 127004935774371))) (node (node (lf 40134926016521) (lf 16711606425) (lf 1720444884563509310) (lf 126455112319016)) (node (lf 98966516727957) (lf 12953575585) (lf 3326241) (lf 123158187999296)) (node (lf 35736342732825) (lf 1744981) (lf 3490135) (lf 35736342732825)) (node (lf 129205167038635) (lf 105784551419033653416149022) (lf 13422362631) (lf 129205167038635))) (node (node (lf 1302673) (lf 1414164371814563866) (lf 139654084690112) (lf 1966252)) (node (lf 10330320810210796666888) (lf 56630687899719) (lf 3309873) (lf 116561655005256)) (node (lf 106113677893777) (lf 12618104422856248573974) (lf 3539301) (lf 106113677893777)) (node (lf 4228243495) (lf 1892515) (lf 17046683655) (lf 4228243495))) (node (node (lf 5436219409) (lf 864795044787683500) (lf 3211529) (lf 139650057355316)) (node (lf 18143888236565) (lf 128107668906181) (lf 3350935) (lf 16643981391)) (node (lf 2751766563) (lf 136904298930389) (lf 3424633) (lf 2751766563)) (node (lf 132503030833297) (lf 1957999) (lf 126454038577176) (lf 132503030833297))))) (node (node (node (node (lf 286725) (lf 3557187619) (lf 140203773452463) (lf 11544002588)) (node (lf 1812111379) (lf 69823350956079) (lf 3244303) (lf 1491023)) (node (lf 103914386186389) (lf 1695949) (lf 3547567) (lf 123159530176596)) (node (lf 3557072901) (lf 136904298930377) (lf 3187075) (lf 3557072901))) (node (node (lf 319495) (lf 12819292311) (lf 25233924214) (lf 98967321215016)) (node (lf 46730922074117) (lf 140200551833759) (lf 3490073) (lf 123157785346106)) (node (lf 10805829783) (lf 1958095) (lf 3178833) (lf 16644964472)) (node (lf 22542605918217) (lf 6510256157) (lf 1409159) (lf 22542605918217))) (node (node (lf 756688309946753158) (lf 16711590057) (lf 17114800353) (lf 1491116)) (node (lf 10256524826167014998022) (lf 565315) (lf 3375401) (lf 13422362691)) (node (lf 53328528744465) (lf 14497259716) (lf 3211615) (lf 53328528744465)) (node (lf 846773498580123812) (lf 140202699612319) (lf 14228185172) (lf 846773498580123812))) (node (node (lf 1433759) (lf 104466222637210) (lf 3252619) (lf 105565196386356)) (node (lf 14563942553) (lf 1035941177416278150) (lf 3424565) (lf 139651399532616)) (node (lf 1335331) (lf 122060287959190) (lf 3211631) (lf 1335331)) (node (lf 1450033) (lf 1892455) (lf 98966247473176) (lf 1450033)))) (node (node (node (lf 548899) (lf 11289668610479358230546) (lf 974931) (lf 105563585773596)) (node (lf 3422740499) (lf 11732417495893935505438) (lf 3440913) (lf 15033876576)) (node (lf 846763051944411276) (lf 1925327) (lf 3227975) (lf 139652204838996)) (node (lf 99517413531813) (lf 9150593986187843141784) (lf 3383707) (lf 99517413531813))) (node (node (lf 1368199) (lf 12282405017) (lf 2040041) (lf 11274838056)) (node (lf 46732801122309) (lf 35738356162593) (lf 3277083) (lf 139650460008506)) (node (lf 14966579351) (lf 1513262256791076880) (lf 3391829) (lf 14966579351)) (node (lf 1333091880732508168) (lf 1826911) (lf 1491079) (lf 1333091880732508168))) (node (node (lf 112711552966797) (lf 864791196094234776) (lf 17114603713) (lf 13423181896)) (node (lf 819742003801809030) (lf 5704851525) (lf 3522857) (lf 15033172035)) (node (lf 87046201075363972919820304) (lf 14295793812) (lf 3408225) (lf 87046201075363972919820304)) (node (lf 846773498580074636) (lf 6510338081) (lf 15033491552) (lf 846773498580074636))) (node (node (lf 1187857) (lf 106115557187757) (lf 3326211) (lf 13893009460)) (node (lf 10404369013426501148690) (lf 1477220814650114056) (lf 3359035) (lf 14362992726)) (node (lf 3422871587) (lf 119311441764553) (lf 3342703) (lf 3422871587)) (node (lf 1369129474381430800) (lf 1071984270166769830) (lf 10201096216) (lf 1369129474381430800)))) (node (node (node (lf 1409359877) (lf 169328347856916) (lf 8523817079) (lf 116558702215196)) (node (lf 29138736029715) (lf 106115691405471) (lf 3326229) (lf 17047142526)) (node (lf 4228128799) (lf 1695823) (lf 3490121) (lf 136353804124246)) (node (lf 56627600613411) (lf 745499) (lf 3539327) (lf 56627600613411))) (node (node (lf 40133852209157) (lf 16711688375) (lf 69826438225983) (lf 116559507521576)) (node (lf 117108525703317) (lf 1441187619047604256) (lf 3178785) (lf 13893107776)) (node (lf 53328528793625) (lf 6107619411) (lf 3408215) (lf 53328528793625)) (node (lf 163830319898658) (lf 69825498701855) (lf 12886007872) (lf 163830319898658))) (node (node (lf 385055) (lf 1531963) (lf 16175079617) (lf 14362706006)) (node (lf 13745439023113) (lf 117111747322053) (lf 3211569) (lf 17046683715)) (node (lf 88521223381137) (lf 12618104422856248672326) (lf 3391845) (lf 88521223381137)) (node (lf 7449485359) (lf 15101272225) (lf 1966215) (lf 7449485359))) (node (node (lf 5435957257) (lf 106115557138605) (lf 3482023) (lf 126455917625396)) (node (lf 119857371906203) (lf 110514274869385) (lf 3277119) (lf 15436734566)) (node (lf 1400995) (lf 136903762043081) (lf 3252619) (lf 1400995)) (node (lf 132503030833321) (lf 132506789159081) (lf 116558433779736) (lf 132503030833321)))) (node (node (node (lf 4630814725) (lf 12685058213) (lf 8523800663) (lf 16107405340)) (node (lf 15944596496389) (lf 105015911309471) (lf 3293463) (lf 12482895930)) (node (lf 4228112407) (lf 909391) (lf 3244363) (lf 139653010145376)) (node (lf 100617059377319) (lf 794715) (lf 10470088732) (lf 100617059377319))) (node (node (lf 40134926082057) (lf 12953493673) (lf 1720444884026638398) (lf 16107503656)) (node (lf 116560313385109) (lf 12953559217) (lf 3211559) (lf 126456722931776)) (node (lf 53328528777241) (lf 5704933397) (lf 3539287) (lf 53328528777241)) (node (lf 129205167022243) (lf 105785658223678075989245982) (lf 1695751) (lf 129205167022243))) (node (node (lf 1433745) (lf 1414162721943142426) (lf 3162371) (lf 16644407416)) (node (lf 1261025489527685140) (lf 98530627489893313900199942) (lf 3326257) (lf 123158724870216)) (node (lf 123705863938193) (lf 119311441649815) (lf 3359079) (lf 123705863938193)) (node (lf 7449468967) (lf 1925283) (lf 17046757502) (lf 7449468967))) (node (node (lf 82209907429036952849055752) (lf 1564735) (lf 3227913) (lf 12483739706)) (node (lf 2214830101) (lf 8560262142083443769540) (lf 3375425) (lf 16644694136)) (node (lf 3557072931) (lf 123709622493337) (lf 3449251) (lf 3557072931)) (node (lf 132504104607913) (lf 69826438291503) (lf 16107372568) (lf 132504104607913))))) (node (node (node (node (lf 155655) (lf 3557187603) (lf 9372022478413690945710) (lf 98966515908636)) (node (lf 3422724115) (lf 69823350956063) (lf 3260687) (lf 1695926)) (node (lf 720662262378037388) (lf 1794253) (lf 3178821) (lf 126458065109076)) (node (lf 95119098552483) (lf 123709622395033) (lf 3219847) (lf 95119098552483))) (node (node (lf 581639) (lf 104465886920854) (lf 25233924214) (lf 12215189544)) (node (lf 46732801155093) (lf 9371810785588751483038) (lf 3522841) (lf 126456320278586)) (node (lf 10671579287) (lf 1712209) (lf 3211601) (lf 17047617662)) (node (lf 26940786647049) (lf 794653) (lf 12080021511) (lf 26940786647049))) (node (node (lf 900803498022609030) (lf 16711590041) (lf 17114800321) (lf 12483657786)) (node (lf 10256777031044682629126) (lf 581699) (lf 3408169) (lf 1695811)) (node (lf 53330676293657) (lf 118761551593620) (lf 3244383) (lf 53330676293657)) (node (lf 792728653582860428) (lf 9371954918371161129118) (lf 14362001415) (lf 792728653582860428))) (node (node (lf 1695903) (lf 855787295844155546) (lf 3285391) (lf 12080144436)) (node (lf 7969714099905612644488) (lf 1035945575865442438) (lf 3473717) (lf 14227767375)) (node (lf 2617548835) (lf 118761685827734) (lf 3244399) (lf 2617548835)) (node (lf 35737416622121) (lf 1612353545167495238) (lf 12215058456) (lf 35737416622121)))) (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 974899) (lf 10469531676)) (node (lf 5570256915) (lf 11732696719070832476190) (lf 3178773) (lf 15436529766)) (node (lf 846764701413179532) (lf 1925339) (lf 3375433) (lf 123159664394326)) (node (lf 94569275629730) (lf 1794139) (lf 3408255) (lf 94569275629730))) (node (node (lf 1630343) (lf 16711606453) (lf 2040025) (lf 109962437656616)) (node (lf 83418980732527781374738436) (lf 175926223028272) (lf 3326235) (lf 12885450816)) (node (lf 1318945) (lf 132506252353737) (lf 3490133) (lf 1318945)) (node (lf 1333091880732491784) (lf 69825498701915) (lf 12482723847) (lf 1333091880732491784))) (node (node (lf 112160656195725) (lf 1116992775226982552) (lf 16712081633) (lf 1409103)) (node (lf 963857191877664902) (lf 4899512325) (lf 3309867) (lf 15435874371)) (node (lf 88521357631641) (lf 1761367) (lf 3473761) (lf 88521357631641)) (node (lf 3288719403) (lf 1585320401457250336) (lf 15435874311) (lf 3288719403))) (node (node (lf 3288473613) (lf 103916399665325) (lf 3350935) (lf 116560312827956)) (node (lf 102815008792731) (lf 1477224663142154248) (lf 3391803) (lf 15033172047)) (node (lf 11476967587) (lf 136903762043093) (lf 3482023) (lf 11476967587)) (node (lf 106114751783085) (lf 132506789404873) (lf 109961363914776) (lf 106114751783085)))) (node (node (node (lf 2483101701) (lf 1387137825643986964) (lf 8121147495) (lf 117658213859356)) (node (lf 46730922074131) (lf 140200686117039) (lf 3211543) (lf 105565599039546)) (node (lf 6375612447) (lf 663631) (lf 3539273) (lf 126458870415456)) (node (lf 56628003282983) (lf 6376087579) (lf 10200743943) (lf 56628003282983))) (node (node (lf 22541666230281) (lf 12282306713) (lf 1720444884563640414) (lf 117659019165736)) (node (lf 117110136316053) (lf 175926222913568) (lf 3244321) (lf 116561118134336)) (node (lf 53330676293663) (lf 5839151123) (lf 3424599) (lf 53330676293663)) (node (lf 102816082665643) (lf 69825364451415) (lf 548871) (lf 102816082665643))) (node (node (lf 9961593105864873607174) (lf 1414164371814629418) (lf 139654621692096) (lf 15033794656)) (node (lf 18143619751945) (lf 13691846853) (lf 3244337) (lf 13422420040)) (node (lf 106113677893785) (lf 12618104422856248672278) (lf 3457381) (lf 106113677893785)) (node (lf 4228243499) (lf 1013431976446263456) (lf 16643981319) (lf 4228243499))) (node (node (lf 3288604689) (lf 106115557073053) (lf 3514795) (lf 16107601972)) (node (lf 119859250970779) (lf 114912455614601) (lf 3309887) (lf 1966159)) (node (lf 1351717) (lf 119311441666201) (lf 3375481) (lf 1351717)) (node (lf 106114751766673) (lf 1117020816129196200) (lf 117657945423896) (lf 106114751766673)))) (node (node (node (lf 1105927) (lf 12685058197) (lf 7986798679) (lf 136349911810076)) (node (lf 29139004497941) (lf 140200551866551) (lf 3375385) (lf 13893058618)) (node (lf 6375596055) (lf 1712335) (lf 3260747) (lf 16108011622)) (node (lf 127005875314855) (lf 745557) (lf 11274616839) (lf 127005875314855))) (node (node (lf 79790579942186610048679940) (lf 12953493657) (lf 17114587327) (lf 136350717116456)) (node (lf 1237015) (lf 1581233) (lf 3227943) (lf 16107700288)) (node (lf 35736342732817) (lf 46734814781461) (lf 3244381) (lf 35736342732817)) (node (lf 1053944579064422562) (lf 123710025195735) (lf 1105999) (lf 1053944579064422562))) (node (node (lf 1695889) (lf 105015911211163) (lf 3187075) (lf 17047060606)) (node (lf 1261021641035644936) (lf 98531217821735768159698950) (lf 3195187) (lf 126457259802696)) (node (lf 123708011454621) (lf 122609976533143) (lf 3424615) (lf 123708011454621)) (node (lf 7449600047) (lf 15705358498) (lf 85772107743256) (lf 7449600047))) (node (node (lf 9731940489) (lf 35738356244527) (lf 3178765) (lf 12886392896)) (node (lf 10477894764999764770828) (lf 8560262142083443769480) (lf 3408193) (lf 17046683727)) (node (lf 29139809902597) (lf 136903762026697) (lf 3473785) (lf 29139809902597)) (node (lf 132503030800529) (lf 1648378493358686254) (lf 136349643374616) (lf 132503030800529))))))
set_option maxRecDepth 524288 in
private def p2287748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c12c850509e10aa6101873e80b7097c02e805b05520e8c226868c84c31634276425f84ee055e149804b04be042a083c82f020e098433f85b50d6a055c2f580a7106a020440d415782ae041e41781070d2e080c33f83a30d76200c40b41078b6a20a441784050cfe041c3d54817903e17aa3d5c69708ae1b0a083c5b50d6a041c4004457882a1ff2202c2610cfe16d435a8421053e0a740f8845684c3098440b85eb014e16d435a83a90c1a20dc3d5869704060e8c39f86bb082a106420b872b0d861ae435e83c1080a11023d5c3a90c1a098433f85b50d6a09cc1d186bb02ba1eaa41bc8170bd60ea43068261014e19fc2da86b5106e1a5c10183a30e7e1aec20a815d10021b0a41bc2610752183433f85b50d6a0a6c395883187461aea130c8170bd6029c2da86b50676083c1d4860d106220d405ec273101e1d6c05e804d03820c4407982609063205c2f580a70cfe16d435a833b041e20c441ac6971067080c2a0483185360a74139806b009602f20abc3a302ae20ba40bc8170d2e0e8c35d867f1007200c3fec2030e7e0cf43fe4803882a106440186c28eab0dcc3aa47fd840620c4213410784fa1a5c02582030a82024408380e904b21ff427748318ae215da40bc82f0b6a20a433f85b50d6a0a6c14e881700d520be1d4860c817b02f408741f183f607c4035482d8e9e20ae27085718b1a15c2414c2730f3d205e139804b102d209e0b880128a370c0c1ff851b0b0e15922b4c43b09b31dc42bb44b989b215a425c4825875a0d82411c02b005a089a2aec58d0aba0f9a1b1c0c906c51fde34f87f6904306042f0481f814e150240ec40307d9206e13987aa90330ee41db877a896b12d402b4817802606e40e444b58902161425a475b84e61d6c0e247bd8f7a015a243c569090d205620a869490271064345481180620bfa407c273101b06ec131433f867e0f8a405c32506420fb2404c5d100251f4e20a87d2900f02fc1ab4805805a00bc1f648038d721ee61b987b890030a8c152806a8f730f043dc47ff8a6615da3fec5890af210aa3fdc02b00251fe6208840d0e7d1fde2d8806a8feb02fc1d683648387061c0dc81c28fe7012c0aa810e88bb161422e800e8a1315d4284447d8aea11f2291c52306051d8e3b180d88fe309bc11147ef81c21f1415b47ed830206ba3f5c7e701c5036e3f380da8fd308e434a44a5894a154c2c084268fcf12942a984e904291f961bc83468fc70ca417742f585ea0d2a3f0c27d044d129e0ca83ea83ef0b6c1f541ef83ee07bc03544a38afa128a23cc479094d120e241805689971d8c071412b825603da23ac47509951f7e2bb84288fbb050423947db8e8606ba264c57d099111ce239842a8e871d0c26447d98e86144228ec51d06051d8609d82b08a5b1d8429647d781920d9a3eac03d01c51cc621587310e751f4e20b87228fa303dc08447cf814e0d0a39ec4170851150639e842a8a3f1504233c30308ce147a3e6c19307d51f2601e842b0f92037a3e5c42b01ba1f262c087c78aa612923e2c74309451f0e215873104251f06053821a8a67163429947bf80ae0a3c3dec4870ad213d2247c00f015e11742c2848e8b17162c2c684e08f770f6c00947b981920d9228cc4150849117e22f851906051ede064857a8f6b161c23047b3834a059c0cc42eb82560e641e3407585da01d4175407f842a10441a14047836208dc03f80468f63103c21d47af830219e20abc15702b21aea3a6c74d04451eb60dc82628f571e9403580ef053a09923d2c1b70f491ea628d83028f4f09bc13247a58536098a10cc20304311e8e0dc8268852b103c213429385260a523d0c3b108751e7e3ad826285430a84131479d8372099a159c0730f290a6613e82b2852f0a5c14c806a8f3706e40e2479987ba0c422abc3e30aae11d4273821a8963162425847978f0a086a271c21b08e311c4271457b85c20d9a239c57b08e6140415b447188e21dd23cac503056d1e4e2a683ce8f230c4c0274295852a01aa259c4790965155620b8758893b16242aa446b88d612723aac3c106c9140e3aa85028953125c2c384a88f1f1754009478d8bb2004a3c3c787042d1e2e3c581f303ea1afa3c5c64903fa196a3c4c5a900251e1e27384750aae0f8a3acc3e30eb215523c2c72f09fd16962d280128f07061c00947818b8a1ba4035477f8b6a004a3bec12b01e91dee02b830309061de62c3851a8eef0dec1a445518aa615423bac4ff056d1d9e3b3858a8abf15f42af477381d209623b8c58d0b151dbe0ba80128edb15f42bd476b8e9615da3b4c5910a6f15f429b47678b1a13f23b2c47909d51d8e27187618b1212822b8c57108251d7e05c82228ebb09c4111475b8372004a245c04b039911be02b846f09151d66238857908491d5e2758755885211e42c1475384061d460c082128a5f051c158447788ee14ba3a7c203042905be0e681c902de06fa3a6c18b00251d2e2c6855c8e9305c41ef474788521d16158857b0e8715f42804465801e015c23085870905118e007846508c51d062b785568e7f10a439ec57908e2138c10a473b8406084a39cc4790a051cde2c4852c8e6b02441114733801e0c0c23185750a39139623984e488db003c237846c8e6315e4397c58909c51cb603b84d380ae07ac240858509a5097e139825f03911cae0ae815300d5) (ReplayFast.packedGroup 6 0xe8c1cf867308aa19944378871115a1dea42ec48300ae101426d81ed112d0eee06380e081a7034c38488a9077512ee4488256877710ac2c187390aee1dc437386c90b861adc4378871115a11bc291839d07221c14224870d067f105442c40d381a60ea41d1839f085615e424e85770776025c052885d08aa112c2e586ef0d9a12ec291833f08d921762e986d10dee1c64291844d08da12ec19f454589b607b225dc22910290eee155842b0af21cdc2c18479099a15dc42188730976115422686f70e4e0eec28e44bb885615e439b88730b0611e442182ab099a15dc37787190a3a112c38e83bb882a0eea069c42b0aee034c35f86b30d5e16cc1d483a3073e1aec22486c3082a148c25d8097014a0cf443b44bb8a3a1054215858308f213342bb83bb877600dc0718077112e226442e8462877714142a28523097610ac44a84150af21cdc2c184790aee1dc4451814d05121f2c071843b00660eec19880c110f1034e2bc87370b0611e439c85770ee214cc43783a3073e21c445588ad11460cf445788b3089222d420a8283056210ec06988b7004e16dc1ac8460916f15dc299877b0a960b1c1ac48b58bb61b543bd48b38ba622c6368877a915f172c366877a915b07a40a182b691570c7437786f71156112437f48ab882a0a0c21c48a984521a2228fc51f0755229e08c8258914b00f417748a3908621cc3bd48a18c9e168c325877a913f1d1428c489d85061d1a44dc14308d1211e42380e0913300cc0c181ae912f06bc0b381ac912b160c23c85770ee210541454893828e0ada423c8470359224610584628e630604398487d90fa1402447c1810f8104e601b813901c5223637c83109117171428e4889826a221e08e87ca910b080c12c488382820ac2199c20b0666104a440c03d035521fe011802101c121f63b6842a90f71f1c2c0842a90f3148c43bc46d041215c243ac31706360f3a439c2c9058a0d0a438c13305020ac2437c1e704fe0aba145c86705160372436c4270b061d943a7866090d707a40a182b490bb082c42e48698762031a154c2a9018d0a2e08f828a90cf045408b843a90cb12d40a64863863a0c6c21b4861859215c219fc209067d217e1da828a867f05ec19f857090bb0ccc2b8485b8c660c4242cc2830875215e0c283e290ab20ec3b382b090a70cac1e7428b851610ea428c41d0e290a6622081470531213e1ed878c909b1e14109455985061d8223bc3e30ab615643b28477042e10443e7484b89ce1d0440148498e5e086a423c193108b02fc11348418e9e0a0c42048438046008406f447188e21d3a420c78505610f1e1e38366907f0a141438468907b0cac22f852490770a0c3d048398cda0c4241bc1470276186241ac687062120be299849e878f032c1e38360905312741f1481785960f8a3b4c4370ed20d523d0c41d0f41200e16683e28f7b00dc0a280e28f6b00f40d747b3813e08523d5c0a704291ea61ed85748f070b941ed85208ee71dcc084473582ee1cd2245c2730915152e2bb85830ee21ce421d82b1055e045c1c883bb00ee11bc2a5452b8a2a14ac2324779853e09aa2e2c205040e118a2cec29f04c516260c086028b0f06e42b74585836e06e427d806a8afb173400945758b32004a2b9c5ad002515be2e280128ac3172400945538b3a004a2a4c5dd002514ee2d080128a5716fc0094529803e004a290c02f002514562dc801285cf0c8417342e386420b8a172c32105c913ee2e0801285bf0c6416f42dd86320b7216fc2c705bd0b7616382dc89f313ec27c44dd89f61372268c4fb09a1130e27d84c2897713ec25d44af89f612ba24ac4fb09290c0e2a4830280af152402b400f8a92003a19cc575067112fe2ba84be893315d424c44938aea124a286c5750a1908362c3820c8a0b161c3d444058b0e1012248c587092112062c28480899b141426645118afa1442209c5890825144e2a9853a89bf154c28a448d8ade1582244c56f0a25104e2b98412867314a419c44858a560ce2181c5210605083626f820c80fb123403e40578912015a240c48100ad11a62428056801f11a4007451b863a146a3adc3750af513b601087b2833300940cc40c58046031219cc2c90671100618e840086570c5c19543ff863a0ffa1dec31b07790eee18d83ba85a70b1416940418042010201fc021007d0b7e01382de85bb009c16e432d862e0cb2063c023018d101e14f8440808b00a402240cf8056033a066c02b0199068601681a0878f0c8c1e342eb864a101a083c32305d5016e1d4810700b613ae30e845507461862243c48700ad0aa600787b5092d016e02d810707461bc405ec4550df1016e083805b09da113405e840f082a207c30040bd8552041c02d80bd046213b422a84270b06141427586a904061d3c10980a71041163e103820502fe118a2c6c7bd051913c6053874e89db02f402d84ed081e207c277c3a30bf113b622b84270b061414275874f0746029c2fc445787461a9205ec2a900b6041c19d820f052202f2154c10704be0aa433e8457089a1a52230c3bb06061de42a2440588c2003a154c05b0842083c12787830eb50a5e27785890b1d016e083805b04661a1a02dc1070466041c02d825f089a20a434a84570cf9097e1d1868c80b7041c13b827d00b60a5c40a82a904be19f2154c20305520244084842701d2)) (q (ReplayFast.packedGroup 6 0x24d639789338436084c47688f692630ac427e84ff0ee21cbc21c840f042524be0bf817908c512d625a814a8e6b09cc132455b8a62156c1a1873507c5233e16388ce90f30b1443c491f858a247a1d9c31b0765231e01188c690330c6c40c4769883a1da2295c5290a55233e18d88ce86ef0b141bb48c985922322459c6f71165225630888948f67080c3d946a3922e1a8a496c69f062124ae37e831085cf00bc17342e5805e0b92355c8db0d5524a615782b704fe0524234492782e6068242bc2cf10ad157616d855c924b213c390492384c606e43c648cf87620ebc4674825904a0f3a490c02b005e0d9a171c02f05c5232e46583c6923f0b3c39947cd8e961f3248ec41b050a16961fe8438831306242d2491b888e1b0c22186be922f113c22986be92271c7c22886bc9223137429147dd8d7211443894447888e1f5e22887268d471aec228871888cb0524156825702d2073c2324127828e1f52067c127019d1a76051803501c51a6e01587ba8c27184c188455f85b610742af43f387e60b841f645b184f21d7a2abc181040e025410b44db881e1502252c0c906e20d9a020c041074e1a9223dc21b0426026405482050737118c1d0851c86ef117428382d28083010434b84550d51010602083a90d4101fe17083770fad01061cd81810c52244c1cd81810c520104353807f07e605dc46d86ab013e04ec14a82b703ca11ec20787eb0cfa00c40cf81b0852b13fc280872f0eda0a5410a447b8736060431480410d4e236c355813b05620adc0f2827d013e01fc1f981770cfa067c11381b1017e00c425280d880830e6c0c08629030a05f403f82e911b61aac2d786990d3a105c21285770b061d2c39c876508f212cc26d89110bd2027c09d8215056e081c2e28919080a12ac23d891d008223ac08e80d889b7105c21285830e72246c157439b873601fc17485af0d32084c10d8205040e02a422e8507081e0cec46d86ab084a15e424e84b185a60f8a1cdc72f0af20e6a055c349068a0244165855680ff01fc1cd85830af21d9424e821b07c6024405582cb069a1a8203fc8db0d561a6c2d8818102fa245c1f282e500fe1a8425888db0d561f7435284170b5e1a7421485770b061d2c39c8795055e04c409d813f0bd20df433e87d70d460b6c1f383eb03be066425f84688963236c3558417085215e446d86ab00fe1a8420b818502fa16bc34c84290aee16043a584df0962024404c809f001e17a426d891f00f601cc17882ef05960b6c35183710695247e46d86ab082e10a42bb874b1232242a258c9190e5e12c40c28215040e171425584d712162476029813f00de03fc1ca80ec80ff1cf405582cd0b0615e43b2873700fd246e20b84250aee160c3a587390eca0ac4098813f123211a423185c5121924660ea81d107d1245e0c086290d4e245c04f8912922f236c355839b0b061ce433e819f122217a409d87cb122b0ac405f87e0922717a4488c2370cf9243e0be81850b8a1014486c0990429242e0c081ea921305f4231490786da0d821cdc8db08561aaa078c0f1073524161b78348920710ec3b3852e920305f410948d991b2085247fc36f019923f60bd873291f70e7c3bd48f981720d2246dc8db0cf923de1ce851c91eb0f3421d453983d214e23b1c7630435132e04f813b0996086a479c72f11de11a2478c72f11df086c10988ed81461712475c48308d210142e28095042923a60ed82ae835306040d448db91b61a9422786a891cf0a14143877a91cb0b2c1a648e385b6107c1f548e18436163c10a48db847617a42d786990d3a08e43148235045e10bc34b86630d52110c356839d07461a8446c88da91bf1d9410948dd85621f1407048db8302086c27285011121031604180c491970c1c46548d981220d2246bc46f073a148a289c01b091d0ece1d883b30f7d1236289835a819b0d9c0668360825b123429740cd825a0332461c0b706911f9e16785c48a73052415b45358fce0372246c7850429069629a8539093a122424683e305da06941f5455f87ce157c2c888c28ac706041f14477859a029c23b45138a26158a2a7c4890a9d235618382d68fb71f6c15b48d3826e0ac2468c36f06c121ce0bf8872919f0b74286851c88ef060423b48cd816a0d22465c2d706890276019809d01c5232619a83370e65231e06180c108c9231629887650f55230e20e83b1086d14b61a1852d01bd23060c5857c917f096404584af84b203ac25785228143028409d87d480a3014408748af8dde22ba45ec6dd05c21c3a448c8ad112122ee025810e91730eb421d41118502044415848b78442073245ac393082522ae0ee81d5035122a610484128223044412c489783aa146a44ac59b0c1e1dea22bc1810435034e06986a1112a1aa422a8456912b034c34b85e90d4210ac2c187390d5222b434e86990b5e0e8c1cf86a508921ab4448c1d709e31dec09982870561075e0f38285055d034e06985f509e2075a43bc49d05a30b440c183e289e317f422a84ee83af10ac2f585f10b2e17b42bb85830ee21ce443783a3073e17e42fe84490c02105414182b1055e219c0f4877a81a7034c27885c30d921b9c337842b040615dc2c182610eca1d3c1098095014605e40078463099e14741ca825d04b2075c0da4873890605e420244f18856160c39c876509e219dc2d386670cd6) (ReplayFast.packedGroup 6 0x15b405e839f0a0903162c787c0817b0f2437483ab09e60de41c983910dda1b6421b835505b60ffa028c325063e1be4007840b0dfa014422a80c506fa0dcc1c386e90dda1b6409a8687064a0c7c37c84550d6a10ac2c184cd0e7215dc3a5853308161124380883d03ca08b4336827b0dea02f4405427b86620b6c1aa82af03fb10d41f34135864a0c7c37c81fd0815031635a883d03ca019e18f83230f2a04bc1eb4051864a0c7c37c800f08161a1c37880d103ca1bf436385bd06420c54191832500ce014415e86b508b2101c34f822d0cda09ec10181f5084e0e8c3ca873f0c6615dc2c186e9026e14cc39c8765094a24a410986ed093224bc1e680c501120d5a028c6fd00ce04d40fe805080cf0c841918419128d014637e86f103ca0c2c033830d06460c1419283a70c2601440fc86b508b21e54203812f0fa10146034805f060a0804161805083fb07d432841a9882e252440586f4826b1bc4185830d060a0e9c1d18613016a1ba205ec633032606a2007c651017a07f433686fd0df21b1c18a8135079220f421285770b0615e429987710e721d9423c87bd0e02003c27d8185043602b4054851e89f71be441e85bd062a0c2c186831f06460c141c983a107220e7c309843b127e10dc374828709e61bb427d83d706fa0de41aa85f30db20b6c34e83ff028624ea27dc12f02b217cc05180e3002e086a279c321064611761b58360801f1be420486c70b8216f4185806700be0c34182800f0e9e085410d892d0b8a05dc22e83a10c2609cc279445d8d8e0c5428e400f8d8e16f418a800f0dd2026c1cf851d0b8a2404231400f8f7a1c043b8849d0e960f2427d839307420e4421d893f086e003c1088412801f0cec04887bd0e021b1c2de83150426081410385c508ba003c2478567107e141c26083ff115a0f8c0cc82cb05a60fac1a382db06d61bb227dc6c70b7a0c5427d888b042513ee19d86c70b7a0c5428f8099051b05f439941358dfa07f433686f90de20e8c3748135084a15e424e85830eca15dc27d863307e20fd437a86d910ae0a342c644fb83fa19b437e86f90de20e8c3748135084a15e424e85830eca1b1c2de831511ee0604109821b07c6006c2e241358d8e16f418a841708321bd437683f1026a18cc2f98181085624d42bc41fd8d0e1bf40fe80bd0df21bc441e84fb045618ca41ec41508921c0227dc6f1084a1ef438084fb0dd20e7c37885830e721ef438086c70b7a0c54448822d0be513ee21285830e72075c37886c70b7a0c54185830d060a20f40f4885d050e13ec30983a10ef521762bb87710d8e16f418a843b1032152a41ec4250b06133439c830b061a0c7c1918305055e0adc141812f125a0f5c1be83790be61b6401e8945035e184c0bb875c8f7b112437c41fd8dfa02f41918325079207f43808687088209f43de822d12851ef620c86ed08560e8c2c186e90e7204d415881470be51d7605c875c89f702e4182834d06920bec16b44f38b0a07120fec3c9017a0aac2188458817b1bf437c86b5017a18cc1f883f503fa1bd436c841708aa1bc421485770b0615e43b2849d0c661ad4185830d060a13cc11e866d0e9e1944496826d09f5163636385bd062a23dc2e2873e89f71704033805f09f616140c381c489e718cc35a828d047a19b2146c39d082e1b1c2de831510ae23dc2e282130ae205f40448732817b1bf405e8686826b0c84191837106c102f635a86f90d8e16f418a82330be602f4378842b0aee160c2c087710eca11e4266855110ba1bb420c844b0e020ec4114866d0f4224fc3de8095026a080c109892f11ed04d61d886c70b7a04d40298037028a0a341e784f300f624bc0d7413587621b1c18a858d026a030c1e780e1073a00f441e458d8b7a0c542c647bd8b7a0c543de874f1112163242ec6b5046617cc05e86f110ba0e8c374485d8d6a1be436385bd06420c54191836106d20db405f86d9007a10ac3e485770b061dc423c84cd127a038409a82290cda0254051844b0e02105442e83cd127d251e4a386ec92a706841134951830206aa4a7c66d045e1a1a4a6c2830561252e11c86869293105c37a819f0d0d251e0648368928b04ec3ca49438de217cc4a0c1470e8d24de08e80dc916f1c241d1871890db060433a4835883a19c23ccc63d030219da0dec273037a06e40b881ca837b06f40268798902b062c2d847e385aa0d12271c09f0276138a3d1c4450d191e76394871b05831124392403b80761f8a127c0a90b8906f613980f30f4506ce03980e282af0b04155864503f206cc0ab8451049e19843ce8815021e01340de4815820622da127c6930b5a083c02d8689049e013440a81bd02112056081879d8f3a15ca127c10f016a093c0e1857282af06cc32281f90b5a1a1c0ab41b390da042407486450cfa20d4330820303f2112c22886950d2620542bb858304c21d9412e8213036605dc0e24835847a189c11f864508a21a4c06989370b6120562188814837b03cc0de8834902b2054212486d8cfa112c22a84510d261a34048881507461a2405c886c927f10ec0ef8436927b051401b80e09277015c2b541bd84c606f42b9493981e6099249bc18b0ae51dbe243849b018d041e1b388d10056041c3b7826a8b0f060413e86c90dce170c49a84ff112622b40f38653074e0e7430a877b05021a84139858704c5))) (q (q (ReplayFast.packedGroup 6 0x344034835d0d1a16ac340868509f61a0c27cc4f901460254215872b0af10d763e887d708060afc1f8806905ea103c0cf829907da0b641ae86dd0856160c2c086570eca137c0fa821302ee0f840d8803105d90d760a3842b0b0615e439c869b05620d743f047d785ea1c6420781470a8210ac05180950b0616043b284790aa2084c43f8875073a1b44146406985ea10643e882bf10261bac365870f033e1c4c03483f1080602441f682e305e70d24179834c89bb0a7c11344d185fa12c616a831085eb1f440de840f0df61b4c2eb86c10e36134437184f90146025425881bd0df61b4c2eb871b0fa20bd41a786e309f202540a382bf034613a427287c70a02224c15881d3073a23dc24c852309ba07ac0298039077513e60a3840f042a1fac27484e500721f1c28080dd11260ac408e81d311ad13460de82f5069e1b4c37d82f980d2024417c44b18e02084a17cc36d069101a60a382bf034609ec207821509c213a427282610f8e140444982b1074e23dc0e9839d0932148c26884dd09f207ac0298073051e0364063832b001601a217ac147037a175c36986fb06760afc2078715083e1c84349819f0fae0fc420183ed05c60ba43ee809101460254258821302ee19740fa81b105f20bd2258c4e70e8223dc284846302fa12c23eec40f042a13a427287c70a02245406e47d7837a1c9227dc36d09f51f4613d81bd0e5213cc3e9474586da1f8a15fc2bf037a1d1215fc6f1057e06f43c3c27b0dd31ca42258724857f103c3e887d70f0e1f443eb82bf08321ba431b47d78fa21bc620786f08fa306f415f87bd879209ec3ce445d878211723c3c81f0c691dd626d87068eb70e8c38542bf837a0afc3a2c63f082e1bf637e863a8e5724d4380c90911ed1bf61ed853a857f103c37882be8df30f6c4908012880f02fc07042bf837a1b0438d8147037a175c36986fb041e103c3d7893504260afc27f84e103d2079c130865d074e0e7430f877b0222101a37ac86d0f851bc60c087c28ddb24e449546e986d610ac34d857889b7029c26d46d987461ada363c2b10d6b0474070458d8b1a192234fc1d311d51a6e207872f11b10b0e0c08622837b0b0c11c81bd0d0f110c348466d801e15ca161c27b123606f422182c30c7919463558527801e14ea161c1bd088a110c38c81bd0886051c16184e909ca149c3e385510a0200f445682b7056221fc43a80e103ce0e7408e88b08a4f06f4221814709d213942a88501115a0adc15881e7073a1bdc36885051166149c09088528b1f1fa432041bd84f6197c13d87e904f61f5c13d81bd0c421c9c22783a70e3906f613d864104f6163c0de45bd801e15220dec27b0d861774210871d0b8216f4355400f801e06f20f7c00f03dd0c4600783108c67003c40041f1801e07c2309c00f10350a4e007829280d7003c03545f3801e1caa2e0c00f037a004a2dec14704f61bfc36a85db081e060439d8935057e138427f81e703d2098408888d68b1f113c393458d801e06f43bf44f387b61522182c823002509ee13d8304895308e431b42bd87b615ba13dc27b057a0c7e2278690857b13cc13d825f0d1109ee20d827b063e106c13d84f30e0e0e8c38b427b883a0af4254831509e608e431a862f081a103c462827a89e7106c279868f0a870f6c2b944f388360af420e84a909e6103c11c86310c5a167c31e844f08a218e43158147073a241404887eb025a00e447344fb85c20332279c4f3047218ea279c239053218ba254c63704721a2a216c61f080f0f1c35542bd882a0af420d8924861b103c1a2840706910af618682bd034612a420e87dd041e11443cc842c8953107435c8433830210b61b7840f120a0d14203c09105961e1a186c30d057a101c35b86bf089e20c2203c30d057a106c489841d061a101c389870908ee0c54370440788a20c3620a830d0e150f1e00781bd0f190cae04580eb0952031a186c41507461c6c15e86c108aa1c9215ec2bd01a2068c155820f04a50af615e830d06f60c8c18642bd861a0af420e870f064b0dbc191c18101550c3618682bd064611dc3824323861a11dc190c44f0e110c3615e841b061a1c5c18fc44f0e3d0c5634d875a861b0af420e8431081e060410984e50a020c3438785cb0d9a1bbc34686dd117a22441ba838f078d0c3622783db0f1d0c2e1ed857c860b106c20a8924820f148408342c3881e1d4215ec181028e0af415fc40f109a0ada15ec1e903ce051c20e840f042613a427287c70aa2140443f88750a5e0a1c219883f09020f3c24c852506561f5401e809507750a661ed836d0ff615ea13dc2cd0f9d093e0a382018e8a10aa0d4c095014611b209ac2db06a902f612e808f0ae101a60da825c80cf093c10d405f82e2063a007c00f00be17cc11d868680bf019c02f863280cf252c007405f801e253c02f86b5001e1be422786f1028e0c7c192842d0816079436385bd062a060449a877480bf003c11a868680a302fc1ad400f80a20c9418f86f9001e102c37e806700be1bf437885f303ca0c8c19281f90d6a116421585830e720a6202fc6f10be6017c15f86b480bf0794034805f0556051c10081a90f29019e32886f9063e0c94007840b03ea18cc224870108aa1ad437e883d00a217cc0f286c70b7a0c5421385770b0614cc3b8873900ce1e540eb88ad0276219c23784830a86) (ReplayFast.packedGroup 6 0x8ac31f44ef89de20c435b458783b60fa2277c1290f0a13bc2fa870511161a242c382390c69222e37386c90b8614bc48184ff075e1cbc28e88ef0a3a05f40c2812d8e66171404a812c89df1e1427783a311161a344488181114d224634687c109ca140444888ad114f08e431c4891873e0a1414388ae9117222c31c82390d19204e27f81851025223e1cf88ae9117172c36686ef10a2223a434c3a90c31122e30981fb0915214627285010562075c456813311f513be09484ee90271cbc10a839f11151ea63d685528f0b04a440985f50e0a170c36486e70e16051c28c87950f0a160c2c0813703ca1ce43b284790aa21a842f7852f0f5205dc329827310a1204e09483a30bf21c6c053873f8e7e109c20885830af21d9439b821b07c21f3a3d8c073002e23aa3d4c1470426086c4778205040e028c41f840500e61f4c24b886901c112ae1da87b082531ea4094869481db12ac07645bd8b7a197a3e8c0890ae110f639c8765056e1bd43e84297852e095a0cdc187033606c2134c77103fd019e2418469121e019a131c31d063610f2094c7a902521a3207ac26301ea09a21c1c8150f1904a63d4881307060e9c466860881eb04a407a48898cb621ce007878e90bb003c3c4485383161e6a428c79b0add21363eb86aa857b0af4383484b8c8a20f63d6857287071ea434687a90706136241dc1e9027e0ad226cc3a70c110e0e3d4868d0f5219fc41d87a906e20e0c349868b09b220d433e483b8f52204c34647d380ee1f4a41ac66d0c8920760c5878c90370f8c166864c90271ea41d1868890170a0c33e43778436084c1f18205040e006c1bb4513840a081c289457f90de21ca244c4890afd20061d386068ed71dac21147a9847611620d0c73b09c2139413085010341123610187a883ef07dc16d848c8fff0ac427e84ff0ee21cbc3d882128ff7171447b47f3823a0d5a3a0c7390eca1d0209bc5830eca04da3f4c1e902921e5209bc74f026e1cea3f1c7650e721b9c2e186c90e811f8632c87dd801e20223a1c7430ce91d063a086f58dea081c486474183ae1cac1588741056d1f5e1e3865c8fa701ec1e747d183d211a20e3c1c712991ef620284bd033104de00c8203050615dc2c182610e7209644a68137055d1ee616d82ec8f6f1ffc21347a990561cea0f0c1e1124d1e1e15782b103d212d23c2c3a70c291dd616382c90d960ec41aa475b840615c23aac07109690686101894d10de044425a828300ee0aba0b9c17303410d6e011802706b5136641d84d90a3105ce113817304c50686113826303c206823a1c3db0f111d060f4883e8e5704c409f84688deb24bc03346f1840e026439f46338d4a17de007857c8bdf0a1c46945438bba1ab42e0865e89e71a841f6c3ed0ca50fce3b887a10d95019e033821287e3000405743ed801e15ba056c0ad04350d7e28d81d70e8622aa0ffc93f0a3610da0e3c7850e7506fe13986aa837b229c45f407f90a21ca203ac047106a19ea034c7b90d1d011e0de8417008e01a42fd868f046e06f420b8047041e103c37a863a808f13cc02384db00ea08dc2f74075808e1bc427981bd083201a42f087b90c6d011e2a18075046e01d40cf85f709e606f4034840f0bfa100c1f883d907e60fb440283db0856160c03f86330bc61d9414f82a303fe084c0df8177008e071a03fc44106be089a03ac5f70de218e40de86f10c5a18c403485e1081e01fc31783a30c6a10ac25285830af2160416c8765093a137c109885711ee0f8423e803f85da01d401f45f78de206f420c80690bee08dc31b4137810a04da381c0ef00d51bc637881bc89e706f420a84f28dbf1a6c32e46db86be110234dc3c70c3d0be620e8712837b06f417c86928bdf01a43d444fb888618f2232c443088a1c62219c059002506f617c868703790be621980690bfe06f423280c909f601a417c85fe89f71d5438d42f987461c2c1b882f888cb10cc427835c84f709cc13d4433837a110c2194137826e1192219c23b00d217f20dec1bd0a861a5420d868e862b1a5420e868a837b01a40de8239061b08dc2ff41bd80d2083c20781bd0e5217fc31f841b083a1c8438a831506e61ebc10984e70e8210cc186870a886701a42ff837310061edc3714315837a1ca420e871500d217fc38d831506e21d6a18ac0690bfe0e8c38582f9874e0d2405a861e85eb1af41ed877e837b01a4207823b0bc218040de841d0bee0c542f78821042610cc42585f484f71fcc30941bd8c02106c2fd406985ea01a413d81bd057e112417a82f9082e1c7a26dc4490d210bd617a82f909b601a4224840f0a82029c38444db85f20bd403484db00d20dac37c44f987e2207226dc41908921c4a17cc069037a1ef217ac27b09e50afe3e9872880d30afc17c841700d20bd4118868e85eb0bd4034c2f9082e01a4195c30b0e2d01a617c841700d21dd419582f9083201a43e882bf033e1b6426d87030dce1b242e184fb09f21b6a27dc3f308061c22195c2f900d2136c344411982320caa17cc1bd0e361d6c034c7d100d20be427d841708961c7a27dc1bd0f0e01a21aec35d082e1064388435d8e2a107c39042f980d20bd62a18231057d01a63e882bf05ea105c03486bd0d7e0fc420188050f7501a617a841700d2173c38b86cf0de60be427c86de85f3106420b87110de61b3c17c406985ea)) (q (ReplayFast.packedGroup 6 0x15c16382c90ad60ffc3b4431790fe20bc1ad424d862e0c6412647f58346083c2e686570c321c6400781910915157e01e8181008e14dc0a387db03d21e5c1ce88cb0fea157c37948cb858e0b144b286ce8feb060401e81470fb607a414282870fea173c3bd47f5876207dc4b04797850a0a1c37586cb0b8e235a29bc5cb0d9a1bbc38785370e2d1dde4b184e286f70c841bd83230075164609d809f0f2e0ac22a7c18b0372072a126c3cf0a9e0bba01dc24d0076189c1228660883b08e4317424d807608bc4ab403b807619a41178682807706840d1832101a20aac01d841d06de0c7c12681a50b2115860a389030fea237220ec431062a10743bb86810ac205dc34586610d1a182432283b101721fc440589028ac300f421883150d161a142d585610d191dde20e837b0cc2164647c8608883b1a4422781a5874e1a3201dc03b064206941b7822f0df219d2083c00f020d06960d2841d045e199a20ec1a112b2107411785a90c0e16440bb86430cee113c33983b112060a0c24586aa8b2319ac2d3841d007a19dc22786730ac3051c1d887db1206079c0f4828711ad069607c822f0cee113c40086728077068419080d107ca0b9401d88ff0d0606843428681034a164433886550c2e20542b045918cc216ac304896101721ddc34641a58b22106c34585ab0349164634286810b561644345403b92d20c841f282e5086200ec4a188ca92cf04ec46e87ef12c707a4455403b8342106c4a1855f12b2258c16d83b1120607dc4b3803a834b0b6c0bd818307420f8428e88c9034a118c060835892d308bc33448cb86de232a4b3c2c512cb06943ba41f7804600940fb4963845e19ca4b0c41b0076257e1d889028abf0c74375855f0ddd25661178670928708bc496c44f0ced22ae1d088e690570e4419a83548b2300f409d87db03ce07a41d08591093e131404e80e103560654463459188361dc440c88e708750c86455804708620aac277888f064114f602388ef0b8a20aa29bc181007a132c487804705b6147c1c883550a7a14dc39c87650b2222b4477883f0875243e1c9851e9157092c428c30d109b19bc278c3a30ce50c36186822f04bd092e227824a861b08bc344424b916619da0d0c24b115606843d784f10c7d068612586930342092c18641a19156092c33c8431055617fc09483c90df6175c31f81a11156092c31f86790df6175c36987410b2a0e84023847b09ca14040eb883d11ce1dec21d8117056120f60f4885090430df446644f189e217fa3aac285050e1ce426687410eaa0ada0d0c61f034221321c4c83d0c11092e1c4824b10410e264558821121e10c41558129089e256421882ab071202ae3cc80aa921f20844a18047111e10c4155832102510e261c48128904322ac410892d0bc1208621788210bc9224614187d89043011c44785f50346208405547d9912217a201dc2db073a239c01d87d90a7122ae455890e87070e0c30f47558eaa06ba4aec027004a0faa4a1c943115625642f248ab848e22aa1fcc4c30ad90f7e0cf822682eb0fe40ba83de92b706343f848bb8be622ea4acc23b0cc1255e11c8624896b0ac415780770969255644885de820f0dbc083483d84e620f2396c0470e591236023848c928b10644a246f1808e1bc20fbc41f03ed214e1378852929f011c212431386260b5a04dc09b1297081c10a4851827e0ada396c13b0e8d031644787250dee174c06281a31296109c2a5c5770ee210e42c187390bee0f2439682af03aa152a396c4270aee160c3b88739087610e415782b10772075439644f1846e1a4a14ac22b0bc90316278888f0c7a174c37b86d10e4a252c4a780a710a20a54062494f9296223c37b863d0ba60ea439285f707921e1c213494b8506146e35483a9116113c6278888f0c7a1b4439286771292109c2bb85830ee21ce445681d7073e252c28d843892971b4437b85d311cd1e1e2bb85830ee21ce43c34949928e17f23c3c7870875251e11686908a4f149c301475580421d524a1c679121f17fc116869289e3243c447863d0ba61bdc3688725084a15dc2c187710e722474278487390e61aa2278c8ad073e13c2487c6910cee08b42fe488f921e223a496c2390bcd223e44787c584721a42050c0a10f8a1562298c5310eca1eac3e08205040e0614399492983021f0427288510a020a141438927915a23ea062c2b103ae031444d491586320c7418d876885db145c2ca82ed06a610ea0b6c739099a22b40eb8483041a05ac0b681aa922713f4456887103ae1dea447c88f121f113c2fb44b5822e12d244dc133113524363408504821717cc085485d90ba190a480c03d0359031606287aa911f223c31e48bd8476189a447c8b30d2208ec44785fc916708bc348478783ae0ac408b8786911f19dc05386d10dee174c3cc821b09ca21442808285050e22b41cf88b286e70d0410d436386e60d8a434c2c707cd0626434818d031121a645e8622903b207432e45f7874617dc31c843105560cec277888b0ce517de1d18657055610c409483a312021c6c2fc84270b061ce443485f70d4a21c40eb88ad111d24061d1843105560cec2778673045e1a32462c619117f17dc32b48758aa221d23b7c0230edd22f60c5853a9163222430e48ab845e179a448c00f0ae9217642e8606911708ac34648318c8a19b633686088f0b) (q (ReplayFast.packedGroup 6 0x243c2464051807600d4355828303421974371803d0bb2014438583f305621404251808d06d60d24009809101b202fc1b383db05c9023637d85d7034210c438a807f007a0a0c15888dd09fa13fc3b8843b07220d44454843480a300ec01a86ab0506068432e86e3007a0f2437d85d70da60284166861f073e09e448982610ee201441a7808d025e04cc085840f081a0964074811902120244296410b88c210ea046c2b111ba13fc08c887704b20234104873280a3068401d86e30df60b342eb86d3073e244c3b8833b007a0a0c06884310e2a01fc1c5843b075a0ee4028812f07ae0c9c17885170e72075c493405185060ac446e873905d900d601d869300a200ec1158679006a068436985d70df6042a01ac03b124a00ec0d086d30bae1bec028822b0cf2197401a81a307921b8c1f282e5075e1c2c1b58367017e1a6c14282870276027c1bd809f027609a43b14035834200ec11586790dc61bec2eb86d3006a042e06186de819f09cc40786ec818716ec2c8403583421b4c2eb86fb0e2a1764068827d0cba00d439083df017e033c061861f04e6203c49c8267125606dc026810a818704ec04f80dd09421cbc18b821a806b068436985d70df619740d183c90d360b6c061813b013e07f401a826902fa0932061c2cd06621f3c1cf853080a3068401d863f0bb2030c32e80510cf21ebc2c885c10c3d014601d865d00a217641d7870b06d609bc1a280130626153a061c03b03420344155825304fa00ec2ec865d04de1e7a028c03b0c7e1a4c218803b00fe1c5437181a10df6175c36983af0e16014406182b50cf21ebc18585950e721d9415881d7072d0c2e21d8439076e0d7a15ac1a1083a0ac43b38715086201fc21d83b70872068401e86d30562237439c82ed07c20d7a061c715034200f437d85d70da60a1406186790f5e14dc0f4830a81871bec2eb86d30342030c27e88ad0636239a061c32503421c54218807f007a14cc15a80c2864b10740d042b58ee2068436982b50a02128c070835303fe0c6e1d086de856b068437d85d70da622b436f8967050a0a1c02b856b0ee20d4c1ff84368187068438a843100fe0f2437d85d70da61074142828704fa00f40618501094613242888847064a0bba061c8ad1056239a028c03b0dc6068438a803d07921bec2eb82db00a20c6c24f84fd0a1e0bbc06181330286075c19640c381c20ad406181e7064b07a4196431b80761b8c1e480510e2a0b6c2eb86d3034200f437d8771123a120433c87af064a0c6a240c03b0e2a1b8c1e48051086201fc3b8843b076e1d2c4718195075e1c2c37d85d70342107421ac03d0562237439c80c1123e0bb220ec65d07e704ec1c140518e2a175c0d0843100fe1bec142828704fa0b6c01e8051093e131428782ef065a07a40a18846865b1204292832c80a309f416d85330e96238c1f38193086a014411343af87521b7a0b6c16d0ae1046e1908203008e13f4430811a872f04b444d4325828604cc01e889b0902149409684e909be0cb417743218276027c420411b84060a0c02384fd09fe09843b8872f04b210ec3a7811b072e025425741f7808e13ba096c8ef125e025447041078cde01d4447403b864204b41b789210342034401d878311fd00ee190812d06de00ec0d08325020e0ebc11c86310b3e18b431786390a5e07dc27f80350e5e1fec46c43af864200ec096810706de011c1d7843b075a234437c82e4875f06842ca87390eca0ac446c813b0406132c3554107864a09f414186ab0a7a08e445383a70c0610c4083862286f70c5c27f84a1056e036401c84d2862f05f40c2855e83ef011c2b0412d807606840fb831f0d06011c2c9831707e61b2c0968792862f011c2c986810b561a2c3468147073a15340c2817d06f5093616d8535007207f20fbc24d007617bc20e81a1008e07dc0c2817d0b260c5c3cb812d82fa061402386cb0b8e1c3c48183af025a23da18bc1a1008e164c2548769062d164e43186ef0b26051c43a4317808e229c0a383b1062e0e741bdc51d11ce17142318039012a1faa0fbc1a103ee1b5c365837b0d991b5e36b87930f2f0dec45347938b8e1c3c49a84ff0a5d07de0d086d703ee1da611c862c8daf011c43186eb122a165420888de83ef011c25481f7114e051c1d883170a6e050c49a83b106521e4a0fbc4a90dae172c1d881f68daf12a4453854d828e24d41d8839d0a9a0f3c19488e68bdf093429e45bb82fa061409d809f056213fc2afc72f042a0e84103873283fb011c07187eb093e1044299874b03fa0d5229ac285118e20fc2e285348a7b113c11c863c8a6f0a141438047107e015c477856b09c21dc41ff8819086d132e22788b0898f188c2e0860284d30a1414380350072134c41f84e3121e14f2126c03b06420684126833b0d060c7c134868b07e71a341bdc04712bd09a60c086810d0a157c2d5868b0d1a0f94499839d0762011c13484e086370ac43ff89310fb613fc1dc83fd03d223ca185c7db035e226c47884c6849b00ec0d0832103020dec12686d70d8a16ec36e893509fe22b40eb85ef11ad09360c081a1008e00f4126830b028e14bc48188dd09fa13fc18d802307e624d2185c1a106760c2c29b435b891a1aaa126c1a1007a0604265804706760a0c14382850d56157c1f287f5028e1f6c0f4879707620e74126831711ce) (ReplayFast.packedGroup 6 0x15e43b88765093a218c1cf80ab0a4e030e0c083730ac502ae3258035082a10942c18285050e22842d18623058607a43aa40a18752217204ec075013a08b4344409d845a202c32283a90cd901d62fa82830bd2178c1d4895480df08dc314403b84220f8a01ac1a100ea00d438d81470df600ec33c865d00de0ac41d3811b085901be03a865d006a1c6c1418051874e10b2022c18d04a100ee03a865d006a1c6c02883a7070500d603a869300ea068436985d70df600ec33c865d008e011401a80c30c3e0f1c05086aa806b011403a81a1007619e432e8047006a01441bc87af0b221c9430f832f078e1aac3a981c709c204bc3b888b907ad011603a81a10da6175c37d803b0cf2197401a805106f209f41418287050a1aac1e3861f0276027c022806f056e138c18b84fe80df01d431f81a10da6175c37d865d0c3e1c940fa803507ea0cbc04f813b0d56011c06884310556134c036806f013a165420583fb086e0eb41eb8161024a048c03283df05d606ec135409d8eca12cc10d821501fe061410383a10b8a03b2022c0750cf21bec2eb86d303421ebc3bb403b80ea1a4c03a878500ea014401a8379015601d4028865d00760114355803506761bec2eb86d305d2068409d855909fa13fc28082610ee2127425183a10a3a0c0c28484cf013a2492022c05100ea197401a83790342034413786df045603e4392832f0f1a214c0c581b903f6072c022879108120c0201dc07504fa0a0c01d86aa819f09bc3d640ab91f2187a028c0750e16014403fc3a30e35014603a870b00fe19e403a86d30df6175c0d08929014e1c9401a832f109e1c8405583a90c3e041c15882af019e04cc0a186ab00a2162c3a741078342029c03a86fb0bae1b4c27f88131091033e03a87d6815701d436986fb0bae0684494863f0e4a19740fa803507ea10c413e82830d560ea430f80ab04e6203c02681c9081606dc17540ab80ea09f414180cf0d5501fe03a870b00fe1a4c1a780750e16213c390878508360ea403a86fb0bae1b4c01a82e90dbe1aac08384fd09fe1d2c24e833305a20e7c28e850d08c60b74253407f80fe01d4349407f80ea1e14055807507521b7c03f86aa820f01d437d85d70da604640d0407f80ea10c403f81a10752187c32e82790e2a1bec2eb86d3020e046645681d710e223ea083c33109fa13fc39c877110ee0ccc2ad843b076e21e2055c07505060ebc355407580ea08e40d082b5048a198434285ab0d021a3405580c30a5e182408d88350d5502ae03a8239037e09f4425880a80eb00d403a824b0156041c14c81a1015600d403a824b020e06fc0938745023218c431c8625034a14bc08d86510c45069613e82830d56188c406893910b5046601a837512420cec0d081a5023214bc27e84ff04c21dc4397849d120a0d14009809105960e74131803505d2115c2d386670cea190c28e8303123a003c28484cf07c61aac0c18296834b00d41ba8745124206fc13e82830d5624e418883dd0025049e125812705e618e2093c24b015600d403a810706ea049c1918606824f041c01a8375074e04661918672820f0aac0de40ab849608bc0838075015602e44824107834a1822055c24b061901d605581a100ea168431c8637024e1aac1d384c680eb041c01a80ab00ea0dfc19181a10ce216a433981270c861aac2e08800815700d408c844f070a041c055892c8233113c08c421f902a15f2083c107043e08bc34685ad074e19140858608843f08bc18f410b902a004a083c431045e042a03ac431055601d42778431020d06fe0df81a1056a08e4122868d028e1984342821f0d56046c4a6421f8c8a09cc26c41bd837a223c12f8047045e21320dfc2b503420b3410f833b05da0bc4318859f0c5a0be429780c30236180c0df862285f30a0c355862304e60bce1d3860285e300d41bf832285db068431c86cd0dde0bb40c085910cae1864487827306b50bb60c086ef0d9a172c0d082830d56195c13987770c31087e166821f0c4a0ad433981a105e219c433385a70cd600d41bf82990cea106c176852f120613f428083ad076a1dc42518365123a235c05f893c85db0a0c17642f18342049c176c6ab074e093210fc2b5045e0bb40d08035059a034447f821f05e50bb60d0868d05da1aac093868a85db09bc32242cd856a10c415581f710a20ad61258239063d092e0d0844f0496083c36885d30dee18f43cc82b50d560a0c101811b0ea622b40eb887109c211bc1308259072a148a15ac2b50b2222c215ac6d10ba61bdc3bb88b0813b247404e829785a60f8c0bd81b5097509a630182790c450936104860704e6190a104c27104de1812093c283024d07f601c82ee837b19bc023843109de19ba093c14710a9046617c888f0e11042e18a888f0d1103661c88896811b0dac47c4051923a134a01dc26f124500d601d8693006a068c01d86fb0bae068402880d90d5500d601d86e3034218fc01e80350e36051c37d86d300a21aac141808d074e14bc46e834f09fa14041308771094623dc0938499073a020c0de84ab018d014601d80350e3619741d3869a806b00ec349803b0342175c37d80350d5601440d180d981b208ac33c40d98506011c050c11b0406253443882af0286134c0ea81cf052e10e2028c0350d560f2401d86e30c7e01440d086fb0da619e43d784770642))))) (q (q (q (ReplayFast.packedGroup 6 0xe540518732824f0a0413f82030df6175c23884d300e61faa08dc19f09f103c6322865d0472188a050c185121102760b7804b00d501fe1e280f08013028403f809d0c82052c050807f0daa1bfc2ed8009023610aa04ec07f0142052c093809d0cf5049e1158126829701fc0508727014201fc394844f07461c72093c0a100fe1a52091c1d1055d01fe1d4807e8233080c33e40c5885619e203fc0c50676046409188b7024e110c03f4127874605ac3394123818a11142248677008e029c39f8724820f011c33040c5818a08bc06283a30f45031608c810707460314093842b0b961bbc36680090237160c39c82b1055e22b4099811a818b0024062860f0b36184421585830e720ac41578133028608ac301811b83ce23ea062c44906760344444811a808b011411140098142048c004867b07461c74062809d8142029c02386d50dfe176c40f8427073e081410385830af21d9439b87c1013a007439941238246052c1d1811902d6119403f416b8746173405380470676150421382030752160c35286190eca1f040bb8657091622da0a5c00909e2048e09180a7008e1cfc0a54161822a24da0a5c449088a1c92091c009089219da06bc39f0e65035637580d68013002405080d502461a5405080d10676034c115864082470354004811902460cec06883a301a6049e115863882471124068833b023708ac069863c8233136c12f40d58232028406a4119820e1a1c117810780fe0f24050879c8013002408383a30ddd041e05086ff08921bda07ec3990ef903be3d6857c814b1ea4302400984fa002409d81470142029410480ed8f5a0c142b940d78d96171c3bd40d58d2a08bc39440c58e4e113c39440978c3a112430c4009875200240e984730189002600483a30dbe0284052822f0cd9002604b8887012e0954050828f09ea03542438001000e00242d1859b001e14aa06ac47300e621ec0714097812e031636f822f1061025e13e809700a6047423980d1074610ac2c1857908f2038406a849d0842024415583410232082430180c50c72057408d40d5873e068c0f584d504562432052c65f0cae112432d409784aa028404b87bf10f621fa04bc421012e095405082ab01a201b405280c5006e07a43ca87ef08320a3c063846b09ed031630186230b42184c12840a58122256c07e40a1806a105421385830e7202941588133055e01dc05085770ee2218c19d80d108720e7c0ea80d309a607ac2db8910814b02841418035073e1a642d78285050e105421385770ee2218c05280ed02861dea052c0a1050600d41cf86990b5e105421385770ee2218c2bc849d012e02941a0833d0a4615c4236816b07c502860508035082a109c2c18739018a0ac4099813b055e01dc2bb877110c615e439b847908720e7c0ea80d4814300d420a84270b061ce406282b1026604ec09782af00ee07942bb877110c615e424e873708f217dc21c839f03aa228c44a8091012e02941a08271021203bc05088a110a614ec28a8529015502860d1827103ca134c4508189003e02840e240c5875200d420a84270af20e7c0628285050e15dc3b888630e6e160c23c80d70286035606a88a281af00d420a8427018a15dc3b8886301da0356053885c818b00d420a80d5050a0a1c06280d702860e7c45081f510a608ac2b940d7841e0ea41268035082a109c2bb877110c603540d18285050e09f42c184790e720adc43f81e509a601b406b80fd8456191206bc18d038a08ac3d381b70c1216b438140d5806a105421385770ee2218c01a841504aa0ea413e80d5025e109c156820f049a160c266857701fa024404b80d7067a046c08380250359046e30186231272203c087804d10b503f601a841507520e7c21385790b061ce407e8285050e1cdc23c88a281ab00d420a84270b061ce41d480fd0aee1dc443180d481fb01b445685a10c06189c309862281ab00d420a84270af2160c39c82b701fa0cf41a0809708f221fc1428287093a15dc26980d501c204660d383e281ab083c12a80d5020f0a1c01a841502d903f601a8415084e15dc3b8886301db00d420a84270af2160c39c82b708f2038c0398737050a0a1c1cf88a281570e7c47e83e2814306dc45d858480eb080c416406f814202ac01a806f00ea0f2420a8427006a10542bb85830ee21ce407640a1806a028420a842500ea02ac2e186e700de0f243c340ab814217d403780ab006a1b242e186e7082a041c33784270b0615e439c8765056211ec07e8316820f090c31a40ab81421b242e186e700de00d420a84250b061ce441d82b103ae0e84098877a814301bc0558075075200d420a84250aee1dc413183c90b56028207fc8b10d5102ae1d480ab006a01bc03a83c9020e03fc28c4107806a105403a83c9084e08b42bb877104c6169c05040ff8aee160c2bc87710e721d9424e80c3006a1054076c439055e0ac40ea807710ce07ac25c814a81570ea42f88597006a1054037807507921094050c035082a1e1c2a5409d8ff20d0a037c06f00eb00d420a8431055604a42fb85f480df027401a8075082a01bc2e186c90d1219bc21285830af21d9424e82370c6a06043f185630436144c109406f84fa01bc405864507520e22037c283006a02843318415084a160c2bc8765093a030c03740a181420ea411b83c9006a105421285770b06) (ReplayFast.packedGroup 6 0x86c1028185073505ae034867502d6005c10181630e420cec2fd80470de61b3c2138541013e049a0b5c7070bf6002435e80170e2e059622a871e82c7108400b816482830db41b24017802e1c7a090c28104fe235a043c0a10a39005e0348675008e1bcc36785cf002e1af4043863b0302114439084250b061d9423d86590c361cec0b14087810e1a3a082c0470fbd03f62c1876501ae23dc05087c311da086a043c01704621af2040c20304b9005e00b8721006a110c39140678a7215fa00bc0690cea0aac1e48121002e10c409485fb00ce14ba00bc16f0b0215442bc858308f21d9409080690cea011c37986cf0b9e1c8c04085fb028e035c00b82b10f2a027c0e9861b0fc21a9c1018871010e1f4c03980e102d60d44209408789a604b4234408181021a3c04380fd0ba209ec32c40fd80d219d40b785830eca1a9c39d868f10da032611b863a810f0e9c30d408182de160c23c87650aee14cc090868f00d219d402386f30d9e173c04882150e9e104435380170bf6020438887e10c36021c0a0888303a608dc31d87e9087a0ecc3f940818b9e1b3c37980690cea024400b85fb0e9e1a9c14f80fd019208dc040810502e5005e10a82050436011c0a380dd01c60ac43ca811d00e6005c34f40fd80d219d4048874f0d4e0854102821b0de61b3c2e7861b074a021c0a088830e0e074c07e85fb01c605843d840fd819208dc1b8836501fa02020b7c069129e19d2090c0690cea011c281406980d21a3a085c12106ad01a611486bd00d20634383406982161af4117872100be186c034822b0c7505b6004806e821708ac35e822f0e4205b4085816e82db1af411787210e461b3c28c809d0d4e05b432c418d801208b42fd418980d2186a0b7c61b00d218ea0b2c71708a6111439180350d79042e05c80b30e0e00242fd40698cb201a41d4870680d301a41d3871680d31c7c2108069082a112415f40698e3e059408581a30556108437986cf0b9e10942c18739107a0e8403486a704de05b405b85fb101204ec0dc82b100ca09442ce872282db09bc2e8874c80d310942c187390de61b3c2e7886f0ef621c414080690bf5042e2e8810b0c35059633a886d008e10942c185790eca127410d856301222392034c1650842105415f806906b905963678425011a112439141638fba1a9a033c285050e14642c1876501ae11e42bb87710012011c37986cf0b9e019c0b1851f072210dc1ff80eb0acd058e2e786cf0de614642c1876501ae15e40a5c8f7014224d2033c047013e04ec03382b301c503ae05088ee81b31b64075866501b2192206bc0951295026e04d80d681d7060402384250b061d942c680ea8257160c3b282030f56049e2bb8203008e147c092c3930ae104361cc812a81ef011c3ad40eb8e761a5a06dc58d0c1901d603a867e81b320543bf40758d7e245c48d8649045e199422181f7025208e4332862b030216d406c8075002503662178348813b0a0c046c035082a15dc2c187710e7210ec21c80d9055d022e2f187d90bbd021e0a082b681031de40f084dc80eb199405d81650c5602442d986b30d5e03e405a800f0bd61a5c10c84e104c21dc404080f9008e0cec35986af0a3e0e4c03a4081808e080c03f885f073a119c1818523095a133c0da846f04ba00dc0a280eb0116036a03fc28904ae076421c401581ba038400a80b10112021c2b84065882a10942c18739107a22aa02fc05d045e20742d8865c80bb019402e807f102a09e402f80b9069a2354189816d021901fe02e808d079208b41158229017203e419d86550bc61924325864f0c46191c20c84290aee160c2bc85330e72127428f886f115a0cd41c888a906ae231c0c183e305960b3c3f2864c80bf0de447c405d845a08ac114806500ba20543248623029610aa02ec05f00ca02e41a6834906da0c4c116822905ae05b4184805d0b620c1413e877f0bc6093c32b405d845a08ac11480b9043a049c0c7807f02c6208c02e80810139019614f875d1046209a02fc22d045e08ac05c834d06920e3417d806501ee017c3ae40f7845208b405c834d045e0d241c682fb024a019605c88150b6209e4032816d0212043c0e0859d01ee0c3c3a48013100a100c3c74125845a08ac32481250c46109c0a5c5830e72178c32b864710e222b41ce886f1141049620c8654821b03dc086407f854609f4117812f045201fc2f985b50402176203fc07f102a0a941168229029501fe115805e80cb08ac03f822d0452052c03282a5024a254a0b6c061002501fe117822d017201fc1c6834880ff08b405c822907b20d3416a831100fe052e2198162824f08740874115822a1ad2078c4170ed6238a042c31d12761002028c08509f60142042c05104721a1c028c63f0da61bec2eb80f10d2608ac33c812705821c6c0a3808500a1049e2188127028e1e72093c2c10e360e9c160871b01e218fc349822b0cf21bec2eb861f078e1aac101827f0502052c38a8127014602540b6821309d213943e385510a020adc26987d300e603841a8848c82db1c6c36986fb0bae1c020a5c0f10c7e1a4c160861f078e1aac38d822b0cf2002436986fb0bae0d3c0a580a3012a0e7447b8463067205f4246416b818e1f4c24c83910a8e0ef20a5c63f0d2608ac0938678810b080c15884fd09fe0984397825704b21d3c39d8169010a)) (q (ReplayFast.packedGroup 6 0x15607786dd030e18e40cd80290d1a12942fc803d034a1c6c1a7873d0b06133423c87390cae1bbc48081ab02ee015433982290b621aec30c8837107a079c15880e101c60454041876e80ab061c31c81a50e361cf42c184cd01de1b740cd80290d1a12942fc803d035624041a784790eca1ce437786cd0b9605fc0bc80550f92038c08980d7004501560bc817f013e025449784b709ae014c03b819f00aa079c0a6419f80ee135c44d81ec80a70384011805500a6045415881ec832306f435d40ef81de069438d81870c721cf42c187650dde1b342e5868d045a19cc0c0873b08f6067a077c19b06da1a340d2871b030e18e439e8579093a064416583e3030219cc11486bb019e03ba0c8c65703de078446081a50e36061c39e85830eca195c37786cd0b9619cc39d847b0d4a1864007819083c3069438d81ef0e7a160c3b287190cae1bbc36685cb03c219cc39d847b0d4a004430c41e1834a1c6c0f0819a83df069438d819b030e18e40c0867303c308a41a580cf0d75076604f86f50272038c06f811308d1071e214855d0aed033e20b81870c7210942c187390336195c05c80b70afa18642fc813b056e0ac40f3827d031a033c352416f830e1cc431c40ef8bf2105c0c3863903361bbc36685cb0d7610942c18739038e0db438781d90d4a22fc30c883702de0ac4339806501de1c720ecc417030e18e421285830e7222b43b285770ee21bbc36685cb0ea621bc4388673090603bc282871d076e21620e3c349033503be20b81870c7210942c187390336195c02f8619106e0adc15881e704fa0634352826f01dd063620b81870c7210941d085830e7220f40c688ae8383060423d419f918a1a920cdc705033618640cf81a50e360704339822d0d19070606481bf917e1a920cfc19f037e061c0698638837f066c46241bd88961c720cdc3a90e09061e38c81870336112c35d41a18eca1eca0c3c68d03361aec1148673030e067e0d2871a830f1c740c386a5033e186437786cd0b96080c2a08519015202642c187650e760e8414641878cae066c35d81f304da15f40c3879a833f195c07c819f03361aec0d0823d0ce5068602381a10bf203e437786cd034a070438d419b833617e40d0c2370d19049e02380c9024d066e32b819b0342002438281bd037e19cc02380f90e361bbc36688bf0d4a07060958424837f16c432b41bd83421c6c30c888b0ce6172c36686ef02df011c0b741bb84521a320d6c1df0801069621086a308ca06920d3c0350d45069601a871c8343108401a871d034601420b8c1710025067e31986188337061c2be418f805a12c20c6c28102620ac208dc11b0b39062606080de81eb06e400780f480230044245417580221702073c01101cd05ce00881ee80b7004402d416b802207c20b2c011052501ae008806a8047008c15441638cfe055e30481570d21004e00880128253105401a411b87ca05d200bc11b002d03f60cd801681cf1eec00b40698af6005a033c2e1002d018e1ed801680c3067c00b405d87ca0fda02cc3ef002d00be2018016805b0f6400b402b87ca0b9a014c3e505c9007e0ef83e8802301a400f85b5005216a410180470b5a00b4008802b044e09f415d82b9046608d42ba85d9084e15042bb8091013e09843b98552805308a42d6401f805e172403482550b5a018c0308059005a004401582ab005215d40048781003e176420c84270b061ce403385a9044e09f4153805d0ec2154a033c5d90b9210640088575084e16b4073857d00ce2502073c5830eca01a43d985b90b7e0f24095401f8022108401a8549005215d42d6822f00a216a40088575003e173422785d4803f16b400f806784fa208a00fc5b90b7e007c29784ff0e5e04b447b40298b5a00a411d85d8805316b411685a9008e01a400880290afa109c2bb85830e721d9439d80e7040609840888541008e16e42df801f0fa2019a014c05900c6018403485ad045a16a407e87810052039e11b85a080530df41018047005216e42df801f002200ac2a08427012215dc2c180e704c21ce40978159022221bc21e855281fb0324034402f8b5a00bc00880fd0ade04a43bf80090b3201bc2a483a30b9a0f041b141298b5a04a411985988253004407e856f00d204a42d482030b5a207c11a85d881fb04a42d480470b5a00bc2dc85bf003e00440158367094a0dac1b785750afa176407e8426825301a412a85ad00c6018402c802f005a0044015822d044e15d4114877f054e00243c0845d00be15f41d3855280d316b4031806100b200bc016801100561fdc26e85dd044e09f4148877f006a105403483690a320eb42b44069805600b426e85dd0022089c148877f006a105413e85b90b7e007c03480d1025208b411b83c90b52168428c85830e821e1a034c02b005a13742ee8011044e0a443bf85c904fa15d403481630aa501a6034803482c700ac01684dd0bba089c13e801105221dfc01a84150a3215dc3b8843b076e1e8400485b90b7e03e428f4069802215d409d889e802f005c38b806902ca1af2064c0470ff901a606480170e2e01a406881630e46208403741638e3e005c2248716818710942c185790eca127406140c98d1e01a4064818902c61c82093c127084501a60b586a702c61c8403486750bf6011c37986cf0b9e19643ee861b02df1d5c04f80d7042a) (q (ReplayFast.packedGroup 6 0x23a2030c19307d201820eac1d50801014e32585a3008e0bec21185830eca035c07585670a7e135c2bc829308f21ce42bb87710a66052c1d58391072610dc49f843b07fe0a9c13581f30f2a1a740398413040a014a091c2e70216178c311864905f6017c023864b0b46109c32d858307ea1ce43b2847901ae03ac091806102e207ac1578893050a0c120f5c2fb0c96074c4a0808d060905c626b82e70bc6192417d805f008e168c1538795056207ac13e807302e1048e02384270b061d9406b80eb0af2127439c85770e960ba41bb818502fa101425e812307d20fec0ea82a70f2a052c0f281bd081507560ef81d5055d048e0cc81db02450c0e16e830187ce0fac0ee819885cf08dc311421f81e20b9c0e341a18c46068411b85e28343017c323820305f6192c2d1821f0c8e0bec023864b084e160c0d0812a843f1f0c0be854103520e741254171908a038204ec1d3007a07a408a821e80bf190c11586490606178c02f86050612188a02fc05f0602194c32181710ebd017e311864905f60c0432986430c96168c1858605049a017c323865f08560a0c20a809d0aee160c3b88739123a033a185c6230c920c0c2f1830981ce0bec1d3864b0b461cf42c1865b0e720ad4182c1910cbd0c0e11686428603190c116810a85f7196c32e844308a2197c01a864885e70bcc118863e85e71b0417985ff006a014439442f98d8200d43ce427187ea09c2179c2370c7d0bc629c826285db130c12542718086070413842eb8056018209bc203050604a42bb858304c21dc439c8137087601fc15240fb8b061d9439c857704c2253417280fb0e9d0b9e0ee81f685cb0a0c4424127831a1c92064c94f0b061d942e986d1024e031c064828f0a120b9402384250aee15e4044882885cb007416940c7808e10942bb85830af21d9406382e181120a3a10ac1e104290b060bf88cc824f1b442e9865b0526187409388728527011c16640df8b061d9416082928193032428d40d981b21832038c0dd00e2037a063c72f093a084c1f187e7051d020e04180c7092e124405842d7902a004a168c0470daa176c166c2c1084a160c3b2829285830e843788086857f08a434a42bb84561a5212bc1e10691073e211872882d30fd40de8300803b007400d821a8033080c2bb858304c21ce43b28257055e0ac439d874f01ae073c0b482a70032118a0aec15d00d50ae614088d2856b00d40328760856704a421d4271837a0bfa10ac19b06c1022602380a1040e15c40448214805b019c48380590059045e16985090479033e21d82af05620e4408b81e904c501c60388270810f033c0434055819e01520cfc0cf033d049e06781268297033c0a54121819e048204dc0cf013504ae067812a80cb033c03240ab819e02aa154c0cf11cd0a9e067889a854b033c25a42a3819e134a14cc0cf0e8104de0678136852f033c48f4293819e11ea147c0cf11ed0a3606788ea84f7033c4644271819e2192135c0cf107d098e067877a84bf033c28f425d819e0c0a12cc0cf08bd09560678466849f033c282424b819e148a122c0cf0905015e0678056847b033c28e4239819e1cca10fc0cf0f7d087611585e6843300242f3410b8bc6002432440cf8216033c37d402d837a05340f68067005a1342104c067120d033e0738417019d03be20f80ee83ef00943de41f3883e04d20f8c3c908b507be1e48458803f0f5c00f415382a6007a0f6c3bf003d07861b5801e83b30f5400f41c1870e007a0dfc3d3003d06f6197801e83770f0c00f41a587a2007a0cdc3c1003d0646224801e82b3056400f415d82ba007a0c6c455003d061e227801e82ff0df400f417988a6007a0b7c44d003d057e0af801e829b0de400f4113807a0bbc24484288217108437b84430dfe00d422886b281df1edc09a40cf8ed60c6418e83e6812b03cc39a40558b061d940e0401f8656007c339819b0cae015410f861880ab007c339865700aa230400f8673034a1c6c06780950d49033e00f8673034a1c6c38c86570fe215f4067885303f21aea04ac18d03761aea02ac1a50e36061c31c873d0b061ce42bb874b082e1c640cb891907d2077c1fe82af0321007e0d2871b030e18e439e85830eca1ce42bb874b082e1bbc36685cb012a1aec02a80ef0c321bd439581e7032e007c15740ef837e06940b7871a812b061c31c8181034a1c6c39e85830eca1cec35288bf0c32086c04f868d046617e202ac1a50e36061c31c873d0b061ce435d8459056e0ac40f481e7030210c402a870f034a1c6c39e85830eca15dc29984170dde172c39d82130f7e104408e810a80ab069438d81870c721cf42c184790aee1dc420b871903361b341a780ef0dba00a434684a50bf200f402a8195012a19cc089869d01c2038c05f808306d2008c1d6811508761c7422582528227025433981870c7201540cb819b01de00a434684a50bf2069438d873d0b061d9437786cd0b96044c1cb86ba8227172c36686ef030e18e40d2871b01de1b740cd80290d1a12942fc803d0e7a160c3b2847900aa065c04a867303b213342bb8771082e1c64155844b0e3a219c43280770fd902560cd80ef00521a3425285f9012a08a40d2819b0d76116402f8836812b1a3402a819301de1b740c38639033600a425285f9007a069438d873d0b0611e407080bf06d2089c114843f08b1) (ReplayFast.packedGroup 6 0x15e424e85830eca039c20b80970c2a166c1c88393082608443ac8377059603bc1a381e10c2d02860488077813a187c21585830eca086c304858900ee08dc2ef407781ce027430f860d0c1e10ac2c187650436150416b859b040e02842bb874b09ae01dc135808d08f20a9c0d98472826f20ac12f401981f60a0c00c412b845a182204bc4eb0c1a0cec0b686210746025a04ec1210c3902563e98136806300c404a813d0c42048439486d50bb6027432082bb0cf6011c21385830eca035c14785bd01421cec356409d82421ca404a8031028e1b0c0be82bf0cf50256090872900620254215800902761c34310809d002e19ea04ec6210daa061a049c093031100c604e83a3006219ec04e870d074e188414c854881bb030404980dc813b00c433d82bf0d8600c433d81210e5210ac2c18739031e188415b809d025506a60488256813b0aec32081e702421ca421585830e7222b41d087610daa176c131858308f21ce415d86410bb621c40b0809d01221b940a68348831f00c433d8017025500c60908729008e00c421385790daa176c0a5417d808e109c2c18765074e18843a98542806300c4095c70d00120252018c031012b063436140318062048439480470dca108c2c187390f2a0ac40908729008e108c2c184790daa176c02f809f030e188202fc1d30faa038c0b08039054500c619d81210e52011c36a85db05d2017c018834f005a10a42bb85830af21d2c3b2849d01ae0ddc0c0817d030a101428584bd0605017e17481210e52011c2ed83f5085219042c185790302017a018c18f029a06f402386d50352160c39c8031013e18840c686c302560ac404a86ac806311e43b286950436038c0bb8181006219040fa82ff05d606c20d4c121039d063e0c7814d037a048439480470daa176c01582ff05fa10a401882cb0aee160c3ac874b0eca11e40c0817d030a035c07181a908c610142b684d7097a063416180770d85063e0c7814d0689061e095854282431144221842100ea00d40908621074e061a090c18708a201d42218421006a0b8c090858e82971cbc06b814a8243108401a860102420b9c0ea815285cf1b542ed82ee8243108401a860109fe14bc4568421006a176c36a812105cd0bbe397855702950b9e0ba88da819b00a4066409584fa0252171c42105c600d4228807485c7110c11d869483f307e431e415d8cfe19f40ae816280ef011c21285830e7201da16bc18102fa061402384250aee1d2c4ae85830e72081c2e2840509ae159c25e82c300ef0abc3a3891900ee242a161c1ad02460fa2156c26f04ea1a5a076c27d01d9086633f82190d110a96116869483ab0754120807483ab075422188b2802f0b5c00b41298252005a07ac0f5002d025604a801681fb03f400b40118022005a007c00f002d0a6640a801682e705cc00b405b80b6005a0e1c1c3002d05ae0b58016852b203400b42858f4a005a025c04b002d07ee0fd8016837306e400b41cb8396005a0e4c1c9002d01360268016838b071400b41cd839a005a137c26f002d062e0c5801683eb07d400b427784ee005a139c273002d09e613c801684eb09d400b426d92921c2400486bf04521a42117c853002d0326064867683f31f1439280c90cee08ac34841b7836e005a0fbc495015d07ae33f82370c55052616383ea827f0e74178413780ae151206fc0df0bd503b60768016825309bc0764045808a005a06fc0350a32160c39c85770ee2037c2cb85ed074e0e742ef8017026e04a444882b0825304a415688f4826f0abc15b81490551037e01a85190b061ce42bb8771002e165c2f6808d01be177c4488129054a10ea046c5770ee22474142808c81bf17b42cb80350a32179c2c18739026e0adc15881e5050617a409f85e101be0a5209fc583002e165c2f6829903d504de1d085970bda04c409f826281f703ec09b41f38722097a0f5c5e510a615d20efc41707cd03160a980c483bb08dc330417582ea005a0edc04710c204820eac421006a08bc34a41a180a21782029c12f00a505c60fc801682bb09b400b41538842054c33280350cf6110c33b4153846a1982020c7b3008101e62c084df0b0611e401c82ef00f2038208fc41705b60f9c0ee895d060207dc260833700ae0d6408f8134824b077c2c3412383b60662085c15302b9041617986928187041428c85830af21d941098089116a08f2053c12504bd00be0178440802f005c3224053875a007a00bc2fb00a6005c1148643008e109c2c187650466178c053823108ae188a029c01700a608a432140618b0615e402fc765093a0dda029c0530cb6011c2d1805f0b0615e43b2849d05860ddc17d864b0b46031c0c6801680bf109417d40538462005e02f801705f6011c21285830eca15e424e81810b46014c1bb805f002e0bec02380c280a7014c02f801705f6011c2128579093a0604174881b05f6011c21285830eca15e424e81810c96168c2b1821304360074102820700aa123a029c05f002e192417d8047084a160c3b28579093a133423c87390302192c2d180090ac622b41bb8213003a00f43da82050b8a079c0cf86c70519005e0d0864900be0b9c2f1810b02461934029865f053e192c2d1804705f6108c2c1876501ae03ac2b384790e7215dc3a586230cb6075403084dd02e207ac00b802f0db60b8a0f5c3e91232)))) (q (q (ReplayFast.packedGroup 6 0xa6c03580230096025c0874191824210940be418985ba077a0c2c6b9002219c20bac15b01f105be33185af0c520604030842482db0d341a4831303b2043a0b0c0b90691056e189810e82ab07840cd83648213070c00940f9812e0d1a027c0f9009d0056084801482a309e400a414f829e00520a5c1510029012e02580148293056c00a414382aa0052059c0b300290136026801481e703cc00a410382060052080c101002904fe21881ee803b05bc00e4135853e0072032c0650069030e20a80c280e3210c038413383aa0942022c1d50089047e0c48034822f107c0e3410b858a045a075c4190269035e19f80348197075440e40b588ca02d2011c16d004502ee09087c48147008c35b405181761b8a008c0a300220e9c00a40118022014408f40bb82421b82028c0a3028e004401a801d00a202640d040a3802200d400e8465014502a608580148147028c00887248147004406040998bae04842e9408d819606ec1b240858bfe04842fe406f8da6048436840698152026411c402f805e0072033c273002900be0db82a0804700ec0c3802f003a008c00a83a70321008e15e803b004618d4017801d0d92170c39e85830e7206441f686a100bf21bc15c813e8047008c05d85f48047008c01dc70b02421c22011c187005e00740c883a7002a13cc017801d0322051c10080110cde00bc00e81910d92170c140827f0d1210ac2c18739073a098c4568022805f00d40378011055600d4210843103de00bc01d4059879a07ca01dc06f01a2034c03786a10506105436485c3084a1d1c2c1808d028604cc39c82a3055d00be0c38191003a01bc0c38191003a105421381870cde0fb400a8191003a1b242e185830e721a2415a8023845618d2008c0470012008c2db82c50d921b440088941028e1e5421381e503a615dc2c185790b0214cc3a58479093a1544017803b0d8a017c1f1821110c100be13e86d105920b1c02386cb0eea0d5400e83ad005e0b14006804710d205242b181ad07f2066201dc2c5008e0db401d875910d205242b1817707f6064c31683f5081606c419382f7104900ee1b680590412019c03483ad017e0f3c07083271021008e0088047028e109c2c1857908f221fc0a54011808e109c2c185790e721d9423c849d004616dc368808504061a0434c803b043605dc0c0801102761cb415b80e302c2074c03982a28023004400a403b858a00ea042c023008e109c43085768047008c2a081cf0109008e02384270b061d941078009040a080c06481850436027c12f839101fa011c21385830eca086c05184cd0e7215dc3b8808d056610dc1438023115a0a3403cc021004a06aa011c047084e160c3b2821b013e005401181750b5d008e0238427011a160c3b2821b0146035c2bc849d08f20024075828d0ace0a9c1ff818900e60ddc0708079004506160238427040a160c3b280d708f215dc3b881850422210c07582390722069c00e808d056609ac15381b30311069e10781a6839f011c213857701f2002405341a7832203220cdc19b003906863a984e50a021384101853903b60ac20c7c0f50f19043e0878014823f05d435540c18242063417c407985b6108c2bb874b11c614cc10f811f018201e20c4c4150f29054e0a98678830f09b406440d98d820364315417d806a1b020afc63f027b04840fc40b98172005208dc13d023618ac01a801d0c7e091c0d0411b823604f609e862b0452189a0acc44b003904f609e826f0c5104f6134815910fa1d8409e4159850600740ac819103f105661d38268827b1784095c22d0c4d0496232801c8237090431f40fd83220072077c0fd002503b60ac8014816b007405a8421034d02ee11b8688816b048412481f0812f02d400a403184ee0052007c00f0029007600e86950c8208dc300803103f1021604f8014803b021405d80d1012e19ec36a85db0e4e0484394842b0b0615e43b2849d03020f8c10d8213003a0814103809b091d033e1608014817702ec39481210e4d02ee04b82d10cf502960af8014813b05d400a4097854a021630080310e4d005e00b8015802a021430182310c1102163048085002a025c30a8233013a02ec1a6409d813a187c21580850c0e06042bc849d102d021611480148103105410180c280ef0b8439d4057836a020200ac09d0c3e039c20b860d012e183c03b842b0aee1dc400a805704de182c30e825f072221640c8862080af021430580ed012e185403b80850c1603bc304822b0c06027430f860d085615dc3b885df00ae039c48e80150b061ce420b860f0b3621ac21d83ad1032185c0f08365044a0292042c07701de18241158603013a187c306842b0aee1dc42ef805701ce24742c18739082e183c2cd8283019d015e310809d0c3e183400a8077085615e42c187390aee1d2c2998261012e185407384170c1e166c304822b0c06046c30588ad10e221bc12f8057010a0e441c98395099e077c1f488a9036a0b640c9825b042a09f430b8807044d04761178012802b00542ef80ef825601da00ac60f0c1a027430f807708560a3c249858308f21ce42bb874b012e083c07384170b36051c4a08015024a047409f86030456182203bc60700ee027430f859b0c1e10ac2bc828f093a160c3b28577012e031c050c08906ed01de30380a100ee025c307825e80ef01dc04e861f0856) (ReplayFast.packedGroup 6 0x141fa814d037a000400e80df027a05f40fa800f0052004411586710cce005c073402983f2007409e800102fa001400783f5029a06f40fa86af0d720bd400bc001082a00ac21182fd0aee15e4165874b0ee212741f1840b07f610e41f4843702ce0edc1768122801f08ac016834f07ea05340de82e90002037c0fa80170022031433385770e961dc400f800f074208f4205850d07f6062200fc6630072014c06b401787ea05340de8001082a07d435785b30cca0a4c0c8857701021dc434b800f80ce007c13e8295002e003c290401f8002105421c843b07f60eb400f80a9033a01d200bc14d120e0bf40f684b0800b000400e813d02fa07e40fa8005002e039c00080df067619fc0088029008a047401f40298052061200bc01701cd00fe28c85830e7219fc4058760800b000400e813d02fa07e40fa80050456000406f874300220bd2002c00101be105419d84230aee14cc3a5895d000a08ac0c2802900221abc358829305b604da014c001082a108c2bb85330cca199c33482db00e604da002c0410002105406f84230aee1d2c4ae858308f21dc4014833b03c20d9c1b080bf075a07b421d893f04fa08ac01f800500221abc149806700e20a5404880b10621001613e800101be105433286670cd20a1c0028067052a0c440268108800b108c2bb874b12ba160c23c813b01c20e84002403f800200fc036c66305061992020c001082a037c21185770e9625743b88029025e07640d28361008201dc115827d053a0a6c0c28439087601ac1fe806d0e8e1abc40c4075853601d2039c13b00e501de0208001082a037c21185770e962574115818500ee004435786b1052603c408b80a903260fec03a4077825e000420a84230aee1d2c33286670cd20b6c471811703260fec03980a900eb06dc0f140738002105421185770e9625742c084df0e8e0e8408f82a900f607f2020c12f00021054211833b007e08ac01c403f8b061d942bb800101be004402080a680731054332889d0cc500760c681f88037000434085ab01020a4c0ae401783c20332004c14500720ca403e4001803a0e9c000800904ea0aac11481628013002400d8016804f04041334017804e000402384270b061d9400b81810e76056407f402f846a0bca004c0090ced009e00084470dd1005e0ac81f88013056400040078bce004433040058072098a000c02f00020024051801d028e00440688017034602ec06083a7008a03142d386670aee160c3a5873908f2039c20b80070cc6224c158839d051e21c448c8493097e093c131856500e60b0c00280e2800f004442e4001802e007409480750002001c19d803f0b2e17b402384250aee160c030876505c1001e03a8001074e0cec12181dd008e10942bb85830af21d9424e8007051e124c0138089046e16aa013c21306ee086c10383f080030004013803f843a1792013c5970bda031a000c3a704860cec0d181dd0002001e11b8680800310ac2c084df0b061d9414780c708fa124c0138001000e00fc05783e1043501d605d80c0805f005c00e802f024a01d406883a7008901d60a78665129e01d41d380da805f00bc2f540758b061d942bb86af0b6601dc34b402f834607aa00bc01700370e9c00e4017803600bc00480a300ea005c21080d104a501d600480a30022054c05c81510196088a017c01d00ea0e9c06c401b80361784095801d003617842cf862d024a18940238085059a189431380b5005e18a205ac0470b3e18b421285770b061d9403b402f826a019c01780f304c9021600d85e1117a18fa017c067012e04d414a802f0162216a00dc125003a006c1d3801680df1c54090871280bf054405b834907020d34072815a80370554092833b003a02d402f85e50036021202fc01d067601bc00d86670b4e10ac2c18739074e041c02f8662820f025c09a824d005e066413280b101e620e200dc047030210942c185790eca12743a8821b07c60e74103801b058a092c1d381f680df00740a9806f0132041c35582030ea61384272839d04c21404088853910de098a083c01d04760e9c04b813500ce00bc0cc8265016203cc49540b5816a041c212819b0b061d9433087530cf9066e41880b5020e01542124155803a01d406c85eb0cfe08b40a1c14f0d5e16cc1498664816b02d434941298746028a092c0a30746007205ac1210d21007600e80b4820b063433b40458456011207ec067021d01160a880b9008903060d18104814f011c35786970406029a05ac1a1028606a409280b50336030407e85fd0276055409d85d30da21e543a381e703d209f40d681290d51055620c8154835b1d1c14083a104c505560aa87128337066c0424125824a03f44a341ab8d3216bc13141258336030202ac6610b561a0402a40c1818204920d4c0b5034f0ea405141a181fa07e2092c1250e4902d607e80b50342050c0d380a3002e03220d3c00901fa17f20d0c0b50182053c0d08085810a054a0d0c1d50e4902160088084829f01d436040b5816a053c051817f02c2066e07e80c8829f03f405a833b030d050e07e86be816b030405a8724805f050c0a7806b00ce00ba0ccc135052905d60798310821b043400f410f82fe025c0ba40b1809a043a002c005001602c20b6c0b902c205340b6407180e2219c3e54155882a055405f81a90f95012e033829d026a)) (q (ReplayFast.packedGroup 6 0x1e42bc849d0eca006c2bb4003845200440028001082a10942bb858308f2169c15580190cee05c42c085510af212743b8876d0062003c1ce825908fe000c21d893f003a012400f810b007a045413187d30011007e002839d04ba133c2d38001082a0f8c0bb817b047206d413081c50f1206e4331820b017900760008415000a10942c085510b06133423c80331132045404a4003800a0f340008005076a0ec420a84250b0611e4007825504b2097424d85070982000c00e803d0faa020c070401d800200141d88671075a10542128579093a160c23c85770e96003c467866905a60fac0a083e3032e13b42034019800a0e740008415084a15dc3b8823d0a1a07fc0008415000a0eb41d883cb05be044c33882090cd1000e00180330775005e00b80190002146420a85770e9625742bc849d0b061d9400dc005073a003c06380a10479006600982310df9005e00982290462189200ac031029605240b9816500d606dc01381c88023004c00780150bea004400b400b8016023c02b4017846a17fa00ac233002700c40ab40118022024405c808b10661792008c0010b2e00c411485e5010217a414882950022052c0a4828500d5004605881750029003e1d18004801b0054079818e800b00040028023001a00640a7400d801a001400780a2801b000420a8011084a160c3b280050046004c2d986af001a06040568751040a026a006c013000200140118017001a036a00bc0130002001401186970cca105400884250af216cc357801b000210542128013000a008c00b800d016605440c38579093a03b400a88030d6207040de810c803712740c183e1066602aa00bc00d002e000400980050046036a00bc011000a034a009c005031a061a008c00100220014011801d0cca18ac2d986af001a1e2c02d80ed0152020434b8067050a0862008c001000a008c00e862b0456000400e8005004618ac1218218801b0ea4002800d001f0634384400d834e00160008011000e0044002833b000210540068017084a15dc2bc8771093a004c0bf80f900be0b2c00780670ac600a4036803900b20aca007c011001a004c02f80c9012e03b40bf80050002105400b84250aee1dc413081a30676003c00a809d05d206f4074816f05ca007a00bc00d00220014009817f01f2017c16586650302155417a4013800a004400981a30842094a009c00d02a205b2006c001000a1054008801303c205fc21180df0b0615e43b2849d002e006c00084150846160c23c87390aee156409d8761115a075c1d0887f050e0354154824501ba00341068860803700140008011002605fc06f8415084615dc299858109be16cc0f086b9029a1ac42c18479007a024c17a803d000203c43dc8195059e0a5c13d83b701d5004e00280110026000420a88c3028610942c185790e72133424e81d7107a0e84014801b004200944a885a680530b142b186668037000420a826300ca04c43a34013800a004400080df082a10942c187390af21d9424e80170052006c13780130ab21d8434c85af00c9004e009806306920014008800101be105421285830e7215e43b2849d002e00a42bb877100360ab401583a10d5e16cc23c80910059006e00280110002037c20a84250b061ce42bc8765093a005c01480130036156409d8761074222b40eb8795050e079411781aa80370014008800101be105421285830e7215e43b2849d002e00a41a48091002611e42bb87710d5e16cc35f801b0d2e0e84031802b005b04e414582628057105414485a480370d241108013003606e411781cb03f6013a014c0010286199c2d382b4802300a40678010805300640148233002100a60008005002208fc02a851880370c1c07a4011802200660bc81268023004400c8229020900660c6869080230014000833b03021464008818d05d2174c0304011800a000428c85830eca15e424e801703021cec00c8011031a17f2008c011031a1aa2008c0a5006200141488295031a1b84008809101620054079888c80330aac00d40178302158c10d821307420b1404f82050b2e01a2008c1810b06133444080250eca085c2bc849d03020f8c1628583099a11e43da88810faa215c0e885c5033d001e01a814e800b0014008812b00520014312815f00220344003814d05d200042cf862d0676146414980c301f6018407c80ed040e189c314808705aa019c025838f052a216a008c007029a00140af85e1003a18ac008862502c204ec00084150f2a1d1c0f28283023a18a2003c005000e05fc00b88c30c49005e002815f000210540148425000e167c31680190526005c3144029800a07e40c6862a800f001437e800503f2057c2f0862f00021054211801d0c560044312811b0266001c31b85830e7215dc299862d027a0cec02e82db022e0fec014802b03ca10544a28136805706fc2054029800a0044312800102be05844a28559002607941178628800f07841a28013011a0c4c0c5816b039900160fc813d000207d400e817d082a00140bf800707ea010c138816905b20b2c0778555084a05dc2bb87cd0361001e003800502fe04f4000801d02fa230c0ee80010d0216ac14980c3001e019c08c401781da03f2007c0ed021d001e11b8005800204f400e817d03f207d406f8005029a003c33f8001082a001c0b0813b023a202c3a3400f83f2) (q (ReplayFast.packedGroup 3 0x18b2001c0030132004c1148153000a0e7400480170002106c008800b0d5608d4006400b847a04b4273847509d21544270877104c2097426782550302003c002800110be080c03f80f704c6002c242803707621f4c0d7400d852200540188725001a05c43c681b904ce040c0e440178012000c009822902a6004404c8005073a000400c823d025a0ec41e580170a1a13a402882df09be229200cc047000a0e74000823d03fe162c0964017801e00ec0028001075a0ec4104806e8013000c01780128007003c00180170c6a00240018013001e08a433740178462004a001c013002e000c004c001082a10942c184cd0302) (ReplayFast.packedGroup 1 0x1074e0012000c0010006001c00280010006108409f40038006002436982350d01002600180130452199c16280010a3215e424e82310ac6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287748 : (runProg 6 (evenMask 217) (s2287748,get4 s2287748 0) p2287748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h61 h62 h64 h66 h73 h92 h113 h128 h190
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u190 := negOk (f:=f) (i:=190) (fun eq => h190 ((endpointIff z 61 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u54 (R u50 Z2758 50) 54) 62)
  have u56 := (R u62 (R u54 (R u50 Z2764 50) 54) 62)
  have u22 := (R u62 (R u54 (R u50 Z2771 50) 54) 62)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1229,(R (R Z2830 u53 53) u56 56),Z3959⟩,⟨(R u71 Z368 71),Z1556,Z3382,(R Z4036 u27 27)⟩,⟨Z680,Z1870,Z3616,Z4131⟩,⟨(R u50 Z879 50),Z2264,Z3863,(R u50 Z879 50)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u92 Z1328 92),Z3052,Z3979⟩,⟨Z453,Z1594,Z3433,Z4056⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1997 71) 101),Z3668,Z4159⟩,⟨Z966,(R u62 (R u46 Z2339 46) 62),Z3900,Z966⟩⟩,⟨⟨Z164,(R u92 Z1433 92),(R (R Z3263 u123 123) u125 125),Z3998⟩,⟨Z497,(R u128 (R u92 Z1651 92) 128),Z3505,Z4076⟩,⟨Z774,(R u46 Z2135 46),Z3746,Z774⟩,⟨Z1108,Z2414,Z3920,Z1108⟩⟩,⟨⟨(R u71 Z327 71),(R Z1494 u89 89),Z3319,(R Z4017 u27 27)⟩,⟨(R (R Z571 u28 28) u44 44),Z1799,Z3563,(R Z4110 u56 56)⟩,⟨Z805,(R (R Z2217 u105 105) u123 123),Z3789,Z805⟩,⟨(R u71 Z1167 71),(R u54 (R u50 Z2560 50) 54),Z3940,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u57 Z1253 57),(R u128 Z2903 128),(R Z3963 u27 27)⟩,⟨(R u1 Z396 1),Z1568,Z3388,(R Z4041 u27 27)⟩,⟨(R Z701 u110 110),(R u101 Z1892 101),Z3635,(R Z4136 u56 56)⟩,⟨Z892,Z2268,Z3875,Z892⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u92 Z1421 92),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z3983⟩,⟨Z457,Z1605,Z3443,(R Z4061 u56 56)⟩,⟨(R u71 Z745 71),Z2029,Z3701,Z4166⟩,⟨(R (R Z992 u28 28) u52 52),(R u62 (R u46 Z2348 46) 62),Z3904,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R u92 Z1439 92),(R u128 Z3298 128),(R Z4002 u22 22)⟩,⟨Z529,(R u37 (R u1 Z1677 1) 37),Z3510,Z4085⟩,⟨Z778,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3756,Z778⟩,⟨(R Z1126 u118 118),Z2435,Z3924,(R Z1126 u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1498 u89 89) u125 125),Z3325,Z4022⟩,⟨Z599,Z1818,Z3569,Z4115⟩,⟨(R u1 Z817 1),(R (R Z2222 u105 105) u123 123),Z3823,(R u1 Z817 1)⟩,⟨Z1199,(R (R Z2616 u49 49) u52 52),Z3944,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1296,(R u57 Z2928 57),Z3969⟩,⟨Z440,Z1580,Z3413,(R (R Z4046 u27 27) u56 56)⟩,⟨(R u7 Z707 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3654,Z4142⟩,⟨(R (R Z914 u66 66) u114 114),(R u46 (R u37 Z2278 37) 46),Z3883,(R (R Z914 u66 66) u114 114)⟩⟩,⟨⟨Z141,(R u92 Z1425 92),Z3211,Z3988⟩,⟨Z465,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3452,Z4067⟩,⟨Z761,(R u57 Z2067 57),Z3715,Z761⟩,⟨Z1019,Z2388,Z3908,Z1019⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u92 Z1445 92),(R u128 Z3308 128),(R Z4007 u22 22)⟩,⟨Z546,(R u50 Z1732 50),Z3525,(R Z4095 u56 56)⟩,⟨Z787,Z2183,Z3762,Z787⟩,⟨(R u7 Z1135 7),(R u128 Z2471 128),Z3930,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1532,Z3331,Z4026⟩,⟨Z629,(R (R Z1844 u44 44) u52 52),Z3596,Z4119⟩,⟨(R u113 (R u65 Z847 65) 113),Z2253,Z3833,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1212,Z2680,Z3949,Z1212⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1313 u30 30) u58 58),(R u57 Z3002 57),Z3973⟩,⟨Z446,Z1589,Z3425,Z4051⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1971 7) 37),Z3661,(R Z4149 u56 56)⟩,⟨(R Z938 u27 27),(R u101 Z2317 101),Z3896,(R Z938 u27 27)⟩⟩,⟨⟨Z159,(R u92 Z1429 92),(R (R Z3233 u61 61) u64 64),Z3992⟩,⟨Z485,(R u92 Z1633 92),Z3472,Z4071⟩,⟨Z769,Z2086,Z3721,Z769⟩,⟨Z1054,Z2401,Z3913,Z1054⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1470 u30 30) u61 61),(R u128 (R Z3313 u126 126) 128),(R Z4012 u22 22)⟩,⟨(R Z567 u28 28),Z1765,Z3548,Z4104⟩,⟨Z797,(R Z2194 u44 44),Z3782,Z797⟩,⟨(R u7 Z1145 7),(R u121 (R u113 Z2525 113) 121),Z3934,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1543,Z3339,Z4031⟩,⟨Z652,Z1853,Z3612,(R Z4125 u56 56)⟩,⟨Z866,Z2260,Z3859,Z866⟩,⟨Z1223,(R u113 (R u101 Z2745 101) 113),Z3953,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1242 57),Z2837,Z3960⟩,⟨(R u1 Z389 1),Z1557,Z3384,(R Z4038 u27 27)⟩,⟨Z683,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3619,Z4132⟩,⟨(R u50 Z880 50),Z2265,Z3864,(R u50 Z880 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1339 u89 89) u122 122),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3980 u22 22)⟩,⟨Z454,Z1597,Z3434,Z4057⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1999 71) 101),Z3670,Z4161⟩,⟨Z970,(R u62 (R u46 Z2341 46) 62),(R Z3901 u22 22),Z970⟩⟩,⟨⟨Z187,(R u92 Z1434 92),(R u128 Z3295 128),(R Z3999 u22 22)⟩,⟨Z500,(R u128 Z1652 128),Z3506,Z4078⟩,⟨Z775,(R (R Z2141 u44 44) u58 58),Z3749,Z775⟩,⟨Z1123,Z2415,Z3921,Z1123⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1495 u89 89) u125 125),Z3321,Z4018⟩,⟨(R (R Z572 u28 28) u44 44),(R Z1813 u97 97),Z3564,Z4111⟩,⟨Z809,(R Z2218 u105 105),Z3791,Z809⟩,⟨Z1177,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R Z3941 u22 22),Z1177⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u57 Z1254 57),(R Z2908 u118 118),Z3964⟩,⟨(R u1 Z398 1),Z1569,Z3390,(R Z4042 u27 27)⟩,⟨(R Z702 u110 110),(R u101 Z1895 101),Z3644,Z4137⟩,⟨Z895,Z2273,Z3880,Z895⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1422 92),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3984⟩,⟨Z459,Z1606,Z3445,Z4062⟩,⟨(R u71 Z746 71),(R (R Z2034 u38 38) u56 56),Z3703,(R u71 Z746 71)⟩,⟨(R (R Z994 u28 28) u52 52),(R u46 (R Z2351 u38 38) 46),(R Z3905 u27 27),(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨Z287,(R u92 Z1440 92),(R u128 Z3299 128),(R Z4003 u22 22)⟩,⟨Z538,Z1712,Z3512,Z4087⟩,⟨Z780,(R (R Z2167 u105 105) u122 122),Z3757,Z780⟩,⟨(R Z1127 u118 118),(R u46 Z2437 46),Z3925,(R Z1127 u118 118)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1499 u89 89) u125 125),Z3326,Z4023⟩,⟨(R Z621 u5 5),(R (R Z1839 u44 44) u52 52),Z3570,Z4116⟩,⟨(R u1 Z819 1),Z2250,Z3824,(R u1 Z819 1)⟩,⟨(R (R Z1205 u22 22) u56 56),(R (R Z2618 u49 49) u52 52),Z3945,(R (R Z1205 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u61 61),Z3970⟩,⟨Z441,Z1581,Z3415,(R Z4047 u27 27)⟩,⟨(R u7 Z710 7),(R u101 Z1938 101),Z3656,(R Z4143 u56 56)⟩,⟨Z917,(R u46 (R u37 Z2281 37) 46),Z3885,Z917⟩⟩,⟨⟨Z155,(R u92 Z1426 92),Z3230,Z3989⟩,⟨Z478,(R (R Z1630 u30 30) u64 64),Z3458,Z4068⟩,⟨Z764,(R u57 Z2074 57),Z3716,Z764⟩,⟨Z1023,Z2389,Z3909,Z1023⟩⟩,⟨⟨(R u7 Z304 7),(R u92 Z1446 92),(R u128 Z3309 128),(R Z4008 u22 22)⟩,⟨Z547,(R Z1734 u38 38),Z3545,Z4097⟩,⟨Z788,Z2188,Z3763,Z788⟩,⟨(R u7 Z1137 7),(R u128 Z2478 128),(R Z3931 u56 56),(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1534,Z3333,Z4027⟩,⟨Z635,Z1846,Z3609,Z4122⟩,⟨(R u65 Z849 65),Z2256,Z3835,(R u65 Z849 65)⟩,⟨Z1219,Z2683,Z3950,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z3010 57),Z3975⟩,⟨Z450,Z1590,Z3427,Z4053⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1973 7) 37),Z3663,Z4150⟩,⟨Z947,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3897,Z947⟩⟩,⟨⟨Z160,(R u92 Z1430 92),(R (R Z3234 u61 61) u64 64),Z3994⟩,⟨(R (R Z487 u66 66) u73 73),(R u92 Z1638 92),Z3475,Z4072⟩,⟨Z770,Z2117,Z3722,Z770⟩,⟨Z1058,Z2404,Z3915,Z1058⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1471 u30 30) u61 61),(R u128 (R Z3314 u126 126) 128),(R (R Z4013 u22 22) u56 56)⟩,⟨(R Z568 u44 44),Z1773,Z3550,Z4105⟩,⟨Z798,(R Z2195 u44 44),Z3783,Z798⟩,⟨(R u7 Z1146 7),(R u121 (R u113 Z2529 113) 121),Z3937,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1548 u126 126),Z3352,Z4033⟩,⟨Z653,Z1858,Z3613,Z4126⟩,⟨(R u50 Z868 50),Z2261,Z3860,(R u50 Z868 50)⟩,⟨Z1224,Z2806,Z3955,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z1244 57),Z2850,(R Z3961 u22 22)⟩,⟨(R u1 Z392 1),Z1562,Z3385,(R Z4039 u27 27)⟩,⟨Z684,(R u101 Z1889 101),Z3620,Z4133⟩,⟨(R u50 Z884 50),Z2266,Z3866,(R u50 Z884 50)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u92 Z1373 92),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z3981⟩,⟨Z455,Z1598,Z3437,Z4058⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z2000 71) 101),Z3689,(R Z4162 u56 56)⟩,⟨Z973,(R u46 Z2342 46),(R Z3902 u22 22),Z973⟩⟩,⟨⟨(R Z188 u66 66),(R u92 Z1435 92),(R u128 Z3296 128),(R (R Z4000 u22 22) u27 27)⟩,⟨(R Z514 u27 27),(R u37 (R u1 Z1666 1) 37),Z3508,Z4079⟩,⟨Z776,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3752,Z776⟩,⟨(R Z1124 u118 118),Z2424,Z3922,(R Z1124 u118 118)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1496 u89 89) u125 125),Z3322,Z4019⟩,⟨(R u92 Z591 92),(R Z1814 u97 97),Z3566,Z4113⟩,⟨Z811,(R (R Z2219 u105 105) u123 123),Z3820,Z811⟩,⟨Z1182,Z2594,Z3942,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R Z1256 u27 27),(R u57 Z2921 57),Z3965⟩,⟨(R u1 Z401 1),(R Z1574 u27 27),Z3394,(R Z4043 u27 27)⟩,⟨(R Z703 u110 110),(R u101 Z1896 101),Z3645,Z4139⟩,⟨Z901,Z2274,Z3881,Z901⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1423 92),(R u128 (R u92 Z3096 92) 128),Z3985⟩,⟨Z460,Z1614,Z3446,Z4064⟩,⟨(R u71 Z749 71),(R (R Z2035 u38 38) u56 56),Z3708,(R u71 Z749 71)⟩,⟨(R (R Z995 u28 28) u52 52),Z2382,(R Z3906 u27 27),(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z293,(R u92 Z1441 92),(R u128 Z3300 128),(R Z4005 u22 22)⟩,⟨(R Z540 u73 73),(R u50 Z1726 50),Z3515,Z4089⟩,⟨Z782,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3759,Z782⟩,⟨(R Z1128 u118 118),(R u46 Z2439 46),Z3926,(R Z1128 u118 118)⟩⟩,⟨⟨Z334,Z1528,Z3327,Z4024⟩,⟨(R Z625 u5 5),(R (R Z1842 u44 44) u52 52),Z3589,Z4117⟩,⟨(R u1 Z825 1),Z2251,Z3825,(R u1 Z825 1)⟩,⟨(R (R Z1206 u22 22) u56 56),(R Z2645 u123 123),Z3946,(R (R Z1206 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z3000 57),Z3971⟩,⟨Z443,Z1582,Z3420,(R Z4049 u27 27)⟩,⟨(R u7 Z713 7),Z1958,Z3658,Z4144⟩,⟨Z921,(R u46 (R u37 Z2285 37) 46),Z3886,Z921⟩⟩,⟨⟨Z156,(R u92 Z1427 92),Z3231,Z3990⟩,⟨Z479,(R (R Z1631 u28 28) u64 64),Z3469,Z4069⟩,⟨Z765,(R u57 Z2076 57),Z3718,Z765⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2392,Z3910,(R (R (R Z1046 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u7 Z314 7),Z1447,(R u128 Z3310 128),(R Z4009 u22 22)⟩,⟨Z548,Z1749,Z3546,Z4101⟩,⟨Z795,(R Z2191 u44 44),Z3776,Z795⟩,⟨(R u7 Z1139 7),(R u128 Z2480 128),(R Z3932 u56 56),(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1537,Z3335,Z4029⟩,⟨(R (R Z647 u69 69) u73 73),Z1848,Z3610,Z4123⟩,⟨(R u113 (R u65 Z856 65) 113),Z2257,Z3854,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1221,Z2692,Z3951,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u92 Z1325 92),(R u57 Z3011 57),(R Z3976 u56 56)⟩,⟨Z451,Z1591,Z3428,Z4054⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1974 7) 37),Z3665,Z4152⟩,⟨Z948,(R u62 (R u46 Z2332 46) 62),Z3898,Z948⟩⟩,⟨⟨Z161,(R u92 Z1431 92),(R (R Z3235 u61 61) u64 64),(R Z3995 u56 56)⟩,⟨(R (R Z490 u66 66) u73 73),(R u128 Z1647 128),Z3500,Z4074⟩,⟨Z771,(R u46 Z2124 46),Z3724,Z771⟩,⟨Z1067,Z2408,Z3918,Z1067⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1472 u30 30) u61 61),Z3317,(R Z4014 u22 22)⟩,⟨(R (R Z569 u28 28) u44 44),Z1787,Z3551,Z4107⟩,⟨Z799,Z2205,Z3784,Z799⟩,⟨(R u7 Z1148 7),(R u121 (R u113 Z2532 113) 121),Z3938,(R u7 Z1148 7)⟩⟩,⟨⟨Z360,Z1553,Z3353,(R Z4034 u27 27)⟩,⟨(R u46 Z665 46),Z1865,Z3614,Z4127⟩,⟨(R u50 Z873 50),Z2262,Z3861,(R u50 Z873 50)⟩,⟨Z1226,Z2824,(R Z3956 u56 56),Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1245 57),Z2858,Z3962⟩,⟨(R u1 Z395 1),Z1563,Z3386,(R Z4040 u27 27)⟩,⟨(R Z700 u110 110),(R u101 Z1891 101),Z3632,Z4135⟩,⟨Z891,Z2267,Z3868,Z891⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1393 u89 89) u123 123),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3982 u27 27)⟩,⟨Z456,Z1603,Z3439,Z4060⟩,⟨(R u71 Z742 71),Z2011,Z3690,(R Z4164 u56 56)⟩,⟨Z982,(R u62 (R u46 Z2345 46) 62),Z3903,Z982⟩⟩,⟨⟨(R Z189 u66 66),(R u92 Z1436 92),(R u128 Z3297 128),(R Z4001 u22 22)⟩,⟨(R Z519 u27 27),(R u37 (R u1 Z1672 1) 37),Z3509,Z4082⟩,⟨Z777,(R (R Z2165 u105 105) u110 110),Z3753,Z777⟩,⟨(R Z1125 u118 118),Z2432,Z3923,(R Z1125 u118 118)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1497 u125 125),Z3324,Z4020⟩,⟨Z594,(R Z1817 u97 97),Z3568,Z4114⟩,⟨(R u1 Z814 1),(R (R Z2220 u105 105) u123 123),Z3821,(R u1 Z814 1)⟩,⟨Z1187,(R (R Z2615 u49 49) u52 52),(R Z3943 u27 27),Z1187⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R u57 Z2922 57),Z3966⟩,⟨(R u1 Z405 1),(R Z1579 u27 27),Z3412,(R Z4045 u27 27)⟩,⟨(R Z704 u110 110),(R u101 Z1901 101),Z3652,Z4140⟩,⟨(R (R Z913 u66 66) u114 114),Z2276,Z3882,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u92 Z1424 92),(R u128 (R u92 Z3097 92) 128),Z3987⟩,⟨Z462,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3449,Z4065⟩,⟨Z758,Z2054,Z3713,Z758⟩,⟨(R (R Z996 u28 28) u52 52),Z2385,Z3907,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u92 Z1444 92),(R u128 Z3307 128),(R Z4006 u22 22)⟩,⟨(R Z541 u73 73),(R u50 Z1728 50),Z3524,Z4093⟩,⟨Z785,Z2170,Z3761,Z785⟩,⟨(R u7 Z1132 7),(R (R Z2460 u44 44) u64 64),Z3929,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z337 7),Z1531,Z3328,Z4025⟩,⟨Z628,(R (R Z1843 u44 44) u52 52),Z3591,Z4118⟩,⟨(R u65 Z843 65),Z2252,Z3830,(R u65 Z843 65)⟩,⟨Z1210,Z2679,Z3948,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1312 u28 28) u58 58),(R u57 Z3001 57),Z3972⟩,⟨Z444,Z1588,Z3424,Z4050⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1962 7) 37),Z3660,Z4148⟩,⟨Z924,(R u37 Z2291 37),Z3895,Z924⟩⟩,⟨⟨Z158,(R u92 Z1428 92),(R (R Z3232 u61 61) u64 64),Z3991⟩,⟨Z482,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3471,Z4070⟩,⟨Z768,(R u57 Z2080 57),Z3719,Z768⟩,⟨Z1051,Z2394,Z3911,Z1051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1469 u30 30) u61 61),(R u128 (R Z3312 u126 126) 128),(R Z4010 u22 22)⟩,⟨Z557,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3547,Z4103⟩,⟨Z796,(R Z2193 u44 44),Z3780,Z796⟩,⟨(R u7 Z1143 7),(R Z2483 u110 110),Z3933,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1540,Z3337,(R Z4030 u56 56)⟩,⟨(R (R Z651 u69 69) u73 73),Z1851,Z3611,(R Z4124 u56 56)⟩,⟨Z864,Z2258,Z3858,Z864⟩,⟨Z1222,(R Z2697 u114 114),Z3952,Z1222⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z1326 92),(R u57 Z3013 57),Z3977⟩,⟨Z452,Z1592,Z3432,Z4055⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1988 71) 101),Z3666,(R Z4158 u56 56)⟩,⟨Z952,(R u62 (R u46 Z2335 46) 62),Z3899,Z952⟩⟩,⟨⟨Z162,(R u92 Z1432 92),(R u128 Z3247 128),Z3996⟩,⟨Z493,(R u128 (R u92 Z1650 92) 128),Z3501,(R Z4075 u56 56)⟩,⟨Z772,Z2126,Z3745,Z772⟩,⟨(R Z1075 u69 69),Z2409,Z3919,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z322 71),Z1487,Z3318,(R Z4016 u22 22)⟩,⟨(R (R Z570 u28 28) u44 44),Z1791,Z3555,Z4109⟩,⟨Z800,Z2214,Z3787,Z800⟩,⟨(R u7 Z1149 7),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3939,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1555,Z3372,(R Z4035 u27 27)⟩,⟨(R Z673 u30 30),Z1869,Z3615,Z4130⟩,⟨Z878,Z2263,Z3862,Z878⟩,⟨Z1227,(R (R Z2829 u53 53) u56 56),Z3957,Z1227⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287748 ok2287748)
