import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2076739 : Store4 := (node (node (node (node (node (lf 286739) (lf 32438747504683) (lf 14564352151) (lf 3457315)) (node (lf 1812127763) (lf 106114751783081) (lf 1585318752055656480) (lf 3440993)) (node (lf 10404224882845128286226) (lf 9224227824150620029082) (lf 202317388120112) (lf 139650191573046)) (node (lf 88521223381137) (lf 141300197744801) (lf 14093884496544902529086) (lf 88521223381137))) (node (node (lf 13221568645) (lf 97318390292621) (lf 14564368537) (lf 3473717)) (node (lf 46730922074117) (lf 12282388627) (lf 1071984270166999206) (lf 3252619)) (node (lf 121506572230797) (lf 35738356244535) (lf 137454121795762) (lf 121506572230797)) (node (lf 15235113123) (lf 1884359) (lf 3195139) (lf 15235113123))) (node (node (lf 92919001325701) (lf 4228243499) (lf 68725718605909) (lf 3440961)) (node (lf 30238650343447) (lf 105015642841255) (lf 16040960235) (lf 3539327)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 8389615675) (lf 6375596059)) (node (lf 30239724199971) (lf 15906513101) (lf 3244301) (lf 30239724199971))) (node (node (lf 1302673) (lf 8781505959783715651750) (lf 121510330736797) (lf 3244363)) (node (lf 101715094462613) (lf 12953526425) (lf 8523735147) (lf 138548935098396)) (node (lf 35736342749209) (lf 140200551833759) (lf 1711436586065690716) (lf 35736342749209)) (node (lf 10920940892388331929608) (lf 1744981) (lf 3408153) (lf 10920940892388331929608)))) (node (node (node (lf 1335443) (lf 10994736874783114616866) (lf 122060287918230) (lf 3408169)) (node (lf 10403111059) (lf 106114751733905) (lf 193520221224992) (lf 3391851)) (node (lf 102814874558611) (lf 106115557187757) (lf 1007699) (lf 1572928)) (node (lf 864779649745649816) (lf 9445602264933595545760) (lf 141304358887615) (lf 864779649745649816))) (node (node (lf 13221798021) (lf 130304812884133) (lf 6376087579) (lf 3408183)) (node (lf 5704425477) (lf 20669939732) (lf 1908841) (lf 3219847)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 1684415537855905846) (lf 8117288054694580748428)) (node (lf 3020202019) (lf 876635) (lf 3285391) (lf 3020202019))) (node (node (lf 24740957921293) (lf 7449600047) (lf 6241820701) (lf 3547567)) (node (lf 100615985504407) (lf 855785096552530070) (lf 1941613) (lf 116558433779736)) (node (lf 10805829783) (lf 140200686117051) (lf 8255266875) (lf 10805829783)) (node (lf 100616656707747) (lf 15906611405) (lf 3244303) (lf 100616656707747))) (node (node (lf 1187857) (lf 3288719401) (lf 995415378645057692) (lf 3391829)) (node (lf 119307280507017) (lf 34638576050203) (lf 13503584176538450182190) (lf 116559507521576)) (node (lf 2214830105) (lf 9371810785588483047582) (lf 1711436586065690716) (lf 2214830105)) (node (lf 97318121824393) (lf 12544200349672429731860) (lf 3522841) (lf 97318121824393)))) (node (node (node (lf 4630585349) (lf 102815948431523) (lf 1777753) (lf 3195179)) (node (lf 15944596496403) (lf 450611) (lf 15504007331) (lf 3408241)) (node (lf 981886983952621714) (lf 139100906021037) (lf 679987) (lf 126458065109076)) (node (lf 1335331) (lf 1613893) (lf 1153061709118423230) (lf 1335331))) (node (node (lf 1140924421) (lf 8707709976289488486540) (lf 16846135515) (lf 3359035)) (node (lf 117108525670547) (lf 1499191) (lf 860201) (lf 3441021)) (node (lf 8117414157133615890572) (lf 69823350956063) (lf 17181769944) (lf 8117414157133615890572)) (node (lf 10773096719422698307588) (lf 1925339) (lf 3350935) (lf 10773096719422698307588))) (node (node (lf 95117487743109) (lf 12819243183) (lf 68725718556749) (lf 3260743)) (node (lf 12282224791) (lf 106115288719529) (lf 8389501005) (lf 139648178307096)) (node (lf 12819095707) (lf 140200686117039) (lf 16980599003) (lf 12819095707)) (node (lf 127005338427555) (lf 1728595) (lf 3490065) (lf 127005338427555))) (node (node (lf 10805715085) (lf 35737416605713) (lf 8523603999) (lf 3277149)) (node (lf 7969822190145161576596) (lf 11585104751532957843482) (lf 131407344877742) (lf 100067101294636)) (node (lf 35736342700049) (lf 175926223028256) (lf 1153060609606910140) (lf 35736342700049)) (node (lf 128105521225897) (lf 121510599237781) (lf 3326235) (lf 128105521225897)))) (node (node (node (lf 78582687194285503361908741) (lf 1053937981860438178) (lf 729113) (lf 3457327)) (node (lf 5704425491) (lf 3959873587) (lf 128108608643239) (lf 3506545)) (node (lf 88521223397525) (lf 139101174472861) (lf 2056371) (lf 2064508)) (node (lf 87650737709102135901454371) (lf 14228750533) (lf 17249067201) (lf 87650737709102135901454371))) (node (node (lf 2751602697) (lf 3288719403) (lf 1810525) (lf 3309887)) (node (lf 117108525670533) (lf 65424633159703) (lf 7449976939) (lf 3359103)) (node (lf 4228128799) (lf 69823216705583) (lf 2056315) (lf 4228128799)) (node (lf 1368103) (lf 7315497029) (lf 3490053) (lf 1368103))) (node (node (lf 112711552966797) (lf 16040452267) (lf 139103053766869) (lf 3457353)) (node (lf 10330573015638421454868) (lf 12416639145) (lf 139104127639725) (lf 105563585773596)) (node (lf 14966841503) (lf 140200551866551) (lf 17114816699) (lf 14966841503)) (node (lf 1384489) (lf 14698586323) (lf 3227927) (lf 1384489))) (node (node (lf 7674638256168252833928) (lf 3288670225) (lf 139652943790238) (lf 3318163)) (node (lf 1269787) (lf 105015911211163) (lf 202317522370664) (lf 102266795671606)) (node (lf 87045020344130017658339344) (lf 106115691421881) (lf 2089087) (lf 87045020344130017658339344)) (node (lf 8560118005452542083208) (lf 990909030104334484) (lf 3178785) (lf 8560118005452542083208))))) (node (node (node (node (lf 141839281831940) (lf 32438613270563) (lf 14967054487) (lf 3178789)) (node (lf 10134659219) (lf 106114751766697) (lf 1585318752055656480) (lf 3490145)) (node (lf 10404368998033204142098) (lf 9224227824150619963546) (lf 1007735) (lf 1523770)) (node (lf 106113677893785) (lf 141300197630113) (lf 14093884496544902398014) (lf 106113677893785))) (node (node (lf 13221601413) (lf 130303739125925) (lf 1794139) (lf 3506485)) (node (lf 5704458261) (lf 12550824099) (lf 1044962122311188646) (lf 3277175)) (node (lf 88521223348365) (lf 35738356244527) (lf 8523800679) (lf 88521223348365)) (node (lf 8338730055520019054755) (lf 1477237858288320580) (lf 3227907) (lf 8338730055520019054755))) (node (node (lf 92919001391241) (lf 7449468971) (lf 68725718605853) (lf 3473729)) (node (lf 1252017190694215698) (lf 100617327796375) (lf 15906726115) (lf 85772107743256)) (node (lf 4228112407) (lf 106115691405495) (lf 8523833451) (lf 4228112407)) (node (lf 56628540137507) (lf 14832738501) (lf 3326221) (lf 56628540137507))) (node (node (lf 1433745) (lf 1450033) (lf 139103053717661) (lf 3260747)) (node (lf 119307280507029) (lf 12416524441) (lf 7449960495) (lf 94569274638376)) (node (lf 2214846489) (lf 9371810785588751548590) (lf 208915598884972) (lf 2214846489)) (node (lf 10920940892388331913224) (lf 51132995624981) (lf 3424537) (lf 10920940892388331913224)))) (node (node (node (lf 10872832132) (lf 96218878664867) (lf 118761350283414) (lf 3424553)) (node (lf 12013756563) (lf 864788446912544912) (lf 7181492323) (lf 3285391)) (node (lf 120409073885339) (lf 106115557187741) (lf 1007667) (lf 138551351017536)) (node (lf 864779649745649808) (lf 9445602264933595480224) (lf 141304358756543) (lf 864779649745649808))) (node (node (lf 7231862348606289805445) (lf 130303739076749) (lf 104576584825608357357961242) (lf 3424567)) (node (lf 83418980732527781374738436) (lf 169328146415636) (lf 860263) (lf 3375485)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 17248887001) (lf 8117414157133615939732)) (node (lf 3020234789) (lf 181426532859980) (lf 3293443) (lf 3020234789))) (node (node (lf 24740957888517) (lf 91277957943850287122169894) (lf 8389369933) (lf 3227973)) (node (lf 10671562903) (lf 828762948696850582) (lf 8389501035) (lf 1245208)) (node (lf 12819112095) (lf 106115691372719) (lf 8255135803) (lf 12819112095)) (node (lf 127004935774371) (lf 14832738445) (lf 3260687) (lf 127004935774371))) (node (node (lf 2214731785) (lf 4362477615) (lf 1135028616763637916) (lf 3424597)) (node (lf 88520954912905) (lf 11584834533905444192282) (lf 140203773485287) (lf 1376296)) (node (lf 35736342732817) (lf 1581121) (lf 208915598770268) (lf 35736342732817)) (node (lf 128104984289447) (lf 12544182333624451366932) (lf 3195163) (lf 128104984289447)))) (node (node (node (lf 2483134469) (lf 129205167038635) (lf 729173) (lf 3309867)) (node (lf 1677893651) (lf 483379) (lf 15772442787) (lf 3441009)) (node (lf 1286173) (lf 139100906021021) (lf 13651140118577370775602) (lf 138552693194836)) (node (lf 2617548835) (lf 5704884293) (lf 1153061708313116862) (lf 2617548835))) (node (node (lf 1677795333) (lf 8707709974640019669132) (lf 14832853147) (lf 3391803)) (node (lf 86321931657349) (lf 34638307581975) (lf 15638257833) (lf 3473789)) (node (lf 1302559) (lf 34638576148527) (lf 17181769912) (lf 1302559)) (node (lf 95119098552483) (lf 15705260236) (lf 3416479) (lf 95119098552483))) (node (node (lf 95118293082253) (lf 16040468655) (lf 68725718556701) (lf 3342663)) (node (lf 819742003801809042) (lf 106115288719513) (lf 8389500973) (lf 92369446043676)) (node (lf 14966579355) (lf 140200686117023) (lf 16980598971) (lf 14966579355)) (node (lf 127005875298467) (lf 6107603027) (lf 3178773) (lf 127005875298467))) (node (node (lf 10805715081) (lf 4362477613) (lf 1576329145188302878) (lf 3211615)) (node (lf 7969822186296669536392) (lf 11585104749883086422042) (lf 139654017663150) (lf 116559775957036)) (node (lf 2214797329) (lf 1441187619047604256) (lf 1153060609606779068) (lf 2214797329)) (node (lf 128105521160329) (lf 990910679573217476) (lf 3391773) (lf 128105521160329)))) (node (node (node (lf 9463472261) (lf 1417261) (lf 1777877) (lf 3375413)) (node (lf 1946361877) (lf 3959840803) (lf 131407277777095) (lf 3539313)) (node (lf 88521223397517) (lf 139100905906333) (lf 1859795) (lf 2080894)) (node (lf 11208532131) (lf 13691822212) (lf 17249050817) (lf 11208532131))) (node (node (lf 2751668233) (lf 4228259887) (lf 6241869909) (lf 3350935)) (node (lf 954846693886673028) (lf 11437512784544503578662) (lf 7315742763) (lf 3383707)) (node (lf 6375612447) (lf 69823216705567) (lf 8523849851) (lf 6375612447)) (node (lf 30239321546787) (lf 7315628109) (lf 3514795) (lf 30239321546787))) (node (node (lf 253969) (lf 12819226791) (lf 121510733455517) (lf 3490121)) (node (lf 10330573011789929414664) (lf 12416639129) (lf 139104127393965) (lf 116558702215196)) (node (lf 1318945) (lf 140200551866543) (lf 16846250171) (lf 1318945)) (node (lf 26940786663461) (lf 14295916691) (lf 3277079) (lf 26940786663461))) (node (node (lf 1204243) (lf 4362477585) (lf 6376104025) (lf 3342687)) (node (lf 32437673631771) (lf 138001528610971) (lf 1657385143260479536) (lf 116560447045686)) (node (lf 88521357631641) (lf 106115691421873) (lf 69826975227999) (lf 88521357631641)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3211553) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204357) (lf 58826892337187) (lf 14564253847) (lf 3227941)) (node (lf 10403094675) (lf 97318390276241) (lf 193520355475488) (lf 3514795)) (node (lf 10404369013426501148690) (lf 9224218816401005428890) (lf 974931) (lf 138550948364346)) (node (lf 106113677893777) (lf 7121298999747529801888) (lf 14093884496544365527102) (lf 106113677893777))) (node (node (lf 11074183301) (lf 130303739125901) (lf 6376104027) (lf 3522869)) (node (lf 1946329093) (lf 12550824083) (lf 1071984270166769830) (lf 3449251)) (node (lf 121506840682637) (lf 35738356244511) (lf 8523800631) (lf 121506840682637)) (node (lf 1351717) (lf 1477237858288320520) (lf 3252619) (lf 1351717))) (node (node (lf 83572548509828) (lf 4228243495) (lf 6241820749) (lf 3506497)) (node (lf 1252030385236402194) (lf 105015642742935) (lf 15906726059) (lf 100065759117336)) (node (lf 6375596055) (lf 106115691405487) (lf 8523833435) (lf 6375596055)) (node (lf 56628540203047) (lf 15906480325) (lf 3162383) (lf 56628540203047))) (node (node (lf 1433759) (lf 35737416622125) (lf 139103053652125) (lf 3342667)) (node (lf 88520954929289) (lf 864792845495894168) (lf 8523735143) (lf 100066832859176)) (node (lf 4362346527) (lf 9371810785588751548574) (lf 208915598884956) (lf 4362346527)) (node (lf 92919941079177) (lf 51132995510293) (lf 3473689) (lf 92919941079177)))) (node (node (node (lf 1089541) (lf 102816082665643) (lf 122060287819926) (lf 3457321)) (node (lf 7748434236364146507923) (lf 864788446912512144) (lf 6913024035) (lf 3309935)) (node (lf 120409073868947) (lf 139101174472891) (lf 811091) (lf 139650862661696)) (node (lf 864779649745617040) (lf 9445602264933327044768) (lf 1153061709118554334) (lf 864779649745617040))) (node (node (lf 1122313) (lf 130304812884109) (lf 14967087323) (lf 3473719)) (node (lf 86321931657363) (lf 169328146415636) (lf 7047274537) (lf 3391869)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 17248886969) (lf 8117414157133615939724)) (node (lf 2751766533) (lf 1794253) (lf 3318163) (lf 2751766533))) (node (node (lf 42334217805837) (lf 11879702699) (lf 6241755165) (lf 3211591)) (node (lf 12282175639) (lf 855785096552431766) (lf 7315742765) (lf 126454038577176)) (node (lf 14966595743) (lf 106115691372703) (lf 17114833147) (lf 14966595743)) (node (lf 100617059377319) (lf 15906480269) (lf 3326223) (lf 100617059377319))) (node (node (lf 3288473609) (lf 35737416605737) (lf 1826911) (lf 3490133)) (node (lf 101715094446217) (lf 11585104751532957909034) (lf 131407411994799) (lf 126455112319016)) (node (lf 2214830097) (lf 35738356162593) (lf 139105067180221) (lf 2214830097)) (node (lf 128104447402121) (lf 12544200349672429617172) (lf 3244315) (lf 128104447402121)))) (node (node (node (lf 2483200005) (lf 102816082649251) (lf 5973385241) (lf 3457325)) (node (lf 46730922074131) (lf 417827) (lf 128658297348258) (lf 3457393)) (node (lf 10478164982626875818004) (lf 106115557073053) (lf 2056419) (lf 139652204838996)) (node (lf 2885984291) (lf 5704818693) (lf 17249067261) (lf 2885984291))) (node (node (lf 22541666230281) (lf 8707709976289488437388) (lf 14967070875) (lf 3244351)) (node (lf 117108525703317) (lf 65425170161703) (lf 15638249640) (lf 3506557)) (node (lf 2214846491) (lf 34638576148511) (lf 17181638840) (lf 2214846491)) (node (lf 95119098552453) (lf 1679437) (lf 3449251) (lf 95119098552453))) (node (node (lf 112711552868493) (lf 11745452199) (lf 68725718491165) (lf 3408201)) (node (lf 1253401) (lf 12953526455) (lf 7315497005) (lf 94568469331996)) (node (lf 12819095703) (lf 105015911309487) (lf 17114816747) (lf 12819095703)) (node (lf 1035927981531660455) (lf 5704933395) (lf 3227925) (lf 1035927981531660455))) (node (node (lf 11879456905) (lf 35737416572945) (lf 17114587355) (lf 3244383)) (node (lf 7969822190145161576584) (lf 105015911276715) (lf 139654017630382) (lf 1409068)) (node (lf 4362346521) (lf 1441187619047604256) (lf 1139548160517701820) (lf 4362346521)) (node (lf 6789194545579406164104) (lf 990910679573217428) (lf 3490077) (lf 6789194545579406164104)))) (node (node (node (lf 10000343173) (lf 11068532859376786292772) (lf 14564368537) (lf 3391797)) (node (lf 46731190542357) (lf 12550856883) (lf 128108608413863) (lf 3359091)) (node (lf 121506840682651) (lf 1135011022429847708) (lf 1859763) (lf 139654889193596)) (node (lf 15235063971) (lf 1630279) (lf 141304291885248) (lf 15235063971))) (node (node (lf 84122371432581) (lf 7449485359) (lf 8389369947) (lf 3375425)) (node (lf 1237015) (lf 11437512784544503578646) (lf 7449960491) (lf 3408255)) (node (lf 2080595991) (lf 69823216672815) (lf 8389615723) (lf 2080595991)) (node (lf 30239724216359) (lf 7315496973) (lf 3547567) (lf 30239724216359))) (node (node (lf 385055) (lf 16040452263) (lf 139103053766813) (lf 3539273)) (node (lf 10330573015638421454856) (lf 106115288604825) (lf 130307833036972) (lf 1277980)) (node (lf 35736342749213) (lf 140200551866527) (lf 16846119099) (lf 35736342749213)) (node (lf 10920940892388331929636) (lf 1794259) (lf 3293463) (lf 10920940892388331929636))) (node (node (lf 1543675923) (lf 97318524526761) (lf 6376103969) (lf 3375457)) (node (lf 32437539397651) (lf 7010609527555859234970) (lf 202317522370608) (lf 1490998)) (node (lf 106113677910173) (lf 141300197744825) (lf 69826438225983) (lf 106113677910173)) (node (lf 8560118009301034107016) (lf 14967054547) (lf 3277089) (lf 8560118009301034107016))))) (node (node (node (node (lf 1335429) (lf 58827831877675) (lf 122060287918278) (lf 3211559)) (node (lf 12013707411) (lf 106114751766673) (lf 193520355442720) (lf 3539297)) (node (lf 102815008792731) (lf 9224227823600260169882) (lf 974899) (lf 116561118134336)) (node (lf 106113677861009) (lf 9445602264933595545776) (lf 14093884494345342271550) (lf 106113677861009))) (node (node (lf 13221666949) (lf 130304812916909) (lf 6241869851) (lf 3359031)) (node (lf 5704491029) (lf 20669939748) (lf 1071983720075411622) (lf 3187075)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 7986798647) (lf 6936696433977169445004)) (node (lf 2751766563) (lf 1477237858288304136) (lf 3260675) (lf 2751766563))) (node (node (lf 92368641532036) (lf 7449468967) (lf 8389369941) (lf 3522881)) (node (lf 10268893331) (lf 855785096552530086) (lf 9224444023324234498218) (lf 105563317338136)) (node (lf 10805829787) (lf 106115691405471) (lf 8523833403) (lf 10805829787)) (node (lf 10847144907794660253730) (lf 13758931085) (lf 3211535) (lf 10847144907794660253730))) (node (node (lf 11678236816) (lf 35737416622121) (lf 1135028616763703500) (lf 3375445)) (node (lf 101715631349911) (lf 1531963) (lf 8523735087) (lf 105564391079976)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 1711436586065690716) (lf 35736342732825)) (node (lf 101716705222823) (lf 12544200349672429731908) (lf 3490073) (lf 101716705222823)))) (node (node (node (lf 2483101701) (lf 129204361732267) (lf 122059885166742) (lf 3522857)) (node (lf 1220629) (lf 1466419) (lf 15772475619) (lf 3375473)) (node (lf 981871590655615122) (lf 103916399599773) (lf 811059) (lf 1736788)) (node (lf 864779649611399312) (lf 9445602263833815416992) (lf 1153061709118554302) (lf 864779649611399312))) (node (node (lf 13745036271621) (lf 6936768500368374268044) (lf 14832853203) (lf 3522871)) (node (lf 117108257235091) (lf 20669825044) (lf 7047274537) (lf 3416479)) (node (lf 8117414155484147122316) (lf 69823350956079) (lf 17248755897) (lf 8117414155484147122316)) (node (lf 3020201989) (lf 1925325) (lf 3326211) (lf 3020201989))) (node (node (lf 9887797121271134789636) (lf 11879702695) (lf 8389369885) (lf 3227975)) (node (lf 12282159251) (lf 855784546461073558) (lf 68726792478765) (lf 138548666662936)) (node (lf 10671579287) (lf 140200686117047) (lf 16980599019) (lf 10671579287)) (node (lf 127005875314855) (lf 1712332) (lf 3457297) (lf 127005875314855))) (node (node (lf 10035244966473436856328) (lf 3288703017) (lf 8523604059) (lf 3359067)) (node (lf 7969714099905612644488) (lf 11585104751532957909018) (lf 139654017663206) (lf 138549740404776)) (node (lf 4362346525) (lf 175926223028272) (lf 1153060609606910172) (lf 4362346525)) (node (lf 128104447385737) (lf 121510330785941) (lf 3277083) (lf 128104447385737)))) (node (node (node (lf 4630814725) (lf 129205167022243) (lf 5973385241) (lf 3522861)) (node (lf 1946329107) (lf 417811) (lf 1892455) (lf 3482023)) (node (lf 10478164982626875768844) (lf 139101174472877) (lf 2056403) (lf 1884262)) (node (lf 6644080675) (lf 1459212463857246212) (lf 141304359002305) (lf 6644080675))) (node (node (lf 1677860873) (lf 1433647) (lf 9224371956933029675162) (lf 3277119)) (node (lf 117108257235077) (lf 65425170161687) (lf 1925227) (lf 3539325)) (node (lf 2214846487) (lf 69823216705591) (lf 15571026104) (lf 2214846487)) (node (lf 92370051022980) (lf 6241755205) (lf 3482023) (lf 92370051022980))) (node (node (lf 95118293049477) (lf 12819226795) (lf 105181121517887267174711324) (lf 3424585)) (node (lf 48929945346069) (lf 101717107875993) (lf 68726792233005) (lf 100066027552796)) (node (lf 14966579351) (lf 105015911309471) (lf 17114816731) (lf 14966579351)) (node (lf 1035927981531652258) (lf 1745107) (lf 3211543) (lf 1035927981531652258))) (node (node (lf 11879587985) (lf 4362477609) (lf 17114587295) (lf 3277151)) (node (lf 7969822190145161560200) (lf 105015911276699) (lf 7449976937) (lf 138550008840236)) (node (lf 4362346513) (lf 175926222913568) (lf 1153060608667254972) (lf 4362346513)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 3522845) (lf 8560118009301034123428)))) (node (node (node (lf 11074084997) (lf 11068532859376786243596) (lf 1777817) (lf 3424565)) (node (lf 1677893637) (lf 12282388643) (lf 127008828350631) (lf 3228023)) (node (lf 121506572230805) (lf 1564735) (lf 1728691) (lf 121506572230805)) (node (lf 11476983971) (lf 21878325319) (lf 3162371) (lf 11476983971))) (node (node (lf 92918464454789) (lf 3154468903) (lf 6241869853) (lf 3408193)) (node (lf 30238247673875) (lf 11437512780695877238806) (lf 109412288176133265261609002) (lf 3441023)) (node (lf 4228112411) (lf 69823216672799) (lf 8389615707) (lf 4228112411)) (node (lf 56628540153895) (lf 14832771277) (lf 3383707) (lf 56628540153895))) (node (node (lf 148437157003280) (lf 16040583343) (lf 139103053717709) (lf 3195211)) (node (lf 10330573015638421438472) (lf 12953526441) (lf 1957999) (lf 126454307012636)) (node (lf 2214846493) (lf 140200551833775) (lf 2072701) (lf 2214846493)) (node (lf 10920940888539839889416) (lf 1728659) (lf 3375385) (lf 10920940888539839889416))) (node (node (lf 1812111379) (lf 106114751783085) (lf 193520355475544) (lf 3408225)) (node (lf 50031738724379) (lf 9224227824150620029098) (lf 202317522337840) (lf 138550679928886)) (node (lf 106113677910169) (lf 141300197744817) (lf 14093884496544902529118) (lf 106113677910169)) (node (lf 1400875) (lf 14564352199) (lf 3359011) (lf 1400875))))))
set_option maxRecDepth 524288 in
private def p2076739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x662dc8018800716ac00145a78b4e000a2d7c5af000521fe2c484c109e51e8e16b87a2902b12c440a47c3853a1f0a43ec29d05911fbe26c87ee8beb0a742fa47c785321f1a3c1c2d10f051d1e12a874690f720dc2b243038606017a2c3c0030b0e175a42dc45310b521e614b8295035a16922d0c5a1000521de27c850109c209e43b9478781da01e2353c4df04c118c635d86308c0701dc3c340e7858e039c167459f800606c42cf86a70c0521d610882fe8b47156c17f43658206000c2d185ec86c70d94032836290e7034416448718a321642218c431085a1642416c82d05510f2e1e483cb046121be3a182ae90db0334206486b853a0c3c4334869853a219e2ad821305fd17e62ad84c10b1d171602f81790b8a1a9c2fc485b814e216a432c4df09fd172e29d856486071a2c2e542fd8606146417e47e785221f9a3d1c2c9058e03243d14863819a03c2430c1cd058d096629d825886970d341a5806690bf06ac375477f85221d221b0c2890efd0d7e1af836100cd217628385051089216e12c82a88c3f02f420442598c3e09642b24859817a11b420448578366084411748558422068a156c2930559214e29d858290a3014c0c081308c971a84325484f817e036a426c4910a411f7e28b85730ae210bc3ef478985a21e22425c40b081a21261ee8478908f0a0c1c348458552210e32983e88ccb113c2b243ab8cca0eaa420c41501461a7241fc59d0a6920f606e87f106ed1a7606f869d05511e1616582c904b61e1241dc8390f921592245c48b091a1c9a41cc44707d120de28483e8906b0a441534833818202fc396483185220aaa417c2ab105b14441f447818fc218363c0860c9057158c414c7610a01209e143827f00cd200620c84888bd3106440045e38d4a178a2dec5bd0bd1171e2e3805e8c4f1c8c32a45bf8c4e16fc31e8370904b0b8439b482385c61cda410c08f0e81207e21083f4903b190431587e69037016411945b78b6e183240cc1cf058d182e352860a8ed71dac24447318e62195a40bc0cf0595198633083aa902b05d413b803b03c6037c30686970bc9204e066840a90230b64164480f8146053e20a817501b10226044814e901b0b8c405c41f0a6d202606682c8900f0b84402c41f0a6920060b488009007105c400c03b01bd1ffe0b783768ffb0c5c2cd85768ff7153438d47f985ae0b223fbc0a307d5039607281f48cc7072416345a9875616a433147f580b208d23f9c1bd06660aea0a7c14f0221179e34285e68fe31cc42f147ef8622084c11947ed85261d223f5c4b107491fa606682ca8fcf149c0df82ba8f57150419b85250f56158a39dc5410642158c39d836e8ea3142c28387508fcb1cd41b744af837e12bc0ef47e382ea1dbc2b147e181460aba3efc3c9098a0eca3eec433021d1f6e0c3828905ba0e3231bc05f0682172c34586368fb301dc03345d3800602ac2cf86a70ba51f5e0ad83708fab0cb41b7474b8e9618c23e9c7330d551f4603b825300cd1f3e14982a68b0f1aa42d044358a76158a12cc6a50d61063e26084f304be096417f4189831201840c7415382a610d423c45858b0e140c2c247cd8a8e0bb23e5c5070a16160a12ec25d04a607ea3e4c6b10cd71a9433547c78a4a0cdc15e47c58a1615923e1c5f500ce041c1ab83008beb08342fa47c185c21e3a3dfc4e509f1197e32f83aa8beb0d5417f45bb8b7617d23dec35b06ba019a3ddc5bf0c620bba3dcc21106091ede05a84630f6b0f5c1fa471d8aa6156438e478b868a1e2a3cdc301060a052c3cd47b384fa019a3d8c3130ae51ebe1ac82c88f5b15342b944278852109c24247ab8b061d7435547a986a20d4c03347a7888e12223d2c59b0a651e8e0e680668f431654298479f8ca60ab23cec2a50546002a3cdc25700cd17ce35785f28c3b0ddc3bd82ae8b6718742d987648f330f141e1856e8f2f15342b746518d1619423cac5410ac91e4e216856e8f23072414f82ca8f1f166c29a478d869e163a3c5c34700cd1e260e6834b05991e1e12887858296019a3c1c281039a07ea3c0c5b70c4117de2de85f68c2b1a5c30a477f8502019a2eec3d907e916b62d685dc8efb113c08b45eb8bae1aa42f5477b8e4618fa308c6a90c211d463a8836e8ef315fc3bbc75d0cf91dd620d85348ee7017c1d585c70d52197a235c3b108d51dc623185728edf1cec1bb476d89061dae32286838d0a1a0a3b4c4210a6d1d9e24186ad8d5a1abc33f47658c7e0dda3b1c3d708151d8639c86908d1f1d7434747518b021ae63a886b88c5f16f4317475f889205bc241475d8d761ae23adc5530a411d660a7808901a51d5e0b383768eab1afc315c6a50c551d4e1ec85208ea31aec31e474f855218962de86248e9b0f5c203469d8c3a1abc2f045138a26159434e874b8d761aaa329c66d0c45173632985b180be16c42e6474983560a9a3a3c19f03ad1d160ba83708e8716d4358466d8b7619b23a0c29305511cfe39d83708e7b159439dc63f0e731abc3564737884214d239ac63d0e671aec31347318d4a1902397c117022a012c07e80fb0e5b000c02f85a10d52171a2d2c0030b4716942d1472b85220aa2323c5bd0c8d1ca622c845f076519a635786688e4f000c1d585a30d4219822dac5b50c3d1c962a085628e471abc30e472188ba11941d9444d889a122238fc27306dd) (q (ReplayFast.packedGroup 6 0x147c2c582c892d3212c4b4849d05960b34150829f07020d2c005803d01e925b62b086ad08fd25ae2c5840890e321c41644969883e0b5449685990742212a4b3c40b080e055c347c08301a516162c2868f12a9212e206840b1096147c0ac887292cb009c1d6839a92c310142514915865e139c13589150b09150e2a1896092c70f5c1f949618a8a1dca4afc48f0a41257605b83f7004203ca4adc76b06e12566259853292af16342c7846d063e24c24aac4b109fd254e0b780a706ee1dec15449518aa211642b9494f882612224a6c66907d1252e16d8804891b1404246869a8d030614144838e8c1f1c8c451448d8c1e12322f2c277065a20743ea457d82ea09dc01d84b101be17942f185d10c821a0427f83750afa121a4a4c16901b1251e2ca858e8eab1d5445d494584ee12324a1c501126f24dc1bb45678ace1d8427e49418df2150437f493f865624f60b283708ca7105414880a31072194c154484182ea210249dc3731273140449bc5d10c8524be1b8877b11cd21fe20d874c801f027c30e8377001e21fa12ac255125d24d6499800b10eb0a8c43a4933854a0424180493186ea0fae1f58644925f067c10c492d85aa14d2495c291065a0af2485c1ad121524a624b84b4924f179c34180d910b2120a3e1c0270735197e32f83c30f85249614f82a10015248e3b7856a9243178c340491f8ac624763b084f89237158c3a182a69233104c1f688e107261dca48bc7430f2917c6177808105da0bbc25d81030be20eaa48ac68f09fd1de63bc847e87cf105422383e70ac11d5e13b8756922710540b987a691d712c42b086b10d661ad430c85d10d061fac28084f908fe09a413c84e511d524462cc8532921f105441c4335866a0ccc02f43e78d6219ac1f642478d6219ac1f34135864a04d41b8423d848e08f40ee4135826a0bba09bc13701b51fce14c87f292070a640608902921b099c197836e9217171c0d385a0921309d40b88376920f0e144398826827b04f4177490584e61b8a0ddc2bb03760af2481c33505792406193889891ff00d40b880de82db05b424448fd82de0dc247dc43b09050fae3418486876f0fa41db83ea91f30584192837091ef099c191836e91eb05840a280d88b5705cc2d5442b87a610ec237842a8b0f161c06248f3827204ec2c145ab806a09e42d548df8a8e11c446f48f18a8e0ce4273858091df182437548ed81462342475c4710b9923a618c86d28c13182438c43e584ee05d41f2837691cf0a4c45148e58ba21882471c4e50a4615fa470c3d308760fa246fc33b0b05019603280610519237634784fa8c13182438748db8ef60a9a46cc31f09be163a465c2d511130e3c1c4834d104d182636588cb1112182413786f48c131b2c05188cb1112235424686090e460aba46bc6210b6e1232459c2d50a6522264598889062e1c22468c741064e234246ac1ab0de9234e2d9874091a31dec1b848b3919622ca462c8c50815232e051827711961c0a467c47101892336197833100bd232e3a087230c7e23260ba8376918f1304278489184ee05d444848c581a211e420348c3882a027422483e8918310ec22283aa917f1a0c24448bd87220e741d148bb8a4613942c044af81460aac31085b7007612bc05182ab0c4618842f385ff0b6e105445b803b0962200c0ef87eb02c606f42e648b988de11c43b948b7806a05cc06f448d807622da0ccc203091a066245bc4b103c522d604d85e89167166c38448b187aa0fa2457c4b10a0122b644b87ea9157111424448a98a4a06f427382bb0eaa1602453c88f0c7e1c8c3a448a581360aa2451c0a305512286148889f814622761548723113718fc3a2489984ee0dba398c731074d225e2e785e4912b17442804893897a184e0018613041117ae08185eb01850f96320864502ea0f92448c3750c8219141f2c5e30c321a0c20a803b0962200c1d383e50911223e136836e911b00ec3f5488b873a00ec20c87ea911315cc2bb854f0aa2136c1d941bb837a06ea443c31f110b11b42c8488384021cb20ddc1bb106522061ca83ec8c17182c34945cd8b9a0e7a43fc7f101bd219e29282ba902b0c3c029822e8f87145c1fa47b384d6132c3b946bb8b6219ea357c4eb091e131a354c2850f651a961a1830905a60e1441380c910f91a8e10885a307651a86152886707651a7e148865b05521c8c31444378aba10da34bc30905f20dfc1184225844a088c0154695852a0a5c2d24357820e0d5c17e468b853a0d64344c55905fd1a1601f807884ff0c2413f82870cf31e2c033810705f90436219855d021a19be15183048cbf145c1fb43f98a3e0fe232dc2910579196614882ba821b1574005810d054a0c12086c10d0015195e20c88148c9f0c3c3e1463b84be21fa2d7c63b0b5d17c631d85f08b8718ec2e140038cf2000a2d3c68b0b4d14a635085288c0b1a8430245d98d4217622eac6a10ba91926350864e8c671aa432f45a18d521682307c6490c1d185e32486168c331a9432b44bf8d5e12fa300c6af0c6516ae34285aa80331a1400c45ff8d0a196a125c697049516e634b85b880df1a5c03745d18d2e1a522e7c6970cb110ae35d842a83331aec0cc45298d3e14a22e4c6a30a5112fe34484be885719bc215424b8c32092a0ccc5ff033116e6300819880df173c03745ab8ba201ba02fc5c900bd) (ReplayFast.packedGroup 6 0x215246ec6a910ad1c3646e8a090e19237629d88dd04ee1c22504c8990c7a1d7438d8a078a7622ea501ca03140e09dc3774a078ad61adc3128a05854e0a4437e4a038e320dbc2b4863e823f0f5c20d811e940312c4375422b8422001c3dc830f0546016402983b30f161ef4249866f0ab60544327836904ae097c11584c693ff136c40ac4d90765197e2ad85208caf1bf438b85e50e11074612881d0895b1bac256871683a309fc1b4411f83a2084400387b9061e26fc32b83f308c2047c33783b28caf084418782a3000e0e6c1e283c3078e206c118819d0c0604b417d852083a3084400387b9061e21d435182fd0cbe118402c8107011e02d41f983c5103608c40d281b3104e1c2437586570d95067e0cd819f03a2205433c49fd8136059c30e47d58522236c3ea49fb8b2a15344fcc571079215ca4fbc0390749219e19b886691d31bbc22488e88f8b1c8c39c87c5055111ae1d7846a93eb029434a47b9861e042c2ae879d0f710fa605183e893e7025445849f184f209a445c49ef89ce122423f817311711a261a4868893db023c4d349eb8742103a4f4c2e101751eee02b823481f303e43dd49b38cd21ce44d949e78cd220ba337c55b0cdd27962ae85a382160c02262c4c50b45231618185db01891d4e38d832d0df90c1e14e83d70ec621fc46281530aba1d4c21683070342020a4f1c5b50c82277a4f0c44b0ad5277e13b88c893bb10f43b949c1835a069c2d24855854612440d988548e9b27041fa40d387ae1d344b38157137e0014069492b8a4a24aa4edc2d90ddd10de085843693b31fec4ebc4590add15f620c857c86e712cc1b9498184f62602257c291095d020e28d8082926b0c3c49a4679861619e2351c2a30d450dce16c8372808b0b440224199853606622a2c2d91335055616c815488571514215473785c21cda357c5550d5d26d62ad89b493ab0dbc1bb832302ee017a3dfc4ad0f7d183630682a693a7084c18249c789b215c22dfc5bf0cb125963a1856a91df134c4e3484982b2212245ec343053a0b1a3c1c55f11de0d0c186838883f7106c1eb81fb117a0fca0fdc41b07ae269c462896507e507de1bf81fa808b1e0c0e68281008a007c0fb49d18c4a1a1a022c063008a1e0a439c34b10e6019a1aac29d039a0d54163408387e60fd40138083001522562648894908f0c5c42349cf933e0f5c20d84b30742273643f88c5075a10b44e5c9a70f860fca4e4c38707120a0443849c78e7215aa1b9c3730a6d27160bb8488927705d449d46ad88321ab24e1c5030ac52706230845b076526fe1fb83f507860e6a356c169089e1ab424441fb83ee007c0fd49bd850a00fc0da81fc8cc70a7c33149bb835216924dcc4d308690db60b7844906d925d638482730de9147628e82ac92d70e141308870929b1c1c2cd87128e5b1654299436d929a120a11cc17706da0bb40ca82390e5922960ba89b690f70a7c0e982ca902f011c07a47d9816a269a00ec0f1003a03d2364c49d07411b0e166851f12d5147631185b50cda1ac443d41b7800a00240db42a1814e026c364428b92b2073c252425d8a7619920aac1cf02aa07e6150881682ab12cc29b837312b2073c0aa81f903f609740e784a50946101416582cd053e0a741bf800b12ea06d4030828a894b147424782c70b1213ca1b9c1cf0966129425084050a3a0b2a0aac4b30a6e107c20d81cf005a055420282cb059a0a3c14f831f0016007c01f81f70696098c1b986c30db2210436d43738e1205bc1b9863f0e4622943654155839e12cc25284a30a3a124416582c70016055412f803f00cd15a63918739054e142c2b44147828e1f624dbc03b0832037a4dac55d0765095e12b825b034526ce41b856085130b7414482810696019c4cac0c905991076066841d0ec5110e2218994936310fc4d7c46f08fd26b616b80c901e9052607b814901e526ae04b82a890e306140be80668fa30d3c1c4838710e21f424d4c7b306e1269e1eb841b07e91ece19587b3087a112c4c0453d8a7a133c2b147b38aca15ac29f87b2934b07dc0fd801f0089210e223841510851ae642986b90e891ece26887b293471ce44c4c2a9131215923bbc5830eee120a4d0c3d7083621fc3b1896702ae0fd42168478933f106c29b40918122169246ec8bb09ca23724cec1db0d6e15920edc2910c8e189431781db06dd266e25985369333111c2b24997887a265629f8564932713442b543bb8aca158c1dd843d0cc1076e15d81db054d2646292853b0522264c15d81db054e186c2da875d0d6226424c9c53b0c5218ac39c86bf1323159423e8852931f1404414882b0d3610f4225853d0c8e26323dfc27703b91d8629d85610ec21efa4c6c36f06ee24fc19481770ee51d4613a817706ed179619685e509ca09dc3a847378b321cda4c5c26f10512626047843907e9261e15782a7013e1a524c2c5c700be168434a8093055121c60a4814d10e120a6414856a9307134c2b548438146210c35b86b10c4a19ac416484381461f142b288a30a12210a4bfc4cb12fd260613587b30ee625fe29e856292fb139c270877292f7111c41d47678ece15924bcc3710fe203724bbc4ab0f7d129625984a492eb162412f8366929b253433f49738b9a1dcc4a2c393074521e61548879055d1e063c089448d5b1ab42b54971874225be0668813081a))) (q (q (ReplayFast.packedGroup 6 0x67e0d582ae831f05dc2d840ed836a1eea073c29910cd038e13681ab0439001e38c80070e120b7c2cd80e6800f1c6407180ed0af2154c18982a3000e15d4232818f0926085c26382ff04be13d2003c2a30aa60c4c1b58007031e085c17f831f0cde041c249852100ee15e4264819f06d2095c0d2836b12ea1f5437e419f86d60b640e482cb141a100429b84a912ea24ec365400780ee15e41898553054627e4232857509920f34003852103420bfc1828153063e0dac1d089750e2e12ac49d84070337107c3654007800e15e41b589750e2e139425584fb0d36191c1b7831f0cc61d4a003c57905b20b8c29783d7000e002405d812f02a61d641d0840c831f01dc18985530766117426e857481db1c6438d855306260a8c2ca89fb0ae215cc22e83b30926085c26284c10cde14843de858d023a04841fe85310a6a07c40f987ea81cf0c2c340878b1391038e2488855039612cc25080e701da0b6417180e30dee1c2c37f86cf04e6066c151818f0a41066e151871d09e61f5410a81a50345063e148817506ee18fc39188a307ae1c4a071c4910546001c2a983130a42038c2ca89fb09d615cc3ef810d0765038e18985530546038a076c491039612cc25182a30e32154c29b83ff0a41038e0c780e281cf0b7c24881cb0966128c25082a3122214dc20f83ff0a42156c279825300c62692071c4910546145c2ba842f08ca0ecc10b866f098e13b417f810706d101de0dc807681c3050c06c4077833a0c3c10881b30d1608ac0cf8357075e13bc07680e103a20c7c43a853905fa23741da811f054601dc0738439079208cc0cd82c705b6159435b862503a60aba03bc211061e001c11581b30d160d5c46e819f01c2047c1d784ef01da074418f88750a2a0a8c00481a504660d141e48077026202ec16d887d01c6051e25a853681cf12b437582630e120c7c0ea80e70262023c30e82af027218842da85b70d62078c0ee856512fe01ac122877308821c3a073c147049e039a0eac007001202ec0ea815b02610756384861d03a71c3c05186ca81c30c3c108822b033e06cc1ab81d1063e21d429c83af0d1613bc07688dd033a047c151822f0796066c37582c7059e098403380e1026221440ad8211045e069411884c903a61c1c41786c683a7084411884c904ee27fc49140e1800e002407080ba83a30c3c115821103660d5c46e868b033e0ebc0ce84ef01da1bac386870881db0d0c07641b3833e0ebc0ce830f042208ac15181b304fe1a2442b822f0796069427780ed063e1e2c0c28131011e1bf4375871705220aac253861a81db0844187822b04fe08bc0cd819f04620f041e5811f000e00244b582610cf221c403c813101da02ea0d9c19f061e084411581d103a60754301863b036623741198107141d18ee0e886ea84a31dec39541d590ae1baa0e9c1d1061e084411582fd020e18ea0e8c30f042208ac15181d103aa1c5c32b86fd0e36156417f831f11321cd43f341d18e121bf438b81bf052218343df419f861e001c3dc821104560ecc35184930ab60c7c0cf82330462131c0d2827f04a21c040e884f50d161c2444c863f0e4628120e8c19f04220c3c00387b9076619bc08381d303a11c06108830f000e1ee41d9866f020e08ac31dc8dd0dd5067e187822b0422001c3dc83b30cde041c46e819f0dd5075618781a5045e09fc384419f83aa1c2400387b9061e0844351831f033a0a8c344819f06861bf438b871b0fce14ec3aa44a78eba1ccc3f38a070e01075600387b907660c3c11582110cde041c46e86eb033a001c3dc83b309920c3c11582110cde041c46e86a3063e124c15181b9095a129c0d1825703aa1a2c31d470d94121c5a31dc36b0e1a1c5a253c30f0456084400387b9076619bc08388dd037212b40ce836b09921a8c18f855f023e069438b870d0d1627fc5014345845e068c127828c8373074c0cf8491033a0c3c108822b05460d140d282330e121bf426482910c7606e21a2c34503a60c3c25386fd05220a9c2da8641113218ee18f87530ab221d2253c19f0e110d1642a86ea837308bc0d1826303720dbc31e863f0e661ce44e182ba83a70844151849103a6068c08f81a5033e2154375870f0e121e0450686ca833f0c3c10882a30d1206740cf853b0e35067e1a2811f000e0024108830f045609fc3dc819d0abe284409880bb10aa08c4264819f0922284c1e0878713d21e2c31d84a700f11e1e1c5838f0f0e1e2a509c345023e001c108830f045609fc3dc819d10aa08c4264819f09220ecc35184c10f16129c3f5c3cf00f1129e01684a7073a1bac50986550fd6104c3874a138e7215844ffc4470e1d0d16187821104fe08ac08f819d030621c41a288750a7208bc0d2823109921b2c387882f8146111c20a85610d6e1ac4312866b105d27a60038009026227a41c241d1842208ac1878231000e1ee41d986a30d5e07420cec0070f7206744ff8718917b0b5445e4a118796119a507c3c9025906760ce871889e7156c2ac84f291231ccc3ae892b0b1321642c1425384a613ca0cec21104560c3c118827f0e120c3c2a98575061e0844115823104fe154c11981b305460bfc128830502a20c7c0ce819b023e001c3dc84650766131c2b8858906d22834365870f11221baa506c2db0fd1282e34984fe8457001c3dc830f00b208ac35148558396) (ReplayFast.packedGroup 6 0xd5c0b082df0e12125c02285070572228c2da86410c46179c4078175119208741b8826b056e050c0b8c52900bd058613484a7080a0354282850702e210440b082e5048a1ba405188450872111c37788e90f5909160b884110a0a141c15c80a31146188c33688390572028c0b884110a0e228c311866d0a0a211421c80d502c20b94253840511861c642a68573062e0c6427a84af0dad058637582d50e120ae40b884ab0a0a141c0518411108a110445186230bce23fc33683b70b6a1ac432086210b6e09dc1bb836f12fe05842588244895709a42538405096212aa15cc2690e1d077e13988c882e3129c298817103be1b9429382590dd9077e0b880d505ca129c29884a904d2101428280db0dfa194c38740db8a0a141c01d870f0146228c20b86230c42211438c86fd0bce16dc21c854d01b615cc15c831709ea077a1cec6fb0a4e1c420b8c2d502e21b9c283826905aa1c1c45186230cda179c05184a7080a0354401839d02d210e422386090db21c2c2ac87b082e3129c134840502e21ba428388a30b6a19043118683082e05d44218371063e13ea122c773048a00ec0f04171894e14c42548269094e101406a85050a0e09dc25581d30e1e0aa420b803b0c4216d4422869d0b6e19043588451088205c40b081e106de25fc1228772895709dc01d84010956105c38744ab81aa141428384f50e32074c387854d0d3a21140b384390dba0c6c2b94269894e035413482d90af909a620d826886af1c5c29386fc84d3129c29884b5094e14c425580d507ae09a412c85e90e12195416a888b01a509a61eb84a7080a141c13486ef0a9a068423184390da6026c0b4841906ad09a62538531092e12a420284190a0e00ec2bd817302c605a427c82a70802188c13485ff0b9a22322bdc03b0832141c34e809b09f20a9c200862304f209a42f385ff0d0603744468487028a1732255c41b01aa129c25582d90af512ae20d84a70a6212d4253853109560f5c2f4863f13be09622f4c5030a0e1c8c4d145b38c4216d42e8864109fe23641b743eb82ea0fac1b844ab86d6129c06a84ab05620b942bec41b0af714c429cc4b30742034e1eb80d3081512ae25384050a0e12ac15482a7013613e428ac2d90df913e636e84f50e32153418d877089eb217c46a86e2895705d425384050c4618842da86830ba219041bb837104ee0c7c27a853109560b6437f854d083213ca255c4a90dde15344a3859109be11b427c84c9095615ba27ac41109f60b6427a86fe89f71bbc27ac54d09e7221424344ad88da12ae21c8484894f035425584050b2a166425384a505b212b428388430df613cc2da81d3055113ce0ba86410d6208744d488c8895b011428386ff0e2605d44518415095912ae20285990e12131425282d90a5e13cc2da86fd09f613d435b86b50d06191c135827b02ea011449f8419095513d6281850709e913ee2818507119218fc39c84f587ae2622279c5030c821ac446485630aca134421e86fd127e2602277c439134d13b62d8867b08e5131620285950e3112b631185b50d06190449f821d06ee09ac255c5b10cf6121c244842508e5129e28285030e1607ec38344a5880a166438486eb080a165438c89e30a06141c15482a7013e024c0d385a504ee1f8c46484cb0c7e1ce41dd44a38636118c2ba802707e6136c1cd44a18a061992202c0450e35079e275848f0426079c25043738ab20a8c426428b90d20eca0fdc0a3088e105441d41f781b22164243402787e6009c1fa41a187e60fd43cc87c2808b0c1c2918717034212cc16c828b03f615e406a895906e6073c0fc859d008a129425184a7080a0a7c16681f70015068614581fb0822068428285030dde106c37480a312f50a2e0fd84ab05b212cc20d87a50e1e0a2c38187090146141c193889c8517073c16c837309660a741aa828b094d12ae0d086ea83f714940fd86fc879b09cc2d988a2836706cc48741fb8a4607ec38b439d8a0a105c1f44357924e188c15443078a4a1bf20fdc1a103f6096625986ea83f7068411586ea8347096415341a18a461c5c29286fd03b203540d1835706d21c24500857905aa267c18384190e0612b426884cb03f610e43ca86b30d6a1744341847f13de06820fdc57903f6189c1e6435781aa15e429281a300760f8420c84ab098a13b44d08357073a026c2f48897111913b60d184ab083624b42cd8718860f106c45e8343093a0c1a262c1d91402141c20d89a712c6023c013839107360e9c1e2865d0c4a0aac46a87fd0e3112b620c803b0a0623ac48f84351056112c21e857b09c2139c35a82790ee61a0c0b1848683471c3c05185070552105405184ab0a4a141431185e70cda243c1f484390146076406a87190b36200c37e815b034512ae1b48708894f2584165445593da0aa2200c5070c1a078a1b4c41906d10ffe4d383fd816202e400543cd8a0e0f34154436986d203542be83cd811e269c0e9436984ee05d421c876b06ed0d5e37f86fb08c61b5a1a2c507058f236c1bb427f864e0dc2129c29d0595093e25982e30ed108ae16c853683d70c3445e83430f4a07ac1c3421d82ee09ec1bb42158956111c3b041e783ce08ba104c31f0fad07ce10482f283e3134422a856a83ab27d415741d18eaa1f9a0e5c0a30af907264e0866083671f242b041a385aa1e0a0d0c9f112a9)) (q (ReplayFast.packedGroup 6 0xe7c45c84f713ed0dd61968422818700f42628719065a101201ec70f01861314196803d051b1c0c2a381db0d8216042a3832d0522229c480828d1152138431e81a7035a1ccc31887c705de0bb40408612807b107c25885e504ee11c4237846d065a104c01e862d0e6618ac2e7863d14160dd427384e102ee25ca01ec08d04ee0cb414888a712560af405e840907ba1bd403b800b007a12d42a9831302b61e6c1ba811d0c8622542ba44b580ae02cc189813101de119400f87ef0765030e06184c488770a9408489d30765030e20980d5065a12d40bb81650962245413b858509c2030c222843b0ee5030e1968277096212d423f858502ca05dc48a867d0cfe138418187330cd2176c49589190132030a262c12f0df912ee1ea884484a309441b842bd851e147c30f82bc811b02b404644b584ee24c2255c8fd0c7e1c8c253c0a70e55063e0b2818e89431cfc2e5439b80460e6a211c1db0d81023615280c70119101629d8447133902361ef808c880326fc01483f6825f04bc38d434591ee242a165c1fb0a6d04be097870884a71c641e186dc8413145c2ad874c825f107c16d84050a6e0b6c20f80cd025e10041a286c9003a0b341658253063e147c38184090a8e11b42c186c10c8e0822202c3a108030b6c066884a8787097435b82b78c8e189415b4345819a21ec00541f987c207e41e183f4856f0adc0eac1d5052e26aa15bc90d056e0dc41a2837687d3033407980f100e61e121e1c7290db50ede23788fa86db12241ab867e8493114c12443078aa60c1a1abc7230cd220b2134c31b04d10d1613a88cc856f05740b5805e83ab27040ea82a6856b154c2b8428d92021dec3e74249814e14ec42d8511107504f609e85f083f3153c4af412f819e04bc0fc408d8212023211ec0a706d908ae26d8234807b02cc01e818101dd087e16b81cf0599013626a804d043d06e626f82630acd01160c3817f00cd000e0018045100e10120cdc2e10a690116022819b000601142cc81b90a6e101415b8599019a25a20eec3f7004226fa0dcc2e105aa08aa001c3e906ae000c259880d080905c607880f70196010c033401b865209ac1b7400387d20d5c38486eb00360fa400184b104ee125c2028579008a140c2838171034a06b40d384f50dfa1c6441584d10996132412482a9011e08f436e81b90e060c8444c863d0c7e18c439c82ef094e01fc2e941b983ba0a340dc83b2851b140c211847507ba10dc4c684390e7908f60b7876f094106e618781b900b2206c3fa820d051a06044288075024e0f0c084802b0015077610986ae82e309dc28382a708020d1431085b5007205942db85d10c8207744aa836f047a0ad40b8400380061baa183c3110ae1000e2028277083e1e8425485950a9a125c2bc85030a0e0edc25582a9054e1c0c0d681a70dfa0c841b7863d0c8618c42e882ef05da0c1c280807f0976090c27480030d1912ae13b841f0f4212a42ca854d0a0e0edc153874909ea0c442b884ab099205bc4a144ab8b2a27ec2b88573048b1b7412286f4894f140c4cc441d8a9a251a1f4c01b07d2107420244a3883e0b6c4b78534883b0b6c20f89710a690fa600d83e9080a0b6c20f8535019a107c16d896f093a1b0c50643e9880a0b6c40543b784ee12c42d9424984ee140c31085b50ba219043588307113208741bb8565049204e44ee4367807a03da11cc16504710c1e13b89548037006c15bc3070e3508ae36885250d89006e115801a848f010400e80f30c0600940fa422b85b2101420f80cd109608ac0fdc4b30741062e06683e9133d051e3238898825f1274425401b803607ec29a841f0809006e00d859c80c7091c2e5401b83f6011400d83b7083e051a00dc1fb080a107c06685371096127450682cd04a6147c49287030812054c0ac836708f2018c216801d03161c2438d8507016603c4079815b003609fc097863f06361c8c15b4405808a1b2a1f4c3d7083a257424e892514190ede36885230d990e761eb84a2857302644e041fb808a0b6c36541b38b2e15340fd416186260c020a2c29d0f5d050e2ac829d0a41036e22381b2808b01140a181610a6a10443ba870f01460edc42e404581b6050c0b08535008a1fec20282b9028a1dd425386230cda0e7418c8357069e1e342c8840308ea1e2427883af098211a43cb439d808a1fec20885050ae607ec21c83e9073905160a287088573036c15c41fb8fa21e3206dc14302c214d420885050a0e07ec06d870f014621141dbc4470e31036e2af814302c214d429981fb0966125c0a284110952129c31185ff04b2011438d888d073e19442e482b101b61c2215bc4f5054d09a63fd8770828b07ec15b8269028a1c4a15bc14302c207ec15b8535082215341db84a78a0e228c38744a5848a15ca1dbc1750c4616d43418641090e221c1b842b98286058425a8532856f050c0b080450eea051438a424588ba20520fdc1430eea058626288430e1e12940fd80d502c214ac29c41fb83f609142cc8708848b1314122826990861c3a122c419094a0584295817504d20e8412284c483f713142528143008a141428189cf03f61c520a2c175082a028c02285050a0e21041548845006e188c2da843b0bce1a0c320880f090e23240a2847304d61aea134c41b0a89091643f83d708da17a433f848682c3267c0a1c16105b2) (ReplayFast.packedGroup 6 0x106c1eb86e50dc60a7413f831110ea1d6c18083a1093e054c167812f01a21f74041428d84ee05d41bb86410dba178c04d88a484a7106c1eb85530436094c23180af862609f42ba8963056e124c057425390be09cc4fe86dc84a310f408fc4d7099e0eaa06ec44107a620ea046c1670136094200bc719000e15e41b5841b011a1bf400b86eb05b2047a00bc0070042106c04686fd07ae00ec12983c3051a0c7c1938331065e1c0c14e80dd002e23544358077061e0ffc4f284610765037620c81750076188c2da85e70c82229406e890901262312146c00308320a3214bc3db137d0a360ba86b910b225e2145c41b01a509fe20d83d71399001e2bc836b0006001a0cec029001502de05b836680430dac2bc86cb00060082046c53b07ae067402384390119067629d800307ae269c047819c84fb0ff41fa414f88b6053a13ac1670eae24141bb425586260c4436a418b85b6062a01ec0030079011e001804683b7000c0ed422b867a22a2032c41b00c90866001869e8317107c0c54149863605220a7c30f029d0826001865a83ff000c32c41f9878e0e6a0f6c09903970a5c154416b82d60dda0cec32d033a1caa0dec2911145067601e861a831b0b6c29a41718e560ae441a4161936a168c1d9414f8876156c1d9414d88821592097c3df019e1022037c44902d21054051836c800f001c384402b8aa61ec200bc53b02ea261c15785c1119a027c4848275006a18fc32187390b960eec225853d009e01ba003c70f000e05c44218718800f001c387400d817a2042003c17102ea23b4381819d000e0c44189832f06620cb418f84150146003431f85e1043a077c0a788cd0daa1764015400d882a028c391835711461f84224828f052a1b5c36a81df035e19044c285e30019001e0ce8331065a0c7c0b8817511da1c0c20a80a3000e005c31f85e1119208740a78277119a02f42ec802b0dae1b4c14e88108057112409740178aa6105405187230cd20d5c45187e111c210e4222828f0a16143c288857505fe1fdc26481ff002e1a540e58660800f06741978331065a0c7c0b8817511da1c0c2a984150146001c31f85e10cfe077c0a780df076e02f40de814c800f0674196817102ea105405187230cd2001c45181df0c8219142f186830055053620a86f1053a0b2416782ff05b2095437184b7006a22ac3b9400d882a053c45b80bd10221b4a003c17102ea23b4381819d063e154c4998021082a028c00380690dea01dc0a4800b001a015c0f681a50fde1c841d9810b02c204b428f818d029a10da0f6c66911c21c8c2a98147055610e4222828f0a16143c34a857505fe198426481ff0397138425f400782ea23b4381831f065e0cc41968007037b1d4c2a98149053a0584085828a800f05d447687030aa619a4051855f0de216c414e82ff03961b8c00382d906aa086425b88c1123106760b88175082a028c1b8889d0c7a18fc320850b0a220a4414a82970eba1c8c33485e30b061fdc3f0814f08e2005c2c3402b829e00ac06f417180421b2a0a4c46509b615d20a3c72313cd04be062810f852e043a040c695054d00ae2888295052e1fdc00885a10bae233c24340218e36008401588230102167208fc59d0ee90206015802108420b8c032c2cb07ae21fc3b1815708f20eb422c89ca80570084015841f05c620fa015c70f0e12131419684ab083e1314148832d00420b8c09780d50a6e00ac1b187030a8e020430d863d0e8209fc1b7808f02b6098c07b80f103da02f40b8865b0c5218ac30086bf05da16040ff86a68057008426286dd05c614dc0fd832d023e02f432d87330c7a00ac38f86f4805701942af819d001606d4015411f8aa6102c206851f02a621240b040818a8e0a4419687330c621d7449582ef11be160c04084290bd5043e04c84ba80cb0b8c1ef80c70a6e07ec205402b86360b8c02080b300ae052407b802b0302019c13e822b073100860108708807b1ccc3ae85890cb5008609780650dca0cb401086ef007a06f4369403d80ca008401e80b50dde14ec09786e5083e0f5c4d38439008e0236355856480cb0084129812f0ea600f405a89a708b6118420f83d7004204bc087814700ca1c0c2a380470c7a2402032c0b507ae0fdc046830f023e002c02b83b3005208241098233045e130c13180650a4211e43f282bc828f0a440a3863d0c7e011c391853b0e921bda0a3c88f06de0dc44c886f6821f10e437f85cb0047051c35b4021825e008c372803d083e1edc01086d281df0bfc0878304815f0f1426e4047865a2242011c12f083e00f437e8291065a229c2f2802100460a32010c32d07ae05bc1b8863d0c7e1ccc391892b0e5602f40478409134e0fdc216847900c205340778021008d008e3db83d70daa1b7c1ba8023015e02dc005402387ae0dd44d383f703f21ca4152800b004600a43f7437589220ade151875a837b05bc22784a0807b00f438441518b9a2512082c97d0a86160201ec03d0dd5030e04c88b0807b00f4061870f065a12aa061c03d025e1bec061846f08e20412087c151021d0416224816f014e234413b89530c3a0ddc14a8297035a18fc2d385f30bde041408a40c3889205bc15b8687090900f636e84c5065a00f406187130a760dd442985810e2614ec19685e503b6197435b84350b9612e423d844b08fa0eec2df8649037a)))) (q (q (q (ReplayFast.packedGroup 6 0x51420d83d70286020c24a886b08d500fe11280c10e06016c0ba83d7083600fc04789a70872034c37f832100da02f406b80550811034e3ca86b70c8e0dc419086fc807f05d415485b50c820dc447c8321007e1bfa060c0d5044a106c01980c102ea0f5c37e80d301361b72069c72b008f188c2f380468183106c06083d7083601dc13e8461029e116c187857d0a5a034c00583a1036a0ecc02b81e6818314e44cf40478d06068201bc419052605d43a0869d0c461a0c244843f006d00fe3a080d911a616d4225843d027100ce01f80330b2a030437a80ed0e3100ce1128033007e1dd420d82d90a621b4c37184a902ce011c377854d04e6077c32185d101bd011e01982250eea0b6402386e281db113c11d40d98f2a1d0c3a04033806603643778595001a1ba41b580d50479037e20c886512ad036601f80330da61b8c26982750c7e1ce4227856a806703b406c8579001a035405f86f30df6026c01940d981da00fc00680d50db602fe20d87a103f60a2a019c1df0c82178c32286830c86059c20c8489089a10fc20c848704e6037c06c88f5006e00cc05f8473065219d433985a50c66070410284e3049503b601f800d02ea030407687130dee077c32086450bc61a0c04d841b07ae068620c81f681db113c11d86f1089e0a4404d808d05521f142da863f0d6203b2060c6e1008e1b5201fc00d0182068412986e90dc6118c2a685950ade1324139817503be106401f425385b21bd439684a90b2a1534006870f08c615bc26482731272077a0d0c6f50342011c37741a184a6044c26981df099a135432286830341094e060825303be190c2e8827305b2267c254850084a700340238712834305d40068419090e122421285a90ce2115a023c4d304e6077c3f1863f0a1614fc39187390552027c023403f8c86174401f40c18182089423185950a9a106c1eb81a0847b0b943ba4225801a1c3a0b0c313005627e42b8845d0bf20eca060c0c102c1011e29e85630ad6142c225804682c3058437840478cc20aa4049804682c31bfc00686fb02ea035420d84d304e6248c3f1843902c22502060c0c10de9054e0c9859e81db232410e87b281831c640a9817506e218f4399863f0e46082441a8225018206a4138826501d908ee0ef88ef0c7d054e0a9822582ea232431f87230e7220d4395853d035206bc04985a50b5e0eec29f811f0e4e112c491415386560ca413887b30e86054a0b0c3d707ea09f44b383730741054e41a81a901db20d40d7898480db0dc439a820880330e5400c400d801a00be003871a801b00bc224841502ce00344ad405588da1db41b8402f805e1654003802f0ff600340368175082a1d1402a864506b21a0c27940e186b20a32036c02f001a01b445086d680db01b421c80a3001a105c1ab889a80db0034015889f00b70a4414986f880ab00344978702807f13f426f8956805f00344218175005e1bfc1b8892f0c821c0c2f1880f017a051416c83e50ddd00be00688a0801f05340978980801b001c38d8175001a1c0c47386230bce0c8c01782b1082a003a006c007063e028c00687fb02ea1654146859108da105401f825508920d5c33f8482807f1054006831f000e1fec2ca828d062605d42c8846d079a144411e86dc805f105c017870306460c8447386230bce05d4007402f801a105c003831f0ff616542c8841d014605d4017847504fe0c4c18886d70de211241ab863f03bd00be20b81bd0b6a19041bb86230d06001c18f800d0ff616542c8846d0ebe120c21c857304e60952007c0a301be038400788e711a601b414d400f800e18dc1a0821d005e18d401f863e801b05d420a8843001e094c19086ff0a32003201bc487006e13b2007c175001e210c15586ff053a1c1419180a3082a0a3c45186230bce03842da86410d0619b4003821d02a500fe34a860e801f210c0ba82ab0dfe1054051800d0e0a003c01f805b0dc217842248356801f028c02e823b001e0ddc31f86410e46178c0f688a301b20a542c3400d8146210c18f88e711a6188c13b85e70dde003406c403f82ea210c37f831f000e0b9c02d85e10bc61c8c334864111460ddc0ef821d0a22098c13b86f70c6e1fdc377830f126a21a43278133072200fc07682ff06020584112811900a9016e42186ff000e028c18f80e101b218dc05e827b00b6276c16442ab882a06f42da86410c461a0c336829106560ca400380a302ea21041bb806d02a50a6e0ba86230d0619b4051800702a50a362c78573086209fe4fc857109820eca0a9c3030cee23840a9411588920452129c54d0ab21c1202ac0550d5203b41e0868482731ac44c040e182720382062c45109ae15aa02dc00700b6094c01a8341012a031441e425391fe1fc4484415388e6121a0a6c4511325031606285ad0c7104be29f814c81a30a6c10187cc815f011c032c0a9035e0aba023c5a50d2a06a4153402184ba026c43740178a8e03ec23887cb05dd001e01080d5002e0344003841b0af2019416c89a107420f5c057812f0e06151c3a2863d008e1bf2097c1750dfa10641eb83750aa6000c1eb837107d618f4322846d0e661a0c20482bd0912148421c808281a31bac1b48020815f005c01083270e060cb42bc80af000e145403240af865a0c7c003841b0af202bc12980d0815f0f5c2a98463073a02ba068c28d0aa6) (ReplayFast.packedGroup 6 0x9e401c850083d70c0c45c87730bfa121c4d8817883d3087414689d504d6017a0f2c34b070d031e19987330c6207fc11f80c6829705a445f4039873e17343268039029618ca0e7c0070e1107362da86b10c3618c439982910a760cdc3ca87250f8e112c09e41b389a6246a0d6c4d312ca20d20bfc9170f9d056600686ca823f14f408f414384da191c1bb81650ea20dbc31287ed0efe18da08fc1430a7e047c4c641578c162552035c1fb133d004631987730c9a0e7c1d183a5002201ac3d3815881af0c2437a406180c211e41d6842d04fd0186030817f02ae035a011c0230ad505de16e8177008a0d441408386833f0c5c37a417787120e3c1a9836082eb0b440d9871a82cf166c0f54159850e0e5a0a7c16502ee171a09fc2930752081c2a4816705da04fc1b240558ab60a8c02a414b87720e9a07fc2050cbd03ee45b8921122503d64ef86450d0605d440040f382de253a077c0bd04a50386025804905320382075c205098d03a628f87a2819b03fc07d8772818f0bac28582f0803b107c16b80cd0f22007407480c7001503a616b80ef0fd207dc0e7401d85ae03bc00e83e901d603a4301802503fa03cc0fd886c81e703a400e814b01e6204c1ee84a308f103ce074801d0c060b5c07783e901d600940fd81fc81df03a406682d70582091c492401d81d2033416b80f5003a010c49287e9039a073c033815903ee21b2074c41f019a0b5c404821f0a3e07dc40940e5808a0e0413040c585ae03343c480c5008a0962062c0c505ae0794021834b0599031616b80c501ca06b412c40e181a20382062c0c5039a03a407740c581d203940a782d7018a0d841bd899481df032416287db00cd039607980e481d303a407781cd033e011416b80cd04ea0a3a077c2d701de07d40d6c0430696067c3d140e985ae03a41a5837f008607a2074c2d7035a0324074836103d314ac0fe41ad8ff2067e16b819f035a07d40fe80e505860b041c6852b01e906b61b0817f033e107c4d6419f833e07a4144419f81ca107c13840c585ae07d40728043033d02be39c80af018903ce1408044810f02f40794085810e0212039c1ad013e20c2038c309030e154c14181eb108e1e2c0388073045e07d40fe87df05ea089c10b8520854314bc1fb429b882a111c051882f0a161e7c41b428f8696218443940af83da02ba133c93f0ea2017c133832906dd047e08f89e081fb03f407f8726851b0c9449e428b903a2262073c09b01cd0a1e325866084ff0f5c4e541498a820522023c547008d02362a3808c81cb0b7407240c1896203020a7c2d1029d09f6264872484f71cb43d2802e83ab08a44cf402f805e1c2203bc30900ed072639c81d483471c8c39c81ed106a04bc0a6897f0391020643c89c101520202072c045039a03943c4407d85261504001879501b2068c35587330c621d7403e41eb85a207aa13ac04301e9067e1a5838c81df0b741bf899506c1039e0d5826f11ae067a03bc18701ce05fc41340098012084403b80ee84e3249406682d3003909a623888f30905099604d894884b3107c07a4255892e231a129c49713d509464cd8716843f087c38b418b83161c5a127c24f0e2d092e12c87168487256438b423d893a1c5a11dc4eb0e2d073e0e78716845b126c38b422989661c5a113c4970e8d089624b84f083af125c0eb421789321c5a102c48f0e2d07de24b83a0828b0d242ac814483ab110c4bf81f10e4607520f3c45306ad07560ea866083c30c8444c40d38a8e034a0efc343053a0bfa0e5c1691002248445a41c1862e271a0aac09b02d21f1433f8800801f24fc00781548343107c07b4195888e1e520c4c2770ffd061e1c78389050e1e2a06ec53f01b905ae269898a82cf0a4c179415d8ea20d120aac97f029a04bc4c64079803e01e20a7c38f07120d341b040178676005a0a4c2ef0e96158a0a2c5990b21050e2b282510ac504e604981ca818b14f4062812f0cc1031e1ef80c7081503b6227898281cf0e3c1c381870f1503862a382ef0f9a03ec07e888281bf1f9c3e9879481af007440b40d3808e00543e682ef0b0212f40ca807f0c2501f60238015066e1f1c07387cd0b0201f40c98892819f25fc22181f10ee626040b540c1807209e40f040bf85b603340a240a181422202042c0850601023619d82ef0282160a041c30d056901b62be82d90ee9016e221836f06e205744c04055842e0bfa023c33905da090c2c0403f875a0ec426e40378836258a019c29110b500b61ed83d90221009e0168033004e0034374803706221c0c14985790b2a09a436981670136106c1eb8047055100de2ca854d13f615c42b984d908b20eca016c0270b2a15e4019836b01aa00dc134803f02aa06240ba841900aa1c0c14986dd013600b421c84890e9e1a1a016c2d90b2a15342b9879709b6089c114822d079e1a7401681f500f207341af88c7083901562a6831101c100fe0138033006e035405f40378b2a15342bc800d01aa00fc36d816700aa1c0c150874111a616d413580370c8223e202ac00d0a9a165401f86db06220c1c4fd857309b20ecc218831f06b2023437d403f863605242528570804f1bac02a8225007e1c6416c8775133e07ec43f858b0cc611b420d8763019e0f5c381854102ea009c20c8766804f10e4013800a80ab089401f803305b20d64331829d1032)) (q (ReplayFast.packedGroup 6 0x6fc10a84e50a7608ac26884cb0ef222e44f88157018104de20b803b026e200a0e4c18f043e062a089c11308d1049e09386dc825b04b436e412982521b72095c12b0db9071612c86dc82f705ec36e417d82fa1b72029c0530db9049609286dc80af015c36e40b381661b7205cc0b90db9046608c86dc8247048c36e4185830a1b720c0c1810db9060e0c186dc8373118c36e41b386261b720d8c30b0db906ae18c86dc815b02b436e40b181621b7202cc0590db9066e23086dc832f119436e410b82161b7208ec11d0db9048609086dc820f041c36e411b82361b72084c1090db906562bc8478831f163438d418b8b221c6a0c3c58f0e35059611d871a82c30d6c38d415986ba1c6a0a7c3530e3504fe1a8871a823f11dc38d411786921c6a07ac34f0e3503ce1ac871a81d7166438d40d78aae1c6a061c5550e3502fe2ac871a80bb112402e40a98ab603aa004c2a30011028606b8186813b105c0504011817e0042040c7370021006e41a85b50c82006c358829104e6047c1634015888e065435a8683129e0594358866b0826030c23f86b70c8e1aac3188541052603640bf82b1015208e42cf836f032e0c8c0c582b480030a4c00686470c4a07a415482a70baa181400a800080cb1c8c040405f863e1c7a01bc449094e2744079402784260bf2006c0070e36009c0068391007612c44ef84190e6100360068439000e1c6c07a8026801b003401b870e809b165438d40178892104c07380a704de06ac0018293055a186c31186210c621d7434186150ba2005c023850102da013426681ea80bb02740b4811680571c3c148805f0c7a18fc32286310e461a0c25380650efe07b4153818f0dba06a42f685a10b5e02bc303816103fe00ac09f805d118207140a7894e8057017c32286830e1e18fc39180650efe0a4425386dd054e02bc0b081ff03da06a42d080070e361c0c0ac819b038a053c38c8595005610e44a7419b84961c6413d82e310bd058618f83210e06001c38d81610e31017e38f8321063e001c38d870305221c3c13989530dba0584139870f06ee0ca4148832b043a017c0c785b50d62047c38c418f80ca07b44dd82a682c315642ca816082bb0574381418b87a60f8c23989c50d7505de11286dc828b07f40fa818f045103ae10980ea827701142af80c50dfa0a4416e80d506d6134c00885990e6e1c3c22384130ad61aac35a86310d061e9c23f813b08da051438182470a82044c0c5831f0f520bb403482010b890116022871b0b3205da0c5c47f091211b40ad859303720e320bcc5090a22045c176804904060804419413182621b720a8c2930006099402388c48287035c17f40e58a7606ac0d940e388ba1b72066c45b0db9032e17682ef04020332057c723015d02de0d584d304e6111c2b585690d6e18fc30b814301c60dba05ac2e3100901de15781b503f5018e37e87190e1e09dc0d1876480c3217c15340458af20042017c2e100ed004620f802f05c20114030844701aa1c6c031825114021bac209809909ce138401c80030b96134429d86ab0d621ad43ae86190d0609a44d780108073104c223853b0ac225b435886b308e211bc30c85d110ee00e40a84099888e14ec0e48413088e14ec00384d10996000c3bc847108de27c431984ff0c9a17ec34886930d320e7c39c86190d0627dc12e81790f4d018e02280610e3607dc2728523088e14ec209821509a21de4236846f080e21b41e886fd0522148c29d80631076144c1ca80990915018638c87c1005d01160308421005e0b843c780450e310186022871b000e253400388070e0d011620f804500c21c6c00388250e110186022871b000e066c38340458e1e157c2ce82e1133e12a41eb81b1016a1c6c29d86eb00c224a4204887f0316032c11e822d0dfa05ac03e82810e06035c0228385063e1e2c01e80b70d5626fc12e80ce808b011410680e4816b10e405a844f0db902d605a87b4839324742b041b185c21c6c29d824f0a4613940d885cb0d561d742bf81c788da01ae035887e836310e422787d90db9033e05a86dc80b71904358801b03e2033c195805a829b089c36e412f852615040d940818e720202081c6b30ba209bc26988ae818f072431f8188809b09bc0d5804c8157134c356400183620004055408183da04bc0a6897f0102198202ec6310e660a4c00183210576071c02e80c7047e040c2a582ec831f096c0eb411f831e047a071c24101c50ad614980030a82111c28942b1888e065406c86b70132191c312815d0f9d07062a781c084370f141e483f2807f086c01f407180e21bd203bc0770de9002600486f4855f1aa437a42ab91121bd20e0c1c10de9061e0c386f4853321d437a428f937a1bd2146c8470de90a2610d8974850f232c37a4285920e1bd2141c6a10de90a0641386f484ff1a5c37a427587961bd2138c6a50de909b642b86f484d717d437a405380a61bd2028c0510de9083e10786f48417082c37a422184421bd2109c2130de9098626c86f48447088c37a425f8436137202bc0570de9084610886f484b30c6c37a425385061bd2119c2330de908c611886f480b3016437a424989b61bd211ac2350de9091e10d831c836b06d437a422f850a1bd2113c3150de9089618786f4812b0254427421f84be089210bc4130491083610686f483f708bc37a403993ee) (ReplayFast.packedGroup 6 0x46400583f9005207ea013c0250e1205341c5805f019a066c14083b3020e009a012c0170e32019438784470e12053403780250d96074c06c870300760e041c1818502fa019c10682fd023607ec03982308077053403d803b05aa0a74142403b80f61c3c01286cb03a6005c38c814d0dfa00f41c2825305021bac0998071007500f600b87190e1e009436586fd03a60b7c375803d00e3105407d403d807a0cfc01dc53b052208ac20a8003018200ec03885cd115901460298131024e042c084846704ea014403c407b804a074c365870f029a005c38c831f06fa0dfc3c5834300d2014c37e8083010a1bac22380d9082a14ec001807b09ce160436086bd0c5e19a40a381ff13e602740a9407b888e14ec20a809900d2024404a824b00f60a3c05d409982c611c43bb4095888e0c0c2f78101012a132c26889190ee610ac3334095882a14ec22380db13660f9c1e986bd07260412048c53b088e139445d82150ef21af426584710cd22462042c0170e321b2c37e803d852214ec01e822b00e3105403840838262049c21982f904ea119a012c0170e321c3c223818305c20094381841f002e1c6406c807d011e218c37e402585c200940c1814d070a0a0408382fd042208840938039816602b40054025830609c4170814d06fe1e2c02980250dd609b40218145036a002c05681f4804b1e2c029837f063e060c13886fd0522035400b87190a761c3c0a681d904560744258809909c200e4264827f046a08c409381b7004a01e6108800a80df005c38c870f0e12201c03740738992069414d4071807604dc25780951215019638480170e321c3c032806f90861b2a032c0eb029a060c170838f0712053c140406184a60b441c2405f8096017605880b9001501260a6878b00920bec0f4404d810a02cc005404b82ee04ac098810903ed012602981e90262042c08480b90012002a01fc89900ca18fa01ec2910006177c2f087330e4601cc0dd4017802e1c24003804d001a1b2c01e894b0df900f600b8709007a09cc003804d001a1b2c1488049007e1c0c190836f114e18f43758733104600aa024c0170e1200f41398007009a003436587ff12a618fc38787231046018201fc007009a1fec0d9813f0ae227e4015825f0e66130431e805f030d00f601e80170e12001c3fd800d0d9601340b7803f0e1e108441185310dd612a40c482770c8619142e886830a02255426484df0ade12b40c7403f802e1c24003804d001a1b2c01f80b50dd500fe22480a7001a1b2c0c482770c7e254c1ab82910822063437e403d838a005c38480070ff6013407a40178b36005a00cc2a3037d005e00c82df002e00c63ba870e802f012400c82df0486005c01f81ab061a15b438180310dfa012c49681eb012200f412a403f900e1b2c00c82df0486005c264803f0dfa059c0ba87030526228c4728976807f201c36584150146005c024803f00320b7c12184c9037a186c31186210cda174447089770ff615cc4fc84390766043c1f6809d096e13041c9805d0e4e1c0c0d481c30331017608b81868093201c00c82df0486005c0cf826104920a341d9831f0aa2254407a85730e1e074c217842d00921c0c02e86fd009605d202ec0ef043101260cf8071044606d40864031889200c200cc019002e201c2648a010dd609bc365885f0919006637588070d96067c00b826104920ecc4a881d30e1e15442b980f5087210541ab85e11169005e00b854f07620ebc2b8856f0356006404081128033005c2a7856f0ae206ac1d883af02261b2c00b854f0ae206ac02481c0802f005c1d9819700321c3c22f8577033e0204365804981ce1bac16f87748033005c1d980190092020c38181970097112437e892d0822151c14980a700060aa408783570c36178433f86bd100e18c40b6826902a21b2a024c0190dfa005c1d98197014e1fec0f5856f08da10e4496841106ae19fc40386cb02d2120201ec4030f11006600b83b3032e020c38180190ff627e42b7819f087200c614980a7094e186c3118621100e18c42f385bb0cda1b2c20a816904ca01744618115009601242868179056601e417481a90b7100660cb80830e06151c19b80190aee15c421c8517094e186c3118807007a1b2c208814a8033067c0418703066e151c0cb8293014e0ed4253861b0c4618c43e682ef01c2034410380fd019606bc0188018802f038c00b86fd00de02f40cf830d0e0607243878337094e186c31188070c6216ec36580e100b907262a889d6817b15442b8406f8aa215c407189d90e1e029c00b86fd0aa215bc217842d0392062c0c7831f06f2086413d80bd045a103a00bc551002e1e4c0f540178aa215c42a880e3033e0c34381856f08b21c3c45984a9002e01bc365401786d6031400b86ea8153132405442018336016409841fd81860ecc102852083ef015c00541f58212049a0f2c2ab02fa061414081e483e312a424640ed84e61c6407686b70c8e1ffa0dcc0bf02c206e207ac5710ae627e4122409181ea061a03cc333066a0244397405180a20f241df8079046906e610682fe808f000c023808d130904fe0dc81b30ae50016002829681af053c09f80668187035c06183b283d703d40c540e38356038c2bb41978356065c2bb41e980a604b20ebc0cd0bb906fe0bb82110012042c1824157820e0bf2060c413088e))) (q (q (ReplayFast.packedGroup 6 0x543878009001e0b440758774801300543878709001a1b2c067800f00220b5c00b8719000210843b484d3051212a4004850102b624da00ac011001e005c38c8843003a1b2a008c0110e120054387800110be1bac00780170e32020407582d509a61b2c299826f03e1004600686cb0002217c00780170e3204bc0088702802b000442f86eb001e005c38c8447108605fc365870301e60b6c05b8709030606c40758388801f005c38c800f0a761bf400081cf002a006416f801b0d561d740ea81c711c5006600086fd001e00540e780170e321c3c00c88430059006e00b89b90e31006600781cf03621c0c38786fd001e0cdc14880170e320004269812f086a1eac0a481af03521adc21481410c4a07b41b240158522005c38c80e50dd5003e00b87190002003c365800d0e12210c38780eb00da005c38c86cb09a61bac42f8a0104de1232007c6fd001e020438480170e32000426982730036217c17187690952263a007c001001e1c3c37e80170e3202bc314802a801f1c3c37e8709002e1c6400084470276217c0d64009800a03c407b80c903ba010c02081ef00ce146c28f80e904ae002a000c009000e002400686cb001e005438780cf0842075c00089a6802b005c38c800f0e060054004400f80120034365800f030205ec033815b002e05dc05f8161041a06e400c826b009a0bf428f82a50016047408d80770dd6207c031400f80120034365800f019e10840eb801f0e06008c078808900020fec0fc81288003005c38c87030a820a4c1f080090872066c3ca80d902fe0ecc35586b7096e18c43238001026a08740ae88f7034e171c03f861103e5008e00b87190a820a4c004800d0d960b6c17186fd0dd60c840f0827703b618f439d86b70e6618c42688997027a082200fc009001a1b2c0078421019e05dc05f82010032017c00f80f707ae077200fc439001200343658421019e075c1d98213017e05dc00b871905b60b8c37e86eb052209dc00f831f05fa0bfc090851f096210044c784c90465007e145802302ca02a2007c009002e1c64387800f002a1c0a007c009001a1b2c05f8019007202fc00c80090e1e003c00686cb002e009402580350212002c05f80350216119c1e48121020e05dc013802900ce0934119801f034100d60bb81270602015c3ce402982ee042c083846700ce083413a402782ee014403a81a0804b05dc004870f002e1c6418f815902c200fc03386eb045e0142007c00d0d96005c38c82db05c61bf437581a30c7e099c00786b70c4a05c2004c025006a269c3848029030a05f40338027070600243818025029a005c38c808f016202e40918741001616d410586b104fa08c201ac709005206140be8067004e0e0c00480450e0500a600b871900121c0c1498029004a1c240a68003006a023c05880b90e820364005861b0b6a112c21e86310eba1ac40e6808d11e225fc37e877305aa0a7c034834b050900d60128709029a08044d380250e12020436580170e3200243818293005214ec0a68003087203343ca80d902fe01f41d986ab0d6e1ad4049809f0dfa12dc318875d0c4a1a0c04680d311e20c7c03086eb034e011c309817305e6109c1b24009804e0094384814d00120e040c2817d0076019a004c027004a1c240a6803500be03340cd83b30ab6084c0ef86fd00ba002201ac0250e1205341518211037e145c2ae855b076601640cd812d0092041c1408385046214bc10d4009804a1c240a682010012017c024812b00aa042c1d940098e1205340128201004e03341d9855b0426002401a828302860bf428f810702420a040fd8385033a0a8201ac0250e12009c014837d068e00d40ca806b0dd5009e013803d0e061c240148025002e1c6402786fd00fa10f40e68821134d013e0a682d503c9009e01e87030e12009c0c2817d00ce0a04022c025029a005c38c8439019a066c092817f0766069410781fa807b1c24013818502fa019c012814d0f1600ee10682fd023a04644d34027804e1c0c00b8719052600a40128709029a0a1c37e807d087210f40e68454804f1c2401383470052009402480cd032a00ec050814d050e0b7c37e86eb006a0fbc1f8868f0811009e384814d0716009c140821102ad00d6384814d004a080400b8719005214ec18f80490f16074406680530766049c1eb82f701fd00a638480eb005100b602286ca80531c24016818502fa053406b8281070e060c365815b00521c0c16f86eb006a1d0431185e7136d00d6384814d005a061406b817d05020e1c16a86fd002e1c64014870303060b7c50086eb004a019c11b86cb011e13bc04f809300061e540bf86ab0d6e1ad40d389c10e6618942e08903130a09e42d58829077a013a016c03b0d96005c38c80290e061c240a68003050e1bf4016838b04c6094c14086eb140204cc01e808f01b21d04225843d0c36188c31085b50e6616dc35887f312fe1dcc1d580350b56170c0f18013009d00f6384814d07160a0401282010186047c0c5402d8e12053414386fd002e1c6401487030a820a4c18f814f01ae0a04029838f05be1bac016808f01b21d0421c861b01f207a2016c703004a1c240a680170e320804098812708720334016811101be022c0fe403b804a02043844029804a1c240a680bf022e0a64013818502fa0a04033820d03720bf4152811d0236) (ReplayFast.packedGroup 3 0x16c01b85b50c561c3c39588350842023c04b80a5000a000c076859e80070a4400480030322064c00582bf0082021a004c001002e1c64007825d0d6e16f400486eb116a1b2c008c081042e1c3a007c6eb002e1c64000844f001e072c365400f8dd612c400b87190002113c0b5800901d60204017870f0e06029c209854103ce037441d851d0cfe0f544e0848908fe19d40af84728013005c38c80010dd6031c38440078002005c38c8081005e1c3c38185410065000600881d90012003c00b87190002001c16c870909a604ec00d86cb0d66210c2e8870f12ee092c4cf401180021bac00b87190012040c00d40098022)) (q (ReplayFast.packedGroup 2 0xc365802102d2026c09c877d0552004c14a80ab0b3d000e0018001002e1c6400880058006002400b87190002113c00286fd018a055436540058006002400b871901d60b7c00286cb108600c2002c009002e1c6409d800680070024384800d0d96000c00e86fc80070034365800905c6076400b87190002) (ReplayFast.packedGroup 0 0x1002e1c64002825d0d6e17dc312800903b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076739 : (runProg 6 (evenMask 217) (s2076739,get4 s2076739 0) p2076739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h50 h56 h58 h64 h90 h100 h107 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have good : Claims4 f s2076739 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1025,(R u107 Z2200 107),Z3483⟩,⟨(R u1 Z398 1),Z1213,(R u48 (R Z2457 u40 40) 48),Z3760⟩,⟨(R Z620 u5 5),Z1496,(R (R u56 (R Z2885 u40 40) 56) u64 64),Z4049⟩,⟨Z795,Z1642,(R Z3233 u64 64),Z795⟩⟩,⟨⟨(R u65 Z65 65),Z1105,(R u124 Z2265 124),Z3568⟩,⟨Z455,(R u121 Z1277 121),(R Z2642 u123 123),Z3854⟩,⟨Z687,Z1554,(R (R (R u121 Z2945 121) u122 122) u123 123),Z687⟩,⟨(R u65 Z856 65),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3319,(R u65 Z856 65)⟩⟩,⟨⟨Z181,(R u7 Z1143 7),Z2335,Z3616⟩,⟨Z499,Z1378,(R u101 Z2729 101),Z3886⟩,⟨(R u7 Z720 7),Z1579,(R u57 Z3112 57),(R u7 Z720 7)⟩,⟨Z928,(R u101 Z1934 101),Z3375,Z928⟩⟩,⟨⟨(R u71 Z320 71),Z1177,Z2373,Z3665⟩,⟨Z575,(R u124 Z1439 124),(R u56 Z2808 56),Z3978⟩,⟨Z764,Z1598,(R (R Z3179 u58 58) u64 64),Z764⟩,⟨(R Z995 u28 28),Z2117,Z3433,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1046 u5 5),(R (R u107 Z2219 107) u123 123),Z3509⟩,⟨(R u65 Z424 65),Z1225,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3803⟩,⟨Z631,Z1528,(R u57 Z2924 57),(R (R Z4073 u50 50) u114 114)⟩,⟨(R Z807 u112 112),Z1655,Z3246,(R Z807 u112 112)⟩⟩,⟨⟨(R u65 Z71 65),Z1120,(R u37 Z2291 37),Z3574⟩,⟨(R u26 Z460 26),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2647,Z3868⟩,⟨Z700,Z1558,(R (R Z3024 u43 43) u60 60),Z700⟩,⟨(R u26 Z869 26),(R u37 Z1885 37),Z3324,(R u26 Z869 26)⟩⟩,⟨⟨Z261,(R u7 Z1149 7),(R u48 Z2342 48),Z3620⟩,⟨Z525,(R Z1390 u123 123),Z2753,Z3951⟩,⟨(R u71 Z736 71),Z1583,(R u57 Z3123 57),(R u71 Z736 71)⟩,⟨Z945,(R u101 Z1939 101),Z3385,Z945⟩⟩,⟨⟨Z334,(R u56 Z1189 56),(R Z2377 u112 112),Z3708⟩,⟨Z581,Z1461,(R Z2832 u39 39),Z3990⟩,⟨(R u48 Z771 48),Z1604,(R (R Z3183 u30 30) u58 58),(R u48 Z771 48)⟩,⟨Z1002,(R Z2140 u58 58),Z3439,Z1002⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1054,Z2223,Z3519⟩,⟨Z441,(R u57 (R u26 Z1239 26) 57),(R u121 Z2529 121),Z3827⟩,⟨(R Z651 u69 69),Z1535,(R u57 Z2928 57),Z4135⟩,⟨Z811,Z1712,(R Z3260 u123 123),Z811⟩⟩,⟨⟨(R u36 Z154 36),Z1126,(R u101 Z2310 101),Z3589⟩,⟨Z473,Z1341,(R u56 (R u36 Z2666 36) 56),Z3876⟩,⟨Z704,Z1563,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z704⟩,⟨(R Z887 u50 50),(R u101 Z1901 101),Z3328,(R Z887 u50 50)⟩⟩,⟨⟨Z285,(R u71 Z1163 71),Z2346,Z3647⟩,⟨(R u107 Z538 107),Z1425,(R u56 Z2767 56),Z3959⟩,⟨(R u71 Z745 71),Z1588,(R u121 Z3137 121),(R u71 Z745 71)⟩,⟨Z956,Z2064,Z3397,Z956⟩⟩,⟨⟨(R u71 Z362 71),Z1196,(R u48 Z2392 48),Z3746⟩,⟨Z595,(R Z1471 u30 30),(R (R Z2855 u103 103) u120 120),Z4000⟩,⟨Z775,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3206 u122 122),Z775⟩,⟨Z1014,Z2156,Z3449,Z1014⟩⟩⟩,⟨⟨⟨Z61,(R Z1072 u69 69),(R u48 (R u36 Z2241 36) 48),Z3540⟩,⟨(R u26 Z450 26),(R u57 Z1248 57),Z2624,Z3831⟩,⟨Z679,Z1542,(R u121 Z2941 121),(R (R Z4156 u50 50) u114 114)⟩,⟨Z833,(R (R (R Z1759 u97 97) u100 100) u114 114),(R u124 Z3297 124),Z833⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1132 7),Z2329,Z3611⟩,⟨Z484,Z1361,(R u37 Z2703 37),Z3880⟩,⟨(R u7 Z713 7),Z1568,Z3105,(R u7 Z713 7)⟩,⟨Z917,(R u37 Z1911 37),Z3336,Z917⟩⟩,⟨⟨Z293,(R u71 Z1171 71),Z2361,Z3656⟩,⟨(R Z569 u28 28),(R u124 Z1429 124),Z2788,Z3965⟩,⟨(R u71 Z751 71),Z1592,(R u121 Z3144 121),(R u71 Z751 71)⟩,⟨Z970,(R u121 Z2096 121),Z3425,Z970⟩⟩,⟨⟨Z386,(R u56 Z1201 56),(R (R Z2432 u103 103) u112 112),Z3756⟩,⟨Z599,Z1487,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z4034⟩,⟨Z779,Z1633,Z3211,Z779⟩,⟨Z1020,(R Z2168 u122 122),Z3469,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1028,(R u107 Z2203 107),Z3488⟩,⟨(R u65 Z415 65),Z1219,(R (R u48 Z2458 48) u64 64),Z3762⟩,⟨(R Z621 u5 5),Z1497,(R u57 Z2919 57),(R (R Z4059 u50 50) u114 114)⟩,⟨Z796,Z1652,(R Z3234 u64 64),Z796⟩⟩,⟨⟨(R u65 Z68 65),Z1109,Z2276,Z3569⟩,⟨(R u26 Z456 26),(R u121 Z1279 121),(R Z2644 u123 123),Z3855⟩,⟨Z689,Z1555,(R u57 Z3010 57),Z689⟩,⟨Z859,(R (R u36 Z1839 36) u40 40),Z3321,Z859⟩⟩,⟨⟨Z184,(R u7 Z1145 7),Z2339,Z3617⟩,⟨(R (R Z515 u3 3) u43 43),Z1381,(R u101 Z2732 101),Z3939⟩,⟨(R u7 Z722 7),Z1580,(R u57 Z3116 57),(R u7 Z722 7)⟩,⟨Z932,(R u101 Z1936 101),Z3380,Z932⟩⟩,⟨⟨(R u71 Z321 71),Z1182,Z2374,Z3666⟩,⟨Z576,(R u124 Z1440 124),(R u56 Z2810 56),Z3980⟩,⟨(R u48 Z765 48),Z1601,(R (R (R Z3180 u30 30) u58 58) u64 64),(R u48 Z765 48)⟩,⟨(R Z996 u28 28),Z2124,Z3434,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1050,(R (R u107 Z2220 107) u123 123),Z3510⟩,⟨(R u65 Z430 65),(R Z1232 u120 120),(R u57 Z2499 57),Z3823⟩,⟨Z635,Z1529,(R u57 Z2925 57),Z4077⟩,⟨(R Z808 u112 112),Z1656,Z3247,(R Z808 u112 112)⟩⟩,⟨⟨Z87,Z1121,Z2299,Z3575⟩,⟨Z462,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u56 (R u36 Z2653 36) 56),Z3873⟩,⟨Z701,Z1559,(R u124 Z3095 124),Z701⟩,⟨(R u26 Z875 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3325,(R u26 Z875 26)⟩⟩,⟨⟨Z264,Z1151,(R u48 Z2343 48),Z3635⟩,⟨(R u107 Z526 107),(R Z1391 u123 123),(R u56 Z2755 56),(R (R Z3954 u50 50) u114 114)⟩,⟨(R u71 Z739 71),Z1584,(R u57 Z3124 57),(R u71 Z739 71)⟩,⟨Z947,(R u101 Z1940 101),Z3386,Z947⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1191 56),(R Z2379 u112 112),Z3710⟩,⟨Z583,(R Z1468 u30 30),Z2843,(R (R Z3993 u50 50) u114 114)⟩,⟨Z772,Z1606,(R (R (R Z3184 u30 30) u58 58) u64 64),Z772⟩,⟨Z1003,(R Z2141 u58 58),Z3443,Z1003⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1058,(R u48 (R u36 Z2234 36) 48),Z3524⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1242 26) 57),(R u121 Z2532 121),Z3828⟩,⟨Z652,Z1536,(R (R u57 Z2929 57) u58 58),Z4138⟩,⟨(R u1 Z814 1),(R u36 Z1723 36),(R Z3262 u123 123),(R u1 Z814 1)⟩⟩,⟨⟨(R u36 Z156 36),Z1127,(R u101 Z2311 101),Z3591⟩,⟨Z477,Z1358,(R u124 Z2682 124),Z3877⟩,⟨Z705,Z1564,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z705⟩,⟨Z891,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3331,Z891⟩⟩,⟨⟨Z287,(R u71 Z1165 71),Z2348,Z3651⟩,⟨(R Z540 u67 67),Z1426,(R u56 Z2768 56),Z3960⟩,⟨(R u71 Z746 71),Z1589,(R u121 Z3138 121),(R u71 Z746 71)⟩,⟨Z958,(R u57 Z2070 57),Z3412,Z958⟩⟩,⟨⟨(R u71 Z365 71),(R u56 Z1197 56),(R (R Z2408 u39 39) u43 43),Z3752⟩,⟨Z596,(R Z1472 u30 30),(R (R Z2856 u103 103) u120 120),Z4008⟩,⟨(R u48 Z776 48),(R (R Z1630 u30 30) u64 64),(R Z3207 u122 122),(R u48 Z776 48)⟩,⟨Z1016,(R Z2164 u122 122),Z3452,Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1076,(R u124 (R u107 Z2252 107) 124),Z3563⟩,⟨(R u26 Z452 26),(R u57 Z1253 57),Z2626,Z3832⟩,⟨Z680,Z1546,(R u121 Z2942 121),(R (R Z4157 u50 50) u114 114)⟩,⟨(R u65 Z840 65),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u124 Z3303 124),(R u65 Z840 65)⟩⟩,⟨⟨(R u36 Z161 36),(R u7 Z1137 7),(R u48 Z2330 48),Z3613⟩,⟨(R Z490 u90 90),(R Z1363 u28 28),(R u37 Z2710 37),Z3881⟩,⟨(R u7 Z714 7),Z1569,(R u57 Z3106 57),(R u7 Z714 7)⟩,⟨Z919,(R u37 Z1913 37),Z3337,Z919⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1172 71),Z2362,Z3658⟩,⟨(R Z570 u28 28),(R u124 Z1430 124),Z2799,Z3971⟩,⟨Z758,Z1594,(R u121 Z3149 121),Z758⟩,⟨Z971,(R u121 Z2100 121),Z3427,Z971⟩⟩,⟨⟨Z387,(R u56 Z1202 56),(R u48 Z2436 48),Z3757⟩,⟨Z602,Z1489,(R (R u56 Z2881 56) u64 64),Z4041⟩,⟨Z785,Z1634,Z3228,Z785⟩,⟨Z1021,(R Z2169 u122 122),Z3470,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1030,(R u107 Z2205 107),Z3491⟩,⟨(R u65 Z418 65),Z1220,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3763⟩,⟨(R Z625 u5 5),Z1498,(R u57 Z2921 57),Z4063⟩,⟨Z798,Z1653,(R Z3235 u64 64),Z798⟩⟩,⟨⟨(R u65 Z69 65),Z1112,(R u37 Z2278 37),Z3570⟩,⟨(R u26 Z457 26),(R u121 Z1280 121),(R Z2645 u123 123),Z3861⟩,⟨Z693,Z1556,(R u57 Z3012 57),Z693⟩,⟨Z864,(R (R u36 Z1843 36) u40 40),Z3322,Z864⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u7 Z1146 7),(R u48 Z2340 48),Z3618⟩,⟨(R (R Z519 u3 3) u43 43),Z1384,(R u101 Z2736 101),Z3943⟩,⟨(R u7 Z723 7),Z1581,(R u57 Z3117 57),(R u7 Z723 7)⟩,⟨Z935,(R u101 Z1937 101),Z3382,Z935⟩⟩,⟨⟨(R u71 Z330 71),Z1184,Z2375,Z3670⟩,⟨Z577,(R Z1441 u90 90),(R u56 Z2811 56),Z3982⟩,⟨(R u48 Z768 48),Z1602,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u48 Z768 48)⟩,⟨Z999,Z2135,Z3436,Z999⟩⟩⟩,⟨⟨⟨Z35,Z1051,(R (R u107 Z2221 107) u123 123),Z3512⟩,⟨Z436,(R Z1233 u120 120),(R u57 Z2503 57),Z3824⟩,⟨Z644,Z1530,(R u57 Z2926 57),Z4078⟩,⟨(R Z809 u112 112),Z1657,(R Z3258 u123 123),(R Z809 u112 112)⟩⟩,⟨⟨Z141,Z1122,(R u101 Z2304 101),Z3577⟩,⟨Z467,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u56 Z2654 56),Z3874⟩,⟨Z702,Z1560,(R u124 Z3096 124),Z702⟩,⟨(R u26 Z878 26),(R u101 Z1891 101),Z3326,(R u26 Z878 26)⟩⟩,⟨⟨Z267,(R u71 Z1158 71),(R u48 Z2344 48),Z3644⟩,⟨(R u107 Z529 107),(R Z1392 u123 123),(R u56 Z2757 56),Z3955⟩,⟨(R u71 Z740 71),Z1585,(R u121 Z3132 121),(R u71 Z740 71)⟩,⟨Z948,(R u101 Z1941 101),Z3390,Z948⟩⟩,⟨⟨(R u7 Z340 7),Z1193,Z2382,Z3713⟩,⟨Z586,(R Z1469 u30 30),Z2845,Z3994⟩,⟨(R u48 Z773 48),Z1614,Z3193,(R u48 Z773 48)⟩,⟨Z1006,(R Z2143 u58 58),Z3445,Z1006⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1060,(R u48 Z2236 48),Z3531⟩,⟨Z444,(R u57 (R u26 Z1244 26) 57),(R (R Z2537 u97 97) u114 114),Z3829⟩,⟨(R Z675 u30 30),Z1540,(R u121 Z2939 121),Z4139⟩,⟨(R u1 Z817 1),(R u36 Z1727 36),(R u124 Z3291 124),(R u1 Z817 1)⟩⟩,⟨⟨Z158,Z1128,(R u101 Z2317 101),Z3609⟩,⟨Z479,Z1359,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3878⟩,⟨(R u7 Z707 7),Z1565,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u7 Z707 7)⟩,⟨Z902,Z1905,Z3333,Z902⟩⟩,⟨⟨Z289,(R u71 Z1167 71),Z2349,Z3653⟩,⟨Z546,(R u124 Z1427 124),(R u56 Z2769 56),Z3961⟩,⟨(R u71 Z748 71),Z1590,(R u121 Z3142 121),(R u71 Z748 71)⟩,⟨(R Z968 u67 67),(R u57 Z2074 57),Z3415,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z366 71),Z1199,(R u107 Z2420 107),Z3753⟩,⟨Z597,Z1484,(R (R Z2857 u103 103) u120 120),(R (R Z4011 u50 50) u114 114)⟩,⟨(R u48 Z777 48),(R (R Z1631 u28 28) u64 64),(R Z3209 u122 122),(R u48 Z777 48)⟩,⟨Z1017,(R Z2166 u122 122),Z3456,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1098 u30 30),(R u107 Z2253 107),Z3564⟩,⟨Z453,(R u121 Z1274 121),Z2630,Z3833⟩,⟨Z682,(R Z1551 u90 90),(R u121 Z2943 121),Z4167⟩,⟨(R u65 Z847 65),Z1765,(R (R Z3314 u112 112) u120 120),(R u65 Z847 65)⟩⟩,⟨⟨Z178,(R u7 Z1139 7),(R u48 Z2332 48),Z3614⟩,⟨Z493,(R Z1364 u28 28),(R u37 Z2716 37),Z3882⟩,⟨(R u7 Z716 7),Z1571,(R u57 Z3110 57),(R u7 Z716 7)⟩,⟨Z922,(R u37 Z1915 37),Z3339,Z922⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1174 71),Z2365,Z3660⟩,⟨(R Z571 u28 28),Z1437,(R (R Z2802 u114 114) u120 120),(R (R Z3974 u50 50) u114 114)⟩,⟨Z761,Z1595,(R u121 Z3150 121),Z761⟩,⟨(R Z992 u28 28),(R u121 (R u107 Z2102 107) 121),Z3428,(R Z992 u28 28)⟩⟩,⟨⟨(R u1 Z389 1),Z1209,(R u48 Z2439 48),Z3758⟩,⟨Z605,Z1494,(R (R u56 (R Z2883 u40 40) 56) u64 64),(R (R Z4044 u50 50) u114 114)⟩,⟨Z787,Z1639,Z3231,Z787⟩,⟨Z1022,(R u107 Z2197 107),Z3472,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1032,(R (R u107 Z2217 107) u123 123),Z3500⟩,⟨(R u65 Z421 65),Z1222,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3764⟩,⟨Z628,Z1499,(R u57 Z2922 57),Z4070⟩,⟨Z801,Z1654,(R Z3236 u64 64),Z801⟩⟩,⟨⟨(R u65 Z70 65),Z1117,(R u37 Z2285 37),Z3572⟩,⟨(R u26 Z459 26),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2646 u123 123),Z3866⟩,⟨Z699,Z1557,(R u57 Z3014 57),Z699⟩,⟨(R u26 Z866 26),(R (R u36 Z1844 36) u40 40),Z3323,(R u26 Z866 26)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u7 Z1148 7),(R u48 Z2341 48),Z3619⟩,⟨(R u107 Z523 107),(R Z1389 u123 123),Z2748,Z3945⟩,⟨(R u71 Z733 71),Z1582,(R u57 Z3118 57),(R u71 Z733 71)⟩,⟨(R Z940 u3 3),(R u101 Z1938 101),Z3384,(R Z940 u3 3)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1187,(R Z2376 u112 112),Z3707⟩,⟨Z578,Z1447,(R u56 Z2815 56),Z3984⟩,⟨Z770,Z1603,(R (R Z3182 u30 30) u64 64),Z770⟩,⟨Z1001,(R Z2138 u58 58),Z3437,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1053,(R (R u107 Z2222 107) u123 123),Z3515⟩,⟨Z440,Z1235,(R u121 Z2525 121),Z3826⟩,⟨(R Z647 u69 69),Z1534,(R u57 Z2927 57),(R (R Z4134 u50 50) u114 114)⟩,⟨(R Z810 u112 112),Z1658,(R Z3259 u123 123),(R Z810 u112 112)⟩⟩,⟨⟨Z152,Z1123,(R u101 Z2307 101),Z3579⟩,⟨Z470,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u36 Z2657 36),Z3875⟩,⟨Z703,Z1562,(R u124 Z3097 124),Z703⟩,⟨(R u26 Z881 26),(R u101 Z1892 101),Z3327,(R u26 Z881 26)⟩⟩,⟨⟨(R Z272 u5 5),(R u71 Z1161 71),(R u48 Z2345 48),Z3645⟩,⟨(R u107 Z535 107),(R Z1393 u123 123),Z2762,Z3958⟩,⟨(R u71 Z742 71),Z1586,(R u121 Z3136 121),(R u71 Z742 71)⟩,⟨Z952,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3395,Z952⟩⟩,⟨⟨(R Z360 u40 40),(R u56 Z1195 56),(R u48 Z2385 48),Z3733⟩,⟨Z594,(R Z1470 u30 30),(R (R Z2853 u103 103) u120 120),Z3997⟩,⟨(R u48 Z774 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3205 u122 122),(R u48 Z774 48)⟩,⟨Z1012,Z2150,Z3446,Z1012⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1067,(R u36 Z2238 36),Z3534⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1245 26) 57),Z2594,Z3830⟩,⟨(R Z678 u30 30),Z1541,(R u121 Z2940 121),(R (R Z4153 u50 50) u114 114)⟩,⟨(R u1 Z821 1),(R (R Z1737 u33 33) u50 50),Z3294,(R u1 Z821 1)⟩⟩,⟨⟨(R u36 Z159 36),Z1129,Z2325,Z3610⟩,⟨Z481,Z1360,Z2700,Z3879⟩,⟨(R u7 Z710 7),Z1566,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z710 7)⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 Z1910 37),Z3335,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z290,(R u71 Z1169 71),Z2354,Z3654⟩,⟨Z550,Z1428,Z2773,Z3963⟩,⟨(R u71 Z749 71),Z1591,(R u121 Z3143 121),(R u71 Z749 71)⟩,⟨(R Z969 u67 67),(R u121 (R u107 Z2093 107) 121),Z3424,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z368 71),(R u56 Z1200 56),(R u107 Z2427 107),Z3754⟩,⟨Z598,Z1485,(R u56 Z2860 56),Z4015⟩,⟨(R u48 Z778 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3210 u122 122),(R u48 Z778 48)⟩,⟨Z1018,(R Z2167 u122 122),Z3458,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1102 u30 30),(R u124 (R u107 Z2259 107) 124),Z3566⟩,⟨(R u26 Z454 26),(R u121 Z1276 121),Z2636,Z3853⟩,⟨Z685,Z1553,(R u121 Z2944 121),Z685⟩,⟨(R u65 Z849 65),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3317,(R u65 Z849 65)⟩⟩,⟨⟨Z179,(R u7 Z1141 7),(R u48 Z2333 48),Z3615⟩,⟨Z496,(R Z1365 u28 28),Z2722,Z3883⟩,⟨(R u7 Z719 7),Z1572,(R u57 Z3111 57),(R u7 Z719 7)⟩,⟨Z926,(R u101 Z1933 101),Z3341,Z926⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1175 71),Z2372,Z3663⟩,⟨(R Z572 u28 28),(R u124 Z1438 124),Z2806,Z3975⟩,⟨(R u48 Z762 48),Z1597,Z3158,(R u48 Z762 48)⟩,⟨(R Z994 u28 28),(R u121 (R u107 Z2106 107) 121),Z3432,(R Z994 u28 28)⟩⟩,⟨⟨(R u1 Z392 1),Z1210,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3759⟩,⟨Z609,Z1495,(R (R u56 (R Z2884 u40 40) 56) u64 64),Z4048⟩,⟨Z790,Z1641,(R Z3232 u64 64),Z790⟩,⟨Z1023,(R u107 Z2198 107),Z3477,Z1023⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076739 ok2076739)
