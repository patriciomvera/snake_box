import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2471050 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469310492) (lf 155653) (lf 155653)) (lf 29139809902627) (lf 9445602264933595545760) (lf 1908841)) (node (node (lf 385041) (lf 1597519) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 17248919785)) (node (lf 12282175639) (lf 3691405347) (lf 6510288921) (lf 9445881521099734106302)) (node (lf 6375858207) (lf 1126004373065121946) (lf 436899747296051232) (lf 3227973))) (node (node (node (lf 2483101701) (lf 12885426216) (lf 2483101701) (lf 2483101701)) (lf 99517413499043) (lf 125907571875973) (lf 1925227)) (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 130303739076749) (lf 13758931085) (lf 2056439)) (node (lf 396334361072549896) (lf 3557064724) (lf 8255168603) (lf 3285391)) (node (lf 53328528793625) (lf 35738356211743) (lf 9445746397716005126304) (lf 3277139))) (node (node (node (lf 1630343) (lf 123156845821996) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 3837319128084159971336) (lf 7315693613)) (node (lf 7674638256168252833928) (lf 11879702695) (lf 53331750363153) (lf 17114783927)) (node (lf 10537361555) (lf 531454995955236886) (lf 15101305051) (lf 3293455)) (node (lf 123705863954589) (lf 140200686117039) (lf 1876069) (lf 3252619))) (node (node (node (lf 900803498022609030) (lf 109963377180726) (lf 900803498022609030) (lf 900803498022609030)) (lf 26940786647049) (lf 8560262142083443769480) (lf 16040943847)) (node (lf 29139004465157) (lf 35737416605713) (lf 1769668) (lf 8188166236)) (node (lf 121508719763613) (lf 106115288719513) (lf 17114603743) (lf 3211559)) (node (lf 8265006124671624741008) (lf 106115691389105) (lf 61029808136231) (lf 15436144742)))) (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 55528894275619) (lf 1614019) (lf 7047274569)) (node (node (lf 647215) (lf 15436636262) (lf 647215) (lf 647215)) (lf 59926672416781) (lf 5436448781) (lf 1153052362330144944)) (node (lf 1253401) (lf 12148170915) (lf 1777817) (lf 9408965512754617893054)) (node (lf 12819112095) (lf 12953559213) (lf 123710025179345) (lf 3342663))) (node (node (node (lf 4630683653) (lf 1695784) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 8412634141899923931268) (lf 16040960235)) (node (node (lf 3288473609) (lf 125359358771296) (lf 3288473609) (lf 3288473609)) (lf 8707709974640019669132) (lf 1695823) (lf 2056371)) (node (lf 119309428072601) (lf 103366442524850) (lf 16846151899) (lf 3178761)) (node (lf 53328528777241) (lf 69823216672815) (lf 6913040483) (lf 3277151))) (node (node (node (lf 40134925950981) (lf 100067638165556) (lf 40134925950981) (lf 40134925950981)) (lf 127005338427555) (lf 128106595147973) (lf 15906726061)) (node (lf 5570207763) (lf 12819226795) (lf 114912724066449) (lf 2056315)) (node (lf 14698143899) (lf 105015777091735) (lf 15101304989) (lf 3227925)) (node (lf 88521223381137) (lf 17114325175) (lf 486445941139456036) (lf 10470088732))) (node (node (node (lf 86321394720901) (lf 125356540198966) (lf 86321394720901) (lf 86321394720901)) (lf 468396903785332744) (lf 745551) (lf 16040911023)) (node (lf 10182836931263069331460) (lf 106114751783085) (lf 14967054487) (lf 884828)) (node (lf 8117414157133615939724) (lf 105565532897432) (lf 140202699612319) (lf 3195179)) (node (lf 3422871587) (lf 141300197744801) (lf 4353927054535982366758) (lf 94568200896536)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 29139809902597) (lf 55530505183301) (lf 7047258153)) (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 486415151055323148) (lf 6241755149) (lf 1153051262549885104)) (node (lf 18143619768329) (lf 12282388627) (lf 15101272217) (lf 17248821441)) (node (lf 14966579355) (lf 12684992669) (lf 123709890961617) (lf 3260747))) (node (node (node (lf 13221568645) (lf 17046683688) (lf 13221568645) (lf 13221568645)) (lf 1026915284114751620) (lf 15503794375) (lf 16040943787)) (node (node (lf 5436219409) (lf 139653278580836) (lf 5436219409) (lf 5436219409)) (lf 4228259887) (lf 909391) (lf 1040503)) (node (lf 972878685320454294) (lf 1499191) (lf 1810525) (lf 3178765)) (node (lf 53328528744465) (lf 11732696719070564040734) (lf 6913024035) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 12080242740) (lf 40134926082057) (lf 40134926082057)) (lf 1035923583015338118) (lf 128107132035269) (lf 15906480301)) (node (lf 12013756563) (lf 16040583343) (lf 14027399313) (lf 8523833451)) (node (lf 51129505521677) (lf 7010591510958326464662) (lf 1826911) (lf 3227927)) (node (lf 123705863938193) (lf 140200551833759) (lf 128108474179749) (lf 12214919222))) (node (node (node (lf 112711552868493) (lf 109964048269376) (lf 112711552868493) (lf 112711552868493)) (lf 1342130966160048171) (lf 1679555) (lf 9372022478413690945710)) (node (lf 1252017190694215698) (lf 12953460909) (lf 135254830153926) (lf 572024230805094494)) (node (lf 2214846487) (lf 12819259547) (lf 53332690051153) (lf 3309873)) (node (lf 12013838499) (lf 106115557105825) (lf 131407143526567) (lf 13087473688)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 55528894341157) (lf 13758963909) (lf 128108608659657)) (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 15906513101) (lf 1007667)) (node (lf 48930482233365) (lf 29140480991253) (lf 6376104027) (lf 3195139)) (node (lf 1318945) (lf 103915996946589) (lf 141302345441441) (lf 3211601))) (node (node (node (lf 882795696314450053) (lf 13087637548) (lf 882795696314450053) (lf 882795696314450053)) (lf 56627600613411) (lf 40136939708425) (lf 7315742821)) (node (lf 10805715081) (lf 4228243495) (lf 1958095) (lf 8523800631)) (node (lf 1270064574955225115) (lf 34638307581975) (lf 6510321741) (lf 3162383)) (node (lf 87046200935750735069642768) (lf 17114341567) (lf 15772475619) (lf 3260783))) (node (node (node (lf 110511187370117) (lf 126455917625396) (lf 110511187370117) (lf 110511187370117)) (lf 57727112241189) (lf 8560262142083443769540) (lf 69826438324327)) (node (lf 29139004465171) (lf 35737416622125) (lf 185823505571858) (lf 2089211)) (node (lf 414348759850450956) (lf 9076653869361651826838) (lf 12913288357382577569822) (lf 3277083)) (node (lf 123708011454617) (lf 4362584112) (lf 1062975421309026468) (lf 1105999))) (node (node (node (lf 918820095555379332) (lf 125357211287616) (lf 918820095555379332) (lf 918820095555379332)) (lf 15772000427) (lf 1925327) (lf 17248936169)) (node (lf 100615582834835) (lf 1466419) (lf 135254830006422) (lf 572022031244836926)) (node (lf 4228112411) (lf 16845725851) (lf 436900847076180048) (lf 3277119)) (node (lf 15235113123) (lf 141300197695649) (lf 8781695141208057757862) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 286725) (lf 286725)) (lf 55528088969251) (lf 9445602264933595480224) (lf 7047274597)) (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 1417261) (lf 1679437) (lf 15638077617)) (node (lf 12282159251) (lf 3691405331) (lf 5973286937) (lf 9445881521099733975230)) (node (lf 3468267126628559306774) (lf 1126003272882405530) (lf 123710025212113) (lf 3342661))) (node (node (node (lf 4630585349) (lf 1597480) (lf 4630585349) (lf 4630585349)) (lf 125905692565667) (lf 15369609413) (lf 7449976939)) (node (node (lf 2214731789) (lf 15436734566) (lf 2214731789) (lf 2214731789)) (lf 6936768500368374268044) (lf 15906611405) (lf 2023651)) (node (lf 396334361072533512) (lf 101716973740197) (lf 14967087323) (lf 3293443)) (node (lf 53330676293663) (lf 69823350956087) (lf 9445746397715736690848) (lf 3277149))) (node (node (node (lf 1122313) (lf 125355869110316) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 3837319128084159954952) (lf 7315497005)) (node (lf 1204243) (lf 12819243183) (lf 12396576851988690042896) (lf 2023655)) (node (lf 120407060603027) (lf 531458844581478422) (lf 123709890977949) (lf 3326223)) (node (lf 106113677910169) (lf 140200686117023) (lf 59930162520101) (lf 3187075))) (node (node (node (lf 9887797112474236461060) (lf 12214460470) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 216195324652584968) (lf 8560262142083443753096) (lf 17114718443)) (node (lf 10182728842672787832836) (lf 35737416572945) (lf 1802436) (lf 999532)) (node (lf 846764701413228684) (lf 106115288703129) (lf 15101321375) (lf 3227943)) (node (lf 1335331) (lf 106115691389089) (lf 4353927054535982596166) (lf 17046757502)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 29140078370853) (lf 1630403) (lf 7047274537)) (node (node (lf 1216014783430770704) (lf 17047249022) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 59926403915789) (lf 6241755205) (lf 1071986469257216176)) (node (lf 18143619768341) (lf 12148170899) (lf 15101272265) (lf 17249067233)) (node (lf 14966595743) (lf 12953559197) (lf 141302345490649) (lf 3162443))) (node (node (node (lf 4630814725) (lf 15033172008) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 1630279) (lf 16846266603)) (node (node (lf 5435957257) (lf 126458870415456) (lf 5435957257) (lf 5435957257)) (lf 8707709976289488437388) (lf 663631) (lf 1859763)) (node (lf 119309428007049) (lf 101167217918116) (lf 14967070875) (lf 3211529)) (node (lf 35736342732817) (lf 69823216672799) (lf 7181475939) (lf 3318163))) (node (node (node (lf 22541666230281) (lf 105565196386356) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 110514274869385) (lf 130307900350637)) (node (lf 5570224147) (lf 16040452267) (lf 15101206733) (lf 1040507)) (node (lf 14698111123) (lf 101717107859607) (lf 123709890863261) (lf 3277077)) (node (lf 106113677893785) (lf 17114325167) (lf 468429893160960036) (lf 1105960))) (node (node (node (lf 95117487743109) (lf 126456051843126) (lf 95117487743109) (lf 95117487743109)) (lf 468400752277372936) (lf 876623) (lf 17114718383)) (node (lf 1237015) (lf 11879702701) (lf 14564253847) (lf 2089087)) (node (lf 990895282651873420) (lf 105565532881048) (lf 17114587295) (lf 3178801)) (node (lf 3615787041520735256611) (lf 106115557171377) (lf 135805726957799) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 55528894308389) (lf 55530236715013) (lf 57731139051561)) (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 97318390292645) (lf 7315496973) (lf 1007735)) (node (lf 48930482233367) (lf 1466531) (lf 14564270233) (lf 141304291655872)) (node (lf 12819095703) (lf 106115557138605) (lf 141302345474257) (lf 3293515))) (node (node (node (lf 11074117765) (lf 98967589650476) (lf 11074117765) (lf 11074117765)) (lf 1026919682161262724) (lf 8486430125394151096454) (lf 15772442795)) (node (node (lf 2951695242168969035784) (lf 139653412798566) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449485359) (lf 1712335) (lf 974951)) (node (lf 972878684850667656) (lf 34638307680295) (lf 6510321755) (lf 3195149)) (node (lf 53330676293657) (lf 12953575607) (lf 15504023779) (lf 3244397))) (node (node (node (lf 9740205143287027277828) (lf 13893009460) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 1035927981061849222) (lf 128107668906181) (lf 130307497500845)) (node (lf 97866870866067) (lf 8781505959783715651750) (lf 15101206673) (lf 8523833435)) (node (lf 144131132739452940) (lf 9076653869361651925158) (lf 69825498701915) (lf 3277079)) (node (lf 123708011454621) (lf 9371810785588483047582) (lf 1062977070778040516) (lf 12886007872))) (node (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 11745468587) (lf 1794253) (lf 17248936173)) (node (lf 1252030385236410391) (lf 11879686289) (lf 122060287819926) (lf 572024230805094462)) (node (lf 4228128799) (lf 12819194011) (lf 53332690051105) (lf 3326257)) (node (lf 15235063971) (lf 141300197728433) (lf 131407143297191) (lf 109961363914776)))) (node (node (node (node (lf 1089541) (lf 11543085096) (lf 1089541) (lf 1089541)) (lf 55528357404677) (lf 125907840344261) (lf 15638257865)) (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 14027432077) (lf 811091)) (node (lf 144128933447761928) (lf 3557179428) (lf 6241869907) (lf 3227907)) (node (lf 35736342749213) (lf 864795044384964764) (lf 9445746397716005191888) (lf 3244369))) (node (node (node (lf 1122439) (lf 109962706092076) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 3837319128084159971396) (lf 59930565189677)) (node (lf 11879587985) (lf 7449468967) (lf 1712209) (lf 7986798647)) (node (lf 1270064574955216914) (lf 279253416822489110) (lf 6510321693) (lf 3211535)) (node (lf 87046201075363972919820304) (lf 106115691372719) (lf 15504007331) (lf 3285391))) (node (node (node (lf 110511187435657) (lf 139650057355316) (lf 110511187435657) (lf 110511187435657)) (lf 26940786663433) (lf 7969930299079227113608) (lf 69826438291503)) (node (lf 15944596496389) (lf 35737416622121) (lf 14832836805) (lf 2056427)) (node (lf 88521223397517) (lf 9076653868811560468630) (lf 15101321435) (lf 3178785)) (node (lf 123708011454609) (lf 4362584096) (lf 1062977070777794724) (lf 1695879))) (node (node (node (lf 918828891648401540) (lf 126456722931776) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452195) (lf 1794243) (lf 16040927409)) (node (lf 10268893331) (lf 3691421747) (lf 1777753) (lf 141304358756543)) (node (lf 6375596059) (lf 855787295240175770) (lf 436900847076180000) (lf 3350935)) (node (lf 8338730055520019054755) (lf 141300197630113) (lf 9076843046387410583718) (lf 125354526933016))))) (node (node (node (node (node (lf 141839281831940) (lf 98966515908636) (lf 141839281831940) (lf 141839281831940)) (lf 29140078338083) (lf 9445602264933327044768) (lf 57731273498697)) (node (node (lf 385055) (lf 15033983072) (lf 385055) (lf 385055)) (lf 26941055082509) (lf 6241787981) (lf 17248690353)) (node (lf 12282224791) (lf 12282405043) (lf 1843417) (lf 9445881521099197104318)) (node (lf 10805829787) (lf 1126004372394033306) (lf 141302345490653) (lf 3211591))) (node (node (node (lf 1409392645) (lf 13422362664) (lf 1409392645) (lf 1409392645)) (lf 125906229436579) (lf 13758931077) (lf 7315742819)) (node (node (lf 3288473613) (lf 17046683727) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488486564) (lf 14832738445) (lf 2023603)) (node (lf 101715094462601) (lf 103916265447589) (lf 16846135515) (lf 3326211)) (node (lf 18143888220177) (lf 69823350956079) (lf 9445746396616225063072) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 126455380754476) (lf 22541666164741) (lf 22541666164741)) (lf 10846928735012546469922) (lf 114912455614661) (lf 13429720636300764741676)) (node (lf 1543675923) (lf 16040468655) (lf 12396644407632502292496) (lf 16577781943)) (node (lf 14698127515) (lf 101717107957927) (lf 14832853149) (lf 3178773)) (node (lf 123705863954585) (lf 12819292335) (lf 59930162274341) (lf 3219847))) (node (node (node (lf 9887797121270329483268) (lf 13893025846) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 468400752277372964) (lf 647245) (lf 16040943791)) (node (lf 10182836929063844724740) (lf 11215841098488869093392) (lf 14765719748) (lf 999516)) (node (lf 990879889489084556) (lf 105565532897460) (lf 140202833862815) (lf 3309863)) (node (lf 2617548835) (lf 141300197744825) (lf 4353927054535982596134) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 24741763391493) (lf 1859779) (lf 57731273269289)) (node (node (lf 1187975) (lf 13422420040) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 7315497029) (lf 1153052362329948336)) (node (lf 13745439023113) (lf 1499315) (lf 14564270233) (lf 17249067201)) (node (lf 10671579287) (lf 12685058221) (lf 123710025179297) (lf 3195211))) (node (node (node (lf 9463472261) (lf 15301640232) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 179225630408775) (lf 15906726059)) (node (node (lf 3288604689) (lf 139653010145376) (lf 3288604689) (lf 3288604689)) (lf 1433647) (lf 647239) (lf 137455464104114)) (node (lf 828750302635278472) (lf 103366241173668) (lf 16846119067) (lf 3227913)) (node (lf 53330676293661) (lf 11732417495893667069982) (lf 6778806307) (lf 3342687))) (node (node (node (lf 40133852274697) (lf 13087703092) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 119311039013063) (lf 15906676941)) (node (lf 3025491222364862709779) (lf 12819226791) (lf 14027432081) (lf 1007723)) (node (lf 981871590655615122) (lf 135802102669463) (lf 14832738461) (lf 3326229)) (node (lf 123705863938201) (lf 17114325151) (lf 486445941139210276) (lf 11543830572))) (node (node (node (lf 95118293082253) (lf 139650191573046) (lf 95118293082253) (lf 95118293082253)) (lf 468400752277356552) (lf 1486246157188972620) (lf 140203773485287)) (node (lf 30238247673875) (lf 12953460911) (lf 16577667223) (lf 69827243663455)) (node (lf 990895282853224588) (lf 12819341491) (lf 9371954918371161129118) (lf 3211569)) (node (lf 11208532131) (lf 106115557171361) (lf 131407277777095) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 55528088969221) (lf 1459208065542299652) (lf 7047028777)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 14027432133) (lf 974899)) (node (lf 48929945346057) (lf 1466515) (lf 123709622395033) (lf 3162371)) (node (lf 14966579351) (lf 106115557138589) (lf 123709890896033) (lf 3342667))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (lf 1368103) (lf 1646665) (lf 9224444023324234498218)) (node (lf 10805715085) (lf 4228243499) (lf 1695943) (lf 974903)) (node (lf 972878685320454280) (lf 34638307680279) (lf 53332555816989) (lf 3260685)) (node (lf 53330676293649) (lf 12953575599) (lf 15772459235) (lf 3211631))) (node (node (node (lf 9740205152083120300036) (lf 123157382692916) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 26940786663461) (lf 128106595131529) (lf 1067481769849749676)) (node (lf 15944596496403) (lf 1450033) (lf 8265082710607389065360) (lf 17114816747)) (node (lf 414348759850500116) (lf 9076653869361651925142) (lf 69825498701855) (lf 3326231)) (node (lf 106113677861009) (lf 1581121) (lf 1062977070778040484) (lf 1597575))) (node (node (node (lf 112710479093893) (lf 13893107776) (lf 112710479093893) (lf 112710479093893)) (lf 11611234467) (lf 1925325) (lf 16040960209)) (node (lf 1252030385236402194) (lf 12953460881) (lf 135254830153878) (lf 572024230804963390)) (node (lf 6375612447) (lf 16845889691) (lf 53332555800609) (lf 3211583)) (node (lf 11476983971) (lf 106115288670369) (lf 9076870068535266394310) (lf 10201194520)))) (node (node (node (node (lf 872488965) (lf 12080021544) (lf 872488965) (lf 872488965)) (lf 55528894275589) (lf 15369576645) (lf 15638241481)) (node (node (lf 1695919) (lf 15301640271) (lf 1695919) (lf 1695919)) (lf 130304812884139) (lf 14832738501) (lf 811059)) (node (lf 396334361072549908) (lf 3557179412) (lf 8255152219) (lf 3252619)) (node (lf 53328528793629) (lf 1564735) (lf 8302034753247350751392) (lf 3342673))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 3246987285079943315464) (lf 7315742765)) (node (lf 14027071633) (lf 7449600047) (lf 53331750395977) (lf 17114783975)) (node (lf 10671595675) (lf 531458844581576742) (lf 6241755165) (lf 3244303)) (node (lf 88521357631641) (lf 106115691372703) (lf 15772442787) (lf 3309935))) (node (node (node (lf 900799099506311300) (lf 105565330604086) (lf 900799099506311300) (lf 900799099506311300)) (lf 57727649128487) (lf 8560226109437932765320) (lf 13503516619794991923246)) (node (lf 29139004497941) (lf 35737416605737) (lf 14765719748) (lf 2056411)) (node (lf 121506840682651) (lf 106115288719541) (lf 140202833862875) (lf 3244321)) (node (lf 7084274890716363292816) (lf 35738289045536) (lf 1892455) (lf 15033491552))) (node (node (node (lf 918828892453707908) (lf 139650862661696) (lf 918828892453707908) (lf 918828892453707908)) (lf 15772016811) (lf 1925315) (lf 17248936145)) (node (lf 100615985504407) (lf 3557187619) (lf 6510288969) (lf 140203773386943)) (node (lf 4228112407) (lf 1126004373065187498) (lf 436900847076114464) (lf 3178821)) (node (lf 1351717) (lf 7121298999747529801888) (lf 9076870068535266164902) (lf 126454038577176))))) (node (node (node (node (node (lf 1106053) (lf 100066027552796) (lf 1106053) (lf 1106053)) (lf 55528357404707) (lf 9445602263833815416992) (lf 57731273498665)) (node (node (lf 647199) (lf 15302418532) (lf 647199) (lf 647199)) (lf 59926672416805) (lf 7315529805) (lf 1153052362330144976)) (node (lf 6715326495144419672198) (lf 1482931) (lf 1777865) (lf 9445881518900173848766)) (node (lf 10805829783) (lf 12953559221) (lf 123710025212065) (lf 3227975))) (node (node (node (lf 2483200005) (lf 647208) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 15369543813) (lf 8255283307)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 2056419)) (node (lf 119309428007063) (lf 846777897163571364) (lf 14832853147) (lf 3350935)) (node (lf 35736342732825) (lf 69823350956063) (lf 1859683) (lf 3244383))) (node (node (node (lf 40133852209157) (lf 139649520484396) (lf 40133852209157) (lf 40133852209157)) (lf 10847144912193109418018) (lf 119310502125765) (lf 15906726117)) (node (lf 3422724115) (lf 11745452199) (lf 14027432137) (lf 2023607)) (node (lf 10671579283) (lf 105015777091751) (lf 15101305037) (lf 3195157)) (node (lf 123708011454623) (lf 12819292319) (lf 486445941139456068) (lf 10201653272))) (node (node (node (lf 9887797121271134789636) (lf 123157516910646) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3837138962656239321096) (lf 745549) (lf 17114718439)) (node (lf 10182836931262867980292) (lf 11215908654132681342992) (lf 14967054535) (lf 8188166236)) (node (lf 990895282853224602) (lf 101717040857240) (lf 17114587355) (lf 3326247)) (node (lf 6644080675) (lf 141300197744817) (lf 4353900032388126785574) (lf 10200875032)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 1613893) (lf 7047258185)) (node (node (lf 1302673) (lf 13893173320) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 7315628109) (lf 1153052362061512880)) (node (lf 48929945346069) (lf 12282388643) (lf 15101272265) (lf 141304358772929)) (node (lf 12819095707) (lf 12685058205) (lf 123710025113761) (lf 3244363))) (node (node (node (lf 11074084997) (lf 15435874344) (lf 11074084997) (lf 11074084997)) (lf 810742502000967812) (lf 179227241070663) (lf 16846282987)) (node (node (lf 5436088337) (lf 126459138850916) (lf 5436088337) (lf 5436088337)) (lf 3288719399) (lf 778319) (lf 2023543)) (node (lf 972865490711134344) (lf 103366442524836) (lf 1126021967399051418) (lf 3326217)) (node (lf 35736342700049) (lf 11732696719620923834398) (lf 7181492323) (lf 3178861))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (lf 819750800901554310) (lf 119311039013061) (lf 15906676909)) (node (lf 10403111059) (lf 16040452263) (lf 15101206729) (lf 1007707)) (node (lf 1286173) (lf 105015642742935) (lf 1008927827197264028) (lf 3211543)) (node (lf 106113677893777) (lf 140200551833775) (lf 128108474425541) (lf 12080701492))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 1400875) (lf 1695949) (lf 140203773452463)) (node (lf 30238650343447) (lf 106114751766673) (lf 14966907031) (lf 69826438225983)) (node (lf 1302559) (lf 12685041819) (lf 1843297) (lf 3244337)) (node (lf 11476967587) (lf 141300197728441) (lf 128108608413863) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 126454307012636) (lf 1597603) (lf 1597603)) (lf 29140078338053) (lf 1459221259950268420) (lf 15638257893)) (node (node (lf 1433735) (lf 139651399532616) (lf 1433735) (lf 1433735)) (lf 103915460059301) (lf 14832771277) (lf 1007715)) (node (lf 18143619751945) (lf 1482805) (lf 1794139) (lf 3187075)) (node (lf 14966841503) (lf 106115557073053) (lf 123709622460577) (lf 3178833))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 30239321546787) (lf 44535120453701) (lf 1941613)) (node (lf 14026940557) (lf 7449468971) (lf 1827023) (lf 8523800679)) (node (lf 1269787) (lf 30239992635415) (lf 6241869853) (lf 3326221)) (node (lf 87045020344130017658339344) (lf 12953575583) (lf 15369789603) (lf 3244399))) (node (node (node (lf 84122371432581) (lf 125356405981236) (lf 84122371432581) (lf 84122371432581)) (lf 22542605918217) (lf 128107668906121) (lf 1957999)) (node (lf 29138736029715) (lf 26941189365801) (lf 6107586579) (lf 17114816731)) (node (lf 414348759850500108) (lf 9076626847213796245654) (lf 12913153249393756454942) (lf 3195163)) (node (lf 123705863905425) (lf 35738356162593) (lf 1044961022799544484) (lf 13422878792))) (node (node (node (lf 112711552966797) (lf 123158187999296) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 1794255) (lf 16040960177)) (node (lf 87421443301523) (lf 864788446912544912) (lf 135254427353238) (lf 572024230268092478)) (node (lf 2080595991) (lf 12013887643) (lf 53332555735073) (lf 3244351)) (node (lf 12013854883) (lf 141300197695665) (lf 9076870068535266394278) (lf 13892780056)))) (node (node (node (node (lf 1409359877) (lf 12214255656) (lf 1409359877) (lf 1409359877)) (lf 88255274378863047984037892) (lf 13490495621) (lf 128108541542600)) (node (node (lf 927837191354318982) (lf 15302516836) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 15906480325) (lf 549504032302579762)) (node (lf 396330512580509704) (lf 29140413874196) (lf 6376087635) (lf 3260675)) (node (lf 35736342749209) (lf 35738356211759) (lf 9445746397716005191840) (lf 3227987))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 3837319124235667931144) (lf 7315693645)) (node (lf 14027202705) (lf 11879702699) (lf 53331750395921) (lf 2089207)) (node (lf 120407194837147) (lf 531458844581576726) (lf 12839366271999406604316) (lf 3260687)) (node (lf 106113677910173) (lf 140200686117047) (lf 8634112179769926238370) (lf 3342703))) (node (node (node (lf 900803497552822404) (lf 13087719478) (lf 900803497552822404) (lf 900803497552822404)) (lf 57727112241161) (lf 8560262138234951729288) (lf 13503584176538449985582)) (node (lf 29138736029701) (lf 26941055115281) (lf 1802456) (lf 8255283293)) (node (lf 121506840682637) (lf 101717107974297) (lf 123710025195679) (lf 3178789)) (node (lf 8265006124671624773776) (lf 4362469408) (lf 61029942616103) (lf 15301927012))) (node (node (node (lf 253969) (lf 13423370312) (lf 253969) (lf 253969)) (lf 15771984035) (lf 1925339) (lf 16040730801)) (node (lf 10671562903) (lf 3557187603) (lf 53332287234073) (lf 9445881521099734106334)) (node (lf 6375596055) (lf 1126004373065187482) (lf 436900846807679008) (lf 3195205)) (node (lf 24741763391523) (lf 9445602264933595545776) (lf 9076870067985174806694) (lf 139648178307096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcf245ac41d09b9 0x22de11f85e50d3a 0x27a23ec47d0031 0xa9a45cc1d10382) (w 0x187a45dc39106e6 0x1f0c3b548bd8452 0x22fe04582e50e72 0x1c9600287270e49)) (q (w 0x1b8a460c2d507b1 0x1f043c748c38c6e 0x2316002846d0e36 0xc72463c0eb067d) (w 0x1c7438d48c985f6 0x1f1439d471b800a 0x1c76002808b0e32 0x8c600480130461))) (q (q (w 0x16a4465c20f0b91 0x233e0d683da919b 0xf6a468c4d30b41 0x84c18d48d38366) (w 0x22de35d88b691ab 0x235e32782290ba9 0x1b9a46cc23f0679 0x27a46dc5310c6e)) (q (w 0x137a46ec1c703b6 0x86418d48df8a62 0x238e03680c091c3 0xc6a472c20b0635) (w 0x14ec2bd48e783fa 0x22c393874291d3 0xaaa3a1c7890e4f 0x14c437448eb80da)))) (q (q (q (w 0xd02477c63711db 0x23c635d85e50d3a 0x1ca2479c38f0659 0x22c02a87390f86) (w 0x23d630588948e53 0x168247bc1d7013d 0x8fc2f248f98cea 0x23f62a886f091f7)) (q (w 0x41a47fc1a707bd 0xca2480c18d019e 0x152426f49038616 0x241e20784e0920b) (w 0x11b439d87c50f19 0x6440a649098116 0x24362de86ac9217 0x215a487c3631041))) (q (q (w 0x76445449118c3a 0x133c2d2491390f2 0x16a430185ca922b 0x24662af852e922f) (w 0x1d5a3b4c7c50ed1 0x1d5e09d874f0f8a 0xc9a48dc1d9025d 0xee41bf491d8612)) (q (w 0x24860c4809e923f 0x1a941ac42c38586 0x24961db809e9247 0x1ad4493c2fb0679) (w 0xefc36087009253 0x24b617d831e9257 0xdfa497c41d0bad 0x24ce1aa89318d42))))) (q (q (q (q (w 0x24d636586410dc5 0x24de21886c309ed 0x174a49cc2210659 0xb2404f493b8b66) (w 0xc541898018927b 0x25061d98354927f 0x250e1e083c3013d 0xd524a2c6410dd1)) (q (w 0x169c2e549478792 0xe0c0c4893c9293 0xed4492493d86fe 0x4f41e38932924b) (w 0x9d41c1494b861a 0x253e35f8702929b 0xf3404f49518ac2 0x1b041aa49538796))) (q (q (w 0x255e1e2837c92ab 0x11b24acc38d06fd 0x16dc2ea495b8f1a 0x257e0a080d292bb) (w 0x138a4b0c41d0ba5 0x9cc4ab49638a62 0x4f41e3837e92af 0x1b924b2c957013e)) (q (w 0x18dc15349678d32 0x1a5434c86f492d3 0x1be434986f692d7 0x644295856c8def) (w 0x95c0f282448df3 0x25b636586e284af 0x17224b7c7c50e31 0x10c427b49718b52)))) (q (q (q (w 0x1e2c23649738202 0xb1404f47178e2e 0x134c2d149758176 0xbd4176809e92ef) (w 0x25ee353870092f3 0x117e02c841f08bd 0x25f632385b50ba5 0x27a4bfc3a307b1)) (q (w 0x18642eb498181fa 0x1d124c1c5b3083a 0x1407187150f86 0x261e05d809e930b) (w 0x1de639f87bb0ef1 0xc9a1d8c08b0762 0xd8c4c4c387060e 0x2636293814c9317))) (q (q (w 0x263e18683b306fd 0x264611f860d04d1 0x9924c9c18d0299 0x1b8a4cac607047e) (w 0x23624cbc5c90d2e 0x18642fd48d98d76 0x26662d986c30862 0x172247bc1c511ed)) (q (w 0x175a4cdc6e70d2e 0x140c08f44218842 0x141c26e499d80a2 0x1dc155499f8832) (w 0x11b439087909343 0x9b23c8c7a30e43 0x108c2ec47a3841a 0x26960fe831e9347)))))) (q (q (q (q (q (w 0x48a4d3c6b31165 0x26ae0d489a980a2 0x13da4d6c10106a9 0x69c1ed49af8202) (w 0x1e3e3c7846c9363 0xd5a4d9c6b510d9 0x185c2ea49b58206 0x26e616e826c936f)) (q (w 0xf7a4ddc2290659 0xb741ef49bd835a 0x27062d485e2937f 0x26aa39dc73b0115) (w 0x195c34649ab89fe 0xbbc174809e9387 0x271e109892c938b 0x272607780ed0e39))) (q (q (w 0x23124e5c2fb0635 0x1b9a4e6c5af0b62 0xe5419749cf8d32 0x274e36d898e93a3) (w 0xd5c1aa82cd1241 0x275626084409243 0x275e2a4850f09c9 0xd024ecc50709bd)) (q (w 0x18dc37449db85f6 0xc1c1c6832c93bb 0x278606e831c93bf 0x1b923cac79508d9) (w 0x16ec35649e38a76 0x199c2fa49e58d7a 0x1f0439649e78d7a 0x27a60cc85808e5b)))) (q (q (q (w 0x1e024f5c39d0679 0x1c5400247818f82 0x7240b649ed8f86 0x1b2c37a49ef80da) (w 0x27ce0a0816693e3 0x13d2318c6310501 0xc724fac0eb0aa2 0x16cc4f349f792ce)) (q (w 0x27ee36586e493f3 0x174a4fec6950639 0x272c43349ff8c3a 0x280e4b388e49403) (w 0x14c4502c9670635 0xc341c5837e940f 0x12e4259868e9413 0x1c1c35087049417))) (q (q (w 0xf3c1e8809e8e0b 0x1c1e10589ca879f 0x28363e586150fad 0x116247ac8f51049) (w 0x20ba507c4090816 0x23d647a86150c12 0x284610c820b1059 0x23624e7c9cf0635)) (q (w 0xe2c4034a13873a 0xef41dd809e942b 0xe740758358942f 0x286632b88fc86b3) (w 0x13c24d3c6b1134d 0x195c3794a1b8a46 0x128c3148480943b 0x4b2314c68f0d22))))) (q (q (q (q (w 0x14c44fd4a1f81f2 0x288e4fd887c9443 0x18d2512c0fb09e9 0xe744634a2784ee) (w 0x28a60fe89ca918f 0x1c12515c2fb11a9 0x76c46e89430cd6 0x19243464a2d8b0e)) (q (w 0x100a518c663145f 0x199c3474a338332 0xee42014a358c36 0x100a51cc389146f) (w 0x28844234a3b873a 0x18a65078628947b 0xe744f887e31249 0x28fe328868c941f))) (q (q (w 0x238a520c06d02c5 0x149c1bf48e389a2 0x1cc49f45258a4a 0x24fe293852502c6) (w 0x210a521c2fb11b1 0x1ac44d94a458426 0xbc40e788e29367 0xe04354837a948f)) (q (w 0x279a1c0c27306f7 0x1cfa4bdc66712f6 0x1de4045473f8f76 0x4ba524c3af0ef3) (w 0x1f0c3ad4a4b8086 0x22c0db875b8e72 0x29363078824836f 0x7aa527c6a509f1)))) (q (q (q (w 0x1d6c0454a51846e 0x1c3433386888eb7 0xc4c318870094a7 0x4f41bd837f0d4a) (w 0xe2c176870d12f2 0x1c1252ac6d90772 0x1a941be4a578772 0x296e058844094b3)) (q (w 0x28de1c58a55146d 0x1a3252ec9fb108d 0x1a3252fc2f509a6 0x1fea530c4970946) (w 0x1c02531c7e70426 0x9e41be4a658cc6 0x29a61868a678db6 0x29ae186839114cd))) (q (q (w 0xfc3f186c106b5 0x14c43724a6d807a 0x128c25282a694df 0x1e343e287b494e3) (w 0x1bd23c6c46d0cba 0x9dc0fd4a738aa2 0x238e02d88e294eb 0xdf253bc6db06f9)) (q (w 0xbac04f4a7984ea 0x19fc3824a7b85e6 0x166a53ec5650b42 0x158453fc4cf0a16) (w 0x1f0c3d786449503 0x1d7a3c5c46d0f16 0x1410f87150f86 0x1ebe08183548e2b))))))) (q (q (q (q (q (q (w 0x1722541c6cb0dc1 0x16dc0fd4a858d3a 0xb0e05d82c2950f 0x9a2544c2770549) (w 0x15444f84a8b847e 0x1c6638c8004951b 0xeb2547c6a30bb1 0x84438d43ad8ef2)) (q (w 0x1c223bcc2ff05fa 0x2a4e3608a918db2 0x1d3a54ac70d1471 0x22a4b7c00512de) (w 0x10c42fa473f8e7e 0x16a42f24a978d86 0xefc38684049533 0x240601e89009537))) (q (q (w 0x18c237cc4b70df1 0xec02f46318596 0x10ce205843280bf 0x19c2129c03f04a5) (w 0x10342df46718972 0x10a620484288b7f 0x93a2b6c4b70ad9 0xfc128424f807e)) (q (w 0x41e01e810684a3 0x18226ac4b309a9 0xec02e40618076 0x25d625c897480bb) (w 0x1312549c3c91525 0x12bc2ab44c58956 0x156625785588aaf 0x130a32ec4b10cb9)))) (q (q (q (w 0x12c432f44c38956 0x255e18689568cbf 0x117a4b8c60312e1 0xecc504445f8a26) (w 0x2a561788a949413 0x2332499c30d1265 0x12c43c648cd8c0e 0x28b63888a2c8f1b)) (q (w 0x259252ac2f114a9 0x282c3144965861a 0x28de54a8a368c53 0x1249fc47b127d) (w 0x1c8c002471f8e3e 0x1c8e39e808a800b 0x22a39cc7390115 0x1e4c236408b8e82))) (q (q (w 0x1cf63d084d888db 0x1ce226cc79f09b1 0x1f1439947398f86 0x1d063e287468e67) (w 0x1ec23a3c7c50efd 0x1f1438c477f8f8a 0x1e4e3e2895a8e33 0x1d223c3c7c10f0d)) (q (w 0x1f043a847498f82 0x1d8e3e087628ea3 0x1cd226cc7c109b1 0x1eec3dc47358f76) (w 0x1c7e3dd871e8f3f 0x22a002c7ab0009 0x1eac236408b8f56 0x1cbe3bd872e88db))))) (q (q (q (q (w 0x1d3239bc77b0e6d 0x1dec3aa474d8ef6 0x1d9e3bd87668eab 0x623b9c77b0ee5) (w 0x102400c440d881a 0x11c623880188813 0x62205c40b0031 0x220400c447b88f6)) (q (w 0x1e8644180188ef7 0x623d5c87f0031 0x208c00c47b19072 0x1eee44580188f73) (w 0x623e0c8870031 0x222400c47c39016 0x202e42680188f8b 0x62411c86f0031))) (q (q (w 0x1fc400c483990be 0x6644280188fe3 0x120200ac0150901 0x5c240400d801a) (w 0x12063ea8480802f 0x10ba216c4ad0859 0x1f6c3d0442f895a 0x10ce25a84328f43)) (q (w 0x1dea205c0410815 0x1f6c240477b8fb2 0x1eae3eb87aa8903 0x1ee23d8c7cd0f61) (w 0x1f8c3dd47b98f96 0x1f063ef87c08f77 0x1f123e1c7c90f85 0x1f3c40547c58fc2)))) (q (q (q (w 0x1f363e988228f93 0x1fc23eac7d11071 0x1f7400c47f18f8e 0x1f761c889648033) (w 0x24fa405c70d146d 0x543e648238722 0x3443a827504f2 0x8ca41cc87504f2)) (q (w 0x19243278017001a 0x87a426c2a70546 0x1c6c3af878f0c7e 0xd403c421f93da) (w 0x9d43d0809e80f3 0x1024271475f84e6 0x11ea437c31310bf 0x1a8c2fe487f8296))) (q (q (w 0xbec19f45f98bf2 0x200410988149103 0x221628481349107 0x1e3a443c3130705) (w 0x1b8c29b853d0d9a 0x4f41bd48898dd2 0x34a445c925013e 0x3de18a80f7028e)) (q (w 0x1a7a49fc31501a5 0x1c8439e87250b5a 0x24c24adc5530f2a 0xbbc44549318d4a) (w 0x24624b2c38905d2 0x246636e81490a82 0xdf251bc6d9123d 0xc341e48a958db2)))))) (q (q (q (q (q (w 0x18422b84e0953b 0xe621385db0072 0x18636e887f06fd 0x128c22bc49f09c5) (w 0x2a8625084e2953f 0x2a8e54f8a71054e 0x2a9617e82ff0e35 0x2a9e0a286dd1411)) (q (w 0x2aa618a831308f5 0x10ca555c5b50d59 0x2ab627984f50d86 0x2abe28084fd0fe5) (w 0x2abc3fc85031121 0xdcc1f382a69563 0x140c44b43e78712 0x1b742974ab38ffe))) (q (q (w 0x6428087f0956b 0x1ffc28088ac956f 0x219c28087ec9573 0xee41db856c9577) (w 0x223c27e889a957b 0x5436d837e957f 0xc54292854d0282 0x226c28087f69583)) (q (w 0xc5453380149587 0x9d453b801694cf 0xdf413a8250958b 0xd441aa86a10d8a) (w 0x271407e8ac7861a 0xe241b083fd05d2 0x1dec38e42e98766 0x2b439387ac9593)))) (q (q (q (w 0x1b940ba85190aae 0x1b2c4f883db07b2 0x2b361c888ea9597 0x2b3e269870b0b49) (w 0x20aa568c8990e39 0x552569c8a90c22 0x17d256ac53b035a 0x9b256bc6bd0cda)) (q (w 0x1d0c2174ad9841e 0x7fc1344743895a 0xb5c1354adb846e 0x272256ec9c90476) (w 0x1f0a56fc23b046e 0xf62570c017002a 0x5c3d84ae385ba 0x10ac2794ae5802a))) (q (q (w 0xc24110832695cf 0x22c3de865c95d3 0x5400687cc95d7 0x343e44aed802e) (w 0x2b92577c017002a 0x1141344ae5801a 0x47402589c895e3 0x6c40914af38246)) (q (w 0x15544844af58096 0x16a42f34af78aa6 0x2be635d823f0c0e 0x2bee26084bd15ed) (w 0x13c257ec2cd04a1 0x1f5257fc1050ada 0x219400b800d002a 0x6cc0d388129603))))) (q (q (q (q (w 0x2c160fe832a9607 0x1e5a577c85315dd 0x1722583c4c30e2e 0x1c8a584c5a90c0e) (w 0xc82585c3a5074e 0x2bfc27b4b0d8416 0x29161058a4495ff 0x228a570c00d15c1)) (q (w 0x21d45764b0f8bfe 0x169c11a85f695db 0x27fa588c5c904ca 0x12ec2bf441b8836) (w 0x2c4e261857e93ff 0x1ee258ac3bd12f1 0x2c5e0068017002a 0x2c5a58cc227065d))) (q (q (w 0x12bc3784b179052 0x1d6c0dd4b1b8962 0x5cc0ba86f4963b 0x25be4b780f4963f) (w 0x15fa590c7a50aad 0x1ab2591c4ab095e 0xc141b44b25881a 0xca2593c32d065e)) (q (w 0x179a594c30506ba 0x1441344b2b8b62 0x994010826a965b 0x2cc60be811c965f) (w 0x2cce182835d064d 0x1e3a59ac2030b91 0xea439d4b37954a 0x1ad44244b398756)))) (q (q (q (w 0x2cf60d983de9677 0x48a59fc2d50805 0x9b20d2c04b034a 0xefc1a94b4185be) (w 0x2d0e360830506ba 0x2d1613681e504d5 0x9b25a3c19f07b5 0x17625a4c045042a)) (q (w 0x6bc3914b4b8b6e 0xcf456f833e969b 0x7fc11b8264969f 0x100c53e897896a3) (w 0x1e8e02287a294fb 0x10025a9cb510e36 0x2c561ae8407162a 0x2cd241ec83d1211))) (q (q (w 0x4341344b358b5a 0x12ac257857896ab 0x2d66028844096af 0x14fa4aac3bf12a9) (w 0x79c34f453f8f22 0x1e46028843e83cf 0x2d6e0d080ef0241 0x2d76454870b1161)) (q (w 0xb8c5afc1af07bd 0x2d8e056812296c3 0x22c5b2c77105cd 0x2da607a812096cf) (w 0x1c643b882e71689 0x1c625a2c73b0116 0x92c2fb4b6b8402 0xf625b6c6c50b76)))))))) (q (q (q (q (q (q (q (w 0x2cf25b7c2db074a 0xce41354b7185ba 0x1e3c2d6871a96e7 0x198c36a86fe96eb) (w 0x2de6159878c96ef 0x2dee15d82b304c9 0x15ea5bec51913e1 0x5b25bfc17102fe)) (q (w 0x16ac4654b8180da 0x23ae17788ea9707 0x24225c2c5b311ad 0xe743824b879132) (w 0x2e2e4fd88b29713 0x1ab25c6c07b02d9 0xe641964b8f8616 0x2e4e08189369723))) (q (q (w 0x204a5cac22d0f61 0x93a5cbc841072e 0x19044654b99859e 0xbc41c984069737) (w 0xbc41cb8402973b 0xe8c35c86f4973f 0x9aa5d1c6cb1743 0x1b045324ba5847e)) (q (w 0x2e9e36d870b0792 0x13825d4c56109e1 0x133451f4bab883a 0xc0c38c4a3f85e6) (w 0xc442044bad8602 0x1b1c4d74baf861e 0xc141af8356935f 0x18ee31d8b829763)))) (q (q (q (w 0xd4c1aa824d1301 0x48a4c0c361142e 0x137a5c1c04501b6 0x93a5d9c4e1093a) (w 0x132c2d24bb583ee 0x14444824bb78a8e 0x10b43c3878e9773 0x250618689409777)) (q (w 0x2ef617d83a3067d 0xdfa5dfc1f50501 0x29e25e0c3150282 0x87418f4a798626) (w 0x2efe1638bbe9787 0x2f1638c87850859 0x1c7c0be875301e1 0xf6a5e3c341067a))) (q (q (w 0x2f2e1d08bc98346 0x110a5e6c51309c1 0x8ac23e4bcf80a2 0x121c4844bd18446) (w 0xf760d983dc97a7 0x2c222bec1ad0af9 0x3744d54b098426 0x1a1c162867097ab)) (q (w 0x107c27042c58d22 0x2f6636986f097af 0x2f6e27080310265 0x13ca5eec5b90d59) (w 0x104c5524bdf81d6 0x1ce4398806297c3 0x2f960fe832c97c7 0x2cca5f3c6970dc9))))) (q (q (q (q (w 0xa44c24be98726 0x2fb60d488e897d7 0xd661ed83590241 0x1de619087790639) (w 0x24225f7c40f09c5 0x17325f8c3a5074e 0x18e43c74bf38426 0x2a16542831a97eb)) (q (w 0x1c6455280d70639 0x2a925fbc73b0e46 0xc8418d8bf981be 0x2ff606e832097f7) (w 0xf7a5ffc6970b8d 0x300e1718c01836a 0x2f2c1cf81b51211 0x1e32602c3d907be))) (q (q (w 0x95418d4c078a32 0x14cc3c74255867a 0x1b94371848f1813 0x303636786e49817) (w 0x30346024c0f8a66 0xbec12a83d89823 0xe8c35c892684ab 0x2eb41a04c13847e)) (q (w 0x2dce5b98120982b 0x17f42dd82cd049d 0x17f6333897b13ce 0x1b9260bcbad0e75) (w 0x14c45f74c1991be 0x8ec11b871c9837 0x242432182e4983b 0x1b9437486cd0d9e)))) (q (q (q (w 0x1b8a60fc7390ed6 0xb94610c6cd0c7a 0x307c29985390f2a 0xe8439387390ed6) (w 0x79418d4c1f873e 0x4fe09f852e9847 0x309605580a70afd 0x309e29985391809)) (q (w 0x1ba436686431821 0x30466108c270dca 0x1b8a613c431135d 0x185c4fc4bff97fe) (w 0x26645cc8a9693f3 0x6fc04f4c298b66 0x19842dc85f69857 0x19842dc8a96985b))) (q (q (w 0x30ae0e78c2a985f 0xb925c2c6171709 0x82438d4c318432 0x30c61098c309867) (w 0xc6c61ac69d0b95 0x30e606c831c986f 0x82410e8aa50e32 0x30f634e88d49877)) (q (w 0x30fe15982af0bc9 0x1c8a620c39f0e45 0x16042bd80b10302 0xe8c4f84c438562) (w 0x311e0c0857e988b 0x312633783c10e01 0x1052625c53b1409 0x2602626c9ed0efa)))))) (q (q (q (q (q (w 0x1a6437149818d8a 0x31463208c4f8636 0x14f45fa4c538432 0x259c38d86e30a6e) (w 0x364070869905fa 0x30325fac3210636 0x1af46244c0d8a6e 0x315606e89f69893)) (q (w 0x15444744c578a76 0x1b1c28484f698b3 0x16ac5ba4c5b8202 0x1cf4368869e96eb) (w 0x154c2bd46d18f1e 0xbec47045358a6a 0x190410c8a8498bb 0x1b3431c86e298bf))) (q (q (w 0xbfc06b831e98c3 0xe4c1b44c638426 0x2a22632c32d0656 0x143c48a4a898c92) (w 0x319e105881e922b 0xf4634c6bf09f1 0xca2635c47b0816 0x31be1858c6d86c6)) (q (w 0x31a248ec2251239 0x1ab2638c4b5096e 0x7ea639c6d70d7e 0x48a0fdc2c9059a) (w 0x261a166c05109fe 0x248c1a84987830a 0x20464088ae086a3 0x26d2491c30712b1)))) (q (q (q (w 0x1b2c4f149598622 0x2b86187840a936b 0x31d6187824b06ad 0x31de2ae86d70e05) (w 0x31e606f80470245 0x1bfa63dc51309c9 0x1a7a63ec4b9096e 0x155437a4c7f8b4e)) (q (w 0x320635c8b390e76 0xf04641c66b0e01 0x321e1d983fe990b 0x1e52644c2c90501) (w 0xc443e64c8b8ee6 0xe545944c8d861e 0x32461c78328991f 0x1adc1d2865b0de5))) (q (q (w 0x2a5c50c84f09927 0x81438d4a198862 0x6a429d8580992b 0x3266185832a992f) (w 0xd5e01e803f06ad 0x138426f849d0851 0x15342a2800c9937 0x327e0348162993b)) (q (w 0x328640383971069 0x328e36c83c90e01 0x13e2652c6cb0de1 0x104c4624ca78df2) (w 0x13042214ca98822 0x32b66308c0a9957 0x32be1c8814102d5 0x32c626081b50b01))))) (q (q (q (q (w 0x2eea659c10309f1 0x1a8c2ea4bbb8aa6 0xe0c1da8280996b 0x32241c14cb79262) (w 0x4c004847f00c2 0xa02030c14b062a 0x32261da838303de 0x32e627784e908b5)) (q (w 0x304253815d0299 0xa5c149829b06fe 0x1ac0048037005e 0x5c00a87ba852f) (w 0x8742e54cbb914e 0x151c00b4cbd8826 0x12438e4cbf8a82 0x3845b54cc1809e))) (q (q (w 0x55a5b5c31d0636 0x9e41c14cc38926 0x331e05c805c998b 0x305e0258045182d) (w 0x32ea664c1f504a1 0x1eea65dc8a7001a 0x59c0398ccb8282 0x10ca666c39102da)) (q (w 0x128403c44338082 0x2b9641f8ae480f3 0x30ba56bc5b915ad 0x1b1c6594c2f8c36) (w 0x256636389589967 0x106a475c39711d5 0xc2c5c8441b8c9a 0x26de2d989b6999f)))) (q (q (q (w 0x182642c70d1909 0xc5443740618dba 0x30a630c8c2890df 0x25ca4bdc6bd12f5) (w 0xd5c49049738a1a 0x24861898ac486af 0x2bfa445c38b1115 0x203c4844ac58d8e)) (q (w 0x2bfe4528908901f 0x2eea2fec6bd0bf9 0x12bc57b4bbb895e 0x2bee2578afa95ef) (w 0x29f265bc6a5196d 0x2c8c6214a7d8e22 0x28663618a189887 0x17e24adc4af12b5))) (q (q (w 0x182668c4b50972 0x1b1c4b94061801e 0x32de3508cb692e7 0x2ad2669c41d1799) (w 0x198431a4cd5828a 0x5aa66bc2790c92 0x1ae45de4cd9828a 0x336e1c8837e977b)) (q (w 0xbec35d823f0681 0x2b663098ad899bb 0x327626f8c9d1935 0xd520dcc75b0371) (w 0x3124127475b86c2 0x17d435385bb1256 0x1c6a624c6bd0bf2 0x32b266fc2110402))))))) (q (q (q (q (q (q (w 0x2fe6190831b17f2 0x1b9431f85331211 0x33863658c6112da 0x18fc671c5390dd1) (w 0x339e3038b9a99cb 0x33a645883a310d1 0x33ae39f875301e9 0xca2676c213043d)) (q (w 0x1a40b64cef8612 0x18b453b4069839e 0x33c635f8c8494ef 0x33ce36e814506fd) (w 0x2c0267ac2730545 0x175267bc54d0a8a 0x1b6c4434cf98c8e 0x33ee4fd886c910f))) (q (q (w 0x2f041be827f0fa9 0x249413e837a99fb 0x202c510886c99ff 0x2992680c7d110ca) (w 0x2f3c4304a658daa 0x12ec300840f08a2 0x100417a894288a3 0x1b546784d03880e)) (q (w 0x21946808c2b19f6 0x33de67b85310fa2 0x33ee1da827d06f9 0x482680c08b0f79) (w 0x1bc2682c1b10096 0x1c12683c6f5057a 0x342e3868d098cc6 0x5b4686c03509c5)))) (q (q (q (w 0x33dc0b6807b19ee 0x3446112832c9a1f 0x343c67b8aa102d9 0x344e31b896c9a1f) (w 0x195c37986af0d59 0x21a431b85b50c6a 0x345636589350dc6 0x2c0268bc39d13e1)) (q (w 0x5141b983751a2a 0x1b6c67e4d15873a 0x345467ec1451602 0x33dc03487d110de) (w 0x20d40b3816d00de 0x21b2034cd0f19ee 0x1f4443280691016 0x343e1148b9080d3))) (q (q (w 0x345632886491601 0x1b40b488bb028a 0x33dc3e88865124a 0x33f268cc06905e2) (w 0x1cc0b38cfd90de 0x34643e8816d00ee 0xa9a034ccf700d2 0xdec0a2815b1a2a)) (q (w 0x25b44364d1584e6 0x1b6c53b86a5190a 0x115c5804a778c6e 0x21946158cf714ee) (w 0x115e03481450fa2 0x138c211842719f9 0x29de3e88c5310d2 0x212467ec3070651))))) (q (q (q (q (w 0x345441a8cf714ee 0x219461581bf12f2 0x33c268cc0690fa2 0x11442714cf18db2) (w 0x2aec3f6868d0d12 0x267c21984f888a3 0x19a4580837d0d42 0x207c22886650596)) (q (w 0x20d453b8849060e 0x72c48089791a2a 0x30ac0a28cf10df2 0x6fc0e987d110ca) (w 0x115c0348d1907f2 0x1264344445799ee 0x1b6464244998d1e 0x1f54686816a94ef))) (q (q (w 0x2a7c2284abb9782 0x2aec36e8b01103e 0x74c0e58cf707f2 0x9ec31881cf19fe) (w 0x6fc4bc8d1506f6 0x21940348c2b08ae 0xd403d44518fa2 0x314c43484e30846)) (q (w 0x114467e884902d6 0x33dc68a883508ae 0x6fc4bc81cf1856 0x114603488650fa2) (w 0x114222bc42709c5 0x219403481cf124a 0xed41bd40698fa2 0x2a561dc8a9488a3)))) (q (q (q (w 0x91e38c8761048d 0x253255dc0a90245 0xe440a286dd1552 0x33c60708aa4929b) (w 0x59c0b580b500f5 0x275602789d499ef 0x137267fc6930dc5 0x2e4268ac4190a9a)) (q (w 0x19444264d198442 0xa8431a484d854e 0x1f741e981fb05a2 0x16f444386db031e) (w 0x1b400b892512a6 0x25341c8831300ee 0x7ee13a80110016 0x5a4443854d002d))) (q (q (w 0x44005894d0722 0x194c4d142a184ea 0x29ec42643d38446 0x7ec008800b129a) (w 0xe441be8383031e 0x21aa443c31304ea 0xb0c42649a3938e 0x9d40fd83131a32)) (q (w 0xe44008800b129a 0x34762a684a69a37 0x346c1508375110d 0x7ee1898d1903f6) (w 0xa861c88a7b1545 0x2482443c1fd0b91 0x44005894d0542 0xe440fd837b027a)))))) (q (q (q (q (q (w 0x1ad412a41fb84ea 0x24862a6816c8543 0x99a4a6c9f50de9 0xcea133c2bb0566) (w 0x216219dc3430d2a 0xa9a1a1c8af0426 0x229a4faca7b0ca2 0x1b0c27c4d1b92da)) (q (w 0x348635e8c7c9a3f 0x348e4b688a70db2 0x2741278cd10d02 0x195413a88a30c6e) (w 0x349623c846f0b82 0x193c30b8bbf19a1 0x2a4c68d4bbf88f2 0x3494693c4b9096e))) (q (q (w 0x228c5df889f0c6e 0x34960768340977f 0x12e452b4d298606 0x34ae68d8a57896e) (w 0x20a2696c3070659 0x18dc69688531612 0x193c44f829d0536 0xa763868d1a8537)) (q (w 0xa7214dc29b177d 0xa7631b8d2b0c6e 0x8340a8849117c5 0x21940518173073e) (w 0xf6414782910dd2 0x1b2c4538a9307be 0x12dc25c86e305ba 0xe741ec41518952)))) (q (q (q (w 0x21d40a888288523 0x18dc14d883f053a 0x1b0463e415184de 0xe7438288a68537) (w 0x12dc25c83d912da 0x12461ce8a90853b 0x228a548c2e11211 0x1ac435988a713f2)) (q (w 0x3141a04bbf896a 0x31f636384f097c7 0x229a697c3bf0e09 0x12dc25c86cb1526) (w 0x34ce35383829a63 0x9a252bc70d14ad 0xb744bf4d358426 0x25b452b88a69a6f))) (q (q (w 0x34c460888649a73 0x12a4385889b0dc6 0xbdc5058d1b05ba 0x193c41f8d3910ea) (w 0x20a431b809d0126 0x11e423786549417 0xdf411f89ea8cab 0x1b246988865071a)) (q (w 0xc1c35986e30d32 0x27ae4b8821310a6 0x33442dd8d27049d 0x229c4f588a313ce) (w 0x12d404e86551a26 0x282c44f81510c6e 0x12e46974a0b9052 0x3ac27c4cd1896e))))) (q (q (q (q (w 0x1a9c1a785fe9a4f 0x2194382829b18e2 0x1acc35a88a71146 0x12dc25c86af0d62) (w 0x27ac451429b896a 0x1a040a886371a46 0x1954414889f1416 0xa7616e829c82a3)) (q (w 0x20fc14e8d2b10e9 0x282c34081510c9e 0x316a0a8c6371052 0xfc42d0429d896a) (w 0xd741828531064e 0x7f4105885313f6 0x1874447805104da 0x12dc4b68641113e))) (q (q (w 0x334445382d50966 0x180438882f1107e 0x1c44346829d0fee 0xd3e25981510972) (w 0x12d425b84fb18f9 0x9b4105883e87e3 0x2cda32ac2d505e2 0x239461085330a72)) (q (w 0x27ea340c4a91406 0x1a045a28d070ae6 0x1a3438688a70d62 0x214c06b80df0caa) (w 0x6a40d08811191e 0x34c44ce8d050242 0x141c075888f00a2 0x11bc25c84f109f2)))) (q (q (q (w 0x11dc23c84b3096e 0x21d40a884b50952 0xd3c44d86c707e2 0x180443a829d0fee) (w 0xd3e06f8320853b 0x347a1f8c20b0d02 0x236419f88a301d6 0x1fda32ac4b5096e)) (q (w 0x18744c5888f00a2 0x83c105889f10a6 0x1804132826b03fa 0x262e178883f05aa) (w 0x228c30b8935113d 0xbc441f898b047e 0x20fa4f5ca57114e 0x262463787a1044e))) (q (q (w 0x17fc2d385bb1736 0x12d425c83630d86 0xf9448147a1870e 0x13e4480810706fe) (w 0xe1c25a809b096e 0x12e42ff86a7060e 0x1a343d086c3096a 0x227c25981510972)) (q (w 0x1e2421789d4820f 0x37c5ad8725183a 0x8dc254805118c6 0x13c23d0c9c7047e) (w 0x12dc36189898a12 0x1e843fb89d5896a 0x223c55f810710a6 0x228c30b861b113e))))))))) (q (q (q (q (q (q (q (q (w 0x18044f58235047e 0x21d414e88650ade 0x3ac28484f2820f 0x12d425b82fb0682) (w 0xc1c63647a18d6a 0x214c505c38713d7 0x21d414e88650f42 0x9a4013811e8f43)) (q (w 0xeac6408c17175a 0xd0419d8d050752 0x2bd45b34b378952 0x12a40138b2f041a) (w 0x14430e888e96cf 0x7fc1018b45113e 0x3bc30084a91392 0x18944b64b4581da))) (q (q (w 0x337c38f88c50da2 0x14cc29c88530402 0x2c441f858113be 0x6c40258b7305be) (w 0x12a40fe8b67168a 0xcd41d480ed01de 0x295c45386cb166e 0x25c2368c60110ea)) (q (w 0x227c1738b458c82 0x186c30e876b1146 0x144025888f0e72 0xea4368826904ca) (w 0x2b0c59b80ef0952 0x295c45386cb0ade 0x219430088750d6a 0x1b463d087f7053a)))) (q (q (q (w 0x305c3b5cbe504d1 0xbe407786010952 0x186c028888e96cf 0x196c15988a304d6) (w 0x249c429838716ce 0x2cdc36886f30caa 0x1e843fb856f1586 0x1ad452b88a70d96)) (q (w 0x180443a829d10ca 0x8fc4c54107820e 0x195643286171146 0x26544518d211a35) (w 0x195444f8641041e 0x20fc16a871110ca 0x8fc587465585e2 0x1a9c25a84b9046a))) (q (q (w 0x219432a898b0d42 0x41c44d87110d1a 0x54425984b9053a 0x3382083c82910ea) (w 0xf7c5b781b50346 0xa7616a88290952 0x219440883051721 0xbdc45e897f137a)) (q (w 0xa7444f861d0c2e 0x274049847908de 0xa7616a83d508ee 0x1a3232ac23f0675) (w 0x12e43758713053a 0x41c1ea81510966 0x231c49f429d8ade 0x1b241c781411782))))) (q (q (q (q (w 0x10a2368c6e512ce 0x137c2e887a188a6 0x24368853109c6 0xdc3d046d188de) (w 0x1e8627184df0ba2 0x18fc44f48c788de 0xb6c451890913f2 0xf6c1ec88d9036a)) (q (w 0x262e5e584b50952 0x7bc14082270ebd 0xe3c4c5839d06fa 0x1b2436786cd060e) (w 0x14c437486e512ce 0x24c23c86d1118e 0x20a43ed809d0136 0x219435a829d114e))) (q (q (w 0x153c3d046d1820e 0x15bc23b846f0da2 0x231e0da87268da3 0x1b6452bc6bf0e11) (w 0x229c25b84b9073a 0xb744ef883e9587 0x20a43688ac307b2 0x229c5498107053a)) (q (w 0xa7625b84b9053a 0x1a3438282d50521 0x12cc25b84b90e16 0x7f447946d182a2) (w 0x14447f826d1022 0x144428787f7111e 0x11bc1ef81990b3a 0x11dc23c84b3096e)))) (q (q (q (w 0x2c3e2548aca9587 0x1e8623787a11721 0x242431185570de1 0x1eb43d08811181a) (w 0x20fc58783a70e4e 0x11bc56182dd05c6 0x226c254847708f2 0x1b942478531060a)) (q (w 0x18045b78d310dc6 0x1e8644d86d1114e 0x1ac414d870b114d 0xa6c3d088288537) (w 0x1e8614e81071136 0x146458f80ad1211 0xf6c31182b3091e 0x1bd4379896d13f6))) (q (q (w 0x229c36583a312fe 0x277a3d6c4a90da2 0x1eb44324ac38452 0xa7444d829b0f42) (w 0x27ec453429d820e 0x31410f47a18da2 0x249c440898b03ca 0x295a4c5c0270952)) (q (w 0xc6c432898b073a 0x1b3c3668d31114e 0x1b944fd89670d92 0x12dc25c89f70dd2) (w 0x1b923d0c7a11136 0x1e863d0898b8d26 0x1fdc52bc21317f1 0x228c44f89d51052)))))) (q (q (q (q (q (w 0x12a434986b3177e 0x2c3e552831a93ab 0x32b41098c3d197a 0x185c30d889f111e) (w 0x2cde300889b0952 0xdac0d9805106b1 0x219462d86c70fee 0x188c2f28235047e)) (q (w 0x187c2e0878b0c4a 0x12d4254888f157e 0x226c4ea83d50c02 0x2a924eac8a310a6) (w 0xc6c19089170052 0x187444f8cad0426 0x12a459b88a313aa 0x1e8437185390a66))) (q (q (w 0x41c14e88531136 0xe7446949d59052 0x30c5e080e3157f 0xa9415580730ebe) (w 0xe443a48c0505aa 0x1e3c43281fd004e 0x1b34698831b063a 0x20444ea86990d92)) (q (w 0x226c29985390a76 0x26c049847908de 0x5443ed84a908ee 0xa7442982830f42) (w 0x141463e409b820e 0x12d643284b5096e 0x41c04d829b0f5a 0x9b41d38cc08137)))) (q (q (q (w 0xb7417e82ff07b2 0x223c5b7820b11ca 0x229c44f861d1052 0x180425486d118a6) (w 0x1a04024826c8537 0x20a4447820b05ba 0x1804629889f0c3a 0x26c41f829b1136)) (q (w 0x26e083829d10a6 0x1c8a083c2e11801 0x242214dc0530e5a 0x1b1c4d6429d8162) (w 0xc141af83288da3 0x1d7e54987128e5b 0x1a041fd801b1719 0x24c237883f05ee))) (q (q (w 0x1d7a049c829013a 0x14ec408809305e2 0x11bc25c86e50a62 0x226c23b8479096e) (w 0x1cb442940939a62 0x26f440840938126 0x11dc23c846f0732 0xfcc3af409d85aa)) (q (w 0x24e25b84b90126 0xbde25b84b90921 0x272c44f81fd1969 0x11be1ec82f71456) (w 0x182c04e8be504c9 0x1a9435e88a3047e 0x21d4414889b05aa 0x21d204ec86505e2))))) (q (q (q (q (w 0x27417b82f11182 0x1c4c414846f10a6 0x219416a82f110ea 0x12e434586870126) (w 0x27604d81510966 0x226c16a84a91821 0x237c4fd42f7907e 0x1c34453846f8a12)) (q (w 0x219404e82f710ea 0x26c343868b0126 0x24e25c84b302a2 0x276182835f0655) (w 0xf7c29881990b39 0xb5425984b713f6 0x1c2c28888a710ea 0x1a1c34580930e22))) (q (q (w 0x12e425981510136 0xb544bf84b48127 0x1c2c453871110ea 0x12e404d868b0d0e) (w 0x2cf217bc1510966 0x33f4429447785aa 0xfcc1fb882907e2 0x1fdc41f847710ea)) (q (w 0x2cf443a43f19136 0x226c3fb82d505e2 0x1a1c34582f707e2 0x12e425981510136) (w 0x7d412740938126 0x5462d681ea8137 0xff20f5ccf10641 0xdfa17bc3610396)))) (q (q (q (w 0x14f437443f19912 0xfde0f2871c87e7 0x11de06b80df0e49 0x10b223cc0370851) (w 0x12142bf44918f0e 0x25bc09044a98af6 0x12d628388b48967 0x12de2dc86db19ad)) (q (w 0x87a25cc5290d59 0x103c27245298412 0x342408b248b5b 0x1a060498525002a) (w 0x5b238ec42509c9 0x27923afc07714e2 0x25823d0c6d90626 0x22e23d6c5b30c9e))) (q (q (w 0x24c04f47db8126 0x1fde0498924813f 0x24f23eec0930fb9 0x24c46e48298126) (w 0x214e04988f6907f 0xd5a432c09312f1 0x24c53d43578126 0x223e0498a0e90eb)) (q (w 0x28b2405c0931015 0x24c52a489b8126 0x228e0498942913f 0xf3a453c09312a5) (w 0x24c16143cf8126 0x22e60498a168587 0x5a174c09305d1 0x24c44540178126))))))) (q (q (q (q (q (q (w 0x237604989649117 0x299a47bc0931389 0x24c56049258126 0x560498014927b) (w 0x2c52006c0930019 0x24c53e49438126 0x2596049898092a7 0x261a4bcc0931855)) (q (w 0x24c0fd49818126 0x261e0498cbe83f7 0x21324d6c0931a05 0x24c64e484d8126) (w 0x24e04989f4938b 0xf6a4eac69313c5 0x14642ac49f59886 0xc5400c4a0f8b02))) (q (q (w 0x2844522881a942f 0x199c1a385f8945b 0x181c44a434792f6 0x1814417497b8c26) (w 0x3062302c97b104a 0x14c4272497b8d26 0x295633385f6948b 0x299e16a84bb0d21)) (q (w 0x110a538c1ed049d 0xac45fb4a7b881e 0x2b061ce83da94fb 0x48258ac40f1489) (w 0x148c37f4b3782fa 0x2e36335809e96cf 0xf3c38187010ad6 0xf402084f6977f)))) (q (q (q (w 0x22d452b88b09803 0x1abc2788ac50a46 0x22b44d988a50d26 0x304635889a70862) (w 0xb542f785f30d1d 0x11041ef83590976 0x3ac27b842b0e26 0x225c30a80510242)) (q (w 0x269c4d986af1822 0x22b40d981091572 0x2fda2f7c6b110fa 0xb6c2f9c20102fa) (w 0xf7c18d8b6107b6 0x225c028812118f2 0x2ae40d985ef0a0e 0x22940848695115a))) (q (q (w 0x25ea2f7c6b110fa 0x20c42f78ab98a0a 0x42418b836b0d62 0x304606e88168bdf) (w 0x1762615c41f09c9 0x141c2704c7183fa 0xc343564c7d883a 0xc4422b87aa9913)) (q (w 0x10fa64ec861061e 0x103c0be8cb58e86 0xb6c27183db0242 0x185402883df05c6) (w 0x5c3d54cbf8d66 0x109c21180151983 0x1ab463986d509c6 0x1ad43578cbf193a))))) (q (q (q (q (w 0x262a64ec1b30a02 0x31f42d98c9d0a62 0x262c2988cbe993b 0x6cc63e8c9d112a) (w 0x32224c5c5010d66 0x18dc4db4c9d8db2 0x32fe18d8cff03fa 0x17bc34a898b10f6)) (q (w 0x16cc64e498b8d66 0x1abc4c588ab10ce 0x17be35a86b30bde 0x279a4c5c50712f5) (w 0x3ac09049e78c36 0x224c4468a5699a3 0x48459185f294af 0xb8c16d83db0636))) (q (q (w 0x37c52b805107be 0x14040d9898b13fa 0x22a22f9c6930d2a 0x17bc34a85f311aa) (w 0x17cc46a88788be7 0x32fa2f7c6950bde 0x1acc41785f38d2a 0x2fe46198cac9317)) (q (w 0x20b418e80df01ae 0x17bc413882b1316 0x17be55c86930d2a 0x1c724a3c30d128d) (w 0x186c624471d8a9a 0x262e38684310cce 0x1ab42fb892b1769 0x1c342d986670c2e)))) (q (q (q (w 0x16dc35649fd990a 0x2ae646a88b094af 0x1a5455c85f3134d 0x3744014ab98d62) (w 0x312600687c4976b 0x24aa65fc015002e 0x27f266bc70d0cce 0x10224fec5ef0d5e)) (q (w 0x1204678c015002e 0x32fa67fc4270846 0x159c67f84e30a9a 0x1c3449587030cc6) (w 0x1abc4fe886b077e 0x2ae435a86b30bde 0x340e66b886693fb 0x335c4034d1b9156))) (q (q (w 0x1ad43598c57102e 0x1acc2f789fd1a36 0x15e24fecab90d6a 0x335c2f74d1b8986) (w 0x184462f8ca09a3f 0x17bc68f886900d2 0x53c4fe8ab90d6a 0x32841a1831a9943)) (q (w 0x27f435983170d2a 0x315c68f880693fb 0x1ad42f78d030d6a 0x205a650c9fd1572) (w 0x27f465088ab18ae 0x3411749fd8d66 0x2ae436c89fc9943 0x1854308889293fb)))))) (q (q (q (q (q (w 0x340e25d868c9573 0x347e457869511a9 0x62690c1fd04d1 0x348e00a800d002e) (w 0x1382695c50b0b45 0x14144824d2f884e 0x34e634a89e09a63 0x1ac469c8d311031)) (q (w 0x1c3c4a84d3993fa 0x27f428284de9a77 0x5420584f09a7b 0x151c2828987001a) (w 0x15844a886d5130f 0x254638786af18ee 0x261c36a866d0dfd 0xefc43585610a82))) (q (q (w 0x34f435986b512a2 0x1abc4fe8d390e1e 0x1b6466b49518bde 0x1ad440f86b3105e) (w 0x1ac44a888310bde 0x25461888ae08bdf 0xd6a4c3c6dd19fd 0x141c68a49fd9582)) (q (w 0x61c05a81e09583 0x175a570c16702d6 0xc341ad4cd799fe 0x5146914d158792) (w 0x137c22384e29a73 0x34f636a8aaa888f 0x317a69fc6571945 0x1c3e24d418c1e)))) (q (q (q (w 0x159c3814d43801e 0x27be4f787dc9a8b 0x21726a3c62316f1 0x27a6a4c87d0d72) (w 0x2aac67f4d4b80b6 0x1b641c889ee9a9b 0x353e36b8cfe93df 0x33fa05fc0bf0d11)) (q (w 0x7244714d518daa 0x143de48e385e6 0x354e2a28cfe800b 0x1f02411c82319a9) (w 0x35560068015002e 0x1fc26abc1c9013d 0x159c37f4d59802a 0x16c09a4d5b8dae))) (q (q (w 0x3576080894080b7 0x110a6afc0311935 0x70c04f4d618976 0x8ac2ec4d6383aa) (w 0x1b645e04d65884e 0x15ae2b5809e9acf 0xc6a6a2c6d71a89 0x5a531ca630d2a)) (q (w 0x10fa6b4c6d50dae 0x17bc5314d6b885e 0x17ce4bd85f30a12 0x25ee00680171ab1) (w 0x102a531c069100d 0x4042848c5b17b6 0x15ae2b5870297b7 0x142462d8bab0865))))) (q (q (q (q (w 0x17cc43585ef0ffa 0x20bc68f86b30d6a 0x11722f7c5f30d66 0xd6a22ec02f006e) (w 0xf16362824d078a 0x257a2f9c2d50545 0x1bc268fc30d01f2 0x1726accd070f1a)) (q (w 0x23c0c4812d005e 0x31d63628c749adb 0xc6a6b7c1ad137d 0xe9c5e441eb83d6) (w 0x30e617f8c389793 0x1c8a6b8ccdf03d5 0x2c2a6b9c19b0356 0x35cc1ef83db05c6))) (q (q (w 0x35de36586f29aeb 0x35e6182835f1921 0x2f4a6b6cd6d0655 0x6ac3934bd38d9a) (w 0x30844df87950336 0x89c00c4d7b981a 0xdc2714d7d8442 0xdf416382509aff)) (q (w 0x7d41be4d8186b6 0x290404f41f586b6 0x352a520c00f0282 0x7d46c04d4b8076) (w 0x360605381b883eb 0x27d26c1c1bd02c5 0x14ec4de8c391ae2 0xb1c66449f5835a)))) (q (q (q (w 0xc341be83531993 0x193c43a82aa9b0b 0x2bf657e8bb09b0f 0x362611682250031) (w 0x1bb634b86ed0bc9 0x205a6abc1bd1aad 0x1d841224d8b936a 0xb640dc4d8d8e32)) (q (w 0x363e1ed83d9015a 0x21046c8c9351151 0x36563da865e9b27 0x7d24a8c951135d) (w 0xb8c39141f5861a 0x9b40cc8a4a935f 0x292e16e820b137e 0x4ba6cbc0b10afd))) (q (q (w 0x148c225856d0316 0x10cc27a84df09c2 0x3132225c6c709ee 0x4042254d99891a) (w 0x2e41ab444b8a12 0x1b1c08081330262 0x107430e845886af 0x339e2d48ce69b37)) (q (w 0x35c26bacb6f1ae9 0x35d66ba8d719872 0x172a6c1c13d1b05 0xc141ab4d9d987a) (w 0x13442304d9f86be 0x368e01d81329b43 0x1b926d2c0f90f75 0xbfc5f54da78d92)))))))) (q (q (q (q (q (q (q (w 0x2fae18d832105fa 0x6f42b6852309bd 0x1b14080812f09ea 0xbf417f89849b53) (w 0xc6c1908cbd1b57 0xa46cc4dad987a 0x172c2e482fd05fe 0x84c61e831b0642)) (q (w 0x36a62848da89b33 0x225c27a84fd18b1 0x6b43628101184e 0x35c429d8c4298b3) (w 0x316662c88ac9b5f 0x15b465d819714d5 0x103c272854d0a8a 0x1854525843f108e))) (q (q (w 0x225c21584f509fa 0x22b40808c2718b6 0x20646d480430d8a 0x21f4284844b18b2) (w 0x11bc42d846f1062 0x292e1c688468897 0x35e440c89bd05ba 0xd7c1828329115a)) (q (w 0x11bc43e88310896 0x326c01b84e08897 0x316665380d2984f 0x329e11682250f71) (w 0x365a575c4b115d5 0x2bc0dc4d79815a 0x2e660f68b989b2f 0x17326d4c5fb0bea)))) (q (q (q (w 0xc544af4db1891e 0xc5407d895e9b67 0x36d601a842892bf 0x231a6dbccff09c5) (w 0x8b43e248c78346 0x89c1964db9844a 0x2a6611f8a989b77 0x17a4478842b17bd)) (q (w 0x525efc23f0c16 0x36f618a8141198a 0x1ab26dfc3071921 0x63c0a64dc1862a) (w 0x1efc25f8726829b 0xe0a0c7c65d0f1a 0x22020a6c37d029a 0x103c2e644bf929a))) (q (q (w 0x2a94102831a929b 0x270630189c09b87 0x384244828500c9 0x1cc409d815502ae) (w 0x7ac39f87390eb2 0x4ee2c08c430162 0x1cec3918c3b03d5 0xf7c6b889ae82ab)) (q (w 0x2b415783f683d7 0xa161ec83db124e 0x81438c81070e75 0x1eec116832e820f) (w 0xb6c57f43f7923a 0x8fc4db88b28913 0x18dc38d80c50682 0x7f410082110e46))))) (q (q (q (q (w 0x2f2c4e5839f0dd2 0x22944fb8c0304aa 0x1b8a39fc8ad05f6 0x1b34064869f0c4a) (w 0x8041088aff130a 0x9545e589cb073e 0x14ec17d831d1806 0x22b408485330a72)) (q (w 0x1cfc51588b084ab 0x314142425584aa 0x3012142c0271102 0x1cfe5e58c211522) (w 0x249e36e86db1b6d 0x112c43682551061 0x1cfa12ac46f10fa 0x190c4d7cc0505b2))) (q (q (w 0x1b343678ac3108e 0x22b445286e50dd2 0x20c460184889877 0x1b3c31f8dc5980a) (w 0x2f2c63086e50dd2 0x22b461d88b1114a 0x95442d844b10da 0x301261dc46f10fa)) (q (w 0x1eea6e3cc2105ba 0x333c18484e3084e 0x371c42382291376 0x371e1c788a51062) (w 0x22c45e58c611b89 0x14e429988191b8e 0x216c61d85310a76 0x112c43688a504aa)))) (q (q (q (w 0x95623788ad10fa 0x36c2225c2e30911 0x154c37a44898916 0x845fb46d38da6) (w 0xbcc5664c3b8152 0x82c3c54acd8fba 0x136434f4db18426 0x30940904dc5954a)) (q (w 0x2a466108a90984b 0x346a6e3c2b90bc9 0x1e763938af70f3a 0x1b740a28aa906fd) (w 0x372616586709a37 0x1ec256cc2dd15b1 0x18e43704dcb8616 0x14430a826c9b9b))) (q (q (w 0x37461158d869b9f 0x374e1c68229064d 0x2b860a08ae101a5 0x1cea4aec22512b9) (w 0xb645484dd5835e 0x89c11087b89523 0xe3c4004dd79036 0x7ce0f9840c9bb3)) (q (w 0x526edc1710509 0x152c6decdbd0db6 0x1b746de4ddd8a86 0x59c03b806d1052) (w 0x1f140a08ddd195e 0x7ec6a189df044e 0x3776028826a9a87 0x206a6efc6dd1781)))))) (q (q (q (q (q (w 0x67c5a64de193be 0x378e0ba81b8969b 0x21126f2c13d10e9 0x350e18388171a86) (w 0x1a226f3c22713bd 0x346604de985aa 0x67c6ea4cc1802a 0x23246ed89ca9bab)) (q (w 0xcfa5decbbd07b6 0x6ac1ef4ddb975a 0x37b617f831c9bd7 0x36d204dc2c70135) (w 0xc2468c42c78942 0x251e36089469a33 0x356a68ac6c11a29 0xc341e24d5b8d7e))) (q (q (w 0x22062f78880878b 0xf4a52fc71114bd 0xe5403443d38b6e 0x1eb630b87ac80d3) (w 0x357264ec6c11939 0xe446de4d5d86c2 0x36f62898bd69b6b 0x276a4d6c70d1359)) (q (w 0x181c54c49db8bde 0x1bb634986ec9533 0x33326e8c0071ba1 0x1b045df4ccd83f6) (w 0x29061c88a40977f 0x35b26cbc4ab1b2d 0x12c40c741938326 0xa5e0478296831f)))) (q (q (q (w 0x1e7225fc5ef097d 0xac409d479d96ae 0x35763638d5c8277 0x2a626b6c3071ba5) (w 0x1aec5ef4a998d76 0xa5e239829697bf 0x378a083c217020d 0x374e1ed83d9015a)) (q (w 0x5ec0bb896b067d 0x2c7c34c833e82ef 0x375c197496b82e2 0x36ce0818db29bc7) (w 0x37be00680171649 0x37c631981f90b7d 0xcaa6f9c1410f89 0x14f43724df5845a))) (q (q (w 0x37e62a28db49bef 0x2b865708dfb8a9a 0xe445358cf312f5 0x103c61a4dfd861a) (w 0x33fc26e4c358636 0x23126ffc6db0dba 0xdc2044e01840a 0x37ae1718dea9c07)) (q (w 0x10fa67cc5b519f1 0x18fc5f84e058b8a 0x3826163816c9c0f 0x1de26bfcd7f0465) (w 0x1de65fd8cdf01ae 0x382e31185af0bc5 0x1ab2706c7791699 0x19342e94e0f8dba))))) (q (q (q (q (w 0x1ce43cb84c49c23 0x384e16384e28e73 0x1672555c6db1555 0x18f43ca4e1589a6) (w 0x123c29f4e178c86 0x38664b689fb1842 0x385a687c3051a1d 0x15342714e1b8a66)) (q (w 0x23ce18388f29c3b 0x27ec24785191a8d 0x24042974d4792da 0x18b41c14e1f89f2) (w 0xe3c1c688029c43 0x20141c888329c47 0x36d43e24e259c46 0x1b42713c84503f6))) (q (q (w 0x3672714c30506be 0x2c846ac4d9d8426 0x1fc2590cb1b0f26 0x2162715c00f000e) (w 0x370c38d4e2d8862 0x38be10b83209b87 0x36d2718c1fb0f89 0x245a719ccaf00ee)) (q (w 0x1cc1544e3583fa 0x331636d8cc49c6f 0x2c6a710c6db1c41 0x322c1724b1b8d96) (w 0x37866eb8de09917 0x54255dcabb07bd 0x18fc374415184e2 0x38e632186e884e3)))) (q (q (q (w 0x377271dc22d0659 0x14ac4854e3d8c2a 0x2a445af89089217 0x15945c64b5f9842) (w 0x2e3638587030e02 0x242271fc8c30d19 0x5cc5984e4190a2 0x390e33387089663)) (q (w 0x391624080151bdd 0x166a723c3690651 0xf241a94e49899e 0x1c8c3bc88be9c97) (w 0x1f843ee88449c9b 0x133c2b08d2a9c9f 0x114c3484d2b8e16 0x2a063858a8088a7))) (q (q (w 0x2e3270fc5671c3d 0x320a5c6c6c1079e 0x2b32641c09f114e 0x2d40b34e51852e) (w 0x10bc70240b582d6 0x2b360fe8acc9c0b 0x30ca09fc569027d 0x14145d44569843a)) (q (w 0xf2c14083829753 0xc7406b8dc29867 0x1a6429c878f1ca7 0x395661086e30dd2) (w 0x1a643c785330dc9 0x394a72bc31b17f6 0x1b3c6054e53954a 0x159c67f4e598f1e))))))) (q (q (q (q (q (q (w 0x15342a28d229cb7 0x384667f8e109cbb 0x1eba72fc0dd1191 0x354c26f47af8622) (w 0x151466c4d5389c2 0xe4418a8ae099b3 0x39864818dd695c3 0x37c06b85331c01)) (q (w 0x2cc4254857b1cae 0x30841d881b30302 0xf7c17082d911a6 0xf62700c5010366) (w 0x2fea72bc39f05b2 0x20a2731ce53042e 0x242c1c24e65816a 0x22020fcc01303f2))) (q (q (w 0x2d1a089c3db0226 0x38b44274b478742 0x12c4680865e9c5b 0x139c72184329a03) (w 0x5cc59b4e438d7e 0x39a6109826c9ccf 0x39ae182835d06a5 0x39b60eb8d6304a9)) (q (w 0xd4a737c50909c1 0x2f720f8c1ed03e2 0x18cc54e4bdd8daa 0x894116840a9ce3) (w 0x39c43564e739306 0x369e2988da69ce3 0x15146d38e711c89 0x369e18286c10a9a)))) (q (q (q (w 0x369a738c5010ff9 0x30844214da7871e 0xdc0f94e7598c2 0x23cc64e8bc114da) (w 0x1bac1c783c90db2 0x7ce6d384e3060a 0x83c536c641132d 0x20ba73bc6111b4f)) (q (w 0x39e6422887b15c6 0x138c69e8d4f0d59 0x210c48b88449a9f 0x39f633385fe9cf7) (w 0x21e441b820f1041 0x368e01e8da29cff 0x30ca73ec6bd1cf9 0x30ce36c8bc10282))) (q (q (w 0x37ac6068e070dc5 0x39845994e078d96 0x29ce53985a29667 0xa72730c6b109a6) (w 0x2c8c24386cd0302 0x1ba43728bed0b02 0x14ec59e82b1181a 0x1b9214ec1b30a02)) (q (w 0x2c8c2c086e917a6 0x6cc280857b0302 0x184e3098b9a97a7 0xdfa740cc211815) (w 0x1a9c2da82810592 0x194c32580148593 0x295635e8a549d07 0x1142742c27f06f9))))) (q (q (q (q (w 0x3a1e1c8897904e6 0x3a2613c88dd054d 0x308437485390f1d 0x3a3647987e49d17) (w 0x217c4378cf31249 0x1dc03680730fee 0xe540b64e8f83f6 0x123c705878a9d23)) (q (w 0x3602705c6e30dca 0x1b047254e9382e6 0x2ef61d18bbc9c97 0x2a446ac857307bd) (w 0x1b2c5e486b11842 0xf6274ac5330a72 0x1ac44f886f31a8e 0x13ec26f4e978d96))) (q (q (w 0x3a6e3658a6f1d33 0x1a3a74ec6db0d59 0x1b346e64e9f89a2 0x8b40eb805c9b9b) (w 0x17619581310266 0x952750c46f10f9 0x277c73f4d499a92 0x1b6c4c34ea383fa)) (q (w 0x240c48e87cc930f 0x3a9e1c788089d4b 0x34646dd8ae10f99 0x24e2754c307071a) (w 0x339c41b49398612 0x37763068ddc9d57 0x1102756ca6f09c5 0x6c40904eaf8ae2)))) (q (q (q (w 0x4f40494eb1809a 0xe4403b816b06f2 0x3ad63338ca29d67 0x3ade329864b15d9) (w 0x33c275cc90b06f5 0x3c2678c41f0832 0x3c61a0833d02fa 0x101a75dc49709a9)) (q (w 0x7543fb4ebd83aa 0x13da75fc40707fe 0x8344624ec181f6 0xc2448641ff83fe) (w 0x13842248ec10812 0x33c46b48dbd0a12 0x13c476085670f9a 0x11246de87d30d7e))) (q (q (w 0x288c28484e10832 0x38dc3e644498a62 0x24360fd8db51072 0x2e02511c51b0d3d) (w 0x2e061c8854903a2 0x313c3208391106d 0x1cc0a087cc9c6f 0x3b0e0fd816d02ce)) (q (w 0x10c01785f31cd1 0x2a740398365110a 0x15146fc88390f9a 0x3b0c2a482550a9a) (w 0x7ec30885ef062e 0x243431b8bf28be7 0x138c6bf840f084a 0x5140fd85c1062e)))))) (q (q (q (q (q (w 0xdec3e6815d1aff 0x9541e582731ace 0x1f4c2f981cd1aae 0x314c41b81fb1c6e) (w 0x17ce10985ef0c22 0x20dc0398d7f02d5 0x18441098e3718a6 0x1dc36e8aec9aff)) (q (w 0x32bc66280b51052 0x35fc43787cd0282 0x20dc0fd8e370fa6 0x25a2657c21318a6) (w 0x20e41bd899b0586 0x57c0ae854d0a8a 0x38dc3e98caf0a62 0x184462988370426))) (q (q (w 0x58c6f282a682bf 0x1f344cd80730c6e 0x15342a28ae11072 0x57c76185310a92) (w 0x20dc71b81fb0be6 0x84c30887d318a6 0x17ce1c88ec282bf 0x137a41cc6c11a7d)) (q (w 0x2ee43f749698a22 0x34fe06b8dec995f 0x1cc0ad886f1051 0x1f6c43a8273054e) (w 0x17cc5c089270382 0x152432787d30722 0x38623edc15f10f2 0x399c43e89fb16fa)))) (q (q (q (w 0xabc11a8bf71c96 0x1446e7826905be 0xdac2f788730a06 0x272c42e83170212) (w 0x2df6105831b05f2 0x2df24ebc41d13ad 0x20dc4eb88710c2a 0x57c43c814f0fb6)) (q (w 0xc6a3edccaf0ade 0xd3a4ebc20105fa 0x32bc4eb87db0422 0x1f342db8c9c869f) (w 0x37c3f782551a3e 0xbf417f88c50036 0xc6c1908c2110ba 0x280c29c85331396))) (q (q (w 0x21dc10585ef10e6 0x13f45d588708fb7 0x1f6c41b4b7d89f6 0x1f6e1a7815f10f2) (w 0x15342a28eb71219 0x504732490d8722 0x109c43787cd1703 0x24342f9892709c6)) (q (w 0x17ce0fd83910fa6 0xbec5708d1f10b9 0x7f4115831b0f9a 0x17ce43c81fb0be6) (w 0x17ca486c3151701 0x57e3ed834f02be 0x7f449b891710f5 0x34643e68ccf01f6))))) (q (q (q (q (w 0xd3e270840f1b7a 0x10c44b98ad71a91 0xd3c73f89168be7 0x103c67885f310f6) (w 0x137c27085450892 0x2df43f7887110f2 0x1f4c27d850109fa 0x1f6e0af884b0ade)) (q (w 0x17cc43d834f1d55 0x15bc20e844910f2 0x15342a28aed09c2 0x57c425850909be) (w 0xaf40b98d00869f 0x15e4478833b015e 0x8fc2a880eb0af6 0x1afc42e84f109ee))) (q (q (w 0x10cc7508c5b0dd6 0x21c430a850910f6 0x35241838bdc8893 0xd3c22486c30ade) (w 0x15342a28aed0c42 0x212c28484df0a62 0x14246cf87db02be 0x2f721a7c15f1096)) (q (w 0x106463d44498d7a 0x184453645f38a9a 0x2e060f9887c96fb 0x29b263dc96d06d2) (w 0x32be14188791cfe 0x399c42e89f11701 0x8fc6754d4996b6 0x1ac45c04d7f8e86)))) (q (q (q (w 0x2e065ad8d4910ba 0x2c9c1168c7b1d49 0x2e044844c7b871e 0x21f44fd8af70a66) (w 0xb7c16b836903e6 0x7f41168dcf1d4a 0x18f40288873164e 0x1fbc6578c7b0c86)) (q (w 0x212c3ed834f0c2a 0x212c438838f02be 0x18744b047db82be 0x21e43088cae90e7) (w 0x2a0a3edc7db18fa 0x114a5c0c5cd1836 0x114e26f84e3089e 0xd3c3ed8ea9106d))) (q (q (w 0x57e2b7815f1096 0x12c2c080b104d9 0x2aec0aa434f8362 0x2fe20aac0dd034e) (w 0x1b2c3edccad0ad2 0x2fea5fcc8a11a7e 0x19743db8c7b8ad2 0x18fc29f85190de2)) (q (w 0x1b2c4b689fb18c2 0x17bc450815517f2 0x5561d283a71a7e 0xf7c49382e11c9d) (w 0x2fec5858b4d0142 0xe8c43583a51142 0x140c5d5889497f3 0x30ec0914caf89f6)))))))))) (q (q (q (q (q (q (w 0xe9c1d282fd0642 0x3744d8831d07be 0x306c4b34c3b834e 0x21641a1831b1b3a) (w 0x350a1a1c8af0c22 0xa0c40b8d438732 0x22545e787fc9a93 0x143c288840f098a)) (q (w 0x137c271879909f6 0x7f44cb863f0f26 0x31842b788a113be 0xd0c6a48deb181a) (w 0x1f123ccc8af0c22 0xe7449c8227124a 0x15041ed838d13be 0x2f3e1a187990a8e))) (q (q (w 0x2f2c6a4c72d10d5 0x216448487fd071a 0xf6c6b882b1053a 0x18fc3c78deb07be) (w 0x2f3c455853b0dd2 0x22bc6068c611142 0xe341cf8d48979f 0x2284374863f1212)) (q (w 0x14c43cc4d4998c2 0xd0c60683d91a92 0x6ac0cd81ad1156 0x2f3c0d387fd115e) (w 0x242429882709a93 0x318445082db0f32 0x66c4558d49115e 0x30345e781ad0356)))) (q (q (q (w 0x6ac6d388448357 0x36020d5c8af0c22 0x99413681730572 0x386c371479987b2) (w 0x33cc6244bcf8dca 0xf241868a6b1ace 0x2252624c1fb0722 0x360627e8d4999a6)) (q (w 0x2b726cfc6cb1165 0x19340064add95b6 0x306c3724de58c8e 0x22bc30886c91b3a) (w 0x1b9429889269837 0x32fa6fccc1b0d92 0x32fa70dc6dd0db6 0x20ba71bc6d70daa))) (q (q (w 0x14c45c54e659bf2 0xe4474381689cff 0x22ac12a8e709d43 0x71c4c649a7934e) (w 0x242c2678a7f0b46 0x3a96039816c9ce3 0x3aa611382210f89 0x1bca755c399065a)) (q (w 0x351e36589f11a8e 0xd52718c95f1c61 0xc1400980f915fa 0x36e44574afd86be) (w 0x3ade75488451cee 0x1ff414ec29d119d 0x3b16182832a9d87 0x205c762835f1d85))))) (q (q (q (q (w 0x2bf43e24ec383e6 0xa7411682250ffa 0x205c4178ec30356 0x22cc360887b03e6) (w 0x20bc6d98eb69d87 0x1ff414e881711e6 0x3b0c37586b104aa 0x22ba6d9c87b0ade)) (q (w 0x21146dc882f1cee 0xc1475588f31b73 0x211475489de9d57 0x123c15883a716be) (w 0xf7c1ed8c0d12da 0x3aac40b81a713f6 0x2d7e43d88b31142 0xd7c1958ea91b71))) (q (q (w 0x2d7e1828b5f0ffa 0xc142888bab00b9 0x3e41af8db31156 0x20ba02ecb5f0ffa) (w 0x2ee440b8db98356 0x22ac43d87fd00ba 0x350c422405d9b66 0x22bc0d58817126a)) (q (w 0x22cc6d988ab105e 0xe3c5e04d4390f6 0x69c2988817124e 0x39e41ce89bf13f6) (w 0x20bc43d8ac3108a 0x22cc5af805d1a86 0x13842a08cfe80bb 0x1b042828d3d09be)))) (q (q (q (w 0x1746d988ab060a 0x21ec0f988171b72 0x19045ff405d80ba 0x2a3654684f896bf) (w 0xc145ffc3870651 0x20fa02ec05d06ba 0x350e1ff840105da 0xa026d9c35d1d89)) (q (w 0xffa149c293057e 0x1afc38042bf85da 0x1b2c1dc88b29cf3 0x240c754832e9d57) (w 0x3b1615787429d87 0x226e695889b1501 0x33f2540cc211641 0x34ec4594b21870e))) (q (q (w 0x34ae36486cb1d56 0x34ee1dc86d91a75 0x9e42a38541197d 0x3b1e183837d09be) (w 0x267e70d8547133d 0x8c2763c50b1d8e 0xdfc738832d1756 0xe1c4cf8e719d8e)) (q (w 0x13ec388839d060e 0x1ff428188951a62 0x39c2763cb2106c6 0xc1c69884fb0e22) (w 0x1ff42818895133e 0x29ca738cb2106c6 0x39c4267871107c6 0x1f8444d88b31d8e)))))) (w 0x1ff428188951a56 0x21ac35a84fb06c6 0x226e1c38b2100ba 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,201762665545732),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(28,71335072704722791719600261),(45,7969898764533436194961),(46,126456119599206),(47,109961364447364),(48,120409141117075),(52,869294795788623926),(60,108312365498509),(69,1824000733125787664),(73,61964385010237664622903430),(77,12215214247),(78,100617461989529),(79,95668115996806),(90,990895282651873425),(95,9445804952208547651729),(120,84024698142543592942665746),(123,10671562899),(131,1967586869847340681245629293510674),(137,3283813213184631152665),(157,1081711380995362125482150440997936292927086610),(159,9408965498459691147421),(166,75565907353105058673950866),(168,6044420535703748113821091779346467),(170,4665268676441197722926131022569497),(175,864777446627999785),(187,4686004453566807531547),(199,274854729019146898384798203934),(201,60453338465729464969191577),(210,3246811620502199762961),(213,8486529150700889645085),(219,193137990638882247014594314256),(220,237708063293524588113074257936),(243,4501537023824492797987),(245,193138293128650120546559967261),(248,9076653869361651818659),(249,140200014946461),(250,75566940559930969036349590),(252,75566239552130970010542236),(253,11611168925),(255,262470492037476321247178825746),(271,18112881600840248593723887170487468036),(280,125355869642899),(291,30829600855720030204215300),(295,100067236438178),(296,126455515504802),(297,126456052375714),(298,1144037463540572278),(299,10846928735012479344649),(307,4095645584566042001416),(312,6778749005),(322,2393517471524357842078643035291669),(328,12818325552),(329,1053939631060721826),(331,41542594117089027226949866251921531013),(333,193140408490507962174721302532),(334,53330676260889),(336,292768064330965033),(351,9445602264933595545775),(353,105015240040582),(354,77380624464303882124443856),(355,125357748953229),(356,567045151469744803127403757722),(358,3578997135614587117588),(372,7121267466302190198918),(379,58337681405931214381228185),(413,34088551759894),(417,1035953270701211689),(419,77380661339775979484553399),(423,257520848017082000808675057681),(424,855785096552431766),(427,972878686864162969),(428,4989928379747248906986446492213256),(445,104466222497946),(448,855787295038873754),(470,23576414949483170154922000),(472,38084041293692784118841360),(482,127005875363990),(487,1148522920622030982),(489,125907840114851),(494,436884902143983641),(499,77682191642742458437296268),(504,619040748924427580306193948826),(505,7248388125),(507,76775239001092608731791486),(516,887298196832829572),(517,109412279795844),(518,1022406185653944452),(525,125909249663177),(528,8560320698774203957381),(532,1026932878649892996),(534,21878079559),(535,21878325319),(537,15436677319),(547,14765596871),(548,140203505017010),(549,5152044032257279179542126351687710),(552,869298093920960666),(553,1153051261744521392),(555,15369732229),(558,8560226109437932511365),(559,1044945627757355141),(566,1824016129241759820),(567,1253503),(568,923326993851793540),(571,1842001386934575125),(572,1026932878649893029),(573,986377388634980484),(574,1058434982672908420),(576,128657491853447),(580,468429892825489444),(584,26642808903),(588,1153052362061488304),(596,436900846807654432),(601,1784985752922640011843846539378692),(602,15369732297),(603,15772475565),(604,1108009768114151602),(607,74356907471763763817275445),(609,1513254010118275088),(610,1513262256791060496),(618,1008921229187940496),(620,218259098591250),(658,995415926924345522),(660,148380726297219542957246421089412316282884),(666,4685909893919765954589),(671,32040076413534073967443996),(683,1576312652513886238),(684,1576329145188302878),(692,1787984580960362514),(693,633902378359595160186630832262),(694,1144037465621479582),(702,3579091739247529959453),(726,14765719621),(735,1053968771944571042),(759,974901),(761,112713432015001),(764,1071984270166769830),(766,9445881511203122495670),(770,126457259827301),(777,454917443333496873),(788,633895425966095133300089233584),(792,131403183644834),(797,481942341511651369),(810,463904850170945558),(814,1648378493627318318),(815,1648386740300103726),(824,1144045712696983726),(832,5071211538142560840257239738892450),(872,855785096552530073),(873,572022030372397118),(886,4686026994657910317094),(891,69826371108926),(892,139653010940059),(898,1153061708313116862),(899,30240126902313),(906,30224768984008544149979140),(907,1751958535203831884),(908,216056316706820),(909,218255339962372),(910,118761014403205),(911,220454363217924),(912,1806001730732277836),(913,1783468336479453200),(914,224852409729028),(915,1842015131635269648),(916,193140408490553001469529890820),(918,103366375415961),(919,3350793),(921,3219725),(922,3285261),(923,3350797),(924,29017208394613596604317712),(925,1765453937969971216),(926,219908366032914),(927,240187571330339487295050465325),(928,3219733),(929,459406197741830160),(931,3219781),(932,3252501),(934,3350805),(936,3252503),(938,3350807),(939,1256553776073105426),(941,74356059205296692592320662),(943,61964385023750113577926813),(945,3252519),(947,3350823),(948,3219755),(949,56826192044940165097242632),(953,3350833),(956,218256615219225),(957,89070240825423),(959,3219821),(960,3252549),(963,3252551),(965,32947139744651717431099436),(966,4095654622005155168302),(967,1783483732595425356),(968,31435318265738591692202009),(969,1769972933713313868),(970,1837526928123871308),(972,17281911249664149852270349782383558680),(974,21103644608691702721597055422102224912),(975,3285359),(976,17114652835),(977,3837138964855463813125),(981,900808995714924616),(982,127008962584749),(983,1107989974287310995),(984,774708206148550700),(988,89070240825384),(989,1144003375592931454),(992,1026909785281298532),(993,729668911339962396),(994,1035916984536039526),(996,810737003167514676),(998,864780198695960640),(1002,819744202422255670),(1005,36875964177441127523360786),(1006,9224196290704877682822),(1016,729666712316706840),(1019,106115691053190),(1029,1148524018590261382),(1031,386269332112014665571836854288),(1032,1053962173263609884),(1041,67103463518295251674701958),(1044,75564800503415292904472710),(1052,140754602614895),(1054,425883413369146834369548369936),(1055,1013416030708703366),(1062,65893393955513706374054028),(1065,1013405584475758726),(1071,990880988262350980),(1074,106114751643782),(1079,120958292639876),(1081,129757741859017),(1082,97318390186118),(1087,986377389238960260),(1088,34088551882774),(1089,1026906480504512540),(1090,101165808427144),(1091,743153319124181090),(1092,217710550695965),(1093,7121226932256075022470),(1095,9371815289185559822430),(1101,8486515689937571725401),(1103,1148524019731112070),(1105,1148524020670529670),(1107,140200551514246),(1114,125908847100105),(1115,4058752127206357917737),(1116,869299743725060230),(1117,71333670806227931066753164),(1118,8597218676226257166501),(1119,23575861470594267242283024),(1120,11878801470),(1121,1941626),(1122,32039854985043495507607556),(1123,15089873544343584096289),(1124,3691421716),(1125,3984965149814423920681),(1126,486445391383207977),(1127,53330676531229),(1128,9445746397716004733073),(1129,53330676531225),(1130,55528894382121),(1131,1044961022799421613),(1132,463904850171019305),(1133,15906611322),(1134,7121240444705097097350),(1135,1769565),(1136,55528894382125),(1137,905318643394617489),(1138,29140413947945),(1139,11073396786),(1140,436900846807285789),(1141,8707732492637753811089),(1142,1810540),(1143,1941725),(1144,4058752127205888016406),(1145,12148048029),(1146,15436677225),(1147,869292046472691846),(1148,77380071066480321991770272),(1149,35667370430758769427669033),(1150,1004372544080232558),(1151,35737349365785),(1152,100065961246871),(1153,103366442524819),(1154,15101264029),(1155,1769541),(1156,32039854985043496313012240),(1157,122606016749714),(1158,75565981140072006790832262),(1159,833265447134036008),(1160,1049449226176331828),(1161,8412440461270913384512),(1162,1153045214430568608),(1163,56631627382820),(1164,15101288607),(1165,8302007716801951219848),(1166,1031427681110368419),(1167,9408965483614203953306),(1168,923341288442667148),(1169,1126004372595384474),(1170,8043699254927570608275),(1171,16846201052),(1172,34088551882790),(1173,9445881521099196866743),(1174,30240126828564),(1175,1044961022799585444),(1176,135802438254746),(1177,7010609525906927206550),(1178,8523653165),(1179,127008090169494),(1180,103366241132707),(1181,1062977070912282820),(1182,995399983871271059),(1183,10335994003),(1184,1107991623554752662),(1185,77378373745326066475729030),(1186,6778748973),(1187,140200082071702),(1188,1022374296796299300),(1189,6936804534662213116054),(1190,887268507200036900),(1191,1153061709118423230),(1192,972878136839708804),(1193,631417430230333954716138209414),(1194,9408708773487305965718),(1195,1126003273217990829),(1196,101167352037523),(1197,172883715516359266454637735780497504747524),(1198,1062977070777671843),(1199,10537345171),(1200,1062977070778040521),(1201,1605725),(1202,69822587350213885338714246),(1203,753715),(1204,15101296793),(1205,4686004453566807547935),(1206,1040492),(1207,1992401498842180239364),(1208,59380540940324),(1209,127007083389081),(1210,1076457628526428294),(1211,9445746397715736297617),(1212,869290396399935622),(1213,1053962173263577112),(1214,129208187396292),(1215,69823350890544),(1216,797232802361991302),(1217,127008962584740),(1218,1254504710997364850692),(1219,16846201029),(1220,135254830006425),(1221,140203236335809),(1222,995382389537726610),(1223,1126006022332670106),(1224,3800358072196287201288),(1225,981870491076845714),(1226,3800484172986323378212),(1227,59380608049188),(1228,127008962584742),(1229,486445941139406884),(1230,328785314464317460),(1231,1130529965408329830),(1232,71334187369106840803901597),(1233,69519949702106698708492308),(1234,90713266470932),(1235,9371981940516935483481),(1236,3246955742287815188500),(1237,3578997135614385790996),(1238,9408708775686396182662),(1239,262472608100391528860559532077),(1240,35738288889881),(1241,17047142519),(1242,8523620381),(1243,129757876101284),(1244,3837215526049129201672),(1245,1031427680909017261),(1246,53330676416541),(1247,35737148137504),(1248,531485236082286662),(1249,1153051260939010159),(1250,1053967671627415709),(1251,454893802491289620),(1252,193135270555792614949463916548),(1253,3691421732),(1254,31133492715770148257153028),(1255,59379802349604),(1256,869295895300309149),(1257,1058452027922112666),(1258,7986749469),(1259,3557105699),(1260,1802441),(1261,30240126844950),(1262,1941596),(1263,12148121764),(1264,29140413816857),(1265,8188076061),(1266,1148555359436554403),(1267,1148544913740734662),(1268,725132872495333456),(1269,106115490029721),(1270,213857293451268),(1271,77077138392078892192178310),(1272,69826907979838),(1273,990895282853224595),(1274,3579064702804546625565),(1275,6174449684),(1276,140203236565190),(1277,1040476),(1278,74355690216362675144237088),(1279,941305654743334944),(1280,1008906378532003876),(1281,50581092016169),(1282,6174449700),(1283,14831493156),(1284,1126006021996912794),(1285,12953493657),(1286,13422878825),(1287,866596112242180293896524005406),(1288,125347882704933),(1289,860244157367992361),(1290,869298644145586204),(1291,1008904733694394464),(1292,574474002033400401733704695926),(1293,1108007019066622150),(1294,1076430138118160446),(1295,6789226065828122878088),(1296,1810559),(1297,4501537032623471943730),(1298,1108007568620593299),(1299,75566645439072129009426595),(1300,11073413173),(1301,55529028624425),(1302,125355868725285),(1303,9445804951657180954797),(1304,9445881512850846253229),(1305,9445602264933595480097),(1306,9445881510651823202480),(1307,1148524020469481626),(1308,9445881489758954561696),(1309,9445602263833278414911),(1310,139652809195564),(1311,1153052360249286801),(1312,6420246148357993767059),(1313,463904850171043881),(1314,14497120349),(1315,7416460407477615337608),(1316,38084041298201331548536848),(1317,1144018221348667436),(1318,109958210035752),(1319,122059079704726),(1320,29620711947609596695445539),(1321,9408902454662783312048),(1322,1148545463832297638),(1323,1126035162142228643),(1324,1126035709280878762),(1325,31435318265738590416936968),(1326,139649520205868),(1327,1071986468787331217),(1328,1153052361323290800),(1329,869298094389772316),(1330,1153061708850094270),(1331,1153051262548844593),(1332,1058450378654671021),(1333,1058450378319044765),(1334,57181383008292),(1335,1810554),(1336,100067236438181),(1338,71032730632416633300484259),(1339,140204242903215),(1340,1126004373065146531),(1341,7268485587786690797576),(1342,1582183945549855294934464673742852),(1343,1153045214564942025),(1344,2576168112700423023446021053456414),(1345,8523710556),(1346,486445941139087396),(1347,8449410519962276364451),(1348,8670816488142069334179),(1349,3837386668332527419400),(1350,9076689879463214628926),(1351,1112518865702125732),(1352,27203708975713964217704478),(1353,140203706269879),(1354,1148524020469481642),(1355,1071984270166999241),(1356,495452590638030889),(1357,9408708773487305949344),(1358,140200350507178),(1359,1941709),(1360,14765629581),(1361,923341289516540074),(1362,218256615301124),(1363,120409476751517),(1364,120408536825988),(1365,135255702675634),(1366,999917877955051654),(1367,109961364119641),(1368,123158725328985),(1369,1144024266716463193),(1370,122060556427418),(1371,8264871011734195830873),(1372,125357748199465),(1373,3246919708542524096529),(1374,1008928926708801727),(1375,105009870544921),(1376,13758963869),(1377,15369412781),(1378,9371954915622247776439),(1379,57430913236229549018423446),(1380,3286111874179291240596150509764612),(1381,38387748636754321294737454),(1382,75566571413370964429291557),(1383,9408852908468805566609),(1384,554626153516774707917492453380),(1385,125359358812256),(1386,436884899929210900),(1387,1148547113166889158),(1388,3726571101399275610120),(1389,3837170490052855488520),(1390,17281546109339997427650671166688919556),(1391,193135270371347692210505252868),(1392,8265006131268627398803),(1393,35738289020969),(1394,1053962173263740972),(1395,122060287426631),(1396,846777897163530403),(1397,4095654622002202001424),(1398,1053962173263904832),(1399,1053962173263806516),(1400,3837107435809445978117),(1401,14623090117770467913338498048474644484),(1402,3579064689608527872017),(1403,38387305919409498479771664),(1404,463926291654434857),(1405,38387305919409498815537198),(1406,9076834012796856508563),(1407,628911625031406149845175746576),(1408,1053962173263822902),(1409,1008892082800304153),(1410,101167217917989),(1411,32039854998555396720361488),(1412,486445391383273513),(1413,14610393306415957008400),(1414,29140078370836),(1415,218256615178244),(1416,40878588658345829868817308748528033828),(1417,831925026319285443900576366608),(1418,14496276549),(1419,128657491853352),(1420,846777897163530373),(1421,8523792463),(1422,237708063957665923211175624720),(1423,572024230804463647),(1424,12953518261),(1425,53332220174368),(1426,75566940325728392431321220),(1427,864794494696194200),(1428,106115490046133),(1429,4353900032386247475235),(1430,3837251552646923583513),(1431,468400752277372933),(1432,396351403905458196),(1433,58337607600940521368158248),(1434,486445941138989091),(1435,3246910701343672049672),(1436,14462819353826146312208),(1437,100067638698036),(1438,53330676416537),(1439,9445602264933595349041),(1440,3837125451857222836232),(1441,1148524020133961894),(1442,56631627194404),(1443,35737819144217),(1444,3837377657284981891077),(1445,1062975419295498403),(1446,14610172622886114959385),(1447,2393517470617405200426043208499204),(1448,3837170491702391414819),(1449,982955825293259964260374749202),(1450,31433584114150981452881941),(1451,53332488683599),(1452,31435318297265438485454873),(1453,3579064697305511960584),(1454,1157550457016320096),(1455,57181383196717),(1456,35736879570961),(1457,3246847647099859902472),(1458,14905257468874591666192),(1459,77380661420849021799080155),(1460,688321260203095446328816320520),(1461,14499379560206500601874),(1462,1071984270166646947),(1463,69823350825001),(1464,436884901003075609),(1465,2109588495269298967992738181750792),(1466,30529029805962833669799940),(1467,1153061708850094302),(1468,4095654622005155168305),(1469,499956736397221924),(1470,55528357437476),(1471,436899747295649815),(1472,572016533284102180),(1473,3246811622151735681029),(1474,127008962420909),(1475,554629177676250378731163729936),(1476,1153061708313116735),(1477,139653412601948),(1478,9408965501206054174854),(1479,1126035161940926611),(1480,815249400700108957),(1481,1040450274668765331),(1482,69217681669002059599462444),(1483,8265010643660253265948),(1484,131403854700709),(1485,468429893160771625),(1486,9445602261634590810272),(1487,9445602264932588716189),(1488,572024229194113079),(1489,69825297129527),(1490,3837386668332997222408),(1491,140203504967863),(1492,140204243165382),(1493,15369699529),(1494,216057726263300),(1495,887309743919513732),(1496,9076622342513851834518),(1497,1769677),(1498,6346382552037966684181),(1499,1153045214162165920),(1500,15100780697),(1501,38387305919409498479984711),(1502,4686004462363571839029),(1503,9445881521095505477766),(1504,1126004373065015443),(1505,454892702778163205),(1506,324298208115310596),(1507,292170473846215008877449199620),(1508,69825498456095),(1509,53330676473887),(1510,13490487449),(1511,1837535724686655533),(1512,8671001134076987064454),(1513,240188176235921611682650202128),(1514,3578997142212260896793),(1515,14497161349),(1516,572022031244836955),(1517,828762947623002258),(1518,1148553160682168498),(1519,8191327206726605135913),(1520,14647169698224553762867),(1521,4353679326865300561939),(1522,103366241173541),(1523,811100),(1524,869295345544568996),(1525,310777513762848792),(1526,436900846807261209),(1527,1802309),(1528,314468809833471633321965903888),(1529,3984965149812410720297),(1530,454906446874968093),(1531,193134666092882810383789850628),(1532,313097831181161593966027814313167885205529),(1533,218256615178265),(1534,29139474292761),(1535,106115221594290),(1536,16510550151),(1537,53330676359185),(1538,262472608100391528860559532080),(1539,33551602663468981058895918),(1540,14610298741271021862988),(1541,1783492529762345038),(1542,745501),(1543,794715),(1544,8486204891526913531925),(1545,4685936901221664596009),(1546,14499672296930857369604),(1547,193135270740314107678650736649),(1548,1769594),(1549,9261301478267661230121),(1550,193135270371347694958948777988),(1551,240183944073206745197961347088),(1552,876589),(1553,29140413898787),(1554,29319919509874975954878481),(1555,125358822719653),(1556,1040457421494337698),(1557,120960776216709),(1558,1108014716520554662),(1559,15772475593),(1560,91882088771732427979923472),(1561,631420149132768903022609932435),(1562,887266307975061540),(1563,468429891147571236),(1564,3557007379),(1565,38386641751037957797814297),(1566,55531981414441),(1567,4353900032388126613551),(1568,119686534126692401072554000),(1569,119687235224578136406892576),(1570,572022030170857527),(1571,3579064711051554848799),(1572,77077507421541457189904486),(1573,53329871011869),(1574,2804229396312455528452),(1575,7248191524),(1576,55528894341156),(1577,6778429485),(1578,50581091885081),(1579,53329870954521),(1580,76775866352528397821984915),(1581,13289054361),(1582,55529028624429),(1583,57181383073837),(1584,876645),(1585,454892702174224403),(1586,6715430092230976897176),(1587,819684822552518693),(1588,140202632331414),(1589,9408839397116543647876),(1590,869298094323679385),(1591,869298094323474579),(1592,1062975421309026341),(1593,140202900938930),(1594,1040432681274597526),(1595,9445881518899301408958),(1596,3246955748884884955141),(1597,1787984580960264210),(1598,1876169),(1599,1022384193541914674),(1600,970583378695953346030840692752),(1601,77380661420849016429740166),(1602,1148555360443310255),(1603,9445602263833815474352),(1604,137455464104119),(1605,2150158270771006041674036699004944),(1606,864791745782644800),(1607,106115154485405),(1608,101167217918109),(1609,572024229798092847),(1610,14646953510047129419780),(1611,436897547735506969),(1612,101167217803411),(1613,125358822719620),(1614,17114611895),(1615,6936696433977169420421),(1616,70730204146705235658973346),(1617,1153061708850118839),(1618,69826908110942),(1619,1031423831544315944),(1620,262473817026211141840735059986),(1621,31435650374687562141933576),(1622,1783492529426800718),(1623,1035953815222427673),(1624,3579082729848782200849),(1625,122059079737491),(1626,2109623165146849504093262435188744),(1627,74659803306727941327831194),(1628,8228184716111026249864),(1629,1144042962843959422),(1630,3837377684774920298501),(1631,1053968771273293926),(1632,1053962173263970376),(1633,4021804581567745728538),(1634,1058449278471872666),(1635,109961968427140),(1636,15436439719),(1637,9371675658906151977086),(1638,9371936876480968237182),(1639,815246651317002387),(1640,680091924392255496),(1641,15369576601),(1642,122060556427421),(1643,8634121187518869880996),(1644,120409140994188),(1645,9224227818652122194074),(1646,463901001746030614),(1647,1787958191875989522),(1648,38387121451959413522022416),(1649,7248552013),(1650,6778789965),(1651,56631627194409),(1652,9371972910221762240575),(1653,23576045938027306615455760),(1654,148380726297219542957246421087762847514628),(1655,103366442524835),(1656,1053962173062619270),(1657,986392784616702109),(1658,6936768501468087222412),(1659,66498447197157976588894340),(1660,129208187396260),(1661,9224430488882697879727),(1662,12617973941),(1663,128658230165701),(1664,4649079464410648657936),(1665,1153052362329686097),(1666,3579064689608527888401),(1667,572024230804963375),(1668,1153061708111790270),(1669,1148547112495489214),(1670,14765105285),(1671,1031424932129906845),(1672,1031427680909017251),(1673,1941631),(1674,140200014823574),(1675,105011884245086),(1676,99517413482653),(1677,8080529691578614202500),(1678,8707800064226497896588),(1679,100615851286675),(1680,743151115872550920),(1681,1053965472738410592),(1682,4353679326865300594707),(1683,135254830006295),(1684,531454995149824019),(1685,1035951622306357350),(1686,12617949348),(1687,15369699461),(1688,1843357),(1689,1022420481452884122),(1690,3837377660033761067016),(1691,571992890495311913),(1692,8634085144973324542048),(1693,17114603713),(1694,1148553160682152114),(1695,3556974611),(1696,55530236583981),(1697,77379554359468630784540806),(1698,1153061708849963198),(1699,572022030707703857),(1700,1035953818645086280),(1701,905319193217540233),(1702,9224480048271821676722),(1703,9408947489009454252210),(1704,1148555909058478277),(1705,128658230149277),(1706,1053967671761666148),(1707,783714856385847430),(1708,314473646569893875051563532364),(1709,140754603065563),(1710,12953510041),(1711,1026939475719659657),(1712,7711207445555250233352),(1713,869290396399902854),(1714,1062975421308838021),(1715,1148522371201867923),(1716,140204578537635),(1717,98531291680775154728206344),(1718,125906430894253),(1719,436884901003075613),(1720,218256615219229),(1721,14610172622886114959389),(1722,4685824311230846017565),(1723,69826908110910),(1724,436900846807425041),(1725,23576857680343740325371933),(1726,8264956591673263145056),(1727,1582203750474568551306080653819920),(1728,8486533682340547010649),(1729,846764151657406604),(1730,75566940559930969036357815),(1731,69217939927922141136257158),(1732,8449617691592382103648),(1733,1035913684725842017),(1734,16322195845417702990692356),(1735,237708063994631475549702422552),(1736,1026943868866396205),(1737,1026943871886549088),(1738,1765480330611736622),(1739,29017208250474767954706456),(1740,468429891416006697),(1741,1031443075883933894),(1742,468429891147571241),(1743,139653412773990),(1744,8560262138234951311496),(1745,118759605084295),(1746,76773541783527192697798782),(1747,57181383008297),(1748,74357498236005667501949093),(1749,1955584570788981940228),(1750,257522056241767714649928859672),(1751,240186966313923766180714381341),(1752,269902968419197943424791945253),(1753,106115154485412),(1754,981896880563921043),(1755,128658230182106),(1756,1035953265466417181),(1757,846776247694762117),(1758,13490135173),(1759,12349513885),(1760,137455464104083),(1761,1787958192144269316),(1762,982961267783963188100249829380),(1763,35667370430758769427734575),(1764,1144045712696983723),(1765,6678527593585029709868),(1766,7181475932),(1767,328789163828871193),(1768,8449455557607280443525),(1769,237713202408993703785947955224),(1770,14462598670296438546457),(1771,815242252061605928),(1772,103915995856924),(1773,14499672300780288917508),(1774,3800358068347996520473),(1775,986392784616530067),(1776,99515600568360),(1777,6936804533561828147240),(1778,130307497607301),(1779,12148121733),(1780,1153052362330144817),(1781,35736879603729),(1782,3556933651),(1783,619044377214654560520776073350),(1784,126459139874987),(1785,8486231943368093499494),(1786,1031425481885761669),(1787,8187912221),(1788,1130529957152727081),(1789,121507645989011),(1790,61662227387347947641569304),(1791,138004079018200),(1792,311990209229026323196906151961),(1793,887299847174111366),(1794,6612335433154843671790072994504712),(1795,314468810239299996896127688733),(1796,68916889186254535148175517),(1797,2474746156930646931135429555568684),(1798,23576451797930922918289433),(1799,135255098613938),(1800,8634121187518869881037),(1801,125359091155085),(1802,8302034753247350358161),(1803,1837528577391312941),(1804,4685905389769711788060),(1805,138004145995878),(1806,13758922909),(1807,631424986976058851114905682072),(1808,1067482316920995994),(1809,103915995889692),(1810,103907338846236),(1811,69521278327077959415676972),(1812,104465887043737),(1813,89070643503128),(1814,896315288738922548),(1815,29140078198789),(1816,8486281482963860357222),(1817,990911776400056467),(1818,90716622331972),(1819,1148555909125472358),(1820,6174646317),(1821,1031427680909017221),(1822,328789163828887577),(1823,1153052360450637946),(1824,445690453997712922066603458576),(1825,9408965496809148965054),(1826,9224480051020600803506),(1827,7084396501102119764120),(1828,9445746397716005191881),(1829,1148519072331612326),(1830,193134666203617325718492618768),(1831,75566350052433282948972588),(1832,22838594854377779310187031348497074360882765545605),(1833,1787958192144326660),(1834,267424368257533037314429886468),(1835,35737819275309),(1836,1783483733065187404),(1837,1148546563209683141),(1838,1053965472939352160),(1839,30240126771225),(1840,633893310161182119145451241534),(1841,218256615251993),(1842,138004145160245),(1843,396351403905458184),(1844,3837377660034230853640),(1845,9076667383459068944550),(1846,76773209737630265895862390),(1847,1605785),(1849,8523427196882755428498),(1850,15302230123),(1851,6778363945),(1852,1153061709118554302),(1853,8486529189183997968420),(1854,1148544913740710054),(1855,139653413576806),(1856,1783492529158209581),(1857,1067479020399337619),(1858,9224430487233430438051),(1859,7121222423708645408902),(1860,584378730055891833516526239878),(1861,14610307748470075277357),(1862,815241702708314136),(1863,66498041368788904734466182),(1864,8117436686676826235020),(1865,237708063920772435063622270985),(1866,38387158345455809426104365),(1867,69825834000446),(1868,1802329),(1869,1040473),(1870,135255702651058),(1871,9445804950007443751057),(1872,66498041301226114029551750),(1873,1026926280303968293),(1874,8117414164280642871429),(1875,864795044451188764),(1876,8486317520557777764454),(1877,1035934029986095206),(1878,1605754),(1879,257520848127785009090075869192),(1880,3579064707200713932817),(1881,9261256429631769387142),(1882,1153061708850061495),(1883,8486317516158455824425),(1884,8228103644169163210898),(1885,1008927826593251472),(1886,77378373745326615895941265),(1887,77378373745326615895941254),(1888,1108004268877750419),(1889,8486349051803557273702),(1890,3763455573550944206864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471050,get4 s2471050 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471050 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c2d1856310c9 0x142e28584cf0e22 0x267c1be82cb1c7d 0x1daa165c307099e) (w 0x23d402881210672 0xfd441f82cb112a 0xd8c3fe87e10332 0xc1c6958711105e)) (q (w 0x174435889b070e 0x13ca165c39d1642 0x10cc2b1837f1202 0x2edc28588651c36) (w 0xe7428282cb0806 0x2c841b1805d0fc2 0xb2e1c383070e22 0xb5444a8be51b9d))) (q (q (w 0x1ff43f084030a16 0xc1c388882f06c6 0x13ca285cb21070e 0x14409080eb0a0a) (w 0x2a0a3b5c433112a 0x29ce298899f8c6e 0x1dac2678a7f0d1a 0x1ff4285819907ea)) (q (w 0x1544388882f06c6 0xb2c379865713e2 0x21ac35a889b1a56 0x2c8469d88b300ba) (w 0x23445398a5e8a17 0x195c28583e30fee 0xb2c4f886f30aa2 0x1f846958d3b1166)))) (q (q (q (w 0x2c8402e886b0d6a 0x143c6cd42cb8e22 0xc1c679450b899e 0x51448f476b9d56) (w 0x1dac371489b860e 0x14ec40b8637197e 0x1dae16588ab13ba 0x22ca48fc3071529)) (q (w 0x1dac316891f12da 0x1dae54f8637070e 0x154436c83b9129d 0x27764da88b2929f) (w 0x140440b8bed129e 0xd8c3fe82cb1156 0x108c30f4a5f9642 0x27ec2988ac109c6))) (q (q (w 0x12542714a7394be 0x1dac53982c5092e 0x15fa162c8b308ea 0x1a0e25d86831466) (w 0x6fc0e786bf1905 0x1a0a519c80b0db2 0x28cc16246838aa2 0x1c12162c7e114be)) (q (w 0x19ac344868d0d06 0x2192341c40312f2 0x1f841f0837f027a 0x386c18383951642) (w 0x7f41334a33858a 0x110420787430bb2 0x187c02884430b6a 0x180425d84d1112a))))) (q (q (q (q (w 0x155432b86890d1a 0x22cc05089f10de6 0xe7475583b90fee 0x1f8467d89790806) (w 0xb2c4558501105e 0x2c8435a83630ffa 0xe543b5805d10d6 0x28cc1628e1b060e)) (q (w 0x15445108cd484cf 0x33cc459839d13e2 0x386c1338cbf1136 0x21ac35a8395060e) (w 0x22aa133c2c500ba 0x253c45942c59b16 0x140440b8bed058a 0xb2c13388ab0ffa))) (q (q (w 0x266a133cb2106c6 0x1c9a162c641041e 0x1e3429c85810362 0x1efc2a98555031e) (w 0xbc060418f8cba 0x1b3c29986e08ed7 0x99c3868b8a8f1b 0x23cc4f98eb68f7f)) (q (w 0x1efc298853b102e 0xfbc16588ab105e 0x99e1338b2107f2 0x3922165c30b01a5) (w 0x26f443d43ef8a2a 0x324440b43f984ce 0x3b0a3dfc30707f2 0xb74417489b871a)))) (q (q (q (w 0x21ec3df889b108a 0x355c52047bf84ce 0x3dc40b8bc10796 0x20bc75482290356) (w 0x1f8412a89df0db2 0x21ac35a826710f6 0xc1c723838d00ba 0xe342b7826700ba)) (q (w 0x1b3c70b828e9137 0x1c9c1be8bcf04de 0x2f2c72b8c03073a 0x23cc0fe82dd15c6) (w 0xb741fc8817071e 0x228412a86d9105e 0x1ad4133887b060e 0x21142b7805d10d6))) (q (q (w 0x1743df83691136 0x395c6bd43f984ce 0x21ac45086430f7f 0x6ac561884500ba) (w 0x226e133887b105e 0x226c374853d0f7d 0x21ac4508ac3108a 0x21ec41781ab00ba)) (q (w 0xc1c723489b84ce 0x205c1c7826700ba 0x2ee4455405d9136 0x17444d881707f2) (w 0x5140198cf680bb 0x32fa019c47319b2 0x99e15586510c92 0x1f8466c8d8310ea)))))) (q (q (q (q (q (w 0x229c68d43f98722 0x1cc03680771c4e 0x226e42283910fc2 0x211444d88e707f1) (w 0x21624a7c05d10b2 0x20ba519c05d1396 0x21645198a418416 0xbec4a78a3380ba)) (q (w 0x99a4a7c05d10b2 0x211444d839119b2 0xb540fe80d7020e 0x2cf418d831d073e) (w 0x22844a787fd11a6 0x17442c8bcb05f6 0x30e4606813a820f 0x36046dc413b8a76))) (q (q (w 0x4ec40b829d0ffa 0x17442c8817035a 0x205c4de88cf1142 0x41e4598bcb020e) (w 0x21642f788a11779 0x259a083c10700ba 0x21644df88e50aea 0x38dc727413b80ba)) (q (w 0x13f444a85f311c6 0x1ff4417813b108a 0x4ee083886b0a02 0x4ec40b8d810355) (w 0x4ee28087fd105e 0x5f4054802114f9 0x47409183db07be 0xc7417e83210366)))) (q (q (q (w 0x4ec6d7882e8357 0x21644de88cf035a 0xfe2133c81700ba 0x7f452088451136) (w 0x26e21fcc05d10b2 0x22bc669882f11ea 0x14c44f7884518a6 0x261400f87e112ce)) (q (w 0xbf40a7810905fe 0x21641fc83210636 0x41c435826700ba 0x133472887c484cf) (w 0xe4404780930ca2 0x226c5708c4903f6 0xc343f088451c9e 0x15bc4508e010db2))) (q (q (w 0x21ac02e885907aa 0xe7440b87fd1166 0x6cc0d583db01ba 0x22cc09d82670ffa) (w 0x41c02e88591142 0x2fe45668844811f 0x39942988e950c6e 0x21ac3f089fb12da)) (q (w 0x228461d8817020e 0x1ff44698155115e 0x1bac4d385ef04aa 0x17442c856f07aa) (w 0x1a644f1408f811e 0x28e424389e8820f 0x303445986cd0f1e 0x26d429d89e30dd2))))) (q (q (q (q (w 0x41c472884505e2 0x216445084fd1ae2 0x41e047887b00ba 0x23c43d870d13b9) (w 0x4ec083882e8277 0x4ee62b87fc820f 0x216409d81071a91 0x1a0a083c8af00ba)) (q (w 0x1c341c5813b913e 0x1ba44598eab0c6e 0x21ec3f089fb0dca 0x1f8409d4155811e) (w 0x21ec1dc808f10f6 0x394a09dc817011e 0x1e2c3c7889518f2 0x1bcc2b98623096a))) (q (q (w 0x21642f788a113e2 0x14e429888af00ba 0x38ba133c6cb0a66 0x398c74043f981be) (w 0x17ce2f78dc48aeb 0x3ac27c86c706cd 0x31e42f987231d62 0x155425a8433112a)) (q (w 0x25e465282ad0aa2 0x188c31283ff0332 0x21143c582f1173e 0x25b4133839d0aea) (w 0x1f8409d88b30d96 0x216469f85ef1142 0x14cc29c853100ba 0x205c3fe850102aa)))) (q (q (q (w 0x23c43d88af020e 0x154466a8db68277 0x1e2c3108623194a 0x22cc365896d0aea) (w 0x17bc450813b0e1a 0x55429985390a62 0x17442c838b0a02 0x41c40b88af0ffa)) (q (w 0x3a2a09dc08f10f6 0x18dc32788451cc6 0x14040aa85330276 0x205c02e88591142) (w 0x4ee3fe88af020e 0x14246c088df02a9 0x99e28484de82ab 0x205c45781550275))) (q (q (w 0x56c1534107820e 0x4ee4bc8e8704e6 0x5561c583b305ed 0x1f6a17bc60f1509) (w 0x37ec0b345f39a7e 0x228c2b546838282 0x28ac435456b8d7e 0x21ec62b87fd06c2)) (q (w 0x41c02e8859011e 0xffc40b87db905e 0x2774047887b0772 0x3744d1489b902e) (w 0x358c0c387fd1266 0x41c41784011302 0x1f8443283b705da 0x17442c808f10f6))))))) (q (q (q (q (q (q (w 0x1f6e40b889b0fb6 0x41c4178213139d 0x190429d805d10b2 0x1f6c1c48845020e) (w 0x1f6e047887b102e 0x72c47187f7173d 0x227e1098c509137 0x17442c8107105e)) (q (w 0x238e17a87f691bf 0x1f8444d88df1089 0x226e047887b0fb6 0x101c20183b306cd) (w 0xe2c02e82f5039e 0x1744e9836691bf 0x27c09e89790802 0x1f8444d88df0fee))) (q (q (w 0x23c43d87db0716 0xc4c60d837e929f 0x2e7c09e894f0502 0x21644bc809f1116) (w 0x20bc08385c100ba 0x226c46f87f70716 0x23c43d87e10fb6 0x306c62f8e4e9117)) (q (w 0x18442e0805d10b2 0x1741b3882f020e 0xbb41ff894f8fb6 0x237c3fb838b1116) (w 0x21ec3f087db1136 0x238c203488b811e 0x1fdc15f489b8802 0xe2c44d81cf12f2)))) (q (q (q (w 0x72c0e7894e857f 0x23c43d87db057e 0x1741b348df8fc2 0xecc3f087db057e) (w 0x2ab2471c08f10f6 0x27c407585510a12 0xecc43588e31102 0x17442c85ef073a)) (q (w 0x237c40588b31116 0x23c43d87e10fb6 0x17462f885891c7 0x2114083888b0c0a) (w 0x23c43d88e3173e 0x38c2302c7db11be 0x205c62988451b7a 0x17442c88a117ea))) (q (q (w 0x17442c81070426 0xbc52347db905e 0xd9a119c8eb0466 0x393c3fb83fd0fb6) (w 0x306c3f0813b0466 0x7ec1cb82f10b82 0x2fd440b8c53108a 0x23c43d82131142)) (q (w 0x17442c8107105e 0x51474381668467 0x19443708cbf0a62 0x1f8411986370c92) (w 0xe5c38688b30d96 0x2fd440b8c53108a 0x23c43d86051142 0x2164083882f0426))))) (q (q (q (q (w 0x14243fe423380ba 0x32a42988c6309ca 0x1e34370840f0b56 0x1b2c5f98b350b92) (w 0x2254308870d1166 0x20bc10988a10466 0x181402e8859020e 0x37ca119c08f10f6)) (q (w 0x18160fd81671d4a 0x1f1465f80731d11 0x1f846fd854d0a8a 0x4ec30281fb072e) (w 0xbc41cb82330c6e 0x314c5fa8845102e 0x21ec083882f0426 0x216445087e1011e))) (q (q (w 0xbbc3fb408f80ba 0x1e3a083c4070802 0x14dc4fb42338ad2 0xc8417e821d118a) (w 0x18e431f8d3f063a 0xd0c417460581ba 0x1f8415f434380ba 0x1f1604788ab0e22)) (q (w 0x21141d983891a85 0xc84464820b10d6 0x1c443e2881701ba 0x22ac41787fd0fc2) (w 0x1f1602e8859011e 0xf7c1308caf0245 0x1ff406e81a70642 0x205a3edc05d10b2)))) (q (q (q (w 0x1f1443d87db1a62 0x20bc04788ab0686 0x232409f8c108687 0x1b04335886b013e) (w 0x157463b870511a2 0x23c45587e10dae 0x4fe02e88590ffa 0x342c2d084cb197d)) (q (w 0x1f1604788ab0e22 0x129c060842500bd 0x3745208320894f 0x1bc0388817108a) (w 0x1a34335809f094e 0x21643fe87e10996 0x22ac388891500ba 0x162426f406f811e))) (q (q (w 0x1bc65f86630d1a 0x1c4409f87c50aca 0x22ac3f0895307d6 0x1c12037c343011e) (w 0x86417b407191f2 0x194409fc8af108a 0x18dc02e88590c9a 0x191c324813e85ef)) (q (w 0x1c42ae82f7197e 0x245444a806f0c6e 0x22ac388805d10b2 0x24ac1b3406f811e) (w 0x150471b8cbf0cc6 0x1c441a1805d0a8e 0x1c12038c08f1156 0x1bc41f866b0ac2)))))) (q (q (q (q (q (w 0x22ac38887e100e2 0x110a037c3b9011e 0x20bc47a80510b5a 0x140c28285a50976) (w 0x22ac3888915112a 0x39fa038c7fd011e 0x255c422406f80de 0x1ff406e83210416)) (q (w 0x20bc6fc805d10b2 0x20fc1f6805d10b2 0x74c40b83430fc2 0x23c455806f00e2) (w 0xbec4f087fc827f 0x4fc435805d10b2 0x1bc03881d3102e 0xd0c1b5808f1156))) (q (q (w 0x75c4bb406f80ba 0x4fe74b88b280e3 0x1f8417bc39d114e 0x1bc28880710687) (w 0xdea1f5c08f1156 0x15041398925131a 0x168c2cd8853038a 0x165426f43ed8a22)) (q (w 0x1bc04788ab0a22 0x32fc6848d9e894f 0x167c29885410dca 0x1f841f583ed094e) (w 0x1bc04788ab0a22 0x249413c8eb887db 0xe0404f44a7997e 0x1f8425389190a56)))) (q (q (q (w 0xbdc1c0c08f1156 0x23c45587e109a6 0x367c73042f787da 0x150465f8a311166) (w 0x21d41a181d70b4a 0x14443f0839d032e 0xd0e037808f1156 0xe042a081d70b49)) (q (w 0xfb417b8343094e 0x1bc04788ab0a22 0x16142c584de85ef 0xd0e17b808f1156) (w 0x23c455870b027d 0x1c2c4554381873a 0x385404f43ed811e 0x214c65f81490a82))) (q (q (w 0xc344ab8a6906fe 0x22cc09f83a310d6 0xd0c1c0851107da 0x22ac3f08e1b05ee) (w 0x22aa09fc06f011e 0xbde037808f12d2 0x4fc04788ab0a8e 0x22ac5d38b8a827f)) (q (w 0x32fc519886b011e 0x22ac29885470a82 0x4fc42282f7011e 0xc4c485837e827f) (w 0xc5448543438026 0xd0c318837d06f6 0xd0e36c87010e06 0x31dc0eb8bb71c89))))) (q (q (q (q (w 0x14441868b8d174e 0x21644508d7487db 0x1b041f644a780ba 0x22ac3f084a71166) (w 0x37e440b806f011e 0x22ca1f6c05d10b2 0x22ac1f6870b094e 0xfb64178817011e)) (q (w 0xa846f583a11881 0x20bc4e58c3919be 0x21ac02e88591142 0x32fa1f6c81707da) (w 0x28c437e855d14c2 0x21d42698071159e 0x22ac03781d70fc2 0x65c45988a7011e))) (q (q (w 0x144441783eb094e 0x23c45587e10702 0x1741cd881700de 0x1c609f83ed07aa) (w 0x23c455854905ed 0xbc451c407180e2 0x27ec47288b3108a 0x14c402e885912ce)) (q (w 0x1c443d81d90e22 0x20bc04788ab00de 0x1f4202ec06f04ce 0x1ac4546406f8d8e) (w 0x1f8c037835b073a 0xfc01e830d1a2a 0x1f7a037c7d10082 0xf448d40718ad2)))) (q (q (q (w 0x368a047c4fb0076 0x1bc27d833106ca 0xfbc64d408f811e 0xdfc385890b131a) (w 0x1eec36c8ac3071a 0x1ec41ce83a3060e 0x1bc04a89bf07b6 0xd8c3e681990f96)) (q (w 0x23c09781cd1b46 0x4401d803d09f6 0xdfa047c007001e 0x4fe698890b070e) (w 0x8fc4e3810f0681 0x1f3c3e587df05f6 0xe8c3e9813f0a16 0x1743f189f1073a))) (q (q (w 0x1a9435086bf0aa2 0x13dc27987d7126e 0x3c0478e2b0a06 0x1ad40208011007a) (w 0x99a047c4fb00de 0x13cc35f856d0a46 0x13ec0478ab709ee 0x44003803d001e)) (q (w 0xa02047c0950082 0x1f4c49883850712 0x25c008839d0746 0x27c435086a500de) (w 0x1f8c2b686f908fe 0x154404a84f70d7e 0x43e020803d09e6 0x43a09fc70d0e05)))))))) (q (q (q (q (q (q (q (w 0x1602087c06f0d6a 0x37c5e141978362 0x15b429181668503 0x6c461242f78df2) (w 0xfae283810e8703 0x1c3473e86a71cf1 0x1b0c27c82f70cce 0xe1c3e5823f0fc2)) (q (w 0x254020803f007a 0x6cc3e9819900de 0x4400c81a90f86 0x2b2217bc007001e) (w 0x47c06f80d71846 0xbdc3e781a10362 0xcfc1a0839d0572 0x64715806f0d6a))) (q (q (w 0x23c0088007001e 0xfb408b88c887db 0xd041ce82f70f9e 0x38ac03786b5067e) (w 0x42c46443ed8022 0x1bc0088e2b07da 0x15345508e9087df 0x1b0c55e84f8894f)) (q (w 0x264413487e105ee 0x10401e88f303fa 0x1bc50687cb0fae 0x6cc3e981a90f86) (w 0x38ac003800f0032 0x293c4dd42f78022 0x59c03d82c70a56 0xbdc2a28e9109c6)))) (q (q (q (w 0x1f3c1c383eb094e 0x1f0c1f6811107de 0x6640d981a90fa6 0x640468041007a) (w 0x447158007001e 0x264476282688223 0x34b217bc0511b9e 0x130417b83eb83fa)) (q (w 0x1445ad8443087e 0x138c20787cb141a 0x1c0078019070e 0x1bc04780111c56) (w 0xfb608785070fae 0x1eec36c86bf1c3d 0x44003800f0746 0xfbe03783310082))) (q (q (w 0x183c285cca70fbd 0xf6a2c5c00f0c2a 0x3c1f687cd07de 0xfb60888011000e) (w 0xcb417888bd0d15 0x19c41c38cb70c6e 0x1a9436187d31506 0x31ac27c829d0fc6)) (q (w 0x15144c685230f86 0x11fc26a83ed0a62 0x234020803d08e6 0x3c00c8097012a) (w 0x141c0088e2b000e 0x1445454097821e 0x162c1f7c7cb07db 0x1b0c196805d03fa))))) (q (q (q (q (w 0x15ec2a884f90d4a 0x1f5c020803d0a62 0x38ac1c3810f0a0e 0x3c00c806f011e) (w 0x1f7a2cac011000e 0xfb46538dd7168a 0x1bc00786c300ba 0x142a2d6c58b03fa)) (q (w 0x1bc00783ed122e 0x1f7a285c58b03fa 0x199c4fc85ff1292 0x138c207850b0fc2) (w 0x162c2d684f90ada 0x10401f803d03fa 0x43c28387d7012a 0xfe2ca80111c56))) (q (q (w 0x25c08883871a5a 0x165614e87c2812f 0x44003800f11e6 0x1c3e68e2b0032) (w 0x1f1604b8011001e 0x1afc3f183a311a5 0x14c42bd855109f2 0x38ac0378041007a)) (q (w 0x4400780070f9a 0xb1c114807a8fa3 0x1f0c0b684e30942 0x16b427c855117da) (w 0x64020803d0fa2 0x447158007001e 0x43c28387d7011e 0x1ee04a808d03c2)))) (q (q (q (w 0x1f1403d838f0b29 0x3c00c80970f9a 0x4440088e2b000e 0x25447387ce812b) (w 0x1e3c3278070812f 0x395436685390f62 0x18dc3c686e30dd2 0x1f640088007001e)) (q (w 0x337c3e540719a7e 0x1ba436685390f1e 0x34fc3ec878d0dc6 0x1794120871e83c3) (w 0x17434f86090e7a 0x1e2c4db86250c46 0x14cc36f85f30fbe 0x1ad469f87d90a72))) (q (q (w 0x31a43dd44a180de 0x3c2bd89fb0aa2 0x1040088007007a 0x15d42504595811e) (w 0x1c40f085950dbe 0x3c00c87d90636 0x2543e78c79000e 0x43c28387d7011e)) (q (w 0x25c08880111c56 0x1f0c28588f280e3 0x1c00780db0052 0x278c07340958022) (w 0x38ac04a871f0e96 0x1f3c18183010d32 0x64037807105f6 0x1740088007001e)))))) (q (q (q (q (q (w 0x154401e84f90d86 0x43c28387d70082 0x1bcc32d8ac8812b 0x48c19a8047009a) (w 0x44003800f023a 0x1bc18183010d32 0x23cc0fe83ee812f 0x25404b81a90f86)) (q (w 0x1f5c361805d0c12 0x15442aa850709f2 0x3c00c8041007a 0x44715810f000e) (w 0xbec3e786b5011e 0x1f5a04ac06f00e2 0x25e08f80470a0e 0x1f5c2c5850b1969))) (q (q (w 0xa43e1850711e6 0x2b2404b801f01b6 0x1bd41d583350702 0x3c00c80951a0e) (w 0x44715810f000e 0xc0434c86b5011e 0x1c417d87cf0606 0x6cc03d409580de)) (q (w 0x1f0c479838f0f9a 0xf427c855117da 0x25402087bb0d7e 0x1c00780191c56) (w 0xbec3e7808f0022 0x120203dc06f00e2 0xfc3198199094e 0xe3c479807b123e)))) (q (q (q (w 0x15442b38bed0f86 0x1afc36c84f90d5a 0xbec3e780950f76 0xf4715807105f2) (w 0x64047806f0082 0xfe0088007001e 0xfe01f8509021d 0x1c613280a904d1)) (q (w 0x1ba03dc15d06f5 0xf427985511746 0x300435f87e30082 0x24c2047c03f0a0a) (w 0x23c3e9888f070e 0x13cc35f85511216 0x3c69885051802 0x1bc35a8041007a))) (q (q (w 0xf6a020c08d007e 0x144448d408d82e2 0xec01e80dd0f8e 0xec48287c28077) (w 0x14140088007001e 0x1f3c03782fb063a 0x1e3e9803f0082 0x2ea2007c3670801)) (q (w 0x23c00340118d7e 0xc1c1c38a36800f 0xee436c8e788077 0xfe30b805c807b) (w 0x94a020c5dd0865 0x1774338406f8bba 0x2562d9805c811f 0x16fa04bc5b900b9))))) (q (q (q (q (w 0x17c402e410f8bba 0x7862f5805c8223 0x172129c66700b9 0x17ec02e43358bea) (w 0xfbe2fb805c8703 0x172219c5f900b9 0x177412844818bfe 0x128630d805c84a3)) (q (w 0x172253c61900b9 0x177430f44f38d8a 0x162e361805c8a17 0x1722cac6bd00b9) (w 0x16ec02e45ad8bda 0x16e6330805c8b67 0x1722ddc66d00b9 0x19a402e45bf8cde))) (q (q (w 0x10c6218805c8bd7 0x172125c24b00b9 0x92402e424d849a 0x17b649b805c8493) (w 0x1722f8c99900b9 0x279402e45f39306 0x17de51a805c8beb 0x1722fcc5dd11e9)) (q (w 0x2c4402e45fb95ae 0x185e5b6805c8bff 0x17230cca5300b9 0x259402e461b9726) (w 0x18ce4fc805c8c3f 0x172330c9b700b9 0x30bc02e4667985a 0x19b6614805c8cd3)))) (q (q (q (w 0x1722fec5fd00b9 0x2e1402e466f952e 0x1af64b9805c8ce3 0x172361ca1900b9) (w 0x1eb402e44b7896e 0x1c7e3d0805c8d8b 0x1723d0c5dd1991 0x262c02e4347868e)) (q (w 0x1f164f3805c8f5b 0x1723e3c93b00b9 0xf1402e47cb98ea 0x1f3e6d4805c878b) (w 0x36120fac5dd03e9 0x295402e47d18bba 0x1f5e2ee8e7a8fa7 0x1723eccbdd00b9))) (q (q (w 0x112402e47db9ce6 0x17675a805c8893 0x2bf23efc5dd1be1 0x17746e447e18bba) (w 0x19ac1e087048bbb 0x15d636585748fc7 0x1c4fd853110bd 0xc1c35f8dee8ffb)) (q (w 0x11f4238847b0db2 0x28ac2944817800e 0x18dc2ec87c10c82 0x37c0fe86cd0d9e) (w 0x272c69f86e50dd2 0x1f5440b87c913ee 0x102442f8c9d0a62 0x1c3dd840d0ef6))))))) (q (q (q (q (q (q (w 0x1b3c1048cec8a53 0x1b94374831b0502 0x318469f8c5312ce 0x14a63fe8528902f) (w 0x15ea3fec50709e1 0x2172417c555163e 0x109468e483f94c6 0xddc14b809e884b)) (q (w 0xaac45d827306f2 0x4f40ae88f70ebe 0xe4424b84a300e6 0x2b7408f4845800e) (w 0x2caa429c1a500a2 0x14ec3744859885a 0x21ee160824e90d7 0x27a445c63710d5))) (q (q (w 0x1c3fb409f800e 0x1f7600387dc8fef 0x2192414c0071051 0x1c4ba4865800e) (w 0x21d60038874911f 0x228a405c0071015 0x1c4534895800e 0xf3e00383ce9143)) (q (w 0x22e2161c0070585 0x1c17448a3800e 0x229e0038aac85d3 0x2372238c00708e1) (w 0x1c23e48ab800e 0x11ee003847a88fb 0x1022206c0070819 0x1c4374409800e)))) (q (q (q (w 0x22be00388f690df 0x21fa459c0071551 0x1c4a1487f800e 0x22ee0038b249173) (w 0x2f4230fc0070c3d 0x1c5d748bd800e 0x2376003897891a3 0x24a46fc0071359)) (q (w 0x1c5df4093800e 0x23d60038d6291c7 0x27ba411c0071045 0x1c42f48f7800e) (w 0x23e60038d8690bf 0x3afa482c0071905 0x1c7014915800e 0x246e0038d569233))) (q (q (w 0x3a3a495c00719e1 0x1c7434937800e 0x2436003890c9277 0x3aca4a1c0071d11) (w 0x1c7364949800e 0x254e0038ea0929f 0x15aa09dc0070275 0x1c44d456b800e)) (q (w 0xafe00382be9137 0x1ab2003c007020d 0x7ec0a641078b16 0x22ba0a6c01304ea) (w 0x259600389150386 0x34d415880a90535 0xd04521817d132a 0xa6e11f82fb0bde))))) (q (q (q (q (w 0xb040c380bb013d 0x23414240bb8802 0xf7c1058798811b 0x25a61898a16850b) (w 0x1a024b9c0fd06a1 0x1ccc39544a5894a 0x228a029c05300c6 0xd84200840705ea)) (q (w 0x1a061b08a9a80c7 0x18c1ff83bb11e9 0x1cae3fb837e8777 0x3272399c5231a45) (w 0x328a4baca9d0fbe 0x141c2f649778d82 0x260612986fe92f3 0xd5a4c1cb03137d))) (q (q (w 0xc146fa43578a12 0x1b043f0498b86be 0x26362188ec08fc3 0xeec0e1c1c310c9) (w 0xc241858018932b 0x268e07e81309333 0x1c024d3c2671561 0x38724d6c59504a6)) (q (w 0x22b24dbcd2319fe 0x2543e949b993f6 0x1c1c41547d3807e 0x31cc67f49cf9082) (w 0x277615e865e93a7 0x98a4f2c545136d 0x2d3408b89e78572 0xf7c5718e630642)))) (q (q (q (w 0x27a6105889905ba 0xdf4213827f08f9 0xe2c2718141136e 0x249c4098a09154e) (w 0x259c06e85310766 0x22a4472832105f2 0x27a443b820b1cee 0x237440549e98ff2)) (q (w 0x21044f4882a93df 0x392a4f4c9cf10ce 0x392a4fcc2f9046a 0x66c3914a09861a) (w 0x26fc6f582650572 0x82c1428ae31ae2 0xd8443b882b05ba 0xa164a381091132))) (q (q (w 0x404142860b1055 0x27a44e788671082 0x20ac30a8284928f 0x251c08086bd1122) (w 0x27a44e788671082 0x25b431b8960850b 0x10462d4947812a 0x2502506c86712c3)) (q (w 0x404506836109e6 0x334c43385ef04aa 0x273e4e789e9050a 0x36424f4c5130261) (w 0x210414288ad139e 0xc141af8bfe850b 0x187a4e7c28510aa 0xf2471441d583aa)))))) (q (q (q (q (q (w 0x95230fc28510aa 0x273c30f88ad0d62 0x9541b18bfe8c3f 0x215430f88670d6a) (w 0x14c413349cf850a 0x215418389ce941b 0xe5446f49cf850a 0x21544e783630396)) (q (w 0x2f9414648df850a 0x6e41be80a304de 0x26fc72b839d0742 0x1b64183838f15c6) (w 0x53c46f887705ba 0x273c08488411132 0x215430f88671056 0x14f471c40a3850a))) (q (q (w 0x210444c87bf0373 0x9be30f88671056 0x204c1378a0b10ed 0x28e14288550146) (w 0x1754137c2c114e1 0xb063e980950c32 0x191c3268d5b1a45 0xb0601f82530582)) (q (w 0x210430fce771055 0xefc27787048f7f 0x94c182835d12aa 0x22b431988670e1a) (w 0x215435886b30d6a 0xac432f44ef850a 0x23642f281fd04ca 0xb04196823f0c16)))) (q (q (q (w 0x1c3418383870f6a 0x22b4433882b0f26 0xd7434c86970a7a 0x1b8c61086e912da) (w 0x22a42778c0d1642 0x215442088990f7e 0x10412942c1850a 0x25323dfc4f10e0a)) (q (w 0x24ba46fc841041e 0xa1c6ee494d8c3a 0x2104448805104d2 0x8fc05187f90c16) (w 0x210432088a918fa 0xd4a4aac2c11056 0x22b464283bf04a2 0x1a8c353853113f6))) (q (q (w 0x18dc20e887309c6 0x2554433835d060a 0xb0432088a9044a 0x273e14288551082) (w 0x144134823512b1 0x7f46c489cf1122 0x1fe442086411152 0xb04415860b0146)) (q (w 0x21544aa886706ba 0xc141ae832b050a 0xa1442a895510ce 0x22b47338d4692ab) (w 0xabc16f87d30e72 0x9a46e78443046a 0x2ac4207861500a2 0x21cc3e381fd1122))))) (q (q (q (q (w 0x255404a803f0cc2 0x190c45484ef1056 0x226416086370c82 0xb0605187f91082) (w 0x10fc215858b0f9d 0x13be01f8095081e 0x25564be89e509c5 0x2ac430a805109de)) (q (w 0x20ac05187f91122 0x10744aa44ef807e 0x2662277c03f09de 0x13bc19685d7084e) (w 0xa1442a8095007e 0xb04479881289df 0x22422ebc28510aa 0x16d4439895587da))) (q (q (w 0x138c2a289b70c8e 0x256630580a30ff2 0x7f44ac841d12a9 0x20ac277860b0bae) (w 0x204c6478395107e 0xa1442a82c107aa 0x20aa277c0a30ff2 0x13bc4548641119a)) (q (w 0x14c44cd48cd9082 0x7f4184891909c6 0x397446f84e292ab 0x20ac46685950fb2) (w 0x175c569823112aa 0x13bc45488410c82 0xa1442a82c11026 0xb045c088ac8583)))) (q (q (q (w 0x13bc454864115a6 0xb062eb81fd1082 0x1c3453b89ef0685 0x175e1d18e9689df) (w 0x28c3fc8e3d1121 0xb0443b884105ba 0x237e4b189fa919b 0x255611a88cd083a)) (q (w 0xc2c69186d70d59 0x107420d87db12fa 0xfc04a828510aa 0x22b446686330b2a) (w 0x1f6e415823512aa 0x21043ed861f1151 0x9940fe88f28c3f 0x210416e860b1306))) (q (q (w 0x28c3fc861f046a 0xb0443b828510aa 0xda46df461f9056 0x21dc420882b1306) (w 0x1fe414288550582 0x2f046c447db8146 0x14c4479838f124e 0x1f6c0f988ad13f6)) (q (w 0x260c57188a9073a 0x2104415860b1b4e 0xb0443b828510aa 0x26da3edc0a30ff2) (w 0xfc6c4866700c2 0x7cc27988ad1b26 0x36fc3ed861f06d2 0xe3c05182c111e6))))))))) (q (q (q (q (q (q (q (q (w 0x20aa142c28510aa 0x1fe442082851306 0x28e16088770146 0x1b8a142c09510e5) (w 0x37418e86990c0a 0x9e432582a88583 0x181672e84e28553 0x28c0fd8ae10031)) (q (w 0x314002865e8c3f 0xd042f28c61073e 0xc7401382091252 0x17bc30185a91396) (w 0x23419f400585f6 0xbec2f789cb063a 0x2d44148166811b 0x640a08dfb016b))) (q (q (w 0x28c1c881fb12d2 0x19443248d388fb7 0x28c1cb813b1276 0x219c72f87f88277) (w 0x61c0c289329083 0xa0c1c98b32830f 0x15ae642856a919b 0x24ce18283930651)) (q (w 0x3024aac8770146 0x1b40928d23092e 0x1f4467981c905e6 0x23dc3ee81f514d2) (w 0xe4436086d90792 0xba2092c0a3061a 0x28c09282550396 0x22bc1da83fe824b)))) (q (q (q (w 0xe2400381bf11ba 0x23744578cf491ef 0xe024acc389037e 0x8ac4ac49838856) (w 0x24dc493816d0fb6 0xa9249bc0a30712 0x9e432588bd1156 0x28c49b8e5d1bf6)) (q (w 0x138c46d85d89157 0x204a46dc6ab084e 0xbec1b389e1057e 0xafe3fc8867062e) (w 0xcbc19482271331 0x38d463249378146 0x1384207841f1332 0x107e45485070146))) (q (q (w 0xafc43b8c130009 0x8fc454841f10aa 0xa6a002c82b10ce 0x181c48b892d0052) (w 0x10d444c82bf8426 0x277a20fc1091056 0x28c48b895983fa 0xe4c1b18936936f)) (q (w 0x215448389b6939f 0x14289841f136f 0x2fd2002c8a910ce 0x21545cb841f8426) (w 0xbc41b089550776 0xa0c44c825507aa 0x13921ddc82b0146 0x84c48b840f140e))))) (q (q (q (q (w 0x1f846be832a92ab 0x255442a835f060a 0x20ac05185130776 0x33c00c49558d66) (w 0x1b640fa8a791246 0xf6c1ce8de7071a 0x28c36081f31606 0x18fc17e8c4c93c3)) (q (w 0x318c584831b1b3a 0x6c6f388550426 0x181c3fc80a30c3e 0x2784456401b9056) (w 0xb041ed88551c0e 0x318400d88131606 0x10d4415889910ee 0x84c5fe401b8ff2))) (q (q (w 0x4ec42a88130583 0xe241ff840306ba 0x28c178882b0766 0x25564aa87f90036) (w 0x12499c35d1265 0x2642002c8a912aa 0x144051886712b2 0x255600288911056)) (q (w 0x103c1d387390885 0x18fc29884e31596 0x1b2c649896d13f6 0x21dc4f08b61115a) (w 0x2ac402889551266 0x181c05188990ff2 0x1acc448882b1152 0x379c64d4739800a)))) (q (q (q (w 0x1405187390a12 0x264421c8af88e73 0x178c41c83ba92ab 0x1acc02884390ff2) (w 0x16a42e5895510ce 0x1ce442a82130c0e 0x20ac45480051122 0x238c2668d228777)) (q (w 0x205a41cc6d90cc6 0x20e445686f10a32 0x318c46285170d9e 0x1a4432b8c5b0ff2) (w 0x9a416a82390d12 0x255443383bb04da 0x172c31b863f0c72 0x21541098b09197a))) (q (q (w 0x2264359850b0e72 0x22a42d4882b0c0e 0x1600280411122 0x1afc06986f9114d) (w 0x142476080fb0d4a 0x181e23788ac8777 0x356c6b48a2719fd 0x1ce61e982231696)) (q (w 0x1ce427886631cb5 0x88c3278b4b0d7e 0xeec00c86070b6e 0x1405185091a5e) (w 0xb5468143bb8082 0x17a46ee84410cae 0x28c002864f1562 0x10d41dd87f900a2)))))) (q (q (q (q (q (w 0x169c2f344419056 0x193c220889110e6 0x110600286b30146 0x1afc39cc6f11159) (w 0x20e645384f70aa2 0x286c3568d511589 0x219c36388d109be 0x1a5c41c80eb0682)) (q (w 0x195c2e785e50d3a 0x110c25d868d0d22 0xb54270840f084e 0x1fe455880511bba) (w 0x193c5d588910776 0x110421586b30146 0xeee41580050c16 0x177404782cf150d))) (q (q (w 0x1ab400c868d0c5e 0x234408184bb1a9e 0x109c26d88670886 0x1a742ec8341081e) (w 0xb54051864f0b4e 0x3ac13481fd1bba 0x1430586b309f6 0x20ac28487f900a2)) (q (w 0x23e1dd85071122 0x1a9c29886ff1371 0x110c20785d909c6 0x179432b868d0976) (w 0x28c32784e9011e 0x9a40fe8ddd05aa 0x1430586b309f6 0x224428487f900a2)))) (q (q (q (w 0x23e41583bb0a0e 0x138c2da8a610e65 0x12ec221840f0bb2 0x144051864f0d1a) (w 0x1776448882b0ff2 0x136c4688d4f0e71 0x1a5c43385d9084e 0x195c2f288f10b4e)) (q (w 0xb54051864f0bba 0x13ec13481fd1bba 0x14243fc80510d66 0x15441dd85071122) (w 0x1104215808f09f2 0x18be41580050c16 0x131424384850dcd 0x31401389ed0f2e))) (q (q (w 0x24cc5818876890b 0x28c4cc8c651722 0xc7442a47338ff2 0x2c424281230e66) (w 0x176420784270886 0x169c34e86970b62 0x7f46ee80a30c9e 0x1430584fb04d2)) (q (w 0x224428487f900a2 0x121641583bb0a0e 0x12142f286570bb9 0x10ac04784f90c5e) (w 0x7f46ee82d50882 0x182c35984fb04d2 0x14243fc8051000a 0x20ac1dd85071122))))) (q (q (q (q (w 0x2ce461c8b6a811f 0x1f6c49482fb1026 0x110c63280b110aa 0x22b4433840f084e) (w 0x1a8435f86c7151e 0x9a40fe808f0d4a 0x22443fc80511bba 0xeec27d85070a12)) (q (w 0x182c051864f1132 0x1c8a047c82b000a 0x694091811f02e2 0x33aa0d2c0dd1ae2) (w 0xeee091811f02e2 0x173c4b68d4f1159 0x21d42628691090e 0x2fdc4f6816f0f2e))) (q (q (w 0x193c44c83bb01be 0x109c46886c70146 0xeee69f84bb10ce 0x1fc0578c790965) (w 0x14243fc8d3f0776 0x2244207844309b6 0x2aac30243bb8a0e 0x69440983bb061a)) (q (w 0x20ac44c85090ff2 0x354a1ddc8670d8e 0x204c11185b714ea 0x1fe408181a50032) (w 0x23440208c5b09ee 0x28c44c8427083a 0xeec43386c7046a 0x23c11e8239047e)))) (q (q (q (w 0x1384002882b0c16 0x8fc11c823d0776 0x20ac002860b011e 0x3ac58181208777) (w 0x10462d84f70ff2 0x343c36384e1083a 0x8fc4338be910ee 0x2154114882b011e)) (q (w 0x110600280a30776 0xf6c0628e6715a1 0x2c0c09081231706 0x37ac22085090ff2) (w 0x343c5f4881310ee 0x28c1dd88550452 0x8fc4338239047a 0xeee4158005011e))) (q (q (w 0x142444880510ff1 0x1fe2220c82b0a0e 0x2244020805118b6 0x141dd84411756) (w 0x20ac047823f10ce 0x10462d8ab08777 0xeec27d8bab0883 0x14047823f10ce)) (q (w 0x2fa400d40059056 0x245c0fe821310aa 0x22a405184e1081e 0x349200dc82b1756) (w 0x8541018719175a 0x12340228414811f 0x23c48b897104d2 0x2be421687850e8e))))))) (q (q (q (q (q (q (w 0x1fe400d8867047e 0x22a421a860b0d66 0x6e41585071756 0x84c5fa81251025) (w 0x1b1c0808bb110aa 0x179c57c823510ce 0x16a430586b31132 0x20ac2838bab1152)) (q (w 0xafc4db408f8036 0x23c2158c5b10ce 0x2eac454801b0212 0x20ac44c84350a0e) (w 0x23e4aa89168037 0x7f410989df10a9 0x6c44880a3011e 0x28a092c82b10ce))) (q (q (w 0xafe09288a91586 0x142427b86bf0c0d 0xd04075801b0082 0x8fc15f885505f6) (w 0xeee35988671056 0x105c246848b0dd1 0x2b443be80b10886 0x84410082b113da)) (q (w 0x1441f68ddd01da 0x5f41dd87f91562 0x215449482fb0682 0x219c11f8125057e) (w 0x2244415860b0d66 0xf6c17341258036 0x25bc042807f1cce 0x2d3417342bf8242)))) (q (q (q (w 0x6ea1ddc0ad0ede 0x2b41dd808505b6 0x337c3ae876f057e 0x80410880dd01ae) (w 0x5c469f896e8377 0x8040dd899d0246 0x28c14188990422 0x9a46ee84410662)) (q (w 0x316c3fc80510c16 0x6c4488041024a 0x31467541bb9056 0xf6c09081231cce) (w 0x204c5818deb05b6 0xc145f48b9110ee 0x9a40fe81bb10aa 0x182c05188991bba))) (q (q (w 0x1fe402884410662 0x20ac020812518b6 0x1c4a0ddc01b1122 0x13e41ad89330df6) (w 0x1b1c051812101d6 0x1fe402880050882 0x2244415804118b6 0xc140dd82350036)) (q (w 0x7cc58142bf824a 0x24cc43b8713090b 0x1fe400280a3057e 0x6c020812518b6) (w 0x39a445588a8857f 0x1b2c58f8b1d015a 0xf543868b97115a 0x182c35980a30506))))) (q (q (q (q (w 0xafc42a81a51026 0x14422081bb047a 0x1040928c5b0ff2 0x20ac002801b1122) (w 0x383443b41a59132 0x316c3fc8899034a 0x8f400d8041024a 0xafc42a882b0376)) (q (w 0x1bec1b58350834b 0x399c4f888ad0e1a 0x31427c896f0aa2 0x31e4090812301d6) (w 0x8e415f8855034a 0x1fe402881bb046a 0xcc43638c5b0882 0x6c4488041024a))) (q (q (w 0x16002882b0d66 0x280200dc9df0145 0x215404a86ad09e6 0x193c33081fd0ce2) (w 0x1f1c4c380a3000a 0x28c002864f007e 0x19841158968824b 0x49405180050c9e)) (q (w 0x19243288d22824b 0x3aec51741a58146 0x4ea0ddc0a31cba 0x397215fc0a305e2) (w 0xe5c002816d096e 0x138a220c0a3057e 0x110403682c70376 0x6ee05182f1024a)))) (q (q (q (w 0x16e472e8e0909c5 0xe5c09280050376 0x20aa0ddc2bf0146 0x219c09288a91456) (w 0xafe1b1836110aa 0x28c1788a391371 0x210442a44418a62 0xf8c1d9893712ca)) (q (w 0x3162262c0a30712 0x94c2d681e119a2 0x298424b81e18d22 0x642928925034a) (w 0x21546f383071272 0x1fe455880510582 0x49445480051056 0xe240cc82f11122))) (q (q (w 0x204c22084c50146 0x149c2a741a58376 0x17ac1398a6106f6 0xe2426281a511ea) (w 0x204c05182f1000a 0x3020d2c4410376 0x379c02f8429092a 0x1fdc262800706ce)) (q (w 0x49416382f10766 0x1a32220c0a30712 0x10a4328849503c2 0x379c18389390032) (w 0x100c0cc82c110aa 0x138c02883890882 0x22a4002882b0ff2 0x28c1788891024a)))))) (q (q (q (q (q (w 0x6944d381bb1026 0x6ee1c48964834b 0x69605181a5057e 0x226420f838d10a9) (w 0x494454882b0146 0x7841c8881283c3 0x17443341e18146 0x84c12a89cb0b2a)) (q (w 0x22a4002882b0bde 0x142464d42bf824a 0xb0642a801b044e 0x69409280a3057e) (w 0xf6c24288ac857f 0x40c1ad839d1d2e 0x13cc1348019046a 0xda40fe8323044e))) (q (q (w 0x28c49b8939164e 0x7844158051000a 0x22440928ad30ff2 0xeec1ac444190ee) (w 0x219c16d823509e6 0x272c3bc8e6904d2 0x110442a836b0426 0xafc3fc8ab100a2)) (q (w 0x226444881a510ee 0x1441580a30506 0x6960928ad31152 0xa417e82ff1899) (w 0x18fc61b831b0642 0x84c56982bf989e 0xd6641581251152 0x11142704485886a)))) (q (q (q (w 0x121624281a4888b 0x24aa1a3c3470bf9 0x138425b86d916ce 0x111c05183690a26) (w 0x21540f08937068e 0x165412984a1090a 0x165402e81a5000a 0x381c4094495800a)) (q (w 0x379c30f8c611d2e 0x125445686b104aa 0x20ac051889910ee 0x215409288a9000a) (w 0x14946914255890a 0x114c26884c70fee 0x7f45c086370d22 0x22a425b830713be))) (q (q (w 0xbc4250812515a6 0xe4c00281a5115a 0x95424288550146 0x1116226844488a7) (w 0x24dc22983470bee 0x215412a82f10726 0x28c0d284a1090a 0x228438441a5800a)) (q (w 0x165412984df0a46 0xf3c3844255800a 0x144c27183690a46 0x1a9c6918255089e) (w 0x131c22287c50bf6 0x12842ca825309a2 0xd6442a8937000a 0x9560d2870d086a))))) (q (q (q (q (w 0x169c35588870659 0x23b422343478f8a 0x9543458637068e 0x94c0928ad31152) (w 0xd6442a80050942 0xae45c34255886a 0x204c6068deb07b2 0x17fc224863f1cba)) (q (w 0x6c0fe832304ca 0x20ac22385311b9a 0x94c0928ad31152 0x24dc00284a10b2a) (w 0x21dc21a835910aa 0x5bc16a81a50e1a 0x6e051825510ea 0x1c2400c81910595))) (q (q (w 0xcb41e7834b08ba 0x10cc35386ab049e 0x21d4342801b0f8a 0x94c12a82f305d6) (w 0x24dc00284a10b2a 0x10d41ac88551272 0x6e0f080a3034a 0xc6c13489f910cd)) (q (w 0x14442a82131456 0x20ac3fc844106d6 0x22440928ad31152 0x5be0d2870d0036) (w 0xb04109841f1b59 0x6c448816f0212 0x22a441580a31132 0x28a00dc12515a6)))) (q (q (q (w 0x3a9400c416f939e 0x78625b86831cba 0x204c5cb81cb03f6 0x22640b78855083e) (w 0x1441580a30506 0x6c0d287131152 0x4ec0f0416f824a 0x107c4098b9703f6)) (q (w 0x1441582831132 0x69438982f11152 0x4ee092801b0146 0x10ac24086790701) (w 0x7862e5843f0b4e 0x1dbc2178a5b05cd 0x104c392871b0f12 0xabc11b858b03c2))) (q (q (w 0x30c6e78269046a 0x379c4ef801903fa 0xf5445480050506 0xe4c49c812515a6) (w 0x4ec42a893310ce 0x28c0d2801b0e26 0x5bc3fc80511562 0x248a00cc8911056)) (q (w 0x141c36186f90d4e 0x1ac436584310ffa 0x128449b83e5115a 0x1c4c1c980050032) (w 0x4ec42a81a50036 0x16002858b0146 0x2a4200cc2330f15 0x27ec29985391792)))))))) (q (q (q (q (q (w 0x28e4be8cba8037 0x49625e85390b01 0x336a09dc213189d 0x1b3c5e9416f828a) (w 0x300c1ef86e50562 0x35e20d2c1b311a6 0xb9403f81e18ab2 0x11b473187a90ee2)) (q (w 0x14e42998e590e42 0x2c8c1ef88d30562 0x1e2a119c1b30a02 0x205c36784871cc6) (w 0x1ba437285811886 0x2c8c1ef88d30466 0x3022119c5010366 0x9565918c430a72))) (q (q (w 0xb0625684b10bc5 0xb02179c50316b1 0x13821a3c5ef0c16 0x209a1a5c41d0a1e) (w 0x17bc58d4347868e 0x2294020801086b3 0x16a444e834b06b2 0x239c4a64011868e)) (q (w 0x16a444e869d0b4e 0x258c2bc4347868e 0x13f41a5c4af0956 0x182427e843b081e) (w 0x440028347111a 0xbca008c4ad0956 0x2c6c45242f38c2a 0x158438587be868f)))) (q (q (q (w 0x4044318881073a 0x162c2b088a701d6 0x141a383cf8022 0x1fd421a84fb09fa) (w 0x17bc25584ad05e6 0x14245228578868f 0xf3a220c4af0956 0x229422080050a22)) (q (w 0xd1c21d840f06b2 0x12ac30a82f30fea 0xd1e4138435095a 0xd662c584310701) (w 0x5c00a800d0ef5 0x2374335803c879f 0x1201ec80b0e1a 0x74c00244418a1e))) (q (q (w 0x1116387800483a7 0x12223c5110009 0x744002444d8e22 0x7360e6800483a3) (w 0x12227c5490009 0x152c00244538e16 0x12162a3800488bb 0x1224ac4cb0009)) (q (w 0x158400244af8b0a 0x13162ae80048963 0x12263c55f0009 0x158c00244cb8aca) (w 0x14462c180048a1f 0x122a3c5870009 0x163c00244cf899e 0x134e26980048a93))))) (q (q (q (q (w 0x122a5c5970009 0x1624002455d8b22 0x15862c980048abf 0x1228ac5150009) (w 0x141400245638b32 0x15962c680048a0b 0x120ecc1d90009 0x150c00245418a82)) (q (w 0x156e2ad80048a87 0x120e3c1c70009 0x70400241c5838a 0x76e0ed80048383) (w 0x120ebc1d70009 0x166c00245838b4a 0x161e2cf80048b0b 0x122c4c5a10009))) (q (q (w 0x168c002458d8b3a 0x15b62b7856c800b 0x153a26ac56f09a9 0x15bc0ef454f8ade) (w 0x15be2b7871283bf 0x33522c7c091129d 0x1c343f145918a8a 0x165e286898c8b27)) (q (w 0x23320c3c189030d 0x13fc758459986ba 0x166e1b0899489ff 0x5da277c3b909dd) (w 0x11cc70841778d72 0xce2a2803288e7 0x25aa1f6c60d07d9 0x12b46bf417382e6)))) (q (q (w 0x21942f5868e8b3b 0x12c45bb459f813e 0x2f42c245a18d7e 0x10c43fe45a38b0e) (w 0x16b62208baa8b4b 0x173e24a84850b09 0x137a2eec6b11635 0x1afc5bb45fb8a82)) (q (w 0x177445285fb079e 0x22921e7c5050b9e 0x17fe35885fd8962 0xf3c2ff8b1b0bf9) (w 0x17f624284dc879f 0x160c5a90581 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9445732883617782431840),(3,9445602263833815392416),(6,128657491853445),(7,633883637795520631413245477016),(8,6912860213),(10,128657491853459),(11,128657491853475),(12,2211045117290069552535895816839186),(13,4685909886771397009453),(25,986391684031226013),(28,71335072704722791719600261),(29,140200686035098),(30,17114341533),(31,15638241382),(32,13423403111),(41,188188647669256628425568886788),(45,7969898764533436194961),(46,1153061708849668198),(47,109961364447364),(48,120409141117075),(49,9445602263833748177049),(52,869294795788623926),(55,100066766635111),(56,468396903785332753),(60,108312365498509),(61,8154316667874325045405),(69,1824000733125787664),(70,351316509224001589),(71,3800484182882397790244),(73,7564011842070027419788),(74,15369789542),(75,15772442726),(77,12215214247),(78,100617461989529),(79,11678236816),(81,76775349866223328952877182),(90,9224362932138836992154),(93,633883637795520632512555835543),(95,9445804952208547651729),(120,84024698142543592942665746),(123,10671562899),(131,137454121533542),(135,1053967672365301863),(136,131406874599526),(137,3283813213184631152665),(146,436897547534540832),(157,59380406329385),(159,9408965512753543913662),(166,9224353924939582382243),(168,6044420535703748113821091779346467),(170,869295345208893593),(175,864777446627999785),(183,9224358429638721380509),(185,572022027553349663),(187,571991241227755547),(195,846777897297649823),(199,21103746043025664333762027197412261913),(201,60453338465729464969191577),(203,3579082729849251635217),(210,436899745752227865),(213,29319698103928238987485204),(219,193137990638882247014594314256),(220,5167751197),(221,1153027619828375705),(224,88521357631584),(225,106114751668377),(226,88521357598816),(227,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,7121267469051036377190),(235,88520954880096),(236,106113677860960),(237,106113677795424),(239,7084274890716363227233),(240,866596112242157775896306761745),(243,4501537023824492797987),(245,193138293128650120546559967261),(248,9076653869361651818659),(249,140200014946461),(250,75566940379785884094087271),(252,75566239552130970010542236),(253,11611168925),(255,262470492037476321247178825746),(271,18112881600840248593723887170487468036),(280,125355869642899),(281,38085074464489346968125465),(291,30829600855720030204215300),(292,96218475946086),(293,100616522457190),(294,100617059360870),(295,100067236438178),(296,95668720124007),(297,17114718310),(298,119687567288489461315674144),(299,10846928735012479344649),(307,1802393),(311,100067437764773),(312,6778749005),(320,454892702778204165),(322,129757741654118),(328,12818325552),(329,1053939631060721826),(331,41542594117089027226949866251921531013),(333,141574580498272641970268838973829179179012),(334,53330676260889),(336,292768064330965033),(340,8671001142323861291148),(351,468429891416006692),(352,531481937547403343),(353,12819243169),(354,468429892758118441),(355,125357748953229),(356,567045151469744803127403757722),(357,99516138307731),(358,3578997135614587117588),(372,869295345007591577),(377,360328107062009881),(379,2109551359485972014285803252555792),(410,9076870068534930620518),(413,34088551759894),(417,77380661402803833608175772),(419,5302198325),(421,107758649802831),(423,257520848017082000808675057681),(424,855785096552431766),(427,101167352135833),(428,1044959371854135398),(445,104466222497946),(448,9076843043636752203878),(470,23576414949483170154922000),(472,38084041293692784118841360),(477,119686534054625460447617049),(482,100617059221606),(487,17180655695),(489,125907840114851),(494,436884902143983641),(499,77682191642742458437296268),(501,12617949221),(502,3800358072196287201305),(503,9076870068534930358374),(504,619040748924427580306193948826),(505,7248388125),(507,76775239001092608731791486),(508,29140078239749),(516,108312768168068),(517,109412279795844),(518,124805442584708),(525,125909249663177),(527,454906446875009053),(528,8560320698774203957381),(530,8707800064223880511621),(532,1026932878649892996),(534,21878079559),(535,21878325319),(536,13490511974),(537,1071984267951915110),(544,14564270176),(546,141304358510688),(547,14563876960),(548,140203504582758),(549,5152044032257279179542126351687710),(550,17248559200),(551,14832345184),(552,869298093920960666),(553,17249067104),(555,15369732229),(558,121509793472608),(559,1044945627757355141),(566,1824016129241759820),(567,1253503),(568,112710814679172),(569,1053969871523299533),(571,1842001386934575125),(572,1026932878649893029),(573,120407396073604),(574,129203489095812),(576,9076870065234516426854),(578,14832738400),(580,468429892825489444),(584,26642808903),(586,14027432032),(588,1153052362061488304),(592,15638012006),(594,5071211538142560777205744772857997),(595,128108474212454),(596,436900846807654432),(599,141302211256416),(600,17114587232),(601,1784985752922640011843846539378692),(602,15369732297),(603,15772000358),(604,1108009768114151602),(607,74356907471763763817275445),(609,1513254010118275088),(610,140202699612256),(611,122610244640864),(613,140202699120736),(615,14027399264),(617,14026940512),(618,941364485729419361),(620,218259098591250),(631,1148553157863243948),(633,16577388646),(639,436889297707253777),(642,1777760),(645,128108407095399),(647,14966579296),(648,122610379268192),(650,119310501748832),(658,995415926924345522),(660,89070240825369),(666,4685909893919765954589),(671,32040076413534073967443996),(672,14832853088),(673,121510732996704),(675,122610378874976),(676,122609573568608),(677,119311038685280),(679,995415378107793505),(683,1576312652513886238),(684,1576329145188302878),(685,14967070816),(686,121510599204960),(687,122610110832736),(688,141302076940384),(689,141301808111712),(690,122610110439520),(692,1787984580960362514),(693,9445881521099733737616),(694,1144036915529629793),(695,141304291393633),(698,4685909886770591670297),(702,3579091739247529959453),(705,9445723876418527690848),(706,9445732885817342951520),(707,9445732885817342558304),(708,9445732885816805687392),(709,2023526),(710,8191345279406278180960),(711,1144002826306986102),(712,14899962013),(713,140202632290479),(714,17114783846),(715,1107996019520594022),(716,869295345544568872),(717,9445602263833748185241),(718,175801389738258238195053510672),(719,77379812681441304382668902),(720,140754603040864),(721,9445732885817342435424),(722,135254830030950),(726,15369576544),(729,15235047526),(732,16040943718),(733,140203773485158),(735,140203772993638),(743,1153043564894724192),(747,69825834000439),(750,1040463),(757,16040452198),(758,118760745910374),(759,974901),(760,125907571621990),(761,125907571605606),(762,1148555355879661670),(763,9445881498006969516134),(764,13422633063),(765,14698610784),(766,118761014722656),(777,454917443333496873),(779,1071984266945257574),(780,9408902454660233035878),(781,972888032712745062),(788,633895425966095133300089233584),(792,131403183644834),(793,140203102093414),(797,481942341511651369),(810,463904850170945558),(814,1648378493627318318),(815,1648386740300103726),(816,129757741351014),(819,1108014716520022118),(820,15772229734),(822,1031434827801575526),(823,1071984269831250022),(824,125906229502054),(832,9408708772937080242329),(862,110513200767078),(866,125907571679334),(872,855785096552530073),(873,572022030372397118),(886,4686026994657910317094),(891,69826371108926),(898,1153061708313116862),(899,30240126902313),(906,30224768984008544149979140),(907,1751958535203831884),(908,216056316706820),(909,218255339962372),(910,118761014403205),(911,17114095718),(912,1806001730732277836),(913,1783468336479453200),(914,224852409729028),(915,1842015131635269648),(916,193140408490553001469529890820),(917,9224241334948897964176),(918,103366375415961),(919,3350793),(922,3285261),(923,3350797),(925,1765453937969971216),(926,219908366032914),(927,240187571330339487295050465325),(928,3219733),(929,459406197741830160),(932,3252501),(934,3350805),(936,3252503),(938,3350807),(939,1256553776073105426),(941,74356059205296692592320662),(943,61964385023750113577926813),(945,3252519),(947,3350823),(948,3219755),(949,62870636617056572025176197),(953,3350833),(956,218256615219225),(957,89070240825423),(959,3219821),(960,3252549),(963,3252551),(965,32947139744651717431099436),(966,7248552027),(967,1783483732595425356),(968,31435318265738591692202009),(969,1769972933713313868),(970,1837526928123871308),(972,17281911249664149852270349782383558680),(974,21103644608691702721597055422102224912),(975,3285359),(976,11476983911),(977,3837138964855463813125),(981,900808995714924616),(982,140201223004262),(983,1107989974287310995),(984,774708206148550700),(988,89070240825384),(989,1144003375592931454),(991,77380661402821427673497790),(992,1026909785281298532),(993,729668911339962396),(995,1062977070777794662),(996,810737003167514676),(997,828762947690086502),(998,864780198695960640),(999,74357498213472275128426598),(1000,75566940379785884161466471),(1001,140203101831270),(1002,819744202422255670),(1003,8412489973376875855908),(1004,1148553160681734246),(1006,1126000523767685264),(1007,125359560679527),(1008,9408663735839751299175),(1016,729666712316706840),(1019,12953575568),(1022,135254830031046),(1031,386269332112014665571836854288),(1032,1053962173263609884),(1041,8191340761510650839197),(1044,9224218811452062122128),(1047,38387896309796549945917471),(1054,425883413369146834369548369936),(1055,846776789799190556),(1058,66800715568068329194348677),(1062,65893393955513706374054028),(1065,141572087729272739830322148488613862735876),(1068,98531808198624664120246307),(1071,120957151887492),(1074,12953460894),(1077,7248551965),(1079,14765416580),(1081,129757741859017),(1082,11879686302),(1085,100067437764770),(1087,120407396147332),(1088,34088551882774),(1089,1026906480504512540),(1090,101165808427144),(1092,217710550695965),(1093,15905595421),(1095,131403519107230),(1098,140200686117008),(1101,1153027620096901280),(1103,55528894341161),(1104,17114325136),(1105,106115691372688),(1107,122060287836310),(1111,106114751766686),(1113,14698307716),(1114,125908847100105),(1115,4058752127206357917737),(1116,9445602263833748349088),(1117,9224480020230516654212),(1118,1058471818124632210),(1119,23575861470594267242283024),(1120,11878801470),(1121,1941626),(1122,32039854985043495507607556),(1123,15089873544343584096289),(1124,3691421716),(1125,3984965149814423920681),(1127,53330676531229),(1128,108314177724548),(1129,53330676531225),(1130,55528894382121),(1131,1044961022799421613),(1132,463904850171019305),(1133,1031422731965472890),(1134,106114550341789),(1135,1605759),(1136,55528894382125),(1138,29140413947945),(1140,436900846807285789),(1141,8707732492637753811089),(1143,1941725),(1144,4058752127205888016406),(1145,12148048029),(1146,106114550341785),(1147,1153027619828375709),(1148,8449455557607683244172),(1149,35667370430758769427669033),(1150,1004372544080232558),(1151,35737349365785),(1152,100065961246871),(1153,103366442524819),(1154,9445881521099733450896),(1155,1769541),(1156,32039854985043496313012240),(1157,122606016749714),(1158,9224362932137696141459),(1159,833265447134036008),(1160,1049449226176331828),(1161,8412440461270913384512),(1162,9445602263833815416985),(1163,56631627382820),(1164,108312969625746),(1165,95668317429913),(1166,1031427681110368419),(1167,1148524020469506218),(1168,923341288442667148),(1169,1126004372595384474),(1170,8043699254927570608275),(1171,16846201052),(1172,34088551882790),(1173,128657491828933),(1174,30240126828564),(1175,1044961022799585444),(1176,135802438254746),(1177,106115154485421),(1178,8523653165),(1180,103366241132707),(1181,869289846644121754),(1182,995399983871271059),(1183,10335994003),(1184,1107991623554752662),(1185,71335294196275858583560332),(1186,6778748973),(1187,1044961021121257574),(1188,1130524466507784349),(1189,6936804534662213116054),(1192,972878136839708804),(1193,8117436682278578372748),(1195,1126003273217990829),(1197,172883715516359266454637735780497504747524),(1198,1062977070777671843),(1199,10537345171),(1200,109963444953191),(1201,1605725),(1203,753715),(1206,1040492),(1207,1992401498842180239364),(1208,59380540940324),(1209,7010591510957521100953),(1210,1148543261923008615),(1211,140754603065527),(1212,13490110566),(1213,1053962173263577112),(1214,129208187396292),(1215,69823350890544),(1216,9445881521099733975142),(1217,9076843043634604195911),(1218,1254504710997364850692),(1219,16846201029),(1220,135254830006425),(1221,1031424932129742981),(1223,1126006022332670106),(1225,981870491076845714),(1227,59380608049188),(1229,486445941139406884),(1230,328785314464317460),(1231,15905841244),(1232,71334187369106840803901597),(1233,7969822202790015131801),(1234,90713266470932),(1236,3246955742287815188500),(1237,3578997135614385790996),(1238,1153061709118160998),(1239,262472608100391528860559532077),(1240,35738288889881),(1241,17047142519),(1242,8523620381),(1245,1031427680909017261),(1246,53330676416541),(1247,35737148137504),(1248,531485236082286662),(1249,1153051260939010159),(1250,1053967671627415709),(1251,454893802491289620),(1252,193135270555792614949463916548),(1253,3691421732),(1254,31133492715770148257153028),(1256,869295895300309149),(1257,9408893445813925617842),(1258,7986749469),(1259,3557105699),(1260,1802441),(1261,30240126844950),(1262,1648386740300103743),(1263,12148121764),(1265,8188076061),(1267,2324505951910792298504),(1268,905324690909896854),(1269,106115490029721),(1270,213857293451268),(1272,69826907979838),(1273,990895282853224595),(1274,3579064702804546625565),(1275,6174449684),(1277,1040476),(1278,74355690216362675144237088),(1279,941305654743334944),(1281,50581092016169),(1282,6174449700),(1284,140200082071718),(1286,1253469),(1287,866596112242180293896524005406),(1288,125347882704933),(1289,860244157367992361),(1290,869298644145586204),(1293,1108007019066622150),(1294,1076430138118160446),(1295,6789226065828122878088),(1296,1810559),(1297,4501537032623471943730),(1298,1108007568620593299),(1300,11073413173),(1301,55529028624425),(1302,125355868725285),(1309,9445602263833278414911),(1310,139652809195564),(1311,1153052360249286801),(1313,463904850171043881),(1316,38084041298201331548536848),(1317,1144018221348667436),(1318,109958210035752),(1320,29620711947609596695445539),(1323,1126035162142228643),(1324,1126035709280878762),(1326,139649520205868),(1328,1153052361323290800),(1330,1153061708850094270),(1331,1153051262548844593),(1332,1058450378654671021),(1333,1058450378319044765),(1334,57181383008292),(1335,1810554),(1336,100067236438181),(1340,1126004373065146531),(1341,7268485587786690797576),(1344,2576168112700423023446021053456414),(1345,8523710556),(1346,486445941139087396),(1347,8449410519962276364451),(1348,8670816488142069334179),(1351,1112518865702125732),(1352,27203708975713964217704478),(1353,140203706269879),(1354,1148524020469481642),(1356,495452590638030889),(1358,140200350507178),(1359,1941709),(1360,14765629581),(1361,923341289516540074),(1362,218256615301124),(1363,120409476751517),(1365,135255702675634),(1367,109961364119641),(1369,1144024266716463193),(1370,122060556427418),(1372,125357748199465),(1373,3246919708542524096529),(1375,105009870544921),(1376,13758963869),(1377,15369412781),(1379,57430913236229549018423446),(1386,436884899929210900),(1388,3726571101399275610120),(1389,3837170490052855488520),(1391,193135270371347692210505252868),(1393,35738289020969),(1394,1053962173263740972),(1395,122060287426631),(1396,846777897163530403),(1397,4095654622002202001424),(1398,1053962173263904832),(1399,1053962173263806516),(1400,3837107435809445978117),(1401,14623090117770467913338498048474644484),(1402,3579064689608527872017),(1403,38387305919409498479771664),(1404,463926291654434857),(1405,38387305919409498815537198),(1407,628911625031406149845175746576),(1408,1053962173263822902),(1410,101167217917989),(1411,32039854998555396720361488),(1412,486445391383273513),(1413,14610393306415957008400),(1414,29140078370836),(1415,218256615178244),(1417,831925026319285443900576366608),(1418,14496276549),(1419,128657491853352),(1420,846777897163530373),(1421,8523792463),(1423,572024230804463647),(1424,12953518261),(1427,864794494696194200),(1428,106115490046133),(1430,3837251552646923583513),(1431,468400752277372933),(1432,396351403905458196),(1435,3246910701343672049672),(1436,14462819353826146312208),(1437,100067638698036),(1438,53330676416537),(1439,9445602264933595349041),(1440,3837125451857222836232),(1441,1148524020133961894),(1443,35737819144217),(1444,3837377657284981891077),(1445,1062975419295498403),(1446,14610172622886114959385),(1447,2393517470617405200426043208499204),(1448,3837170491702391414819),(1449,982955825293259964260374749202),(1450,31433584114150981452881941),(1451,53332488683599),(1453,3579064697305511960584),(1454,1157550457016320096),(1455,57181383196717),(1456,35736879570961),(1457,3246847647099859902472),(1458,14905257468874591666192),(1460,688321260203095446328816320520),(1463,69823350825001),(1464,436884901003075609),(1465,2109588495269298967992738181750792),(1466,30529029805962833669799940),(1467,1153061708850094302),(1468,4095654622005155168305),(1469,499956736397221924),(1470,55528357437476),(1471,436899747295649815),(1472,572016533284102180),(1473,3246811622151735681029),(1476,1153061708313116735),(1479,1126035161940926611),(1482,69217681669002059599462444),(1484,131403854700709),(1485,468429893160771625),(1486,9445602261634590810272),(1487,9445602264932588716189),(1488,572024229194113079),(1490,3837386668332997222408),(1493,15369699529),(1494,216057726263300),(1497,1769677),(1498,6346382552037966684181),(1501,38387305919409498479984711),(1504,1126004373065015443),(1506,324298208115310596),(1507,292170473846215008877449199620),(1508,69825498456095),(1509,53330676473887),(1510,13490487449),(1511,1837535724686655533),(1513,240188176235921611682650202128),(1514,3578997142212260896793),(1515,14497161349),(1516,572022031244836955),(1517,828762947623002258),(1519,8191327206726605135913),(1520,14647169698224553762867),(1521,4353679326865300561939),(1523,811100),(1525,310777513762848792),(1526,436900846807261209),(1527,1802309),(1528,314468809833471633321965903888),(1530,454906446874968093),(1531,193134666092882810383789850628),(1533,218256615178265),(1534,29139474292761),(1537,53330676359185),(1538,262472608100391528860559532080),(1539,33551602663468981058895918),(1541,1783492529762345038),(1542,745501),(1543,794715),(1546,14499672296930857369604),(1547,193135270740314107678650736649),(1548,1769594),(1550,193135270371347694958948777988),(1551,240183944073206745197961347088),(1552,876589),(1553,29140413898787),(1555,125358822719653),(1557,120960776216709),(1560,91882088771732427979923472),(1561,631420149132768903022609932435),(1562,887266307975061540),(1563,468429891147571236),(1564,3557007379),(1565,38386641751037957797814297),(1566,55531981414441),(1567,4353900032388126613551),(1569,119687235224578136406892576),(1570,572022030170857527),(1571,3579064711051554848799),(1573,53329871011869),(1574,2804229396312455528452),(1575,7248191524),(1577,6778429485),(1578,50581091885081),(1579,53329870954521),(1581,13289054361),(1582,55529028624429),(1583,57181383073837),(1584,876645),(1585,454892702174224403),(1586,6715430092230976897176),(1587,819684822552518693),(1590,869298094323679385),(1591,869298094323474579),(1592,1062975421309026341),(1593,140202900938930),(1597,1787984580960264210),(1598,1876169),(1599,1022384193541914674),(1600,970583378695953346030840692752),(1602,1148555360443310255),(1603,9445602263833815474352),(1604,137455464104119),(1605,2150158270771006041674036699004944),(1606,864791745782644800),(1607,106115154485405),(1609,572024229798092847),(1610,14646953510047129419780),(1611,436897547735506969),(1612,101167217803411),(1613,125358822719620),(1614,17114611895),(1615,6936696433977169420421),(1616,70730204146705235658973346),(1618,69826908110942),(1619,1031423831544315944),(1620,262473817026211141840735059986),(1621,31435650374687562141933576),(1622,1783492529426800718),(1624,3579082729848782200849),(1625,122059079737491),(1628,8228184716111026249864),(1629,1144042962843959422),(1630,3837377684774920298501),(1632,1053962173263970376),(1633,4021804581567745728538),(1634,1058449278471872666),(1635,109961968427140),(1637,9371675658906151977086),(1638,9371936876480968237182),(1639,815246651317002387),(1640,680091924392255496),(1641,15369576601),(1643,8634121187518869880996),(1644,120409140994188),(1646,463901001746030614),(1647,1787958191875989522),(1648,38387121451959413522022416),(1649,7248552013),(1650,6778789965),(1651,56631627194409),(1652,9371972910221762240575),(1653,23576045938027306615455760),(1655,103366442524835),(1657,986392784616702109),(1659,66498447197157976588894340),(1660,129208187396260),(1661,9224430488882697879727),(1662,12617973941),(1663,128658230165701),(1664,4649079464410648657936),(1666,3579064689608527888401),(1667,572024230804963375),(1669,1148547112495489214),(1670,14765105285),(1672,1031427680909017251),(1673,1941631),(1675,105011884245086),(1676,99517413482653),(1679,100615851286675),(1680,743151115872550920),(1683,135254830006295),(1684,531454995149824019),(1687,15369699461),(1689,1022420481452884122),(1691,571992890495311913),(1694,1148553160682152114),(1695,3556974611),(1696,55530236583981),(1698,1153061708849963198),(1701,905319193217540233),(1702,9224480048271821676722),(1703,9408947489009454252210),(1706,1053967671761666148),(1708,314473646569893875051563532364),(1709,140754603065563),(1710,12953510041),(1711,1026939475719659657),(1712,7711207445555250233352),(1714,1062975421308838021),(1715,1148522371201867923),(1717,98531291680775154728206344),(1718,125906430894253),(1719,436884901003075613),(1720,218256615219229),(1721,14610172622886114959389),(1722,4685824311230846017565),(1723,69826908110910),(1724,436900846807425041),(1725,23576857680343740325371933),(1729,846764151657406604),(1734,16322195845417702990692356),(1735,237708063994631475549702422552),(1738,1765480330611736622),(1739,29017208250474767954706456),(1740,468429891416006697),(1742,468429891147571241),(1744,8560262138234951311496),(1746,76773541783527192697798782),(1747,57181383008297),(1749,1955584570788981940228),(1752,269902968419197943424791945253),(1753,106115154485412),(1754,981896880563921043),(1755,128658230182106),(1757,846776247694762117),(1758,13490135173),(1759,12349513885),(1760,137455464104083),(1761,1787958192144269316),(1763,35667370430758769427734575),(1765,6678527593585029709868),(1766,7181475932),(1767,328789163828871193),(1768,8449455557607280443525),(1769,237713202408993703785947955224),(1770,14462598670296438546457),(1771,815242252061605928),(1772,103915995856924),(1773,14499672300780288917508),(1774,3800358068347996520473),(1775,986392784616530067),(1776,99515600568360),(1777,6936804533561828147240),(1778,130307497607301),(1779,12148121733),(1780,1153052362330144817),(1781,35736879603729),(1782,3556933651),(1787,8187912221),(1789,121507645989011),(1790,61662227387347947641569304),(1791,138004079018200),(1794,6612335433154843671790072994504712),(1795,314468810239299996896127688733),(1797,2474746156930646931135429555568684),(1799,135255098613938),(1801,125359091155085),(1803,1837528577391312941),(1804,4685905389769711788060),(1806,13758922909),(1807,631424986976058851114905682072),(1808,1067482316920995994),(1809,103915995889692),(1810,103907338846236),(1814,896315288738922548),(1817,990911776400056467),(1820,6174646317),(1821,1031427680909017221),(1824,445690453997712922066603458576),(1825,9408965496809148965054),(1826,9224480051020600803506),(1827,7084396501102119764120),(1829,1148519072331612326),(1830,193134666203617325718492618768),(1835,35737819275309),(1836,1783483733065187404),(1839,30240126771225),(1841,218256615251993),(1843,396351403905458184),(1844,3837377660034230853640),(1845,9076667383459068944550),(1847,1605785),(1850,15302230123),(1851,6778363945),(1857,1067479020399337619),(1858,9224430487233430438051),(1861,14610307748470075277357),(1862,815241702708314136),(1865,237708063920772435063622270985),(1867,69825834000446),(1868,1802329),(1869,1040473),(1870,135255702651058),(1871,9445804950007443751057),(1873,1026926280303968293),(1874,8117414164280642871429),(1875,864795044451188764),(1878,1605754),(1879,257520848127785009090075869192),(1886,77378373745326615895941265),(1888,1108004268877750419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471050 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c4334892b08b1 0x116626784410ab6 0x1126224809513a5 0xf3c2ee84531149) (w 0xc2c184877a879f 0x223430484488bbb 0x22942ee843b083a 0x109c44684fd1636)) (q (w 0x12b4255840f083a 0xd2c1e745dd879e 0xd2c27d84e08697 0xf3a2eec5dd0bff) (w 0x14c425a460596ae 0x21441a3888d0c0a 0x1af45cc46058bba 0x14043fa83590cde))) (q (q (w 0x129c04a83cf0c0a 0xd1c44680110be6 0xb02008c5dd10a2 0x286c49542c18c06) (w 0xd1e2c584310cd2 0x2274160850709be 0x10ea160c5ff0022 0x13f4307834b081e)) (q (w 0x4444e82c1111a 0x461e784ad0956 0x218c0f989e3101d 0x1ac435a8851114a) (w 0x20c00886930bde 0x11a42328089010e 0x2d0a008c3cf08d6 0x14b43564083846a)))) (q (q (q (w 0x22603687f6810f 0xb0634e83370bcd 0x3282031c59b00c5 0x4c1174337802e) (w 0x7642c340138012 0xf3e24a85828697 0x1ca20f6c1ed04a1 0x441d844658022)) (q (w 0x11a600889c88763 0x2222235c0111399 0x4410f44ab8022 0x12b60088af2843f) (w 0x1e3a296c0110e45 0x4456f459b8022 0x22e008808a8bbb 0x1c9a2ffc0110e75))) (q (q (w 0x443ca46058022 0x187e00887928c0f 0x1c5a317c0110e41 0x4423646698022) (w 0x14fe008853e88db 0x2422337c0110f15 0x4459c46798022 0x1a160088b0a8d07)) (q (w 0x2922361c011169d 0x4460f46f98022 0x1c2e0088c048df7 0x3072387c01117ed) (w 0x4460547118022 0x1c5e0088c808e27 0x32a2390c01117e9 0x4465647238022))))) (q (q (q (q (w 0x1ca60088ce08e4f 0x35ca399c011182d 0x440db47398022 0xeb600883ac836f) (w 0x2dd239dc011118d 0x446ba47478022 0x1dc60088d7a8ebb 0x7aa3bdc0111b1d)) (q (w 0x4467541eb8022 0x1cfe008873e8f17 0x26ba3c7c0111b61 0x4445f47938022) (w 0x1f160088a908f2b 0x2d323edc0111ba5 0x446ea47e38022 0x1fe60088bf08feb))) (q (q (w 0x322a405c0111c31 0x4446248138022 0x209e0088e16902f 0x381a0ffc01103fd) (w 0x44583482b8022 0x21060088e929073 0x3a2a428c0111c15 0x440d548558022)) (q (w 0x15d600885748357 0x1e62429c01110a5 0x4461d47998022 0x219e0088e4c90c7) (w 0x2f3a0c7c011031d 0x4414d48778022 0x236008808c8537 0x107a1ddc0110775)))) (q (q (q (w 0x4400c441f8022 0x6e008801a8033 0x14b2008c0111cb1 0x150458048878e36) (w 0x132c5c44889890a 0x114c16a887507b2 0x5d41718678911b 0x27c41ec83db0a32)) (q (w 0x22463c0859a82eb 0x227629c8899882a 0x5aa2d2c58b0b49 0x34f2452ccf71542) (w 0x16544c048a98d7e 0x76c17a84029157 0xc1427986ac915b 0x1ff42508458917f))) (q (q (w 0x2acc22cc58b0862 0x231648389168ffb 0x231e24285411975 0x233620e84b512fa) (w 0x335a471c5411169 0x71c2cf48e799f2 0x15b22cfc44d03b6 0x357c27048ed8a56)) (q (w 0x2462484c363026a 0x18d425b801303de 0x33e44be86470db6 0x2d249bc0950b72) (w 0x20aa05ac6dd028a 0x188c337482b98c2 0x32418e494d891e 0x15a42e182ff0d3e)))))) (q (q (q (q (q (w 0x1b643ee494f8bde 0x1afc258870292ab 0xe2c0e9840292b3 0x25a604884d492cb) (w 0x83416b82df08d1 0x1441f68ddd15b6 0x134c002420d847e 0x44e1d1811292d7)) (q (w 0x26060e381db013d 0x27c24c6c8750d19 0x20ac4d849918d62 0x155e03f8556932b) (w 0x26662c584311435 0x1c0a4d3c4b109e1 0x265a1e8c3d10996 0x143c00249af83fa))) (q (q (w 0xe1c27749b7838e 0x27c411d8c069373 0x1b2c358833d0de6 0x34140628b529393) (w 0x19e42cd8af505be 0x273e26288aa939b 0x21924e9c7f706f9 0xe1c45c8c87030e)) (q (w 0x209c671418786ba 0x14e4299873e9173 0x27960e8809e93c3 0xcec1a083a10e65) (w 0xb6c1cf83d88e67 0x27be5e58c030a5a 0xc824f9c38f13e5 0x2062015c02b0052)))) (q (q (q (w 0x19042e349f993c6 0x281e30f8d949403 0x2062505c44d1739 0x11042144a17889e) (w 0x286600484df09c6 0x289e2a2854d1975 0x28be43e895392a6 0xdcc0a2875f1975)) (q (w 0xedc4578389145e 0x1fdc03683b511ba 0x19244a143b590fa 0x1d7e1098830876f) (w 0x30e400c4943989e 0x28be31f8639181a 0x250e62989430e42 0x36424587231899))) (q (q (w 0x1b3c18e85c70dd2 0x1b8c34c86970d9a 0x28ce04a83ee9463 0x240c58c8ae90f75) (w 0x85610a8af0946b 0x9e43dd8ddf1975 0x268415582a500e6 0x21143dd49a183f6)) (q (w 0x51465d81fb0282 0xdec14c8952946f 0xf541da8a370712 0x1fdc17889a0876b) (w 0xed61c483b511d6 0x148c411808902c5 0x24ec1da84a31976 0x32ea044c389146e))))) (q (q (q (q (w 0x56c0a282730126 0x333449d818511ba 0xeda044c0890712 0x11fc6da87bb00e6) (w 0xe240fd808908ea 0x176417780788113 0x192c2da82a9054a 0x34ba03cc2790712)) (q (w 0x1ac15540938a12 0xc04528418585de 0xaa638d87470406 0xc543958147013d) (w 0x3b411b8718876b 0xede5d68ddb067a 0x3d43a7874101cd 0x8b44e84741818a))) (q (q (w 0x1d1e48e89030f76 0x14b4234878710b1 0x37c496482381de 0x2f8400848598422) (w 0x313c31c831b186e 0x2124034880691d7 0x240c58c87c280d3 0x24ee1718ba4923b)) (q (w 0x138a48ecae91239 0xe8c046495394f6 0x11340ec84049343 0x2014383880293a3) (w 0x1b8a51bc3870712 0x2bc2bc4a398c46 0x290604a85d4815f 0x1f9a057c0af0af5)))) (q (q (q (w 0xe1c7534a45921e 0x29266df8800948f 0x2022527c7870b35 0x36fc3f2415f82be) (w 0x2bc0db857a94a3 0x2956180881694a7 0x296e371848d082d 0x110452fc4cf0b05)) (q (w 0x29ce0b8879494c7 0x195c2ef858b1465 0x28c22efc2350c02 0x1ce40f54a2f945e) (w 0x35c4046839f0742 0xb8416c852c83d7 0x8741048a2e9463 0x71404f4a2f8e42))) (q (q (w 0x121c21d41c583ae 0x1afc4d3443b891a 0x110445a49a78a0a 0x23ac4a78712916b) (w 0x183c29c86e30c72 0x1a5c2f248eb8dca 0xef61de89729467 0x13ca4b9cdab0635)) (q (w 0x7b61a8835503da 0xd7c18289e90325 0xcaa0c4c18901fa 0xd7c182818903da) (w 0x77a0c4c0fd0132 0xae41ec41938b1e 0x22c473b884683bf 0xc1419582250442))))))) (q (q (q (q (q (q (w 0x36941a841ed86be 0x99445882351316 0x225a1a8c35f1b4e 0x1854458858f99a6) (w 0xe741a849e98c22 0x19e21a8c2dd15c6 0xd445254a758c7e 0xcac0f689e903fa)) (q (w 0xd7c18288310652 0xd4628284de83db 0x13da0c6c18d0a5d 0x32c26c49e98a0a) (w 0x136602488168197 0x1c42525c1950ad9 0x1f645724a7781ae 0x389401983071582))) (q (q (w 0x113a53dc317029e 0x13c426f81950ada 0x29ec28384310bda 0xc5c0a78e250066) (w 0x2eac48387d694f7 0x241e2838a7b03fa 0x138420787d70b15 0x7f448385071756)) (q (w 0x162a483cc270faf 0x3ac1a688350caa 0x138449f89871a9a 0x8b440d87b10282) (w 0x38940198307044a 0x241c6df8317029e 0x2b9448c8e1c869b 0x16543ec85f51866)))) (q (q (q (w 0xda22fac6d90066 0x17d435687df123e 0x36fc0f986d90d7e 0xc5c0a78e25060e) (w 0x19e457d81968fbf 0x18e441785530cb6 0x14c436589f10de6 0x25c4207841109c6)) (q (w 0x3a720cbc6b1122e 0x2dec6eb4907812e 0x1bcc31c818f0282 0x173445286cb13e2) (w 0x1534271840f006e 0x65c2c5890715ca 0x1fa43ef88470d62 0x210c30785090a0a))) (q (q (w 0x3894019830703fa 0x1f5c41d8317029e 0x2aaa0cbc34d09f6 0x22942a68ae509da) (w 0x8b43d88141127e 0xcc1a68197044a 0x53c18b83071c4a 0x17b452584f0832f)) (q (w 0x137c2a2834d8862 0x2192276c58b0a0e 0x23d41288681077a 0x2304346468186c2) (w 0x1f7e22989ac8faf 0x27ec4158b6f02e9 0xc141af835682eb 0x114c4ac48c19066))))) (q (q (q (q (w 0x29ee42386d91497 0xa741ed839d132a 0x2b924cac843034e 0x238c25a8aab090a) (w 0x27624cac6c7132a 0x211c4fd8a7d8a62 0x265253fc83303e6 0xa74220881b060a)) (q (w 0x1fa44198a7f1006 0x2e524cac8371182 0x1bb437b4a7f844a 0x196c11e83a51926) (w 0x7d61e481f48ddb 0x92c2d984a106b1 0xb8c73383b08def 0x26c4545c2b100a2))) (q (q (w 0x200c0d3881b07be 0x20cc198884703e6 0x23043f48503106e 0x23ca546c9951076) (w 0x26c44018a91832e 0x23cc5e08a7e952f 0x29fe41988031c4a 0x26a409080d50f15)) (q (w 0x14428181a716c2 0x249c2a68ae49537 0x29fc47980330db6 0x210c54d88031c4a) (w 0x20cc54b83a5074e 0x1d4406280f49537 0xf5c34289a90242 0x23cc0fe8dcf05c6)))) (q (q (q (w 0xcc454d882b1006 0x140c54b83a700a2 0x20cc54b839d1066 0x23043f48837151a) (w 0x20ae40d89951076 0x34fc6c682fd1845 0x26564c385d29183 0x17f2546c2bb0489)) (q (w 0x2a342f345fd9256 0x1d84546c42d0bc6 0x82469f87190f0a 0x140c2f78917043a) (w 0xf6254bc5a90c06 0x17da54dc2bd0566 0x1b643ef45f788a6 0x2aa628284dc9543))) (q (q (w 0x77a556ca9b0cbd 0x77e2d485e5187e 0xeec3878b3707b5 0x373c17e8aa505b6) (w 0xc6c015850300a2 0x84c6ce8b61057e 0x20ac40d88370c22 0xbfc20f89849563)) (q (w 0xc6c190802b05fa 0x206c30882131b3a 0xeea558cab11056 0xf6c1ec877905b6) (w 0x17942d38c9c956f 0x1744bb860b0cae 0xc3472582350d82 0x14e42618c4692ef)))))) (q (q (q (q (q (w 0x310c16d8a8b10ce 0x114c28081b3167a 0x1e6c342884712ee 0xcc455b8b610ef2) (w 0xc5c084836b0bde 0x25de41b882b1036 0x25dc55bc2670fd1 0x25843304abd8a62)) (q (w 0x1ba418d863703fa 0x25dc3f4843512ce 0x2af44158ab11086 0x20ac669883a9057) (w 0x2ac442189770fd2 0x25de38689589057 0x25dc3408c570fd1 0xefc4d6870303f2))) (q (q (w 0xc3438686c1190a 0x3274415803d1006 0x14c422b41f98db2 0x25de1878a568d03) (w 0x33fc572864d0bb1 0x211a13fc27f03de 0x210a558c1f912da 0x1844305883b050a)) (q (w 0x261c0834abd8c2a 0x25401f8ac18ba6 0x35c38d83ba958b 0x3ac4ce812101be) (w 0x8d411c823d06b6 0x140c0288dcf04d2 0x20ac6ae86c70fd2 0x37c06b88868777)))) (q (q (q (w 0x3ac282899d09fe 0x6042a8835b09e2 0x1bc411a8239047a 0x189431185e50de6) (w 0x13fe36386cb0bde 0x123624684870885 0x2a9426b8c7f0bb1 0x7f41088cdf19fe)) (q (w 0x145c3d983bb1556 0x13fc246866f0c8a 0x316c3f4850300a2 0x17bc41d80410d8e) (w 0x170431b8abd0d96 0xeec20e8eac8777 0x206c365830d158a 0x373c3f443bb8c6e))) (q (q (w 0x11344b2806305aa 0x1b2c475882b0716 0xd36283834c891b 0x107c401848d057d) (w 0x2af41dd8843145a 0x18dc0fc88471036 0xecc41541f99562 0x2ca441541f983f2)) (q (w 0x20cc1c381f91066 0x21920fcc82b03f2 0x2ec1ff43bb838e 0x10041dd83fe8177) (w 0x185459643bb889a 0x135e4328402891b 0x17fa27fc6830d85 0x182c47d46258efe))))) (q (q (q (q (w 0x7f424646c38d6a 0x20ae4328a3a8eff 0x9a2443c30317c5 0x166a4b2c01f004e) (w 0x27a251dc6cd0d9e 0x1f4c51649e98d7e 0x2af622783509563 0x1792564c2011035)) (q (w 0x4437185af0c46 0x1c6c08581251476 0x9c44389db130a 0x182417d86b50636) (w 0x2b2c11f881a9597 0xc6c55e814f1592 0x20ec0fc883505f6 0x353c47588429593))) (q (q (w 0x26b435386a90d92 0x2ac411a8929073a 0xc6c55e8ac90b2a 0x20ec0fc883505f6) (w 0x173c6ad8ae49563 0x12c42298b7704a6 0x15045724ac98d7e 0x2b22566c4851597)) (q (w 0x12c435f84f10082 0x28f427e84fb086a 0x26d44234acf9d32 0x1ec40fb87d295a3) (w 0x387c020844901a2 0x10d42b386bf0a5e 0x1b5c21381f904ce 0x11261848dca81a3)))) (q (q (q (w 0x1b8c297c94d0de1 0x21fc55a85510dca 0x1b2c4c386ad0b6e 0x17040fc88350d6a) (w 0x34442388b30a2e 0x240455a48b3884e 0x2ad6282855b114e 0xeac32c84c11079)) (q (w 0x27c468386f10afe 0x2b4440185910aa2 0x1b2c28b86b5024a 0x7e441a8acf108e) (w 0x154468b8cf2907b 0x200c41b85910716 0x2ad441e81a90366 0x1fa442384350d6a))) (q (q (w 0x1a940fc883504ce 0x33fc06888b30b16 0x16dc18986ac81a3 0x34606884e28b6f) (w 0x138c54f84790659 0x1a7c28d86e488f3 0x22ce2078aa8907b 0x32ac3a14ab58b8e)) (q (w 0x103c1d483ed087e 0x138c42381fd032e 0x2d6c307803d11e6 0x99c3f48acf00a2) (w 0x3482568c1f9106a 0x1604260832d0bba 0x14ec4d580db0242 0x14456888030352)))))))) (q (q (q (q (q (q (q (w 0x1fa4421860f159e 0x3440fc883504ce 0x206c1a88387060e 0x1b8431f86068bbb) (w 0x11c21f49ab9b9a 0x10bc180871b0e46 0x196c3c38d29067a 0x154c379859b0576)) (q (w 0x183c35a8af70752 0x644476433d89fa 0x7bc5eb87b08e47 0x24f457286db06fa) (w 0x65c1ce84df0a9a 0xc1c4798e250066 0x29d20cbc833029e 0x37ac3748c61181a))) (q (q (w 0x29d6267868c91db 0x48a569c2c30009 0x2b5e20a80290046 0x3bc0bb85550305) (w 0x1c642b4815095bb 0x5f42ff852d0ed2 0x54617d89db1252 0x20ec3b4c44111c5)) (q (w 0x238e23f854101a2 0x206c27185310349 0x2b7e20e8cd30fd2 0x4943374ae191c6) (w 0x1ba440186cd035a 0x34429885450dca 0x1704570883b159e 0x11fe471851708fe)))) (q (q (q (w 0x13ec27e8bab1075 0x206c5098a7e91c7 0x176401f81fd0636 0x16d40fc883512fa) (w 0x109c4af87b09427 0x18d43f4827f1426 0x6b40d986630b6a 0x120c0928ae50a9e)) (q (w 0x211c36486cf0cde 0x259c37286370c4e 0x11fc2e086e913f6 0x9fe2988adf1076) (w 0xe7453f87791035 0x6cc09288d30022 0x188436d87e9053a 0x20ec13f80d104ce))) (q (q (w 0x168213fc8e315be 0x2b94423862788a6 0x99c298848513f6 0x2af223fc27f08fe) (w 0xe8c53d48e384fe 0x200c4d8895f873a 0x9fc23f87e911c6 0x206a13fc1f9106a)) (q (w 0x11fe1d0839f11da 0x211a471c8ed0f29 0x1634229855113e2 0x1ad41ed819914c6) (w 0x14ec26784410a62 0x206a2c6c1f9106a 0x2b2c2c248ed85c6 0x114c25886270b9e))))) (q (q (q (q (w 0xe8c2c689fa9427 0x200c2678a13108e 0x20ec27d81f9106a 0x11fc1ed458d959e) (w 0x200c2c6853b035a 0x7e441a827f1086 0x141c2678a1288ff 0x121c05888388b1b)) (q (w 0x6b42c086e907be 0x303421a858d0a76 0x200c13f847f1cea 0x26f465888e28b1b) (w 0xe841cf8a4b0a76 0x10427848e3873a 0x233c2828ac90962 0x1afc2c6883b11c6))) (q (q (w 0x9fc42188030db2 0x11fe0fc883508fe 0x14f4056819b0cf1 0x27ec74b83db1926) (w 0x211c1d186cb12fe 0x200c6068e7508fe 0x11fe13f81f9106a 0xf6c15780ad14e5)) (q (w 0x28ac494888107b2 0x9fc4218a911066 0x16360fc883508fe 0x389418385f511e5) (w 0x34045158a991066 0x11fc0a788430f2a 0xe8c423839f0742 0x20d413f8e750b1a)))) (q (q (q (w 0x2ada2fac8ed03f2 0x187c38587f5089e 0x1b9437486cf0c7e 0x16341cf847f1086) (w 0x17d41ef827f1cea 0x163223fc1f9106a 0x16360fc883512be 0x163429c85330e15)) (q (w 0x9fc73a85f508fe 0x272a13fc1f9106a 0x11fe0fc8835145a 0x166a25fc58b097d) (w 0x27ec4a785c31446 0x25b431c863f0636 0xbec35a858d8d96 0x22060fc88350beb))) (q (q (w 0x78c38a871909fd 0x50404f87b10142 0xe2c67b8cfb027a 0x1fa406e80d71006) (w 0x21bc41d80d104ce 0x138c2118427083a 0x27ec0138531124e 0x220442188c90636)) (q (w 0xbec13f88370d6a 0xd32068c1f9106a 0x159c3df41e38b16 0x120c2a786bf0a12) (w 0x37406c87e90032 0x1b3c01e83b91006 0x232437286e90d9a 0x7e441a82fb0636)))))) (q (q (q (q (q (w 0x20dc06888470e1a 0x2b9227fc53104fe 0x13fc24285410b42 0x20dc06888470e1a) (w 0x2ed43f444ff84fe 0x1c3427f82671562 0x344423827f106e 0x20d441d8acf1192)) (q (w 0x23bc2ed40d183f2 0x11fc20e861d096a 0xbec18d81fd01a2 0x1122068c1f9106a) (w 0x26640f1444997ae 0x9fc1c3883688ff 0x2e0c25644ff9066 0xd040388822895b))) (q (q (w 0x1c645d682bd0406 0x34a42168785076e 0x1ad411f8a9915f2 0x286c4ec43b78c22) (w 0x153e21881e30b16 0x2e0c1db45a18f5a 0x210a3d6c1a90a02 0x206c2d087ad1756)) (q (w 0x31b43f481971006 0x20dc0fc883509fe 0x141c224843504fe 0x18a20cbc0d11066) (w 0x133c3b484b50c3a 0x11265098a3c83f3 0x13fe2838197099e 0x2b943328d130d19)))) (q (q (q (w 0x16144c084190ab6 0x219427f8a6309ba 0x141c50989b7108e 0x133c13f8837089a) (w 0x151c26f4197832e 0x13fc224858289ff 0x141413f8837089a 0x13fe56685dc8893)) (q (w 0x2604298859314b9 0x112428280050b0a 0x112613f8837089a 0x27ec42388951a15) (w 0x9fc41b85310a22 0x13fc1a8844909a6 0x344419827f106e 0x26e2224c1971076))) (q (q (w 0x20dc36588470d7e 0x2b4433744ff84fe 0x14e42ee881b0c42 0x1b9437188030a62) (w 0x20dc60784ff13c6 0x20ec068883304fe 0x2b72068c449032e 0x3a120cbc1a10756)) (q (w 0x13e20d0c6db0626 0x1b1c4bb427f9202 0x4c466381328893 0x2fe05f84d48263) (w 0xc6a099c1c113c9 0x1b8c6e18699042e 0xae412244f990aa 0x164e15e8dc689ff))))) (q (q (q (q (w 0x28022eeca510fd5 0x281a3d6c5a90c1e 0x190449a878d1cea 0x17fa3d8c2830b82) (w 0x15fa3dfc1a3036a 0x10443d847e98a32 0x154c5ec47b18f5a 0x148428e85789007)) (q (w 0x7a45d682448a43 0x147c28d857883d3 0x1484366861e8a3f 0x147c610861e8a43) (w 0x179420981e90d3e 0x10dc290843915b2 0x1eb420887b10bc6 0x13f4359860f0b52))) (q (q (w 0x147e3f4858083d3 0x147c0d181b50a59 0x1d8c3b38c210c0e 0x178c21b841103d2) (w 0x13f43d685a90f62 0x9120f4c6b30c1e 0x19044cb873f040e 0x7a43b087bf0a3e)) (q (w 0x179421b843915b2 0x1acc27e87b10bc6 0x1eb420885a90c1e 0x16a42c983d883d3) (w 0x1acc30781e905b2 0x81e62d87e683d3 0x1044d389351061 0xb664df81e9086a)))) (q (q (q (w 0x1e7221bc4910a59 0xdf2248c0af1a0e 0x1cdc303451f8796 0x21d4426452180ca) (w 0x15f629d857c8bc7 0x34239bc38901a1 0xee4380479d85e2 0xc543e447ad8db2)) (q (w 0x1c7e36c871f020e 0xeac34187111829 0x2bc2ff47b18d72 0x189c57745ff9a0e) (w 0x13ec26f8541090a 0x3a6c42d47bf8a02 0x14e471c47bf8f7e 0x395c40dc73f0fd3))) (q (q (w 0x303c3c94833981e 0x215c307884e906b 0x20ee0e28004906f 0x1c7a421cae31039) (w 0x1b643198e431a5e 0x216c421839d012a 0x2aa2319c84b0bae 0x171c20784110f26)) (q (w 0x1ba434b86cf0a62 0x3084320860f0dc6 0x18cc42b44119096 0x1f12208c84f0822) (w 0xf6c58f86430a32 0x25b44c8897f13f6 0x18ce35a83a30d96 0x18cc42d8041134d))))))) (q (q (q (q (q (q (w 0x206a208c84b0822 0x212c72b8411181e 0x1416186908823 0x133c22084b10e06) (w 0x1afc488873f08a6 0x190432186c90d9e 0x1ba4372885b0c6e 0x1612161ce5713f6)) (q (w 0x12d442b471f88a6 0x133c38f473f8c82 0x25b442d84b10e3f 0xb0c29884410e7e) (w 0x395c20882c313c2 0xfcc30342c39096 0x1dec3028c0d104e 0xfce1ec82e11842))) (q (q (w 0x14a208c6b31465 0xa34147801d0926 0x14e00f8320803b 0x21dc36788b90e15) (w 0x14b40298b0e851b 0xf7c0d18c030416 0x185400e405385ba 0xae415a820b04ca)) (q (w 0x2cf460183d9137a 0xec200ec05305ba 0x68c60183d90e0e 0x1032029c2dd07be) (w 0x3084146428f8b66 0x22c42f88896851b 0x10c41298432856b 0x185430087d31126)))) (q (q (q (w 0x103646b80d08573 0x1b2c1d185df0de5 0x1cfe00a840a8927 0x29da3bdc017001a) (w 0x97c08f8d0501be 0x88e11180d084bf 0x290240dc58b0ccd 0x257463787c71232)) (q (w 0x195c49883ee9087 0x15444f88ca5073a 0x2192423c591028a 0x167c3488589098e) (w 0x5c39f4855889a 0x261c36e87c71bca 0x199c2398307020e 0x8d404a86010702))) (q (q (w 0x199e11f858b047e 0x15441c3827f06fd 0x1b2c37986f1073a 0xae415a86b50662) (w 0x1a9c2c581090c2a 0x10cc32b83590d56 0x199c55c86110862 0x9fe11a8601047e)) (q (w 0x2a0239fc4311571 0x146451b80d1136a 0x1bc41c583890756 0x18041f786570de6) (w 0x25b424786cb0d6a 0x184415c82b513f6 0x220611a823f0c2a 0x220404a89cb10ad))))) (q (q (q (q (w 0x22563088259047e 0x37440a84ed08b1 0x96455c8857125a 0x8d411f86110572) (w 0x140412f8e2c89db 0xe741d583390776 0xe041f786570de6 0x1b2c44a84ed012a)) (q (w 0xae415a86b50c02 0x8d411f86150c22 0xcc4084827f06ce 0x10ca12fc23f0b16) (w 0x21e439f8ce9143a 0xae415a86cb0c02 0xad213fc6150c22 0x184415c827f0926))) (q (q (w 0x8d419886b504be 0x21c219cc23f0c2a 0x97c13f83390be2 0x8fc30a86b50662) (w 0x19cc44d425f846a 0x17ac47a83631086 0x9fc18d884e84ff 0x1fcc1f782591102)) (q (w 0x8fc04a860104be 0x1bcc19982350c2a 0xae415a86cb0d6a 0x17c42c585df0c22) (w 0x21c430a823f046a 0x8fc30a82350be2 0xae415a825d12fe 0x8d411f86150c22)))) (q (q (q (w 0x1646d0809e84b3 0x16cc2f587c101fe 0xd642198ec10bda 0x1fec39f850d0b16) (w 0x96430886011572 0x16611f823504be 0x96617883890805 0x97622085fd1aa9)) (q (w 0x2dfc0bb81730305 0x24220b9c5550756 0x20ea0bbc44703b2 0x1acc4e04183899e) (w 0x9fe32780d084bf 0x18e431f86b102e9 0x1fcc30a895282eb 0x1b2c3728531116a))) (q (q (w 0xe9c6cb89350ff6 0x25b432187711082 0x3a6c5718b6f137e 0x2b0c3fd42b58fce) (w 0x3443ae81750fd6 0x5d64b687e7056a 0x1b2c64983a51d2d 0x1ac43ed86f48573)) (q (w 0x1c742a5842485e3 0x38cc03b87f102da 0x37f418681fb016a 0xe741d187ed0722) (w 0xae40ba87e505e2 0x1b944b685310c6e 0x5d615a80d10d96 0x6c43b873b07bd)))))) (q (q (q (q (q (w 0x329200dc2b90d96 0x6d42b987f90c46 0x14e435883d907be 0xf5c2b986f4836b) (w 0x2f43ee42b58d62 0x11c44a4816d084a 0x33cc6fe8e3300ee 0x1fb41c881fb061a)) (q (w 0xad41ed839d0746 0x18dc00d80d1036a 0x1b944b687e50a62 0x1b2c0ba89e3181e) (w 0x8b42538420817b 0x6d611480d082eb 0x1ffc34989e30961 0x14142e742298d62))) (q (q (w 0x1a4c11489e308a6 0x1acc3ec8c7312f6 0x7cc3f286af060a 0x1ac43ff85ef0fd6) (w 0x7cc4ea87e48453 0x17bc3f586b10ffe 0x114c25888aa856b 0x8a435382b505e3)) (q (w 0x8a635887ff0d66 0x374215aca3f01a1 0x52443f809f00d6 0x2b4a0a4c6d906fe) (w 0xcce25889590882 0xce626784a10b3d 0x1fba1c4c3110d59 0x8b43f840bd817a)))) (q (q (q (w 0x10861848d10874b 0x3c421380c30fe2 0x187c1ca874f09c6 0x14cc29d85390fca) (w 0x2a643fd8be70a62 0x1b0c34e823f0b5e 0x221c5e344338d6a 0x2f7c47e87fe8927)) (q (w 0x10ac2198505134e 0x1ad436186970bd2 0x1772219c23f0c16 0x1b8c068848f0ee2) (w 0x1fec1cf8d6d0dca 0x1b0c54c88b70d2e 0xda43f783170c16 0x2612219c3310866))) (q (q (w 0x2612253c965110e 0x31436189650b62 0x8fc3058cdd063a 0x13b621987eb05f6) (w 0x16bc2558df70cdd 0x23946b88c0d0d2e 0x17043f582fb0d86 0x1fea219c4ed0866)) (q (w 0x11a2219c4331532 0x42c4b28b730562 0x2cbc5e2410b821a 0x1bc4458410d9bba) (w 0x19bc2998519134e 0x123e24785af0d2e 0x123c10682df086d 0x1b94371810d0562))))) (q (q (q (q (w 0x1a5c2d880ef0856 0x2a6445b88f10bd2 0x182c35a8d290d86 0x4541344437847e) (w 0x2eb438c83410406 0x854694842d0f0a 0x10de21b8432822b 0x1c64302896515e9)) (q (w 0x2d92247c7850f12 0x1e0c52d44ed8116 0x26a422189650e4a 0x143602880ad0162) (w 0x42c27683d71351 0x8fc305820d0a1a 0x2d8a085c2b101de 0x1c64302804512ca))) (q (q (w 0x42c21687850f12 0x8fc08682b101de 0x1bc4559410b8c16 0x13ec45389e90aa2) (w 0x10ac08584fb1756 0x22dc07586970b62 0x34a447886c30bd2 0x170411f860b0d6a)) (q (w 0x42a1ebc433086e 0x22dc34b84370b82 0x17a469486c30b62 0x10cc35a83d70a02) (w 0x42e11f860b11e2 0x42c1ebca0d0dc9 0x1c2219c6c30d2e 0x283c2bf443783fa)))) (q (q (q (w 0x84c4b2829a8b3f 0x7160e283ce8537 0xc6c46482110925 0x2b0c068449385f6) (w 0x177650580d08b67 0xc6a2efc44f09bd 0x124e17d84930402 0x3a9468c8ccf10bd)) (q (w 0x1e3429c880e8bd3 0x12c6bc8b728be3 0x188e3df87ea8bfb 0x1544287882b0de9) (w 0x1024270464f889a 0xa8e15180d08d27 0xe0416784d1013d 0x162c2188461066a))) (q (q (w 0x13f443085ed01fe 0x128427d85010fda 0x21842c58597051e 0xb3e28087ed09fa) (w 0x139222fc4a108bd 0x120422a85bf08fe 0xb3c6a5824906b2 0x3fc22f87d5051e)) (q (w 0x10c42c585ed0b2e 0x218428087ed09f6 0x2eac43440ff89fa 0x13f443084fb1b32) (w 0x3fe40f80ff0c16 0xa3e11f829b138d 0xafa071c74d01c5 0x281c12f429b8c06))))))))) (q (q (q (q (q (q (q (q (w 0x253c121842d0d9e 0x163400888870f0e 0x82417d863f130a 0x140414d8c61043a) (w 0x2272121c5ef09fa 0x90c37485c70f1a 0x87430185a918c2 0x97a121c4fd0536)) (q (w 0x1e1c3cf842d0cbe 0x1fc2ac87a70f52 0xaf449440818102 0x9cc068429b8576) (w 0xb3e1dc83fe84e7 0x24821acc9d91c25 0x209c27c445580ea 0xc7410280d708ee))) (q (q (w 0x81617d831b181e 0x117e4fd85311169 0x11863218dc31475 0x341438887b10675) (w 0x9ac14386e288ff 0x2d02143c051091a 0x2b9c16044818096 0x163646c865501d6)) (q (w 0x3421cdc2830735 0xe6406843938726 0xe461c880d08733 0x3421cbc39701a1) (w 0x8ac06842ef85de 0x89e11380d08457 0x342110c22101a1 0x1944068438d871a)))) (q (q (q (w 0x16fe32480d08b2f 0x342155c2ab01a1 0x194c06842a5854a 0x1de03b80d08bdb) (w 0x8ba153c2a701a1 0x9d4068422f8506 0x1ce03980d084eb 0x342324c64b01a1)) (q (w 0x9e4068427784ee 0x1f6141807c84f3 0x342175c2eb01a1 0xa640684295852a) (w 0xa7e14f80d08533 0x342035c06b01a1 0x255c068406d80da 0x19464ef80d08c97))) (q (q (w 0x342329ca6b01a1 0x21d406846af94d2 0x18c614186308d87 0x342174c2e901a1) (w 0xf9c068471d9546 0x1c9656380d087cf 0x34239fc8af01a1 0x2e7c068474d924a)) (q (w 0x1ec645e80d08f3f 0x3423ecc92301a1 0xa0c03047db9512 0xf4e1e980d080c3) (w 0x3421f8c28307e1 0x29e40684297852e 0x203e66680d08fbb 0x342413c84d01a1))))) (q (q (q (q (w 0x7ec068482b9376 0x20ee47c80d083f7 0x342421cdd101a1 0x3314068484d9b76) (w 0x21de6fd80d090eb 0x342440c93901a1 0xa0c16448879d06 0x22561418e748593)) (q (w 0x342118c2830461 0xa0c1a14845908a 0x1e00380d08687 0x34244ecea501a1) (w 0x19c406846c58d8a 0x12de25b80d08ce3 0x4a019c2830065 0xa0c19b40138506))) (q (q (w 0x16662cc80d0866f 0x3420b7c16f01a1 0x379c068414d829a 0x22be49980d09157) (w 0x342277c28309dd 0x23dc06841bb8376 0x22e663280d0916f 0x26e245ec95501a1)) (q (w 0x223406848d78506 0x238e71980d0911b 0x3420c2c18501a1 0x28d406848ed9aca) (w 0x1e603c80d091e3 0x34247bc91d01a1 0xa0c45248f9931a 0x22604480d08507)))) (q (q (q (w 0x3422f1c5e301a1 0x524068425984b2 0x3462f480d08293 0x24622f4c2311931) (w 0x2d447148a58442 0xc2c113885e816b 0x14a629487f091c7 0xc9a47ec015001a)) (q (w 0x18d2193c307071a 0x1c0213bc5bd04ee 0x1a3426986d51142 0x16f6331888d0b7e) (w 0x167247ec01711f9 0xf6c0908e6716c2 0x17943fa84391182 0x2ab428181df04be))) (q (q (w 0x1c643db8985057e 0xbf40638aa5145e 0x245c190831b0056 0x31842d48c531396) (w 0x1792015c5ef0c06 0x30c2063c9dd09fe 0xf641ed8c3f015a 0x1edc3b080c7015b)) (q (w 0xbfc55287190ede 0x8742d486030bde 0x2b20efc2130412 0x2b62f786030b52) (w 0x1ba4371848b1475 0x10e630185a90b8e 0x206227fc737107d 0x1676372853b0716)))))) (q (q (q (q (q (w 0x9b2064c0c90e79 0x70c48a473d803a 0x165c58b41c38802 0x245417a87f68feb) (w 0x1cec14649098386 0x3394225870a851b 0x2422225cc611796 0x339451d4911870e)) (q (w 0x82c5fe47278e4e 0x1fdc0ed889a922b 0xbec50a883e9137 0x31ec393491d87aa) (w 0xe4467988fc9243 0x34fc49046538ca6 0x84c45a88b09243 0x20c44fb83210a62))) (q (q (w 0x22d60848ab30a02 0x22d406e85df1031 0xc8245ac50109f6 0x2332491c8b10ebe) (w 0x366441848cd8c3a 0x233445884590c06 0xe5c0b64925886a 0x1d7c61b493383a6)) (q (w 0x1d7e44b860f081e 0x48c598804d0f29 0x138a49cc2b11352 0x24e406e8819089e) (w 0x22d41ef83db18be 0x24943af88970c1e 0x248e06e89228ebf 0x248c4a4c0891031)))) (q (q (q (w 0x17043af887d1a82 0xd9a3afc925112e 0x1e7c499806d1146 0x1e742268397080e) (w 0xc5c084844f03a6 0x248e13982a48f3f 0xecc12c89810e6e 0x2324190886d03fa)) (q (w 0x1e743cf881901ba 0x1d7c458827f089a 0x14a403982a68f3f 0x249c099890d04e6) (w 0xe4422781fb101e 0xf6c49c80dd1032 0x1e7c43e83df05aa 0x225c45a810904fe))) (q (q (w 0x1d7e3af88b1124a 0x1d7c3cfcb0d1061 0x37455e88188ebf 0x82c044475f8ebe) (w 0x1184389490d8642 0x249627c8c211b86 0x206448680df0112 0x2c4a486cd3f18ae)) (q (w 0x27bc29c81811516 0x1de45e9852d0f36 0xf7c46982db05c6 0x22d4607890d10fa) (w 0x370c12a475f8ebe 0x1d7c418479b9842 0xd4435788c68ebf 0x20644d8839d071a))))) (q (q (q (q (w 0x21b43af885b157a 0x8844818528916b 0xda419388ab071a 0x21f445a83311267) (w 0x22d63af885b0212 0x42427d88c50ff9 0x10d41db8458918b 0x2e0c45885051936)) (q (w 0x20ac0fe88b1118a 0x20c455e88190ca2 0x22ac18388b50726 0x2be2462c75f10b6) (w 0x182c11f88b1022a 0x140c55987fd119a 0x128208ac6b50212 0x18a40fe840f122e))) (q (q (w 0xc2c2a088b909c2 0x11045eb87bb09be 0x2ca44364629899e 0x216c45a8393118a) (w 0x36cc43647fd8ebe 0x22e62988350916b 0x255631b88c58dce 0x26a456d80d5102d)) (q (w 0x233444b861500a2 0x190c31e89579162 0x4545c188c50c82 0x21f4226818710da) (w 0x2af440c87fd137e 0x23163af885b1062 0x144090820d1589 0x22c446688970c2a)))) (q (q (q (w 0x231429b86e70c82 0xc1c55e881912aa 0x11340c3886d022a 0x20c43fe89bf10fa) (w 0x255a373c75f10b6 0x4545c186410c86 0x21f4226818710da 0x2af440c87fd137e)) (q (w 0x1b3c3af885b1062 0x41a462c6e70d9a 0x144090820d012a 0xc1c46688970c2a) (w 0x11340c3886d022a 0x20c43fe89bf10fa 0x1b9c364875f10b6 0x22c430888ca822b))) (q (q (w 0x1b9c34b88c5022a 0x20c208ac8310ffa 0x373c44b420d9cee 0x1b9e330828503fa) (w 0x26a46e780d503fd 0x12040fe85da8ffb 0x225c261861d083a 0x22c4373860b0ffa)) (q (w 0x19a43cb8637041a 0x325c2438c21181a 0x20c429d86e90a02 0x5ec0ab44c3822a) (w 0xb7c16b828915fe 0x308437484870986 0x14ec64b8bed181a 0x5ee41881150a02))))))) (q (q (q (q (q (q (w 0x96c6948a550681 0x2bfc0778b5b008a 0x89466583f084b7 0xc1c19689271c76) (w 0x18f436686e10a62 0x28a144c3950c42 0x154430e841d0b22 0x120c09284a9112e)) (q (w 0xb5c607825a8147 0x19b212dc50105be 0x14444b88f3044a 0x181432f8b5b0866) (w 0x181c43685011062 0x167a254c46d0f7a 0x34a40ff8dcf1072 0x20c425480850476))) (q (q (w 0x1ea443689b30a02 0x199c13140858c5e 0x341407681ff16a6 0x14042cd80850096) (w 0x26cc436828904b6 0x21f41ca874706ba 0x28c6078831137e 0x834458817b1032)) (q (w 0x454280875f10b6 0xedc11f8214810b 0x303c08a40a38c22 0x167c0bf857e82f7) (w 0x2bd4166811d1072 0x20e20ffc62f0f52 0xd1c2c0857b0102 0x141c4ec84e10a62)))) (q (q (q (w 0x5fc2ac4081912e 0x104c48b8d6a82ff 0x5fc47480e7004e 0x2040288121018a) (w 0x166c3a4878703fe 0x14040bd862f0f52 0x1d7c4188611022a 0x7fe185882a8103)) (q (w 0x96e47686ab1055 0x7fc12d88810f75 0x21413f875f10b6 0x1ba429d881883ff) (w 0x22c433781ff0732 0x454042817b0102 0x27e2040c75f10b6 0x1d7c42d81ff0732))) (q (q (w 0x22c2042c085022a 0x216366808518c2 0x14e42c084870dd1 0x21404081150a02) (w 0x7f43cf80788103 0x231c40c80dd0642 0x69c50b4085889e 0x1b9c2dc8de8822b)) (q (w 0x110a0bdc647007e 0x7f42078dcf14ce 0x16d432388e712fa 0x228a0ffc61500a2) (w 0x1384202855d0182 0x1f402f886d06ba 0x6d411685d107da 0x113c418810903fa))))) (q (q (q (q (w 0x42a02fc897090a 0x12ec436868d0cae 0x176420784431b66 0x16d4323819900be) (w 0x7fc0bd861500a2 0x233444b81091566 0x216c4188541118e 0x45443e844d010a)) (q (w 0x7f445a405f8102 0xb546ee826d047e 0x14430a817b00be 0x113446688c7112e) (w 0x21f4042885b1062 0x358202fc081022a 0x14145548583081e 0x17e02f835080fb))) (q (q (w 0x21640c8c53101d 0x138c03b8a191149 0x39dc1cc80d102da 0x45440c808510b6) (w 0x2164588199034e 0x225c559805100f9 0x18440cc810914c6 0x21443e844d1162)) (q (w 0x1f6040805f1062 0x18441ae82c50bb9 0xaac16384e081a3 0xe4c21a8505184e) (w 0x8843ed410b90fa 0x16fc08588970c52 0x344162879d0726 0x18440cc8109118e)))) (q (q (q (w 0x21443e844d1162 0x14c4040805f1062 0x3744a4407d80fa 0x84c54283210c82) (w 0x21443e807d10b6 0x17c45888310c22 0x303c486405f8102 0x18446d3808880fb)) (q (w 0x6cc43e81a91032 0x216418805f0102 0xe741f2865502f5 0x27cc49e80eb144e) (w 0x8943dd81410596 0x21b40cc88f3045a 0x214458874706ba 0x216c0d48819072a))) (q (q (w 0x6cc43e883100fa 0x135202fc05f0102 0xaac24d80b70c3a 0x1e741c9868d0d12) (w 0x1f60da827f0e1a 0x195c03e8369064d 0x42433881b50866 0x1b34371407d8662)) (q (w 0x300c54d894d1a02 0x170460781a5168e 0x57c62b884a8103 0x19840408432810b) (w 0x17c03e808504fe 0x11441187328103 0xfb45bd826900e2 0x1ad4219860b047e)))))) (q (q (q (q (q (w 0x3464b4868a8113 0xa141378a710846 0x94c3e9803f0f8e 0x21404081fd0112) (w 0x17c03e827f0662 0x21601f86188103 0x1eb2044c8b71019 0x110c0fe840f151e)) (q (w 0x325c0448051091a 0x1a3434484bb0c3a 0x10cc305823f0cae 0x204386879d010a) (w 0x42413f807d06ce 0x1f6280833100be 0x4241b38737059d 0x30543b640818662))) (q (q (w 0x99402282e71046 0x1ad45bd826900e2 0x432038c60b047e 0x179c1808d2904c2) (w 0x10b2042c23f0d3a 0x2d6c13582b3091e 0x1a7418085e7010a 0x17f2042c23f1a52)) (q (w 0x1c1437c81990aa2 0xe740be82bd0806 0xf5404288d90682 0x2041c98657047e) (w 0x10cc3ce805f0e1a 0x20628086b50c16 0x1a3c24c80a109a9 0x142c5ad82b309da)))) (q (q (q (w 0x8fc21a80511bba 0x20403840858cae 0xf542808433010a 0x1c63ce805f0e1a) (w 0x1eb2040cd7909d9 0x1c3403882530b2a 0x5b2038c07d00be 0xc6a03ec39900ee)) (q (w 0x259c37486cd0f1e 0x341c1d640858dca 0x752044c6d30aa6 0x17fa085c2e9061a) (w 0x1404417861f12b6 0x4362cd8aa50bde 0x1ef40a882410cb9 0x2bc0458719075a))) (q (q (w 0x154c40182bd0bfe 0x1404417810d0da6 0xabc276410d8bde 0x456260848d1b9e) (w 0xe741d98a43100d 0x1acc11f849282a3 0x696084849282f7 0x75621989dd11b1)) (q (w 0x1b041e841ff8f6a 0x96e1af8a1e8483 0x1f7a144c1d905d1 0x395c40c86d9051a) (w 0xe744df82dd12fe 0x2c1413242bd95c6 0x1b745c742cf860e 0x5d432388110f86))))) (q (q (q (q (w 0x203404a82850836 0xb3c3088615102a 0x13cc1a982350496 0x2b8c1ce82bd100e) (w 0x2004404830705ba 0x5d41c688f682eb 0x18dc330881482eb 0x2a8440c896d126a)) (q (w 0x1f941ce832516e2 0x2b8c15e880706be 0x2052167c1751012 0x6cc40685ad16fa) (w 0xcb43f281fd1b9e 0xaf4403830506be 0x200416e82cf137e 0x1bc2167c80902ea))) (q (q (w 0x22c28c87bd0cba 0xae44fd83a70ff2 0x302045c6cb0d62 0x103c270812b0252) (w 0x204404f85cb099a 0x21fc13982990b4e 0xc1c3ec837d0d5a 0x1b0c32881fd071a)) (q (w 0x30645587c301ee 0x1b7440885091765 0x21fc38e88108257 0x49c14cc2cb06e6) (w 0x169c2e5840f09c2 0x1b0c09586ad0182 0x19443e181fd01ee 0xc1c25b838d1156)))) (q (q (q (w 0x5d4198858b06d2 0xb3c33888150c22 0xd2436182988183 0x22ac3e1838d078e) (w 0x1284088868a8533 0x13341bc880d117e 0x8d404f871d091a 0x51c1ad83c50d86)) (q (w 0x19440fe84f3019e 0x446182838d153e 0x4460888103127d 0x204436e887f0fb1) (w 0x22ac3e182990222 0x201c1af87e5096e 0x200416781750182 0x30411086508183))) (q (q (w 0x202c233808a8183 0x2dc45b08aa11032 0xe74403835f0fca 0x20245718c21057a) (w 0x22e40080c102ea 0x220c060c27f0cc1 0xbfc08b89848223 0x23944df826d003e)) (q (w 0x201200fc20b161a 0x4460fe808b0222 0x1ab208bc3c91541 0x259c2988147924e) (w 0x162c04a831b05f2 0x5d604588050222 0x103c61b86111001 0xc6c4b3853109c6)))))))) (q (q (q (q (q (q (w 0x205404588050222 0x2540a3411182ea 0x314c4b388150a62 0x201418d82f90b16) (w 0x51c1058800828f 0x22e04588050222 0x19e2088c9d7003d 0x1a5c36786430b26)) (q (w 0x51e61086e50dd2 0x1e6a0bace630a59 0xf6c1ef81ab01be 0x88669f81b30a02) (w 0xa66045860b1001 0x202440082dd0221 0x22e44fd41118532 0x1b9467f89628533))) (q (q (w 0xaf636486d70daa 0x104267833303f1 0xaf422989a70a0a 0x7e604582991032) (w 0x1f8412d81890325 0x1d140738b308313 0x1e8c38d89ed0a5a 0x1f94280848107ba)) (q (w 0x8e402180c30312 0x99413687c3047a 0x1acc0fe8225045a 0x182c088880503f2) (w 0x202440082dd0116 0x2745b887e481cf 0x20240fc880101ce 0x3402073c111100a)))) (q (q (q (w 0x2f2c1d1839f1842 0xb742198c0307b2 0x201c40481f90116 0x129a073c80101ce) (w 0x11a2088c8c9047e 0x80410884a716c2 0x8fc0468cdd073e 0x182c35988c91396)) (q (w 0x52406789928313 0x192c3ee837f03ea 0x33e18686d90d82 0x25820a4c19f10cd) (w 0x67e3f2819399a6 0xf6416d82e30292 0x62440380e707b6 0x526404808b1002))) (q (q (w 0x2a4a0c9c193100d 0x25dc48582510cd6 0x28243d083850f5e 0x1a1440c86d90d82) (w 0x22c3f2836b0ef2 0xc3418b88091002 0x6244038193073a 0x20040a488090116)) (q (w 0x5245b0819e8293 0x22c4008189100e 0x16cc40241499012 0x2532073c0e70292) (w 0x1b2c37989910a32 0x1f8c55d414992da 0x39c44183208313 0xc6445989168327))))) (q (q (q (q (w 0x1b94298851b0d3e 0x22c2d486b30d9e 0x67e0c980e7102a 0x14fc0fac0851001) (w 0x39c40a8c610c7e 0x14fa0fcc805033e 0x7e42e386e90916 0x22c2d48603033e)) (q (w 0x39c40a880518c2 0x103c28484e4833f 0x22c2d486030b8e 0xafa0fcc0e7102a) (w 0x1b7c4758239929e 0x22c301853103f2 0x205449087e50e4e 0x2c437d41f981ce))) (q (q (w 0x1cec38582430b02 0x8240568593018e 0x27ec4b3831b0426 0x187c3b987b503f2) (w 0x303c67287630c0e 0x64c630819f0e4e 0x180c3598809100a 0x39c40a808b0b52)) (q (w 0x25d40ff8806815b 0x259c40c838d1002 0x2b4073808b13f6 0x205431c863f0c3e) (w 0x1942063c6e901ce 0x1944056419383fa 0x7f45f78916833f 0x22c0638531033e)))) (q (q (q (w 0x31e60780e7102a 0x23c2078bcd1019 0x7f44008807122e 0x2054045819f0e5a) (w 0x2bda0cfc0ad01ce 0xcc41b441f98dda 0x201a0ffc0ad11ee 0x22c08481ff12ea)) (q (w 0x1f9414c881901ce 0x2b41c680c7033e 0x39c3208814815b 0x147437180c7815a) (w 0x122c6108898833f 0x7a42e485c70436 0x22c2d486031012 0x7a605680e7102a))) (q (q (w 0x22c2d486031569 0x7a429880e7102a 0x2052045c19f018e 0x22c05680e7128a) (w 0xf545238b288117 0x2492063c08b015b 0x13e2073cd3f07f2 0x1f9446b88051a7e)) (q (w 0x206429886bf04ce 0x303c045896d0dd2 0x235c0fa8804833f 0x7a604586430dbe) (w 0x299438185671b6d 0x22c35f870d0772 0x7fe1848a5683eb 0x1b9429882bd03e9)))))) (q (q (q (q (q (w 0x67c60786bf03d2 0x10bc2f08ca483d3 0xa1c221843f0ae2 0x103c400861500a2) (w 0x14c413387e509c6 0x7a440c86cb13f6 0x190c2cd8787101a 0x31f46078c21033e)) (q (w 0x13f45d5880c833f 0x1e2a0cfc19f09f6 0x26741668af502e2 0x373c15784fd125a) (w 0x1b1c1ad4171891a 0x261c27041e9862a 0x7a608181e883eb 0x1e0c6558125082d))) (q (q (w 0xff423b87110332 0x201c1b3823716b6 0x8d40b880df03d2 0x373c246805105aa) (w 0x185427e85c10fca 0x201404587370186 0x88c11587c3036a 0x20340fe819f1002)) (q (w 0x4ac356417198fa 0x4ae2c58095120e 0x250439286a10c95 0x272c403836101f2) (w 0x2014045873702e2 0x88c11587c3036a 0x1c420b8c1fd033e 0x24a42aa87e510b2)))) (q (q (q (w 0x201c05089f10256 0xecc3fb81511032 0xc540b8839d0772 0x20043e188050186) (w 0x22c11581b50446 0xfb43304151833e 0x32ac20785d882e3 0x90e11f8711012a)) (q (w 0xebc23486cb0a19 0x9ac49489db0562 0x337c10087770486 0xf5442c8b5b02e2) (w 0x185427e85c10116 0x25bc682417180a2 0x104437988188487 0xacc15880c1019e))) (q (q (w 0x33e04583b30e6e 0xb9a121c2430a59 0x1dbc067824300fe 0x9a41088cdf0402) (w 0x13f404583d504d6 0x33e40380510c2a 0xecc067823503d1 0x20340618171100e)) (q (w 0x67c045815118fa 0x129401c40cf8fca 0x61435186a709c6 0x1cdc00588ed084e) (w 0x2a1a005c30d0766 0x1e400587c304ea 0x1f0a01cc30d0116 0xb5415282750016))))) (q (q (q (q (w 0x185401c823504d6 0x14404580790e6e 0x3b44ce400b8fca 0x2c403817101ae) (w 0x20340cf87e5019e 0xa92005c15118fa 0xc4c4c389d305de 0xe639b8b4b04ea)) (q (w 0x844100823f178d 0x30c18a89cb0256 0x42417d80930f86 0x23d41fd892280f3) (w 0x201c1b082e90376 0x1cdc005803900f2 0x2e0a8819f0116 0x201203cc19f04fd))) (q (q (w 0x67c03c800b0ca2 0x22fa005c80102a2 0x206404a8807057a 0x1ac435986b5100a) (w 0xf5452340798bde 0x1e40058350819f 0x2562095c9fb0a62 0x206422286d90772)) (q (w 0x1e4005808b0256 0x113444d83ba8017 0xee44f8881880f3 0x3512095c08b073a) (w 0x2e412c41518d7e 0x142c673850708b6 0x245c31b840f0d22 0xbd440088831612)))) (w 0x544408856b099a 0x195c12f842b14ca 0x1c344d686bf0e02 0x2e600588150116))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,9445732883617782431840),(3,9445602263833815285804),(5,15369207836),(6,128657491853445),(7,633883637795520631413245477016),(8,217710416633932),(9,98967120666669),(10,128657491853459),(11,128657491853475),(12,269902968419188923580549472274),(13,69825498456109),(14,3578961113415510466569),(15,257511175171498904240196435996),(21,4649043432866125881380),(25,986391683561398317),(28,8707894633219455475756),(29,140200686035098),(30,17114341533),(31,15638241382),(32,13423403111),(41,38084742278974234580852777),(44,57728051781671),(45,7969898764533436194961),(46,1153061708849668198),(47,17046683673),(48,120409140912173),(49,1153027620096893081),(52,869294787264938012),(53,79724056453164),(54,86321394720812),(55,100066766635111),(56,58335319812791835864408089),(57,86321126219820),(59,112710479093804),(60,106115490054240),(61,8154316667874325045405),(62,8117490729872354680876),(64,240188780625039931406190739486),(65,1148524020133961767),(66,414380648842043433),(67,1108009767845380251),(68,2576168112700238533472990693408784),(69,12886179868),(70,35738289102901),(71,3800484182882397790244),(73,15369183365),(74,15369789542),(75,15772442726),(77,12215214247),(78,100617461989529),(79,11678236816),(81,3800484182332641976345),(86,106115154485276),(87,436900847076179985),(90,8117414167029220532268),(92,9408965481962788003868),(93,77378373754336014710923415),(94,105563317854232),(95,633897239908289924001361887329),(96,125905088069676),(99,100617461923868),(100,219908366032917),(101,218259098591255),(103,106115557138460),(104,589330793883406368461481697377),(113,15089562766279528562692),(115,436898645435326489),(120,84024698142543592942665746),(123,10671562899),(127,819708464468508725),(131,137454121533542),(133,869295343664939052),(134,11602029736067659326799610603258907861601730314244),(135,1053967672365301863),(136,2393581855890937704761086489886744),(137,4685873850826881409049),(138,1967594299905833852116760302698521),(139,140200014299232),(146,436897547534540832),(149,860273298654347292),(152,7969894260933339037828),(153,95668317429856),(157,59380406329385),(159,9408965512753543913662),(163,292185285143103370222257815568),(164,4686004474460078850092),(166,9224353924939582300204),(170,869295345208893593),(175,864744459064385564),(183,9224358429638721249324),(185,38387748641265619046948895),(186,1955562062137096609808),(187,8412616123652049674336),(189,463901001746030616),(191,1576329145188302871),(193,77379443782593026330927200),(195,140750441865397),(196,119686903061564527401402385),(198,9224371956933029257367),(199,2576140874392781290742434960359449),(201,12147064869),(203,572010482681241625),(208,129205368488099),(210,5645235141551279382566),(213,3579064702804546494484),(218,125906229436460),(219,19344510362924130330935312),(220,5167751197),(221,1153027619828211756),(224,88521357631584),(225,9445602264933595545753),(226,77379369995618930515976288),(227,106113677910112),(230,88521223381088),(232,88521223315552),(233,106113677893728),(234,110621361551683333334122537),(235,88520954880096),(236,106113677860960),(237,106113677795424),(239,2555846084482005364178889004703781),(240,866596112242157775896306761745),(241,1144034165609250913),(243,4501537023824492797987),(245,292764215905951773),(246,9371770247692332023873),(248,9076653869361651818659),(249,140200014946461),(250,16846201048),(252,21103644626026188149723283420910788624),(253,10940031020),(255,1126035162142253219),(258,436879403981840409),(259,108863932399640),(262,139646433271853),(266,3837377653436489867269),(271,2211045117288815011800500217724932),(272,436884901539979289),(273,125905155678252),(275,99516876365868),(276,100615515463704),(277,125905155432492),(279,810738653508698157),(280,125355399733293),(281,38085074464489346968125465),(284,119990389093255471486795829),(288,9445881521095505600608),(291,30829600855720030204215300),(292,96218475946086),(293,100616522457190),(294,100617059360870),(295,100067236438178),(296,95668720124007),(297,17114718310),(298,119687567288489461315674144),(299,10846928735012479344649),(300,1153027620230922284),(302,8634103167071367757920),(307,1802393),(311,100067437764773),(312,6778749005),(313,11745452076),(314,11476951084),(315,9224444023324233981996),(316,15771983916),(319,15906676780),(320,454892702778204165),(321,8117414155484146991149),(322,129757741654118),(323,36876074749801035976720409),(324,869295343664889900),(326,29318849450108710600155169),(327,257522661737780766182893494296),(328,12818325552),(329,1053939631060721826),(330,97318255829036),(331,41542594117089027226940855752789631020),(332,1040480),(333,61026586763311),(334,53330676260889),(335,130303604662316),(336,292768064330965033),(337,6936768498718703976492),(338,8707709976289287110700),(339,8707709976289286914092),(340,8052366703741283899272020667547652),(341,8707709976288884260908),(346,1153052360249057324),(348,8523358255),(351,468429891416006692),(352,35667149065308140458106903),(353,864790088193048621),(354,468429892758118441),(355,125357748953229),(356,567045151469744802577043898413),(357,99516138307731),(364,3800484182883068911648),(372,869295344135118892),(373,11879702572),(375,106114751537196),(376,140204510593120),(377,360328107062009881),(379,2109551359485972014285803252555792),(410,9076870068534930620518),(411,8634058123377103904813),(412,905329638778912864),(413,34088551759894),(414,172883715272957970601425144729415633281040),(417,77380661402803833608044589),(421,77379443800615672452685920),(422,9372053994813042507873),(423,257520848017082000808675057681),(424,1802336),(427,101167352135833),(428,15302623373),(445,104466222497946),(448,9076843043636752203878),(452,1126035161940942995),(454,12685058092),(456,12684861484),(457,106115557138476),(459,106115556941868),(460,103915996815404),(461,864795044384833581),(466,69217681637475212269338648),(472,4648863263041232551952),(474,9224241334948629471376),(478,7121271975399778410649),(487,9445723876418326364256),(489,125907840032812),(491,1253498),(499,77682191642742457229213740),(501,12617949221),(502,3800358072196287201305),(503,9076870068534930358374),(504,619040748924427580305724096557),(505,29016618026729151119212568),(507,76775239001092608731791486),(516,108312768168068),(517,109412279795844),(518,1044961022799421484),(520,554003234286264358),(525,125909249663177),(527,55528894308381),(528,125906699329699),(530,8707800064223880511621),(532,1026932878649892996),(534,21878079559),(535,21878325319),(536,13490511974),(537,60480052191273),(539,743151115872550929),(540,217710550900837),(541,4021858630813608386630),(544,14564270176),(546,141304358510688),(547,14563876960),(548,137454322901155),(549,628911624846970242003328491561),(550,17248559200),(551,14832345184),(552,869298093920960666),(553,17249067104),(554,923341288442667141),(555,15369732229),(556,13489717344),(558,121509793472608),(559,125907571302496),(560,4538389963632011264004),(562,21762362033678585266511876),(564,16624427273292065200537604),(565,3800475185030400983044),(566,222658218901580),(567,1253503),(568,112710814679172),(569,1053969871523299533),(571,1842001386934575125),(572,71637267518366271959113906),(573,120407396073604),(574,129203489095812),(575,21103462044711164851393825277099524100),(576,3837125451857222901777),(578,14832738400),(580,468429892825489444),(582,328785315336847385),(584,172883715516359265245601222197226005659678),(586,14027432032),(588,1153052362061488304),(592,15638012006),(597,26575994909),(598,1784988232429828100859858172190740),(599,141302211256416),(600,17114587232),(601,1784985752922640011843846539378692),(602,15369732297),(603,15771418668),(604,1108009768114151602),(607,65286680281679931453661237),(610,140202699612256),(611,122610244640864),(613,140202699120736),(615,14027399264),(617,14026940512),(619,9445602264933595349150),(620,262470491963675831953965334537),(630,2361403943108284235792),(631,1148553157863243821),(633,16577388646),(639,7121262902772064682012),(642,1777760),(645,128108407095399),(647,14966579296),(648,122610379268192),(650,119310501748832),(655,9408965480864753770666),(656,32039854976018702858821636),(658,995415926924345522),(660,89070643593348),(662,217706389553168),(663,2576168112700681295879651661135916),(666,4685909893919765954589),(671,3911142140323983622172),(672,14832853088),(673,121510732996704),(675,122610378874976),(676,122609573568608),(677,119311038685280),(679,1144033066097623137),(683,1576312652513886225),(684,1576329145188302878),(685,14967070816),(687,122610110832736),(688,141302076940384),(689,141301808111712),(690,122610110439520),(692,1787984580960362514),(694,1144036915529629793),(695,141304291393633),(698,572010482547138585),(702,436900846270685213),(705,9445723876418527690848),(706,9445732885817342951520),(707,9445732885817342558304),(708,9445732885816805687392),(709,2023526),(710,549710663790868064416356032553),(711,1144040209702174792),(712,14899962013),(713,4353900032388126728239),(714,17114783846),(715,15906480172),(716,869295345543512104),(717,217710416576588),(718,9371815288084840267873),(720,972888033383465057),(721,9445732885817342435424),(722,14899814502),(726,15369576544),(729,15369412652),(731,137455464128675),(732,16040943718),(733,140203773485158),(734,77380661402828566444908588),(735,15906725932),(743,1153043564894724192),(747,69825834000439),(751,14496800864),(753,65893393955510406832291884),(756,1026921882258137133),(757,16040452198),(758,130307497500716),(759,974901),(760,3164323325258259535273178320568336),(761,125907571605606),(762,69825766809653),(763,9408776336827094974560),(764,13422633063),(765,14698610784),(771,224307486343244),(777,454917443333496873),(779,1071984266945257574),(781,972888032712745062),(783,216061149134924),(785,98966247776308),(786,200663959322640),(787,17114685536),(791,220459195646028),(792,131403116462125),(793,69823350890541),(797,481942341511651369),(804,130307900350508),(805,1126003273217990700),(807,552179595128772425945036275808),(808,12148047916),(809,61662227387350696420638764),(814,1648378493627318318),(816,129757741351014),(820,213862125879372),(823,4021867644610805334060),(824,125906228920364),(828,3911115109377417396240),(832,15369019485),(833,1765480877145907216),(834,1783495275789672464),(841,118758128631940),(855,1058450378654670892),(862,110513200767078),(865,11879563308),(866,125907571097644),(872,855785096552530073),(873,572022030372397118),(891,110513200848998),(898,1153061708313116862),(899,30240126902313),(901,32040113293503725050454064),(903,16019964363487499526471684),(905,217711490449505),(906,30224768984008544149979140),(907,118479416344720865891827728),(908,216056316706820),(909,218255339962372),(910,923341289516515372),(911,9408839397669923790944),(912,55528894267421),(913,139652943274081),(915,26575937633),(916,4685927911613991731216),(917,9224241334948897964176),(918,103366375415961),(919,3350793),(922,3285261),(923,12953559084),(924,1783461189653897245),(926,257520847020800198690296111140),(927,106114751643692),(928,16322417161304543179481092),(929,459406197741830160),(931,628942758081436107518057357438),(932,3252501),(934,8043699254927570395180),(936,3252503),(938,3350807),(939,1256553776073105426),(941,74356059205296692592320662),(942,571992890361061405),(947,3350823),(948,125908779868256),(949,62870636617056572025176197),(952,2804197858471418601501),(956,218256615219225),(957,128657491853511),(959,743134073442320409),(960,3252549),(963,3252551),(966,7248552027),(968,31435318265738591692202009),(969,32040113293503725050454061),(970,1807988108998335512592),(972,2109608302914132157939473117839384),(974,12953460780),(977,3837138964855463813125),(981,900808995714924616),(984,1058471817587605548),(988,89070240825384),(989,1144003375592931454),(991,98962019614745),(992,1026909785281298532),(993,729668911339962396),(994,3320756242576816054302),(995,1062977070777794662),(996,810737003167514676),(997,828762947690086502),(998,864780198695960640),(999,74357498213472275128426598),(1000,75566940379785884161466471),(1001,140203101831270),(1002,819744202422255670),(1003,9445804952206935859262),(1004,1126004372595228716),(1006,1126004373065064492),(1009,1783461189653897241),(1012,6510190637),(1016,729666712316706840),(1018,1067481769177350184),(1019,12953575568),(1020,38387305887873854989656080),(1033,262470491963567748312358780944),(1035,3911115109376611991556),(1037,129208186880102),(1043,65893393955513706172481580),(1044,9224218811452062122128),(1045,1031427680909017132),(1047,38387896309796549945917471),(1049,53330676473901),(1050,3911146634576084262957),(1051,1026930678283706420),(1052,3911115112128210075664),(1053,8449455552659478118444),(1054,549504032302653490),(1055,846776789799190556),(1056,29016544167688114276597769),(1057,8449455549359735218220),(1058,66800715568059532966928428),(1059,4706078643140569877596537139150950),(1062,846776247694434348),(1064,302093036734698111710867800108),(1065,17281748978004897820823650591360319492),(1066,584377824357790933357278576736),(1068,247727119315181573),(1071,120957151887492),(1073,4685869347227119624217),(1074,12953460894),(1075,16020075098002834229239824),(1077,7248551965),(1079,14765416580),(1081,129757741859017),(1082,1058449278471716908),(1083,121506572165164),(1085,100067437764770),(1087,120407396147332),(1088,103366241050668),(1090,101165808427144),(1091,1067479020399124524),(1092,1053963821054165046),(1093,15905595421),(1094,9408911431616407543852),(1095,131403519107230),(1096,178677753790540),(1098,15301697581),(1100,3911115109379162546180),(1102,8117414157133615767596),(1103,55528894341161),(1104,17114325136),(1106,887308643468460076),(1107,122060287836310),(1108,140203505000626),(1109,12147793964),(1110,9445602264933595226208),(1111,106115154485292),(1117,9224480020230516654212),(1118,1148518520830689324),(1119,1126024163938967654),(1120,16322454126856882780053508),(1121,1941626),(1124,3691421716),(1127,53330676531229),(1128,108314177724548),(1129,53330676531225),(1130,55528894382121),(1131,1148553157863186477),(1133,1031422731965472890),(1134,106114550341789),(1135,1605759),(1136,55528894382125),(1137,8117382642382121746476),(1138,29140413947945),(1139,1044961022799724708),(1140,436900846807285789),(1141,549494686386561077),(1142,1062975421308510252),(1143,1941725),(1144,9371792767341615366188),(1145,12148048029),(1146,106114550341785),(1147,6936804533562499235868),(1148,9445804952206936621100),(1149,35667370430758769427669033),(1150,128657491853464),(1151,35737349365785),(1152,100065961246871),(1153,103366442524819),(1154,9445881521099733450896),(1155,135255702257766),(1156,1153027620096901273),(1159,833265447134036008),(1160,1153027619828441241),(1161,8412440461270913384512),(1162,238715522013962265),(1163,56631627382820),(1164,108312969625746),(1165,95668317429913),(1166,869294787197820956),(1167,1148524020469506218),(1168,55531847196697),(1169,8707709976289622655020),(1170,3579073703406194540548),(1171,16846201052),(1172,34088551882790),(1173,128657491828933),(1174,30240126828564),(1175,1044961022799585444),(1176,135802438254746),(1177,864791196161212460),(1178,8523653165),(1179,1058473471150293094),(1180,217899512134945349225232408596),(1181,31435871632023757810442248),(1183,10335994003),(1184,1107991623554752662),(1185,1143983581363085341),(1186,6778748973),(1187,1044961021121257574),(1189,6936804534662213116054),(1190,4095668131704727093292),(1192,972878136839708804),(1193,8117035815177330171912),(1198,1062977070777671843),(1203,753715),(1205,9445732883614561083488),(1206,1040492),(1208,59380540940324),(1209,1955517016794571382788),(1212,13490110566),(1213,1053962173263577112),(1214,129208187396292),(1216,106114550341728),(1217,9076843043634604195911),(1219,16846201029),(1220,135254830006425),(1221,1031424932129742981),(1223,1126006022332670106),(1224,8523595838),(1226,1130533264413204706),(1227,59380608049188),(1228,995415928669282406),(1229,486445941139406884),(1231,15905841244),(1232,69823350890549),(1233,7969822202790015131801),(1234,90713266470932),(1235,17114382432),(1236,3246955742287815188500),(1237,1837535724955205722),(1238,1153061709118160998),(1239,90716957900901),(1240,35738288889881),(1242,8523620381),(1243,9445705857620965056608),(1246,53330676416541),(1247,35737148137504),(1249,1153051260939010159),(1250,1053967671627415709),(1252,2576128493783130481337993691283497),(1253,3691421732),(1254,1182081069105477220559045975732515403146182681),(1255,9445881521097921052768),(1256,7121298997547969486944),(1259,3557105699),(1260,1802441),(1261,30240126844950),(1265,8188076061),(1267,2324505951910792298504),(1269,106115490029721),(1271,1783478783115190313),(1272,69826907979838),(1274,3579064702804546625565),(1275,6174449684),(1277,1040476),(1278,74355690216362675144237088),(1279,941305654743334944),(1281,50581092016169),(1282,6174449700),(1286,1253469),(1288,125347882704933),(1293,1108007019066622150),(1296,1810559),(1297,4501537032623471943730),(1298,1108007568620593299),(1300,11073413173),(1301,55529028624425),(1304,1783461189855322142),(1308,8188190827),(1309,26576117836),(1312,1062977070777532518),(1313,463904850171043881),(1314,833265441161150488),(1315,103915996053532),(1316,101167216787484),(1318,109958210035752),(1319,179777265418316),(1321,1967626492090138448963675242070040),(1324,1126035709280878762),(1327,9445723876418057928800),(1328,1153052361323290800),(1329,1153042464376094816),(1334,57181383008292),(1335,1810554),(1336,100067236438181),(1338,9445804952206467006560),(1342,1646685),(1345,8523710556),(1346,486445941139087396),(1349,2555801509572319268798767214960665),(1350,54172004148844080555065174966730555426),(1354,1148524020469481642),(1355,255046176753560325601213349913),(1357,7449616431),(1358,140200350507178),(1360,140200484061280),(1362,218256615301124),(1363,120409476751517),(1364,14765555808),(1365,135255702675634),(1367,109961364119641),(1372,125357748199465),(1374,1286240),(1375,105009870544921),(1376,8707908163813707759718),(1386,436884899929210900),(1387,97926238358055094761816089),(1393,35738289020969),(1397,4095654622002202001424),(1398,1053962173263904832),(1399,1053962173263806516),(1403,38387305919409498479771664),(1404,463926291654434857),(1405,38387305919409498815537198),(1408,1053962173263822902),(1418,14496276549),(1419,128657491853352),(1424,12953518261),(1427,864794494696194200),(1428,106115490046133),(1432,396351403905458196),(1437,100067638698036),(1438,53330676416537),(1439,9445602264933595349041),(1443,35737819144217),(1444,3837377657284981891077),(1448,3837170491702391414819),(1449,982955825293259964260374749202),(1450,31433584114150981452881941),(1454,1157550457016320096),(1455,57181383196717),(1456,35736879570961),(1460,688321260203095446328816320520),(1463,69823350825001),(1464,436884901003075609),(1468,4095654622005155168305),(1472,572016533284102180),(1479,1126035161940926611),(1485,468429893160771625),(1488,572024229194113079),(1493,15369699529),(1494,216057726263300),(1501,38387305919409498479984711),(1508,69825498456095),(1509,53330676473887),(1514,3578997142212260896793),(1517,828762947623002258),(1523,811100),(1525,310777513762848792),(1526,436900846807261209),(1527,1802309),(1533,218256615178265),(1537,53330676359185),(1542,745501),(1543,794715),(1548,1769594),(1552,876589),(1557,120960776216709),(1562,887266307975061540),(1563,468429891147571236),(1564,3557007379),(1566,55531981414441),(1569,119687235224578136406892576),(1570,572022030170857527),(1571,3579064711051554848799),(1573,53329871011869),(1575,7248191524),(1577,6778429485),(1578,50581091885081),(1579,53329870954521),(1581,13289054361),(1582,55529028624429),(1583,57181383073837),(1584,876645),(1585,454892702174224403),(1587,819684822552518693),(1590,869298094323679385),(1591,869298094323474579),(1592,1062975421309026341),(1597,1787984580960264210),(1598,1876169),(1604,137455464104119),(1606,864791745782644800),(1607,106115154485405),(1610,14646953510047129419780),(1611,436897547735506969),(1613,125358822719620),(1615,6936696433977169420421),(1618,69826908110942),(1619,1031423831544315944),(1621,31435650374687562141933576),(1624,3579082729848782200849),(1625,122059079737491),(1628,8228184716111026249864),(1630,3837377684774920298501),(1632,1053962173263970376),(1633,4021804581567745728538),(1640,680091924392255496),(1641,15369576601),(1644,120409140994188),(1646,463901001746030614),(1647,1787958191875989522),(1650,6778789965),(1651,56631627194409),(1655,103366442524835),(1657,986392784616702109),(1660,129208187396260),(1662,12617973941),(1663,128658230165701),(1664,4649079464410648657936),(1666,3579064689608527888401),(1667,572024230804963375),(1670,14765105285),(1673,1941631),(1679,100615851286675),(1683,135254830006295),(1684,531454995149824019),(1687,15369699461),(1689,1022420481452884122),(1691,571992890495311913),(1695,3556974611),(1701,905319193217540233),(1702,9224480048271821676722),(1706,1053967671761666148),(1708,314473646569893875051563532364),(1710,12953510041),(1715,1148522371201867923),(1719,436884901003075613),(1720,218256615219229),(1723,69826908110910),(1724,436900846807425041),(1729,846764151657406604),(1747,57181383008297),(1758,13490135173),(1759,12349513885),(1760,137455464104083),(1761,1787958192144269316),(1766,7181475932),(1767,328789163828871193),(1771,815242252061605928),(1772,103915995856924),(1774,3800358068347996520473),(1776,99515600568360),(1777,6936804533561828147240),(1781,35736879603729),(1782,3556933651),(1791,138004079018200),(1794,6612335433154843671790072994504712),(1799,135255098613938),(1808,1067482316920995994),(1809,103915995889692),(1810,103907338846236),(1824,445690453997712922066603458576),(1826,9224480051020600803506),(1827,7084396501102119764120),(1835,35737819275309),(1839,30240126771225),(1841,218256615251993),(1843,396351403905458184),(1844,3837377660034230853640),(1845,9076667383459068944550),(1847,1605785),(1851,6778363945),(1862,815241702708314136),(1867,69825834000446),(1868,1802329),(1869,1040473),(1871,9445804950007443751057),(1873,1026926280303968293),(1879,257520848127785009090075869192),(1886,77378373745326615895941265),(1888,1108004268877750419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471050 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17944028083100d 0x195c05c86b311f6 0x1c344d687010b52 0x200430886bf0116) (w 0xee436c800b102a 0x24d439b40838116 0x206400588150116 0x17c455440b98106)) (q (w 0x14c44e483a90756 0x1b842448ce70c76 0x12045cd869d0d96 0x22c1838c6d0fca) (w 0x190410785cd081e 0x314c40288010c22 0x205405c80831032 0x2ca440341518016))) (q (q (w 0x22c629880502a2 0x54605c800b102a 0x5c60418a211031 0x201410986111869) (w 0x138c0058815018e 0x69440240c782e2 0x2064358808b06c6 0x1dfc05141718106)) (q (w 0x8fc00588150ca2 0x5c43f2836702a2 0x1232051c807047e 0x24044bc880d0326) (w 0x5c60a887e5018e 0xb2c0cb80eb08fd 0x30643e184fb0a0a 0x8540b8837b04ea)))) (q (q (q (w 0x2e436586b11a52 0x201c00588150c22 0x1f9405180831032 0x54406383671156) (w 0x373c68284ec82e3 0x65c40681fd01d6 0x141428386510596 0x9d460c87c309f6)) (q (w 0x1b2c04583d506f6 0x22ac04188190172 0x4544a9418582a2 0x7f42828a6f032e) (w 0x22c1ea86511936 0x2c40a86110d96 0x20c40c80c7100e 0x14428181511156))) (q (q (w 0x6144808979101a 0x1f941b381710476 0x28e06380a3100e 0xd8c0b8ca2b1009) (w 0x2c40a808b0146 0x5c2051c0c7100e 0x20540a880b911ee 0x2e606388070016)) (q (w 0xaa20a8c50512d5 0xaec15b8b491a52 0x1c9c67287290566 0x2c40a86110fca) (w 0x1b4c36586f3100e 0x5c604188190d62 0xd8c2c684bf1009 0x5442aa81710a12))))) (q (q (q (q (w 0xf8c09580a10aa2 0x28c1ce87f707ca 0x184406388070172 0x1ac400588150116) (w 0x200404188190d96 0x11344c082588017 0x22e39f84028107 0x28e1ea890f1039)) (q (w 0x172a05cc05f0ffd 0x137c207853117ce 0x31e32881fd09c2 0x834095c8310c22) (w 0x54645880b90a26 0x2a0b8c36311e1 0xe4c0b8418583a6 0x110419c8a5e82e3))) (q (q (w 0x5dc2ce8cfc8327 0xd8c0b886130d2e 0x225c458805f0ffe 0x4aa0a8c83102a2) (w 0x20c43088da7088e 0x4ac607844a8257 0xcc4183838d1c8e 0x18440a8887d1b4e)) (q (w 0x7b443688311162 0x54443e805f0ffe 0x4ac48183f68257 0x395c16e828c82a3) (w 0x21b42d98171937e 0x5de418812b03da 0x2c0da8399164d 0x1ffc14e8b71033f)))) (q (q (q (w 0x20c409583d502ee 0x5dc1c3887c82ef 0x21f41b18150834b 0x5de05c81a502ee) (w 0x2c0f68c8f10f9 0x1643cc41a58172 0xb740fe884104c6 0x23cc4df8ae31cae)) (q (w 0x4240bb812b0b66 0x694436800b0172 0xd8c3a340599062 0x2e402c887d072a) (w 0x54202cc12b0016 0x54605c8363070e 0x16cc72b81b90ee1 0x54443e88310256))) (q (q (w 0x7b405c405980b2 0x54443e805910da 0x4ae29e8cc280b3 0x1ffc0a8c44709bd) (w 0x14c429d817780be 0xf6c0bc812b010a 0x12ac60687390a5a 0x16442d8deb1ae2)) (q (w 0x5de2988176810b 0x1a5c060860b0b25 0x281437281fd0416 0xb6c4de83d902ee) (w 0x250c45885ef010a 0x23d2042c05910b6 0x1b2417487370c96 0x216c50286e50416)))))) (q (q (q (q (q (w 0x21f402f87ff00b2 0x14ec0a84085810a 0x17c3ff80850a62 0x3f44a5408590da) (w 0x2c1c5815510ca 0x21f402f87ff06c2 0x163a02fc08510da 0xbf4458801f0c2a)) (q (w 0x21416e88e518a6 0x7e02c885b00be 0x1eec0398d831085 0x2c1c881fb1a3e) (w 0x18445f58c3680bf 0x216c02f88b10426 0x21b400f810900b2 0x2a00fc0b9010a))) (q (q (w 0x7c418405f81ba 0x216227800a803f 0x1c1c084817b0181 0x22c417d831b03fa) (w 0x216c418801f1456 0x2d544ed401f80b2 0x1661008237125a 0x2a00fc01f0171)) (q (w 0x2843fb40b9872e 0x5de0e6800a82ab 0xfca0d2c9cf003d 0x395c1ed89b10336) (w 0x74e26785f6839b 0xb540e98935003d 0x183c412860307b2 0x7b6550801e83d3)))) (q (q (q (w 0x7a4106c39d0746 0x2c5a0f4c603103e 0x114c02e420f8a82 0x7a42798935003e) (w 0x329c195405d8c06 0x8de43289d083d3 0x289445485670029 0x7b2121c6bf0616)) (q (w 0xa744d88935073a 0x19044d7809c83db 0x7b212dc60f071a 0x96c3f381a705b2) (w 0x25b20f6c38d1bb2 0x97e3fc825b8c86 0x97c131c9a7003d 0xf6c1708c21181a))) (q (q (w 0x69c14e804107be 0x14f41d387c484bf 0x27ec74b83df0a6e 0x69c12f8117003e) (w 0x3e40984117853a 0xd7c4c581e904bf 0x7b441681170fce 0x20941c683071bb2)) (q (w 0x7c2a88c4483d3 0x127407d8243114e 0x207c35a84df09c2 0xe8c0e641ed83d2) (w 0x7fc2044243936a 0x1b6435f84e11a5e 0x37640f68243003e 0x7b60f4881f071a))))) (q (q (q (q (w 0x1a5c2e38b151289 0x20b4320860f0dc6 0x7b6412838d03da 0x1f142fc853d028d) (w 0xb841d0820d181a 0xa740d383df039a 0x207c35a81ed0fce 0x51e1c68dd903d2)) (q (w 0xf7c60681b90f89 0x171a0dcc1cd0742 0x14f410d86971132 0x19044a28a6d0dc6) (w 0x31f44168c0d1842 0x51c21a838d1bb2 0x1745d5882c839b 0x7360a3838d039a))) (q (q (w 0x14ec5d589451059 0xe346ec8147039a 0x144c14e87e6828f 0x45c40f41cd8882) (w 0x73414e81a70372 0x45c28487e6822f 0x45e6ec838d028e 0x45e08b83871041)) (q (w 0xa741b481f30015 0x1f20a3c7e707aa 0x237458b87b9108a 0x1b64183816f1ace) (w 0x9d413c803b0772 0xee08b891f04e6 0x2c5f68551027d 0x140436c83b90076)))) (q (q (q (w 0x51c41088d70fce 0x2dc346403b8d7e 0x38841f283e102c6 0xfc449881cf0c62) (w 0xda40a0872b0706 0x329c4da800b0d8e 0x1a9408b8225036a 0x45c352832d0d42)) (q (w 0xc2c46d87b880fb 0x1b2c08b832d0842 0x542a68282816f 0x1840a08b8f0db6) (w 0x1864da800b022e 0x50403082c91a65 0x329c11689b50016 0x2dc1918225036a))) (q (q (w 0x2e02030c11700fa 0x2c01981e3149a 0x45c32089b512e2 0xdea03ec1fd003e) (w 0x21dc05a40b78fee 0x2ac19e8054816b 0x140408e812101b6 0x130419e40558352)) (q (w 0x2b5c48b81e28157 0x24fc0a580ab104a 0x1cbc3be805501d6 0x26ac31f8669103e) (w 0x14d45418dcd06ba 0x2fb464b853b1042 0x2d4005829d0352 0x140400f86cb022e))))))) (q (q (q (q (q (q (w 0x1f46eb832303fa 0xc1c08b832c80ab 0x7c030882d00aa 0x1ea01dc7e70076) (w 0x199448d405582c2 0x184689863480c3 0x246c13e86a90d56 0x228402a826680c3)) (q (w 0x9f40e48061003e 0x57c41040559236 0x1ee2f78b3a80c3 0x1546de85091389) (w 0x2ae161884880fb 0x115c2a685450019 0x178a02ac05500fa 0x58c2938377060e))) (q (q (w 0x1cc6c1805502da 0xdc464f407d8722 0x51e450836d01b7 0x52e0b6836f02c9) (w 0x4b609a84e90259 0x21e209ac44f02a1 0x21744258c5d0126 0x58603e8307061a)) (q (w 0x1c1c62e80931059 0x6e6470889282cb 0x73617c8dbd1a5e 0xe2c0a78165107d) (w 0x59603e830d02c2 0x341c1d5853114a5 0x1c8c36589f102ce 0x213c27e84ef003e)))) (q (q (q (w 0x594424807b1b7a 0xc1c352814f0212 0x5841c5855100fa 0x1fda0b0c30d00aa) (w 0x4d206dc38b01b6 0xd94096416182c2 0x4b2016c02d025b 0x191c2ec402f805e)) (q (w 0xc343558427005e 0x12f441a402f860e 0x13f4470857910d2 0x34310802f0372) (w 0x52c29885230a9a 0x1f4055855105f2 0xc34183816107aa 0xb409a8dbd00aa))) (q (q (w 0xc1c186816107aa 0x1d4212402d80aa 0x19cc33e8663001a 0x1a940a387030e12) (w 0x7a017c5910d52 0xb402a802f0036 0xd40a5407580fa 0x1d409a403589c6)) (q (w 0x27ec340887880eb 0x212c017801f18ba 0xbe183830d10ba 0x4b64248a03103d) (w 0x51e6de81cd109d 0x10f42c080a7036d 0x5cc1d48a5315f6 0x4b40a384fd067e))))) (q (q (q (q (w 0x4bc07589890856 0x39bc207803109b6 0xbe40a78109003e 0x164422a800d0c42) (w 0xc1c03d80350a62 0x4d4017838b061a 0x1f402a802d00ea 0x1a9409f40318d4a)) (q (w 0x1d401780db0d52 0xc402a802d00fa 0x1f0413f8c70805b 0x1aac51588e50636) (w 0xc343ea840905f2 0xc4c3dc83070f92 0x29d2016c315005a 0x133c660402f85aa))) (q (q (w 0xc6a018c3cf0b06 0x182c416403598ce 0x111c0e240558c06 0x1a3428585ea80eb) (w 0x17ac344407b8d22 0x134c0e8858280fb 0xc8406f8dc281b7 0x2141a8412d9a7e)) (q (w 0x7a09ac0dd025f 0x12141a8413f93f6 0x140431341478a02 0x15046608e9b003e) (w 0x51e2808e99028e 0x24ba03cc38700f1 0x162c21880950f9e 0x1854300886110d2)))) (q (q (q (w 0x33020a5c6110c16 0x41c0b0c4730dba 0x25418b830d126e 0x586555816082cb) (w 0x59442788bf060a 0x25427986150c02 0x30aa0b2cc7d0c16 0x186c1a687c11332)) (q (w 0x224c28386f708b2 0x13cc308861502ca 0x151400541658c16 0x52c2eb801e82e7) (w 0x383a0a5c60b02ca 0x22942704165861a 0x182c283854e836f 0x6e630886151126))) (q (q (w 0x298a0e2c5070b41 0x7c19c844d1442 0x52c44988790372 0x6e6308860b0c2a) (w 0x1da40e6c9b500c1 0x107420d897d15da 0x7a0f1c09510e2 0x180430581b9128e)) (q (w 0x291c0a0828283d3 0x2a0c4da85310016 0x3ee07d813083db 0xc2c0f686371581) (w 0x185411682250f56 0x254206801f0296 0x18040f4860b0372 0x26d4479800a83db)))))) (q (q (q (q (q (w 0x19820f6c01f03da 0x26c22841f39186 0x514553884714e2 0x24dc1c584731982) (w 0x7b44da800b03e6 0x6e40f180950d62 0x18040a586150c16 0x52e0f4801f0d96)) (q (w 0x41a0c3c44d030d 0x2542c5816182c2 0x8b411287ab0616 0x180430581b90c2a) (w 0x239c2a0835083c7 0x182c0a581e3012a 0x21820f1c1b90c02 0xbe417d86ad09e6))) (q (q (w 0x11cc66086dd0636 0x213c0f981fd126e 0x182c0dc809503c6 0x7c36586010c2a) (w 0x7c0dc814b08be 0x26e04d86348297 0x34613780d114e1 0x161a043c08701a5)) (q (w 0x27c26381b98a0a 0x33fc2a0885509a6 0x1f1c2f585b91302 0x40c04341e3889a) (w 0x7a632488ec810f 0x19e20f6c3631221 0x2a0ffc70b05b6 0x1aa4196420d82da)))) (q (q (q (w 0x90e679800a8437 0x1a1a132c4470bf5 0x113445640bf817e 0x14417b843e84df) (w 0x52c44981970902 0x68454a892b003e 0x7f4207891903de 0x5b41f184e30a02)) (q (w 0x8c41b187fb06b2 0x23cc6df83070066 0xce4168c8f10d2 0x14c443c803d027d) (w 0x4fe3838856807b 0x272c42b83950065 0x2af400f863310f2 0x215c479803d03fa))) (q (q (w 0xce00f86330e0e 0xb7c5bc86830de5 0xbc5a9403d8c3e 0x1fec1438d291126) (w 0x10cc11f865703da 0x1c1c42b86cb0d62 0x7c3198879089a 0x155c341402f8296)) (q (w 0x2d4c18180ed067e 0x1e9400f86b10296 0x1fec223834a81db 0x356401e855101da) (w 0x18dc298844d005e 0x2c4b689fb136a 0x1ac42cd861f0066 0x7c31988790d96))))) (q (q (q (q (w 0xce019800a805f 0xca076c25b003d 0x22540174033981a 0x9aa017c03301da) (w 0x8fc02a8d01014e 0xe843758aa10866 0xf6472b8c21073a 0x5c401782dd137e)) (q (w 0xce258801e805f 0x15941398a590e05 0x14a444e81330ac6 0xe442ef86d91ace) (w 0x14fa053c44f03f6 0x1b8c31f85c31446 0x87a076cc610dca 0xbc20a5c2090426))) (q (q (w 0x14fc24585c70c06 0x1b3c00f814b0dd2 0x3b436486970d96 0x34fc0a7831b0502) (w 0x3b62f78c6118a6 0x22343468495162d 0x77c2ca82530b7a 0x318462986eb08a6)) (q (w 0x1b8c109863705f6 0x624342414b8d32 0x52c00f82b91322 0x31ec10f85170a32) (w 0x34fc109821d0632 0x259c17e8c6118a6 0x12ca0a5c6990dc6 0x1c3c3f183df0152)))) (q (q (q (w 0xc8406f8d3f18f6 0x5b64c883a70572 0x1a3424a84b711f9 0xac2298253111a) (w 0x145c28c816d003e 0x52c19080dd0a7e 0x259c37186370c7e 0x42434c82fd05f6)) (q (w 0x17a015cc6118a6 0xae015831d01da 0x2a5c51d82fb1079 0x34fc22c8c7b0032) (w 0x18fc31c85c30b8a 0xac28181470bde 0x10e200cc2130432 0x1a6418e80d718f6))) (q (q (w 0x2a6c32e40ed8dc6 0x1b2c178801e8297 0x248407686e30d92 0xb540e9801e81db) (w 0x52c28c83df0de2 0x28ec2cd81190c06 0xc6c15f89670f6e 0x18fc69f8c7b0642)) (q (w 0x51c07680190c72 0x17bc490802b0a06 0xae0ba88668033 0x1b9438d851b03cd) (w 0x19bc32286cf0f66 0x466229801e81db 0x1b941d186330291 0xf6a0a5c6cb0d62)))))))) (q (q (q (q (q (q (q (w 0x2d843bc87e30d0a 0x524372416d8572 0xc820a4c6cb0d62 0x3394290417592e6) (w 0x55c0128c0d18c2 0x9cc28f418995aa 0x74e105873c8343 0x2a0efc38f0015)) (q (w 0x325451841e78722 0x16d42dc83ee843f 0x11d42394231807e 0x1b041e4834284b7) (w 0x39ac05d835484fb 0x205a05dc35d060a 0x7fa141c0e101b2 0x3020ffcce5181e))) (q (q (w 0xfc13f86c501a2 0x96c47287d304a6 0xbec198803f012a 0xaa650889ca851b) (w 0x684006891b08a9 0xe440fd88bb19e6 0x1fec00580c3005a 0x27bc3878d7119be)) (q (w 0xe7c36c84b71806 0x844046839d0742 0x16544e582130402 0xa82016c28d0552) (w 0xb6016801f0746 0x23f205ac3150169 0x23f20d0c5ed0c92 0x114c38f85cf0a82)))) (q (q (q (w 0x51c100c4b10c4e 0x1e52108c4fb0a06 0x5b415c8149074e 0x3d429b87568293) (w 0x34fc08d815902a6 0x1e5405280a901ba 0xf6c1d3816d0562 0x2961ef801f034e)) (q (w 0x21a400f8b5d04f9 0xe6c06e88c910c6 0x315c0a7831707aa 0x85c10f40f58032) (w 0xf7c1908d3f074e 0x51c100801f07b6 0x315c07a84fb0a06 0x3d60d380dd0212))) (q (q (w 0x98401080a908c9 0xc8409189391662 0x8441ef89b10562 0x69c06e810918ae) (w 0x69c052411b81ea 0x46c00f88630226 0x5b441640a581ea 0x29a07ac019003e)) (q (w 0x29e44e81330796 0x359c66c8d0d0f81 0x44e2a2839103f6 0xaac31685971aa9) (w 0x46e03983910546 0x194c44984d1052d 0xbe454588bd153a 0x272c18d882d10d2))))) (q (q (q (q (w 0x44c3e0811b03fa 0xe4436c81fb1ace 0x234c1ef839d05aa 0x2c08481b30a02) (w 0x3d400c86eb014a 0x2d405387c08227 0x113c084839103f6 0x2c07a80190226)) (q (w 0x143c27a40a7814a 0x241205ac6c7020a 0x1b6412080db0d82 0x395c00f8b5d10d2) (w 0xf7c0d787e30d0a 0x2940058e63089e 0x20b2052c3d9014e 0x141405380a505ba))) (q (q (w 0x6600c80a70442 0x140c28085ad028d 0x27da053c019014b 0x17e298844f00be) (w 0x137a06dc4c5003d 0x28e202fc50500be 0x230411985e50d9a 0x5241d08e6704c2)) (q (w 0x234c15885c10056 0x640fe80c1167a 0x303c0d580df124a 0x17c2f780a71a7e) (w 0x1b8c36682328057 0x7942f2894d0dde 0x2c46bc87150b02 0x234c2e0802b05c6)))) (q (q (q (w 0x640fe80c1167a 0x303c0d580df124a 0x17bc0538d3f0366 0x1c6c389402b80be) (w 0xac34b85b10b5e 0x249400c81fd0182 0x34fc60781ab01be 0x10b2015c05f014e)) (q (w 0x1794122816d1516 0x1a744e582b110a2 0x310c34c86e3129a 0x24944698b3d17f6) (w 0x1e2400c85c1181e 0xbf438c876108ee 0x6ac06f802b0636 0x29c69f805f0366))) (q (q (w 0x13ac3e740f58bde 0x50c2c580d3010e 0x217c26f88fd020b 0x254115822308e6) (w 0x188407a80c1007e 0x310c12a82f90a62 0x4240158bfb0636 0x315c0058b3d11a6)) (q (w 0x303c0d580df124a 0x17c0538d3f0366 0x41467f402b8032 0xbe4298862109be) (w 0x2fec18d8c4304aa 0x1f1c0fe82231232 0x2cf446980c1012a 0x249413f8c570016)))))) (q (q (q (q (q (w 0x6cc60781ab01be 0x6402f80a71a7e 0x2da207ac02b0c02 0x1c6403f80a90e9e) (w 0xc6c3b782fd05ca 0x234c1588bfb1396 0x6ac06f8925167a 0x29c69f81b3181e)) (q (w 0xac07a860b00be 0x1a9c355816e80ff 0x176c67c85d519fe 0xac300807f03fa) (w 0x315c005801904fe 0x37c49288d3073a 0x29c69f8c0f0356 0x2f2c0ff401980be))) (q (q (w 0x684476402b98c2 0x4cc005405f8212 0x29e13c837a80ff 0x137a027c04f1275) (w 0xa4a054c5110abe 0x140c0a340f583de 0x44e1b083bc820b 0x1a08dc5b503d1)) (q (w 0xc4c0a640078e6e 0x50e36e8dc08267 0xb020a3c5031351 0x14540c141498d2a) (w 0x176308805c829b 0x24da01cc2230071 0x2412f4153807e 0x5b635886f082b3)))) (q (q (q (w 0xbda043c311010d 0x1aec2c6416f8c2a 0x68628384f48307 0x7a0d5c6d9003d) (w 0x1afc00f41af8d82 0x7a636a801e83cb 0x7a0f7c6d7003d 0x1c3400f41fb8b2a)) (q (w 0x8061e4801e83ff 0x7a108c6fd003d 0x198c00f421784a6 0x886335801e843f) (w 0x7a119c3bf003d 0x159c00f42418772 0x94e1e0801e848b 0x7a12fc3c3003d))) (q (q (w 0xf2c00f4261879a 0xa362dd801e84fb 0x7a149c445003d 0x1c1400f42978996) (w 0xace380801e8543 0x7a15bc703003d 0x1c2400f42b98dfe 0xaee375856c803f)) (q (w 0x2a15ec6eb0add 0x56c00541418282 0x4f609e800a82b7 0x2a0aec15d0015) (w 0x15340054145828a 0x1de03b800a8583 0x2a161c38b0015 0x72400541cb8396))))) (q (q (q (q (w 0x73e0e7800a8393 0x2a039c0730015 0x6fc005406d80da 0x6f60de800a837f) (w 0x2a164c5430015 0x74400542cb88ba 0x7060e0800a83a3 0x2a0b3c1670015)) (q (w 0x5a4005416b82d6 0x2e0b1800a82d3 0x20a20a7c14f03b9 0x88404f416383a2) (w 0xb3611082b283bb 0xae2167c5bf11f1 0xb8614682d98066 0x59a171c2010fa1))) (q (q (w 0x50443a42e5828a 0xb8e0f382e285cf 0x13dc178c1950575 0x6ac100801e85ef) (w 0xc8e09e837a8633 0x9d409981450705 0x804159432583ce 0xcae0b984de864f)) (q (w 0x93e13e8201049d 0xcce01f8873017d 0x57a19cc96d0349 0x191c576833910d6) (w 0x18dc09d88790c9a 0xcf64b681ee8673 0x284443c86111509 0xcf457685970c9a)))) (q (q (q (w 0xce619c862b0c6e 0xcf636489e302bd 0x111c19fc08509bd 0x21e401f89948683) (w 0xcf43538341083e 0x107c43c43438672 0xd260af8340868f 0x96c19989b5042d)) (q (w 0xb62199c095007e 0x54216cc1fb042e 0xd2e36586e50a62 0x107c43c833305b2) (w 0xb6619c83430692 0xa560b4829506f5 0xcce16c834b0231 0xce6199888b02bd))) (q (q (w 0x34401b8c8d020d 0xfbc12d86610ba6 0xd1c01f8095050a 0x7ec10b8339067a) (w 0xb64199815f057a 0x1fbc62b815e85b3 0x2943f7433385b2 0x82c09a8320814b)) (q (w 0x4d619982d90fde 0x18dc09d887904fe 0x261c0a18d4c8277 0x1f2c2ec84f30f9a) (w 0x3ac0fe885d05f2 0x47c19088c9063a 0x58c0b3411f812a 0x21bc19287cd0282))))))) (q (q (q (q (q (q (w 0x37404281e7124e 0x4d404a88ed023e 0x294142887100a2 0xc5c1b583330276) (w 0x91a052c2d90fde 0x39a42468cbd055e 0x28ac4eb869d05fe 0xb643f7831b00a2)) (q (w 0x29443c82130c22 0x21e43088213057e 0x1b410640a5814a 0x4d60368168823f) (w 0x79401981a1114d 0x14142d1413b8a0a 0x98413e809f0066 0x91e2508e9e82c7))) (q (q (w 0xa164bc82f10b49 0xffc20188f506cd 0x1f6176807c85b3 0xcd20c6c1950319) (w 0x7bc0f481958ef6 0x118a178c1fb0d4e 0xada18ec4cf0942 0x22fa199c1af0466)) (q (w 0x7a46aa4339812a 0x884150433d83de 0x6940fd81948687 0x27a0cac11905e2) (w 0x1a4a1a3c25f04a6 0x111c0068017002a 0x10cc3f640158a82 0xd8c4e84349948a)))) (q (q (q (w 0x151c1a18980869b 0x6bc1934343889a 0xcc0f282b8864f 0x134c1a382a086a7) (w 0x4640ec80050cea 0x2604129834286b3 0x21a401788788687 0xd6e0d38084805f)) (q (w 0x1a2a052c0a51041 0xdb647786890ac2 0x32f21b7c2c70419 0x32f415f43718d3a) (w 0x9cc1be417582ea 0x8cc1498404857f 0x85c0ff82b286e7 0xbd40ff840486ef))) (q (q (w 0x125c3b582aa86f3 0x3892035c06b0946 0xb1c41b820d16be 0x138c42b8441081e) (w 0x664042845709be 0x644d883db11a6 0xe1610b82b28707 0x187c33c87a503c1)) (q (w 0x115a0f0cc6119ca 0x78442b805f02e6 0x1aac14e8c0f167a 0x1efc5a383d50156) (w 0xc34424839f0746 0x1e5202fc0190706 0xa5c219809f0142 0xadc32b8221042e))))) (q (q (q (q (w 0x69c1ef81190566 0x2ac1ce86a90d4a 0x17c1cf8b4707aa 0xe0c18688490746) (w 0x159415b41e18032 0x21410684df0ac6 0x17c0f081e700e6 0xc3442480ab0746)) (q (w 0x1aa43528383073a 0x1f2202fc01907aa 0x17c0f0c3150626 0x6cc1ad405f8032) (w 0x17e183805e86b7 0x85c1a382f106ed 0xe243d8437783f6 0x6bc15943838b6a))) (q (q (w 0x154c52743898466 0xe2e1798579085e 0x3c21c7c82f0921 0x1e143c48bad0eaa) (w 0x764226800481e3 0xe4626987f6800b 0xa821cac2f10565 0x165c57743978066)) (q (w 0x10413143998b7e 0x744f380528737 0x27a00ecae305ba 0x33740164053856a) (w 0x272c4f78cdf018a 0x4f41bf402d9192 0xb441640c583ce 0x9e403982a6805b)))) (q (q (q (w 0x5140a08d550f82 0x9f415f43a383ce 0x98406242bf8356 0x98402943a78356) (w 0x12dc0d282b31aaa 0x4640d5821703f6 0xea61c6872c80a7 0x192c3ee810f00a5)) (q (w 0x306436486cb0d5a 0x14144d8839d0d5e 0x1fec14e83050d8e 0x1ea029c38d0752) (w 0x34a03dc09f0d86 0x89c29481030282 0x388c4408305065a 0x326a029c3a900a6))) (q (q (w 0x49c19584e11256 0x240a0893f05ce 0xc2c4818e470013 0x49e71183d500a6) (w 0x220409388ab0f81 0x4dc09541279c46 0xe7c36687d90cf2 0x233c37486e5073a)) (q (w 0x30340d6853b1796 0x97410f82ce8257 0x99408c84d31936 0xafc04f812b088e) (w 0x3dc0a58deb0356 0x22ac72388810f82 0x21a40938307071a 0x14e1ea882d00a6)))))) (q (q (q (q (q (w 0x49e18381df0651 0xf54416802f06be 0x2dc41a8414b80a6 0x14c416814b0ff6) (w 0x77c1ad83de83bf 0x52c3fd882d05ba 0x26fc029414b80a6 0xd520efc14b035a)) (q (w 0x20b21a8c1af0402 0xe743eb41df83be 0xd6e15c82b30a22 0xd6c0d7802f1059) (w 0x23bc1ea8b5d043e 0xcf42a08d5500a6 0x14c44fd81df090a 0x52c4da815083bf))) (q (q (w 0x23fc3fd415183be 0x52c41682dd02a2 0x3e41a8415180a6 0xd6e4de844681f3) (w 0x139448c829103e1 0xd7c04e85e906b6 0x20b416e802f035e 0x77c029814b07aa)) (q (w 0x26fc416402f82a2 0xbc3fd81a700a6 0x173c19e402f8296 0x43a029cb5d056e) (w 0x52e35682b3043e 0x2ea0a8c1cf013d 0x21e205dc233035e 0x33a0d3c02f0482)))) (q (q (q (w 0x64c55c41df936a 0x134c1bb41938c16 0x7c610b868f0932 0x26dc21988651385) (w 0xa46267844108b2 0x27a1adc44d10f1 0x21e21d4c72b027a 0x1f021d5c02f1642)) (q (w 0x1dc10643ad80e6 0x79415943b78582 0x11041b743b98356 0xcfe19f808509c6) (w 0x35521b7c307057d 0x4f40b343bb8db6 0x6141c3840310ca 0x135a1dec02f10f2))) (q (q (w 0x85a1dfc13d030a 0xee41e0c6570866 0xf0e017887903fe 0xf1620185490d19) (w 0x195c1e283f50c9d 0x21a435a85510de2 0xf1e017887906ba 0x1b6c1bd80f50435)) (q (w 0xbd41d4819101eb 0xe1c18382ed10ca 0x21a441683c3136a 0xbc43c83ab06ba) (w 0x1a340cc89fe8437 0xf1c280821b0806 0x1ad42a886f10cae 0x25b431b86cb070e))))) (q (q (q (q (w 0xd74434882d0786 0x86e1d5802f10f2 0xb7c025828b0165 0xa2e2bf8af70902) (w 0x1a3432b84330bd5 0x27c156828b0976 0x100c0cc81cf037e 0x3d2145c5010c6e)) (q (w 0x219417a83a9027a 0xc1c4da828b05da 0x25b431e8643070e 0xd74434882d0786) (w 0x3d61d5802f10f2 0xea416482cb0775 0xe1c1378307077a 0x224a145c02f10f2))) (q (q (w 0x162406a84cf10a6 0x27ec6068531102e 0xb543d18b510516 0x190c1c389810806) (w 0x20b41e1896d0c7a 0xbc43c835d10d2 0x86e07a821b0756 0x2d445a980d50959)) (q (w 0x8fc077833a81ab 0xb7c01e86790d06 0x303430f859b01aa 0xbb42018199030a) (w 0xe1c35a821b055a 0x25b431e86430d96 0xd74434882d0786 0x3d41d5802f10f2)))) (q (q (q (w 0x354148810481ab 0xf0c4b6863701ea 0xeac1ae8869105a 0x273206ac02f10f2) (w 0x34a45a940ef8a02 0x166c07782d70476 0x65c60780ef8d6a 0x190c31e80d5089a)) (q (w 0x21a441683c312da 0xbc43c83ab06ba 0x16142ad825c81ab 0x3d614888ef0b7e) (w 0x21a427d8105099e 0x11341d5882d06ba 0x3d210dc02f10f2 0xd7443484cf0882))) (q (q (w 0xbc43c844d105a 0x137c2a388a681eb 0x14409080eb0a0a 0xeac41680f51126) (w 0x1134201821b0332 0x21e406a879d0726 0x7f40b740f5805e 0xb1c655843f0556)) (q (w 0x237c0288501081e 0x65c1c9896d0c6e 0x1c43ce889302df 0x21a407a882d01aa) (w 0xeac017887906ba 0x3d44fd80708437 0xd74434882d01aa 0x29f401788790756))))))))) (q (q (q (q (q (q (q (q (w 0x60c2d240d58436 0x3abc54140f58a0e 0x63c050863d0e86 0xa1c11f823b0fee) (w 0x3d4449805102de 0x65c28083e1105a 0xe7437a85511aee 0x21a435a86cb01aa)) (q (w 0xbc43c83ab06ba 0x1a3207ac0d5034e 0x3520b7c58911de 0x60e01788790482) (w 0xf841f2839102dd 0x35dc32b80f507c6 0x3541ce86f50aa2 0x21a435a81830d96))) (q (q (w 0xbc43c83ab06ba 0x20b422c8ab881ab 0x2ae207ac0d500aa 0x35402a882d038a) (w 0x156017887901ea 0x1543fd81ff03d9 0x8da06ac02f10f2 0x3d60ff82a1052e)) (q (w 0x1004203825f10c9 0xd8c06781cb0307 0x27ac3fd418f83fe 0xbc43c80cf00aa) (w 0xd8c03c80d5136a 0xbc43c80550ff6 0x1564328ebc805f 0xe2203cc241056d)))) (q (q (q (w 0x90415940d58cae 0x1fdc14f837a834f 0x7160a2813502d2 0x35520f6c3130649) (w 0x4f4045421b81b6 0x1dc165816906ea 0x79c36e86db1aaa 0xd040074077830a)) (q (w 0x100c39f80c5061a 0x1dc042811f0fee 0x21e40c280b9005e 0x8340a083ac80ef) (w 0x1fea045c1e702ce 0x1dc062c0190682 0xa5203bc02f10ae 0x47c3fb4169827a))) (q (q (w 0x1da11dc0b9023f 0xbc42b80c506b6 0x100412f873e80ef 0x4f4053425d880e) (w 0x5cc160873f1aaa 0x21e405c84030116 0x138c01b82a2814f 0xc540ae815b0f82)) (q (w 0x27c13982bf06f6 0x29c0e781bf0e7e 0x2e40d582410fba 0x2464151403790f2) (w 0xc540ae815b09c6 0x1f7413982bf06f6 0x7fc01b415d8356 0x9d4191403790f2))))) (q (q (q (q (w 0x2e420180a70e7e 0x267c15340a790f2 0xb046aa806d04f2 0x1fdc1f0853102e6) (w 0x2e400380a70476 0x178a01bc03710f2 0x9cc1bd814502b6 0x27c05c802f0fee)) (q (w 0x21e401b81cf037e 0xe8c03680b6806f 0x9e42df8133054e 0x1e7405c8d550db6) (w 0x29c0b982e4814f 0x29e43c80b9076e 0xdec0a2815b104d 0x73c0df809f04e6))) (q (q (w 0xbc05383e907f6 0xde01b88790172 0xa32053c2010d5d 0x21a205bc6570866) (w 0x5cc6aa80a7005a 0xdc03b808b076e 0x7b40f3802f10ae 0xbac0ae402d8356)) (q (w 0x7240de809f04fa 0x643fd81e7005a 0xb601b802f10ae 0x32944fd8c0f1299) (w 0x40427a855112da 0x268443486c70a12 0x1fec03b85ef005a 0xbc42b80370032)))) (q (q (q (w 0xde1a382b2805b 0x20b403bc02f027d 0x7c2045c869005a 0xaa443441338526) (w 0x21e209fc02f10ae 0x6f601788571342 0xbc42b80c510f1 0xb0c1df898e818b)) (q (w 0x31414982330356 0x20b400e81f18116 0xb401788571422 0x22c16180628477) (w 0x8ec43c81ff00c7 0x4b461080108477 0x8ec3fd8a030a72 0x215c016882d1422))) (q (q (w 0x18a096c1f1005e 0x2cfc1364063889a 0x224c02882c30766 0x1fec0428a630326) (w 0x3140c2844d00c6 0x215c508882d0116 0x21e2031c02d005e 0x18c096802d0036)) (q (w 0x239417c8356818b 0x3140458361105a 0x22e0178857005a 0x18c04585750ff5) (w 0x4b4016802f10ae 0x215c0f58868805b 0x21e4416802d005e 0x22e080813a80c7)))))) (q (q (q (q (q (w 0xbc42b80190ff6 0x4b614b814c818b 0x31643c80c500c5 0xcf434685110571) (w 0xda0a6ca6111de 0x160c1e784d3067a 0xd6201bc293029a 0x142c344868f0152)) (q (w 0xf043ce803703f6 0xa4c1ea8913088e 0x2394434882d018a 0xbec0168e5f0ff6) (w 0x21a4416802f10ae 0x165c10d8584806f 0x1e7434688ef0b7e 0x133c38380a98526))) (q (q (w 0x21a401b84410782 0x314416802f10ae 0x5361b089d0806f 0x224c0a3819904b1) (w 0xb4017885701ba 0x3554242803081bb 0x36c110821f1302 0x110426780530152)) (q (w 0x5343fd80dd086a 0x8cc14981af0f3a 0xc641680c5006e 0xd8411b80fd1281) (w 0x2a648a87fa80a7 0x6bc119803100a6 0x215c41680c5006e 0xcca018c02d005e)))) (q (q (q (w 0xe746bb40378356 0x27ec606894d04b2 0x397c3fd844d1226 0x215c01685ef0dc6) (w 0x21a40de83d50d96 0x31609f802f0062 0x20b43ae88790512 0xbc42b802d0062)) (q (w 0x11341d980dc827f 0x21e4062813f0ff6 0xb4018882d0eba 0x8da06ec02f10ae) (w 0x244c22389a30766 0x1d7443c80c506c2 0x215c0168031105a 0x37405480c5805e))) (q (q (w 0xb40178857105a 0xb43ae88788153 0x376018802f10ae 0x25b462a85370a5d) (w 0x17bc51085850aa2 0x133c06e844d0d96 0x20b406287fb0882 0xbc42b802d0062)) (q (w 0x3143fd89150152 0xbc42b802d105a 0x1b3425e82828063 0x303c4eb89f70b02) (w 0x14ec44984fd13c6 0x215c018802d035a 0x121c51d40a9805e 0x1ba46b886e50afa))))) (q (q (q (q (w 0x6bc08081a10aa2 0x643fd853b00c6 0xc441688790152 0x26d40178857005a) (w 0x1562031c031005a 0x66409240a9833a 0xa0c12087370806 0x27dc4eb879d0d9a)) (q (w 0x13f45018c0f0dca 0x7fc018853b1126 0xbc42b802d105a 0x12641bb40c580c6) (w 0x3760ff84a1048e 0x374521839d0771 0x7fc1e080770f3a 0x18c0178857105a))) (q (q (w 0x7fc0dd4077818a 0x1dc4348361018b 0x215c0168c570ff6 0x280c0318031005e) (w 0xc429d802f10ae 0xc44da882d005a 0x3b4374402d805a 0x38425e831b124a)) (q (w 0x27dc2c086990d9a 0x13f46078c390dca 0xbe0d6853b0bde 0xc60d5827d0599) (w 0x18e1688261013d 0x1de08c80330b0d 0x376223808502ee 0x6ac0f681410f91)))) (q (q (q (w 0x4fe0d581ec81db 0xb820a6c1ab064d 0x1ea0bbc1fb03d2 0x165c576407b88f2) (w 0x36c11082cf11f2 0x7040e88585013e 0x46453184cf0882 0x141403b4193810a)) (q (w 0x5760ae809e80ef 0x1dc0e081d102c6 0x21c46e782d503ce 0xb410980850326) (w 0x1de08c80dd0fde 0x7040e888e300f5 0xcfc4408b270a96 0x388c04284df0326))) (q (q (w 0x37408c80771096 0x6461e817480ef 0x23e203dc6110426 0x744471847903ba) (w 0x2c9c220854b0382 0x388c26f833f1102 0x3b20b1c119010a 0x2140b3820d00e6)) (q (w 0x27a076c02d00f6 0x7040e88175857e 0x1ec3f5805f01da 0x1dc0b181e7005a) (w 0x1de0168e7701ba 0x1f9c00c81631039 0x3b603b882101ba 0x7f4076805d14d9))))))) (q (q (q (q (q (q (w 0x17c40e8117065a 0x1dc41087e70032 0xd4a03bc02d01ba 0x4b206ec1e9043e) (w 0x2dc1a940998132 0x2174242877b03d2 0x994045826704c6 0x144416740b78232)) (q (w 0x53a076c21f052e 0x15040c685870b46 0x173c06e88fd03de 0x376019813b0a0a) (w 0x2de08c8077016e 0x7ea00ac4850029 0xe7c1598d010866 0xf7c1ec819b073a))) (q (q (w 0x121403a412d9bd6 0x69425b803115de 0xf6a03ac1ab03f6 0x340409dc19b0742) (w 0x4b416d80750866 0x369c1e08a2b0356 0x1d63088c611bd6 0x22c096c41f1091)) (q (w 0x1dc08c802d00ea 0x14f41384075816e 0x111c6d380c68117 0x1d601680750c22) (w 0x52a05bc11901b9 0x5341c682170fba 0x3760d781ab0402 0x1da0a5cda71265)))) (q (q (q (w 0x166a03ac075016e 0x3642b48c0d18c2 0x366464808b1396 0x24ac04c8d4b0639) (w 0x69425b88250062 0x111c301860f03f6 0x31c40e40998356 0x266223809901b2)) (q (w 0x318440b82831bd9 0x1c84104821d181a 0x45c39640c78116 0x26440f80c7103a) (w 0xb403a80770232 0x45c06e8e4680ef 0x1f9c02f8019103a 0x46403a882100ee))) (q (q (w 0x45c1f5899680ef 0x208402e8c53103a 0xb403b864100ea 0xd4c03182b680bb) (w 0x18e01981e50356 0x5d203ace23065d 0x25aa03bc1e7074e 0x388c723409983ae)) (q (w 0x1e60d5807881b3 0x14a06ec3930175 0x1ab2029c233035e 0x58e0d5814f860e) (w 0xb3c0b780db12f5 0x2bba0bac4d3056a 0xad4167816f01b6 0x2620b7c3c109a6))))) (q (q (q (q (w 0x28ac0b740998066 0x97c1a3873f03b6 0xf041cb416f8526 0x1740b7818d8526) (w 0x2641a3416f805a 0x12141e740998526 0x2c5c07684de8327 0x174149819301b6)) (q (w 0x161c10f820e81db 0x2640c980ed0542 0x5bc3f381d9088e 0x972076c05d0526) (w 0xe4c14981d906c6 0x97c0ba834682df 0x5d63ce82930806 0x36c2df859712f5))) (q (q (w 0x260412982a1078a 0xa4c1e0879d02ea 0x3b41c9816f0fce 0x111c04c40ed80ba) (w 0x5be120805c8133 0x5d60b7818d00b9 0x60a0c9cc5d1039 0x7640c98363022e)) (q (w 0xa4c01681750fce 0x100a076c0ed00ba 0x5d614b873f0e6e 0x22220c1c1d90526) (w 0x1e741b94193843e 0xa842c3819306c2 0x76414984470306 0x9620c1c05d0482)))) (q (q (q (w 0x64e02e82930466 0x13744bd849f11f1 0x7bc0f485650a92 0xd0c11083890542) (w 0x8cc0c981c71302 0x17414981830fda 0xc3c3ad418381da 0x3f607e811304a2)) (q (w 0x1204cc09900b9 0x8dc07a82970cfe 0x21242238363069a 0xb404c889f00a6) (w 0x1602e818301da 0x1740028053103d 0x227c3f3400581da 0xa84673821680a7))) (q (q (w 0x101443282970133 0x339c12640f58526 0xd7473580f51302 0x6bc11980530fd6) (w 0xb400287e70fda 0x160c180ed00ba 0x1014201839306cd 0xb3c2cb8b0080a7)) (q (w 0x15240c6822111f2 0x36c39f80531302 0x3b60848293052e 0x8844c0879d00a5) (w 0xa4c0b780ed0542 0xe5a029c10900ba 0x5d2076c2930466 0x3b207ac2930466)))))) (q (q (q (q (q (w 0x14c07a89810442 0x14c01b805d000a 0x16002805d0526 0x134c15a82cf162d) (w 0xa5c14983470422 0xb3c3fa403781b6 0x26042a4822111f2 0x96406d82970526)) (q (w 0xde02e8293006e 0x5bc15082210105 0x1741498005006e 0x9040198098800b) (w 0x1402e802d0526 0x180430181328067 0x45c1378062806f 0x5bc1498c5d103a))) (q (q (w 0x2ea029c02d00ba 0xdc5424063822e 0x85a01bc29710ca 0x86401b82a112e2) (w 0x207c1198063103a 0x14320803300a6 0x1602e8293005a 0x39ba019c1c900ed)) (q (w 0xde30885cb081e 0x169c2d481fb0d59 0x6ac1838ea3006e 0x208401680c71096) (w 0xde00280610fde 0x221402b802b0fa9 0x284036800b0282 0x369c0f3813f00ee)))) (q (q (q (w 0xac424400b8c22 0x14e17c8c0311aa 0x235409d839f1c81 0x22c6018c0d12ce) (w 0x14ec09688cf1b9a 0x369c019800a80af 0x2e02980570c22 0x15c005807b0fd5)) (q (w 0x14ec071400b86ca 0xbfc4b380290c0e 0x23541908c37181e 0x84c62786390c7e) (w 0x51457740298c22 0xcc053837f076e 0xc3410081ab1c4a 0x19e40bc818880a7))) (q (q (w 0xf7c6018ce505b6 0x6b44678c0d1b9a 0x39dc02980578a76 0x14e002802d0052) (w 0x2c02980290fd5 0x2e01b8005005a 0x14e3288509036d 0x39403287350e95)) (q (w 0x55c3a680250906 0x1f6409b887f15aa 0x27c05088cf073a 0x2407b853b035a) (w 0x220415f80530186 0x14455838d0652 0x2618381ab062e 0x213409483b70851))))) (q (q (q (q (w 0x137c28984e30652 0x4a403a40259c46 0xb1c012820d11c6 0x220426f84e30a26) (w 0x39dc00440259c46 0x260058037005a 0xb400486110295 0x5043ec40538016)) (q (w 0x89c29481ab0402 0x15c7118881065a 0xc1400486111b4e 0x14016800b00a6) (w 0xedc58b4009806e 0x80418686af0066 0x2fbc2e3400b83ce 0x1ba437185310d2e))) (q (q (w 0xcc02d807680a7 0xc546de87b88067 0xce09f85130066 0xe8431f8cb10cf1) (w 0x1b3c36686df073e 0x23ac27e808d00a6 0x317401988250c1e 0xce40e881f06ca)) (q (w 0x79c005814506fd 0x314c0d58201061a 0x2074063881d0066 0x14004802d0fce) (w 0xb9c6f0400b806e 0xb040b98b17060e 0x20cc012c117004a 0x45c396881f000a)))) (q (q (q (w 0x27c050812a8067 0x6ac1b78dd701ee 0x1cb440f8307065a 0xcc29d8945022e) (w 0xdc00487e70016 0x85a004c005005a 0x29c35687dd021e 0xda40d783190402)) (q (w 0x15440d583070652 0x212c1628bed071a 0x14ec62b86110a02 0x24084800500c2) (w 0x224456b400b805a 0x17342e485390b56 0xce280878d1336 0x212403b80a10055))) (q (q (w 0xae00c8e7700be 0x132420c8cb90b49 0x10c02888fd109e 0x3ac1bf8121028a) (w 0xb8c1a88201014e 0x4240d58e2500ee 0xac0d7805f0032 0x6cc73b810906d6)) (q (w 0x3ac4fe402b8a02 0x1442468121046a 0xcb40fe85010366 0x311c33c403780be) (w 0x2d8460782db1072 0x18e431f83df07b6 0x14040d986110066 0xcb40d781fd006e)))))))) (q (q (q (q (q (q (w 0x39dc0158e2301b2 0x1402f802d0212 0x12015c0090016 0x24005802b053a) (w 0x45c01d83288017 0x6402f881d0057 0x24084800b1042 0x7ec1c24009800a)) (q (w 0xce36f88ea8017 0xde160817311f9 0x2122021c2290fd9 0x21aa029c7ed0032) (w 0x3f404f40578c82 0x8cc0d788f506f2 0xd1a02dc22106c2 0x207202ac25f00aa))) (q (q (w 0xb4673860318be 0x15602a81c280bb 0x1740028057031d 0x542031c009005a) (w 0xc420182b70316 0x7fc0d582410586 0xffc0c5888e8063 0xb0c0d382b70802)) (q (w 0x18c2032c1ab0482 0xdf41dc83a904f6 0xc420186a5039e 0x7fc12081ab0586) (w 0x101c0e7834680eb 0xec524407b87fe 0x18c00280570107 0xb4673802d00ba)))) (q (q (q (w 0x17635486d080af 0x542031c1ab034d 0x85c031408b837e 0x15c00481fb03fe) (w 0x33c05d883e80af 0x14e4077408d87aa 0x25c14683ee8133 0x904201409783f6)) (q (w 0x2ee05c81ff0f3a 0x1a9403140d98396 0x15c06c800880c7 0x1a940e7807681b7) (w 0x2e40ff8031001e 0x73c0ae400f8482 0xc612080b9037e 0xdf40a2827912f5))) (q (q (w 0x36c3f340e386fe 0x3b606380a281cb 0x3b4077c0c70fd5 0x3b60728009005a) (w 0x3bc00480570189 0x39601680e501da 0x16e02d805d0711 0x84c308808f051d)) (q (w 0xacc35282be80bb 0x7fc3ce83c105b2 0x3b639b82410356 0x241b080db025a) (w 0x36e072802d00ae 0x73c238806b0419 0x38c0a082ef00da 0x4fc186898f00ee))))) (q (q (q (q (w 0x31c11980b90356 0x2406d87eb06ce 0x1ea035c02d00ae 0x1ee05c81ff0f3a) (w 0x1faa063c2131896 0x39403580c7018a 0x15c0048005005a 0x1e74084800e80d7)) (q (w 0x73c04f8221029a 0x3e0ff80bb037e 0x2ee177830d00ed 0x8cc05c81ff0805) (w 0xc605d80310176 0x2205dc15b06f5 0x3e0358057001e 0x1ac0078c570009))) (q (q (w 0x2122063c81d018b 0x6ac0ff80710666 0x3c0638bed0aa2 0x1ac08480c50c46) (w 0x3e02b8009000a 0x152021c6b50085 0xe4c1b1805583fe 0xffc32b834880d7)) (q (w 0x1e7400580dd0772 0x6ac1c983d503fe 0x15c007806b0482 0x240c6f1400b8012) (w 0x1e7412083fe80d7 0x42401d839303fe 0x2402b800f000a 0x15c03840c58016)))) (q (q (q (w 0x2c00280c50012 0x314457883e818b 0x15c007839307aa 0x79415b400f8012) (w 0x15440ff81ab0482 0x3c28081a911d2 0x1600280090016 0x100c1bf813d10c9)) (q (w 0x2e4b680048013 0x2ca007c02d0c82 0x1360d8804d0982 0x101c1ff81cf0fed) (w 0x45c396881e80af 0x1a0c4f840b38fce 0x9cc1bd40c58d72 0xbdc27840c7813e))) (q (q (w 0x27ec00240db9436 0x142fa802c81bb 0x39613982d281c7 0x14a2077c2990009) (w 0x59c106814100e6 0x3de17e828281eb 0x1cfa07ec53101b9 0x372087c0b902d2)) (q (w 0x5cc4bd4113941a 0x47c1fe41298582 0x5144bd411f8172 0x9cc1bd871d0257) (w 0x6fc0e783e9013e 0x12dc02b8129023e 0x2e418b83670f3a 0x5043f84057801e)))))) (q (q (q (q (w 0x2764163816b1156 0x1fac44080fd09c6 0x3c05c811300ae 0xedc095816680af) (w 0x3c085412b8252 0x1b7438e897a8217 0x1cfc04f864b04e6 0x1abc09581bf039e)) (q (w 0x4ae00780b90766 0x20fa02bc0570216 0x2e41ea802d00ba 0x8c078405d801e) (w 0x23c13480c3085a 0x2be40fe87f1122e 0x1fac4558e8d1102 0x3c05c805d047e))) (q (q (w 0x15c01686030d6e 0x1f9c00281130fda 0x72c17440238226 0x8c0958023001e) (w 0x9cc05d82a68047 0x73c39f87f7013e 0x217a02bc0b9037e 0x1cc0a083671102)) (q (w 0x2e41068167023e 0x924006885e80bb 0xdec1698141028a 0x165c2df85eb04e6) (w 0x73c02b809f0fee 0x2e43ce805d037e 0x8c084800f01fa 0x373431f810c801b)))) (q (w 0x3bc365800f1506 0x20fa02ec02d000a 0x3c05c83d501c6 0x9e0138122811f) (w 0x140d885730189 0x9f81de 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1867902),(3,1153027619828269100),(4,633900865099139614818897756188),(5,1867884),(6,1026926830127202332),(7,1867821),(8,217710416633932),(9,98967120666669),(10,128657692762208),(11,128657491853475),(12,4362510361),(13,69825498456109),(14,38084742278974234513711140),(15,9224480053219892379774),(17,125357277806616),(18,8412530533259702239260),(19,3246793607752957624325),(20,454916892235472920),(21,815249399290273832),(22,1867876),(23,3689785704042302185501),(24,869295341852524572),(25,4021845124963602341941),(26,819684822552559661),(27,128657692753948),(28,1062975419094163500),(29,833265447067197480),(30,172883715516359266756610850687185005682729),(31,15638241382),(32,13423403111),(33,10201522200),(38,3578997139462407987212),(39,31435871668058053327265809),(41,819754098429009974),(42,869298094524801150),(43,1062955625736405020),(44,3837170494450901999641),(45,633883637795502617562679591015),(46,68912166207202940403466244),(47,12013019161),(48,105559626350620),(49,1153052359444029566),(50,9445840957362844712988),(52,869294787264938012),(53,846777897162473512),(54,79724055724060),(55,100066766635111),(56,58335319812791835864408089),(57,77524495597596),(58,869291493561835548),(59,801719906965225500),(60,1153056759436812414),(61,869295891608338460),(62,9445795942807652130918),(63,95668316930076),(64,240188780625039931406190739486),(65,815235101947658268),(66,14831845404),(67,1108009767845421203),(68,2576168112700238533472990693408784),(69,106114550341660),(70,9445602259981631406108),(71,1026926830126800924),(73,15369183365),(74,15369789542),(75,1058473466921992294),(76,17614380554937393557031003510578331673),(77,75566645439072129009500327),(78,100617461989529),(79,14463274225634310889497),(81,869296443176157224),(82,105559961894965),(83,1058449278807031852),(84,105785658232688024291123229),(85,864791196093284397),(86,106115154485276),(87,436900847076179985),(89,99509426520088),(90,118759538024544),(91,864774699795349533),(92,106115556016156),(94,105563317854232),(95,77380034168492422027870305),(96,125905088069676),(99,7010609511611329806380),(100,219908366032917),(101,218259098591255),(103,106115557138460),(104,4827797863492864970439756063481953),(106,9445858971761287086191),(108,869278849178107932),(109,9076793498543292670049),(110,1867868),(114,8781505959783715618860),(115,436898645435326489),(118,58337386221965893806948393),(119,1867872),(122,66497856784247430165397532),(123,32039854976023653010087957),(124,6789226075723727528062),(125,7969894260933339013252),(127,819708464468508725),(130,13422501913),(131,137454121533542),(135,66498041377798303212994588),(136,2393581855890937704761086489886744),(138,1967594299905833852116760302698521),(139,12685058088),(140,17248010336),(141,129207985283116),(146,436897547534540832),(147,12349513756),(148,1053963819040342040),(151,786460),(152,7969894260933339037828),(153,8560158541694794252384),(154,66497856775236931906011164),(159,89618653741084),(160,10403078172),(161,135255098613907),(162,14698111004),(163,328785314934104084),(164,3837386676579804274711),(167,137455464104117),(169,129207985668198),(170,12953575441),(172,7969894260935352328339),(175,864744459064385564),(176,609136625475571452980371439688),(177,135255098302590),(178,135255098613943),(179,990895282853199900),(182,69827176546398),(184,436884901674197033),(185,14832853020),(187,1153050705679663200),(189,463901001746030616),(191,1576329145188302871),(194,106113677393948),(195,106115154485344),(202,589330189420595642534363709536),(203,572010482681241625),(207,8449473576403432996892),(208,135254830030998),(210,9445858986051112845408),(213,2056318),(215,16577388670),(218,125906229436460),(220,1153043565162791008),(221,1153027619828211756),(223,106113677910044),(226,586850077621892257284490625052),(230,105561639886912),(231,106113677795356),(233,31435650271093774254186537),(234,110621361551683333334122537),(239,869298644079075425),(240,98968060067892),(241,72242025630137904681238624),(242,2023550),(243,12683935772),(244,16846250110),(246,137449892577308),(247,16846119038),(249,125905088233574),(250,16846201048),(252,21103644626026188149723283420910788624),(253,16576921702),(255,17248559230),(258,436879403981840409),(259,108863932399640),(266,3837377653436489867269),(267,16040050790),(271,16040943742),(272,16040452222),(273,125905155678252),(277,125905155432492),(279,810738653508698157),(280,1108014716318695526),(281,106115691372670),(284,119990389093255471486795829),(288,12953575550),(289,986392784616701980),(290,14967070846),(291,9445804932963335544934),(293,100616522457190),(295,105014568960126),(298,119687567288489461315674144),(299,10846928735012479344649),(301,127558718603469),(305,13288587360),(306,14698094688),(307,1802393),(314,11476951084),(315,9224444023324233981996),(319,15906676780),(320,454892702778204165),(322,981895228209021025),(323,36876074749801035976720409),(326,131407411134566),(332,1040480),(333,61026586763311),(334,53330676260889),(338,8707709976289287110700),(341,8707709976288884260908),(348,9445859000902036996222),(349,1004422574275289185),(350,141300130111585),(351,846774598225608748),(352,14832738332),(353,12953559068),(364,633883637795520631413245608110),(369,619044375369822484276875460636),(375,106114751537196),(376,9261337509270549151846),(377,360328107062009881),(405,14698610716),(410,9076870068534930620518),(411,8634058123377103904813),(412,1126025813206409318),(421,10268696672),(423,257520848017082000808675057681),(438,1071984269495500896),(440,3837377671029682757637),(443,8560208090637752320102),(448,9076843043636752203878),(449,75566940582470407314251820),(453,172881056735826857323342861458037457362969),(454,12685058092),(455,21103969179243074370800930443997315144),(458,633899657833716126804830306406),(460,1067472970534256684),(461,109959619338336),(466,69217681637475212269338648),(467,801728153302433820),(472,4648863263041232551952),(474,9224241334948629471376),(475,923341288441741340),(476,140753461821566),(489,125907840032812),(491,1253498),(499,77682191642742457229213740),(502,3800358072196287201305),(503,9076870068534930358374),(516,108312768168068),(517,109412279795844),(520,554003234286264358),(528,125906699329699),(534,21878079559),(535,21878325319),(537,60480052191273),(539,743151115872550929),(541,4021858630813608386630),(547,14563876960),(548,137454322901155),(550,17248559200),(555,15369732229),(560,4538389963632011264004),(564,16624427273292065200537604),(565,3800475185030400983044),(566,222658218901580),(567,1253503),(573,120407396073604),(574,129203489095812),(576,3837125451857222901777),(582,328785315336847385),(599,141302211256416),(602,15369732297),(604,1108009768114151602),(620,262470491963675831953965334537),(630,2361403943108284235792),(633,16577388646),(639,7121262902772064682012),(642,1777760),(648,122610379268192),(658,995415926924345522),(698,572010482547138585),(709,2023526),(713,4353900032388126728239),(716,869295345543512104),(717,217710416576588),(722,14899814502),(726,15369576544),(729,15369412652),(731,137455464128675),(732,16040943718),(747,69825834000439),(761,125907571605606),(764,13422633063),(779,1071984266945257574),(783,216061149134924),(785,98966247776308),(786,200663959322640),(791,220459195646028),(792,131403116462125),(816,129757741351014),(820,213862125879372),(824,125906228920364),(828,3911115109377417396240),(855,1058450378654670892),(862,110513200767078),(865,11879563308),(866,125907571097644),(899,30240126902313),(907,118479416344720865891827728),(908,216056316706820),(909,218255339962372),(916,4685927911613991731216),(923,12953559084),(927,106114751643692),(928,16322417161304543179481092),(932,3252501),(936,3252503),(947,3350823),(957,128657491853511),(960,3252549),(963,3252551),(968,31435318265738591692202009),(969,32040113293503725050454061),(974,12953460780),(981,900808995714924616),(988,89070240825384),(995,1062977070777794662),(996,810737003167514676),(997,828762947690086502),(998,864780198695960640),(999,74357498213472275128426598),(1012,6510190637),(1016,729666712316706840),(1019,12953575568),(1020,38387305887873854989656080),(1033,262470491963567748312358780944),(1035,3911115109376611991556),(1037,129208186880102),(1045,1031427680909017132),(1047,38387896309796549945917471),(1049,53330676473901),(1052,3911115112128210075664),(1053,8449455552659478118444),(1055,846776789799190556),(1068,247727119315181573),(1071,120957151887492),(1077,7248551965),(1079,14765416580),(1081,129757741859017),(1085,100067437764770),(1091,1067479020399124524),(1100,3911115109379162546180),(1111,106115154485292),(1127,53330676531229),(1128,108314177724548),(1139,1044961022799724708),(1140,436900846807285789),(1142,1062975421308510252),(1153,103366442524819),(1155,135255702257766),(1156,1153027620096901273),(1163,56631627382820),(1164,108312969625746),(1166,869294787197820956),(1169,8707709976289622655020),(1170,3579073703406194540548),(1171,16846201052),(1172,34088551882790),(1192,972878136839708804),(1198,1062977070777671843),(1203,753715),(1206,1040492),(1213,1053962173263577112),(1214,129208187396292),(1216,106114550341728),(1217,9076843043634604195911),(1219,16846201029),(1221,1031424932129742981),(1223,1126006022332670106),(1232,69823350890549),(1234,90713266470932),(1237,1837535724955205722),(1242,8523620381),(1247,35737148137504),(1259,3557105699),(1265,8188076061),(1269,106115490029721),(1272,69826907979838),(1274,3579064702804546625565),(1275,6174449684),(1277,1040476),(1281,50581092016169),(1296,1810559),(1300,11073413173),(1309,26576117836),(1312,1062977070777532518),(1313,463904850171043881),(1336,100067236438181),(1345,8523710556),(1346,486445941139087396),(1350,54172004148844080555065174966730555426),(1362,218256615301124),(1365,135255702675634),(1367,109961364119641),(1375,105009870544921),(1387,97926238358055094761816089),(1393,35738289020969),(1397,4095654622002202001424),(1399,1053962173263806516),(1403,38387305919409498479771664),(1419,128657491853352),(1427,864794494696194200),(1444,3837377657284981891077),(1448,3837170491702391414819),(1460,688321260203095446328816320520),(1463,69823350825001),(1488,572024229194113079),(1493,15369699529),(1501,38387305919409498479984711),(1508,69825498456095),(1514,3578997142212260896793),(1517,828762947623002258),(1526,436900846807261209),(1527,1802309),(1537,53330676359185),(1542,745501),(1543,794715),(1552,876589),(1564,3557007379),(1579,53329870954521),(1581,13289054361),(1584,876645),(1585,454892702174224403),(1591,869298094323474579),(1598,1876169),(1604,137455464104119),(1611,436897547735506969),(1619,1031423831544315944),(1625,122059079737491),(1630,3837377684774920298501),(1640,680091924392255496),(1641,15369576601),(1646,463901001746030614),(1655,103366442524835),(1663,128658230165701),(1667,572024230804963375),(1673,1941631),(1683,135254830006295),(1684,531454995149824019),(1687,15369699461),(1691,571992890495311913),(1708,314473646569893875051563532364),(1710,12953510041),(1719,436884901003075613),(1720,218256615219229),(1723,69826908110910),(1724,436900846807425041),(1766,7181475932),(1767,328789163828871193),(1774,3800358068347996520473),(1781,35736879603729),(1791,138004079018200),(1794,6612335433154843671790072994504712),(1809,103915995889692),(1826,9224480051020600803506),(1843,396351403905458184),(1845,9076667383459068944550),(1862,815241702708314136),(1888,1108004268877750419)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471050 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ee06580c90239 0x52448b80210241 0x3bc280842d15ae 0x245a010c02d0c06) (w 0x842098047004e 0x1a7c18083030e36 0x1e043c3809f0176 0x1ac4317859b0c3e)) (q (w 0x16a400286cb0a02 0x3bc29c8533005a 0x9e630802c8043 0x34013802101b9) (w 0x3604780690046 0x3400785991039 0x20942a885a48043 0x18e40198d59008f))) (q (q (w 0x1436586b1005a 0x1a607785390a66 0x23e002802112da 0x3bc0028047071d) (w 0x27e1b88280808f 0xa9403982750f71 0xbfc4d240bb8556 0x17406180d70176)) (q (w 0x1e74023860f013e 0x1b846e686370c7e 0x3c05c83d5011e 0x1b2c28086b1005a) (w 0x1407780230042 0xcc11c859a808f 0x14365802d0c72 0xce07785390a66)))) (q (q (q (w 0x1430186cb0dc6 0x32f4546408f805a 0x2ea001c5a90006 0x30c06b831f03fa) (w 0x1e1c001805d154a 0x2e44d5859b0ece 0x18dc6e6800f0f3a 0xf5404786e10c7e)) (q (w 0x8c35886030d96 0x222001c02d000a 0x20bc0018553015e 0xf540108047011e) (w 0x1404358800d0662 0x14365802301de 0x40228b688007 0x862d2884e8003))) (q (q (w 0x15442b8842f05e6 0x166c3c38d5901de 0x14cc00286b10d96 0xb463080ef0a72) (w 0x1e1c7028114808f 0x842cd80510716 0x140400785510aa6 0x1401680ef0c22)) (q (w 0x341c0578aea8043 0x20bc31f802102da 0x140402386e11b9a 0x1ac401680ef0d96) (w 0x95c6684021800a 0x179c0d08917047a 0x14045dd884f082a 0xb42d486b10c22))))) (q (q (q (q (w 0x11e00280ef0aa2 0x1440a387410241 0x1df43b28001008e 0x18bc334846d0ea6) (w 0x1407785550a02 0xcc407785730d8e 0x2d2473380808003 0x1844280800f008a)) (q (w 0x1f22022c02d01de 0xaac152807304ea 0x205c2e380c30c6e 0x3c48b81fd0406) (w 0x14cc01685a90c22 0x132023c0ef0a72 0x14473386791af2 0x11403380471132))) (q (q (w 0x1cc400089f11a0e 0x14cc29c80270cd2 0x843ce86cb0172 0x140400286b107aa) (w 0x3c457802301de 0xcc542400181ba 0x8601686110426 0x19e45a482af0429)) (q (w 0xd3c02e863f0112 0x843708dcd105e 0x1844000821318c6 0x3419883d50006) (w 0x3bc28086b1005a 0x600286cb0046 0xe00780251039 0x3ba006c03313f5)))) (q (q (q (w 0x1aa000c00100c2 0x3c40e8e230076 0x1ca2001c00301de 0x3bc5b78c031792) (w 0x40018005005a 0x1403489fa8007 0xb407780190052 0x160068004801f)) (q (w 0x40028603001d 0x6005802d0006 0x4077853b01b9 0x5643e58bda8003) (w 0xd8428486bd0202 0x162e080008007 0x414281730969 0x4338881c8017))) (q (q (w 0x424041881c801b 0x26040dc400f825e 0x18dc6ac807d0aa2 0x14f429b896d1842) (w 0x26d422686e50a62 0x3401f86cb0d62 0x12ec64b400d8002 0x91c099868f020a)) (q (w 0x85c0ff837705ea 0xfc12d800f001a 0x41a006c001012a 0x404a85051bfe) (w 0x41c22b81e0801f 0x54c57781730dba 0x404a803f04b6 0x29c412288e68043)))))) (q (q (q (q (q (w 0xbc41f782b90122 0x7ec10b81ff06ee 0x404a803f04b6 0x1e740f186888047) (w 0x4226803f04fe 0x8c4da8298804b 0x19c400040218042 0x2541838160804f)) (q (w 0xa6000858b007e 0x1dec21f817317dd 0x8d440d83810856 0xa430a8051050e) (w 0x25412d85010b16 0x2c0138001007e 0x16cc000400b8d96 0x2e00580228053))) (q (q (w 0x58a016c1ab0d59 0x2c097403383f6 0x2544da80328017 0x25401982990002) (w 0x34010800b0002 0x212c2eb88488017 0x340fd802c801b 0x404a884b00be)) (q (w 0x860cf8000801b 0x1b942988307001d 0x1b2c1b48127136a 0x3e005800d0212) (w 0xb60848369024d 0x2544f186c9029d 0x4640bb40338002 0xfc12d8217032a)))) (q (q (q (w 0x40fd8033012a 0x2c006800f005a 0x96c17881068017 0x404a803f042e) (w 0x7840fa8106801b 0x404a85091a5e 0xb66698000801f 0xce0f781e915dd)) (q (w 0x30412d80d107dd 0x25401f827f042e 0x1faa022c00103f6 0x249a007c00b001e) (w 0xc1c35689070252 0x404a858b136a 0x3a340a083a4808f 0x61421081670002))) (q (q (w 0x13600080cf010a 0x2d4413680c309b1 0x257401e81fd1232 0x25401f8a410ba6) (w 0x303431b86430002 0x185402686e31842 0x11c2d687f30fce 0x436587ed0086)) (q (w 0x10e0ef89ea807b 0xf2023c50901f5 0x3c00580270086 0x2c013803d0696) (w 0x32013c023001e 0x3a01ec0bd060e 0x2082021c0010ce2 0x34dc0e6404d8036))))) (q (q (q (q (w 0x6c42e404d809a 0x21ec1b6404d809a 0x137c00a881b0b72 0x25401f88e7044a) (w 0x1340008265088e 0x2c013803d0086 0x24c2054015801e 0x3419a830b0612)) (q (w 0x7ec04a803f042e 0x9c01e80150002 0x260a005c00b001e 0x103c246843f046a) (w 0x1f1c0fe80510c2a 0x1b1413f80c1109e 0xfc31187eb012a 0x59419b400f8002))) (q (q (w 0x13cc20e85f312fa 0x401f809504b6 0x206c0b28aee802b 0x213c30a8287046a) (w 0x13cc365800f002a 0x25412d87eb103a 0xe52007c001007e 0x3c10b81ff0466)) (q (w 0x13cc04a803f04b6 0x5600580030002 0xfc12d8033020d 0x17c0078001012a) (w 0xaea007c84b0fd6 0x11bc00740278322 0x23b44688106807b 0x96c13f87c70066)))) (q (q (q (w 0xf40008095007e 0xcda01ec00b002a 0x18dc330816502a6 0x25401f825b12da) (w 0x41a021c00109e6 0x14246978131068a 0xcc1f7802d0202 0x25401f825b042e)) (q (w 0xf4021800109e6 0x3e0058015001e 0x200ac41d0001 0x16d4000403384fe) (w 0x10e2ed8000807b 0x2026c5d90001 0x174c000405d8baa 0x1a6213800080cf))) (q (q (w 0x1912035c4230001 0x18740004073800a 0x206112800080fb 0x2041c22d0001) (w 0x33fc000408987a6 0x2466978000811f 0x2049c83b0001 0x2aac000409f994e)) (q (w 0x2ee4438000815f 0x2061c9870001 0x198400040c5924e 0xfe01f80008193) (w 0x2065c6c50001 0x21cc0004095812a 0x3764c5800081a3 0x2071c97d0001))))))) (q (q (q (q (q (q (w 0x239c00040ef82a6 0x3ee2db800081e3 0x207ecbab0001 0x23b400041058446) (w 0x4360da80008217 0x2089c82b0001 0x31f400041158456 0x47e2108000823b)) (q (w 0x2060c0c10001 0x8c400040398072 0x49e0f180008247 0x2094c4490001) (w 0x46c000412b8b5a 0x4b612d80008237 0xba097c1f30001 0xe0c0004005800a))) (q (q (w 0x619c8000805f 0x19a098ca210189 0x4c400041338186 0x2c0078305001a) (w 0xc8460680f68003 0x3636e80fa8017 0x3e4b686370191 0x26d427f40c99452)) (q (w 0xd207bc3d5004a 0x2c18d4035923a 0xd44b686430c7a 0x32407b800f03fa) (w 0x64052400b8002 0xf5c000800b017a 0x8143f3400b8d96 0x26c04b400f8e0e)))) (q (q (q (w 0x19c04781e9051a 0x2543e7840b0176 0xd608a810503f6 0x8a04bcc0f01cd) (w 0x1c1c3f3409b8016 0x30404d80a50032 0x8c42e409b8002 0xc5c04d802380a6)) (q (w 0x69204dc00b0002 0x85c08c803505e2 0xd604a803f025a 0x2c04d8a290045) (w 0x1e42011c001062e 0xd4060409b8c2a 0x41c01f8132806b 0x23a05dc095061a))) (q (q (w 0x16e448c80c9810e 0x30405f8067020a 0x13cc04a803f025a 0x21e043847a817f) (w 0x138a05dc0bb0045 0xcc05d40e780d2 0x32cc01380d28177 0x9e18880870206)) (q (w 0x21e077833701e1 0x2ee00085750175 0xfc09680ef12f5 0x13cc04a80bb02ca) (w 0x2ee00083170046 0x6405d80250149 0x4c48c40ef8002 0x49c09780670c2e))))) (q (q (q (q (w 0x4e18b8095007e 0x19a07bcd130d96 0x32627980950192 0x3bc00c80f70149) (w 0x29605d80010046 0x4a012c0250179 0x1b2c01286e30c6e 0x8c05d80a5017a)) (q (w 0x25464440138002 0x4c0d5802309e6 0x76105801c8027 0xe00580030025) (w 0xaf401980cb017d 0x1a42001c0030016 0x1b0c13384af0a22 0xcc08080b509ea))) (q (q (w 0x4c22384f3007e 0x4a001c00b0006 0x92c09140238a12 0x12e4078877b045e) (w 0x40427a809112a2 0x4b4279801318b6 0xc5c011803f012a 0x4b404340138002)) (q (w 0xa011c095007e 0x112001c00b0026 0x11ea005c0030196 0x960a1800d0122) (w 0x2e001800b0069 0x9412784e7003d 0xcd41f78023001a 0x7ec04a8217007e)))) (q (q (q (w 0xc00083170356 0x32420540018016 0xcd4178810b005e 0x4b401980c10c2e) (w 0x7ec04a8217007e 0x400980010006 0xe4da80b88003 0x73c0df87f7018d)) (q (w 0xcba005c145038a 0x45c6378013813e 0xbbc3fb810e803f 0x1b41f381348047) (w 0x1cdc01183fd0fee 0xb0c1214007800e 0x3e2011c30d0766 0x3912012c35f060a))) (q (q (w 0xbe35386ab007a 0xe64577803d01a1 0x5427182c102e6 0x2c5c1d986ae806b) (w 0x29c0d58e44807b 0x118201fc1af061a 0x1b943f380d701be 0x11650189f70dd2)) (q (w 0x9ac12a8659075d 0x1c6c02581b10eea 0xa6c0be84690e32 0x10cc5218cdd1a52) (w 0x182c42c8059047e 0x392025c0010d66 0x6fc04587f70e7e 0x7dc2924059839e)))))) (q (q (q (q (q (w 0x1fdc1cc800b00de 0xb0c0e7805700b2 0xfd4004400b8002 0x7fc12081ab0013) (w 0x7fc031805980ea 0x19a02ac2c300aa 0x1aac189805d1232 0x88433b82f5076a)) (q (w 0x15403a81ab00b2 0x33c4f540598586 0xdf431883b880bb 0xc1c1c381ab0482) (w 0x19e066846a80c7 0x2c276815507f9 0x196c1438ddd0f3a 0x8fc0cb82c30cae))) (q (q (w 0x213c3f586cb0866 0x17e41ea881d1092 0x2bda005c001023a 0x196c32c85e10876) (w 0x27c40508a83104a 0x14c45218d771252 0xff4003839d0fee 0x4742fc86b700ae)) (q (w 0x47455780330002 0xf5441f800f0f3a 0x26d41b3800b0586 0xedc577400788de) (w 0xecc357802300ae 0x14ac069400b8172 0x9c0818cb3005e 0x138c42f806b11a2)))) (q (q (q (w 0x4363804101ce 0x46c013847c801f 0xb040b98aef005e 0x43638041001e) (w 0x4843638d268047 0x1045f681a90aa2 0x2a02bc001023a 0x1fac31180570066)) (q (w 0x17842b8816c8017 0x4028809b0886 0xa1c4fd853117de 0x17e436580510016) (w 0x213c3f58623103a 0xf2005c001023a 0xe400782c102e6 0x3a001c11d0006))) (q (q (w 0xcc01c403d823a 0x20bc11e84ec8073 0x1b2c1a7848d1b9e 0x1343d587f103fa) (w 0xbc26d810b004e 0x14c4160817301b6 0xf543638039007a 0x47455780330082)) (q (w 0xcc00180010d6e 0x4003811d0bf2 0x3140944003936a 0x3e003811d001e) (w 0xc00785310089 0x1c6ae80070016 0x218403888248007 0x1ea003c11d0fe6))))) (q (q (q (q (w 0x2072005c00306ce 0x3e3f5884900e2 0x1fb2013cc570fcd 0x3c0138bd501da) (w 0x1e00180070016 0x1e2005c0030062 0x1fac0ff8bed0aa2 0x120c295803e801f)) (q (w 0x28ec39b898f00f2 0x14ec3728d710d92 0x6bc00781ff004e 0x2c0018aaf000e) (w 0x7940324007823a 0x2e00181ff06ce 0x2492017c1e5001d 0x303c61c89f701c2))) (q (q (w 0x2c01780318a76 0x1c08e8aaf0006 0xc3400480648017 0x8cc0d580750586) (w 0x2c00381ff035e 0x280c01340098006 0x6bc004800f0a76 0x47455780070016)) (q (w 0x19ec02c40078006 0x15403a82c31212 0x6ea004c0d903fe 0x7fc42480ed0146) (w 0x1ed40ea881c8017 0x1ba44b386430c3e 0x14ec0058c0f1842 0x2e00080091092)))) (q (q (q (w 0x90439b892305b1 0x14ec4b3831b03fa 0x7fc019879d0006 0xc003800b0012) (w 0xc004800b0062 0x7fc02d4009800e 0x24000823306c2 0x2092001c003000e)) (q (w 0xc14c4007823a 0x2e08e839a8013 0xe00180090002 0x14cc04c40098052) (w 0x19640cb800913f6 0x47441285f90866 0x20c3d5400f8002 0xd8c6378cef065e))) (q (q (w 0x474067800f0fe6 0x47443089b50006 0x33c4818012801f 0xc01d89b50006) (w 0xc1b1801e8027 0x10dc74640138026 0x14e430f82870e2e 0x27ec32d86590a66)) (q (w 0x3c30686cb0866 0xf5441f8009047e 0x40098003019e 0x278c001805d136a) (w 0x18a004c2990d96 0x7fc1c38029023e 0x2b4004c0090006 0x3e36589e30006)))))))) (q (q (q (q (q (q (w 0x278c36480d50821 0x4740ff808d0bf2 0x8cc73582350662 0xc004800f035e) (w 0x61c004400f8002 0x21c2001c00f0006 0x26001884f0032 0x10cc027865903f1)) (q (w 0x14c5d0881d024a 0x140436580190366 0x405e80090bf2 0x12c425400f8006) (w 0xc280885d1042 0x4c08e800e8027 0x3e14c8003017a 0x6c00180971095))) (q (q (w 0x212c62b80608027 0x3400b401f8006 0x1b1c05780230112 0x6414e805f006a) (w 0x3c05e8013003e 0x2c9a006c2990006 0x732007c10d071a 0x6c01040138006)) (q (w 0x2f40068013053a 0x2a006c2990006 0x4001800d00c2 0x1fbc007801e8027) (w 0x4c00680b70006 0xc030400f8006 0x10c0fe84808027 0x10d403e80151072)))) (q (q (q (w 0x1440bf8120802f 0x187c3d2801710e2 0x1b3431b864317da 0x278c60785810dd2) (w 0x182c0d485010a76 0x4c00180011042 0xc006800f0fde 0x3e000800d0016)) (q (w 0x54071803709c5 0x1b4049401380fa 0x79c03b83a703fa 0x440e884907da) (w 0x6bc55f8354802b 0x14409080eb002a 0x20741b580130012 0x6402f85010366))) (q (q (w 0x26001800f001a 0xb8a009c1110001 0x14c00081af0356 0xdac30589d70026) (w 0x3400487eb0fce 0xc00086b3001e 0x1a443782be8013 0x79c07a84e300fe)) (q (w 0x340048085027e 0x1408e87f28013 0x24007829d0fd6 0x1400680b6800b) (w 0x2072002c0030012 0x3c00c81b3137e 0x743f34009800a 0x3c00680090fd6))))) (q (q (q (q (w 0x340054005800a 0x1600080050013 0x388c089805f1d19 0x2e002800f021a) (w 0x6cc00589bf0055 0x56002800f00be 0x1a6c07980e900cd 0x164c02481390d3a)) (q (w 0x110c3a487510eb2 0x15dc008862f0cf2 0x68c00283170a72 0xec2008c001001e) (w 0x5e00086970b26 0x1b942988bef0021 0x5c457181a3002e 0x30843f389bf1806))) (q (q (w 0x2abc3f98c0f0c12 0x3c359800d023a 0x2e00080150016 0x36005829d001d) (w 0x1f9a002c0290009 0x2c00281ad137e 0x4004800d001e 0x2082004c109000b)) (q (w 0x316c40f400b8006 0xb4020881d1342 0x360058001000a 0x23c10f81e904ed) (w 0x3b0419584e10812 0xcc0f285090122 0x4002802d0082 0x121c409400d801a)))) (q (q (q (w 0x1b3405882b110d6 0x278c46783df0b02 0x3429d81ad181e 0x81c40f400d8016) (w 0x303c61087e90f26 0x24000802d0082 0x36005800d000a 0x1e00684fd000d)) (q (w 0x12f409280a90af1 0x35c46078a3b0f4e 0x21c429d89b513c6 0x36001815f1096) (w 0x1acc0098c5b10c1 0x2400280410c16 0x213c4eb89f50002 0x3e002802d001a))) (q (q (w 0x30c0f680470811 0x14241b284e10122 0x14016804118b6 0x12008c0010006) (w 0x1894039401388de 0x1a5c36685930302 0x37ac43588e9024a 0x440d689e307b6)) (q (w 0x182c016800d001e 0x1400086b3000e 0x1462d80aa801b 0xb740e9400f8006) (w 0xb40308041001e 0x1400180010c16 0x14ec501884a801f 0x1c006800f1ade)))))) (q (q (q (w 0x5ec07f400d8006 0x13f4020884f18b6 0x3f400280010012 0x1e00684fb000e) (w 0x2c05988330051 0x2004c009000e 0x2043e6400b83aa 0x217406e809d004a)) (q (w 0x190c23687bd0016 0x308460789b512ce 0x57c29d80290dd2 0x2400380050006) (w 0x1fe400b83d68007 0x1fa45718171000a 0x68c6078c211806 0x182c3598029137e))) (q (w 0x1c00480030002 0x10400982628007 0x80030256 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h106 h107 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471050 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3960 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,Z866,Z1655,Z2647⟩,⟨⟨(R u7 Z305 7),Z4083,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120)⟩,⟨(R u107 Z529 107),(R u57 Z1250 57),(R u60 Z2242 60),Z3259⟩,⟨(R u7 Z725 7),(R u93 Z1497 93),(R (R Z2461 u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,Z895,Z1754,Z2700⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,Z1121,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨(R (R Z571 u28 28) u140 140),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3324⟩,⟨Z765,Z1559,Z2485,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4010,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R Z1843 u164 164),(R u62 Z2771 62)⟩,⟨Z386,(R u71 Z1161 71),Z2029,(R u121 Z3038 121)⟩,⟨(R u93 Z631 93),(R (R Z1365 u28 28) u155 155),(R u106 Z2356 106),Z3388⟩,⟨Z788,Z1588,Z2541,Z3854⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4038,(R Z192 u84 84),(R Z192 u84 84)⟩,Z982,Z1869,(R u120 Z2833 120)⟩,⟨Z457,Z1196,(R (R u106 (R (R Z2167 u74 74) u105 105) 106) u122 122),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z694,Z1426,(R u107 Z2414 107),Z3500⟩,⟨Z809,Z1637,Z2613,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,Z873,(R u101 (R u65 Z1692 65) 101),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z316 7),Z4094,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1092,(R u37 Z1909 37),(R u120 Z2907 120)⟩,⟨Z546,(R u121 Z1270 121),(R u107 (R u106 Z2253 106) 107),Z3263⟩,⟨(R u71 Z739 71),(R u93 Z1528 93),Z2466,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3989 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,Z1761,(R u101 Z2729 101)⟩,⟨⟨(R u7 Z340 7),Z4147,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1127,Z1958,(R u121 Z2941 121)⟩,⟨Z591,(R (R Z1337 u74 74) u122 122),(R u101 Z2316 101),Z3351⟩,⟨Z771,Z1571,(R u57 Z2490 57),Z3754⟩⟩,⟨⟨⟨Z157,Z4017,Z157,Z157⟩,Z956,Z1847,(R u120 Z2783 120)⟩,⟨(R u1 Z396 1),(R u71 Z1169 71),Z2050,Z3105⟩,⟨(R u93 Z641 93),Z1373,(R u106 Z2368 106),Z3415⟩,⟨Z795,(R u93 Z1592 93),(R (R Z2563 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨Z284,Z4044,Z284,Z284⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2839 120)⟩,⟨(R Z466 u42 42),Z1210,(R u107 Z2203 107),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z702,(R (R Z1445 u84 84) u124 124),Z2424,Z3519⟩,⟨(R u1 Z825 1),Z1642,(R Z2619 u179 179),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z878,Z1724,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1100 u30 30) u150 150),(R u37 Z1914 37),(R u120 Z2911 120)⟩,⟨Z551,(R u121 Z1277 121),(R u106 Z2262 106),(R u120 Z3310 120)⟩,⟨(R u71 Z746 71),(R u93 Z1534 93),Z2472,Z3666⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3998 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z913 u84 84),(R u107 Z1799 107),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),Z4157,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z595 u74 74),Z1341,Z2329,Z3372⟩,⟨Z776,(R Z1579 u29 29),(R u57 Z2503 57),Z3811⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R Z966 u84 84),Z1856,(R u120 Z2795 120)⟩,⟨(R u65 Z430 65),(R u71 Z1175 71),(R u120 Z2056 120),(R u57 Z3116 57)⟩,⟨Z667,Z1388,Z2382,Z3425⟩,⟨Z799,Z1598,Z2583,Z3906⟩⟩,⟨⟨⟨Z289,Z4067,Z289,Z289⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1890 101),Z2858⟩,⟨(R (R Z515 u3 3) u43 43),(R u120 Z1223 120),(R u107 (R Z2217 u105 105) 107),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z710 7),(R u93 Z1485 93),Z2437,Z3550⟩,⟨(R u65 Z845 65),Z1646,Z2633,Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z882,(R u106 Z1749 106),Z2676⟩,⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨Z559,Z1296,(R u37 Z2278 37),Z3319⟩,⟨Z758,Z1543,Z2480,Z3690⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4004,(R Z87 u74 74),(R Z87 u74 74)⟩,Z921,Z1822,(R u62 Z2758 62)⟩,⟨(R u71 Z365 71),(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57)⟩,⟨(R (R Z623 u5 5) u29 29),Z1358,(R u62 Z2343 62),Z3382⟩,⟨Z780,(R u93 Z1583 93),(R u121 Z2525 121),Z3822⟩⟩,⟨⟨⟨Z182,Z4029,Z182,Z182⟩,Z974,Z1865,Z2817⟩,⟨Z446,Z1184,(R (R (R Z2086 u33 33) u42 42) u43 43),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R (R Z678 u30 30) u142 142),Z1392,(R Z2408 u43 43),Z3446⟩,⟨Z803,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2592 u122 122),Z3919⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4073,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u93 Z1058 93),(R u101 Z1896 101),(R u120 Z2890 120)⟩,⟨Z522,Z1235,(R u107 (R Z2222 u105 105) 107),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R u93 Z1493 93),(R (R Z2456 u64 64) u176 176),Z3610⟩,⟨(R u65 Z856 65),Z1651,Z2643,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3961,(R u1 Z6 1),(R u1 Z6 1)⟩,Z868,Z1656,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1076,Z1905,(R u120 Z2904 120)⟩,⟨(R u107 Z535 107),(R u57 Z1251 57),(R u60 Z2243 60),Z3260⟩,⟨(R Z728 u143 143),(R u93 Z1498 93),Z2463,Z3641⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z897,(R u106 Z1755 106),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z336 7),Z4123,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1123,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨(R (R Z572 u28 28) u140 140),Z1316,(R u101 Z2304 101),Z3325⟩,⟨Z768,Z1560,Z2486,Z3746⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,Z935,(R Z1844 u164 164),(R u62 Z2773 62)⟩,⟨Z387,(R u71 Z1163 71),(R Z2034 u56 56),(R u121 (R u107 Z3039 107) 121)⟩,⟨Z632,(R (R Z1366 u28 28) u155 155),Z2359,Z3390⟩,⟨Z790,Z1589,Z2548,Z3866⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4039,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z991 u28 28) u148 148),Z1870,(R u120 Z2834 120)⟩,⟨(R Z462 u42 42),Z1199,(R (R u106 (R (R Z2168 u74 74) u105 105) 106) u122 122),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z699 u74 74),Z1432,(R u107 Z2415 107),Z3501⟩,⟨Z811,Z1638,(R Z2615 u179 179),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z875,(R u101 (R u65 Z1698 65) 101),(R u60 Z2656 60)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4102,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1095,(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨Z547,(R u121 Z1271 121),(R u107 Z2254 107),(R u120 Z3298 120)⟩,⟨(R u71 Z740 71),(R u93 Z1529 93),Z2467,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3992 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1765,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z341 7),Z4148,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1128,(R u37 (R u7 Z1962 7) 37),(R u121 Z2943 121)⟩,⟨Z592,(R (R Z1338 u74 74) u122 122),(R u101 Z2317 101),Z3352⟩,⟨Z772,Z1572,(R u57 Z2493 57),Z3756⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,Z958,Z1848,Z2786⟩,⟨(R u1 Z402 1),(R u71 Z1171 71),(R u120 Z2051 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u93 Z644 93),Z1375,Z2370,Z3417⟩,⟨Z796,(R u93 Z1594 93),(R (R Z2565 u58 58) u178 178),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z285,Z4045,Z285,Z285⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1880 37),(R u120 Z2841 120)⟩,⟨Z493,(R u120 Z1212 120),(R u107 Z2205 107),Z3211⟩,⟨(R Z703 u74 74),(R (R Z1446 u84 84) u124 124),(R u107 Z2427 107),Z3545⟩,⟨(R Z833 u145 145),Z1643,Z2625,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3973,(R u65 Z31 65),(R u65 Z31 65)⟩,Z879,Z1728,Z2663⟩,⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1103,(R u37 Z1915 37),(R u57 Z2919 57)⟩,⟨Z553,(R u121 (R u93 Z1279 93) 121),(R u106 Z2264 106),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z748 71),Z1537,Z2475,Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z914 u84 84),Z1814,(R u101 Z2745 101)⟩,⟨⟨(R Z360 u136 136),Z4161,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z596 u74 74),Z1352,(R u62 Z2332 62),Z3373⟩,⟨Z777,(R u93 Z1580 93),(R u121 Z2516 121),Z3813⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4024,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z967 u84 84),Z1858,Z2798⟩,⟨(R (R Z436 u74 74) u105 105),Z1177,(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨(R (R Z673 u30 30) u142 142),Z1389,Z2385,Z3427⟩,⟨Z800,Z1604,(R Z2588 u122 122),Z3910⟩⟩,⟨⟨⟨Z290,Z4068,Z290,Z290⟩,(R u93 Z1051 93),(R u101 Z1891 101),(R u120 Z2887 120)⟩,⟨(R (R Z518 u3 3) u43 43),(R u120 Z1224 120),(R u107 (R Z2218 u105 105) 107),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R u93 Z1487 93),Z2439,Z3551⟩,⟨(R u65 Z847 65),Z1647,Z2639,Z3948⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3980 u84 84),Z35,Z35⟩,Z883,Z1750,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3321⟩,⟨Z761,(R Z1552 u126 126),Z2482,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4005,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,(R Z1839 u164 164),Z2760⟩,⟨(R u71 Z368 71),(R u7 Z1148 7),Z2011,(R u57 Z3014 57)⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1362 u28 28) u155 155),(R u62 Z2345 62),Z3384⟩,⟨Z782,Z1584,(R u121 Z2529 121),Z3823⟩⟩,⟨⟨⟨Z185,Z4033,Z185,Z185⟩,Z976,Z1866,Z2824⟩,⟨Z451,Z1187,(R u106 Z2154 106),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z680,Z1393,(R u107 Z2409 107),Z3469⟩,⟨Z804,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2593 u122 122),Z3920⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u93 Z1060 93),(R u101 Z1898 101),(R u120 Z2892 120)⟩,⟨(R u107 Z523 107),(R u57 Z1239 57),Z2223,Z3247⟩,⟨(R u7 Z720 7),(R u93 Z1494 93),(R (R Z2458 u64 64) u176 176),Z3613⟩,⟨Z859,Z1652,Z2644,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3962,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z869,Z1657,Z2650⟩,⟨⟨(R u7 Z314 7),Z4090,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1088,(R u37 Z1907 37),(R u120 Z2905 120)⟩,⟨(R u107 Z538 107),(R u121 Z1265 121),(R u107 (R u106 Z2250 106) 107),Z3261⟩,⟨(R u71 Z733 71),(R u93 Z1499 93),Z2464,Z3644⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3987 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,Z899,(R u106 Z1756 106),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z337 7),Z4130,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1124,(R u101 Z1940 101),(R u121 Z2938 121)⟩,⟨Z580,Z1325,(R u101 Z2310 101),Z3327⟩,⟨Z769,Z1562,Z2487,Z3752⟩⟩,⟨⟨⟨Z155,Z4012,Z155,Z155⟩,(R Z938 u3 3),Z1845,(R Z2776 u56 56)⟩,⟨(R u1 Z389 1),(R u71 Z1165 71),(R Z2035 u56 56),(R u121 Z3040 121)⟩,⟨(R u93 Z635 93),Z1369,(R u106 Z2362 106),Z3412⟩,⟨Z791,(R u93 Z1590 93),Z2560,Z3868⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4040,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1873 37),(R u120 Z2836 120)⟩,⟨(R Z464 u42 42),(R Z1205 u56 56),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨(R Z700 u74 74),(R (R Z1442 u84 84) u124 124),Z2418,Z3505⟩,⟨(R u1 Z814 1),Z1639,(R Z2616 u179 179),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z876,(R u101 (R u65 Z1704 65) 101),Z2657⟩,⟨⟨(R u71 Z319 71),Z4103,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),(R u37 Z1911 37),(R u120 Z2909 120)⟩,⟨Z548,(R u121 (R u93 Z1274 93) 121),(R u107 Z2258 107),(R u120 Z3299 120)⟩,⟨(R u71 Z742 71),(R u93 Z1531 93),Z2468,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3993 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,(R (R (R Z1787 u3 3) u33 33) u43 43),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z342 7),Z4152,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1129,(R u37 (R u7 Z1971 7) 37),(R (R u121 (R Z2945 u105 105) 121) u122 122)⟩,⟨(R Z593 u74 74),(R (R Z1339 u74 74) u122 122),(R u101 Z2322 101),Z3353⟩,⟨Z774,(R Z1574 u29 29),(R u57 Z2497 57),Z3757⟩⟩,⟨⟨⟨Z159,Z4021,Z159,Z159⟩,Z961,Z1849,(R u120 Z2791 120)⟩,⟨(R Z410 u137 137),(R u71 Z1172 71),(R u120 Z2053 120),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R Z647 u69 69),Z1377,(R u106 Z2373 106),Z3420⟩,⟨Z797,(R u93 Z1595 93),(R (R Z2567 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,(R (R Z996 u28 28) u148 148),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2843⟩,⟨Z496,(R u120 Z1217 120),(R u107 Z2206 107),Z3225⟩,⟨(R Z704 u74 74),(R u93 Z1474 93),Z2432,Z3546⟩,⟨(R u65 Z840 65),Z1644,Z2626,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3974,(R u65 Z32 65),(R u65 Z32 65)⟩,Z880,(R (R Z1734 u33 33) u42 42),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R u101 Z1932 101),(R u57 Z2922 57)⟩,⟨Z555,(R u121 (R u93 Z1280 93) 121),Z2267,Z3317⟩,⟨(R u71 Z749 71),Z1538,Z2476,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,Z917,Z1818,Z2748⟩,⟨(R u71 Z362 71),(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z598 u74 74),Z1353,Z2333,Z3376⟩,⟨Z778,(R u93 Z1581 93),(R u121 Z2519 121),Z3820⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4027,(R Z164 u3 3),(R Z164 u3 3)⟩,Z971,Z1860,(R Z2804 u126 126)⟩,⟨Z441,Z1182,Z2059,(R u121 Z3142 121)⟩,⟨(R (R Z675 u30 30) u142 142),Z1390,Z2392,Z3430⟩,⟨Z801,Z1606,(R Z2589 u122 122),Z3914⟩⟩,⟨⟨⟨Z291,Z4069,Z291,Z291⟩,(R u93 Z1054 93),(R u101 Z1892 101),(R u120 Z2888 120)⟩,⟨(R (R Z519 u3 3) u43 43),(R u120 Z1228 120),(R u107 (R Z2219 u105 105) 107),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R u93 Z1489 93),Z2448,Z3608⟩,⟨(R u65 Z849 65),Z1649,Z2641,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3981 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,Z884,(R u106 Z1752 106),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z332 71),Z4120,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1111,(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨(R (R Z569 u28 28) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3322⟩,⟨Z762,Z1553,Z2483,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,(R Z1840 u164 164),(R u62 Z2762 62)⟩,⟨(R u71 Z369 71),(R u7 Z1149 7),Z2022,(R u121 Z3036 121)⟩,⟨(R u93 Z628 93),(R (R Z1363 u28 28) u155 155),(R u62 Z2349 62),Z3385⟩,⟨Z785,Z1585,(R u121 Z2532 121),Z3824⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4035,(R Z190 u84 84),(R Z190 u84 84)⟩,Z977,Z1867,(R Z2829 u56 56)⟩,⟨Z452,Z1193,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z682,Z1421,Z2411,Z3471⟩,⟨Z805,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3926⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4078,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1064 93),(R u101 Z1899 101),(R u120 Z2893 120)⟩,⟨Z525,(R u57 Z1244 57),(R u60 Z2240 60),Z3257⟩,⟨(R u7 Z722 7),(R u93 Z1495 93),(R (R Z2459 u64 64) u176 176),Z3632⟩,⟨Z864,Z1653,Z2645,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3963,(R u65 Z19 65),(R u65 Z19 65)⟩,Z871,Z1658,Z2651⟩,⟨⟨(R u7 Z315 7),Z4092,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1089,(R u37 Z1908 37),(R u120 Z2906 120)⟩,⟨Z540,(R u121 (R u93 Z1268 93) 121),(R u107 (R u106 Z2251 106) 107),Z3262⟩,⟨(R u71 Z736 71),(R u93 Z1527 93),Z2465,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3988 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,Z907,(R u106 Z1758 106),(R u37 Z2708 37)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1126,Z1957,(R u121 Z2939 121)⟩,⟨Z582,(R Z1336 u122 122),(R u101 Z2311 101),Z3328⟩,⟨Z770,Z1563,Z2488,Z3753⟩⟩,⟨⟨⟨Z156,Z4016,Z156,Z156⟩,(R Z943 u3 3),Z1846,(R u120 Z2780 120)⟩,⟨(R u1 Z395 1),(R u71 Z1167 71),(R u120 Z2049 120),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u93 Z637 93),Z1372,(R u106 Z2366 106),Z3413⟩,⟨Z794,(R u93 Z1591 93),(R (R Z2562 u58 58) u178 178),Z3896⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z993 u148 148),(R u37 Z1875 37),(R u120 Z2837 120)⟩,⟨(R Z465 u42 42),(R Z1206 u56 56),(R u107 Z2201 107),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨(R Z701 u74 74),(R (R Z1444 u84 84) u124 124),(R u107 Z2420 107),Z3506⟩,⟨(R u1 Z821 1),Z1641,(R Z2618 u179 179),(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z877,Z1712,(R u60 Z2661 60)⟩,⟨⟨(R u71 Z320 71),Z4104,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),(R u37 Z1913 37),(R u120 Z2910 120)⟩,⟨Z550,(R u121 Z1276 121),(R u106 Z2260 106),Z3300⟩,⟨(R u71 Z745 71),(R u93 Z1532 93),Z2470,Z3665⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3994 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z911 u84 84),(R (R (R Z1791 u3 3) u33 33) u43 43),(R u101 Z2740 101)⟩,⟨⟨(R u7 Z343 7),Z4153,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2999⟩,⟨(R Z594 u74 74),(R (R Z1340 u74 74) u122 122),(R Z2325 u105 105),Z3359⟩,⟨Z775,(R Z1577 u29 29),(R u57 Z2499 57),Z3810⟩⟩,⟨⟨⟨Z160,Z4022,Z160,Z160⟩,(R Z964 u84 84),Z1855,(R u120 Z2792 120)⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R u120 Z2054 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z652,Z1384,(R Z2379 u126 126),Z3424⟩,⟨Z798,Z1597,Z2570,Z3904⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1023,(R u101 Z1889 101),Z2850⟩,⟨Z499,Z1222,(R u107 Z2214 107),Z3231⟩,⟨Z705,(R u93 Z1479 93),Z2435,Z3547⟩,⟨(R u65 Z843 65),Z1645,Z2630,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3975,(R u65 Z33 65),(R u65 Z33 65)⟩,Z881,(R (R Z1737 u33 33) u42 42),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z328 71),Z4113,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1107,(R u101 Z1933 101),(R u57 Z2923 57)⟩,⟨Z557,Z1288,Z2276,Z3318⟩,⟨(R u71 Z751 71),Z1540,Z2479,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,Z919,Z1819,Z2753⟩,⟨(R u71 Z364 71),(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨Z599,Z1355,(R u62 Z2339 62),Z3380⟩,⟨Z779,(R u93 Z1582 93),(R u121 Z2523 121),Z3821⟩⟩,⟨⟨⟨Z178,Z4028,Z178,Z178⟩,Z973,Z1864,Z2806⟩,⟨Z443,Z1183,(R u57 Z2083 57),(R u121 Z3143 121)⟩,⟨(R (R Z676 u30 30) u142 142),Z1391,(R Z2404 u43 43),Z3443⟩,⟨Z802,Z1614,(R Z2591 u122 122),Z3916⟩⟩,⟨⟨⟨Z293,Z4072,Z293,Z293⟩,Z1056,(R u101 Z1895 101),(R u120 Z2889 120)⟩,⟨Z520,(R Z1229 u84 84),(R u107 (R Z2220 u105 105) 107),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z716 7),(R u93 Z1490 93),Z2450,Z3609⟩,⟨(R u65 Z851 65),Z1650,Z2642,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3982 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,Z887,(R u106 Z1753 106),(R (R Z2697 u84 84) u124 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4121,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z570 u28 28) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3323⟩,⟨Z764,Z1558,Z2484,Z3701⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,(R Z1842 u164 164),(R u62 Z2770 62)⟩,⟨(R u71 Z370 71),(R u71 Z1158 71),Z2026,(R u121 (R u107 Z3037 107) 121)⟩,⟨Z629,(R (R Z1364 u28 28) u155 155),(R Z2351 u42 42),Z3386⟩,⟨Z787,Z1586,Z2537,Z3825⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4037,(R Z191 u84 84),(R Z191 u84 84)⟩,Z980,Z1868,(R Z2830 u56 56)⟩,⟨Z454,Z1194,(R (R u106 (R (R Z2166 u74 74) u105 105) 106) u122 122),(R u62 Z3166 62)⟩,⟨Z693,Z1423,Z2412,Z3488⟩,⟨Z808,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2601,Z3928⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4080,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1067 93),(R u101 Z1901 101),(R u120 Z2895 120)⟩,⟨(R u107 Z526 107),(R u57 Z1245 57),Z2241,Z3258⟩,⟨(R u7 Z723 7),(R u93 Z1496 93),(R (R Z2460 u64 64) u176 176),Z3633⟩,⟨Z865,Z1654,Z2646,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
