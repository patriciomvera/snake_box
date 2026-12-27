import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2487037 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 55531981545509) (lf 141839281831940) (lf 141839281831940)) (node (lf 8117288054694580748428) (lf 8389615707) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11879702701) (lf 3375445) (lf 11879702701) (lf 11879702701)) (node (lf 5167947789) (lf 126455917625396) (lf 5167947789) (lf 5167947789))) (node (node (lf 24740957888517) (lf 66528037642343) (lf 24740957888517) (lf 24740957888517)) (node (lf 2885984291) (lf 2089087) (lf 2885984291) (lf 2885984291)) (node (lf 1499191) (lf 3359079) (lf 1499191) (lf 1499191)) (node (lf 120960574849172) (lf 1835104) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 117108257235091) (lf 68727060930605) (lf 117108257235091) (lf 117108257235091)) (node (lf 15369412773) (lf 141304224686305) (lf 15369412773) (lf 15369412773)) (node (lf 103916399665325) (lf 3375485) (lf 103916399665325) (lf 103916399665325)) (lf 14967070875)) (node (node (lf 963870386419851410) (lf 13577312605488510992432) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 127555161325704) (lf 3522861) (lf 127555161325704) (lf 127555161325704)) (node (lf 516145) (lf 98966515908636) (lf 516145) (lf 516145)) (lf 53332690034775))) (node (node (node (lf 1089541) (lf 13134568226422339960868) (lf 1089541) (lf 1089541)) (node (lf 6375596055) (lf 8255135803) (lf 6375596055) (lf 6375596055)) (node (lf 1080961229026328720) (lf 3359063) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192781) (lf 1490998) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 1302673) (lf 16175145191) (lf 1302673) (lf 1302673)) (node (lf 55528894275619) (lf 1720444884026638398) (lf 55528894275619) (lf 55528894275619)) (node (lf 450613) (lf 3441009) (lf 450613) (lf 450613)) (node (lf 122060287959238) (lf 2031736) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 99516339658901) (lf 139104396091621) (lf 99516339658901) (lf 99516339658901)) (node (lf 1368103) (lf 3227907) (lf 1368103) (lf 1368103)) (node (lf 139100905971885) (lf 3473789) (lf 139100905971885) (lf 139100905971885)) (lf 53332555767885)) (node (node (lf 972861642219094152) (lf 1007715) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11068532859376786243596) (lf 3359035) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1459212463857246212) (lf 125354795368476) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 140202833862871))) (node (node (node (lf 11074183301) (lf 1892455) (lf 11074183301) (lf 11074183301)) (node (lf 1318945) (lf 208915598884956) (lf 1318945) (lf 1318945)) (node (lf 1482899) (lf 3408225) (lf 1482899) (lf 1482899)) (node (lf 5839167571) (lf 126456051843126) (lf 5839167571) (lf 5839167571))) (node (node (lf 11879456905) (lf 16712081641) (lf 11879456905) (lf 11879456905)) (node (lf 11611185315) (lf 141304359002361) (lf 11611185315) (lf 11611185315)) (node (lf 991287) (lf 3391859) (lf 991287) (lf 991287)) (node (lf 136903762043093) (lf 125358553464916) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 117110136316053) (lf 9298240007368015970476) (lf 117110136316053) (lf 117110136316053)) (node (lf 15503581351) (lf 3547567) (lf 15503581351) (lf 15503581351)) (node (lf 1135011022429847708) (lf 3383707) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 68725987057693)) (node (node (lf 32437673631771) (lf 2039929) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819243183) (lf 3473729) (lf 12819243183) (lf 12819243183)) (node (lf 125358017388676) (lf 116559775957036) (lf 125358017388676) (lf 125358017388676)) (lf 1843297))) (node (node (node (lf 9731907717) (lf 127558852591782) (lf 9731907717) (lf 9731907717)) (node (lf 123705863954585) (lf 139104127525053) (lf 123705863954585) (lf 123705863954585)) (node (lf 1482805) (lf 3391845) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 1523770) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 46731190509587) (lf 62129722712165) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148121765) (lf 141304358969569) (lf 12148121765) (lf 12148121765)) (node (lf 8120606745) (lf 3449251) (lf 8120606745) (lf 8120606745)) (node (lf 136903762026649) (lf 138552693194836) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 100615582834835) (lf 62129856897071) (lf 100615582834835) (lf 100615582834835)) (node (lf 96768164659336) (lf 3211535) (lf 96768164659336) (lf 96768164659336)) (node (lf 140200551833775) (lf 3539327) (lf 140200551833775) (lf 140200551833775)) (lf 139103322218701)) (node (node (lf 10478164982626875818004) (lf 17181909208) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 3288702993) (lf 3162443) (lf 3288702993) (lf 3288702993)) (node (lf 181426532859980) (lf 1474612) (lf 181426532859980) (lf 181426532859980)) (lf 1585320401323032608)))) (node (node (node (node (lf 1204357) (lf 13134568226422340206660) (lf 1204357) (lf 1204357)) (node (lf 8117414155484147122316) (lf 8389615675) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16174686383) (lf 3391829) (lf 16174686383) (lf 16174686383)) (node (lf 14832738501) (lf 131953475846196) (lf 14832738501) (lf 14832738501))) (node (node (lf 9887797112474236461060) (lf 66528037642341) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 6644129827) (lf 1720444884832075870) (lf 6644129827) (lf 6644129827)) (node (lf 12819292327) (lf 3424615) (lf 12819292327) (lf 12819292327)) (node (lf 1540282755446358086) (lf 1867876) (lf 1540282755446358086) (lf 1540282755446358086))) (node (node (lf 99516339626131) (lf 68726792429613) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369281669) (lf 141303956250849) (lf 15369281669) (lf 15369281669)) (node (lf 103916399665309) (lf 3391869) (lf 103916399665309) (lf 103916399665309)) (lf 1810525)) (node (node (lf 1253401) (lf 13577312604388730732592) (lf 1253401) (lf 1253401)) (node (lf 32438747504683) (lf 3424565) (lf 32438747504683) (lf 32438747504683)) (node (lf 175926021586976) (lf 100066027552796) (lf 175926021586976) (lf 175926021586976)) (lf 69825498701911))) (node (node (node (lf 1409392645) (lf 129757943210148) (lf 1409392645) (lf 1409392645)) (node (lf 10805829783) (lf 2072701) (lf 10805829783) (lf 10805829783)) (node (lf 1499317) (lf 3424599) (lf 1499317) (lf 1499317)) (node (lf 62128917192721) (lf 116560447045686) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1433745) (lf 16712016103) (lf 1433745) (lf 1433745)) (node (lf 55528894341157) (lf 140754603065566) (lf 55528894341157) (lf 55528894341157)) (node (lf 3691421721) (lf 3457393) (lf 3691421721) (lf 3691421721)) (node (lf 122060287959190) (lf 2064508) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 117108525703317) (lf 139104396091565) (lf 117108525703317) (lf 117108525703317)) (node (lf 56628540203047) (lf 3252619) (lf 56628540203047) (lf 56628540203047)) (node (lf 139100905971869) (lf 3506557) (lf 139100905971869) (lf 139100905971869)) (lf 68725987057749)) (node (node (lf 972865490711134344) (lf 1007699) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 130304812916909) (lf 3522875) (lf 130304812916909) (lf 130304812916909)) (node (lf 125907840311429) (lf 126454307012636) (lf 125907840311429) (lf 125907840311429)) (lf 123710025162911))) (node (node (node (lf 13221666949) (lf 13208364209916567371814) (lf 13221666949) (lf 13221666949)) (node (lf 6509830173) (lf 208915598770268) (lf 6509830173) (lf 6509830173)) (node (lf 1532087) (lf 3440993) (lf 1532087) (lf 1532087)) (node (lf 1744981) (lf 131953610063926) (lf 1744981) (lf 1744981))) (node (node (lf 11879587985) (lf 7181459499) (lf 11879587985) (lf 11879587985)) (node (lf 12148056227) (lf 141304359002353) (lf 12148056227) (lf 12148056227)) (node (lf 8120623129) (lf 3424627) (lf 8120623129) (lf 8120623129)) (node (lf 119311441764505) (lf 126458065109076) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 99516339626117) (lf 1957999) (lf 99516339626117) (lf 99516339626117)) (node (lf 15503646887) (lf 3178765) (lf 15503646887) (lf 15503646887)) (node (lf 4228341815) (lf 3408255) (lf 4228341815) (lf 4228341815)) (lf 68725718556701)) (node (node (lf 32437539397651) (lf 25233924200) (lf 32437539397651) (lf 32437539397651)) (node (lf 1450033) (lf 3547567) (lf 1450033) (lf 1450033)) (node (lf 21878325319) (lf 117659287601196) (lf 21878325319) (lf 21878325319)) (lf 1585320401457348688))) (node (node (node (lf 10268778629) (lf 1908841) (lf 10268778629) (lf 10268778629)) (node (lf 88521223381137) (lf 140754468831452) (lf 88521223381137) (lf 88521223381137)) (node (lf 3557072917) (lf 3424613) (lf 3557072917) (lf 3557072917)) (node (lf 120960776315076) (lf 126456320278586) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 46732801187861) (lf 68727060930661) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611185285) (lf 141304358904033) (lf 11611185285) (lf 11611185285)) (node (lf 991257) (lf 3506553) (lf 991257) (lf 991257)) (node (lf 136904298930329) (lf 125358687682646) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 100615985504407) (lf 140203907735783) (lf 100615985504407) (lf 100615985504407)) (node (lf 127555161342116) (lf 3244303) (lf 127555161342116) (lf 127555161342116)) (node (lf 140200551833759) (lf 100065759117336) (lf 140200551833759) (lf 140200551833759)) (lf 139103053717661)) (node (node (lf 10478164982626875768844) (lf 16712007896) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 7583703085) (lf 3195211) (lf 7583703085) (lf 7583703085)) (node (lf 15705260236) (lf 116560312827956) (lf 15705260236) (lf 15705260236)) (lf 9445746397716005126304)))) (node (node (node (node (lf 1335429) (lf 13134568226422340206628) (lf 1335429) (lf 1335429)) (node (lf 2214846487) (lf 8523833403) (lf 2214846487) (lf 2214846487)) (node (lf 11879686289) (lf 3424597) (lf 11879686289) (lf 11879686289)) (node (lf 15906480325) (lf 136351522422836) (lf 15906480325) (lf 15906480325))) (node (node (lf 9887797121270329483268) (lf 136904835916005) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1351717) (lf 1720444884832075838) (lf 1351717) (lf 1351717)) (node (lf 12282290327) (lf 3506535) (lf 12282290327) (lf 12282290327)) (node (lf 1540282755446358038) (lf 1884262) (lf 1540282755446358038) (lf 1540282755446358038))) (node (node (lf 117110136283283) (lf 139104127639781) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517413499013) (lf 1157564759124345056) (lf 99517413499013) (lf 99517413499013)) (node (lf 139100906021045) (lf 3416479) (lf 139100906021045) (lf 139100906021045)) (lf 53332555817045)) (node (node (lf 720660063086346376) (lf 132507192107185) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 58827831877675) (lf 3473717) (lf 58827831877675) (lf 58827831877675)) (node (lf 1613893) (lf 1277980) (lf 1613893) (lf 1613893)) (lf 53332690001951))) (node (node (node (lf 13221568645) (lf 127558718357668) (lf 13221568645) (lf 13221568645)) (node (lf 12819112095) (lf 1711436586065690716) (lf 12819112095) (lf 12819112095)) (node (lf 1532085) (lf 3490135) (lf 1532085) (lf 1532085)) (node (lf 1513271052884082704) (lf 117659958689846) (lf 1513271052884082704) (lf 1513271052884082704))) (node (node (lf 11678236816) (lf 16175145189) (lf 11678236816) (lf 11678236816)) (node (lf 55528357404677) (lf 140754603065534) (lf 55528357404677) (lf 55528357404677)) (node (lf 8120623157) (lf 3482023) (lf 8120623157) (lf 8120623157)) (node (lf 118761685827734) (lf 2080894) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 99516071190661) (lf 139104127590605) (lf 99516071190661) (lf 99516071190661)) (node (lf 15503515811) (lf 3449251) (lf 15503515811) (lf 15503515811)) (node (lf 139100905906333) (lf 3539325) (lf 139100905906333) (lf 139100905906333)) (lf 53332555767837)) (node (node (lf 972865490711117960) (lf 811091) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7449600047) (lf 3375425) (lf 7449600047) (lf 7449600047)) (node (lf 125908377182341) (lf 131951865233436) (lf 125908377182341) (lf 125908377182341)) (lf 140202699612375))) (node (node (node (lf 13221798021) (lf 130857454854342) (lf 13221798021) (lf 13221798021)) (node (lf 6509830161) (lf 141304224653501) (lf 6509830161) (lf 6509830161)) (node (lf 1499299) (lf 3490145) (lf 1499299) (lf 1499299)) (node (lf 1531274456545771588) (lf 136351656640566) (lf 1531274456545771588) (lf 1531274456545771588))) (node (node (lf 1812127763) (lf 16040960235) (lf 1812127763) (lf 1812127763)) (node (lf 15369281699) (lf 141304359002337) (lf 15369281699) (lf 15369281699)) (node (lf 434201) (lf 3252619) (lf 434201) (lf 434201)) (node (lf 123709622509721) (lf 131955623329876) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 117110136348821) (lf 62129856929895) (lf 117110136348821) (lf 117110136348821)) (node (lf 1035927981531652258) (lf 3244301) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341883) (lf 3441023) (lf 8523341883) (lf 8523341883)) (lf 139103322218715)) (node (node (lf 50031738724379) (lf 141303956185305) (lf 50031738724379) (lf 50031738724379)) (node (lf 3288719405) (lf 3227973) (lf 3288719405) (lf 3288719405)) (node (lf 1753287) (lf 125355869110316) (lf 1753287) (lf 1753287)) (lf 1585320401457348640))) (node (node (node (lf 10268844169) (lf 62129454243941) (lf 10268844169) (lf 10268844169)) (node (lf 123705863905425) (lf 140754468831420) (lf 123705863905425) (lf 123705863905425)) (node (lf 169328347742228) (lf 3457381) (lf 169328347742228) (lf 169328347742228)) (node (lf 120960776315028) (lf 1736788) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 86321931657363) (lf 62129722662989) (lf 86321931657363) (lf 86321931657363)) (node (lf 15369347237) (lf 141304224751857) (lf 15369347237) (lf 15369347237)) (node (lf 1414197357364863018) (lf 3187075) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 1117015867454570708) (lf 126458199326806) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 118208171548823) (lf 140203773485287) (lf 118208171548823) (lf 118208171548823)) (node (lf 127554490237064) (lf 3391773) (lf 127554490237064) (lf 127554490237064)) (node (lf 860289795624386718) (lf 1245208) (lf 860289795624386718) (lf 860289795624386718)) (lf 9298167940976811278492)) (node (node (lf 121508719763613) (lf 140754200363224) (lf 121508719763613) (lf 121508719763613)) (node (lf 62125695672337) (lf 3244363) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436448837) (lf 117659824472116) (lf 5436448837) (lf 5436448837)) (lf 6913040483)))) (node (node (node (node (lf 10872832132) (lf 13134568224772871192612) (lf 10872832132) (lf 10872832132)) (node (lf 4228112407) (lf 8255266875) (lf 4228112407) (lf 4228112407)) (node (lf 16174686353) (lf 3539285) (lf 16174686353) (lf 16174686353)) (node (lf 15906611405) (lf 138550545711156) (lf 15906611405) (lf 15906611405))) (node (node (lf 148437157003280) (lf 15638257893) (lf 148437157003280) (lf 148437157003280)) (node (lf 55528357404707) (lf 1720444884831944766) (lf 55528357404707) (lf 55528357404707)) (node (lf 104465886920854) (lf 3408241) (lf 104465886920854) (lf 104465886920854)) (node (lf 119311441649815) (lf 1966192) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 86321931657349) (lf 139104127639725) (lf 86321931657349) (lf 86321931657349)) (node (lf 125906229436549) (lf 3195139) (lf 125906229436549) (lf 125906229436549)) (node (lf 103915996946589) (lf 3441021) (lf 103915996946589) (lf 103915996946589)) (lf 53332555816989)) (node (node (lf 972865490711134356) (lf 141303419347121) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1417261) (lf 3522869) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 116558702215196) (lf 55531042086981) (lf 55531042086981)) (lf 140202833862875))) (node (node (node (lf 11074117765) (lf 129757741613220) (lf 11074117765) (lf 11074117765)) (node (lf 14966579355) (lf 208915598884972) (lf 14966579355) (lf 14966579355)) (node (lf 1482915) (lf 3375457) (lf 1482915) (lf 1482915)) (node (lf 131955422757008) (lf 125356540198966) (lf 131955422757008) (lf 131955422757008))) (node (node (lf 5436088337) (lf 16712016101) (lf 5436088337) (lf 5436088337)) (node (lf 55528894275589) (lf 140754602934462) (lf 55528894275589) (lf 55528894275589)) (node (lf 450585) (lf 3359091) (lf 450585) (lf 450585)) (node (lf 122060220711062) (lf 117661971955796) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 117108257235077) (lf 139104127590573) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282355879) (lf 3482023) (lf 12282355879) (lf 12282355879)) (node (lf 1135011022429913260) (lf 3359103) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 53332555702301)) (node (node (lf 1269787) (lf 203417839222866) (lf 1269787) (lf 1269787)) (node (lf 11879702695) (lf 3408193) (lf 11879702695) (lf 11879702695)) (node (lf 116561924366468) (lf 1409068) (lf 116561924366468) (lf 116561924366468)) (lf 1008928926708973726))) (node (node (node (lf 7231862348606289805445) (lf 130857454854310) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88521357631641) (lf 141304224522429) (lf 88521357631641) (lf 88521357631641)) (node (lf 1499283) (lf 3514795) (lf 1499283) (lf 1499283)) (node (lf 1531274456545771540) (lf 138550679928886) (lf 1531274456545771540) (lf 1531274456545771540))) (node (node (lf 1220629) (lf 1941613) (lf 1220629) (lf 1220629)) (node (lf 99517413499043) (lf 141304358969585) (lf 99517413499043) (lf 99517413499043)) (node (lf 991285) (lf 3424633) (lf 991285) (lf 991285)) (node (lf 136903762043033) (lf 136353669906516) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 1237015) (lf 69826572574823) (lf 1237015) (lf 1237015)) (node (lf 15637733541) (lf 3162383) (lf 15637733541) (lf 15637733541)) (node (lf 8523341879) (lf 3506559) (lf 8523341879) (lf 8523341879)) (lf 139103053766813)) (node (node (lf 1286173) (lf 17181909224) (lf 1286173) (lf 1286173)) (node (lf 7583703087) (lf 3227975) (lf 7583703087) (lf 7583703087)) (node (lf 1884359) (lf 100067638165556) (lf 1884359) (lf 1884359)) (lf 1585320401457250336))) (node (node (node (lf 1155085) (lf 66527500755045) (lf 1155085) (lf 1155085)) (node (lf 1008894837821505680) (lf 140754468700348) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 103366241058964) (lf 3539301) (lf 103366241058964) (lf 103366241058964)) (node (lf 118761551593620) (lf 1753174) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 99516071190675) (lf 62129722662957) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056197) (lf 141304224751841) (lf 12148056197) (lf 12148056197)) (node (lf 1414197357364863002) (lf 3219847) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 14967087323) (lf 131955757547606) (lf 14967087323) (lf 14967087323))) (node (node (lf 118209782161559) (lf 140203773452463) (lf 118209782161559) (lf 118209782161559)) (node (lf 127555161342088) (lf 3522845) (lf 127555161342088) (lf 127555161342088)) (node (lf 1144019321196232862) (lf 136349643374616) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1826911)) (node (node (lf 121508719730829) (lf 8523849851) (lf 121508719730829) (lf 121508719730829)) (node (lf 7583703057) (lf 3178833) (lf 7583703057) (lf 7583703057)) (node (lf 6241787981) (lf 125356405981236) (lf 6241787981) (lf 6241787981)) (lf 7181475939)))))
set_option maxRecDepth 524288 in
private def p2487037 : Prog := (q (q (ReplayFast.packedGroup 6 0xa42199c3ef06f10cc61cd800700360a140aa806501220a9a10cc10b0431065e0e6819684330de409b821885ff00fc026800685fb009c1d5408784fe021a17bc1e306660f4c1fc42e586720fea10cc3a901a7034c0b9821885c70e7c161836485bf0eec1b482c383c6064414840c5808e0cf205bc0b7018a001a0c5c0d303160cf2148c03b05c5093e00d806c817b034c0934067817a093a02ec06700da017400e802c84cb026c0164237808e00f4003401180220cf2015c02b013d062e113818a8023006c035806905be004406c420582ee0b4a0d6c05f035a105413d41f7819e00b20fac2370409066e0cd8013033905fe0fa817f03ed095e11583dc849306ec1a24197832200ec0cb423d836e104a116c34f066107e602881b9049107ce060822c83470dfc094838e8343095c1bc81a102fa0dba0d0c0fb06dd06360948390830f04a41cb417d847e04cc10e833482f30b940fc82fd068e05e20b9c1b702e904e614e8187053d03b60b681a0810f074404981e3054d00be0dd8138804f072c13f829106820f6411e83090322078c0d18347060a06541a5831507e603b41fc808703ea07cc01782db05ee05cc0be802705fe095c0c64019820a006211ac265046909f600d840701c203bc06a4061811601820d7c1d1052504e611882c304f9006605d8018824b04940d74133815608fc188412b826604ac09c839482670e140998376846b03ac11a82508853004c106442782aa0fea212c41f06b910860a4829c883b0d74210810b08390b3e11f80ab059e0c42211c41b06b90c760cf819d02ca070c18e820282e3067c0ce818302e1108609a83868837106c20fc10b01b51076097839681b704bc1c4403181b600c408442a384760a8c18b441b826a0de21fdc1130731090612083fa8833030c07042e3812607341714209823e02ce05980bf04110d8e086839886a305141cc833902aa0d3a11cc363029604440878007047202fc08f432581f60dc2022c19d008a001a191c2b104ed0c5e11d831183fa087410242e385c607d2179c147023d084e0f1825704260c94191830d06aa0d440d2421383fa0874109416184fe095c1fd82f30682058418b42cb822a001a018c0db0062037205ac0c3016a001a10cc22b043106ce02f81b30359022e036808b00d10a9e153830f03e90ade0dc841283cb0adc16541e183ca07841ef42e385c60c4220bc1bb07a110561158176882708bc13d431d863a0a4a208c051033d10060e5829287a308ac13d426d8322068a103c26d040d0f36115827684c308fc13042e385c6065a1a8c26b04790d1615f8278867f0ac413c426f848a09340bd4249833e0444087826e845b08b4124426f82da001a0d8c26f068d06a60d881a8820f041c200433d822a045c00342f387f60f4413042a385fa0d24147423d83c60a8a11cc23906c502261a3830503290216042808903e90826088800683ff07fc104823d05e508e60298006841307fc104816705e508de11b829a83ff08e40ff820486730a140aa83f2866b0c9c1304333850a0fca198c285054b095c152432d85b60bdc0b9431787b20a920b7c20d041606140b742fb83fe0f3217bc33505ed0bce19f82fa804f0cf401342e185e60b82137c33904dd0b5e1a282d6861b0c5c186432b865a0caa137c33304dd0b5e198826e804f0b5c01342db85b6009a00cc01901b10bae17982ea85d30d4417442df80660b7a1e6c351079901ae00d806a881f077c0d4440d81760362204c1e3081104b6096813906b5102e05d80e0866f0cdc19c83470525102613f82a685eb0cd417a4223844609ca1f1c23107c50f96117820c863b0f9418e42d985b2009a17cc19103290b4e02f81ac84d306dc13c418b8806030c0c4c0dd041608340c2800d02dd05e61028269051d008e0c4818b02f2008c17c833d05a50c261a88308880f08bc06180dc880b00cc0164403818605b41064401820600b2154c25703c60aa21ffc0ff07fb062c13143fb84fe0a3a1fcc19103490fde142813c87930a0c0a982910792058a182c33906090bee17d817887eb054c09f41db8096076c0ce43f383c60a9a1b0c13706c1093e127820a85bb0d1416e43f182620d6a124c24904150fbe09b83a887db04a41c443eb82520e521f4c1290715090e13f8243051d0f9e1418290857b0af413b43e5865a0d22167c2cf06390b7e078808d00590b3e08e82cf05c90b4616882de864f0c9c18cc345063101ee0e8807a87c70af413e431b86720c6a1a7c34f02c50f861178276861f0f6418743df804e05e416c833f05f50c5618b831487bb06e413d43d186860c9a1a7c3d1069d0c8e19c832287b7073404981f487b30d441a74217844e085a1ebc11107ab043c00343d386aa0c2e19c830a87a30d4417642e785a20b9a197c26f05220cbc1a88340879f04dc1bc41d383a60a421e6c32f04dd0f2e0db839e87930bbc1a1c34506850f1e0dc8278878b04dc181c10b06f10b1e16383028787042c1c4432186a20c82163c10b07120b2c010c1310751000603d8079004201cc0388001004e0b1c19f82d886070de409b83a9059708c413b42c980020b2c16442fd865a0c72171c345060500a6014802b02b90b36000817905920cd417e425982620e220fcc2cd05c5032e06582590425073e0c481cf03f1071e0e381e103e90f0609481310709) (q (ReplayFast.packedGroup 6 0xb320d0c17501bd062606080f50311000e02881b90216000a0cfc1f10589066e0f881bc833307c40ee419583e207ba0c6c1fb0741027604e83a0813302641d0418b83aa0e820c3c1b5074105fe0f583a082f3079c1d0417783d20e820b8c1d90741058615d83a082bf06ec1d0415d85820e820abc2b50741055615c83a0804f0c8c13b82bf004d005608880510372047c0878015033d031611e8019045e006c1f28175007a031406f414f81ae06ca080c101041900f601e83a48147028c1d2406780ce0e9200cc2110031052e10b83a4828b062c1d240bd817a0e92097c3d1074904b61e683a481a303441d240cd819a0e92083c25f0749041612e83a4820308941d240f984520e9207ac227074903c611583a481ab084406a40df842a0e9206cc25b0749035e108817681a708ec19b82228193072c1f340c780361062052c0a5023d01860b680c7041d000e0b8819f0006018205dc12d06bd01860068060801f02ec124800e818b05ac11a80e0817706e419f40b9847605e408e4069837205c2030c06100d102de15880b902920cfc05b811e811b02340ae40b783320a7a00ec01d073901be0378135016d01160cd8044816f0c0c06d806e80b30f041ca4015802a001a017c2a106ba02c4209802f06ba0a840078249075500be1d1835d005e01641ae804f84ae0e92017c2a1001e00bc02783a680b30d7400e82a1001e02dc02c83b0816f0a840078417003a0a84007824907720ecc017804f076902c60dd800e814b10a40b740a381a60f42041c23906ed019e11380668033030c00c403d844e082a01ac12f072a04d40858384803b007409a8379083e00760418021006a007420b835c803b020c0108423010600f401a802f003a0294051818d070102961c181290725028e01e80830846007401a81bb082600d40dd81a3009e0d140c38386803b00d40178059074a0e9c01a81bb003a0d141d5409f828e082200ec27f054a0d4c1a1804f03a6090400e408781f60982041c10b079e01be1ae803500de105c1d4406f86ba00d41d481bb005e01641a283a3074e0eac02783a480b306ec209404f843a013a00ec369003a0dd2027c23b02c100f60ab8427071100d61508034805700ac1464035801e108a013c135001e0d7200ec01d022202da00ec04905e5003e00783ac8033001400c400f801e0e8200cc22f04f9003e00e800f003200841e382c504620f7200cc01d007a013c0dc837900a20f1c209819d00320a5c08f401d804e003c1c58157003a0ee409883b700b20dec01a83af08120d4c1a18041010e0d9c0a3837104860ec411780c107c20b14105816f04ce006c0704059804e003c1f44027809e007401a83ab004e0e7a01ac1b704f209ec11882c4804300841c44033826e0faa015c34706360c141038194803b00d400e8157009e00ac01983e3076a0f441d9812906f6052c0a2814906ce0e641928093045900ce0ab81b7075e078c094837b029605140a4836707320dc4049828506720d441ac835701f203d4175831507ee04fc0728071006500ae01a801d008204a41bd401d80b200d40ab804f00de024c094808307c60f4404f802b003a05140a481e307320dcc1df83bd01f608b2015c37d070600ac1c0409f82ae04a41bc8177081e0072041c157025206dc1bc801d03c60e7a037c03500b204a41bc805b82960d9202cc04100b100ae154830f0055016601e837880af04a41bc404f804200d2020c10f05fe082201ec129006b003c1c4401d839a024c00e82a68057078c1ed401d850a0d8a00cc171002a067a007c3ad0216003c19983d107420de4051802b0666003c00e8205006a0164165841307ba08c41d1803500b60e7c02b804f00da027c1d283a7042606840648018806b01a408a804100790076199800f005606b400e402b8146003c199802b078e0f7411881db058900ae0078333040a029402d8057006a104c015802d01360314036402b819e044c1cc80830056078c19c8357061a01ba015c3bd061600ac080840d000d020e1188082814b031403440a380360cf2041c10701bd01be1fc839c807b013c003403580b200f4034403382fe071c1ef400f801e0eb2015c0b101b20404082802c801f0e840858265001e04540dc81b7046e0de400ec2e30739003e007826503720f2c1ce81e300ae0b941fc400f822e099408a81b9036e08640078007003600741c083b3077a0b0c1b5401d801e099408a8065022600ac09380cf000e0e640aa8285037206dc01a8033003a07f41e5833906a60b5c0c8839c80670f84117820b01c200cc13382c500ce0422015c08d0056057a01ac1b9036e030c05d80d7079600740d08379073a078c17e826b057a0db200ec37f05be0ec2007c265022a06e40db821902260e641428155001e0ecc1de800703220bdc0f1833900120cc41ac83530392071417582d7027e04f411980a3006a0b32007c115001e006c003400f84ca04540898399003a06dc0328091012e07dc0af8291024603c410d8275045e08c406c83a3000e07f40528155050a02ec007830b03c60ce4153835906a6070c1758319027e01bc04181f5029d0c2e1dd81a1077d09960858332808f006c023826485cb0c2c1aa82e4803b007404d8064866b04dc1bd426580ca025c13241f783ee049a148c1130246057c07880de84d7073404982a704d6) (ReplayFast.packedGroup 6 0x21c05d816704aa000401c813e80170f3c2118379000a002403583a3001603f411f8015073a0ea4027813307560c6c1a381ae802b00241d1800501fa0de401d812907520b3c05183888017002c007c00f0739002e1bc800b011e0ea2005c37900760ea416780b0800b002c0028015021604c411c4015879e002e002800b00b6082408780428017108c00580710751003e00783a8801700241d380fb00d60e8c11f83790156001402b83a9008e023c1348389026605f418f825305c2049c0a0810701d203fc04480c1005a0b3c00f809b006e0202002c0c901fa00141e1800b0242036c1ae400b800a002c1d48055037201f4034400b88460e74002800900d6002c011839907520e8c07d823f002a043c1d581110802072c14183470792001c1828091009a03540c882f9040203ba00ac15301f608fc1d5809f08020a0c1e4834106960a8c04a82e906120c54097813d01aa038c072802b0322059c03a400b800a01241044005801201ac1d18379026a0ea4002835d015603ec11f804f043a04cc01783ab063e0c6c12a82a301420b84194828101d2002c131400580d60de41d4839d08460e8c091839907da0014051819103fa01141d54009804200241d3805f079e03f2004c02100d60e8c01a804b007e005400483cf007d005603183cf0166030c00a811e807f108c1d4800306f2011c049800f04f209a41ce803f039a00ec06e819107120c04183830502260b9c16883130732047403c81cf010a02bc05481a2809700d4010828b00960ccc08c810b0105012e08a8072806b04c40138056804b026c04b802c8043008409d813506f2000c01a40218756009405880fd078a0082012c06b07460094138804b017e0f3a025c13706f2014c06b402586ba0e8c012821d004e0de403581290752013c1ce80d302720e62012c02706f20e8c03580b706ba0ea40c9823b009e07f402581d101260a4c1a6834706920b4418d832b062e080c1ff80af023601ec0c0802505aa0bd40b4404b8752013c0fe81b90476012c18e40b7873a009c1bc80b7073204a4211813987520e240028191008a07f405140b7804e02da091c12901a7044c1c4405383a2034a021c04300a501ae211806b01930f1412c406b80d60ea205fc10b0179014e029800680e7011c039407d817e047c026807d033901ce14e829f0272048c064817a80bf017c039413f859a068c144813e81cf037c0738174828f01bc1e7810b04b201ba083c107024d039e0738140817b036c05e4103821a01da06bc04901ae082203bc07702050206040836481af035c1b24115822a0d9204bc09706c901fe03f836480fb01f41b2405380a60d9204dc09b06c9010e0218364809301241b241438542067a0a0c2ab075904ae15783ac824f0ab41d6411782aa0eb2082c1050759041e0ac83ac81ff056c1d640d983da0eb205cc107075902d606c83ac80bf0acc1d6404785620eb2017c21d008d009e00183a8802302e41f68423056e009c017839d0396108c1cc8005032200440b28117016a0f92013c027075500be2118135005e017a07ec0b1075103de0bc83ac81c3055c1d6400d81c200341eb402382860d92005c00b004503ce0b083ac81df06c414740e782ee0eb206ec19701a903260eb836480bb02640c3805c818b057416340b7822602da05cc113021a02de1f6837880ab01541b240b180e20e9a025c04b06c9009e11780268143087405c404d809a093a042c28705f501d60f0826d034a0214196407381fa039a038c42303ca08c4058827a808b0a0c0e5832e807f00141c6401582160f5c026835a8013042c20d835a8007108c0048003007e0f52004c003009a108a001c0b308460824004810b0746030c001822f018a05ba004c003073a0f0c10480ef01860eac20d835d0732054c141812b01920d04174813d07ea0d1c18d81cb0412035c09381e5074e0d94049807100e601d41e480f301fe03dc16d82d907ae002406e821b059202840ff400384e201bc1d68015051604ac001810f008a06e42114015802a02dc20e40158256014400a81b90186000c0ce412b824e055413c815f0845049e138806f0759037606e836e81cf10841b740b7816e0dba033c06706dd00c60738030824b039c12840eb81d60dba091c24706dd04560a6836e8213039c084410381ce054207ec24b06dd03be0a0836e81af051c1b740cf846a0682061c14906dd02f61f8835e8007000c1b7409f873a072c1d540038836027c1ae81b903f2013c20880d70306000c0cc81ed0351027e02a809e8107020c1cb40bb81fa0ff204ec119025602ea047c0f1004d02260e0808f032901ae138806f00bf03bc1d64047847e0c441938086802f05b40618016802302240644005878a0e7c00281b707510016002839f00be048c0084005873e017c0028187067a06ac035817f013a07da002c39f000a03540814005873e017c05e810b029e049c0678117022a035c0028273024a0cec0ef8315066a06b40238006835b0f6c1b0410380be02f406b82d281df057c0aa827881bb006c20540058436088410f83a70746045406e8007000a0f3a06ec111079d03561e583a8818306fc0ca4099813a0264016408b831e0632002c0c1000a006c063810b01ba040c06a406d81ea0304106800d0026031c0c4806d011603bc202417182e20a6a0d1c07300ea))) (q (q (ReplayFast.packedGroup 4 0x1e00e83cf000a002402580b3001600cc0118185017a014c08880cd000e004c026804300ba033a017c23501bd009607c80b501e6039a002c3a9004a0f3c05e810d003a002402b804b005e02cc00580330062044400f802b019a001c0bd8055009a010c0cd8109052a00a40024025879e007401980bd009602cc005800900a60444066800700aa006c026819b004a010c086807701d5009601181850092009408f8065046a069c06f40338172011200ec0090039002e059803c80130024027800f0066002a022c0d10089002602d80090021016e007805a802300441bc405b813a002a000c0ed00010046008800080af019c0004017802e000202ac06d0001014e0c48000809b031c000404b81ea0002022c14b000100f601e800080870294000403f83f2000201dc101000100e6030800080330064000403782de000201ac26f000100be0f98000805b0f84000402b848a0002011c20d000100860b58000803f09340004015845e0002007c1450001002e1bc8009800203d420183d68003051c000400581b204aa000c00b02160964005800500120004212810300810006211800f001203f41d1800b000a01ac1d48047025a04341cc83c301f6024c0a9816305e20cac177831905ba0bb419082e9039a08fc0fe8311043a032c10180a7015a) (ReplayFast.packedGroup 3 0x6c000807f002d000e0028271000601bc023802c800700141388003025a01bc08b4003800a001c00180f100e20024211812d028609ec0b980b30016037c01d8037020a00840924007802200160078005000e0074006801f021a106c1af8013006a002a009c0e1002600940c580f70256050401480b9031e02640c6400d800e0e5420d835f001a0f04013802300ee0102011c007072a04341e0400d800e106c1af801d000a007c024804b0166002c020803300ba008c0068175030a00ba00fc00700b100760378007800a001c1e780c50016007c015801d01c200cc086817b031603dc0958029011a022a009c01f02e1)) (q (ReplayFast.packedGroup 1 0xe00180190845000601b8423000a001c02880b3023e0f5c01c82990001001600280078666108c01f8010800b0324211802700a20104086807707ae) (ReplayFast.packedGroup 0 0x2810b000e0014059801500060002003c0c90751001606480110751))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2487037 : (runProg 5 (evenMask 217) (s2487037,get4 s2487037 0) p2487037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  intro h28 h30 h32 h36 h44 h58 h59 h64 h84 h89 h92 h96 h100 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2487037 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2551,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z700,(R u57 Z3111 57),Z700,Z700⟩,⟨(R u84 Z1209 84),Z3707,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u37 Z1912 37),Z4029,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z264,Z2652,Z264,Z264⟩,⟨(R u1 Z817 1),Z3211,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1341,Z3784,Z1341,Z1341⟩,⟨(R (R Z2168 u105 105) u122 122),(R (R Z4107 u36 36) u100 100),(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨Z470,Z2768,Z470,Z470⟩,⟨(R u84 Z905 84),Z3304,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1531,Z3873,Z1531,Z1531⟩,(R u101 Z2317 101)⟩,⟨⟨(R Z545 u67 67),(R Z2881 u64 64),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R u84 Z1022 84) u92 92),Z3534,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3962,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2383⟩⟩,⟨⟨⟨Z35,(R Z2567 u58 58),Z35,Z35⟩,⟨(R u7 Z723 7),(R u57 Z3124 57),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1232 u96 96),Z3716,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2025,(R (R Z4038 u36 36) u100 100),Z2025,Z2025⟩⟩,⟨⟨(R u71 Z320 71),(R u84 Z2680 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z873,(R (R Z3236 u59 59) u64 64),Z873,Z873⟩,⟨(R u32 (R u28 Z1395 28) 32),Z3828,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R Z2217 u105 105) u123 123),(R (R Z4111 u36 36) u100 100),(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨Z478,Z2790,Z478,Z478⟩,⟨Z917,Z3321,Z917,Z917⟩,⟨Z1544,Z3877,Z1544,Z1544⟩,Z2340⟩,⟨⟨(R Z596 u92 92),(R u57 Z2923 57),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1102 u30 30),Z3589,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3974,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,Z2414⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z758,(R (R (R Z3181 u30 30) u58 58) u64 64),Z758,Z758⟩,⟨(R u121 (R u89 Z1271 89) 121),Z3759,(R u121 (R u89 Z1271 89) 121),(R u121 (R u89 Z1271 89) 121)⟩,⟨(R u57 Z2067 57),Z4045,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨(R u71 Z366 71),(R u84 Z2691 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z891 84),Z3291,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3835,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2252,Z4134,Z2252,Z2252⟩⟩,⟨⟨Z482,Z2803,Z482,Z482⟩,⟨(R u84 Z950 84),Z3339,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1550 u96 96),Z3881,(R Z1550 u96 96),(R Z1550 u96 96)⟩,Z2345⟩,⟨⟨Z602,Z3052,Z602,Z602⟩,⟨(R u71 Z1163 71),Z3617,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1761 u97 97) u100 100),Z4008,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2435⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z2644 u113 113) u123 123),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z791,Z3204,Z791,Z791⟩,⟨Z1288,Z3776,Z1288,Z1288⟩,⟨Z2156,(R (R Z4053 u36 36) u100 100),Z2156,Z2156⟩⟩,⟨⟨Z447,Z2754,Z447,Z447⟩,⟨(R u84 Z901 84),Z3296,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u28 Z1410 28),Z3861,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2265,Z4138,Z2265,Z2265⟩⟩,⟨⟨Z522,Z2813,Z522,Z522⟩,⟨(R (R u84 Z1017 84) u92 92),Z3384,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1597,Z3886,Z1597,Z1597⟩,Z2369⟩,⟨⟨(R Z675 u30 30),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u32 Z1196 32),Z3661,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z4022 u36 36) u100 100),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,(R (R Z2461 u44 44) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2562 u58 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z703,(R u57 Z3112 57),Z703,Z703⟩,⟨(R u84 Z1215 84),Z3708,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u101 Z1936 101),Z4030,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R Z269 u5 5),Z2658,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u1 Z830 1),(R (R Z3232 u59 59) u64 64),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u89 Z1378 89),Z3787,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z4108 u36 36) u100 100),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩⟩,⟨⟨Z472,Z2771,Z472,Z472⟩,⟨(R u84 Z906 84),Z3307,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1532,Z3874,Z1532,Z1532⟩,Z2329⟩,⟨⟨Z546,(R Z2885 u64 64),Z546,Z546⟩,⟨Z1025,Z3566,Z1025,Z1025⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3963,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2388⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z2589 u113 113) u122 122),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z736 71),Z3158,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 (R u89 Z1265 89) 121),Z3719,(R u121 (R u89 Z1265 89) 121),(R u121 (R u89 Z1265 89) 121)⟩,⟨Z2031,Z4041,Z2031,Z2031⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z2682 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z882,(R (R Z3258 u123 123) u125 125),Z882,Z882⟩,⟨(R u28 Z1397 28),Z3829,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2219 u105 105) u123 123),(R (R Z4112 u36 36) u100 100),(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨Z479,Z2794,Z479,Z479⟩,⟨Z935,Z3322,Z935,Z935⟩,⟨Z1545,Z3878,Z1545,Z1545⟩,Z2341⟩,⟨⟨(R Z597 u92 92),(R u57 Z2924 57),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1117,Z3596,Z1117,Z1117⟩,⟨Z1757,Z3975,Z1757,Z1757⟩,Z2415⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2616 u59 59),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u32 Z774 32),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u121 (R u89 Z1274 89) 121),Z3760,(R u121 (R u89 Z1274 89) 121),(R u121 (R u89 Z1274 89) 121)⟩,⟨Z2117,Z4046,Z2117,Z2117⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z2719 37),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z892 84),Z3292,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u28 Z1404 28),Z3837,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2253,Z4135,Z2253,Z2253⟩⟩,⟨⟨Z483,Z2806,Z483,Z483⟩,⟨(R u84 Z952 84),Z3372,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u32 Z1554 32),Z3882,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2348⟩,⟨⟨Z605,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z605,Z605⟩,⟨Z1182,Z3620,Z1182,Z1182⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z4009,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39)⟩,(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z2647,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z795,(R (R Z3205 u122 122) u125 125),Z795,Z795⟩,⟨(R u28 Z1302 28),Z3778,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2164 u105 105) u122 122),Z4060,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨Z459,Z2764,Z459,Z459⟩,⟨(R u84 Z902 84),Z3298,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z3863,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2268,Z4141,Z2268,Z2268⟩⟩,⟨⟨Z525,Z2837,Z525,Z525⟩,⟨(R (R u84 Z1018 84) u92 92),Z3385,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1598,Z3943,Z1598,Z1598⟩,Z2374⟩,⟨⟨(R Z678 u30 30),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u32 Z1197 32),Z3663,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z4025,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2563 u58 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z710 7),(R u57 Z3118 57),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1220 84),Z3710,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u101 Z1937 101),Z4031,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R Z270 u5 5),Z2675,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z864,(R (R Z3233 u59 59) u64 64),Z864,Z864⟩,⟨(R u89 Z1381 89),Z3791,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z4109 u36 36) u100 100),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩⟩,⟨⟨Z476,Z2784,Z476,Z476⟩,⟨Z907,(R Z3314 u96 96),Z907,Z907⟩,⟨Z1533,Z3875,Z1533,Z1533⟩,Z2330⟩,⟨⟨(R Z593 u92 92),Z2889,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1032,Z3568,Z1032,Z1032⟩,⟨Z1712,(R (R Z3968 u36 36) u100 100),Z1712,Z1712⟩,Z2389⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2591 u113 113) u122 122),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z739 71),(R (R Z3179 u58 58) u64 64),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 (R u89 Z1268 89) 121),Z3722,(R u121 (R u89 Z1268 89) 121),(R u121 (R u89 Z1268 89) 121)⟩,⟨(R (R Z2034 u36 36) u39 39),Z4042,(R (R Z2034 u36 36) u39 39),(R (R Z2034 u36 36) u39 39)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u84 Z2686 84),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z883,(R (R Z3259 u123 123) u125 125),Z883,Z883⟩,⟨(R u28 Z1398 28),Z3830,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2220 u105 105) u123 123),(R (R Z4113 u36 36) u100 100),(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨Z480,Z2796,Z480,Z480⟩,⟨(R u84 Z947 84),Z3333,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1546,Z3879,Z1546,Z1546⟩,Z2342⟩,⟨⟨(R Z598 u92 92),(R u57 Z2926 57),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u7 Z1149 7),Z3614,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1758,Z3976,Z1758,Z1758⟩,Z2420⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z2641 u113 113) u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z778 32),Z3199,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u121 (R u89 Z1276 89) 121),Z3762,(R u121 (R u89 Z1276 89) 121),(R u121 (R u89 Z1276 89) 121)⟩,⟨(R (R Z2138 u44 44) u58 58),Z4047,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z2729 101),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z894 84),Z3293,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z3854,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2256,Z4136,Z2256,Z2256⟩⟩,⟨⟨Z485,Z2807,Z485,Z485⟩,⟨(R Z969 u67 67),Z3375,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u32 Z1557 32),Z3883,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2358⟩,⟨⟨Z609,Z3095,Z609,Z609⟩,⟨(R u32 Z1184 32),Z3635,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z4011,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,(R (R Z2458 u44 44) u64 64)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z2648,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z802,(R (R Z3206 u122 122) u125 125),Z802,Z802⟩,⟨(R (R (R Z1313 u25 25) u30 30) u58 58),Z3780,(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R (R Z1313 u25 25) u30 30) u58 58)⟩,⟨(R (R Z2166 u105 105) u122 122),(R (R Z4105 u36 36) u100 100),(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨Z467,Z2765,Z467,Z467⟩,⟨(R u84 Z903 84),Z3301,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1469 u25 25) u30 30),Z3866,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨(R Z2270 u100 100),Z4142,(R Z2270 u100 100),(R Z2270 u100 100)⟩⟩,⟨⟨Z526,Z2843,Z526,Z526⟩,⟨(R (R u84 Z1020 84) u92 92),Z3452,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1600 u96 96),(R (R Z3948 u36 36) u100 100),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2379⟩,⟨⟨Z694,(R (R Z3104 u92 92) u122 122),Z694,Z694⟩,⟨Z1198,Z3665,Z1198,Z1198⟩,⟨(R u37 Z1906 37),Z4026,(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u57 Z2490 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z2566 u58 58),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u7 Z722 7),(R u57 Z3123 57),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1227 84),Z3715,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u101 Z1939 101),Z4032,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u84 Z2677 84),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z871,(R (R Z3234 u59 59) u64 64),Z871,Z871⟩,⟨(R (R Z1392 u92 92) u123 123),Z3827,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2205,(R (R Z4110 u36 36) u100 100),Z2205,Z2205⟩⟩,⟨⟨Z477,Z2788,Z477,Z477⟩,⟨Z910,Z3319,Z910,Z910⟩,⟨Z1543,Z3876,Z1543,Z1543⟩,Z2333⟩,⟨⟨(R Z595 u92 92),Z2900,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1076,Z3570,Z1076,Z1076⟩,⟨Z1729,Z3971,Z1729,Z1729⟩,Z2411⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2592 u113 113) u122 122),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z746 71),(R (R (R Z3180 u30 30) u58 58) u64 64),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 (R u89 Z1270 89) 121),Z3758,(R u121 (R u89 Z1270 89) 121),(R u121 (R u89 Z1270 89) 121)⟩,⟨(R (R Z2060 u100 100) u103 103),Z4044,(R (R Z2060 u100 100) u103 103),(R (R Z2060 u100 100) u103 103)⟩⟩,⟨⟨(R u7 Z343 7),(R u84 Z2688 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z884,(R (R Z3260 u123 123) u125 125),Z884,Z884⟩,⟨(R u32 (R u28 Z1400 28) 32),Z3833,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2222 u105 105) u123 123),Z4132,(R (R Z2222 u105 105) u123 123),(R (R Z2222 u105 105) u123 123)⟩⟩,⟨⟨Z481,Z2797,Z481,Z481⟩,⟨(R u84 Z948 84),Z3335,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1548 u96 96),Z3880,(R Z1548 u96 96),(R Z1548 u96 96)⟩,Z2344⟩,⟨⟨Z599,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z599,Z599⟩,⟨(R u71 Z1161 71),Z3615,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z4005 u36 36) u100 100),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R Z2430 u103 103)⟩⟩,⟨⟨⟨Z87,(R (R Z2642 u113 113) u123 123),Z87,Z87⟩,⟨Z785,Z3200,Z785,Z785⟩,⟨(R u121 (R u89 Z1277 89) 121),Z3763,(R u121 (R u89 Z1277 89) 121),(R u121 (R u89 Z1277 89) 121)⟩,⟨(R (R Z2140 u44 44) u58 58),Z4048,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩,⟨⟨Z440,Z2753,Z440,Z440⟩,⟨Z895,Z3295,Z895,Z895⟩,⟨(R u32 (R u28 Z1407 28) 32),Z3860,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2259,Z4137,Z2259,Z2259⟩⟩,⟨⟨Z493,Z2811,Z493,Z493⟩,⟨(R u84 Z1000 84),Z3382,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u32 Z1560 32),Z3885,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2365⟩,⟨⟨Z652,(R (R (R Z3100 u92 92) u122 122) u123 123),Z652,Z652⟩,⟨(R u32 Z1191 32),Z3645,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z4017,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,(R (R Z2460 u44 44) u64 64)⟩⟩,⟨⟨⟨Z247,Z2649,Z247,Z247⟩,⟨(R Z808 u96 96),(R (R Z3207 u122 122) u125 125),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1340 u92 92) u122 122),Z3783,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2167 u105 105) u122 122),(R (R Z4106 u36 36) u100 100),(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨Z469,Z2766,Z469,Z469⟩,⟨(R u84 Z904 84),Z3302,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1470 u25 25) u30 30),Z3868,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u101 Z2304 101),Z4143,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩,⟨⟨Z529,Z2850,Z529,Z529⟩,⟨(R (R u84 Z1021 84) u92 92),Z3458,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1603 u96 96),Z3957,(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2382⟩,⟨⟨Z698,(R u57 Z3106 57),Z698,Z698⟩,⟨(R u32 Z1202 32),Z3689,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u37 Z1907 37),Z4028,(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u57 Z2493 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2487037 ok2487037)
