import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1695879) (lf 548883) (lf 548883)) (lf 3020234789) (lf 117111747289221) (lf 974947)) (node (node (lf 918828891648401540) (lf 139649520484396) (lf 918828891648401540) (lf 918828891648401540)) (lf 129205167055019) (lf 8043744303020015894674) (lf 17114587327)) (node (lf 47830433718291) (lf 3691405331) (lf 14698569883) (lf 3359031)) (node (lf 8117288054694580748428) (lf 8388976669) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 876621) (lf 137454121795762)) (node (node (lf 3288473609) (lf 13893058618) (lf 3288473609) (lf 3288473609)) (lf 1062944631225090188) (lf 990910679573217476) (lf 3482023)) (node (lf 118209782210711) (lf 11437512784544503578662) (lf 139103053766813) (lf 3473729)) (node (lf 10805829783) (lf 96114251527134608856825886) (lf 1925227) (lf 3408241))) (node (node (node (lf 319495) (lf 13087506460) (lf 319495) (lf 319495)) (lf 6715398561535624495238) (lf 12249124504285601103884) (lf 8523833451)) (node (node (lf 82814444134824463330082835) (lf 1695939) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 122609976533143) (lf 3227927)) (node (lf 84122774184073) (lf 101717107875993) (lf 140202699579551) (lf 3260747)) (node (lf 4362346525) (lf 9371806279240076607646) (lf 893005) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 116559507521576) (lf 84122371432581) (lf 84122371432581)) (lf 97318121824393) (lf 1958095) (lf 16980599005)) (node (node (lf 5704491029) (lf 15436734566) (lf 5704491029) (lf 5704491029)) (lf 97318524526761) (lf 729113) (lf 3375401)) (node (lf 10404368998033204142098) (lf 855786745484361882) (lf 7181492323) (lf 3490135)) (node (lf 2617548835) (lf 1597507) (lf 69826438324327) (lf 10469212167)))) (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 1630279) (lf 1007699)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 1417261) (lf 46734814781461) (lf 2072769)) (node (lf 47832446984211) (lf 12282388643) (lf 8389369947) (lf 3506487)) (node (lf 990879889489035404) (lf 69823350956091) (lf 128108608643271) (lf 3506533))) (node (node (node (lf 11074084997) (lf 13892780056) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 1794253) (lf 7986798679)) (node (node (lf 11879456909) (lf 138550948364346) (lf 11879456909) (lf 11879456909)) (lf 4228259887) (lf 990910679573102740) (lf 3227913)) (node (lf 1253401) (lf 105015777091735) (lf 139103053652125) (lf 3211591)) (node (lf 12819095707) (lf 140200686117051) (lf 15906726115) (lf 3506545))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 22542605918217) (lf 15906480325) (lf 16980599019)) (node (node (lf 10403111059) (lf 14362894422) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 3424537)) (node (lf 119307817394327) (lf 12953526441) (lf 6376104025) (lf 3227987)) (node (lf 4362346513) (lf 35738356162593) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 684626317392527492) (lf 139649252048936) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034123428) (lf 5839167571) (lf 69827243663455)) (node (node (lf 117108257235091) (lf 17047347326) (lf 117108257235091) (lf 117108257235091)) (lf 97318390276241) (lf 14564368537) (lf 3506473)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 15772442787) (lf 3178845)) (node (lf 11208532131) (lf 811075) (lf 140203773485231) (lf 11543085063)))) (node (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1035941177349128326) (lf 679987)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (lf 95119232770189) (lf 12544200349672429731860) (lf 3195139)) (node (lf 84023517546408279781031942) (lf 837769598262853778) (lf 6241820701) (lf 3244349)) (node (lf 6375612447) (lf 69823350956079) (lf 131407143526567) (lf 3424615))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 100616656707747) (lf 1794243) (lf 1908921)) (node (node (lf 14027071633) (lf 12885549120) (lf 14027071633) (lf 14027071633)) (lf 7449468967) (lf 52232641372183) (lf 3244303)) (node (lf 18143619768329) (lf 855785096552530086) (lf 6376087639) (lf 3408201)) (node (lf 14966841503) (lf 105015911309471) (lf 16040943787) (lf 3424627))) (node (node (node (lf 22541666164741) (lf 94569274638376) (lf 22541666164741) (lf 22541666164741)) (lf 1333091880732508196) (lf 8707854109071898083468) (lf 17114816731)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (lf 3288703017) (lf 5973401685) (lf 3195163)) (node (lf 6789122479188201341064) (lf 1531963) (lf 1585318752055656480) (lf 3424597)) (node (lf 106113677910169) (lf 106115691389089) (lf 130307833036972) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 11543273516) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 5839151123) (lf 69826975096895)) (node (node (lf 117108257235077) (lf 139652204838996) (lf 117108257235077) (lf 117108257235077)) (lf 864788446912512144) (lf 6241869907) (lf 3309867)) (node (lf 1286173) (lf 483357) (lf 6644342821) (lf 3342687)) (node (lf 11476983971) (lf 1859779) (lf 1144045712428351662) (lf 12482723847)))) (node (node (node (node (lf 1089541) (lf 92369177608216) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 180324605132808) (lf 2056371)) (node (node (lf 1695919) (lf 105565599039546) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 121510599237843) (lf 3326211)) (node (lf 100615985504407) (lf 1499191) (lf 68725718556749) (lf 3350935)) (node (lf 6375596055) (lf 69823216705567) (lf 1071984270166769830) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 1679437) (lf 2056315)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 103367511405016791359471638) (lf 3358995)) (node (lf 10330573011789929414664) (lf 855784546461073558) (lf 8523603999) (lf 3539273)) (node (lf 2214846489) (lf 140200551833775) (lf 893035) (lf 3252619))) (node (node (node (lf 1677860873) (lf 11274838056) (lf 1677860873) (lf 1677860873)) (lf 101716168335525) (lf 909391) (lf 9372081034554964132026)) (node (node (lf 1946361877) (lf 14228774996) (lf 1946361877) (lf 1946361877)) (lf 4362477609) (lf 5973401625) (lf 3359011)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 1859683) (lf 3359063)) (node (lf 106113677861009) (lf 12953526449) (lf 8523735147) (lf 3506559))) (node (node (node (lf 95118293049477) (lf 116559775957036) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380318609451) (lf 14295916691) (lf 14093884496544902398014)) (node (node (lf 954848892909928580) (lf 138553901154406) (lf 954848892909928580) (lf 954848892909928580)) (lf 417827) (lf 16846135515) (lf 3424565)) (node (lf 121506572230805) (lf 1024065) (lf 195719646969892) (lf 3473761)) (node (lf 1351717) (lf 696389) (lf 202317522370608) (lf 1105987))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14227767303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 116561924366530) (lf 974931)) (node (node (lf 385041) (lf 102266795671606) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 1744981) (lf 1148555359906676926)) (node (lf 30238650343447) (lf 3959840803) (lf 9224371956933029675162) (lf 3408183)) (node (lf 990879889489084564) (lf 11658900736126495326236) (lf 13208400242012121219142) (lf 3391845))) (node (node (node (lf 4630814725) (lf 10201096216) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 12175328519692063703106) (lf 8523800679)) (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 990910679573217428) (lf 3514795)) (node (lf 6715326495144419672198) (lf 11437512784544503578646) (lf 139103053717709) (lf 3506497)) (node (lf 12819112095) (lf 106115691405495) (lf 7449976939) (lf 3441009))) (node (node (node (lf 581639) (lf 10469629980) (lf 581639) (lf 581639)) (lf 8486285992611741450374) (lf 14832771277) (lf 8523833435)) (node (node (lf 10134659219) (lf 14227767363) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 999917878962176198) (lf 3277079)) (node (lf 101715094462613) (lf 12416639145) (lf 1004422578034032798) (lf 3293515)) (node (lf 35736342700049) (lf 1581121) (lf 892973) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 128104447402121) (lf 14027440332) (lf 16980484317)) (node (node (lf 5704425477) (lf 16912449615) (lf 5704425477) (lf 5704425477)) (lf 106114751783085) (lf 14564384981) (lf 3408169)) (node (lf 10404369013426501156891) (lf 1126004372998078634) (lf 6913024035) (lf 3539287)) (node (lf 3422871587) (lf 565315) (lf 69826438324271) (lf 10470088732)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (lf 368677) (lf 6912925767) (lf 1007667)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 97318390292645) (lf 48933972254741) (lf 17047716032)) (node (lf 47832447049751) (lf 12282388627) (lf 6241869853) (lf 3522871)) (node (lf 1302559) (lf 35738356211759) (lf 128108608643239) (lf 3539301))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 1925325) (lf 7986798647)) (node (node (lf 10805715081) (lf 139650460008506) (lf 10805715081) (lf 10805715081)) (lf 7449485359) (lf 1761367) (lf 3260685)) (node (lf 18143619768341) (lf 100617327796375) (lf 1135028616763703500) (lf 3227975)) (node (lf 14966579355) (lf 106115691372719) (lf 15906726059) (lf 3539313))) (node (node (node (lf 1630343) (lf 126454307012636) (lf 1630343) (lf 1630343)) (lf 26940786663433) (lf 13758931085) (lf 16980599003)) (node (node (lf 14161207443) (lf 15435874371) (lf 14161207443) (lf 14161207443)) (lf 1450033) (lf 999917328870719638) (lf 3473689)) (node (lf 119307280507017) (lf 12953526425) (lf 6376103969) (lf 3277139)) (node (lf 87045020344130017658339344) (lf 4362477601) (lf 139104127393965) (lf 3506557))) (node (node (node (lf 756683911430455428) (lf 100067101294636) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560081976655523119240) (lf 6107603027) (lf 69827243663423)) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766673) (lf 119311374647448) (lf 3522857)) (node (lf 102815008776339) (lf 9224227823600260169882) (lf 1053968771877191842) (lf 3211615)) (node (lf 11476967587) (lf 1614019) (lf 140203773452463) (lf 11543830572)))) (node (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (lf 94569275629730) (lf 4765294601) (lf 13651140118577370775602)) (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 12544182333624451366932) (lf 3227907)) (node (lf 87421443301523) (lf 417829) (lf 8389369933) (lf 3277117)) (node (lf 2080595991) (lf 69823350956063) (lf 1071984270166999238) (lf 3457383))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 127004935774371) (lf 1925315) (lf 1777849)) (node (node (lf 14027202705) (lf 13893107776) (lf 14027202705) (lf 14027202705)) (lf 7449600047) (lf 65427317907479) (lf 3260687)) (node (lf 18143619751945) (lf 855785096552530070) (lf 8523604059) (lf 3424585)) (node (lf 1318945) (lf 140200551866551) (lf 15772442795) (lf 3473779))) (node (node (node (lf 1677795333) (lf 100066832859176) (lf 1677795333) (lf 1677795333)) (lf 1333088032240467976) (lf 1695823) (lf 17114816699)) (node (node (lf 1677893651) (lf 17046683715) (lf 1677893651) (lf 1677893651)) (lf 4362477613) (lf 48934106603545) (lf 3277083)) (node (lf 7969714099905612644488) (lf 4228341803) (lf 193520355475488) (lf 3473749)) (node (lf 88521223381137) (lf 12953575609) (lf 138554371571884) (lf 3408255))) (node (node (node (lf 95117487743109) (lf 13087637548) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 102157552558725185994768402) (lf 69826438225983)) (node (node (lf 117108525670533) (lf 126458199326806) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 104576584825608357357961242) (lf 3178801)) (node (lf 88521223397525) (lf 1024059) (lf 7315431461) (lf 3375457)) (node (lf 15235080355) (lf 1613893) (lf 7449976881) (lf 12483354682)))) (node (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (lf 25841275035683) (lf 1477229060987322376) (lf 1859795)) (node (node (lf 927837191354318982) (lf 12482797626) (lf 927837191354318982) (lf 927837191354318982)) (lf 792728653582860428) (lf 119311307530389) (lf 3350935)) (node (lf 118208171548823) (lf 34638307581975) (lf 105181121517887267174711324) (lf 3375425)) (node (lf 6375858207) (lf 69823216672815) (lf 1071983720075411622) (lf 3391851))) (node (node (node (lf 1105927) (lf 102265050841116) (lf 1105927) (lf 1105927)) (lf 127005338427555) (lf 6241755205) (lf 8523849851)) (node (node (lf 1812127763) (lf 138551351017536) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 103367511432038939215052822) (lf 3391763)) (node (lf 10330573015638421454856) (lf 106115288719529) (lf 105785658223678075989245982) (lf 3162443)) (node (lf 4362346527) (lf 140200551833759) (lf 8389501035) (lf 3449251))) (node (node (node (lf 2751602697) (lf 13087604776) (lf 2751602697) (lf 2751602697)) (lf 92919941079177) (lf 1712335) (lf 2072701)) (node (node (lf 46731190542357) (lf 14362001487) (lf 46731190542357) (lf 46731190542357)) (lf 3288670225) (lf 729173) (lf 3211559)) (node (lf 7969822190145161560200) (lf 138001528610971) (lf 843875) (lf 3408215)) (node (lf 864779649745649808) (lf 12953526433) (lf 8523735143) (lf 3539327))) (node (node (node (lf 112710479093893) (lf 117659287601196) (lf 112710479093893) (lf 112710479093893)) (lf 102816082665643) (lf 14698602707) (lf 14093884496544365527102)) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (lf 417811) (lf 14832853147) (lf 3473717)) (node (lf 121506572230797) (lf 368669) (lf 1603340847549022244) (lf 3490145)) (node (lf 2751766563) (lf 565253) (lf 24696963120) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 2751766533) (lf 112163408068740) (lf 974899)) (node (node (lf 647185) (lf 105565330604086) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 51132995625029) (lf 2089213)) (node (lf 47830836387863) (lf 3959840787) (lf 1810525) (lf 3424567)) (node (lf 990879889489084556) (lf 1564735) (lf 13208400242012121219110) (lf 3424613))) (node (node (node (lf 9463472261) (lf 13087473688) (lf 9463472261) (lf 9463472261)) (lf 56628540137507) (lf 1695949) (lf 8523800663)) (node (node (lf 9731940489) (lf 117660227125306) (lf 9731940489) (lf 9731940489)) (lf 1433647) (lf 972894631594852500) (lf 3547567)) (node (lf 7895918115861830975622) (lf 11437512780695877238806) (lf 121510330736797) (lf 3522881)) (node (lf 14966595743) (lf 106115691405487) (lf 109412288176133265261609002) (lf 3457393))) (node (node (node (lf 1122439) (lf 13892812828) (lf 1122439) (lf 1122439)) (lf 8486322024707295297670) (lf 15906513101) (lf 8523833403)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 999917878962176150) (lf 3375385)) (node (lf 119307280507029) (lf 12416639129) (lf 1144036915530023070) (lf 3342667)) (node (lf 2214797329) (lf 4362592305) (lf 8389501005) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 128104447385737) (lf 14027440272) (lf 139105000063196)) (node (node (lf 83418980732527781374738436) (lf 16913129596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783081) (lf 119311441764505) (lf 3424553)) (node (lf 102815008792731) (lf 1126004372998078618) (lf 15772475619) (lf 3359067)) (node (lf 6644097059) (lf 581699) (lf 140203773485287) (lf 11274616839)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 303109) (lf 98531217821735768159698950) (lf 811091)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 51132995510293) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 12550824099) (lf 6241820749) (lf 3359035)) (node (lf 2214846487) (lf 35738356211743) (lf 131407277777095) (lf 3359079))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (lf 88859811120685952352403462) (lf 1794255) (lf 7986667575)) (node (node (lf 11879456905) (lf 12885450816) (lf 11879456905) (lf 11879456905)) (lf 4228243499) (lf 47834326425623) (lf 3162383)) (node (lf 13745439023113) (lf 105015642742935) (lf 995415378645057692) (lf 3342663)) (node (lf 12819095703) (lf 106115691372703) (lf 16040943843) (lf 3359091))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 15906611405) (lf 16980598971)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 1777753) (lf 3490073)) (node (lf 101715094446217) (lf 12416524441) (lf 6376071201) (lf 3375445)) (node (lf 88521357631641) (lf 1441187619047604256) (lf 138554371817676) (lf 3539325))) (node (node (node (lf 756688309476966532) (lf 102266124582956) (lf 756688309476966532) (lf 756688309476966532)) (lf 8560118005452542083208) (lf 5704933395) (lf 69827243532351)) (node (node (lf 86321931657349) (lf 126458065109076) (lf 86321931657349) (lf 86321931657349)) (lf 106114751733905) (lf 1794139) (lf 3195179)) (node (lf 981871590655615122) (lf 532539) (lf 7315677253) (lf 3277151)) (node (lf 12013838499) (lf 1630403) (lf 1144045712696983758) (lf 12214255623)))) (node (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (lf 92370051022980) (lf 180325813108804) (lf 2056419)) (node (node (lf 1433759) (lf 138550679928886) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 12544200348022960848916) (lf 3252619)) (node (lf 100615582834835) (lf 303125) (lf 6241755165) (lf 3326269)) (node (lf 6375596059) (lf 69823216705591) (lf 1071984270166999206) (lf 3506535))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 100617059377319) (lf 1925339) (lf 15638143161)) (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702699) (lf 103367511432038939215151174) (lf 3293455)) (node (lf 10330320810210796666888) (lf 828762948696850582) (lf 8523604055) (lf 3457353)) (node (lf 2214846493) (lf 140200551866543) (lf 9224444023324234498218) (lf 3506547))) (node (node (node (lf 2751537157) (lf 102265856147496) (lf 2751537157) (lf 2751537157)) (lf 1333091880732508168) (lf 647239) (lf 16846250171)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 3288702993) (lf 729175) (lf 3522847)) (node (lf 7969822190145161576596) (lf 94905178124557991190806554) (lf 193520355442720) (lf 3490133)) (node (lf 106113677893785) (lf 12953575601) (lf 1957999) (lf 3441023))) (node (node (node (lf 95118293082253) (lf 11543371820) (lf 95118293082253) (lf 95118293082253)) (lf 10994520702001000833058) (lf 14430150867) (lf 14093884496544902529118)) (node (node (lf 702645114753925252) (lf 138552827412566) (lf 702645114753925252) (lf 702645114753925252)) (lf 450611) (lf 14967087323) (lf 3375413)) (node (lf 88521223397517) (lf 532525) (lf 195720318304324) (lf 3408225)) (node (lf 15235113123) (lf 5704884293) (lf 24696963180) (lf 12885426183)))) (node (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (lf 30239321546787) (lf 180325813108744) (lf 1859763)) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (lf 1062946280693907620) (lf 121510330785989) (lf 3416479)) (node (lf 118209782161559) (lf 65425170161703) (lf 139103053766869) (lf 3408193)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 15638257833) (lf 3285391))) (node (node (node (lf 73735) (lf 105563585773596) (lf 73735) (lf 73735)) (lf 127005875298467) (lf 7315497029) (lf 8389615707)) (node (node (lf 3422740499) (lf 139650862661696) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 119311441748167) (lf 3178773)) (node (lf 10330573015638421438472) (lf 106115288719513) (lf 140202699612375) (lf 3195211)) (node (lf 2214830105) (lf 9371810785588751483038) (lf 7315742765) (lf 3187075))) (node (node (node (lf 2751668233) (lf 11274936360) (lf 2751668233) (lf 2751668233)) (lf 128104447402149) (lf 1695943) (lf 8389501021)) (node (node (lf 1677893637) (lf 14362992726) (lf 1677893637) (lf 1677893637)) (lf 4362477585) (lf 5973385241) (lf 3227943)) (node (lf 1269787) (lf 102816351084699) (lf 876643) (lf 3424599)) (node (lf 864779649745617040) (lf 12953460897) (lf 7449927727) (lf 10200743943))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 102815948431523) (lf 14430134419) (lf 14093884494345342271550)) (node (node (lf 17044108140563) (lf 139654889193596) (lf 17044108140563) (lf 17044108140563)) (lf 3959873587) (lf 14967070931) (lf 3506485)) (node (lf 88521223348365) (lf 1024045) (lf 195720318058532) (lf 3514795)) (node (lf 2751766563) (lf 5704884293) (lf 24696946736) (lf 1695751))))) (node (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 335909) (lf 116561454579844) (lf 1007715)) (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 51132995624981) (lf 2089153)) (node (lf 47832447000599) (lf 12550856883) (lf 6241869909) (lf 3473719)) (node (lf 990878240020267148) (lf 35738356244535) (lf 13208400238163494748198) (lf 3457381))) (node (node (node (lf 10000343173) (lf 10201194520) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 1679555) (lf 8523800631)) (node (node (lf 10805715085) (lf 126456320278586) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 990909030104334484) (lf 3383707)) (node (lf 7896026205551422750854) (lf 11437512784544503480342) (lf 139103053717661) (lf 3547567)) (node (lf 10671579287) (lf 106115691405471) (lf 16040960235) (lf 3482023))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (lf 1384489) (lf 14832738501) (lf 17114833147)) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 972895731106496662) (lf 3408153)) (node (lf 88520954929289) (lf 106115288604825) (lf 1144036915261587614) (lf 3457357)) (node (lf 4362346521) (lf 4362592289) (lf 8389500973) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 138549740404776) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 1728595) (lf 2089087)) (node (node (lf 86321931657363) (lf 17046683727) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 14564384921) (lf 3457321)) (node (lf 102814874558611) (lf 1126004372998013082) (lf 15504007331) (lf 3490139)) (node (lf 87650737709102135901454371) (lf 680003) (lf 131407411994799) (lf 11275395112)))) (node (node (node (node (lf 1335431) (lf 16912449543) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 963883583311200390) (lf 811059)) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 12544200349672429731908) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 12550824083) (lf 8389369941) (lf 3195197)) (node (lf 4228128799) (lf 69823350956087) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 96218610196643) (lf 1925327) (lf 1908953)) (node (node (lf 11879587985) (lf 13087801408) (lf 11879587985) (lf 11879587985)) (lf 4228243495) (lf 65427317907527) (lf 3211535)) (node (lf 48929945346069) (lf 7010591510958326464662) (lf 1826911) (lf 3375433)) (node (lf 14966579351) (lf 105015911309487) (lf 16846282987) (lf 3391859))) (node (node (node (lf 1140924421) (lf 139648446742556) (lf 1140924421) (lf 1140924421)) (lf 10920688686960707141640) (lf 14832738445) (lf 17114816747)) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362477615) (lf 5973401685) (lf 3522841)) (node (lf 119309428072601) (lf 864792845495894168) (lf 193520355475544) (lf 3391829)) (node (lf 106113677910173) (lf 106115691389105) (lf 138554371817644) (lf 3359103))) (node (node (node (lf 9887652997286160605188) (lf 105564659515436) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 8560118009301034123400) (lf 6107619411) (lf 69826975227967)) (node (node (lf 117108525703317) (lf 138552693194836) (lf 117108525703317) (lf 117108525703317)) (lf 864788446912544912) (lf 6376104027) (lf 3244331)) (node (lf 981886983952621714) (lf 483373) (lf 7315677221) (lf 3318163)) (node (lf 15235063971) (lf 1728707) (lf 1144045712696787118) (lf 12214919222)))) (node (node (node (node (lf 873787397950718084) (lf 85772107743256) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569275629700) (lf 1477229060987322376) (lf 2056403)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (lf 130304007577765) (lf 12544200349672429617172) (lf 3285391)) (node (lf 118207768879251) (lf 169328146415636) (lf 8389369885) (lf 3277119)) (node (lf 4228112407) (lf 69823216705583) (lf 1044962122311188646) (lf 3539303))) (node (node (node (lf 13221798021) (lf 94568469331996) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 1053962173398220994) (lf 15571026104)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 103367511432038939215151126) (lf 3326223)) (node (lf 10330573015638421454868) (lf 855785096552431766) (lf 6376054815) (lf 3490121)) (node (lf 35736342749209) (lf 140200551866527) (lf 1941613) (lf 3539315))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732491784) (lf 778319) (lf 16846119099)) (node (node (lf 5704425491) (lf 14227767375) (lf 5704425491) (lf 5704425491)) (lf 35737416572945) (lf 5973401625) (lf 3178785)) (node (lf 7969822186296669536392) (lf 105015911276699) (lf 193520221224992) (lf 3539285)) (node (lf 106113677893777) (lf 12953575585) (lf 7449960551) (lf 3473791))) (node (node (node (lf 112711552868493) (lf 13892943916) (lf 112711552868493) (lf 112711552868493)) (lf 10994736874783114616866) (lf 14698586323) (lf 14093884496544902529086)) (node (node (lf 954846693886673028) (lf 139652339056726) (lf 954846693886673028) (lf 954846693886673028)) (lf 483379) (lf 14832853203) (lf 3391797)) (node (lf 121506840682651) (lf 532509) (lf 195720318304292) (lf 3440993)) (node (lf 8338730055520019054755) (lf 630853) (lf 202317522370608) (lf 12886007872)))) (node (node (node (node (lf 4630585349) (lf 102264782405656) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 180325813092360) (lf 1728691)) (node (node (lf 2214731785) (lf 12482895930) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907596) (lf 121510330785941) (lf 3449251)) (node (lf 118209782145171) (lf 11437260579116744491030) (lf 121510733455517) (lf 3440961)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 15638249640) (lf 3375473))) (node (node (node (lf 188423) (lf 10469531676) (lf 188423) (lf 188423)) (lf 127005875364007) (lf 7315628109) (lf 8389615675)) (node (node (lf 5570224147) (lf 1695811) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 119311441649815) (lf 3211543)) (node (lf 88520954929301) (lf 12953526455) (lf 122610245099679) (lf 3244363)) (node (lf 2214830097) (lf 9371810785588483047582) (lf 1024109) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 13892911144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716705222823) (lf 1827023) (lf 1711436586065690716)) (node (node (lf 5704458261) (lf 15435874383) (lf 5704458261) (lf 5704458261)) (lf 91880723694654925561987088) (lf 5973385241) (lf 3326247)) (node (lf 10404224882845128286226) (lf 138001260044443) (lf 811043) (lf 3473751)) (node (lf 1335331) (lf 869299194036617376) (lf 8523735087) (lf 10201653272))) (node (node (node (lf 918820095555379332) (lf 138550008840236) (lf 918820095555379332) (lf 918820095555379332)) (lf 129205167038635) (lf 14698569875) (lf 17114718399)) (node (lf 30238247673875) (lf 3691405347) (lf 14967070875) (lf 3522869)) (node (lf 720662262378037388) (lf 1024029) (lf 1892455) (lf 3539297)) (node (lf 303139) (lf 5704818693) (lf 1007735) (lf 1105999))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122630684890af12aa608b84c4954f11a42484aa588c211742cc499f86660cc408c899e954708d41984aa18baa19da54fc4f709ea130a54ec3ad0756026a4bcc049009616621ddc2ed12f10ee61dc83bb01352a6e23484b8953303ec2624a978fe6026a54ac0fb0a5e1312549c20f04fa0a6a548c27d03ed2a3e237853109692a3631d8678951701d40e9818895130a9c19046a98f721aa2543c40b0ebb105425a87590e5d1a7e34f875c950b060c0bf84f7089e14aa4c2c33b13092a0e26384c908f6151249ec4cd09b61354478893d11ed2a0647d862b112d29fe47b862d112d29f648f86e094f70de445e47458e8a108a53cc20704ad29de2ad89f1145e15da53ac5b70cc929ce17a832494e3149c2514981866a0ccc161898094df195410b4a6d8c36166a535c9870ae929a6287849094cf013452d4a658c121242531c10301fe1a52530c20714bf0bd418b4a2d87f228b252ec3170c2212424bec52f09951b9e4be86e694b7086412a4a598462255252bc1070c5a0c8a52ac3a702ca0d82529c40b0b0d294617582e30135243616f890d010d293e3c38574949b06f42ab49918cbe1e1e4c88786941713842ab46cf89c2282a364c7bb0d911a9635286ce8d5f1abc0434a4b8dee1cc2524c40b148f156c2c14a4581de13a42514a43835605ba520c07d05411a8635086e6947f172c5004a3d84720cc2372c7bb0dc9246612b83cd12321b9251dc1c7083e0f3451cc9190e6528de08f83348e7f1cfc2114a3592d6284a519c1c705b2017412b8a31827a24b637387a70d951d3e496874e945f1e0c3714a2d8ab615d2502c6490c8e18545024a2b823a131a514c6a10f0e289e1fc857c944b0d0c1994a23809a095a510c0df143f13740e3813693fb03244fe4a1d869a286e2738636942b038450a4a1987f2285e2bc860d092528562888a1389b62842507c6470c9a283c455496f87f225ba508c3f9092d283e1b686891179282e0de8a0a941b137c505c05d027928261a08332940f07e418b4a058b2e164c16285ee9407037c2494147828e099a3a0c23106611a5e21186970e81280603e82a293ff0af40f8828693fb069c0b746cd8efa1b324fdc27f054127e608e833493ef18ac111832093eb15d42be855b0416081c43e859d10a127ce01f8041064927c6111825093df0d8c1b08657034e05b24f6c22304a5279e28e89e68eb31f443ac4217860e0e8c1b242138426002410b49eb818a27a627d816c8d7b1acc3ce87168d1b02bc04d40e58006039434687bd0d79279e23b84a68e77046404d45af8b5e1882347c68f0e76108a4f2c5db0a6a19ea4f1c55b0aed27863df869093bf0b742fe42c18b4e17bc16382c106c52776313838f0bb624124edc0a1013e0f32124c24903c208a24ecc1ab09fe15124ebc469096d19f62ad86230b0919ee33e85ff0cf52756302860b0cf1274e16282bb04dd27463e387518f761d424dfc2e7137d273e3138395064527364e1809b139705941d88364938709ec4e149c985ca0f7c161826e938f176c2fa49c592ea17f239ec73d0845270e1d783628d3b1a743a7849293830ed41db809a937f083c13349bd84fa0da24ddc385071e26d41b249b981de26de2938475094526d6326865311f926261d28988936714d433c49b1833e264e1b283690346264a4d7c2e1013526b61d98332935708d41d7832e9353186c25149a786ea0db443649a58f9e1f024d1c26f03d209c24adc50f0aad1e364ad878c93430e8c199499f846a026a4ccc4e913312676495849293370de4418499981de055a4cbc37506f221fa4cac30f061a005a4c9c2bf013526463d387c8845f083c170822f04d5263e11883090669263637f831693170c5c48a857893130e9c04d49878f0e1e9c3a94985846a0eac19b4983857226060d1809a92ff0b9411a826e92fb1a8437d497b8e9e1f143d0497985ca026a4bbc5fd0afa25d63d087838f8a1e0a4b9c47709451a7e34f877692e30d2c31b496f88d2124a4b6c55b11711b463df86d092d7155c4a8c9510e9d1bb63df86ec918b231400b49698c3612824b3c80511b2026a4b2c479019d1e163dd8784913b22743f9801692c719d44b0c7cf0ee5257e192895d92361b824adc7d10f3d256609b87018e021f443624957810e108c35787bf0e7925561988335035a04923bdc77d0ef5254e27486368f871f0c4a8c7c50ee9253e23a84c6929b248c3d0494b8cea25263e7879e8f231eec3c8470b8d4a1c2a4a3c7810f9f1f443e749458f221eec3ea49438c9a18824a0c1a70192048a353c6a70eb212da49fc5db0bed24f623a84c49277149c33249398faa1c163dd8704926f12dc49ac7d512671eec3ae493188ee188237fc6a50dfd24be23a84c2925b1f14363492b8d461bf2494c0e908f2128a3d6c7ad0c25249e03a82a28d6f1cb434dc0870d361ada492c5170aa11d560f882448d471a8c3aa49238f8a1f0a490c781123f1f443c6491d8e36246e3e8870092331eec38f46958006021c34887bf0d5d1a4e00186950d25245e2bb89158df6244e3d387868e4b1a9439249118f8a1d3a487c00308461a4c3dc873e8df31a7c37c46f78f8a1bda486c6ad0f7a1bca485c359053d2426451890787f2123a219c433002d241611185850c1e0c82113c2270bba1612481c10b0a6e0e34480c4b70c220c8a47fc5150aad) (ReplayFast.packedGroup 6 0x27b406f83170dfa1bec36687370d4213745a4805d141a094c20e81b9043e1ada369c41d06ab1ccc3ea427780162c820b0caeb062d021e04383670de21b4c13b816106a92d2e299853912ad2d2602b81c502792d1e02e825694db29b42654b4580a2094a060c46d01fe03025a1c46d0921292e18b8a4b083d2d063448b3f8d0a22f259ec0150026002c3cc4b3b8dd61ce259ccb2d02792cde2868556966b189c10f85df064224e433b4b338d122082598c5c3144d2cbe02e82d914752cb639a86ca96570f3438f87230d922ca6399877b09ba01745068b27883e2c962468556964716dc2fe4b21802a004c44e4b1f80ba107258ec01500261dba58dc40916330174270841c8f8b00543e24b178ab21eb258ac21f043a298a589c05d02712c462fe86e50f451ade22a86b708192c3e3138320961b17942c94b0b90ba216434a4b09834e03240934b0780ea0a6a582c61709452c0e34d8770960317942b285b4865f0ba4170832e95ff0c1c1078231066a0cc408c83af0136019c174826695fb0e8c19e83df14a204645744afb85ce0d1c1ef4af9806e17341514af784fa2b5400a4af5861e2b1c0094af3861e13e42928167002619541b24aeb8dee1c0a519c6570a0526c6187830d0861235614a82930071234617c82fb0d252336466844f053e112c25348cd889a112425348c982ca0ec41b048c5860e0ecc460c65306c50b8e03180b482d70b8c17588ae82270c3c23c811302d6033a457c989013622260b2836090e70c341b4485b8c2e1292420c15b02a2139409348258c3e129a402c20710691fee17a83228fc70bd419047df861e0da23e8c8d904fa09fc00587c580261e9a3dfc61f061a1eee1f584a68f7309ec13e871901351ede018807e8f6b22cc13f800b116609f413f80130f311ece2708a328f6302444d847af8c5a2baa00bc811002d1e763ef879c8f371fbc3cd47998fee1e623d3c80511891e4e40487928efb20343be476f8fc61dba3b3c8150ecd1d963f387648e7b1fac39e4437900210da1f6c04b07d90f863fc83e08f4b0b1c579475580921d52207c45d081d104622e84108e33200438c440d88aa0f9420644378ff610da00ac015086d002e00584368027004c21b401791a2005a3cec825002d1e6e44480168f3322bc00b47939192005a3bec8cd002d1dbe42080168ecf235400b476590b6005a39ec873002d1c664608016886310c400b43ed87da005a1f0c3e1002d0fbe1f78016884f109c00b43eb87d6005a1f8c3f1002d000e38c80028e2b1c6438a46df8e321b7a211c76f0845021e3b780868d571e7435544738f7211ca36ec7b90db91b063dc86c08e571ee439547278f7e1cf2348c7bf0d211c3e3df870e833b1c9c0ce46eb8e4e1baa36cc7bb0db11cce3dd87328dab1f1436a46bb8f8a1aea358c7c50d611ae63be86b88ec31df43b047378efa1cda220c7a708811d2e3d387a48e931e9c3c947358f4e1cd22d2c7d10b4913ce3e884f283cf1f440f340c18fa20302309c7b30c251d1e3da86128e871edc30946d98f62184a36ac7af0c2516963cc85a48d771e6c2d244f38eca13ca35cc76709e511ce3a484728d6b1d2c23944418e8e1102211c7430845079e36c81e6833b1b540ce40c18d720302358c6bb0181021e35a80868d331ac404340038d32000a579c67f0b4e17ba578c4d50a9d265621889948d7b0b6435e499f8682267a543c629150d298e01f8a62939b0c1c4e649038c5a240a160c461058126c604b89b095d7134c5754ae9860e0cca113c62b044d2abe0e68aae849300f412449fb8b9227ea4e1c307138526ae18389aa939f0bf44e7497f867625fa116c041045908a60208228821b00fc086422b808208aa239c3e708e514ee22b853a80bf00f402f440d80861032088c03f0221043e01f810e88cb0ecc574406b808a01aa034c04500d1116e22d846488c7116c2314125808e0492093c047024d048e02381228eab0af43aa42438092090a120c0490481091602482448a8b117c2a2448187de1202201c3eb080510161f58404880f0fac20345ed88c217b22f7c4610bdd17c623085f08ad70fc42b5454388be150a2a3c45f0a8d103e1f6840e88230fb4208406d808a01b24f5c17913d5276622f89d89283011c4a04aef8bb62bb62ad858495d711a408384b686cf0d9c04349e18006278435f4ae98ca61a0a573c6770bee0b3433a85f703360b6c359c6b3073d1a46348800295cb018c1334ae38bea17f42ec82db12ad2b86297868295bf0fe420a470d8fa21c324c1c0af13052b762bb8adb8c1e0c5a3d6c7d10f592b6606b869495af09f41b14ad58caa0d8a569c52f09852b460908332889f1134227829e959f011c0248338959b08441334acb823a1322511c0d1062a288c0ad432f952e026c183804700920cba54bc8a1152d2b261838ac78caa09fc1b14ac5840e2062561c0ad00712b061bf837310752afe235890e8f7b122424746d780b6072a356c0d102a5072e04381cb0d5a1ef436b43c1811a022c1e04abd8bb6229a55dc04d02a51af616682db07430e84359c6bd010d0d9e3ce86b286c30d9c30c8360957317542cc4ab7889a14aa55ac2f513ed265627d84f902fe01e44ca44f989f213ec1b24ab3915614d44524ab180ea05fa557c0e702260552556c04d02ad1b9e18b86e704a12aae03c82110541)) (q (ReplayFast.packedGroup 6 0x226434288ab099a18dc6528caf185e220c33088a70bb632a426d88a319671a144558627129e314c07d852f0cf61f6c38587fa8cc31a24266889909c2136c40f88a308ea32dc2518cb30cc231640038009062232e62b28620996f03bc65ac377107532ce25284a30a461012658c0f1094a32b60158156985f1a142668637194a32b465384e109b630bc40f88a30b1e047423a8335098a0c2c18481b107da1514078851d094532be4558385071e220c6538cad8fe610446174cab8c8619d2617c4cd09c2136c40f8c2f114532a63f98410994f133427084db103e228c08e8c2f0b1e0cda652c4d51149328e0838ca189ae295c30884b68af718342bd4c9f81b21b3a64ec20713c5326e25b86091365326620484ba96b3141c2868b58923b0f3448e87fa948b071c0e0881f148a20ea64bc911092132563d087831845324e0e383cc98f317f463c87aa9923176c4e38c8f8f1a160a646c5830f2a1e443b087d5096a322e3048c1c99130c5c643c92b1425321609c86c70dee2982641c3250e0204e2640c107162531fe1688b4698ef0fe463b4c7d86ea21b263dc57d0f1631e63758b4698ef137c5c6c0df171931d6234848309a22422639c1c705b2017409e86cb0d921d2c38f87770bf60f34339855498e3088c2ed832518721612637c4750c4107ce0f98c6d84d209b4056806898b3228428e8c5898d706f409b4c6993ee24741e64c6785b2071c59485db0d0a22aa632c9391699318e02e892d84ae24b409d4c6196c217f2597c4e1165d317e39a877898bb0b645a34c5b8c3e128a62cc52304ed315e3a5872098ab0dcc44c4c5389c624ba4c3c3f91426261c2be4c43857a310a011c0dd133a04f436386f712220c5c0118a0298a3083418b499d803a007c4ce4c4f989a005c56bc30d15ad3136187816706c9311e0e38c4718970f343918c498ef61552623c2a705ba298a622ca57182e1eba621c1f10509310617a838f064530fe1bb88ba93430c1c4d04b8d840e2e34307860d133b267418b4c3d8afe167a5c6c207171930ee18b86fd0d9a1dec09b8a950aa1036e28881bd01b6137451a4c398e921c1a61bc4a1094630d601a84049867216c2238b0497ff182c33b473b867a2a741988333047e1cea2dec5bd17fd30c62378471121d30be08e894e985b0c2418583ea98570414080869485ff0bfc18086909853186c2524c0989be01742df8c0907f2181c2ba8c2796ee107a612c675129325242fa4c23840e15da610c6c90eed307e3a585fc983b189429a86749837136c24b8b9907ea255a60cc74f0271305e3b08708982b25242fd496392c6153a601c4dd0a1e300c32f4c138e6a1d4a608c4d3154d303e26e81c512b5302626e85bf00ba0fe46044c0d8a1e11a4312853514d212dc095855098170e5417e8b5f1272295a5d6c65f0f8e1f243e587330e961dec20e85fd0bea153c16682db0bb62eb2604c50f0cbe107c39987c6980f13745344c0586fa21b2601c7c70ea2125a175c2eb124d3006236849297ff15745b84bfd831a06642a84bfb837204ea181c3030abe1b52182c30508da1b52158c2b1055609425fcc55d0ae92fde39f8bf58abe1a4a5f9c7e1107e255a5f8c31b04a92ec63938bd11762255a2d1c5a312ad2fbe1ca867697db06e4081813a97d7176433b4be987be2b4452845198a322f9e2e2865e97cb27cc3f64be388b217d25e7c55f179d2e0e5c18bb912ad2f8602c813c97bf0c8458a832297bb087c1904bdb80a2082412b4baf973a2ebc2e0872697b317042dc85730e8a000c23680d509252f5e47280150016004c00b4bd58a5e19e23e2c8d90f892f4e324864b16792f461ce839b0d5d2f3e0fe8576979b190c33c4bcb80ba094a5e4c5070aa12f1e22c85fa978b0fbc1f8862097870b3415782b304a215cc2fb4bc1859a17ec2fe82b10ae609425dfc4570aa92ef6286854e9777124421d849297730f9c1f18492836f06dc0cc813689e711ac283853309e52ede234846d13c204420c8c18f032219e25dac45908ae19d25cac6450a722e525d9c645072e2ec62ef8676975f2e742be83fd0e4d2eae42f8baa8db31b643ea4bad8a721ada5d5c00b002a004c3b24ba987122d725d3cb610bf52e961c2867697470db445d4ba1970e0c5a5cfc5db0c4619d25cec5b90aba15da5cdc0fb026d2e66235850709212e5e2ec85b90bed2e561cc8678972715dc1288559043216525c8c09501160bc25c7c9490bed1f1600587c4971b15e43c587890dfe1a8c18b861114052e2e0dc8136971303ec19c4b878df61a845a34b3d91662cf25c2c59b11c12c760058b1c970700fc01e8138945328a437d46d38da619d25b2cb65098d2e0637e86fb0d46244c50c4b7f8e921bea5bec53902212dee1c883930d3128c65188a7896f315e45bbc7830e612dd62e085fc96e719141c489b296e3080c2bb4b6f818604925b6c88d002a002c009879a96570b640e38b2a96d712dc3ac86c496d31e0c2bb4b298bf61eac3d187a90d4a2ca25b3c9750bed2d960908b638a8a130a5b0c77b0f512d7e32289b296bb19145a64b5b93662242162c5930b2e0b142f74b5981ae038c4874b578cea24d425a4b5585a2170c4bb4b5387f215e25a8c5070a1a1d125a7c3f3081210524d9c62513652d3631185db0ced2c86207859695d708641294a0d81be0c5c37d86a100ba) (ReplayFast.packedGroup 6 0xc820f1c5550efe1c942de87790e961ddc39987730f9e247c5d3867b0bf60e3c1c982cb05b2220c42a81e3009a17d43f8889b113e107c21e83f91146138c2dc88a512ae190c60e41e384de086411c867d114d048605e86851566138c45183f9113e226c3f886851156198405e8ab309c6228c344889909ce207c0e3862f02420f24299853909de319c42a81e30e6a244c3a5841f0bf6013416582cf04e21abc0fc8bae83c7188c0e387f11136227c39087790fae16f42ab86990d5e143436e8727198619042b08385071e220c0f18585123e1e7c33741e38d960864114833703c603ec3098487026d28ee20a85830f2f247c39744ef913e226c3f883c90a7214d427787210ef2155c28685bd0d6e2d2c20a87330f4619be2dc85f48b7b0e4416783cc89df1cd43a584150bf60b3c35b43c98a7214d42ed85df0bb21adc5a5850d07ea155c62f84148243071c16e8059024217ec33983f9147504863d587a30f521a94399877b164e04f205ec4ef0d0a1a2444c86370cc222ac09088a70b3a215416c85bd017a072402d85550efe1ddc3bc86eb0e661d2c12b841f0ae617f205ec68511561a2444c86610c6e13bc09088a70b3a21542de83c90bb20b641c883930fe2226c44f80bd0eea1e842aa854f0bfa14142db85c112ae141c33288a30c2e291205ec68911321a1445587f109de227c5bd86610c6e0484453859d10aa1e5c44185bd079219bc2ec82d907220e4c1c2889b0f0602f42fe85c112ae2f3465e85550ee61dfc3ac86eb040e15e45a3825704a2207c2098219151e0cdc08e88a4997b1a2444c83c709dd2f3636e872b0c1a157c2b6856f045a094437086e90eb21cdc3bd8415083e1554206804d00ba06cc25b881f01f6056205ec68911321a1445587f109de227c5bd86dd0d821cac33086370242229c2ce88550f2e16f41e4866f0bb219ac16c839107261e7c3d587a30f521d6437587330ef615542a781b3038e070440f883b198a103405e860d0abe12dc11680fb04aa19b60268158817b1e0c3f8889b113e308c2e0895709e21b5425b80bd02190f2616c839107261fc444d889f0bf60f245d387a10f461ea45bd87830e661dec39585550366071c0e0881f107633142068c1d0c0e190432189570b82331a2dec2d907220e4c3f8889b113e19b433985fb0f3e1eac3d087a30dd61e0c39985bd00b629e22dec6af19821bb42ae85bd0b7216945e7827482431a144558689113213bc1c883850f2e220c33088a10fe61fc444d889f0afe176c3118411179a14bc5598c530992130c451811d0242187c40f833118ce086442a8235013632f42ad83f9013a2d2c2c285b90f1e1e0c5fc4bcd8c46176c1c883930fe2226c44f83c90cea19043218ba7197a255a5d3c1c905ba2e9c2aa43c98fb21f5c3bd874b0aaa0f242fd44ef8d0a1a2444c86370cc222ac3f987f11136227c27788550b3a229c20885db0c46156c6528bcd05ba0b3c65e8cc30fb21f5c3bd87490e9616142fa82190b7232bc5a583f307f2153c4518505199311d42504cc38bb62d3433d8641169532f62ad85c107ee271c4ba8574979b176c2fd879f0f561e843e7872512222d3433d83cd0c1214bc2a58c53121113be344889905b21e5c44186850cc222ac3f8889b113e2f3465e85db0bbe176466483cd0e3e1c8439187330e961dec2fe85570aaa170427785350a72330c6604ccd8c86255a664c89f0d1222640dd8685115619843cb8883179a32f42ef87f10392070441d81c7103e06cc2ed85d905b2226c66485fd0b822d2c4ab820713aa190c4d988a50d6e0474662815519971ce4068898c99931a2444c81bb0fe2227c0e486990e56070441d81c7103e06cc34288ab11361e843d187a90f061ccc3bd8cc10a9e1414662840d136618e430386430cca255c2db8cc787ee15d2662c415083a0fe402688a301de056a660c53516961adc1fb8414997b0b64455867b0a5e2acc2fd87ab0f461c943998c93079a207c0d9811d09920564204804d08392f3616c87db0fae1c9437f86eb0e96324c1e6881f036606ec0e485fb0fe2226c44f85df0d32081c53c8a2300aa234418b47978d0a1a2444c86370cc222ac313838f0f2e15fc2ce885505b22f343ed870b19792f3616c88ab071e189c3f8889b113e32cc2ef85d919821c1c48d874b0e3617f41e685c1037607245a58bcd12ad33062ec82d9071e189c3f8889b113e330433c89b30a7214cc6628cbd997a03ec3fd4cc58c4e1ce43d585fd0b822ec4661c73f00b61cac206841c998317642ef82d9071e189c3f8889b113e182c3348643064603ec65e877f0f5615542fe81bb039232fe2e08956997b1c9437f8c93079a207c0d98155197703445304cb391560e3c31385fb0cf619dc3cf87ab0f4214bc559860b0c12246c392891106460f3407d854b098a11d448447978d0a22ac45385db0d1222641c786270cc21fcc2088ca50f2e32cc65d47978bb6189c3cb87910e161f545a6867b0c1614bc19180fb099132ee451855b0bb60e3c31387f11136227c11385850432088c42a83f9195e2d3433d860b0c12190429784c901f60c8c38187071236244439a871b1212107c28689db169532be3e987d90fae1e0c39b874b0af2107c2fd81f9195301341658266994b22ac2ed88a51566279420587d90fae1d843a484b5185f18342c146618d12))) (q (q (ReplayFast.packedGroup 6 0x1fcc62c88990d0e22ac5598ca70fa61f643eb89110ec21dec3a48c0d124a228c41d840f0aaa153c0d98505197a18742cb86ad114d32f64aa833501d603240c14cb78cb2006c4548c91196b22ac659c687174d329e312801b115218ec5468c1d070a17542ed8331114e18742ce85949923006c45485bf0c4a1674453855b08163242492c1bd124932562ce8598982719fc16383bc8cb3196464a88a29297304c20f4659803622a44528c5911321a1c455863b067e1fcc27186370cb2167445384110b7e176c311892f138e14bc4a54659914a316444c8687067e138c31b801b09de207c1d6885500ba21544528475115222ac31d87f30fe2167c2df8bad0a0a145c25084a3107603cc0758405185a2274214842b0ace19643104c95803622a462c88990d0e22ac31d84ef192a207a64bcc970ee9325600d88a90b7e0fe406f8c0292b716fc516895b0ef61e22277c3ad003622a427784e709d22294451850f18b222643438ab30a9e1dd44888c74821b02e40864c7d881610724bdc77b15e113be1a2863709de25ea336c11d1456132430f8681066513be08e84ab068a0eb400d88a911421fc41bc88990d0e22ac33e863b09de16742c78855192a0cdc2df8bad07ae19b24bdc3450c6e0eb400d88a912f6229c2ce88550b7e31f41bc88990d0e2acc64dcc950f87197c3e1854e992b141428b850f1076228c07781d50952056c0c4802b014a01aa63ec01b115216fc303863b11561a1c44c82d9192a17f24bdc3450c6e006c454837911321a1c455863b12f531a62828517094603bc41d4a478c46176c52343ad875a316600d837911512926103857c8d5b18942ed8a48875b226434384e1103e305426684db09aa228c4528475023a1ab42628cb1075a151421484f5080a1282623c52f125d305600d88a9067e2e9e1bc88988d5b133400d8345023a18dc65388a70d5a1a2a550c687113125ee34386ad1156188c2ed80fb023a2294559840b09aa307449a84ba8d5b006c45486ad03aa2b02356c57f09de2294317840b067e006c45481590d0e013445584d50bb618ec20e8355183913be273833f11421fcc34384110cf902de184823d0671006e34288ab0d12226464d8883071e189c00d8631182a12ac31987f109de207c1a6885505b202dc07d8143123a1fec0dd81c103921c1c41d87350e9617ec2ed85df0d6e26dc45184db15bd02de00d84ef103e0d3442a868911320b6464d888305ea1a14455838f0c4e18c460a86330fe602dc26d88a308ea253c26284110a5e2e9c1fa85d50b2a086419080bf8e0e1a8433740b7803613bc40f834d10aa1a2444c82d90d0a22ac63e8c9b11060e3c3188c15095618cc3f88aa1036606ec0e081c9107602dc38187070dee1cd43a585fb0bb6177c35b841d009a1ab453040b78366207c17a88ab0c4e12ac3f987f1113e1f8c3fd89f70432087c45386990d82043c05b80b9017e25ec1fa85d50b2a186c2b384c507e2276403c80ed02fd25ee297854b098a186c23a859511461754248897b0bf52a8616c82f511560e3c31387f11136227c63483cd0e361c7c391891b0f9e1b94399877b0fc632cc2aa821f0bb229e429c805b198113be64d888305ea1a14455868911320e3c313801b0c623054319889b113e071c2708c591542228c277895901f6131c26484670a5e008c2aa87730efe246c37f87e3062e0784623495992b21fea277c68511561a2444c8c9b11060e3c3f98409082215fc1fc84ee994b131c26181af0186048a277c4e1038e02f420a84ef0e662f363bb855495431a2444c86851156006c64d8883071e0ddc41d89a702520d3c27086270c62305431987f308ea2f342048411194a128425183f3006a101407585cb113a1054332856704661cbc31c85950f9e2a82652c6891132149c65a4c598d122264342801b0c6230543198c5899371a2444c8685003618c460a863311560d0c1a28855103e13846398c5981a2037c06c88a3136e20ea60ac8ab114a2acc26a8c1510aa0b6462c8883068a207c0e38c6780ba1554354877698b322ac4528ab309aa305442a82d90c4a1fcc20787f11136227c1c78b25194a1c1445387e30432166462bc5d507e93056312834d0686207c44181c7020e0e3c2aa87fb0e161dfa5e6c475098e314c0d785450246147406184a2974f006c31986891132159462c8cb713512c9e2938a74964b1c7c3bb87a30faa0f3433d89b3037607242ef85d90c86255c2fe843f0a9d291638487050ec21f5464d46a98dca1b2409e831504ad19f626484c71506187c0d88ad08cc30cc419a838501f624dc33d41e3806a10a42024121879a315c2fc40bd838e0b7402c83cd0e3e1c8c36487330ef604f4592841680bf12fc2cb401b817a18bc330868911321a1445587f11136227c09081e30376071c0e081c9103e139c27488a5114611a40af86130d321abc35486d10036017c39346138722177c16783f5982a19ea0afc50d07ea2ef405dc951091d017e31286430a0e153c3b9875909e6275c05d815e803711a432085d9183a1f4c3ec87d712221cdc3a585fb07f20b6420f84930036017a114c6411999078e2aa87730efe1ddc48d87cf0dd61ccc0f185d50bb6229c30982190452215416c866f840e0942309c7f30b321024207841509c60fe445143c988d212d2114c2190472220c313838f13aa) (ReplayFast.packedGroup 6 0x9e444188a51566041c44d4abd859609ba4e4c01b196a22a244fc47509c6128a0b0c01b115205845d3489b8c4e246c3ac87cf096e12ec60e86110812175419282190b02166445347f18ef6155a0b0c01b1152197442a81610b770b9c60243c180360df4454416199ba1fcc13c824d0252197442a834902c2228c67888a51106041c62c85351941058662c865d10aa0d245d2824d003622a445087f30fe2226c44f850f0d0e22ac31d816107be06cc06f813d15821b1c36481cf03ae248c3bb809b0cbe146466c8c0f054a16ec5a5416184f2220c34388ab0c4e197442a8349049a04a445087f3070a0f5c55e83c11392026c0d48cf304322e3c13881f905ea037c0b087e2971f0934094801b115201a4013802502fe2b024e4c2790d0e0f044558385157a0f5c32e88550692093409482c313922e3c1344cf384d209bc5c7c02900d12af613c88830c4e006c454863b0cba21546628abd171d316632e88550692093409482790fe6137426b88a319e222925d2c24d18b2137400d88a918b20b2c32e885506f222641a4850f049a037c13c88830d0e22ac31d862719e61d343ab87510f9e1a943e3813d0cbe06cc2f98ba499e7316412680df003622a42878a12974b2e941ef4c5998b2228a677c0dd01a61a4262cc65d10aa093409482790fe633bc62c889919e21a1c12688a509ae09e44418107059622ac5598ca199420e141ef81b302762f363648bcc9923197442a86370d0e32444554cf189c618dc343859d0822335a677c65d10aa006c4548ced86922e9a5b5c1b90a6e2dac09d4cdf881612ea5e0c1070dc21ba448d86cd0276063c52b465d803622a42df824d0cba136402e82791106041c3168cdf18b21fc444d889f19d233ac0dc8bc10e0e1f2452b8325043e1abc1d0863b0a6a309432f85d90a12144c3934bc1849a227c3f882791106316466f865d003622a42df8ceb0372041c02e84d919d2226c350873512261d2c20f8bcf0bfa0fec5e086af0d2211c467686c501a604e2676c1070c5a246c3ac8a57096e14d435e4ceb820e017426c8ce902761b1436586c912361a8439a874b0eee295c20f85f50aaa2f0c3398537074133a60e282db027617f4673c74b0d95339610f821d0d293056610813a976306bc091465d849a017462c8899114a09e44418129003622a43f8889b113e1384672847509c61a1c4558cd70c76189c204841d0e5e1ce439987cf0d4a1ddc3d1865d175a153c2ab85c50b7614e429981c517611976282865d0a12144c25185f501a23052672c8a3049a006c60488a899c7246c48f83250b0e338607d8409098d337e13c82f51105337634388aa99b718ac08384d90816336c25c86110c1a0c9461c858699b718ac3b1875f0e161d24192860f0b0d336626e850f0aa1328600d88a90c76199c13c8883049a041c31684ab156626cc3ed87d90e161d8465049618cf225842a84cd788ea138c629894f194a06bc25184f50a892e3e5c7867699ab09544ae832697e31a943758bf102750bfe17f832499a72d342ed8b8e996703bc25449a5840e29da378c9a51699093640f824d10aa006c4548cb30de133462ba8ccf96ee1052662c01b0b7e22a2550cb0903051bc61a686f10c6e22ac378801b1152167445385bf192222945508c688de31bc43a8877719892af62ce8abc999b167431b4cc783aa03bc0aa4cc5803622a426684e709d22acc451850f0a9d1bc600d88a909ce13a445286f11145093640f801b115209341a58ba6996f136c5344ca79222123a64dc2d904a131d6315822313da104c2c344ef8b7e15f2126c81f09de22942738637003622a4550824704f2220c00d88a90fe2226c44f837911321a1c455859f0c76189c2df857f0cbe1f043e387c90f961f3c39987850e961dec2fe85f505960b6c16685d918ea14e45a586b707ee1064126857c98eb2a342a9838503660f7a634c63b0cbe30364a689c69543143c451847518d113be00d88a91966091c25584ef003622a42df84d511562acc345863b193513be00d88a9099a13a4451846909dd242602681b302a114c629b853112ad1bc62878c748da716fc64e44ef87f216fc241850f12121d4c3a889130f8e108e2ba86070cbd0eb62df857684f3331462c8899196e215434388ab09de207c02e83ad113e226c55084230de21cfc65386d30432006c45487f1181a177c1be80d301ba234418a82790d26094c37081e78abe079a550cc5911321a1c45585d91819196629b8554875b196425584ef103e0eb400d88a90a26171466387cb0ef6153c2ab8ab3038e2a82663c01b1152197c31d8cb4998b006c45485090cb214c431e83ad0a9e1dd44918cbd8b7e197a653cca710aa006c4548ba7196f19643698239114e18a4255801b11521a1c4558ab30c76176c33a87d70e9616fc4e34ca7803622a465a889f11363034369821909de207c1d687f100ba305436586a11847081c1294c15969204f40dc8924981b196429a8625003622a431d83ad0cea1f643bd854f0cba3092492c5df0bb2255a369cc15124a215432c84ab09de207c1d6801b11521fcc62c88990d0e22ac559863b0c4a103c02e86d3114e16fc61285d50b36156430e8c2306621e041c287cf15191b4e34388ab0c4a12ac205801b11521a1c4558ab30c76176c3694925868632dc32c84ab09de207c1d6801b1152)) (q (ReplayFast.packedGroup 6 0x3023dfc30f0f7d2b961748ae49b270d0c66645b1868616c262ac37918a913ce32184f28d6f010c35b47b181161ec2580c64f16012c362b28b0c84ef228413b411381d2044a678c04919e1324632a8c908f6f112c3db4411809610426c8c189030601e40b387669af323a40058d789b1f07c41214d8d93da2cec20e4d8b8d362d426c4c4d1081611a42ad83f90af21e043c487590e6e1a8c25c841b092603ec02680d102ad361e3d687809b0b329c3984d83838a1074596813a9b0319740934d7f815601aa6bec27f06d131ae08384d718d5347e1658d1e99b7088c66d4d7b87f608342bc4d7991d2005400987669aef1c7c1e64d7580e6001c01b802905160a4c1b280b508a205dc0b644fd836213f42a24c458a6a31126b9c38f123930be3ac891f185e12e22d2c5a50f0135b61fc84929abb0e8c18383309293252433d4ae584222b92660c4e10c7616fc32f87c30f8e1f243e585390e661d2c3bd85f50aae17642ef81c519812d3e31d85bf0a2614244928c2483c7138c23a81e3169e12820f1c4e308ea227c5b281e30941343602387f71aba34325d3c3d51a6d1e463c887d516b925fe0ff8ba685cb25fc11a82e51ada00a41344d718b86357c4bac975138d085e1d1864d042d35be2cb85990c3a032c4aac97912a935b6046806912fd2b4654e8ad1013535ae1838235075e0cc26b4cc490f11359e183801a975b18ec5d685350f85359625084a3006a030c1f8494b9296123a6b1c5b7183d085e183821719fe0cca6b0c3310c3e130a6afc20b0b86278a6aec3d5066d356e5c7847509c616742088c5316ca10a427a8c35913e30d42504caf8ab61f5c65787491a592d5e2ed8b569ab314bc4b14a59802229626abc47d023e132a6aac55b16a5336666c86369aa707242ab4d5182ce061a529c55b14a5259607d89649a9f0fdc1fd890e9a9b14d44d986090969352e19a81ad0661352612280091a8f01a44d14d459242160a6a1c3f91296284a6a0c4810c4134fe3b087889a7b011c0248336824b0c2c0924c8f991e17d269dc5250a3e002a69cc4a50946111c2024979808e012419a42ef84d225e41774d3784d200a41374d358b32165c2f58c1294b30c2452c4d3385d2018c10882708e830c243a04d3186e60dbc43f4cff819233fa537c30707460ccc19882350462345417382ed013622bc0d38a6f050934be31185db0b7e34ac2fb83850f3e0cc448f8d2d84322bb24a6c5bf0a1e17dc4a6865e8bf316dc2fc4c978382144464b4d2b8c7616fc6694d29899e143c29a8d278eee153a692c39516bd348e4ba85769a4319145b982fd0db1347e02682709a3b22dc169887a991711a46454d1b90fe1a144404c8b8c5214d464585db0432198268cc8b505a621e268bc8b905a621f268ac24d07bd322e2ed862515da322c3c880fb0faa0ccc1c289e49a271e0c4f14d1187be0b241264d0f916a1a244774d0d808a01241374d0b8b7e278a684c62717a21abc683c5390cf1325e64b85509a0716fc31d8d029a0b188c5774d038cbe188c2ed87c1123e2bb2645c5350bb62bb43ca87910ec21f5464584b69a03340426e84d711d5340641584cf105912561f383e3092933fe0d3812499fb0374029813c8a9315246124cfb861208f419a4cf980d6056267bc0ef113d33d60aa802702b133c62c7841099db0c241f64b21800e004410a497984d202b413645b1847216742d8897906620cdc30e8047164125e62ce897904720b1c6098c3f8b2e103e025840e982708e466e49798472167464a8979081d28de1bf8c3e81970c2c19882c70cfe0cd40658cdd0b5f16bc2f745b1847216c44e9c30b146d16c62ce863719b208e42d8826d04de274c11c8cdd0b2e12fc19a833706120c1c1ea83ed1826084404582ee99bb18742b283310cfe17ba66cc2390b3a32542ca84bf0c3a0cd250bc9110f06285a2d8c59d0c6e08e4552804519b212fc19a83370c3a0c242ca83ed0f4a19fc163802900c600941348a9d0bde0bbc2d882a099b3011411c859d154a32542cb86150c3a159c19a8331178a06b4163806301352c764228b1c998b19943178a04817702ec2a74c8d8c1219d25abc40b0c4a135429a8c8d0c0e18345ab468d833e1a3265ac05d09c204f2650c4670c122f542814c918c9a195c5eb4c69857e0b0c0fb4311802a004c005843706222f1262cca650cbd301610382fb01a60c5a5fbc4930c1a15d25d3c57317b211ac2494ba58a0a155a56dc2f3062d2ace2ae8bf693930d1c17682e5153a026c08c833691370474272894e8a17142c299854e8fe7128425183f301a22b6c2bc465d82b606840ab45bb8dba1a62153c2ab054e16121e0c1ff0d2509360eb824c84f315942ca424d839e026a0b0c0a10bf9027e04f85548037197442a801b115233b400d88a91392197442a81610b3a331431788a7174e197442a824d025209e400d88a90fe632444528c6919e2143c451416184f2220c0b0804d003622a432e885506f222641e0886d05ea0b9c1378219198a31644e486270c76093409487f30b76246c44d832519e204b445183f9180516ee13c888302c2013400d88a90cba21541bc88990b760bd40fc8c591392199c12681290fe61bd43b983170266037c4518cf1156615522ddc01b1152197442a8379113216ec1384b8f89c618da44dc01b1152272431d8667049a) (ReplayFast.packedGroup 6 0x2dc1bc88fd1bc623d23d9c3511bb237b41178ad70c2a1954329827d06c233fc30b8c7b099a003c00489bd15ee05946408bc100fa0b2c4668a93053603440fc83790f652f0620787f5104222c445688b7117622f46eb86250a6a2d5c05b82c5110a167417a8bc110ae16fc66082db19d606e45a74c8194a223340b9863307bd2f063fa8821116222b445b8857117a01746eb86250a6a2d5c05b888505ea041c2df8a79198231cc5e08b4e845f376413e800f053208bc1658983057205ac6e981a901360ba464082a103f237ac41088bb10ae16fc63c4deb853209f464082a103f208bc00789831ba606a415c809b05d20b2c1c28dd909361c7c372837910ce31744184c81845e003c13e816b1bb23204462868a9b3f18ec4d94c81801e16dc11782991306374c0d482b901360ba413e816b05960e146f68dd91b3e03446f58c81116d37b623a84e318f537ae24d8c1f0e41320626a85fd0f561c943528ddf0936208464088848937126c1e64dd384fa003c00489bd030a21cc29280149b3f16dc13e800f045e05ac4c182cb05320e146ec830d001226f40c4817f0a0a14941ad80150ad2188423a8dd309aa17f43cf87a912361dec2ab849b104222145b7c2f514ad126e0e3899a845f0a641c28dd9061a09f40078009137a08bc24d806d053e0a6c2db81e903de167c6f380150a4a11246f58445011a022c05a81b3049a2dbc1b4862118d205cc23a83b30952103c2cd85d51b3e218c6f688b69b3f13340d98ddf0bea1eac3528ded104222140838d9e9bdb0b640904b6f861a185c3298c7b094e0efc271863516de0cd26f5c989138231a41ad818503460772634c621058231a26f4c40f0b35379e32a85a70c4231a62cd8475081d0a6613e800f001226f4186807d00ea00544c489c10ad221cc32a81a9139a0efc63482c7053216d224dc27d001e00244de830d041e2a4c583807d002a15a44398c691bcd08be13e800f001226f424d820f15262c1c03e8069002a08bc4398de78352026a24dcdd904fa126c6f2c8c507461a2a6f1cb5711f1374e6e988f49baf22f45ab88b8893700240368dd904fa003c24d834f07a2375a6ecc00f001226f432685270cca2fc62e585c90029126e5c7840f0c6e00240368385061a09f40078dd90d16194c4e08075160e0a7c0fc81e903de16dc2cb86210932126c5f88ddf90ce376e1bc885697e301d40c48bf11bb622444798ddf116d376e6ed8de186f222e26efc2d914ed376e6ed8ddd86f222126edccdb06f220826ecc3d71baf262403a80b5053e11142314daf90c636bc4324dd58caa18826e9c379116d373e15c8dce9ba30bd46a189f69b9f05ac1df4dcd894205e42524c7b98f609f40078009137a34e46e684a10a4a05e443980149b9b09f4186800f0012101422484470896290414f81ef130606141ad862098f709f40078009137a2b5c57b83610c9a30cc292807d02ca03bc25083f30892290414f81f9041e0b2c5288c7b06f2219c4188c5d0dc61bdc3c187f298f7208445d88570b7e31ea3d9c8670f6620c211dc1e903e208ec58388ae9b97139c2074dc980b610726d7cb5710d133be6d7813919de1aba6e3c395161d26f60b48657136226f24bfc0df18a225fc18b4dc581be124206ac0d51685370e16d82cd1695370634886db045923061d488c09b7f0e941b04b678bb62d9a6dec3f916a936ee079889e9b730afc14d4db7850621ca6dac34b01ed36ce0b481849b6301e415142b38cf20acc33a4daf838a015c09d4281874a0a041b14c599222248c62c4dad92222972439c65510e536ae13d829a9b53195c56ac16906c916ae2d58ad49b4f075c6d2c07103112aa623e8aa89b4711a460889d7091e04b42b982569b430d9c361811099b30c1c23a894f18a62d9402389d90cae24c427a836b03ea33626cfc05d027536766a5833103ee0afc1de4d9b840a07ec3494d99867a0cca5f8c1d7151622ec41882d919261c7c3728c5c96530b6402e84df038e2cac59483850baa366444a838f070e2fc447e801b0efe194c57085549b33071c16c8b290baa017426f836d0036037c3548aff0eee23f42aa852f08c928be5178a269b2f27544fb4a91861a159c1078a909a77128c69d8d388e0304ec38083269b2b11d44978ca5035e34e400381229b13081c2ad82f50c56088c1928c758e061c1c3c186a10e9231d42bc4d65986632426a1c70b0f1531063138c4096ff156c315822314c22dfc2c34ce982d2061a519c1691465322e2678c8a98e7015c67440bd89be02f20f9c00903e52d561018b5495f3100457c4c1b80b235925dbc4db1a852bfe2708c7294b30f9c5db4651801e2bfa327c59d14b1030606a80c08ba7194c327865104ed173e2e7842b0ba52c9629a8b2495cf2ed45734ae397c62b8a24ac495183519863128660941b0bd450641f383de07ca57cc03115f1360e3148d889acb13846c14d218c4a34826a7c3e31a9d32863018ca09a9b18946a6492588b22492298c4570a612406316890099cb01046724ca38c5a328a482c62b1209057e26d815e98e3189c6384c2b807e30aa4cec0e313392d2e22b8b4a985f18a46174cd98c363592537c33b14dd30c61f38c30976f00fc5db4bf390862fca57fc34115fd2c2e3f28b0a95ef0c3457b498192f2260252cc34319b10c060078a5885cb0cec17240c18602)))) (q (q (q (ReplayFast.packedGroup 6 0x2bf411d86070c7621a444b8a61122a378a11dc2a5001e08bc004801104fa0a640b5829b137a02cc32d8b67031203dc57e80d1030a0c344608a9114aa15140fc829f0b6e08ec2b3893d088a19841c289890f4a0d6c05a84190c42119c4a688f1111e2e742ae82f50c4e361a4a6c50f0cbe1f1c3a88cb6927b0a94007822f0012004413e829902d60a6c4de80b30cb62d9c0c480f715fa0c344608a9114aa15140fc829f0b6e08ec2b3801515ee16842d3838513121064231c46301691066068804d0282166c204841910c2143c5db4419929a1f4c3988ce7083a106426d893d07c6200c44783f70c4e370c33c4ce78dc6095a4a6c9230cbe143c43087831bce13bc1fc888e8b4b1f4c33b42a5801e00244de827d02d62a4414c822f04760c3446080b306a2077c0d981d5049a0a941d282c915ae2bdc2ea863908720a6c0fc829f0b6e169443089871031169614d81f9053e16dc14485a50fba20cc41588230a1e253432f87c10f8e1f3c3c28b9d1bc6370c30086748b4b261c478898711ae200c4618d410a12339c06e80d300061a4c3a286ef173a157413a85a499cf32d467385f49a83235c40188c30afe33024c3c0df0a1e137432f87cd0f8e1bfc3a88a5c8cc3002400881891b6a0f7a14bc299045e02cc0fc800f001226f413e8661052e16dc32d830d1bd6194c1b189c116ce35040fc81d3031203441bc88b50a1e261a6f5c379116a22f431d8a270f0a1f1c6e8c50f0cbd35061bc8d139be222d2580c27d05320a7c0078009137a005457b8b011b9d198613e800f05320a7c0b582cb045e07e433080b2994f14144c846618b7e0de445a8221938a289a059c22f001e00244de827d053202cc5f888ef04422a4c14d886703f207a40f78661127e22542db8deb069607541ef83850f4a329c47c8dd11939329e2cd840907f2289c26d8cce927f0cfc6ae4661861a09f4330893f06c6003c00489bd01662fc414c8221053607e4549822f11de16dc0d9838510ce22ec16c8a270f161c941e6493f84fa003c00489bd01662fc4110822f127e2d9e227852a93c32d9c64e493f861a09f4330829904420a6c0f781e903f22a4c0078009137a02cc5f8822f11de16dc008818901a203dc49f89f91a8124fe433889514522982330c00f001226f40598bf11be50886004800f137a09f414c80b317e216dc186816b052e088443389af02ca0d841b489831922116e2268184844322ec165822088a3183c3008320844309f418682070442116c12889e104321e140fb87a30ace23e4228893f11f9116e10386e10dc6246c3c18c9d0aee23e42ac860103ee086411e87e311290886103827d061a0e1456b8615136a07dc1c78219112a19bc11e86e31a2623e2059c22f001e09f414c830d05420a7c0fc81e9041e0b2c0b58ca711de219c45d80b311f2116c22888fd0cc22254110838506620d146f5cc7710612b4e48f87cf148e2e7c2048ad2844309f414c82a103f2156c11788ef04421e045a94221853209f415081f9053e0b2c0078009137a083c433816b11760c3422888fd0cc2225431185db119e203c0f7891f0f9e2bb45a6867b044218e432089cd0b6a027400a8439169519861c78dea88a3194c228445b91f20b2c15d85f105e211464628363112a0e146f542f18caa194c2f740b3853209f414f82f10166116a203ca950cf10bc6653829904fa0a841078867001e00244de822f11de31dc4188407053e07bc0f4830d05e2114400a8af7192221cc2da8b01035217546e788fd068a27e447a846909a214d433042f1994e0a6413e800f053e05ac1788ad71be7194c34545af857617ba178cca7053209f4150820f10ce003c00489bd045e23bc63b8831053e05ac0f781e9061a00444c182b905e2022c05685af1b9e194c1b481790cfe1654318862f02b516be46289f90902103c2d7859a994f09f40078299053e05ac150820f03de07a41178009137a0c34008864d06c60da415c81a9194e215c45a8685077e188424089f91be331dc4104ca78c9a199413e800f05320a7c0b5864d05420c341b182b906d206a41c282cb03de07a41178009137a00442828529002a16d42ea867f077e1884233848113f237c441584db0bf60fe465387a09be3324c6f7c7210e9617ea4fcc34513f137b63d185fa9bd727c44ae8ab493c309442bb82190ab207da086c9e10219379e37b892314c2197c06885050311379629281888533003c00489bd00fa0a6457b4a9184662a424d7c00f15260ba44d74de3853e0a6c2db81f90aed376653d8d8d8c762d343e987831a1534ae45c8c81910a37443694a7791760b6453b4c7b94c2224a5e0c8691a562192466c37910cd194631d8b4c845f37b46ec830d04fa003c00489bd045e03bc2748c7b0c36185c1b18369053206a432887b3053e0a6c2db81f903d2379458488cd13820ea454581d30a4a054c00a804d1bce2f0445b888510ae22e426a840b1b192f065e0837905b2219a5e0c37914ef219c44a8a7711f123362748c690b3e18dc1a5868a8f6706a44c182b9013602b40a9815b06522c22328c29904fa003c549865105d227046e7422f801e00244de822f15ee2b5c30a8ded04fa0d8467f861702ca31ec64084cd0ca6195431c8dd906a22f043d988cd1bc60de447e4de39bc60e3c1bc88949bc7126c38d87cf1366374e1bc88f4919b) (ReplayFast.packedGroup 6 0x81c4ae8219043a166c67785590d8a1b1c3ac8783096e2e742bb8d7b0af210f46184639820e0bd426686390446236406f8c829783117422f88dd18a631dc46c495d864a25741294b8588ba0264230861d061a09042cd4b6783e2090257bc45d012e117c57b463f8c7e295c46e4b3f88062352587c5c10e892c061c782d90bb62ad43828dec95ef132423e812293d7200404b808f01da039c4f587b906d12956326836d114128d629a89b313aa181c18b848d0af128be0e4869a937b088c18f49af842236c24a6c801012e023c38c87b9041e0a72464c61508ba118410c822317090bf617e8dc68c7f117422f846113ee0c8419188e1043203ec536463989d2336c41445f188ba02642308593154a159c12044bd8a1e2644516445b885a10bc22f842508c218fc31d827708ca23a2152c2f5071e2c3a141c4c911b909a61a1826883ef0a9422d81f705061a2445942838d122cfc34488b9053235c443742219bae22da0fbc45b054a18e40f9c6670c9a0c340f986650a0a149c29481f7119215a414185b504420d8a0fbc66707860c3404b809911c2236425e82310686322c46e89f91052071c26e80df146907ce0f988e10c9a026404b8667078607dc25ec3bf15ae0dd443b41f7884a10bc25e845d08be0c3400482310ba209f40fb861b0be221ce5ab88dc8be30d0c26189f90c5e31b225ec20f0ba1088616385f083e707cc464830d0c9a15a431085b7053212f20f9c2990c9a0c3429486650b6e112425e862104421284319862f09d207ca25ec87308ea08861e182210bb612f468c8975145912f62fb87a10f0612f45168878844321f468b88ed04160882439c873122b176c48a84bd127b2d5c43d491587862d5c68e48c98532193400a85210ba2199231cc45b11820a6431c48c18d0a23a2439c37510f918e622d868509ef0dd4440445b88b613dc45d445b91ca0a6422d44f791ca0a6443f82a511f21a1c6b888fc897b170c2fb87a105e31e0c6af42a58ace2a44119859d154a165417884bd06860a9443f837511750a962b3830d0c9a1884342864d061a0a9225ec2f10ace08cc2ce85970b2a2a94186801109ee193431b86211b9612f43428955054b0b0415245ed971e103a2f3cd4b1ad6026a27bc2f111762a4422dc37510fd0c9e51387850f4617d2178c3490ace08cc2ce85970b2a0c3434386371b960c9c25e86210caa0bc42d7808d19e50c9e2b38233187d0a962b3830d0c2e199427b8529002a0a0c43985b50bce0d8c0b283be85330a5c0a1414d832e04da0a1c0b304fa0c9c4628299054a232421585ed029a050c4d7845a890f167c31b445b8cb6377c16583791379050e007827d05320a9419388c908b60e1456b8639085623142f6814d016608bc186829b089e07a419883390592026c0a18a8b04fa0a6c0fc829f0b6e0de445a89871041050e0048011028603da22dc29904fa0c9c46489af118a0a9421580b30bda053422d81f90536081c48a445b86f2116a0a6c3a30299116e6ec88b8864f0a9421580b3045e003c13e8299061a0c9c0b588c115260a7c14d844f0b6e07e42f6814d070a26240eb818901a2253422d8a610dea1bec48d8913156a24f20a6c27d0532003c0b5829b03d20a9414f8445089e08bc00480111a220b24457824d016a06240a680f688b721a4430886510a618ec311855b13c60bd43c0878b0f0a1eb437f87c70cbe121c52f4327854a02cc007827d05320c9c5178a5513062bdc10789af0542059422d4af781660c9c6ed4a559526376a517c3270166196c13e829906c205944d78dde922b0b2c5e04327840e09f414c80b3064e0a7c2db83791172221469589e30ab6088c31583850f022b5c48f86530b0a176c45e432781660b2c48a8ad70ca60c9c4dec8b9117a16fc4f04915870a2952152c0b3001e00244de827d0532005457b85690caa0e14152829f0b6a05ac15c8915145e17c44628a5586f234aa4f8c95d13e128be152827d001e00244de801510e605943308b00922b09f40078009137a0054439816505320a9414f816b135e2452152c29904fa003c00489bd002a21cc0b289af15ee0e14059830d064e0a9442b816b118208ec14d886910ca07e46c642a5840e0c9c0078009137a2bdc1c280b304fa0a9414b88b91bb2231464042a5801e00244de80150b6e0a6413e8af7070a1684059822f061a077c0b588c104760e8c1528988929b224c6c68896854b075c04e82a513c624f62be83f911d90a963c586ff0f02194444988fb18f618ec15246518f9e246c55a8651112d0c9e1bc80b2863f0c9c302831e852f24f410380b306f224f413e8299129a0b2c14b829a929b09f411d893d016616fc11788b50ace0c3414b81f7043228bc337493d84762a4448acddb01651e961bc88b48cc32a44059823b1bb60c3413e8567047a07dc14bc23b052d114611e80b702860cc220ccb9d0d2d0a9615282f501a20624282829b03f20a7c2db865f1bce1f1c38187a10fa61e145f184ef1bc60f8c010860108a22f7c1918833017219e40cc8ce4854b0bd4068817f02ba0624282829b03f20a7c2db81710252197c6f387c70f961c0c3d0878517c613bc6f183e300421804306845117ca0c8c05c80e5000633941fe81990d721d1211dc2a5001e00244de827d02d62a4414c822f061a2304059865b00222d9c0c480d101ee)) (q (ReplayFast.packedGroup 6 0x199c216808f048a2d94317852d1a8e1c62296c283042209c401282a2848b09dc4728283085a109430b836d114219944a689af0a5901a61418829162622cc0e388c10132023c446838f00d22bdc31781230596352467941239bde0f32034cb13111a0a0c41488b3038e230422e8099012e023c22f84cb098603ec091862f000e0044034824504de0b2c6b947019052117422f88dd18a6236426e8b131166071c460828308c223842f88c950b3a223410c859307f20e3c30d84cb01f60c7c38087070e12246c02c87350ef61c6c20a85550b7a14e435b4b1384ee1a24472494b87f201344a54afb8ad61882556c88d11820a94459495d8b822d2a460c27711822392474c27711ca191c32688e907122282439c0030e5912f60ea8afa84ef12f41bc88b306e609da25ec95d10e6117422f8c5311b218ec4ae85bf09792576141837911660d2445f87fd08ba114c22f88e10b3a1a1c31b88e912ba237462984e711b220a4552c50f198125761bc88b305060d24230859d08ba164c2f8888d0d0e23a4313863b0c6e16fc2ac8c95043222fc3fe84530a6a257432f85130a1e142446c84e91052041c17a8325184a1c0c2ec87830daa1cfc6bd857708e20f024aec28306f222cc1a4859d08c211742c9868711d214d42f8888d0c4e18dc266861d0c2a32541198099085e1f043e587cf0ef62a341c2839511420d8c14282e707be23260d9855484ef09dc474485f98860d8a400c25f05350a0e141885e8f7301a413346518be2223231fc40b096917c6141885f0472167455245d380f2061a13bc42f085a109413b845f08c2174c1d486828b8b088c577445b867a07541ef443d8b7608b2141c247117e20043fe845d08a6026404b808f08be11845f2845b111a0a0c47286890d0a22cc47483bf05b22c041c788e10be218c4317836d06ea006c43b864d170a0d8c6268b670f72166c30d84c311ba049c29a84d517c62c9441486e501da2ab453c428399160a0c470824708b617c42df82070c5e18c444682f517ca1a1c47486270b8a10f44ae8325009a017438188290dee075465d815a887b116c446868711d210f41ce8385048e0a0c47082f50c760dcc00d8b8506fa21dc31385f10b7e081c3178be502e222fc40087fd08ba114c04b808f08be118410c88c9043a166c1b18c4d0ab2186c3dc8577098600643c0878b0f121e1446e87ad0dfe1dec3e38d290a6a13542388a610aaa197c5a781c501c9171631d845d08be03ec26488dd0a6a041c26a87c31052143c66388d8887b116c446868711d2189c14188e1048e17c4317863105ea2f94047843d0ff618fc07d882903aa05540ac80ed00d510f631d845b111a189c2df8207117e1ff438187070e0a1e0c491874b0faa13bc5ce865f0bfa2a3421d8dc28507116c446837911661a1c474863b0506319455a42838ca21e7c1bc88b308b6223434388e90bb618ec111862b05ea22fc3fe8283064a31c438285610faa2e7c4e385fb0b8a370a141c38511661a1c474845b111a117422f80fb162620a421e810705052c4e5f2834b03aa0f7c16585fa8ca30de4459868711d2176c31d845b111a088c31582f508ba117c48d87cf0ca20c9460e80fb11ba1324273843d1051116e22d8acb1052117422f8c5311b2037c26e8b2711661a2419f88e506e6143c00d89a101f62eb462c86c716252eb659388b30d1216fc4724b2788b62b2c414845d08be314c46c8b2711d22e4e06f8afe964f1a143438ce688b7117c2308c8308b623724f0c609173d116e29a8625175a20a426b89e1117e1ff42298a5511661a24472820708b6142428985bf184a177c2ec8727164e1dfc3d587db0aaa06445714b2780ba135c3fe84530d4a1bac5a382db0d5e04145fd4a55838e0b6463349e1975a20a463d88e90a6a135c52a89e111ca116c3e149e1840e2eb44148c7b11d214d426b8a5508c21a2445982d9038e27842a888e10efe1dd43758783172618c461f4a55975a20a45f285bf11ca1a2434288b311d2135c16c81c70c4a14d42a887730efe1dd43ac86eb122229546d18b2699cf2394645c37911652eb65d684cd0c5e13a446c8c8b18f623a2645c469117e1ff422e845308c218945ab853511c2057c2c985590c2a081c1fc857901761e043c485050a0e322c3ac87370ef60c9c25b841f0aaa177c2ec818d196f027c4ab4c8b8b6e16fc33288e498f7117c2308c7a975b117c2308bad190723a463dc6850d0e119462a88e4975b0d145d688e5187f1a2445982d917ca0db400d864d060e30fc64589e1164f2c9c46c4c3f8d1222cc1b6801b0c9a0b6429a8625063222fc3fe845309aa184c61f85550a9e0f1c0e481bb0a0a2c9434c86650dca1e1436e85b718db19bc5e7822c987f135434488b306da006c183864d05b22f943b9877f0ef21d64375874b0cde17f410c85b7066a199407d852713ae23625d6c34517ca1ff41bc837306fa22cc00d887703aa0e8c4d0893f060e0f7c08a82cb0b7e34bc470823d0e3203b403c815b0312013428284d517592b2e22e845f09ce2b2a5f2c425085a10bc58e8be506fe23925f2c425085a10bc58e868906ee22ca5f1cc930e36246c3ac8ca297832bdc2614b6187f216fc24789d193a2197a31cc5fd16c2155221ec88d073a0e6c02e888d0c4e0bd426688bf0ffa117422984611782041c29a863911c2) (ReplayFast.packedGroup 6 0x1894431886706f20dfc1b9837d10ae20d442a8851067e0c1c49f83a312f208fc1268be884ef04a423088b30686167411c89eb0d12133431286030c0a09dc06f84eb0c9e17541fc80970eae1d4c37f87350e960c5c20f85fb03f2347a57bc2390686193c2ce83071ad6304c02f44eb88c222cc1a1859d025208e44f584ea84ef16741a18239099a23ac46b8803118622d432781c70baa09dc3bf87ab0aaa17ec2fa85330a720b3c16e85c1157b16e44ab427784ee0db46b349eb89c617b46b748b383c61184312886309c62184459868910ad22ce0f18a4506da14144f544618c4e1184459888f01be180c2ff8abd112a2b2e2878c070ea21f1c65e4abd8c4e1184459888f09ba236630186010d122214522836d0a0a006c32688d893a3274460348b380d2188c459846111da137406f81e310ca0d0c31288f30cce180c300841107f2025c33e87570ea603ec3528913143e15d445c85bf11b92ab630280df108a29d630184df1b8929ae04b83f914d522ce0f184610c0617fc6c9886109ba22cc2828a4510ae1a245b08866948b13743018dc50ea21ddc4c5c1c70aad22ce0f18d9308c2218426e86030c02025c1fc8753122615d42df88670d12262c45949eb90aa262e32684dd0c06180446cc09707f21d4c4898a750ae916261bb883888c3236431381e310a6188c3128461112616745c78349110a162424186670d16196c1bb852c91b3162431186270c4a078c23084750cce23642088c5309ea2d92472c377106923666c9862303c6189c31284610b12141423a81e30c46217442c87e51982219c293851d0a4620d45d586490aca1884183837110a9162631186270c4a078c23084750942162431381e310a6188c449859d171e0d24442889f006a199c345836d00361014224845c8d9f16745c745898cce188c31381e30c4a11842c4886508220d0c4a780471ab5162631186270c4a078c230889f08ea128401a8667080a10a45b2804b185a102422483f30c021b3c2ce85890c42138466885bf10ce1a2432688b390ae22861b688548d9f188c313862503c611843338b8f011e0cfc345885706da117442a446190c623cc6c98890842f138c23a86010c0a227c25080d107e6262a0f1c4611142078c30085ff042d118631284611142078c229862711b22242229c6010bfe22dc10bc207117e16fc0688577194e227a0f1c1290cce189c450805d090613840f188b3042e114c66b852d081203643678b2d163d114e45086670c4e18942308623122e017427081e31166085c27188e50d12081c4a6801b06e2233c23a850509c2120c33386010ca210bc5b285a108122c7c39c87310e661bac3c18777168e15e42a782db059a0fdc229494d89c624fc1d1858f19b1085e45086250c4e04a444888f5067e149c10b884911c30dc400d48b38c0a2384271889f199203441f9841f0e721bfc45948e18c4a2382472c8e111ca2e3a0f1c6670c4e189423088a109c2181444288b7117611d4271820703c61414293883d01b206f461d41e38c0a078c665889e922f237445c48e983663122472c33f0d122252470c68911e9237634488f891b3017446a48a19142189c63b888f08c2017468788d5840e18042df857706e61e2c00d86eb15d624fa460c373003522fe3008605040e16fc48b83169167081c18b48a188c2223663b88b490ef11ec519405f80be0cd2422c92b062d20a60d981368ffb0db400d47f186ee212238ccc7711dd1c061bb884a8ce3180c06f84df18323712230c4e108c1194621a851d085d1186230831515fd17c63f887228a5b225444785271071118662e81c705b21ba4372877b0e3e0f34338855488bb193433244538a6614e45a58bf3101e149c401442f91de2134292851f17ad1096293851d0a462c72141c8f5113e23ba13bc6a50e4a0cd419880fb070a04ec1e6804d157905ee352836d026e006c07d8099860e0cd204bc3f9140501a603488c10c46189c32888e080d301a44608b131166199c13b88e50506117404c8097085e1094230853502f623842f88c950b3a164c44683bf0466156430a861d08a620a41a6845f0c6e100c46c84cd07f211a405d8d210a0a14444508845189a19941b187190ba2019407688d488a705ec47085f1111a01a426b810708a5117e2ce834d12a5114e58988b3118205ec47085f1111a0e3c141845d08c2325410c8069155a10b629a8a4482f701a45ab88c0811f0d0c31b406991822c4c459866704ee2394141845d085a026404b845f084a237462988d900d20d3456584e7077e18dc26484c30806167408b861f0c2e0fe447084db0bb632bc5d488a1084216dc2e1887715ae0d94332871902da05ec4f5821100ca00e2034c45d08be237462988d911820a0c2308069011e193c47085db0b6e10862fa87a10f0628b2047c0690b6e20a422e845f11ba314c46c88c1162622cc45f87fd08a622341c7808f099a071c38085db0bea2524090879f0f5214e416e82cf0f9e1dec34d8cc30aae10845a8408f88ba117c5e0406991ba0a0c22e845f00d20d0c3198bc080d323744608b1311661c042bf85db00d209dc472882908ba117c62988d909ba071c460852d011e0b2c2fd81230f5223a43bd8ba50cc914b60e38283013210bc43b82d302460e1447483890e8222841428245860e0d8a047c45f08ba355c1418c531182))) (q (q (ReplayFast.packedGroup 6 0x2a760348bf08f6701a43d94a8380d2373a059c069016508be034822e94eb01a468a468d80d21a324e4c06913910c46034831094df01a45374a6b80d22b42528c069198919f6034867c849b01a4126473b80d21cea005c0690015004e0348012940f01a45794a0580d22bd24e6c06914a10cbe034832e82d701a40b548af80d222ba00ac069002927060348afc933f01a454e498380d2260a1dcc0690771264e03489c0931301a44cf498180d228124a0c069130122ce0348a82911b01a44c943cf80d2273212cc0691311026e034809a80db01b41a483cf10e609643428b2690e7191c3298ac284b30f3c03683490d0a2b0c036834906860f3c34284270c56096412f4855944210540ff80ff10e61032281c7770aad097e6f088f884b301a41e786310c6601b41a483430d0a2b2c14c83db146e0964215807d04be0de4281879909c2200445a85251b75200630185ff0a83143c5b0450380d2180c2ff8c4d08fa1a0426280c31002354212fc06900fa204445d81c704be084427084eb14020b2c17082e9013627040b285410d060d942ea861f0bf613143d481a10ef62e940c244eb8c0618042db844d162629ac477425f80d2204403e842b0532313c00b8681138211f426282e901863544282844d085e28040fc8aac84b301a4565829907b628dc30185ff04b20de442a879900f208442758b3d0a7a05a423d85030a0a147c12f485580d2180c2ff830f189a059c23e868106d2131413f87b50186140c400cd3b0a0a097e45a84e116c109660348811117620042f2856504fe165412f8259160e13ac4e08079189d20065eb853d08f6131451980fb0a0a10bc51086c7122229d2275c5e50aca09fc4008594884f377444a43db974e0de41e843d9910a18ac45c43d1910a18b445b43cf80d2017c0368349117a0ddc4278a7b06da006c3268343112e18ac47d837511022a4431688f7102a18cc1e783d10ece01e410888b311e2137442a84eb030a260c0d1829b04f60efa1e8c30f02ce11f41b4827b077e06c40d684c4879f017c427864d112e18ac47d88810b3a2a443008c4d0ece01e410888b313f623c426e885509d619941b285b70c3a0b141fc840919a101b602f8129140e22341a7806d0d0e0ea6440837d11f901b6094888d069e281c02f806d00360dcc34388fc847705fc0c484fb02dd01b6094888d069e017c03686150ca626d432a8657112e0dfc6bc862b109e23ec034807d047618c41ec83db07520a6c2278214875309ec5b385ef0b2901b60348129111a0d3c503805f16ca25041d483d1079e23f440a889706fe2624315884f00ea23ec11d806d089e0d640c2817f089a00cc175406d884e01b40b380b5088606124a0c129111a0d3c343894097830b3435b43ad840e0eb24a0cad716ca04a4446834f140e017c47e889706fe18ac316884f11f623dc6268767085618cc31883d907b6113c13d8b670bde165430d861d06ca25044ec84c4889f01f414d844f006606225b2c069025222341a78a0700be2d941d483a7074a0f441e7886911fa205444b837f013618ac316884f00ea23ec47b823b04822f046bc8169030a147c46c4bc190d2159413f829b053e169c2ca82150c6a31dc01b803311e205fc5d6c4751b992d963438b64974f225431688f4974722545eb862b0bca23e25b2c06915ae017c301886911fa205444b837f0c5a213c47b8c4d0ece01e45b28d7902d20d8413d824d030a05fc28f80d111e2301c5c2c7570dfe29825b2c06900be2b5c626876700f2205413f836306c205ac14d861f006e22fc06f88f109c63732446ca07067e2b0c4468b27932e22ec1be886e9587006c62a8ba2911b01a4503833f1596017c53d83070ca60ecc4628299159e0d9462689cd02d205945e2807310ca22340bc8447089a110c6ba8ac3124d22360348a07067e2b2c14c805f060e29ec1d98acf0ca60d940b48865189a2f1419f8acb0c662c4c38c888d10ad1c661bc871910cd2c4e079840109512b2e51b884d06f220f253dca7b11f9281e0948a070d120d3a503c05f140e2d02522c36f00352386470883c940f196c02f83751a3601a402f865b06da006c4da837706ea270c27c83b3076221a440a884f013601d445988d998ee23c242ac0df00be213c30186050a0a21542908dc51af21d5c4fd86ff140d22ce034884f0532205432d89b50a4e199427585c90b96061c6bc80eb01e610c227cc36d00360c1c32d89b5159e2b5c32d837506ee0db400d89b506ca13ac27c88551a3621960348ac915ea002c5e248558d0a14a442744eb8cb626d433286851a3617242e5884f02d235e225fc527084a09fc41b44618a5e19ea13bc4a1006a128a02fc62700be118413b889488c3189c02f84610c4a2244271888f01be180c2ff8aca84ef017c31384610c4a2244271888f099a23620f1c9130ae9017e0f1862300be21941a184bf04ee23e225fc0690c460de41bf83731172212c00d830712f229ba13bc4610c5e01a4311805f08c2189447984e311da078c43283430d1222e41b68375148a006c43e85050a220c1c326845d109625e42e48143139a15ac699862108fa2f1202fc4eb047216741a1827708c2199c09488550c9e2bdc00d836d1a1a08e44e9868b05ca33742f7859700be12fc1848337174e10ca42ac62511ea0de445b893f118113ae034827703c6) (ReplayFast.packedGroup 6 0x6c47084c501da0db41b781b102aa055c43783bd130600a40128db885630ca460e8c7b0cb6180c30086251026234c4738815117a21a45f2837706ea0db42678a0f05b2081c4278881115613e41e78385013a0fe42bc878b0f121e1439286eb0d461e8c1e6848f0bf617f40dd850d0a0e0ac42d14c838c06180430288eb10c622dc1bb837506da081c424887b003619341838979079e074c64184cd07f215e43c587890dfe1a8c18b848f01a214145454c83840e22dc16c86010c0a0fe42bc878b0dfe1bac511831698f713a431b8c670c4a316408e8c7188ea226c658858f124e27e2633c815117a283c1bb837506da213c44088ab01de149c632ca8b079d316645b837706ea0db4424887b003603bc2938a8b0c9a0c1c4bc83ce983b15fc19480230c0220644198821183a2b14312837706ea0db416c8385105a205c40d881f0c9a0c1c4bc83cf013a316441584db07f215e43c587890f0a1c9439b8ded079a10542ef81bb0d6d31662718c3a98ab139c61fc11d082219f2259c4b30c4618944794b799066188c4174329804618041a2863310662084312882d06ee0de41ba836d183a205c418881b103e0ca432683b1116610245628c3b1056136c1fc8b79082930ee23a85e6983b20841bb837906ea0db440b88311036207c326830706ca02cc5648c4d02d21e7400585cb0a52117260cc5e50aca166a470c8e106ee0db441d4c07801a00143be48a591ea0dcc45248a391de0dcc4514bfb801a0014007881106f21e625f8c8b516ef0de4477489d86da22725b3c8b506da228a594c5210a522db2537c33b14de01246ae4b138c3a08e42cb8d37124d29a61d98307067128b62418425085d27ae11a809a93a316dc66849b78306061c0d080a703b9249e1858cec91b30dc442648d58016004c00a8792917f004c00a800b0ef90eb630083ac90ab1494589476b847a2552354c0f3094d1a061bc836d084e22a44da83070c41150628789d089d7011c02584c6895f0de458344658a8223f20bdc6910ed614ea036c8d910d1017e1d984f88047017c257817b00460f643438a808047017c0bd84af00461194036859d0c6e133427586810d0e200445a468180be150630185ff0a8223c2275c6a9171e1a1c1e844af8046196c232806d0c0617fc275868702f612bc45a80df09ba143c534837306fa2b2c56188730ea221bc18383b3053231341b287c712f21e640b2865f079e084419785b7124d12be34381290bfe12bc2088ba509c2138c23a8c53129e14bc340811f0e8216fc3cc87c30a0a09da338c3f316cd13ae011846500be20540bd88bd06e6006c1bf8a6f109d12ce25988fa82f70de4011c05f0c0618143388be501be13740bd84eb0d0a1a1c40788cf11762e9c5f18895038e12ac2bf802309be0fe43ab87530dfe1a9439a885514bd13ae0bd805f0ce22f9426e846500da180c30088fd112e2d0431581c711f6167431b84df07f21d4c3a8873512261ddc20a85750aae10242db850514a105ee02f867117ca1374232806d02f61a1434388bb10220dd468d8acb158621cc45f83b3189e0f3c564862f04220ba449384eb0b9922fe4088acb158621cc1d98c4f1a660f3a0bdc05f09ba180c47e8b41038e05ec47d81c709ba137c3a9875112261ddc1b68a2d0aae1e9600d86cf8b6e141422e417b81be180c11c817b0eae137a338c46500da017c33886a90d0a2e9c3678be28d53225c315862d11f61b3c47b467188ca01b402f81290ce21a14354868711751aa6094805f00da11943388685095e23e431488f509c611d42088c530d021d044a7811f002e09dc07d852f09c2120c1e181c70aaa1dfc3ba86a50f0604dc6af80d91a3610bc5648ac28ce320546ad88f70c5223ec257cd930b3a08e44f54465895e19c434384650f4a037c1bc88bf10ad11963388687095e11946ed8379110a18b42294671895e119402f886911b2017c44b862d11ee04a43008cd70812081c2df8b1916ee15da257c46500be12bc34286871176219c5d381c705b22ca45f2805d09c2138c23a8a550a5e131410380fb125912be02f846510d223f444b8b410c5a071c47b837705b2213c02e84e111b2138c4db80d114611196232865b00da12bc34386a906f2143c42b8ac300ba0ecc57480fb0ce11aa609484af0d0e119403688d50d512fa63ba855491ab196c1bc837d158621cc45a886f060e0ecc46289c315d20d941988d8f19fe162c63746a9825212bc343846500da196c1bc8ac310e622d418383b3171e2fc2257c46500be12bc43444b38c5223da257c05f00ba196c46a8a7a88cb01b435486850d0e22ec43381c709c2295429784af11ea1c642718b8f125e10442c68465158512be270805d096612bc09d8b2d16311aa602f886911fa2fa45a08be500ba13840e3837705b2213c2938a0f0d5219943d18b2297e30ccc67f836497d3037c02f860510d223f45a082d906ea220427c838519261c7410386f7062d2f96478868511dd07a60f4824097c723e4315889489bf137c04b4bb18a462cf25d2c8b70c5222e25b3c50509512c1e58388f496cb21ec314887c960f18a447c4afd88ea36542634af58416081c4284af39762130a568c5051415179e293866504ee12842e5840480d301a42f3429980d20a620a1c06902850a5e03482968cc301a43304aad80d234ea1ddc0690775)) (q (ReplayFast.packedGroup 6 0x52c0b689e9178a10a459f8a50959f0ddc1ba88369573218c4308835150b14d44a6435b89d20d6c53fc8bd10d229ec47888151b7a22041dc87fc86b713a46e584cd06b622dc42b88b508d2288c45d863b0a1e29fa4bdc97b0fb129fe5b088b4944722d423485350fea22b4266815f040e0fe405d85050a0e29442db8327144e177c3c087890f0a1d643bd87a313ae15540c68ae286b713a41ad88cd13230d143fe830712f20ee43b5c37510a112062ec8b5086b71ff42748345060e25e41bc837506b623d41dc887a86b70dd41bc8345060e25e427484cd0a6a0d6c1dc887910e21fa443a89d305b211a41c28b250dca1d4449989d7096a03ec04c821904aa0944209831509250d6e1a28307090213a426688ef10fe0a6450e8991002e01e40c4817f0a0a0d6c030815101f6275c3ac87730a9d0d6e0b2830712f20f3c04d835b047e0cc2240c1490ed50ee6326830705320f3c24080e70771120603a81d305321934545817f0a4214a40b38481178a19440054a1d81ce03b400b4a1b81ce03b43c949d38c9a0c1c626836506620d8c0b48c43090219424cdc0e701da1e9a4c8c307022a059c06787a515092536234846490e711dc519486582ce05fa400c189007214a420147a5829e1dae0e989408ca3192465c45a3823e168c4e9460580221daa301c04d02a118060b380ce88cb038464b44538b960a8a21ec00b002a114a1ecc5670b350f46020843c875b03b403081d302a50c4621b8864852f1adc20e4217847227220d8c239139209ba02fc1d903a2026a011c05f00461a1c0d8821716f212cc62a87a4842f008c02f86870d120a5c10b84e709c60f444184217899a266c10b84e908ca189430188ea852f017c3438689004606c414b831106e6006c1bf86370b3a0f6427c83ad0c4e213c0ea86010c0623c2300c47501de056c2ffc4a5005634e21d6c5ff183a214c2df8991075913e608e89a087b31a1c57b894d07a3180c41543118c6e167401188fd10ce20c43138207112a27e408e88ef0cfa2d4c26d83f90812333a14bc6870d12085c011899b14fe0dcc1be801b127e0c1c024873b03b227041d4862510f5085e47e862511e906c61a5833f15ed017e02f81b1042e0a5c1ec4217842e017c011859d062220841a68a1b07a1114e009879c87b7074c04d4311842e167402f81b100460de41ed8685143a20c210bc05f042e0f640d8829786f21a145f14217842e06c402f83db0d0a22ec42b84ab08a6180c5f842798b920c4210bc1b100be21cc1bc84f907b60ddc1b6801b0d0a219c16c8b2715960a5c21384e70c0a081c30082790c62085c5f88b530f161c9437f86eb062e288c33781b3063a0f3210bc81109ce120c23a821701de194429284a5155a34e45d18037006200ac60c827f19620a6c0ad84c113061a0a13cc379040e2b2c1bb84e710022fc407782789003136c1fc8b530f121e1439b87a3082a2ae43404279890611d410b86510a4a2ab45d182788c03219c3008219048219bc15e82b705861b8c627878300f2378a1edc68507b519b62ea86808cc3149c65944af8ca631921dcc0ed1789017e0d883b900be13e42738c830cc1017e2578ba506f22c1c333837506da2d9402f801a895f13e411c859d0686364c6e58d34877306c41dc84ae8cc3139c1a2866c8b2302340ed44af895e13e41a284e7082219b227cc68509f112be5d28685095d0ee60d880230b220ee4410834509ce27e445a86851176180e26d8800877306c42c880230d0a0ca427383b88b2306c401185ff0b22208442b88b709aa180c45d8801075a16fc45a878509d21f1c3d1865f0bfa21cc5618acb164e141416583b3060e198456480ef094612a45678c4d15f20fba301c667168116462c88ca709f206c431783b9868a21cc5618acb164e0de41d98307189e0ee407680610c05329e34281b08b2306c42c888b7004620841a28953116a133c4a988b50d0a200445d4a8189b6135447549ad81da2656030815a877325e41dc8331066608fc08c809a8c07074c0ad459183621a1427c83450c6e254c1a2866710e62b0c565837907660c1c4d6881106620d9408c860302d21644367c5430d051a0616c85fa8c070d1418c8ac315962c9c3408ae9189a0f3c0a481450902265454541b183621e9453f802315ee139c301834d1999180e30186ce8f4b2a04311862711251b3e45e86271109180e53f802315ee1e9443484e70c06081c16c837906ee23f442789b911e2136c1fc8b530f121e1435187a306da123c2fe86cf11551e9631388530c4e29fc301820706f20b641bb8895194e136c1fc8b530f121e1435187a306da123c3d285fc994f223c2968216983b14142878517111e33dc41c4a7f94fe189c312889095ef20cc313881c836306c40118af7104222f43118625117222dc2738d9295ef0d0c0118c1d15ee139c645c11d0cfa320e0478c718b3a104257bc023183a2de46388af70ff931ee0508b4a98e3008c6c98b78983b0d0c259859d0472266c6c98dcb058f165c2cc861d06620b1c6094b538c022d4a5f2c2191573102455c49f9823a31c45c7499b9066189441645a38b1e19f227cc023065106c60d8868a8653266c41041b18652008c0d88b790966139c24342b190ae343c6de886e83630ca460e8c7b0562320c273811d0c6e19f4025858f13f20cdc04c861f124e) (q (ReplayFast.packedGroup 6 0x10246788415066e0cd404c872f070a187c00d87cf098a19145ea43d997c636ba0a2c143068a299c31b81450ffa0f643f8822d093314d4540846907f211945bc82d902be1cc43ba87a10176107c3098555172e141c04f81bb17e50f661a2830712f22a041dc8af513a616441ba8879081e0b641ec87d30fb21f5c3b0874b18ca12645e38a1887b30b6429a83850cf627542ea845907b203441ba83170fd221c437c8b2487b30d1418389790c9a272c1d7809b03a605540ad832d07b216ba2c8c8eb1b7a21ea0a2c345028604742d18bc907da012c6788cf5066e02642c881a301da0ef40ab80290289299e1a28be316b2202c46588df11da23cc1b684cf08d20b6429a801b08ca0c1c326884b12f2272c6578385075e2c9404d86e51266074c4eb80fb0132299c0ac4c5596ae23aa5acc7fd19ba0d145ac80ed01ce0dd45d8893c96b30d145ac891497c710445e4c345023a19f25d8c3070c9a0a644bc8bc496b30c1c32682991396270c4bc8caf0136074c2d7815a957719442518a858a3a2ec21f6c11d0cfa33ec1f64a2b870a166c2ea867a8f4b120c32887a5094527ae0b28c5493570c1c0ab815517c602ac04d49a78a6a12da4b5c527160a1992493c11d0822253a3d2c425108d1e5e0d98aba8d5b0c1c5ac41f38a662f220f2c61f124e28aa0e6cc91111905164c182bf075e269c03c829a828707940a181f311f6139c47b8341117a13a447884cd0d5a213c0e6814501da039c4c78766839b102c27488f1099a073407d8a9b0ebe1cd456f46ad88d2070407085110b4b25ac24841cd8682263c20584e911e213340e6804d00ca1d9c185833504320fe45298797083507361a08961131e13a44788815099a05443d28c97039a0c2c11a85a50ece260c2ad83f904ce334410885c311011a760f0858689ef083c13382e105d2026a136c4690d5a1e3c1fc869c83e7139c0a1834103ca07cc0a2898f04da0ae645c8b57116d09b627484e7099a09b447688f308d214d4232884b01da039c3be426d96ae139c50d8cb883e7139c0f2822109d2139c0f284cd03e6339c54241f389ee052408c8115008e03ec27484e702860d040f284cd04da23b4479846904be14d425b875912661dcc3ea8b73003635ac04d854f03e614146d2877c84db13dc0a18b570296046408a804709ce0d0431782b90e821e4c4d5832b13d609b24d5c341131234cc48a42b9808e0cb413782b901360ba448a44f789ce079411084e909ce050c1a081e5099a26ac1858333070a333c67788ed11e613dc4254cef999e339a676c51112d62852673c4e719bb2d5c3f84ccf86820c2c1998335046a00344b0809b07621ff24d5c1430682263c27484e703ca13344d58cd900ca333c542c8ed11e62a144254cd98f261e9c542876e999f333c3fe4591834616441de4ccf82860d040a889ab131e13a427384cd060e25e41998941070a260c0538ccf0f261e9c3b784f78a6a13da667c4e909ce333c01c840308920a8c48a4ccf89ce27ae10889149357050c1a0898f135627aa665cb570f2527ae1a0889d134e00140328ccb05c2084411a826693570d044b08307135627ac1d889790135325e4b08c9699970194076896102a2325e0e6809a93d70c1c50447bb87de1eea4b0c06703a605421edc1cd07b5169669e89eb066d132e233860917aa132a2c2c6070cd2161227bc511038225843048464828707940a184e70441090e36a85a4828707940a18a7b04be139c5ab8dd28287079464b834509ce13a447b88f10ffa1b7427b8a0f195e0ebc183886911f6102c47388d3102613340a18243066a03ec54d8a190eb5325e0f28c9709ce36ba64bc1e5192e32e2662c4e9108d32f65ab884a99730ddc42584e719672d5c4244cb189d223aa657c30706c60cc415ec2bd1b1d325e0f28c9709d2139c4758b5711d9325e1b6801b06ea07942738c97060e19344e584cd10fa23cc1a28143138614d423489790486026c19a80fb028a275c545875b0a0a329e4888906992f0794273836d00360dd45ab8307068a25e432684cd10f6050c4e183cf048601d419a814515161414290852911aa27ec0fc87bd0f42176c3404c83878e1542632c3e507ce231c29a84b498ab07340bf4ba38a5235e25accba316b1307601f804309752f8e1d78337057a0d8a558c00d02ce2ac404d4ba3867207c41b14b79907e1f844218a19108d2d96290818296b30ce41b182bd04852a9e28880e1154d039605c80e496a72b943b341bf837e15521e4c53507912cfe3e7875907ca35344634499807e010c54d880687e3147429184990ca2188421b800b002a004c1f84b0780f21e9a57bc0ef133528661fc87831222081c2bc87bd143215742af8b588f7b0fe43c189110f7a284a432c1bb0aa116be1d8864d01360184052886517890b1e29a8b5f126a275a0f2c2c703c90d6e2cb85990aca16ba163c3410472372c2ce82c683cb139c1ad84e9099a079445e88b7116a20f429a846901c2144424887511a4d07960f286dd86ee213a0f2c37909d20794116c377108d079626681e511ea2a1442641e5863213342748ab906da006c103857f159e0fe457b838506ee212441f87e1108614d423482d907ea2c940af86130176176437287850a0e1cfc12885790dba07941164af78c9a0d14183897909d2372c56b833306c60d9408a8119028a) (ReplayFast.packedGroup 6 0x124e01f8041063d01562748054877b00c420240559b96139c034805510ae214c6d78861099a218c1c784b510ce0fe429a84690176141452885b71292175431783b98b2616642ac82190aea350c3f1405589ce13340348055116a22dc2348535077222ec287854f194e1dd21dcc06900aa139c4428dcb025222dc45a87f5116205c426683b91172162c27b43b9944622da02ac3b91b96139c1c784cd077a200c46188d711d60bd416c8b25040e1b94382893304ae240c02d805508350ef61de84cd071e0bd43ae84690a6a1b7433684928ebb00fc21689f28dbb116416c83f48cdb0f941f1875c892713341c784690a6a081c50c83f905b22c943e980bb0df21e1451a43bd871e133458088f30c5e124a1dcc88f09ce224429a84cd077a0e4c1c8888b110e1fb450c86e30eea1e8416c8a79172e0ee42a743bd89ce22446e585351116221c3f684cd16ae0b644498b2507ea1b942ea866f0c5e0ef20a1c30f022e050a300cd5317fa1adc20a45af83460efa2cfc16916c9162e1cd839d0a6a102c1e4875f0eb21cd43b98dc90396155227bc40b156a305c1e444b58a6a143c4bd8d9e83c71d4c30381e28927224446d8807118e286438187a10fc608643368598890f22445ab889288370c84191810919c90fb62ea83bd843216621dcc05b1b15098e03c88008493059c6268617019d076e48d87cf1b2d05161c783891105050e23e8600817334e401b84a480d301a405c8c670d15050613d8d8e817301a447881430282364c1de88f708d2133c47d83450ab6239c4698813063202e42058d8307f22b7c397873119a228ec48f89110b721774529848f16a21b7c1244141828601a44788141028a013443488bd06ee213c0ed84db11ce234c4098bc9081228641fc87310835051603488bd0dba050c1a28141028a076e0348a7e828b0ee408e83ed01da055a0a0c143068a121a086c1db02b101a60a2814300d2364c2c54069828605146c980688173102c094846909a20fe46c1841b03fe083439787310eb2244454d84b50926066405c810c80d305141a08591028613dc032806708222f24034895304c609942cf81150232050404d8d391ad6186c30f8d9d07dd167e4c789e1066901a60a1814509ee10445e4806700ca01a41a085911502167c07d81150232336404d87411ad60e1400d894116ae0b1c476459f950201941a0898f19b20c2c19a82630c6d13de0348145068216440a185af11fe167c4a68115023213541a088f3122a13dc2ed855b01e208440ad81db015e029c572803904320fcc576878f0f0615d42db82a291ff0ef454045af80d205141a08591028624dc2cf894d022a04642d783411092236c40388c711e6245447f84f78f2608c427b48ff8bb6156c0e080f10422056c0ed809d014e2b9401c821907e62bb43c78795123e1e0c3bd879f0aea155447f850b0bf616e429c82cf12ad25361a08157131e03a407889d2926f05140a18069077a24dc4a0c84911d6070467649378a6a2d5c476894d10950ef61a08c8a86ab31c431b4069828a050c2cf83bd009a0194033806915020d52034c06700ca0d042c8895301de25ac69c826304ca045430d861f07de01a46ce4355828605142cf83410b2224dc07d8119013635ac00d838914e223cc47583f917520d5420f49378682263c49b81551282278618589d399961df249bc0e713a50ef60a181450b3e0d042c883b9077a2a04077865d02b6074c04d823509aa299a1dec143028a0d041dc859f0b220ef4077896b0cba056c07d868b03a6168c04d8467046a35ac533801b0a6a24dc5b943bd828605141a085910b3e278408c80fb07722ab404d81d302b603b44f48b570efa1d041bc81f707792ab611a8d6b00360e245338a718a6a2dcc16387d911da1d8466f4a6791e6245427b82e1159a1e4a4f4c119068223cc50d823109ee24524f0c3410772055c4c780ed13a7286c5ab877c9357278425b49918baa37a24b5c0ef0682055c0aa896100ca250430f8c2d0949249e07887988b4703bc538459f868230fa2c8c047009202440498d3d01320ef21dcc11501ce055a158c93d10f90516345814510ae050c15883b90b222384293866107e62d54437859f0e011646493883d0b22198c2cf837b10dd167e2e585c9167a11dc61b4591907a1934183837b0cca21bc28e8523167a1ed4564865106d20ec423c89e8877305141dc42b182860d1431b814510ae1fd445688b1025222d4158889907f2136c50c85910e621dd43e988b7083e2e545d9853500b615542a7851103950ee60a1858a8563051445a8143068a18dc32d87f710ae1fd445688b10b160ac41fc84db14321dd42c888b7077214d441e85110a9d162e1a28c3f044105160a2868a87b3185c32a8aac828b05142c583d91142050c49388e487b305142c5814307b236ba2c5c7fd028a167c0a183d9068a254c2d1864d060e103c1bb89270fc2210c41f880512d60e14198833306ca162c08a8119126205b24b5c4d505b214d41fa8b250baa1b9437c87850cde08642cd861b0aca10943f94927868a0c1c4bc864d01de149c33089cb094626a422e89ab08ee11246348405065a16ac005459f868a167c4a9470181de25aa2d7cb570e01168e1a28c5887b30d144fc8926828b1a2c1a281430c6e051443083d907f2136c2c88991157116461a2811d1792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215c1cd839d0fea22b445884930a0a1434283845d0b6e2b8c1fa87a0892722d442b87f5115a22c424989408837106c4a6494189b6153a482c5db13ca1f6c3eb870b0e92241248ac6f514c1140e07280691282140c45a8857110a1fd445688b109b60fd41fc87030e621dd43e9841f0ff6153c5de867b00b6063448a4941916a215c44287f5115a22c420d890789b614d429c83f507f224cc398841505b62f023aec42d0ff51536267891b0eb21f3c3ae450381ca215c45a84db0fea22b4458855509270fd43ba40e586ee039446680e500d20154249852f0a6a218c281854d0a9621844a087030e0e244439a890708122b7a483c8610986119c483494190a6310407d84c9098a102423383f91b0a1052281c85310c20e3c297853510c614e429987e510b22174281870912361c143bd871b0faa0a5c1e685bd0a1a0b7449cc925045219da281c85310c20e3c3f2885910ba310407d84c50c2e140c3ed87d30fb21c943c1877b079a16f414b82dd0d3614143328b5107f216dc5fc450390a6310407d84c908120e3c26d87e510b221741fc8941082a24e4399850d0a05250616e83cd0e3e1ccc20a4939871e249433b82290c030b3c091449381ca20d4034885310c2124c0dd81c909b6180248ec67b0cf2190c4924601871e1f9442c885d0c021f643bd8bbd0a9e141c361490384320a92361c9250c262af44a446018cf619e42ef860902be08a2249c0e500aa218403484db10a60e3c3f288590aaa1dcc3bf877512361f3c3928783188219ec33c8375079a03ec30386090c86214445082cb05ba057c14c86dd124a1d940c5800500f20eb404d827b1bc50afe06b8b42852f136c2ab40e586ee0392087c1a902d9039615f80e5108e0a5c087441b8926106c30589f6852f20fc3f08b01052d043e07282bf108e20fc42187e1021e212426788051205043e423836d00360de4426864d025212ac26d810e8837176c5a68493128a241214bc5350a72115c1c784db07f20fd438e87030e621dd462087e3043e0a5a072c0e50d150fd626d8a1881cb1ff41fa82bf00aa039429785330a7214d4475814311ae230c401837510f20a644cd87a7040e0b6420d87030e0e1e0c350874b173a19bc12b85fd043e016c65f441b80f200141c78c41100203ec1d684c5133a11ec0a98189005214a436140e5857e0fd417a805500d203941ba887905321b743d3801911d60b6446b88c310060e3c5408b2509321c140dd841a81cb0e3c4a688ed05b2230c401812902860dd443c829913361e9c0028019127206cc48e83cd0e361c7448d86f70fc6298410e80e48b0b0dd443c44938e0a1f543838749044616145a643f587ea0afc24987fc852f0a5c30044938a6a14e422b82d90926201c46389328927015458082d90a6a14e422b852f071e136c249870712361c1439a871b1bda0f342ef81c90d6e2b7a249c4db02860b64326838f06ea124c620880101f61324262804b08ce250414c8bc501da01e41d6899d0312054c282894a933b19340d9888d079a05dc3908d630cc9250626d8871128124ce26d894087eb1ff41fa82be922b141c49248db871e176c33d87db0fae1c2c3a489dc87eb136c1fa475d8fc60f245f2867a8dbb1934073830f02ce31341b4827f04f616bc0bf818300fa1484009445588aa116446d83c9126a19ea336c75d100d0fd6094864d07e9106e0e4841a87eb0b6417a838f0dba043c24c83f508d21d743368b250376072430985d902be1c143a8841b12ae038c5cc490388d20bd41c782d9122a2c9437286f90e0a24cc3378a7914c2240c10f821d133a027c56c496b861e059c6be8012927301e4326818902fe14a429089d902ca002c2e4827f0aca0a7c2da8a830baa0d8c33d89391001043e1c782d9021e00fc01e804119a9043e580838f093207240dd86130d6e0b641fa85d90dba043c25a850516a219941f183e913a125364a68ab4821f0e3c36e810e8d8727ec005410f871e0b6424c854f07ea06ec0e486130ee61dd42ec8367123624443618c41092a035c087494d8bb61c143ea867a857f01a44478839057e01a426d85350a72222c44387ed05b2250650c83f90e621e8420f85fb082a016c2ef85db0d6d0afe26d82be8ebf1e0c37b867913aa181c3af8316857f01a415f8427028a193416c83910726222c44387ed040e2504282850d0a0e19942db85fd0f561e843d486eb0f061dec53c8b9d196d250610381450c9a0b641c28c4d1116221c3f6854f0ee61dfc3ba87790dfe1bac1ba89110f061d2c52e8a7910d6034406b80e30912013414c848f0f360fcc1fe8079007225041b0836302ba0bcc2798ab30bf619ac36a49418c9a09fc1498b290cc924de2e18d5f18d90afe21387ef1116221c3f68375040e0db4435801b0532193416c89150a9e141433285cb0b922db40b485d30f3626c40738c4d06d2060c15f85ae922b1dcc3bf87750f9e1c943c186790cf60f3432185df03922ebc0dd86ae91ff315c2da448d840e298406b80e3091a2acc2bc480185e6187c54c8322852f152c1e682d704960a5a3afc48b0af1174e07685d28287039c0a1405589d201522c5c22314a5126616c8c4a80ab01542668069093220f427388b709ef22d442b8885154e03845c2449980aa133424c84e71571126602a837709ce126466244b5837628ba24cc4991091) (ReplayFast.packedGroup 6 0xbd41c7826301f61fec21883750fd20f82218c34d0c6e31c4131811b008e076c32d80b3058e0fbc2188b62858f084416343e18e0a1f540e087031222246c1fc887d03e22d3430484ce84c7193426384c90c3e276427e836482bf1ff41c7834d04c614d43ae80fb06ea057c5ab884b0b3a1534397874d0ee60fe44b78555083e0344484415f871e1d7408580fb09ce14d422a84690c9a0bd43368dcb0cb6042405986dd08ca1dcc0a783e102be08bc2aa850703921b0a232c65b01660e3c3ae80fb0a6a372c48d87590f9e0a941e4867b043217542c08c950efa053e076814e82130e3c3ae81090a6a115423482f50cda0fe4267891b12061192267c8710dea1d343c082b9091e141428685070cca2acc2db857488cb14d43ac87cf079219ec20585d5192a21f2131c4e71092133c32d80b30dba119450d87930292052c13144cf86ea21ea232c65b01661b7450d814f0f25114e0b485210ba5106e0f0822a880714e443243d980ca098e10882628573038c628414f8422019403c8039000a053c13141f181ae30020a7c14f192e100c1708a3e8383116422b867a828b01a4442888f028a21ac10585c305a62714598414580d2223c4428145107207042888a1512a20a5a0edc34d08fa045c31b8c71098d05160348055069a076c44788850fde196c0f882b9058e1e6c0ef81f7003605141ec42338466165a1ecc2f70c8a222c44387ed0c6e167444985db16ba156c21087d3060a16e42e0878306d71b546bd8abe858f0d3403280ed00f219740ad803903a6026c170845308050ae6108820f0f3507c60348055069a221455786dd01ce006c0a2864503e222445ad8535099e0b1c3ec80fb0ef609e6464815483e30d3408b863718e222ca0edc88f110a222c44387ed099a139c448853508d2119441c81db03e2006c32282f716e61f4c4bd89110daa1434283896f01c6035c55941f19b96139c448865b01661b743cd806501da01e45ab89fb0072224c59484030b9629420edc88509ce224423484cd0a6a119441c8211041e1e6c36e87fc82870b846d541138b6e289a02ac0550d1503962df865f0f0e292202ac1db0226050c42b8069110a039402a81f1072a226415c86d704f203a449342798946129455d851d0a4609e459e42b98286044c15c41f18b46215c44281f106d603a407887990dae23821b5c88510ae07c42d184a3094a2aec28e8523167a238413cc279061e0f643cc41f1916e241445c41db81ca11e430b861f0c36050c0898069110a01540ed8385072a22641b580f1093e1e6411083630cca07c4634436b910a0e5444c838508ee185c30f836b0952199422485ab1679101e3bd822f8a6a2bc20edc0690286044c45b853510ae221420380d114c21bd411781db1171101e0348143022622dc29a8857110a039402a8207083622645af87d30f06238433084070e01106e103841b117208bc3c0836b09521174203c3f30b6e15f21b5c47908ee185c30f85270a4620f41bd886f0f6a043a117c61b12361f3c3f1867b04322642089c0e50286215c034888500aa11d41178385072a2264326811301a203a40788799061a13dc36b81f511720dac5bf89d90812314a089c47510ae227c252851d0a462cf413c83d90f32044c2a28aa887b30fcc01b803113f62d54437422f8286215c034805501ca26e4442822f01a203a4078879911c211d436b88b90f4a2452117c14310ae015407289b9045e2382161c91b0f9e101c3fd422f913e14742918b3d00d226e441e8475110a09e41bd822f10dd09e62b484f6845f129420d88b915760c3c48387988287050c13c88cc828709e4565827900d20f640a180e504f2015403483791586265c11780ef02e2120c467880f11c6204447a82c309461294292851f085e0fcc648827f12d60fac03c803705360a8410384d5059616dc59287850af90b0e408822f01de186c30f861708ee11e41f7885500f2002c13f836306d206a43d9890b077e0a6c2db82c303f231a453b414384f201a40a183d9871e109a0a1c0e501de227c28f852500aa09e40348427132e1ff40778475094a0fcc2758143045e0fac03c800b006e0f6413f82a1053616dc2d48b910c42151440087030f06292213cc06904f2039402a88e51142250c3b542798a06039402a806904f21ff42e88375159e0ddc1c788490a6a0b6446d884b128a1b5c47f84a304ee03a43b748ff8c9a109425f85650b9223fa4a2c64d0c3e11dc23c810f097e09fc33285cb1639043e1b1810f06d1174632686610a4e0fcc33285b70ba2250e330864d0a4e199422485a308ee250c2e484368ba30b6457a897684f3039402a806904f114b622485d084f31fbc32d848306ea21ac1bb88390a5a03bc2d1870112862c1423b85cb04f1250e2d18701045e1b7423b83ef0b96172400547a59236076c54a89bc8a0701a402a80e50a0626e41ba8b0106ee23844dc8475106e212c36b87a501d203c43b747a588ea1b5c44f84a50f4a1094187876f120f00c401b89fa8daf159c27b45039372162227bc30d1285124e50384a281cb1a2c0728493116e14d42818069110a0e6c1ce812910ae22d445b84cf0fea22b445883f907ea13dc3988775083e1b5c2aa449381ca01a402a84930a5e22d442b88850fea22b445889070afe104426480fb1b11124e07288b50a0601a444283951132)) (q (ReplayFast.packedGroup 6 0x1a602a8377102e0dd440d836d0036193406b8069062a2b141dc8665034603842db85c902fa05cc21e84db09da06cc10681ff03f2206c3ee8823104e038c286810905960b74167829b04e6062c3e987d90ef606ec0e4c5390aa906ee1148957124a157435d418b859e0b7416581b30fba208c4138cc3105e167449c818b0a7207742aa80ab0ee609c4135891b06860864152881c821306cc1e6871b0e3a1f3c4888ca11ad9038e07185bd079a0b7408487d30fb224443bd82bf08061a52084cca10b49038e38d871d0f9e2444650849081af14a42e5866480d3035c02a8377102e0dd440d836d0036038c0d980e10a0a136c03440e18c9a196c05986650b96172421e8169030a01e414a87df0f3901a61e581c903761f74411857b0eea1e843e9806901c224942fd40e389b609b206bc05506da006c06b84db0211035e02a8377102e0dd440d836d003603440d183b910320b6406b80e30fba208c413826d079a122c38d871d0f9e1e0c3af857d0af214cc2e08ab282130f2c0e481bb0366193432d8377102e0dd440d80b30fba208c41380d101c6035c0d1859f0a0a14a41dc843d12d620642d0879d00f205fc0ae821b0ee61de4279874b16ea042210dc7dd1046209c03481090c8614cc070846b0d721f62084c9570e8a0a3c00187db04361bac337406980d217042fe81090f450a3e48e8535126509b602a836d00361f74411882704da20741478a5f0dea1bf437c87cf0d461dec38f8b990b7a0f3416e85038aaa155c29c83d98a1a24e2147c37510360ddc40b80d10346141428141a38c9a19942e585c9087a05a42cf818700ea0a540ee81a306c109b602a837510360db400d864d06ee205c18389cb0a9a141433283d90b6e172c2e480d1087a05a41b2836905260a3c14a818503ba02ac2d188190686099c1388239065a31c4317882f04c609b441645a385b20f3438e86f70f062b722a6c54d0b1715ec2c0c7750aad15ee37b8dac8a9b0ddc40b8375103603441ec85038772140c40c43d98c9a270c18389cb0cb602cc33283d90b9617240ee843d00ea33a2281c2d90be20f3227ec9db0279133e320891b0f9e0c8433b85e104551236320838f0bc619dc3ed87250e162a241e64489838e13742448c490fb1122626e8ca1012d119609e8ca90799115600e843183c2298a00fc61105f20bec501801f0d221afc209855507922df21f3c611012d0f8629485210f8a1f442e4829e87b32ac40c480790f390ee632d80b30c9a14a4290896b087a1e742e4827f15550dae32185330cf10b1e1f383e31186280c4114257887610fc2be4233807e200c51087dc81c3190c2998c830cf101a61fe898b10550156034805514f501a6034805501c213a445e837706ea0db44278881128622aa110c59d0ace08ca0a4c2231935038602a8069112e22f432d881506ee0dd41b6884f110222ac05986dd0ece03841638148829f27c44fb414991e2136c434820711e20b6444b80e1003205241c68221029e035c5c08a60844321a447888e711a6204c1fa86e2829f239c469825704a2016c6724149840e0b6407681490dea1bec37c891b0d421c7c3fd8257079a03ec3cb414985b2006447388d31026298406b81490eae1e2c1038a6109120fe4513848f0b82141c24641498e4a1c2c1e687e30376072467240e191e2239c469881309ce372c0a488f710d20b6410383f50f1e1b8c3d0862f0b16094434083ed11f50156345814f01c2015411088b708be375a110c0e100aa13941a6814483b7172413f89fb053a0ba403f414f829e1a2a0afc1a50a89053e070805500d213a41a6845f028a13a41bb837506da0ac400d8943197a1fc20a2c35508ea314c4a781af0a8a10a428e8c3481c3038434541098f0a1d442bd848e81c3038445a8377021213340a78a808213038445a837701c201541a68069028a042466688ed18aa053e070884700aa0d3466688ed1ae221e42188b66821322d41c784e711d61d7407d822d116a053c3fe865b03ee04220a7c5851169042636e814f0f4d038607084cd02bd03860848055069a3334110810900aa0d3466688b90bb61fd445681450842156c6b885b90b8221bc0ed883d0a22038450a8bb70e9a1d4c3a8891f0e961ddc11385fb18f625020edc055069a333445c855b03b60bd43fb87f5115a22c421882c711321e64322839503be2d343e98783060a0daa0afc10900aa051417a806909ce372c45b853508d2375c2ce898107f202ec28286650b6e057c1ca889907721444437883d0dba2a440a487988773082c1938b310baa19ac3c08b170b25052607683d90292053a0afc53507f225242ea83b88213136c1bb814500aa01a40af8055069a33341f0827902121ff213cccbd1091042602a814500d20dd41a6838f02121c0c38489110ef6115429a875d01f609e222ac65b10f611540fb86dd008e0b1c3c94109881e19341c7865b18820a9407d821908aa042405986dd0a6a0d34232874d0ee609e613c80d112dd119629a87590f9e0f2433d840b0baa325460382c70ef911561a6865b10f607dc36e8a1b0f2601940ab43e18ffa01541a6863718e216740a2838f07c21f84421883f1096176c1fc855b084216dc2e0845d0a0a115407d87fb0e0e1c2438287490ef61f541138d531985115626384c908ce14bc05d43e18c9a0d3431b8c710b3a) (ReplayFast.packedGroup 6 0x155a027c69b0bfa2e5c587401f803a0f141ba837707220e4c1c7838500d2071c1b6801b0c9a137406f805512220b1c00f883710720c1c1b289d9009e021436586c90e961ddc2ab85550143141433985f90cc9021626e8a1f169203ec5128834809f0db400d864d060e0d944e18ad70fc2137406f804f03f22e4c41a83430b6216441998cff034e032404d832f0ede05b4208806304e2140431784c2803f00741c7838506da006c00f87ed01061fa200fc06906da006c00e83850c9a313402a84dd12220b1c1c780df003e021404e80a10532035c041879b003201e405e81f913f62ca45b6816906ca061430f81dd034a28ca05ec91117321bdc326857b062e141428682f30c16183c468866506c61cfc2db82730167176435d40a19222193426e80df10d60c1c1b180a10166141433285ab18860cc41a18af48167071c26e84910aae119c3bf86210d4a16cc50f8c431711028648886f701be0f9c18b401f86da006c1c2864d189a137406f891117320e441c9838f003e0a6402780830f3600640ff888b12220e441c984dd16f61abc3768bd904ea1a4c0dd850d01a9020e32680d705320c1c564836502d20c42027c91117321bdc326857b062e141428682f30c16183c332892506c62ed42db82730d76255a00fc36d0036193448880df0cb621d4435869b060e0d8c5c9885103ee0d0c6b582850b422d4424a401d80d2071c26e80df06ee02843f08843107e013c3ed87d30fae1c9437f86a50e161d242de83cd143e04f416e801f03f20c4c00e808304da20e2041c3cd05b220d41a185b108ca212c10c8aee809f071c41f88430fc21374027871d0eea0f340f982dd0391013e0e3883f10861f8426e80df0dee24445cc80b310720bd44ac80ff14be02f404182dd079a1c6c38f872312361b243bd8321027a2d242ab81e1009e143434986910e7e1b6c26740bd81be13740e38959020603fc17a817c8167071c26e80df03160c6426e80df12222e6437b883f10861f840e3836d0036042405988350b62212c2ed8b4d0cf618243208539177618044ab40a180d2071c1b6801b0c9a02f406b84dd01be015407081fb01fa1f6c3e987d90e4a1bfc352870b12221dec2de83cd143e04f41638bbf0142007c189801d043609b621883208437071c26e80df027a00745df8a1f0c9a0a3c282845d0b9207fc5b68c2b02d20a54448401f81be297c00f40fd80d2037c26e81c701c20db400d864d017a035c07e818b85ba0f3438f86c917c103f606f84dd038e07ec0c580fc83f700fc4ac87ec8317137406f83e507c62ee43a98735082903f60e081c709ba062c0e081c709ba037c37b891102120c4c07e895901fe040c0bec17d0e361c7c391891b0d921dec190813d03c200740018a63091a2d4414b417d89ba037c5cc81c1038e16f41ec817c81fb137406f8b99038219340e381fb0e461dec14785050a1a11742db85c901fa09b20fdc4dd01be2e640e0864d038e16f40be85050a1a117449c85c901fb14e407e8b6c82fb071c2de81c109ba037c24886090cee19e42ec85390929038603481c706da006c32680bd01ae0a6426e80df00aa0c6418381fb043603843ed87d30fb21c9435289110ef616f41e682c7177e0b2c16c801f03f20a3c282845d0b9205f40e384dd01be04f400e8a1f03fe2eac615816910c60a56244847b0a5e28ca147c1c709ba155a10dc3070532071c04e82dd079e0f34006800512f21c7c1a186c916921d92070c1c10632071c26e80df01c20f940008bb90e9a1d5c3a887590e4a1a943bb83c90b7a287c2aa85391b4103860e081c709ba03840c5c71d0eea062a0e4cb370391038637b891101c107ee021803d04661b2c39a83f9082d038626e80df06da006c1838319017a0a64326810903f202cc07083430b220f3c03a82e913f605f6090856b0c42119c04b41218b3a08e413440e189ba037c5cc81c10c9a035c0e380e10a0a143422e85b70b9209b45d5853901fb05a424440e18922125c30486770cf2177c2ec83fd169502ce26e80df173207040e382d9040a07ec649871f0e421c8c364874b0ef6287c0be85050a1a11742db826d0bee03f405940bd86ea21d443881c706da006c26e80df1726038443582f512b2048437b80bd062e1f6c39286a50e1616f41e6813d0642028422a4121838e137438e86c709fa086a05ec0df09ba071c4ac80fb05ea311443d810310ea1fa443886f712220c5c5cc80bd0a0a143422e85b704da020c16e83cd02421c6c2ed85d912362d4419086df083509b6492826d127102f643a87e909ba124430484cb0cee10242ef85d9017a1252070c8510fd221c40e3836d0036193426e80df06320c1c1a189cb0b2235ac04d809d0436244400f81f9052a21f42ed80e10fb61f5c39286a50e9234b423240e190ea1fa443881c709ba0384282850d08ba16dc14742958686167411c82ee851f176c661826d859e04820e4c5bd039224e2070c4911822182443d8b4d0cee038443e421b90ea1fa4438871d0eea1f4c0c5c5bd03e6140a00fc1c709ba037c37b8911062e04243ed87d90d4a1d843bd8a1f003e04f20bec40314b21242084cb99062e297430589d50a1a19dc071c539124903862ea864e8167000c24040698cb601541bb837506da205c40d801b0166193406b8069070a0e3c626881d0f3a0c1c5648ad50015))) (q (q (ReplayFast.packedGroup 6 0x208445a84dd0fea22b44588351012e20f40de851103fe083410585810dee0c4c26e80df12222e64248849701aa25fc304860d07fa1a4c377873f0bb21aec1568274812f19341a883850cb6208445a84dd01be1fd445688b102e23134103885703ee025c3cc81ff041a082c22e886f0b92172c0418079167a22142768169003a0bd41ce839b06ca06cc30f8a33034a077404e86af14c61b44348813702c611b435886c6817b172c59e4085800222d402a80850a2220f4282806f070a208406f80bd10ae038444c82f7072a0dbc18b888510de1bec1a1891302261d0433280f70c32192c10883330f3227f406189b681c3196c41080df03ee11742db8a290c9a0c5c52f82f3110a0d8c2d58083068635ac14240bd800222d404285070a1a01bc02a882109ba037c4588b8d090a02f444c864505ee0e5c1cc83170dea1bf43d686cd0d4615745a48b82817b015441084dd171a0ffc283850d0a0a0e1406f87f5115a22c41a8845d017a16dc36386e30f421f4c5a48bc301c61bec48980e1175e0b4436d8bd1126d038e18b8a5f0c16234457385d90e7d0216000806f00aa22d441080df09ba15ec3ba8d1310ae0424410838501be021444c82f719110216410817101be196c3fa88ad06a2193462681f70f32006450987570ea61bfc489831714be0bcc46888850e220d0c19883830472357c45c406f8002015404288b510420c4c037820710ae038c44c864503fe083407e87d31222215c32281ff041a03f43e987830a0e143426e87f5115a22c45ec811115661b54242857482230c142b881f081fb137406f87f5115a22c433b80fd0cf21764442854b16a2256407f800281ef1fdc332864b0c922cf403e8a4114020ad41438011001203dc0c4868d030d038e03785110a0e1434189865b0fea22b4458835103fe083410583830e221c4c349869708da19042ae85d9048501be1898055104213743fa88b1040e215c03788990c8a0dbc1b880e30e9a1d4448d870d0f9e1ddc5ca8bb30cee03f433c85d9110a14cc4e7832101fe155c0f081c5010d01be02a8821040e215c26e81110ea21ddc08486a30c9a0d44189865b0fea22b44588055104205c40fb809708ba16dc0ff820d041621bc1c180d70b921c443898715167a1a4c355806f09da11b43a286410aba1d1a037c7510eee1d4c26e83fd0aae11040e2806e812f19340fc85290a42025c105886f13f625ac03c87988223015441080e381be038a084ca4d1079038e26e8a10812f14a42908b3c810b000445a808510ae015441081090dea1bf437d86ff0f9e1b34351877b1226025c44282f500aa208406f81110a22143428284dd1732038c44c8b3102d9038e3fa88ad0c8a19e4071854b17c105b6437883d0cb622b445883510c9a11741c180d70b921c4c59e869702d219042ae8ca10e85025e3e784dd01fa182404b411189ba1fd445884910c1219e433b85390bbe17642ab81c50929042642b80551042137406f831714be182c44280fd0fa624441f340fd936619dc5a688b70baa193c45c40858002015441088b501be03f4042836f05a222640848ba081c719dc07186788213000445a82d100aa208426e80df0c1e04243c1857b0a0a11742db857682131b8c5a340fd80aa20843fa888505ea3114506408580aa208426e80df010a226417b83170dea1bf43e786cd0e6e2e545d98b5d16be2d2435b8b1e810b137406f88b106a2021418b86f50dfa1bec3e786cd0d46244c5a48b9901c2124424b86090cee19e42ef85d90a720ff45c140e18cb622b445885110a1a0e0c20c8712810b0c1c326886f0fee03841e7883d037a0212070c64d06a221bc32d87f70fea22b404281b3037a20f41c180d7053201d4388801d11a225ac00c8bc4810b0d4432d84dd0fea22b407085110706021438840e189ba037c2c5409f813e04ea059c8d108e61eb2050c71b0e3e246c3648321027a0864026826a810b037c30888d100a20ffc09e874f140500063458001045a000404280a1070a0e3c1c4888f0106006a050c00116ce000402a882b0142223c0598d0111d60326083875c8167000402a882b0142223c05982dd059e12ac0e388d71186200c27080fd12b203240ff820d14c50326270895901fe297c07086f50dfa1f3c3668cfd019103f627082dd059e071c18a80dd01a6038406487d30fb21e0c3bd8b9d0aaa155c12b8b4a8193032433c86771a1214cc29c85d90be61a4439386b70abe0fdc66840c98c0e03242f986691ad215da064c6410c0e19ec4ae80c881c3176c2ad80c90b6e17042dc845d19862d2c28287d90ef6153a064cd230be902ce0e383cd0e421c8c3a5877b0c9a071c27085570a0a2c8c33240a1810a193406b8001060e020c4e189cb12ce01d4050886106860ba41f086650b921f140b4801d06d202ac14982710242099c638862f11da0cb41318c548143000402a882b15fe0b64649871f0dca0c5462e408580021612034c5c904fe0a72027c5050af500762908db28003007403481c709ba037c02a80010fb61f4c3ec87d70d4a24443bd874b046604f4163836d00360f14027401f81661cfa000c01d078a0e4c1c78069038e0db400d864d09ba037c02a801f0eb61b1c3ba87a10466287c09e8bbf010a2dec360804f07ca00041e48110809f193426e81c7010a2efc0f983910726013a042c09f0142) (ReplayFast.packedGroup 6 0x57438c807780ee05cc061415d86f220441e18acb15860e141b28165164e0d8c13d809b013a313c0ae83c709ba238c4078071112a0e2c1c686af058a225406f8137020e0ac2162c019112a233c40780df0d8a1b1c06086f7058a1a42158c09d189e006444a88cf11c6037c09b8a6305621dfc37f82c583fe297a158c8e3101e027434d877105ea15540ff853b062e24ac5cc422d838e1bf43bd86a301be01c411642a58bf615542ea8ae084f302bc0ee4195960614ea009c0d7086e004c0ca422d86ce1db45cc853b0aa9076e3238653115101de03b8343065e26bc22282e2818701d40318343065e08440618a00829b063c0a641cd8caa35f20e0c187030601f403a81cc834b354403e80e0828b0a64435412385321df2067c00d000a1e72042c10709ae14d404240c98d4e1dca042c42d14ae02146514071819e04a42018123087a01c42718667028a0d0c66b841107121ff422081c70b12138401184750c9a0ddc1ba80c90a0a198c25f84250aae15942da86510ee6246c3e785d508c22002064c4751992117413b8449080901c621e81230712100c06787fd09c2103c03885b10b3a008c06481c70a6a15545e687730efe1dd43ac87cf03b62cfc39287830c2607045ad867b03760f34303860919fa1192064c6670b62167432688c7100e22440e383771092149c33285b70192169c160861d058903262ce8c950b2608642ac82a50e061c1c384891b0f061d2c3bd871b0aea17d44ef85550b7a0fdc2ec8b4a80e301c424384e10192193447983750bb60ddc43d884901ae149c33285b70b92252446a852f10e501c632681290cce0f0c18c83431ad60c1c2c8830104f20ddc2288527045a19941d8862f0b6e062c04d8397126211e41f780f310aa01c40c484a9001606cc1f985c905620b4c1e681a50e3909e609483430602199c1e18591060e35ac326837704f20dd429382430562117404d80d70b92062c699893100262ec2091c4550806048c33383c3004600042718377106a11043fe4123819e11541c48123038e0b641e687230ef613841cc855508121062091c05d06220b6440188c31926071c2708b2f0e42246424c812307ee15cc3a585390a66277c4924455871211540674473909220e466d884a88ab1384011845510ba21644318535038e2f342aa861319fa1dcc3bf87750eb21f3c3928783136619ec1e681bb0c0e1824232c5f30aee12dc0ff8c2a88ab017416c81c7079a246438f86c9062a04f21dec69f0aa90e2620180cf0712006c1c78667077a115421e84e3028a0d0c220858888ab0ef4326838f070a04a421e83c5078e0ddc27084510a4e08b433288910b6e14d431c4451909220e42d88cbc877b0ef421e84e308ea11040e383c506ee20d440284e1057e017454a892c888311d4275864d0a4e30ec1cb8665199213dc2b4852c887b199c1e18416877b0e3c1c281290cce008c1e18001087a0ddc3f883bd106910f61168853077a2242116c083060e1934293822d0cca0d8c67f85ab18860ce2088c30702220cca218cb5711e9106e2b08582883314bc629441780460002088ccff0221032601180c888070f0c1f6c6670d150f9e23a82ac87c308646824397872e128a1ecc0f303110f26021803d08390ef629a82be8773085401b86a880df01bc09d439985b22c6451c8c92872f128413b80eb07d50c7e2718afc83b7041c48d81db07da0c7a0d1c03707d505060788994819f033c01183c30cce0152067c3791062008c067882b02820db440f8023019e20ac1e1837506ee206c40b82990726068a0a0c52702810e4e07580f30f390e4654e8664812f025c1a9c5250a3e0382190cb5710590c4e02180410b0d0c4601180ce85df059c3be41f58b6607d42b541db8c4e246c3e78bff14ad06560058015178906360c681910c160c8a0c9c7cf123606540c989d5064500b64fd802d03b50a5e2148296858f0d0c60942c389b61ef215fc4e114a90a5626b829484c70d1413142ad80460b0a14bc08b1ae906c619d81b0852b04145b5428f87362cd20edc42b03b505162718144850f0fa455942858532364213ac02312b109b626d895a84930c3c124426b86121812131c4e713f1095e31185c484870c1c4e542338c52294a116c64d06c9086e19e84f883f70c2422841f380461fea0e4c0230fc5070e22583bc8377070c16e83cc834f0f0c56141a58f0627d20c5c5a90ad505f66708a4682e31bdc488897e82db13444b7414186ee205a089c6e304a504461838331195e0d8432a81411885042610e869281fb2c4453c40f78cae3132071cc9115aa2f5a070c96b0caa004a06ac06702b5033e333848307860002061c4490071025e0b389b71aa2033c03e861708fe25aa042c93513a901be3648d76803f148443b40018d16021403780550002025c4708899072a22141cc820710ae0d0c17b864503f20e1441088b509ba1fd445688b1041621bc06185050a1a141c07b85b701aa0d4c00f40d58a0e143410681ff10ae221426e80df0fea22b436387d301c204dc06a80fb14b21d3419b87ad047225b2070c1c50a96249433a40d58d8e08340ff84dd01be04dc52c84de803f08340ff8645122204443498ab3003d030e105820d03fe0e641cb82f70c8a137406f87f5115a22c4509874d0ea624443a58581038a1abc486869108da1eb42b785fc812f)) (q (ReplayFast.packedGroup 6 0x221417a8085020e0e741cd8325062205ba134c23906b609a2009cb57117214d40118399184a004c2ea88990b320b3c10c82391796215a1ccc0230c16181c30483170aee1e043c487590ef612dc0958554802730942ea85990b26156430e85650aee1e043c487cf0ef619e42aa8385037a0d8c1b2883d188605a4009425585b609521c4c6eb15d50d0e3228bee865f1a14169432d89c60b4a188c059038a04ea180c0d918d502f62e480bc85c7008c2ad8d4519390b7653086fb12261a84103855b16fe27b4209857885a7105c45e42cf98162212162ca4f0cbd0ae6015819485630b6c166895685270a6440d4279853201f403a807904b21eec3df8da9140909ce2eb841a845b09642d5422b84fe05ac14f4229849a09ec6df42138532025c079879883df01c4478801d106507b606f80d9116a149c41e416f8b7608aa07ac68500a9031607a8033018a21bc1b7837d06f6226441e80eb03ee1e62062c033041e1e6406280c701d62b2c470864d06d20a4c332851d0a461ed207ac0330426085459081eb03de07b407a80ef053208a456186490c962a742938b3d00fa0a7c5c8816f04f20612114c6211262127c1c88ac281eb03d411486211262127c087839111320dcc45d422980462b2c323805483b7138c66441bb8caa043a0dbc91f0f9e34145238b4d173e086420483850a5e358205bc6750cf60aa4114400189ae14d431284ab0efe1d8c39c8667081e08bc5ab85550a0a22e40de81b9038a20f40dd84b7026202dc0ed841f00020fcc0db41bb8fb61e2c3fa88ad0c1218342788675124a10ec21f8574816f14d43bf84d70aaa06f441e8b57117207140dc822f0a0a18943ed87390fea22b407d81070262221405b8385037502de33380b70002107c1f984a703cf03cc075879883b714d43bf84d70aaa07140dc822f0c4a1d8c3fa88ad0c3e119c25b80fb020e04c444281db070a18cc19941db8fb61ce40ddc91d0876107a0dbc6250fb61d8c25084a90c36119c23c80f3096e1e6407d8107110a08f451580b6812f03ac04b41a780e21a2443741998c9a192c0b741959b02055a0bdc3b3074623f403888ba818313945d640a1833207ca031c68500c6233203bc3430b3a08e451e861d0b2d018e1e18ac307862b2c329807700c60f0c09482990182025c0508005042201e40a1817102f6002c13f829b05d2264c444809a82f7084403c8143000a1004292801f104a06243d8809a812f0c3c04b41718a3e33a20b1c07900722be413f829a818303cc07580a186f2005a04ccb8f0a5e31c46294083971e31c457e4077803a2dda031c685132d013e10683c0803b01c403b836d11560f0c53d80df003a071c26e8063040e0b642d183cd0b6e1c74027845c80c701c403b83c314f60ddc42783751102071c1b688ab01be0074050889700c61d5c39283cd00ee01c41e18a7b141e0dd444080a1112e21a41a1836d11560ddc42780df00c61d5c3528a2101f6026411c88fb0e9a247c10c802315da175c3a88777102a0f3c04e84dd038e234c4738813059e155c2aa8b51036e1a6a031c86900c605b447b40638106283c40a83cf06860a64031811f065a2d4a031c343013208e45078815079e0a6403184110ece19f43178d32814301dc03884dd038e037c4698813003a0bd413a80a101fe040c06083cd0e3a1bdc15c8162818301dc03884dd01be071c00e80a111a6239c40982dd0181029e0c380a7030501de34280768143041c13a407786f201dc466801d165501de4cb81a706ee213406f801d038e137403b889504ea041c05088f480ef20443298351060e0ecc1e782431b522b24627836500ee2f5a050c4ab003a01c426e81c701be203c46788e3025209d408180ff014200640b1849b037603020b1c71b0e3a1c8c48d86f712221dec0e48a5f173215540f0817a814300740e384dd01be0bd42558997034e0ddc42682990046203c40888cf11c6194c0948c4f002e264c04e82e900c61674060849b0e3a028437b80c383f2297a060c1c709ba037c00e827501fe040c17a82cf045a1a6452f82b90781018e187806280db197c303857680c70a640b3847d039a2bea00fc063042200e200ec377078a0074269807106f2030c47e88d311ce204c1c2884f06ea0db444088ab0106225c08382f514421b1c3658171183d0076061807111ee0de447e8a0f11ce204c1c283c3025201b406f837706ea0db4427888111562b5c2e485cb189a020c3b38d79112e006403c84ed003e05a400e838b071a0bd429f836103ba09cc04e86990d5e1b440b180c103fe297c37a86fd03ce1b3418d8a20818301c446988e710261a4c53180c10d8a2882036c0c300e20de447e8a0f070a120c1bb837506da19944278881115614a42908c4d15ae35e43b3827f00f20a84108806c81871a14061415d84162cc2061c37901860db40ed40c386f2037c1c283c309ba030c1e283c715860c1c44a815d020e0ac409b415d86f201c406183c315860c1c44a838d07160f1c17984dd11c6203c06f815d062e1bf436686a30ef604f45cc855500b206520aec3c315862c9c5658379070a313c0618307112a0e2c00c83c7078a137406f815d05631b243bb86cb0e960a920aec137027a233c471805903fe298a061c37910220e1424183c315962b0c1b68b271b520d8c1b28c4f04fe09ec0b28bd70136) (q (ReplayFast.packedGroup 6 0xd2413782e70e7a1a1c3b380f50bb60b2c12f862b019e024c04880890ff21ffc01d8689002e18ec2e38b57138e09e43c98cd3184a1e843d48437171e0e741cd853312461dec2d089670a32303c4ab4279801e001400680f50bb6097c315804b008e2d5c3c98c2508f625f207ac06f0126012c024848d099e12042d683870bdd01be12f800f001a001420382790f2618b422a80170d1203d4037879c88ab101c27c8005001e003413c8793019e097c025804908aa1e6434387670c4e18ec5ab8535080a16fc3e18505184a175424384890c5e25a227cc00f000a00340258047099a13544a7879288ab0f0c32d8bfa880f0014007800d0eca024c048808912ce101c048804b001e0014023800d0d0e1a243b3801708aa1e7427c84fd8f26139c45944f98c76143c26d846916c111560078005001a1a24604801683eb15fc22a41238afe07d203bc077024504462bf811088e715fc239418b8afe062a27bca3d024513ce66681228243048409142218442048a276c57f0d59085e10b812284d709ac09144eb8afe2e92272cb13024512ce2bf84b289bf306409141b18362048a131c263024507ee0fd812288bf117c09142bd8afe0af2269ca9102450b1e16381228197032c09144d18b62048a267cc950245132e39d8122897f2c34091423f847e048a11bc2370245127e2c78122847b08f4091449b8bd6048a24cc5e5024512562b38122847308e409144918b1a048a246c59d0245122e2bf87548913166c09144878b32048a242c595024512062cb812288ff164c091447d8afe15aa232c565024510462bf841080df003c002800d0f320a9416c805d00dd1106343876683c70fe426d850f16c2078c24743878d0e10f2067c0cf087904360488089008a011c274899902190a960078005001a01c40318766819f0a9440480cf0fce10ac34380930096012440a85ef16ae325440642a58d0e033c3f383490122012c0248045008e22cc344862f102209bc173837d0fd501be26c825f020e01c40078005001a1d9c04980910112071c09d806f0d961b241c283870e961ddc54b86530549033e067843d801e003400284078f3201c421e8766819f1a1c21584290126012c024800f0bde1194220880d0b36186c23e80cf0c5e13ac40484d904be003c406847d019e205431380910ff21ffc01d8545080e20240838535010a0e7434488110b7e33046398b4e88fb2054048800f000a00342a28407101214d426a847d09d21e9c1fc84690176143c344881088fb003c002800d008e01141a5825f0c4e056407a81d510221dbc31d85bf0a2e1f0a220c44110291196049842b0bde205402580490b32048c220c25f044634143c787830d121b4c408443d8d0a2fea203c04b0092011c53643f182ee0d8204fc1c5013d0bbe06e8c5084bf097c34482ee84bf003c002800d0f32097c1a8889c85df097c1b9881084f3012c02384e3129d097e3f7809301220224024800f000a011c0068a97060e29a440a8339074601c43cc41bf880e1f62091c279105e110412f88f9024606fc1bf884b03aa0dcc453837d10fa0bbc0bf84fb13d60a640b3877d07e22adc40689c1139a113445f827f053600a421dc34b10810fc640689cd05de06fc21d829f054614ac13d8029088602d404d4279837e09e434481bf04f223e434388fb037e141446f88cb1016330213cc8b904f2097a122c3a304890f7616d85fc87731f2c3c4806c84f300741bb88ed0a4e212a0dfc44111f206fc417843d11be232c40584650d0e23ec1bf837306fa212c453887d04f22a9447642ef853220341f8427985322034177827907ae0f741268d5104f61df414d821103460ee4412841688cb110412f44618a6a1d643e784b71b3e03ec1c28d98837f06fc47c845b804603d222ac34b127e26841d1830713820af408a81d513dd06fe21e81bf069620341bf837306fa212c453887d03aa2a2c0c1825902ca27341ef41bf8046378407a88f8836b142c11785350a2a15540df81b5124a02dc2fd445182e608a221ec43d004603d447c812386e60df41bf88a710fa212c07380ed024510f621e88ed11be232c405882f003a22e4344868711f22a9447d443d887a229c1b68373122d10f621e887d08a20df447c4451887a21f434483751171110634488b900e21a1447d443d887a212c22083771171110621e884b06fe237221ec0f301d6048a21dc299101a0d4c292851f0efa22fc03c822a85df0a640c183d905dd10b61a98182884b0e8c22d43f180ea01e403e82590efa0fc4626441b849a08a413d8175053d106623a84e5094502ce01180b2882f185c1b144138c7a142432f43d980f20f62201c22903090fc632b8655117d03d634480f4879b16fc2ba41ed83da08061448b27004603d20f6c5c303da2dc43c586eb040231fc41041ed85122c9c168882104022e1c307882104020c5c06881ed01be1a1445a88bd000212a41f98b54878f008c23d84c30a7a01521e0c4ff14850e6601182f70c8a1eb208bc47d022e131a1adccf519f10ae669c84a5000e0ae2196c169030e070403c89b084d32b0446c416f817a21ba009c6250eb21f3c4d540018cce0b4c196840f0c5e22dc5ab88b90d16260441080010dd61c2c35286ff099a05bc00985b70cca0fc40f68ada82df2d5c45c86671042008c3fa88b103f2081c0ff885704d2) (ReplayFast.packedGroup 6 0x59c0b287670066113c01382a304f6111405a806e809703dc24a8299050a075411483eb049a05d4419816702d20e9421687671af208442e5886911fa012c60488f081ef03dc2268d790a42148a07bc54d045214fc478852111fa0a6414582eb011203dc1b082e7051a21a40bf852d05233024419428b8a9a08a429f88f10a0a07e41458089074601d444b817f01a2321c52f428b8a9a0d84148828a8a9b05a42a88d7885170a2c1f5854d07bd154614c8167008e1d9a2a6c29902fe00cc3b38349164114fe292851f1af103de14c8a0105460a7403c827f0ece03dc6bc453d89ba143c06f89870c162114532420984122d1229dc02314e5095602b82548a4314845d14529821a2a8c152443d8a5210f2296c0ed01ce1d9a294c30906161d9a128c08906c508ce111825114fa08ca291c429086a173228dc51b066a1da228ec2f50046257c61140918ca6024228cc8b500e223c43428bf08a1b2bdc14c81830312059c58340938cae05a4049450b823615120f5c1eb034511c65a38b3b1631014e20587370ec231f425c84bb00a611c429b8693042906d61b8883680ab01540da43d180aa0f42158c055056102de02a80b68a070154487428780aa0a1a25ac0550969140602a86b2839701540e5445d80aa25fa22cc0551219115e02a8d4e880f01545a843f580aa33021e0c055169d0ee602a8d0887430154675436f80aa33921b6c05518610d9e02a83a0868f01545ef434380aa2f4219cc05512ad0cd602a868e865f015434b432d80aa1c9a188c0550e890b4e02a869a859f01541b342c180aa1aba15ac055162909a602a873e842b015434c408780aa021a109c0550d7907de02a8a6283df1a2419741ed97662e5420a841f00b61ada051c6eb0d4a015c09c813d01f6028c52d833483cf11d461a41bb8b7e0ee20c6c18f0319066602a83f4810b18b404241938c4e064a0a3c347028d05be270840682bf18a431f40d589c20c42066c34701a902f631383428153147c439409786a209a203fc0950116064202ac05500460de445885bf00fe115c22c863b184901fe34388e680d316fc2ad8c8e80ab238c000c6890d0a0002017c477085230d2000c02300aa00040f7807106f20dd41b6837714f6346c00d884f0c9a24ec29380d70532025c2e48d790ece03cc196402d8a26155a003ca4511010006345865b0046015416988bd1042001c1b7837b003620f43268527127600040f6885703ee079c1cb89a9113e12a430f8467116e0fcc16084d70a6a103c543848d08fd001e45e82d3004601544378007005a192c23b80010bcd00b6011805505a621bc016801b0a4e22f4410816f1276186430b864917a6000403e84a3018a03ac5008a41056a27fc017807f030a27f41e081a900d101fe45e815f01ea0684034c4c506720b3c45b402f833201bc0578184805b149c32d821308ba0cb405e400790de0b4c45e802300aa238400385cb017a147423b8001186d001e16988bd0046015422e85230a3a2a1400087b5000e01a414f80c5005e00b4187830d0f3100b60e681bb019a34e2003c2d30046015445e800108ba147429187b5150a1414410883d037a036401680070dfa1dec50540078c9a0c5c52f82f3110a00441b181bb13860ec400382e100de085405489fa805b1ed432681f9040e27ec42b80a90f6e01fc0168007094a187c08744fd829a341a20bc0f30c2e32442928401094d012e24a83d9039e09341f5804b04f6209420b84a689b3136463e44f98696254a265c16b053510b60e7824d04be36aa145c28b02d5032e27285ed171e255406584ce85c30ba4170806e828f017c11a81471309029e0b3842c8127029c0498182856f059403740d583b203520f4c2b703d112be0ec8278892b05ac12f828d02ca0f6a0abc1551afe055a22ac49512620042031c24700c511460338158887b043404d43ab8c3e017c0ec83ab013510de04483648867046403742f185e21e3a20dca0b18be2c62203c0590839100e2718b8f18e2253a008c01104fa0a64087422d904a369c11641f5811201bc3d883de800b00140fa43ef800a11421f5c00508350f6e002840284570014115422d800a08b2196c005065908a60028228879f00141ed41a3800a068a0e0c00503810e5e0028396877700143dd4217800a085a1c3c005095d017e002805e836300140d8435f800a0eea19ec00514e90b1600289c8854b0014535424d800a093213cc005099509b600289b084bf00144e64259800a0faa0f2c0050865078e00283ee82d700140b54191800a22ba0a2c00513810436002899e81eb00144c140cf800a264a04dc0051311024e002888c812300141e74089800a0962037c0050135012e00280f3006e00ac2e789cd02c501260f2811d067a33d2023c0050886113403c816502ee273422782a3121609ec1af835d052e026a022c883028a20e201dc53903221542007c4e315e6131a006c50f07f216fc0f186090c1a0b12002c00d000a003c0378247008a1e74152879900760124220403b8c5e00ea022c03b0c5e01bc1a6800f000a003407a809301220224022804702b206cc02487670d0e1a14086801704da259a024c00f000a003407a80910096011c3338b5711661e4a01dc0f5001e001400680910096011c21e86870ece00ec5ab84fc8077003c00680050f3a10f40378049008a))))) (q (q (q (ReplayFast.packedGroup 6 0xfe405d85050a222134102891102da034418481d515420542184c0df106105460ea84d512c205440268065083e005c39787cf1a4a006c0448248840b144442684d50eb61cc44eb8205083e03ec0ea8a1d0c050bfe26882f18d0e2d5c47e42ed8ab61b645cf408389c6020a175cc71171d0b5611f806e831f14dc0c785548593144c5f342c58ca6033c34142b58c4e0e741a1836f05fd07ae0de8c1503d50a9e314840b04e60a9c298815e855b16fc2fe42938636095410481f6852307442a3828b8a8a10a427a81e683a3022c0e881af06b50a163cf847515a50a061da836284db0dcc132c689109909861c6821482bf102c0af84bb08de041419c425d90c6206444d886084b714cc655424d8a0e123a11ac2d50bf908c62e18c78832706e41ce819283d7145c52641ab88f211d4093419d89fe06ac2a141938206064c29c819c836b17d41558458832f01640fb414b832e084a090c1a100dd043627b83e1066103f610c8aed047103e62328dd48137128c58284a908f207ac1b1400f813621fc07c800f024103e604d8b26801f03f404d887f01f20d24428800f181221e2007c0f9069221441e986330d0e22040da80fd013621fc094814b0462003c086423188ea06d443580fd013621fc31d887108122c6439782ad073a081c0d8cb190e721bfc02586eb00ba11c452f825305b606c20a5c14b10f506c6069836e829706d443580fd020e135c04d887f10a216fc63981b0801f11d40078ca5092503e60da80fd025208c442880f910f208d40a58411063d08d60da886b01fa03e443c809b10fe16fc34388810c76008c279848d09c617b443d8535010a302c61283850036175423f84870c2a1874232885e846303f404d887f048e1fa457a805d0362056416d86e314f1085e11186d3124234120dac0fd01362c9c343888110fe0dfc41b8373003629bc428893f067e1fa457a815904320e8c3c786e31a0a19bc11f82cb067906c607e805d048e138404d887f10e21fa457a83730036056436386e30e62094c20f821907f624fc4358bed034f0dbc06982b5190905662df86f70f06248c6028bcf14922e742098456827f088c29d410d86e621b207ec1a702b2206c0d3865b01fa04fc44040fd834e06c4086807110de199c07e84e90822052c497894f083206bc54f854481fb008c1a5863b09d221442df81b510d60bd41bf883703aa331c0ad80fb009a085c48d8323070a0f7c16580fc842f1e043e08a490ce2197a0dac4f909d2008c31d826310f614d426a87c30a0a128c254861f08ce0fcc230878113e9069e43f81a71a3506c6077812186fe20da086c10d11021a1c3428120821b04340d88c7100e221bc2ed8623127a139c344887f0b7e003431d8879188e30920d8c09b10fe0d344a98159801a21e20a5c687127a220209fc6870243265c437410d88be21e407cc09b001a21fa04dc685034e2202047c4ab16ae09aa019c05f07ae0b22003c341000e04744c2810d00be026a003c14b0066048434384b309d2133407d800703f2023c0d8840b153634fc6aa408f8066052c08c835f000e07e40908cb107f2156c2bc87890d46285442484250d122292019c14b000e07e40908341011e00cc1d5813f01721a1c34480f911d6003447a40f99b0606c2047c00704ca023a019c0070682056c019814b02320d7c08a81210d0e03e412e893f003606d43448159041e34c20dac01b0d12025a07cc3411346254c0ac80f88297052c086c0070682096c033810d066d052e4c2805f06820544343814a83632d5c478414b8682268400d898f024205641b8814a82b314b45ab8a1a829732cc427409b89ce0562003c6870786001c5a0802711f9001e0a5809b043208c411a81b1000e017c0da821716ae048210bc12114361a1c344884911ee23d428b8d02836b0d0408e84510a5106c602f8341019a10cc0aa409b86820b141338067021a001c04d414b8682052c08683d500ce06d20a5c341036204640a5835f036b18bc13841b1800e28220a3cd0511ed012627a8542800f0d04024800704ce09c40a3832b0c5e0562003c68706be07440248341023205441738307024206c407680070c460b1410c82e70242176c1838aed0f1e1e0c6af81b510d906c6162821905da0b9c184830b02421cf421e80230bb60bc45764049809209841624049828e0c2c184806508820c2c184806502422d5c3c984e70091048610b8121042e0d040d8806704ca139413c41b1891a06c20f1c47903c5039e32980e7189a033c1da83b703a62ac2122c0cd011108ae14c850c8453207c40b8293072508163d7850f1061072e10c831b1932121a0c8c055039615520b5c00111f903de1e3850a80ff0cec11c8d5c804f196c1b9837f075222ac013884e8097081406e8a5e804f0a64013842b086a195413f80e1048a01fc3b380790456132c2e480330052012c07b816b106610ec295416b809603dc14c8027085610d4070876704fe01e42658029034600cc0b5822911e209342318190849b19541d28281045b0f7c30f8633094908a614c8027085610d4070876704fe01e4265821118ee21a207bc1770451012e14c8027085610d4070876704fe01e4265821110d208ac2e488fd034600cc116828511e20754148402781ee125402583ef004e35e432b816907b601d403c826d086d009e14c807d030a) (ReplayFast.packedGroup 6 0x219c22f834b09d2001417888f50806055c08d828a800b009c038800509d222d4266863b09ce32c429a85bf0f86145c00a81d50a0a196c451837d001d001632d80270d1600141b9801b004a0d2c2df806b0f921d2c4e384f2804b009c32d868b000a0dcc00d88611186200c1a585bf004a01ae31d837f0cbe0df400a850503aa003a012c20700461f043e387c90f961f3c3c2874b0ef62e7452482ad07ee0b2c6e18a8d070a0f7c0d981d500d6154a002c65b0d16020405280270c7604a42df81450cbe1f2c3bd80250632098c20780a701d203bc00240a7845e0972012c65b0d1600940ea80ac804b196c3458081004e0d2c31d80a50b7e197c3e4874b0f8e1e14148837306fe0df400d801501de331c0158299015214940ad80a7004a29241f984a510b6187c23a8230804b1d945d582ad0052009413f82cb04a900ce02f819b006502b61bf8014805703bc01584a8814b1414089802b00d7145c00a402b869603bc0ea8cc702b6128c4b9802b00d6022c05680a50356060421289fc8103009c04080cd0b8e049a0abc2eb18a5049e1bf8373002a006c1c680ef0489033631d865f181a117a040c0070696141428b81131252005407781d5198e227c0668195024e2c2403281ad03020e342258080828b156c2df863b138e1e843c18923079a197c1f981138a0a145c254811181de0052086c0f302c502fe16c821f071602fc0e4409d838a058409e4027804e0f0c04e8a7a804f2d0401388fc813b196c0b5406383c2140a00ac1450cb62b2c343865b1596018c41a809d002a0c6400240158cb62b2c04e810d00c620d44278ac1002a00344238cc507d6141449484190952316c582823102ad0276088884f00c6201440b8113013a20e2089c063106a2b0432d8acb100a1f8449f821900ba05640894111909e196c5658063021a20d410b80051582044441c411f898e132423d81d10a89044649f83a3060e268415e8111023e27ba086c10d069607ea086c10d034a0cfc0ec41a5821a018c0d24003834e301402584e100ba0874001872d03ea1b2c5f681b106de103408380d483eb069c0258c05043a000c39684e1004601743508735122629e420e841f173a0b6c20683f706de0db414a41a789c2017437e86fb0d9a1cdc3508bed083e308c53c83fb05b6069a0d2c687069d04360318835109e01c441e833f021a0694208881700c620d418f8c77108d04364278071107a0cfc41c881700c62014132809d80c620d441f87e105ea18ec14785bf00ba13840ac83f50d8e1e84284851317da2b8a031c09d069a0d2440b883d00c601c4427409d83f60994136883b0b7e027441c84d107460c1c343884f021a1e344e3409d813a1a1c427409d801a211c2df863b013a205c662845f19660a144e3409d863209b40068847004620ec41f87e102520df4163809d0106212204ec63b0b7e12ac5ab8535010a103c24683f5184a0e742ea83c1099e11fc04e82370c2a18740fa41fb907a01c442781d98d0a2b2a0a2c001109904661a583de81e3051418384ae81d30d2c1b9801b060e24fc4d08279047a046408a81d902b6051403080e907021dba074c1d504f202b40528425047500161bf837d1582009c41c893f028a001411f805e802b00540068846802b196c07480f10ede034410387e1107e16fc1be8ac115960c34343884f0c7600141e386570caa005421c81fb10720bd4530828f0dea1bec37c87cf12261d2c3e38b9d055a104c19682db077107ee1d181fa800b091c10b800510710fae31d820701ca06ec1f9877b094a11d4117884887c3081c0ac43db86d614cc159850087b3078c25342fd8e060bf200ec831003a23ba1eac5bf08450f4e5058c211969069623988168127024c0d2422b88921134250400f8456003a073c0e7001d06960d2800e8123024400743c788aa003a008c011001d0eae265800e85c30b8400740a7814e003a1d4cac7001d0e96269800e800b0014007439387b2003a023c047001d0e461c8800e871b12f4007416382c6003a00fc01f001d050e0a1800e86a70d4c00741c18382003a0e6c1cd001d035e06b800e870f114c00742898512265a1b8cab1001d0386070800e86bf0a24593435b870e003a1a0c44f001d0a6614c800e867b2b5c0074297852e003a195cc4f001d0c2e3da800e84bf097c0074145828a003a184ca93001d0bfe564800e85d32a2c00742e793f6003a168c9bf001d01d603a800e80e701cc007428d851a003a13fc27f001d01e603c800e84fb09f400742c785ce003a040c28901010a86150800e853f0a7c007407d80fa003a14ec29d001d0a8e151800e84230844007420f841e003a155c2e9001d01ee079807b1bc90a6e163848084f71e44682419b84f6003a050c19b0141095614d800e84a319045f540278cb6009c53d42319612049c045843682af32b40ab421384261a14419421380e22cca104c5051aa508162fe82ab0be9080e0d18825094e185c12841fd820e231c12a820903ee07f45e54147820e231c11181470dc21bd412a8209040607dc0fe8253025a2982101c1470dc2088c166866e828f041c0a3820311e9051e48f82230d0a051a101c223123614ec48d8ab50206247c2df82231a0a18ac2ad8313134a0dcc109416d8c56338a0a8c20305a208c205dc4ab081e088429a84d506920bfc5d3889508d2)) (q (ReplayFast.packedGroup 6 0x14142ab837907860dd41bb80151586007414c8019001e005c24180ab085e09fc03c806b119a0b6419487730efe246c3928003192622541c282fe81570dd41bb801507862b0c14c8379003a0064007801700f20e4c0c380b9015602c405780c1053200640078017082e01e40b8827f06ba0d645eb8297021903061bb801506ea0f0c561829906f2007400c800f002e0e4c05c80af00f2030412a40b98532007400c800f002e01e40c38393033e02e2060c37906ee00541ba83c315860a6400e8019001e068c25484cd002e084446681f9072606cc02888f506520b6415f84710962318a05cc3c303b901461bb801507862b0c1bc8375003a014414c8019113d01461ba83c315860de400e848306ee10bc13f8329002a141414c8019001e005c23a80510346138c2524051838e01e415082550b6e0b2c6308a0a801f0c3c007401981e603ac00b4003840e000c52f86fb0d421bf436683c306520de400e8377002a0dd45618299017200645ed8051002e0f2c09a830f01d6059c4b240b9840e000c52f86fb0d420f0c1948379119e030402bc05d14f1000e0018379119e0f0c19480dd0182203c0698057040e02e4127400386f2233c1e18329101e081c11180028173032437186f714c20344374877b05ea008c05c8379003a120c1e18329119e0c9408381f7025e082414140c98dc61bdc53080d10dd21dec1bc801d09060f0c19482f500460874192810702562b44141405785ea008c096805702120c92060c2f500460b5c1e2834680af0bd401180b9025a015c13081f281730e2c5ee40ad807e010429d87ec8153045412483af07620f3c1b840a7896a155a050c19b0501024e1e1851880f700f4020825280bf062400a40558a3e0052024c5630d39011e4758107111d00961988333047e0482005c30f061a002c01480250f3100a63438004804b0de4005830d061e001434280168017116c00580050d0e0d7a005c02508b6002a012c0ed0142187c27480b8801701e407689eb00be05fc1ae806b060e0c340058241014207e40c484fb06ae009429580471176003445a402580de01e403580ed031205fc27d8505004a175402a83c30a321a0416187a0804b01c401383c30c32187436784e7135a029c1d6400b814200a403c80ed00be06240bf84fb06ba27ac03583070c3a02340128093001601ec1a0804703d20aec00282c50092139c0ad8153014f18c407d848500aa362421340a59b122212012c0ed00f227ac02f818902fe0c3418780a103460014215808d06ba13ec30c861d0bd200942da80490cc6030429540a180f203b402f818902fe13ec1ae89eb061e0c1c30f82a104aa16dc22682cb00160b9c050808d0a560014012804909ce03042ff83f31082054c31884c1097e156c4e28574814303b403c89eb00de018401c83f300be05fc1ae806b0542062427d844d00160b9c12a82cb0b6e0284433820712ed0286076807913d601bc030803907e6017c0bf835d00d60a8412a82cb0b6e0eac1bc8857040e2714277406b85c2084412a405f879e01ac02f81d50401024e30c838701ae002a035c45b03aa074c1e7830d0c3e024c45d8005019e0df40cd83f1001a01ac45a409383aa0f3c0e98065019e0c1c0d9828903360d841f880ed084e23341bc820705b2024c0ce88f5058a08cc24d4093840e12ac27382830126126c467880f058a14bc26d819917d1024e30f82f30292088c2ad808182da1b82035c4e9072d0196038802680bf01e4019405590ce003443040338422050a012c5e90589003e1a98092800b0014241802700e207bc007800d0009003e0138005004a003c6de8866801f015403888bb0696003c01940558416170c2ed8326804b009c03888bb0696233c40780050046009402a855b0bb601ac02f8c710862136c1fc8421022e16dc2dc85c101020134032841f002e1cbc39881df0f9e24443c1825b03e2025e6bd850281030b1c0038097042202041334097858e001c00b820f05a20206245829c80d7139c218405f80e225c445d405580e222ec1a580bb006723d427384f2804b219c467880f004e00140cc878f004a225412b802a804b009c002880f119e219c0cc873107f2136c20a84090fa61e843ba807111760d2c01180250862139c08e811e804b107c02d8071025203c400d81ed17662e54012402b83321cc426d83f9083e016c20a87d30eea1c0c01585df0bb200cc16986b7080e08ba019c023014206342aa402b83321cc426d83f9083e1f4c3d08703040e008c19385fb04b616e42e0824b05620e740e440258a6a0642007c4ab086236f405d8866800b00940078247000a009c011845b006601c445d834b09d200ac0ea8cc701de14140ad80fb0bfe119c23a88f50a6a1354064822e8067116c0198097003500ce00a802509d2003c0138071000a116c45d834b119e203c011803311ea2d5c1bd805500be03c444a405f8632298406882b91aca187c23b8479021e08c40cd805f02a9015626a86f50dfa1bec3e7877b0e960152019c00508b6009c01284e9001e091c03888bb06960a4423a8b8f098a314c08d821b187a03ec248849f112a0dec17a802304be00cc08c838501120c8c0a087031a721bdc65d4025800a009c0388d0e801f001401380711a1e009c03884e9001e215c1a6845f06aa2d5c45b840301ee055a007c689000a) (ReplayFast.packedGroup 6 0xd7c00c830f04fe068c3cc803104aa0b2c15687a10f06248c1ea405180021954561402d80aa25ca004c001117616fc01080e30a32002442b8c3d193a1e143d18373113228dc1af89c70bfa18dc030802d060e019c1a2804905fe13b41b2847d18de33fa016c00111761fd4052814b190100260168001146e2b0c1af83ed00c20024005804984fa003c05483688017008407185190f32078c0578d388013000445d85bf0ab6008407185190012030403c821102860124310893108ea22dc20584d519a20fcc254800b015601bc59e80a103990126091818b054100b6010800101c6146430f8a3715860d7c1f6830d061e1e6413b807900aa02ac185806b011602841b04021800222ec1b98001117616fc00088bb01c61464271840f005a13a441088b70042041c442805110ae1fd445680fb020a040444c805300ae0b6c10a8d9b009205643e9405781c6146427488210002138c207802d116e0084083888500a2215c02b85fc80a7038c28c84e910420004271840f005a22dc0108107110a014402940498a02367c033863315d1008601680e30a32000445d84e91042138c45b840f099a1fd402485bf0042215c028888506fa0dcc03187070e121d2c366877b0bfa035422c81b90cb1018e246853b16de086426785d50bea1e7c3d587a9003e1a943bd80d5031e0d9a010c06301c61464274882100ba000445d85bf005a138c20784cd115a1fd41b9820718e622640ac86c70dc61cc43d081390276094c20f85f50042034c0dc821906de17544428487060e18d44aa406381c61464274882100ba000445d84cd0fea11e40318069094e0fcc20f83e10e6101a6071851908f213a4410805d005a000445d84cd06e607ac44c80ab00aa0c3c07c8b3c80c7038c28c8001146e02ba024c04900a7215c166805300af1eac37580e30a3213a402b882080a7000415688ba809300b4071851909c6103c0008051110a012429d82af03e5012602487070e960812028c23900ee0fb403984ce809300042df88ba805b038c28c84e3116e13ac00088bb09d2208426688ad0fea00b402481010816156c2df8cd1191e0fdc1fd85d700a21cbc3988759123e1e0c547858700c6342a028c40b02de13642988131077a0142024c0e30a32138c45b840b09d6000445d85dd00d100b6071851909c622dc20580011176133401685dd185e1e7c2df8204805b038c28c84e91042138c45b840b183613ac00088bb099a22b43fa80f70e6e1d843bd805309b212e425d86110c1200b43c7891f12461e7c16485310b7e175c2fa402d81c6146427188b7081613ac00088bb09d2208426688ad0fea09cc0248531005a0b24099898d0f9903de3fa80e30a32138c45b840b09d6000445d84e91042133445687950f961ea43c482730ab616fc15683cd08260fdc153853106721d640dc87730aa903ce2ed80bd0fb61f5c385874902fa273a00fc7cf0eb2008c083853509ae007c25b85d5191903be23a822b03cd007e3ac891b020e14d4042801f0a7503b61c881e281d7138402e820701b206f464f8a3107a61b1c36485150f061ddc5ce8dc30aa903a632282f709c201741038023062e1bd437e86fb0f9e1b3439b86a109fa2ecc09c8b491632094c25683d10abe0e62073c4e3113e332406883f31495004e26b8535020e004c36283008127131c0d7809281c7120c00681ef1175014e26b8052802b05fc00a40e1830a005206bc1830029033e0e7801480eb01d400a407980f20052066c179002903260768014818303cc00a40bf82e6005205cc1d7002902d60ea80148163149c00a40af81d6005203ec07d002902ae2928014815305a400a40a782ee0052050c1650029026e0ba8014812b059c00a40938cce1512048c6670bdd009e24c8026811b0ed4013408b876e009a039c67f004d019e1d9802680cb1a1c01340618ca6009a028cc1d02bd00e631182ec803f0c740e5401d98b6026a00cc30d078d0046235824c801f0c34008400b80e6007a003c00705c900160498d0e800701943428377002a0de41ba83c31586000c007801d112a006401c8051001601c400289b5019e028415b836480a30a6450e807500ce0ba40e982ab02fe02d40b4844317ad00660058299143a0e141c789bb01c6009c4da816500fa02841b1832b079e01bc0c48061003100e61bc83c315860ddc00a800300160dd414c8a1d00720ba40e0816500de01c400289b5014100e6466837905b20dd41bb83c31586000c007801d112a0bd400a800b053228744078505085e01c401389b50142039c1e7801700f227ac0bf806f02d201845eb8447007207e405f814f09b60fe416187030e621dd405381f3082a153c39684b10819007600a807105322874054801700f2002c01389b501220d6c46283b300c2038c00cc443052e111c01c400f87862b0c1bb80150006002c1bc83750752003c0bd8894801f0f0c1ba8377002a2b0c14c8379085610d4070801700f209fc001800b039a059403588cd001e2874174808d05b20ea418c83bf048214ac44a82f500160ea41c28655040e053c26f846518de103a007c377002a0dd41e18ac30006002c1d480cf0009000e1bb801506ea0f0c561829906f200742418019001e005c03c8417015610bc13f8003012a022c0b2824306c205fc06785ae80070f0c1bc80ab0652014447a84d7038e))) (q (q (ReplayFast.packedGroup 6 0x309428485130bb20cb400880a506720d0c3ed87d902161c2c3b0890080230b6c1ee805b0f5600363758a788013120c006801100a2081c011807100121a2440788cf0166137406f8b8d07fa00ac17b83170dea1bf437d87cf0d9a1a8c489809e805702cc26e8483001a00445c683ff07fa037c0288071001200ac34488cf101e0cfc18c8207003624fc4d0821901f6028c05d855d0c8216e45ce807d0f1618444c640bb84d2234418b86e70dfa0ac43668b8a814700ac00d83070906003400880b301be1374028807100121a24407833f0632081c01186430a0e2e642bd87570d8e1f4c05184fd07b502ce028807100121a2400680ab805220c204fcbb3172a2d245cc8b9d067100ae028807100121a24241800d0022203c467889500a20664015878f04ad0276028863b0b7e197c3e687c70dfe1e1456e407d80a215dc3c287a30f02008c3e787ad05f20bec28185d915cd002e005825e804f01f4013409780a2140c3488251172e0b6c1a1400f8c2e11dc00740438bb61e043c282e30f9e1e8c0218ae6812719540074053811a128402981c305410206038800880c7017c01b80279922009a00bc0af0182005a02cc0af01821e6a026ca9f0033024c261400380a2000c008863b003221643f28861103216fc6e884dd01be008c3e087cd0f9214f460185410f9e1a943a5820d03fe0ff4235846d09fa02742818b0b04a20aa45cb40198022196c028807100120d240068019111e013403f88a2809b008c2df80510cb6176c4e3879f1146247c07e8d5c80330144046800300e20024008800d1056230c40185bf06920b1c31d802d091a0fd42848513003203740698287008e1764134804f0aee1e0400f80b2808f16fc2fa87a1062a2da200cc80300a2230c1fa85130a12138400c84ab008e177c2ec8311065a1ca4206804906860b4c0dc810304e901262708059038a2ce40b7404789c20bd401185bf00a218ec61285f50a961e7c3d587cf0dfe1a9433b82ef14be04dc09e839b03fe065a016c4e105ea008c2df80510c76156c2ed89c7181a30943cf87ab0f42197c2098539123e1eb435287830a96089c68583150101006618c8051008e23ac042801f070a1b14016401180a201c4004808b000601440388009011a0b1c1a48011091a000440788cf11de20c400c84dd01be02ec1fc80db0092107c20a804d081a09c4137872903f2086411c870f142e225417e83828093037c39c80ab0e610046028807100060004477883101b6023441880df00a21374467880f0bb600241a482c707f2108421885c10b72004444a8063012e006c0bd8d6b060e012405c82a4812f1374011805105ee02f45ca8bb3012d018e02c81c50189004602885db084216dc06f84dd011a0c6404f801100c607e406340359ad6268402481a10069031e0468327070616e438a8406818b04f4596841e817b037c3ed87d301571bfc488878308ba2fda008c051072a004204fc0510bb610842dc85c107f2156c26e8627092e2edc3a6875700b2247c3e78193044e025e12d83388023156c1fc802300a2176c51d83e5008610842dc85c10c8a09ec05e82250fa624443c183050022025a046c37d00a202340388009005200040a88830811b0df4046805100e2002404f80770002219c44a8d71091a08e42f680070536133a04fc05100e2002404680290416170c17a8001101e233c4338831069213846b884f3091a138c47a8535003e041c04286c50dea1dcc3c0809f07360e7418b82ef0aee08540698bf4811b00040288d7100e2002410585c3119e23bc43380bb07f2057419384db0f121e142ef85d90e6e1a8c3bd87a3082a004411a808c815306fc4d940a58c4e0d0c546408d881a1adc3948539177a0cb203bc33f00ed022e344886680c306e40e28060810304f409b8059020e03fc16786b480ef0d24429407581360d82039c79f0f42246c05683e080db248c3c1806c80d30d2c1a4881880cf20c402e84e114c2321437e81070e6e23d458c8409063d019617a82070ab6088c16e8065027e04b40a38c2308ea138c04040658ab631d2001c0290005018e151829d00ea01e424587b880c306d42fe40578662049419b4053845630da028c0650007000c0044049858e0cec1ef400b8142002a01bc0ab00fa017a01ac0b900dd00c603c80c900bd00b641483de804f01d403c8089067a005c1878095086d008604a801680330bdc17a88a900fe2252005c0e1051a0d82004c00b0012008400088bb01c6146451b8ac306be00c442d84a9094a30a401680190a0a02ac30f847503c62cf4185836906c622dc2078079035201ac42b820703761dec1178027006a1222018c001158628dc00580090042038c28c8031018202bc2508799015601540668db7167900d6030861f03c60da41b18079035201ac02840318c2e28dc561835f003203040f1400b8062000407185190016111c01b8b3c801700c401080e30a32002c01a840112e62cf2005c1c3080a112402980210002038c28c8a3715860d7c005827d00920a840628c3280a7000401080e30a32316c0638799061a2b0a01bca3700a900c60188505006d00c6018803680a302340338240806f014421580210002038c28c8a3715860d7c13f8405186e070c06080370c3e017c12a80f506c500c61f980510012119400088bb01c6146424e86211586) (ReplayFast.packedGroup 6 0x1c2ed843101323092003c33f000d0076282808d001e002400188ef0056014409485b7087e16e428d86430a6613c400e88670016006c17b803905ee081c0118051101e0024477831909c2017407388f501d20a5406980dd004a2d1c12982cd05b617cc6e080b706061f4a013c3df019e015a012c0510dc21ba41cc87370ada107a005c17b00150076028833f001223bc04682c7002a006c17b8039091a08e406540038006007402886230c76003c18c83c30b7e1b4c1b98042803b003c001837300360e8c18385bf067e24fc10c801d059600861ef80b900490076588866e8007008c00185bf00a218ec32f87cb0ef61f243a587c70e661f043e7802b0786138401d808d0aae08142fe81c507921162001c00f0b7e008c028863b0056000c2ed854900a2176c2ad85bf004618ec00e4003801e16fc01180510c7600ac27080030aba176400ecc250b7e0cfc2a585f5008e1eac1b98026800700ac00784e1003a142428983350de60cfc282808d0b7e0f0c01687db0fb21f5c35287610e960dcc001806100360c54010401d811a1f9400e88c0805b142428983350de609a428285bf005a034c06e804f050e000c69f8576805b144c284832f0e2e01442df80230c7600b454682b306e60c641e1839f03722f340a6402d84d21cac19f8051004614d429c854b081a00b40248338805b08145d987ab004f006c352802197362682001c003067e02342df802307860dcc00d807f134203ec010878b0f0a1a943d180d5055a081416f40218b7e01442bb84ef0c1a0fcc0ed89a710c5002e013803d00be002c00b827d053d007619d83a30069003e015805100fa00c4007889510ce007400a801b181623d4271847501e5005604682c7004e0c2400b8015019e02e41eb806f033600cc0108360802b02341638309069201b41ef8015145a0e9c04a835900d6079200ec86706920144279848d099a138c2f688f5044214d4605801f002e006c3b988c9006d003e015807d0062008c007807710a600740168373110500b604682c706a2011402c802d019e02e41eb806f03360d8404d809500661e6a016c5bf00a218ec03683df0a0a0e14378865e803b16fc028863b09e6123426684e30bda2244110853500b230942ea847f0ab2186c038400f8056008c007855b003a02b461c8312803b0024016400f805601f40188023118200ac028808d001e06cc06780b904be0224037819b06c202fc04d80a7012a095444f801d099a00fc3f288630a6a0214083839d008100fe1d2803e808301441fa855507821dfc35280d4801f00ac046804b01a203040578041001e014c43183a50f25014e04684e303b6070c077825901c209f4050825f053d003e0468051010a0e1400583df069218c43198765003e003c13e86f50186014a020c5bf0056014431d8040809716fc01580510c7601b4020c5050cbe1f0448d80ad07e900fe01983ba806300ac03e8031112a01941038051112a00fc3228395181623d4271847507ce1bd439787810fe62c6c026403f912a023417a880f0786002400d803f006e06cc06780b9007a022403785b703360d8405383a1050500fe44a812901a2019a01bc08d004e01440318037002a01545168c9101420254232827f0126097c12a81a3007e0e141ab808518de23d201fc22d06c500c601880510c46156c31d802b0786081c01f87ed0b7e01cc1b985db0aee251c573403f842e0142018c02b006201f201ec0cf0172097c044806f033601d414f4031805602341b9801b00621fb40228059007a141403680cf0172097c037808903360d8404d80950406095201ec3f500a100c602885bf00e60f74103863b05ea0a3c01885090a2601a453080d100b6012c01f803d00821472025cc050096014431d82f5051e008c1f087030dc60d1c15a831b03f901a6028863b0dea01a448d80ac80db023406b805f012a01e40e183bb001e129a018c5bf040e00c403686e300f501f600480511006223c47780030c4e18ec2df820705ea01cc14783dd00621424289806907c2012c5308c050e061b8c3e98097068e0ad410e812d184501a602886f50df61f3c48983b9173a0cb2018c0510c760bd414782070b7e189c04e865f00da034c06e87c70e061b8c3c28347056a2f3c149402b80d200c401580291062014431d800910560cfc2df8b57138e20b43cf84e3036d00c6034802b006200a441880510c7602342df8c0d0cbe0dcc2828229113e0c82018c009111e23bc0288217000500ae004802b0cb6084c0188004805700ac03e80291062014419f808f1032001e11c848d000e17b4240848708ca0242047c08d011e0dcc114408f867e014431d805b105a023c06780b907ae0b5402b408f8b7e014431d808d0a6a023c26a87c30a0a017c03c81c307b101f6015808d001220ac0788009114500ae034802a806302c404680b50222017c01881c313ce129c30b80ec80d300a4109402b80a200ac0118003015601a431d8029103212342df84f3171e17b4266882d044214d461285d508fe156430d8071018202bc3ce40718b7e014431d87c30a0a129c1f981c3079a017c4748788805700ac01487dc805702ac1b9802b0052014431d808d001220ac416822900b7138c23a889f094a14141f980e48057016c26a802a80b700a440e402b8156014417a85350c76008c2df828f0f86)) (q (ReplayFast.packedGroup 4 0x36005800d000201440408029000620c406c8066801b014400580810052000441880510102000c4338349091a2e3c47a8301003e1b12005c37f0007014404080030d12233c2df802910460fa41f183e509c23342001c6890056014400780030046005c00a8867040e0034005802c801b02340078009000623bc0158023002e0054433820700a20cfc407812909c20174005801118f20b2c16680210036191417b800d09c611d40738a2d009a1684204841b163206cc0dc872f0e721cc41ef870d0f9e1bfc3c18385180a2f3c1b58086801b014447a80a9045e0e143bf8389004d002e001802b001e023400488ef0046005c00a886700ba13841038051101e16dc2e085b90016006c32282f7001a23d4271847501ce013420484710be6370c4b1400d8046014429a822f12c61dfc2f9800c801705ec00582ff14590056028833f001223bc00a8007003610c42ed864509c235640ab4017801e000c028801d004a219c1038017005b25d44f14017801e002400188ef003a009443382070a0a008c0158051067e203c18c812909c201740088c7905960b34010801b0c8a0bdc07388f504d603a400b80d301ba00b4233860d094e15dc1f98c26805b0a5416086910abe361c5e74021867e05ec1838020804b008c028833f001223bc00a801b0c8a) (q (ReplayFast.packedGroup 2 0x11d4026802f0031001e0288081000e002c045400d801a0024002c00306fe0012006c003001e0034028808100520044344800306fe20c406c82dc80230144040868900a20204001801100270dfc055401180a20204014800306fe004443388f50692020a008c0510026000a006c00d0006003e000837f1129) (ReplayFast.packedGroup 1 0x14404086890002002c46740018012001402880810d120144040800300260144006800100060dfc40780ea8003000c003800106fe0144208843109c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h50 h56 h58 h64 h90 h100 h114 h122 h123 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u52 := (R u56 (R u50 (R u36 Z2659 36) 50) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3920,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u26 Z875 26),Z1756,(R u57 Z2920 57)⟩,⟨⟨(R Z296 u69 69),Z4016,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1064,Z2112,(R u128 Z3247 128)⟩,⟨Z497,(R u57 Z1251 57),(R u101 Z2320 101),Z3572⟩,⟨Z700,(R u30 Z1520 30),Z2613,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3945,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,(R u37 Z1876 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z340 7),Z4055,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1127 u94 94),(R Z2164 u122 122),Z3335⟩,⟨Z538,(R Z1363 u28 28),Z2365,Z3617⟩,⟨(R u71 Z736 71),Z1577,Z2700,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3967,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z964,(R Z1931 u40 40),(R u57 Z3116 57)⟩,⟨⟨Z410,Z4084,Z410,Z410⟩,(R u71 Z1171 71),Z2214,Z3425⟩,⟨Z574,Z1428,Z2427,Z3666⟩,⟨(R u48 Z774 48),Z1605,(R u56 (R u50 Z2765 50) 56),Z3873⟩⟩,⟨⟨⟨Z178,Z3990,Z178,Z178⟩,Z1002,(R u101 (R u71 Z2000 71) 101),(R u128 Z3187 128)⟩,⟨⟨(R u26 Z459 26),Z4123,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1209,(R u48 (R u36 Z2241 36) 48),Z3508⟩,⟨(R Z621 u5 5),(R Z1494 u94 94),(R u57 Z2499 57),Z3722⟩,⟨(R u1 Z814 1),Z1659,Z2817,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z880 50),Z1765,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1076,Z2126,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z509,(R u121 Z1276 121),(R u48 Z2332 48),Z3578⟩,⟨(R Z704 u94 94),Z1557,Z2623,Z3782⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3950,(R u65 Z64 65),(R u65 Z64 65)⟩,Z938,(R u101 Z1891 101),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z363 71),Z4063,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1137 7),(R Z2169 u122 122),Z3353⟩,⟨Z546,Z1373,Z2375,Z3644⟩,⟨(R u71 Z745 71),Z1583,(R u101 Z2732 101),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z973,(R u101 Z1937 101),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z424 65),Z4088,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1177,(R Z2221 u123 123),Z3434⟩,⟨Z579,(R u124 Z1438 124),(R u48 Z2436 48),Z3701⟩,⟨(R u48 Z778 48),Z1614,Z2788,Z3877⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3998,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1018,(R u57 Z2067 57),Z3225⟩,⟨⟨Z470,Z4131,Z470,Z470⟩,Z1220,(R u124 Z2265 124),Z3514⟩,⟨Z635,(R Z1498 u94 94),(R u121 Z2532 121),Z3742⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),Z2847,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3936,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R Z1814 u100 100),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1108,(R Z2140 u58 58),Z3319⟩,⟨Z519,(R Z1282 u90 90),(R u48 Z2342 48),Z3601⟩,⟨(R u7 Z714 7),Z1562,Z2633,Z3787⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u101 Z1898 101),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u71 Z369 71),Z4068,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1148 7),Z2188,Z3385⟩,⟨Z551,(R Z1389 u123 123),(R u48 Z2383 48),Z3653⟩,⟨(R u71 Z751 71),Z1591,(R u101 Z2742 101),Z3837⟩⟩,⟨⟨⟨Z155,Z3980,Z155,Z155⟩,(R (R Z992 u28 28) u52 52),Z1957,(R u121 Z3143 121)⟩,⟨⟨Z440,Z4100,Z440,Z440⟩,(R u56 Z1195 56),(R u36 Z2225 36),Z3443⟩,⟨Z593,Z1447,(R (R u48 Z2458 48) u64 64),Z3710⟩,⟨Z790,Z1638,(R (R Z2802 u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨Z284,Z4003,Z284,Z284⟩,Z1022,(R u57 Z2080 57),Z3230⟩,⟨⟨Z481,Z4139,Z481,Z481⟩,(R Z1233 u120 120),(R u37 Z2281 37),Z3524⟩,⟨Z652,(R u30 (R u26 Z1506 26) 30),(R u50 Z2551 50),Z3757⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),(R Z2857 u120 120),Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3940,Z35,Z35⟩,Z917,(R (R (R u36 Z1841 36) u40 40) u52 52),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z332 71),Z4050,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,Z2144,Z3327⟩,⟨Z525,Z1341,Z2346,Z3613⟩,⟨(R u7 Z723 7),Z1569,(R Z2645 u123 123),Z3801⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,Z952,Z1905,Z3105⟩,⟨⟨(R u1 Z389 1),Z4074,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1163 71),Z2194,Z3401⟩,⟨(R Z570 u28 28),(R Z1393 u123 123),(R u48 Z2392 48),Z3660⟩,⟨(R u48 Z765 48),Z1597,(R u56 (R u50 Z2754 50) 56),Z3854⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3985,(R u36 Z159 36),(R u36 Z159 36)⟩,Z998,(R u37 (R u7 Z1974 7) 37),Z3155⟩,⟨⟨(R u26 Z452 26),Z4115,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u56 Z1200 56),(R u36 Z2232 36),Z3477⟩,⟨Z597,Z1487,Z2488,Z3716⟩,⟨Z801,(R u128 Z1650 128),(R u56 Z2808 56),Z3885⟩⟩,⟨⟨⟨Z290,Z4008,Z290,Z290⟩,(R Z1047 u5 5),(R u121 Z2100 121),(R Z3234 u64 64)⟩,⟨⟨(R Z491 u90 90),Z4160,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2310 101),Z3566⟩,⟨Z685,(R u30 (R u26 Z1513 26) 30),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3761⟩,⟨Z864,(R u50 (R u36 Z1726 36) 50),(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3921,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z877 50),(R (R Z1759 u100 100) u114 114),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z305 7),Z4034,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1067,Z2117,(R Z3263 u123 123)⟩,⟨Z499,(R u57 Z1253 57),Z2325,Z3574⟩,⟨(R Z701 u94 94),(R u30 Z1524 30),(R Z2615 u52 52),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u37 (R Z1888 u5 5) 37),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),(R Z2166 u122 122),Z3337⟩,⟨Z540,(R Z1364 u28 28),Z2372,Z3618⟩,⟨(R u71 Z739 71),Z1580,(R u37 Z2703 37),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3969,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z966,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨(R u65 Z415 65),Z4085,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R Z2217 u123 123),Z3427⟩,⟨Z575,(R u124 Z1429 124),(R Z2430 u112 112),Z3668⟩,⟨Z775,Z1606,(R u56 (R u50 Z2766 50) 56),Z3874⟩⟩,⟨⟨⟨Z179,Z3991,Z179,Z179⟩,Z1006,(R (R (R Z2058 u100 100) u112 112) u120 120),(R u128 Z3198 128)⟩,⟨⟨(R u26 Z460 26),Z4128,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1210,(R u124 Z2252 124),Z3509⟩,⟨(R Z623 u5 5),(R Z1495 u94 94),(R u57 Z2503 57),Z3724⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1666 1) 37),Z2821,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z882 26) 50),(R u36 Z1773 36),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1103,Z2132,(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨Z512,(R u121 Z1277 121),(R u48 Z2333 48),Z3579⟩,⟨Z705,Z1558,Z2624,Z3783⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z940,(R u101 Z1892 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z365 71),Z4064,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1139 7),Z2170,Z3376⟩,⟨Z547,Z1381,(R Z2376 u112 112),Z3645⟩,⟨(R u71 Z746 71),Z1584,(R u101 Z2736 101),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3975,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z976,(R u101 Z1938 101),(R u121 Z3137 121)⟩,⟨⟨(R u65 Z428 65),Z4093,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1182,(R Z2222 u123 123),Z3436⟩,⟨Z581,(R u124 Z1439 124),(R u48 Z2439 48),Z3703⟩,⟨Z779,(R u30 Z1620 30),Z2799,Z3878⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4000,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1019,(R u57 Z2070 57),Z3226⟩,⟨⟨Z473,Z4132,Z473,Z473⟩,Z1222,(R (R Z2271 u100 100) u112 112),Z3515⟩,⟨Z637,Z1499,(R Z2537 u114 114),Z3752⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1692 65) 101),Z2850,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3937,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z912 u90 90) u114 114),(R u36 Z1822 36),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R Z2141 u58 58),Z3321⟩,⟨Z520,(R u30 (R u26 Z1293 26) 30),(R u48 Z2343 48),Z3602⟩,⟨(R u7 Z716 7),Z1563,(R Z2641 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z947,(R u101 Z1899 101),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u71 Z370 71),Z4069,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1149 7),Z2189,Z3386⟩,⟨Z557,(R Z1390 u123 123),(R u48 Z2385 48),Z3654⟩,⟨Z758,Z1592,(R u101 Z2745 101),Z3839⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3982,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z994 u28 28) u52 52),Z1958,(R u121 Z3144 121)⟩,⟨⟨(R u26 Z443 26),Z4101,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u56 Z1197 56),Z2227,Z3446⟩,⟨Z594,(R u30 Z1449 30),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3712⟩,⟨Z795,(R u128 Z1639 128),(R (R Z2805 u114 114) u120 120),Z3882⟩⟩,⟨⟨⟨Z285,Z4004,Z285,Z285⟩,Z1023,Z2086,Z3231⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,Z1235,Z2299,Z3545⟩,⟨Z679,(R u30 (R u26 Z1507 26) 30),(R u50 Z2560 50),Z3758⟩,⟨(R u65 Z853 65),Z1712,(R u56 Z2863 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3941,(R u1 Z37 1),(R u1 Z37 1)⟩,Z918,(R (R u36 Z1842 36) u52 52),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4051,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1123 u94 94),Z2147,Z3328⟩,⟨Z526,Z1358,Z2354,Z3614⟩,⟨(R u7 Z725 7),Z1571,(R Z2646 u123 123),Z3803⟩⟩,⟨⟨⟨Z88,Z3964,Z88,Z88⟩,Z956,(R u37 Z1910 37),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z398 1),Z4077,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1165 71),Z2195,Z3403⟩,⟨(R Z571 u28 28),Z1425,Z2408,Z3661⟩,⟨(R u48 Z768 48),Z1598,(R u56 Z2755 56),Z3861⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3986,(R u36 Z160 36),(R u36 Z160 36)⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z3158⟩,⟨⟨Z453,Z4116,Z453,Z453⟩,(R u56 Z1201 56),(R u48 (R u36 Z2234 36) 48),Z3500⟩,⟨Z598,Z1489,(R u57 (R u50 Z2490 50) 57),Z3718⟩,⟨(R Z808 u112 112),(R u128 Z1651 128),(R u56 Z2811 56),Z3886⟩⟩,⟨⟨⟨Z291,Z4009,Z291,Z291⟩,Z1051,(R u121 Z2102 121),(R Z3235 u64 64)⟩,⟨⟨Z493,Z4161,Z493,Z493⟩,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3568⟩,⟨Z687,(R u30 (R u26 Z1517 26) 30),(R (R u50 Z2566 50) u58 58),Z3762⟩,⟨(R u26 Z866 26),(R u50 (R u36 Z1728 36) 50),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u26 Z878 26),(R (R Z1761 u100 100) u114 114),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z306 7),Z4035,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1072 u69 69),Z2122,(R u128 (R u124 Z3291 124) 128)⟩,⟨Z500,(R u57 Z1254 57),Z2329,Z3575⟩,⟨(R Z702 u94 94),Z1553,(R Z2616 u52 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3947,(R u65 Z62 65),(R u65 Z62 65)⟩,Z932,(R u101 Z1889 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z361 71),Z4057,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1129,(R Z2167 u122 122),Z3339⟩,⟨Z541,(R Z1365 u28 28),Z2373,Z3619⟩,⟨(R u71 Z740 71),Z1581,Z2722,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3970,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z969,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R u65 Z418 65),Z4086,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),(R Z2219 u123 123),Z3432⟩,⟨Z576,(R u124 Z1430 124),(R Z2432 u112 112),Z3670⟩,⟨(R u48 Z776 48),(R u30 Z1608 30),(R u56 Z2767 56),Z3875⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,Z1012,(R (R (R Z2062 u100 100) u112 112) u120 120),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z462,Z4129,Z462,Z462⟩,Z1213,Z2253,Z3510⟩,⟨Z628,(R Z1496 u94 94),(R u121 Z2525 121),Z3733⟩,⟨(R u1 Z827 1),(R u37 (R u1 Z1672 1) 37),Z2843,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 (R u26 Z884 26) 50),Z1791,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,Z2135,Z3317⟩,⟨Z514,(R u121 Z1279 121),(R u48 Z2340 48),Z3589⟩,⟨(R u7 Z710 7),Z1559,Z2626,Z3784⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3952,(R u65 Z66 65),(R u65 Z66 65)⟩,Z943,(R u101 Z1895 101),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z366 71),Z4065,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1143 7),Z2185,Z3382⟩,⟨Z548,Z1384,(R Z2377 u112 112),Z3651⟩,⟨(R u71 Z748 71),Z1585,(R u101 Z2738 101),Z3833⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,Z982,(R u101 Z1939 101),(R u121 Z3138 121)⟩,⟨⟨(R u65 Z431 65),Z4094,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u56 Z1189 56),Z2223,Z3437⟩,⟨Z586,(R u124 Z1440 124),(R u48 Z2442 48),Z3707⟩,⟨Z785,(R (R Z1631 u28 28) u64 64),(R (R Z2800 u114 114) u120 120),Z3879⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4001,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1020,(R u57 Z2074 57),Z3227⟩,⟨⟨Z477,Z4135,Z477,Z477⟩,Z1225,Z2276,Z3519⟩,⟨(R Z647 u69 69),(R u30 (R u26 Z1501 26) 30),(R u50 Z2547 50),Z3754⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1698 65) 101),(R Z2853 u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3938,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z914 u90 90) u114 114),(R (R (R u36 Z1839 36) u40 40) u52 52),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z330 71),Z4048,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,(R Z2142 u58 58),Z3322⟩,⟨Z522,(R u30 (R u26 Z1305 26) 30),(R u48 Z2344 48),Z3604⟩,⟨(R u7 Z720 7),Z1566,(R Z2642 u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3960,(R u65 Z70 65),(R u65 Z70 65)⟩,Z948,(R u101 Z1901 101),(R u124 Z3098 124)⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,(R u71 Z1158 71),Z2191,Z3388⟩,⟨(R Z567 u28 28),(R Z1391 u123 123),(R u48 Z2388 48),Z3656⟩,⟨(R u48 Z762 48),Z1594,Z2748,Z3840⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3983,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z444,Z4102,Z444,Z444⟩,(R u56 Z1198 56),(R u48 (R u36 Z2228 36) 48),Z3467⟩,⟨Z595,Z1473,(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3713⟩,⟨Z796,(R u128 Z1641 128),Z2806,Z3883⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R Z1044 u5 5),(R u121 Z2093 121),(R Z3232 u64 64)⟩,⟨⟨(R Z487 u90 90),Z4145,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),Z3563⟩,⟨Z680,(R u30 (R u26 Z1511 26) 30),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3759⟩,⟨(R u65 Z856 65),(R u36 Z1723 36),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3943,(R u1 Z38 1),(R u1 Z38 1)⟩,Z919,(R (R (R u36 Z1843 36) u40 40) u52 52),(R u121 Z2943 121)⟩,⟨⟨Z334,Z4052,Z334,Z334⟩,(R Z1124 u94 94),Z2148,Z3331⟩,⟨Z529,Z1359,Z2361,Z3615⟩,⟨Z728,Z1572,(R u124 Z2682 124),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3965,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z958,(R u37 Z1911 37),(R u57 Z3111 57)⟩,⟨⟨(R u1 Z401 1),Z4078,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1167 71),Z2198,Z3412⟩,⟨(R Z572 u28 28),Z1426,Z2420,Z3663⟩,⟨(R u48 Z771 48),Z1603,(R u50 Z2760 50),Z3866⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3988,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),(R u30 Z3178 30)⟩,⟨⟨(R u26 Z454 26),Z4117,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u56 Z1202 56),(R u48 Z2236 48),Z3501⟩,⟨Z599,Z1490,(R u57 (R u50 Z2493 50) 57),Z3719⟩,⟨(R Z809 u112 112),(R u128 Z1652 128),(R u56 Z2813 56),Z3895⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,Z1054,(R u121 Z2106 121),(R Z3236 u64 64)⟩,⟨⟨Z494,Z4167,Z494,Z494⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3569⟩,⟨Z689,(R u30 (R u26 Z1518 26) 30),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3763⟩,⟨(R u50 Z868 50),(R u50 Z1729 50),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 (R u26 Z879 26) 50),(R (R Z1762 u100 100) u114 114),(R u57 Z2923 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1075 u69 69),Z2124,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z503,(R u121 Z1274 121),(R u48 Z2330 48),Z3577⟩,⟨(R Z703 u94 94),Z1554,(R Z2618 u52 52),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3949,(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,(R u101 Z1890 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z362 71),Z4060,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),(R Z2168 u122 122),Z3341⟩,⟨Z545,(R Z1366 u28 28),Z2374,Z3620⟩,⟨(R u71 Z742 71),Z1582,(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z970,(R u101 Z1936 101),(R u121 Z3132 121)⟩,⟨⟨(R u65 Z421 65),Z4087,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1175 71),(R Z2220 u123 123),Z3433⟩,⟨Z577,Z1437,(R Z2433 u112 112),Z3675⟩,⟨(R u48 Z777 48),(R u30 Z1609 30),(R u56 Z2768 56),Z3876⟩⟩,⟨⟨⟨Z184,Z3997,Z184,Z184⟩,Z1017,Z2064,Z3211⟩,⟨⟨Z467,Z4130,Z467,Z467⟩,Z1219,(R u124 Z2259 124),Z3512⟩,⟨Z631,(R Z1497 u94 94),(R u121 Z2529 121),Z3739⟩,⟨Z833,(R u37 (R u1 Z1677 1) 37),Z2845,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R Z1813 u100 100),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4041,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,(R Z2138 u58 58),Z3318⟩,⟨Z515,(R u121 Z1280 121),(R u48 Z2341 48),Z3599⟩,⟨(R u7 Z713 7),Z1560,Z2630,Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R u101 Z1896 101),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u71 Z368 71),Z4066,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1146 7),Z2187,Z3384⟩,⟨Z550,Z1388,Z2382,Z3652⟩,⟨(R u71 Z749 71),Z1590,(R u101 Z2740 101),Z3835⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3979,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z991 u28 28),(R u101 Z1940 101),(R u121 Z3142 121)⟩,⟨⟨Z436,Z4099,Z436,Z436⟩,(R u56 Z1191 56),(R u48 Z2224 48),Z3439⟩,⟨Z591,(R Z1441 u90 90),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3708⟩,⟨Z787,Z1637,(R (R Z2801 u114 114) u120 120),Z3880⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4002,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1021,(R u57 Z2076 57),Z3229⟩,⟨⟨Z479,Z4138,Z479,Z479⟩,(R Z1232 u120 120),(R u37 Z2278 37),Z3521⟩,⟨(R Z651 u69 69),(R u30 (R u26 Z1505 26) 30),(R u50 Z2548 50),Z3756⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1703 65) 101),(R Z2856 u120 120),Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3939,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z916 u90 90) u114 114),(R (R u36 Z1840 36) u40 40),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z331 71),Z4049,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1115,(R Z2143 u58 58),Z3324⟩,⟨Z523,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u48 Z2345 48),Z3610⟩,⟨(R u7 Z722 7),Z1568,(R Z2644 u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3961,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z387,Z4071,Z387,Z387⟩,(R u71 Z1161 71),Z2193,Z3390⟩,⟨(R Z569 u28 28),(R Z1392 u123 123),(R u48 Z2389 48),Z3658⟩,⟨Z764,Z1595,Z2753,Z3841⟩⟩,⟨⟨⟨Z158,Z3984,Z158,Z158⟩,(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),(R u121 Z3150 121)⟩,⟨⟨(R u26 Z450 26),Z4114,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1199,(R u48 Z2230 48),Z3469⟩,⟨Z596,Z1485,(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3715⟩,⟨Z798,(R u128 Z1642 128),(R u56 Z2807 56),Z3884⟩⟩,⟨⟨⟨Z289,Z4007,Z289,Z289⟩,(R Z1046 u5 5),(R u121 Z2096 121),(R Z3233 u64 64)⟩,⟨⟨(R Z490 u90 90),Z4146,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),Z3564⟩,⟨Z682,(R u30 (R u26 Z1512 26) 30),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3760⟩,⟨Z859,(R u50 (R u36 Z1724 36) 50),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3944,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R (R (R u36 Z1844 36) u40 40) u52 52),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z339 7),Z4054,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1126 u94 94),Z2150,Z3333⟩,⟨Z535,(R Z1362 u28 28),Z2362,Z3616⟩,⟨(R u71 Z733 71),Z1574,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z961,(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z402 1),Z4082,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1169 71),Z2205,Z3424⟩,⟨Z573,(R u124 Z1427 124),Z2421,Z3665⟩,⟨(R u48 Z773 48),Z1604,(R u56 (R u50 Z2764 50) 56),Z3868⟩⟩,⟨⟨⟨Z162,Z3989,Z162,Z162⟩,Z1001,(R u101 (R u71 Z1999 71) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u26 Z456 26),Z4122,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1203,(R u36 Z2238 36),Z3506⟩,⟨(R Z620 u5 5),Z1493,(R u57 (R u50 Z2497 50) 57),Z3721⟩,⟨Z811,(R Z1653 u94 94),(R u56 Z2815 56),Z3896⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4015,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1058,(R u121 Z2109 121),(R u128 Z3246 128)⟩,⟨Z496,(R u57 Z1250 57),(R u101 Z2317 101),Z3570⟩,⟨(R Z699 u94 94),(R u30 (R u26 Z1519 26) 30),Z2594,Z3764⟩,⟨(R u50 (R u26 Z873 26) 50),(R u50 Z1732 50),(R u57 Z2919 57),Z3919⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
