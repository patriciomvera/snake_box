import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1570484 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 12953460905) (lf 123709890928845) (lf 3506473)) (node (lf 10182728842672787832836) (lf 69823216705591) (lf 1892455) (lf 3457383)) (node (lf 12819095703) (lf 99135164195684672269221896) (lf 69826438291503) (lf 117659958689846)) (node (lf 1384489) (lf 990910679573102740) (lf 16846119099) (lf 1384489))) (node (node (lf 7231862348606289805445) (lf 11437260579116744491030) (lf 69825498701855) (lf 3522881)) (node (lf 47832447049751) (lf 140200551866543) (lf 15638257893) (lf 3187075)) (node (lf 123705863954585) (lf 6241787981) (lf 130857454665904) (lf 139652339056726)) (node (lf 102816082665643) (lf 48934106603593) (lf 14093884494345342271550) (lf 102816082665643))) (node (node (lf 95118293082253) (lf 12953526441) (lf 12986944727638820388896) (lf 3211601)) (node (lf 10330573015638421454856) (lf 106115221553312) (lf 109412288176133265261609002) (lf 1245208)) (node (lf 11476983971) (lf 1513254010118275088) (lf 1859795) (lf 11476983971)) (node (lf 1062944631225090188) (lf 14564368585) (lf 3449251) (lf 1062944631225090188))) (node (node (lf 11879456905) (lf 8389140539) (lf 15504007331) (lf 3375457)) (node (lf 1286173) (lf 1026932878649892996) (lf 15906726061) (lf 1409068)) (node (lf 1368103) (lf 14698586323) (lf 2056315) (lf 1368103)) (node (lf 35737416605737) (lf 53332555817045) (lf 3408153) (lf 35737416605737)))) (node (node (node (lf 10872832132) (lf 3959873587) (lf 123709890863261) (lf 3359031)) (node (lf 86321931657349) (lf 106115691405495) (lf 108203214782563847118569510) (lf 3309933)) (node (lf 53328528793625) (lf 119310502125765) (lf 17114718439) (lf 139650191573046)) (node (lf 10920688686960707141640) (lf 103367511405016791359471638) (lf 139105000063196) (lf 10920688686960707141640))) (node (node (lf 40134925950981) (lf 11437512784544503480342) (lf 140202833862871) (lf 3342663)) (node (lf 118208171548823) (lf 7084410014100092207262) (lf 15638257865) (lf 3416479)) (node (lf 106113677893777) (lf 15906513101) (lf 974931) (lf 106113677893777)) (node (lf 1053944579064422562) (lf 48934106505241) (lf 140204511707358) (lf 1053944579064422562))) (node (node (lf 112711552966797) (lf 1531963) (lf 1013431976446263456) (lf 3424597)) (node (lf 101715631349897) (lf 55531042054213) (lf 16040943787) (lf 116558702215196)) (node (lf 55528088969251) (lf 14027432081) (lf 8523800679) (lf 55528088969251)) (node (lf 7449485359) (lf 15101272217) (lf 3162383) (lf 7449485359))) (node (node (lf 14027202705) (lf 8389140509) (lf 59930162520101) (lf 3490145)) (node (lf 990879889489084564) (lf 56630687899719) (lf 16980484325) (lf 1523770)) (node (lf 56628003282983) (lf 14698569875) (lf 8389615675) (lf 56628003282983)) (node (lf 97318524526761) (lf 68725987057749) (lf 3522841) (lf 97318524526761)))) (node (node (node (lf 10000343173) (lf 12550856883) (lf 139103053717661) (lf 3506487)) (node (lf 954846693886673028) (lf 106115691372719) (lf 1044962122311188646) (lf 3482023)) (node (lf 53328528777241) (lf 8560262142083443769480) (lf 1144045712696983726) (lf 123158724870216)) (node (lf 10920940892388331913224) (lf 122610110881991) (lf 16980476124) (lf 10920940892388331913224))) (node (node (lf 40134926082057) (lf 855785096552530070) (lf 140202699579551) (lf 3457353)) (node (lf 819742003801809042) (lf 4362592289) (lf 15638241481) (lf 3359103)) (node (lf 123708011454609) (lf 15906611405) (lf 1007667) (lf 123708011454609)) (node (lf 7315234853) (lf 53332287234073) (lf 3195139) (lf 7315234853))) (node (node (lf 11678236816) (lf 102816351084699) (lf 7181475939) (lf 3359063)) (node (lf 7969822190145161560200) (lf 11953940565911115702276) (lf 59930565189677) (lf 100066832859176)) (node (lf 10773096719422698307588) (lf 1008921229187940496) (lf 7986798647) (lf 10773096719422698307588)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 3293455) (lf 11745452199))) (node (node (lf 10134659219) (lf 35738356244535) (lf 13134568226422340206628) (lf 3391845)) (node (lf 86441664369572614550798358) (lf 14362935495) (lf 16980484269) (lf 1753174)) (node (lf 127005338443943) (lf 12544200349672429731908) (lf 17114833147) (lf 127005338443943)) (node (lf 11879702697) (lf 68725718556749) (lf 3522851) (lf 11879702697)))) (node (node (node (lf 13221601413) (lf 12550824083) (lf 53332690034775) (lf 3375425)) (node (lf 30238650343447) (lf 140200686117023) (lf 57731273498665) (lf 3506547)) (node (lf 53330676293649) (lf 1925339) (lf 130857723298000) (lf 138552693194836)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 14093884496544902529118) (lf 8560081976655523119240))) (node (node (lf 110512261177481) (lf 12953526455) (lf 53332690051153) (lf 3244363)) (node (lf 18143619768341) (lf 106115624272048) (lf 1908905) (lf 3473791)) (node (lf 87650737709102135901454371) (lf 1712209) (lf 13651140118577370775602) (lf 87650737709102135901454371)) (node (lf 130303739076749) (lf 15101272279) (lf 3293443) (lf 130303739076749))) (node (node (lf 5436088337) (lf 1126004372998013082) (lf 15504023779) (lf 3490135)) (node (lf 102814874558611) (lf 117111747289221) (lf 68726792233005) (lf 117659019165736)) (node (lf 125905692598437) (lf 5704933395) (lf 1900728) (lf 125905692598437)) (node (lf 16040583343) (lf 14832853147) (lf 3211543) (lf 16040583343))) (node (node (lf 1220629) (lf 69823350956087) (lf 1062977070778040516) (lf 3539301)) (node (lf 14966595743) (lf 44535120453701) (lf 139104127393965) (lf 2064508)) (node (lf 127005875364007) (lf 119311307530437) (lf 17114816747) (lf 127005875364007)) (node (lf 106114751766673) (lf 123709890977949) (lf 3375401) (lf 106114751766673))))) (node (node (node (node (lf 1204357) (lf 11879653521) (lf 139103322218709) (lf 3522857)) (node (lf 10182981046450943836164) (lf 69823216705583) (lf 108203214782563847118798918) (lf 3506535)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 1648378493627318318) (lf 123157516910646)) (node (lf 26940786663461) (lf 1761367) (lf 2072701) (lf 26940786663461))) (node (node (lf 1122313) (lf 11437512784544503578662) (lf 69825364451415) (lf 3547567)) (node (lf 10256777031044749778962) (lf 140200551866527) (lf 128108608659625) (lf 3219847)) (node (lf 123708011454623) (lf 7315529805) (lf 129757943038128) (lf 126458870415456)) (node (lf 102815948431523) (lf 48934106603545) (lf 115457101795695841518534718) (lf 102815948431523))) (node (node (lf 112710479126669) (lf 12953526425) (lf 1013431976714764496) (lf 3342673)) (node (lf 10330573015638421438472) (lf 1613893) (lf 16040960235) (lf 1277980)) (node (lf 8338730055520019054755) (lf 14027432137) (lf 1859763) (lf 8338730055520019054755)) (node (lf 1062946280693858444) (lf 14564368537) (lf 3482023) (lf 1062946280693858444))) (node (node (lf 14026940553) (lf 8389091373) (lf 15772442787) (lf 3408225)) (node (lf 88521223397525) (lf 1026937276696404100) (lf 139104127639781) (lf 102266124582956)) (node (lf 30239321546787) (lf 14295916691) (lf 8523849851) (lf 30239321546787)) (node (lf 26941055115281) (lf 68725987057755) (lf 3424537) (lf 26941055115281)))) (node (node (node (lf 1089541) (lf 3691405347) (lf 139103322218653) (lf 3408183)) (node (lf 117108525703317) (lf 106115691405487) (lf 128108608413863) (lf 3211631)) (node (lf 53330676293663) (lf 119311039013063) (lf 16040911023) (lf 105565599039546)) (node (lf 10920940892388331929636) (lf 103367511432038939215052822) (lf 16980590828) (lf 10920940892388331929636))) (node (node (lf 22541666230281) (lf 105015777091751) (lf 123710025162911) (lf 3375433)) (node (lf 118209782161559) (lf 9371810785588483047582) (lf 15638257833) (lf 3441021)) (node (lf 123705863938193) (lf 14832738501) (lf 974899) (lf 123705863938193)) (node (lf 1417261) (lf 53332287332425) (lf 140204511707326) (lf 1417261))) (node (node (lf 385041) (lf 105015911276715) (lf 1013430876934635680) (lf 3473749)) (node (lf 119309428072601) (lf 46734143692805) (lf 9224444023324234498218) (lf 117658213859356)) (node (lf 24741763391493) (lf 15101206729) (lf 8523800663) (lf 24741763391493)) (node (lf 11879702695) (lf 14564270233) (lf 3211535) (lf 11879702695))) (node (node (lf 7674638256168252833928) (lf 8388976669) (lf 59930430971941) (lf 3514795)) (node (lf 990879889489084556) (lf 179226167279687) (lf 15906676941) (lf 1572928)) (node (lf 56628540153895) (lf 1744981) (lf 8523833451) (lf 56628540153895)) (node (lf 106114751783085) (lf 53332555767837) (lf 3195163) (lf 106114751783085)))) (node (node (node (lf 11074084997) (lf 12282388643) (lf 139103053652125) (lf 3522871)) (node (lf 1237015) (lf 106115691372703) (lf 1071984270166769830) (lf 3359091)) (node (lf 53330676293661) (lf 181426532859980) (lf 16040960233) (lf 138551887888456)) (node (lf 101716168335525) (lf 999917878962176198) (lf 2089087) (lf 101716168335525))) (node (node (lf 92918464454789) (lf 828762948696850582) (lf 1008928926708973726) (lf 3490121)) (node (lf 963870386419859607) (lf 1441187619047604256) (lf 15638241449) (lf 3383707)) (node (lf 8265006124671624741008) (lf 14832738445) (lf 811091) (lf 8265006124671624741008)) (node (lf 97318390292645) (lf 123709622509781) (lf 3227907) (lf 97318390292645))) (node (node (lf 1187857) (lf 855786745484361882) (lf 6778806307) (lf 3408215)) (node (lf 10404224882845128286226) (lf 125908377215173) (lf 68726792478765) (lf 105564391079976)) (node (lf 95119098552483) (lf 1728595) (lf 7986667575) (lf 95119098552483)) (node (lf 12819226795) (lf 14967087323) (lf 3326223) (lf 12819226795))) (node (node (lf 10403094675) (lf 69823350956091) (lf 13134550210374361710628) (lf 3424613)) (node (lf 10805829787) (lf 15436677319) (lf 15906480301) (lf 1835104)) (node (lf 127005875314855) (lf 12544200349672429731860) (lf 16980599019) (lf 127005875314855)) (node (lf 12953460911) (lf 68725718556701) (lf 3309861) (lf 12953460911)))) (node (node (node (lf 11074183301) (lf 1499191) (lf 69825498701915) (lf 3408193)) (node (lf 47830836387863) (lf 105015911309487) (lf 57731273269289) (lf 3539315)) (node (lf 88521357631641) (lf 15705260236) (lf 130857723297968) (lf 123159664394326)) (node (lf 8560118009301034123400) (lf 999917328870719638) (lf 14093884496544902529086) (lf 8560118009301034123400))) (node (node (lf 756688309946753156) (lf 101717107875993) (lf 12986944728738600517712) (lf 3293515)) (node (lf 13745439023113) (lf 106115624272032) (lf 15638012073) (lf 3506559)) (node (lf 11208532131) (lf 53331750395977) (lf 2056419) (lf 11208532131)) (node (lf 792728653582860428) (lf 14564384969) (lf 3326211) (lf 792728653582860428))) (node (node (lf 5436219409) (lf 1126002723126591642) (lf 15772459235) (lf 3539287)) (node (lf 120409073885339) (lf 125907840311429) (lf 13429720636300764741676) (lf 123156577386536)) (node (lf 125905424130181) (lf 6107619411) (lf 1769656) (lf 125905424130181)) (node (lf 1450033) (lf 14967070875) (lf 3277079) (lf 1450033))) (node (node (lf 46730922074131) (lf 69823350956079) (lf 1062977070778040484) (lf 3359079)) (node (lf 10671579287) (lf 44535120437257) (lf 1957999) (lf 2080894)) (node (lf 819750800968704162) (lf 990910679573217476) (lf 17114816731) (lf 819750800968704162)) (node (lf 12953460909) (lf 139103053766869) (lf 3408169) (lf 12953460909))))) (node (node (node (node (lf 1335429) (lf 12953460881) (lf 123709890928797) (lf 3309873)) (node (lf 86321931657363) (lf 69823216672815) (lf 108203214782563847118798886) (lf 3539303)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 16040943847) (lf 126456051843126)) (node (lf 22542605918217) (lf 103367511432038939215151174) (lf 8389501021) (lf 22542605918217))) (node (node (lf 22541666164741) (lf 11437512784544503578646) (lf 123710025195735) (lf 3227973)) (node (lf 10256777044239291965458) (lf 140200551833775) (lf 1908967) (lf 3375485)) (node (lf 88521223381137) (lf 14027432133) (lf 1007735) (lf 139653412798566)) (node (lf 129205167038635) (lf 53332287348809) (lf 140204578824415) (lf 129205167038635))) (node (node (lf 112711552868493) (lf 12416524441) (lf 1013431976714764448) (lf 3375445)) (node (lf 101715094462613) (lf 46734412161093) (lf 15906726115) (lf 100066027552796)) (node (lf 1351717) (lf 15101206733) (lf 1728691) (lf 1351717)) (node (lf 1433647) (lf 15101272265) (lf 3514795) (lf 1433647))) (node (node (lf 11879587985) (lf 4362444829) (lf 1053968771944571042) (lf 3440993)) (node (lf 121506840682651) (lf 1026937276964839556) (lf 130307900350637) (lf 116559775957036)) (node (lf 56627600613411) (lf 14698602707) (lf 8389615723) (lf 56627600613411)) (node (lf 35737416572945) (lf 68725718605909) (lf 3473689) (lf 35737416572945)))) (node (node (node (lf 2483200005) (lf 3691405331) (lf 139103053717709) (lf 3424567)) (node (lf 117108257235077) (lf 106115691405471) (lf 1071984270166999238) (lf 3285391)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 17114718383) (lf 116561655005256)) (node (lf 10920940888539839889416) (lf 122610110882003) (lf 16980590812) (lf 10920940888539839889416))) (node (node (lf 40133852274697) (lf 105015777091735) (lf 140202833862815) (lf 3408201)) (node (lf 118209782145171) (lf 1581121) (lf 1908965) (lf 3506557)) (node (lf 123708011454621) (lf 15906480325) (lf 1007715) (lf 123708011454621)) (node (lf 3288703013) (lf 53332287332377) (lf 140204511576254) (lf 3288703013))) (node (node (lf 148437157003280) (lf 105015911211163) (lf 1859683) (lf 3490133)) (node (lf 7969714099905612644488) (lf 55530236715013) (lf 1941613) (lf 138548935098396)) (node (lf 55528357437477) (lf 14027399313) (lf 8523800631) (lf 55528357437477)) (node (lf 12819243183) (lf 8265118743802991411352) (lf 3244303) (lf 12819243183))) (node (node (lf 1543675923) (lf 1423172670513840156) (lf 59930162274341) (lf 3539297)) (node (lf 990878240020267148) (lf 179227241136199) (lf 15906676909) (lf 1638472)) (node (lf 10847144912193109418018) (lf 46734814781461) (lf 8523833435) (lf 10847144912193109418018)) (node (lf 11879702701) (lf 68725987057741) (lf 3244315) (lf 11879702701)))) (node (node (node (lf 13221568645) (lf 12282388627) (lf 9298167940976811344076) (lf 3244349)) (node (lf 30238247673875) (lf 140200686117047) (lf 1908841) (lf 3391859)) (node (lf 53328528744465) (lf 1794253) (lf 16040927441) (lf 117661971955796)) (node (lf 101716168319113) (lf 999917878962176150) (lf 69827243663455) (lf 101716168319113))) (node (node (lf 110511187370117) (lf 855785096552431766) (lf 1144037465621479582) (lf 3539273)) (node (lf 963870386419851410) (lf 106115691389105) (lf 128108474212521) (lf 3408255)) (node (lf 2617548835) (lf 15906480269) (lf 811059) (lf 2617548835)) (node (lf 130304007577771) (lf 14564384981) (lf 3252619) (lf 130304007577771))) (node (node (lf 3288473609) (lf 1126004372998078634) (lf 7181492323) (lf 3424599)) (node (lf 10404369013426366930962) (lf 125907571875973) (lf 68726792429645) (lf 109962437656616)) (node (lf 125905692565667) (lf 5839167571) (lf 15638143161) (lf 125905692565667)) (node (lf 12819226791) (lf 14832853203) (lf 3227925) (lf 12819226791))) (node (node (lf 10403111059) (lf 35738356211759) (lf 13134568224772871192612) (lf 3457381)) (node (lf 10805829783) (lf 15436792007) (lf 139104127590605) (lf 1867876)) (node (lf 127005338427555) (lf 12544182333624451366932) (lf 16980599003) (lf 127005338427555)) (node (lf 97318390276241) (lf 123709890978005) (lf 3227943) (lf 97318390276241)))) (node (node (node (lf 13221666949) (lf 34638307680279) (lf 69825498701911) (lf 3440961)) (node (lf 47832447000599) (lf 105015911309471) (lf 57731139051561) (lf 3252619)) (node (lf 106113677910173) (lf 1679437) (lf 1071986469257216176) (lf 126458199326806)) (node (lf 58826892337187) (lf 1777753) (lf 14093884496544902398014) (lf 58826892337187))) (node (node (lf 900812294652502148) (lf 12416639145) (lf 12986944728738600517664) (lf 3342667)) (node (lf 10330573015638421454868) (lf 106115624206496) (lf 15638012073) (lf 3539327)) (node (lf 11476967587) (lf 53331750395921) (lf 2056403) (lf 11476967587)) (node (lf 1062946280693907620) (lf 14564384921) (lf 3350935) (lf 1062946280693907620))) (node (node (lf 10805715085) (lf 4362559533) (lf 15369789603) (lf 3359067)) (node (lf 981871590655615122) (lf 1026937276964864197) (lf 15906726117) (lf 126455112319016)) (node (lf 125905692565637) (lf 5839151123) (lf 15571026104) (lf 125905692565637)) (node (lf 26941189365801) (lf 9224371956933029675162) (lf 3326231) (lf 26941189365801))) (node (node (lf 46731190542357) (lf 69823350956063) (lf 1044961022799544484) (lf 3408231)) (node (lf 12819095707) (lf 48933166948361) (lf 69826438324327) (lf 109963377180726)) (node (lf 1035923583082487970) (lf 990910679573217428) (lf 17114816699) (lf 1035923583082487970)) (node (lf 11879686289) (lf 121510733455517) (lf 3424553) (lf 11879686289))))) (node (node (node (node (lf 1335443) (lf 1466419) (lf 139103322218701) (lf 3277107)) (node (lf 117108525670547) (lf 69823216672799) (lf 108203214755541699262988326) (lf 3359083)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 17114718443) (lf 138550679928886)) (node (lf 57727112241189) (lf 103367511432038939215151126) (lf 1711436586065690716) (lf 57727112241189))) (node (node (lf 40133852209157) (lf 11437512780695877238806) (lf 140202833862875) (lf 3227975)) (node (lf 118207768879251) (lf 140200551833759) (lf 15638257865) (lf 3391869)) (node (lf 123705863938201) (lf 14832771277) (lf 974947) (lf 123705863938201)) (node (lf 1053937981860438178) (lf 53332287348761) (lf 140203773386943) (lf 1053937981860438178))) (node (node (lf 95118293049477) (lf 864792845495894168) (lf 1013431976714698912) (lf 3391829)) (node (lf 119309428007061) (lf 55530505183301) (lf 15906726059) (lf 109961632350236)) (node (lf 24741763391523) (lf 123709085556881) (lf 137454121795762) (lf 24741763391523)) (node (lf 3288719399) (lf 123709622395033) (lf 3547567) (lf 3288719399))) (node (node (lf 14027071633) (lf 8389140525) (lf 1876069) (lf 3473761)) (node (lf 720662262378037388) (lf 1630279) (lf 139104127639725) (lf 1490998)) (node (lf 30239724216359) (lf 14430134419) (lf 8389615707) (lf 30239724216359)) (node (lf 11215841098488869093392) (lf 53332555767885) (lf 3490073) (lf 11215841098488869093392)))) (node (node (node (lf 4630683653) (lf 11289668611578869858322) (lf 121510330736797) (lf 3473719)) (node (lf 117108525670533) (lf 140200686117051) (lf 1071984270166999206) (lf 3309935)) (node (lf 35736342732825) (lf 8560226109437932765320) (lf 140203773452463) (lf 117661166649416)) (node (lf 10920940892388331929608) (lf 119311441748167) (lf 139105000063196) (lf 10920940892388331929608))) (node (node (lf 40134926016521) (lf 855785096552530086) (lf 140202699612375) (lf 3424585)) (node (lf 118209782210711) (lf 4362592305) (lf 15638241449) (lf 3539325)) (node (lf 123705863905425) (lf 13758931085) (lf 1007699) (lf 123705863905425)) (node (lf 7315267629) (lf 48933972287513) (lf 140203706269886) (lf 7315267629))) (node (node (lf 1302673) (lf 138001528610971) (lf 6913040483) (lf 3539285)) (node (lf 7969822186296669536392) (lf 55531042021381) (lf 68726792478821) (lf 1376296)) (node (lf 55528088969221) (lf 15101206673) (lf 7986798679) (lf 55528088969221)) (node (lf 16040468655) (lf 1794139) (lf 3260687) (lf 16040468655))) (node (node (lf 3422740499) (lf 1564735) (lf 13134568226422340206660) (lf 3375461)) (node (lf 990879889489035404) (lf 127008023060679) (lf 16980484301) (lf 1736788)) (node (lf 100617059377319) (lf 51132995510293) (lf 8523833403) (lf 100617059377319)) (node (lf 106114751783081) (lf 68725987057693) (lf 3440927) (lf 106114751783081)))) (node (node (node (lf 11074117765) (lf 12550824099) (lf 1826911) (lf 3350935)) (node (lf 47830433718291) (lf 140200686117039) (lf 57731273498697) (lf 3473779)) (node (lf 53330676293657) (lf 1925325) (lf 16040927409) (lf 126458065109076)) (node (lf 8560118009301034123428) (lf 972895731106496662) (lf 69826438225983) (lf 8560118009301034123428))) (node (node (lf 110511187435657) (lf 855784546461073558) (lf 1843297) (lf 3195211)) (node (lf 1253401) (lf 106115288670369) (lf 1908937) (lf 3441023)) (node (lf 6644097059) (lf 8707854109071898083468) (lf 679987) (lf 6644097059)) (node (lf 130303739125925) (lf 119311441764505) (lf 3260675) (lf 130303739125925))) (node (node (lf 3288604689) (lf 1126004372998078618) (lf 6913024035) (lf 3473751)) (node (lf 102815008792731) (lf 125908377247941) (lf 68726792429613) (lf 116559507521576)) (node (lf 95119098552453) (lf 6107603027) (lf 1900760) (lf 95119098552453)) (node (lf 16040452263) (lf 16846135515) (lf 3277077) (lf 16040452263))) (node (node (lf 7748434236364146507923) (lf 35738356211743) (lf 130307497681093) (lf 3506533)) (node (lf 12819112095) (lf 1646665) (lf 130307497500845) (lf 1884262)) (node (lf 127005875298467) (lf 12544200349672429617172) (lf 16980598971) (lf 127005875298467)) (node (lf 11879686313) (lf 139103322218715) (lf 3309863) (lf 11879686313)))) (node (node (node (lf 13221798021) (lf 34638307581975) (lf 53332690001951) (lf 3506497)) (node (lf 47832446984211) (lf 140200551866551) (lf 15638257893) (lf 3449251)) (node (lf 123705863954589) (lf 5436448837) (lf 130857723101360) (lf 138552827412566)) (node (lf 58827831861283) (lf 53332287348821) (lf 14093884496544365527102) (lf 58827831861283))) (node (node (lf 95117487743109) (lf 12416639129) (lf 12986944728738332016672) (lf 3178833)) (node (lf 10330573011789929414664) (lf 869299194036617376) (lf 7449976939) (lf 92369177608216)) (node (lf 15235063971) (lf 53331750363153) (lf 2056371) (lf 15235063971)) (node (lf 1062946280693907596) (lf 15101272277) (lf 3416479) (lf 1062946280693907596))) (node (node (lf 10805715081) (lf 4362559517) (lf 15772475619) (lf 3318163)) (node (lf 981886983952621714) (lf 954875284611965060) (lf 16980484331) (lf 138549740404776)) (node (lf 774711505958748292) (lf 14430150867) (lf 15571026104) (lf 774711505958748292)) (node (lf 35737416622121) (lf 1810525) (lf 3375385) (lf 35737416622121))) (node (node (lf 46730922074117) (lf 34638576148527) (lf 1062977070777794724) (lf 3424615)) (node (lf 14966579355) (lf 99135754527527676485877828) (lf 69826438324271) (lf 116560447045686)) (node (lf 1035927981531652258) (lf 972894631594852500) (lf 16846250171) (lf 1035927981531652258)) (node (lf 106114751733905) (lf 139103053766813) (lf 3457321) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p1570484 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1a742ea46278d3a189a311c6a30f8516c635185b08b931a842e441398c4604e2301c6230c0518be34f862e8b9b1aa42e646338cd61962318c66b0c65181e34886808be31a4431844c18d6613021e8c6b307a114e634b85388bdf1a6429c45d18d3614e22e6c6950a71130634384c087a319741e843138c760c4a107c607041d04e62f8813881e317bc078404d8ba201322e4c5c9009916e62e6804c800316e400045b78b6e00022ddc5bb00010be61d282f8834f21640d347cb84221f2a050c5530141179e1d585e690df0e8c437485983f621623e0c2110f811f3610487cc90e3113c242486f86aa02741c345cf8b9e01323e8c0010fa217622d8c5b1000121b616483028f2705ac0c6406580ca1e4a349c6b30d2507b60fe81ed00a11d560d182548d1715fc12a4037806e1d5231bc3130a0618dc351868a90d709340dd43d787ae0f4c2d648698422219e2bf81a504a92196029877e834f069c42c48638b36161c27d84cd0a3d0db61b68370834f15f414781f30faa035c1298257042e069c2d548618a12146a17cc43b05f20e1242fc72b01cd1f5e17783988b9f1a342e742598a121f5c419425384b214fc129485d899a161a42dc3d707b2095a3aac34d0ea9216614782bc90af129c28485208cf71acc33d48558126089a1b6c53306da11ca429c0a7072921461aa8372909f13ec290484d85ce2112425c5210a460cc4424c4c30635211e27d859a87ab0f541e98392864f0cac193830c85230a4c1488050908b0b0c18642a5854a0a9c028441586aa0e2218cc3190829210e049839490831164419483f8126105c1ca44c988b2116c28841a78992069a0adc15b08f520f60a981a3037520ee1ad8419070920e63558586906f158c2ce46258d3a189241ac093071120ce284848c90630bfc1c286510c55195621e85c18b821952417c4ef0b1120b61cb839906ca10d2384c7210aa61c22415c7430bf120a625c855e8c7b18f4189482789da11fa412c18902c208da411c44f09321f8c4028470904310441be481f867e0c1240ec45508ae1cc240dc3e906e5206625b83c50abd205e2978372902b026404a873a9027058411948038592200a408c3b90ab5203e04e85530449203617484868bd307e40f580508bc71a7c2f145c78b8e17a22e5c5cb00991d261218748901709143a4480985860c0a403c4a90aad17fe1e5855a8b87170c2ff45fd8d3e17f23f7c49f08f5179e03e87ee8b8b05842f3818f0b8a180231cc63906251dbe3b787f88ebb17fc34885e48c8f1d7432348058ce217ea401c44f08dd20061d6811701791ffe1f587f88ffb11cc29983748ff30eac3fc47fb8ae21bea3c6c2c90f191fe616483768fef090c1de855a8fdf04443f747f5878a1fce25885568fe30ebc3f7c03101851fb611f83c90ab51fae25d85228fd301240e1427f82ce09fc11147e78cd6179a39ac53b08b61cd42c4473d8e7a178a3f2c0ab04651d4e2a8816b04450a6615c82c105321d4a3f1c49902d6062a3f0c16b093606323d7c7ad0b160cac3d747df895a1562328c6b30ca11f7603280508fb7141422f848c884b10941b2839283e307c402847d989ba116c23c47d78a7616aa3eac20503e601423e9c34d00a11f4635185b08f5b16442c684df09de1eb22d0c0ff07b610d22cfc355070d14962d085250b3d1f3e29585310b39192634f86488f9b153414082248f971f0402887c981ae0a7412b47c183421f023e3c2430ab51f1606c87888f8718dc18947c1853609522dfc5bf0c8e0dd23dfc2a1054601423dec4290b591eee29e83948f73068c12d428d84220a74118428b85160a323dbc41d0b391ed60f480508f6712dc2ab47b18a820df23d7c5730f5b15d418d43c786960f1c22547ab852e0a6402847a9851208c23d3c45908f11e96266851c8f4713a423d47a1899a0f7c2c4479f83ee13c4291479d854e08c23cdc32d065616223ccc3c50aad1e5e25e855c8f2b0a542d5428d851a014233ac6750d22192a3c9c1cd01ee0142338c6a90ce11e4614785ac8f1f13c42c545c18b8219923c6c35506e917ae35185ea8edf11043b78646896b056425a81988f170d2c188478986c601da339c69f0ce51e1e25085568f0b1ac433047838e8217e23c0c3b50ab5182630486b30bbd1dfe02683130b961a8c31b43798a820de423e477d880a0df23bdc4ad0aad1de619685908eef10442c6477588060df23b9c4a10ab119a633586688ee30f0c2ae476f8d52198a3b6c35f072d19fe34f867e8c27171c309476b87d6044c21e46b18d661ac233dc67b09091da607d807501611d9e35b860d8d3e18323b2c6b70ec71a7c32a476182d612123afc35f07251d7635485e08d271a4c29c475b8aa2121429a82268eb301040e145d38c5216f602685bd0ba51d5e1f7843c8eab01040354753825201423a8c2410e7d1d36256874c8e9f076c291474d89da11ea326c5c50c991a9e35486a68e9708fc3a4c3c30ab51d1e1a784468e8b19bc3a1c6b30cf51d0635986088e7f12e42ac473d8d3e187239dc001009a16c435185ca8b6b144c2c545b3800216d42d947398d2219d2310c5c70c411cde35486468e6b0fdc399c40706351cc600083130b661a7431c472f88061622396c34f04061482395c24d037d1ca6095811f00a11c9e0b584850a6a088a050c0a1083e09dc1c385370449) (q (ReplayFast.packedGroup 6 0x47402847d390ae25a43e94841893e21024b4c5090b5204142d5496791860e122aec3b50ab925960ed819a92c70d7c1da837c91e30ee447889618aae257e25584bd05e5257627e877e92b712e42ab473b82ce058c39d495983f613b423c847b0a46057419282de8a6b154404e83a905d214d41c485370a66089c47684868a6b154432d86570c26181c1138535090d212e25289528893045c1d683e90879017e47385ca80770f141a5830d0622005401d805f00c2236422483d31095255e08b87b70182171c35e4955848e15624a9c50904b220cc249846103aa05ea4a8c59d0f0a10f24a7c35f076a23dc3b6892b02060df44a6c3d30869252e26781490e6110562a8809d05d210524a4c0bf128f01ec03f85b0928b09dc13a86130c0606340c7814f0292079440a85cb1287239c1134941828a065a49fc4b30ab9170633e873706e1107e2e0843a8833107c20c877e927b08f439f479d87821eca29fc2950faa145c3ca85af0a7e040c3ce492d82520474148892c927708f449cc4b30ab124de11e890c926b13ec2d144c784f609f43bf41a98376131c0d4475782221d5a499c4ab0925234e469830686e70dcc331479787761e5a17cc66905f20dc22e0c5c1070924c6252855c925f20dc3b2838a8f3312dc3cc48fd91fa0e2a496c5e9057124ae1cb8393020601c405849178c22183431986b7122d24a617a83bb05e5243e48784789027081c409492786aa0e12492c2ff09061d0c3154923870a033e2998482811b02341bf8015019d248604e83a7101e14dc1c3491f8a6611d248ec7430905246e2568479064a073e2918519039e144248cc5230a32073c2644917870e14bc3db491585ce0e2a489c5370a521aa2488c4910276075a487c01f05bd242624b844f121124362558558900f105c2d447c38782201a371c7c30dc50dce39b83729217045c15949098ca6195c33885f10c0e11cc1818185090d241e24186830cfe18cc35b83850a5e23823b7c07d02220fac3b741ff825207fc1604905876a155a481c35506e60e1439b865292030f1440346758cea0dc2323c647017922ce3a08743116522561c38895017923fe08880bc91ab0ba446a47af89d2162c3d7853b08f123f631986828ccf17c433348fb88b212423d1c4af0f4523e613086e88e171a2438548f7876a1d7a3aac2170ea9080e10c80d904ad07c610181f091eb155c25284b705e523ce11c855a91e30ee42148393073214f41b388110f7a08f408080b08f5308443d448ef85d6189c31c48ed8c0e183a475c37b06fa231e00e82e089a3134446348e98136025c39d48e7841608342d848d58aa2126c47385350a661d4c46a838491cf15440b584870d0a1a0c30986330ea614dc1c248e5875a195430b48b38aa205ac24284fb1166088a471c1fb057923862a5841d0b31226626b889883af124424681d702f5237e1dc855691bb0dd432380be91b70b2424e846f0a660dc246cc34b078a112a46bc07d021e1fc246ac6330c2123461d183e90b0e1a9435586ad0ca2192433488d10df5232e1d683e91196161a469c5f10c9521461d1885091a30fa41aa854b083a206c1c380b9087922361408209111a1d9c40748cf84720a5415d48cd875a206a465c6ab0c920dda464c1f90eb1231e22888988c6f072431b48c588a211ba13fc20904fd230e29984869183141c2bc85a888a718e422985b28ffb19c439b82cf029e1ff2344c2610dd5136e26d83130d1122fe1ab8370917b13fc2cd41098212026406048bb80620c0a238c45308e11aa611186a90449229645280c088bb117400448b9808e008209ac191026a063a452c8a5031d22de03d8374916b13a437a44f989f2139c18d48b384de16aa078c8b1102a172c210810901e122c614382850b9511c60a48470915f0f8421e432186420c7c1bb43d186ae0f8420d83d08fa30d541ac87d1014922b635c8607090522ae25b88a2915312c41dd855c8beb17d40b648a786ae0f841b9429384720b0415d82930bd122960b08093046d228e11c855891430ebc43f489391260e5a44fc27b04fa16e244ec07d07d613d42f3489b860611cc338862c89eb178439b87f889c713d4271831a9133053423848978e6e224244ac6510bbd224e0578435072522461d6807d07d60dca447c1d502f922362b787b68fdf11643f7488b8b3222263b28384910f0b2423947b78a961eda442c4b710e5220e0b58881889e121a3f9c3bb0fe521fe24e82c90ff921f6254848e90f7106c210877e90f300ac08a80c289df13bc18d487786b20dca43ac3b90d3121ce1dd855690db1274436486f8dee219e252855890b3097c36147c38b1a16442b9857509f20c6a3c4c2470ab51aa60b386a88d67105c2d646a982c62052351c14d10451a8605f86090f991a7e16583768d3b00c4376414782c6051c0c645d38ba60bb234dc4a108b211f423d832d05bd1a66252855681f705340c840b58a9a088a03ac0fb00ea02d234bc53d06f91a561a785228d17068c345831a8d230864433831a8d1b086410b80088d0f035c14e82528d03084414f857d04a9197e019806a83d707ac0fc865e8cd708643c4465f8516014406b82528cbb085c12d4659837e18ee270831a8c2f154c43745bb8c2e16ea2eec6170bb90c4e32f8312809b197c02640018cbe00022dbc68d0b6d17d634e85f48bab) (ReplayFast.packedGroup 6 0x15342a587008157149c24e8886811b02ac2ae835f076e023424588eb03991c7639085490a961c72099c0e901da03d402e813291d7085447542d785ae0c6a16cc40f05b1129e28484a70a31266e04980c092cb0a942d685ab086224b62868050852724b414947958a261e523bbc7fb0eed1c962c5858d0a26137c27783d30b511c863908724925f058413782348e43153c3904917827605ea463c509091d216e116876c87030f7c1c043d984b21424115849285c30d7c170839686e70dcc17640df81ce03bc1ec80de8b4316841ca42d9811e0b641c042db82ba0b6c23f483d90b60c6a411c37b003a0df23cdc37b06fa1e6c463419b8e7211ba031c06300d2066a22fc45f0afe266a3f2c3bb096e157a3dcc4ad11bd1ed640284728d17258c04389908cbb1e3c372463b87f6103418d45f58aee1632011c5c70c4208cc117809304de0304159802312c917ce10882328a57107448b441388ca151a1b9c5bb0c51054600085f302a108a6174838483ff0d5420e837283df0b241aa841d05d224241c241a381260e2a0a9c16b044104fe0ab89b2816b082405a40fd88260ffc18d40d183fe0a2c0f740cd878a0ee41784075827e068c07e822900ea1a1c0df40758452068c07e852b019a019403a815301a2070406b85f480eb01d436740cd83460332295c229034603f412980d7037f07b40664075834606fc03a8253049f035c0f641bf8452068c07e80cd89e606fa03ac229034603f403a84f3038101d603281db04de08a418e868b037200143dc81a301fa03340a2892f0ac215f412780eb01ce0f7c20480790de6060403a86f70dce1bbc37a86fb099e1524227849902d61f8c2fc85fb0e861ac439b84870b3a1fe44774229800a1ee40d180fd0636197406b89c3000a1ee431d4221845214ac110413f81fa068c00287b9125e19642bf831b09e6070409d813e83d7152c378413f834607ac0a9813f094a07b424886870ab2155c4e082468d1724bc2bb86f8851308e414445f5866203aa155c5770b15073611f87e4828717d444f40fd800a1ee402481430d15034641e81f50f6903360aa82ab038101d637a86e70d9e208c37b406181fa01940e6805100c20334068822d00e924be10b81a304aa096c07e8143000a1ee427241b9834600143dc81b90d16094c02480d709cb07b432c41b9828606e403284e501fa07b236dc5630f6d07660ec82b289cb068c00287b901d61974231c40f06350aae27289c483b3045c36041b98286068c00287b90cb1050e0d180050f72085c024804106360a2c3df84630cba15fc07e87cb0556050c0ec81b9099519660df84f30cb11afe36d86d50db21b7c36886dd0d7e1074174809d125d271627b831a938707b40df49c1877a0f2c17849bf8ae226f62c583310b1900be017881e816b0a0405a4319862e0c623dcc0db0b021a343dc47fd80fe1ff243bc07b10ed26ee29083290a3526e62be8976936f090c04849b587d20dda4d9c047038526c608a802b0181205e39b86a7102d19762bf865c935f137423d49ad834206ea4d5c58101b6095a429c36710a526a62e785db0149269e27987e8934b01040df43ef87de044c20e83a512a1143e249848d0a7611843ca850f02f5268e27584dd0635268613782710b5a15f4374467f889e15340b58499090e1a1433f86130d6e25163e7875281f7127407d460981821824114475f82d61544018894513410b861af875f1256040c1708003016126860b585510062184c301875304521f840c7820b029e07940ef8814933f1a64179499d89e618ea4cdc1a509c2141426549998792091441449978ff60fec2c4491b89d6246a3bac35f0ee926562bc857b063525ee1d4897a9243154c49047278aa21c9a067c54f019d25f61d4897c8edf0ebc3b7468b842e1a2a20ac3a1082925ae279896a807712dc01d4803892e200a385c8f90e150f462b683d092db13a44b64993828205f23aec0c10eba062247fc02b004a017a47dc80f0c2617420c5c60303151cf60d2825a8713139c2c541b7813a0e9c47f40e58e7a02f206ec16b093614d201fc61d0565004e01f8003003e004c0d981b704ae01ac19b80e501b9033e3288743019e0e221bac2c906e90a261448211045d23be20e841b11dd128e25188fa82df08440b7829b045d2646047800891a7234c1b8498f91ee224c4c6c31507a6262e4b188c706f507be15c82bb03de04723ffc07d0ffd220624b88809313125c2278886930f0cfc08c84408993132423c4985867e10fa4c1c0d901d9203624b844f1019260619f830692ff0b1c166873092fb113c24b82c9082a25f423945998ac616624bec6330ced201e1c584fb100d25ee2a882e9013a23f4241466b81b219aa170c37f06fa0cac17048c391860e22131c2630dc125e62a4827b0a02166a1b9c11307d60dca172c32d05c9130635a86a70b0d06760ce84c092ef0a5c28685aa92eb153445885cb084216721b9c373087925ce08b81d48eeb0ecc3ba4971884e15ec2d64015802a0b92483c3f310a123ae109800891170ba42a583a5083a241c296853311151f761af83b3080623aa079c0f30fb9075601883b10185050e0e981d50285205e40b858688a70dd4299846e88a3114422943b781560edc3b6450f8a1e0a5c2d5496f8392071c242496d893e1e9a08ec129023925ae0fb87e8823b))) (q (ReplayFast.packedGroup 6 0x22437386f90116258c1fe840f06360f7c13386e10ac6022c1af837f04f223e405381b90afe06940048047003e070426684c50b0e151c3528207006d028e0dc85450a7a0d841b1800904aa0b640d2831a811300d40cd80890dd22164374882106c2097437084f908210226363825e806f1d043588225107e20da01ac6eb0d9e066c01a85d9006e020613486f8806f1bbc1f58037016e1a6437b816b083a108420b82790de2155c24a84ad096e1bd4054852511da121201bc279006e05f430c88af0d9500de1f5827902261a642ab86f7096e22bc3768661075610f201ac6c30dde1b242ec8089083a1bc40cd80350df208ec20b885301f202dc37b89cb0dea129404080370dd902061f4856304f20eac040860b0cc6261c05185870d56192433988da81471074210841b099e135443d863d02ce17741118221041a028a07cc6f7139613b407c87ee806b108420b8279016e1be42b183e901520bdc01a86f509321494305860f0d4e181c2c38883099e1354477403584c21ba442989cb00ea00d400440a98902105c13c86ed05e60eac1cc839301260d4c0a9860b0c22183439b86690d6e0dc44c382c50b2900de17780370fae0e4c054854100a2075c0ba849081f305740aa800881131b242ec82790336022407c86f907d220dc35a86bb0e6e18cc33486f70de212941cf83550da210ec1b889270672213207cc279090222bc17a86450cc21be437883e9073e0d54368843b06e212dc19c8844811317643648279033602dc04486cd0df20fa441b86b50dee1bd404083b70dd902061d5849d0101022613c816b0da6167437480a70df21bd441b82670cfe1af437082e70c2601d40a980090126022402380f88b3b15bc05a87670b391b4e13c84810df220dc13082670d7a1ba430980a702a61b84049807500120224023803505e603e2368c39f0db91b363c386f68d971a6438b46c98d8e1ba412e86e101fa1e3a363c57707fd1b1634c86f68cbb0bc409d46058432036439e831a8bb308ec373456d82d621c2167c16b0169079e02d804d809a18140f3405f84f2126422787530e4e14043f182cf03ca017a292c44f093205ac1c1875302a6083404980a30732176417388e7090e1d14167c14f059d0fbe10385451086089201ac035110d029e04280a683370f0c0cd42f982d620320cdc19b0de5068e25687ae83371bac367819b073a08ec1de83cb04be0be41f7827903450fbe134870683471b440d1871507de1c320d1c11307d609a438f8713083a0d540d188d512a2198433686630ad615b435886210e6e149415986c906e10be61ce86c50cba1b3436586c704f20be212fc6d30d8505f6089825f05661ba40f0817c8da7097c37485770f1e274a368c1130dfe1c0437e83eb083a0d5421e89510cc219b4331856b0ada194435886210e6e249c29282b306e20ba4364c2c50c6d066e1e1819b0de514b62c2837083370f2c1de819b073a08ec36486d30da21b5c13c88670daa1b6417c852d0dbd1b2611d819b0d921baa36ec2790dda0be437c413b894204ea364c6e707960ef413c86f1083a0e7437688d510dd1a6e2bb878e814f086405388988baf086444c408185921cdc1b687f906e205240a783590b6e175c040419b8de60e7411d83bd079627042aa86eb03361b3a296c6d50db21b7417489270ec61adc3db856107ff16344de858b07fe137c18d419b8dde1b24497813b0de21bb417c86f5093a066c37c42f9883a0fa417c86da8337066c07ec57301fa1eb20cdc2c906aa10742c6858b07be133417c83710f6e192c296819a827711640eb8491000a04ec34d46c98d9224be13c86e68d931bc4373841d0dee2354376405780ae1b2247ec4fb02c2124a167c2cf08e522be3a086b1128922661b389c6910f0b540ae88869043022c410469789761a5a3b5c82b0911068e1cf876a824b19440d18124905b20341d282e911f9104604584108d2f0d34188423b847e08ec2ad458f889e126444c441188221a5c2c746c980b610fa31dc63b0d91050610881408b7f106c457453983ea0142297c67d059216fa1c2c6070a7108ee41684b904761562092c6b10ca21d0c1c2852f0a66167449784868237046c09245958b3625e427e887a890b14b42ca84848ceb113c164867508e520b6379882d073a1bec37b86cf047e0ef41e583c30de21bb4377841d06aa0ba41c287df0dde1bd44eac2c91211264e27681ed0385223e10885f3111e08c232ec3c30d9107461088255045e07444c9417d8aee19720a0c17d046e050412a49d38dc20994361417d846e09540e8817c93a3166c2928563083a1c7a4e7c0890011249e20e8926939b16e444f81df0565272e37c89c984ce1b821b6c2c90ce21cdc1b687f88217042c21e471991f21be21f7c7190ac60fba17cc3550d6a1aec39b863305f120b611f88668b4305e414d823688c708541b380ad0b4201da230c3fd08c505de230817681f320b41cc80ff01f2039a0f5c1eb0df5271e06c80769387270c2d649c5886216ba4e1c43100a126ce1a482050a4523ae12187de917315ec21785a8910f022445c4125824a0142254c3e910710ede25483b68e4315c42d5403783fa049401b40698a3201a428d417782ee12422afc95f0abd1c2611f855a8e0b105c2d7455d8a520b241d58370891715242a68704876f0ef42ab41cd8e12) (q (ReplayFast.packedGroup 6 0x9e437382730dd209bc3a6853b08b207420d9c8010bc21cdc40b846d06ed012e2c982ad03fe012a0bec5630a42148c27d84cd0982166a085c7650f9d034e08b83ad0cc219b43a086b10c42171c485802501a502ee1d686190c3a02ec2f1802481a707940ef8320804b01fc01240bb8d621d0435483210a620834105859b0b66079a025c035009609e4373893d0d821b3c05d810b038102ee13986e904f21b9c108827b04fa09bc37c83e90ac60eb4330866d0cc619442e386030e6e1a9c43b8587139609a415784cd0176034c37840bb875a02ea069c6e90dce084408b83ad0706034c0e283bb0749042e36086f9089210743788417075a045c13986e904f21b9c13d827d0df20fa42208339139609a40be86c307761554376898702161bd427689190a4611ec0f681b30d0d070613986e904f21b9c108826f045e058411880930df2112420e86f1082e1b3c13c86e704e61ba413d827d022e0eb4157817d07761bb4018875c817710741aa8851070e02ec049882481a71ba436180750dce084408b83ad070607144d881c101a61bd20e2c093014a08dc2ed81610b9e00ac0c441c1822e0eb440080c100f200c423186ed001205740e0417d870a1be44e582690d8601d41bf800903da011c07c86f50216014c3e580510b02068432c40f982ba264a025c6f907d2158c01a86c1022e0eb413386e1009606040578441067212e40fb852302fa133426080f8815f1be42b186610cda198c35886210d4e166c0ec858709f6076c26684b90a35015611e86e703021be42b186c1075a0fa408b8951083a1bc413486c304ce1b8425c81f700aa0eec0b786ec80971c6436781c7015e091c02586e6815f1b041d681170df20fa40e384410672158c4a8841d0de2099c3708421038a1f7c37a81c902fa02bc0f641c987d2076405481df0215071e36086f907d2158c13083ad022e254421082690cc219b433186b10c421a9c2cd81d90b0e13ec0e481db03ca1334069851b095a1bd20e2c6c10df20fa42b183ad022e254420e86f104ce1b8413486c300ea108420b84410672071430c861b02fa1ac435381ed0b36161c1bf84fb099a155428c41c58d820eb408b86f907d2110419c82670dc20764054836d03b6077c004810b070a1bd42aa84ed0a4505be37c85630d820eb41f4811712a210841338441130e0ce41c081d901f2013435e86b5038a071c30987370d4e088c2c38537099a0dc428e82c30592132437a40558dc207dc0c080750df2158c360811712a210743788421082e0974330866d0cc61d0435886210b8e1a9c1f7859b03b2161c0e484cd009a015406180c100f2024c44c816e84bb07dc0c0856312a2108420b844106720e040ec80a901f2013435e86b5038e184c35382210b0e024c266839506ce05be09f800880bf12e40c08563022e2544210823d02de017c330866d0d6218842cd81d9039201340298051015f02bc146405f82de08440fb81810ac6045c2208339070203e435e86b500461a9c0b98587099a1474288857f034a26943e5404b8df2158c36083ad07d2045c4a884210836099c22082d90c32186c30e87410e861ac433886a70bfa166c2c384bf06460c4c26d868f00be18dc281804b05de097216cc6c1075a045c37c83e908820ce42b18951083a1bc413386e10842076405481db03be172c08586f5095a22a4276851d0dda13ec2cd86bd0b8e184c4b9807f05b10e9634e80c0870b0d9c05683948703158c30c861b0d621a9c2cd858709f61e921bfc2110f9202bc3dd436d8d821be413386e1022e0fa413486c3008e0eb40ec80a903b6077c08586f509da05740e1417d8ac6186430d86b10d4e218a069c3e90ac60eb42e585eb0216198433187370d4e21dc2c380d309aa133c1e8877e821716f432183e90ac616fc220810b0efe0d042678175859205f42c3410b89aa05d441c40f9821603e2072c0e505650c8635482d90a6225d201fc11710f207942f1803e863f071c026425d875a11042df86190c36187435887370bc60eb4061837706420972177c167031202ec11042d991ce1aa216ac58d0aee1b8a12ec2fb04b90b4e24e836c82eb0c7c191817484bb0d04320863f0c4617242b588bc84b7078407d41ff84ba1b3c379825b075a068c07e84b90dea1b0c03e81ff0de22214376876f06721e7c4e9425d84b61bcc07e86c300fa0eb40d186f503fe227437888850dd903f607e83fe84b700d4360423b897a21ca103c4ad09da11ec29d81e98f9607f43ac41e789fe18e2012c025018503e607c859a806b00d437d41c1896211fc23d82d508b906e647e859a8337113c1c241038abe0d7c3cb88f70eda24fc0818435062a0fec4c5417d8d5605d63398649123e0dc201ac03502ab091439f41198de21e5c376410b8842042a07cc2b3088207240f340a982320acc02d8440814f07a44d64035806a1bca044c6bb0d7218cc30380888117258c1bf82d305e623dc1cb8103129900d601a86ea81130e9424d82e912cd00d6044803500c31be401bc2690d8500d60cd8089047600d43738279006e1be413388f90ac61bc437086db0d6a1a9c0dc808b00c20df41bf83df081e0ff423085870afe069426686050012011c00f81c080c306e404585450a7a0d841b180a300120b64023831b034a096c030872b0376133400f83810b0d00de11d819b006a) (ReplayFast.packedGroup 6 0x1bc057873502b6012416f83c51032065405240eb800205b400a80270df209a4361836b05ee272c0fb81590391009e37a8001004e0054075811f133212e449e88df0d821b9c378809d00aa0ebc087807d0c8e1e3208fc6ed12021bda075c001004e03ac08f816d8f321bb208fc001002a12e446f893d075e1b9c378809d082a196c32986130e6e1f343c686e900fa047a0a8c4c508c9049e12286c0804f1bd401386f881530d543c680a90c89009e0138001002a017c37b86e704f203ac2b184b90302237c3cc85570de21bb4178839d06aa027416481790c2e108c13381270c8a19bc3c6837100f601fc1f8858508a211d447d820b02a1049e3a086b10442166c0b084fb1265017e49b86f6804f049c37382790002005422780eb0ac612e40c088df0f32155c37886ed073a0d544be849704ce23ec02f820b041a009c0a84127927a0052054c2e90ca220d405440eb800200544cc86c0807b0e843c640158d9e000401e87f5000200f41e2836b002a05b201ec03d0346049c3768001007a1bd4075817d8dd203f442c40eb859212741d7857701d61b0c03e88d70bc21cdc33883770f42114a093c0010d820f243bd803d00020f2434c86f7000205f4376800109361bd416481270dc213c43c785910ae615d4399417d8fda1b9a093c44f03c205343da87e280e71b84124857705560b544de84e700e5047e36180eb881617d2039c3f7063500f601e86f880930c5c48d401591ea0d2c1e284b710320c3418880c9002a0c9c46c403d8d9e00043cc80eb024e129405b800106d61bb4018826911f2272c361803d019a155a01ec4a5055a255437684a50ac601cc37a8049093a00f429d811f0ab100f63e087cb0e520d3c0fe804100d605f401e801107be04ca08fc211091a124427d850502c208ac2cd89ab0d7a0c6c30184f3068a1d3c0c7407388b21dcc0398490809309bc13986e9042221a44d5831b09e60d1420480490a460cdc0f682e301ae047c00e80e882f3196c3b186130d6e06e4110412781d602dc000812702db0f1447a803a824f03ac0008127095a237c0b686f70dda1b9c0b7c0dd0de105b625680010b2609a447c89cb0d86081c03a84ed02ba00240b6829b053a07b434a805082db084443489ab039e0d14348412781d602dc00082ad024e1bdc12386ed0dce037440886f0824f0bcc075800104d21bdc37a86ed0d86126413383af00621b8447c805f0de20ee4093405f85920d5417483030c5a1cdc338805e824f20442128075024e08b414d829d072e1ca40f6805106ce00241a7804100d6004432c824d01cd049e434831b068a10240248443089610ac39481a1037d03ae00086c101a7099c370826911f21b0c03a8127010a04cc1fc840901a60c6c00481a5008e196412780e680e701d4108817904561ca44d588690636102402484f705b604cc0758073001104ce03a80ef01d2011c06c8008823300c40c740d387f21024302857f063502ee13782b1045e171406040af895e13a439a847881531d0c227888110261a4a042c085139d029625d878a80ef0d541d0822880df13a439a87a280bf14b4401400180021bca025c0d90266260c03b80490a7a0da4302400180021be4025805581fa1b0a025c0e104bd00ae49e86ce8003164c156802b0d9e0fa401a800100be23e42c180af00a900ae2c182ad0b2600d4360805f0002272c47c82690d86012c0a28181048e086c01582070de900ae1f48563022e0eb44a88421083a053c0a4806f0b7616dc2d986430bb60294054802b0062273430d861f0d4e19a42c3844109aa0d02000c593055a09e4373805f006a1b042c1804b028a08f436789cb04d21b0c00086f504f21b9c13982070dd1000613c8273075a045c1f485630b26053c0a4806f0b6e083c00088d106aa1074234843d0cd217ba000c149029e158c03785b3113e16dc2ed827d04f20eb4000866d014a171c4d8406f875a0fa403d835910ee06cc322864900de1aac34984690b0d0006224859707d20eb408b84410b7e05240a7827904f609f415785630b7616dc00085b30c52176c2fb889f014a26c44c3833d038a177c175845102da061c48e405f8b260ab41b580bb0d9e0fa42b180350d82045c1d681c112a210743788583139623e413486c304ce012c0a281190f2e12e40fb805f032e072437381610dea05bc16486610cc61d0439b82230a6e0dc205dc593055a0fa42b180350d82045c1d681c112a2107437884210096071c37387e507d20ab42c9803506d61b041d6811701a611042b189510836160c4e582690d86012c0a286ed0062261c19d80bb03b2076c0ef81830c12072437a814f029220520e4c4ed095a11fc3f481c30033006416f41c78ac623e4108821b0302160c4e582690d8601d41d683e9028a1f943768031040e1bd40a78149059202a404987d1111e0a341b885a103da192402886ab10ba1d62054c149029e0eb408b83e9018206cc2f1807b0c3a19942d980a9139907062c982ad04e61ba413c86e7042209bc02580350d82070436782310126160c0a289390dea06cc03e86c313960844434896b13560c6a0e0c2730dd209e4373821104de08c4049822f02c209f413d85630b0605144e582af038a070437a41c5875a0fa40a481b3128e172c4d8802b0bc2179435385c30b0e11ac0c741b3875a0fa40d941c18302)))) (q (q (ReplayFast.packedGroup 6 0x1bba01ac52b101e042c490400f801e00d405b859300e2017c03683b50112040c11e894f00e60bca044c3b5102208f40cb40738956155a02fc05f00e301c40d1800e800301cc00040718d9e01b401a80b70b260ab40388089076a1e0434c824705e602aa044c071001e00d40be86ed0aee1e3c2c6858b09be022437a86f301fa227436140898d8e1b94132863a80e3003c03683b900e6000403886ee80e71524362407186be1f74201877906f501b6007817d005e15dc4de858b0b1a137c1fd831a805f164c05d402587361da41ee402389b2134c31e400f8df2008c01a80ad024a003c2598905127600943798593039a158c37386f104f2027420e808f0f6d003e09280ad004600d403688f9016e0ab43c48593001e1e1c1af821105e6022c3b688f7112601c41e98581104611742a3400f8f0e003c3674025804a0314388400f8ac61bcc08b80c500e61bc420e87b70dda1bdc35e86bb00620ba424d80890b8e18c40ad8303005e05a40b281d5001e23a2062c025074e1c3a039c27b04fa1bcc08b85930e3a1bc437686f7006201ca036c125015a008c01a88f9076a0bc40368083073a02dc49780c502f1020e2508459091a24440eb847b08fa0de410b8082818b01b449783b50ac603140a1841d0f6e1af435d86130c6624843734143876a1bc2062c7110e361c0c06e87228107130c2a3858105ad01ce20e82e9093607140df888b06760cfc4ae406d84220ed4178839d0ac602dc2c982ad00e6128422c8177091a13ec03682690de6045c36186ed03d61b3c37889d1083a1af44a885c713960f7c4b984ed00f2012c062406d84220ed41ce836b0ac6050c37981170d861bb436786f10062107447086bd0d76171c3348973018210fc03c806d01260cfc44f85d50106002c3e2800882871bcc3788563083a23843c2875680e70ed401b86f30dda1b3c37886f7022e00c424d8073139504960568023077e1dea056c0ad00bf1bbc000854d0dce00042a4805e815b0494011803511f21bbc000854d0dce00042a585490a5209a425686f307d20eb408b86f70de21bb436789cb0d86116427680750e9a1e9c0ae82c300120dc4056864f00f2171c3f841258046164c3dc80bb8dde07ac0004087810e0df2039c075083a0ec4174888b037e049427d8339038101961df895a805713cc29140238df21bd40118035016e0984374807300560ed43678781047a2584069402b84d2164c37686f103d61b3c4e586c3075200ac3738279013a0194379841d0db6023e29587651241019603a83bf080a06cc1b180a30012023c0ab8047026603b4032886a80e7008c01a80b7055a060403981730ac61bb437886e7006203740ca86f702861bca039c2610dd209a4011859300e60ed41af89cb0d8601d40d9855b01760a741168395131a10d205dc0750d1621a4230407384c21ba4108803504d2158c01182f10de2152c0dc86f3022e10741d386ed13961b0c01881c70dee127425287db08c202ec0e480730db625440ad86bd0d6a0fb42c283e30136188433884710566077c0f288e90efe0b3446240738062045c10d826f055e229409a818f0bc601cc3328984839312941d3841d022e158c2fc86010d621f9c33488e112e610fc27d8079067212340e087b081770e9c20e81170a9608442b180bb0db625440ad86bd0d6a161404986210c0619c42f982b308e205840ef81e5031a053c47440bb84de0abc11880930175071e01883a7083a045c2a5856309320ba444584fd0a0206fc19d833f038a131c3bf809b02b5071641d83e30ca907062aa85190a4207b40da8686837f10fc3338304824b12042a58125111e177c4cd41b984d20efc4e586c300ea10140d9853d06c600243e0808f0e5204ca0d9c4050efa021e4118087001105ce1da878882870efc34c40d3876a0b82055c3b506be263a012c3b107521c6a011c0350286009437786f50df21bb43798001075e0b241f481170a5215242a6837109721bdc37388f90c9e05cc11e8211004500960a1803501a6149c29486ef0dea1be437686cf0de600c41d782c9093a0fa408b855d11a6193c32586490676171c39c866512e60094055846f0b7e01ec4a5419584f202740ad41438b26034c2a481eb10ea1bda069c0010ddd032622d89ae818b116424f87ef08f205dc046c01f001101ce13d8142806b1b0401a8593055a06cc3bd40358d82065437a880b0b260ab4046803501a61be40d986c5055a164c04680350e961b3c3738403036605ac01380c50de201cc37480b50c1e181c05786ed103212dc1e3834b01920c42039c57700e61cbc0f084cd0d4503163c08775018a1db2046c5930a9215340f586f7011a1b9a0cac1950ddd06ce1de83c903d600d20cbc35f0eea237c4af892a832b00042a685490b261b0437381eb0dee08fc1de89308327135423740ad815a175a009c3150025061e24b8674830715c439240eb8aa203aa066c39f0199023611f808c82f3122c35f416d893a1d7a009c04f0025056e1d38956823f154c47d40898a9e0222081c3b50205043e2a7882c81d712642b640cd8a96249a057c55305f102361de808c80ef153c03b40a580721a5a037c54f1019009e06688f4802b239c11240018002005401380a501d601bc37b86c50ee603340c984a2814b120400a80270966119c000859306d61ee417a80eb116a) (q (ReplayFast.packedGroup 6 0x4d624786f68267124437b412b8a121bda092c4590ded046624082f2822b127c37b410b894a1bda079c28f01e5040e120882881f300c43c940f38afa16aa076c2c1057607e414540e584720a4a071c7ab1385038625688a281a7090c3b840c58bd2014402081a9119102f62e9816b1351029e05385a30a66222205dc7490ddd02ce25285090a1d029e45685a280cb113c0b58064814b113c164849d0f6a1f82050c02d022a0302045c49b00de20ac0c6408987220bc2010c49d0ffa19c439b82d310fe01ec010408780fe1a7a039c355006e225c2f0407189360462032c5d10c26089a026c0d3076a267a025c4ad104d011e062803680870fa42a68563083a0d54007809d11ca185c1438285022a196c32985cb0c261cdc466807f011100fe20e838a8077135c0ba403780fa06da019c3b505e100ae1a484eb0a45004e01580130ae21e3a013c65b0d0a248a00cc21100ea21a4043840f1079004e367893d0e32009c03c803b005602dc37c804b006e15f403a801305461efc05981f5008200640dd81570cd6002200cc1a5049a118400c402780761be401f88f904de00ac0d58011016e0a8415186e700a2014c01986f1004e027408b83a701ca02f42ef87410ca2028418f8220807f23e401d802b0afa00dc009c075040600fc0218013001204cc0ab8047014e03b412880f30375012e1da895a808701d41018461001206940ab804704a606ec05380d70a7100fe03a8203132100ee00886ee807318941684033847600ca015c02b13a500ce1da85570966257c069402b8022272c2c987770ddd009e37780650de5004600080110df5004e00986ce80430f9c1f0836f00e10066076805d01d10046008825f01fa0042009c075040609544d58257001206840d2831b01ae011c02881f5027e0ca4196865f01c60082008c6f90e3215f404089cb0d8601d40088211053e1a043e588691356080c18d8009069213cc00981e880230ab405b86e7004e1bcc1d683e900221b3c123855900d61f7c24a84a50dda1bd437b803f00620b240b6807b00fe18d43278679060e0cec03640118de6045c37389cb0e32020436180750afa0dac05b81f70972155c00886f1079a239420b85a90b5a143428487bf02fe0bd401c834d014a12d40cc830f02ae0b92008c4b90aae272c0fb871904760044284845f117226ec18d4011939607dc373871901021b0c03a857d016e0bcc00882190012055c023813f12d606ec270824b063616b41e9802480230dac0c080190dea1bb437b84970592272c0fb86f30e32020436180750afa0ab405b803b0f7e014c020802b05ba004402180790042012c00440218066055c010404389ea2002008c6f50dee113c2a88181075a272c38c80810d8601d40d58011016e024c04c804306ee0dc403c83530bae151c0048151027d010e322864f0e8618840ec896f009900ee2be85ad04aa0e340d28412804f1b9c04086c30e3215f415680b7011601cc01d80270de21bb402186f701ba1b3a025c04b06ce0c64209403f87d2045c008803f0fe2177c2f087410e6e23341bb82cb1225023e06e86ec80871efc095834f05420a8c25c80bb0e5a130c2d3808f00860c6a06cc135031e05a447440c58bc21cdc056c07d120d02961a687ea804b0d942178024811720444788246804f009c42584b90a1202b412c89330e5a14ec0b887bf12d20aa2039c3c50aae156c25e824680d712dc2ac404387f21d1a008c0010df609bc00080110ff616ac2c683d7137a21242c540118df2000437d8583002200762be87188023098403986e904220044379801d074609bc2d685ab082e142422486f70cc2153c328859f012608c411e814080570d240fe802a803b1bc4039826f0b5a16ac4b2842f0a0e0c6c130834904de01cc2c186e9042209a44e5868104ae1b0c03a84f303d203640098008802301cc137858304d223e44e586810d8615f410887c10f9621a403a8041040626ac394831b001210241a38133003a004419b81b500d500ee4b880b70f7a16b42d5808b0de2105c284850707461bdc17a831b0a9e010c361807d07e6240c17486ed00760f1405240438f7a1bc41d1808b01c210240958042815b1294419404391b21bb403b86530cae19c42f88043099a13ac40186f4808716ac28486f70f7a1bc4174808b12e2141c18d86c3008610241a780ad066e1b3c161849b117501ce03982710dcd01ce13786e90afa01cc373827504ee0ac437983e9018a15942b385ad0b56105c283850d11ca1bc421784310636014418e8864818b160c4e582690d8615f43aa820300121bcc3738583139609a4361804707d216b42d5841709f6141c28685090892239437b86610cc61bc43a186a7085e10c42c3831b00a203e426683490dea02ec07586ce8113251c47380890b9901ce03986e8817707c425c852280e715f413782b104d2099c36186e70f7a022c09589a10de216ac4b8841706aa0e8c04e85530a0e0c6c44a840900e502b62d6842d011607c425c8694815712642c7814d031619e2047c72908121d1a045c5ad0b5610b449640898a4e04dc113407380f21b0c09986e080e31144239406d806a1144239894b08dd006636789cb095e13b40ac81f70386209c197801880bf243c23d403587ca22fa017c0850265003e04e83a7083a00d2000c00f0f3a003c01783bb0002) (ReplayFast.packedGroup 6 0x3743788211039a0d9c0588398808b05d4018849d05ee1bbc2ab86c5089e046407b86f107520374174854f0dce23cc375812f0dc201142bc857b0636072c0f884f303a216940984045827a0214033831b0392072c0f881dd03a216ac27d850d0906014434180450c62202419b4067839e076403382a50b59021628381d5010904f628985a9039e2672097c15b04b501ce37c8571027a119c03981830dde06d43ce81bb025e137c27741838df204f4039857100221bac3c782390dc21b9c0a680b302ea1b1401880a4816706040b681b701921bb437880dd016501ce37c80af0dda05d41e083bb0dde1bc400886eb04721b9c039805482ab060c0aa86ce83071be42b8811b027b068c37a411b8302119c01780ab073a0f2c1e183bd13821bb437786f10236042c0b9886e82370d54164849d089e0ba42a781ac815f1be42b883b101ea1b3c01880af0dde0044375878f0dc20534010862d10da0b9c0598105931219dc32687ff00a903d63a880e981ea1baa057c0b70df215c417b84670302075c08c80af0dd60414074840d105d04160c081d70ae2164c17b812f132e0ed437880dd0dce1e5445140af8302075c17b8119016e1be42b88467015e03a41fd87ac81d30c6c28381050b560ed43c0885b009902be00089bf0df502ae0dc802e81031b8437482d50aee07940e28389063500be384802e80eb1544057402f80ea1b9c37a81750d8a07ac37d855712b6156c36782430dd6060c38c816b0df202ac370844f092e15f42d585ad09f6144c28a850d0a0e145c20b80eb0d0a19f434186030ce218cc334875501d204f404086c3023600ba09ec3df07ae0c6c19981c3028a063423982fb05fa10ea074c417027a03a40e786f103d20c6c03b81c90ddd060e37d85570e421fec2da407580ea1be40f581830df507ae00081ea80eb01d40f5c7c70dd507760f5808503a2169c0e7831b09e604c2055c1e10155021627081dc80eb000437d858311f209a44e582a10f7e0a8c36180750082046c04280e7049a036c27241758f661bb2080c09d06aa010c02386fb0d8625dc0d386e90ad208240328101056a05d2117c8e7116108b60b58551044e054c1058285050e22c447f8948826700c41d7849d05920bdc37882f106aa027409988dd02c201fc03d82210c161cdc338837107e201b2077c00501dd00ee2b183ab07d2053401d41f98d9e227414c86c283ef0dc41ac83570e6104162838105118103fe07f81f8820b16ac08281f68457189c17641938a660d640c9806c845304b4160422382d619ea08ac11502e1075e437810b006605ca0cbc18107060bdc06e86cd036a065a0d6c9d500ee105c2d484fb124a120c21c85c08307060c2ab4185830a21b204fc5530ca21d0c0d6883b090e027c40e402989360ba40b5855306aa0dc4322864b0ca21d0c0d685f11076121c04f82ff0606115c22a833b00521cc2097c3fb0aea0d843cd4121858a1dfa07bc1d706be03da074c12f0242014206bc0d701d1087e1ae809f070d035e06b87d4843b22d42c5413782c2087c48a8136843314dc10e8386842f05342c7880501f100564738015044602540b185b0826b04540928134837706ec2c440258af60f540124211839a06dc1c941d58b56075415241dd8a0e23040e88130837b11e41928518827f20ac03740f7839a0e4a02ec2c1038606f402e80f7027d04c60f6851e8247048c0988050829705ac01880f900e2051c0a581dd03c620520f3c1b70aad074e0b5820901f21e0c111417d825a079c0fa413f83a6014209ec1cd0b5903b607682b902620a2a064c16d036e0bc2046c125027e03243ec84dd0afe132c0be8003027a02320fcc3db03f1057e0b484188007000c003815e841f047407741f1839607240f5406783e2019c0f5420782821482054c54f015101962a8806482af04540ab40a78a9e029a07cc49b01f1009e2a78026801f154c007402d876200b2101c54f045100fe2a5803e81430ec405041ff886e0f320fec43706a107e621b843483ef10dc21941f5888e1bca0f8c4450de507ae22186f283d3112c379412f825e1bca098c1310de5048609086f28247048c37941e787f21bca0f2c3f70de507661fa86f283af0ecc37941d5869e1bca0e8c42d0de5073e21386f2839b10a437941cb868a1bca0e4c4010de5071e20486f2838b101c37941c188161bca0ddc4030de506e61e486f2836f0ee437941b5877e1bca096c12d0de5069e0d389b9023905b61e286f2806705b4019855683170cec1f6844082e7062c0b941a192ee038a0abc10d024a055c23d819b8396245a0adc5fb0ce2163a086c115024a0682080c12b0b5502be1aa819b015d03d60c080128187030c05f810d102902c6058810101ea0af2051c24102b5006605180188367204437940a78ade0a0c28080a6805b00b440f41ad8ca21d0c4614005800a001c4db41ab831a06b40c741a9824a045423e41a58a1a0a5c2d740b381661bda0d0c8c70ded020e04186f683331f6c37b41978cba1bda09dc13b0ded065625386f683170f6437b417f90fa1bda0bec45f0ded05e624081ce82ef120449441758fa61bda0b9c9530ded05c63d386f682db1f0c37b415d92da1bda0adc90d0ded0126240804882b3210437b415790c21bda0a8c7ef0ded050e42b86f68283142c37b413f8a0a1bda09bc4930ded))) (q (q (ReplayFast.packedGroup 6 0x1b0c37a807d007900ae00286fb083a010c30b86f90cb6171c01b8054802700ac37c81750dda0f0437783bb0de20d540b680050df6107400986c100821b9c30b86530e6e224402a4041800a1bec00086ed11561baa015c1750dda0eec37883c10dde004c360816d000a1bec00086eb008622ac3734019893a0ebc16487370ce21ff400c4029806212741d782c911a60c1c31687370ce21ff40c94027806212741d782c907be0fc41f986c3025a07a419c83070c5a1cdc33887fd032622dc0364025806212741d782c90c56007418383df07e60ce4361812d03d1007624e83af0592191433780870033064c1b840138dda0f2c0ba401185920d541b883df07e201b433786770ca218c41c38307082e0ce40fa400d81f61b82003c5e70d850016006877b005e1b04002810301d10016006855b001a1dec01780130dea05d436086cf00621b1400286eb048e04bc37086eb00221bbc2c186890dd2018414f8018800b00340ba82f70d8a04643bd802f00261bd402286c1006208e4373821701ba1b8437881fb009a0094377889d014a1b0c0a280050af2001a009c00d0ef600bc360855b12b601cc367400d801a1f7c37a80130dd6007437680270df205542b8873f0d8225dc36780af024602cc46786e6804f003400986eb10de0074376802700521b0401586ef0ab21cfc1da86cf0de20374373853f057100ae013800d00261bac01586f10ab20ae43ea8517138900ae00986eb005600e63a886ce80570dac014801d070607fc376800d00261bac43782e90a9e1f7c37a82c90d820e7406e89090dce01dc4678417034a048a014c00d0fbe0074376886f0dea0e741e183bd03721bbc37883e905920d542a782e9030e0dc439f86450c961b3c3a185f1030a2202013c00d0fbe007437680130dd621bc37a8295051e1b9c3748569041200a436083bd01761bc403a80268053004c37582950dce0074376800d10de00a4377873f076a05bc367402980261bac14a86e7051e1ba410485690f56081414b826f001a1f7c00e86ed10de1bd401486f1036e1cfc0fc4029889e0d5408f401d801a01aa009c00d10de003400e86ed0026009e39f86ce803b0f042ff8046802700343ef86f50932013c37882ad073a0ba400e86c10022037437786e7036a02bc013811700620ba424c844f0026022200ec00d0fbe1bd40aa811b0027160c00e400d873a155401586eb009e1bc400686c1024e05541e583c31382032c063823f03721b3c37686ef02e61b9c1f48355093615440b582e90052098416182c9058a0b2c37486f5013e15f42fc866100260bec220841f0226105c36185ad04ce0a8c3df86e103da0104276885e802705ac24d87e1031e05140f0804b0dc1003601586eb009e1bc42aa839d016e03d40088013048e1bbc03981b50782075c08b86ed09360ba4018808b00a213ec013800d0182033c2ef40278062045c0138064801b1bac08b801301ea004437781d709360ba4018808b00a213ec4e4854f0072003420b80690a460ce4182862b0c5e1d0c33284830912062c22a815e80d307b415385ad004f15f4385400d80620ba424d8117004e06fc2e38603067225cc291800d03b60642028c51900d20ce41528705037d00e6018854f05d2126c08b8011010a115c0b284830d0a1a0c30186310cd2063402883030316052401c40858a9e23a404281690ed5022e4e4803105d2126c08b84f309da138418d86f50af6113c03280898112023c045889b02ca05a416688e8811f00c424d8149029e23a40428169027d02262a780c10bbe194440380ce810b025c2d9805080cb014c19f82a50d6606fa028c09b0b72077c06c404f876a0ef4023c6ef00221b02015c751048608e436786c10dce02cc02786f5008e00ac09581571172268a015c7510d9e090c36082390dce02cc0398047076a1bbc1f4804f0dea1fcc3768555073a05dc015805109d61374032899506361ba4217879080a30b0c0b585510dda00c437780510dd2082403381a10a7614f423d805f028a06f407c85a50bf20e6c3a0885480cf154424d820500d2148c27d833911a60c1c29982230c5501462be828f01e626e42d6850701c610bc4d9831a80571f6402886e90afa0a3c4dc85ad01c610bc102802b0635014624d820900ca11e423f844d0a76051407c88b30bf1011e11c86e704861b043a886cf0de2011c1e0808f03ad011e12186c104721b9c378809d0aa61d4436780b3009e1bd40398555073a1bbc0ff83e906aa011c36181a70dd215a4104805102d6089c30587370b9a0dc422682c308f20196276826280a30564095810d06120c2c290819b0351013e12186c100e608e43738181009e1bb41e083bb0dde1bc41aa809d0202011c29d85610afa15e42bd86c30dd20c6c104834300ca04ac0ca814302fe0cc419a81f3056e03bc0bd404f848615540c082f7009e04ac0eb817303fe022445c88c10b5e0c6c15a89ba809f090c360803100e608e437380dd042e1bc437083b503f61bbc052889d028a1b0c00285790af6001e4d3831a800b069c4bb811d01c6013c02080c5000e001406f40458d8201140da855502da06dc06480f50dde1bb437881730d9e004406e86eb04721b9a022c6c1008a1b3c00981030dd501160ba86c50d82011400886eb04721b9c10b805103f61b82028c2390dce05d417b86c10232) (ReplayFast.packedGroup 6 0x2c25c86cf0062000c37a844f092e001437d854900021bac20e80dd05d21b9c11c800d040620ec01f853706ba024c04d80090f5201bc37486850d06029c318802d060616f42e582cd058e18f42d8819f029204e2006c0170026001437d80010dd61b0400584b90d9e00c400186f50cb6180c00d81db03f6003200dc0050df600043758013002e1b0400584b90d9e037437380030dea195c303806f02c20a24374856f0472002401883b10ec61adc32d85c70182041c15f826f0f6d005e00584b90d9e001437d854900061bd400980010dd602ac3fb802f07861bc41ce81ef0ddd002e00186f5089e004c24b80050df6152400086eb00161b0405587f7005e034c378839d0dde107417482c906aa0334418865713aa0ce430386cf09060804427400b800a1bec00086eb11461b9c00980030dea125c00581e70de203743678241020608040da85350dde05844a0897c801702dc00286fb00021bac45186e700061bd42278013092e152417b800b0de201343a886ef0d9e227401886c3014a053437081fb01fa1be41f4801d00521d0c19c884f0ec1002e00286fb00021bac45186e700061bd42278013092e0bdc20e80dd013a25ec367810f09f6090410081610a4226ec03181fc8007001437d80010dd61d4400286fb00021bac00188eb0d81000e367877b0016001437d80010dd60384373854d095a004c17b80370de20ed437780030232006c00f86e9002e113429d85410a86008c01580930736105c07f80350bf21ac43d782570df209bc41b4035893600c43f0814b028a209c3704023895a1f6400286fb00021bac07086e702d6004c24d80310ef60e74005854d0c1e18442e185f10c0e1f9c3f080710ec204240a281db12de13ec27e88270a4226ec37083390636078c18383cf0241007e0b5849b0062153414082cf03a6183c0a285c3104e06ac370401b8d9e001437d80010dd60384373800302d6004c24d877b00620e742a684ad0586006c2b78281059e183c30685c30be21adc038830703b60ce4423852080370b0c001877b006e1bc41da86ef00261b3c018839d0016001437d80010dd6038437384ad05ee1ba400b845b08ee05e415583250df207f41f48066802f004c367800309361dec01b86f1076a1bbc00286fb00021bac070800b0dce12b423382f712b20124370805f099a22d437c856307d2161c35286af0e82180c0a5802a80071dec01b86f1076a1bbc00986cf0062001437d80010dd603841ce800b0dce12b417b812502762564173838f0dc2068c37c83e904c6158c374808d00721d04015809900061abc35586ad0b8e18bc32486690bce021c361801705860c041b88035003e0cfc0118913050a16f200bc0050df6000437581250fbe002c256801305ee06a408a84eb0636036c2c085470d1a006c00b80e7056e04a408e81fd040d007e1f480870e82158c01888cb06020dc405c833f067614cc21e8913050a165c43d819d1029000e00286fb0ef600dc37883b500260bdc0d186f90ac61bbc00583e900021bac256812512b21b8405b8587099a09ac0a8817100be1b0c001801f037a0cac19780910282083a01cc0310bf2191435280870b0e133426984d9035e06c40b881890586058c0fb4037800a1bec00086eb01c202dc367877b00161b9c00982f70706037417881ff01062234374400b8ef6001437d80010dd603843738013037206dc0da86c10de21bbc0cb809d0d9e028c20a865b006e184c3e686e88013024c0b0816502d208cc11a821504260a440048053001623a2015c0050df6000437580390056004c1d786e9000a1bec02185e1008e00840a686e10d36012e37c83e90031011e00286fb002600ac02185e30cca17942f885c30bc21a9c2ef8743006206041d7836b04360bdc37a84ad008e0cfc025849b02760b9c18082c302e2057426686f90ac60fa42c3404b8302086c17b802d05ce04ec0a9816b0eb601c42cb8056808f1bd400286fb002600ac02185e10e6e177c35886e9075e012c02382cb010e26d41ef85f50df1011e00286fb0dd200ac00980430bbe1ac437a804b0bc21cdc2f183af009e011c1ac881b0df215dc10e404f8a9a08941108913002a0834105816701e2224445385b30bda0352025c54d00fe01ec02382250442054c29881610e7604d42108934808f153414388b10e76250a021c031075e153405080bf021201fc03d873b044208bc113402b8dd200ac3788013075e001437d80010dd606dc0d9855704821254367803100861b0c03e80bf0bc201143bd86f4808b19c439b8013075e0b243fe88a106ea05340c980810df1010e00980050df60004375802b0de206cc12086cf036e010437c877b0dea009c01ec01300620ebc00286fb003200a42f080c10d8a0164116402b80260ebc1b580050df6153410d82f700021bac1c1835505e200ac01b8387082a105c051813b0d9e1bd401882c911ba01f4361803d0df201060e085f4807b001437d80010dd60dac00982f707060bc4051821b02761b3c0188355075e1bd416488dd00fa1b0c096807b00fe12742a680110c96042c2f88199060e0ce40fa817d038e0c6a01bc0050df60004375802b00260ebc2a6821b0cb6194c2e38737006e1be405686c3025a00f43678031032e02fc37a807f00f61274008403d8482034201bc013055617d40f281c109c6)) (q (ReplayFast.packedGroup 5 0x1bac00380a30d9e21bc12186c10062042c45186e70d8a0e741c1809d06aa237403e86c3001615bc1048281023e113409980fd0df1002e00386c5000a1bec00086eb10de090c00982f700120dac1c181ff0d82000c37a80a30d9e00c408588a30dce02741ce82c906aa237403e86c3025a01ec03f854d093a1ba401580410c161be439b80108013004c00286fb00021bac00380a30d9e21bc12186c10062042c45186e70a9a1b141ce80030dea1bbc0da8033076a0664378841d013a002400580bf018201e408381110d861184007888d04de1ba406b82bc8017053424e85df0bc2179432886710b86087c1c381470a660d6c268897f08e5002600286fb00021bac003810b11461b9c43782430d821b141da86f1013a06d420e801301461b3c018854d073a1b8400480c10bbe1d0432886b10f9a248437482190d36089c37c813709f61662004c6e1000e1b141da86f1036a001437d80010dd621bc12186c10216228c373810711c609bc00740078006004c17b80050df60004375800b09721b3c00b86c1000e002437781b511e61b9c026816e8013002c25c86cf00061bd4006814d0011003600980030dea0b2400b86c1075e001c00584b90d9e00c42278497000a1bec00086eb11360ba437881b711e602943734009800a1bec00086eb0dc207ec00b86c100260ebc003800b09721b3c00186f50292053c004807d001a06cc07686f10dd203742b780a90dcd003600b86c100fa000c37a8013075e002c25c86cf00620bdc08c80050df6000437582390aaa1b9c06e86f1001a02fc06180930a020e5c07583530a5d003600380170d82002c25c86cf0026000c37a8497000a1bec2ef85e10e820b3c0224009800a1bec00086eb0dc207ec00186f5000e004c00584b90d9e005c3608031092e1524361812d01ca03f411482bd0dce1be42aa826f02d6009401387410e8600a400c803d0e4e00542fd80990a02063c02d85ca800f004c00584b90d9e005c360803100061bd42278497000a1bec2a482f700021bac00486f1000e08e42aa86e7009a1bbc44e80a50d8605240a780fd0df20fa400e80290e821d0c19f803d0ec2140440a400780121bc400b86c1001612e436780030dea004c00286fb00021bac3c086ef001a19f42f0801f0dc2006c27d80eb0dce0394003401f802e1b0400584b90d9e000c37a8013000a1bec01d814d020a1be200dc01300061bd424b80090de21e0437782c9001612e436780170d8200c41d880050df60004375800d0c5a0c1c19c81fb0a3e133427888030df219cc2b184a8801b0ec43388021100605140a684cd0dc207ec02e82b88013005c36080130762) (ReplayFast.packedGroup 3 0x50df60004375801300061bd400386c50216028c437839d11461b3c12186e70d8200c4004800b0de206dc44e86c3001a026404a8011001e0b242a6849d0c1618b405a827f10da260405e4011800a1bec00086eb000e028c367800910de004c00186f504861b04362800b0de206dc44e86c300620e7407e86f907d200ec00c826d0c5a1854115886c801b001437d80010dd6001c05186cf001221bc00980030dea090c36086c500161bc40db889d0d86042c45186e7073a0034015860b001f03f4025400d80621f34350860b0c1e01fc03d80210be205241b9886c8017004c00186f500120b2400286fb0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570484 : (runProg 6 (evenMask 217) (s1570484,get4 s1570484 0) p1570484).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h64 h90 h120 h122 h123 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1570484 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u120 Z1226 120),Z2366,Z3514⟩,⟨(R Z461 u26 26),Z1566,Z2594,Z3789⟩,⟨(R u71 Z748 71),Z1840,Z2824,Z4042⟩,⟨Z970,(R Z2169 u122 122),(R u121 Z3150 121),Z970⟩⟩,⟨⟨Z87,(R Z1362 u28 28),Z2392,Z3619⟩,⟨Z512,Z1594,(R u124 Z2675 124),Z3866⟩,⟨Z791,(R u37 Z1907 37),(R (R u120 Z2910 120) u128 128),Z4146⟩,⟨Z1051,Z2225,(R Z3236 u64 64),Z1051⟩⟩,⟨⟨Z287,(R u124 Z1438 124),(R Z2461 u64 64),Z3690⟩,⟨(R Z571 u28 28),(R (R Z1658 u94 94) u128 128),Z2722,(R (R Z3942 u26 26) u90 90)⟩,⟨(R u65 Z849 65),(R (R Z2034 u39 39) u56 56),(R u121 Z2942 121),(R u65 Z849 65)⟩,⟨(R Z1127 u94 94),(R u124 Z2263 124),Z3333,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u30 Z1504 30),(R u121 Z2529 121),Z3758⟩,⟨Z652,(R Z1761 u97 97),(R u120 Z2783 120),(R (R Z3999 u26 26) u90 90)⟩,⟨Z917,(R u121 Z2096 121),Z3105,Z917⟩,⟨Z1193,Z2330,Z3433,Z1193⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1248 57),Z2370,Z3572⟩,⟨Z477,Z1580,Z2619,Z3816⟩,⟨Z765,Z1846,(R u120 Z2837 120),Z4049⟩,⟨(R Z991 u28 28),Z2194,(R (R Z3205 u122 122) u128 128),(R Z991 u28 28)⟩⟩,⟨⟨Z157,(R Z1366 u28 28),Z2414,Z3651⟩,⟨Z526,Z1600,(R u124 Z2681 124),Z3875⟩,⟨Z798,(R u101 Z1934 101),(R u57 Z2921 57),Z798⟩,⟨(R Z1075 u69 69),Z2232,(R (R Z3258 u123 123) u128 128),(R Z1075 u69 69)⟩⟩,⟨⟨Z293,Z1447,(R Z2486 u128 128),Z3710⟩,⟨Z589,Z1726,(R u101 Z2742 101),Z3971⟩,⟨Z868,(R u120 Z2053 120),(R u57 Z3010 57),Z868⟩,⟨(R u7 Z1139 7),(R u124 Z2268 124),Z3382,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z370 71),(R u30 Z1516 30),Z2548,Z3762⟩,⟨(R Z701 u94 94),Z1773,(R u120 Z2790 120),(R (R Z4018 u26 26) u90 90)⟩,⟨Z924,(R u121 Z2109 121),(R u57 Z3112 57),Z924⟩,⟨Z1209,Z2341,Z3439,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1274 121),Z2374,Z3578⟩,⟨(R Z490 u90 90),Z1584,(R Z2644 u123 123),Z3830⟩,⟨Z771,Z1869,(R Z2858 u103 103),Z4107⟩,⟨(R Z996 u28 28),Z2201,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z996 u28 28)⟩⟩,⟨⟨Z161,(R Z1390 u123 123),Z2427,Z3656⟩,⟨(R Z540 u67 67),(R u30 Z1609 30),(R u124 Z2687 124),Z3880⟩,⟨Z804,(R u101 Z1939 101),(R u57 Z2925 57),Z804⟩,⟨(R u30 Z1094 30),Z2241,Z3319,(R u30 Z1094 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1490,(R u57 Z2493 57),Z3716⟩,⟨Z598,(R Z1737 u33 33),Z2760,Z3982⟩,⟨(R Z885 u26 26),(R Z2059 u103 103),(R u57 Z3014 57),(R Z885 u26 26)⟩,⟨(R u71 Z1167 71),Z2299,Z3388,(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1554,(R Z2563 u58 58),Z3776⟩,⟨Z728,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2794 120),(R (R Z4026 u26 26) u90 90)⟩,⟨Z950,(R Z2138 u58 58),(R u121 Z3132 121),Z950⟩,⟨(R u120 Z1215 120),Z2346,Z3486,(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2383,Z3614⟩,⟨Z499,Z1589,Z2651,Z3840⟩,⟨Z778,(R u101 Z1901 101),(R (R u120 Z2906 120) u128 128),Z4138⟩,⟨Z1019,(R Z2221 u123 123),(R Z3232 u64 64),Z1019⟩⟩,⟨⟨Z186,(R u124 Z1427 124),Z2437,Z3665⟩,⟨Z547,(R (R Z1654 u94 94) u128 128),(R u124 (R u120 Z2691 120) 124),Z3884⟩,⟨Z833,Z2011,(R (R u57 Z2929 57) u58 58),Z833⟩,⟨Z1121,(R u124 Z2255 124),Z3325,Z1121⟩⟩,⟨⟨(R u7 Z343 7),(R Z1497 u94 94),(R u121 Z2516 121),Z3722⟩,⟨Z631,Z1756,Z2773,Z3991⟩,⟨Z903,(R u57 Z2074 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z903⟩,⟨(R u71 Z1175 71),(R u101 Z2311 101),Z3424,(R u71 Z1175 71)⟩⟩,⟨⟨Z440,Z1560,(R Z2588 u122 122),Z3783⟩,⟨(R u71 Z740 71),Z1819,Z2799,(R (R Z4032 u26 26) u90 90)⟩,⟨Z961,Z2145,(R u121 Z3142 121),Z961⟩,⟨Z1222,Z2359,Z3508,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1227 120),Z2367,Z3515⟩,⟨(R Z465 u26 26),Z1568,Z2615,Z3791⟩,⟨(R u71 Z749 71),Z1842,(R (R Z2829 u39 39) u56 56),Z4043⟩,⟨Z971,Z2170,Z3158,Z971⟩⟩,⟨⟨Z141,(R Z1363 u28 28),Z2394,Z3620⟩,⟨(R Z515 u3 3),Z1595,Z2677,Z3868⟩,⟨Z794,(R u37 Z1908 37),(R (R u120 Z2911 120) u128 128),Z4148⟩,⟨Z1054,Z2227,Z3237,Z1054⟩⟩,⟨⟨Z288,(R u124 Z1439 124),(R Z2482 u128 128),Z3696⟩,⟨(R Z572 u28 28),Z1712,(R u101 Z2729 101),(R (R Z3962 u26 26) u90 90)⟩,⟨Z859,(R u120 Z2049 120),(R u121 Z2943 121),Z859⟩,⟨(R Z1128 u94 94),(R u124 Z2265 124),Z3335,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z367 71),(R u30 Z1509 30),(R u121 Z2532 121),Z3759⟩,⟨Z679,(R Z1762 u97 97),Z2784,Z4001⟩,⟨Z919,(R u121 Z2100 121),(R u57 Z3106 57),Z919⟩,⟨Z1194,Z2332,Z3434,Z1194⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1250 57),Z2371,Z3574⟩,⟨Z479,Z1581,Z2630,Z3820⟩,⟨Z768,Z1849,(R u120 Z2839 120),Z4050⟩,⟨(R Z992 u28 28),Z2195,(R (R (R Z3206 u94 94) u122 122) u128 128),(R Z992 u28 28)⟩⟩,⟨⟨Z158,Z1372,Z2415,Z3652⟩,⟨Z529,Z1604,(R u124 Z2682 124),Z3876⟩,⟨Z799,(R u101 Z1936 101),(R u57 Z2922 57),Z799⟩,⟨Z1076,Z2234,(R (R Z3259 u123 123) u128 128),Z1076⟩⟩,⟨⟨(R u7 Z305 7),Z1484,(R Z2487 u128 128),Z3712⟩,⟨Z591,Z1727,Z2748,Z3972⟩,⟨Z876,(R u120 Z2054 120),(R u57 Z3011 57),Z876⟩,⟨(R u71 Z1161 71),(R u124 Z2269 124),Z3384,(R u71 Z1161 71)⟩⟩,⟨⟨Z386,(R u30 Z1520 30),Z2554,Z3763⟩,⟨(R Z702 u94 94),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2791 120),(R (R Z4019 u26 26) u90 90)⟩,⟨Z926,Z2117,(R u57 Z3116 57),Z926⟩,⟨Z1210,Z2342,Z3443,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1276 121),Z2375,Z3579⟩,⟨Z493,Z1585,(R Z2645 u123 123),Z3833⟩,⟨Z774,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2886 120),Z4112⟩,⟨Z998,(R Z2217 u123 123),Z3211,Z998⟩⟩,⟨⟨Z179,(R Z1391 u123 123),(R Z2430 u103 103),Z3658⟩,⟨(R Z544 u67 67),(R (R Z1631 u28 28) u64 64),(R u124 Z2688 124),Z3881⟩,⟨Z809,(R u101 Z1940 101),(R u57 Z2926 57),Z809⟩,⟨Z1103,Z2250,Z3321,Z1103⟩⟩,⟨⟨Z334,(R Z1494 u94 94),(R u57 Z2497 57),Z3718⟩,⟨(R Z620 u5 5),Z1752,Z2762,Z3984⟩,⟨Z891,Z2064,(R u57 Z3015 57),Z891⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),Z3390,(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1557,(R Z2565 u58 58),Z3778⟩,⟨(R u71 Z733 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2795 120),(R (R Z4027 u26 26) u90 90)⟩,⟨Z952,(R Z2140 u58 58),(R u121 Z3136 121),Z952⟩,⟨(R u120 Z1217 120),Z2348,Z3495,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1341,Z2385,Z3615⟩,⟨Z500,Z1590,Z2657,Z3841⟩,⟨Z785,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u120 Z2907 120) u128 128),Z4140⟩,⟨Z1021,(R Z2222 u123 123),(R Z3233 u64 64),Z1021⟩⟩,⟨⟨(R Z188 u67 67),Z1428,(R Z2456 u64 64),Z3668⟩,⟨Z548,(R (R Z1655 u94 94) u128 128),(R u120 Z2692 120),Z3885⟩,⟨(R u65 Z840 65),Z2022,(R u121 Z2939 121),(R u65 Z840 65)⟩,⟨(R Z1123 u94 94),(R u124 Z2257 124),Z3327,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1498 u94 94),(R u121 Z2519 121),Z3724⟩,⟨Z635,Z1757,(R Z2776 u56 56),Z3992⟩,⟨Z906,(R u57 Z2076 57),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z906⟩,⟨Z1182,(R u101 Z2317 101),Z3427,Z1182⟩⟩,⟨⟨Z444,Z1562,(R Z2589 u122 122),Z3784⟩,⟨(R u71 Z742 71),Z1831,Z2806,(R (R Z4033 u26 26) u90 90)⟩,⟨(R Z964 u67 67),(R Z2164 u122 122),(R u121 Z3143 121),(R Z964 u67 67)⟩,⟨(R u120 Z1223 120),Z2361,Z3509,(R u120 Z1223 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1228 120),Z2368,Z3550⟩,⟨Z467,Z1571,Z2616,Z3792⟩,⟨(R u71 Z751 71),Z1843,(R u120 Z2833 120),Z4045⟩,⟨Z973,Z2191,(R u30 Z3178 30),Z973⟩⟩,⟨⟨Z155,(R Z1364 u28 28),Z2409,Z3635⟩,⟨(R Z519 u3 3),Z1597,(R u124 (R u120 Z2678 120) 124),Z3873⟩,⟨Z795,(R u101 Z1932 101),(R u57 Z2919 57),Z4161⟩,⟨Z1058,Z2228,Z3251,Z1058⟩⟩,⟨⟨Z289,(R u124 Z1440 124),(R Z2484 u128 128),Z3707⟩,⟨Z575,Z1723,(R u101 Z2732 101),Z3963⟩,⟨Z864,(R u120 Z2051 120),(R u121 Z2944 121),Z864⟩,⟨Z1129,(R u124 Z2266 124),Z3337,Z1129⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1514 30),(R Z2537 u97 97),Z3760⟩,⟨Z682,(R Z1763 u97 97),Z2786,Z4008⟩,⟨Z921,(R u121 Z2102 121),(R u57 Z3110 57),Z921⟩,⟨Z1199,Z2335,Z3436,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1251 57),Z2372,Z3575⟩,⟨Z481,Z1582,(R Z2641 u123 123),Z3823⟩,⟨Z769,Z1865,(R u120 Z2841 120),Z4105⟩,⟨(R Z994 u28 28),Z2197,(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z994 u28 28)⟩⟩,⟨⟨Z159,Z1373,Z2418,Z3653⟩,⟨Z535,Z1606,(R u124 (R u120 Z2684 120) 124),Z3878⟩,⟨Z800,(R u101 Z1937 101),(R u57 Z2923 57),Z800⟩,⟨(R u30 Z1087 30),Z2236,(R (R Z3260 u123 123) u128 128),(R u30 Z1087 30)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1487,Z2488,Z3713⟩,⟨Z594,Z1728,Z2753,Z3978⟩,⟨Z877,(R u120 Z2056 120),(R u57 Z3012 57),Z877⟩,⟨(R u71 Z1163 71),Z2271,Z3385,(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z389 1),(R u30 (R Z1521 u26 26) 30),Z2560,Z3764⟩,⟨(R Z703 u94 94),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u120 Z2792 120),(R (R Z4022 u26 26) u90 90)⟩,⟨(R Z943 u3 3),Z2126,(R u57 Z3117 57),(R Z943 u3 3)⟩,⟨(R u120 Z1212 120),Z2343,Z3445,(R u120 Z1212 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1277 121),Z2376,Z3601⟩,⟨Z496,Z1586,Z2647,Z3835⟩,⟨Z776,(R u101 Z1891 101),(R u120 Z2891 120),Z4132⟩,⟨Z1010,(R Z2219 u123 123),Z3225,Z1010⟩⟩,⟨⟨Z182,(R Z1392 u123 123),(R Z2432 u103 103),Z3660⟩,⟨(R Z545 u67 67),Z1637,Z2689,Z3882⟩,⟨(R u1 Z814 1),(R u101 Z1941 101),(R u57 Z2927 57),(R u1 Z814 1)⟩,⟨Z1106,(R u124 Z2252 124),Z3322,Z1106⟩⟩,⟨⟨(R u7 Z340 7),(R Z1495 u94 94),(R u57 Z2499 57),Z3719⟩,⟨(R Z624 u5 5),Z1754,Z2770,Z3987⟩,⟨Z897,(R u57 Z2067 57),(R u124 Z3098 124),Z897⟩,⟨(R u71 Z1172 71),(R u101 Z2307 101),Z3415,(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1558,(R Z2566 u58 58),Z3780⟩,⟨(R u71 Z736 71),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2796,(R (R Z4028 u26 26) u90 90)⟩,⟨Z956,(R Z2141 u58 58),(R u121 Z3137 121),Z956⟩,⟨Z1220,Z2356,Z3501,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1353,Z2388,Z3616⟩,⟨Z503,Z1591,Z2663,Z3854⟩,⟨Z787,Z1905,(R u120 Z2908 120),Z4142⟩,⟨Z1030,Z2223,(R Z3234 u64 64),Z1030⟩⟩,⟨⟨(R Z191 u67 67),(R u124 Z1429 124),(R Z2458 u64 64),Z3670⟩,⟨(R Z569 u28 28),(R (R Z1656 u94 94) u128 128),(R u124 Z2693 124),Z3886⟩,⟨(R u65 Z843 65),Z2026,(R u121 Z2940 121),(R u65 Z843 65)⟩,⟨(R Z1124 u94 94),(R u124 Z2259 124),Z3328,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z362 71),(R u30 Z1502 30),(R u121 Z2523 121),Z3733⟩,⟨(R Z647 u69 69),(R Z1759 u97 97),(R u120 Z2780 120),Z3994⟩,⟨Z909,(R u57 Z2080 57),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z909⟩,⟨Z1183,Z2325,Z3430,Z1183⟩⟩,⟨⟨Z453,Z1563,(R Z2591 u122 122),Z3786⟩,⟨(R u71 Z745 71),Z1833,Z2817,Z4038⟩,⟨(R Z966 u67 67),(R Z2166 u122 122),(R u121 Z3144 121),(R Z966 u67 67)⟩,⟨(R u120 Z1224 120),Z2362,Z3510,(R u120 Z1224 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1235,Z2369,Z3559⟩,⟨Z473,Z1572,Z2618,Z3801⟩,⟨Z758,Z1844,(R u120 Z2834 120),Z4048⟩,⟨Z974,Z2193,(R (R Z3179 u58 58) u64 64),Z974⟩⟩,⟨⟨Z156,(R Z1365 u28 28),Z2411,Z3645⟩,⟨Z523,Z1598,(R u120 Z2679 120),Z3874⟩,⟨Z797,(R u101 Z1933 101),(R u57 Z2920 57),Z797⟩,⟨(R Z1072 u69 69),Z2230,Z3257,(R Z1072 u69 69)⟩⟩,⟨⟨Z290,(R Z1441 u90 90),(R Z2485 u128 128),Z3708⟩,⟨Z588,Z1724,(R u101 Z2736 101),Z3968⟩,⟨Z865,Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123),Z865⟩,⟨(R u7 Z1135 7),Z2267,Z3339,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u30 Z1515 30),Z2541,Z3761⟩,⟨(R Z699 u94 94),Z1765,Z2788,(R (R Z4017 u26 26) u90 90)⟩,⟨Z922,(R u121 Z2106 121),(R u57 Z3111 57),Z922⟩,⟨(R Z1205 u56 56),Z2340,Z3437,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1256 u26 26),Z2373,Z3577⟩,⟨Z484,Z1583,(R Z2642 u123 123),Z3824⟩,⟨Z770,Z1867,Z2850,Z4106⟩,⟨(R Z995 u28 28),Z2198,(R (R Z3209 u94 94) u122 122),(R Z995 u28 28)⟩⟩,⟨⟨Z160,(R Z1389 u123 123),Z2420,Z3654⟩,⟨Z538,(R u30 Z1608 30),(R u120 Z2686 120),Z3879⟩,⟨Z802,(R u101 Z1938 101),(R u57 Z2924 57),Z802⟩,⟨(R u30 Z1091 30),Z2238,(R (R Z3262 u123 123) u128 128),(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z320 71),Z1489,(R u57 Z2490 57),Z3715⟩,⟨Z596,Z1732,Z2758,(R (R Z3981 u26 26) u90 90)⟩,⟨Z880,(R u120 Z2057 120),(R u57 Z3013 57),Z880⟩,⟨(R u71 Z1165 71),Z2276,Z3386,(R u71 Z1165 71)⟩⟩,⟨⟨(R u1 Z401 1),Z1553,(R Z2562 u58 58),Z3775⟩,⟨(R Z704 u94 94),Z1799,(R u120 Z2793 120),(R (R Z4025 u26 26) u90 90)⟩,⟨Z948,Z2135,(R u57 Z3118 57),Z948⟩,⟨Z1213,Z2345,Z3463,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1279 121),Z2382,Z3613⟩,⟨Z497,Z1588,Z2650,Z3839⟩,⟨Z777,(R u101 Z1892 101),(R u120 Z2892 120),Z4135⟩,⟨Z1018,(R Z2220 u123 123),Z3231,Z1018⟩⟩,⟨⟨Z185,(R Z1393 u123 123),Z2435,Z3663⟩,⟨Z546,Z1649,(R u124 (R u120 Z2690 120) 124),Z3883⟩,⟨(R u1 Z827 1),Z1957,(R u57 Z2928 57),(R u1 Z827 1)⟩,⟨Z1109,Z2253,Z3323,Z1109⟩⟩,⟨⟨(R u7 Z342 7),(R Z1496 u94 94),(R u57 Z2503 57),Z3721⟩,⟨Z628,Z1755,Z2771,Z3990⟩,⟨Z902,(R u57 Z2070 57),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z902⟩,⟨(R u71 Z1174 71),(R u101 Z2310 101),Z3417,(R u71 Z1174 71)⟩⟩,⟨⟨Z436,Z1559,Z2573,Z3782⟩,⟨(R u71 Z739 71),Z1818,Z2798,(R (R Z4029 u26 26) u90 90)⟩,⟨Z958,(R Z2143 u58 58),(R u121 Z3138 121),Z958⟩,⟨(R u120 Z1221 120),Z2358,Z3505,(R u120 Z1221 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1358,Z2389,Z3618⟩,⟨Z509,Z1592,(R u120 Z2674 120),Z3861⟩,⟨Z788,(R u37 Z1906 37),(R (R u120 Z2909 120) u128 128),Z4145⟩,⟨Z1041,Z2224,(R Z3235 u64 64),Z1041⟩⟩,⟨⟨Z285,(R u124 Z1430 124),(R Z2460 u64 64),Z3689⟩,⟨(R Z570 u28 28),(R Z1657 u128 128),(R u37 Z2703 37),Z3940⟩,⟨(R u65 Z847 65),Z2029,(R u121 Z2941 121),(R u65 Z847 65)⟩,⟨(R Z1126 u94 94),(R u124 Z2261 124),Z3331,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),(R u30 Z1503 30),(R u121 Z2525 121),Z3756⟩,⟨(R Z651 u69 69),(R Z1760 u97 97),(R u120 Z2781 120),Z3997⟩,⟨(R Z911 u90 90),(R u121 Z2093 121),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z911 u90 90)⟩,⟨Z1187,Z2329,Z3432,Z1187⟩⟩,⟨⟨Z455,Z1564,(R Z2593 u122 122),Z3787⟩,⟨(R u71 Z746 71),Z1839,Z2821,Z4041⟩,⟨(R Z969 u67 67),(R Z2167 u122 122),(R u121 Z3149 121),(R Z969 u67 67)⟩,⟨Z1225,Z2365,Z3512,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570484 ok1570484)
