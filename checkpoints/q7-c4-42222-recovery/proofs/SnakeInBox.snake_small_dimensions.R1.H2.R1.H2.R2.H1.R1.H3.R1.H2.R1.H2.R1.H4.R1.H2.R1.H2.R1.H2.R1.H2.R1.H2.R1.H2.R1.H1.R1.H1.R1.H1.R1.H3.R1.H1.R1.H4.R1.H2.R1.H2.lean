import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156577386536) (lf 155653) (lf 155653)) (lf 55528357404707) (lf 7896134315035445444742) (lf 7584194667)) (node (node (lf 918828891648401540) (lf 13422362691) (lf 918828891648401540) (lf 918828891648401540)) (lf 58827831861283) (lf 62128917192777) (lf 8255283293)) (node (node (lf 83418980732527781374738436) (lf 15435956326) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766697) (lf 136903762043081) (lf 3326269)) (node (lf 990879889489084564) (lf 368669) (lf 1859683) (lf 1105999))) (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 99517145063587) (lf 8560262142083443769540) (lf 15906472108)) (node (node (lf 1695903) (lf 16643981379) (lf 1695903) (lf 1695903)) (lf 130303739125925) (lf 6107619411) (lf 3260675)) (node (lf 2080579607) (lf 12550824099) (lf 120960977617050) (lf 3260747)) (node (lf 10671579287) (lf 1144019871287591070) (lf 59380406698052) (lf 2080903))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412490009117514285188) (lf 1794243) (lf 508967238280806448)) (node (node (lf 14027202705) (lf 14362992726) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 50583239802948) (lf 3326223)) (node (lf 1269787) (lf 64875347099670) (lf 123709890977949) (lf 3318163)) (node (lf 87045020344130017658339344) (lf 1728707) (lf 531485236082262086) (lf 917528))) (node (node (node (lf 40134926016521) (lf 12483166266) (lf 40134926016521) (lf 40134926016521)) (lf 783718705347707014) (lf 15906611405) (lf 1859763)) (node (node (lf 14161240211) (lf 126458065109076) (lf 14161240211) (lf 14161240211)) (lf 62126769446959) (lf 1761367) (lf 3227941)) (node (lf 6241361947) (lf 104466155454618) (lf 12913148743045081579550) (lf 10469212167)) (node (lf 3422904355) (lf 117111478853765) (lf 128108608430249) (lf 125354795368476)))) (node (node (node (node (lf 9518817198302440767492) (lf 136350717116456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 44535120453701) (lf 7584194661)) (node (node (lf 647185) (lf 1695939) (lf 647185) (lf 647185)) (lf 102816082665643) (lf 101553310987325458780586000) (lf 8188166236)) (node (node (lf 117108525670547) (lf 17047683192) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 136904298930377) (lf 3309887)) (node (lf 1302559) (lf 4362592303) (lf 7181492323) (lf 14362001415))) (node (node (node (lf 2483200005) (lf 136350985551916) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 3288473609) (lf 13422420040) (lf 3288473609) (lf 3288473609)) (lf 792728653582860428) (lf 14430150867) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 3557072917) (lf 6241869909) (lf 3211601)) (node (lf 1318945) (lf 35738289045536) (lf 130307497681093) (lf 12080021528))) (node (node (node (lf 319495) (lf 17047126068) (lf 319495) (lf 319495)) (lf 1368103) (lf 6241787981) (lf 1007735)) (node (node (lf 1812111379) (lf 15302516836) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 50583239688212) (lf 3211543)) (node (lf 10404368998033204142098) (lf 16711688361) (lf 123709890863261) (lf 3309933)) (node (lf 123705863954589) (lf 55530505183301) (lf 128108608643271) (lf 94568469331996))) (node (node (node (lf 92918464454789) (lf 13087801408) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 1695823) (lf 8121147479)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446957) (lf 531472590289027094) (lf 3227943)) (node (lf 3394345040695296950284) (lf 4362559517) (lf 53332689952801) (lf 11543085063)) (node (lf 11476967587) (lf 125907840311429) (lf 136904835670185) (lf 17046929436)))) (node (node (node (node (lf 1597573) (lf 105564659515436) (lf 1597573) (lf 1597573)) (lf 55528894341157) (lf 43985364631620) (lf 7584194605)) (node (node (lf 647215) (lf 14362894422) (lf 647215) (lf 647215)) (lf 1417261) (lf 123709085524113) (lf 17114710206)) (node (lf 117110136348821) (lf 483379) (lf 1117015867454554312) (lf 3227973)) (node (lf 6375612447) (lf 11732417495893935505438) (lf 15504023779) (lf 15301640199))) (node (node (node (lf 10000343173) (lf 12080144436) (lf 10000343173) (lf 10000343173)) (lf 99517145063557) (lf 876623) (lf 140203773452463)) (node (node (lf 5436219409) (lf 123158724870216) (lf 5436219409) (lf 5436219409)) (lf 1062946280693858444) (lf 14430134419) (lf 3293449)) (node (lf 117658348609670) (lf 12148056213) (lf 53332555767837) (lf 3227987)) (node (lf 18143888220177) (lf 106115624206496) (lf 1062977070778040484) (lf 1597464))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 6912548903) (lf 7315628109) (lf 1007715)) (node (node (lf 5570224147) (lf 1695856) (lf 5570224147) (lf 5570224147)) (lf 16040452267) (lf 121510599237781) (lf 3277083)) (node (lf 102814874558611) (lf 16644473000) (lf 1008927827197264028) (lf 3285391)) (node (lf 123708011454621) (lf 55531042086981) (lf 1044962122311188646) (lf 10469531676))) (node (node (node (lf 900812293645844612) (lf 116561118134336) (lf 900812293645844612) (lf 900812293645844612)) (lf 26391030841352) (lf 909391) (lf 974935)) (node (node (lf 15944596496389) (lf 17047404630) (lf 15944596496389) (lf 15944596496389)) (lf 62125695639569) (lf 972895731106496662) (lf 3326251)) (node (lf 86322065875085) (lf 483381) (lf 53332622835744) (lf 12482723847)) (node (lf 12013854883) (lf 8412670170696942895236) (lf 7449976939) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 11543371820) (lf 1597587) (lf 1597587)) (lf 88255274414894044227608610) (lf 110514274869385) (lf 110016382146554406048989228)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 97318390292645) (lf 1728595) (lf 3195139)) (node (lf 1237015) (lf 3959840787) (lf 4501428942933745877018) (lf 3342663)) (node (lf 6375858207) (lf 140200686117039) (lf 1876069) (lf 1106032))) (node (node (node (lf 13221601413) (lf 13893009460) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 1695949) (lf 62129856716849)) (node (node (lf 11879456905) (lf 17047289928) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 51132995625029) (lf 3211535)) (node (lf 17593863946260) (lf 34088216215574) (lf 6241820701) (lf 3162463)) (node (lf 35736342700049) (lf 680003) (lf 1062977070777794724) (lf 14227767320))) (node (node (node (lf 40133852209157) (lf 117660227125306) (lf 40133852209157) (lf 40133852209157)) (lf 88859811084653856798556166) (lf 14027432077) (lf 811059)) (node (node (lf 12013707411) (lf 2080975) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715651750) (lf 990910679573217428) (lf 3244321)) (node (lf 120409073868947) (lf 4501284809600976371738) (lf 53332690034719) (lf 3187075)) (node (lf 2617548835) (lf 97926681115943859833552900) (lf 128108608659657) (lf 13892812828))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 15637815465) (lf 1712209) (lf 1007723)) (node (node (lf 46730922074117) (lf 17047486560) (lf 46730922074117) (lf 46730922074117)) (lf 91882494649641645491191824) (lf 119311441764553) (lf 3195197)) (node (lf 121506840682645) (lf 532525) (lf 123709823844512) (lf 1597447)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 7181459499) (lf 11274936360))))) (node (node (node (node (node (lf 286725) (lf 125355600674856) (lf 286725) (lf 286725)) (lf 55528894275619) (lf 8486430125394151096454) (lf 7315742821)) (node (node (lf 139271) (lf 13423370312) (lf 139271) (lf 139271)) (lf 10994736874783114616866) (lf 53331750363153) (lf 1007725)) (node (node (lf 83418980840616371454885892) (lf 17047535718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318390276241) (lf 123709622493385) (lf 3211583)) (node (lf 990879889489084556) (lf 11658630516849915559964) (lf 6913040483) (lf 1695879))) (node (node (node (lf 2483101701) (lf 125355869110316) (lf 2483101701) (lf 2483101701)) (lf 125905424130211) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 927837191354318982) (lf 16644595832) (lf 927837191354318982) (lf 927837191354318982)) (lf 130303739125901) (lf 5839151123) (lf 3285391)) (node (lf 5838675991) (lf 12550824083) (lf 1810525) (lf 3293515)) (node (lf 12819095707) (lf 1581121) (lf 59380406698020) (lf 10469212184))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 8412526037914533249156) (lf 119860593524930) (lf 508967238280806448)) (node (node (lf 7674638256168252833928) (lf 15033172047) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 50583239802900) (lf 3178773)) (node (lf 50031738740763) (lf 12953493673) (lf 121510733455517) (lf 3342687)) (node (lf 87046200935750735069642768) (lf 1859779) (lf 531485236082262054) (lf 16643981336))) (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (lf 1035923583082487942) (lf 14832738445) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 14227996756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605737) (lf 52232641372183) (lf 3309861)) (node (lf 2214830101) (lf 104466155389082) (lf 1843297) (lf 10470088732)) (node (lf 6644129827) (lf 125907571875973) (lf 136904835899593) (lf 126454307012636)))) (node (node (node (node (lf 1106053) (lf 17047027752) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 40136939708425) (lf 62129722662989)) (node (node (lf 253959) (lf 14227767363) (lf 253959) (lf 253959)) (lf 102815948431523) (lf 101553901283135817486237712) (lf 2089198)) (node (lf 117110136283283) (lf 864788446912512144) (lf 1117015867454570708) (lf 3350935)) (node (lf 2214846491) (lf 4362592287) (lf 6913024035) (lf 14362402902))) (node (node (node (lf 4630683653) (lf 17047060524) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 8560262142083443753096) (lf 13503521126143666798638)) (node (node (lf 5435957257) (lf 13893173320) (lf 5435957257) (lf 5435957257)) (lf 1062946280693907620) (lf 14698586323) (lf 3178761)) (node (lf 118208171532435) (lf 29140413874196) (lf 6241869853) (lf 3244369)) (node (lf 18144022470681) (lf 12953575601) (lf 130307766132933) (lf 12482723864))) (node (node (node (lf 581639) (lf 105565599039546) (lf 581639) (lf 581639)) (lf 25841275035683) (lf 7315529805) (lf 974947)) (node (node (lf 3422724115) (lf 15435874383) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 119311307530437) (lf 3227927)) (node (lf 87421711769747) (lf 12886376616) (lf 121510330736797) (lf 3162479)) (node (lf 123708011454623) (lf 55531042054213) (lf 131407277777095) (lf 98966515908636))) (node (node (node (lf 110512261177481) (lf 109964048269376) (lf 110512261177481) (lf 110512261177481)) (lf 26940786647049) (lf 663631) (lf 991351)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 62125695672337) (lf 531476438915268630) (lf 3326247)) (node (lf 88521223397525) (lf 532539) (lf 53332555735073) (lf 11543830572)) (node (lf 12013838499) (lf 125908377182341) (lf 1049465172316979368) (lf 94569274638376)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 40136872591368) (lf 7315693645)) (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 1008921229322191048) (lf 17114710206)) (node (lf 117110136283269) (lf 417827) (lf 1794139) (lf 3342661)) (node (lf 2080595991) (lf 106115691405487) (lf 15369789603) (lf 15301927012))) (node (node (node (lf 11074084997) (lf 13087703092) (lf 11074084997) (lf 11074084997)) (lf 125906229469349) (lf 876611) (lf 139654017630414)) (node (node (lf 10805715085) (lf 125357748158536) (lf 10805715085) (lf 10805715085)) (lf 1433647) (lf 14698569875) (lf 3326217)) (node (lf 18143619768341) (lf 99517749035156) (lf 6510321741) (lf 3277139)) (node (lf 35736342732825) (lf 1597507) (lf 8707908163813707907236) (lf 13422362648))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 3154436131) (lf 14027432133) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 16643981391) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 119311307415701) (lf 3326235)) (node (lf 120407060603027) (lf 16644571304) (lf 995415378645057692) (lf 3309935)) (node (lf 123708011454609) (lf 55531042021381) (lf 1071984270166769830) (lf 13087506460))) (node (node (node (lf 9887797121271134814221) (lf 117660629778496) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 26391030824968) (lf 1712335) (lf 2039929)) (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446929) (lf 118761685827734) (lf 3178801)) (node (lf 121506572230805) (lf 483373) (lf 53332488618016) (lf 12483354682)) (node (lf 12013887651) (lf 8412670172895966150788) (lf 7449960547) (lf 11274838056)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 88255274378863047984037892) (lf 128107668906183) (lf 130307497500845)) (node (node (lf 1302663) (lf 15436636262) (lf 1302663) (lf 1302663)) (lf 97318390292621) (lf 5839167571) (lf 3219847)) (node (lf 17044108140563) (lf 12550840499) (lf 14832853203) (lf 3162443)) (node (lf 10805829787) (lf 140200686117023) (lf 59930162520133) (lf 16643981319))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 1679555) (lf 62129722499121)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 51132995624981) (lf 3244303)) (node (lf 13745371906056) (lf 64875347197990) (lf 6241755165) (lf 3211615)) (node (lf 53328528744465) (lf 811075) (lf 1892455) (lf 14362001432))) (node (node (node (lf 40134925950981) (lf 123157785346106) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 14832738501) (lf 679987)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 972894631594852500) (lf 3277089)) (node (lf 981871590655615122) (lf 105015911211163) (lf 53332690001951) (lf 3219847)) (node (lf 3422855203) (lf 117111747322053) (lf 128108608659625) (lf 116558702215196))) (node (node (node (lf 112711552868493) (lf 12885819456) (lf 112711552868493) (lf 112711552868493)) (lf 8560081976655523119240) (lf 53331750395977) (lf 1007707)) (node (node (lf 46732801155093) (lf 15301738596) (lf 46732801155093) (lf 46732801155093)) (lf 97318524526761) (lf 136903762043093) (lf 3244349)) (node (lf 121506840682637) (lf 532509) (lf 123709823778976) (lf 1105987)) (node (lf 24741763391523) (lf 98531217785703672605851654) (lf 4501501009324950700074) (lf 13892911144))))) (node (node (node (node (node (lf 286727) (lf 126455112319016) (lf 286727) (lf 286727)) (lf 29140078370853) (lf 8486466157489704943750) (lf 59930565189677)) (node (node (lf 253969) (lf 1695811) (lf 253969) (lf 253969)) (lf 10994736881380318609451) (lf 62127843385361) (lf 1007709)) (node (node (lf 83418980840616371656237060) (lf 16643981424) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 106114751766673) (lf 136904298930389) (lf 3244351)) (node (lf 990878240020267148) (lf 1564735) (lf 7181475939) (lf 14227767303))) (node (node (node (lf 4630585349) (lf 126455380754476) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 8560226109437932765320) (lf 62129856929895)) (node (node (lf 1187857) (lf 2080835) (lf 1187857) (lf 1187857)) (lf 130304007577765) (lf 6107586579) (lf 3293443)) (node (lf 5838659603) (lf 1482805) (lf 53332555817045) (lf 3342667)) (node (lf 12819095703) (lf 35738356162593) (lf 55531914428452) (lf 11274616856))) (node (node (node (lf 73735) (lf 12080513076) (lf 73735) (lf 73735)) (lf 8412526040113556504708) (lf 1679437) (lf 62129789599792)) (node (node (lf 1204243) (lf 15034081376) (lf 1204243) (lf 1204243)) (lf 7449600047) (lf 46734747664404) (lf 3227925)) (node (lf 50031738707987) (lf 16711688373) (lf 123709890928845) (lf 3309923)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 531481387455791142) (lf 2080792))) (node (node (node (lf 79791760533807327459983364) (lf 17047175226) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1384489) (lf 15906480269) (lf 15168323762)) (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 531476438915366982) (lf 3326245)) (node (lf 6241394717) (lf 102816283967642) (lf 53332690051153) (lf 11274616839)) (node (lf 3615787041520735256611) (lf 125908377247941) (lf 136904835899561) (lf 10469900316)))) (node (node (node (node (lf 1204357) (lf 98967589650476) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 44535120453641) (lf 62129722662957)) (node (node (lf 385055) (lf 14228676692) (lf 385055) (lf 385055)) (lf 95669055742114) (lf 123709085556937) (lf 17114710206)) (node (lf 99516339626117) (lf 1466419) (lf 1117012018962530504) (lf 3178821)) (node (lf 2214846487) (lf 4228341807) (lf 7181459491) (lf 15033171975))) (node (node (node (lf 4630814725) (lf 102266661453876) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 647245) (lf 13503521126143398363182)) (node (node (lf 3288604689) (lf 116561655005256) (lf 3288604689) (lf 3288604689)) (lf 1062946280693907596) (lf 14295916691) (lf 3211529)) (node (lf 86871553228934) (lf 12148170917) (lf 53332555767885) (lf 3260753)) (node (lf 35736342749209) (lf 12953575585) (lf 128108474179749) (lf 12885426200))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 2751782947) (lf 6241755205) (lf 974931)) (node (node (lf 5570207763) (lf 15436734566) (lf 5570207763) (lf 5570207763)) (lf 11745452199) (lf 117112149942421) (lf 3277079)) (node (lf 102815008792731) (lf 136352328220840) (lf 1008927827197329612) (lf 3211631)) (node (lf 106113677893777) (lf 46734143692805) (lf 1071984270166999238) (lf 102265050841116))) (node (node (node (lf 756683911430455428) (lf 12885549120) (lf 756683911430455428) (lf 756683911430455428)) (lf 26391030841380) (lf 647239) (lf 7986798679)) (node (node (lf 46731190509587) (lf 14362214486) (lf 46731190509587) (lf 46731190509587)) (lf 35737416572945) (lf 118761685926086) (lf 3244331)) (node (lf 88521223397517) (lf 3959857197) (lf 53332622934096) (lf 12080021511)) (node (lf 15235063971) (lf 7822338331541218279556) (lf 1117020816129196200) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 43985364631560) (lf 7315693613)) (node (node (lf 1187975) (lf 15033983072) (lf 1187975) (lf 1187975)) (lf 7315267629) (lf 941365585509941392) (lf 3162371)) (node (lf 954848892909928580) (lf 417811) (lf 6376104027) (lf 3211591)) (node (lf 4228112407) (lf 106115691405471) (lf 15504007331) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 109963242962996) (lf 13221568645) (lf 13221568645)) (lf 125905424130181) (lf 876635) (lf 131407076245678)) (node (node (lf 14026940557) (lf 13422690376) (lf 14026940557) (lf 14026940557)) (lf 3288719399) (lf 8043744303020015894674) (lf 3195149)) (node (lf 13745439023113) (lf 4228177943) (lf 6510321693) (lf 3342675)) (node (lf 53328528777241) (lf 565315) (lf 1044961022799544484) (lf 647192))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 6912532515) (lf 14832771277) (lf 1007667)) (node (node (lf 10134659219) (lf 16644694136) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 121510330671253) (lf 3178785)) (node (lf 120409073885339) (lf 1531963) (lf 1008927826794610844) (lf 3342703)) (node (lf 1008911880453079184) (lf 97926090784102505085681668) (lf 1071983720075411622) (lf 109961632350236))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 11879653543) (lf 1695943) (lf 16712016089)) (node (node (lf 46731190542357) (lf 15033303136) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 118211594469526) (lf 3211569)) (node (lf 121506572230797) (lf 483357) (lf 123709823844560) (lf 12885426183)) (node (lf 15235113123) (lf 1630279) (lf 8255299691) (lf 13087604776)))) (node (node (node (node (lf 873787397950718084) (lf 116559775957036) (lf 873787397950718084) (lf 873787397950718084)) (lf 88255274414894044026257412) (lf 119311039013061) (lf 15906668748)) (node (node (lf 1433735) (lf 917571) (lf 1433735) (lf 1433735)) (lf 130304007577771) (lf 6107603027) (lf 3227907)) (node (lf 1677910035) (lf 12148170915) (lf 14832853147) (lf 3195211)) (node (lf 10805829783) (lf 140200551866543) (lf 55531981545509) (lf 16644104312))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1794253) (lf 62129789829200)) (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 46734814781461) (lf 3260687)) (node (lf 17593863946248) (lf 64875347197974) (lf 105180088500219139439820828) (lf 3244383)) (node (lf 53330676293657) (lf 1614019) (lf 56631493189671) (lf 15033171992))) (node (node (node (lf 22541666230281) (lf 125356808634426) (lf 22541666230281) (lf 22541666230281)) (lf 127005338443943) (lf 15906480325) (lf 549504032302579762)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 26941189365801) (lf 990909030104334484) (lf 3178789)) (node (lf 981886983952621714) (lf 102816351084699) (lf 12913153249393756454942) (lf 196615)) (node (lf 6644080675) (lf 125907840344261) (lf 136904835915977) (lf 117658213859356))) (node (node (node (lf 95118293049477) (lf 136352327729216) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 62127843418185) (lf 1007675)) (node (node (lf 46732801122309) (lf 136354743648356) (lf 46732801122309) (lf 46732801122309)) (lf 106114751783085) (lf 123709622509769) (lf 3277117)) (node (lf 121506572181645) (lf 434221) (lf 123709555343520) (lf 1597575)) (node (lf 29139809902627) (lf 98531217821735768159698950) (lf 1941613) (lf 116559507521576))))) (node (node (node (node (node (lf 286739) (lf 11275206696) (lf 286739) (lf 286739)) (lf 24741763391493) (lf 1646665) (lf 7315742765)) (node (node (lf 385041) (lf 1597519) (lf 385041) (lf 385041)) (lf 96218878664867) (lf 62128917192721) (lf 893021)) (node (node (lf 99516339626131) (lf 2080880) (lf 99516339626131) (lf 99516339626131)) (lf 106114751733905) (lf 136903762026697) (lf 3277119)) (node (lf 990879889489035404) (lf 4362592315) (lf 6778806307) (lf 14228185172))) (node (node (node (lf 4630618117) (lf 11543642156) (lf 4630618117) (lf 4630618117)) (lf 125905692565667) (lf 8560262138234951729288) (lf 62129856929839)) (node (node (lf 2214731785) (lf 2080963) (lf 2214731785) (lf 2214731785)) (lf 130304007577741) (lf 102157552558725185994768402) (lf 3326211)) (node (lf 5838725143) (lf 3557187621) (lf 6510321755) (lf 3178833)) (node (lf 855771900802187414) (lf 4362477601) (lf 59380406452260) (lf 11543085080))) (node (node (node (lf 188423) (lf 136351522422836) (lf 188423) (lf 188423)) (lf 8412526040113757855876) (lf 5436448837) (lf 62129655382064)) (node (node (lf 1543675923) (lf 15301640271) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 414377900465750036) (lf 3277077)) (node (lf 10404224882845128286226) (lf 16711590057) (lf 123709890928797) (lf 3195245)) (node (lf 106113677910173) (lf 46734412161093) (lf 531485236082032678) (lf 92369446043676))) (node (node (node (lf 79791760605864921497911300) (lf 12885450816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 22542605918217) (lf 8707854109071898083468) (lf 8121147495)) (node (node (lf 15944596496403) (lf 17047388244) (lf 15944596496403) (lf 15944596496403)) (lf 62125695672361) (lf 531476438915366934) (lf 3162407)) (node (lf 6241361941) (lf 4362559541) (lf 53332690051105) (lf 11275395112)) (node (lf 11208532131) (lf 117111747289221) (lf 128108474212521) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 102266124582956) (lf 1335429) (lf 1335429)) (lf 55528088969221) (lf 44535120437257) (lf 7584194637)) (node (node (lf 647199) (lf 14362001475) (lf 647199) (lf 647199)) (lf 102266259726498) (lf 123709085556881) (lf 2089150)) (node (lf 117108525670533) (lf 434227) (lf 1117015867454570696) (lf 3195205)) (node (lf 4228128799) (lf 4228341791) (lf 106993846205060452603936802) (lf 15033491552))) (node (node (node (lf 2508919334607006007301) (lf 105565196386356) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125905692598437) (lf 745551) (lf 13503516619794991923246)) (node (node (lf 5436088337) (lf 117661166649416) (lf 5436088337) (lf 5436088337)) (lf 1062944631225090188) (lf 14698602707) (lf 3227913)) (node (lf 117657878806662) (lf 12148170901) (lf 6510321749) (lf 3342673)) (node (lf 53328528793625) (lf 12953460897) (lf 1062977070778040516) (lf 548888))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 3154452519) (lf 7315497029) (lf 974899)) (node (node (lf 1812127763) (lf 917583) (lf 1812127763) (lf 1812127763)) (lf 12819226795) (lf 121510599237829) (lf 3195163)) (node (lf 120407194837147) (lf 16644571316) (lf 1008927827197329564) (lf 3244399)) (node (lf 123705863938193) (lf 55530236715013) (lf 1071984270166999206) (lf 105563585773596))) (node (node (node (lf 900799099506311300) (lf 13893107776) (lf 900799099506311300) (lf 900799099506311300)) (lf 22542538801160) (lf 778319) (lf 974951)) (node (node (lf 46732801122323) (lf 136353804124246) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446953) (lf 118761685926038) (lf 3309867)) (node (lf 121506840682651) (lf 3959857181) (lf 53332622934048) (lf 12080701492)) (node (lf 11476983971) (lf 8412634141899923931268) (lf 1117020815994978472) (lf 102265856147496)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 88253503491431971867082756) (lf 43985364615176) (lf 7315497005)) (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 7315234853) (lf 1008921229322190992) (lf 3187075)) (node (lf 954862087049461892) (lf 3959840803) (lf 6376087635) (lf 3227975)) (node (lf 6375596055) (lf 140200686117051) (lf 1035953273856082082) (lf 917511))) (node (node (node (lf 11074117765) (lf 12080242740) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 12175328519692063703106) (lf 139654017433774)) (node (node (lf 10805715081) (lf 136352864600136) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 1744981) (lf 3162383)) (node (lf 18143619768329) (lf 7986470935) (lf 6241820749) (lf 3277149)) (node (lf 53330676293661) (lf 581699) (lf 1062975421309026468) (lf 1695768))) (node (node (node (lf 22541666164741) (lf 116560715481146) (lf 22541666164741) (lf 22541666164741)) (lf 6912598055) (lf 15906513101) (lf 811091)) (node (node (lf 10403094675) (lf 2080847) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 990910679573217476) (lf 3211553)) (node (lf 102815008776339) (lf 4228341787) (lf 53332690034775) (lf 3252619)) (node (lf 1335331) (lf 97926681079912863791333380) (lf 136904835916005) (lf 10469629980))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 11342749833) (lf 1958095) (lf 16712007896)) (node (node (lf 29138736029701) (lf 136354475212896) (lf 29138736029701) (lf 29138736029701)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3309873)) (node (lf 88521223348365) (lf 532533) (lf 1013430876934635680) (lf 12886007872)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 7449960491) (lf 109962437656616)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 95119098552483) (lf 128107668971721) (lf 15906668716)) (node (node (lf 1433759) (lf 1597552) (lf 1433759) (lf 1433759)) (lf 95119232770189) (lf 5704933395) (lf 3252619)) (node (lf 47830433718291) (lf 12148170899) (lf 14698569883) (lf 3244363)) (node (lf 12819112095) (lf 140200551866527) (lf 59930162274341) (lf 2080775))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 8412526040113757855906) (lf 1794255) (lf 62129789829168)) (node (node (lf 14027071633) (lf 14362001487) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 51132995510293) (lf 3293455)) (node (lf 17593863929864) (lf 64874541793302) (lf 123709890978005) (lf 3277151)) (node (lf 53330676293649) (lf 1630403) (lf 61029808136231) (lf 15301640216))) (node (node (node (lf 40133852274697) (lf 126456320278586) (lf 40133852274697) (lf 40133852274697)) (lf 127005338427555) (lf 13758931085) (lf 1859795)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 990910679573102740) (lf 3195173)) (node (lf 1286173) (lf 104466155454634) (lf 12913153249393488019486) (lf 1105944)) (node (lf 6644097059) (lf 125908377215173) (lf 136904835915945) (lf 123155772080156))) (node (node (node (lf 112711552966797) (lf 17047224384) (lf 112711552966797) (lf 112711552966797)) (lf 32438747488291) (lf 62128917192781) (lf 8255266875)) (node (node (lf 83417800140907063963435012) (lf 17047519332) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783081) (lf 136904298930391) (lf 3309885)) (node (lf 720662262378037388) (lf 434205) (lf 1013430876934635680) (lf 13422878792)) (node (lf 55528088969251) (lf 127008023060679) (lf 62129722712165) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf2485c3df09ad 0xe2c486c4e70cb6 0x170a093c1270ab6 0x13a2487c2570c52) (w 0x244e33889118246 0x130248ac1e90519 0x7441d849178796 0x73c0e480a29233)) (q (w 0x24761ad82ac9237 0x247e35b87590de5 0x10dc34e87570e3d 0x39419949218012) (w 0x249625784f49247 0x1a7e004869f0d39 0x24c34c875b0d71 0x5c12049278012))) (q (q (w 0x12cc3324929801a 0xab40f4828e9257 0x154061492d8562 0x24c61e284c4925f) (w 0x15ba499c4a909e9 0x1aa436049358a6a 0x24de38c86c18126 0x1a2249cc0790561)) (q (w 0x196419f493b8a46 0xcca49ec66f0b86 0x1d64355493f8222 0x250604980670d6e) (w 0x110a4a1c4a909d9 0x170a4a2c5490a82 0x12ac332494784a2 0x68406e812c9293)))) (q (q (q (w 0x16442ed85ce81bb 0x252e25484f08343 0x13624a6c3850d1d 0x164c332494f8a8e) (w 0x197c26585b492a3 0x2556230862092a7 0x255e35c875b0e39 0x19924acc093086e)) (q (w 0x19842da495b83da 0x257e08c833e92bb 0x724b0c5d70ced 0x38a427c84f0ee6) (w 0x22f40514963895a 0x223400e49658f0e 0x259e1158822911b 0x25a611785e704f5))) (q (q (w 0x25ae413830110f5 0x1b3a4b6c10b12c5 0x14c426446cf8eb6 0x25c624d84c492df) (w 0x10a4213845307e5 0x25d625584d892e7 0xd824bbc3970d1d 0xbfc0514979872e)) (q (w 0xb240cf80a285ff 0x25f61ca80a292f7 0x109a4bfc30f0675 0xcaa4c0c3bd077e) (w 0xf7c2da4983861e 0x261e1ff84f0930b 0xcca4c4c5910b69 0x16442d7498b844a))))) (q (q (q (q (w 0x263e16780a2931b 0x264619183210039 0x19da4c9c28b0555 0x14bc2b949958a0e) (w 0xe641cd80a2932f 0x28c14483629333 0x2676246857e9337 0x28a4cfc65f09b1)) (q (w 0x67c4c749a185f6 0x66c4c7c36106ca 0x25f61c9897c9347 0x1aa621b86a90e49) (w 0x28a4d2c28b06c9 0xe7c05149a7829a 0x17e41ac49a9873a 0x26b61bc88209357))) (q (q (w 0x16c24d7c71d086d 0xffc27a49b18b26 0x26d61ef85ae9367 0x269a4dbc52309b9) (w 0xa2c1af49a78512 0x26ee24d84e69373 0x26f605480a70751 0x26fe1de83c30b6d)) (q (w 0x18dc16b82d106bd 0x10142f084009383 0x271624386469387 0x10da4e3c5830b45) (w 0x1c324e4c6970e36 0x1c6e1eb871b0eb2 0x130c260843701fa 0x1a24329867b0cf2)))) (q (q (q (w 0x2f416580a29397 0x273625884ec8597 0x16d24e7c4910af5 0x19924e8c23507d6) (w 0x17642da49d38952 0x1b0a4eac59107be 0x2408086950eb2 0x1b0e05e80a28203)) (q (w 0x275e35e87510e0d 0x1c9c0e180630911 0x24c35b86970daa 0x2bc13682730582) (w 0xc3c0ed821c8387 0x1a5e28e815a83b7 0x3c12349d981ae 0x944137423f847e))) (q (q (w 0x276e128826c848f 0x27760238049067d 0xcea4efc12311e1 0x17424f0c66f04a2) (w 0x278e2c883ff0bb2 0x17524f2c4810829 0x1914208862307ea 0x27a632885a293cf)) (q (w 0x4ea4f5c3e30b69 0xe3419d49ed80c6 0x1ae404989ef849e 0x19ac00486990d36) (w 0x1a6e188811d0242 0x1c824f8c07f0561 0x1cdc351c4370d46 0x1cde10382728e43)))))) (q (q (q (q (q (w 0x13124f9c3e50b6d 0x1fc0c349f581f6 0x27e62ed85b093ef 0x19da4fdc063027d) (w 0xf1426449fd8bc6 0x28060da89fa93ff 0x25c2501c3cb0991 0x195c2624a058796)) (q (w 0x18342d14a078b4a 0x4e2505c5831413 0x1541394a0d837a 0x28461e585a6941f) (w 0x1682509c5670271 0x1c7c21b4a158b06 0x28662408572942f 0x280250dc481082d))) (q (q (w 0x117c2db4a1d81ea 0x288611c8332943f 0x1a6a511c49b0985 0x289609f813900ba) (w 0x24c39387590d6d 0x28a603f82ae944f 0xec2515c5dd0ced 0x1ae404943098612)) (q (w 0x28b60da85728d73 0xbd617a891f0125 0x247e18282fd0145 0x25f2517c3f70b89) (w 0x19c419e4a31839a 0x9241384a338246 0x28de08c84f4946b 0x28e6195865b0985)))) (q (q (q (w 0x28ee1e285fd0b6d 0x285251ec4c90d12 0x8344c14a158796 0x48408e8926947f) (w 0x2407381c49483 0x1d5c3ac869d0daa 0x290e04986bb0d6e 0x130a522c6530985)) (q (w 0x162c4904a478a5e 0x18944904a498b12 0x29242e285c104aa 0xf2c2624a4b879a) (w 0x293e07d813e949b 0x110a528c37710fd 0x2192529c54b0a86 0x198c1994a5586d6))) (q (q (w 0x294a52cc4db14af 0x1052529c8a711b2 0xc3c19f4a5b8906 0x297e106827294bb) (w 0x1fa2530c31b0665 0x1c9421b4a6386fe 0x29961bd887e8e4b 0x19924abc9570125)) (q (w 0xca44f44a678b2a 0x14bc5238a698d12 0x1abe3ab86ae94d7 0x272a536c11d0275) (w 0x14bc3238481088e 0x29c6091813a94df 0x22388c7570e21 0x139234ac7590d2a))))) (q (q (q (q (w 0x602539c4a10aae 0xa2c0fb4a7582a2 0x87c14582a894ef 0x29ee1e58a0694f3) (w 0x28a53ec11909dd 0x10f42a74a7f8ee6 0x1204323454f8aaa 0x10ec220854c8aab)) (q (w 0x185430888fa9503 0x2a1624d84e89507 0x1a3a543c6530981 0x12442be4a899332) (w 0xbfe18382fe9517 0xc1e3fa89450f8d 0x84610882051005 0x2a36348838513c1))) (q (q (w 0x16ca547c51b09d9 0x26222d9c22f0b22 0x3ec3d64989845e 0x1a2432984c31523) (w 0x2a5629185fd1527 0x2a5e32b84bd0b49 0x1a0c2cdc59b0cb9 0xca454b8a6b0982)) (q (w 0x2a66329868894d7 0x260c26484c30b3e 0x29ae335830f14d6 0xf143d680fb0991) (w 0x29ac43b822f0b72 0x2a541be881110ea 0x25143e74a958a46 0x2a6e437886906fe)))) (q (q (q (w 0x2a6c43a4a95952a 0x2a542f3887714d6 0x1c2c3894a958a46 0x2422786a707ae) (w 0x2a7624d84c09537 0x19cc1928a950699 0x28c17e83b0952b 0x19f44304a9f9332)) (q (w 0x2a8e1cb83b09543 0xfca552c3850761 0x1e42a943f3877a 0x5fa553c0c308c6) (w 0x10fc2a64aa980f2 0x14741b04aab8872 0x5fc03e8990955b 0xab2557c51d155a))) (q (q (w 0x1534231817f134e 0x2aac540854f155e 0x216c535885c934f 0x2ace230854c9563) (w 0x2a042a78aaf134e 0x2ad61cb882a934f 0x1a2255bc20d1045 0x194c1588ab98bfa)) (q (w 0x5f451c84c303f2 0x266a55dc52301ca 0x2aac4d3816f038e 0x16e442e499b8a9e) (w 0xf1434485fd0b3e 0x130c26481f90ca6 0x266c3d580fb1306 0x153c29183711576))))))) (q (q (q (q (q (q (w 0x17f41584abd896e 0x2b060358350957f 0x5fc25b8abb0a9d 0x30c22a854d0a3a) (w 0x2b161cb87a09587 0x2b1e24382f10c89 0x24a35ec7510d79 0xbc44ebc39113ae)) (q (w 0x278c4124ac985be 0x24b2565c24904a2 0x14742a68461123a 0xc1403c8abb02fe) (w 0x12dc2a78099039a 0x2b3e4cc8864959b 0x25f2568c3710ee6 0x2aac5668ad1158a))) (q (q (w 0x2b045614ac5896e 0xc940e6830500f2 0x2b0625b854f0ce6 0x1e3c4b48a6b0f25) (w 0x2ac2561c04d00a2 0x2b0c55e89a70bce 0x19cc1928abb06a2 0x148c1b884b70a9e)) (q (w 0x1c324d3cac51582 0x2a6c5374ab19392 0x127c18789dd14d6 0x130c264802d03fa) (w 0x1d7c3b380fb1472 0x1e043bd878f0f32 0x2a6e180835094df 0x269e3398325134e)))) (q (q (q (w 0x11fc0fc8abf1395 0x29ac07d89971472 0x218442d884d10a6 0xdc425b899b0f56) (w 0x28e24e5cac50a46 0x3ec5278a6f04d6 0x272c3af8ac30ece 0x6a456084070a46)) (q (w 0x153c4d3817902f6 0x29bc0514179896e 0x5e416d830105fa 0x148c56089a7038e) (w 0x12dc555854f080e 0x1c6c21b41798cd6 0x1a242cf86010c1e 0x1324329849d005a))) (q (q (w 0x1e9c07d89830986 0x5e44098819104e 0xdf454a84070a46 0x10e421f855282f3) (w 0xe5c46c897c8873 0x154e1ff84f2887f 0x110a36fc75b0dbd 0x219238dc77d0f06)) (q (w 0x1e0c4a249a786e2 0xdc43e6477d8efa 0x188c322478386fe 0x1ac55349cb88f2) (w 0x25f448c4a6f8922 0x2a9e2a081d114de 0x13f446485e70841 0xf1434488c10c12))))) (q (q (q (q (w 0x130c26486530936 0x11d446887b701f6 0x26644d34abd88e6 0x2b062f385b8957f) (w 0x2af45538abf1231 0x150429184b714de 0x19cc192835103a2 0x19cc1928a9b0efa)) (q (w 0x182456087e09233 0x194c1e286890bfa 0x28e426184c903f2 0xdfc3d187e501f6) (w 0x180430786a894df 0x127400486890d4e 0x82c0fe8653093e 0x1f1c07d8a390986))) (q (q (w 0x1f943b087d10fae 0x1aa61bf8a6f0f46 0x1aa248cc5231232 0x246440a881b128a) (w 0xdf42918a9502f2 0x1adc3ac86d482f3 0x246604981c10d53 0x38a537c69110fd)) (q (w 0x264400e80a30256 0x5d403e82890516 0x2aec15882ab00f2 0x12dc2a78aab1502) (w 0x10dc48789568257 0x180443c81af0376 0x1dd44b585db1432 0x5d6335886d10ce)))) (q (q (q (w 0x9c40dd824f1481 0x18c4f681fd149e 0x4ac16d81750fe2 0x1a2443985fd0b72) (w 0x12741e283c7079a 0x126432986570936 0x291c264887703f2 0x1eb407d8a031306)) (q (w 0x21ac43a83711096 0x1dd4433886d0eee 0x4ae0bc837d0a46 0x12dc5558acd12f9) (w 0x27c4116801c82eb 0x15340a88a7908c2 0x1e4557817f06a2 0xc940ba899b039a))) (q (q (w 0x153c55d8a810ce6 0x13cc3c54175896e 0x3ec523849b12af 0x13c029878f0ebe) (w 0x12dc339851102ea 0xc9454d81790256 0x2b3a0bac12b0ce6 0x4ac25b8aab159a)) (q (w 0x25ae1b881750ee6 0x26462b6840909c9 0x18f2354c6a90125 0x2b441d8499b8c46) (w 0x17f4158807902f6 0x130c0fc86530d12 0x2aac3d580fb1472 0xdc425b854f0256)))))) (q (q (q (q (q (w 0x2192095c1750a46 0x188c4b583710d22 0x218442d84810c8a 0x5e41b8817510a2) (w 0x1a4a095c12b05b6 0x100c27641758c46 0x27920bdc76b0bb6 0x46441384f107ea)) (q (w 0x5ec3f5806313da 0x1a2440f85fd0b72 0x1264329849b078a 0x260c52384c903f2) (w 0x208c28887a701f6 0x4ac410881714d6 0x19cc25b8a811556 0x4ae0bc837d0a46))) (q (q (w 0x24820bdca970981 0x82c0fe849f093a 0x1fa22a7ca390986 0x220c4a2496b92ee) (w 0x17f44df48ab9156 0x194c1e586891132 0x260c26184c903f2 0x148c4a287b101f6)) (q (w 0x234452588cc928b 0x4ec3fd840b0bb6 0x2214234866b13da 0x28dc1e588c9078e) (w 0x230446485fd0b72 0x12741e283cb0d12 0x1264329849b093e 0x28e426184c903f2)))) (q (q (q (w 0x251423a87b701f6 0xc3c335852313ba 0x6341c848859156 0x954527813b0676) (w 0x243c52580090816 0x1d6c3f1869d0e06 0x1c7c38e85db0eae 0x18042a78437060e)) (q (w 0x12dc21c830f0cd6 0xb43eb87d10ec2 0x130c24e849f0cae 0x1f842fe85b9078e) (w 0x7e426483c50796 0x1f9429180fb1472 0x3ec26186530d12 0xdc41bf87a30faa))) (q (q (w 0x148c0bc812b110a 0x5e64bb89068257 0x1992183c3970d21 0xdc4425443983e2) (w 0x1c7607d8a388d3b 0x153a38fc3710f55 0x194c344860f0c02 0x214c3f7854f948e)) (q (w 0x3ec1b8884d0ee2 0x215453f471f8e3e 0x118423182ac910b 0x233630088269157) (w 0x25160c1835b0551 0xd824dfc249067d 0x115c0614a4b82a2 0x29ae54c8a46949f))))) (q (q (q (q (w 0xd3a53fc3030145 0xcaa540c673064a 0x2a662d18a958cb2 0x60c01d8151022d) (w 0x251603c8945030e 0x29aa4bdc0bd12f5 0x14bc3444aa78a5e 0x25164a2897c9557)) (q (w 0xec255dc28f0551 0x4ac25b8325128a 0x8b455d49459502 0x61c06b8117001e) (w 0x26641cc80790306 0x269e25b8325134e 0xec234cc6990011 0x2514540812b134e))) (q (q (w 0x2516339832506a2 0x5440c080d509e9 0xac4145807d003a 0x2aac46085fd0556) (w 0x291c24c86530936 0x22260fc84751112 0x260c444857b1189 0x1edc07d837110aa)) (q (w 0x2226095894508e6 0x2a044448aa314c5 0x1af635e80929183 0x231624d812309cd) (w 0x170a4a2c3ff0b99 0x23043c149a78b06 0x272c2bd48899112 0x14bc38f48c18d22)))) (q (q (q (w 0x23064cc88c08e3f 0x276206ec04f01b9 0xb44146417382e6 0x1c602680709397) (w 0x100a097c04f025d 0xefc2004403877e 0x10161df84048803 0x18da2cbc3c30b2d)) (q (w 0x11dc319463788ee 0xfc61de83f08c67 0x12d21f7c3bd07dd 0x14413044b58782) (w 0x18d623b863484c3 0x4c2131c05104c5 0x13c0964131809e 0x124e2398492825b))) (q (q (w 0x125224bc473092d 0x134037447388e6 0x1b6026806c80df 0xb2a1f6c3bd07d9) (w 0x11c09442cb88ee 0x1256237855e8253 0xfe2244c46b0911 0x12c1fd43f98096)) (q (w 0xff602583fc87f7 0x19a032c04500c9 0xed41ea4067808a 0xf661da83d887ab) (w 0x15822aec46f0ab9 0x11c4317455f88de 0xf5e1da83d68ac3 0x18aa245c46b0915)))))))) (q (q (q (q (q (q (q (w 0xeec2c7462b88e2 0x129e1dc84a68b1f 0x18b212cc04904b1 0xc744c5462d88e2) (w 0x262e1df89c28c5f 0x243a2d9c5db0b65 0x1144a0490f8cde 0x25ce4c089729283)) (q (w 0x2702050c0a11345 0xeec524498188ee 0x49e33881269347 0x2b224e0c0471481) (w 0x110455749c385de 0x70e23581c293b3 0x22353c6a70011 0x1a9400446a18d42))) (q (q (w 0x1a9635d80928013 0x24a35bc6b70125 0x1c8c21b40938d7e 0x1aee39984a6886f) (w 0x129a35fc735094d 0x1d142c744a78e62 0x1c8e3ac87388b1f 0x1d2a373c7590dcd)) (q (w 0x1d6435b47318eb2 0x1ad63ad86b48d6f 0x1c3a37cc75b0df1 0x1d6c3a3470f8eb6) (w 0x1a663ad86988e67 0x1c5a39ac75b135d 0x1d5c36247178eae 0x1b2e3ab86ca8d8b)))) (q (q (q (w 0x1ba2370c7570dc1 0x1d5c25346e98eae 0x1cb63a8872c894f 0x1ac2350c7510d41) (w 0x1d0400446b18e82 0x24e3a080928013 0x1aca21bc741086d 0x1c2c36946b38e16)) (q (w 0x1b9638586e48da7 0x1bc2375c70b0dd5 0x1c2c38046f18e16 0x1a9e38586a68e03) (w 0x721e1c3c30039 0x10ec00e43bd877a 0xf061e0801c8877 0x721d9c3b30039))) (q (q (w 0x110400e43bf877e 0x1c2e3bc801c8883 0x7239cc8870039 0x205400e47419106) (w 0x1d1e3fa801c8e8b 0x723a5c8a70039 0x1f4c00e47519132 0x1d6644d801c8eaf)) (q (w 0x723adc8910039 0x21a400e47799066 0x1fd6451801c8fa7 0x723d8c7b10039) (w 0x227c00e4815912a 0x6600c8442803b 0x110a008c0110885 0xedc1fc401b8036))))) (q (q (q (q (w 0xfee1db83fa87f3 0xfe21fec3b707f9 0x11b41fd43f988da 0xff623683fc87f7) (w 0x1002201c4750805 0x11d4202440188ea 0xece3bd83b2880b 0x1c2a1dfc053077d)) (q (w 0x1e0439c44438086 0x11d623a898a8e17 0x1d1239cc77f0e81 0x1d9c3a347418ed6) (w 0x1d1e3d0874a8e8b 0x1d5a3a5c7930ea1 0x1e543ac47518ec6 0x1d663c5875a8eaf))) (q (q (w 0x1de23adc7871119 0x1ddc3e947638ede 0x1f4e3ce87f48ef3 0x20523d8c75f0f61) (w 0x1e6400e47f58f1e 0x205633888c4803b 0x1a6a050c09b0141 0x63c0e1469b808e)) (q (w 0x285c309821a8387 0x86e34a869f0dba 0x1d6a419c3bd09b9 0x56422048698032) (w 0x220c19183649107 0xc3c19e48878882 0x224633184dc911b 0x1474443832106c9)))) (q (q (q (w 0x28c0a68362910f 0x1824403489592fa 0x258a44dc8031133 0x161c32e489f8646) (w 0x229e2c2865c9147 0x225617e83051129 0x1372462c0690185 0x11024b1c46108ba)) (q (w 0xac24c5c3230642 0xfac01f89af8c3a 0xecc38589269483 0xb8430089589493) (w 0x230c3c6892694c7 0x1e41544a819126 0x2af61048272955f 0x16c455fc45d07d9))) (q (q (w 0x175c2c88ac18b6a 0x282e1048a0a9587 0x24de236893707f9 0x2b1612681fb04dd) (w 0x21fa564c2e70c8d 0xf342644acd868a 0x2b4612689c0959f 0x2b4e00d80190fa5)) (q (w 0x2b4256ac94d1465 0x6c4344ad1849e 0x2b5e03189e490d3 0x2b6600d80190ea1) (w 0x2b6e00d8019109d 0x1d0256ec3ff0845 0x57256fc0190036 0x2b860c38183020e)))))) (q (q (q (q (q (w 0x2562571c3f509e5 0x17409f4ae588fe 0x2ba60318a1a95cf 0x1774575c5010ced) (w 0x43408387d295db 0x2bc61d1835295df 0x1de2579c11909e5 0x2bd600d80190022)) (q (w 0x6c00c80110ec5 0x2be6106832a95ef 0x2b7a57dc49f0985 0x13fc2bc4adf8022) (w 0x2bfe08e80d295fb 0x2702580c05704dd 0x2c0e09f813900ba 0x4fa582c06304e5))) (q (q (w 0xd62583c05d0376 0x2b4a584c2830292 0x4456d4ad38022 0x2c2e28089fc95b7) (w 0x1712586c0fb0655 0x2c3e33782510b06 0x2c46352871707f5 0x15ea589c3f50821)) (q (w 0x188c31f4b1588f2 0x173416a8636962f 0x18de1ff859113c6 0x2c662c885d70b61) (w 0x2c6e07a85310985 0xea258ec4810c89 0x2c861778b1f837a 0x2c8e0de81b30fbd)))) (q (q (q (w 0x168a592c6230d15 0x20e457b4b278412 0x122c4e487269073 0x2c5e58b868c95ef) (w 0x2ca602380450275 0x2b6255bc205156d 0x21bc57a4ad98022 0x2bd634788e690df)) (q (w 0xe140ba4b2b870a 0x21a60088868965b 0x2cbe04f80970615 0x16ba598c5810b45) (w 0x130a599c3dd0bb2 0x168a59ac49d0a4a 0x45a59bc5ff0b0a 0x14244fe4b3981ae))) (q (q (w 0x6c00c87449677 0x182c50b4b3d8022 0x2d0611c85b8967f 0x1cd23fdc7fb1679) (w 0x2cdc2d38b3d87a2 0x19742ce84c49687 0x83c34c849f168b 0x2cf45034b4783fe)) (q (w 0x1a6259ecb47166e 0xc5c18c84c507a6 0x197259ecb3d0cb6 0xc5c0ff8587152e) (w 0xee41dd865c952f 0x1aa635481c4968f 0x130c262844d07ad 0x1ae43868699093e))))) (q (q (q (q (w 0x14542614b498d6e 0x65c09c4b4b893a 0x6e41d44b4d835a 0x176431b42ed85da) (w 0xee41da84c48c6f 0x2d460b284c2969f 0x2d4e261844d0989 0x1cd25aac24d03c9)) (q (w 0xb41394b5796a6 0x93c1384b5980ae 0x9c4161864496b7 0x2d7616f80630902) (w 0x2d7e235846f0ae1 0x1c3418b88a307ad 0x2d8639289c90d4e 0x9b24d5c9ab0cb9))) (q (q (w 0x191432382c30b3e 0xf0c3324b6385be 0xbbc1d44b658782 0x112422384c896cf) (w 0x11ac238864496d3 0x15662ac856e96d7 0x2db602380450279 0x15ba5b7c58b0b89)) (q (w 0xc445a34b718a4a 0x2dce031826e968f 0x23ca5bac5f706b1 0x285a5bbc8210472) (w 0x1a6434f86b90c4e 0x41c08687b096f3 0x9b4011827096f7 0x8944f8801a96fb)))) (q (q (q (w 0x41c086884e96ff 0x2e0e0ff85a29703 0xc4c19f813504e1 0xbbc4084b85849a) (w 0x2c543234b8785ce 0x2c5658a863c9713 0x26ea5c5c2db0761 0x6400e4b8d8cd2)) (q (w 0x2346468801b0022 0x2e3e02e81b1027d 0x21a25c8c2e504e5 0x289c2444869917a) (w 0x289e31f86470586 0x2e4e24f80eb0989 0x4e25cac74d0ac1 0x1cd25cbc0eb0236))) (q (q (w 0x182e59b8b430c16 0x157a5a1c38f0679 0x1702391c70d0e46 0x189c31f4b998cce) (w 0x1a6c127833e9737 0x1a6e188866b0d4a 0x2e7613981d904e1 0x2e7e02b820f04e5)) (q (w 0xe8c5d0c67306a5 0x2e962c985b69747 0x26ba5d3c5930785 0x61c5708331087a) (w 0xcf24d7c09700f2 0x4845a14ae18622 0x2eae36e821c9753 0x2eb619d8ad10679))))))) (q (q (q (q (q (q (w 0x2ebe0fd824d04d9 0x1a7c39bc0570e6d 0x12bc3324bb1975e 0x225c3c889589767) (w 0x2d3c4ac4bb5918e 0x17642d84bb79652 0x189c35b4bb98b22 0x1c9c34f87350236)) (q (w 0x18fc244872b0e52 0x2e5c5b0411b8c8e 0x169c325865712b2 0xb7c13585a3166e) (w 0x4fc02b805d0236 0x1cd25ddc9fb0272 0x71435486d70c4e 0xc6424f80d2977b))) (q (q (w 0x16da5dfc72b0d3e 0x2f062fe868713fe 0x4ec2448057177d 0x2ef40c6818b13da) (w 0x2efe323863f015e 0x2eea5c1c5871705 0x2eee5c18b6d169e 0x16841dd85851241)) (q (w 0x2eec07580f9097e 0x18f25ddcb8316da 0x2eec5e1c46b08e2 0x1a2429785290a6e) (w 0xf5a5ddc67d0c12 0x27ec09f84c900ae 0x195c0698b60978b 0x2cdc2d386590c96)))) (q (q (q (w 0x4ec02b826b0b46 0x1aa40c6818b13da 0x2d3c5df82df05e2 0xf5a5e3cb831652) (w 0x196c5ba4bc996b2 0xf5c24484c50c7a 0x64c34a870d0e4e 0xb7c5a48b97032a)) (q (w 0x4e44fd8b6d0236 0x46e09f805d00ae 0x64e0ca819306b1 0x191c135826903c9) (w 0x64c35b87270912 0x163414085fb0c4e 0x27ec5b6811b062e 0x46e09f805d0272))) (q (q (w 0x195c1fc85c50ac1 0x25c416f82690c9a 0xf5c31e8647098a 0x1c54394870d0912) (w 0x10dc39a89c90ea6 0x17402b89fb0236 0x2ac45e2411b827e 0x1302313cb4f166a)) (q (w 0x2562558c3b9076a 0xcfc16f82f1032a 0x19ac1268b850676 0x9ba5bac7250d4e) (w 0x2e5e19f8b85826a 0xbc435c82830325 0x1b7410e8b0505be 0x1a7c34a86990dda))))) (q (q (q (q (w 0x2d743868bc88ddb 0x2d764ac89c905be 0x2f2e235846f0ad9 0x2ca42648b3516b9) (w 0xd625aecbcb1562 0xc5c0c5c18f0316 0x18fc5df8bbd0bee 0x191a5decbc31652)) (q (w 0x1bb25dfc2f1015e 0x4ec5ce8bc916b2 0x1a22376c05d05e2 0x2f3629b8bc98c1e) (w 0x1a540c586d50389 0x19745ba858d0bf2 0x1a245df85290976 0x19f45a38375179a))) (q (q (w 0xc444ee80f901d6 0x189c0d78b5c8bf3 0x1a6a313cbcb160e 0xc445d6838f0d3e) (w 0x2eec08d469b8cd6 0x14a45e18b4f179a 0x199208dc67d0d12 0x4343fa46d58932)) (q (w 0x25625aec7df020e 0x15c5d6838f071a 0x1e145124bcf80ba 0x29b25e8c8bb1116) (w 0x18f43238b7904d6 0x83c5e881af0ad6 0x22ec4458785166e 0x2f42135cb83160e)))) (q (q (q (w 0x191a5e8c13f00ae 0x6bc2b5895905be 0x14f6390853c97a7 0x19741c686c10d7d) (w 0x48402b858d175a 0x4fc5e8811d0246 0x22ec44587850272 0x10d621a83110cd6)) (q (w 0x1afe09d8269067d 0x149c5e78bd3027d 0x1a241888b070a66 0x1972390c66b0cfa) (w 0x93428b826d03ba 0x4fc5e8863b179e 0x222c3c2856f0ae6 0x145e188866b1176))) (q (q (w 0x25645adc2df16b5 0x34a5e7c311179e 0x4dc34d84a5028a 0x22b20a2c31100ae) (w 0x238449b8bb913ca 0x12963c28251049e 0x21a40a9862f0eb5 0x6bc090813c97a7)) (q (w 0xc7c18e875a97ab 0x1e34449895897af 0x1e7c452895897b3 0x2f7624e84c097b7) (w 0x725efc0ad027d 0x2f86199831f063a 0x23ec0c3823900fa 0x1d1a5f1c7e5104e)))))) (q (q (q (q (q (w 0x1f4199831f063a 0x23fc41581870472 0x164c5e04be58fd2 0x12742cd84c097cf) (w 0xc4454b869f142e 0x166e55887970cd6 0x1d2630c84370e91 0x24c5f4c6f705f1)) (q (w 0x166e467859a97d7 0x20ba5f6c31113c1 0x2e725f7c36b06e2 0x24c34c86f705f2) (w 0xc7c3d84bf18d72 0x61c11c807d0666 0x75c5c18b7b0f7e 0x164c5bd833297e7))) (q (q (w 0xc743d84bf58cc2 0x61c199807d063e 0xf4c1078a0697ef 0x213c0a98ada97f3) (w 0x61c0c0807d00fe 0x61a5fdc8551702 0x2ff65c0884f00fa 0x2e060728be71701)) (q (w 0x1f3418f831d17f9 0x2f9e07280f50666 0xcd41384bff8472 0x300e4678bb69803) (w 0x30163b087d112b1 0x301e50b85870d3d 0x16042c88b991195 0x792465c47108da)))) (q (q (q (w 0x1a7c125c24b04fe 0x196c32b849f0b3e 0x2ac426184c917f2 0x7fc2c3824a84ff) (w 0x3ac07c869f062e 0x9ca125cab104fe 0x132409f859f015a 0x12fc2d0427f80ba)) (q (w 0xdd45dd8585178e 0x1a2429b85290a5e 0xd025cccbc30cfa 0x63409d866b04d2) (w 0xb7c1d886a9070a 0x46c5df8bbd05b6 0x14bc1ba83a31652 0x19f434485370a52))) (q (q (w 0x19725ddc4331786 0x1a6418b858d0cd6 0x17e25dec4330d72 0x14bc1d18b6d0cd6) (w 0x17e633e86891786 0x2eb25cdc2df1735 0xc443358c09871e 0x2eaa5dec433177a)) (q (w 0x2eae5ce82730d2a 0x2ef4605c05d05e2 0x3e425d85f91736 0x10cc5cc8bbb01d6) (w 0x1a241b983a3064a 0x17125cccbc30cfa 0x13143338bbb8cae 0x191c1eb856104d2))))) (q (q (q (q (w 0xfe424480570c7a 0x6345c689ed0276 0x1c340e2808d0322 0x1c5436b87290e9a) (w 0x1cd44e48bc7177e 0x14bc1ba8b4f0236 0x19f434485370a52 0x2774353411b9786)) (q (w 0x196432583bb0e4a 0x2d1a5decb830b42 0xc5c5ba4bc78cd6 0x2f1c5e187250d4e) (w 0x46c07580f90bf2 0x14dc29483a31732 0x197208dc67d0d12 0x168425c866b0622))) (q (q (w 0x18b42fd45f98b0a 0x163414083f90b8a 0x19ac5a48971049a 0x1c4c3aa805707ae) (w 0x1b0409f89fb0e32 0x10cc21883a30d52 0xc4460442819652 0x27ea2c6c4330862)) (q (w 0x2ea2316c9ed031a 0xe345d64b498622 0x10cc218831116eb 0x2ea618889ee9733) (w 0xa063358b490502 0x87436e811d0d29 0x1e4c54444338866 0x278c48048c99192)))) (q (q (q (w 0x2324606c8b511da 0x25c420b8251120e 0x2e74192843316b2 0x2b4138824904e6) (w 0x17409d813f015e 0x17e41408433814a 0x16142d042819652 0x232616d8aa48bf3)) (q (w 0x39425f85f917c5 0x2445ba42818502 0x2d246018aa58622 0x2dd65fc866b169e) (w 0xc6424f8b4504e5 0x285c09f869f015a 0x19ac5ba808900ba 0x2d3c5948b8317f2))) (q (q (w 0xc444f78c02968b 0xd624f7c66b1692 0x524262865b066a 0xa0c10e800116b2) (w 0x2b45ce827304e2 0x4fc37786e30da2 0x17421b86a30276 0x27bc0448087010a)) (q (w 0x2161928b4f168a 0x25624f7c8cf1779 0x2d1655283111812 0x3e425f89ef17c5) (w 0xa0404280e501d6 0x14bc29485370236 0x19f4344837306ea 0x46e2b08644810b))))))))) (q (q (q (q (q (q (q (q (w 0x62c1eb80030505 0x2f140e2808d0c5a 0x272436b86ef0e1a 0x62e2648735086e) (w 0x232c140c2390b6d 0x1bb24f7c819118e 0x27bc4e4818b0e1a 0x196c24e849f078a)) (q (w 0x189c26184c906ea 0x19f45948b4f0d0e 0x18042fe83a3064a 0x62e30786110c12) (w 0x124002821d04dd 0x19ac5a24005808a 0x10dc3718005178e 0x165e380f9064a))) (q (q (w 0xe1435b814306b1 0xb7c1eb83b10e1a 0x9bc136806305b6 0x19740ef81e303ba) (w 0x27720a1c69b062e 0x130433581430622 0x3e40758005093a 0x20c6054005978e)) (q (w 0xec44cc8be48287 0x20640c382db00f2 0x11a43c087d716d6 0x2f1c3438143000a) (w 0x39407a80eb01f2 0x1824308860f0316 0x16192867d0c02 0x29ec25c866b16c1)))) (q (q (q (w 0x2d3c00381ff140e 0x1a7c02e8a6c800f 0x2ca450b800716ea 0x14a44678bf9169e) (w 0x21430986030cfa 0x92c5a48bb6800f 0x9fc5a78b29142e 0x62e261849d0c9a)) (q (w 0x62c04780911805 0x1c261827f093a 0x1e04286130c06 0x20c04581c516d9) (w 0x1b5c3358a970d3e 0x3ac1d18735142e 0x14a44678bc701f2 0x184c301867d0a5e))) (q (q (w 0xb0c15c826c8107 0x3e4041859a8117 0x180c309800701d6 0x1e1ba80850cfa) (w 0xc64041c49f0cb9 0x77e34380848317 0x1b04031871307ad 0x78e2c68b9917e2)) (q (w 0x9bc09082b517d5 0x15c5ac802d0276 0x1d242198b2903c6 0x127c1e2844f13de) (w 0x13241b9864d093a 0x2ca45a781df0986 0x1c04285fd0746 0x3941b98be283bf))))) (q (q (q (q (w 0x141ba800703be 0x228a002cba1010a 0x41c3ad4007862e 0xdac4384085821a) (w 0x1c820f1c00503bf 0x1e14293853304d6 0x19f434488bb1116 0x1afc09086a88497)) (q (w 0xc144d7426b85be 0x2f445df826b1182 0x1e1412588dd11ce 0xdd43ed83a31176) (w 0xdcc40e83110cd6 0x2e0c2cc88bd0f0e 0x1f403f8bd28497 0x92c07281870302))) (q (q (w 0xdcc40e83750fb6 0x191c2b584348497 0x5244d5427f960e 0x1af425386d1062f) (w 0x47409183850d4a 0xb6c35f83b10242 0x2c1c3908b9b04fe 0x22ec44587850a4e)) (q (w 0xc4433583750d12 0x15c09d427f8cfa 0x1745df813e8867 0xe1402b8bac886b) (w 0xb6c13583b1027e 0x10d45c4826b8746 0x222c3c2827f11ba 0x19ac18883751176)))) (q (q (q (w 0xccc03e8bd684ff 0x8e413f80e5030e 0x20743ed824b11be 0xcfa125c37306ea) (w 0x9fe5ce824d026e 0x4ec13881230949 0x222c3c2827f028a 0x19ac5a483111176)) (q (w 0x129419d4145960e 0xec40918137070a 0x145c0a282db0d7e 0x222c3c28b07179e) (w 0x2d2418885fd1176 0x2cac5d641458cd6 0x22ec445813f00ae 0x93c5be427f8622))) (q (q (w 0x9ac13f86a9154a 0xe8c45d888b0f0a 0x22b2135cb490622 0x2d642c88bb913ce) (w 0x924128814311c2 0x4fc138811d015e 0x9ac02e82f10276 0x19f43438375028a)) (q (w 0x18042fe888b064a 0x182446f82390c1e 0x50e308881d0cd6 0xb6c03180e71755) (w 0x61c15888ad0fb6 0x1d6c01c801f07c6 0x198418f831d0b6e 0x8e40a180e50666)))))) (q (q (q (q (q (w 0x182430888df103a 0x1e14192824b0bfa 0x140f188e31116 0x50e1b587ac800b) (w 0x1f1416d83051181 0x1edc3af83850762 0x5260678148828b 0xc740fb827d06b2)) (q (w 0x8e45fa8bf716f6 0x1ae43688b3d0f7e 0x1ed43ae87af0d7a 0x17dc58a41e38f46) (w 0xc5a125c3110326 0x78c36884bb018e 0x78e3da875d0d7a 0x29417888c10f89))) (q (q (w 0x514188824b03c6 0x5220f1c7b70ebe 0x1bc414183590326 0x9240f187250da6) (w 0x1ef40a2833d0676 0x1a245f98aab0a52 0xdd43d187b50f5e 0x19ac5e68ba90622)) (q (w 0x51633e83730f4e 0x2fd45fb80e51781 0x51430487bf0472 0xdcc3d383750f46) (w 0x6340cb856e828b 0x1ee40a287c08293 0xd42002c0050286 0x1600281438ce6)))) (q (q (q (w 0x189a0a2c57b10b5 0x1824300885d17fe 0x78e5e6852f1556 0x191c134818f0681) (w 0x484244813b0272 0x2f9c21a86bd0c5a 0x10dc5cd8bfb044a 0x21343b886890a52)) (q (w 0x19ac0f18bcd10a6 0x2f9c26141e38e5a 0x21743518239093a 0x78c34386090c02) (w 0x57c1c186fd0dfe 0xa441928853109a 0x243c4ac41e3979a 0x2f142c881ab10be))) (q (q (w 0x217438882391782 0x12743048601142e 0x2e3c26186890cae 0x78c3e680f50a72) (w 0x214c4268771179a 0x92e03c818683c7 0x1eac42b81e310c1 0x11e40a241e38746)) (q (w 0xb9c34486470a5e 0x161459341458c22 0x203c0a2886084d3 0x2ff20a2c85703c6) (w 0x1bec0a5869f03ae 0xa4403c8383153e 0x21343b888550ee6 0x52e3e683a3064a))))) (q (q (q (q (w 0x191c5d88447142d 0x52c407886105ce 0x3e43e681870302 0x219407280f501d6) (w 0x19ec34184c30982 0x51432986850cf2 0x214c42687711742 0x51600287ab10ae)) (q (w 0x21820a5c49f0989 0x24e20f1c85d0c12 0x2304432426b860a 0xc14430871f10b6) (w 0xdf4407888905b6 0xddc42588550ee6 0x1442b8145105a 0x1f8c0838756800b))) (q (q (w 0x9fe4618bd8828b 0x199218bc3711089 0x1a9221ac4b3063e 0x2aaa234c38f071a) (w 0x17cc32e44a58c12 0x121c0dd89968a2f 0xc7c18e87d28b1b 0x17ce08383328b37)) (q (w 0x2c642fbc5fd1555 0x1f8c08681448c4f 0x18b611e8740828b 0x16d234dc0e5148d) (w 0x3c0f38b19157e 0x17442e6863104c2 0x195c26046bf8b22 0x1b5e1e586d38b42)))) (q (q (q (w 0x982376c4ff0ced 0x17442e682d585aa 0x1c8630a8b268e3f 0x20b2396c25104e1) (w 0x19442d04749868a 0x1e1e30484a50796 0x1c923dbc0fb0e91 0x228e34486790cf6)) (q (w 0x1ab245ec65f09b5 0x1a62460c3d50e1e 0x9a2470c313062a 0x3c409f42698c0a) (w 0x14fc2bc493980ae 0x26be0ce812c9357 0x83454a820d0b49 0x27be27f84f293cf))) (q (q (w 0x281e34781a50259 0x29ee27684f30962 0x13ec4a14a9589fe 0x292e1918a4a952f) (w 0xcaa4dcc3211371 0x1c541fc4215842a 0xdac4164a9f8d32 0x4a255fc377154b)) (q (w 0xcec35081950d9a 0x198c26c4b15867e 0x2cf62c885d09657 0x13b25a2c85515b5) (w 0xbbc5824b6189f6 0x2e26177886096eb 0x27025ccc1b50271 0x44c4274bab921e))))))) (q (q (q (q (q (q (w 0x25344f04bbd8216 0x2f162848676977f 0x18d24f3c0fb13cd 0x2f1e347868b05ae) (w 0x21744f3c3cb13cd 0x2f462828676979f 0x28fa5e9c2e71609 0xd243f74bd781f6)) (q (w 0x2f8e091833e97b3 0x21725f2c4fb0ced 0x2fae2eb8be7947e 0x1a3c34583990c69) (w 0x2fce2838a2a97e3 0x271a5fac60d0c7d 0x196c2734bf7841a 0x2b925fdc1231466))) (q (q (w 0x195c2e04ae5890e 0x2ffe25484d697fb 0x13922ffc5ff167d 0x116c1f94b3f8936) (w 0x302624085709807 0x1414088854709bd 0x302e1e283cb10ae 0x18c607c1bd0279)) (q (w 0x9442eb885e9823 0x297e52f827110ba 0xcfc10581fd1381 0xc3c3378251048e) (w 0x175c5e74c1380c6 0xbc416f8c1310be 0x2134429806314be 0x27f45f34bcf8cee)))) (q (q (q (w 0x20b407d8bcf10a2 0xd241a287ef0f56 0x2f9e3288688979f 0x1052609c60910b9) (w 0x250c42b4c1587ee 0x305e24c8a469287 0x24d260cc5df0ba5 0x1f455d4935836a)) (q (w 0x3ec5234abb845a 0x9b260ec49b1837 0x2f9c2d04c1f841a 0x2fde3048bf69843) (w 0x308e2ad855712b1 0xfd423c86750845 0x17143238055078a 0x94433782710b42))) (q (q (w 0x21742c1860905de 0x19d42794c258bc6 0x30a60318270984f 0x1eac1778c2510a2) (w 0x238419f4c2584a2 0x309661288609857 0x295e0888a57129d 0x1a6452b8b9310ad)) (q (w 0x19d43e686b91816 0x2c7c1bd81ad10b6 0x213442982ed0752 0x21745cf8b9d0ee2) (w 0x7e4138824f0bae 0xbbc52f882d16ea 0x1774428806310c2 0xbb63d58c2510be))))) (q (q (q (q (w 0x2b6c48d84530afd 0x137c255868d0c62 0xd2c2a38111129e 0x215642a87730a0a) (w 0x155252bcc010279 0x3ac09d4a5f85de 0x2e745cf83350d32 0x191c24286b904e2)) (q (w 0x297c42d885510ae 0xe2c432837b0f9a 0xbbc17683850712 0x217443080630c12) (w 0x217c2ee85d710a2 0x1dc44268853184a 0xbb61d187ab04ca 0x215607580f90d31))) (q (q (w 0xcd435c8a5f8276 0x295c1388b9d0372 0x216a56dc38b0712 0x214c56d4b938dda) (w 0x1eac0318771109a 0x300630485a095b7 0x174442e85810796 0x924128885f0d7e)) (q (w 0x19dc27f840104e2 0x18c20382650ee6 0x216c43284b70f56 0x1eac1768adb1642) (w 0x2b6e17686768d7f 0x2164605c1231821 0x2b6c28284fb10b6 0x21843d586bf10ae)))) (q (q (q (w 0x180c0ff89208d7f 0x304632d84e895b7 0x1ae235fcb890d7d 0x14bc2b74b8991c2) (w 0x30b65758858984b 0xbbc5e28b1f10b5 0x1afc42882ed0f56 0xc4c42a8a46985f)) (q (w 0x30bc4304c318cb6 0x216c2c68860985f 0xbb435f8851178a 0x30b44284c338f56) (w 0x2a12616c2ed0d7e 0xcfc1288c3587f6 0x1ae46188c2d0246 0x1afc4288bc510b6))) (q (q (w 0x1c6442687ab05da 0xe2c1c48c330d82 0x30b63b88853185e 0x1542148479132d) (w 0x217c28083ff027a 0x19c4337833710b2 0x2f1442d81bd185a 0xbb435f8851185e)) (q (w 0xc7c42743378f56 0x265442b4429863a 0xbb435f8851066e 0x13a432d833e85db) (w 0xcde337812307ee 0x195c3d587b7148d 0x13ec27f885710b6 0xcdc42c82ed1096)))))) (q (q (q (q (q (w 0x212a35fc7ab04a2 0x250c35f82ed179e 0x94419b88590d7e 0x16ec3b9840310a2) (w 0x2f3c4a146bf8f56 0x1dcc20182ed1096 0x94419b88590b76 0x1d223dbc7ab10a2)) (q (w 0x16345d54943861e 0x2c340fe820b067e 0x216c4a18345105a 0x1edc27d84ff10ae) (w 0x212c42688530d7e 0xcdc42c866f05da 0x21843d5825110a2 0x1eac5f188588d7f))) (q (q (w 0x1ede18782510cde 0x250e51f8b0b10b9 0x1edc35f87ab01f6 0x1edc4a186be932b) (w 0xf7c5fb885c9287 0x12a44a180e509b6 0x21843db899510ae 0xbb442587490d7e)) (q (w 0x1a44311893c8f6f 0x216460e87489287 0x141c280885b10ae 0x1eac35f87b70a12) (w 0x212a35fc2ed1096 0xc3c41682ed068a 0xf1432989f48f6f 0x7e42c885b50c4e)))) (q (q (q (w 0x217c3c38b0d10ba 0xd1441687b70d7e 0x21843d582ed1096 0x2e4c42c8be510ae) (w 0x114c1f7462790b2 0x74426b857f021e 0x105a4cac547129e 0x39426d8997878a)) (q (w 0x265442d8beb0902 0x279c42b84a90f06 0x19d42eb886110ba 0x1eac20380630c4e) (w 0x20b442c86bf10be 0x189e176884b068a 0x217c3138aed10a1 0x1eaa313c8590d7e))) (q (q (w 0x99c09d4b9397ae 0x2f3e24d8a469757 0x216c59d89ed10a1 0x3ec5c9885d183a) (w 0x2e4e3d586270246 0x21845f2c6090b45 0x164442e820d0b02 0x1dcc20082490ba2)) (q (w 0x217c5f9862709c2 0xcfc5c988570d7e 0x189c33881230f6e 0x93449347738f56) (w 0x1dcc3a44927849e 0x4f23a4c2ed1096 0x18c09e47738376 0x270c5194b938246))))) (q (q (q (q (w 0x2e4c0d784810c8e 0x21442eb885d0c12 0x1afc42f88610bba 0x1dc43db86270e92) (w 0x1aa24e1c7ab10a6 0x93c1268a4301e2 0x290e19f813b027a 0x20b45f5c0e9147d)) (q (w 0x2d8c35c8699068a 0x214c20b8b83079e 0x1eac0318771109a 0x217430485dd10a2) (w 0x217c3a488610bae 0x2d8e176884b0d7e 0x175c42e86090c8d 0x1afc42f874910c2))) (q (q (w 0x4f40c78a32985b 0xbc45b18c2f8246 0x189c03187b7185a 0x21842ee88510f56) (w 0x2d8e35f885f0e92 0x290a616c73b0ab9 0x214c5b18485185e 0x1edc1768771109a)) (q (w 0x18c43081230ce2 0x217c3a485dd10a2 0x270c3d586270d7e 0xbcc3078a6285db) (w 0x1afe1a38abe8c4f 0x212a3a4c2ed17b1 0xbb43f787490d7e 0x94432c85c285db)))) (q (q (q (w 0x2eec272474993c2 0x2ac05385708f6f 0x2a405586469387 0x298e1878ad49487) (w 0xdf45b1c3431059 0x278c16a89449777 0x118c0404bd98b22 0x28a618c18102fe)) (q (w 0x169a619c1cd038e 0xe643464c37841a 0x1c341ea4c398c62 0x155c4c84c3b8d2a) (w 0x58c0b385729323 0x301e2c28c06987b 0x168261fc6590b45 0x1a22620c4c50cae))) (q (q (w 0x2eac19f4c43948a 0x31161f08a589757 0x1482623c4770d15 0x2492624c4b301ae) (w 0x11043ac83bf009e 0x11962328a1e9897 0xb4e16782d303ed 0x287e43283750fd1)) (q (w 0x31362978bc11885 0x2b62361c19b0d85 0xc6c1b047d98fb2 0x29fe1648a7e95b3) (w 0x27ea627c5391445 0xc7c3bc4c51837a 0x315630489c698a7 0x136426b810b0779)))))))) (q (q (q (q (q (q (q (w 0x316622e83f298af 0x316e3a581070fc1 0x18fa62ec9cb0d25 0xdcc4064c5f8c12) (w 0x197c26e4c6186e2 0x2042631c9d1021e 0x165c3324c65845e 0x136422d83ee98cf)) (q (w 0x150c0084c6989b6 0x318e1f58c630a96 0xf02635c151113d 0x1a2a636c2210462) (w 0x31be02984030b96 0x316a638c6350d15 0x1eb262dc7e1021a 0x31d63d48c7386ee))) (q (q (w 0x248263bc03d07d9 0x105a63cc3c9079e 0x160c5174c7b8906 0x31fe0a8818498fb) (w 0x1d8a640c66309d9 0x14c2004c83821e 0x195c49885b48803 0x18243444c858b02)) (q (w 0x32262ed8b3c990f 0x106e27a841b09dd 0xd925fecbfd09d1 0x56a48ac393122a) (w 0xd84061846702de 0xfc01982990542 0x23ba150c077001a 0x11ca645c8e50952)))) (q (q (q (w 0x643a34c8d88a6 0xcda647c8d90036 0x48c5cc4c9184a2 0x1b605d806c9733) (w 0x2e2205dca5d1091 0x323a5c4c05d00ae 0x1d1a647c8d90022 0x60403e8c9382a2)) (q (w 0xbb44314c95830e 0x100e029840290c7 0x11d2202c0530809 0xc6c214447580a6) (w 0x235646a8ad28853 0x21240dc81b15bd 0x25c05040858222 0x24de02589368143))) (q (q (w 0x17ca569c5911665 0x17645ec45f3863e 0x2cce1b98bba95bf 0x2f6a5ddc7d71809) (w 0x3c55d4bd991ae 0x2f6e1da8c3a9577 0x29225fec66d17f9 0x19bc3a44a498886)) (q (w 0x2fee3388bfa8e93 0x2432493c049124d 0x11bc611490d8ce2 0x2b962358ae4980b) (w 0x2e22611c3b518f1 0xe45204b89808a 0x2a266238a889483 0x2c324c8c4a11321))))) (q (q (q (q (w 0x11c45bc4b0d861e 0x289e5b58a2696f3 0x174e02880530ba5 0x18d2520c3e71481) (w 0x1245134c3b8132 0x16be32f85ae944f 0x612623c1550a41 0x94419f4c7982aa)) (q (w 0x32661878c978cde 0xc842ca821f14ed 0x29840fc827294ef 0x32762c18b269937) (w 0x327e10581fd0d3d 0xaa2650c15506c1 0x24c3a94ca38512 0x329e02e813c994b))) (q (q (w 0x1f41584ca98376 0x32b611483329957 0xaa2657c3cb1881 0xfac4484cb1859e) (w 0x32d614382a89967 0xd8a65bc45309bd 0xe5c1af4cb98726 0x32f606286a69977)) (q (w 0x2fe265fc0eb15f5 0x3ec2614bf981f2 0x330e2f383ec9983 0x26960aa898b1349) (w 0x6040c280b30101 0x1860308a5a998b 0x331e1f0810f09b5 0x33261ed854b09ad)))) (q (q (q (w 0x1fc2665c3771091 0x33363d6886b160a 0x2102667c6090b4d 0x334e6678cd186ee) (w 0x334e66983771089 0x28a266ac3770fd9 0x3c1f7845d12b6 0x6a4adc28b0642)) (q (w 0x336626b8cd78a96 0x5400789a512b6 0x33641f2801a92b7 0x5400789a512b6) (w 0xb2444a83a092b7 0x256c664801a99b3 0x332600a800f134a 0x24fa66dc61b0035))) (q (q (w 0x115c2494cdd844a 0x25f403c82ad0186 0xa2c00a834b075a 0x3c038832119ba) (w 0x3c4d2801a99bf 0x1fc00d4ce1802a 0x337c672ca7919c7 0x337e00a800f134a)) (q (w 0x5400789a519c9 0x3c4d28ce299cb 0x12a42004ce3802a 0x260633289810baa) (w 0x1fb4673c3770fe1 0x20d41bb886a99d3 0x33b61bb887a99d7 0xddc3d44cef908a)))))) (q (q (q (q (q (w 0x28ca679c1bd19e3 0xddc43a4cf5861e 0x335c0c34cf7907e 0x269466b818299f3) (w 0xea266bc015001e 0x15546754cf399e6 0x1f0467a884499d7 0x13ec6644ceb99d6)) (q (w 0x33ac4394cfb8952 0x33cc67b4ceb90ea 0xc8466e8ceb19e7 0x225416d838519f6) (w 0x542fe8cdf0516 0xc8466e8cf299d7 0x5444a82db070a 0x7e4666828b19be))) (q (q (w 0x28c1818ceb055e 0xb2444a8cd70346 0x338c66f82db12f6 0x23d266fc28b002a) (w 0x27ca675c80105de 0x26e24f9c2270c36 0x17ac33b4cdf99be 0x210e4ed88428bd7)) (q (w 0x1fb2679c3770fda 0xddc67bc84505de 0x14142f54cf399e6 0xaa40f389808bd7) (w 0x28a4c0c28b0642 0x25ec16485770182 0xd940d180151302 0x15de190828b06be)))) (q (q (q (w 0xaba4c0c3970695 0x17aa67ec22719b6 0x197c2a389810aee 0xd7c6718cfd19ba) (w 0xc8466f850512b6 0x5400789a50516 0xc0c16980a28aef 0x68c2bb821f14f2)) (q (w 0x197c1af836519c6 0x5466f850512b6 0x7da2bbc28b0642 0xc8410f8a7904ea) (w 0x177420242758516 0x2ea202c42b0846 0x240c33882510246 0x21da05dc8f10f8a))) (q (q (w 0x21e42f5c82f17ee 0x337e1bb883e92b7 0xc8466e8cfb0175 0x338c32f82751016) (w 0x26042bb85071992 0x338c32f827519ba 0x15dc2838cc906be 0x21e205dc28b0642)) (q (w 0x2fcc05d427586ee 0x332c43f40bb8aee 0x17ae67985ea8aef 0x33bc2f58b6710f1) (w 0x28c40d4838519d2 0x25ec67282a903f2 0x338c67e832119ba 0x5400789a50516))))) (q (q (q (q (w 0x19442d188fe8bd7 0xddc43b49818d12 0x337405d83509463 0x29fc53c4cc98642) (w 0x17ac66b81a31992 0x26822f5cce3002a 0x268600a8a790606 0x339a2f5c5eb1371)) (q (w 0x1fb4145880b1976 0x29da53fc32119ba 0x103c5ed4a7784b6 0x4dc3d44cc9804a) (w 0x19ac1d4834104e2 0x28c2665c847105e 0xb6c44a8ccb183e 0x33f412481e70552))) (q (q (w 0x5400789a50516 0x29fc05d832119ba 0xe142f58a7719c6 0x152c0c34c1f9372) (w 0xf6c6698ccc9997 0x5cc00d8467078a 0x68c2ca81f703f2 0x68c05180c119f2)) (q (w 0xa944bd82c919ae 0x269467e82db112a 0x338c66e8015001e 0x307c0fb89b914ee) (w 0xc8414585eb0b2a 0x394291818688cf 0x21f465d8908999b 0x260a669c84706ee)))) (q (q (q (w 0x25f40e68981199a 0x2eb408049819976 0x223461b80c70056 0x219c335830f1306) (w 0x28c41bb877510da 0x260452889a9014a 0xe1425b81d702be 0x119c15685fd19a6)) (q (w 0x165460f81f703f2 0x33f466e80bb1372 0xc84145800f134a 0x29dc6718a7f002a) (w 0x283c06140bb8bd6 0x191c1d484790352 0x32ec4d4882f05de 0x17f41c280bb1092))) (q (q (w 0x307c0fb81f9055a 0x337423389b90b2a 0x17ac53b8a7f0642 0x2ee00a828b19c6) (w 0x2ec422898119d9 0x7dc0fc82ad0bfa 0x119c4dc8595183e 0x33f42f5832119ba)) (q (w 0x3c4d2828b19c6 0x11e449740bb802a 0x17f40fc864704e6 0x7da080c2ad0552) (w 0x9b42d182490b02 0xd36339834c88cf 0x17ae55880ef0d31 0x2ba2497c50115b9))))))) (q (q (q (q (q (q (w 0x20d441d883f0796 0x2c8440149818f52 0x21aa507c7bf11e6 0x2c7253fc7ad13ce) (w 0x307e3458add8c46 0xcea666c3851371 0x9b2325c6590c96 0x126c4884cd38492)) (q (w 0x335e23081829223 0x2122672c8ab0035 0x284441a4ce9844a 0x317a676c83b0c12) (w 0x33b42ee85cf0c46 0xb6c05d81ed03f2 0x8941458ce3055a 0x24bc25a8a6698bf))) (q (q (w 0x333c50883c510d6 0xc2c43880b90182 0x5c1af82c906ee 0xab444a8609043e) (w 0x5400789a519c6 0xc8414580bb03f2 0x22541128cef18be 0xa2c67182ad002a)) (q (w 0xddc53f887098bf 0x45c0c3891b1302 0x15dc1af839d19ca 0x317c1528321002e) (w 0x5400789a50516 0x260667180bb044a 0x299a53fc5090afd 0x5c25a8ced8642)))) (q (q (q (w 0x5400789a50176 0x26042ee85d107fe 0xe4c4dc498183da 0x61a679c0151866) (w 0x225467980e519ca 0x338c00a800f134a 0x260c4244ce58516 0x8940fc8cbb19e7)) (q (w 0x338c00a88950552 0x339667283210516 0x339e6728a7719cd 0x260267cc12b10e1) (w 0x10aa4c0c1e719ca 0x260a215c5090bba 0x339405d88711522 0xabc0f38c5e9523))) (q (q (w 0x2a4262fcce30516 0x8345184a9186ee 0x338c67e8ce71522 0x5400789a50516) (w 0x19ac19d4a3199ca 0x12d457e8a0e9523 0x23f45308a6702e6 0x92453b80171522)) (q (w 0x23ec2ca822503ee 0xa2c1af838506ca 0x14a45bc4a0f8642 0x2f3431f818d19cf) (w 0xd041d48b7d0d12 0x283c3278655062a 0x26940eb835f070a 0x237c3c88897002a))))) (q (q (q (q (w 0xabc2fe82a905b6 0x8940fb8249001e 0x23ec190828b0b2a 0x2cbc18580a5017a) (w 0x89415481f7058e 0x338c67e83211082 0x5400789a50516 0x339453b85950176)) (q (w 0xe844dc4a0f9462 0x2666728099012e 0xaa40fb82c70615 0xc8404c8ce9058f) (w 0x29dc2ca8ce30516 0x2f6a04cca3119ca 0xed4223840f19ce 0x1684023818d0d12))) (q (q (w 0xd041388655062a 0x9241078a910c96 0x18fc15281f708ce 0xea40d481010c8e) (w 0x182417781d70cd6 0x47419c4101814a 0x1abc34f88e100ca 0x116022872b0e52)) (q (w 0x6361a0864f0671 0x11602284890c8d 0xa9610783d3199d 0xbbc152804504e1) (w 0x11629785370c12 0x2284449842b1101 0xaa405c80c1008a 0x2940eb824903ce)))) (q (q (q (w 0x260442340458a5e 0x1ef219cca31044a 0x299c25a8afd1852 0x14bc0228353002e) (w 0x11612482ef0a46 0xd060078017022d 0xd040c384610035 0x2c7c4584341817a)) (q (w 0x131a233c2ef0f66 0x299c24c80450796 0x31443dc404581ca 0x2bf4233804511ba) (w 0x12d40728173125e 0x5c1a08a6714c2 0x2ec62c8ce514ee 0x2f40fb8365073e))) (q (q (w 0xce415480c10172 0x269467e85950202 0x26a46718a0f001e 0x264190828b06be) (w 0x4dc1384045802a 0x310a04cc3a9031a 0xb4c131410181ca 0x98e145832103ee)) (q (w 0x98e131822519a9 0x210a169cc291169 0x33f44ad82ef06ee 0x3c4d2828b19c6) (w 0x45c0c34339802a 0x5c1af897b0683 0x7e415784610552 0xce419080bb19c2)))))) (q (q (q (q (w 0x54007828b19c6 0xb246388cd88673 0x8941548b2f06be 0xa2c67183210672) (w 0x26219cc265002a 0x21ec48087c104a2 0x26619c82db070a 0x338c154822519dd)) (q (w 0x26e219cc3390516 0x98a04cc3390132 0x29e415487f103da 0x14bc45143398516) (w 0x85c53f86e51002 0x168450a802d0fee 0x160c3f987f9138e 0xabc230837706a6))) (q (q (w 0xc2c13180c103da 0xa2c14881d71136 0x1fc419c82c9088a 0x2ec3fe8803100a) (w 0x338404c833912f6 0x3c4d2828b19fa 0x98e00a89b919c6 0x2684157814d19ad)) (q (w 0xce44bd8263043e 0xa2c67180991372 0xd0204ccce1002a 0x3c00b82d91866) (w 0x79c67088ab0176 0x5444a82a9044a 0xd0210fc28b19c6 0x18cc10f897d039a)))) (q (q (q (w 0x32ec15488ab044a 0xc8400b8099112a 0x54007828b19c6 0xea204ccce10176) (w 0x65409c421f8352 0x29dc672835284c7 0x283c43b42c98132 0x26941458ce319fa)) (q (w 0x2646728015001e 0x116666804485b3 0x26416482d918be 0xce60918a0c8617) (w 0x24bc21588ed11ea 0xc2c3e082d30f82 0x269467e80bb18b2 0xb6c22b800f002a))) (q (w 0xb1c05c81f70492 0x339467082d918be 0xaa404c859514ee 0x394190828b19c6) (w 0xb4e11282c914c2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66498742336053757864779817),(3,4501537034272000925731),(4,14942159955973048942596),(8,119860593524869),(12,119860593524883),(13,119860593524899),(14,89070240825456),(34,338960620518376544005642703497751360446505),(48,436889300727308305),(50,9740205143287027277828),(51,9740205152083120300036),(54,114910240514180),(55,109960827576452),(56,109962438189188),(65,4501537032622934736915),(66,815240603533221972),(69,61026049794084),(73,14942214005766452543494),(76,8486430118245580431517),(80,102816283893919),(93,7859240819739455676573),(110,1269911),(128,81920864780373),(141,110620881936336868807671854),(147,53332152950815),(148,10256777031044749778962),(149,995362043807137845),(150,10604437650),(151,14362534034),(152,14362591383),(161,12080971897),(162,8486317514509389709340),(164,53332488216599),(165,46733807747091),(185,121506639339669),(186,17114316911),(188,12953542768),(189,3726656680788855390229),(197,4501537032622934810643),(198,4161060886),(201,4501271293853754974231),(208,1071983720276500646),(225,15952379012782814584258855099150073862),(237,10773348927049614794756),(239,116561118134331),(241,125356808708154),(264,1026913077574344741),(266,454892702778163205),(269,1215534907998890583072978362745919069040459780),(271,88515048620080),(287,1026919682631073957),(291,56627600588808),(293,8117346603139205333137),(300,10847144907794660253730),(304,95668787273890),(305,283744370790965268),(308,58830650449961),(309,8707732492637753811089),(314,126456722931765),(319,554629177676250378731163729936),(320,8707894651363544965293),(336,2431064375634437656085536154981390103377748101),(338,508962288934658053),(355,37554585544326720830197337870600110220),(356,9150512904899124289693),(357,1076457628526428294),(361,510087820146144224211483762729),(362,131402915176610),(364,62266579571649326139342889),(374,16711630906),(378,1582186420220897410657437207363590),(383,7600927850414539522182),(387,140203706032315),(388,58337681342874771747242128),(395,12080513083),(411,463918595274227737),(412,436896996973027348),(422,105565197238393),(473,89070240825411),(478,887298196832829572),(479,109412279795844),(480,950348591616016516),(481,1022406185653944452),(490,11953868503918762827780),(491,11953940561512800755716),(492,11953940565911115702276),(502,954875284611965060),(503,1026932878649892996),(504,1026937276696404100),(505,1026937276964839556),(508,179226167279687),(509,179227241021511),(510,179227241136199),(512,14362935495),(513,15436677319),(514,75263602228335191608819848),(525,1049456924771819670),(532,99517815881786),(533,75264155680196998796443784),(537,184661330094096389),(538,124259512262803),(539,14942340130748496445506),(540,124258908168355),(541,923326993851793540),(543,869299743993495686),(544,986377388634980484),(545,89070240825351),(562,1031448573240443021),(564,14610172621787475607558),(569,114912656949392),(570,128107467563177),(580,12396644407632368042000),(581,12396716465226405969936),(585,123159329734856),(586,1576312652513853470),(587,123159329734800),(594,549501283724959829),(595,14647120165776485146642),(602,981902380739747986),(651,4501537039771236974642),(670,2150173130585465956269840052797468),(679,18777313062000150696963521275142242310),(681,1040450275608436886),(682,508966138030923824),(684,436899747496984607),(686,1576312652513886238),(687,1576312102422495262),(688,1648378493627318318),(699,17047224500),(710,508960089911271441),(711,14905446649199623692322),(715,126459139874978),(717,1116992225403764856),(727,1062977070777917636),(729,8707903660212067082409),(745,130857454854279),(757,973048679308345234545711300612),(761,99516809453715),(763,130300315967573),(764,59380809375812),(767,119687825596956837415600194),(773,973055026759360682935169073188),(787,2292182183344911901483935348277254),(789,1648379043718709294),(790,69217681669002059599462444),(791,99517413482644),(794,16040902830),(795,1144041314314805449),(805,6644285478),(842,14351864145614343290884),(843,995382389537726610),(844,14499438098204019703812),(845,81920126525522),(846,105565599039541),(847,14647012050793696116740),(848,14794586003383372529668),(849,14794766178158820032578),(850,14610172612439680614406),(851,15089733908562725355524),(852,1947304459941199242945950717706246),(855,3252489),(856,3318025),(857,3350793),(858,3219725),(859,14351918195407746891782),(860,14462598659850004201478),(861,14757800630218742456338),(862,14794640053176776130566),(863,136901681291329),(864,15089787958356128956422),(865,7600855791170697257094),(866,3252501),(869,3252503),(871,3219739),(873,486444291267928132),(874,15168061523),(875,486444291267928137),(879,3219749),(880,3252517),(883,3186983),(884,3252519),(885,3350823),(886,136904768757975),(888,3350827),(892,3219773),(896,3350845),(901,89070240825423),(903,3219781),(904,3252549),(907,3252551),(909,14631403655),(910,414377898519330841),(911,8560329705973257404578),(912,55531914240041),(913,1463722111738232862),(914,15053020595190753755202),(918,56628070391816),(920,3187055),(921,3219821),(922,14499618272979467206722),(923,216197523877076997),(924,900808995714924616),(928,774708206148550700),(930,756693807639068712),(931,139648849559684),(932,60480052248617),(933,1026909785281298532),(936,729668911339962396),(939,1035916984536039526),(940,963859390498111574),(941,954852191243370580),(945,810737003167514676),(953,436862909226819592),(956,864780198695960640),(958,123709890470023),(961,12483526709),(963,508962289740324937),(984,89070240825368),(987,4353895523839958892582),(1001,1116981777828708472),(1004,119860458913820),(1018,1008895386771816544),(1021,119860459012136),(1034,51682885672985),(1037,119860459044908),(1049,544758000333823975430472908932),(1052,119860459110452),(1063,837758600931737658),(1066,118780098020886115820675078),(1073,12483231802),(1076,119860996178004),(1079,119860459208768),(1089,8080516166485946712196),(1090,837765198806908986),(1091,8154447271713762754692),(1092,435807185773713841939580190773),(1094,64875347222550),(1096,990909029164671124),(1098,510089633756252594936701231238),(1100,92366292426792),(1101,125355600748584),(1103,7859155233203050152083),(1107,4501537037571811065906),(1109,995408229403304106),(1118,1022435876964696212),(1120,9777152703221035737092),(1122,62870636635070970534658181),(1124,106113610014769),(1125,125909316083791),(1126,94565315731500),(1128,14631403632),(1130,136354073247864),(1136,1769950940862922756),(1157,8449599696438547857609),(1158,51682885484566),(1159,62129319985199),(1160,531472590490353689),(1161,47834259308569),(1162,58337718294913013125521562),(1163,454914145604223049),(1164,1582186419313723367543556622385158),(1165,8301962670360853979270),(1166,71333670855769177309012108),(1167,7600927850414807957638),(1168,2150158270771006118228631549427716),(1169,99517749035029),(1170,120410953269398),(1171,193138594917351635189179219972),(1172,1026915284316102803),(1173,124259512238227),(1174,8707700969090300878988),(1175,75264155635161002522738824),(1176,108307600261140),(1177,118211795796118),(1178,53332622417945),(1179,3763523139640452431888),(1180,184665178854596613),(1181,14832058476),(1182,60480052051990),(1183,959366238378950813),(1184,193140408490553001469529890820),(1185,1148522365496639510),(1186,8781695141208057897161),(1187,531485236082262057),(1188,124259512524978),(1189,972895731307823254),(1190,2089023),(1191,8302007727800892760212),(1192,125908175700131),(1193,8560320693827207323812),(1194,15906611372),(1195,972886381230612566),(1196,2150158270771006118235229424582662),(1198,1044961020786139300),(1199,83021047152678),(1200,136904701681880),(1201,1067470223769706644),(1202,954858789118541908),(1203,8412530542063915925548),(1204,69218419556783805007446152),(1205,106115422715932),(1206,7859128224799693914259),(1207,436895897662758932),(1208,47834460618772),(1209,574473094970082794893887996036),(1210,990912329042010260),(1211,17114341563),(1212,1148524020402372762),(1213,927846538478362758),(1214,7600927858112328761478),(1215,64875347222566),(1217,3557064724),(1218,8560320698775009566884),(1219,8523368657784919367830),(1220,8560329707622390669481),(1221,986391134744920196),(1222,1062977070912282820),(1223,62266579594166224563601542),(1224,35666890761363059643064389),(1225,8707705472689861066915),(1226,564568667961439550270378352797),(1227,108307264643080),(1228,9408767325230800699526),(1229,131399223705680),(1230,8302025743848334500000),(1231,1022438076189417620),(1233,255045572327589054522597621764),(1234,66195588485396870957416580),(1235,531485236082286630),(1236,9408767324131020636294),(1237,1013430327178862752),(1238,123156845822017),(1239,10805764242),(1240,1062977070777532579),(1241,1040449725517078678),(1242,8707908163813708046537),(1243,959382182505381981),(1244,104466155413667),(1245,531476438915391510),(1246,35738288791561),(1247,91817140174870),(1248,193138595101796555179694358532),(1249,53332622319625),(1250,508966138030718993),(1251,59380540940324),(1252,14352044320389790793794),(1253,131403183644834),(1254,118761685827731),(1255,1013430875927609489),(1256,8560320698775009304709),(1257,124259244089522),(1258,1040457422299799716),(1259,193137991266184144307630505990),(1260,4482954797575102453441908524089478),(1261,56628070391844),(1262,7919255559),(1263,139652338229271),(1264,56629009989673),(1265,1040457422434017446),(1266,508960089106333704),(1267,3726625148993387438105),(1268,67627213692964),(1269,8560320698774203957381),(1270,328785314464317460),(1271,1121520016703406230),(1272,8707786537483153735837),(1273,8449626716386507464867),(1274,382851052867067929),(1275,8117490725474308169876),(1276,8707903660214080315556),(1277,328785314934104084),(1278,136904567357641),(1279,108308070047764),(1280,3578997135614385790996),(1281,454914145604149268),(1282,454911396825079828),(1283,17113997458),(1284,508962289807106084),(1285,508963389520060457),(1286,436884899660742676),(1288,486444290798067748),(1289,3579096243393221804052),(1290,486445391383535689),(1291,14610298737421724516418),(1292,508960090381426720),(1293,508960089106317320),(1294,3579051196402905620505),(1295,17047175324),(1296,1031423832416952468),(1297,50583374045204),(1298,164709626901478242404424218744664832917508),(1299,2292179709278148300181285718179856),(1300,8707786535833684967581),(1301,136904701575369),(1302,436899746758762521),(1303,4353895526038982172710),(1304,69823066983571452188663861),(1305,47832916967449),(1306,91812442480648),(1307,118211594469399),(1308,414377898519330836),(1309,1031448570488528965),(1310,69219341839916252242026516),(1311,55528894308372),(1312,959375034337828997),(1313,62129654865929),(1314,67626139820052),(1315,53332018872340),(1316,3286111874179291240596150509764612),(1317,104466155282579),(1318,454910297112125460),(1319,71636418769958504596865160),(1320,17047224373),(1321,139652809531549),(1322,17047175233),(1323,2324505948611653345288),(1324,7969952814327443783828),(1325,436889300727111688),(1326,64874743119894),(1327,973046562987099060803037364230),(1328,102816485245076),(1329,140193571446809),(1330,17047224349),(1331,127007687327907),(1332,486444291267665941),(1333,486442092244672532),(1334,13745237680136),(1335,130854770163776),(1336,47830433693704),(1337,531478088451285062),(1338,8117409653533988520083),(1339,1040434329870999715),(1341,140202229817542),(1342,118761685925911),(1344,554626153516774707917492453380),(1345,15301713965),(1346,531472590490353686),(1347,67626139820100),(1348,140200685731974),(1349,1013428676904353937),(1350,1148548753775804457),(1351,995415928669397190),(1353,7084036163647463489589),(1354,1148554809278390470),(1355,136903627808966),(1356,486444288650280980),(1357,1116998822541009069),(1358,50583374045252),(1359,212947450041573385342862540804),(1360,12483256432),(1361,1148524020402356384),(1362,102266661511220),(1363,59380138156052),(1364,6383294111765882896529),(1365,67077457846357),(1366,995415926924337330),(1367,6494033130150792765585),(1368,6174711875),(1369,1067476271821963476),(1370,869299743993724972),(1371,1026915276597567525),(1372,15905800284),(1373,56221544649715656646959237),(1374,454889953663721480),(1375,12483723329),(1376,70126147164364328548991108),(1377,75264155698213596261810308),(1378,24741763375112),(1379,508967237542289425),(1380,508966136889843753),(1381,69218936178207301413707815),(1382,139654688317504),(1383,414377899861377029),(1384,193138594917351632440735694852),(1385,1062976521022054601),(1386,140193571422233),(1387,4169401049959085973529),(1388,104466155479194),(1389,148379895306585960579731324446134734209028),(1390,1076422439858675760),(1391,8523427204579470934178),(1392,64875347271702),(1393,118761685434439),(1394,2292174757820739162940200003551238),(1395,184665178586120209),(1396,4169401049958951755801),(1397,136904768676041),(1398,136904701567177),(1399,9150400301163470823544),(1400,16644374593),(1401,118761685827607),(1402,14228635732),(1403,2271892346101135253292025345753104),(1404,454892702778335252),(1405,50583239294995),(1406,1121520017039089824),(1407,3025491222365064036371),(1408,184668477859241989),(1409,1582191371074175674986433171587076),(1410,328789163828871193),(1411,436871705521192977),(1412,223015834144247552600793854591651387413147440182951954),(1413,136904567349449),(1414,46732801245209),(1415,56631627399209),(1416,252563344724350988826827685894),(1417,109406776270916),(1418,19607857388476621329508677938717966340),(1419,1148522366168301616),(1420,1121526065091354788),(1421,436895898602283033),(1422,508967237542551600),(1423,436884902143983641),(1424,4169401045560502591513),(1425,1008892082800304153),(1426,2089071),(1427,486444291670253609),(1428,1677885447),(1429,990910679572963476),(1430,17113669695),(1431,105564995911839),(1432,124801818337316),(1433,106115355713581),(1434,53332421550100),(1435,62129588445220),(1436,954862087452139652),(1437,136904567431369),(1438,1044962122512515238),(1439,531476438915391558),(1440,8707908163811694518445),(1441,531457194978435094),(1442,119860459159610),(1443,67078128689211),(1444,64875145715737),(1445,52232909922324),(1446,427877700808679444),(1447,5704802324),(1448,382851050518061076),(1449,46734747738132),(1450,3615787041520936583203),(1451,973052910733325468065098907668),(1452,310774765319299077),(1453,62125561421832),(1454,8264956585624875040796),(1455,6510207008),(1456,1121514519011147974),(1457,869296994005762100),(1458,801729803912790148),(1459,508942496181854240),(1460,46734680629268),(1461,7583948848),(1462,2147688455),(1463,531481385576480803),(1464,436900847009046560),(1465,328785315336847385),(1466,4169292959168036372505),(1467,8264956587270854148140),(1468,153826074712310752356334116195437035700228),(1469,815240603533221912),(1470,26391030841349),(1471,584373592600742293711931859101),(1472,4645132367640791265311392336093242),(1473,59380406231075),(1474,1512804170622910521365),(1475,864785694038827049),(1476,193138595286318047908881178633),(1477,106115624075313),(1478,544987237797502998),(1479,184663529318678545),(1480,202684525636100104),(1481,391853302507372569),(1482,1765472083938951214),(1483,35665156537707409468235797),(1484,436896994557108244),(1485,508966138701799465),(1486,26391030816776),(1487,454889953395154949),(1488,12886278265),(1489,11275280449),(1490,1062975419295498403),(1491,1031449119036588164),(1492,64875145846825),(1493,35665156537706858974199828),(1494,2393517471826589274457704316928004),(1495,26391299301411),(1496,982944340239705695252302151686),(1497,124259512541362),(1498,564532698138107373520033136656),(1499,17614096571487847502423012084151386128),(1500,1062976521022021796),(1501,386269332112014665571836854288),(1502,7859150744447635071034),(1503,140194645164073),(1504,8449626689442029412372),(1505,7584186447),(1506,136904768757961),(1507,2089190),(1508,67077793349709),(1509,6510313551),(1510,67077793292365),(1511,53332153114644),(1512,136904768757973),(1513,4169292948172920094745),(1514,53328394526728),(1515,454910295165706265),(1516,76770700660638330011238416),(1518,50583642480708),(1519,220690126978818056),(1520,815241702440730736),(1521,531472588141281305),(1522,62129185767460),(1523,7248568412),(1524,122105640140007374858846224),(1525,454892702174224403),(1526,56629010063401),(1527,12886376507),(1528,17114644673),(1529,136904701550793),(1530,508967237810782253),(1531,508963389520125993),(1532,454910294360268805),(1533,51682885484569),(1534,495452589698629654),(1535,990910679707459780),(1536,62129185767492),(1537,1026942225304035460),(1538,2150175607069896720337866078683142),(1539,2048768509300306193827614299308036),(1540,508960090515644448),(1541,3579060203603771072537),(1542,8449356444876615106632),(1543,436884899660742664),(1544,531472589483565078),(1545,1026922977206050874),(1546,463918595744276488),(1547,116004986986516),(1548,9187550532425552830630),(1549,436895898602479641),(1550,436896998315434009),(1551,1148480033896603696),(1552,59380406648900),(1553,2150185509078721673959301611405318),(1554,53332622876704),(1555,1121524414749917334),(1556,328789163828887577),(1557,118781315505997179472887812),(1558,1765463836863447070),(1559,391840657452507144),(1560,51989713908682455394680964),(1561,7600927848764735201414),(1562,98531808189608669645176854),(1563,486444289657053225),(1564,140203236270255),(1565,16040902801),(1566,53331682893845),(1567,59380406312996),(1568,486444290798026772),(1569,59379802611732),(1570,65289853477488417613971589),(1571,990912328639144093),(1572,120960977117331),(1573,986377388634964054),(1574,8449626689441224106004),(1575,47834460299284),(1576,3578997148809330630676),(1577,7084364974254185283648),(1578,62129320009764),(1579,544758907139085341769740632196),(1580,1067478470241067140),(1581,8412530538214551486492),(1582,1148522370128240802),(1583,5050904368830875618624070145515621),(1584,12081004603),(1585,70126147105814232777859205),(1586,8449473569807235809324),(1587,1035953272715100322),(1588,68916741670855888258367620),(1589,7859155234852317593747),(1590,7785341243557791547526),(1591,140203370545351),(1592,17114644654),(1593,12885336088),(1594,12886376472),(1595,954875284611965077),(1596,8117553783565471350924),(1597,436889300592893960),(1598,4353895527688249614374),(1599,8117409651884117090444),(1600,118761685827763),(1601,64381941452015000288903220),(1602,8560320664682497744916),(1603,67077793423452),(1604,1040457421292904614),(1605,1117008714118381652),(1606,114912388489360),(1607,17047437516),(1608,463918595274252313),(1609,9371788251645749715076),(1610,628940037776913479627451900052),(1611,56628204609558),(1612,56628405936150),(1613,6899897516467008380936),(1614,486445391383207977),(1615,119988322805682997972582406),(1616,986392784549593245),(1617,6899875013320668119180),(1618,13540261456164526620678),(1619,184665178586136593),(1620,436871705521209361),(1621,8707655931444088512645),(1622,1031423832416870548),(1623,486444290798067732),(1624,7047448965910344532108),(1625,8449599694786998206597),(1626,6494042138999314997388),(1627,8117540287063730528404),(1628,869297544165146778),(1629,1148524020402372778),(1630,15090098717725802151940),(1631,50583239335955),(1632,414377900465627161),(1633,70428378556213192811683972),(1634,66498447125092136012382340),(1635,7969952822025367298181),(1636,207998410152006948694886785030),(1637,7859236301295347466380),(1639,62129185521700),(1640,125356405981249),(1641,91812442480676),(1642,98967321321512),(1645,8744788135113588580515),(1646,7859128224800969089181),(1647,123157382692929),(1648,7600977395508267212957),(1649,7600900826617349382285),(1650,7600927855912366137501),(1653,1008898681950707761),(1654,127007687401635),(1655,12886376560),(1656,12080128024),(1657,139650056618004),(1658,47832916992025),(1659,810740296265924657),(1660,8154415749261861322805),(1662,69219046881190300020400268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac4398bcf10e9 0x1eb4614886b125e 0x2e407282d310e2 0xb1c53082db0492) (w 0x165411282a903ee 0x31641908a7719ca 0xa2c6718cfd0176 0x115c0078015134a)) (q (w 0x26416482d918be 0x11441740b999c2 0xb6462f80b9108a 0xb2404c8a3119ca) (w 0x2bf45238800808b 0x5c5338499096a 0x2f407287fd0642 0xabc5308461058e))) (q (q (w 0x1143f682250552 0x29dc6728a310592 0x2ec67080990b2a 0x3c4d2828b19c6) (w 0x18f2022c321002a 0x1a2c46c40b98902 0x197c27a42c988ee 0xc5408e833e85a7)) (q (w 0xc2e063833e85b3 0x6321a0c22d1955 0x8e4530442b84a2 0x7be0f78260888b) (w 0x8a411e84ad0781 0x11de64f8a1688cf 0x2a62263c16316a1 0x1aac0324633841a)))) (q (q (q (w 0x9cc34a8481090e 0x15ba372cbaf0c8e 0xd82402c16702c6 0x249c19f4843922a) (w 0x228e0b882ae9103 0x1b8e00486e3042d 0x27d246cc3011111 0x11242b849018796)) (q (w 0xf7c26f49158ade 0xe423283ec92b7 0x15042578c469303 0x193e3278af89343) (w 0x33024d2c4f91215 0xf426c49f58c9a 0x27d44734a0f89ae 0xdfc1bb87ce93eb))) (q (q (w 0x8ec1f485b89463 0x43c1f384de94f3 0x29e630d8a7894ff 0x2a461bb837d1021) (w 0x3944738a4711f1 0x60c0bf85430a82 0x5541b182891866 0x292c3a3807d191e)) (q (w 0x19343d0837f0fd2 0x2be634782c91372 0x60c291854313e9 0x1fa403c8c8f02aa) (w 0xeb43d0837f0146 0x2be41cb83950726 0x27d616483250696 0xaa4455803b030d))))) (q (q (q (q (w 0x258c4734af980fe 0x198c0fc803b161a 0xd7c44a82a9055a 0x292c3a3807f0f42) (w 0x193a4b1c2c91372 0x2c640bf88ff01ca 0x247c14e8299029a 0x258c1448c330762)) (q (w 0x19bc3f4890300fe 0xd2c40587a106fe 0x1a3c16489f5064a 0x30c22a8182853b) (w 0x193e21d807102a2 0x5fc230803b04d5 0x193c57c835b0306 0x240c4788ce515da))) (q (q (w 0x19bc33887e900f2 0xeac3d0837f12fa 0x27d414e8397075a 0xa7616483250696) (w 0x5fc0c3851d02b9 0x258e1b888628c9f 0x20aa14ec673053a 0x25dc431497d86fa)) (q (w 0xa744be89f586e2 0xa7633983250696 0x21e257ec67110e5 0xddc57e4b518cde) (w 0x2f6e2978916979f 0xddc43a8c1b10e1 0x1934376867709f6 0x19bc13a85df179e)))) (q (q (q (w 0x246a13ac29d0692 0xb24051429d8592 0x1936164898e8147 0x26a248dc2c91331) (w 0xb244bd498f8592 0x6e164801a92f7 0x247a44ac2c91129 0xb2400c491f8592)) (q (w 0x4616480108033 0x30ca4ccc2c916fd 0xb2463149a98592 0x1b0e16486c296ff) (w 0x336a05dc2c90175 0xb2417f4bcf8592 0x266164809885ff 0x2692022c2c90089))) (q (q (w 0x14542af42c98952 0xc8c3fa49a58ae6 0x18446328b189867 0x2adc3f54c598bfa) (w 0x254c33242118422 0x317e29184de956f 0x2ade0f881e7156d 0x4f262fc3c518bd)) (q (w 0xa742bc4c63832a 0x327e4f3882298cb 0x28a655c67313e9 0x14c2784c3b9876) (w 0x13e42764ccd809e 0x336600d873899af 0x137a5f7cbef1095 0x182443d4cdb87c2)))))) (q (q (q (q (q (w 0x29fe2a58a7e99c3 0x338e1f2861b0b71 0xef2672c44f0d11 0x339e38d80190036) (w 0x1f7a674c3eb07ca 0x6c3fa4cfb86fe 0x242267ec0190022 0x267267fc2750cd6)) (q (w 0x33fa4cec5450a06 0x32dc2bf49f593ea 0x67405981d4996f 0x21f20eac181030a) (w 0x6213ac27506ee 0x16d267fc54b0a86 0x19ac13a4d0199d2 0x2b8e08c8ae284eb))) (q (q (w 0x2fba681c37710e1 0x188c05c4bef86ee 0x34161b888568173 0x341e009800b0ead) (w 0x173a5f7c32517dd 0x1f9a23ac5d508ea 0x9d22eac37f03a2 0x100a13ac66b13ea)) (q (w 0x17a4201441b8836 0xbbc58e49f58bbe 0x342e30487e09a13 0x2cf25e2c5dd1789) (w 0x27646234b3d8bae 0x343600c87b093b3 0x2352639c27518e5 0x9d43e24d0f8c36)))) (q (q (q (w 0x16da639cc731956 0x344e1f58d118476 0x1f0a68ac45b0a99 0x343213acc7304ea) (w 0x16d2639c0110036 0x19ac13a4d0d807a 0x42c0898b6484eb 0x150c2a588389a2f)) (q (w 0xf2c0bd8a029a33 0xddc1bc880c82f7 0x12c54287889407 0x11b45884d1b808e) (w 0x8a411e87789623 0x193c0d1817e9a3b 0x54455480a28c9f 0x1b640e04aa98026))) (q (q (w 0x8f411487f48383 0x347e1bd87e88db3 0x1de2419c3c11065 0x1fd2690c2210462) (w 0x1f2a691c2210462 0x31c274436786ce 0x2c42b84d258946 0x34a628f84b49a4f)) (q (w 0x34ae634803f09b5 0x1d1268ecd1d0665 0x205a696c23d0452 0x3452697c8230796) (w 0x61c0bf80410a3a 0xf4c2d24d1580fa 0x98615982609a63 0xcec19e8125124d))))) (q (q (q (q (w 0x349e0568d268567 0x174400781e71585 0x1992699c5910e3e 0x79c16a4d358636) (w 0x169a0f3c5d10b9a 0x1b1c07f42d588a2 0x67c1d044518d42 0xe862eb8d32833f)) (q (w 0x632699c03907dd 0xcca69bc0470092 0x2df40324d39846e 0x198c53e833c9a77) (w 0x83c6984a7d861a 0x34f604b80809a63 0x269a4c9c2251325 0x2b8c49e49a784a2))) (q (q (w 0x67a571c2510b8e 0x10041d0419f859e 0x68e0d1815a9a7f 0x4a257dc0ef15f5) (w 0x203a6a0c49b093e 0xc843324d4386d6 0xd7c0d183649a8b 0xf0453f80108347)) (q (w 0x2ee05d84ab095a 0x15323dbc3f70f6d 0x60403f829f110e 0xbec6514a7f82fe) (w 0x3be077814a9a8f 0x15ca0a5c0fd0429 0x35260df83a90162 0xfea6a5c1d904b1)))) (q (q (q (w 0x1d3408d4d4d8e2a 0x35366a68a848237 0x136a6a7c1f914c1 0xf7c52c846788ce) (w 0xf7c23389d49aa3 0x354e304890688cf 0x16e42d883e3174d 0x113416a4ba78bc6)) (q (w 0x27fe4ff85b885ab 0x19a6aac6a70e85 0x15ca6abc6990d5a 0x4fa296c52d08fe) (w 0x270c09e4d5980ae 0x19c359872e9387 0x2ac5b4840f0916 0x356e2648573027e))) (q (q (w 0x3ec59a8cbf08ed 0x9e0138d5a88ef 0x2eb26aec31b06bd 0xc7c3a04d5f91c2) (w 0x358e17983a89ac3 0x114083810d0e89 0x726b2c7c70fd6 0x4341d94d67821a)) (q (w 0x359a6b4c7d1020e 0x93c5c44d67820e 0x2dee0228b7a9ad7 0x3562577c04515dd) (w 0x2bbc3f34d5981f2 0xe41f64aef9052 0x35be01684c89adb 0x38c03f84b30031))))))) (q (q (q (q (q (q (w 0x7560a881d518fe 0x1ae24d8c2291361 0x8943a24d718372 0x1d026b9c7eb046e) (w 0x35cc11582210462 0x34b61198d2c9ae7 0x17061db83bb0b81 0x35d6114823d0039)) (q (w 0x209c11b82250039 0x15042a480189aef 0x35ee03c864c9af3 0x5446bc8c7f0302) (w 0x298411b87571afb 0x26604c8d07028a 0x740a2c0131af9 0x1d5e6b38a61046e))) (q (q (w 0x341e0a88d790301 0x60403e81510ec5 0x60a6b3c045030e 0xeec2d04d7d853a) (w 0x5143a54d7f876a 0x11462d8a61046e 0x316e18d87e11046 0x29826c0c123103d)) (q (w 0x5146b94d839aca 0x51618d8d651b06 0x1d5e18d80450ead 0xc6c3f180991049) (w 0x209611b8a608133 0x25826c2c1510305 0x33626c3cd3f09fe 0x35c266cc0190022)))) (q (q (q (w 0x3e46034d71835a 0xf2c62085a101d6 0x2b0430d80109b13 0x186c41c4d8b8b62) (w 0x1d8c4c5892a9b1b 0x184c344492b8ede 0x1d5c4304d8f8a6e 0x1d5e1bc836b104e)) (q (w 0x1f926c8c09910bd 0xcf23abc37b0eae 0x18ec20b4d9391c2 0x36562c383cb0b42) (w 0x34ca0f7c2cd03dd 0xc7466e4d3388be 0x25fe13a897e99bb 0x27ca446c2751119))) (q (q (w 0x176c4c449f38b26 0x2c460258b109313 0x32da6cbc27514b9 0x9940024cb78a8a) (w 0x32560228c94800b 0x1eda603c3bb180d 0x25c15047b78cda 0xace33882b28543)) (q (w 0x358a4d3c66f134d 0x3f42f54d63837e 0x2b8e3378ae28bd7 0x68a150c43d0541) (w 0x127428c4d998516 0x245c29b8d889b37 0x34345604d898c12 0x6c5b24d0d8666))))) (q (q (q (q (w 0x3846944d9d8022 0x367e14381f69a53 0x2bbc6d0c22b14c1 0x148c5114da39052) (w 0x369e0fa85969b4b 0x2aba2a9c4fd0aa5 0x5441ad81170076 0x2abe30985a0822f)) (q (w 0x36a6089810b0f61 0xde43d584450f4d 0x33fc0ea4dab86d6 0x42408787b09b5b) (w 0x36c601f83bc9b5f 0xef26d9c0450109 0x36d626b8a0f0212 0x1d424a7c547129e))) (q (q (w 0x283c62b4db78226 0x141405d894e98af 0x28ca05dc0450ede 0x43c3fa494f9822) (w 0x43c0c34c118212 0x36d66da84d89b73 0x1fd24a7c123129d 0x35f26ddc1130216)) (q (w 0x181c3924dbd80fe 0xc6c49f46178c2e 0x144e2898ce89b7f 0x13d46e0c0dd0a41) (w 0x1f7464887e29b87 0x177e2ef86769b8b 0x315a067c0cf0271 0x339a6e3c65f0b2a)))) (q (q (q (w 0x283e50784d707b6 0x632673c5931a2d 0x8ac1a94dc98b7e 0x95c12a89c09b97) (w 0x1ec26e6c33b067a 0x2f726e7c0130016 0x2dec3d54bdd8a52 0xde41b587a30f4e)) (q (w 0xe8c63a8dab06f6 0x117e22f8d6c96f7 0x35f263ac3791a85 0x32841b2807d059e) (w 0x1dbc32f86631256 0x341a167c155008a 0x4c0838c7f1af6 0x2b6c2d0492b8636))) (q (q (w 0x2b6e5ee8c070b4a 0x350e3e58d671019 0x292c6b6cd731b05 0xd1c6d14d7b8f8e) (w 0x19ec2948d9a9afb 0x35ee6be8d7a9b37 0x19926bec3471001 0x12d44e58dab83ea)) (q (w 0x3284525868d06be 0x374618d87c9096b 0x1e26447878912b1 0x374e086823d0665) (w 0x3940868a230eb1 0x1d1c08688249bab 0x20ac3f489b91496 0xde41bd8385129a)))))) (q (q (q (q (q (w 0x34e60868d389baf 0x218a6ecc669167d 0x108c4284ddb86d6 0xf1420483f500aa) (w 0x48c54e8913027a 0x12dc28588590936 0x22fa6eec4790ce6 0x253452a4b3f967e)) (q (w 0x343c4144dd79bae 0x1e2645f87889a1f 0x15da131c18f04c5 0x375e1d18dd7129a) (w 0x377e3c681bd16d9 0x230c6f0c1bd16bd 0x367600c8d9c9bc7 0x36726f2c49d0985))) (q (q (w 0xb4431a4d9d8e36 0x2cc6598866485a3 0x15ca6e5cdcb0665 0x14c45114de7890e) (w 0x17a45754de981ea 0x37b62478d9c9bd7 0x36726f7c27906a5 0x172c61d4df18a82)) (q (w 0xe7c1ce868b00a6 0x1bb634786ed152a 0x341c525839d0539 0x11469c8759020e) (w 0x100a61dc31b0f16 0x24aa683cb3b1b0e 0xd2a495c1511af2 0x37ce28486770bd2)))) (q (q (q (w 0x361c3ea8a951b89 0x2a563e38b3b1a0e 0x370a4a7c671129d 0x106c27a4d07895e) (w 0x370e24c84f48837 0x30d2627c0f5189d 0x301c50b811f0e2e 0x2e360918b8c823f)) (q (w 0x1faa61ac5bb0c69 0x37d640f88171922 0x319e02284b118cd 0xc6c3e387eb1ada) (w 0x5ee0fc817a9bef 0x14bc62880e50666 0x1a411680409bf3 0xdec6d18af080d3))) (q (q (w 0x368e1b5886306f2 0x1fac6c182391bed 0x26b459088269bef 0x314439c4dfb9bae) (w 0x2862628c0e5020e 0x1fdc6fec1bd0a5e 0x35f61a38d7d100e 0x1140318b5d1935)) (q (w 0x326e3ef88b119d6 0x375c5908df911f5 0x37fe59088b49bf3 0x34e462884451bf2) (w 0x37e618d8dd7008a 0x375c700cb210fc9 0x37ec64d8df91c07 0xde41bd86ed1afa))))) (q (q (q (q (w 0x5143f54c9b868e 0x215426241458f8e 0x9346978df99ae2 0x9c409e8d3f049e) (w 0x126c09180631b22 0x204c40b88191bea 0xbbc25b881f0ed2 0x316c42a8a4c9a5f)) (q (w 0x93c1268d3f1ae2 0x18c1388d91027a 0x1ce424d81231922 0x30ec22183b30e16) (w 0x12dc0228d391256 0x51469782ef0636 0x93c1268df8949b 0x316c138813d0796))) (q (q (w 0x2a5424d812300c6 0x1d843eb87dd0faa 0x5141778a4d0fa2 0xde41bd84b70eae) (w 0x29fa526c34706d6 0x29840a8813d0352 0x23a45ae87f50246 0x1141bd84b70f1e)) (q (w 0x23ea474c31b1a72 0x2c84530844502f6 0x18c474852f18a2 0xc6c69c80451bae) (w 0x22c20bdc3791bf6 0x5ee6eb817b1bfe 0x35f40bd8e030fbd 0x5ee64d8a4d06f6)))) (q (q (q (w 0x5414e8a8b0145 0x37443a0839d073e 0x218c1bc837b096e 0x148c62148e986d6) (w 0x2a2e091842a949b 0x41c08688e91876 0x7e419985091bae 0x5145e2809913b6)) (q (w 0xde41bd8da3068e 0x23a61b588630636 0x2644748a8b0fb9 0x1bb40a28bc505de) (w 0xde41bd8dd70eae 0x218c6d1817b068e 0x2bb46fb409986d6 0x23a61bc8dfa8eaf))) (q (q (w 0x2dc2cb8c03125d 0x7545548665017e 0xe741cf84450962 0x1a3c5ae87f5131e) (w 0xc6c69c80450f1e 0x319c590801c925f 0x1146eb8b0b15da 0x12dc1d18d39125e)) (q (w 0xc6c0bd88e906f6 0x2a2e70087de925f 0x1d5c1bd8dd7125e 0x5ec1a3837906f6) (w 0x2641b588631b46 0x10941fa894e8eaf 0x6422d84050cea 0x2fc05b80e30966)))))))) (q (q (q (q (q (q (q (w 0xe7c4c78a7f0262 0x1ffc69c815103aa 0x35b46c18d651af6 0xe8c3b387c70fd6) (w 0xde41bd8dd7096e 0x368c0bd831b068e 0x2643ab836b10c6 0x54410f8a7e816f)) (q (w 0x33ac5ae87f514c2 0xdec6eb84b70f1e 0x23a469c8045068e 0x249c0c640e38636) (w 0x156c4c780f9014a 0x20540628a4b1446 0x1e64476801d0246 0x1146eb889d119e))) (q (q (w 0x14bc18d88e91a72 0x27a4344417b81c6 0x38c590817a83ab 0xdec6eb8a8b1bae) (w 0x218c04c8757016e 0x269a04ccda306d6 0x17f462140b7964a 0x37f46f5883481c7)) (q (w 0x211455f86ed107e 0x311a0bdccd506ee 0x361210fc541059e 0x29e46a38763053a) (w 0x8bc41c854900fe 0xb3e022876f0bca 0x292c00c839d1b79 0x15ea202c1511af2)))) (q (q (q (w 0xac430e84570a92 0x8b403e8d47053a 0xc0c4c7868e8967 0xb3c20287630966) (w 0x87e022876f043e 0x20d410f8dfd107d 0xdec3e58a03157e 0xfea10fc377108a)) (q (w 0x364c38a86b904ae 0x156c07c894f031a 0x14bc6b188151446 0x87c2038df3107e) (w 0x5ec41e81230ce2 0x1db46eb83a319aa 0xddc4228831106e 0x5ec132834a82f7))) (q (q (w 0x2641bb88470746 0x5ee1cf81308133 0x1174462816b00d1 0x28c181834108ae) (w 0xa2441c814d00fa 0xd7c65083610ec6 0x1a6022876f1496 0x5410fc3790e81)) (q (w 0x15ea167c0130016 0xb3c14e898f1bda 0x1a3c1ce89a10636 0x316c4c486348683) (w 0x1ce426283cb078a 0x29ec27a84fd0932 0x24ac07283bf025a 0x1141158d3914c2))))) (q (q (q (q (w 0xe741cf83410522 0xc6c0af868f0d16 0x10161ce8c648683 0x263c20289cf0a19) (w 0x12d4167839d053a 0xc6c04c8673096e 0x946aa855c853b 0x25c45a583150626)) (q (w 0x2e34519813b169a 0x35a407284430246 0x34e461d8a611256 0xd0414e80450456) (w 0x158c18d815f1bae 0x15246f8429d8132 0x1b5214ec31b053a 0xf141f884c50b26))) (q (q (w 0xc543714341896e 0x9941bc8d7287e3 0x110e5d18098880b 0x291c4d6429d853a) (w 0x15c4091855e8967 0x5ac3a180c308f2 0xd94360898f02e2 0xcec0fa82b506be)) (q (w 0x12cc24c865b0cca 0xb6c054812100aa 0xea4506813f166a 0x87c3358ddf1bc6) (w 0x375c072810d020e 0x6f416780990636 0x2cc0c04171935a 0xe7414640b3830a)))) (q (q (q (w 0x7d60a88a4b06ca 0x5c41998221080a 0x31720b8c4430636 0x370c6ea421f83d2) (w 0x394027852f0986 0xccc5b287f5077e 0x34e4022822b0be6 0x19cc1d183530636)) (q (w 0x5c614e81710132 0x4fc012863b1ab5 0x14bc2b984c91886 0x2aac31d82f6853b) (w 0x364c15a86550dea 0xb3e335818d067a 0x26433983a3069d 0x289c0c6417182e2))) (q (q (w 0xcec470872885ef 0x110e51383d30912 0xd3a259c4f50f15 0x1b8c61f44b58ce6) (w 0x2e0460946d58626 0x126427e84ee8ddb 0x16426288510e87 0x218417089c1004a)) (q (w 0x46409189bd10b2 0x3940eb8139027e 0x21342f98333109e 0x10a46eb83a910a6) (w 0x32c455d475786d6 0xea416d875700fa 0x1d5e347822b1bae 0x2ecc462cbcf0b6d)))))) (q (q (q (q (q (w 0x2144657885d0b26 0xbda1a0c4fd0682 0x21642868123080e 0x14dc23c857f0682) (w 0x1bb462186470a46 0xccc42780e510c2 0x8ac33984b70be6 0x110a17bc4290ac6)) (q (w 0x19ac6578c4116d2 0x43432743418c8e 0xe9c2f982f700fa 0x1d5c0d481ad0372) (w 0x1a3c11580991bae 0xffc42f42f786d6 0x29f46e684f50a22 0x214c426830d0cc6))) (q (q (w 0x3e416781190666 0x15cc14e8ddd01ca 0x6f429783a91a92 0x99411582f710b6) (w 0xa443398dd7096e 0xdac335884d0ee2 0x19cc1d183530132 0x5c463a8abf0132)) (q (w 0xb3e2a987d482e3 0x9243f185db04f5 0x32bc19d8dcd0fc2 0x19ac3e8894111c2) (w 0x1f5c35c805504ca 0x1d0c26242f78ec2 0xbdc02c80250faa 0x12540a38d9b0c4e)))) (q (q (q (w 0xb8435e873f0da2 0x47409187dd0fca 0x4e44de81190242 0x1f5c3b087d1027e) (w 0x375c1d482db0ac6 0xb3a17bc09906f6 0x4d44e087e31b2a 0xcf46e687dd0232)) (q (w 0xb8430486d51466 0x11143f087e505e6 0xbdc07280eb01f2 0x1f441aa8dd70752) (w 0x26433587d70ec2 0xde43e4822b04ca 0x3432167c37b0f96 0x1f84179c5910bb6))) (q (q (w 0x7643f1860b0aa6 0xcec6e684951b36 0x1b3c470873f028e 0x12dc6b886bd1382) (w 0x1f5c3b087d11bae 0xde43e4822b0ac6 0x47408c81b9035a 0xbde1bd81230fba)) (q (w 0x14a419d831316f1 0x191c62182c316d2 0x243c3f144438c7e 0x342c5e085810b22) (w 0x375c17b84430c4f 0x1f2411587610fa2 0x6e40d6837b06f2 0xba17bc11d074e))))) (q (q (q (q (w 0x122410c8073079a 0xc323834116d2 0x18043078bba8007 0x51c24a8d9b0006) (w 0x1b3c36f873f0e4e 0x35c435e86b70d6a 0x1d843e883791bae 0x6e40d6837b0fae)) (q (w 0x154c1794003874e 0xd0431487e10fc6 0xbdc00186270c7e 0x47409181370fba) (w 0x1f446eb84b70232 0x158c04c866b0ec2 0xde43e4822b04ca 0x6e40d6837b0f96))) (q (q (w 0xaec2fd4003874e 0x24846c98b791ae2 0x13142948687004a 0xc541898bcd0986) (w 0x4ec32a86590cb6 0x1f94001818d067a 0x1d843e883551bae 0x19ac3e5831b0fae)) (q (w 0xb3c0dc81ad0132 0x182436a400386f6 0x111419e87e10fca 0x39407580f90266) (w 0x375c13282cf0006 0x1f243e587610fa2 0x2641bd866b06f2 0xbe0728a608007)))) (q (q (q (w 0x2c8c3ef83a9053a 0x2e8c132822b0006 0xde43e487cb1bae 0xe8c518809906f6) (w 0xdac3e6400382e2 0xc04cc37b00e7 0x9e44d8400382e2 0x1a603487ec828f)) (q (w 0x28a0b8c413102d 0xd920d6c92d00f2 0x29fc0a88a4b033e 0x41c2f981511256) (w 0x20ac0228d390e8e 0x1e8425b83a306f2 0x1d1a0cfc0030636 0x347a0dcc10d020e))) (q (q (w 0xc52a8003033e 0xe00183a30aee 0x280a0cfc3791051 0xde43f54219868e) (w 0x67e0cf821904f3 0xc6c696822903e9 0x150c40d41f59b7e 0x26ac46a42198a96)) (q (w 0x152c2a18cfc853b 0x19dc4fa8a968577 0x141c4fe42cf89f6 0xbde1bb884685e7) (w 0x182446f43419b46 0xc1a3883a874f 0x1ff41a083a31a06 0x6740bf44438006))))))) (q (q (q (q (q (q (w 0x320a2a9c0dd025a 0xaa22bbc0451496 0x351c0c2835d0d86 0x20cc6b3822d00fa) (w 0x292c2bb8d1900d2 0x1f2a034c76f008a 0x20fc05d857786f6 0xd1c167883d0672)) (q (w 0x110c35f8341033e 0x346405940bb8682 0x31ac3b1433986b6 0x1e419c82a9045a) (w 0xe7c4c781310606 0x15dc3b7804500d2 0x110c0cf8347059e 0x1afc05d80e50682))) (q (q (w 0x19f443140698682 0x1f452080408177 0x1a61bb8068859f 0x36b219cc54318f1) (w 0x339c222435b8646 0xdec3e345778636 0x345c4a48d988bf7 0x11142bb8dbf0216)) (q (w 0xd6a2bbc31b0472 0x57c0888d6d028a 0x67c1d185fb0522 0x1a466a80690886) (w 0xde440e40699bb6 0x139a0cfc003028b 0xe1c51944438a2a 0xee427445fb8622)))) (q (q (q (w 0x1cac2444627876e 0x1afe059864c8d6b 0x16040fc8be51045 0x1f243328dbf03ea) (w 0x209c63a837b0636 0x280c0cf84a906f2 0x292c0bd889e83eb 0x4446df840502a2)) (q (w 0x31d41bc837b0f92 0x5ee0cf81f51406 0x67e2388ca50c55 0x31f20fac3c50bf1) (w 0x63c63144058cce 0x1b0e3348a2e8c57 0x572367c1971119 0xefa36ac4ad0956))) (q (q (w 0x1b7e4ea8229047a 0x2044376c3731095 0x87c1af474398ea 0x1d5e11483c0843f) (w 0x61c36a80371a79 0x8f43ab46d58302 0x1f8e1c38bec8eaf 0x21dc40882090fe1)) (q (w 0x23a6132817a90bf 0x10341fd825100cd 0x40c19f84a31226 0x4f4313802111c2) (w 0x19a41bb81230272 0x15cc1bd80030abe 0x1b1435787170d72 0x2db435e873f0d4a))))) (q (q (q (q (w 0x6f42b7819916be 0x334065865c881b 0x4e409e80210206 0x189e0858a608197) (w 0x275a1adc10906b5 0x13ec5ff46af8582 0x1c3439885609257 0xe043e7470d87aa)) (q (w 0x1de411288110222 0x1002398c03b0216 0x2fcc43c492d89f6 0xc3e2487990d6) (w 0xa2465c492f91ce 0x1d432749a19352 0x3600683971236 0x191203acdbf0f45))) (q (q (w 0x62327c42508f2 0x14146c349bd9942 0xc7462b49cf92c2 0x1e9a4fac4a90cca) (w 0xb443464a0d808a 0x16ec5e342d186be 0x28be388872a944f 0x29e633c86030d11)) (q (w 0x29ee17882df12b1 0xd8253ec67d1095 0x2cb45fe40d781ae 0x2e224a7c123129e) (w 0x10ac4d3833f058a 0x3e45674a7f84a2 0xc445a488809517 0x17452f87149103)))) (q (q (q (w 0x93c0cc8b1107f6 0xcfc519824d04a2 0x48c24d84e9102a 0x2584265866494bf) (w 0x4841c844cb8b22 0x17c3b94a9592fe 0x2aa633e865c8ee7 0x9c255dc61b10dd)) (q (w 0x99c6a54acf85e2 0xef41e084d684cf 0x1c6c00d80110032 0x283e32f8a0e9643) (w 0x1f2a4cec99d1641 0x21f2591c78306ea 0xddc3b742f785ee 0x211c2ea82f6969b))) (q (q (w 0x1234281829c85ef 0x35606a89ae853b 0xa7428182f70af9 0x2c8c431429d85ee) (w 0x17a41a5868f072e 0x267217bc29d17a2 0xbdc2a381d11356 0xa745e885e90696)) (q (w 0x654094429d8a06 0x1052094c33f0676 0x1ae423d869900b6 0x1af2030c06112b2) (w 0x47a17bc2df05e2 0x47e33485850b06 0x2a6223dc59113f1 0x175607d871d0d0e)))))) (q (q (q (q (q (w 0x1afe19181510d7d 0xcfc162812500c1 0x19642c585890c96 0x1b0c53985c70ab6) (w 0x19a412883f70f6e 0x1b0e128893680c3 0x1742b980b104e5 0x9941a9471d8376)) (q (w 0x267601583d68f6f 0x2aaa4d5c6730f6d 0xfdc4a749af8cfa 0xb41f88dcc929f) (w 0x160c33589c70b42 0x12b446283c087e3 0x2f3c5d248c58cbe 0x2d7e4d0818293f3))) (q (q (w 0x240a5b6c07d1b71 0x13344624903978e 0x14c451648c58956 0x111c39183d69703) (w 0x2e042078121004a 0x4e44b78b350ade 0x14c629880f5027e 0x4e2391c2b5126d)) (q (w 0x30aa0d5c1210356 0xfec5888715049e 0x2e060d88ca692df 0x4e413181911219) (w 0x5544bc4b898242 0xc6c65d4bc58636 0xce01980c2978f 0x2b225e8c2e70e6d)))) (q (q (q (w 0x6bc2b94be58c22 0x1d5439a86c10a66 0x191c2b082f10e9a 0x29ec08d4bed8c7a) (w 0x2b945f6860f0e6a 0x19ec29386888237 0x25b618f896c97db 0x1d525fec3850679)) (q (w 0xdc66246b38d66 0xce621e833902aa 0xcfc07b80e9124d 0xc3c13a8ca90276) (w 0x5b4156475597aa 0x300e4d489a10512 0x2682609ccff0301 0x14bc2a74c2b82d6))) (q (q (w 0x30ee3048c428a9f 0x8b46a34c478a5e 0x18245348c4698a3 0x24dc56b4a698a5e) (w 0x316e5a48b071752 0x317624382f10c8d 0x19844c5803d1a21 0x3196053841498c7)) (q (w 0xa3a592cb251a11 0xdec3a84c678036 0x31d614782aa98d7 0x31e6029804f1265) (w 0x1e6263ec9e70f25 0x7e45108793199e 0x150c38d4c83927e 0x125c2114c9b8a96))))) (q (q (q (q (w 0x4840d78138892f 0x20540918a12994b 0x8c0ec8a489427 0x1364042876f1306) (w 0x196c251833f0582 0x159c273890d0932 0x4e43a88965014e 0x2e645c48a130276)) (q (w 0x5400580130246 0x19ac04e809b012a 0x13c279490d8a46 0x182431e4a1380a6) (w 0x4c3478746994f 0x32c600a83850016 0x32e600189770eed 0x1b1c65c81670205))) (q (q (w 0x221409e80210d42 0xc5418885670e8e 0x28cc5fd8cf50626 0x26c04a877b0086) (w 0x1fd43c58123013a 0x32c400a800b0026 0x1fd4509878b121a 0x546e7800b0026)) (q (w 0x243637d83828207 0x1a2434f86a70c2e 0x10c32a83130622 0x3e456a877b0f02) (w 0x3ec001855701d6 0x20543a38de91446 0x1fd400a800b0026 0x373c081800b0026)))) (q (q (q (w 0x1a5c4ba4617802a 0x10a41cb836102b6 0x4c0af8375110a 0x27404d80950016) (w 0x17441fb890282b7 0x9044ad85ad0efe 0xccc4898c830686 0x13641e286630932)) (q (w 0x54005899f09be 0x1d4464d805300a2 0x373c005801302b6 0x26c30b8965002a) (w 0x56e3d08095013a 0x56c3b78a630e8d 0x5400580131b9e 0x3dc10a415b8eee))) (q (q (w 0x4f4010869e842b 0xe440dd87050272 0x1dec3c0804313ae 0x10361c4840c8483) (w 0x364c1d482b50d71 0x155c055840d031a 0x4f42b785730042 0x56c0de81270272)) (q (w 0x1dec3c080430246 0x373c00580130fea 0x49e081866b002a 0x13c43ad84991981) (w 0x2c02780131296 0x255a0adc053002a 0x49e029804f024e 0x29241ab84a301a5))))))))) (q (q (q (q (q (q (q (q (w 0x29c01181bd13ae 0x4ec09c82c103b2 0x48c5c48cf5067e 0xc3c4c1815b0f16) (w 0x1fd43c080430ede 0x546e7800b0026 0x56e07281030cd6 0x288c206c0850ea1)) (q (w 0x5400580131732 0x13c0ad895701ca 0x2c00987f500a6 0x49c08180151b9e) (w 0x1a9c02b862a8207 0x10c654824d0d4a 0x1c64160877b0f02 0x17fc2d141278e2e))) (q (q (w 0x96464481d90f26 0x1bac3cc81270ece 0x1e541fd87190e2e 0x14c028877b0f02) (w 0x5400580130fea 0x1682093c2c1080e 0x270a0adc9c7005a 0x846ab45ad8376)) (q (w 0x1dec02182630c56 0x1dbc1a187768c2f 0x4e44c18697837a 0x1a5a011c0210046) (w 0x8c09d813d01ee 0x1d9c2d686171492 0x13ac093825104aa 0x2c00987f5080e)))) (q (q (q (w 0x12842518657002a 0x28cc091833f0582 0x46a093c66b0cb6 0x1d9c3cc82510c02) (w 0x1a241b8876f0686 0x6f42b387770722 0x10c35e87070ef6 0x19a08dc7810582)) (q (w 0x4e409e8021124e 0x10c35b86ab0236 0x16b6160877b0f02 0x188c30bc6450f31) (w 0x4f405480ab0d26 0x49c2ad85ad0376 0x1284519833f070a 0x48c32d86530946))) (q (q (w 0x4c3fa8747080e 0x49e33580150016 0x2c00989430e8d 0x1e622d6c385002a) (w 0x179c4a080a90c9e 0x16fc12887670046 0x1e041ef85ad0582 0x156c2038053009a)) (q (w 0x1fd4093891309ce 0x143c285800b0026 0x48c339810309c2 0x16b600a8dcf0cd6) (w 0x250405480ab0c2d 0x101c3c082c10b7e 0x15cc0b380ca8b7f 0x185e05586c70272))))) (q (q (q (q (w 0x292435082411ae2 0xc5418888e1058a 0x24f432a830f0626 0x1d9c01185bf067e) (w 0x16b43c98a7f0b06 0x12dc3bd87810086 0x49c273855b1226 0x40c270850f0a16)) (q (w 0x19ac6e781230ce6 0x5400580130fea 0x18f422383d48483 0x16042ff80230b42) (w 0x178464485d10f26 0x14c028877b0f02 0x15c4b745ad880e 0x1e642d687671952))) (q (q (w 0x1c5c349870f0c46 0x9043ca83fb0e2a 0x101c3bd8043070a 0x156c4898747096e) (w 0x142c09384e70aae 0x19cc08184e10a1e 0x1fd43358dcf0246 0x90600a800b0026)) (q (w 0x16fe3bd87811ad5 0x1c5c38785ad0f31 0x95c3ca83fb0e2a 0x185a2d6c4070586) (w 0x8c52486a10376 0xc542df87670b5a 0x63432a86590626 0x10c1208a3319ea)))) (q (q (q (w 0x156c48984b70ef6 0x142c09384e70aae 0x19cc08184e10a1e 0x1fd43358dcf0246) (w 0x8e00a800b0026 0x33d4120c3430edd 0x90618782408b5b 0xb0408d867d13ad)) (q (w 0x10c2d68241067e 0x156c091866b0f02 0x6f43bb81bb0aae 0xb041288b108237) (w 0x48c3358a33067e 0xa3414f8cca8483 0x22145e28bc70e36 0x90418683110666))) (q (q (w 0x46c3b387550ede 0x6f40da87770ea2 0x8c09e81a90376 0x49c48984e70ab6) (w 0x26c04a877b0f02 0x101c2858123013a 0x40c270850f0e8e 0x19ac3fa8dcf0ce6)) (q (w 0x8e00a800b0026 0x33d419f83710d5d 0x6f4042876f061e 0x2e2409c87510376) (w 0x12dc01180e51732 0x10c27081230a16 0x4c3fa86730f02 0x546e781030016)))))) (q (q (q (q (q (w 0x31e43c540238cd6 0x8c08185110237 0x32c419e41278ce6 0x82c568428d8cd6) (w 0x46a14fc77b0f02 0xa5c31f411b8046 0xc0431187990ed6 0x1e841d8868d05b6)) (q (w 0xc9433983510a17 0x37322d6c3851306 0x179c48187930296 0x52e3bd87810bc2) (w 0x52c13d83ab0a15 0x16b44bf829f0ece 0x7e408d875b0a22 0x19cc028804d1306))) (q (q (w 0x6ec0d4866b0206 0x4c3fa81bd0eee 0x373c14681330016 0x278c3c9414b802a) (w 0x944568879517f2 0x1443bd878104de 0x195c2c48b56853f 0x1ae438c83f90b8a)) (q (w 0x94413882b70d82 0x1dec3c0804313c2 0x270415b82708a17 0x2fe40ff8927175a) (w 0x142c3ca89e30f26 0x2cd41a18767053e 0x1e0420384f90eb6 0x19ac08180510ef6)))) (q (q (q (w 0x6bc0dd80230f16 0x4c3fa81bd0eee 0x4dc099811d0016 0x1dbc00a8dcf051a) (w 0x24cc288414b8296 0x19cc029804f0296 0x52e011878b0206 0x2c14123872304dd)) (q (w 0x18c123428d80c6 0x142e4938b96853f 0x142a2d6c9770f41 0x1d9c38e8bad0332) (w 0x3e419981f90686 0x198c24c84c301ca 0x14bc6128cbf09ea 0x14c3bd8781009e))) (q (q (w 0x1ddc0a580230f16 0x19ac08d875b0006 0x2c00987f51b9e 0x305c27a414b802a) (w 0x3ec3c58053009e 0x46c3ad814b0ede 0x373c00580130fea 0xe0a08dc023002a)) (q (w 0x1bec34989cb0522 0x1ddc34f8bc7072e 0x1d6c0018b1b01f2 0x1dec021812709f2) (w 0x196c6e781030fea 0xc3c3b783150626 0x4c3a380230f16 0xc4444280150016))))) (q (q (q (q (w 0x26c04a809d0236 0x291c49989648087 0x1e2c08d865b0086 0x254029804f0046) (w 0x4c3fa809d0136 0x9ba011c0150016 0x2aaa021c26d0152 0x126c25940a98caa)) (q (w 0x40e029804f0932 0x243208dcc4f0ebd 0x1df401141278d3e 0x2c009811b0ea2) (w 0x2d043c9414b802a 0x17f430886090e82 0x12ce00a800b0026 0x1a4448183851b91))) (q (q (w 0x12cc31e86230ba6 0x15e42bd8479083a 0x5400580130e8e 0x143420f87990246) (w 0x13a40a585790af6 0x1d440e88dcf0246 0x5400580130236 0x12dc011866b0ce6)) (q (w 0x11ca08dc49b09c2 0xc3af414b88b2 0x2c08d8779083b 0x221208dc0150026) (w 0x26c04a83750b5a 0x52c2bd441f813a 0x130c0ae85230306 0x13cc0818c4b09fa)))) (q (q (q (w 0x14c027874712ee 0x46c3c5809b012a 0x107c3a8802303a2 0x1ddc0058013002a) (w 0x288448b879288b3 0x1dfc0c08c310a46 0x13d427e815d0cc6 0x25dc27981031896)) (q (w 0x2c02780130e8e 0x26c04a8053002a 0x116407281d10f16 0x4c3bb841f0ea2) (w 0x46c01180150016 0x13dc6664103883a 0x40c4b280230952 0x8e04a809d0136))) (q (q (w 0x26c04a89771109 0x2b546e7411b813a 0x8c3c58311002a 0x46e3bb87a10236) (w 0xd4c132817b0f41 0xe8c00a80851b96 0x10a400a801318d6 0x8c3c585fb0016)) (q (w 0x1d7c33981030236 0x4c1b8884e8047 0x8c3b780150016 0x46e2948de48207) (w 0x1e843bb89770205 0x5ee54d83b08207 0x8e0118b4d0205 0x27ba081c31b12f1))))))) (q (q (q (q (q (q (w 0x8c3ce8053009e 0x5744f88c30883b 0x1a3c1cb83ab075a 0x28fc07280f30ea2) (w 0x26c04a87930486 0xd143b78265087a 0x4c3d080230f3a 0x1d0220fc0150016)) (q (w 0x8141cb83ab18ea 0x1d6c586868d03f2 0x18d4648878b1296 0x1dbc20f89611206) (w 0x2c0278013068a 0x1e8404e8053002a 0x2a32102c0230f3a 0x18d4183884f0622))) (q (q (w 0x4c27d83a11206 0x27402980150016 0x8c3ce87a104ca 0x2632102c205080e) (w 0x1e5469f85d707ca 0x1e74102878b1922 0x107c20382650046 0x1d4464d89f6840b)) (q (w 0x4ec0d481b501ca 0x540058013027a 0x2f5c1a2876e8757 0x31c220fc0230f3a) (w 0x25420f896517e6 0x1e743d0809d0136 0x107e102877f0046 0x107c3c98ad318e1)))) (q (q (q (w 0x1e8404e82050efe 0x289c3a342058ebe 0x107e00a80130016 0x32da22cc123181d) (w 0x4f40d481b3081a 0x1e2c09184590f1e 0x18c029804f1296 0x1d7c00189650efe)) (q (w 0x4c00582050ef2 0x25404e809b002a 0x1fd422c878a881b 0x2c009850509f6) (w 0x2594011879d002a 0x25404e809b0006 0x1164206834a88b3 0x9943bf875f00c6))) (q (q (w 0x4c00582050ef2 0xe141d4440d802a 0x1fd431a81bd0d26 0x108c213848d0bba) (w 0xc4b283db0a0e 0x26c04a8053009a 0x2c0098747013a 0x1d7c011879d002a)) (q (w 0x8143bc82ef081a 0x1e6400a800b0026 0x8c1a4879c840b 0x81422cc767081b) (w 0x8c03487468967 0x142e00a800b0026 0x12cc286c7790ebe 0x540058013040a))))) (q (q (q (q (w 0x12ce6388746840b 0x99464883a10f29 0x101c011879d00a6 0xd1c5f287668b5b) (w 0x186c3b5837d0ede 0x120410280230f3a 0x5400580130fea 0x2f6c3298aaa8b7f)) (q (w 0x8142df87930bfa 0x5400580130fea 0x14459e45bf8f32 0x146011879d00a6) (w 0x1444818c9108b1 0x1d9c03183aa80a3 0x48c028861f081a 0x118422e892b0f16))) (q (q (w 0x26c2df8965040a 0x8c3ce8095013a 0x2c00987f50ebe 0x302c2854051802a) (w 0x5400580130ef2 0x24ac3c580510757 0x26c04a85bf12ca 0x1184011879d013a)) (q (w 0x4c3fa820508ba 0x1463af80150016 0x1dfc21285dd0965 0x54005801300a2) (w 0x1e7404e8053009a 0x81422b845d0046 0x134284842280a3 0x1174011879d00a6)))) (q (q (q (w 0x108e028820508ae 0x81422b84610ae9 0x16b463e420580a2 0xd241a287670ede) (w 0xc3bb80230f3a 0x54009800b0eb6 0x13fc6e7878b084b 0x1e7400a82050a0a)) (q (w 0x108c3bf80510046 0x8162dd85ec80a3 0x240a201c5bb0805 0x16ec2cb44238b22) (w 0x12ce2e4890288b3 0x240a285c5cd1205 0x173c48145918ba2 0x16b62ec89028b2f))) (q (q (w 0x240a2dfc5dd1205 0x176c48145c98bc2 0x173e2eb89028b9b 0x240a2e5c5cb1205) (w 0x18c448145958b2a 0xffe1ff89028ba3 0x240a12dc25b1205 0x97c481425d84ba)) (q (w 0x174e4b0890284bf 0x240a2ebc9871205 0x275448145d993c6 0x177653389028bb7) (w 0x240a2d9c5b31205 0x2bb448145e18c6e 0x17ee58c89028bdb 0x240a2ffcbb91205)))))) (q (q (q (q (q (w 0x306448146178e3e 0x18d65f989028c63 0x240a31bcadf1205 0x25144814645931a) (w 0x1a4e2dd8bf08c9f 0x240a34bcac31205 0x322448146ab9872 0x1bae53b89028d5f)) (q (w 0x240a383c9b31205 0x11d4481471b99da 0x1c7e4c4890288eb 0x240a391c5bb16a1) (w 0x684481475598b2 0xe861d089028343 0x240a3afcd3f1205 0x119c48141e783ce))) (q (q (w 0x1d9e515890288cf 0x240a3b5cdc71205 0x16ec6e245df8bbe 0x106e2dd841a8edf) (w 0xb4236fc6df1205 0x132c48142d18b76 0x11ee23d89028997 0x369a3bbc9cf1205)) (q (w 0x8c3ce45bb8b76 0x15d43be8c6a8ef7 0x101c028809508e6 0x54009800b0ef2) (w 0x16fc31a897288e7 0x11cc39c89fd083e 0x4c3bd8053009a 0x16fa20fc00b002a)))) (q (q (q (w 0x48c4b98d9704a2 0x2cec3ac8763053a 0x8c029841d068a 0x13420f87b10e8a) (w 0x54009800b0ef6 0x2c00a80130e8e 0x137c2a38750853b 0x259451f80e501e6)) (q (w 0xfbc1a2876313ce 0x27404d80950e96 0x1d1414e873900a2 0x2c3bd841f0f62) (w 0x1d621f7c0150026 0xfbc3bb8c9109e6 0x1d14029829d0e72 0x2c3bd804f0f62))) (q (q (w 0x103414ec0150026 0x4c14e82650a1a 0x1ec214ec0150016 0x14243ac8739084a) (w 0x4c14e84ff0a0a 0xa763bd80150016 0x126c1a28c1b0ec5 0x1de414e87f50ef6)) (q (w 0x27404d89650006 0x54009800b012a 0x13c1698ac087df 0x2c3bd8b0b00a6) (w 0x1ce4031824703f2 0x4c3ac877b1616 0xe8461380150016 0x1d14029804f1616))))) (q (q (q (q (w 0x543bd83ef0eb2 0x125a027c0130016 0xfcc4f387390a02 0xd143b1804f0e96) (w 0x1dec0288053009a 0xc3bc8745053a 0x25404e809b12ca 0x4c00583ef0eb2)) (q (w 0x2c00987b1002a 0xeac3ac404d802a 0x1dec02987b1152e 0x2c009829d0fea) (w 0x13e02683a3002a 0x218c1b883450ec5 0x1de43a3868f072e 0x4c3bd8023009e))) (q (q (w 0x1ec2011c00b002a 0x1fd43a282ef163e 0x54005801d053a 0x2c3a3894d0026) (w 0x1d8a027c013002a 0x13c3bc834514ba 0x1ec4091863504a2 0x31e43ac86710e8a)) (q (w 0x2c00980230e72 0x8e026877b002a 0x2c009840d0a19 0x2e0118265002a) (w 0x2d12009c2e70c7d 0xf0c21d84411a6a 0x1d8a00ac00b0782 0x561b5801506ee)))) (q (q (q (w 0x28a011c50709b5 0x2474144835d0542 0x5bc48f8af90562 0x1154230807d029a) (w 0xe9c471404d8016 0x1461fc8b6e809f 0x14e21185cf0b69 0x21ea04ac2091421)) (q (w 0x185a04dc86112ee 0x247c167409d8cea 0xfac01f80350c3e 0x28a14ec00b021e) (w 0x2c21f40a38016 0xb3e005864c8543 0x246a165c00b0595 0x2c4c743a78016))) (q (q (w 0xf0e005897a8757 0x10ea1f7c00b1111 0x2c44a43f38016 0x10760058886881b) (w 0x11021e0c00b0781 0x2c1de441f8016 0x1096005891e877b 0x220a21dc00b1315)) (q (w 0x2c5b2443f8016 0x11ce00589a88883 0x31b224bc00b1511 0x2c17f450d8016) (w 0x19360058d1685ff 0x20ca33ac00b13b1 0x2c6a8474b8016 0x1dee0058ba68eb3)))))))) (q (q (q (q (q (q (q (w 0x315a233c00b08cd 0x2c3b5477d8016 0x1dfe0058db48ed7 0x6b22bbc00b0aed) (w 0x2c46c41ad8016 0x36005800c8f03 0x27d23c5c00b1b61 0x2c4d0478f8016)) (q (w 0x1d5e00587568f27 0x2d7a35fc00b0d7d 0x2c46247958016 0x1e760058c028f33) (w 0x318a3d0c00b1855 0x126426e400b8016 0x260c09180e509ce 0x220e04d89069067))) (q (q (w 0xdf43f28045104d 0x1140d1488586fe 0x187a0d1c0170516 0x5c31783331aea) (w 0x9bc14982708c3f 0xffc48888ec910f 0x2214430488987ea 0x17c52d488586e2)) (q (w 0x3bc07e8c06912b 0x23161908c3281df 0x236614b82930c7d 0xec2481c2a106c1) (w 0x4b609681a5033a 0x4fc09d81b11381 0x246e1a1883e921b 0xea248ec4f90bad)))) (q (q (q (w 0x13ba170c2e10712 0x160433243a981ba 0x24ae2f781e6923f 0x1a2499c0030f79) (w 0x100c54b494384ca 0x252e1bd87de928b 0x119e36f810b08cd 0x1b7e18e831f0fe9)) (q (w 0x25262ca89490345 0x252a4abccdd1295 0x298411b87f506b6 0xdac43189571b76) (w 0xd1443a89ad10ea 0xd1443a435b8ce6 0xd6e1ad88dd0006 0x1ef24abc3811041))) (q (q (w 0x5343ca435b86b6 0x256e20684250536 0x1e545ae8c11022d 0x1e402281cd030e) (w 0x208208bc7df0542 0x26fc2c8496186fa 0xdcc42d49658246 0x25ce1888aa892df)) (q (w 0x13b24bcc5e713d5 0xd0c43a497b87fe 0x20fc4c4c9ad130f 0x2eac0e1498b92c2) (w 0x2ec46af88e1023a 0x2bc244872b0e52 0x4745bc41c38e6e 0x2c0c09c8087011a))))) (q (q (q (q (w 0x3945b4811b0386 0x1cdc0eb878d0666 0xb9c308863f17ca 0x230c410893f11ba) (w 0x20fc18e87df1126 0x200433587bd12c2 0xd6c47b89571316 0x101c47a8961107e)) (q (w 0x21d465d88f88387 0x7a41b989ad10b6 0x20fc18e88210386 0x27044f641c392c2) (w 0x230c449833301ca 0xb0c582820703f2 0x184431f806304e2 0x1ef45f2848505ce))) (q (q (w 0x75c4108961107e 0x7a64b0883f063a 0x24fc46e8003130d 0x200469189570fbe) (w 0xc740e188b103d2 0x20fc47a87bd002e 0xccc41f41c392c2 0xc6c4b741e992c2)) (q (w 0x20fc4108b5d03d2 0x20841c081c312c2 0x1b644f488f283d3 0x7e447c83971496) (w 0x9a43058b948e53 0x1a2431f85290116 0x230c44982e7193a 0xe043ef872903f2)))) (q (q (q (w 0xc43a837310b6 0x208430881e90f7a 0x1cae4b0883f11ea 0x2f9402e8bb10d69) (w 0x1b640628273179a 0xb9c3958b0511e6 0x1f7c39483431002 0x21d41b9838110b6)) (q (w 0x1ef4449878d0006 0x20fc47a88210c22 0x1ad60f481f912c2 0x176444f81890261) (w 0x31449481511502 0x70c35a88dd1b76 0x2ebc39b8b051162 0x9b4128824f0492))) (q (q (w 0x7a40fc827300ba 0x23d41738961107e 0x62640087bd1042 0x111c1ea8a2f0911) (w 0x624440885a8387 0x333c47986d9018a 0x2f9402e8ad10386 0x19ac39b826d04e6)) (q (w 0x2c1435a88c31126 0x7a40fc882105ce 0xd6c47b87bd1002 0x1f7c47a8961107e) (w 0x20fc4c488210702 0x174352418992c2 0x216a0f4cbb104e2 0xddc41f8dbf06d6)))))) (q (q (q (q (q (w 0x1ad64a5800311ba 0x62435a822b19bd 0xb3c0c046b58f7a 0x1fd40a88cff0166) (w 0xb3e0c48045118a 0x1b6623981771969 0xd0c394c371107d 0x304a395c6b510ea)) (q (w 0xaec5b6482182a2 0x304441087f5113f 0x21d418083ef11ba 0x1fd2458c189008a) (w 0x1e4c0a8816d18a2 0x252e0c4804508e6 0x20fc458834911ed 0x1cac42d894b0686))) (q (q (w 0x246c67d86b510ea 0x1f7a35ac6b510ea 0xbec051472b86ea 0xa844de42fb8606) (w 0x11403e80790fea 0x12fc56d48b18312 0x140d48a2501d6 0xa945c186890a46)) (q (w 0x19f45e683550c12 0x1b661d786d89237 0x1b6400285231479 0x1ad440080e516ba) (w 0xdd43ef867d06aa 0x6241ad88f711ba 0x147455985b68db3 0x3454002817f006a)))) (q (q (q (w 0x62403e86b51002 0xd43558472806b 0x108c36c8a210dbe 0x1ef448d88f316ee) (w 0xa4446188930f1a 0x6241b5887506aa 0x1ad440083750fbe 0x23d41ad88f711ba)) (q (w 0x12ec573827e806b 0x268c2e1865d0c4a 0x6a419f8d59023a 0x9441888ba91692) (w 0x230c3c687bd000a 0x19f45e6866706aa 0x23dc47a86b51002 0x2374294852306b6))) (q (q (w 0x4d408d827e8db3 0x9fe35a880100ba 0x1cfc24e84950a31 0x9fc13882f714f6) (w 0xcec19f83570246 0xc445d48b490c02 0x1b643de868904a2 0x23dc01a8667179a)) (q (w 0x230c449878d06b6 0x23d446e86b51002 0xd647c87290cfa 0x9fe0c4807f1161) (w 0x328a14cc2990819 0xd5e0e38473084a 0xd442d897711f1 0xd44998874806b))))) (q (q (q (q (w 0x227c167403591ba 0xb3a1adc0350312 0xdac42d8dbf046e 0x20fc1bd87df0222) (w 0x125601a818906ee 0x1f411d835706b5 0x6240228c11059e 0xaec01a42cf806a)) (q (w 0xd7a15dc37f0fbe 0x1e7414e82891122 0x256c5b681c708e6 0x9fc1ab8820853b) (w 0xa7446282430fea 0xb3c15d895b022e 0x1f7c42d80451822 0x624192837f06e2))) (q (q (w 0x125443a80350d6a 0x90e1e28cce822f 0x42c0fc8b7709ba 0x6241488627095a) (w 0x9fe08b883f006a 0xaee1458bc711f1 0x45c41f81890fea 0x9fe13f849510ea)) (q (w 0x752167c1131049 0x7e45bb835b8c12 0x9fc291829114c2 0xd408b883f059e) (w 0xaec6dd427f8312 0x125443a818904fe 0x9fe08b883f006a 0x20fc01a81110e55)))) (q (q (q (w 0xaee13f885b022e 0x22442db85231571 0x290228cc66107d6 0x1f7c4488b6d075e) (w 0x182434483750a46 0xccc36f851911e6 0xaec13f885b0cfa 0xd424a88750312)) (q (w 0x1a221d7c117107e 0x18241e284ad136e 0x8dc5bb8ccf0fea 0xaec31783af03f2) (w 0x20fc13f885b0cfa 0xd40c48291022e 0x24b433b403591ea 0x289c46b41178c6a))) (q (q (w 0x9fe09184ea8313 0xd24436806911ad 0xaee3da82650ce6 0x2cfa1d7c5090069) (w 0x9d431a88bb0bda 0x12560c4846f08da 0x11bc236827504fd 0xdfc3eb45098f6a)) (q (w 0x233c56b8035132a 0x11b427d84a90ba6 0x1fe424a88a90312 0x142445f87b50576) (w 0x11b456b88ce8a13 0x279c4638777006a 0x1ed445485091176 0x62415d84950ff2))))))) (w 0x11b42358414892b 0x22ec31a88a900c6 0x1ed424a886d0006 0xaee0c482bb0ff2))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,8117522257818525048873),(3,4501537034272000925731),(4,14942159955973048942596),(5,71335072952440015027544213),(6,77076142303920562069733509),(8,14631403653),(9,508967238280519721),(10,89070240825409),(12,14631403667),(13,14631403683),(14,89070240825456),(17,9187437930890198024340),(19,18611159562527035880692046929577803789),(23,102816485244949),(25,62870636617056572025176197),(26,1835104),(33,22542538801169),(34,102815948365981),(38,547231461933678811951114969221),(39,125358553538644),(40,98531808194111718644039715),(41,1121522214451314790),(48,2454426607009606120078737112637446),(50,9740205143287027277828),(51,9740205152083120300036),(52,1148483880039546905),(54,114910240514180),(55,109960827576452),(56,109962438189188),(57,102265050898460),(58,7859155248047395667992),(65,4501537032622934736915),(66,815240603533221972),(69,61026049794084),(73,14942214005766452543494),(74,3984951630217771065385),(76,12483526721),(77,140195249258554),(78,75263971176721964908953702),(80,102816283893919),(81,11678236816),(84,59380138156083),(89,990878240020267153),(91,140194645581865),(92,1076422440597069897),(93,12483256440),(101,45860840600734714172190577593195634710),(103,144130033160716307),(106,10805764245),(107,855786745484189843),(110,1269911),(113,130298302603284),(119,16783511628190224033852181723044028422),(128,81920864780373),(129,1148524020402397338),(139,1121523864859893862),(141,6107602964),(143,11053732454714251995808334837487724860887611260932),(147,10967429183056951874589259207106674692),(148,84024698282155181391151122),(149,995362043807137845),(150,106114684477586),(151,14362534034),(152,14362591383),(161,12080971897),(162,116559775957057),(163,8707894626623258173603),(164,53332488216599),(165,114912388055181),(173,486445391383642117),(184,7379472287107199107080),(185,121506639339669),(186,17114316911),(188,12953542768),(189,9150454359753705758880),(196,843855),(197,4501537032622934810643),(198,4161060886),(201,4501271293853754974231),(207,33854018603800831694340102),(208,1071982616738316390),(209,981887535050760355),(213,17044376592404),(214,71333486338787744800817309),(220,1144013822027341973),(224,119686017473725005375406096),(225,29017319088586640263872516),(234,59380406648868),(237,10773348927049614794756),(239,116561118134331),(241,125356808708154),(243,8560307172579944472678),(244,106179065583967591217347044093620367015942),(247,11476992167),(250,108309143969893),(258,1117020814115668071),(264,1026915284315185189),(266,454892702778204165),(268,995412627181248556),(269,1215534907998890583072978362745919069040459780),(271,9408695264337355702437),(287,1026919682631073957),(288,2454386985371972193389765124628496),(289,108309479464996),(291,56627600588808),(293,8117346603139205333137),(300,10847144907794660253730),(301,92919941062758),(302,96218610196582),(303,96218475946086),(304,92370185240623),(305,34636696854548),(307,10847144907794593128457),(308,58830650449961),(309,8707732492637753811089),(314,974901),(316,94569274810408),(319,531476438915268633),(320,8707894651363544965293),(326,212947752272915700109789044752),(332,7121285482900595450013),(334,4462657533597784466687618230419589),(335,463910896545333273),(336,106115691405456),(338,508962288934658053),(345,1764762774113387491315339862605828),(349,16710754357),(355,37554585544326720830197337870600110220),(356,1031445275377049801),(357,131403519107230),(359,959369537115234437),(360,1148522371134931047),(361,124808999780502),(362,55531578957860),(364,64873736380435),(368,62126769430560),(374,16711630906),(377,136904567333065),(378,1582186420220897410657437207363590),(379,121198982731834944844447750),(381,97318390276254),(383,106114751733918),(387,140203706032315),(388,58337681342874771747242128),(389,531452246370721811),(395,12080513083),(411,463918595274227737),(412,544759813833346465002591330452),(416,16643981377),(422,105565197238393),(427,58337570657902331346264204),(429,62129185718308),(435,810733699196215324),(464,75264081834669510554353766),(467,140200686117008),(468,118761685926043),(469,140200551866512),(471,136903761928288),(473,89070240825411),(478,108312768168068),(479,109412279795844),(480,116009349562500),(481,12819243169),(490,11953868503918762827780),(491,11953940561512800755716),(492,11953940565911115702276),(502,954875284611965060),(503,53199119357135653729468469),(504,90552815720601945945127460014441996522784850354241542),(505,112710814679172),(508,179226167279687),(509,179227241021511),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,13423403111),(514,4464575992130506924070),(518,7121285482900595490973),(525,1049456924771401831),(526,995415926722871428),(527,120407396073604),(529,15369789542),(530,106114751766686),(532,99517815881786),(533,56629009915926),(537,184661330094096389),(538,124259512262803),(539,14942340130748496445506),(540,124258908168355),(541,120409074065540),(543,986391133604241540),(544,97867407704196),(545,4353850486194417844246),(546,1031427131153162388),(552,1338767789881998520019520950681604),(556,125359560605799),(559,116561655931021),(562,1031448573240443021),(563,69218973125754597682880614),(564,14610172621787475607558),(569,106114550341789),(570,8781668110260619231334),(571,1182071540368334500109677942478795286432129030),(573,1062975417483559014),(580,12396644407632368042000),(581,12396716465226405969936),(585,123159329734856),(587,17114341520),(594,549501283724959829),(595,14647120165776485146642),(601,128108339978342),(602,12886376569),(611,46734747377693),(613,9187509990133234810982),(645,1071984269831225446),(646,950359038520238226),(649,125908377182299),(651,4501537039771236974642),(652,69218862292147423706914938),(662,508960089911697440),(664,30226724546072328366432281),(670,2150173130585465956269840052797468),(679,2292152471272811777832453694193670),(681,707148164558373004),(682,508966138030923824),(684,436899747496984607),(686,1576312652513886238),(687,1576312102422495262),(688,1648378493627318318),(699,1031441425207042221),(710,508960089911271441),(711,14905446649199623692322),(712,1044959371652808806),(714,15235047526),(715,1071984269830963302),(717,1116992225403764856),(726,128108474212454),(727,1062977070777917636),(729,8707894634869326946406),(733,125359560679527),(735,136904835670118),(736,64878568857667),(740,128106594902118),(741,131407277514854),(742,128108473950310),(743,136904835899494),(744,140203772993638),(745,136904567357542),(746,454910295165665305),(747,7969961829224621981798),(748,1031442525658071142),(749,1031441426146426982),(750,115460667629670),(751,136903694557286),(752,1144040213863538790),(757,118780356360881986638880774),(758,136903627710566),(761,99516809453715),(763,130300315967573),(764,59380809375812),(765,1121526064956604518),(767,1062975419631042662),(773,973055026759360682935169073188),(779,8560307172579944448102),(783,8744571940338356355184),(787,959369537115160723),(789,34636696854536),(790,69217681669002059599462444),(791,99517413482644),(792,9187550514281664790630),(793,486444288650321940),(794,136903493492838),(795,8449577170191053504614),(802,1062977070777794662),(805,6644285478),(806,959366238378934421),(807,8781695138458540515430),(826,542281212823131344695930888340),(841,17114341479),(842,14351864145614343290884),(843,75264081834669508272357478),(844,14499438098204019703812),(845,81920126525522),(846,105565599039541),(847,14647012050793696116740),(848,14794586003383372529668),(849,14794766178158820032578),(850,14610172612439680614406),(851,15089733908562725355524),(852,1947304459941199242945950717706246),(853,140200685985894),(855,1031433177661751398),(856,3318025),(857,3006729),(859,14351918195407746891782),(860,14462598659850004201478),(861,14757800630218742456338),(862,14794640053176776130566),(863,8117409654083744333971),(864,15089787958356128956422),(865,25994524766561119477415952),(866,3252501),(869,3252503),(871,52230963503135),(873,486444291267928132),(874,36558090559803122968849322293882757268),(875,486444291267928137),(880,3252517),(881,1338767792904755849467804898082820),(882,1260139121817718259694775929104011868086779908),(883,3186983),(884,3252519),(885,842268249416818790),(886,105565599039533),(888,3350827),(892,3219773),(896,3350845),(899,968389382095683686),(901,89070240825423),(902,2251609940124371713167009396408324),(903,3219781),(904,3252549),(907,3252551),(909,115461271609446),(910,3579082704007775592465),(911,1031432078418583654),(912,55531914240041),(913,105561103065152),(914,15053020595190753755202),(918,56628070391816),(920,7859177766045600620608),(921,3219821),(922,14499618272979467206722),(923,216197523877076997),(924,900808995714924616),(928,774708206148550700),(929,12886425772),(930,756693807639068712),(931,139648849559684),(932,60480052248617),(933,8117526748223207784580),(936,729668911339962396),(938,616563357651603209191231897664),(939,1031440325292630162),(940,8449581680389965389972),(941,954852191243370580),(943,75264081843683307013079142),(945,810737003167514676),(947,136903694819430),(949,8375812720143709413478),(951,64683287197444554772152345),(953,436889297707253777),(956,864780198695960640),(957,9187541524126987747474),(958,8117540287063797440674),(959,8117540287063797285021),(960,477897147441575258203233976373),(961,12483526709),(963,508962289740324937),(964,529870376669163829950157144080),(965,108312969625746),(967,8338919231996424790197),(969,7121285480700766822554),(970,66498041364285305107202188),(972,69218862436267560658968708),(974,71333744642745472147267741),(976,7121285480700766822549),(984,89070240825368),(987,16644571177),(1001,1116981777828708472),(1004,119860458913820),(1009,56629211389993),(1021,119860459012136),(1026,53332622417941),(1034,51682885672985),(1037,119860459044908),(1040,7859155236502054797459),(1049,4462657534501822081369924610326553),(1052,119860459110452),(1057,7121285483450284155034),(1063,837758600931737658),(1066,118780098020886115820675078),(1071,8412580083309285474341),(1073,12483231802),(1076,119860996178004),(1079,119860459208768),(1084,9187437920987948580928),(1088,19607695129202512309879350222450196484),(1089,7516717114),(1090,10939662389),(1091,24741763399688),(1092,60755864771262787957202969),(1094,4161183766),(1096,990909029164671124),(1098,436889300727177233),(1100,92366292426792),(1101,125355600748584),(1105,71333006696414731956347029),(1107,4501537037571811065906),(1109,995408229403304106),(1118,1022435876964696212),(1120,9777152703221035737092),(1124,106113610014769),(1125,125909316083791),(1126,94565315731500),(1128,14631403632),(1130,136354073247864),(1132,62129789313061),(1136,1769950940862922756),(1140,1148512474321395737),(1152,3726625153942532038681),(1153,869297544366342288),(1157,8449599696438547857609),(1158,1582191371073917398047554474672132),(1159,62129319985199),(1160,531472590490353689),(1161,47834259308569),(1162,53332622811168),(1163,454914145604223049),(1164,1582186419313723367543556622385158),(1166,7933059333877948137574),(1167,14094319715),(1168,2150158270771006118228631549427716),(1169,99517749035029),(1170,120410953269398),(1171,193138594917351635189179219972),(1172,1026915284316102803),(1173,614087176596095800318042087526),(1175,17047388225),(1176,108307600261140),(1178,53332622417945),(1179,3763523139640452431888),(1180,184665178854596613),(1181,14832058476),(1182,60480052051990),(1183,959366238378950813),(1184,193140408490553001469529890820),(1185,1148510821765619737),(1186,1121514519011065959),(1187,531485236082262057),(1188,7859155246398733312102),(1190,2089023),(1191,1148474535667376153),(1192,125908175700131),(1193,8560320693827207323812),(1194,15906611372),(1196,2150158270771006118235229424582662),(1197,8117436689976502100125),(1198,1044961020786139300),(1199,83021047152678),(1201,12483231797),(1202,574472489842666808127508594713),(1203,8412530542063915925548),(1204,69218419556783805007446152),(1205,106115422715932),(1206,959366236768223379),(1208,47834460618772),(1209,64877763379259),(1210,990912329042010260),(1211,17114341563),(1212,8449626709787021705349),(1213,972895731106521190),(1214,17047060533),(1215,4161183782),(1216,69219342056131922356371597),(1217,3557064724),(1218,8560320698775009566884),(1224,35666890761363059643064389),(1225,8707705475438841536675),(1227,108307264643080),(1228,71334666952927559860641949),(1229,131399223705680),(1230,11953940561512800755733),(1231,1022438076189417620),(1233,255045572327589054522597621764),(1234,105784588312519601408966686),(1235,60480052568105),(1237,12885893161),(1239,59380138156091),(1240,1062977070777671843),(1242,8707908163813708046537),(1244,104466155413667),(1245,531476438915391510),(1248,193138595101796555179694358532),(1250,508966138030718993),(1251,59380540940324),(1252,14352044320389790793794),(1254,118761685827731),(1256,8560320698775009304709),(1257,124259244089522),(1259,193137991266184144307630505990),(1261,56628070391844),(1262,7919255559),(1263,139652338229271),(1264,56629009989673),(1266,508960089106333704),(1267,3726625148993387438105),(1268,67627213692964),(1269,8560320698774203957381),(1270,328785314464317460),(1272,8707786537483153735837),(1273,1031441426414936227),(1276,8449590678241492107427),(1277,328785314934104084),(1278,136904567357641),(1279,71335183677927803335647252),(1280,3578997135614385790996),(1281,12081004609),(1282,454911396825079828),(1283,17113997458),(1284,508962289807106084),(1285,508963389520060457),(1286,842262751052398616),(1287,8375812721243422630089),(1288,486444290798067748),(1290,486445391383535689),(1291,14610298737421724516418),(1292,508960090381426720),(1293,508960089106317320),(1294,3579051196402905620505),(1295,17047175324),(1296,1031423832416952468),(1297,50583374045204),(1299,2089063),(1300,8707786535833684967581),(1302,436899746758762521),(1304,12886179893),(1305,47832916967449),(1306,91812442480648),(1307,118211594469399),(1308,414377898519330836),(1309,1031448570488528965),(1311,55528894308372),(1313,62129654865929),(1314,67626139820052),(1315,53332018872340),(1317,104466155282579),(1318,121503283322900),(1319,71636418769958504596865160),(1320,17047224373),(1321,139652809531549),(1322,17047175233),(1323,2324505948611653345288),(1324,7969952814327443783828),(1327,2393539760490063061416158186119174),(1328,102816485245076),(1329,140193571446809),(1330,17047224349),(1332,508962289740324917),(1333,486442092244672532),(1334,13745237680136),(1335,130854770163776),(1336,47830433693704),(1337,531478088451285062),(1338,8117409653533988520083),(1340,7181475932),(1341,18777495598732707710884511605890203654),(1342,105565599522880),(1345,15301713965),(1346,531472590490353686),(1347,67626139820100),(1349,414377899861417989),(1351,995415928669397190),(1352,12886310965),(1353,7084036163647463489589),(1354,787349209938676717524514709527),(1355,136903627808966),(1356,486444288650280980),(1358,50583374045252),(1359,212947450041573385342862540804),(1360,12483256432),(1361,1148524020402356384),(1362,102266661511220),(1363,59380138156052),(1365,67077457846357),(1366,995415926924337330),(1367,55531914502212),(1368,6174711875),(1370,869299743993724972),(1371,70126147164367078200500387),(1372,15905800284),(1373,8744788135112649056320),(1374,454889953663721480),(1375,12483723329),(1376,70126147164364328548991108),(1378,24741763375112),(1379,508967237542289425),(1380,508966136889843753),(1381,69218936178207301413707815),(1382,139654688317504),(1383,508929300431511560),(1384,193138594917351632440735694852),(1386,140193571422233),(1387,4169401049959085973529),(1388,104466155479194),(1389,16783227644742491515543054632083308548),(1390,1076422439858675760),(1392,64875347271702),(1393,972895724394831913),(1394,2292174757820739162940200003551238),(1396,4169401049958951755801),(1397,136904768676041),(1399,74960300713624030427840540),(1400,16644374593),(1401,118761685827607),(1402,14228635732),(1403,2271892346101135253292025345753104),(1404,61963942288379895728021637),(1405,50583239565331),(1406,117660630048832),(1407,3025491222365064036371),(1408,184668477859241989),(1410,328789163828871193),(1411,436871705521192977),(1412,223015834144247552600793854591651387413147440182951954),(1413,136904567349449),(1415,56631627399209),(1417,109406776270916),(1418,19607857388476621329508677938717966340),(1419,1148522366168301616),(1422,508967237542551600),(1423,436884902143983641),(1424,990911779286196428),(1425,102266662256699),(1426,9408348437680977616937),(1427,486444291670253609),(1428,1677885447),(1429,990910679572963476),(1430,17113669695),(1431,105564995911839),(1432,945853785531260964),(1433,106115355713581),(1434,53332421550100),(1435,62129588445220),(1436,954862087452139652),(1441,531457194978435094),(1442,119860459159610),(1443,67078128689211),(1444,64875145715737),(1445,52232909922324),(1447,5704802324),(1449,46734747738132),(1450,3615787041520936583203),(1452,310774765319299077),(1453,62125561421832),(1456,1121514519011147974),(1457,869296994005762100),(1459,508942496181854240),(1461,7583948848),(1462,8117526754271327133829),(1464,436900847009046560),(1465,328785315336847385),(1466,4169292959168036372505),(1468,153826074712310752356334116195437035700228),(1469,15368462360),(1470,26391030841349),(1471,8560320691625230835845),(1472,184663529318694929),(1473,59380406231075),(1474,1512804170622910521365),(1475,864785694038827049),(1477,106115624075313),(1478,544987237797503001),(1479,184663529318678545),(1480,202684525636100104),(1481,391853302507372569),(1484,436896994557108244),(1485,508966138701799465),(1486,26391030816776),(1487,454889953395154949),(1488,12886278265),(1489,11275280449),(1490,1062975419295498403),(1492,64875145846825),(1493,35665156537706858974199828),(1494,2393517471826589274457704316928004),(1495,26391299301411),(1496,982944340239705695252302151686),(1497,124259512541362),(1498,564532698138107373520033136656),(1499,17614096571487847502423012084151386128),(1501,386269332112014665571836854288),(1502,7859150744447635071034),(1503,140194645164073),(1504,8449626689442029412372),(1505,7584186447),(1507,1148524020402397354),(1508,67077793349709),(1509,6510313551),(1510,67077793292365),(1511,1067479020399337635),(1512,508931499656159237),(1513,4169292948172920094745),(1514,53328394526728),(1515,454910295165706265),(1516,76770700660638330011238416),(1518,6107603012),(1519,220690126978818056),(1520,815241702440730736),(1521,531472588141281305),(1522,62127776047145),(1523,7248568412),(1524,122105640140007374858846224),(1525,454892702174224403),(1526,7248552027),(1527,12886425653),(1530,508967237810782253),(1531,508963389520125993),(1532,454910294360268805),(1534,105011279708182),(1535,990910679707459780),(1536,62129185767492),(1538,2150175607069896720337866078683142),(1539,250093812170447533423001124868),(1540,508960090515644448),(1542,8449356444876615106632),(1546,463918595744276488),(1550,436896998315434009),(1551,1148480033896603696),(1552,59380406648900),(1553,2150185509078721673959301611405318),(1556,328789163828887577),(1558,1765463836863447070),(1559,391840657452507144),(1562,16040444007),(1563,486444289657053225),(1565,508962289404780564),(1566,53331682893845),(1567,59380406312996),(1568,486444290798026772),(1569,59379802611732),(1570,65289853477488417613971589),(1571,508962289740324884),(1572,120960977117331),(1574,8449626689441224106004),(1575,47834460299289),(1577,7084364974254185283648),(1578,62129320009764),(1581,19608405102681809402601066904623980564),(1582,508966138030661649),(1583,972894627433259077),(1584,12081004603),(1586,360328107061944337),(1587,981896881436475563),(1588,68916741670855888258367620),(1591,140203370545351),(1593,14631403544),(1595,954875284611965077),(1597,436889300592893960),(1599,8117409651884117090444),(1600,118761685827763),(1602,8560320664682497744916),(1603,67077793423452),(1605,1117008714118381652),(1606,114912388489360),(1607,17047437516),(1608,463918595274252313),(1609,9371788251645749715076),(1610,76774906955189633609343124),(1611,56628204609558),(1612,56628405936150),(1615,564552644860652118851946094617),(1616,986392784549593245),(1618,53328394526740),(1619,62129789771856),(1620,436871705521209361),(1621,140204444229685),(1622,1031423832416870548),(1623,486444290798067732),(1625,8449599694786998206597),(1630,15090098717725802151940),(1631,50583239335955),(1633,70428378556213192811683972),(1635,7969952822025367298181),(1636,207998410152006948694886785030),(1639,62129185521700),(1640,125356405981249),(1641,91812442480676),(1643,968391031967523014),(1644,119860459274312),(1645,8117540287063193190533),(1646,959366238043398301),(1648,105560431960128),(1649,8560320691627646886052),(1650,67076383940677),(1652,125908712857797),(1655,12886376560),(1656,12080128024),(1657,139650056618004),(1658,47832916992025),(1659,810740296265924657),(1660,8154415749261861322805),(1663,121510330343571),(1664,8560320698775345209508),(1665,116561118134325),(1666,116560715481141),(1667,120960977658054),(1671,9150652539580336504876),(1673,8707894651364685750405),(1676,995412627718119476),(1677,117655663714311),(1678,69218087537911223741988928),(1679,17046929473),(1680,7084364968756828586048),(1682,531472589483319315),(1683,53332622581777),(1684,117661972979867),(1685,68916741670855888258506900),(1686,1031423831544315944),(1688,454917444138770437),(1689,125357748953229),(1691,507911),(1693,653654103178505948025053118473),(1696,10256772556582583205911),(1697,544750141209182828712700510236),(1698,124258908332195),(1702,118479084213250051027828758),(1703,102816485113893),(1705,17046544485),(1708,382828510462550021),(1710,104466155479210),(1711,65300718810405818845633438347245436932),(1712,6678527593585029709868),(1714,56523960545025250742829084),(1719,414377897445457925),(1721,815242252061605928),(1722,1031423831544316016),(1723,815242252062162988),(1727,7248584771),(1728,963864881210269719),(1732,18777394186686805294131702746549788678),(1733,574473397570499607670585401508),(1734,8744788135111843749940),(1735,67076987985997),(1737,118781315506010373612421124),(1739,3557081110),(1742,14631403698),(1743,68310876637341842658328739),(1744,842272647731814548),(1746,121501874036756),(1748,959366237305085976),(1749,115460667695267),(1751,959355791609077784),(1753,6899897530218219479124),(1755,64381978345502597952192540),(1759,959369537115160733),(1760,120960977617047),(1765,9150449851206141845652),(1769,1031423832416821381),(1772,544987237797503046),(1773,12483231809),(1776,53331616079897),(1779,508960090381090833),(1780,436896998315237401),(1783,136355079782577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2daa24ac0630829 0x142643688cf05de 0x1ed235ac52f1795 0x1256236846b092a) (w 0x11c42358ca7119d 0x1b7e117847a8db3 0x206436f8609118d 0x2f0c5b585fd05d2)) (q (w 0x233c24a87f90312 0xdc44bb885285d3 0xba6174886d11ae 0x1c2a24ac3ff0b21) (w 0x1c2e00d80190022 0xd2281c5030069 0x141401a41d183a2 0x13fe27f80348a0b))) (q (q (w 0xd20e7c1cf0069 0x123401a45478a8e 0x15262a48034891b 0xd22a2c5450069) (w 0x123c01a44918922 0x13f627e8034891f 0xd227bc4f70069 0x150401a453f8a7e)) (q (w 0x72e0e580348a83 0xd20e4c1c90069 0x15fc01a41d383a6 0x15d62ba80348aff) (w 0xd22bcc5790069 0x15f401a457b8af6 0x124e2b18492806b 0x1532287c5630a1d)))) (q (q (q (w 0x158c2a8454d8ac6 0x14462b185108aa3 0x21ea2b1c3551645 0x150c19c457d8eaa) (w 0x1ca61d187808673 0x3762298c1b50a61 0x30d2395c46f08da 0x2fc2ba473f85ae)) (q (w 0x14fc38540bf8af2 0xb5c05180bf0a8a 0x13bc347868b034a 0x335a16bc4f70952) (w 0xb5c46b457587fe 0x11c42358ca685af 0x16b421189b48eab 0x2242fe8609176a))) (q (q (w 0x10bc2168091011e 0xba445481890862 0x8f403647779786 0x176c21384210466) (w 0x1b6281846707be 0x171a210c6d9118d 0x174c33787f904a2 0x11c42368505068e)) (q (w 0x1b2213c777106e 0x9fc3da406d8b5a 0x108421388d30cd2 0x11b446782d7117e) (w 0x28ec31e42d788de 0x11b423588cb0822 0x1044454442788e2 0x11b423583c507be))))) (q (q (q (q (w 0x12a427288be88cf 0x1f5c08884dd0932 0x11ac2b685230a6a 0x119c16b846f08da) (w 0x13965e582d688cf 0xb2445f88330f69 0xf7c23784e50a46 0x22a40c485db03f2)) (q (w 0x119e233883705d2 0x233c2338755118d 0x378443644678cd6 0x234c15d8837068a) (w 0xb5e3da82d708ce 0xd1c3fc83450a11 0x234a15dc2bb106e 0x234a213c2bb084e))) (q (q (w 0xb5c45d82bb0e56 0x12bc1ee870a8577 0x13f42fe84ed0b5e 0x11ac46786b50c7a) (w 0xb5c45d85ad08e2 0x10bc15d878907fe 0x224048808f085a 0x109c46740898862)) (q (w 0x22a417488370466 0x17f4140408f8112 0x2f945e183c51032 0x20dc236846b0822) (w 0x23c3fc88cf05d2 0x22621180891152 0x1082047c4fd09d9 0xd2044c1890112)))) (q (q (q (w 0x259a048c49103a6 0xc40841898466 0xa1c05142bb8f4e 0xba61b587aa85af) (w 0x43408387b1008a 0x1b8a210c2bb0006 0x271c620818b005a 0x168a213c5830cce)) (q (w 0x21cc08f818b0dc6 0xf4c43585c9092a 0x46c6208caf1b1e 0x19f413288670eea) (w 0x165412d866b0112 0x11442581d7064a 0xc94213834710fa 0x9940eb88670eea))) (q (q (w 0x21f4022884b0cfa 0x51c4cc411f868e 0x16f419f4147979e 0x126c091865d09d2) (w 0xf1438f418b8cd6 0x2ecc43989710316 0x21dc2c98311028e 0xc74072867d023e)) (q (w 0xd1c43e80451096 0xaec083810d0ef2 0x330a08fc4210f5a 0x51c4d88ba5087a) (w 0x338443b4147844a 0x47c2fe81470317 0x41c0868779096e 0xb5a08fc4210576)))))) (q (q (q (q (q (w 0x60c05ecb2f017a 0x57400d84651452 0x1141128999165e 0x164c18e8bb30b26) (w 0x1dec4d5887c828f 0x2e940a3845b07da 0x1de4112860910ee 0x17f43f88107021a)) (q (w 0x36ac157414790f6 0x2e920bec17d0a36 0x62c16bc7791262 0x17f40a388730936) (w 0x1de411280e5096e 0xaba0a3c107021a 0x2f60bb82b1017a 0x28ca0c5c51f0cc9))) (q (q (w 0x212c213c311070a 0x28c12f8d9e885b 0x60c03c842d034e 0x5f42ca80bd0316) (w 0xc44091861d192e 0xc7411287ad025e 0x212c270843d0fe2 0x41c0868779008a)) (q (w 0x28c14382c6817b 0x4be0bb81c9039e 0x92457e831117c5 0x62c0c182a303ee) (w 0xb5c5238541025e 0x138424d80bd0b26 0xc7411287ad01ca 0x4343bc80451096)))) (q (q (q (w 0xc745d940bd820e 0x21cc083810d0ef2 0x148430e88a2825f 0x4bc2c985950b76) (w 0x41c0868779044a 0x21cc2a084af087a 0x1de4022884b135e 0x2f40a38107021a)) (q (w 0xf0c1658a6e817b 0x73c05182870552 0x4343bc82250392 0x212a097c177020e) (w 0x1de40978045135e 0x4be0a38107021a 0x5de25b8a4d0009 0x60a0bec54910dd))) (q (q (w 0x19720d3cb2f02ba 0x97e18885830e46 0xa1e00d84570af5 0x6c4cc807f034d) (w 0x2f40be8287008a 0x41c0868779025e 0x47c0728147154e 0x5c205ec2bb0842)) (q (w 0x2d6412786c31596 0x207c090805704e2 0x1e4150411f8246 0x51e0448940825f) (w 0x268a0b8c0891381 0x22410d417d8112 0x86e04486a4834f 0x2b42143c089142d))))) (q (q (q (q (w 0x22435b42c78112 0x24e04480928597 0x1af216bc0890d71 0x22436043c38112) (w 0x10b604487248843 0x1a8a217c0890e69 0x2244e444318112 0x10de044843688cb)) (q (w 0x182a233c089176d 0x22429e446b8112 0x11be044895888db 0x1aa2238c0891759) (w 0x22423444e58112 0x142604489d688d3 0x308a28fc089124d 0x22417a453d8112))) (q (q (w 0x16be044891885eb 0x301a159c0890565 0x22423b45bd8112 0x182e0448d5e88ef) (w 0x2482334c0891b11 0x22456d46a38112 0x1aa60448af68d4b 0x29ea35ac0891101)) (q (w 0x22417b46b78112 0x186044806085ef 0x153a1f8c08907e1 0x224077454f8112) (w 0x1ae6044890c81df 0x1392044c08903d1 0x188c28541e9814e 0x156c34f821a8d7b)))) (q (q (q (w 0x13a427580590946 0x1661fb8481182a 0x1e3a360c70f07a9 0x11e42bd46d98ed6) (w 0x1c3e46080668e17 0xf54391c711050d 0x20445e987f08e4b 0x54405989028e57)) (q (w 0xdcc1c087ef0f8e 0x54408140b38a46 0x1f1c1b987ef1016 0x1d140598a19036a) (w 0xcc4119823d0452 0x2ce0fc8bd3065a 0x147c091802b0275 0x9bc20b82f1051a))) (q (q (w 0x18c5828ad717aa 0x1d0440987eb018a 0xcc451081f90166 0x8cc11e8229065a) (w 0x2dd413c40b38902 0x28840fc80b30e56 0x2ce119832d0662 0x9e62a2853f191d)) (q (w 0x1002125c1cd0495 0xec2395c3af09fe 0xb940b8473583a2 0x30a4562820705ba) (w 0x1d561288063053e 0x372a3b5c36b10ad 0xc6c04286730746 0x20ea3b5c76b008a))))))) (q (q (q (q (q (q (w 0x5141d1876b1a06 0x1dae1d5868e828b 0x1dde0e581d30145 0x238c177804f0c7d) (w 0x1ff434586230472 0x23941a28871068e 0x1e261bd88708f03 0xccc6d987db068a)) (q (w 0x1e06472831b0f02 0x1e2634783970f11 0x21c43c481450fb5 0x239c3c0868f072e) (w 0x1e061ff8a8e828b 0x1a2a3c4c43d0c39 0x1aac051478d986a 0x77a0e5c1d30396))) (q (q (w 0x77e0a28857068a 0x1aae1b5834310e1 0x148c00283ad15e9 0x1ff41b588710d12) (w 0x51442b867d0d56 0x16da0efc1df11ca 0x13c21185ff1302 0x1e3e0ef85fd0562)) (q (w 0x1e3e3c78305092d 0x239c3c78239009d 0x51442b836b10e2 0x2efc473404f83be) (w 0x215c18886ab0ffa 0x17fa027c04f028a 0x103c0e141458472 0x169c3238a43004a)))) (q (q (q (w 0x183410482e704e6 0x11fc012870c8387 0x22c13485a70902 0x70c323863f04e6) (w 0x282c17382090c1a 0x1016128840483bf 0xd7a042c0850665 0x148c2bd46ab8542)) (q (w 0xb441c28b1e8e1b 0xebc1d0478f8636 0xde4438472b8e56 0x215c4bb88e68f6b) (w 0x1ed4027881d06e6 0x28a027c04f103a 0x248c09d47b5839e 0x1f5e27f84ec8f7b))) (q (q (w 0x30023efca8f1a0d 0x21fa3fac60917ce 0x1fe63e280030686 0x1fe447381111a3d) (w 0x36841bc882a8ff3 0xd0c43f87f914aa 0x20062f389848ff3 0x165a40cc05d159d)) (q (w 0x1d1a412c5cf0846 0x33745b6877f095a 0x6f43e2477f8a0a 0x1fa42a3877e9067) (w 0x20cc3e2892f0366 0x83c580477f8352 0x9b416f89069067 0x18245354837849e))))) (q (q (q (q (w 0x1d1a41fc52f01f6 0x114158807d1496 0x323c23b854890a7 0x239c29188a50f3e) (w 0x2c650485b94a6 0x2c42d87c48017 0x212447f830f0656 0x6e4304860f0c02)) (q (w 0x534483817f01ca 0xa84405829b038e 0xc044ad840d084a 0x2e02285fd060a) (w 0x1140a8804d0e8d 0xa643ce83b08657 0x5541958c8e8533 0x3940dc8cf28657))) (q (q (w 0xa64150807902fe 0xcac3c9804503f2 0x148c0058c428533 0x39413582a110a6) (w 0x214c1b1829b02fe 0x239c14c826b0542 0x2e195879314a6 0x294c47385230201)) (q (w 0x5fa080c00b0bfa 0x146c0808675025e 0x1e4c0058461191e 0x20fc473400b8656) (w 0x241c42488ff053a 0xd5c3a382370476 0x5b43e281510726 0x32543c981d108e6)))) (q (q (q (w 0x28a080c00b008a 0xac414484570186 0x1d1c01d8af90062 0x1fc0c18151029a) (w 0x10ec481403b808a 0x5543ca807900fa 0x4043d0803b191e 0x16da005c00b12b6)) (q (w 0x13241e2842301c6 0x34c41e886a28077 0x2e0c34486510b42 0xc4c5aa40e394f2) (w 0x40634f85bd03fe 0x93414282bd0675 0x1a8c377810103c2 0x38c3098437050e))) (q (q (w 0x1424305410194f2 0x4be452879f05ae 0xcec08e824d0d31 0x1420f0c8e11b26) (w 0x48410d81710e2e 0x24dc20940518246 0x2df413782df005a 0x9e426b428580ae)) (q (w 0xf3447384a909ee 0x1b0c20989e5078a 0x15c0908285049e 0x1902142c12311e2) (w 0x3dc4c142998ac2 0xb4c2da420b8416 0x170c31c8417078a 0x18c0fc81ff11fe)))))) (q (q (q (q (q (w 0xb7c0b8829f0b16 0x8142018251114a 0x324447882650ce6 0x4ba14ec1191172) (w 0xb6435a842b031e 0x4f40148251114a 0x144c216418f8276 0x16042c485b51582)) (q (w 0x105c23e86390b86 0x7c107802d11fe 0x63c090829d0842 0x20640fc82df05de) (w 0x944102829f1852 0x19cc13288a50f3e 0x22e20c7c8b900c6 0x1972142c18f050a))) (q (q (w 0x19f434483d90972 0x104c20a847d0c76 0x9bc0ee81ff025e 0xa14389817111c2) (w 0xbbc49b842105ae 0x22943cf82df05e2 0x19ac0c788b900c6 0x1fa2097c1230242)) (q (w 0xdfc4be88650016 0x29c284418f86e2 0x4e40f4813a850b 0xa7630487e483d3) (w 0xbe215ec3430f8d 0x15b2169c271110e 0x108c2d8432b815e 0xcae195856e86af)))) (q (q (q (w 0x1e921c9c23512f1 0x10363d683d98686 0x1ee206bc0d901ad 0x28346d7407580ea) (w 0x15ba20ac7ab0f46 0x218222bc32b0b5e 0x144e3f2882712b6 0xdc01c88910109)) (q (w 0xde08884b7001e 0xe62ca825b0929 0x1f02042c73f0d1d 0x124401a44958006) (w 0x170e25683c08a37 0x1f942a1854b11a1 0xfcc2a88b208c17 0x10bc6164641883e))) (q (q (w 0x1a2a33acb531696 0xdb443146c38b96 0x1b6627b86d886db 0x3460688123094d) (w 0x20aa253c3af0ecd 0x317c34447939286 0x1e7625487d68f2b 0x1e743d0cc91103d)) (q (w 0xbcc2e988170806 0x14143c987eb1046 0x20443d382bb103a 0x90c26f483f9052) (w 0x36fc2a3811103f2 0xdac431837b0f92 0x20a415d881d0a0a 0x2044501883f1022))))) (q (q (q (q (w 0x14143af4243904e 0x13842038c910ba6 0x19dc414475f84ca 0x323405a8186907f) (w 0x7442a3857f09be 0x28fc07280f30f92 0x203441189e7103a 0xcfa429c7eb080e)) (q (w 0x100c128881f15e6 0x101c42985cf0ebe 0x9d41a487eb0f4e 0x90c1a2880d061e) (w 0x208a429c829107e 0x178c2df885b97ee 0x209c41f8853102e 0xd1440683490fd6))) (q (q (w 0x327a41fc8290486 0x207c40b881d0ebe 0x20fc27f83af0a0a 0xd241a287eb101a) (w 0x90e41482430f4e 0x280c1b5878f10c5 0x20ac12188170c6a 0xbbc4148003103a)) (q (w 0x2c943d387930fd6 0x1e9c3c9882b0fd6 0x45c0f3478f8486 0x207c18789648f27) (w 0x173c21184fb022e 0x20a413a87a70ba6 0x13c408c8c98907f 0x20a43d084fb0952)))) (q (q (q (w 0x20fc20384030f4e 0x2cdc5f6853c89e3 0x18245f58b83186e 0x1da441182110a7b) (w 0x1e9c40682650486 0x310c30084768f43 0x204c3b483c71472 0x13c440e852f01f6)) (q (w 0x1e9c121880d0f42 0x207407d852f0992 0x90c40687a109e2 0x204441483450f4e) (w 0xd243f544778f1e 0x1e3c408882908ee 0xbcc42d863488ef 0xd243f58477102e))) (q (q (w 0x20444148345101a 0x307440e44f18f1e 0x203412187a709e2 0x1e3c4088829068a) (w 0x2c2c42d85ec8487 0x1fac4068243103e 0x11dc40b8349068a 0x209c414878f1022)) (q (w 0x11de074851e8487 0x2044278c8e906a5 0x19cc10f87a7072e 0x20ac3c7c31b0486) (w 0x206e2a5881a8f43 0x2002414c35b104d 0x172401c48018b26 0x1726114862c8073)))))))) (q (q (q (q (q (q (q (w 0x36fa316c609104d 0x8d43a0483f8f42 0x214e27b8bfe846b 0x105a42dc0b105e9) (w 0x209a225c44f0896 0x62423d486d8c1e 0x1a1c0fc89fe8313 0x17340c4880d1306)) (q (w 0x365a43ac8230bfa 0x243c0d38255152a 0x130c2648657005a 0x260c1b88687197e) (w 0x10dc38480030ed2 0x182443a881310da 0x20320d3c8270fd6 0xaec3f581a70686))) (q (q (w 0x47419a8b08834f 0x17440c81e9173a 0x2ea435b846f0b1a 0xc4433e8b4906ea) (w 0x10dc37780030ed2 0x19ac40984310da2 0x25dc15d43358486 0x20ac4368335101e)) (q (w 0x233408d8827034e 0x20e18a8082834f 0x1f2219ac66b128d 0x69c3d3468786ea) (w 0x1b464bb882a834f 0x1f2415d81d102ee 0x69c621852f0a72 0x2dca0d3c2430fd6)))) (q (q (q (w 0x172419946ef83f2 0x21b616d82708e13 0x1f2418d8a750e11 0x216c31e4709901a) (w 0x1b44407485b8c7e 0xaec1a182bb18c2 0xc4c09341a7834e 0x49e40987690622)) (q (w 0x1a92368c3430575 0x168469886810106 0x1972340c5370b06 0x19f407c80eb02fa) (w 0x1c2440787a70622 0x1f240e886811046 0x14dc29785390a52 0x1da429184bf0976))) (q (q (w 0xc940d380e51026 0x19ac36887eb0576 0xfd451b44bb8486 0x171419f8875903e) (w 0x5f424c865b0936 0x9443b48bdd0982 0x90c33586d10fd6 0x106c2da417d8976)) (q (w 0x7e419986610cc6 0x48c09a881f04de 0x106e12880e50232 0x3d420d8127067d) (w 0x69c0be83c50f4e 0x94415d83a3064a 0x90c33586d10fd6 0x3394260417d9046))))) (q (q (q (q (w 0x5f425d86550cb6 0xf1420d87a682fb 0x126c43a85c48837 0x106c26084990cae) (w 0x9440d3817d067e 0x90c33586d10fd6 0xc2a0bec8230976 0xa4137430b862a)) (q (w 0xc1c40740218042 0x19f41c8441b8622 0xcfc32e8195058a 0x12f4415841b13c2) (w 0x188c2c182bb0746 0x7fc34f8705134e 0x204c010876902fa 0x1b443f582510616))) (q (q (w 0x106e121866b034e 0x197225dcaaf0d49 0x1bd421788e10cf6 0x10c045860305f2) (w 0x106c62a89db138e 0x269c25d84bd07a2 0xc2c010817d0b06 0x19ac409876904a2)) (q (w 0x90c36887eb034e 0x20a20bec2bb0746 0x209a20dc1a7097e 0x12ea20dc41b199e) (w 0x1e9a25dc657093e 0x14dc352860381d6 0x204c3b484bb0982 0x106c01486d10fd6)))) (q (q (q (w 0x19ec14346f5834e 0x49c32e47058cf2 0x1a7c3d380f50e0a 0x12f41e8859d0c06) (w 0x106c01481ff0dea 0x69c33588130ed2 0x90c36887eb064a 0x16da20dc2bb0746)) (q (w 0x1e9a301c4231572 0x163c32e812701ea 0x2434488270c02 0xc9433588130ed2) (w 0x5f415d83a30486 0x12f401584bf0836 0x2dcc3d34009834e 0x7e432285ad102e))) (q (q (w 0x106c0be8ab91046 0x9340d384bf078a 0x180c00486d10fd6 0x208c1e281a7097e) (w 0x1724062817d0836 0x106c411817d0c06 0x260d384bf078a 0x199419980e10ead)) (q (w 0x20ac407831b0206 0x602093c4230cfa 0x1304291852f03a2 0x108c332849901c2) (w 0xc7c07281270012 0x1e9c07a87c902fa 0x69c15d841b1046 0x38620d88230b92)))))) (q (q (q (q (q (w 0x14bc0e887090009 0x1f2425b82430a46 0x24dc2428826897b 0x130420984170936) (w 0x205c0318ba91692 0x1fac335860307c6 0x49c00482430da2 0x203c15d87a702fa)) (q (w 0xc7418f87410636 0x208c0d380e50666 0x3d425e80e10836 0xc940d380e50f4e) (w 0x208c15d86d10fd6 0x1a1432e40098836 0xddc4bb881081c3 0x244068371101e))) (q (q (w 0x160c2b040099056 0x18f2093c5a10bf2 0x17f42d585a90d7a 0x14cc21b875282fb) (w 0x18243fa81270bf2 0xaee3ab8332834f 0xfd441384810821 0x101c339850f1a0e)) (q (w 0x2b52208c3c50486 0x1e9c2c98665061a 0x10de1888ad48837 0x148420d843f101e) (w 0x25d427b881f0956 0xfac4ba84110f4e 0x164c62487408823 0x203c18e8c608837)))) (q (q (q (w 0x199406c843b0e82 0x12ac1f584110836 0x106e18e8d608823 0x13dc21fcdc109dd) (w 0x104441544bd8956 0x260c406441199d2 0x360225fc1f90b92 0x1fac50089ed10a6)) (q (w 0x1e9c1bf880d0686 0x16a625682ba8b1f 0x3cc44884dd101a 0x44415d40f381ca) (w 0x180e2568663101a 0x180c40f8a631055 0x1d044a7871a8c07 0x180c26e810f0212))) (q (q (w 0x20ac20887a7103e 0x19162c98d448c07 0x137408781090e82 0x180e20886030952) (w 0x163a342c37f1019 0x1f241bd881101e6 0x3ce20887a70c06 0x163e0798687101d)) (q (w 0x44444885a909b9 0x203c63084110b1e 0x7442bc40f381e6 0xdfc3e48a9109ee) (w 0xb6c58b4411901a 0x33d41c2882b0e6a 0x2a443e48411103e 0x2034413860906fe))))) (q (q (q (q (w 0x10463d380f31046 0x28cc27381990ab9 0x157609186550ca6 0x11b40b381650271) (w 0x10bc39d855d0d12 0x1a220b3c1230cd6 0x110e33d84a10886 0x13a4186840b0f79)) (q (w 0x27b4371446d8cba 0x137419f80e503b2 0x11b424c865b0946 0x48c22181670cf2) (w 0xf3c1e48853103e 0x168c2d081f9078a 0x208c25b88130ed2 0x90c3d3866b01e6))) (q (q (w 0x86a0ecc411064a 0x105c02f82670dd2 0xb0422482d5089a 0xcfc273819902ce) (w 0x19ac0918a330886 0x59c36c881e82cf 0x195c2c1858517ce 0x204c3b481d90cb2)) (q (w 0x1e9c0798823096e 0x208c31684110486 0x14f4413416781e6 0x208c3b487eb0422) (w 0x1a24309842c83b3 0x6bc2ac421194f2 0x203c3d0893e84cf 0xc341878311101a)))) (q (q (q (w 0x20fc40644118f92 0x1f24004881d08db 0xbd2250c80f036a 0x1554273c63d0572) (w 0x99441386090902 0x16643b484a103b2 0x7660de81af0376 0x90c250c3250285)) (q (w 0x1e8436a455984ca 0x2cac26c83db0666 0x140c088854709be 0x20340e88009103a) (w 0x195c2b380ca87b7 0x244c27586c70422 0x9041e1842114e6 0x35cc2e48ca91046))) (q (q (w 0x19f440688130ed2 0xc4419e838d1692 0x32e121866b0246 0x108c26e89551369) (w 0x24a412883df0b5a 0x32c25683430fd6 0x2034088840702be 0x207c0918311067e)) (q (w 0x207428187a709f2 0x244a065c2430cd6 0x7c120851f0946 0xc7c3f587411952) (w 0x32c49f8343063a 0x204c1888b49067e 0x207c091880d080e 0x90c3d3866b09f2))))))) (q (q (q (q (q (q (w 0x36fa065c81d0a06 0x20ac065880f0f1e 0x333a065c81d101a 0x19f441386090f2a) (w 0x208c0fc846d101e 0x207440681110eb2 0x1004202892a8423 0x207c4118211102e)) (q (w 0x12a43ab850d1ae6 0x19cc40684d9095a 0x90640e899f0486 0x16f211ac2230469) (w 0x110c0ea85a3089a 0x8d44118609199e 0x7e4121866b0ed2 0xf7c448821e880b))) (q (q (w 0xc944158405047e 0x203c0918cf5070a 0x292c40d87a706e2 0xdc440788270672) (w 0x8fe3d38cf5070a 0x9140f681eb13a5 0x12a426d8cc707be 0x3a411f881f09f2)) (q (w 0x1e9c072832501ee 0x7ac065821083d7 0x13c43d341eb896e 0x7b612188110ce6) (w 0xf540158025027d 0x91669d8270847f 0xcf20dfc1bf1bcd 0x192a19cc1490716)))) (q (q (q (w 0xe2648782570712 0x1a642f58d6f1305 0x17d428b438b95f6 0xe8c0f6882a87ab) (w 0x12a427b84d883db 0x110e4bb880e880b 0x106c1f0811309b5 0x84449f444d8cc6)) (q (w 0x846406844d096e 0x7fc19f804300a1 0x78434c88e1058a 0x2c3c16c83f90e2a) (w 0x7863358251134e 0x28b2236c1b51272 0x6d450c44eb8a6a 0x1a3c04883a689e3))) (q (q (w 0x331c3a0450d89fa 0xc2228bc3210646 0x27c04b80a1072a 0x208c485875902e6) (w 0x1da41a187eb08da 0x138420382431026 0x3742eb87a70f92 0x25e25481ed1022)) (q (w 0x7b4408850d1055 0x40c4154097812e 0x20441bf880d012e 0x203a04bc7c903da) (w 0x25e3e4809706ea 0x1f2404b844d0d09 0x145c630880e812f 0x203a04fc211064a))))) (q (q (q (q (w 0x8441928c61156a 0x28604b81ed1022 0x27c05083a906c1 0xc94630880f0952) (w 0x125a04bc0970422 0x2440e409f814a 0x1f2204bc0970143 0x20441ba837107b6)) (q (w 0x13e4050417383da 0x5cc2214097812e 0x5ce41581ed1022 0x179c4008b7f0e81) (w 0x292c004881d046a 0x203c0f68811072e 0x20341bf87c918c2 0x7ac25f42359056))) (q (q (w 0x8d43f58c990bb6 0x318440783971496 0x1f243d381231056 0x7b4408880d06fe) (w 0x25c40f8009103a 0x168c29985bc83d7 0x3a619480e903aa 0x329409c82850275)) (q (w 0x8543048bed01d2 0x365c16081eb1046 0x209c3d38cf50246 0x1da44068c61061e) (w 0x5cc04b881f03da 0x32e065821083d7 0x20443d38b990f92 0x5cc004881d03da)))) (q (q (q (w 0x7ac1928097103e 0x7b406588108423 0x7ac004881d064a 0x1c5419a83fa8197) (w 0x196c47082c509d2 0x63419f85090cb2 0x39c078855b0a3e 0x32c3e48375126a)) (q (w 0x48c1a187eb1952 0x5cc0f582110f4e 0x1da42038097103e 0x2044121866b1026) (w 0x147c377409783da 0x39c07884830666 0x28045ea84eb01ca 0xb1c5b940cb80c6))) (q (q (w 0x58c199813d03f2 0x39e03180e501e2 0x3c625484f709dd 0x5ce08c8123103e) (w 0x32c03180e70276 0xdd4407831b0f4e 0x25c40b837f101a 0x5cc5c040e79026)) (q (w 0x205c40980cb01ce 0x203c18d87a7012e 0x32e1bf880d06ea 0x203406583430fd5) (w 0x1f240f6881106fe 0x47c28f40a18142 0xb2c37982f905a6 0x205c03188130ed2)))))) (q (q (q (q (q (w 0x7b43d3811d012e 0x2dcc0fc8dbe8197 0x19ac5d4824f101e 0x1e9c04b88170486) (w 0x204405083430fd6 0x2e7c28f40e783da 0x32c41182f905a6 0x25c40b80631026)) (q (w 0x1bcc0f687a7023a 0x208a065c7690596 0x24fc0ff86610b6a 0xf1401681f902e2) (w 0x316c20b828d040a 0xe0c065848115ae 0x4ec09182d70df2 0x19cc4098769160e))) (q (q (w 0x39c121815f0cd6 0xd0c3f5806317aa 0x1e9c04b8817101a 0x32e05081ed1022) (w 0x106c407867d0a31 0x1e9c059893f1b7e 0x2440e80a10222 0xf52059c097102e)) (q (w 0xbc42378b79019a 0x15545f6863d1706 0x2cc41186090792 0x1da424084170056) (w 0x39c0af84111026 0x1fac3d3806317aa 0x7b440880a10686 0x2440e82430cd6)))) (q (q (q (w 0x32c4138097102e 0x2ce004881d101a 0x30bc09e80ad09c9 0x2c1427b881f0246) (w 0x106c49f81f90482 0x7442a38187006e 0x18c20880e70166 0x203408883430fd6)) (q (w 0x20743d3815f0ed2 0x204404b88170012 0x59a059c0a103da 0x205c004881d0a8e) (w 0xbd2065c0a1012e 0xae4652813f00be 0x15545f6863d01d2 0x156410a860903b2))) (q (q (w 0x7b43d387691046 0x12040598371061e 0x17e04b88170196 0x205c00480f31039) (w 0x17c4134097812e 0x28410c809680bf 0x26004881d00be 0x15ea02fc4850c8d)) (q (w 0xbac4e24097816a 0x2ce36481288143 0x1a8a065c1c90f69 0x39e260849f093a) (w 0x15c2079c5250981 0x10ba08fc5730a2a 0x13dc3dd416787aa 0x99415e41738f72))))) (q (q (q (q (w 0x2fb407141d98ac6 0x18240f5c52f197e 0x1a2433d80e283db 0x7fe38b821a81c7) (w 0x2122108c39d06bd 0x21642480850d16 0x1d9a093c1270c7d 0x13ca042c835010a)) (q (w 0x20f43eb84b1025a 0x101c3d484031922 0xc3d4412d810a 0x19cc4a1834a8433) (w 0x9446144235905e 0x90451a88248483 0x9064228add00c6 0x2114121c6090aa9))) (q (q (w 0x8d2120c2411082 0x90612087ed0692 0x162142c6930469 0xcdc091825504ae) (w 0x1661fb88950cda 0x6b403c8a4f0c39 0x2a8c1d3839b00e2 0x346423983b116da)) (q (w 0x95427587ca84ab 0x1a2c2e887871076 0xd243f682e70012 0x12042038599050a) (w 0x90416d8235108a 0x95e24084ea84ab 0x162c0b84285908a 0x9443378947127a)))) (q (q (q (w 0x20ec20b83cd05d7 0x20c4648883d09f6 0xbe63f680630902 0x30c03880310019) (w 0x6b403c861b0926 0xec455183a70736 0x188c17c85d108e6 0x2416f82f1080e)) (q (w 0x21041a487ed05ce 0x90416d884504aa 0x1a2c11a82850f96 0x25dc21b882c801b) (w 0x140441e8031846a 0x1fb2006c00d106a 0x16f2038c3490ebe 0x3e40d6c0eb0a6e))) (q (q (w 0x28142608bdd1802 0x210407cc3cb0936 0x8d4422876d00e2 0xebc41a85051076) (w 0x3600684ff107a 0x4ec038c1630279 0x172c3ef88388277 0x19dc1a487ed025a)) (q (w 0x30405f84550d16 0xe9c00681d3006a 0x8d4018883d0d1e 0x19dc2038c6e8183) (w 0x1f2a096c00d010a 0x246c68a1d13e2 0x9c40fc82db05ce 0x20e41288063053e))))))))) (q (q (q (q (q (q (q (q (w 0xd243f688450ba6 0x4b454b883b0fbe 0x214018883d0182 0x105a0b1c235001a) (w 0x20ec0b188410796 0x1fb4031812d152e 0x20f406084810692 0x8d400680850062)) (q (w 0x1302006c7a9108a 0xc61e58bf90976 0x19da042c00d1091 0x14cc5e440c189fe) (w 0x3ac13181e8825b 0x363c29c85290d46 0xac07f416397f2 0x30820f4ca23153a))) (q (q (w 0x136c26c83c50a46 0x9061bc882e846b 0x18f2057c0af18c9 0x184431f425595ca) (w 0xfcc20f854c84c7 0xfcc20f8550850b 0xdac1ba87ce85f3 0x4c40d28aad05da)) (q (w 0x19944b684590f02 0x31a422d85510a3a 0x69617c84ad09b6 0x1934145841d0345) (w 0xbe618d8a61059e 0xaba184c0690f49 0x10742a8846108c6 0x189c26886410516)))) (q (q (q (w 0x1eca19bca61059e 0xbbc4ed86350486 0xbe400443958f82 0xdac0fc820910c6) (w 0x19cc5bd87bf072a 0xe561a387a485f3 0x8bc00442f985f2 0xe9e3088008845f)) (q (w 0x5c416f86290c7d 0x20cc40c86091706 0xc46d43a984a2 0xc3df43d58f76) (w 0x4400c83be87b7 0xdc417643bf8036 0x89e113800885db 0x221f9c00316f5))) (q (q (w 0x1cac2e94145828a 0x48c42a8d4c8823 0x10764bb88608837 0x18f221bc4fd0121) (w 0x242a221c6470572 0x2a1c6c7444d8a06 0x16b44f5445987a2 0x8e40044463847a)) (q (w 0x17f430885b708db 0x11144dc864c8907 0x12ee3068ac88927 0x2a7a25fc2e717e9) (w 0x130c20380210616 0x1ebc3dc85110a5e 0xbdc30c44d18eba 0x16c5be88870896))))) (q (q (q (q (w 0x1b2436687330d32 0x134c317405b8252 0x8e468985b70f62 0xa5c14a826c8473) (w 0x16c06282390012 0x1d743d78be70bfa 0x19ac32c85810f7e 0xa5e18e8cac80b7)) (q (w 0x4a41f580c50f62 0x10bc08886c909ba 0x149c29a85330f46 0x13e43d9805b0a46) (w 0x138457184d10952 0x269c3df87af0ce6 0x171c2c4858b0cae 0x2784128833f032a))) (q (q (w 0x16e33583350cb2 0x44426e88910575 0x112e29185350f46 0x17f411c83a70f81) (w 0xf7c2c0844b17ce 0x9b414a8be68473 0x137400481f90a46 0x12b40858a210666)) (q (w 0x8e61ef8239063e 0x112c2db85fd17cd 0x1d646d4810b0452 0x8e62c083df0472) (w 0x84402869f0381 0x14bc261856f0656 0x138c3d982390f72 0x16c3dd8061024a)))) (q (q (q (w 0x1efc1d1875d0f5e 0x171c2c58657134e 0x2784128833f032a 0x16e33583350cb2) (w 0x1c4c1eb844f17cd 0x1304010830b0d4e 0x195c3ae87af0986 0x2df2030c4070cd6)) (q (w 0xfe409286a31716 0x10bc3d1871503a2 0x18429485390a6e 0xcfc3ae87af080e) (w 0x11ba030c66b0cb2 0x9c410e82b705ca 0x31c262840b048e 0x1b2436e81290002))) (q (q (w 0x14a429b842f08ca 0x2784128833f032a 0x2c52000c3f70cd6 0x426180210616) (w 0x6335825107ee 0x1ebc00080610f65 0x162c32b83250eba 0x278412883850b12)) (q (w 0x108439740018cb2 0x112405882b70912 0x120c5f3863d0c7e 0x1d7420383df0f82) (w 0x5cc57140618b02 0x1843d983f70f76 0x65402d80010f72 0x19644f0833f0b8e)))))) (q (q (q (q (q (w 0x19ac4d387bf066a 0x994339835304a2 0x16e13283508003 0x600080618ce6) (w 0x8452b82b702e1 0x2a7a092c1350266 0x23fa094cc2916fa 0xcd432c89e1129a)) (q (w 0x2df41754133934e 0x9441c485c11032 0x84583413585de 0x1c5438c86990842) (w 0x48416f81fe82e7 0x162c025812907f2 0x170419a85c7127a 0x94440c866b05b2))) (q (q (w 0x11bc29586888097 0xb420b847d0c76 0x4fc16f84e505d6 0x18c614829f024a) (w 0x484328858b0b12 0x1d2440c804b008e 0x4d449e85c1066a 0x2fa2025c2510cd6)) (q (w 0xca410e41358126 0x27ec01086950dba 0xe944fd4195815a 0x1d540ca8125026a) (w 0x4840238251053e 0x845ef41c1856e 0x1c6434c842100ae 0x4840e083f90e2a)))) (q (q (q (w 0x9440238129056e 0x171c3a4858b0383 0xb6449e85c1066a 0x4cc2cc82510cd6) (w 0x24f2025c0010096 0xbaa0ffc2510246 0x7040ca8a1b005a 0xa7c03181330b32)) (q (w 0xadc0b983f90eaa 0xcd42c587490252 0x171c16c80470242 0x19ac2e081ff0096) (w 0x6128893d0002 0x9b402182b70269 0x4ce1aa88828097 0x220b9c9a50ae1))) (q (q (w 0x13c41d419593f2 0x7fe30d88d08383 0x21fa10ec4ad1ae9 0x48c3ee4239870e) (w 0x5d448342478f46 0x162c09242eb870a 0x2f6424e811b0cba 0x94433587c51032)) (q (w 0x2f3434880010c4a 0x2ea4000862305d6 0xe3c1c28251067e 0x19f45a3831113c2) (w 0x2cb44f041258cd6 0x30a445c42eb8622 0xea447f82c9025e 0x23c41288547120e))))) (q (q (q (q (w 0x1f144738a1f0246 0xcfc1aa800105d6 0x19f45a3831104a2 0x2092c1250cd6) (w 0xc444f0838502ea 0x5d65be8050825f 0x20642b88c090c72 0x14cc5dd42c984a2)) (q (w 0x349c52b42eb97da 0xeec2e2430b80ba 0x18c1694335876e 0xb2c37b87270916) (w 0x245418582c90126 0x94419a838f0ae2 0x29c05682708127 0x12040ba40a78b5e))) (q (q (w 0x94440c83350c72 0x4dc5c5827082eb 0x59a09bc2510352 0x1cec299852f01a2) (w 0x5cc2b9811f0e7a 0x2c452b40d18246 0x1a242f8819f00ba 0x24c068856502ea)) (q (w 0x1f1411c867d026e 0x2ea43f18001025e 0xe3c1c289dd067e 0xcd4092831113c2) (w 0xcaa049c66b04a2 0x1b2c1e1873d0abe 0x2cd42618d410d9a 0x221400e411f9446)))) (q (q (q (w 0x4be0c78a50803b 0x2209bc3bd09b5 0x66436741678552 0xb0c162897e82eb) (w 0x67e1448008831f 0x29d211cc7290011 0x368443042898d7e 0x4441bc800906d6)) (q (w 0xddc001884511c6 0x15e2154c7c110f6 0x52c2bd42c989ee 0x5e41544097812e) (w 0xaa41a1831682f3 0x21ea0bcc17910c2 0x21840bc87e506d2 0x1f941b788450686))) (q (q (w 0x22154c86102f2 0xdec43d42cb9326 0x5e60bc87e50686 0x5e442283770265) (w 0xf4c08041338552 0x201c44e879711f6 0xa02080c66b0266 0xf1400481010846)) (q (w 0x13241ba83810bfa 0x3d4621811b197e 0x1a62080c8e30a72 0x106c38a8a7100ae) (w 0x2a14189831507f6 0x26a0bcc12314be 0x99c28f409b8622 0x32a422c8a790d46))))))) (q (q (q (q (q (q (w 0x93460688fb17f2 0x22743cb833f0492 0x14bc65f8133100e 0x147c025847084cf) (w 0x1a94541859f0e3a 0x23ec5fc845903d6 0x201c001889d0f2e 0x14bc65f866b0266)) (q (w 0x187c0728c4c8097 0x18dc0f3831d1362 0x48402584230b5a 0x23b404d850d04ce) (w 0x1e5c203888902f2 0x19ac0998807113a 0xaea025c00310f6 0x13b424c84b10d36))) (q (q (w 0x7ec09a409b9902 0x11c419f82b702e2 0x7e42db85fd0152 0xf1428f8b7304e2) (w 0x26c1fa8413112a 0xc454588fb0846 0x14bc2888bd5197e 0x19ac339889d0f2e)) (q (w 0x12c45a80630006 0x26e099880711c6 0x21b2054c3110839 0xe1431583b10a3e) (w 0x19ac44e809f08e2 0x2a4099880700c6 0x29b204fc00310f6 0x148c38540eb81d6)))) (q (q (q (w 0x27c1e68a8b082e 0xc43d809b03a2 0x12c45a806301d6 0x4cc40381010fca) (w 0x2a456a404b91c6 0x12c476800310f6 0x86a025c90711c6 0xb9416e869f0c56)) (q (w 0x30a456282070856 0x944031829f0eaa 0x20540cc83908137 0x196418885c507f2) (w 0xb1438187150006 0x5c41728088813f 0xb1404f833f0242 0x94416c82070d32))) (q (q (w 0x48c1fc408983f6 0x224325818d0b8a 0x81c0fd86990e2a 0x27a044c25105b2) (w 0x144215833f11c2 0x9bc021808b00ae 0xb64000809b0112 0x1a62021c66b04a2)) (q (w 0xc4c04f88550866 0x22612882d9067e 0x35645be80ad0269 0x24c430409b8006) (w 0x2b409f80e5088a 0x14447d805d04e2 0x48c090809b03c2 0x94400082c50112))))) (q (q (q (q (w 0x201c02180090cd6 0x2263cb889d0266 0x1c5415c809b0d31 0x48c09083f90252) (w 0x192c0c683130b8a 0xb64000808913c2 0x201c021866b04a2 0x2263cb889d0266)) (q (w 0x26e01883cb0d01 0x3941e2895d1441 0x2b405889fb082e 0x18ac215409f80c6) (w 0x23ec04f81350242 0x8140fc82b90136 0x101c031829f1852 0x402180090112))) (q (q (w 0x1e5c335804b04a2 0x4cc4038673113a 0x2e42025c8e30006 0xff4057405d80ba) (w 0x2260318a7113f6 0x1782025c04b0f81 0x125443d409b8a1a 0x12c48288e3068a)) (q (w 0x2a61a28904813f 0x22056c3050011 0xc0c00440af8456 0x40611d80088163) (w 0x22094c2370011 0x8b4004418d844a 0x7ee15880088333 0x22102c2ab0011)))) (q (q (q (w 0x1ec00442078c36 0x1fe03f800880f7 0x22112c2ad0011 0xa44040422b855e) (w 0x8b618080088103 0x2211bc28b0011 0xa44310407d80fa 0x99e17e80088477)) (q (w 0x22137c29b0011 0xa8c0044281854e 0x1de03b80088517 0x2203cc0790011) (w 0x18bc004429b92d2 0xa8e1f78008853f 0x22153c8ab0011 0xa445c342a9884a))) (q (q (w 0x9ae13580088557 0x210a156c9f30011 0x26e400442af8522 0xae666e80088563) (w 0x2215dcbcf0011 0x111400442d39442 0x116022800885fb 0x2a42180cce30011)) (q (w 0xa4450143038522 0xc2e6c58008860b 0x2218bc5770011 0xa4442f432b9b96) (w 0xda61488742866b 0x24a21b7cabb0011 0x13400443878522 0x5ee0bd8008809b)))))) (q (q (q (q (q (w 0x221c4c6eb0011 0x16cc004438f8f32 0xe9638f80088723 0x221d3c6df0011) (w 0x68c00442fb85f6 0xea64a480088347 0x22167c2cf0011 0x344c004424b8496)) (q (w 0xfbe3bf8008879b 0x22005c00b0011 0xa4410f43f99b42 0xa466c68008843f) (w 0x2219bc3370011 0x7fc00443fb8926 0x44428284d88013 0x1e2c19941ff8a8e))) (q (q (w 0xae433184ad09be 0x14140ff85470222 0x107615d85b083ff 0x174c16984031901) (w 0x24bc0ff8d1e8843 0xf6c43b4425959a 0x10ae1bd87a287b7 0x1e8c1b5828910c5)) (q (w 0x126c48b85230a72 0x13fc1d787bb0f66 0x1eca144c3310ce6 0xbbc4ed87671422) (w 0x1ec4144809f0c12 0x11b4094818d07b6 0xd143d684b703f2 0x10aa144c3470f4a)))) (q (q (q (w 0xdac4318a61017a 0xa241a287ad0ce6 0x10ce3618c808513 0x2f419981f91421) (w 0x14e40184445868a 0x13fc21984450f9e 0x182407c88730182 0x129c208886b07b6)) (q (w 0x1dd443384b7084a 0xc43d83470fe2 0x36c50340f9868a 0x108420187d709e6) (w 0x36e27f842513fa 0x109406d80b707b5 0xd1400187f101f2 0xc3464b40b7868e))) (q (q (w 0xccc0fc8c548823 0x104462787cf017a 0x21ac1d789fd07b6 0x2dc43981231922) (w 0xc43d87f101f2 0x2de1a383450512 0x68c431867d04bd 0x3e633984990956)) (q (w 0x135c29f85451b39 0x44c085877901f2 0x7e41e28a59065e 0x18242828c550b42) (w 0x3e62c1834510f6 0x36c435875f10e5 0x141407c887713fa 0xd141a387f10f5a))))) (q (q (q (q (w 0x3e609d87ac81b7 0x170a09dc37510c5 0x3e43e7425f8252 0xd1c3f8806303fe) (w 0xd1443587ad0246 0x199207cc0db0c6a 0x1e7425484b30866 0xd1406d80f910e6)) (q (w 0x2dc02785050cee 0x7fc04c40db884a 0x3e605b804f01b6 0xea432685c318d1) (w 0x174c07c831b059e 0x2dc02785050c6a 0xb441ce878c81f3 0x26407c84250636))) (q (q (w 0x36c05b804f03fe 0x170c3268cda8133 0x2de283877d0cc6 0x170c32681290665) (w 0x198404e40db8cc6 0x100408981290666 0x3e605b877d09f6 0x1f843f282ef0485)) (q (w 0xc5c6998c7f0faa 0x42c26e836b10c6 0x250c06d80f9002a 0x19cc05b809900d2) (w 0x1e8c35f882081b7 0xc6c16784410c9a 0x36e33980db1bb6 0x376c07cc31d0751)))) (q (q (q (w 0x36e1bd867301b6 0x1f520ffc37b0c16 0x3e42208cff183e 0xdac431831b059e) (w 0x7fc177837b0c6a 0x36c33982f900d2 0x10fc50740698132 0x13ec32f8b610806)) (q (w 0x1f543b787a281b7 0x1a6513806881f3 0x7fe00c80110029 0x90e14f825f0665) (w 0x97e16781a30b85 0xa2608981291889 0x198c255825f1bb5 0x33fc0d242d18ce6))) (q (q (w 0x63400a877d0216 0xb4404c83a308da 0x68c3a3418d859e 0x218c167818d0c4e) (w 0x636034867306d6 0x69217cc31b1bb5 0xccc1698d2b07c2 0x150c332864d117a)) (q (w 0xbe40c683a30efa 0x636339809905a2 0x1a40c682b91a3d 0x23c45c988b8831b) (w 0x1f140c684fb0a0e 0x1a43fc880b07de 0x10a41ba875080d3 0x4440858113063a)))))))) (q (q (q (q (q (q (w 0x1f3c12b886a831b 0x141c1a2887b0f5a 0x69608880690132 0x12a44bd80db13a5) (w 0x27ec4358b9910e6 0x1f3c1a381b50fe2 0x6340d283450f5a 0x1a404c80e50222)) (q (w 0x224412184dc81b7 0x696574886a831b 0x26443d87ad0fe2 0xa7c05b834700d2) (w 0xd1406d818d078a 0x11b46678876816f 0xd1443d83c503f2 0xa240d240db80d2))) (q (q (w 0x36c199831f0ef2 0xd1443d87ad0fe2 0x1a404c83c5099e 0x36e1a3829f016e) (w 0x10044398c910139 0x136c01184fb10d6 0x36c14f86610cc6 0x1a41a387f10f5a)) (q (w 0x13ac67f87ce813b 0x8c3bc886b0902 0x27419982430252 0x1a404c887b0f5a) (w 0xd1406d829f016e 0x1f3c19b813a8047 0x8c08883450e62 0x1a404c8673016e)))) (q (q (q (w 0x1a62f189ea8047 0x32441b7892510e5 0x21ac02985b70806 0x1f3c03e8553132e) (w 0x18c43d848106ea 0xd1c3f8806910d6 0x19843398a6110c6 0xa7c199831f0ef2)) (q (w 0xf6a04ec0990f5a 0x1dd4433809d03da 0x8c43883470fe2 0x27604c887b0f5a) (w 0x1fc43ba886703d9 0x27423683db068e 0x21ec3d6802310e2 0x544215409d8132))) (q (q (w 0xc4c0f240b786ca 0x1b1c350824d0b0e 0xac05b827d01fe 0x1eec24d8a470982) (w 0x1ecc3d7875d0bda 0xdac43180030f0e 0x14bc17789db0ce6 0x4a400a837b018a)) (q (w 0x218c18d8a6103f2 0xa7c339832506d6 0xe54011809f0132 0x8c027809d0006) (w 0x11b40578802816f 0x8c1f9804e81b7 0xf6c46f409d813a 0x2dc011809d01ff))))) (q (q (q (q (w 0x2d9c3d2409d868a 0x1e8c0db894d068e 0xc04e80bd125e 0x2de04c8023009e) (w 0x2de05b8023013d 0x21cc58581ed10ed 0x1fc44fd8de910d6 0x1dd43e781b5068e)) (q (w 0x2dc3d6887b10ce 0x2740728099017a 0x8e1a28023009e 0x130a04cc5f70b6d) (w 0x2d0a04ec49f01da 0x7fa05bc3110292 0x4cc40340bd8036 0x33606686ba81db))) (q (q (w 0x1e92094c49b1201 0x22b20d2c7ff183a 0x2120dbc7b30006 0x7961b883730046) (w 0x21920f6c1d1030d 0xa545f641ff8016 0x8a464982ae84af 0x239c18d893f1ba6)) (q (w 0x19e41b98aab10ca 0x944419427d8c0e 0x65c2af41e183c2 0xc7c08582d2832f) (w 0xf3433082d28513 0x147c13842958226 0x9c645287f91016 0x11c20cac2270329)))) (q (q (q (w 0xabe3e687d10622 0x1f32168c07f030d 0x7660ec82f992d6 0x1e8c3e789430fd1) (w 0xd2a18bc6730692 0x1fa418b83250d26 0xbcc4a280f8872b 0x1f1c3f28a0b0fc2)) (q (w 0xc3ed8023062e 0xe5400683450f9e 0x132a006c7e90f46 0x79c2c8805303e2) (w 0x173c21181170c2e 0xc65587ce81f3 0xc3e78345010a 0x1e8c18b80f90fb6))) (q (q (w 0x21207cc00d0fd2 0xc3e7834517ae 0x1f1c07c87e10f46 0x25dc3c141f1862e) (w 0x1fa4042834b072b 0x82458243db862e 0x1f541ed802305ce 0x1e8c0f887db0c6a)) (q (w 0x1f9407c87e1001a 0x158a006c3170f8e 0xc1a07cc2f9064a 0x24c00087cd0c46) (w 0x3e43e583430f8e 0x343f380f98fd2 0x1b8c189865c83e3 0x20c0ad81e10972)))))) (q (q (q (q (w 0x160c4e38a150b42 0x1c0421640838cce 0x155c5b841e18706 0x1f3c00187a285f3) (w 0x229a0f8c1f1062f 0x2b5c2d743db8cfe 0x52428f43ef926e 0x1c8430a8be687e7)) (q (w 0x10864bb87cc8823 0xe561bb83950f9d 0x109633c86011555 0x10821cac3950fd1) (w 0x1fa41bc87cf06e6 0x2f7463d8bba8843 0x19ac5a48ba900c6 0x1f1c3ea83c50f46))) (q (q (w 0x11b40c485ff0b6e 0x182430087e10846 0x1f2c0f88aab0bfa 0x19f45e68421072a) (w 0x10ae00687e70fca 0x2f742378485082d 0x19ac5a48ba900c6 0x1f1c3ea83c50f46)) (q (w 0x11b40c485ff0b6e 0x182430087e10846 0x7c43e887610bfa 0x2f3421083950f96) (w 0x343f387e50cfa 0x72c00282bc8313 0x343f381f1096e 0x1f2c4bb87cd0856)))) (q (q (q (w 0x6243448523072a 0xc5c4bb87cd0cfa 0x117411d41898fd2 0x7c6254891c8397) (w 0xaf608581130029 0x333c1ad82d51991 0xc5e30486471706 0xaf220bc00d0f6d)) (q (w 0x632210c3f90712 0x1084039442b878a 0x6243ed84170f8e 0x105e3e783790f9e) (w 0x1f2a210ca310f95 0x1f3c20b843386ee 0x10fe1bc87ce882f 0x10fc3e782fd00e5))) (q (q (w 0xbec03d81fa80e7 0x5640ab80a30032 0xc8c1af8361033e 0x1f3c039843280f7) (w 0x55e18e895080e7 0x1f6c08982bd071e 0x1f1c11783670312 0x1cc21f84170126)) (w 0x56600687e70f9e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527836299305),(1,5704785945),(2,8117522257818525048873),(3,4501537034272000925731),(4,1067479020398837804),(5,1144020420774830124),(6,16711385116),(8,14631403653),(9,508967238280519721),(10,89070240825409),(12,14631403667),(13,14631403683),(14,80273208115253),(16,22542538678277),(17,16711589932),(19,18611159562527035880692046929577803789),(23,102816485244949),(24,250091696365773243590698541062),(25,62870636617056572025176197),(26,118761215754336),(27,8117526758669172187269),(28,968384432145981542),(29,8449347432179131129876),(33,299612622483160858074630266886),(34,102815277228076),(37,116560380239984),(38,547231461933678803154887548972),(39,14228562004),(40,160630392457625598998731382664658059051012),(41,1121522214451314790),(44,279805582297411222432288808966),(45,16644472873),(46,202684525636165649),(47,508966136420106257),(48,12080586793),(50,9740205143287027277828),(51,9740205152083120300036),(52,9187509997280328712325),(54,8449568162992670687328),(55,109960827576452),(56,130618134565658632),(57,1031429878254305308),(58,6899897525265517215768),(59,79724056453164),(60,86321394720812),(61,71333633962277180995166252),(62,86321126219820),(63,112710479093804),(64,918813498284212269),(65,11145299326751744223047959579625779200199732961286),(66,16711581748),(68,98531217763168628951384081),(69,61026049794084),(71,968389382096076896),(72,972888033383817312),(73,66527366176809),(74,3984951630217771065385),(75,990901879922860128),(76,69219341984054532075429973),(77,8449577170192730734688),(78,50583239368723),(79,14228562032),(80,508966138030694417),(81,11678236816),(83,1298188117510212914352748025282566),(84,106115019767920),(86,106114751537196),(87,99517145063468),(88,97318121644076),(89,118479084141172112870277138),(91,531478088518164511),(92,1076422440597069897),(93,12483256440),(94,14631403585),(95,120960775757920),(96,136904768675936),(101,95668317429856),(102,14757800630218742456341),(103,144130033160716307),(104,19608364525478063033699693503180906519),(106,10805764245),(107,104466155217043),(109,815242248974598184),(110,1269911),(112,531478638341275698),(113,267425577257171160582391480326),(115,2150163224646783453100124716187652),(116,2190750330402087830894383523217412),(117,46730922057736),(118,917544),(119,2048768509300564448245748093591558),(120,118211795402848),(121,436899197338927172),(124,869280498110488604),(127,125358554218596),(128,125905155432492),(129,1148524020402397338),(139,1121523864859893862),(141,6107602964),(143,1967621538212811443480300559171590),(146,544992186203594793),(147,110620881945343517501292590),(148,3726634162791054221337),(149,995362043807137845),(150,67077793390669),(151,2080821),(152,14362591383),(153,1384560),(154,277317913421027124641863434246),(155,65289853518010367826083972),(157,12483231773),(161,12080971897),(162,8707894637618642337836),(163,21762362033678585266511876),(164,53332488216599),(165,114912388055181),(171,125908175724707),(172,1031429878253576220),(173,486445391383642117),(177,747937151786214633662069121545978628559288763134735728646),(179,792727003912568876),(184,19948973277232295430979588),(185,12913157748044910034974),(186,6375776287),(187,56220954115178777924673556),(188,2393576899296184175008030052786182),(189,9150454359753705652268),(190,71637304312773573274812496),(196,10469679132),(197,124259512238235),(198,8117526766917120065580),(199,7449518127),(201,4501271293853754974231),(202,1031444174589943852),(203,1576312102422495255),(204,92919806599212),(207,102816082649132),(208,1071982616738316390),(209,981887535050678316),(210,7895963121617104969768),(211,279808000296669449622571728942),(213,17044376592404),(214,2048768510207443320906212068868100),(219,116561654906945),(220,1144013822027341973),(223,508960090381361169),(224,14227767348),(225,4169419077002918731817),(228,88521357631584),(229,15906414637),(231,88521223315552),(232,106113677893728),(233,106113677795424),(234,59380406648868),(236,106114214756380),(237,10773348927049614794756),(239,508962288867581993),(240,2150158270166174264545839937847324),(241,125356808708154),(242,2039867),(243,8560307172579944472678),(244,683370710189497351598304854034),(245,267425577441638601319487053830),(246,8117436673481881256032),(247,11476992167),(248,968391031363125350),(250,108309143969893),(253,1062946280089681964),(255,1144020418760753196),(258,1062946280492531756),(259,130307497500716),(261,29139809804293),(264,1148520721263485098),(266,454892702778204165),(268,98961751285812),(269,1783450743219552262),(270,8449568168490229342320),(271,9408695264337355644973),(274,1062946280492335148),(275,125905155678252),(277,1062942981554798636),(278,106114751733804),(279,125905424130092),(282,7969952822021810126949),(283,102815814148140),(284,58336906516545238045466668),(285,15906471981),(287,97926090784102505085403161),(288,105565196288045),(289,7859263334439393067052),(290,79791760641907464358526992),(291,117658213384215),(293,8117436673481881296940),(298,18777576772945426987448546528529203206),(299,53332421255213),(300,10847144907794660253730),(301,92919941062758),(302,96218610196582),(303,65894316432335028151009324),(304,92370185240623),(305,62129789337645),(307,106114751782956),(308,58830650449961),(309,8707732487689481625644),(311,97318255829036),(312,628928245621333290580527087620),(314,974901),(316,139652809531488),(318,628942758081404567472292241453),(319,531476438915268633),(320,130304007315500),(322,8154415732770865184865),(323,1783483732595408962),(324,1031441424804110380),(325,130303604662316),(326,212947752272915700109789044752),(328,8744788135111842758700),(330,8707894644215712358444),(331,125906229420180),(332,906206264896276632062570922030),(333,69218419556781605782618156),(334,85769222660124),(335,99516742271020),(336,106115691405456),(337,53198639566129559195000876),(338,508962288934658053),(339,995408229403279404),(340,106114751643692),(341,864753254150807593),(342,1031441426414854188),(343,3772914459237066997059637467021316),(344,104466155331628),(345,215421516399301276877184958468),(348,959366237372260396),(349,1067479020399255596),(350,959366237305086017),(355,19948788832309556472315908),(356,990910129816993888),(357,8707705475438841454636),(359,959369537114906668),(360,8117490718327281188908),(361,1031423832416747564),(362,55531578957860),(363,1765436344710070278),(364,64873736380435),(368,62126769430560),(372,12482781208),(373,3164323325258259535273178320568336),(374,16711630901),(377,136904567333065),(378,158471136067117589551607054342),(379,14794797680813739851782),(380,436899197473169440),(381,97318121750572),(382,1031427131152957484),(383,106114751733918),(384,8560320691627646812204),(385,12885336109),(386,12080128045),(387,140203706032315),(388,1148510272009805864),(389,574473397570499607670585327660),(395,2292162374489787688727234943721478),(405,9150449851206141640748),(410,8412580081103282741285),(411,547233879563930085779315630124),(412,4353868501141206482975),(416,16643981377),(422,105565197238393),(427,1062977070777532518),(429,62129185718308),(436,12886425645),(438,102262634881069),(439,8744788135112648163372),(451,1026913085091373101),(452,842266049990410284),(453,118780356360889134739636230),(455,69218862436262611849871404),(456,8707894634869057962028),(457,1031448572972048517),(458,10469416988),(464,75264081834669510554353766),(466,1031432078149599276),(467,1062975417483051052),(468,7859155246398061723692),(469,140200551866512),(471,136903761928288),(473,89070240825411),(478,108312768168068),(479,14631403719),(480,116009349562500),(481,1805968741356404742),(486,8707894651364685422636),(490,117661971955777),(491,11953940561512800755716),(492,106115019112472),(493,4353913542086423437362),(502,954875284611965060),(503,10322992783698475968646925417873894343079289290758),(504,11053810512768791986230995109550145939644113616902),(505,1967621532470229373401921438744580),(508,842272647463206956),(509,69218862341699666206670892),(510,179227241136199),(511,118210990497894),(512,14362935495),(513,13423403111),(514,990910129816895584),(518,99510097608728),(520,55531511586857),(522,7858984043633537417240),(523,105563586084892),(525,19608181959034340761665778344133828614),(526,70126147164367624667947052),(527,120407396073604),(528,105565197139996),(529,15369789542),(530,62129588412501),(531,105009199407129),(532,99517815881786),(533,8117526758668567617580),(534,1837526928123854914),(535,1769972933713297474),(536,1806001730732261442),(538,124259512262803),(539,968384433756446816),(540,124258908168355),(541,120409074065540),(543,105563585617948),(545,62129655382063),(550,8449599694789079015520),(552,1338767789881998520019520950681604),(555,1967626492089252924174547663650822),(556,55531511914573),(559,116561655931021),(561,8449626709787826757734),(562,1751958535203815490),(563,2150158272886626212480041504374800),(564,1783460091014545414),(565,118781131196211020866011172),(566,125906229436460),(567,262470491963644309505084358662),(568,292173798834994853920595116036),(569,106114550341789),(570,8781668110260619231334),(571,1338770267878103130499090403688452),(573,1062975417483559014),(577,8449626707039047524461),(582,114912724066400),(583,114912723607648),(584,114912455172192),(587,17114341520),(592,11275280437),(594,549501283724959829),(595,136902687375456),(602,12886376569),(605,508962288599146537),(606,990912328974901344),(607,508967237810757673),(611,46734747377693),(626,237703832053155936910962720774),(627,18777536138788881991925838679640244230),(629,53331682893849),(632,4169401060404647665689),(635,119311441764448),(638,119311441666144),(639,136903762042976),(641,119311307448416),(642,136903762026592),(644,19345137664821423367127046),(645,1071984269831225446),(647,1117012018962432097),(649,66498041319215767084171292),(652,69218862292147423706914938),(653,972888031169224800),(655,19948788832312304915841028),(662,508960089911697440),(664,3689785711190469746713),(670,2292162378419718993724410754703366),(671,121510733455456),(672,121510732996704),(674,121510330736736),(675,121510330343520),(676,121509793472608),(678,995415378645057633),(679,279803768465865356130528690182),(682,508966138030923824),(688,1648378493627318318),(698,968391031967522918),(700,120960775880800),(701,120960239009888),(702,75264081744580469603483712),(703,990910679237263456),(710,508960089911271441),(712,1044959371652808806),(714,15235047526),(715,1071984269830963302),(717,1116992225403764856),(726,128108474212454),(733,125359560679527),(734,30529029805961730265759748),(735,136904835670118),(737,117112149655684),(742,128108473950310),(743,136904835899494),(744,140203772993638),(745,136904567357542),(746,454910295165665305),(748,1031442525658071142),(749,1031441426146426982),(750,115460667629670),(751,136903694557286),(752,1144040213863538790),(758,136903627710566),(761,99516809453715),(764,59380809375812),(765,1121526064956604518),(767,1062975419631042662),(773,121510329974812),(779,8560307172579944448102),(787,959369537115160723),(792,9187550514281664790630),(793,486444288650321940),(794,136903493492838),(795,8449577170191053504614),(802,125908175773859),(806,959366238378934421),(807,8781695138458540515430),(820,2292162376304541661878562121261062),(826,262472306053435594436354752532),(843,75264081834669508272357478),(846,105565599039541),(847,14647012050793696116740),(848,14794586003383372529668),(849,262470491963644302907209203716),(851,15089733908562725355524),(852,277330608654923735874344075280),(853,869297544366473360),(855,1031433177661751398),(856,3318025),(857,3006729),(858,2393487759149251365153973366554628),(859,2292174755704602402217194485432326),(860,163421989087104979668874362884),(864,14499519186090680950788),(866,3252501),(873,486444291267928132),(875,486444291267928137),(880,3252517),(881,1338767792904755849467804898082820),(882,1260139121817718259694775929104011868086779908),(883,3186983),(886,105565599039533),(888,3350827),(898,217711557312578),(899,968389382095683686),(902,114359947493469),(903,207996898847158481117142654980),(904,3252549),(907,3252551),(913,1463728159052103746),(914,262470492258837264976979705860),(918,56628070391816),(923,216197523877076997),(924,900808995714924616),(927,16040583271),(930,756693807639068712),(931,139648849559684),(933,8117526748223207784580),(936,729668911339962396),(939,1031440325292630162),(941,954852191243370580),(945,810737003167514676),(949,17114292368),(953,436889297707253777),(955,106114550341728),(956,864780198695960640),(957,9187541524126987747474),(961,12483526709),(963,508962289740324937),(964,15906668763),(965,108312969625746),(969,75264192578191492407140454),(984,89070240825368),(987,16644571177),(1001,1116981777828708472),(1004,119860458913820),(1018,62129185718340),(1020,17047134377),(1021,119860459012136),(1036,508929300431577105),(1049,454886104903131141),(1051,139641131180068),(1063,837758600931737658),(1066,118780098020886115820675078),(1069,2292184664664640061592714541776902),(1073,12483231802),(1076,119860996178004),(1079,119860459208768),(1084,9187437920987948580928),(1094,4161183766),(1096,990909029164671124),(1100,92366292426792),(1101,125355600748584),(1124,106113610014769),(1130,136354073247864),(1132,62129789313061),(1159,62129319985199),(1160,531472590490353689),(1161,47834259308569),(1167,14094319715),(1175,17047388225),(1179,3763523139640452431888),(1180,184665178854596613),(1181,14832058476),(1190,2089023),(1193,8560320693827207323812),(1199,83021047152678),(1201,12483231797),(1208,47834460618772),(1209,64877763379259),(1210,990912329042010260),(1211,17114341563),(1213,972895731106521190),(1215,4161183782),(1217,3557064724),(1224,35666890761363059643064389),(1227,108307264643080),(1229,131399223705680),(1230,11953940561512800755733),(1235,60480052568105),(1237,12885893161),(1240,1062977070777671843),(1245,531476438915391510),(1251,59380540940324),(1254,118761685827731),(1256,8560320698775009304709),(1257,124259244089522),(1261,56628070391844),(1262,7919255559),(1263,139652338229271),(1268,67627213692964),(1270,328785314464317460),(1277,328785314934104084),(1280,3578997135614385790996),(1284,508962289807106084),(1285,508963389520060457),(1288,486444290798067748),(1290,486445391383535689),(1292,508960090381426720),(1293,508960089106317320),(1294,3579051196402905620505),(1295,17047175324),(1297,50583374045204),(1304,12886179893),(1305,47832916967449),(1307,118211594469399),(1313,62129654865929),(1314,67626139820052),(1317,104466155282579),(1321,139652809531549),(1323,2324505948611653345288),(1327,2393539760490063061416158186119174),(1328,102816485245076),(1330,17047224349),(1332,508962289740324917),(1336,47830433693704),(1337,531478088451285062),(1338,8117409653533988520083),(1340,7181475932),(1342,105565599522880),(1347,67626139820100),(1349,414377899861417989),(1353,7084036163647463489589),(1356,486444288650280980),(1358,50583374045252),(1360,12483256432),(1362,102266661511220),(1365,67077457846357),(1368,6174711875),(1371,70126147164367078200500387),(1374,454889953663721480),(1375,12483723329),(1376,70126147164364328548991108),(1379,508967237542289425),(1387,4169401049959085973529),(1388,104466155479194),(1392,64875347271702),(1396,4169401049958951755801),(1397,136904768676041),(1399,74960300713624030427840540),(1400,16644374593),(1405,50583239565331),(1406,117660630048832),(1407,3025491222365064036371),(1410,328789163828871193),(1411,436871705521192977),(1417,109406776270916),(1422,508967237542551600),(1427,486444291670253609),(1428,1677885447),(1429,990910679572963476),(1432,945853785531260964),(1433,106115355713581),(1434,53332421550100),(1435,62129588445220),(1436,954862087452139652),(1442,119860459159610),(1444,64875145715737),(1447,5704802324),(1453,62125561421832),(1457,869296994005762100),(1459,508942496181854240),(1465,328785315336847385),(1468,153826074712310752356334116195437035700228),(1469,15368462360),(1473,59380406231075),(1474,1512804170622910521365),(1477,106115624075313),(1478,544987237797503001),(1479,184663529318678545),(1484,436896994557108244),(1485,508966138701799465),(1486,26391030816776),(1487,454889953395154949),(1488,12886278265),(1489,11275280449),(1492,64875145846825),(1493,35665156537706858974199828),(1495,26391299301411),(1496,982944340239705695252302151686),(1502,7859150744447635071034),(1504,8449626689442029412372),(1507,1148524020402397354),(1510,67077793292365),(1512,508931499656159237),(1513,4169292948172920094745),(1514,53328394526728),(1518,6107603012),(1520,815241702440730736),(1521,531472588141281305),(1522,62127776047145),(1523,7248568412),(1526,7248552027),(1527,12886425653),(1532,454910294360268805),(1534,105011279708182),(1536,62129185767492),(1538,2150175607069896720337866078683142),(1550,436896998315434009),(1552,59380406648900),(1559,391840657452507144),(1563,486444289657053225),(1565,508962289404780564),(1566,53331682893845),(1567,59380406312996),(1568,486444290798026772),(1569,59379802611732),(1571,508962289740324884),(1574,8449626689441224106004),(1575,47834460299289),(1577,7084364974254185283648),(1581,19608405102681809402601066904623980564),(1582,508966138030661649),(1587,981896881436475563),(1588,68916741670855888258367620),(1593,14631403544),(1595,954875284611965077),(1602,8560320664682497744916),(1603,67077793423452),(1605,1117008714118381652),(1616,986392784549593245),(1618,53328394526740),(1620,436871705521209361),(1623,486444290798067732),(1625,8449599694786998206597),(1630,15090098717725802151940),(1631,50583239335955),(1639,62129185521700),(1640,125356405981249),(1641,91812442480676),(1644,119860459274312),(1652,125908712857797),(1655,12886376560),(1656,12080128024),(1659,810740296265924657),(1660,8154415749261861322805),(1664,8560320698775345209508),(1666,116560715481141),(1671,9150652539580336504876),(1677,117655663714311),(1678,69218087537911223741988928),(1680,7084364968756828586048),(1682,531472589483319315),(1684,117661972979867),(1686,1031423831544315944),(1689,125357748953229),(1691,507911),(1697,544750141209182828712700510236),(1703,102816485113893),(1705,17046544485),(1708,382828510462550021),(1710,104466155479210),(1714,56523960545025250742829084),(1721,815242252061605928),(1723,815242252062162988),(1727,7248584771),(1737,118781315506010373612421124),(1739,3557081110),(1746,121501874036756),(1748,959366237305085976),(1755,64381978345502597952192540),(1759,959369537115160733),(1769,1031423832416821381),(1783,136355079782577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf41658def1361 0x5643e68a310f96 0x1f3c0c487db001a 0x1f320acc073087e) (w 0x1f3c15e836b0c8a 0x81c3ec84ab00e6 0x10fc0ac81890fb6 0x2941f840738842)) (q (w 0xd4c1c283ab04ca 0xaf40eb87e90562 0x7e43e68a610f46 0x1f443b089c706d6) (w 0xc9403987e1082e 0x1f6c00687e70f9e 0x1f8414e84210312 0x12ac12f407380e6))) (q (q (w 0x1f3c1bc807282b3 0x97e256875680e7 0x6243ed810b1b6d 0x1aac0568204853b) (w 0x55a165c2370642 0x16dc3a8829f099a 0xa242368423052a 0x1d421b3c1890fb6)) (q (w 0x55c332829d0a32 0xd9c10387d90956 0xa24236867d0846 0x6243ed87cd06e6) (w 0x1cc4bb87830f96 0x3e4039429d8fd2 0x3e614e800d0fce 0x5f61e28b1302f9)))) (q (q (q (w 0xe141cb8ae10f99 0xadc4bf429d80e6 0x63e0c7863f056a 0xaba0ecc1d900e5) (w 0x1bec1c1835508d2 0xb6441988190d3e 0x18245c183a30fa2 0x6240ef87a30cd6)) (q (w 0x1f8400687e70fca 0x1cc1ca876101f2 0x2eac25180cc855f 0xbac1e18b3707b6) (w 0xc445a486b50d12 0x19ac3048bed0cfa 0x1e8c15782c7049e 0x343f387e50312))) (q (q (w 0x1f443b080f90fc2 0x1a7c0628750819b 0x2f1c16786fb046e 0x1f4406687cd0706) (w 0x1fa43e583a30fb6 0x6240ef86091706 0x1d8407c87e10fca 0x1ada066c073072a)) (q (w 0x2cdc1ad82d517aa 0x15e1078b9f00ae 0x1e8c02b8c5d0199 0x18245f687d10ec2) (w 0x15e07c87e10fca 0x174431f87771715 0x91a066c6910c46 0x33414e83ad0592))))) (q (q (q (q (w 0x19f404986890a46 0x15c33589770f9a 0x1fa430481d90f8e 0x1cc07c87e10fca) (w 0x343f381890fb6 0xdfc5b187ee801b 0x182429c80e280af 0x3361a2890880e7)) (q (w 0x8c066837910fd 0x77c48340cd9212 0xc5c13940e39016 0xb3c00a81f9018a) (w 0x3443282b91b7e 0x12dc3cf837b06d6 0x241c3fc880b05de 0x202c25b890703be))) (q (q (w 0x3e647f892f0ff2 0x19f40c4cc87120d 0x1ca0ecc00b10ca 0x22943cf8073813a) (w 0x3429187f91016 0x1d1c29f81a2813b 0x239c16783370c4e 0x287c0fc831b013a)) (q (w 0x148c0ec890706b6 0xf146678906813b 0xc7c199818d03f2 0x76604e87470216) (w 0x29e423f89390e49 0x13ac0da87f517da 0x1a8a123c6090a6a 0x58432c865715fe)))) (q (q (q (w 0x17e4107853b0a56 0xf146678c210b42 0x91c281815909ae 0x3944838609143e) (w 0xc7414f800d0f8a 0x22943cf81d70572 0x12dc3fc880b080e 0x44c1f0818c82c3)) (q (w 0x58604e816103b2 0xdd40ecc1d10019 0x1fe44058865000a 0x14e40394247819a) (w 0x7ac123800b001a 0x1e7c3e289070c12 0x239c3fc880b114a 0x21fc04e8161053b))) (q (q (w 0x11c40b88162813b 0x1f1402e88370312 0x22943cf83d31556 0x169c5c182690cd6) (w 0x2c9c32886590412 0x202c066809d0c2a 0x1fe407141618ff2 0x23fc04e816101c7)) (q (w 0x294c0c6409d81f2 0x13ac4f6800d01ca 0xf141e787c502e2 0x18f422182f1034e) (w 0x12042aa8bed0976 0x2e0c04e88b9114a 0x202c47f89070c12 0x353c50f40f98ff2)))))) (q (q (q (q (q (w 0x634291854706b6 0x1ae416f827082c3 0x34090811d0362 0x39408889ed13f6) (w 0x22941e283cf02c2 0x18c48386091706 0x202c071809d1172 0x62647f84b70ff2)) (q (w 0x4444fd81650019 0x7b450f416581ca 0x5940b08a611a66 0x333c3fa81f90a46) (w 0x23fc3e280e30312 0x1fe4405809d1172 0x38e07c8907096e 0xa7207cc6150129))) (q (q (w 0x239c47f86d70a46 0x3e46a9809d1172 0x22e447f80e311ce 0x2e843fc880b013a) (w 0x23c204ec0cd0ff2 0x164c62640e382f2 0x1fe45d140f991ce 0xf1450d4161819a)) (q (w 0x22e447380630132 0x1d1c48384630a32 0x198418f867d0126 0xa7c16987c510ca) (w 0x202c04e846d05fa 0x32f204cc0cd0ff2 0x8f42168747175e 0x11fc530827d0452)))) (q (q (q (w 0x1cdc5f6800d10ca 0xe041b982e717ca 0x22943cf89070c22 0x21fc3fc880b013a) (w 0x14204cc09902c2 0xb1c2f080010c52 0x24e409c88b911e2 0x1e7c0da8a011732)) (q (w 0x2c1c483809d114a 0x1fe4405809901ca 0x146066866b0f8a 0x3408880f90371) (w 0x264072833100a2 0x7fa028c09d0f8a 0x22943cf81250086 0x33402887f91016))) (q (q (w 0x101c04d80e28087 0x14404e88a50f3e 0x33433587f91016 0x1b6c04481c48133) (w 0x22635386a10e32 0x148c1238bd10015 0x3ac09080891516 0x22e403189ed13f6)) (q (w 0x239c0eb80430132 0x22943cf81110372 0x1f14483800d00a2 0x2261d187f91016) (w 0x2745308bc102ed 0x1440e887f91016 0x11b204dc0cd11ce 0x22e404d81f917a6))))) (q (q (q (q (w 0x239c02184230132 0x241c3fc880b013a 0x113445c40438f8a 0xdc09185c313da) (w 0x151c202818711e2 0x74404482970086 0x14404e87f91016 0x2e8201bc7c5001a)) (q (w 0x39a021c0cd0ff2 0x7ec1e282db173a 0x1a242fe86010906 0x22e42918bcd00c6) (w 0x146423181ed11ce 0x19f4092801f00fa 0xb4c43287470cc2 0x1e7c236800b0be6))) (q (q (w 0x1f144838051114a 0xa5c06687f91016 0x264473400b813a 0x29d445c82510a8e) (w 0x7e43a38b0504da 0x219418d8a611ba6 0xa5c005837305ce 0x10c0e8803701ca)) (q (w 0x241c0068051013a 0x2e3fc880b0f8a 0x2c04e838108d9 0x42c18f8332806f) (w 0x12f44ef89ec8087 0x113416582bb1172 0xb3c0ac82790e8e 0xe04028831b005e)))) (q (q (q (w 0x2c3e280370086 0x287c3fc880b013a 0x119a017c00b02be 0x2f3430080010c52) (w 0x310c5c7803b0236 0x14e407a81ab148a 0x241c01b802f11ce 0x1fe4405809d0f8a)) (q (w 0x2c532800b019a 0xb9c30885548003 0xbe2a3800c8017 0x6000812f1091) (w 0x2b1a01bc0450019 0xee3a7821b0ac2 0x9344c18b851b2d 0x290c09f404383fa))) (q (q (w 0x290c0a340458376 0x7e45048d7280a3 0x1fc418480008113 0x2bc404cc673068a) (w 0xe5c10f8a608137 0x4441b987ef0636 0x34b40448802813b 0x310c32880e514c2)) (q (w 0x3b452586111556 0x14bc1b987ef072e 0xe04006809d0ffa 0x1d1402682d08113) (w 0x292c2398d650ff6 0xe5c18d815f1942 0x2f1c0cf82370206 0x13246238026809b))))))) (q (q (q (q (q (q (w 0x3d462781690a62 0x752013c1b50a5e 0xccc401889b03f2 0x14d43fe83fb0c9a) (w 0x504026800d004e 0x2f1c1cb8103046e 0x125a013c7a50636 0x226c34485230496)) (q (w 0x34088867d0b32 0x1fc401387ef06ea 0x14643a2404d8136 0x200c06d828905a6) (w 0x19f408882b9009a 0x9c3f78375001a 0x125a026c09b0fe2 0x2aac2fe80db04d6))) (q (q (w 0x2aac44c87ef0cfa 0x3433e804d0ffa 0x1fc401387ef06ea 0x26c3f880890136) (w 0x44400640278002 0xf140fc8cce809b 0x1fc2044c18d0666 0x204dc87d1356)) (q (w 0x6640b3409d8ed6 0x1a3400040cd85f6 0x38e347800081b7 0x21ea073c00b10f5) (w 0x21aa07cc2e30556 0x33e441740e781ce 0x42e04288468207 0x168a088c3d510e5)))) (q (q (q (w 0x4c2090c5850c0a 0x3560ce80d5080a 0x2092c12311b5 0x1744000412f929a) (w 0x4fe2a1800c8263 0x218a0a3c37b0019 0x61c006416186e6 0x1364595824282cb)) (q (w 0x5de331824282d3 0x20bcc3070001 0xddc0e0418792ee 0x66634580008313) (w 0x33c20cec19f0421 0x1b8a0d3c1890006 0xe242c189c702b6 0x365a0d5c26503ae))) (q (q (w 0x2023c0470092 0x81c05e419d833a 0x6e631180da8363 0x6c41e641c58c7e) (w 0x320d8c0030312 0x151c0a340cb8196 0x6260c48870828f 0x2620a5c0b50295)) (q (w 0xc6c0ac41d1868e 0x7b60118aee82b3 0x68a0fec42308c5 0x9438741a38642) (w 0x3ce24e80f2804b 0x1c920ffc2270839 0xc841d44211876a 0x87e29b84588437))))) (q (q (q (q (w 0x25ea113cd371b25 0x8c19542438a02 0x56e2c1815a848f 0x297a125c02306a5) (w 0x2d3c33a42518ce2 0x9c6338841a84d7 0x213cc3ef09c9 0xe64000427d872e)) (q (w 0xaae1cd8000853b 0x2157c39f0001 0x5440064001873a 0x54e0a9800c82a3) (w 0x320b6c16d0019 0x53c006414d829a 0x5be0b7800c829f 0x320aac1550019))) (q (q (w 0x1fc00642b58a96 0x41e083800c80ff 0x32084c1090019 0x5ac00641cd839a) (w 0x436086800c82d7 0x32087c10f0019 0x1e4006407d80fa 0x71e0e3800c80f3)) (q (w 0x3215bc5410019 0x73c00642b98a92 0x7260e4800c839f 0x320c0c1810019) (w 0x60c0064185830a 0x360bf800c8307 0x66208ac15f0229 0x28a0afc63d0c46)))) (q (q (q (w 0x5fe2bc80bf0392 0xfd41ff891110e5 0x66439f80e28393 0xc7c03487788577) (w 0x1a619982970cc2 0xb2608681070ef1 0x18dc439849b1225 0x1eb415d8b0510d6)) (q (w 0x5c01187f101f2 0x173c21181e707ea 0x7e415d8023070e 0xaec0e442cb868e) (w 0x8c3068a1110d6 0x2c9a168c87b0f5a 0x16fc16881e70b02 0x7e43068a1110d6))) (q (q (w 0x1fc443d80230576 0x284443585ed15fa 0x21ec68e88770c1a 0x8c1a381f90576) (w 0x722165c32d0596 0x16fc121861715fa 0xcd43068a1110d6 0x1eb415d887b10ee)) (q (w 0xfd420941c98046 0x21ac1d083c500c6 0xc740e4806900a6 0xccc3f886610cc6) (w 0x1eb425b82cb068e 0x8ec01140698576 0x173c1ab805308ba 0x1dd40f541c98576)))))) (q (q (q (q (q (w 0x8c43d860d10ce 0x21ac25388770f5a 0x21dc19a860d1422 0x8c43d87f10392) (w 0x1a419883470576 0x61429184c880d3 0xdfc07d8bef02aa 0x21bc0e4c069105e)) (q (w 0xf1422e845f007a 0x12dc1ab80530d2e 0xdf411742438bca 0x90e034882f0486) (w 0x1eb2165c303045d 0x25c443942438486 0x1a441787ad01f6 0x27343bc42d1878a))) (q (q (w 0xb441ff85010072 0x108c121839300a6 0x90e034882f0596 0x8bc0348303105d) (w 0x1a460e882e8597 0xdbc3bd42d18f5a 0x21ca16ac15102aa 0xb8e2f282d115d6)) (q (w 0xf1422f803d0391 0x12dc2da8ac10616 0xe1451b888c8393 0x72432f866106c2) (w 0x100c3d682cb0bca 0x21cc1be824305c6 0x1a44178bef05a2 0x21bc03f81fa8393)))) (q (q (q (w 0x5340aa82fb06de 0xdf41bf8bef0392 0x7261658069105e 0x126c09183f709d1) (w 0x30443942d184ea 0x1a441787ad05a2 0x72412185e510d6 0x288c64280e08183)) (q (w 0xc3c07d82750936 0xb4615b85208487 0x21ba171c5b906de 0xb4617183dd05a2) (w 0x197c257836f0b61 0xb54121887305a2 0xdfc5f783030182 0x179416587ad0392))) (q (q (w 0x19da060c069105e 0x30a0e4c5e9075e 0x1ae035849100f2 0x18240e4852f1525) (w 0x20bc43d80c110ee 0x1e1c43d41c980d2 0x72443580c110ee 0x13fc50a85de8487)) (q (w 0x21ac09488730486 0x30443b87ad0392 0x21dc3048069105e 0x1a41a5887b0182) (w 0x1994694836080d3 0x1a417981888183 0x219c3ba80588253 0x21ec283886b0f5a))))) (q (q (q (q (w 0x62428284fb10e6 0x6e431e405980d2 0x18242be88768373 0x21ac240863d10f6) (w 0x142c311887b0a0a 0x100402c85cf0846 0x1a40c484fb0a0e 0x108c00b86168393)) (q (w 0x62427d85070802 0x5e02c85cf00d2 0xfac02980e70201 0x1a40c485070a0a) (w 0x2adc2c8424380b2 0x100402c85cf0846 0x1a40c484fb0a0e 0x90c00b87788597))) (q (q (w 0x5e0e487f10596 0x72615a813f10dd 0x14143ba820d0a79 0x21ac43d801710ee) (w 0x1a40c487ad0a0e 0x42c07380228487 0x141428386730486 0x18c2073c0690312)) (q (w 0x12046cb82491336 0x39c3f881d1105e 0x100400b88770c12 0x1414283886b09f6) (w 0x16443d80690312 0x13ec43987ad0246 0x21da00bc0690312 0x3e400b8abd0ba6)))) (q (q (q (w 0x18c43c40598046 0x1eb4034818900b2 0x39e1c0802e80b3 0x18c01180f90e59) (w 0x1eb402c812910d6 0x4a450588768253 0x744011887b00b2 0x170c0848c6880b3)) (q (w 0x5c03481890ef2 0x68c0aa83648253 0x25d443741a3846e 0x90e09f897483a3) (w 0xb2e15d80170ba5 0x3643bc83210d39 0x5c03481891656 0x4a206cc059105e))) (q (q (w 0xdfc5f783030346 0xb2c06c8059105e 0xf41f381d081b3 0x5c034818901b2) (w 0x21bc1bf813e807b 0x1a40c4803d08b6 0x18d201ec059105e 0x1a40c4803d0576)) (q (w 0x86c08785c2807b 0x3661bf8bef0606 0x62406c81c909ad 0xf415d801700d2) (w 0x36602c882f06fe 0x137c12182b510dd 0x1a40c4837f01b2 0xf402c882f002e)))))))) (q (q (q (q (q (q (q (w 0x60c1378362802f 0x16603c8164807b 0x132034c0790305 0xb419986e30702) (w 0xc5461f85a103f2 0x182451986590626 0x195c33487ac81b3 0x219c3ba8bdd0b42)) (q (w 0x4a643b83cb0c12 0x10e20d1c3c908dd 0x2f443741c98b2a 0xaac14e80a2817b) (w 0x641e0813683a3 0xba00cc0110036 0x135463b401b8366 0x86e6998164826f))) (q (q (w 0x5a6026802f02d1 0x88618e82210665 0xd82137c4470421 0xb2e191829d82a2) (w 0xb4625883930781 0x7ea16ac13101b5 0x1dc23084550066 0x1de11d83568067)) (q (w 0xb8e43983771079 0xbae19183210ec5 0x295c5b342ef954a 0x20d43f68cf700c6) (w 0x66c1ae83e1019a 0x5940c288910352 0x1f40018189021e 0xbbc55f830506f6)))) (q (q (q (w 0x66e1bb83a319de 0xbce09f82b50021 0x624177837b0336 0x66e1bb83a30006) (w 0xbbe08783e11121 0x66c1d1831b06d1 0x6a40d98164860b 0x66c18d88608367)) (q (w 0x1b743738258860f 0x161c371821705b2 0xb846008ccf0b06 0xf1400f8377060e) (w 0x21343b88d330366 0x218c44883e10cd6 0xc6c15e8cb310ba 0x66c18e831f002a))) (q (q (w 0x1edc1d180030312 0xe8c182802306d6 0x6f400d41b38336 0x6e1d180030312) (w 0x4f4489873b032d 0x8442078409085e 0x30842b9856f088e 0x1a0c42e884d028e)) (q (w 0x6241b586790cf6 0x6c29183a30006 0x6cc00f831b0ca6 0x66c18e831f002a) (w 0xdac0f186888037 0x6cc291831b0036 0xdec09f401b8336 0x6cc330801b0362))))) (q (q (q (q (w 0x66c18e831f002a 0xde41d180030312 0x111c17b8646802b 0x1bf402a843117aa) (w 0xf1403e83830082 0x13ac23f82108037 0x6e00f801b09e2 0x6c29f85451689)) (q (w 0x29e433d867d0fde 0x27746bf85a10d12 0x54186860917ce 0xbca020c4b70a46) (w 0x106020886106ea 0x3fa0a3c14d06c1 0xabc0a340ff809a 0x65e1d1824a828f))) (q (q (w 0x3fc19980150f7d 0xe8c0cb80af06f6 0xd1443b40ff86f2 0x734051419781fe) (w 0x6ce3358be28337 0x11bc079899d0235 0x264414641bd8b1a 0x25cc0de81dd15ae)) (q (w 0x2cd424e871110aa 0x11bc01d82d701e6 0x19ac29784250b1a 0x1fc0b240f38126) (w 0x7341d8407f856a 0x6740a382a90146 0x140c10d41bd8636 0x1340b4802f031a)))) (q (q (q (w 0x78e18d819c83bb 0x86e172825708dd 0x11bc351811d1951 0x86c39b8baf04af) (w 0x93c16c8bb08437 0x19ac143821b05ba 0x237c0f888b28437 0x3cc475811915ae)) (q (w 0x28cc19e8937025a 0x24c5a48ba911f6 0x2174052867d0622 0x225c3c8827d03a2) (w 0x21dc33583431006 0xe140cb88fd01fe 0x13946ac425981c6 0x46407888df06ea))) (q (q (w 0x2d245d4833d08e2 0xd0c40188970f22 0x74405282590cd6 0x21741888a3311d6) (w 0x23f4071838504fa 0x1efc07f8877032e 0x6ec602827881ff 0x120450c83c70ada)) (q (w 0x744071419795d2 0x9e617386e484b3 0x336007828f0199 0x60c150828b06c5) (w 0x3342146c15500d2 0x61c43b42bd81fe 0xdc442042bd857a 0xbc2bc40ff81fe)))))) (q (q (q (q (q (w 0x3fc42e42dd8a0a 0x53401e40ff857a 0xcc11b8284807b 0x5540a8854d054e) (w 0xce03c8165001a 0x5ac448878b02cd 0xd8c191816f02da 0x5ae158819f033a)) (q (w 0x9620b7c27d06bd 0x19f40f040918122 0x1a2453c83d10cf6 0x51c05141e19842) (w 0x5443b1423783c6 0x1b7410b4285806e 0xa42c380ef08ca 0x32bc2d385a10bf2))) (q (q (w 0x24ec0b240ef8796 0xa9e00b887c842f 0x92c15ec3770215 0x28a172cba1054e) (w 0x43c142416b82d6 0x1e40e7806902ca 0x20b40ce81470146 0xde4172414786d6)) (q (w 0x58a142c2a7033b 0x22c1348471058e 0x19ac02e8baf04da 0xd6c4f48c3f17f2) (w 0x70c10482630c2a 0x1dd407c887b00bb 0x3fc14282e510ce 0xd4a07cc19d0f5a)))) (q (q (q (w 0x1fc41bb87ed0132 0xdd4425409981f2 0x58e00b835281f3 0x19404380ab0531) (w 0x92a032c6ad0e9a 0x8c48240ab86f2 0x92e1bb8084833b 0x38613a832701c1)) (q (w 0x310c620859d0972 0x20bc3d680fb0baa 0xfe2136c6090312 0x9aa142c0370592) (w 0x2d241ed858304e2 0x126c1888973000e 0x664098817e800f 0x1dd4439808309fa))) (q (q (w 0x20e29182a710ce 0x212c04180071719 0xc944338775050a 0xa9c335886b0f5a) (w 0x7841428a7d0312 0x4a4304826d064a 0x624433809901fe 0x2f7429b80ee800f)) (q (w 0x8da041c3cb0da6 0x1c43d40ef8636 0x4a607a8c3a800f 0x1c29c80ff0f5a) (w 0xd3a003c87b0312 0x4bc519417f802e 0x1eb4439830d025f 0x5a402684f70666))))) (q (q (q (q (w 0x2640bf80af000e 0xc5408e8bfc82d3 0x1de40d582b10cd6 0xdd442582cf0c4e) (w 0x2bc19288670eea 0x21ec08ec2a70c12 0x5fc00380ff0f5a 0x6b2003c1690132)) (q (w 0x32bc36985a10426 0xf2c30a8bdd1422 0x73c28d41698eea 0x66404e86ec8333) (w 0x1c34344409d89fa 0x28c32a81cf0922 0xe1400082af1466 0x18541b9884b01c6))) (q (q (w 0x5a4435809d10e6 0x3fc00387ad0312 0x80433d86a28003 0x75453c868907a6) (w 0x87c30a8cbf0da6 0x1c1c08000813b 0xe1414e8d208003 0xc6c43980d90666)) (q (w 0x20bc0268369080a 0x1dd404c826506fa 0x401787ad10ce 0x643d80ff000e) (w 0x60008381000d 0x3bc0e780b100d5 0x20c3d487ab036e 0x994304837706d6)))) (q (q (q (w 0x4cc001875d0f5e 0x3fc04c818906f6 0x1e00083790002 0x91a06cc3770001) (w 0x6661bd8169809a 0xdec25b807505d1 0x3640d5c7a9015e 0xde400080070132)) (q (w 0x5a40a340998002 0xdec00a8377005e 0x404c800706f2 0x1e0c389628003) (w 0x79443140998002 0x36600087c3030e 0x2420a3c0230f85 0x264085409189fa))) (q (q (w 0x6b613e81bc8133 0xc2097c12f11dd 0x1e240fd40318a46 0x1a4083833102ba) (w 0xaa403c803102ca 0x76407f82ab03a2 0x38c00081ad009e 0x3643cd88a1116e)) (q (w 0x24404c80231012 0x6b44318311025e 0x36400080990046 0x246003810a8063) (w 0xd4400081d905b9 0x26600081d903ba 0x61c0b040318062 0xcca018c0310002))))))) (q (q (q (q (q (q (w 0x1374448865f03ce 0x3662f784011a66 0x1234199803f0101 0x15fc59584df0922) (w 0x1ddc1d8403f8a06 0x4be0c3813a8103 0x3542bc413b8002 0xc206ac4f701e2)) (q (w 0xb6c0e240318276 0x4ee0a1803081e3 0x576002852303c1 0xe8c3d7804b0c12) (w 0x61c027832503b2 0x3fc04c813b081a 0x4ee01880010746 0x4ec0c383750f55))) (q (q (w 0xdcc3d5413b8002 0x1920dbc00104fa 0x11ac1398269054a 0x82430a835b0a52) (w 0xec416d89db0f82 0x82430a87b9012a 0x362032c7af03b2 0x59416d803f13b6)) (q (w 0x1ea402683b1080a 0x6dc032802f06fa 0xc4339800103b2 0xfe07f813b0412) (w 0x82429c835b0f81 0x1940e187c080cb 0x1e9407f813b007e 0x1960ec83b0807f)))) (q (q (q (w 0xe8c04c815d0381 0x40e881d304fa 0x25607f86091afe 0x2d1206cc5390251) (w 0x15e422a813b8a7e 0x27b201ac1d3006a 0x2144091806300e2 0xd427b850310b2)) (q (w 0x2541ba80d9009e 0x74413e84a101fe 0xc401f81430002 0xb6c0988080806b) (w 0x36c311863f134e 0x3fc00080350c12 0x2e7c44e8470806b 0xc445a48ba9026a))) (q (q (w 0xe8c3358d3710c2 0x744052827d070a 0xd42038c0ff0002 0x2061d8877703c6) (w 0xc401a807101c5 0x10dc3fb4035807e 0x1ffc04c81c10106 0xc44519837106ea)) (q (w 0xe1413e81d10fde 0x430487650fe6 0xdd43f7407181fe 0x3c403280810107) (w 0x3fc03886090ce6 0xc401a80ed0002 0x1dc402e4035807e 0xb9c1d1827d109a))))) (q (q (q (q (w 0x12fc31180db06e6 0x13dc07380be80bb 0x28cc42288ed0096 0x82430a8c3f06fa) (w 0x38c02e838503a2 0xfc018800101fe 0x61c3f74031806a 0xd4018800106e6)) (q (w 0xd623c815e8063 0xae413b861d03f5 0xd403c857b0186 0xbfc07f81330c12) (w 0xc415581d103a6 0xc413e8b330002 0xdd402b40358002 0x413e803104ca))) (q (q (w 0x192000c0e3006a 0x2ce40b24031845a 0x92c00b403580d2 0x58c1a682bc807f) (w 0xf14291889080af 0x58a02ec5a703aa 0x1aa202bc0570156 0x36410f811b171e)) (q (w 0x15cc53c80f5143a 0x8fa032c535036a 0x168c29985850e46 0x1c65f681d50b4e) (w 0x15cc53c826f1841 0x6a4170408197da 0x182443381e0812b 0x14bc07f8a690252)))) (q (q (q (w 0x88462983328133 0x62404c81328157 0x68a04cc00100ae 0x308453c81bb035e) (w 0x12043048bed0ae6 0x30e2738646817f 0x20423f81bb035e 0x75453c802d0422)) (q (w 0xb63048bed1842 0x3742408b1309e9 0x6141e2886b0a1e 0x1a24291818d05de) (w 0x8d4425807d0cfa 0x5a40bb83f90156 0x5fc057811d009a 0x1eb404c80170c12))) (q (q (w 0x26607f800100ae 0x4ca057c0e91531 0x235204cc0570132 0x25416b40db827e) (w 0x3bc19c80b10066 0xdec32a8649085e 0x2fb453c81bf0f56 0x39410f836b1556)) (q (w 0x6240d3852f1876 0x2563ae87af0c12 0x3fc04a83770355 0x4cc04c800100ae) (w 0x664085409580ae 0xc0c4801506ee 0xdec0b484b48163 0xc0c480150162)))))) (q (q (q (q (q (w 0x26ea04ac099012a 0x1c1a04cc1490ab6 0x12040dc40b1895e 0x276297809c81bb) (w 0x219c3ba80ff0312 0x8c42e18b3081cf 0xc6c199822103f2 0x20bc073804d06d2)) (q (w 0x183402b87ad06fa 0xde407f8001012a 0x15e02b8133012a 0x19e09386b300cd) (w 0x15e02b83810129 0x188c0bc40958152 0x42c0c3836c8153 0x89c16b40e780ae))) (q (q (w 0xd0c01340e98a12 0x46e0e3819a81e3 0x188c13182db0762 0x47613e817905aa) (w 0x4d60ea856b00e1 0x50e30a863d11b2 0x10bc0d7844305ad 0x4840388135025a)) (q (w 0x18540508bed13d2 0x940334121813a 0x11fc0b880e917aa 0xb645bc40258c8e) (w 0x11fc012808d0586 0x80410982930c8e 0x2fb41b981430242 0x37404e86150142)))) (q (q (q (w 0xdcc416827d0cd6 0x20c43b683a30f52 0x3fc02b88450c2a 0x9600080e706fa) (w 0x8241ad852f03bd 0x3fc012884500cf 0x20f2012c37d0002 0x23608c812303e2)) (q (w 0x9c02b83430049 0x92013c0250002 0x14cc10d4095812a 0x6bc208826917da) (w 0x82420387c100e2 0x407f8615004e 0x12c25b8797113a 0x86a012c025012a))) (q (q (w 0x149c2998bd504d2 0x22d43e080630822 0x25444e8797004a 0x19c07f80270002) (w 0x9607f8001004e 0x25fc44680a507e5 0xca013c38503a2 0x3b2019c0ad039a)) (q (w 0x3fc00087a914d2 0x2561b8841480cf 0x9f40e381cd02d5 0xd840aa8c72813b) (w 0x341ae81668143 0x1743d881f900fa 0x27403f80a10646 0x9f401b80ed0c12))))) (q (q (q (q (w 0x8b404a83710f56 0x3fc3dc87a90f4a 0x3602b802500ce 0x36006837f0f51) (w 0x42c003c00700ad 0x2860c3886080cf 0xa0c35b819301a5 0x1b143788127020a)) (q (w 0x10bc143842d0e9a 0x16842fc86570b7a 0x14d403940a59706 0x34030806680e7) (w 0x19cc02d80ec801b 0x19e0b880e880c3 0x121c52180d10279 0x2b642d80670376))) (q (q (w 0x80c05683291949 0xc3c0c78215015e 0x18245f68d7f06e2 0x3dc05740ad84ea) (w 0x2be3048bed1532 0x18402383a30159 0x340038057004a 0xd8a056c0ff0002)) (q (w 0x1245b940d382da 0x2bc07b85330422 0x30dc319835b166e 0x29a45f680ad041a) (w 0x1c07f80610c12 0x11ba003c001001a 0x4d459b81bb0886 0x1263048bed00e2)))) (q (q (q (w 0x1860dd856b0185 0x168442d86250421 0x1c62c1890f02b6 0x4f41c6802900a1) (w 0x1c4046833d0272 0x2fb441888350092 0x129441d812d0622 0x2d2433e868900c2)) (q (w 0x1db408586090cd6 0x3443b982f48053 0x155424084430c7a 0x2d2434480610052) (w 0x20c43b6867d0622 0xa6085866b0c12 0x14630481e10059 0x350c06b810f0ec5))) (q (q (w 0x148c297883b013a 0x2fa030c03704fa 0x18402884810886 0x1db41d18029105a) (w 0x1fb411686091062 0x940068007108a 0xa607f800100ae 0x146132808506a1)) (q (w 0x11bc16b86c10bf1 0x6ec2b5844300c3 0xd6406480ce80e3 0x1a8c15f82c50632) (w 0x18416f8b9b0c7e 0x7ac024820f00e2 0x4b462e8bed1706 0x126304867d0d12))))))))) (q (q (q (q (q (q (q (q (w 0xa600380510051 0x14d450c81290059 0xe8c07f8845036a 0x343b6802500ae) (w 0xb60008029000e 0x1824028ca190101 0xb449c8065108a 0x20c40148535036a)) (q (w 0x3fc000800d000e 0x366bf81e0800f 0xa600383d900ad 0x1d4344867d0f55) (w 0xc941ad81f903c2 0x612016c7af0c12 0x1f433e80a50282 0x1eac107866b1752))) (q (q (w 0xc6c02e83c50f62 0x63414f830d063e 0x14cc3dc804d0112 0xb4291852f0a4e) (w 0x1f0430487af0eba 0xc9407f83a30052 0x94003814700ae 0x9f4158402d8002)) (q (w 0x7e46d4833280c3 0x182403981d50f72 0x9f418d82b10f82 0x1ebc3ae83750f56) (w 0x401685350052 0x15c012800701fe 0x1c07880008053 0xeb402c402d80ae)))) (q (q (q (w 0x674003405983a2 0x19f42524065804a 0x16403f80da80e3 0xeb403888e5009a) (w 0x38c01181ad10c6 0x94003805700ca 0x3ba02cc0ff0002 0x22840f540338066)) (q (w 0x1c630480230f36 0x357418d85bb0cc9 0xdd4431815904fa 0x19402c807111ca) (w 0x402b8029005a 0x1c012802301fe 0x23bc645857480e7 0x27ec45b8b9911ca))) (q (q (w 0x2cc203ac1b501ca 0x218c53081f9065a 0x1cc03a817706ea 0x8c016807111ca) (w 0x3fc3048025000e 0x4014805900ca 0x5446bb8a6080b3 0x1372032c27d15b2)) (q (w 0x247c2d283c50c16 0x3fc0fc8d77063e 0x1c025804d02ee 0x632038c059004a) (w 0x1ce02682b507ce 0x14cc0c681f504ad 0x2e0c5f686890082 0x19ac07f8265064a))))) (q (q (q (q (w 0xa402c8001005a 0x7c00380250666 0x106133828e803f 0x7c2fe822b03f6) (w 0x2d240388be100fa 0x194430867d1752 0x1e5c44e804d053e 0x94003866b0096)) (q (w 0xa402c802d00ae 0x18c5388c5a803f 0xdc42b80930092 0x32945948c470eb6) (w 0x3940268107021a 0x12633586091afe 0x182433e8aab009d 0x36297800c80cb))) (q (q (w 0x34032803310ad 0x1241d183250c12 0x148c21585f88067 0x4b434489dd08de) (w 0x19f41888ba91692 0x1963048bed1afe 0xd6c02e85230111 0x6c610405d8c12)) (q (w 0x18245f68d7f14f2 0x1c657488508037 0x148c0c682ef078a 0xc9400687710036) (w 0x1740fc83330852 0x182462e866b00ca 0xcc02e81f914c2 0x1c00f83a30092)))) (q (q (q (w 0xb407f8057004a 0x1e014800100b2 0x142006c3750141 0x24e4006860901b2) (w 0xb40038535036a 0x3fc00080570052 0x1e1a188088003 0x6e051819f06c5)) (q (w 0x17a00fc37b01f1 0xf4154402585e2 0x67c06982248053 0x73415482a10146) (w 0x4fc5a2402d838e 0xf62cc80008067 0x5f2024c0f10fd9 0x20d41d383a50902))) (q (q (w 0x1d12028c0010fda 0x13414b818d07d6 0xe9202bc2890686 0x3c43f6805107be) (w 0x88c68040518002 0xd8433281550b86 0xd0c416827d05d6 0xdcc02485cd13a2)) (q (w 0x126000842300a2 0x5ec41e84271059 0x3540ec8057030e 0x20b2028c001005e) (w 0x4743f74057830e 0x1441b980570686 0x15a024c0ed0092 0x61c041405186ea)))))) (q (q (q (q (q (w 0xf9403b40578686 0x108c2e682330b6a 0x15c02840598002 0x1cf40b940498092) (w 0xff449b87170376 0xb4c28c8be080af 0xbf4550800108da 0xc6c4e9405d8002)) (q (w 0x199202fc0010846 0x218418d8333043a 0x134211805d06e6 0x1cc019405d8002) (w 0xa2414b884f1966 0x402682d305fa 0x148c24186888067 0x19f428c874b077a))) (q (q (w 0x11b414482d30066 0xce000804d052e 0x16b40fc8cd30b2d 0x19600084230bb6) (w 0xc6c199825f0cc9 0x19442840738002 0x2c009862300e6 0xcc30882e706e6)) (q (w 0x4026842300ba 0x59403680968027 0x4017804d03b2 0x17c45740138026) (w 0x214417e80e51732 0xe041ba846d0bb6 0x6d429a800d1432 0x81c09d400d8002)))) (q (q (q (w 0xb4c21482951966 0x177202ec3750002 0x44c1c78bbd0852 0x1741ba800108da) (w 0x4c00681870702 0x2f2006c04900b6 0x12ac0d88763055a 0x90400a8665095a)) (q (w 0x4e0008423105e 0x8cc05580150665 0x421185cd13a2 0xef200ac04d06a6) (w 0x2f4255843502ae 0x17344e883a50602 0xd4c000846d0846 0x3400980150702))) (q (q (w 0x1992009c7a9001b 0xca00ac31b02b2 0x543e087ab06ea 0x1eaa019c0010846) (w 0x340198373030e 0x5417440338026 0xde400087ad0846 0x3400980330f5a)) (q (w 0x4e1198000801b 0x200ac5b70001 0xfac00040338b62 0x1361f280008093) (w 0x202dc2070001 0xf41eb405d87d2 0x1b61f1800080cb 0x2039c2290001))))) (q (q (q (q (w 0x16ac0004075847a 0x1fe2da800080ef 0x76a040c29b0001 0x27440004083807a) (w 0x2365e080008113 0x2049cc4d0001 0xbf40004097990a 0x2966748000813b)) (q (w 0x2055c9530001 0x1d5c00040ad96f6 0x14e0298000815f 0x205fc5cf0001) (w 0x17ec00040c3832a 0x33e2ec80008193 0x2068c6370001 0x16b400040d38bb6))) (q (q (w 0x36601e853081af 0x206dc6af0001 0x108c00040e78bfe 0x3b623d800081d3) (w 0x2077c1a10001 0xe4c00040f78b9a 0x3fe0a2800081f3 0x2082c6450001)) (q (w 0x7f4000410b8522 0x4661d280008227 0x2090c4830001 0x24000412783fe) (w 0x4a61d380008013 0x2096c3910001 0x11b400041359a1e 0x4ee16980008273)))) (q (q (q (w 0x20a0c22f0001 0xa5c00041018202 0x5160be80008287 0x3ca0a4ccb30001) (w 0xb44000403d807a 0x3ce05687ac8003 0x8ea0a8c34110f9 0x8c02980c9009a)) (q (w 0x13601180590f26 0x3404280bf01d2 0x28c12e827a801b 0x6040e381cd00de) (w 0x3a4044813f02a6 0x46407b80a5045a 0x1f40b240538212 0x3b40a2807e80b3))) (q (q (w 0x28e052807e80df 0xef415481f30409 0x52403b80df029e 0x4fc4e984dd0a42) (w 0x137203bc4a901d2 0x137a064c4a9014a 0x12040a240df814a 0x14c1de803710a2)) (q (w 0x3dc04481290232 0x1fba09fc0d301d2 0x199421d87ab00e2 0x28c1e280490956) (w 0x1dc287404980fe 0x19a038c0d30486 0x82c021802517aa 0x1fec66c8c7300c6))))))) (q (q (q (q (q (q (w 0x133c00a85fd031e 0x11c28780c9056a 0x9607480d304ea 0x9406f82b50031) (w 0x28409f804900e2 0x6606983a301d2 0x82c5ad8b0700cd 0xdc3f7885100c6)) (q (w 0x9613a841f03ae 0x27b4105804302e1 0x1ce43a2818f008a 0x29400a80c30bfa) (w 0x7409f8ca5004a 0x39404a810f0212 0x3a41bf83710032 0xdf406980470746))) (q (q (w 0x5041a84019801a 0xc9400c837d003b 0x34192834f001a 0x164412d83bc8033) (w 0x3dc044811900a6 0xbc06a83510802 0xc941bf80d301d2 0x341928019069e)) (q (w 0x7200cc00d06fa 0xdf400c800d064a 0xbcc0a4400d801a 0xc8c1bf83b3021e) (w 0x17c33281051062 0x244c426888f0952 0xee41db80e912e6 0x228433587af0776)))) (q (q (q (w 0x2ba4422400d801a 0x663f687a9106a 0x120407b80e900dd 0x62c1458182803b) (w 0x2ac0e4402583ee 0x45c0f386170b22 0x2fc07483490cee 0x13401f402f801a)) (q (w 0x3a400680bf005e 0xbe0748616801b 0x39a021c25d01dd 0x3a406b83ff03ce) (w 0x20d450e87ec808b 0x7ea024c83b0f52 0x3c020404d88be 0x117c1f681fb0456))) (q (q (w 0x340748015087a 0x1fb456b8844801f 0x6a00ac7a9106a 0xa340e681c70542) (w 0x134096401b82aa 0x1060068141045a 0x1ea026c01301d9 0xb343ad828f04fa)) (q (w 0x81401c80cf00da 0x8b4006812d0082 0x9244af40538282 0x215a02fc0cf0162) (w 0x12041b8863d0152 0x16c434805f115a 0xc3c00680530bfa 0x190a029c37d0266))))) (q (q (q (q (w 0x6ec2b485fd05ea 0x30bc09e827f025a 0x1541fa84190c46 0xb0404080db08ea) (w 0x28cc092833f0492 0xe8c07487b90266 0x3446d878504ca 0x2e40994055845a)) (q (w 0x1004020850b0bfa 0x340748055115a 0x19ac029837d01ee 0x14e006883b061e) (w 0x2aac058865512bd 0x92409485fd0216 0x740994055819e 0x760a08055106a))) (q (q (w 0x1561bf811b0471 0x3dc074864f0262 0x3ec50c87b280bf 0x14bc11c8c430352) (w 0x17c02085fd0266 0x1d8a00ec66b003a 0x2ccc13e82cb01f2 0x3a401c838106fa)) (q (w 0x4cc30880dc8073 0x20d41b9882d04fa 0x7401c837d00bf 0x1c440158064803b) (w 0x2a741e281188073 0x10a033c83d0a5e 0x15403340438262 0x94c19f40558086)))) (q (q (q (w 0x28cc09182710a12 0x2aac32a87a90b1a 0x288c04c81330c22 0x20f42978373080e) (w 0x346c1d1883100be 0x7402a837d0cd6 0x2f3401e401d80a6 0x20b433e8ba91692)) (q (w 0x1db441880d9006e 0x31c0108450807b 0x2ea405b833f023e 0x20c401b882d0622) (w 0x20b2010c1d70eda 0xf4010837500c2 0x34406788450492 0x20ec29787ed0cd6))) (q (q (w 0x65a01ec4e1001a 0x543d4840b16b6 0x3441d80190092 0x21143f6876d1062) (w 0x841304015906a 0x1db43358249014e 0x64400a40198fda 0x286424084250ada)) (q (w 0x14bc1d1803d106a 0x56422800d1076 0x86138831304a1 0x14b421886c703d1) (w 0xfd400c8a731a4a 0x264074850b0b2e 0x101c01080d70cd6 0x20c43b687ed1446)))))) (q (q (q (q (q (w 0x1bfa00cc00d1076 0xb7c1c182450d62 0xf6043824f1752 0x1c4412a860f00c9) (w 0xf422b803b0aae 0x26421280190c46 0x101c010802b0cd6 0x1db43f6852f1446)) (q (w 0x66006883b1062 0xbe4143871100c9 0x6461e84c708fe 0x126c2128831080e) (w 0x14bc54e8a230056 0xaca00cc00d1076 0x21c04582c50106 0x1d343708b1d0ac2))) (q (q (w 0xf1c21782870d6e 0xac00c88351322 0x20f45118a9d0132 0xe8c4228015084a) (w 0x14bc3b688310cd6 0x56006883b0fda 0x194c14380390981 0x2aac6218bed08fe)) (q (w 0x1844005842517ca 0x1fb42978015108a 0x56006883b1062 0x3406880371a09) (w 0x5d4251851e8033 0x16441fa827f1226 0x4940d98ca90492 0x222c18780e90416)))) (q (q (q (w 0x643dc800d11b6 0x343fe837f06fa 0x74335801501ae 0x2f545ad80568033) (w 0x1ee4240806315ae 0x11da01cc00d11c6 0x6cc6178a711952 0xc3c1058063024a)) (q (w 0xe43dc84e11116 0x543fe8019115a 0x2200cc00d003a 0x144c151802d0036) (w 0x261d1812b10c2 0x69200dc0290545 0xb63f7803701a2 0x75c124838b0165))) (q (q (w 0xc3c27080d1019e 0x1fa01ccafb008e 0xf1416587b10202 0x1eac3dd8037153a) (w 0x3ec013803901d2 0x35c016854f01fa 0x11c1be800915f6 0xb61bf852f06e2)) (q (w 0x9f450c81a90035 0x4ac29787ef0fee 0xa43d5401b8746 0x1ecc50c81a90546) (w 0x153c07e80fb004e 0xdf4004802d0036 0x11c57d8ab106e2 0x64297812b06fe))))) (q (q (q (q (w 0x7400a866b0746 0x56006804e8013 0x662978a871555 0x1fc00dc5fd078a) (w 0x35c074813901fe 0x2ec423f8704803b 0x3141738be504f2 0xccc05781f901e2)) (q (w 0x39401589dd0cca 0x2ac400c84290caa 0x18441b986891886 0x1fa013c66b0a5e) (w 0x9c00e40298396 0x3a4089804b002a 0x6c019401d801a 0x174008401b80fe))) (q (q (w 0x17f4090800f077a 0x10c2007c13901d2 0xe0c42886fd078e 0x2fb455580190cfa) (w 0x4ec0a1831f001e 0x109455880e5013a 0xe8c074852f0126 0x340258139064a)) (q (w 0x3404f4011802a 0x3c400588508033 0x1d408683330636 0x4400c802706e6) (w 0x24074801d002a 0x3d404e87aa8023 0x4e41ba809301ca 0x4400a838101d2)))) (q (q (q (w 0x50400d40098012 0x3a404d837d01ee 0x340d3882f0312 0x3a400d40118012) (w 0x3dc009800d0312 0x2b2008c0110012 0x26c00681890006 0x244001c0110012)) (q (w 0xc13280070013 0x460f6809c800f 0x45455580370175 0x4d419984350fa6) (w 0x44c07f859b0bfa 0x4e400688e501d2 0x265c09040158006 0x120403180e91556))) (q (q (w 0x287400888630cfa 0x51c4828015116e 0xc404800d11ca 0x3040f780ce8023) (w 0x34074827d02de 0x1140398028802b 0x6606b80e901a2 0x44c2cd801502c1)) (q (w 0xc00380090022 0x22dc00589048037 0x202400480110036 0xc0a88003000e) (w 0xc403581d08007 0x32c0c38b33045a 0x20ba003c0030086 0x340c480098432)))))))) (q (q (q (q (q (w 0xffc000808e8017 0x126c070400181d2 0xb8c04b89831446 0x3cc0a0818901f6) (w 0xdc000800b01ee 0x2fbc0058303001a 0x600180070016 0x60c22f82810259)) (q (w 0x3415182fb029a 0x319c15b8034800f 0x16c03c8167019a 0x5ec02082ab03a2) (w 0x32c006822d0282 0x2e00181870086 0x400581871665 0xddc08180068017))) (q (q (w 0x62400480430196 0x6240048bef001a 0xc0048303001a 0x3400581890002) (w 0x2ebc464833a8003 0xd42003c313049a 0xdec41740018002 0x2004c00100a2)) (q (w 0x92000c00906fe 0x4c074831d04b6 0x43402c4009809a 0xadc21a8009083e) (w 0x4c03f845d017a 0x32c02680f701d2 0x1fc22e823b0086 0x13407b80e90026)))) (q (q (q (w 0xc6c00f40098686 0x2f407484af0cca 0x2429c8a9d0222 0x4c03f845d078a) (w 0x62402680f701d2 0x3400180010686 0xef421a83be8013 0x4e403f8113005e)) (q (w 0x3fc02d80d701d2 0xadc03482588017 0x2c18e81270316 0x2e06b81d901d2) (w 0x1eac00280211b49 0x346c3f78859109a 0x19ac1b98429002a 0x101c089800b0032))) (q (q (w 0x2e0ec800d009e 0x4618f81070275 0x19f4086807d042d 0x4e00887ef0e8a) (w 0xae4344867d1689 0x4c0028523056e 0x764006804b001e 0x1fea007c011030e)) (q (w 0x60c0c580c308a6 0x460ec857b0296 0xadc15c81370185 0x4c00280108027) (w 0x61c007831d053e 0x3e00681d901d2 0x3ac34f87050d11 0x18c5e8852308fa))))) (q (q (q (w 0x19ac0028be5000e 0x1fbc42687710f56 0x18441b9811d10a2 0x12c0ec800b001e) (w 0x310a002c00d009e 0xdd43d580f5011a 0x14e40748139030e 0x141c0800d009e)) (q (w 0x24000800306a6 0x1615c88d48003 0x38c0e8848f11a9 0x1e2bd80030002) (w 0x1a004c0010121 0xcbc0c540078006 0x74405a818302ca 0x76415b80e30af6))) (q (q (w 0x2c0ec80068017 0x2c00280e90006 0x4001800901d2 0xc000812e8007) (w 0xbb2000c00102a2 0xfc0428001030e 0xd1400040038002 0x141bc8016800b)) (w 0xaec00080030046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h52 h58 h62 h63 h64 h76 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,Z871,Z1813,(R u62 Z2755 62)⟩,⟨⟨(R Z296 u69 69),Z4079,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1041,Z2028,(R u62 Z3166 62)⟩,⟨⟨Z462,(R Z4158 u120 120),Z462,Z462⟩,Z1219,Z2257,Z3604⟩,⟨(R Z701 u94 94),(R u62 (R u30 Z1520 30) 62),Z2488,Z3919⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,Z892,Z1865,(R (R (R Z2803 u117 117) u120 120) u126 126)⟩,⟨⟨(R u71 Z331 71),Z4097,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1109,(R u57 Z2076 57),Z3323⟩,⟨(R u27 Z499 27),(R u121 Z1279 121),(R (R Z2325 u111 111) u125 125),Z3666⟩,⟨(R u71 Z742 71),(R Z1604 u91 91),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,Z913,(R u101 Z1898 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u71 Z370 71),Z4117,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3390⟩,⟨Z599,(R (R (R u27 Z1366 27) u28 28) u155 155),Z2359,Z3756⟩,⟨Z779,(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u52 52) u179 179),(R (R Z3956 u76 76) u120 120)⟩⟩,⟨⟨⟨Z160,(R Z4061 u120 120),Z160,Z160⟩,(R Z964 u91 91),(R u101 Z1939 101),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z431 65),Z4135,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1191,Z2170,Z3491⟩,⟨(R u30 Z662 30),(R (R Z1496 u94 94) u125 125),(R Z2408 u63 63),Z3897⟩,⟨(R u1 Z828 1),Z1753,Z2683,Z3974⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z877,Z1819,(R u62 Z2764 62)⟩,⟨⟨(R u7 Z306 7),Z4084,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1051,Z2033,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z473,(R Z4166 u63 63),Z473,Z473⟩,(R Z1231 u120 120),Z2266,Z3611⟩,⟨Z705,(R u27 Z1558 27),(R u57 Z2499 57),Z3923⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4014,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1869,Z2813⟩,⟨⟨(R u7 Z340 7),Z4103,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1123 u94 94),(R u121 Z2093 121),Z3328⟩,⟨Z515,(R u30 Z1305 30),(R u62 Z2335 62),Z3690⟩,⟨Z758,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2573,(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4033 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z392 1),Z4121,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1163 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424⟩,⟨(R Z621 u5 5),(R u92 Z1438 92),Z2370,Z3816⟩,⟨Z788,Z1724,Z2623,Z3961⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,Z976,Z1958,(R u57 Z3002 57)⟩,⟨⟨Z443,Z4140,Z443,Z443⟩,Z1197,(R (R Z2194 u44 44) u171 171),Z3501⟩,⟨(R Z674 u142 142),(R u30 Z1503 30),Z2444,Z3901⟩,⟨(R u65 Z843 65),Z1757,Z2693,(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,Z882,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u62 Z2768 62)⟩,⟨⟨(R u7 Z316 7),Z4088,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1076,Z2055,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨Z485,(R u57 (R u27 Z1248 27) 57),(R Z2275 u76 76),Z3635⟩,⟨(R u7 Z714 7),(R Z1577 u63 63),(R u121 Z2516 121),Z3927⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4020,(R u65 Z63 65),(R u65 Z63 65)⟩,Z904,(R u37 Z1880 37),Z2850⟩,⟨⟨(R u7 Z344 7),Z4107,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1128 u94 94),(R u121 Z2106 121),Z3357⟩,⟨(R (R Z544 u76 76) u91 91),(R u92 Z1328 92),Z2342,Z3701⟩,⟨Z769,(R (R Z1656 u94 94) u128 128),(R Z2589 u122 122),(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u27 Z926 27),(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z402 1),(R Z4125 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1171 71),Z2156,Z3446⟩,⟨Z631,(R u92 (R (R Z1444 u76 76) u91 91) 92),(R Z2379 u126 126),Z3823⟩,⟨Z800,Z1729,(R Z2644 u123 123),Z3966⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4070,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z451,(R Z4146 u63 63),Z451,Z451⟩,Z1201,(R Z2220 u123 123),Z3525⟩,⟨Z683,(R u62 (R u30 Z1507 30) 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u65 Z851 65),Z1762,(R u37 Z2703 37),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z886,Z1848,Z2776⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1103,Z2064,Z3319⟩,⟨Z493,(R u57 Z1254 57),(R Z2299 u173 173),Z3651⟩,⟨(R u7 Z725 7),Z1588,Z2541,(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4024,(R u65 Z68 65),(R u65 Z68 65)⟩,Z908,(R u101 Z1889 101),Z2869⟩,⟨⟨(R u71 Z366 71),(R Z4113 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2122,Z3384⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R u27 Z1362 27) u28 28) u155 155),(R u62 Z2348 62),Z3750⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),(R Z3951 u76 76)⟩⟩,⟨⟨⟨Z156,Z4057,Z156,Z156⟩,Z940,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z421 65),(R Z4131 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1177,(R Z2166 u122 122),Z3471⟩,⟨Z644,(R Z1473 u157 157),Z2386,Z3866⟩,⟨(R u1 Z814 1),Z1737,Z2676,Z3970⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,(R u92 Z1014 92),Z2011,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z455,(R Z4152 u63 63),Z455,Z455⟩,Z1206,Z2251,Z3599⟩,⟨Z691,(R u62 (R u30 Z1515 30) 62),(R (R Z2484 u111 111) u128 128),Z3912⟩,⟨Z864,Z1787,(R u37 Z2719 37),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3993,(R u1 Z6 1),(R u1 Z6 1)⟩,Z873,Z1814,(R u62 Z2758 62)⟩,⟨⟨(R u7 Z303 7),Z4080,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1046 u5 5),Z2029,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z465,(R Z4161 u63 63),Z465,Z465⟩,Z1220,Z2260,Z3608⟩,⟨(R Z702 u94 94),(R u30 Z1521 30),(R u57 Z2490 57),Z3920⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4011,(R u1 Z38 1),(R u1 Z38 1)⟩,Z894,Z1866,Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4098,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1112,(R u57 Z2080 57),Z3324⟩,⟨(R u27 Z503 27),(R u121 Z1280 121),Z2329,Z3668⟩,⟨(R u71 Z745 71),Z1606,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,Z914,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3412⟩,⟨Z615,(R u92 Z1431 92),Z2362,Z3757⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u52 52) u179 179),(R Z3957 u76 76)⟩⟩,⟨⟨⟨Z161,Z4062,Z161,Z161⟩,(R Z968 u91 91),(R u101 Z1940 101),(R u121 Z2944 121)⟩,⟨⟨Z436,(R Z4136 u120 120),Z436,Z436⟩,Z1193,Z2188,Z3495⟩,⟨(R u30 Z664 30),(R (R Z1497 u94 94) u125 125),Z2435,Z3898⟩,⟨(R u1 Z830 1),Z1754,Z2687,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3998 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z878,Z1822,Z2765⟩,⟨⟨(R u7 Z311 7),Z4085,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1054,Z2034,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z476,(R Z1233 u120 120),(R Z2272 u76 76),Z3613⟩,⟨(R u7 Z707 7),(R u27 Z1559 27),(R u57 Z2503 57),Z3924⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4016 u63 63),(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,Z1870,(R Z2830 u63 63)⟩,⟨⟨(R u7 Z341 7),Z4104,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1124 u94 94),(R u121 Z2096 121),Z3351⟩,⟨Z532,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2339 62),Z3691⟩,⟨Z759,(R u92 Z1637 92),Z2579,(R Z3944 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4050,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z918,(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z395 1),Z4122,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1165 71),Z2145,Z3425⟩,⟨Z626,(R u92 (R (R Z1441 u76 76) u91 91) 92),Z2373,Z3818⟩,⟨Z794,Z1726,Z2626,Z3962⟩⟩,⟨⟨⟨Z186,Z4067,Z186,Z186⟩,Z982,(R u37 (R u7 Z1962 7) 37),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,Z1198,(R (R Z2195 u44 44) u171 171),Z3506⟩,⟨Z679,(R u62 (R u30 Z1504 30) 62),Z2450,Z3902⟩,⟨(R u65 Z845 65),Z1758,(R Z2696 u120 120),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u62 Z2770 62)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u30 Z1087 30),(R Z2058 u120 120),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z486,(R u57 (R u27 Z1250 27) 57),Z2276,Z3641⟩,⟨(R u7 Z716 7),Z1581,(R u121 Z2523 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,Z905,(R u37 Z1883 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u71 Z362 71),Z4108,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1129,(R u121 Z2109 121),Z3359⟩,⟨Z547,(R (R Z1339 u94 94) u122 122),(R u62 Z2343 62),Z3703⟩,⟨Z770,Z1659,Z2590,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u27 Z928 27),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨(R Z410 u137 137),Z4126,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u71 Z1172 71),Z2158,Z3449⟩,⟨Z632,(R u92 (R (R Z1445 u76 76) u91 91) 92),(R Z2380 u126 126),Z3824⟩,⟨Z804,Z1732,(R Z2645 u123 123),Z3967⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4071,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z3052⟩,⟨⟨Z452,Z4147,Z452,Z452⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3545⟩,⟨Z685,(R u62 (R u30 Z1509 30) 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u65 Z854 65),Z1763,(R u37 Z2712 37),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z887,Z1852,Z2798⟩,⟨⟨(R u71 Z327 71),Z4094,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1105,(R u57 Z2067 57),Z3320⟩,⟨Z494,(R u121 Z1268 121),(R u101 Z2307 101),Z3661⟩,⟨(R u71 Z733 71),Z1589,Z2547,Z3933⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,(R u101 Z1890 101),Z2875⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2124,Z3385⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R u27 Z1363 27) u28 28) u155 155),(R u62 Z2349 62),Z3752⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),Z2594,(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z157,Z4058,Z157,Z157⟩,Z947,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z422 65),Z4132,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1182,(R Z2167 u122 122),Z3472⟩,⟨(R Z647 u69 69),Z1487,Z2389,Z3868⟩,⟨(R u1 Z819 1),Z1749,Z2677,Z3971⟩⟩,⟨⟨⟨Z289,(R Z4075 u120 120),Z289,Z289⟩,Z1019,Z2022,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z456,(R Z4154 u120 120),Z456,Z456⟩,Z1209,Z2252,Z3601⟩,⟨Z693,(R u62 (R u30 Z1516 30) 62),(R (R Z2485 u111 111) u128 128),Z3913⟩,⟨Z865,Z1788,(R Z2722 u181 181),Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3994,(R u1 Z10 1),(R u1 Z10 1)⟩,Z875,Z1817,Z2760⟩,⟨⟨(R u7 Z304 7),Z4082,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1047 u5 5),Z2030,(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨Z466,(R Z4162 u120 120),Z466,Z466⟩,Z1222,Z2261,Z3609⟩,⟨(R Z703 u94 94),Z1553,(R u57 Z2493 57),Z3921⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,Z1867,Z2807⟩,⟨⟨Z334,(R Z4101 u63 63),Z334,Z334⟩,Z1115,(R u57 Z2083 57),Z3325⟩,⟨(R u27 Z509 27),Z1288,Z2330,Z3670⟩,⟨(R u71 Z748 71),Z1614,(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4030 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z915,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z387,Z4119,Z387,Z387⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨Z618,(R u92 Z1433 92),Z2366,Z3773⟩,⟨Z782,Z1712,(R (R Z2618 u52 52) u179 179),(R (R Z3959 u63 63) u76 76)⟩⟩,⟨⟨⟨Z163,(R Z4064 u63 63),Z163,Z163⟩,Z970,(R u101 Z1941 101),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z440,Z4137,Z440,Z440⟩,Z1194,(R (R Z2191 u44 44) u171 171),Z3496⟩,⟨(R u30 Z668 30),(R (R Z1498 u94 94) u125 125),Z2437,Z3899⟩,⟨(R Z833 u145 145),Z1755,Z2688,(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z879,Z1825,Z2766⟩,⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1072 u69 69) u117 117),Z2048,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z483,Z1235,(R Z2273 u76 76),Z3632⟩,⟨(R u7 Z710 7),(R u27 Z1564 27),(R u57 Z2506 57),Z3925⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4018,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u37 Z1873 37),(R Z2831 u63 63)⟩,⟨⟨(R u7 Z342 7),Z4105,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1126 u94 94),(R u121 Z2100 121),Z3352⟩,⟨(R (R Z540 u76 76) u91 91),(R u92 Z1316 92),Z2340,Z3692⟩,⟨Z764,(R u92 Z1638 92),Z2583,(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u27 Z919 27),(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z396 1),Z4123,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1167 71),Z2152,Z3427⟩,⟨Z628,(R u92 (R Z1442 u91 91) 92),(R Z2376 u126 126),Z3820⟩,⟨Z798,Z1727,(R Z2641 u123 123),Z3964⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4068,(R Z188 u76 76),(R Z188 u76 76)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z447,(R Z4143 u120 120),Z447,Z447⟩,Z1199,(R (R Z2217 u111 111) u123 123),Z3521⟩,⟨Z680,(R u30 Z1505 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u65 Z847 65),Z1760,(R Z2698 u120 120),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z884,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u62 Z2771 62)⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 Z1091 30),(R Z2060 u120 120),Z3317⟩,⟨(R Z488 u76 76),(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3644⟩,⟨(R u7 Z722 7),Z1582,(R u121 Z2529 121),Z3930⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,Z906,(R u37 Z1885 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u71 Z364 71),(R Z4110 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1135 7),Z2112,Z3373⟩,⟨Z548,(R u27 Z1358 27),(R u62 Z2345 62),Z3706⟩,⟨Z771,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u27 Z932 27),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z415 65),Z4127,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1174 71),Z2161,Z3469⟩,⟨Z635,Z1447,(R Z2381 u126 126),Z3825⟩,⟨(R Z809 u76 76),Z1734,(R Z2646 u123 123),Z3968⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,(R u92 Z1001 92),(R u101 (R u71 Z1997 71) 101),(R u92 Z3098 92)⟩,⟨⟨Z453,(R Z4149 u120 120),Z453,Z453⟩,Z1203,(R (R Z2222 u111 111) u123 123),Z3546⟩,⟨Z687,(R u62 (R u30 Z1510 30) 62),(R (R Z2482 u111 111) u128 128),Z3909⟩,⟨(R u65 Z856 65),Z1765,(R u37 Z2714 37),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z889,Z1855,(R (R (R Z2800 u117 117) u120 120) u126 126)⟩,⟨⟨(R u71 Z328 71),(R Z4095 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1106,(R u57 Z2070 57),Z3321⟩,⟨(R u27 Z496 27),(R u121 Z1270 121),(R u101 Z2311 101),Z3663⟩,⟨(R u71 Z736 71),Z1594,Z2551,Z3934⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,Z910,(R u101 Z1891 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),Z2126,Z3386⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R u27 Z1364 27) u28 28) u155 155),Z2351,Z3753⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2610,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z158,Z4059,Z158,Z158⟩,Z950,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u65 Z424 65),Z4133,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1183,(R Z2168 u122 122),Z3488⟩,⟨(R Z651 u69 69),Z1490,(R Z2406 u63 63),(R Z3895 u76 76)⟩,⟨(R u1 Z821 1),Z1750,Z2681,Z3972⟩⟩,⟨⟨⟨Z290,Z4076,Z290,Z290⟩,Z1023,Z2023,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z460,Z4155,Z460,Z460⟩,Z1210,Z2254,Z3602⟩,⟨Z696,(R u62 (R u30 Z1518 30) 62),(R (R Z2486 u111 111) u128 128),Z3914⟩,⟨Z866,Z1791,Z2753,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3995 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,Z1818,(R u62 Z2762 62)⟩,⟨⟨(R u7 Z305 7),Z4083,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1050,Z2031,(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z472,(R (R Z4164 u63 63) u120 120),Z472,Z472⟩,Z1225,Z2263,Z3610⟩,⟨(R Z704 u94 94),(R u27 Z1554 27),(R u57 Z2497 57),Z3922⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4013 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,Z897,Z1868,Z2810⟩,⟨⟨(R u7 Z339 7),(R Z4102 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1118,Z2086,Z3327⟩,⟨(R u27 Z512 27),(R u30 Z1293 30),(R u62 Z2332 62),Z3689⟩,⟨(R Z754 u111 111),(R u30 Z1620 30),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4031,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z916,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z389 1),Z4120,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1161 71),(R (R Z2142 u58 58) u170 170),Z3417⟩,⟨(R Z620 u5 5),(R u92 Z1435 92),Z2368,Z3811⟩,⟨Z787,Z1723,(R (R Z2619 u52 52) u179 179),Z3960⟩⟩,⟨⟨⟨Z164,Z4065,Z164,Z164⟩,Z973,Z1957,(R u57 Z3001 57)⟩,⟨⟨Z441,(R Z4139 u63 63),Z441,Z441⟩,Z1195,(R (R Z2193 u44 44) u171 171),Z3498⟩,⟨(R u30 Z671 30),(R u30 Z1501 30),Z2439,Z3900⟩,⟨(R u65 Z840 65),Z1756,Z2689,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,Z880,Z1831,(R u62 Z2767 62)⟩,⟨⟨(R u7 Z315 7),Z4087,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1075 u69 69) u117 117),Z2052,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨Z484,(R u57 (R u27 Z1239 27) 57),(R Z2274 u76 76),Z3633⟩,⟨(R u7 Z713 7),(R u27 Z1565 27),Z2511,Z3926⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4019,(R Z61 u130 130),(R Z61 u130 130)⟩,Z903,(R u37 Z1879 37),(R Z2832 u63 63)⟩,⟨⟨(R u7 Z343 7),Z4106,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1127 u94 94),(R u121 Z2102 121),Z3353⟩,⟨(R (R Z543 u76 76) u91 91),(R u92 Z1317 92),(R u62 Z2341 62),Z3696⟩,⟨Z765,(R u92 Z1649 92),(R Z2588 u122 122),(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u27 Z922 27),(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z398 1),(R Z4124 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1169 71),Z2154,Z3443⟩,⟨Z629,(R u92 (R (R Z1443 u76 76) u91 91) 92),(R Z2378 u126 126),Z3821⟩,⟨Z799,Z1728,(R Z2642 u123 123),Z3965⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4069,(R Z189 u76 76),(R Z189 u76 76)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u37 (R u7 Z1973 7) 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z450,Z4144,Z450,Z450⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨Z682,(R u30 Z1506 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3904⟩,⟨(R u65 Z849 65),Z1761,(R Z2699 u120 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z885,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u62 Z2773 62)⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u30 Z1094 30),(R Z2061 u120 120),Z3318⟩,⟨(R Z490 u76 76),(R u57 Z1253 57),(R u37 Z2287 37),Z3645⟩,⟨(R u7 Z723 7),Z1583,(R Z2537 u117 117),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R u65 Z67 65),(R u65 Z67 65)⟩,Z907,(R u37 (R Z1888 u5 5) 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u71 Z365 71),Z4111,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2117,Z3382⟩,⟨Z551,(R u27 Z1360 27),(R u62 Z2346 62),Z3746⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z155,Z4056,Z155,Z155⟩,(R u27 Z935 27),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z418 65),(R Z4130 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1175 71),(R Z2164 u122 122),Z3470⟩,⟨Z637,(R u30 Z1450 30),Z2383,Z3854⟩,⟨Z811,Z1735,Z2675,Z3969⟩⟩,⟨⟨⟨Z285,Z4073,Z285,Z285⟩,(R u92 Z1010 92),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z454,Z4150,Z454,Z454⟩,Z1205,Z2250,Z3550⟩,⟨Z689,(R u62 (R u30 Z1513 30) 62),(R Z2483 u111 111),Z3910⟩,⟨Z859,Z1773,(R u37 Z2716 37),Z3987⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z891,Z1861,(R (R (R Z2801 u117 117) u120 120) u126 126)⟩,⟨⟨(R u71 Z330 71),(R Z4096 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1108,(R u57 Z2074 57),Z3322⟩,⟨Z497,(R u121 Z1271 121),(R u101 Z2320 101),Z3665⟩,⟨(R u71 Z739 71),Z1595,Z2560,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z912,(R u101 Z1895 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u71 Z369 71),Z4116,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),Z2135,Z3388⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R u27 Z1365 27) u28 28) u155 155),Z2356,Z3754⟩,⟨Z778,(R u101 (R u65 Z1698 65) 101),Z2613,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z159,Z4060,Z159,Z159⟩,Z956,(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z430 65),Z4134,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1189,(R Z2169 u122 122),Z3489⟩,⟨Z652,(R (R Z1495 u94 94) u125 125),(R Z2407 u63 63),(R Z3896 u76 76)⟩,⟨(R u1 Z827 1),Z1752,Z2682,Z3973⟩⟩,⟨⟨⟨Z293,(R Z4078 u63 63),Z293,Z293⟩,Z1034,Z2025,(R u57 Z3123 57)⟩,⟨⟨Z461,(R Z4157 u63 63),Z461,Z461⟩,Z1213,Z2255,Z3603⟩,⟨(R Z699 u94 94),(R u62 (R u30 Z1519 30) 62),(R Z2487 u128 128),Z3916⟩,⟨Z868,Z1799,Z2754,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
