import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131954281152576) (lf 286739) (lf 286739)) (lf 106114751783081) (lf 14967070875) (lf 3375401)) (node (lf 29139004465171) (lf 7084382990303170461848) (lf 59930162520101) (lf 3359063)) (node (lf 10805829783) (lf 125908377215173) (lf 62129856929895) (lf 12080021511)) (node (lf 22542605918217) (lf 62128917192721) (lf 1711436586065690716) (lf 116559507521576))) (node (node (node (lf 319495) (lf 16107044931) (lf 319495) (lf 319495)) (lf 3691405347) (lf 139103053766869) (lf 3424565)) (node (lf 116558702772373) (lf 139100906021037) (lf 1612349146650951718) (lf 3514795)) (node (lf 87046201075363972919820304) (lf 44535120453641) (lf 1657386792661942320) (lf 14362001415)) (node (lf 58827831877675) (lf 14698586323) (lf 3162371) (lf 116559775957036))) (node (node (node (lf 756688309946753158) (lf 15301640271) (lf 756688309946753158) (lf 756688309946753158)) (lf 103915996995733) (lf 12913153249393488019486) (lf 3408193)) (node (lf 18143619751945) (lf 4362526751) (lf 68727060930667) (lf 3285391)) (node (lf 87650737709102135901454371) (lf 1679555) (lf 2056403) (lf 13087473688)) (node (lf 1062952877965025420) (lf 990909030104334484) (lf 3211529) (lf 126455917625396))) (node (node (node (lf 1433759) (lf 126458870415456) (lf 1433759) (lf 1433759)) (lf 1107986125593821334) (lf 1585320401323032608) (lf 3490121)) (node (lf 10404369013426501148690) (lf 581699) (lf 139104127639725) (lf 3375485)) (node (lf 55528894275589) (lf 14832738501) (lf 1769656) (lf 116558702215196)) (node (lf 35737416622125) (lf 14564384969) (lf 3424537) (lf 17047142454)))) (node (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 68725987057755) (lf 3522857)) (node (lf 46731190542357) (lf 846779546229620890) (lf 13134568224772871192612) (lf 3490135)) (node (lf 1318945) (lf 1026937276964839618) (lf 140203907735787) (lf 12483354682)) (node (lf 1333088032240467976) (lf 132505178579145) (lf 208915598770268) (lf 126455112319016))) (node (node (node (lf 1368199) (lf 2080835) (lf 1368199) (lf 1368199)) (lf 12282405043) (lf 139103322218701) (lf 3359031)) (node (lf 30238247673875) (lf 139101174472885) (lf 135255433986214) (lf 3424613)) (node (lf 106113677893785) (lf 1477220814650114056) (lf 132507124760752) (lf 15301640199)) (node (lf 10994736881380318601250) (lf 51132995624981) (lf 3252619) (lf 126455380754476))) (node (node (node (lf 42334217805837) (lf 123159530176596) (lf 42334217805837) (lf 42334217805837)) (lf 103366241173652) (lf 140202833862815) (lf 3522881)) (node (lf 1261025489527685128) (lf 1432176570965278750) (lf 68727060930661) (lf 3441009)) (node (lf 29140078338083) (lf 1925315) (lf 2089207) (lf 125354526933016)) (node (lf 7449485359) (lf 1540282755446358038) (lf 3244301) (lf 105565330604086))) (node (node (node (lf 2214731785) (lf 131956697071716) (lf 2214731785) (lf 2214731785)) (lf 12953526455) (lf 1013431976714764496) (lf 3260747)) (node (lf 51129505521677) (lf 1630403) (lf 139104396091597) (lf 3473789)) (node (lf 56627600613411) (lf 647239) (lf 8389615675) (lf 126454307012636)) (node (lf 35737416605737) (lf 14564368537) (lf 3195163) (lf 117660227125306)))) (node (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (lf 132504104607913) (lf 53332555767885) (lf 3391789)) (node (lf 29139004465157) (lf 1126002723126591642) (lf 15839568068) (lf 3211615)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 140203773452463) (lf 1105987)) (node (lf 101166882300070) (lf 132506252353681) (lf 1139548160517701820) (lf 98967589650476))) (node (node (node (lf 22541666164741) (lf 117661166649416) (lf 22541666164741) (lf 22541666164741)) (lf 1482805) (lf 139103053652125) (lf 3359035)) (node (lf 47832447000599) (lf 139100905971885) (lf 7315742819) (lf 3359079)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 1007667) (lf 16107233392)) (node (lf 59926672416805) (lf 1531274456545771540) (lf 3350935) (lf 100067638165556))) (node (node (node (lf 112711552966797) (lf 138552693194836) (lf 112711552966797) (lf 112711552966797)) (lf 30239992635415) (lf 9371950412022486253726) (lf 3342661)) (node (lf 7969714099905612644488) (lf 106115557171361) (lf 68727060930605) (lf 3539313)) (node (lf 24741763391493) (lf 6241787981) (lf 17114783975) (lf 94568469331996)) (node (lf 909359) (lf 9076798002144061571270) (lf 3244303) (lf 12214460470))) (node (node (node (lf 11879456905) (lf 17047617648) (lf 11879456905) (lf 11879456905)) (lf 106115288703145) (lf 6913040483) (lf 3211601)) (node (lf 10478164982626875768844) (lf 55531042054213) (lf 139104127590573) (lf 10200743943)) (node (lf 56628540203047) (lf 1695943) (lf 16980599019) (lf 94569274638376)) (node (lf 62126769446957) (lf 8265118743802991411352) (lf 3178785) (lf 13087801408)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15033983072) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3959857203) (lf 53332555702301) (lf 3178801)) (node (lf 117108525703317) (lf 103916399665325) (lf 1892455) (lf 3375457)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 62129722499121) (lf 1105999)) (node (lf 101166882300040) (lf 5704933395) (lf 140204511772894) (lf 11543273516))) (node (node (node (lf 40134926016521) (lf 14227767375) (lf 40134926016521) (lf 40134926016521)) (lf 1387137825643986964) (lf 53332690034775) (lf 3309887)) (node (lf 118209782161559) (lf 4362559543) (lf 16040960235) (lf 3359083)) (node (lf 2617548835) (lf 972891882211803272) (lf 1666398938913718322) (lf 2080903)) (node (lf 11068532859376786292748) (lf 121510599237781) (lf 3482023) (lf 12080242740))) (node (node (node (lf 1187975) (lf 131955757547606) (lf 1187975) (lf 1187975)) (lf 1107986675685277862) (lf 1585320401457348688) (lf 3375433)) (node (lf 32437673631771) (lf 106115489988768) (lf 59930162339885) (lf 3252619)) (node (lf 55528088969221) (lf 7315628109) (lf 2015448) (lf 10469531676)) (node (lf 16040452267) (lf 9076798002144061472918) (lf 3358995) (lf 125356540198966))) (node (node (lf 1220629) (lf 106115288604825) (lf 6913024035) (lf 3424597)) (node (lf 253979) (lf 55531042021381) (lf 8855504637150434525356) (lf 11274616839)) (node (lf 819750800968704134) (lf 62127843418185) (lf 17114816731) (lf 11274838056)) (node (lf 62126769446929) (lf 104576584825608357357961242) (lf 3178789) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138551351017536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030849705) (lf 14698569883) (lf 3408169)) (node (lf 46731190509587) (lf 1531963) (lf 1603340847750594628) (lf 3408215)) (node (lf 14966595743) (lf 125908377247941) (lf 62129856897071) (lf 12080701492)) (node (lf 26940786663433) (lf 101553901283135817486237712) (lf 208915598884972) (lf 117659019165736))) (node (node (node (lf 581639) (lf 16107724912) (lf 581639) (lf 581639)) (lf 3691405331) (lf 121510733455517) (lf 3473717)) (node (lf 116560313385109) (lf 139100906021021) (lf 135255904018630) (lf 3539297)) (node (lf 106113677910173) (lf 44535120437257) (lf 1657386792527724592) (lf 14362402902)) (node (lf 58827831861283) (lf 981902380739748034) (lf 3187075) (lf 117659287601196))) (node (node (node (lf 900803498022609030) (lf 16107044943) (lf 900803498022609030) (lf 900803498022609030)) (lf 103366442524850) (lf 12913148743045081579550) (lf 3440961)) (node (lf 10330320810210796666888) (lf 3959873583) (lf 68726792478821) (lf 3309935)) (node (lf 24741763391523) (lf 1794253) (lf 2056371) (lf 109961363914776)) (node (lf 1433647) (lf 990910679573102740) (lf 3227913) (lf 131953475846196))) (node (node (node (lf 927837191354318982) (lf 131956428636256) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288719541) (lf 123710025212121) (lf 3162443)) (node (lf 102815008792731) (lf 680003) (lf 139104396091621) (lf 3391869)) (node (lf 88255274378863047984037892) (lf 15906480325) (lf 2056315) (lf 117658213859356)) (node (lf 35737416622121) (lf 14564384921) (lf 3473689) (lf 105565599039546)))) (node (node (node (node (lf 2483101701) (lf 1597519) (lf 2483101701) (lf 2483101701)) (lf 132504104607917) (lf 53332555816989) (lf 3195179)) (node (lf 29138736029701) (lf 1126003273486450858) (lf 1603340847750348836) (lf 3539287)) (node (lf 18144022470681) (lf 1630279) (lf 140203907735783) (lf 12885426183)) (node (lf 1333091880732508168) (lf 123709085556881) (lf 139105000063196) (lf 131952670539816))) (node (node (node (lf 1630343) (lf 2080963) (lf 1630343) (lf 1630343)) (lf 12550840499) (lf 139103322218653) (lf 3408183)) (node (lf 47830433718291) (lf 106115557073053) (lf 1108016365720617126) (lf 3457381)) (node (lf 123705863938201) (lf 1477224663142154248) (lf 132506990543024) (lf 15301927012)) (node (lf 102816082665643) (lf 46734814781461) (lf 3285391) (lf 131952938975276))) (node (node (node (lf 9887797112474236461060) (lf 125358553464916) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 103366442524820) (lf 140202699612375) (lf 3547567)) (node (lf 1261025489527668744) (lf 1581121) (lf 62129722662989) (lf 3457393)) (node (lf 55528357404707) (lf 1925339) (lf 2023655) (lf 131951596797976)) (node (lf 7449468971) (lf 1540278906820018198) (lf 3326221) (lf 12214362166))) (node (node (node (lf 3288473609) (lf 138553766936676) (lf 3288473609) (lf 3288473609)) (lf 101717107875993) (lf 1013431976714764448) (lf 3293515)) (node (lf 51129237020685) (lf 1728707) (lf 139104396091565) (lf 3506557)) (node (lf 30239724216359) (lf 778319) (lf 8255266875) (lf 131951865233436)) (node (lf 26941055115281) (lf 15101272265) (lf 3391773) (lf 123157785346106)))) (node (node (node (node (lf 4630618117) (lf 14362001475) (lf 4630618117) (lf 4630618117)) (lf 132503030800529) (lf 68725987057749) (lf 3440941)) (node (lf 46732801187861) (lf 106115557187757) (lf 1876164) (lf 3277151)) (node (lf 35736342732825) (lf 127008023060679) (lf 8855513644349823500462) (lf 1597575)) (node (lf 96768366002312) (lf 1728595) (lf 139104060407996) (lf 100067101294636))) (node (node (node (lf 40133852209157) (lf 123158724870216) (lf 40133852209157) (lf 40133852209157)) (lf 1387137825643986964) (lf 8265136760400524181660) (lf 3440955)) (node (lf 47832446984211) (lf 139100905971869) (lf 7449960491) (lf 3408231)) (node (lf 123708011454617) (lf 936859236700815496) (lf 811091) (lf 16912449543)) (node (lf 59926672416781) (lf 1531270608053633044) (lf 3416479) (lf 12080144436))) (node (node (node (lf 253969) (lf 123159664394326) (lf 253969) (lf 253969)) (lf 3691307031) (lf 1843297) (lf 3211591)) (node (lf 7969822186296669536392) (lf 106115288670369) (lf 62129722466349) (lf 3359091)) (node (lf 55528357437477) (lf 6241755205) (lf 17114783959) (lf 98966515908636)) (node (lf 11879702695) (lf 8191327264458147414166) (lf 3260687) (lf 116560447045686))) (node (node (lf 14026940553) (lf 12953526453) (lf 7181475939) (lf 3260753)) (node (lf 88521223397517) (lf 46734143692805) (lf 130307497500845) (lf 10201653272)) (node (lf 88859811084653856798556166) (lf 1827023) (lf 16980599003) (lf 98967321215016)) (node (lf 35737416572945) (lf 1794139) (lf 3359011) (lf 109964048269376)))) (node (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 3557187619) (lf 68725987057693) (lf 3309873)) (node (lf 117110136316053) (lf 103916399665309) (lf 1612349146651181126) (lf 3408225)) (node (lf 53328528744465) (lf 1646665) (lf 1657386792662171696) (lf 1695879)) (node (lf 1400875) (lf 6107619411) (lf 140204511707358) (lf 13087637548))) (node (node (node (lf 40134926082057) (lf 14228774996) (lf 40134926082057) (lf 40134926082057)) (lf 1387137825643986964) (lf 53332690034719) (lf 3326271)) (node (lf 819742003801809030) (lf 4362559535) (lf 16040943787) (lf 3441003)) (node (lf 6644080675) (lf 745549) (lf 2056439) (lf 92369177608216)) (node (lf 11068532857727317475340) (lf 119311307415701) (lf 3514795) (lf 116560312827956))) (node (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 1107986675685277846) (lf 12986944728738600452128) (lf 3408201)) (node (lf 32437539397651) (lf 106115221553312) (lf 68726792233005) (lf 3449251)) (node (lf 29140078338053) (lf 7315496973) (lf 2015416) (lf 13087506460)) (node (lf 16040452263) (lf 119311441764553) (lf 3277079) (lf 126456051843126))) (node (node (lf 15944596496403) (lf 12953526441) (lf 7181459491) (lf 3473749)) (node (lf 253975) (lf 97926090784102505085681668) (lf 9298240007368015970476) (lf 11275395112)) (node (lf 1035923583082487942) (lf 62128917192781) (lf 17114816699) (lf 13087604776)) (node (lf 91882494582086001678942224) (lf 14967087323) (lf 3211559) (lf 123158187999296))))) (node (node (node (node (node (lf 1589382) (lf 17047224384) (lf 1589382) (lf 1589382)) (lf 106114751766697) (lf 1810525) (lf 3424553)) (node (lf 46732801122323) (lf 3959775259) (lf 1603340847750594596) (lf 3424599)) (node (lf 10671579287) (lf 954875284611965122) (lf 13503521126143666798638) (lf 12214255623)) (node (lf 26940786647049) (lf 101553901350691461298487312) (lf 208915598884956) (lf 123156577386536))) (node (node (node (lf 1122439) (lf 16912449603) (lf 1122439) (lf 1122439)) (lf 3959840803) (lf 139103322218709) (lf 3506485)) (node (lf 116560313417877) (lf 106115557138605) (lf 135255904018598) (lf 3375461)) (node (lf 106113677910169) (lf 1477224663142154308) (lf 132507124990128) (lf 15033171975)) (node (lf 10994736874783114616866) (lf 1744981) (lf 3195139) (lf 123156845821996))) (node (node (node (lf 24740957921293) (lf 2080847) (lf 24740957921293) (lf 24740957921293)) (lf 846777897163571348) (lf 140202833862875) (lf 3473729)) (node (lf 1261025489527685140) (lf 3959873567) (lf 59930565189677) (lf 3375473)) (node (lf 29139809902627) (lf 1925325) (lf 1728691) (lf 116558433779736)) (node (lf 3288719399) (lf 1761367) (lf 3178765) (lf 138550545711156))) (node (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 101717107974297) (lf 123710025212065) (lf 3195211)) (node (lf 120409073885339) (lf 811075) (lf 132507057823949) (lf 3416479)) (node (lf 1368103) (lf 15906611405) (lf 8389615723) (lf 123155772080156)) (node (lf 62125695688745) (lf 15101272277) (lf 3490073) (lf 13087752250)))) (node (node (node (node (lf 4630585349) (lf 1695939) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 68725718605909) (lf 3309867)) (node (lf 46730922074117) (lf 1126003273486450842) (lf 15839568068) (lf 3359067)) (node (lf 35736342749209) (lf 56630687899719) (lf 140203907735727) (lf 12886007872)) (node (lf 1333091880732491784) (lf 132505178579089) (lf 139105000063164) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 13422420040) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 139103053717709) (lf 3473719)) (node (lf 30238650343447) (lf 139101174472877) (lf 1925227) (lf 3506533)) (node (lf 106113677893777) (lf 1477224663142137864) (lf 1007715) (lf 15436144742)) (node (lf 128654538801323) (lf 51132995510293) (lf 3293443) (lf 138550008840236))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 140202699579551) (lf 3178821)) (node (lf 101715631349909) (lf 4362477601) (lf 62129722662957) (lf 3482023)) (node (lf 55528894275619) (lf 1053962173398220994) (lf 2023639) (lf 138548666662936)) (node (lf 385063) (lf 1540282755446259734) (lf 3162383) (lf 13087719478))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 12416639145) (lf 1013431976446263456) (lf 3342667)) (node (lf 10477894764999764770828) (lf 1613893) (lf 132507057627309) (lf 3539325)) (node (lf 56628540153895) (lf 909391) (lf 8255135803) (lf 138548935098396)) (node (lf 62125695672361) (lf 15101272217) (lf 3490077) (lf 138550948364346)))) (node (node (node (node (lf 4630683653) (lf 14362894422) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 53332555767837) (lf 3457325)) (node (lf 46732801122309) (lf 106115557187741) (lf 15839568068) (lf 3318163)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 1974385) (lf 13422362631)) (node (lf 101166412513416) (lf 5839167571) (lf 1148555360443678942) (lf 102266124582956))) (node (node (node (lf 22541666230281) (lf 131954818023496) (lf 22541666230281) (lf 22541666230281)) (lf 169328347856932) (lf 9298167940976811278492) (lf 3244351)) (node (lf 47832447049751) (lf 139100905906333) (lf 7181459499) (lf 3457383)) (node (lf 123708011454609) (lf 972888033719779464) (lf 811059) (lf 16912539772)) (node (lf 11068262641749675245580) (lf 1531274456545656852) (lf 3449251) (lf 13087703092))) (node (node (node (lf 385041) (lf 125358687682646) (lf 385041) (lf 385041)) (lf 1396146124410372118) (lf 53332690051153) (lf 3227975)) (node (lf 7969822190145161576584) (lf 106115490054320) (lf 68726792429645) (lf 3424627)) (node (lf 29139809902597) (lf 7315497029) (lf 17114783927) (lf 100066027552796)) (node (lf 16040468655) (lf 9076798002144061571222) (lf 3293455) (lf 117659958689846))) (node (node (lf 11879587985) (lf 12416622761) (lf 6778806307) (lf 3375445)) (node (lf 8117414157133615939732) (lf 55530236715013) (lf 139104127393965) (lf 10469212167)) (node (lf 88859811120685952352403462) (lf 1958095) (lf 16980598971) (lf 100066832859176)) (node (lf 62126769446953) (lf 6376104027) (lf 3424547) (lf 12885549120)))) (node (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 3557187603) (lf 68725718556749) (lf 3375413)) (node (lf 117110136348821) (lf 139100906021045) (lf 1612349146651181094) (lf 3440993)) (node (lf 53330676293657) (lf 44535120453701) (lf 13577312605488510795824) (lf 14227767303)) (node (lf 32438747504683) (lf 5839151123) (lf 140204243271902) (lf 109962706092076))) (node (node (node (lf 79791760533807327459983364) (lf 14362001487) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 169328347742228) (lf 53332690001951) (lf 3350935)) (node (lf 963857191877664902) (lf 4362559519) (lf 1941613) (lf 3309933)) (node (lf 2886000675) (lf 876635) (lf 2023635) (lf 100065759117336)) (node (lf 11068532859376786243596) (lf 990910679573217476) (lf 3547567) (lf 117659824472116))) (node (node (node (lf 1302663) (lf 17047404630) (lf 1302663) (lf 1302663)) (lf 9076626847213796245654) (lf 1585320401457348640) (lf 3424585)) (node (lf 50031738724379) (lf 1597507) (lf 110016382146554406048989228) (lf 3187075)) (node (lf 55528894341157) (lf 14027432133) (lf 16510550200) (lf 109961632350236)) (node (lf 1450033) (lf 14564384981) (lf 3375385) (lf 131953610063926))) (node (node (lf 29138736029715) (lf 12953526425) (lf 1876069) (lf 3490133)) (node (lf 6375596055) (lf 97926681079912863791333380) (lf 9298240007367613317292) (lf 11543085063)) (node (lf 1035927981531652230) (lf 62128917192777) (lf 2072701) (lf 109962437656616)) (node (lf 91882494649641645491191824) (lf 16846135515) (lf 3227943) (lf 125357211287616))))) (node (node (node (node (node (lf 872488965) (lf 13422362691) (lf 872488965) (lf 872488965)) (lf 132503030833321) (lf 53332555817045) (lf 3457321)) (node (lf 29139004497941) (lf 11585104749883086422042) (lf 1603336999258325028) (lf 3473751)) (node (lf 14966579351) (lf 1026932878649893058) (lf 13503516619794991923246) (lf 12214919222)) (node (lf 1333091880732508196) (lf 123709085556937) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 123709890928797) (lf 3522869)) (node (lf 1237015) (lf 106115557138589) (lf 130857387475110) (lf 3391845)) (node (lf 123708011454623) (lf 12101424440460528091144) (lf 1085498367919390896) (lf 15033491552)) (node (lf 10994736881380318609451) (lf 51132995625029) (lf 3227907) (lf 125355869110316))) (node (node (node (lf 24740957888517) (lf 117661971955796) (lf 24740957888517) (lf 24740957888517)) (lf 101167217918100) (lf 140202833862871) (lf 3506497)) (node (lf 1261021641035644936) (lf 1432179869768597534) (lf 68726792478765) (lf 3408241)) (node (lf 55528088969251) (lf 1794243) (lf 137455463973042) (lf 117657945423896)) (node (lf 401455) (lf 1540282755446358086) (lf 3195149) (lf 102266795671606))) (node (node (node (lf 1140957193) (lf 17047486560) (lf 1140957193) (lf 1140957193)) (lf 12416639157) (lf 123710025179297) (lf 3244363)) (node (lf 1286173) (lf 1614019) (lf 132507057823917) (lf 3441021)) (node (lf 30239321546787) (lf 663631) (lf 8389615707) (lf 125354795368476)) (node (lf 62126769446959) (lf 14564368585) (lf 3522841) (lf 13893058618)))) (node (node (node (node (lf 1409392645) (lf 14227767363) (lf 1409392645) (lf 1409392645)) (lf 106114751733905) (lf 68725718605853) (lf 3375405)) (node (lf 46732801155093) (lf 1126003273486385306) (lf 1933541) (lf 3490139)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 140203773485287) (lf 1597447)) (node (lf 828759099802173576) (lf 132506252353737) (lf 139104999932092) (lf 17047027752))) (node (node (node (lf 13745036271621) (lf 116561655005256) (lf 13745036271621) (lf 13745036271621)) (lf 102266796671155) (lf 139103053717661) (lf 3522871)) (node (lf 47830836387863) (lf 139101174472861) (lf 7449976939) (lf 3539301)) (node (lf 123708011454621) (lf 972891882211819716) (lf 1007699) (lf 16107044871)) (node (lf 1417261) (lf 1531274456545771588) (lf 3326211) (lf 17047060524))) (node (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (lf 3691405335) (lf 8265145767599913156766) (lf 3227973)) (node (lf 6789122479188201341064) (lf 175926222913568) (lf 68727060930637) (lf 3506545)) (node (lf 29140078370853) (lf 1679437) (lf 2023607) (lf 92369446043676)) (node (lf 7449468967) (lf 122610110881991) (lf 3211535) (lf 109963377180726))) (node (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 12416639129) (lf 1013430876934635680) (lf 3178833)) (node (lf 10478164982626875818004) (lf 55530505183301) (lf 139104127590605) (lf 3383707)) (node (lf 56628540137507) (lf 1712335) (lf 17114833147) (lf 17046929436)) (node (lf 35737416605713) (lf 14564270233) (lf 3522845) (lf 12885450816)))) (node (node (node (node (lf 4630814725) (lf 15033172035) (lf 4630814725) (lf 4630814725)) (lf 3691421747) (lf 68725987057741) (lf 3522861)) (node (lf 99516339658901) (lf 139101174472891) (lf 15839568068) (lf 3342687)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 62129856716849) (lf 13422878792)) (node (lf 828759099802173576) (lf 6107603027) (lf 140204511772910) (lf 105564659515436))) (node (node (node (lf 40133852274697) (lf 138551887888456) (lf 40133852274697) (lf 40133852274697)) (lf 169328347856916) (lf 1826911) (lf 3277119)) (node (lf 84023517546408279781031942) (lf 7084401006900703232156) (lf 109412288176133265261609002) (lf 3539303)) (node (lf 8265006124671624741008) (lf 972891882211819656) (lf 679987) (lf 2080775)) (node (lf 11068532859376786292772) (lf 121510599237829) (lf 3457285) (lf 109963242962996))) (node (node (node (lf 9961593105864873607174) (lf 126458199326806) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828762948696850582) (lf 53332690051105) (lf 3342663)) (node (lf 1269787) (lf 106115490054304) (lf 68726792429613) (lf 3539315)) (node (lf 55528894308389) (lf 5167947789) (lf 16577650871) (lf 105563585773596)) (node (lf 11745452199) (lf 9076770979996205891734) (lf 3326223) (lf 123157516910646))) (node (node (lf 82814444134824463330082835) (lf 12416622745) (lf 7181492323) (lf 3391829)) (node (lf 270367) (lf 55531042086981) (lf 9298240007368016167084) (lf 10470088732)) (node (lf 100617059377319) (lf 1712209) (lf 17114816747) (lf 102265856147496)) (node (lf 62125695639569) (lf 6107586587) (lf 3506467) (lf 116561118134336)))) (node (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 3959873587) (lf 68725718556701) (lf 3391797)) (node (lf 98966516727957) (lf 103916399599773) (lf 1612345298024710182) (lf 3490145)) (node (lf 53330676293649) (lf 40136939708425) (lf 13577312605488510795824) (lf 14228185172)) (node (lf 32438613270563) (lf 14430150867) (lf 1148555360443678942) (lf 11543371820))) (node (node (node (lf 79791760605864921497911300) (lf 15033172047) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 101716973740181) (lf 12913153249393756454942) (lf 3375425)) (node (lf 1253401) (lf 4362526767) (lf 62129722712165) (lf 3211631)) (node (lf 6644097059) (lf 12175328519692063703106) (lf 2023603) (lf 10201096216)) (node (lf 846773498580123788) (lf 972894631594852500) (lf 3178761) (lf 123157382692916))) (node (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 1107986675685179542) (lf 1585320401457250336) (lf 3457353)) (node (lf 10404368998033204142098) (lf 565315) (lf 130307900350637) (lf 3219847)) (node (lf 55528357404677) (lf 15906513101) (lf 16510550200) (lf 10469629980)) (node (lf 26941189365801) (lf 15101272279) (lf 3408153) (lf 138550679928886))) (node (node (lf 46730922074131) (lf 12416524441) (lf 59930162520133) (lf 3539285)) (node (lf 778271) (lf 125907840344261) (lf 1957999) (lf 11543830572)) (node (lf 1384489) (lf 53331750363153) (lf 68727732019293) (lf 11274936360)) (node (lf 106114751783085) (lf 14832853147) (lf 3309863) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1172439c3010779 0x118243ac40b0872 0x90a20cc37b0832 0x1b7430c42a5854a) (w 0x21de02b81fb0b9a 0x16ba43cc6e50c3d 0x18822d7c0030b62 0x12f4247487b8b6a)) (q (w 0x21fe154858c90fb 0x199a440c4250b15 0xc19f85a70db2 0x221603c82489107) (w 0x19da443c4e3091d 0x16f432448898dca 0x222e10b82368c93 0x59401681dd0325))) (q (q (w 0x223e36686aa911b 0x224e24288918c46 0x169e00185a90b4d 0x1b7c2e745a98b92) (w 0x225600180570b4a 0x190a44bc2670ab5 0x202400248998db6 0x1bbc31448098e2e)) (q (w 0x1ac637786b08c53 0x5b4242849d0d4a 0x156a44dc47102a6 0x26c123489d84ea) (w 0x1572132c22904ca 0x2286137889f87d2 0x1904451c6e50dc5 0x229e10c8236914b)))) (q (q (q (w 0x1b9a454c5bb0cf9 0x161c11b88ab90f6 0x55c11a48ad8432 0x22c62a4855a915f) (w 0x156a459c4e7091d 0x9ec2ad48b584e6 0x22e60ae8234916f 0x117245dc14f0469)) (q (w 0x16c42eb48bd8836 0x13c0e045b180ae 0x175e14d8248809f 0x16fa45fc09d0491) (w 0x15c01f85cd0dba 0x230e36985389183 0x1612462c27d0ab5 0x22a431248c7883e))) (q (q (w 0x1b4c37786e09193 0x177a369c5390b0a 0x233630f88cb8dca 0xe7c1e848cf818e) (w 0x189e2de862691a3 0x96a469c113059d 0x8a412148d58452 0x105408b845c91af)) (q (w 0x18be2de862e91b3 0xf5a46dc8a30d8d 0x190416748dd873e 0x2386372869a91bf) (w 0x239622e88e38dc6 0xb3a34fc6a10d3d 0x152c2ad48e7914a 0x23ae217858e91d3))))) (q (q (q (q (w 0x156226fc4df091d 0xf942ac48ed8a96 0x8a4133824691df 0x23ce1a5843491e3) (w 0x23d6123853f0ab5 0xcfc2e786df0cc9 0xf742ae48f780ae 0x9d42b048f98a9a)) (q (w 0x23f61f7880891f7 0xed247fc5491139 0x92a480c5b50cf2 0x1c24002409b8136) (w 0x1b6c35447e58fca 0x1c7c41d80628d53 0x240e1f785609077 0x1dee3bd86fb0009))) (q (q (w 0x1252482c4f1091d 0x1b7c305490785fe 0x814138818e8c17 0x9c613e8560831f) (w 0x238623088e10ced 0x12484c6db0c25 0x1882411c7311046 0x1b9430849099212)) (q (w 0x17a636f85e88c23 0x12485c3130951 0x161a3f8c70d0fe2 0xe541d9490d883e) (w 0x24462da869c921f 0xcdc19a835d0611 0xd76275858c8613 0x148a489c2e70925)))) (q (q (q (w 0x122c35385b30d8e 0x245e37286a6922b 0x1e6e37f879b0009 0x185248cc20100c5) (w 0x246e37486158d9a 0x188a2f7c5bd0bdd 0xa40ca491d8b72 0x248635086ea923f)) (q (w 0x95e12b853f04bd 0x97e35586cd0cf5 0xcd2491c891090d 0x662492c2e705d2) (w 0xfb406a4199805a 0x11c424349278266 0x24ae10b82389253 0x24b635786270471))) (q (q (w 0x1d0637987410009 0x160a497c6cd0dd1 0xc6248dc1bd1236 0x1612498c54b0a9a) (w 0x15a42c249338a5e 0x244e4898004926b 0xa423dac7b50009 0x15bc2c549378af6)) (q (w 0x24ee28585969273 0x16ce30f85b311bd 0xd842c5461f847a 0x13ac2c9436186c6) (w 0x24f62a4855891bf 0x8ea2f5c6e50bd5 0x1c7c002493f9192 0x250646483b28e3f)))))) (q (q (q (q (q (w 0x123ffc4a50ffd 0x10ac2c746f78dee 0x1ed638187b49287 0x1c7a37bc75b0ded) (w 0x2064002471f9022 0x264068475b8e4e 0x33e09480ce81a3 0x163a408c27f1205)) (q (w 0x1f3400248198546 0x111c2a985988f9b 0x20364068004928b 0x17b24a3c2190475) (w 0xa6414645bb8b76 0x1996332833e8bdb 0xa2a4a4c4bd0379 0x38c146494b8356))) (q (q (w 0x16124a5c94b00c6 0x1b6c33c494d8a62 0x8d24a7c6e70cf3 0x14c424389519122) (w 0x14dc1d949538a5a 0xf224aac08f046e 0x22ac2c14957872a 0x148a4acc2190476)) (q (w 0x22524adc1f90702 0x12120b7c17102de 0x86411a417188e2 0x168c331833e92bb) (w 0x1d40ea80628b47 0x257e2b7893a8cc7 0x163a101c20300c5 0x1b0431b49618552)))) (q (q (q (w 0x15c16486378ba6 0x1a06377868092c7 0x160a4b2c08f0479 0x6224b3c11d11ce) (w 0x5b40c3496982da 0x25b6296858292d7 0x1a9c371896f890a 0x7c01082548d4f)) (q (w 0x242e2a5890a8dc7 0xc9427f830b0955 0xf8c476430b8a42 0x161c296848492e3) (w 0x16e437386ab12e7 0x16d631086230b6a 0x1242310c8990bc1 0x1a842f2449189ce))) (q (q (w 0x20ac39c800489cf 0x14602881c09057 0x70619f85ab0cd1 0x20aa0a8c1510319) (w 0x23c1d945ab8ade 0x25d615685928cd3 0x32a4bbc3ed0ab9 0xfac2ac49798076)) (q (w 0x25f608a897892f7 0xed24bfc3e30ab9 0xbc4487498185e2 0x26161f085589307) (w 0x261e24385330765 0x262623884cd0909 0x26024c5c3ef0ab1 0x263e049898d882a))))) (q (q (q (q (w 0x122a4c8c11d0189 0x115c062499385e2 0x26561f7855e88af 0x120a4cbc0b907ad) (w 0x245c301499988e2 0x19de46586769337 0x1182333c667067d 0x226430248cb86fa)) (q (w 0x2676044897c9133 0x632302c6db0c09 0x14ec2ad48999132 0x26860168192933f) (w 0x15622dcc5b90c0d 0x9f444f49a387d2 0xc34238849a934b 0x26a646680ca934f))) (q (q (w 0x8ce10c81570466 0x179a2e7c5cf00ad 0x1b6c2f045bd8b7a 0x179e26485828bc3) (w 0x1aaa2f2c9210bc9 0x7fc03146ab925e 0xc3424f492f8412 0x236e46d85229357)) (q (w 0x1aa424149ad8b06 0x26c61ef855c935f 0x161c4d9c94f0761 0x181e48e8606936b) (w 0x8e448ec5370761 0x26661788998936f 0x24aa4dcc16504b9 0x2a444a49bb82ae)))) (q (q (q (w 0x85c11a49bd815a 0x270629783b0937f 0xec24e1c3eb0ac1 0x1aac24249c58826) (w 0x14c429a8587138f 0x272e153824a9393 0x27364e2894f0b09 0xef2195c37f0655)) (q (w 0x85c12a437f8a7a 0x274613d8560939f 0x32c4e9c8cd046d 0x1a9e37286a693ab) (w 0x11c44b5899b0909 0x32431082ce8dcb 0x235613388d493af 0x9224ecc1570319))) (q (q (w 0x2752124c22b0532 0x19b419f49db811e 0x15a420d85848cdb 0x277e46483b093bb) (w 0x1ac430049e1846e 0x278e10282d48c03 0x92a4f2c54f0ab5 0x2444342424b84ea)) (q (w 0x142c251468588ba 0x1b642e149118aa2 0x279e05383ca8b87 0x193a4f4c0b1018d) (w 0x1684001464f8db2 0x10e41e345a18dba 0x12ec0d649eb8736 0x29c21b83d493db))))))) (q (q (q (q (q (q (w 0x1c26384806287ab 0x124f7c37d0a45 0x13444344815902a 0xe541e549f189ae) (w 0x161429783ae93e7 0x19f4490858893eb 0xdd41b785288cfb 0x167429d859a86df)) (q (w 0x83e10789188b37 0x1676012802b066d 0x246617382e9065d 0x8d2490c2171175) (w 0xd324fbc9c90b6a 0x14a429583650972 0x207e40f80048a53 0xec23e6c7070f99))) (q (q (w 0xeac24349f9872a 0x181c0c343ab8a66 0x27824fec23913f7 0xd1c00249ff8126) (w 0x14a648c8528868f 0xffe1fe83ff0519 0xa2248cc1570f4d 0x174a144c28f0a86)) (q (w 0x18dc02b428f8d82 0x7940fb82c7858e 0xf4c29e83d88ba7 0xf6627f852087a7) (w 0x17c229ec12f05ad 0xf1a2f8c5cd0dba 0x15a18ec459063a 0xeac1d745f18be2)))) (q (q (q (w 0x280603288f68c6f 0x1d22028c20b00a1 0x1c223a4c73b02ae 0x26cc2c247098fce) (w 0x247648e82368fcf 0xff61fe83fb0b31 0x230a06fc0df050d 0x14d424248c38dde)) (q (w 0x18c637786309367 0xa501c4370b3d 0x23c45345a58b4a 0x86c0aa85a6940b) (w 0x13fc2cf4a07843a 0xa3e14780569413 0x282e1ca80b10791 0x1612506c44708d5))) (q (q (w 0x20740024a0f9382 0x7660ec89ec903b 0xc5218bc2e9062d 0xba418c431585d2) (w 0x113e1b9844e8633 0xc1a1b9c37308a1 0xbac1d1430785ce 0x5f6014817c8747)) (q (w 0x144a0bcc02902f1 0xa40bd445186ea 0x2ee01380ba82f7 0x10a05ec0270179) (w 0x940204043804a 0xc1617383048083 0x198a289c2e91261 0x153c46a437586ea))))) (q (q (q (q (w 0x235613d899e8cc7 0x110205bc01f016d 0xd9c1c2444186d6 0xc3e011830e870b) (w 0xf2188c0230621 0x7401f403d803a 0xbee16f82fa807f 0x110a21fc36b087d)) (q (w 0xdb4283444386d6 0xbf616f82fc8a0f 0x14121c1c3670705 0x840b9450586da) (w 0x5d6010817482e7 0x240a493c27d124d 0x9b44f2490384fa 0x230600e88c09263))) (q (q (w 0x252a184c9250611 0x7c4de4925845a 0xdbe1b785289297 0xa294c1f50ba5) (w 0x16dc00c40038b5a 0x16b62e880568033 0x15a2dbc5cd00ad 0x176403b40578baa)) (q (w 0x17362fa814080ef 0x5022e8c5f30281 0x19ac19f41418bee 0x174e34783f8867f) (w 0x12da1fcc68d07f1 0x1aec25b45d58d72 0x176636a8538896f 0x1da29cc6d70a71)))) (q (q (q (w 0x1bbc2e840778dde 0xfe637783f88ba3 0x197a2eac6ef0ba9 0x1b3435a45f38d9a) (w 0x17de36686ca8beb 0x198200cc6cd0031 0x1a84344465f8d42 0x174e35085d28cc3)) (q (w 0x173232ec6db0cb9 0x1b6c2ec45cd8db6 0x185e32586168bb3 0x16da304c64b0c11) (w 0x1b7c2e345b78dba 0x169636f85a48b8f 0x1952325c6df0cc9 0x1b642fe46558db2))) (q (q (w 0x199636086728bfb 0x15a001c6950005 0x1a5419f40578d2a 0x172e31e85ca867f) (w 0x1231dc63d0c75 0xd0400242e785ce 0xbae17580048683 0x121a4c3490009)) (q (w 0xba400242dd85ba 0x18f6387800485d3 0x12335c80b0009 0x1c4c1a64005904e) (w 0xc3e170830e869b 0xc3a188c2e10621 0xda4188430f86d2 0x19ce38d880c8623)))))) (q (q (q (q (q (w 0xc5218bc371062d 0xdc418c431586e2 0xdc61b885128633 0xba216ec71105b9) (w 0x6c31e42e98056 0x18f638c866a8a27 0x20721a6c71b0699 0x1cb440f466b8e56)) (q (w 0x1a3639188148d13 0x2562002c7350009 0xa7c492468f8ad2 0x199c26a81628d2b) (w 0x58e2d085a70bf2 0xf02031c67300c5 0x55c3b343c185ce 0x13243c545f98e9e))) (q (q (w 0x11d446146a18f0e 0x1ae623988c28d6b 0x1aee10d821d0b4d 0x18aa360c22d126d) (w 0x16c434b46cb90f2 0x13e14f804e8d9b 0x23da1c8c3910a55 0x225236ac1e70982)) (q (w 0x1b5e40b883f0e4a 0xaa4139899f0b1d 0x1b6e31080ca8db3 0x123c36ec3630609) (w 0xb7c4a546df8926 0x105423083b506ce 0x153442b46ef8112 0x12f4242470f8a96)))) (q (q (q (w 0x1c6e0f885228e27 0x148a377c2c30ddd 0x10dc2cc480b83da 0x156240aca0b101b) (w 0xae43f2470f8e1e 0x207e1bd88f6903b 0x1562413c08f046d 0x1b643da492587be)) (q (w 0xe641d846d98fe2 0x20164588804926f 0x3124acc3df1419 0x1d8a4dec1150dde) (w 0x25663b2876f12b2 0x1dac3b7893b0ed1 0xbcc1f0883293cb 0x1b5c42980310032))) (q (q (w 0x169c179801893db 0x1c8441885ad0076 0xf7c1f58813107a 0xf7c41e401993da) (w 0x6402386d71296 0x6f200cc0ad0152 0x20124f6c1eb008a 0x1172402c24d0502)) (q (w 0x25143d28115082a 0x166421b8a0b0f46 0x28363d787510a92 0x25641be89850eb9) (w 0x13fc505851f0ec6 0x15242cc8597086e 0x2a403b49598ede 0x1c8444a4a118732))))) (q (q (q (q (w 0x15641ef8813107a 0xec407480c49427 0x2172074c3950162 0x284c50ac5490a9a) (w 0x26f450886d701d2 0x67c4ac8045008e 0x7b40de81b7050a 0x12f416182c5043e)) (q (w 0x13fc44d49598d02 0x15242cb876713ca 0x16ac3b5876f09c6 0x17424dec2af097a) (w 0x94c37782850a66 0x3bc1d88031006a 0x45420a89db018a 0x16ec273861d011e))) (q (q (w 0x209c312869f1152 0x2182377c14f043e 0x217c27f850b1136 0x218c43384e30b2e) (w 0x215a44dc4bd0b56 0xf7c42e88591276 0x62387c5ab0e1e 0x662ac83df1026)) (q (w 0x24ee0cf84790ba1 0x1c3c0b682550032 0x18544f68629043e 0x662d5858b097a) (w 0x95406381830379 0x226a074c0b101d2 0x163c2c589bd0032 0x1bbc0748a150b56)))) (q (q (q (w 0x28340a78959137a 0x17dc40282ad055e 0x139c454869f0c2a 0x189431186290d02) (w 0x87c04788270c3a 0x12f42c782c30462 0x1b6438f85ab0b16 0x63200cc81d0e82)) (q (w 0x46c06540e98076 0x1b2c11c411b806a 0x1b2e2a689248307 0x261a00cc0190fc9) (w 0x115c1d846d985e2 0x11c424f44579416 0x139c45484568ddf 0xe5430e86250d02))) (q (q (w 0x195418844578162 0xec01a86558b5a 0x31c16282c302da 0x1a0427382550796) (w 0x87c30e86250c52 0x64002421f8162 0x1c3e17585468033 0x1142402c4ff0a35)) (q (w 0xdf448a41d583aa 0x156a44dc1ed099a 0x254441491584d2 0x76c0bc4925810a) (w 0x99c46b41798946 0x22420a83b083b7 0x235e34f86ce8947 0xf244acc6810bb9)))))))) (q (q (q (q (q (q (q (w 0x128a4dec3951322 0x15344c249e59112 0x4740898764941b 0x225e2a788969427) (w 0x1ed250ac1530909 0x285e00c87cd112e 0x28662ef88891301 0x267250dc9170cb5)) (q (w 0x267604484151432 0x188a50cc14f0c3d 0x16cc4534a1d8bea 0x3a2510c7e5143f) (w 0x288e3d28833029e 0x15344c2855907be 0x4c1ab804a944b 0x28a62e38a278cd2))) (q (q (w 0xe54515c14f037a 0x20c4416879d0b9e 0x2ac2d3482d8e2a 0x5542d687a30f32) (w 0x841b3814f028a 0x62c0638523031a 0x28b6047882d0076 0x1f54429854f12f5)) (q (w 0xa044e187d6945f 0x1e9451585ce9463 0x15641f58725107e 0x28bc1ca8a310a9e) (w 0x13c45128a2b945a 0xaec2d5858b097a 0x22a42dc86150bee 0x229c312862309ce)))) (q (q (q (w 0x7d4165808f0462 0x43408c81130fca 0x7d40478a21023a 0x153c4028596944b) (w 0x2762402c7550ede 0xf8442f88330076 0x28ac2a6855907be 0x162c25e8805056a)) (q (w 0x17dc15d85ab0b1e 0x139c45485b90c2a 0x8c445386250c46 0x1f940fa82cb011e) (w 0x47408681190226 0x7d40478a251442 0x7c00e80c6900b 0x21641ca8a26944b))) (q (q (w 0x25140a781bd0b8e 0x218c43887ab0b9e 0x138c27888430e5e 0xaec2d5858b097a) (w 0x189431188a90c2a 0x44c3f2808f114e 0x288408e810d0232 0x24143cd4a2b811e)) (q (w 0x28ae51581e9120b 0x28b615a84eb0ed5 0x20b248cc14f1231 0x1f82416c91901d2) (w 0x20b2517c5490a9e 0x20b625e8a230d96 0x173c0de83951451 0x1c9441f87a510a6))))) (q (q (q (q (w 0x156441683eb07c2 0x12f45168919145e 0xaec2d5858f0b16 0x188c45485b90c2a) (w 0x1f9404788a70c4a 0x47408681190226 0x20b6515808f1442 0x162a510c4eb1045)) (q (w 0x128a511ca210b56 0x11d43894a29872a 0x16ac2e785a50b16 0x264401880af0156) (w 0x1e943d1811d13b6 0x1b643ce83eb07c2 0x156427388a9111e 0x229c2a786250c46))) (q (q (w 0x1e643cf86fd0432 0x1e5448c87930f4e 0x7cc0f481e31446 0x1c4e0478a2b105a) (w 0x1e564b288cd12f1 0x1fe2389c8050e25 0x10541ca87fb07be 0x189445483b50cd2)) (q (w 0x156410c82ed104e 0x14ec3f18757091a 0x164c2c58975056a 0x1f322c9c08f09e2) (w 0x163c4cf880584d2 0x28a43fc482d8fe2 0x1fcc1f583e10ff6 0x188c454888f0db2)))) (q (q (q (w 0x55c2ac88270c4a 0x1ff43ab854f0432 0xad415687c90fc6 0x164e0478593105a) (w 0x156c3e682690fe1 0x153c48a47578a76 0x1fce3f987cf105b 0x1e5e3cb882d0f25)) (q (w 0xd5c17e864f0b91 0x46c3348a270026 0xfac3fc87fb072a 0x153c0738559130a) (w 0x23c11887c9056e 0x189445484e708fa 0x1fcc3cb814f12ca 0x245641687cc8027))) (q (q (w 0x18540de80e90026 0x163c4b286230b72 0x7b40a784bd0eae 0x1d5c2c540138f2e) (w 0x29c13040138026 0x16ac2c7475782ca 0x11c40b287fe9233 0x146c24289fd09fe)) (q (w 0x1f243fe854f099a 0x1f5a3ffc1ed029e 0x14cc19c84a307d6 0x1214016837705da) (w 0x13344ec85230916 0xabc41687550fb2 0x1ffa4bac1ed029e 0x24644ba87e30432)))))) (q (q (q (q (q (w 0x223c2fb80e90fe6 0x189431188a90b72 0x53c0f6801312ca 0x1c4c2c9808f0f2e) (w 0x221c40040138e82 0x168c2e247ff922a 0x6f40db804b0342 0x162c2b18538910f)) (q (w 0x31229cc4bd08fe 0x169c2d880ab021e 0x11cc23a86670cda 0x14e444381df090a) (w 0xec417c82f7080e 0x46c1ca84a30cd2 0xfac1f087fb0ff2 0x86436c85590fe6))) (q (q (w 0x1fd43f187fd0a9e 0x23c3e4870b0fde 0x189445484e70c4e 0x2594311888f0c2a) (w 0x36c143410f829e 0x1ffc48a810e8237 0x19a2087c5930f2e 0x189c45482390a6e)) (q (w 0x77e24386af0d5a 0x285c3898013021d 0x163a009c0190e82 0x4c38f40198566) (w 0xe5c20383b08027 0x12fc2398484821f 0x128e2fe8174850f 0x102009c0130009)))) (q (q (q (w 0x1ce19a832f00e6 0x1dea197c54d1361 0xbdc32540138026 0x230a19ac2870916) (w 0x12fe0a384750756 0x14e617182e51185 0xbf2090c5f10241 0xe641d883b306a6)) (q (w 0x16dc2e7864d0b4a 0xe5c1fa83b08b27 0x43407e80c487eb 0xb8c16f83b281fb) (w 0xec41a983b28be3 0xd9c1b5845e8e17 0x89435a82fc8e27 0x19b42d185af0c9a))) (q (q (w 0x1e5e07d80c48d6b 0x1f2600f801d0191 0x1f8e01a81190195 0x199a0a3c1470909) (w 0x138c41147ef8d76 0x7ae0f5818c8fe7 0x162a3fac7f30cd5 0x1fc1d947f989c6)) (q (w 0x132c32547fb8732 0x62a19ac287066a 0x4e40c547578eae 0x1c2c33647fd831a) (w 0x15b6297856b0ada 0x61a3ffc1190b59 0x542443c14302ce 0x7c43b841518062))))) (q (q (q (q (w 0x206c39488f69233 0x17c447b47299082 0x11d40a34841944a 0x1b8e3718704828f) (w 0x25d617182df075d 0x7cc4c2c119059d 0x1c9440b88f6933f 0x1cbc41088f69363)) (q (w 0x1cdc41488f6942f 0x137419f86bc9447 0x7f630d81fc867f 0x222417c8159130d) (w 0x11d42d344dd922e 0x14cc24f461b8cce 0x261e2398a148d7b 0xeba4d8c83f1361))) (q (q (w 0x160a513c6e70cf2 0x2404373487d90fa 0xb1416185ac9203 0xcb432e86e69453) (w 0xbc4209837d0b02 0x3ba32ec4c90076 0x234a06cc0d90216 0x17cc33d48d383ea)) (q (w 0x104c48085809457 0x28be2a4897a9203 0xe5c2068a270b09 0xe3c1f5846e944f) (w 0x120c29983ae9463 0x12a251ac2f11467 0x28520bcc54b02f2 0x15341f84a3789ae)))) (q (q (q (w 0x2814455893487e3 0x12fc0ac85ae9473 0x14dc1cc83ab0cda 0x289c1d784d50986) (w 0x1b841788981146a 0x161437386a90cf2 0x1e447843ab8826 0x22ac11a44bf8196)) (q (w 0x28d626481570b06 0x135c44786e90b05 0x13fc24d4a3b946e 0x28fe27f8596947b) (w 0x14b42418a1b0659 0xec264865d05e2 0x239c2c4465d86fa 0x1a163428a0a91cf))) (q (q (w 0x286e11082230b49 0x54c0f684cd0dc9 0x2bc05588949483 0xe6c1ce8882815f) (w 0x261e2628986912b 0x77a521c5f50c59 0x171c2e741df82ae 0x3bc07880f9009a)) (q (w 0x171e4a08238809b 0x55c0ef85350a66 0x2916116825a83bf 0x255643c888912a9) (w 0x90e11582990485 0x111c1e885411289 0x80a523c54d07be 0x342e342038426))))))) (q (q (q (q (q (q (w 0x58411c42138016 0x8e400b86688b8f 0x32c2ef88791112 0x6b2109c08b0426) (w 0x2c36d41ad83ae 0x75e045861f059e 0x260436dc25f0915 0x9d41214a4985e2)) (q (w 0x15341ee88d08487 0x292e2fb864491a3 0x4744ed4a4d8a46 0x29462d587f8949f) (w 0x165244cc899059d 0xd841834a3d947a 0x118446b8522860f 0x294e212858e91af))) (q (q (w 0x23d24bbc27712ed 0x45406248f584ea 0x15242b7854694ab 0xf244ac80c494af) (w 0xdf408b88d694b3 0xf942ae48d7882a 0x2976461861c94b7 0x44c1d886770189)) (q (w 0x77e04781de8cef 0xeba303c60701d1 0x21e4413425f84be 0x29860f680e894bf) (w 0x26ea531c6610c49 0x1a0a532c08f08ae 0x127a533c3c71112 0x17d424383290302)))) (q (q (q (w 0x1a0c34389170be6 0x29ae44483b094d3 0x152c536c3e70ab1 0x15cc210858e94df) (w 0x29c610b88ae8ae7 0x1482539c4cd0a35 0x16bc3284a7586fa 0x9b42ad465185fa)) (q (w 0x29e613f855a94ef 0x85c0478457104d 0x29a62388a6894f7 0x249620384111249) (w 0x25f253ec15702e1 0x23c3ca4a7f810e 0x207e1c0881e8f2b 0xef2540c5330935))) (q (q (w 0x1ac432c4a83873e 0xf1a32cc3250936 0x8544dc4a85872a 0x2a1e2e2804a9373) (w 0x53c0c64a898b6e 0x2ee08380ba9517 0x41e3518649059d 0x2ee1eb80bb07a1)) (q (w 0x258a1e8c37d08bd 0x9dc4ca4a8d887a 0x2a46137855e951f 0x238c22c4a938a9e) (w 0x29ac34d44598b02 0xcb6515832c94d7 0x161245ec1151179 0x104c4e648e591ca))))) (q (q (q (q (w 0x281c11b49cd872a 0xf9c2af4a07847a 0x28ae2b285828abf 0x2a560f386d511ee) (w 0x1482260c4c11455 0x250411e45038a06 0x2a5e0ab81869457 0x277a54cc2f103bd)) (q (w 0x25342c288270a5e 0x19e448e49df811e 0x277c37686e70c4e 0x14b42c049df811e) (w 0x2a7613688e89537 0x8d246dc8db0b11 0x21e448b8a9f9366 0x13240ab89d90c06))) (q (q (w 0x1aec03e82369543 0x2a8e2e785ad0b4a 0x8f411a808b0d75 0x26a64d4823c954b) (w 0x28f2553c1ed11b5 0x10e447b4a3d886e 0x228c3414aa9887a 0x2ab62a4855c9557)) (q (w 0xb3a557c549113d 0x1582558c1f3023e 0x47c47b4ab387c6 0x2ad616782c1057e) (w 0x55c17889530755 0x25a418f849e8757 0x22241d7495382da 0x192455a4ab78d66)))) (q (q (q (w 0x1b4420484170aca 0x236e29188db135a 0x160c1ac84090ccd 0x159c2c24ab98b0a) (w 0x153453c4abb8812 0x25de2a48976957b 0x159c4f58aab0b09 0x111c1ef83d293d7)) (q (w 0x1fc04685a487a7 0x2afe2a584a89557 0x2b06058830d13e5 0xe7c1ee854d0175) (w 0x11b41fd836e9587 0x10403780711462 0x1061f5838f066e 0x47419bc41308b9))) (q (q (w 0x95429a849e86df 0x1a2c343862f0bea 0x954521849e871f 0xe3c1e585370a66) (w 0xa92236c0b1061a 0x9cc55642a584e6 0x290e0c080c69463 0x1b52562c691087d)) (q (w 0x2b1e0fc86d5899e 0x85c04788cf104d 0x24cc4e248cf8162 0x24ce45188890826) (w 0x23ba564c6930885 0xc7c4604acb8a92 0x2b3e08e82ce959b 0x1b5447b84db03f5)))))) (q (q (q (q (q (w 0x16142c485650ace 0x160a36ac5b70c32 0x7ec568c565098e 0x102420b8a950cda) (w 0x16c42db86190daa 0x117a0fdc2bf0582 0x122a30cc06d00d2 0x5342d346d582ae)) (q (w 0x8d429a848695a7 0x15462a8895e95ab 0x7160e481c50939 0xbea0e4c5fd0b59) (w 0xc7217dc5a10c9a 0x14c42c1431d8872 0x10e60ae84d7046a 0x160a2fec4730c35))) (q (q (w 0x8e230dc5650986 0x19360ab821d00fa 0x9524afc9c10b01 0x8bc3874a439486) (w 0x8ac2f64ad7869a 0x64403881948bdb 0x11142bc859880e3 0x41608280bc8323)) (q (w 0x17522bcc11d12f1 0x117228bc81f0a2e 0x13240b84a6b94d6 0x2b6e286859695b3) (w 0x1e8256ec2e70779 0x76a3fbc7f703e2 0xa741464adf8536 0x1f5a570c5750456)))) (q (q (q (w 0x5c442f4ae383b6 0x107c33e83b090bf 0x22c4415467d8112 0x45c20a8a6a95cb) (w 0x17560d185d494d7 0x106c23088e30b11 0xa412e48e3822a 0x1aac2c4425d804e)) (q (w 0x222445189f48d57 0x104c355899893eb 0x2b9e0ae823a8d57 0x1b9c33c86a91465) (w 0xdf44714a338b0e 0x574496817091c7 0x1984356492d899a 0xdf4196898095d3))) (q (q (w 0x2244da432d85e2 0x652575c395083e 0x2ba424340438086 0x2b0623882f11582) (w 0xbbe17782f51105 0x10a17ac4711355 0x228c2c4404380e2 0x26ae11587e480e3)) (q (w 0x105447080891319 0xeec36e48e1822a 0x23ec47a8493091e 0x1b7615689e28777) (w 0xc5247ac15d1311 0x155c08243158056 0x1ac454083ca91f7 0x277a4c4c30d0d02))))) (q (q (q (q (w 0x146428b49e38826 0x14662a4882a8a2f 0x2a062d88697087d 0x1c2574c9d30189) (w 0x22ac2c4407189a2 0x2bbe0b6846c95db 0x18b41e585f50d79 0x29521c7c255071e)) (q (w 0x13842c646bd8162 0xc941bc889494ab 0x262432f83cb0a02 0xc3435286ad0d02) (w 0x1406304818686f3 0x29c016807901a5 0x22a41e583290766 0x1a9435686810cbe))) (q (q (w 0xe5423882f1090e 0x107c33b4329861a 0x23c0c182548cef 0xac18b4183842e) (w 0xc660158318862f 0x1d021b8c02b06e1 0x27438f4097812e 0x262613e8aae912b)) (q (w 0x265a557ca210f35 0x88c50849978aae 0x896112893a8447 0x140a49dc567144d) (w 0x210c50b450383ca 0x21164228a229423 0x2ba17dc2df05f5 0xdac55440af803e)))) (q (q (q (w 0x207e1b3881e942f 0xbba511c36b1519 0xe6c18e42ef85be 0xe6e1b38516863b) (w 0x2a5228bc5f10b25 0xb7c35a459383f2 0x13dc1a284fc8d6b 0xa401584a689ef)) (q (w 0x13f62bd87e4894f 0x1562111c07f0445 0x54c44d437186e2 0x19de04486769137) (w 0x162a513c2290f99 0x1562210c5ab0842 0xe544f04a8d8a32 0x127a54ac4150126))) (q (q (w 0x11c40b689bb143a 0x17d44a98486943b 0x18ac31689170b72 0x11c410b816d04aa) (w 0x13f42cc45f582ae 0x13cc24a462b8572 0x5540a285a68c5b 0x135420b858882ab)) (q (w 0xa3c2ed80b692a7 0x58e0ab81629553 0x2bc614d822b117d 0x15a44a388ab0b0d) (w 0x2bce1788a328b0f 0x28e2361c0570d85 0xbc444d4af58826 0x24de03f89369137))))))))) (q (q (q (q (q (q (q (q (w 0xec226ec08d09b9 0x233411e4af7811e 0x2bee043897d15f3 0x8da479c34511e5) (w 0x2bf643c88a3129a 0x163a195c0390655 0x15bc57fc58d06ca 0x2c0e13a88e89603)) (q (w 0x2c161f183ef0629 0x2c1e04381130c3d 0x2a82584c4c90915 0x129418c4b0b8076) (w 0x2c362ba88ea894b 0x26da587c8cd0189 0x1bb437386270cf2 0x26de04784130b02))) (q (q (w 0x25ba588ca990f9d 0x188c43d888f0dce 0x56417c8b089627 0x1d2c4f1886282b3) (w 0x239a58ac84f0f86 0xf7c18a4b178826 0xf945464b1987d6 0x23d40ae89509637)) (q (w 0x55c4a88a7c963b 0x29f4448895c963f 0x9f45594b2182ae 0x7840f785ce9647) (w 0xacc37b4b258c96 0x2c9e0f788f68567 0x6220bec49902f9 0x55455c4b2982ae)))) (q (q (q (w 0x2cb60f48ace9657 0x2cbe01e85c30b59 0x8f2598c29d0489 0x11d42e84b33829e) (w 0xebc4a78580966b 0x5d24a7c2f10992 0x23ec12b41c98392 0x4e412a48fb84b2)) (q (w 0x133e2678588966f 0xb3a59cc30d078d 0x2a8a08fc11f03f2 0xa5c2c64b3b829a) (w 0x2cfe1788668967b 0x117a5a0c42f0ded 0x8e25a1c45d06a2 0x10bc3aa48cd919a))) (q (q (w 0x121a5a2c7df0fa6 0x2a6442a499b9336 0x21ca5a3c831108e 0x23344be43db87b6) (w 0x7c42d9882690e7 0x25f64478482919b 0xf42183c3070779 0x2c321eac0c507aa)) (q (w 0x23c4c84b0d8546 0x2d261a6870e9323 0x143c34443ff87fe 0x2d2e0bc86888a1f) (w 0x8d25a6c57b1055 0x19cc34a48939126 0x24be339892e8d2b 0x83a101c6730405))))) (q (q (q (q (w 0xe7c1ed420f8ce6 0x19ce1ee8a8c87b7 0x23aa1dbc3b7092d 0xc1a5a7c56f056a) (w 0x128c2e44307884a 0x2d460f88ace8947 0x3225a9ca0d0dbd 0x16ac4754b5581f6)) (q (w 0x2d5e014825691d7 0x2d6625c84331271 0x21425abc02716ad 0x18a5adc86b1532) (w 0x8b42a34b5d8a1a 0x2c4c11a4b5f8af6 0x18b6181862c9627 0xb9a5b0c4ef1271))) (q (q (w 0x2caa181c303069a 0x10a45b04b2b8982 0x5de0bb806296c3 0x9825b1cb410009) (w 0x22442444b65845a 0x2da64a2868c96cf 0x13e34a820d009d 0x147a106c1f514e9)) (q (w 0x15bc2cb46959412 0x15661f185589413 0x18a53ac2a10b19 0x160a098c131024a) (w 0x1240de49c7938e 0x1134031404989a6 0x72601081c889a7 0x142c2ca83cf1221)))) (q (q (q (w 0x29ae0498a6a96d7 0x2862269c4d30b31 0xbc45154a1983d2 0x18dc4c04a2b82ae) (w 0x18de17889171112 0x1b6423984751249 0x22240ab84870c6e 0x1c82492c2f1122e)) (q (w 0x260600f802313e6 0x192a32ac3690ca9 0x2db622e8b43080e 0x27e2475c2b511d5) (w 0xb3a5b7c4150126 0x15d440c4b7183d2 0x7c01183cc9033 0x1da4186875c96e7))) (q (q (w 0x21e4444891c96eb 0x29d62ba8a74923b 0x24c54a85311399 0x29a61788a68939b) (w 0x11c4178825f090d 0x2d5c0bb825696ef 0xf0617583c082ef 0x15162a282e9132d)) (q (w 0x28da4cbc35505f5 0x151412d4b7988e2 0x21d447b45458172 0x100e20183a290eb) (w 0x28ea5bdc0fb0791 0x14b44494b7d88e2 0x9ac2a248938a62 0x34e01280d284d7)))))) (q (q (q (q (q (w 0x24a22a2c15d0479 0x14b44be492985e2 0xd64245497d8cf6 0x101412f86d486b3) (w 0x97e2c6858f097a 0x222a598c22b1661 0x5b417a4b7f8126 0x2e0e1cc89e09703)) (q (w 0x5e25c2caaf0b19 0x15342ac4b87862a 0x237e15a88de8ab3 0x8d25c4c675075d) (w 0x171a5c5c6bb0292 0x2145c14b8d812a 0x2e3446483b49707 0x2e325c7c09505f2))) (q (q (w 0x25604a82f91282 0x1c6a09cc13902e5 0x1ed20b9c4cd06fa 0x5242d2471b8486) (w 0x27cc32983109283 0x194e49189be8623 0x248e45c84d715d9 0x2bb61608b251569)) (q (w 0x1cfa1a9c35306b1 0xb8c16f880f0cd2 0xd6610e8b8285c7 0xd401d81450a2d) (w 0x516005808f02ae 0x1d3a28bc4f50b21 0x10343f745919262 0x19a643c8afd046e)))) (q (q (q (w 0x2682018c0310195 0x2bf42ef47ef82ca 0x2c965688b269343 0x206a593c8b30f35) (w 0x206e17282df0912 0x1f325c1c0071511 0x2340184b8d83b6 0x2aa600f8aa88063)) (q (w 0x3825c8c1190b9d 0x1d3a1fbc3f70732 0x16123bbc7770536 0xe5459c4b93881a) (w 0x2e5620e864a9673 0x11c437789b91185 0x130433449b98d62 0xdc4eb46699146))) (q (q (w 0x17940624b978232 0x255417986688bcb 0xbce4ef841d011e 0xb3c32081d70cd1) (w 0x18143ab80c28cd3 0x267c01a86430bc2 0xec0c540c38232 0xb7c17284828eaf)) (q (w 0x189c50287e48907 0x1ffe08687fe92ab 0x44c04485e5118d 0xfac1b880408bcb) (w 0x2e6e140855a9733 0x209a5cec42b1031 0x4345c84b9f842e 0x1a044f389b89723))))) (q (q (q (q (w 0x2e743b149b9861a 0x222c464898293cf 0x10e13a80429743 0x2e8e13a89c30775) (w 0x2e9620e84d50b01 0x21025d3cb91059d 0x1d425d4c0fd07ea 0x926124822b0bae)) (q (w 0x8da2ebc4bd0a35 0x2eb60428bab843a 0x2cf258ccb1906e1 0x15545224b3d8aea) (w 0x2d962aa8b64948b 0x1d6a504c5491411 0x15545af4425884a 0x1956011865496bf))) (q (q (w 0x17f2372c1570dc9 0x19c5c145fd85ca 0x9ae2ab826a9707 0x2db22abc40913d5) (w 0x740a249eb8e26 0x2db600e8b82828b 0x1d42592c1e11649 0x174a5c1c2a30542)) (q (w 0x12ac34445d3872e 0x234c48c82ce8957 0x8424f48d38226 0xc8c29149198046) (w 0x18142fb848b031a 0x19043218645122e 0x23c2191c4cd02a6 0x25645b9409d813a)))) (q (q (q (w 0x1f450348f18f92 0x2372503caa502aa 0xe5c3f34b738a9a 0x131c3364baf881a) (w 0x1fc2d74bb189b6 0x2c1a5d9c9790062 0x2b0a583c1f102ba 0x21c4d44bb5862e)) (q (w 0x2ee60ab895c976f 0x92a4d4c14f1351 0xee42c74bbb912a 0x2cc614e8b310773) (w 0xa6614d82990ea1 0x270e4e182751731 0x1f5a5ccc1f10f15 0xc040394bbd8572))) (q (q (w 0x2efe1758adc80e7 0x1222039c3e700e5 0xa6c3b14bc18a6a 0x24c11e47e98fd2) (w 0x2e2e5c585a69787 0x297610c8a5d114d 0x23da5e2c5fd090d 0x1e41244bc78f66)) (q (w 0x2e4e2b38b928493 0x2512267c41d099d 0x1e943d18bc98af6 0xd540e04bcb8f5e) (w 0x16244fa89750aca 0x228c5c988890b0a 0x1c945e487208383 0x2f244094bcd8e6e))))))) (q (q (q (q (q (q (w 0x88450d86d71052 0x204c50688068daf 0x1f8c310899e9793 0x90e121879a8c43) (w 0x2cd40a384c3034d 0x133c4204b35830a 0x228c2f08b930982 0xb3c32086431112)) (q (w 0xe0a5e7c62103ea 0x118405884430676 0x1a6c062897906de 0x188420989330bbe) (w 0x159443e866a97a3 0x22a40a0487d8c36 0x10742c2852d1382 0x252c43e81a711ee))) (q (q (w 0xc44bc81851792 0x2e4c02b860d0196 0x107450741418162 0x22242f8887d11ee) (w 0x50443ec5df034f 0x1dec1418253049e 0x3120a0cb930486 0x5065c9814110fa)) (q (w 0x50416781a70c81 0x90c3bd86211726 0x15ec43841418492 0x17340cd828b1166) (w 0x1c2c47b41a78456 0x14b4299847b175e 0x2f2c59a866b034e 0x2c412781851296)))) (q (q (q (w 0x32c01885f104a6 0x19e435482cf018a 0x1bb437386490b7a 0x19bc5e881410dc2) (w 0x15c2db86930c1a 0x188414c8283051e 0x924121877b179e 0x2f3421b8a0a8283)) (q (w 0x177c34089330c56 0x1f2439b85190bba 0x258a0a0c2490282 0xa0c31081410a26) (w 0x506121877b0492 0x6162b3840d0ba5 0xcda0d3c9451025 0x2e32121c9330d36))) (q (q (w 0x50416082498532 0x93e246866a8283 0x5060a082bf0491 0x9262f2852f0ced) (w 0x1ac003835b0099 0x16f42f780cb01e2 0x231c2c489c10cfe 0x92400f841f0112)) (q (w 0x1c1ab804c86b7 0x32c07883b500d6 0x1b9c2de85ef0cf2 0x107c044835b0dda) (w 0x231a026c249003e 0x190444488a31382 0x224026835b859e 0x25143d1404d883e))))) (q (q (q (q (w 0x17b43d783b58f4a 0x3bc46380d70ac6 0x123620f85eb1146 0x1232026c04d0281) (w 0x224444893313f2 0x71c167448d883e 0x5042468641009a 0x1dbc4a28764809b)) (q (w 0x506141829b0fd2 0x69e40b81a71051 0x1de2246c8ff0f05 0x23fc37c45cd91fe) (w 0x21142e68b250ba7 0x17960f481ef15a2 0x2aac36b847b0bb1 0x165a1d4c08d0752))) (q (q (w 0x10c3c7447b8a32 0x230418d81d908f6 0x32c5b681bb0016 0xea40cd81af017e) (w 0x2ec42568565035a 0x5040d3828b0cda 0x103420981af0456 0xea62d885cf083a)) (q (w 0x14ec2bd889d0f1d 0xa3406b82228a77 0x8ac5e681410752 0x2a021d4c4130a76) (w 0x185c1d48a0b0f92 0x1bb437386810b7a 0x103420e85e50dc2 0x7a40e381ef0826)))) (q (q (q (w 0x11ea1d4c2c1009a 0xa2c0d7847b83b2 0x1766115853b0282 0x1e3c42e854d1139) (w 0x4fc12a45d98bb2 0x167c2a9848c827f 0x12342938870891b 0x23fc3b7448d897a)) (q (w 0x149e14187770536 0x1234369813b0375 0x2aac5448a1b03b2 0x43c2b38397011a) (w 0xddc34b84430676 0x11842d885cf086e 0x1a7c3e48975066e 0x1bac2de86170cf2))) (q (q (w 0x66c0d786ed0dce 0x179426d85888277 0x4ec145448d9726 0x4ee2ec85270456) (w 0x15ec12282750f1d 0x110c08780790276 0x1f2419b85b10d2e 0x16f4293822b0bb2)) (q (w 0x1a7c37386790dda 0x234566413b8dd6 0x27e41e583af0192 0x19e409d83950162) (w 0x1bb437386810b7a 0xb041d4848d0dc2 0x71c0f781f103ba 0xa2a09dc04d03d2)))))) (q (q (q (q (q (w 0x8ac293853b08f6 0xea60ed87e0848b 0x4ec122c527048a 0x4ee02681af03d2) (w 0x2b221e5c5d90099 0xf2c20983370382 0x2e4c323869f0582 0x4ec16786411146)) (q (w 0x70407f8ac88797 0x91219bc413066e 0xf2e02681af0796 0xb84325841d0381) (w 0x10fc4f986910d26 0x9141608a0b0162 0x24ca0e0c8a31726 0x149c1e581c1110a))) (q (q (w 0x18fc34081af0456 0xb3c32088a315a2 0x18820e0c04d0276 0x69c1e5c8f7110a) (w 0xb0415f822b0282 0x2174365886688f7 0x107423d453b8af6 0x2f340e08ad11726)) (q (w 0xb3c32088a30a76 0xf2a23dc04d0276 0xb0423d88e709b6 0x7045688b93057e) (w 0x14ec0a081a7179a 0x4ec16786411146 0x1fea1e5c22b009a 0x50c5d985a705fa)))) (q (q (q (w 0x12c0dc81b509ae 0x6d632785cb0062 0x76c23dc9450fa9 0x5041e58ae30752) (w 0x191c34f83370a76 0xb3c32088a31726 0xd414741db8276 0x2c421f89d70d26)) (q (w 0x1a0415f82c11416 0x190c2f087c90c7e 0x6d43334337859e 0x1f2a0dac7c90cda) (w 0x14c16443cb8cc6 0x6d431d805380aa 0x4140cd83cb0cda 0xa0c05f828d0516))) (q (q (w 0xec3ae41b58456 0x1d943aa89c3097e 0x239a25fc0bf0ed6 0x6d229dc41d09b6) (w 0xcdc25f829b169a 0x190c2f088890c22 0x19044518ad11726 0x13409d853b059e)) (q (w 0x6d60ed83c50382 0x193c17e803b0ff9 0x135c5d885af0cce 0x2c5c49b897513ea) (w 0x1f2401881b50826 0x18142f088890382 0x228c5688b930c86 0x4ec29d82cf0c82))))) (q (q (q (q (w 0x22140654031809a 0xa2c0cd81b916da 0x178415f82c10456 0x190430881410c86) (w 0x1b2c40941b5859e 0x18ec029804a8383 0x70433680538b96 0x4414181b515c6)) (q (w 0xa2c0cd81b9036e 0x1904308822b0282 0xb8432541b5859e 0x2c421f89f30d22) (w 0x14a0e0c2c11416 0x6e40db866d0022 0xa2c082819b0796 0x14e1158283051a))) (q (q (w 0x29c2cc843712ad 0x1dbc3aa85550cc6 0xf140e080530536 0x2c5c2c18563036a) (w 0x2b4429d803109a2 0x1a0430888a31726 0x4ec167863f0c82 0x19f2018c04d017e)) (q (w 0x6cc2e785e907ee 0x17bc07780f101f2 0x71c20f80890dda 0x123407d824880a7) (w 0x107c1418bcd00a6 0x1340e381ef0062 0xc420f808906b6 0x71c029848c81f3)))) (q (q (q (w 0x3fc00f82cf03de 0x24cc12182490c82 0x224026828301f2 0xb3a029c031083e) (w 0x192437383cb164a 0x7c05380fb0162 0x19fc33c84db0ace 0x27e433e87e70492)) (q (w 0x22420f8053072a 0x146a018c04d0062 0x12ec0d6404d83a2 0x3e62e6882880a7) (w 0x169c0dc8011036d 0x1b8437682230c2e 0x2b445ca85888277 0x1baa0d6c13b1726))) (q (q (w 0x6165d88b93030a 0x6ce089811d0bb1 0x4409d8a1b166d 0x6e40db87ff1722) (w 0x18a434086171302 0x211209dc6e10dda 0x162420e88f70ba6 0x43409d8b9315a2)) (q (w 0x1b4a09dc0f90232 0x2345558a1b027e 0x2ea45c88567081a 0x19e450589810382) (w 0x1b9c31486810b7a 0x47408c86e10dda 0x2c41ca83c5057e 0x1ca45d186f8811b)))))))) (q (q (q (q (q (q (q (w 0x2345c988f71362 0x4ec26d84d7098e 0xa3414580d70336 0x434115852701f2) (w 0x44c5a6811d0232 0xafc0d980b1078a 0x23207cc031059a 0x1a4c21f833b067a)) (q (w 0x26044f9828f05c2 0x43437086811416 0xf1415f811d0232 0x44025408d8162) (w 0x1c3a008c1b9036e 0x3e4122413b8a32 0x3e60d780310226 0x18542e886e912d9))) (q (q (w 0x50c0b381b70c1e 0x66c0c281ad0442 0x69c146828b01ae 0x2d345e6822b0282) (w 0x16c42e786930882 0x4fe5e6828f0b5a 0x95400881670351 0x160c2c48531083a)) (q (w 0xc9c403401195a2 0xb8416f89c30182 0xe1450889b11082 0x4426884db1762) (w 0x18bc30b88890be6 0x1a2c34186870b7a 0x1714337843f1416 0x16dc2d886930c1a)))) (q (q (q (w 0x2c405f828f00ae 0xa2a008cad11726 0x3062bd859703b2 0x1bd439b85190536) (w 0xafc09f808d0022 0x434089822b0506 0xc4166811d0232 0x165a008c0f9035e)) (q (w 0x155413388fb00a6 0xa2c57183a908f6 0x6bc1158141051a 0x1f8456f876e811b) (w 0x23604680f98af6 0x8ac1d485190181 0x14c14840c1835e 0x198c12c81050b2e))) (q (q (w 0x1dbc3aa855504ce 0x2341e280c10536 0x2fc0d7801101f2 0xc408e81130456) (w 0x2514393870e8023 0x20ac346822b0aa6 0x100c28c854680a7 0x2d341468053078a)) (q (w 0x44c0088299023a 0x461d2822b0062 0xc6409872111ed 0x2d7a029c29b0ded) (w 0xf84184408d8806 0x4631e80108183 0x261207cc2b90f99 0x133c082c8f70b26))))) (q (q (q (q (w 0x11245ae413f8982 0x20f20a0c5990b2e 0x1f920b3c369150a 0x46008818581f2) (w 0x4600882671161 0x2de40a985010d5d 0x6ce47f8774835b 0x20aa0dac4bd049d)) (q (w 0x2e7c3de40118022 0x189c37086811416 0x1940a041c18dda 0x704383896300cb) (w 0x1b84340898102ce 0x76e4a28599086e 0x11240a082030721 0x298c44541418b32))) (q (q (w 0x1a34110c08f1416 0x50438382238e06 0x10dc0ed8583097a 0x15ec4a280110b32) (w 0x1a0450541418fca 0x216444584370c3a 0x1f744a2808f0c56 0x1e0a0edc0110f86)) (q (w 0x5045cd4243968e 0x76c00882cb017e 0x5063f2857b0a92 0x11ec047839514b1) (w 0xb0407b80fb0f62 0x15242cc84370282 0x5063f2857b0022 0x5060a082bf0f99)))) (q (q (q (w 0x2c3a101c2030a55 0x23c5cf82458162 0xc641e80308493 0x2e7c37187b9178d) (w 0x282c34586270c5e 0x277c3da424f8062 0x1941274291883a 0x4415f82c10446)) (q (w 0xa442cc8437128a 0x14640ed80110f9a 0x50429885650ace 0x16ca032c7e50af6) (w 0xc45638b9f0232 0x2f340d387bd107a 0x192c5638ba68063 0x2e7c3dc87010f66))) (q (q (w 0x282c34586490c4e 0x133c5c985830062 0x166421b81c10982 0xb04229857b128a) (w 0x19a2018c011057e 0x1074047811903f2 0x3ec52c414193be 0x23c33441db81ee)) (q (w 0x1f32111c9df083a 0xc603287e50062 0x164c324864b174d 0x255c0e0868b099e) (w 0x1ef42cc80b1086e 0x1ee438087b3128a 0x15940a088408383 0xe94171808f0ace)))))) (q (q (q (q (q (w 0x25140b3424f817e 0x412127c24f06d6 0x93a082c5670aca 0x22a437386e3099e) (w 0x21ec314868109ce 0x7045cf861d0c4a 0x14c400882bf0582 0x1320e0c5670aca)) (q (w 0x76c2bf824f0b26 0x17dc37389f9099e 0x10dc34084e71152 0x1894311887b0faa) (w 0x209c4a285990c3a 0x1f443e58705011e 0x14c400881c10f62 0x15ec01885670a5e))) (q (q (w 0xc62a480650fca 0x474209880d11c9 0x278c3ad404d8f7e 0x1f942bd804d00cb) (w 0x13600880310a32 0x7063d889e30fad 0x2802127c0110f69 0x11342c4806306aa)) (q (w 0x1a6c3de88a313ea 0x474209836f0d0a 0x1ee438087b30f7e 0x143403284370e06) (w 0xa4628c85990b2e 0x228c082c4cf0209 0x1184351869b0c92 0x1efc08e8413103e)))) (q (q (q (w 0x15943dc87010f66 0x1b9c08242998ace 0x205c392887b0c86 0xa644f18b9f107e) (w 0xe9405f8291162a 0x15ec02685670aca 0x70416082bf0fca 0x4607c80110062)) (q (w 0x1a2a018c3a316bd 0x202459c8b6512aa 0x2fc05e868902f6 0xc645b489310082) (w 0x10dc224850d0a16 0x2fc4a285990b2e 0x208c12780110aaa 0x13607b87968083))) (q (q (w 0x41632186e7027d 0x1f944b1822d0185 0x103408240c3849a 0x30c5028a3910f6) (w 0x7d404780110aaa 0x30e0fa8223021a 0x16c13680bd02ed 0x1c84061824e80b7)) (q (w 0x23436040bd907a 0x11443f284bb011b 0x1e0c05e81c30576 0x145400883a51262) (w 0xec301818a8187 0x734517883105e6 0x2a743c181f5017a 0x165c390883d0186))))) (q (q (q (q (w 0x442aa81a7128a 0x2f6020824f08a6 0x258c082887b1409 0x4fe07f81da8187) (w 0x277c20681410185 0x26044ac8a248187 0xc31c4141878a 0x243c10d82c9002e)) (q (w 0x2eb44b28827140a 0x1a2c34186271112 0x4fc1e280c302ce 0xe0478141072a) (w 0x4fe1708a6705c5 0x1f941d283c50061 0x10dc09f80030576 0x2f41ca81910b32))) (q (q (w 0x9341d280bf0082 0xc612780110aaa 0x287a020c6cb0d19 0x210419f8119164a) (w 0x189445484e7011e 0x281443d86e71726 0x2f41b58166817b 0x243c52e84b108fe)) (q (w 0x1041e283950282 0x187429c8681011e 0x107431288a90432 0x21ec37385830b0a) (w 0x158c2bd87e5140a 0x1c8441e81048083 0x30a05ec6e71726 0x2f40a0800306d6)))) (q (q (q (w 0x21ec29c80410d96 0xaf450282190c3a 0x158c2bd87e50576 0x23c008824d0062) (w 0x1941274003849e 0x68c06f40038006 0xe001882a8023 0xc62b7857b0fd9)) (q (w 0x173a020c0030009 0x12ec1ff406593d6 0xa2c2cb8aff0b1e 0x30e20a80ee817b) (w 0xecc29785330735 0x117c1e888c1001a 0x43c06585f10886 0x2f2006c28f0d26))) (q (q (w 0x89205ec22b053a 0x61a06fc14302d2 0x25143ad410582a6 0x5a61cb83b08287) (w 0x2d220bbc0b10f99 0xa2c2008aff0976 0x6141158ae1053a 0x15242d585990b2e)) (q (w 0x68e364851c830b 0x2d220c2c8970309 0xff457f858d0972 0x1ed20d3c5970b1e) (w 0x11420c2c041030a 0x24e202dca9d00b6 0x110a0e0c4e90862 0x16ac5b441c38d9a))))))) (q (q (q (q (q (q (w 0x117c27f8a028447 0x2ef43f542258a42 0x23c0fa800c849f 0x1a7c45484e70c3a) (w 0x2052006c11d0c4a 0x2e7c30e86810a32 0xa4635d8a5e851f 0x70e1e880370385)) (q (w 0x19020a1c5ab0285 0x47c01786350522 0x230a017c9630592 0x41cc81a5096a) (w 0x2aa4006856d0c16 0x1ac45485cf0b62 0x287c30e8625119a 0x1340178a050432))) (q (q (w 0x604780cb018a 0x363ad82230081 0x117420288190ded 0x166421b800d11b2) (w 0x1a7c28c80410b56 0x360c28b9f0c4a 0x12e42c584631279 0x1d6c4a289e6805f)) (q (w 0x1dd20d2c113023a 0x343e642038406 0x3602085ab034a 0xe3427489790405) (w 0x28340318ad70f9e 0x80e383850d0a12 0x47410180010fb9 0x112c22684e7049e)))) (q (q (q (w 0x1f2c3828625128a 0xae450287d50fa2 0x23c00687e50576 0x14642d585991412) (w 0x360c282310082 0x20cc101c14f0f29 0xed44988a0d0f0a 0x2da411681a70542)) (q (w 0x16ac0c2800d034a 0x2d92111c5190082 0x177c4c880a702f6 0x13a42c58405123a) (w 0x24c428685091692 0x8b4504808f0aa2 0x14642d585990896 0x1e2c101838282f7))) (q (q (w 0x29142ed826d0cca 0x116c05380b700da 0x1a6c02689910196 0x10541ac891d0bbe) (w 0x166421b808f0ed6 0x69c15181a5049a 0x5ec2d58519045a 0x614020800d0446)) (q (w 0x14dc5358590816f 0x23c05b8a19119a 0x6942cc8437030a 0x3411681a70546) (w 0x88c02085ab0a32 0x5ee34d845c816f 0x80e5c18415123a 0x2dc1a78b591691))))) (q (q (q (q (w 0x282422582230406 0x69c1518599086e 0x6945b48519045a 0x23c02085ab001a) (w 0x1e0a05bc3a5030a 0x2dc3d189311432 0x8b40d281a70542 0x14642d58185011e)) (q (w 0x24e205bc00d0082 0xd3c2188b6d1292 0x13d449c41a581ce 0x50c34642038852) (w 0x1ac0d080648447 0x1fd40ae81a50376 0x210c49c8b6d097a 0xadc07381c10862))) (q (q (w 0xaec11882cb035e 0x2aa2032c34f057a 0xd6422d836700da 0x1960328aae834b) (w 0x23c51287130001 0x1a2458f877a8003 0x19427c85511262 0x86421b87f50fe6)) (q (w 0x282425c84bd0fca 0x163c49c8001145a 0xb8c0d28405082a 0x88c5278991144a) (w 0x10dc04783a5017e 0x146402085ab0b32 0xaf415d800d049a 0x1a7c45484e70432)))) (q (q (q (w 0x281431186150c4a 0x60c280b70fca 0x50a006ca890379 0x104000868d023a) (w 0xbe0178a088003 0x166421b817714b1 0xe5428c80410b56 0x1960008185011e)) (q (w 0x69c15081d90119 0x2302046ca09045a 0x194205bc06b03d2 0x6e40de819f02ba) (w 0xadc0738b6d016e 0x2de11882cb035e 0x19ac3f18b210ca9 0x16c3cd84f10ef6))) (q (q (w 0x2fc2248aaf0a2a 0x16e50484b9097a 0x1f8c278885f0ca9 0x24c43c287a5028a) (w 0xc7c25e80b700b6 0x243c385858f1272 0x223c20283c702ce 0x1a0427388a90c2a)) (q (w 0x188c4f0821313aa 0x281410c861d0c4a 0x19404687e50576 0x5041e28a590156) (w 0xe5409f808f03b6 0x1042d58599086e 0xe940c280010a32 0x1854006405b817e)))))) (q (q (q (q (q (w 0x1f64311809502ba 0xaec5028219097a 0x24e43c9834f16c2 0x10ac15a8ad70fca) (w 0x6440178943173a 0x8c43eb87d10eaa 0x166421b81db0282 0x44c04783950a32)) (q (w 0x16c14782cd0232 0x61402085ab0002 0x10144988012801b 0x2343f2821913c2) (w 0x2fc02d8109001a 0x6140478003074a 0xf1428c80410b56 0x26f2001c001072a))) (q (q (w 0x10dc047800302ee 0x146402085ab0b32 0x1752006c001030a 0x23dc32a856d08f2) (w 0x1dc2009c5b1015e 0x4c01a811f145a 0x24e418f84bd016e 0xf1c0b3890f0b1e)) (q (w 0x190c2028411080e 0x2a5434088a90c2a 0x21ec4f0821313aa 0x86430e86250c46) (w 0x24c43f282bb140a 0x26f4055800d011a 0x76c09f8003023a 0x41e283950282)))) (q (q (q (w 0x28242cc84ff086e 0x23c02085ab0a32 0x20ac1d280bf030a 0xe5b588ec8003) (w 0x1a22006cb191221 0x155453b40139222 0x10651f851e805f 0x16e10b82190f8d)) (q (w 0x1a32032c15d1325 0xd8424b408d8162 0x256528843309c6 0x1a2205bc4c911cd) (w 0x1fbc064413f970e 0x101c1d68bc48287 0x58456941458822 0x1eec56587be82cf))) (q (q (w 0x616122888a82ef 0x438f4191908e 0x16b20d3cb1b034b 0x189c1678b8b03de) (w 0x1f4045868b0c92 0x21841868ae9079a 0xb043158911086e 0x214c18a80b1057e)) (q (w 0x29b4546883307ba 0x205c41f872510c6 0x146410b81a71092 0x1f5a0dcc00102ee) (w 0x1e920ddc7d31636 0x6e40ecc7a11636 0x6e600088ff0376 0x1e1452d8af10501))))) (q (q (q (q (w 0xb2c05f81b90f02 0x2eea0dcc5190002 0xd4429141db8536 0x22c0a485671106) (w 0x26fc260858300fa 0x21e445185f71116 0xb3c47386410c8a 0x1eec3fb84d10427)) (q (w 0x1c7440787a110a2 0x88e00082cb1072 0x1e9426881f10425 0x1efc40b883f0e4a) (w 0x84e1118acb10ca 0x91600081db0376 0x1e04147cb1b0f09 0x6e600081b9048a))) (q (q (w 0x91600082b90fa5 0x912148c51914b5 0x6e43f2824f1596 0x26fc0ad8aa28373) (w 0x2182122c9bf0292 0xf340b2830d0952 0xc5441980b104aa 0x10dc1ee83e710a6)) (q (w 0x212428c862b151a 0x187431486810002 0x46408682bf048a 0x85c392883f102e) (w 0x40ed81a70f7e 0x1e8456587a4821b 0x40dd8001021a 0x214458d8864821b)))) (q (q (q (w 0x1f9415c81ba8233 0x1e12086c001021a 0x1464086878111de 0x912086c0010372) (w 0xafc0f781fb1156 0x105c47341a78582 0x2ae42b38bb11106 0x56c03e85a70b5e)) (q (w 0x26fc4458ad10292 0x2b3c32088791146 0x22fc3c041b9823a 0x1f940ed829b0456) (w 0x6e20edc0010572 0x203c3dd81b9834e 0x8ae00088390e3a 0x2084421872f034d))) (q (q (w 0x69e5a88acf0f86 0x2084421872f0371 0x1c4320424f8f86 0x6e2038c1a7049e) (w 0x20f440987bd0e42 0xa6e19088c08533 0x1c4c22f81ef0012 0xf3456780c50192)) (q (w 0x1a0432485bd0d3e 0x47437086ed0dd6 0x1a645a18aec8013 0xf3434586810c92) (w 0x1edc3e0830d0aae 0xa6a14ec7b90f66 0x324389845f0116 0x177c34d83cd018a)))))))))) (q (q (w 0x1fbc12a429b8d06 0x1a2c2de862f0192 0x6c42c1852f0792 0x7bc14d8879137e) (w 0x2c4004811d03ba 0xa6e10b82bf0582 0x1c4c30c82e10489 0x1a0443c869f079a)) (q (w 0x275c31f86410c8e 0x2b4414e829b159e 0x10dc28588f10012 0x474536862b0b2e) (w 0x15ec16082bf0a32 0x2605882b90fca 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,9408965512754819293399),(2,2064508),(4,23295369874708175873541250900017914547659285528601),(6,140203907670241),(8,427441510614269046411437111562647818698770),(9,140203907399782),(12,1139548159443640477),(23,17114259625),(24,140204577882170),(30,9740205143287027277828),(31,9740205152083120300036),(32,911200947159520299428407279664),(33,900819442619170968),(36,90673605782061409068417053),(38,153933708468244),(39,619042866131027395395489865862),(40,72846488418328237785325725),(41,103916399665180),(43,14942214005766452543494),(45,102266795630643),(49,95668115996806),(50,107598382897332214319980589),(56,39880491016790463154754919573836070937),(57,8449568162993812078744),(59,124824616366432827151122451),(70,117651435364375),(74,626473226634490424424981495964),(75,99516339626008),(77,959370087072440473),(78,117110270763165),(87,1764762774112797123438590556241924),(91,37783101282031964330000416),(93,74356907868128918665347224),(94,9408979025753059844277),(96,8412683688093163241608),(97,85837312243812533516058644),(103,58337459905374246998802568),(104,65289853292827638014066824),(105,7969822186296669536391),(108,85837127659277656353087508),(111,15237474508084322050083),(116,10920801280799883427865),(124,12214345787),(126,10330604558978157584404),(130,10920927381589718278182),(131,194068164771872),(134,5172638425723446969310004189134873),(135,1531277205727518740),(140,138546787385428),(141,94905178111042243969392659),(143,1441214009675620369),(144,1947304459941199242945950717706246),(152,869290396399902854),(156,10847144907794660253733),(157,16778674310),(159,963880283635253350),(160,391859898503299079),(161,84631301388067767641645078),(162,484578873966487170628811484428489902309380),(163,1603340847750127651),(168,10920688689159931633669),(170,119988322805682997972582406),(172,107599010140682712871411717),(177,93546062451159088094922321490890741448934485527674884),(179,119989614136321549866778630),(180,1531274456948449300),(183,17115392637104586048600636859390935044),(184,1603340847884836900),(185,111225344823623436009480237),(186,10847144912193109418018),(187,1148516867469115444),(188,127006882054312),(189,1873550777609060384),(190,100067236438119),(193,25691703047370651400871958),(194,3209981195944173182996),(199,7121258459103539544200),(200,529902412981883064505000468500),(204,101166882299913),(209,15495773989154304163888),(210,14227611673),(211,53173988055397707970615000391938801689),(214,37782732347126299540922406),(217,1148517972684750888),(218,13154230372),(220,170157301932109500653736174942016376086534),(221,100062001266742),(224,1148557009375305885),(225,32154296145428095105445633839965774913603842940934),(226,1612345298024538159),(228,252563344060155608334577418256),(234,1080995317913796785),(235,2398315446752919101445),(236,94564443127852),(237,6678428455562174070809),(239,3726625146244608368665),(245,10920675176161690656776),(253,517249968874847473924858423823256049025030),(254,122105640140007374858846224),(257,1148557008301564077),(262,111225344864155832655814697),(263,869292046204256390),(265,42374253978574715792132554732362530841),(271,51343196109873635959484802685452058630),(272,3468379745757912539161),(273,5111692161104886019633429212299289),(274,61151627845711602517141253081996328992),(277,4300316532170807690847457689010201),(281,250081721547025668301748600840),(289,564565343267803087557919940633),(292,3210116305033915269145),(293,103366241099924),(295,39880491016794996811045915170336735257),(299,101167352037526),(302,1107986675685277831),(303,5132068656566755454437617545158697),(306,117110270763161),(309,972895729294319769),(312,14497095833),(323,1603343596932341796),(324,103366643761306),(327,117109263433768),(328,15101239480),(332,35560500030489486346456617743410331673),(338,106115020243117),(345,139100905971740),(355,23576414926960772897701894),(366,67),(371,1613958),(372,199),(373,1728646),(375,2150185509078721673959301611405318),(378,13208332683068834390054),(381,207996898847158477818741964804),(385,1053968221517553861),(386,116561924391109),(387,626473226154857059711641600200),(389,61151141045592448820792002771354681392),(391,179226167279687),(392,118487348354595072906952726),(394,14362935495),(395,15436677319),(398,871613154393567495822410063941),(401,97020466443138347389263913),(404,4381456082568430915963916080717860),(405,12101501001654193168401),(406,279804977834523939713377796104),(407,15101255864),(410,7971868421698958719153862389284900),(415,2271899778577775274351287710793772),(416,1679494),(419,1794182),(420,1925254),(422,128657491853447),(425,1603336998922854436),(428,50583239565331),(430,1139548160852983981),(440,1769671),(441,1144036915530088606),(442,1076457628526428294),(444,3980836842683139703456632249735431159801757700),(447,1112510068736827588),(449,12396716465226405969936),(455,31133049903827740552118294),(469,20771236197695339505886262748581797894),(475,1062975420973654229),(476,9335178520515183083669),(477,125907504636073),(480,120960574455942),(488,12987016787982039982112),(489,1148541614467629206),(490,3925312312070483527227606915794411110178955284),(492,1657456062095818800),(493,1031445275377049801),(504,9113700498040289820824),(506,1531276106215890964),(508,124826092304153396034289690),(510,140204243132635),(524,12987016787980898795549),(528,139104060399829),(530,139103053717600),(540,14020912673430744506413),(545,1576312102422495262),(551,1008928926708973726),(552,1080995317913796782),(555,93393098625440303915671572),(556,37783433354953239219109968),(566,3800421132487614578713),(577,195720318328899),(584,132506520682669),(593,9924807708507631837218),(594,1108016364579774630),(595,15973802119),(597,1108016363505762406),(603,126941712560545388294848554),(608,208915598811243),(617,77078245480473182174576774),(622,15385039467768126316549),(623,15772459181),(627,3514649),(635,1135039063399366828),(638,17114816570),(641,13577312601638340780073),(642,1648379043718709294),(643,1648378493627318318),(647,140203773485158),(649,7),(651,9335178522163913654445),(652,247),(660,34155032357424492049580038),(668,227057338966066),(670,1013416031648415901),(674,1387164214124453908),(680,140204713058535),(684,1761433),(687,135254226051256),(697,139102919499964),(700,84628386370172851560062996),(707,37782916774040687840886804),(717,17114710238),(718,118761216090247),(720,14351864145614343290884),(721,14352044320389790793794),(722,14499438098204019703812),(723,14647012050793696116740),(724,9924645567924050903044),(725,2072827),(726,14610172612439680614406),(728,15089787958356128956422),(730,11400650846886330859556),(731,14351918195407746891782),(732,3481897),(733,3514653),(734,3547417),(737,3252489),(739,11363649242107861958661),(743,14462598659850004201478),(747,1657454962584436784),(752,3449113),(755,1711436586065731685),(756,3219739),(759,3547421),(760,186922681524244),(762,31133566426172603503026198),(763,3481969),(764,8412471988114417819676),(766,250093812170447533423001124868),(768,2941225),(770,3449129),(771,11400416626716331769881),(772,3547433),(773,3219755),(776,3416365),(779,3547437),(780,1585320401456734217),(781,208915598762085),(783,2398315446753187594260),(787,3547445),(788,3383607),(789,1148553159808393271),(790,125908377247917),(791,3547447),(792,3383611),(795,15385039471619370197028),(798,79),(804,3547457),(805,14499618272979467206722),(806,11363649242107258019859),(809,3726683693039898501156),(812,33249260510078235318992964),(814,309519165702428380786294333465),(815,3514697),(816,3514711),(819,14610298737421724516418),(821,1867876),(825,1761493),(828,3449173),(832,3383639),(836,1884262),(838,1753174),(839,4612172439626294001684),(842,7464558159130790783812622476771376),(847,3514721),(848,8855464068462991482920),(851,1878069771338817572),(852,3449189),(853,37782916823603376439337033),(856,3383655),(858,37726371503355720996925466353157397067356952379396),(860,15237560102869279588402),(861,14647012061241271173124),(862,84628386433217747979804692),(865,13540261456164526620678),(869,1843415),(873,4612235511464171552818),(874,13134568224770857803817),(876,107606942186582415551791124),(877,1535786853339791396),(878,1139516820946264233),(879,15369666760),(881,170436516528135),(882,32644797613767974376046633),(887,1612345298226036774),(891,1277980),(900,837765198806908986),(901,1531270608053706772),(903,137455463710854),(909,102815948415028),(911,1736788),(928,1245208),(932,8412471985915394564120),(939,10920801280799883444249),(941,1835104),(957,1376296),(973,1409068),(986,1474612),(998,1490998),(1010,1523770),(1016,1572928),(1020,1139548160853319900),(1026,12953526326),(1028,1638472),(1029,13577312604387119833129),(1030,140204511772767),(1032,13490266265),(1037,1603406818917769252),(1038,12482781239),(1041,1966192),(1045,254),(1046,1581239),(1053,954858789118541908),(1081,1967574486820059665611604044750868),(1082,32154218092819401625501988416508792478412572852230),(1083,2271823009066154195719340926566406),(1084,3416373),(1085,3449141),(1087,1139548160517480629),(1088,1139548160517742805),(1089,2150158270771006118228631549427716),(1091,10920720216006859235363),(1092,3416405),(1093,169328482099220),(1094,92912021200905),(1095,3481957),(1096,2924853),(1097,554002134572900388),(1098,99516339626068),(1100,2398292924906760044552),(1101,34155881083312061513310249),(1102,16510263465),(1103,135254225911961),(1104,135254225903769),(1105,3416445),(1106,3121473),(1107,169328750534676),(1108,3514709),(1109,3121461),(1110,37783433354950488090910740),(1111,1387164214124494889),(1112,2089144),(1113,16175112365),(1114,16510361781),(1115,16510361769),(1116,1387164214124494893),(1117,1387137825644060713),(1118,12987070831177568067609),(1120,193140408490553001469529890820),(1121,1860053722890649650),(1122,16510361753),(1124,2793781),(1125,12987016787981905764384),(1127,3210116305033915211784),(1128,122060220833990),(1129,96720412005798554229776409),(1130,16845906089),(1131,279807093454676733519435530269),(1133,170159960996650115411788221191639544496134),(1134,9076770979996407218326),(1135,1139543211641249949),(1136,30528955996469640005132313),(1137,37783101313559911037378585),(1138,4612235510914550038560),(1139,4612172457769041264672),(1140,1892536),(1141,139102516519069),(1142,1892568),(1145,1135036313747824796),(1146,13134590743870720876589),(1147,2150158270771006118235229424582662),(1148,14430150840),(1150,14563876936),(1151,17114243241),(1152,37783433354953238614933524),(1153,13490462873),(1154,16980418604),(1155,129757741686985),(1156,2531629),(1157,127008023060646),(1158,14020088513050138288157),(1160,140203907670214),(1161,1876102),(1162,1581110),(1163,3416421),(1164,196819494387719),(1165,37783433354926297895436300),(1167,101166412267655),(1168,1387138925357015081),(1169,4612140932570844381229),(1170,69288058043844768866875220448814374918),(1171,1013416029299327112),(1172,13134545706773861965860),(1173,1387138925356941332),(1174,34155954888285161131450388),(1175,869292046472691846),(1176,1499305),(1178,208915598639163),(1180,140204713017564),(1181,68725584339012),(1182,2089176),(1183,1535756613347213332),(1184,973040820109890091590711558148),(1186,140204511600855),(1187,1387141124380196884),(1189,1582191373794443236556237485244420),(1190,208915598639155),(1191,309521886228262389718572482633),(1192,196266382737444),(1193,1711436584656314445),(1196,2810137),(1197,13577312604388260847633),(1198,169328750534692),(1199,114860497212369227316109332),(1200,1139548159443738805),(1201,23576193548017489873600518),(1202,1387155418031357977),(1203,37783433354953237272592409),(1204,10920936392636995239944),(1205,10920936392637465042980),(1207,14021128846213328445476),(1208,15503909017),(1209,114861087508179586625798180),(1211,140202833518745),(1213,16510623945),(1214,1535795100147032132),(1215,135254360129689),(1217,12544240881519320178708),(1219,1603340297994346537),(1220,140202028310681),(1221,16510427289),(1222,102762421346442267177754644),(1223,102762421346442267177951261),(1226,135253420605593),(1227,269896318663066720822047588356),(1228,13134568225872584286281),(1229,1337624621243465764),(1230,30528955996465789566951449),(1231,1441187617638129681),(1232,1265580220942295060),(1233,16510525593),(1234,135254225985689),(1235,13208364209366677250121),(1236,16019927501525649010622472),(1237,12148170810),(1238,4612235519711582486576),(1239,1896074823529676868),(1241,1603340847750209572),(1242,37783433354950489835978772),(1243,309521886043776930732528926745),(1244,68626385210776027564320121236335771721),(1245,11363649243207575085076),(1247,169328482099236),(1248,1531291499445788692),(1250,12544348973407935283220),(1251,4612235516962333802532),(1252,4612172462718655553572),(1253,869295895300251796),(1254,4612122915425703338013),(1255,1396146124611698710),(1256,14497095849),(1257,154484940881940),(1258,1955580069388444925960),(1259,2398292919958219440136),(1260,10920927384338698674184),(1261,3136185210800812793864),(1262,1711436584387567645),(1263,563000536660877337),(1264,3394583760614417907732),(1266,15385021453372368330777),(1268,10330568524683177787400),(1270,90673421170501635002310673),(1271,13577312604388260913200),(1272,1080989263283986477),(1273,1540278907021344790),(1274,1878069770264944708),(1275,4612172462718655569956),(1276,1531274456680013844),(1277,1391638675888324644),(1278,16020112000496532172603412),(1279,3394583760614417907741),(1282,1387155418434150425),(1283,119997251088368065889640454),(1284,17114833134),(1285,12617996332616766644249),(1286,1761481),(1289,1008892082800304153),(1290,13134568224772871004201),(1291,2150175607069896720337866078683142),(1292,2398315445104255696916),(1293,14499438109751106387972),(1294,31133566412661804620914708),(1295,2398342471100536193044),(1296,139104127131760),(1297,240189082819574328067079929862),(1298,153933305774087),(1299,12148170806),(1300,14610172619588183916550),(1301,30528513261097222461005844),(1303,17114603721),(1304,140202229637301),(1305,37783433354955438108090436),(1306,37783433377473433627410473),(1307,13134644785966536302633),(1309,4612235513113841344553),(1310,886442146373812688432195690566),(1311,140204511772783),(1312,4169428086949006385193),(1313,6288240240178592523154040880807956),(1314,1148520721666203798),(1315,140202833797318),(1316,32644723786275776908001300),(1317,3023169),(1318,1445717610041311280),(1321,1139548159779446972),(1322,1139548160450330797),(1323,140204712804530),(1324,28412966863725374375903252),(1328,89464679944430731848351769),(1329,2810165),(1330,250093207596888775321025060889),(1332,103669189516143932406808617),(1334,16510525641),(1335,15503892681),(1336,1387164214258737193),(1337,13577312605488040771629),(1338,139104060137645),(1340,16510165145),(1341,3579060210200169848857),(1342,13134568225872584024105),(1343,84628386370166254490329113),(1345,990910679707459780),(1347,14315015690164528848900),(1349,10920711208807604494344),(1350,216),(1351,135253420581017),(1352,135254427230361),(1353,14497013913),(1355,10920927384338698674214),(1356,3726625148993387438105),(1357,1711436585126092892),(1359,13135468948546837192740),(1360,37783101282010522712350728),(1361,419240837358325359305714266051415610802180),(1362,119997251088368065554096134),(1363,37783101313557162728202281),(1364,212949262803023434589264822288),(1366,17114529976),(1367,139104126631980),(1368,1441205211434917905),(1369,14429913241),(1370,435579043897361967706576557386363226685446),(1371,1616842849465811012),(1372,980563363679120083354257047618),(1373,208915598680155),(1374,14429790361),(1375,15503769766),(1376,255046176679849920945535090713),(1377,968391031162060952),(1378,1765463836863447070),(1383,1441205211434975257),(1384,208915598762029),(1386,13135468944696331903012),(1387,619044377214654560521313239220),(1388,13134644792563942072356),(1389,1148555360443703471),(1390,990910679573217414),(1394,184),(1395,11363649242107862163476),(1396,1955580069388444942356),(1397,37783433354947741056475161),(1398,435579043897361967706576557386363226660870),(1399,3800421132487614603289),(1401,37783433354955438108090441),(1402,4612122914324446879769),(1403,12544200348022960726041),(1404,154484940767252),(1405,29319144589002841736323097),(1406,1878069770264682516),(1407,139104999809212),(1408,140204712763580),(1409,15503630505),(1410,14564253849),(1411,34155880939179279372230681),(1412,13134644792563807584292),(1413,309519165702320276801373675545),(1414,139102516633757),(1415,1391629878721429524),(1416,495231025565569714135125794841),(1417,4612172462716038299684),(1421,1843413),(1422,4169428086948872208429),(1425,14429986969),(1427,16175112236),(1428,10920927384338228887560),(1429,4237311749177297954312641969703057930632445958),(1430,11806353092075116109849),(1431,1582206226354241226135316910358532),(1432,76473782440060379754594485),(1433,1387137825308483604),(1435,11437229051169701388310),(1436,12618036868861838139465),(1437,3434452247611263752108058764759410025710010372),(1438,139104060186811),(1439,102762421292397422382063641),(1440,139103053717532),(1442,8154280603887161753628),(1444,9224480051020600803506),(1445,108863866339430),(1446,2056379),(1447,1148557007495995549),(1448,11806425167262682292249),(1449,15369691348),(1450,1261025489930362888),(1451,12349530247),(1453,623990696393527666154492207129),(1455,140201826934967),(1457,121510330073116),(1459,11400574281844173340708),(1462,23576857594766550171230217),(1463,12544222867120810532893),(1464,1441187617906696224),(1465,972895731307823254),(1466,8486403079599613861916),(1467,31133566511757491043901476),(1469,1540282755446358047),(1470,4612235514213554298921),(1471,1387155418165714973),(1472,108202661339699891323461673),(1474,1139548157295591468),(1475,1040449175090020520),(1476,1855533629716447300),(1477,983017480915911197966488092676),(1479,3726656680787848871941),(1483,2693517395127330586641),(1484,8855193795855399624744),(1488,30528587061584316315639828),(1490,14020088513049668526157),(1493,169328347611155),(1498,8486470664937690022040),(1499,1955517018993930215432),(1500,1387164214527172649),(1503,120960776315014),(1504,13134568224770857787428),(1505,1387155418031357981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2421b84550d29 0x228c2fb85830a5e 0x191426881f10d02 0x93c038863f0c82) (w 0x15ec28c8009034e 0x2605882b90fca 0x69e33980718532 0x1de437c81b90ee5)) (q (w 0x69e11581a70efe 0xb3c064888d04a9 0x85c32485bd0c5e 0xf34186886c8373) (w 0x165c41b84370a16 0xc428c8a6d0c56 0x69c00240318572 0x1ea2086c10d03b6))) (q (q (w 0x10dc28583cd061a 0x29b431585970f3a 0xae43f2857b0a32 0x2b3c08f81fa834f) (w 0x436086879a83b7 0x222c4df808b1675 0x47c0ed86ed0c4e 0x69c0dc868a823f)) (q (w 0x69e05880010f42 0x47e16082bf023d 0x5342b384171105 0x8dc03e8b8a848b) (w 0x159414cc667049f 0x21e420b84090a62 0x1904473896703ae 0x14c420b82988537)))) (q (q (q (w 0xa6656885830b12 0x4343e6429d8ace 0xade2b787f8821b 0x1c7a164c15d137d) (w 0x207200cc019085e 0x4340d282cd961a 0xdf42fb804085c7 0x1f5c56787cf0c8a)) (q (w 0x24f458d81f107ce 0x1f4c28c82b70fba 0x15bc2c584bd0002 0x5c42a887da8083) (w 0x190c0dd8b510fba 0x2574311887b111e 0x12f402087d902ba 0x1ec4586858b0fca))) (q (q (w 0x39c17187d3168a 0x4342b780190afa 0xb343c940198002 0x408680190f42) (w 0x8dc04582988033 0x14c42b388791146 0x7c45a889670c82 0x1f44a0404189a2)) (q (w 0x229c4ae85cf0116 0x7bc0f08627057a 0x15a42c189670dda 0x117c190803e821b) (w 0x16f434f83cd0192 0x1b8437686eb0d02 0x5c414e858282e3 0x2a8c2d0843d0b7e))))) (q (q (q (q (w 0x22c03e8149015e 0x258a0a4c237046a 0x1b843408a2316f6 0x5c629885370b06) (w 0x288c4b1852f16f5 0x21ec34086e70b06 0x7840b881490c3a 0x2b3a0a4c11d03de)) (q (w 0x52608e81490536 0x14c4333840911c9 0x5c608e8235154a 0xf3406483210705) (w 0x258c32580fb0ce2 0x1a7c22f845d0812 0x1874312868109ce 0x7840d88a1702e2))) (q (q (w 0x131c020811d03de 0x1aec127417189b6 0x102415e88f68363 0x7bc0f08a1711ca) (w 0x78626d84c70ad2 0x5ca086c10d0291 0x5c20a4cb511496 0x1dea0b8c11d03c2)) (q (w 0x6f200cc0191262 0x173c50d85a5166e 0x2e5c019807b01d6 0x18fc31489d7018a) (w 0x190c2f086410c22 0x1d92075c113059e 0x6420f0c7611636 0x214a0c8c3e50d96)))) (q (q (q (w 0x6440f7c84907ba 0x189427380c50162 0x78408980871116 0x4546889d02ee) (w 0x291c42341918a32 0x2b0c429424f9636 0x93e18b824f1092 0x93c536897b1091)) (q (w 0x2c4062424f8a32 0x340f7893c8533 0x405f8299049e 0x222c31284e70226) (w 0x6440dd400d810e 0x243b141918002 0x1d5447f8a8d07ba 0x6400087610ea2))) (q (q (w 0x8ac1ee80708013 0x2b3a038c8ff151a 0x1f54320810d02e2 0x24f404383dd15fa) (w 0x1c143e881b30f62 0x403887d30f96 0x640c880090836 0xf740d387a28013)) (q (w 0x1eac47f893d0f22 0x400487a10f26 0x2600c8191023a 0x2c435e89590061) (w 0x1f141ee808710b6 0x1db443788ff127a 0x64400488510fbe 0x88a004c0190002)))))) (q (q (q (q (q (w 0xb04075403191fe 0x23e442980b1057e 0x20cc40b883f0e4a 0x162428c855f0522) (w 0x7c416786411146 0x9d401884d10226 0x1e92018c1130426 0x9d401887a10522)) (q (w 0x6ec08980010426 0x40f081190002 0x157c4f7875c8063 0x1d4c32282750bee) (w 0x10426881f116a2 0x1d6437a875f0ea2 0x10600087610eda 0x13445a888a50b11))) (q (q (w 0x132424787a680e3 0x157c3ce88e3097a 0x1c400087a104ea 0x1b9c0ed40eb8836) (w 0x2bf443d8641021b 0x1e4410b8087046e 0x1e7c3cc86fd01d6 0x1c43c9841b00e2)) (q (w 0x85412340718836 0x2c435e825500f2 0x10c47c816510b6 0x1f7c05f82750abe) (w 0x18fc314800110a2 0x3ae5a886430bc2 0x23cc24b836509f5 0xf5441b83db0602)))) (q (q (q (w 0x1af442d83dd073e 0x1f14583808710d6 0x191c2f0869f01d6 0x1eb43ef8b510c86) (w 0x474020807110a2 0x2428a803108a6 0x2600c80010a32 0xc7c06282530ddd)) (q (w 0x275432986b109ce 0x70a018c61d0c4a 0xf4406580fd057e 0x1a7c08988cb0816) (w 0x190c2f086bd0c8e 0x2d0415b404196a2 0x10dc5ba83cc80e3 0x1a0431585510197))) (q (q (w 0x1c43b382c90c3a 0x1d4c1ee87630162 0x1dac53688ff127a 0x43b087510eaa) (w 0x251442440718a32 0x252075c6730ade 0x2562b782b707fa 0xb240ae84710061)) (q (w 0x21c42680951096 0x20bc3dd8003042e 0x44c28c856f109e 0x40758453141a) (w 0x2c457440038ce6 0x25610b80870063 0x44c00087bb108e 0x2c6c006886281d7))))) (q (q (q (q (w 0x36075800102ee 0x3f627183b7056d 0x21c10b89d30d79 0x1a3407e87c30233) (w 0x11d424e4171927a 0x15444a584ff10ae 0x20f415f82531412 0xcc01b80c51026)) (q (w 0x18944ea86b109ce 0x85c04382c90c3a 0x44c3de88551062 0xcc08c87b48067) (w 0xce49e83e702e2 0xcc3e1811910b1 0xe00180eb001a 0x154427f89a70fb5))) (q (q (w 0x8f430e86b11412 0x1f3c3ea87d902ba 0x29b404383dd01fa 0x1f4c3ee87b1127a) (w 0x23fc28c80010006 0xf7408c87a28007 0x1e843c981d9127a 0x1c447f80030f22)) (q (w 0xe00480190002 0x15bc13a8b311559 0xf4430c88c0801b 0xb04315869f086e) (w 0x275c0eb8647057e 0x2074006875316a2 0x47433987630162 0x1d443aa81e103e2)))) (q (q (q (w 0x6400087610ebe 0x2600180090a32 0xcbc42581491091 0x283441782750776) (w 0x1b2c424400d8002 0x343dd80870082 0x20e438e87a10fa6 0x45068673105e)) (q (w 0x23fc04a87ba801b 0x44c00087d3108e 0x2c6c4294033801a 0x104536883080e3) (w 0x1c8441e808700e2 0x1efa020c5190f7a 0x1c608983e5012a 0xf44075c4370c55))) (q (q (w 0x191c3db81498d3e 0xf9c0388b510232 0x44c28c8041127a 0x1e8c04a87908083) (w 0x1f3400681130082 0xc004803311fe 0xf744768bb48007 0xf32004c51914da)) (q (w 0x36058868101d6 0xf943c280eb1179 0xc340068699151a 0x1e0c18a89110f12) (w 0x1e2c536877d0012 0x1dd40008781017e 0x106c14740338a32 0x234c32088a30b12))))))) (q (q (q (q (q (q (w 0x43c0803309a2 0x64001874f0ee2 0xdf41ec85968067 0x3ae33987808083) (w 0x146405e41718002 0x2543b940bd8ade 0x5c43c1881d017a 0x1d3c08980330f1a)) (q (w 0xe00c80030eea 0x6649a88ab114d 0xe3bd802f0005 0x21c4658afd0d35) (w 0x190c08640338836 0x17dc4ad8aa2817b 0x47c320864510f2 0x5340b082bf0582))) (q (q (w 0x50a086c2171626 0xc34006846d0bba 0x2bf40bd400d8162 0x222a0a1c0870836) (w 0x7e44b14171961e 0x1c6c001417783ce 0x64615c87b082f7 0xbc0bd87e511fe)) (q (w 0x2fc00481a482f7 0x1a340c287cc834f 0x2f20d9c11d00f2 0x21ec42c883d1026) (w 0x5c4445801f0162 0x132408640bd823a 0x6cc3ad410d8cd6 0x6ce0fc8b9682e3)))) (q (q (q (w 0x4a0ddc3e50eb5 0xc543468809001a 0x47428c8003040e 0x69c0dd83e70f9a) (w 0x3d2006c1a5127a 0xd3409b842301ca 0x137c489805900ba 0x12072c29f0c5a)) (q (w 0xb7431e8513021a 0x3407288230f9a 0x24f41f281710376 0x69400182cb017e) (w 0x216a006c1a702f6 0xc610b80bd0062 0x50c473843d02ed 0x1f643ea841b0992))) (q (q (w 0x1f443aa87df0fba 0x5ba05ec0310e0a 0x2c4160846d0366 0x1d8c3b5875d0ed2) (w 0x1f43ac86f50ebe 0x284c01880870116 0xc0c01483468063 0x39626f84930952)) (q (w 0x13042f382450b11 0x190443c88a3046a 0x3d62648217023e 0x190c37381fb059d) (w 0x204c4298831006e 0x21ec42d8721107a 0x85c445818513aa 0x1c40f7410d9426))))) (q (q (q (q (w 0xf9411880010eca 0xf9c1f2803100e3 0x24440654031834a 0x2c40dc862b0d16) (w 0x146408680870ec6 0x32e0bd83151426 0x1f7c3eb880d0285 0x69c28c80cb0eaa)) (q (w 0x284c1f3817b0af6 0x340d2893d07ca 0x1f5c01987ce8197 0x284c3aa87df0fba) (w 0x1dac07a87668067 0x1db43ac86f50ebe 0x2f4043808b00fa 0xcc038803101ca))) (q (q (w 0xf9c50983150196 0xa0c006893d07ca 0x5ec0d285190006 0xbc3e6881d034e) (w 0x23fc3da400d8ef6 0xc65108a74805f 0x1494216850915ad 0x13ac10389390842)) (q (w 0x252019c56f0a32 0x1f743b588590226 0xc411886730066 0xbc49881a511d6) (w 0x92a017c00d0006 0x9d41588aad0772 0x24c40c880318ade 0xce0d2871b0fca)))) (q (q (q (w 0x1f345a080950d19 0xa84529858f1426 0x2b5a04ac8eb0ade 0x13c427083070742) (w 0xf941018881145e 0x1f5205ec56f0a32 0xae43aa40cb8572 0x1f5c038893c81cb)) (q (w 0x230400380ec80e3 0x10dc25b83d1050a 0x16642b5847309fe 0x106415e88f71412) (w 0x79c0fc85bb0d3e 0x287c4ea862510f6 0x1c143e887d9046e 0x39404381190f96))) (q (q (w 0x138456b83f30196 0x146425e84f109ea 0x284c02d87e50ade 0x25401880bd00e2) (w 0x69447580330ce6 0x3b6017800d0006 0x1a7c06c841910e9 0x18940f381f90b76)) (q (w 0x1c143e88237143e 0x39404381190f96 0x10b456b84ad0196 0x3b449c8421080a) (w 0x16c05e8a1300e2 0x146433980950fca 0x69401888eb0ade 0xc006802f0066)))))) (q (q (q (q (q (w 0x2a92001c77b1262 0x1412017c1b102b6 0x2d52018c36d0d86 0x98c12c403381ee) (w 0x99c12e40718452 0x2e6204ac2290e1e 0x9448f40bd83d2 0x36615c87f08197)) (q (w 0x25ba069c02701a5 0x2b4455c40e589ae 0x3d60f6810481db 0x1ca07bc3dd1505) (w 0x1af2039c3e706e2 0x45c16741058112 0x44e10c88b8821b 0x2a3a08cc4d10b11))) (q (q (w 0x79447b411f8a96 0x9bc4bf413783ee 0xc7c24341438a9e 0x55c2388a1d12d2) (w 0x26ec311888f0b72 0x156c1f8856082b7 0xc623b803082df 0xe5408289e50bbd)) (q (w 0x1b6403f8144820b 0x137448b88890c6e 0x1fe01d89690c06 0x2a320a2c3cf0629) (w 0x18040c440fd81fa 0x21c35e417185ea 0xbc44cd896882ef 0x2d4294417b88e2)))) (q (q (q (w 0x18bc3048255030e 0x6260b684a10d6e 0x29120c8c30d071d 0x62a05cc26f0172) (w 0x18240c5c03903ee 0x12840aa86b70b5a 0x5b418680b50166 0x224c29a89c682ab)) (q (w 0x60409c41a59626 0x6f41ab848a8273 0xd345df418189b2 0x6c62a48a6c834f) (w 0x4620d9c3e904e1 0x24240de41198836 0x6e60a781ed0476 0x15c18685ff0271))) (q (q (w 0x290c00580691182 0x31c062804d039a 0x16f412a89f30472 0x19fc31486810c4e) (w 0x2c404782170cea 0x4e605583108017 0x25ca0e1c07d1755 0x3920ebc9171146)) (q (w 0x396451891702a6 0x165a0ecc4131245 0x42c06241db8aa6 0x7b40a8410b815a) (w 0x786268880a82a3 0x7962b384090b01 0x16b20f3c277113d 0x7c643b81ef940e))))) (q (q (q (q (w 0x10242f480110c95 0x173c55480af082e 0xaf415d89350572 0x190c37380c91562) (w 0x189443d863109ce 0x1f404585690c3a 0x4610c811d13aa 0x3b203ec03b176d)) (q (w 0x154c269402f805e 0x15d414b858e815f 0x7de2688aa681db 0x4320fcc1670ccd) (w 0x104c49a41fb83ea 0x41e08388ca8407 0x228c0e18b2b12b9 0x2952103c56910f2))) (q (q (w 0x22a44e04213855a 0x1bac35689728447 0x57426689b28457 0x1c1a122c9171172) (w 0x1c2411682610a9e 0x17402c8029004e 0x95a116c70700be 0xa4013824784d2)) (q (w 0x9bc12b424b8e0e 0x93e3838029004e 0x1caa129cb570e0d 0x2ee4398879b1166) (w 0x6c43c8207005e 0xbe2b487110e32 0x4401d81b10e2d 0x267c59681f503e2)))) (q (q (q (w 0x27740178641159e 0x20ec38887190036 0x16402f805d0002 0xbe15e82bb1056) (w 0x1924313899f03dd 0xaec15e802f0dda 0x8b438887190036 0x458d883a805f)) (q (w 0x7be02c805f00ba 0x1c0c3a0802f0e4e 0x1c1c1298267001a 0x20ac12787410e6a) (w 0x81e247872a805f 0xbe017824b0e19 0x2b3a125c35d0f35 0x1c5c0fa80411496))) (q (q (w 0x15bc07e80730e62 0x1d04000883b0df6 0x10602c805f00ba 0x162c210842d0699) (w 0x165c39884eb0a12 0xb3c5b881f50f36 0x1cac5dc887b0c86 0x7bc3ad811d0082)) (q (w 0x1d0437d80011076 0x1c0c458826f04da 0x17c02e8059012a 0x15bc3f8822d0e0e) (w 0xa4123802f1056 0x1bda017c707004e 0xabc37b40418252 0x1c1c2a7802e80e7)))))))) (q (q (q (q (q (q (q (w 0x3f62cc882a805f 0x171a0f7c2ab0f35 0x8440c9408b8116 0x8b601480250327) (w 0x5a2123c03b12d1 0x142c2534169881a 0x94e10b89fe849f 0x95e015802707a5)) (q (w 0x1a2457781930df5 0x1c5c000870d049e 0xfb41f5871f0e82 0xbc014802507ca) (w 0x64e54682570e46 0xc379827f0329 0x940bf822d0fe2 0x55c32941958052))) (q (q (w 0x20ea116c02f0e06 0x2bbc00087230012 0x2bbc391424f8e82 0x93401587411586) (w 0x113c3154259805e 0x1fc42a4805d07c6 0x164546824f005e 0x64c1a1805f00ba)) (q (w 0x65448886890df6 0x1fc4015802f049a 0xfbc0008740849f 0xe242ce825d8e3e) (w 0x1fc4127871714da 0x70439a424f8a92 0x1cac08281ad0dee 0x82c17f87230dfe)))) (q (q (q (w 0x14ac19983e103ba 0xe242ce87410e3e 0x1524012890314da 0xac488868902da) (w 0x4160ca86fb005e 0x54c15380510f35 0x2a6403f86f70e06 0xbc38c801b133a)) (q (w 0x1c8c004871f040e 0x2444344874115de 0x1bec017802b049a 0x93c0828717032a) (w 0x93c46281930eb6 0x1cb2028c7390a92 0xa455f407f957e 0x65439c41058056))) (q (q (w 0x2bbc476872c8327 0x65601782570e46 0xf5c0d6c5410b2d 0x1a242288aef0e46) (w 0x17c015802711da 0x15240288345005e 0x15ec0ed41c18e72 0x82e152879a840f)) (q (w 0x116457a84d10e06 0x150c2b184370826 0x28240ed859b0e6a 0xdf422882070fca) (w 0xf743ad871f02f2 0x93402f802b148e 0x5fc0288731068a 0x7060e0802f0e72))))) (q (q (q (q (w 0x1c8c5778b870e59 0x5fc017824d0382 0x11440d641c18636 0x9c1f0890b07ae) (w 0x152402f802b0052 0x299445a8702835b 0x6b439185490eb6 0x1ce401781c10e2e)) (q (w 0x77a0d6c34500a2 0x28c419c870305da 0x940d683eb070e 0x6b60e087170e72) (w 0x28bc0edc44f0b35 0x29bc1f388dd08a2 0xac01381ad1076 0xd0c02f805d00b2))) (q (q (w 0x1ce42a48051068a 0x1caa0d6c1c10e2e 0x70438b81ad120e 0x11441f181da835b) (w 0x17c02e88e90aba 0x9f42a483450686 0x7060138025124e 0x34c51881290149)) (q (w 0x2624012802701aa 0x704379412984fa 0x6b60288739035a 0x196c363830b0e59) (w 0x1c0c116892508e2 0xa438887190036 0xdf43f8851903ea 0x15ec40e41db85e2)))) (q (q (q (w 0x1fc40efc82b005e 0x14642cf882a840f 0x1144103805d089e 0xac1f183ed02f2) (w 0xd0c017824d00be 0x20aa103c17f068a 0x98628c822d8b2e 0x77c02f834508a2)) (q (w 0x14602881ad0fe2 0xbc126802b02f1 0x892028c05102fe 0x17dc34e87090af6) (w 0x3242f185e10572 0x17402c837d023a 0x2c428c882b00be 0x4ac05241ad805e))) (q (q (w 0x9fc4bb80d501a6 0x9c000882b0de6 0x1c32052c71f004a 0x266206ac0a513a2) (w 0x13340af814b06f2 0x1cac37f8ac105e2 0x2c0c1dd818f0d12 0x9438887190036)) (q (w 0xbc05887170052 0xa420a5c0010e1a 0x9ec065415f84f6 0x144136c6fb044b) (w 0x9761f3825c84eb 0x32a141c0031055 0xa0c37980cb84fe 0x1bec13a82858fe2)))))) (q (q (q (q (q (w 0x29340fd405180a2 0x93c398837d03ea 0x1bdc4d287f11056 0xdfc19c80990e2e) (w 0x12f401283e90786 0x1441af836306ca 0x26606586fb0eb6 0x22ec39584f30f35)) (q (w 0xbc38181db042e 0x7d429186d10c4e 0x1cc402884bd06fa 0x76e3f8882b049e) (w 0x76c13b809701a5 0x81c0fa88d70dee 0x14425e824f0e62 0x25e3f8882b0de6))) (q (q (w 0xac01283ef0661 0x34e028835f06c6 0x1c5c04b81290e71 0x1bec04c871f01a6) (w 0x4a6379875b0196 0xbc40a986db075d 0x1cd439586ff0826 0x12f427484e509da)) (q (w 0x25f41d741db80a2 0x81e1788413129e 0xe540ed81c10e71 0x25c09483e30e46) (w 0x26438f80d30e2e 0x1d6c37980cb0df6 0x2bbc0bc872c812f 0xbc126802b02fe)))) (q (q (q (w 0x5b430487568133 0x7b40f086890da2 0x1c0c02186fb02f2 0x1cd437f841313be) (w 0xac01484ef09e6 0x2fc028802f049a 0x1d6c1be80970636 0x240404787028087)) (q (w 0x13dc37d852f031e 0x942be865d040e 0x438684bd0052 0x32e39582f10a2a) (w 0x1bdc1578b010e71 0x1c34395837d11c2 0x10c06587350002 0x10e028875b012e))) (q (q (w 0x1bdc13980791395 0x104c4ce87031492 0x1cac37f81531532 0x139427686fb0e6a) (w 0x10c398819309d2 0x14425e80010e1a 0x1fa021c0970eb6 0xa40c986fb04b2)) (q (w 0x20ec04b80bf0056 0x16402f805d0086 0x1a24577826c8053 0x1c8c03fc02f020a) (w 0x1441b2836301ee 0x17c02e80431076 0x6b2065c09700b2 0x1fc414181f50076))))) (q (q (q (q (w 0x4a6398807f01a7 0xa439880cb01a5 0x10c41d80f70e46 0xd9402f805d00b2) (w 0x25c3ad805106c6 0xa419987168053 0xd7c1b1802b004a 0xfac198402980a2)) (q (w 0xd7c1b1802b004a 0x2752021c02900a2 0x9cc0448703042e 0x153446e855d0e3e) (w 0xac01d819506e6 0x11a40218717005e 0x9c01289270e82 0x11bc09786f70212))) (q (q (w 0xa4028835f06ca 0x35204bc05d0686 0xa404b86fb02be 0x32e556882a812f) (w 0x28ac39a84ef0e55 0x1bdc1298093083e 0x1bcc4bb812b0e06 0x1440178001072a)) (q (w 0x95c39180430e2e 0x2962069c0291056 0x3341c987410162 0xd941e183bd00f2) (w 0xbc084805106c6 0x29406986fa819b 0x10dc06580cd0e3e 0x95c23784690e46)))) (q (q (q (w 0xd9404b87f11056 0x146014805106be 0x9ec04bc0990df5 0x2b9438f80010e1a) (w 0xf941ef87410e46 0x1c5c014805107da 0x23a434440298086 0x14628586888087)) (q (w 0x1a2204cc49908a1 0x144434440a58a96 0x33618986888197 0x1a22069c8ed0d11) (w 0x29bc34440d592e2 0x47e08f868881ef 0x1a22095c49903a9 0x64c3984105820a))) (q (q (w 0x13fc0aa818882bf 0x6c15c82bf0b2e 0x146441587110e32 0x77c0178217061a) (w 0x2cfc36f866a82ab 0x57c0a587b50016 0xe5401787190036 0xfac40483df0d1a)) (q (w 0x17c02e83e51076 0x2a341f6874100b2 0x1a344048741012e 0x2a341ef83eb07da) (w 0x140a78904812f 0x2c22b89c50472 0x299410b808f0cd6 0xe5457282730f6a))))))) (q (q (q (q (q (q (w 0xbc3bd87190036 0x43f880970eb6 0x16402f805d1076 0x52c5a9868c8297) (w 0x2a64060880882bf 0x9cc3da815f0cd6 0x1fc43bd802b004a 0x17c02e883b0002)) (q (w 0x3060a5868d00b2 0x2fc04b8a0d02dd 0x3060a5868d0182 0x6c49286b31701) (w 0x1d6c01787110e32 0x5540c8414b812e 0xbc10b810502da 0xcac15f803082ab))) (q (q (w 0x1acc32d849f0942 0x5b404b875b0036 0x12443cd4031805e 0x2d401888791176) (w 0xc340a581910cd6 0x554411801302da 0xc6c18285590d1a 0x1fc43bd80290056)) (q (w 0xbc10b827d1056 0x1d0457282770f6a 0x17c02e883b0182 0x262c404402980b2) (w 0x3043a085190052 0x1d041f480d08053 0x42408b811d0dee 0x25c3ad8025004e)))) (q (q (q (w 0x234450b868c804b 0x41c20b83d1086e 0x1d6c01587110036 0xb3c323869f012e) (w 0x5b4281818b004a 0x83429184af020a 0x190c32286050bee 0xbc0fa8025059e)) (q (w 0x1d6c1be877b0052 0xf745b9401b812e 0x1b3a013c02b004e 0x165c27f820d0292) (w 0x9441585190b56 0x1d6c014877b005e 0x1fc3a04025812e 0x9c346882b1312))) (q (q (w 0x9601287f10052 0x1d02018c2731161 0x1fc441589890252 0x145401280050036) (w 0x9c34680970eb6 0xfa4546401b8052 0x4c5778741004b 0x1dec017802b1056)) (q (w 0x208c01480270d1a 0x189c538401b8036 0xa40d8882a804f 0xa1200dc01b1012) (w 0x6c112801b02fe 0x14c429b89b48037 0x22a4373895e8053 0xa411d862510f6))))) (q (q (q (q (w 0xf02015c41f0126 0x6c03c808716c6 0x4744d4879a805f 0x20243ad8b4f0076) (w 0xf041f383e5013e 0xc38f802f034e 0x8bc41687f10002 0xd1c1a487b514ae)) (q (w 0x2fc2be82eb0682 0x155407c40598036 0x17e15c8a2680bb 0x25843f8805d0e1e) (w 0x6c3f2856f00b2 0x8fc120853c80b3 0x2b7202ec0a30142 0xbac03fc42707ca))) (q (q (w 0x8fc14840978036 0x17602e8097013e 0xbac03f805f013d 0x1d043f880010e3e) (w 0x1fc04f40978036 0x438f80971356 0x1d04175805d0fe2 0x6c09d405d8036)) (q (w 0x17602e882b09fa 0x22c2b3814d02c5 0x25342c28589046a 0x1fe30d81c30872) (w 0x23204bcb5f0fc9 0x2d7c06287cd0176 0x6457e87e50bbe 0x1014213875b023a)))) (q (q (q (w 0xefc0d38079013e 0xb9c1a3834905d2 0x8c405f82eb0682 0x20ac000871f0a32) (w 0x26842bc40198036 0x7c40088a22811b 0x117446581e30162 0x2b3c59680330192)) (q (w 0x19042ef869b133e 0x234043803b023a 0x1fc0da85888023 0xb9c00888791146) (w 0x3431e851305ba 0xf9c404857d1056 0xf943ad83dd0d1a 0x6c000871f0032))) (q (q (w 0x1f3410c80968023 0xf0403c818513aa 0x47401d8011080a 0xf743ad88090d1a) (w 0x3400c83e507ce 0x438f82eb1056 0x2022008c01b0afa 0xf9c03c85bd0af2)) (q (w 0x27740d383c10dda 0xa4437b875b086a 0x254133809d09fa 0x15f41a083470692) (w 0x438f80110f6a 0x6600d882b0a32 0x172019c3dd0175 0xefc44a84350572)))))) (q (q (q (q (q (w 0xd04173834715ba 0x1c7c00887b50afa 0x1f3417580bf0002 0x2bbc5a540118036) (w 0x5fc00883e71012 0x1a342be882b001a 0x438f85190066 0x1f3417482eb017e)) (q (w 0x20ac00680190036 0x17c4d5400d8afa 0xbac006800514ae 0x612008c01b1056) (w 0x2c34148868d1426 0x93456b82810066 0xd041a3834905d2 0x146405f82cb05d6))) (q (q (w 0x20ac001817f0ade 0x1400887b5005e 0x6c00680010e3e 0x12541068aae8033) (w 0x178c0a7866b0bee 0x29fc03e84ff0466 0xf9c40485970076 0x10bc08e809f077e)) (q (w 0x1f9402c84251682 0xbc00c87cd16be 0x15bc00180110f6a 0xbac173882b0a32) (w 0x1c7c0068005017e 0xefa001c01b0002 0x6c031400d87ce 0x6600d83748023)))) (q (q (q (w 0xb9a017c01b05d5 0x6c49740338036 0x17600d820e80b3 0x13a02fc01b0261) (w 0x6c489404f8036 0x6e00d80ae80c7 0xb5c16a812500b1 0x2ca401a85b080fb)) (q (w 0x1ac42dc8657038a 0x2b430e8623061e 0x24ac50e89fd0162 0x11c410b808f0306) (w 0x1ac597407f82da 0x3ec4b58b29038e 0x1ae0b6821704aa 0x74c08080750021))) (q (q (w 0x2ac063407585ae 0x25613d8042811b 0x1aa04bc3ef01a5 0x9dc04d406b85f2) (w 0x2762da823a8137 0x22c2050c519116d 0x11c400940a384fe 0x135c0ae81a48157)) (q (w 0x2764e4809c815b 0x194a057c0cd1695 0x2ee238815705e2 0x11c405d806b0ca5) (w 0x16e430e862902ae 0x692035ca710c46 0x30626480bb82ae 0x1f204fc0e7013d))))) (q (q (q (q (w 0x7e419f407d8526 0x33600187f08193 0xfac3ad40d18e82 0x4064bd875a81f3) (w 0x1d6a082cb1b0eb5 0xf7c3ad4107825e 0x4761f6875a8213 0x1d6a092c42b0eb5)) (q (w 0x10a43ad4129884e 0x4c6223875a825f 0x1d6a09dc4450eb5 0x11943ad41498892) (w 0x5561c5875a8297 0x1d6a0afc4670eb5 0x49c3ad41338266 0x4d609a875a824f))) (q (q (w 0x1d6a0b1c46f0eb5 0x114c219416f88d6 0x196266806482f3 0x8aa0c1c5691469) (w 0x9dc2ad41858992 0x62e31e83aa8313 0x15720c7c11d0ac1 0x3e42b041918212)) (q (w 0x53c3038b328327 0xb440b1419583da 0x6b631e88c0834f 0x16b20dac63d1295) (w 0x18f410f41c18c7a 0x71631e85b68387 0x173a02bc63d00ad 0x18f432541d38c7a)))) (q (q (q (w 0x76e31e85a283ab 0x1ad20efc63d0669 0x18f447b41e18c7a 0x48631e812083e3) (w 0xb1a0fcc63d1451 0x18f455a42078c7a 0x87e31e88da841f 0x17f2112c63d05dd)) (q (w 0x18f45b6422b8c7a 0x8c631e8aec845f 0x4da119c63d1105 0x18f400541378c7a) (w 0x72631e81c88017 0x1aa03fc63d00fd 0x18f4064406b8c7a 0x25c06a813e8193))) (q (q (w 0x1a60348120812f 0x115c12488cf0586 0x35610c8237058a 0xc52090c0870329) (w 0x22b209fc0f90212 0x4fc5a541958ad2 0x49c09a8010827f 0x13e41a58178826b)) (q (w 0x36c06e82328473 0x37602e82da81b7 0x8fe0c3860105e9 0x8f2120c2771161) (w 0x162200ac017002a 0x9f44ca401789ae 0x61411189b68493 0x104c04781570992))))))))) (q (q (q (q (q (q (q (q (w 0x93e2da8a708447 0x31a129c5070a39 0x2762034c0c500d2 0x1e6a062c03903e6) (w 0x2cc1e440c78356 0x12e42c640b3873a 0x7ce10c892c8357 0x9562aa811d1521)) (q (w 0x95e34683e304d5 0x1c2c1fa81d51589 0x130c26a80c884b3 0x99e07c80d28193) (w 0x9c2135c0a51189 0x115455b426d823a 0x165427f86590936 0x9c65348b39086e))) (q (q (w 0x3b459e83650471 0xa1c0f2822481db 0x228c32681470daa 0x8e62648879122e) (w 0x51c17d85350115 0x245c11c84850916 0x544cb408b8c9a 0x2b5454f821b043a)) (q (w 0x13240454015846a 0x1d603a82d48117 0x122a10ec10f0465 0xe5c119423982ba) (w 0xab43f642758732 0x21c2a242778526 0xa0e5a0858e8503 0x1e6a142c1bb0ab9)))) (q (q (q (w 0x80416a428f855a 0x17e13c82d700be 0x80620d811711cd 0x5ba13cca750f35) (w 0xa4c3cd4291880a 0x7740f682d90527 0x11c418682708533 0x2ce2138c39505e2)) (q (w 0xc3434086b1147a 0x1ac451f84a08537 0x10c1378096853b 0x49437b409794f2) (w 0x21c57c4125800a 0x4fc069417782ee 0xa86031866a827f 0x44a0d5c5710355))) (q (q (w 0x202a032c0651122 0x7b453942a5899a 0x15e02b81fc8557 0x21a20fec5531055) (w 0x4c441542af80c6 0xb84172849e8263 0x6fe0df879a8563 0x230c26184d504e9)) (q (w 0x5842b48219121a 0x19e43738675029a 0x58614e861c829b 0x153c4c782491069) (w 0x21bc4f8802a8493 0x1f9403e879b01da 0x92433f8627128e 0x9f404983a501ce))))) (q (q (q (q (w 0x1e2c0ab847d04da 0xae15788011262 0x15a40a684811219 0xab403e886f0fca) (w 0x17c11d815d0f36 0x19fc31389bb0f16 0x9f404988210e5e 0x17e0318869042e)) (q (w 0x9f44c788fd0ac1 0x18e031886904da 0x18c33c86e700bd 0xae400802b0fba) (w 0x24ec32981d90191 0x104c10b83590d56 0x7aa02fc47105e2 0xa7c3cd4063806a))) (q (q (w 0x3b6104879a8193 0x1e6a0a6c4f50f35 0xad43cd41d9840a 0x6be0d784f883d7) (w 0x1e6a0ffc1ff0f35 0x1b743cd405980b2 0x13e027879a840b 0x1e6a104c8df0f35)) (q (w 0x1f43cd42138426 0x8ee28b879a80fb 0x84a124c2770f35 0xa6c5c442138ae2) (w 0x9d61ca847105e2 0x27cc17a82510e79 0x1a0435889b91186 0xbc423883af0cea)))) (q (q (q (w 0x1d02128c30d072a 0x7d405b42778006 0x14640f38276816f 0x79e41580310fe2) (w 0x43a085190311 0x6263f881e70e3e 0x14fc10541e7916a 0xec20c4c18903ce)) (q (w 0x1ed2041c3990106 0x55c03f40318062 0x1fe0478a1d0046 0x166a0f3ca0d0ef9) (w 0x14450680d3028a 0x1c7c0f3807f0026 0x1dea028c24d0012 0x2438f80511532))) (q (q (w 0x9cc3da866b049a 0x14659187411162 0x5162a488b70ef5 0x79e4c788c916fd) (w 0xb6a0bec17d032d 0x6c416817d00de 0x9ec46a804315b6 0x1cf200dc5490422)) (q (w 0x20b43ba8a991566 0x1c7c00d847d00a2 0x11f4028406f91f2 0x2a6439e40518036) (w 0x2438f80510eea 0x6c037826904fa 0x180c43c8a708013 0x20140ab801b848e)))))) (q (q (q (q (q (w 0x51418d83150026 0x44c02b40518012 0x71c01c8627040e 0x8fc0b880b50d6e) (w 0x7c02887471702 0x9f4402816d0bea 0x4c0ab82cb0a2a 0xc6c0048315028a)) (q (w 0x2e0401386b68073 0xb40678762804f 0x262438f817b0126 0x1e42fa80a702ae) (w 0x4c01c802702b6 0x240a2831b062a 0xb400d8746805b 0x5140098157004e))) (q (q (w 0x245418d8009062a 0xc9422a8b768013 0xca41ca8b39023a 0x1a9434082f1061a) (w 0x6e49486ad0cbe 0x202401880090541 0x1d0453d868c8013 0x9cc3da8a8d01f2)) (q (w 0x6c438f89031162 0x2450689150012 0x9e0ab801a8013 0xb60b68161137d) (w 0x9dc018c11d1519 0x14600480398fe2 0x1fc202bc00901a1 0x1be49e800904ba)))) (q (q (q (w 0x1e63a6800110a1 0x29e0098b0501a5 0x2d63bc816d0f95 0x15c2a489a30e3d) (w 0x4760518056819f 0x15c2a48a790ef5 0x7a40a789fa828b 0x2c9c0b682171176)) (q (w 0x1fc402b8097028a 0x9bc3e680090a92 0x25e2a480570ab6 0x3620a2c55910b5) (w 0x2af43ba40098012 0x1f5206cc0570286 0x2ee406c878304ae 0x80c37686270012))) (q (q (w 0x33c02b8051028a 0x1b4a004c0970cd6 0x56e10c85690826 0x10c01380a30f19) (w 0x56c41b805704de 0x19ac1e283150156 0x33c0048395012e 0x1e32013c06f00a2)) (q (w 0x15c05f806b023a 0x56c01387df0e66 0x1bc1e283150156 0x241ca80970cd6) (w 0xc540098051019e 0x260378009078a 0x9e41b82710f19 0x273425e804f0eb9))))) (q (q (q (q (w 0x1ac05d87cf015a 0x104c13a87150efa 0x15c05f8549004e 0x1f942bd80970cd6) (w 0x4c06780510012 0x47403783c5062a 0x1c84409805e8027 0x10c55e88310faa)) (q (w 0x33c037827f04ae 0x4c0a280970cd6 0x9e28a805100ae 0x13e3c188130315) (w 0x17e02f818b0ee9 0x11c448c8ab3009d 0x27d435980270086 0x104c04b866b05e2))) (q (q (w 0x14402b8013028a 0x246402f4043819e 0xbc44fa86b308e2 0x2d4158404f8826) (w 0xbc44fa86b3009e 0x10c13780a70826 0x4c0a280970cd6 0x33c028851500ae)) (q (w 0x1ac0694043804e 0x20c43be80b90f9e 0x9c021871511fa 0x1bc00487e50026) (w 0x19ac0678057017e 0x29c02b4009812e 0x9e03788088027 0x55c03580230059)))) (q (q (q (w 0x1d540a187628047 0x1f9429b825f0546 0x189c5dc82351786 0xbc413889290d5e) (w 0x15240ab8023004e 0x33c02b80bf00a2 0x15bc04b866b0026 0x8242fc40238012)) (q (w 0x6c202841502ba 0x364137878304ea 0x15bc02b85490eea 0x1df404b866b0026) (w 0x2408e806f0046 0x1d3a00dc0cf00a2 0x57412581eb03ce 0x1df4178801b0ca6))) (q (q (w 0x47400984710046 0x25c33580090ade 0x26067806f00a2 0x15c00482410f69) (w 0x2a6c24440099056 0x4e26a82f7083a 0x35200dc14f15f5 0x2f045734023811e)) (q (w 0x19fc33d8627111e 0x2b9a013c15d09ae 0x2cfc29b853316ce 0xbc4047815d004e) (w 0x1ec046402789ae 0x10e0ab808a805b 0x1ae2027c8790489 0x16416c40518ad6))))))) (q (q (q (q (q (q (w 0x17e5dc87e480af 0x1bda035c27315c9 0x53c024406f820e 0x45c50c404983da) (w 0x107c049809c80f7 0x23613481928117 0x1bda04bc1290ded 0x2441140a383de)) (q (w 0x1f613e807c814f 0x1e1a055c2191639 0x2d6411878d15b2 0x2e63e28a8b0f19) (w 0x278205dc27d05ad 0xa604783950052 0x1212067c0090e95 0x1eea06ac473098a))) (q (q (w 0x37206cc089010e 0x298c49540dd84f6 0x1f7c047814f1416 0x21443c6885b0e9a) (w 0x1e603c8802820f 0x47610781e303e1 0x4360f483230219 0x169c0d082270235)) (q (w 0x2cca08dc1c103e2 0x31c1454129810e 0x5cc35386c68287 0x32437b4145899a) (w 0x844e787048193 0x454078401f803e 0x1d412d414f8112 0x1c6131822900e2)))) (q (q (q (w 0x3bc078804701b5 0x254c55d811c80eb 0x476216823a81e3 0x20aa0adc0091041) (w 0xb04078413b8276 0x2439740f18c36 0x5b6004883482c3 0x5c614281bb034d)) (q (w 0x20aa0b9c27f031d 0xa3c141417b84aa 0x1fe54c807e82fb 0x60a0a7c415029d) (w 0x401141838432 0x8e51280688003 0x10a034c5f104b1 0x155441540438446))) (q (q (w 0x63e2bb882a8317 0x20aa065c0cb1055 0x52441541978a1e 0x69e2cd882a8293) (w 0x1bda079c0f30ded 0xa9c37b40e381c6 0x71e14a86f68363 0x1bda096c12d0ded)) (q (w 0x7ac37b41238246 0x39e073817883c7 0x8a0bcc5190321 0x8aa026c1b5009a) (w 0x29f424281df0272 0x1a04454888f02d2 0x55c30e86250c46 0x8b209cca99011e))))) (q (q (q (q (w 0xdf40fb4169969a 0x55c12741918836 0x55c4a886d4836b 0x24c49f898c83cf) (w 0x29411641eb82ba 0x7c60ae89f683df 0x2e1ca800b15ed 0x189c101c6a9153d)) (q (w 0x80a103c6ed0dce 0x4c407e420390f6 0x324071828c8413 0x50e5a6814281c7) (w 0x4d2071cb4d01c5 0x7fe16a82d703fe 0xb5c091805905a9 0x1c60c580708417))) (q (q (w 0x4d2107c4a50955 0x175c13c42118196 0xae411687e509fe 0x7d42d586230bee) (w 0xb640a480588447 0x2ea113c51901fa 0x6fa020c0a30082 0x44063828901e6)) (q (w 0x82a05dc12d0246 0xa2a063c0a304d2 0x71c16b40f3838e 0x9ec142412380de) (w 0x62c450412d8a32 0x8b41088226837f 0x84628c8b4d0526 0x64a114c26902f1)))) (q (q (q (w 0x3043bd422b84f6 0x8ee0bd87dc846b 0x6340c3816b045d 0x147427f820e830f) (w 0x58c0b783770262 0x49653e80a5024a 0x4920b1c17b0fbd 0x3040674125899a)) (q (w 0x1b412940038006 0x170435f803d00aa 0x83e0ab8bc280ab 0x1ed203bc08100ed) (w 0x5ec3ba40038006 0x9065a680fc847f 0x32407181430021 0x38e0fe82088193))) (q (q (w 0x3f20a1c4370165 0x1643728149014a 0x7f65a682d90532 0x1d1a104c0410071) (w 0x3e4506816f0286 0x1a043a1805103c2 0x103417882f9074e 0x79c30e8ba5080a)) (q (w 0x15a44ae820713ee 0x1d1426481fd0fca 0x1d243a686f1019e 0x1ed410b82090e76) (w 0xe4051806f0cd6 0x104063873c80a3 0x14601c818900a2 0x20a1cb4d044d)))))) (q (q (q (q (q (w 0x1e02000c08f0282 0x774000882f1616 0x506335824305b2 0xa1c01180a90465) (w 0xb0c1628159028e 0x1074273888f02ae 0x1e0c4098721081a 0x40ca86250c46)) (q (w 0x6264808f140a 0xb6402c814902dd 0x3e40da840500b3 0xb2c0a080010f02) (w 0x1bc05181430fca 0x19ac26487b50072 0x1014084816e8003 0x6d2054c08f032a))) (q (q (w 0x2a43c081090522 0x132400081310cd6 0x50c3f287b50cd6 0x208c01c806f0146) (w 0xb1416180228003 0x189442d84e70162 0x23c41b89bb141a 0x43c6885116b6)) (q (w 0x1ed40a187e50012 0x28c03782cb0cd6 0x60c480510072 0x8e0638b110ee9) (w 0x1f52054c0c70fa5 0xbe450681098272 0x25742c3841d03ce 0x13240ab87e500b6)))) (q (q (q (w 0x1dd438287cb0286 0x1bc00480c70fba 0x1ed4011808f0146 0xe402880010152) (w 0x31c3ef40238cd6 0x1440c4802280a3 0x162000c0390002 0x1bc05180970376)) (q (w 0x79a000c0010072 0x1cec3a2874305e2 0x1ed401c826d042e 0xe2011c66b09ae) (w 0x261c02a40519206 0xbe4364888f03be 0x80c311840d1542 0x6d40f68a4103ce))) (q (q (w 0x1cfc06787451242 0x8c18d80510e76 0x85c335815d09ae 0x19441b40238f6a) (w 0x9f409189030fca 0x8c428874110de 0x1ed400080390cd6 0x2a1c0dc40238012)) (q (w 0xbe43be81db00c6 0x16e40478027081a 0x7c41a980d50472 0x22e4311888f09ae) (w 0x2984417405182ba 0x16e441180510f02 0x22e4311888f1036 0x14633584d702ba))))) (q (q (q (q (w 0x51c031816b0099 0x135c0ae80f502a2 0x223c2dc862509ce 0x23c10b88b90c46) (w 0x35407f8068809b 0x13442c83950442 0x22a4004815d141a 0x22e4311888f0c4a)) (q (w 0x34a026c08f042e 0xe4165804d016a 0x188c447881b0012 0x135c0ae82171172) (w 0x1c7c07c866b0002 0x2410b800100a2 0x492026c7b50046 0x188c0b2888f0bee))) (q (q (w 0x20dc4dd89fd01f2 0x21bc5ad808f03da 0x8c026878d10a2 0x57401c806f0012) (w 0x1ed410b866b0002 0x1bc13982d68047 0x8e01c80230362 0x1f9410a8b4d01e5)) (q (w 0xf4178806503ce 0x66c02585c90b86 0x6f40db8067000e 0x80c4498ba50c26) (w 0x135c0ae82071542 0x8ec067400783da 0x58c3a0404d8012 0x1d140bd87d280ab)))) (q (q (q (w 0x1c11f873a80b3 0x19ac026805500b2 0x1ed401180010072 0x5744d98050800f) (w 0x422026c66b09ae 0x1c143ee8a0d02b2 0x13407c856104d2 0x223c373881b0026)) (q (w 0x135c4b2862310f6 0x4e004866b02ba 0x1f7c026c08d106d 0xe43358a990026) (w 0x1ed400380230002 0x64c3be40138e3e 0x1e043ba802704d2 0x19ac00380130f1a))) (q (q (w 0x1ed401180010072 0x6c403887cc8003 0x41401c80230002 0x55c56c813e8003) (w 0x19ac5388623111e 0x213a003c7b5049a 0x1c06780138056 0x1ed400480390596)) (q (w 0x4dc01a8aa0800f 0x75416182c503a6 0xd4c108840f0fca 0x2b644fb8483050e) (w 0x188c44781570992 0x29c430e8629003e 0x19ac0038823049a 0x1e3da80090072)))))))) (q (q (q (q (q (q (w 0x1e0c3f281310481 0x9b439d8029032a 0x1e04350841f0126 0x14640048039000e) (w 0x132404540078f6a 0xac067402382ae 0xb2c02c80278046 0xb411240298012)) (q (w 0x64c38e882f0076 0x103c1148269108e 0x27dc14381470fa6 0x55c26480231612) (w 0x107c4fc88588057 0xac3ee884f0452 0x188c27388a9111e 0xa406c823d0c4a))) (q (q (w 0xa63da800902ae 0x161c1368aeb0e91 0x1e0c14987e50ad2 0x24c114826903fe) (w 0x1e043ba86a1083e 0xe433580070052 0x216a003c7b50012 0x19ac41b8b231742)) (q (w 0xe43a689030072 0x70a014c0010126 0x1f94506885b072a 0x1fc54c8211106e) (w 0xe433589bb0052 0x404987330f1a 0x22a44c1804c8053 0x216c12489470c4a)))) (q (q (q (w 0x1f7c114826903fe 0x21440ab80930052 0xe433580070f1a 0x208a003c7b50002) (w 0x1c7c004866b0046 0xa404587808053 0x1c33584d702ba 0x20da000c0010f6a)) (q (w 0xc43a08b5b0202 0x14643da80010f1a 0x41401c8519116a 0x63c0cb822c8003) (w 0x4cc06e4007814a 0x57c2b040298e8e 0xae0a4827b01ba 0x14cc0fc8167090d))) (q (q (w 0xf241e68037063e 0xb605889e90166 0xae01c802b0001 0x1d143a1841f04a1) (w 0x107c57940298052 0x1c7a01ac8471062 0x1bc014803515d6 0x4ac04c82db00c2)) (q (w 0x158c0c7809502e6 0x146400481a701fa 0x29c264822b025a 0x4015827b02f2) (w 0x62000c66b0072 0xa616b82d5024e 0x6ba000c0010009 0x6ac015cb3d15fe))))) (q (q (q (q (w 0xde25c81ae806b 0xee0a4814b00ad 0xec026c51901f9 0xe42d5828f0b1e) (w 0x12e456b403b8002 0xdc43f40518b1a 0x163c097803500a2 0x7cc41140358012)) (q (w 0xb44174051810e 0x12f4121881b0442 0x4bc0aa858b02e2 0x1c0658ad70022) (w 0x38c004805104ce 0x8b409d8149086e 0x1a040ae80870b56 0x188c447862509ce))) (q (q (w 0x44c30e86290dc6 0x16c33580730fca 0x415487b5052e 0x4843e740118072) (w 0x443ba87dd0202 0xd415480730f6a 0xc43a08009045a 0xec00080390b56)) (q (w 0xda008c5190276 0x44026402d95fe 0x1632008c0010b56 0x9a4008402d805a) (w 0xc601c827b0072 0xa40d3814b0b1d 0x7ba014c5ab05ae 0xc42ad40358196)))) (q (q (q (w 0x132008c0110316 0x16ac16d805d0292 0xe400080310022 0xd405587b48023) (w 0xa5c3f28011026a 0x208c01482a9051e 0x42d580090062 0x12000c66b0072)) (q (w 0x46053866b046a 0x190c3738ab101e1 0x1ed2014ca7110f6 0x8bc0de40118022) (w 0x3d40c68617039a 0x180c376811106f6 0x5c05b820103ee 0x54c266841301ca))) (q (q (w 0x1e45478836802f 0x208c05e889b002e 0x2428c877b0312 0x400887f10e3e) (w 0x243ee40118cd6 0x3040ad81610052 0xc7411240178f6a 0x5c0df80028053)) (q (w 0x1fc400880010cd6 0x190448b8a368007 0x7944a9852d0462 0x5e26b8ad10b06) (w 0x135c10080530135 0x5143e7403183d2 0x2df4004811f0fba 0xc43f285690572)))))) (q (q (q (q (w 0x4335818902a6 0xc600187f10022 0x182416081870379 0x804376837b0c2e) (w 0x54c26b8017043e 0x1cfc0c480cf03d2 0x19ac018873d0de2 0x5e00187f10002)) (q (w 0xc00b82650021 0x3343bd80050e82 0x1f341118a708007 0x2e12008c7b50a32) (w 0x16ac008801783c6 0x2a4c4f788fc8023 0x163425e82030d92 0x1ed40ab85ab03c6))) (q (q (w 0xc60fa866b0002 0x1d0200bc5ab002d 0x19ac00880170062 0x29a008c7f10006) (w 0x83c43d864303f6 0x433587b50022 0xa0a008c1890fe2 0x70200bc5ab03c6)) (q (w 0x8341e881cf0876 0x86c35d8233018a 0x5454b84cb05be 0x1a7c56a88af050e) (w 0x245c30282030bee 0x204048801d10f2 0x190432186450c8e 0x7d40fd861f1132)))) (q (q (q (w 0x29c00ac157022e 0x5c000866b0f6a 0xc008871f0fe2 0x13c30140118312) (w 0xdec0e8822f13b2 0xa9415581bd0222 0x190c3648613059e 0x54c0f484cd0406)) (q (w 0x43f88011014e 0x1ea00bc7b50cd6 0x9406740318126 0x1ed4018871f002a) (w 0x4400b80010cd6 0x16ac13040158fe2 0xacc2d58017805a 0xc00a80110a2a))) (w 0x3814e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867872),(1,8412580081101739098136),(2,2064508),(3,1925222),(4,241),(5,27808503967441504933453830),(6,959382182841319572),(8,8412580081101940531224),(9,72543371285477323266498589),(11,9335178533160573435949),(12,131403519107230),(13,29319144589005041095122969),(15,170436516552711),(17,37783101282028115233939485),(19,4868087820414735426837498336354328),(20,3925396678833657224436584572414519840201654278),(21,5132068672287698587427181220552749),(22,76473782543657467586773037),(23,211),(25,197),(30,9740205143287027277828),(31,9740205152083120300036),(32,106113140097052),(33,567642165837544081752308896625941587107846),(36,90673605782064157847527453),(47,1387210946589925417),(49,10920675176161690722321),(53,1581237),(57,139101174472732),(58,3166850113202586542088909032765238270226497542),(59,1022563257384606274704002695187),(62,106115422691372),(63,31133566480215799031472153),(65,1531274456545337363),(74,12953395302),(78,37782916814591226429079572),(79,98966248267805),(80,1581225),(81,106115556016156),(82,2023526),(83,112),(85,4169428086949274886189),(86,68726255165485),(87,968384433018437734),(92,732936672225165383824067371016),(93,58337607614447470617395228),(96,563012082606710825),(97,85837312243812533516058644),(99,106115153362972),(100,842270996517191708),(102,1572889),(103,10201464856),(104,1573016),(109,2150123604822501335320604474130436),(111,15237474508084322050083),(115,8154442781860312129565),(116,10920801280799883427865),(117,118208774963240),(118,106114751537196),(122,10920981453922304860198),(123,14295834726),(126,16779231454),(131,41875022827821620434524973381083111469),(133,10330424396301230874644),(134,279804977834438360323462602781),(135,1531277205727518740),(137,1387164214527172653),(140,14020088508101597437981),(141,234973840184036239229271054241237722562697313996816388),(142,9335178518315622957100),(148,11363433064927097757721),(163,1603340847750127651),(166,139104127393836),(167,10478187529762070798348),(168,10920981423135710715909),(173,917571),(176,917511),(180,16510730427),(182,13422690376),(186,10847144912193109418018),(187,29319661106850701928275993),(190,9335178518314816471068),(192,107605466447052119063502884),(193,4612194980714577829929),(194,15790975939177983213604),(196,1482796),(200,37783101264007119117819933),(202,4612172457768638652436),(204,101166882299913),(209,15495773989154304163888),(210,563009333827641380),(214,21762362033678585266511876),(217,14295769241),(226,1751925545827958790),(227,106115557187612),(228,30829600855720030204313616),(235,15385147566807594008612),(236,106114751733804),(245,250093207523047754730945486877),(249,34155954888288459867660308),(257,1896074823529308196),(258,1139516820946231340),(259,1715930838434488356),(261,869298094523908124),(265,139103993077804),(270,462801633251024664778421683349437343121412),(278,16779231470),(279,2804112281281264459785),(309,12953264230),(320,11363649242107526488089),(323,1603343596932341796),(327,139101174472748),(329,106115557187628),(341,13577312605488040747049),(406,279804977834523939713377796104),(428,50583239565331),(508,124826092304153396034289690),(545,1576312102422495262),(593,9924807708507631837218),(627,3514649),(652,247),(668,227057338966066),(697,139102919499964),(722,14499438098204019703812),(724,9924645567924050903044),(725,2072827),(732,3481897),(733,3514653),(756,3219739),(759,3547421),(763,3481969),(770,3449129),(773,3219755),(776,3416365),(787,3547445),(788,3383607),(816,3514711),(821,1867876),(838,1753174),(839,4612172439626294001684),(847,3514721),(852,3449189),(911,1736788),(928,1245208),(957,1376296),(986,1474612),(998,1490998),(1010,1523770),(1016,1572928),(1028,1638472),(1032,13490266265),(1046,1581239),(1081,1967574486820059665611604044750868),(1091,10920720216006859235363),(1095,3481957),(1097,554002134572900388),(1100,2398292924906760044552),(1108,3514709),(1114,16510361781),(1122,16510361753),(1146,13134590743870720876589),(1148,14430150840),(1153,13490462873),(1165,37783433354926297895436300),(1168,1387138925357015081),(1187,1387141124380196884),(1219,1603340297994346537),(1223,102762421346442267177951261),(1238,4612235519711582486576),(1239,1896074823529676868),(1261,3136185210800812793864),(1270,90673421170501635002310673),(1286,1761481),(1290,13134568224772871004201),(1305,37783433354955438108090436),(1309,4612235513113841344553),(1316,32644723786275776908001300),(1330,250093207596888775321025060889),(1340,16510165145),(1356,3726625148993387438105),(1394,184),(1412,13134644792563807584292),(1438,139104060186811),(1444,9224480051020600803506),(1446,2056379),(1453,623990696393527666154492207129),(1463,12544222867120810532893),(1479,3726656680787848871941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x182c0e282bd0351 0x4f401e85c10b7e 0x146c0e584b3008e 0x27b40db81bd01ea) (w 0x7430886050bee 0x226432086430c8a 0x54c0f482cf021a 0x1fc400184cd022e)) (q (w 0x29c00080110cd6 0x26ba001c77b019a 0x162451986e70a5a 0x562d5858c8023) (w 0xc28c8a7901a1 0x110c036845a8007 0x762e08691007e 0x9600185191189))) (q (q (w 0x104c17884d70021 0x240d9871f10de 0x7cc3f2401182da 0x40c00c4031810e) (w 0x8b407e82d705aa 0xa00ccb4d038e 0xa5c01840358142 0x16ac116802d00e6)) (q (w 0xc00480250e76 0x19ac01a80a70a32 0x6943c6402d8f6a 0xd405384cd005a) (w 0xb633587b502ba 0xc0398009002d 0x37c03a40178b56 0x2cf42c587e5080a)))) (q (q (q (w 0x261c50a84bd09b2 0x189431185bb111e 0x4a408a80870c3a 0x11c43a5815b02c2) (w 0x1d02018c0090f6a 0x23d435786270252 0x19ac2d580170062 0x1ed401280030002)) (q (w 0x2b44374031805a 0x13fc15540358012 0x2ac3f28b4d045a 0xd447a86a90d92) (w 0x1ed401680310a32 0x20c10e402d8cd6 0xb2018c4150112 0x382016c00300d6))) (q (q (w 0x740d685e90586 0x2e3c085810f008a 0x53c06189db06b2 0x21c08a841503d6) (w 0x139c0ae8177042e 0x189434f88a90b76 0x1c015401d8502 0x3ac3c14007852e)) (q (w 0x9a43ba8177003a 0x1cec000866b02ba 0x156c001802d012a 0xb40528025002e) (w 0x254001401d8f6a 0x6943354025805a 0x94053878d099a 0x7433587b502ba))))) (q (q (q (q (w 0x12c04285a8803b 0xe041bd8715105e 0xb9423a800f06fa 0x1a3c51d891b135a) (w 0x13340f680050ad2 0x240c00c87e50022 0xc000827d0366 0x1ed40ae802d014a)) (q (w 0x3e00b801d0cd6 0x128a008c0350cd5 0x674117804b058a 0x2e407a815100c6) (w 0x51c0de81b70302 0x188c30985b9111e 0x5743a681130406 0x60c0f684cd02fe))) (q (q (w 0x7400b800f0022 0x96335802d0f6a 0xae07b8a0d020d 0x3a41be86050345) (w 0x5fc3a6802b106e 0x4426680c103da 0x3f413484ff086e 0x1f945a68019045a)) (q (w 0x400b800f004a 0x57401680a50006 0x3e00e866b0f6a 0x46c21b840b07f1) (w 0x224c06d82c501fa 0x11c02489ed0c66 0x18741018613037a 0x5ac4c381ed110e)))) (q (q (q (w 0x121429985b901ea 0x5744908623111e 0x16ac0034017899a 0x1e01680030012) (w 0x9aa009c0090025 0x2162012c003005a 0x2834454871f16de 0xa040b6862501ee)) (q (w 0xae00480cf0036 0x3ec2fd80770b49 0x5c06d81c902ea 0x3d424280210a66) (w 0x188c29c85b9111e 0x67c0d0819d0c3a 0x1c3f2805f0432 0x27b40de81b7008e))) (q (q (w 0x80c44986130092 0x401584cd03da 0x19ac0ae802d014a 0x16ac3da800f003a) (w 0x6444174007804a 0x292441b401790a2 0x5c01384150126 0x6cc4818013099a)) (q (w 0xc1658001017e 0x5e004866b02ba 0x21440a389870061 0x188c07b88a9111e) (w 0xa0402388370c4a 0x1d3402481bd0036 0x4643098733104a 0x13340ae82070406)))))) (q (q (q (q (q (w 0x1c00b801103da 0x19ac3da801d001e 0x21ba003c02d0002 0x22d400140098012) (w 0x1e003802d014a 0x1dec0ec827b05a9 0x3e00180070146 0x4600380410005)) (q (w 0x1f343a0807f0e3d 0x1c0018011018e 0x2bc34640178cd6 0x1c7c5328a991012) (w 0x4406387cd0e82 0xc000866b002e 0x5e0bf87b5000e 0x3a00dca0d10b5))) (q (q (w 0x9ec1024017802e 0x39c1fd80fc803b 0x146400a814d0b1e 0x1c001828f0b56) (w 0xcb200ac0170002 0x76440888370332 0x8613e84150126 0x22a44c78903106d)) (q (w 0x1e340ab89470c4a 0x2403e87e50042 0x6a004c7c50126 0x1d3439987df0016) (w 0x1e345ad8837105a 0x1d3420a80030142 0x214400488510002 0x19ac00b80150f8a)))) (q (q (q (w 0x2600380030002 0x21ca005c1b30005 0x85400e877b02ae 0x14640068b491012) (w 0x1ed40438033005e 0x84c1478573023a 0x1d0404f85ab02fa 0x19ac2d5817d0016)) (q (w 0x1400380030002 0x1c0c440058012 0x9ec39d4005800a 0x14fc0b4400984fa) (w 0x3b428d80c909fe 0x2e05182d903ba 0x2ea006c27d0005 0x343a040158146))) (q (q (w 0xc0048ae4801b 0xb2c0d980128013 0x463da80110006 0x4433580c10009) (w 0x60c3f240118f6a 0x4e28c80cf0032 0x51c1f380290e85 0x15743a382871612)) (q (w 0x1b9c04088f90d52 0x2743a286610d3e 0x106c01181850b12 0x33c28c84c90026) (w 0x55c00680110de2 0x1400180010f6a 0x10a004c0090cd6 0x189c0eb801f082e))))) (q (q (q (w 0x1b1436886c70c52 0x52006c4c902ae 0x9a4006800b05a6 0x29c26481830fca) (w 0x1400380030002 0x2e004800f0cd6 0xc00580a30415 0xa4c146400b800e)) (q (w 0x8dc3f28215169a 0x17bc07780d7032a 0x13242c486ed0c4e 0x21c08a841b014e) (w 0xc00380050016 0x1ed4004866b0002 0xcc24980070312 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h31 h44 h52 h58 h59 h63 h64 h66 h73 h81 h82 h113 h116 h122 h124 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4075,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1213,(R u101 Z2317 101),Z3508⟩,⟨Z446,Z1441,Z2548,Z3716⟩,⟨(R u71 Z736 71),Z1752,Z2807,Z3903⟩,⟨Z973,Z2031,(R (R Z3179 u58 58) u64 64),Z3990⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1250 57),Z2361,Z3566⟩,⟨(R (R Z488 u66 66) u73 73),Z1535,(R (R Z2619 u52 52) u59 59),Z3763⟩,⟨Z782,Z1825,(R (R Z2884 u52 52) u64 64),Z3923⟩,⟨Z1032,(R u121 Z2096 121),Z3317,Z4008⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4120,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1320,(R Z2407 u63 63),Z3615⟩,⟨Z557,(R u31 Z1559 31),Z2755,Z3823⟩,⟨Z833,(R u101 Z1890 101),(R u121 Z2940 121),Z3947⟩,⟨(R Z1128 u82 82),(R Z2168 u122 122),Z3352,Z4029⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4148,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1393 u95 95),(R (R Z2461 u44 44) u64 64),Z3658⟩,⟨(R Z625 u5 5),(R u37 (R u1 Z1672 1) 37),Z2788,Z3873⟩,⟨Z884,(R u101 Z1936 101),(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128),Z3971⟩,⟨Z1184,(R u124 Z2257 124),Z3434,(R Z4049 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,Z2332,Z3515⟩,⟨Z453,(R Z1494 u95 95),(R Z2566 u58 58),Z3722⟩,⟨Z758,(R Z1763 u66 66),Z2834,Z3908⟩,⟨(R (R Z994 u28 28) u52 52),Z2049,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4101 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1265 121),Z2369,Z3572⟩,⟨Z496,Z1539,(R (R Z2644 u113 113) u116 116),Z3778⟩,⟨Z796,(R (R Z1842 u44 44) u52 52),(R (R Z2910 u116 116) u128 128),Z3927⟩,⟨(R Z1049 u5 5),Z2124,Z3322,Z4012⟩⟩,⟨⟨⟨Z267,Z4133,Z267,Z267⟩,(R (R Z1339 u82 82) u122 122),Z2418,Z3619⟩,⟨(R (R Z571 u28 28) u44 44),(R (R u31 Z1579 31) u63 63),Z2764,Z3828⟩,⟨Z869,(R u101 Z1899 101),(R u124 (R u121 Z3026 121) 124),Z3954⟩,⟨(R u7 Z1139 7),(R (R Z2193 u44 44) u59 59),Z3375,Z4035⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4154,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u124 Z1427 124),(R Z2482 u128 128),Z3666⟩,⟨Z667,(R u101 (R u65 Z1698 65) 101),Z2793,Z3877⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57),Z3975⟩,⟨Z1193,(R u124 Z2265 124),Z3443,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4086,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1226,Z2340,Z3528⟩,⟨Z457,(R Z1499 u95 95),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3752⟩,⟨Z768,Z1788,Z2850,Z3913⟩,⟨(R (R Z1018 u82 82) u116 116),Z2057,(R Z3209 u122 122),Z3999⟩⟩,⟨⟨⟨Z155,Z4106,Z155,Z155⟩,Z1288,Z2375,Z3589⟩,⟨Z503,Z1544,(R u37 Z2706 37),Z3784⟩,⟨Z801,Z1866,(R u57 Z2925 57),Z3932⟩,⟨Z1089,(R (R Z2140 u44 44) u58 58),Z3328,Z4017⟩⟩,⟨⟨⟨Z293,Z4138,Z293,Z293⟩,Z1355,Z2434,Z3641⟩,⟨Z594,Z1644,Z2768,Z3832⟩,⟨Z876,(R u37 Z1907 37),(R u121 Z3036 121),Z3961⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2217,Z3385,Z4039⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z4164 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1431,(R u57 Z2490 57),Z3690⟩,⟨(R Z678 u30 30),Z1726,Z2797,Z3895⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),(R u121 Z3136 121),Z3980⟩,⟨Z1197,Z2271,Z3469,Z4066⟩⟩⟩,⟨⟨⟨⟨Z61,Z4090,Z61,Z61⟩,(R u57 Z1242 57),Z2344,Z3545⟩,⟨Z479,Z1531,Z2594,Z3758⟩,⟨Z775,Z1817,Z2875,Z3919⟩,⟨(R (R Z1022 u82 82) u116 116),(R u57 Z2074 57),(R (R Z3260 u95 95) u128 128),Z4003⟩⟩,⟨⟨⟨Z160,Z4114,Z160,Z160⟩,(R (R Z1312 u28 28) u58 58),Z2383,Z3611⟩,⟨Z529,(R u31 Z1554 31),(R u101 Z2729 101),Z3801⟩,⟨(R u1 Z814 1),(R Z1870 u116 116),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3938 u63 63)⟩,⟨(R Z1100 u30 30),Z2156,Z3335,Z4023⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4143,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1389 u95 95),(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨Z602,(R (R Z1656 u95 95) u128 128),Z2772,Z3854⟩,⟨Z880,(R u37 Z1913 37),(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128),Z3966⟩,⟨(R u71 Z1171 71),Z2221,Z3401,Z4044⟩⟩,⟨⟨Z440,Z1437,(R u57 Z2503 57),Z3710⟩,⟨(R u31 (R u7 Z719 7) 31),Z1732,Z2802,Z3899⟩,⟨(R Z964 u81 81),Z2023,(R u121 Z3143 121),Z3985⟩,⟨Z1202,Z2299,Z3488,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1215,(R u101 Z2320 101),Z3509⟩,⟨Z447,Z1447,(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨(R u71 Z740 71),Z1755,Z2813,Z3904⟩,⟨Z976,Z2034,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1251 57),Z2362,Z3568⟩,⟨(R (R Z490 u66 66) u73 73),Z1536,(R (R Z2641 u113 113) u116 116),Z3764⟩,⟨Z787,Z1831,(R (R Z2885 u52 52) u64 64),Z3924⟩,⟨Z1041,(R Z2112 u73 73),Z3318,Z4009⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4124,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1336 u82 82) u122 122),(R Z2408 u63 63),Z3616⟩,⟨(R Z567 u28 28),(R u31 Z1564 31),Z2758,Z3824⟩,⟨Z865,(R u101 Z1891 101),(R u121 Z2941 121),Z3948⟩,⟨Z1129,(R Z2169 u122 122),Z3353,Z4030⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4149,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1421,Z2462,Z3661⟩,⟨Z628,(R u37 (R u1 Z1677 1) 37),Z2790,Z3874⟩,⟨Z887,(R u101 Z1937 101),Z3105,Z3972⟩,⟨Z1187,(R u124 Z2259 124),Z3436,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1223,Z2333,Z3519⟩,⟨Z454,(R Z1495 u95 95),(R (R Z2567 u52 52) u58 58),Z3724⟩,⟨Z759,Z1765,Z2837,Z3909⟩,⟨(R (R Z995 u28 28) u52 52),Z2052,(R (R Z3205 u122 122) u128 128),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4102 u63 63),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1268 121),Z2371,Z3574⟩,⟨Z497,Z1540,(R Z2646 u113 113),Z3780⟩,⟨Z797,(R (R Z1843 u44 44) u52 52),(R (R Z2911 u116 116) u128 128),Z3928⟩,⟨Z1051,Z2126,Z3324,Z4013⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4134,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1340 u82 82) u122 122),Z2420,Z3620⟩,⟨(R (R Z572 u28 28) u44 44),Z1606,Z2765,Z3829⟩,⟨Z871,(R u101 Z1901 101),(R u124 (R u121 Z3027 121) 124),Z3956⟩,⟨(R u7 Z1145 7),(R (R Z2194 u44 44) u59 59),Z3380,Z4036⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4156,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1428,(R Z2484 u128 128),Z3668⟩,⟨Z670,(R u101 (R u65 Z1703 65) 101),Z2794,Z3878⟩,⟨Z922,(R u37 (R u7 Z1973 7) 37),(R u57 Z3123 57),Z3976⟩,⟨Z1194,(R u124 Z2266 124),Z3452,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4087,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1227,Z2341,Z3530⟩,⟨Z459,Z1528,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3754⟩,⟨Z770,Z1799,Z2855,Z3914⟩,⟨(R (R Z1019 u82 82) u116 116),Z2064,(R (R Z3210 u122 122) u128 128),Z4000⟩⟩,⟨⟨⟨Z156,Z4107,Z156,Z156⟩,(R (R Z1309 u28 28) u30 30),Z2377,Z3593⟩,⟨Z509,Z1545,(R u37 Z2716 37),Z3786⟩,⟨Z803,(R Z1867 u116 116),(R u57 Z2926 57),Z3935⟩,⟨Z1092,(R (R Z2141 u44 44) u58 58),Z3331,Z4020⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4140,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u31 Z1358 31),Z2435,Z3644⟩,⟨Z596,Z1649,Z2769,Z3833⟩,⟨Z877,(R u37 Z1910 37),(R u121 Z3037 121),Z3962⟩,⟨(R u71 Z1161 71),Z2218,Z3386,Z4041⟩⟩,⟨⟨(R u71 Z367 71),(R u124 Z1433 124),(R u57 Z2493 57),Z3692⟩,⟨Z680,Z1727,Z2798,Z3896⟩,⟨Z940,(R u101 (R u71 Z1999 71) 101),(R u121 Z3137 121),Z3981⟩,⟨Z1199,Z2276,Z3477,Z4067⟩⟩⟩,⟨⟨⟨⟨Z88,Z4091,Z88,Z88⟩,(R u57 Z1244 57),Z2345,Z3550⟩,⟨Z482,Z1532,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨Z776,Z1818,(R (R Z2881 u52 52) u64 64),Z3920⟩,⟨Z1023,(R u57 Z2076 57),(R (R Z3261 u95 95) u128 128),Z4004⟩⟩,⟨⟨⟨Z161,Z4115,Z161,Z161⟩,(R (R Z1313 u30 30) u58 58),Z2386,Z3612⟩,⟨(R Z540 u73 73),(R u31 Z1555 31),(R u101 Z2742 101),Z3805⟩,⟨(R u1 Z821 1),(R u37 Z1875 37),(R u121 Z2935 121),Z3940⟩,⟨(R Z1101 u30 30),Z2158,Z3337,Z4025⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1390 u95 95),(R Z2457 u44 44),Z3653⟩,⟨Z605,(R (R Z1657 u95 95) u128 128),Z2773,Z3861⟩,⟨Z881,(R u37 Z1915 37),(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128),Z3967⟩,⟨(R u71 Z1174 71),Z2251,Z3427,Z4045⟩⟩,⟨⟨Z441,(R u124 Z1438 124),(R u57 Z2506 57),Z3712⟩,⟨(R u31 (R u7 Z722 7) 31),Z1734,Z2803,Z3900⟩,⟨(R Z966 u81 81),Z2025,(R u121 Z3144 121),Z3986⟩,⟨Z1205,(R u101 Z2304 101),Z3500,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R Z4078 u63 63),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,Z1219,Z2329,Z3510⟩,⟨Z450,(R u31 Z1461 31),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R u71 Z742 71),(R Z1760 u66 66),(R Z2830 u63 63),Z3905⟩,⟨Z982,Z2035,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3992⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4099,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1253 57),Z2367,Z3569⟩,⟨(R (R Z491 u66 66) u73 73),Z1537,(R (R Z2642 u113 113) u116 116),Z3775⟩,⟨Z790,(R (R Z1839 u44 44) u52 52),(R (R Z2907 u116 116) u128 128),Z3925⟩,⟨(R Z1046 u5 5),Z2117,Z3319,Z4010⟩⟩,⟨⟨⟨Z261,(R Z4130 u63 63),Z261,Z261⟩,(R Z1337 u122 122),Z2411,Z3617⟩,⟨(R (R Z569 u28 28) u44 44),(R u31 Z1565 31),Z2760,Z3826⟩,⟨Z866,(R u101 Z1892 101),(R u121 Z2944 121),Z3951⟩,⟨(R u7 Z1135 7),Z2170,Z3372,Z4032⟩⟩,⟨⟨⟨Z334,Z4151,Z334,Z334⟩,Z1423,Z2465,Z3663⟩,⟨Z635,(R u37 (R u1 Z1678 1) 37),Z2791,Z3875⟩,⟨Z917,(R u101 Z1939 101),(R u57 Z3110 57),Z3973⟩,⟨Z1189,(R u124 Z2261 124),Z3437,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,Z2335,Z3524⟩,⟨Z455,(R Z1496 u95 95),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3733⟩,⟨Z764,Z1773,Z2841,Z3910⟩,⟨(R (R Z996 u28 28) u52 52),Z2053,(R (R Z3206 u122 122) u128 128),Z3997⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,(R u121 Z1274 121),Z2372,Z3577⟩,⟨Z499,Z1541,Z2700,Z3782⟩,⟨Z798,(R (R Z1844 u44 44) u52 52),(R u57 Z2923 57),Z3930⟩,⟨(R (R Z1072 u69 69) u81 81),Z2135,Z3325,Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,Z2427,Z3632⟩,⟨Z584,(R u31 Z1614 31),Z2766,Z3830⟩,⟨Z873,(R u101 (R Z1904 u69 69) 101),(R u124 (R u121 Z3028 121) 124),Z3958⟩,⟨(R u31 (R u7 Z1146 7) 31),(R (R Z2195 u44 44) u59 59),Z3382,Z4037⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u124 Z1429 124),(R Z2486 u128 128),Z3670⟩,⟨(R Z673 u30 30),Z1712,Z2795,Z3879⟩,⟨Z926,(R u37 (R u7 Z1974 7) 37),(R u57 Z3124 57),Z3978⟩,⟨Z1195,(R u124 Z2268 124),Z3456,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,Z2342,Z3531⟩,⟨Z460,Z1529,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3756⟩,⟨Z771,Z1813,Z2859,Z3915⟩,⟨(R (R Z1020 u82 82) u116 116),(R u57 Z2067 57),(R Z3258 u128 128),Z4001⟩⟩,⟨⟨⟨Z158,Z4110,Z158,Z158⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2379,Z3609⟩,⟨Z512,Z1546,(R u37 Z2719 37),Z3789⟩,⟨Z804,(R Z1868 u116 116),(R u57 Z2927 57),Z3936⟩,⟨(R Z1097 u30 30),(R (R Z2143 u44 44) u58 58),Z3333,Z4021⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4141,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1365 u28 28) u59 59),Z2437,Z3645⟩,⟨Z597,(R (R Z1654 u95 95) u128 128),Z2770,Z3837⟩,⟨Z878,(R u37 Z1911 37),(R u121 Z3038 121),Z3963⟩,⟨(R u71 Z1165 71),Z2219,Z3388,Z4042⟩⟩,⟨⟨(R u71 Z368 71),(R u124 Z1435 124),(R u57 Z2497 57),Z3707⟩,⟨Z701,Z1728,Z2799,Z3897⟩,⟨Z943,(R u101 (R u71 Z2000 71) 101),(R u121 Z3138 121),Z3982⟩,⟨Z1200,(R u37 Z2278 37),Z3481,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1245 57),Z2346,Z3563⟩,⟨Z485,Z1533,(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨Z777,Z1819,(R Z2882 u52 52),Z3921⟩,⟨Z1025,(R u57 Z2080 57),(R (R Z3262 u95 95) u128 128),Z4005⟩⟩,⟨⟨⟨Z163,Z4116,Z163,Z163⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2389,Z3613⟩,⟨(R Z541 u73 73),(R u31 Z1556 31),Z2753,Z3816⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),(R u121 Z2937 121),Z3943⟩,⟨(R Z1102 u30 30),(R Z2164 u122 122),Z3339,Z4026⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4146 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1391,(R (R Z2458 u44 44) u64 64),Z3654⟩,⟨Z609,Z1659,Z2776,Z3866⟩,⟨Z882,(R u101 Z1932 101),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z3968⟩,⟨Z1182,(R u124 Z2252 124),Z3432,Z4046⟩⟩,⟨⟨Z443,(R u124 Z1439 124),Z2541,Z3713⟩,⟨(R u7 Z723 7),Z1735,Z2805,Z3901⟩,⟨(R Z969 u81 81),Z2028,Z3158,Z3987⟩,⟨Z1206,(R u101 Z2310 101),Z3501,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4079,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1221,Z2330,Z3512⟩,⟨Z452,(R Z1472 u30 30),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R u71 Z749 71),(R Z1761 u66 66),(R Z2832 u63 63),Z3906⟩,⟨(R (R Z992 u28 28) u52 52),Z2048,(R (R Z3183 u30 30) u58 58),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4100,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1254 57),Z2368,Z3570⟩,⟨Z493,Z1538,(R (R Z2643 u113 113) u116 116),Z3776⟩,⟨Z794,(R Z1840 u44 44),(R Z2908 u116 116),Z3926⟩,⟨(R Z1047 u5 5),Z2122,Z3321,Z4011⟩⟩,⟨⟨⟨Z264,Z4132,Z264,Z264⟩,(R (R Z1338 u82 82) u122 122),Z2414,Z3618⟩,⟨(R (R Z570 u28 28) u44 44),(R (R u31 Z1577 31) u63 63),Z2762,Z3827⟩,⟨Z868,(R u101 Z1898 101),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3952⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R Z2191 u44 44) u59 59),Z3373,Z4034⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4152 u63 63),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u124 Z1424 124),Z2468,Z3665⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),Z2792,Z3876⟩,⟨Z919,(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57),Z3974⟩,⟨Z1191,(R u124 Z2263 124),Z3439,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4085,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1225,Z2339,Z3527⟩,⟨Z456,(R Z1497 u95 95),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3739⟩,⟨Z765,Z1787,Z2843,Z3912⟩,⟨(R Z1017 u82 82),Z2054,(R (R Z3207 u122 122) u128 128),(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z152,Z4105,Z152,Z152⟩,(R (R Z1282 u73 73) u81 81),Z2374,Z3579⟩,⟨Z500,Z1542,(R u37 Z2703 37),Z3783⟩,⟨Z800,(R Z1865 u116 116),(R u57 Z2924 57),Z3931⟩,⟨Z1076,(R (R Z2138 u44 44) u58 58),Z3327,(R Z4016 u63 63)⟩⟩,⟨⟨⟨Z287,Z4136,Z287,Z287⟩,(R u31 Z1353 31),Z2430,Z3635⟩,⟨Z593,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2767,Z3831⟩,⟨Z875,Z1905,(R u124 (R u121 Z3029 121) 124),Z3960⟩,⟨(R u7 Z1148 7),Z2201,Z3384,Z4038⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4163,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u124 Z1430 124),(R Z2487 u128 128),Z3689⟩,⟨(R Z675 u30 30),Z1724,Z2796,Z3881⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),(R u121 Z3132 121),(R Z3979 u63 63)⟩,⟨Z1196,(R u124 Z2269 124),Z3458,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1239 57),Z2343,Z3534⟩,⟨Z478,Z1530,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3757⟩,⟨Z774,Z1814,Z2869,Z3916⟩,⟨(R Z1021 u116 116),(R u57 Z2070 57),(R (R Z3259 u95 95) u128 128),Z4002⟩⟩,⟨⟨⟨Z159,Z4112,Z159,Z159⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2382,Z3610⟩,⟨Z519,Z1547,Z2722,Z3792⟩,⟨Z809,(R Z1869 u116 116),(R u57 Z2928 57),(R Z3937 u63 63)⟩,⟨(R Z1098 u30 30),Z2154,Z3334,Z4022⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4142,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1388 u95 95),Z2439,Z3651⟩,⟨Z599,(R (R Z1655 u95 95) u128 128),Z2771,Z3841⟩,⟨Z879,(R u37 Z1912 37),(R u121 Z3041 121),Z3965⟩,⟨(R u71 Z1167 71),Z2220,Z3390,Z4043⟩⟩,⟨⟨Z410,(R u124 Z1436 124),(R u57 Z2499 57),Z3708⟩,⟨(R u31 (R u7 Z713 7) 31),Z1729,Z2801,Z3898⟩,⟨Z948,Z2011,(R u121 Z3142 121),Z3983⟩,⟨Z1201,(R u37 Z2294 37),Z3485,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1248 57),Z2348,Z3564⟩,⟨(R (R Z487 u66 66) u73 73),Z1534,(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z778,Z1822,(R Z2883 u64 64),Z3922⟩,⟨Z1028,(R u121 Z2093 121),(R Z3263 u95 95),Z4006⟩⟩,⟨⟨⟨Z164,Z4118,Z164,Z164⟩,Z1317,(R Z2406 u63 63),Z3614⟩,⟨Z546,(R u31 Z1558 31),Z2754,Z3820⟩,⟨(R u1 Z827 1),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3946⟩,⟨(R Z1123 u82 82),(R Z2167 u122 122),Z3351,Z4027⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4147,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1392 u95 95),(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1666 1) 37),Z2786,Z3868⟩,⟨Z883,(R u101 Z1934 101),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z3969⟩,⟨Z1183,(R u124 Z2255 124),Z3433,Z4048⟩⟩,⟨⟨Z444,(R u124 Z1440 124),Z2547,Z3715⟩,⟨(R u31 (R u7 Z725 7) 31),Z1750,Z2806,Z3902⟩,⟨Z970,Z2029,Z3166,Z3988⟩,⟨Z1210,(R u101 Z2311 101),Z3505,Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
