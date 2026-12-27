import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1862648 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125357211287616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 14832738445) (lf 140204243271870)) (node (lf 2214731785) (lf 11879702695) (lf 51132995575837) (lf 3391803)) (node (lf 88520954912905) (lf 105015642841239) (lf 1062977070777794724) (lf 10201653272)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 16040943791) (lf 13087604776))) (node (node (node (lf 13221568645) (lf 16644595832) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 6107603027) (lf 3482023)) (node (lf 7748434236364146507923) (lf 35737416605713) (lf 1826911) (lf 3293515)) (node (lf 1286173) (lf 12819325099) (lf 66527500755045) (lf 14362402902)) (node (lf 11476983971) (lf 1613893) (lf 130857454665904) (lf 13892943916))) (node (node (node (lf 22541129293829) (lf 15034122324) (lf 22541129293829) (lf 22541129293829)) (lf 102815948431523) (lf 120960574963860) (lf 3178785)) (node (lf 86321931657349) (lf 3691421747) (lf 123710025113761) (lf 3457383)) (node (lf 4228128799) (lf 35738356244535) (lf 16712016041) (lf 10201096216)) (node (lf 55528894341157) (lf 8486466157489704943750) (lf 17114800375) (lf 125356405981236))) (node (node (node (lf 112709673787525) (lf 139653278580836) (lf 112709673787525) (lf 112709673787525)) (lf 11068262641749675245580) (lf 5839167513) (lf 3457325)) (node (lf 84023517438318590189256710) (lf 6863008549520194945170) (lf 15504007331) (lf 3408249)) (node (lf 35736342749213) (lf 140200686117047) (lf 1941739) (lf 105563585773596)) (node (lf 8412526040113757855906) (lf 1925315) (lf 2040040) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 1597519) (lf 1597573) (lf 1597573)) (lf 127005875314855) (lf 909391) (lf 70927023808577)) (node (lf 11879456905) (lf 12819226795) (lf 14832853205) (lf 3522875)) (node (lf 84122707067016) (lf 855784546461073558) (lf 13208364209916567371846) (lf 11543830572)) (node (lf 7084274890716363292816) (lf 1441222253865205792) (lf 140203773485287) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 14362001487) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 14295916691) (lf 3211529)) (node (lf 46731190509587) (lf 11879702701) (lf 140202833862875) (lf 3277151)) (node (lf 51129237069837) (lf 1532085) (lf 66527500754985) (lf 15301927012)) (node (lf 24741763391523) (lf 55531042086981) (lf 1007667) (lf 125355869110316))) (node (node (node (lf 2751602697) (lf 139652204838996) (lf 2751602697) (lf 2751602697)) (lf 129204361715875) (lf 1761367) (lf 3227943)) (node (lf 117108257235077) (lf 3959873587) (lf 123709957996704) (lf 3211631)) (node (lf 4228112407) (lf 69823350956087) (lf 7449960547) (lf 116558433779736)) (node (lf 99517145063587) (lf 12101532530699875680264) (lf 17114783975) (lf 102266795671606))) (node (node (lf 647215) (lf 11879686309) (lf 991317) (lf 3375413)) (node (lf 100615985504407) (lf 1387137825643986964) (lf 55531981545509) (lf 3506553)) (node (lf 35736342700049) (lf 105015911309471) (lf 15906676941) (lf 116558702215196)) (node (lf 1368103) (lf 7315529805) (lf 8255135803) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 14362001475) (lf 1597587) (lf 1597587)) (lf 8486285992611741450374) (lf 1958095) (lf 3227907)) (node (lf 14027202705) (lf 16040583343) (lf 123709890928797) (lf 3440961)) (node (lf 32437673631771) (lf 1107989974220062870) (lf 128108608413863) (lf 12483354682)) (node (lf 1335331) (lf 106115624206496) (lf 16040960233) (lf 136350717116456))) (node (node (node (lf 188423) (lf 15301640271) (lf 188423) (lf 188423)) (lf 1044931881915957384) (lf 8043744303020015894674) (lf 3260687)) (node (lf 29139004465157) (lf 97318390276241) (lf 140202833862815) (lf 3375461)) (node (lf 10478164980977407000588) (lf 1581237) (lf 7047258153) (lf 17046757502)) (node (lf 55528894275619) (lf 125908377182341) (lf 1666398938913718322) (lf 100067638165556))) (node (node (node (lf 92919001325701) (lf 136353804124246) (lf 92919001325701) (lf 92919001325701)) (lf 1053944579064430763) (lf 1108007568553951430) (lf 3408169)) (node (lf 117110136348821) (lf 12550840499) (lf 7181475939) (lf 3342703)) (node (lf 14966595743) (lf 69823216705591) (lf 15772442795) (lf 126454038577176)) (node (lf 95119098552453) (lf 876635) (lf 16577781943) (lf 116560447045686))) (node (node (lf 1433745) (lf 3288719403) (lf 104576584825608357357961242) (lf 3506485)) (node (lf 118209782210711) (lf 12148170901) (lf 13134568224772871192612) (lf 3416479)) (node (lf 123705863954589) (lf 140200551833775) (lf 15906676941) (lf 126454307012636)) (node (lf 56628003282983) (lf 7315628109) (lf 70927023726655) (lf 136351925076026)))) (node (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 15101206673) (lf 3391749)) (node (lf 1812111379) (lf 35737416622125) (lf 14832804045) (lf 3490121)) (node (lf 102815008776339) (lf 11584834533905444192282) (lf 9076843046387410583718) (lf 1695879)) (node (lf 6644097059) (lf 1614019) (lf 130857723298000) (lf 102266124582956))) (node (node (node (lf 1237127) (lf 16644694136) (lf 1237127) (lf 1237127)) (lf 32438613270563) (lf 121510330785989) (lf 3227927)) (node (lf 99516071190675) (lf 12953460905) (lf 9371954918371161129118) (lf 3506533)) (node (lf 8117288054694580748428) (lf 1482909) (lf 16712016103) (lf 98966247473176)) (node (lf 29139809902597) (lf 6912925767) (lf 1859795) (lf 13893009460))) (node (node (node (lf 24740957921293) (lf 16644833400) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416811) (lf 1108007568553853078) (lf 3195179)) (node (lf 1237015) (lf 12282388643) (lf 15504023779) (lf 3424627)) (node (lf 12819095703) (lf 69823216672799) (lf 59930162339885) (lf 94568469331996)) (node (lf 125905424130181) (lf 1925325) (lf 16712122600) (lf 136351656640566))) (node (node (lf 1695903) (lf 7449468971) (lf 14967070875) (lf 3424567)) (node (lf 1253401) (lf 1396149973036711974) (lf 1062977070778040516) (lf 3441023)) (node (lf 88521223381137) (lf 9371806279240076607646) (lf 13503516619794991923246) (lf 98967321215016)) (node (lf 56628540203047) (lf 14832738501) (lf 14093889002892771967038) (lf 13893107776))))) (node (node (node (node (node (lf 1106053) (lf 126456722931776) (lf 1106053) (lf 1106053)) (lf 127004935774371) (lf 663631) (lf 140204243140798)) (node (lf 3288473609) (lf 12819243183) (lf 123709890978005) (lf 3440955)) (node (lf 720660063086346376) (lf 100617327796375) (lf 1892455) (lf 10469212167)) (node (lf 123705863905425) (lf 1441222253865320496) (lf 17114718439) (lf 11274936360))) (node (node (node (lf 10000375941) (lf 17047249022) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 5704933395) (lf 3514795)) (node (lf 1220629) (lf 35737416572945) (lf 69825364451415) (lf 3424597)) (node (lf 18143888236565) (lf 12819325083) (lf 7047274597) (lf 1835015)) (node (lf 12013887651) (lf 6778691653) (lf 129757943038128) (lf 116559775957036))) (node (node (node (lf 1140924421) (lf 125358553464916) (lf 1140924421) (lf 1140924421)) (lf 129204227498147) (lf 117112082825364) (lf 3277089)) (node (lf 99516339658901) (lf 3959857203) (lf 123709958095056) (lf 3539303)) (node (lf 6375612447) (lf 35738356244527) (lf 1117020816129425576) (lf 13087473688)) (node (lf 55528357404677) (lf 581701) (lf 16712130791) (lf 126455917625396))) (node (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 11068532859376786292772) (lf 991319) (lf 3522861)) (node (lf 87421443301523) (lf 1482805) (lf 15772442787) (lf 3424633)) (node (lf 35736342749209) (lf 140200686117039) (lf 15906726061) (lf 10469531676)) (node (lf 8412490009117514285188) (lf 1925339) (lf 8523833451) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 1695939) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1712335) (lf 211114890608704)) (node (lf 14026940553) (lf 16040452267) (lf 121510733455517) (lf 3350935)) (node (lf 87971199107208) (lf 1107989974220161190) (lf 13208364209916567371814) (lf 12080701492)) (node (lf 8265006124671624773784) (lf 12953575601) (lf 140203773485231) (lf 15033761832))) (node (node (node (lf 13221666949) (lf 14362992726) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 14698602707) (lf 3162383)) (node (lf 15944596496389) (lf 106114751783081) (lf 123710025195679) (lf 3318163)) (node (lf 18143888187405) (lf 12550774941) (lf 7047274537) (lf 15436144742)) (node (lf 29139809902627) (lf 46734412128261) (lf 811091) (lf 126455380754476))) (node (node (node (lf 2751668233) (lf 15034138710) (lf 2751668233) (lf 2751668233)) (lf 129205167022243) (lf 6376054807) (lf 3309863)) (node (lf 117110136316053) (lf 3959840803) (lf 123709823778976) (lf 3244399)) (node (lf 6375596055) (lf 69823350956079) (lf 7449960491) (lf 117657945423896)) (node (lf 125905424130211) (lf 647245) (lf 17114783959) (lf 105565330604086))) (node (node (lf 9961593105864873607174) (lf 15906218149) (lf 696345) (lf 3391797)) (node (lf 118208171548823) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3539321)) (node (lf 10625473221738958618640) (lf 140200551866551) (lf 15906676909) (lf 117658213859356)) (node (lf 30239321546787) (lf 6241755205) (lf 1941725) (lf 15033909306)))) (node (node (node (node (lf 1597603) (lf 14362894422) (lf 1597603) (lf 1597603)) (lf 8486322024707295297670) (lf 1712209) (lf 3252619)) (node (lf 7674638256168252833928) (lf 8781505959783715651750) (lf 15101305037) (lf 3522881)) (node (lf 32437539397651) (lf 9076653868811560468630) (lf 9076870068535266394310) (lf 12886007872)) (node (lf 2617548835) (lf 581699) (lf 16040960209) (lf 139649252048936))) (node (node (node (lf 319495) (lf 15302516836) (lf 319495) (lf 319495)) (lf 1044931881915941000) (lf 1744981) (lf 3293455)) (node (lf 46731190509573) (lf 11879686313) (lf 140202699612375) (lf 3391845)) (node (lf 10478164982626875768844) (lf 1581229) (lf 8121032745) (lf 85772107743256)) (node (lf 29140078370853) (lf 954875284410613892) (lf 2023651) (lf 105565196386356))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 999917328870719638) (lf 3424553)) (node (lf 117110136283269) (lf 12148170915) (lf 6778806307) (lf 3482023)) (node (lf 10671579287) (lf 69823216705583) (lf 1071986469458690218) (lf 136349643374616)) (node (lf 125905692598437) (lf 12175328519692063703106) (lf 16577650871) (lf 117659958689846))) (node (node (lf 1302663) (lf 3288719399) (lf 14967087323) (lf 3522869)) (node (lf 6715326495144419672198) (lf 12148056213) (lf 13134568226422339960868) (lf 3359103)) (node (lf 106113677910169) (lf 140200551833759) (lf 15906676909) (lf 136349911810076)) (node (lf 56628540153895) (lf 14027432133) (lf 69827243663455) (lf 139650460008506)))) (node (node (node (node (lf 78582687194285503361908741) (lf 15302418532) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940892388331929608) (lf 1008921229322190992) (lf 3424517)) (node (lf 1812127763) (lf 35737416622121) (lf 121510330736797) (lf 3162443)) (node (lf 837756402579759250) (lf 11585104751532957909034) (lf 9076870068535266164902) (lf 14227767303)) (node (lf 87650737709102135901454371) (lf 1630403) (lf 130857723297968) (lf 105564659515436))) (node (node (node (lf 1368199) (lf 17046683727) (lf 1368199) (lf 1368199)) (lf 58827831877675) (lf 121510330785941) (lf 3277079)) (node (lf 117108257235091) (lf 11879653521) (lf 9371950412022486253726) (lf 3539301)) (node (lf 1302559) (lf 1417373) (lf 15638257833) (lf 100065759117336)) (node (lf 55528894308389) (lf 98531217821735768159698950) (lf 1859763) (lf 116560312827956))) (node (node (node (lf 24740957888517) (lf 17047486590) (lf 24740957888517) (lf 24740957888517)) (lf 59926403964965) (lf 9076798001593970114710) (lf 3309867)) (node (lf 47832447000599) (lf 12282388627) (lf 15772459235) (lf 3539315)) (node (lf 14966579351) (lf 106115691405495) (lf 1639370194860933196) (lf 98966515908636)) (node (lf 99517413499013) (lf 1794255) (lf 16712122600) (lf 139650191573046))) (node (node (lf 1695919) (lf 7449468967) (lf 999920078253867162) (lf 3473719)) (node (lf 88520954929301) (lf 1396149973036711958) (lf 1062977070778040484) (lf 3539327)) (node (lf 106113677893785) (lf 1581121) (lf 13503584176538449985582) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 14093884496544365527102) (lf 116561118134336))))) (node (node (node (node (node (lf 1204357) (lf 136352327729216) (lf 1204357) (lf 1204357)) (lf 100617059377319) (lf 647239) (lf 140203706269886)) (node (lf 3288604689) (lf 16040468655) (lf 15101305051) (lf 3473723)) (node (lf 720660063086346376) (lf 105015642742935) (lf 61029808365607) (lf 10470088732)) (node (lf 123708011454617) (lf 1441222253865320480) (lf 16040911023) (lf 13892911144))) (node (node (node (lf 11074117765) (lf 14227767375) (lf 11074117765) (lf 11074117765)) (lf 97318121824393) (lf 14430150867) (lf 3522821)) (node (lf 29138736029715) (lf 11215841098488869093392) (lf 12913148743045081579550) (lf 3490133)) (node (lf 18143888236557) (lf 12953542837) (lf 57731273498665) (lf 1835143)) (node (lf 8338730055520019054755) (lf 5704818693) (lf 1007715) (lf 117659287601196))) (node (node (node (lf 1677795333) (lf 126458065109076) (lf 1677795333) (lf 1677795333)) (lf 129205167038635) (lf 990909030104334484) (lf 3359011)) (node (lf 117108525703317) (lf 3557187619) (lf 123709958095008) (lf 3178861)) (node (lf 2080595991) (lf 35738356244511) (lf 1925227) (lf 10201194520)) (node (lf 55528894275589) (lf 581641) (lf 16712130775) (lf 136351522422836))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 11068532859376786243596) (lf 712729) (lf 3359023)) (node (lf 100615582834835) (lf 169328347856932) (lf 8634112179769926238370) (lf 3449251)) (node (lf 35736342732825) (lf 140200686117023) (lf 15906726117) (lf 13087506460)) (node (lf 8412526040113556504708) (lf 1053962173398220994) (lf 8523833435) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 14227767363) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1695943) (lf 3187075)) (node (lf 11879587985) (lf 12819226791) (lf 123709890928845) (lf 3375425)) (node (lf 87971199090824) (lf 1107989974220161174) (lf 13208337187768711561254) (lf 12214919222)) (node (lf 8265006124671624773776) (lf 12953575585) (lf 140203773452463) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 1835087) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 14430134419) (lf 3211535)) (node (lf 29139004497941) (lf 11879702697) (lf 140202833862871) (lf 3342687)) (node (lf 10477894764999764770828) (lf 1532077) (lf 8121032805) (lf 16643981319)) (node (lf 55528088969251) (lf 55531042021381) (lf 811059) (lf 136350985551916))) (node (node (node (lf 79790579942186610048679940) (lf 125358687682646) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 118211661586583) (lf 3326247)) (node (lf 99516339626117) (lf 3959840787) (lf 1859683) (lf 3285391)) (node (lf 10805829783) (lf 69823350956063) (lf 16040960235) (lf 15033630744)) (node (lf 99517413499043) (lf 745551) (lf 17114783927) (lf 12214362166))) (node (node (lf 1187975) (lf 8707655931444491223180) (lf 8120868889) (lf 3424565)) (node (lf 118209782161559) (lf 169328347742228) (lf 13134568226422340206628) (lf 3187075)) (node (lf 10625612834976808763408) (lf 140200551866543) (lf 1941709) (lf 15033663516)) (node (lf 56627600613411) (lf 7315497029) (lf 1933532) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 1835075) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 15101206733) (lf 3293443)) (node (lf 1204243) (lf 1450033) (lf 123709890863261) (lf 3547567)) (node (lf 50031738724379) (lf 1531963) (lf 9076870068535266394278) (lf 1597575)) (node (lf 2885984291) (lf 680003) (lf 16040927409) (lf 98967589650476))) (node (node (node (lf 581639) (lf 15436734566) (lf 581639) (lf 581639)) (lf 1400875) (lf 5704933445) (lf 3326223)) (node (lf 46732801187861) (lf 11879686289) (lf 140202699579551) (lf 3424613)) (node (lf 10805813397) (lf 1581213) (lf 15638257893) (lf 92369177608216)) (node (lf 24741763391493) (lf 1026932878448541828) (lf 2023635) (lf 13087703092))) (node (node (node (lf 684626317392527492) (lf 15302656100) (lf 684626317392527492) (lf 684626317392527492)) (lf 26941055131685) (lf 1108007568553951382) (lf 3457321)) (node (lf 6641530511650192507012) (lf 12148170899) (lf 7181492323) (lf 3359091)) (node (lf 12819095707) (lf 69823216705567) (lf 1941613) (lf 139648178307096)) (node (lf 99517145063557) (lf 1679555) (lf 2039929) (lf 15033876534))) (node (node (lf 1433735) (lf 4228259887) (lf 14832853203) (lf 3359031)) (node (lf 7895918115861830975622) (lf 99517749035156) (lf 130307766132933) (lf 3383707)) (node (lf 123705863954585) (lf 7084410014100092207262) (lf 1957999) (lf 139648446742556)) (node (lf 30239724199971) (lf 14832771277) (lf 14093889002893577404478) (lf 13087801408)))) (node (node (node (node (lf 10000343173) (lf 15436636262) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331913224) (lf 1728595) (lf 3449251)) (node (lf 10134659219) (lf 35737416605737) (lf 14832803997) (lf 3195211)) (node (lf 981886983952629915) (lf 11585104751532957909018) (lf 9076870067985174806694) (lf 14228185172)) (node (lf 11476967587) (lf 1728707) (lf 1071986469257216176) (lf 13087637548))) (node (node (node (lf 1630343) (lf 17047347326) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 121510330671253) (lf 3391773)) (node (lf 117108525670547) (lf 12953460881) (lf 123710025212113) (lf 3359079)) (node (lf 2214846491) (lf 864793395117523100) (lf 16712016101) (lf 102264782405656)) (node (lf 55528088969221) (lf 963883583311200390) (lf 1728691) (lf 117659824472116))) (node (node (node (lf 42334217805837) (lf 126459138850916) (lf 42334217805837) (lf 42334217805837)) (lf 59926403964941) (lf 712789) (lf 3391789)) (node (lf 47832446984211) (lf 12550824099) (lf 15369789603) (lf 3252619)) (node (lf 14966841503) (lf 106115691372719) (lf 1639370194860736556) (lf 100066027552796)) (node (lf 125906229436549) (lf 1925327) (lf 2040054) (lf 105565599039546))) (node (node (lf 927837191354318982) (lf 91277957943850287122169894) (lf 1810525) (lf 3522871)) (node (lf 84122774184073) (lf 1396146124410372118) (lf 1044961022799544484) (lf 3342721)) (node (lf 123705863938201) (lf 70922862583857) (lf 16040943847) (lf 105564391079976)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 140203773386943) (lf 117660629778496))))) (node (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 127005338443943) (lf 778319) (lf 1148553160883421374)) (node (lf 10805715081) (lf 11745452199) (lf 123709890977949) (lf 3506491)) (node (lf 87971199107220) (lf 135802505322647) (lf 61029808136231) (lf 11275395112)) (node (lf 123708011454609) (lf 11806492703664705503264) (lf 17114718383) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 14228774996) (lf 13221601413) (lf 13221601413)) (lf 97318121808009) (lf 14698586323) (lf 3547567)) (node (lf 29139004465171) (lf 97318524526761) (lf 123710025195735) (lf 3490139)) (node (lf 51129505521691) (lf 1581243) (lf 8121032807) (lf 15301640199)) (node (lf 1351717) (lf 6778560517) (lf 1007699) (lf 15033794604))) (node (node (node (lf 2751537157) (lf 136353669906516) (lf 2751537157) (lf 2751537157)) (lf 102816082649251) (lf 120960574849172) (lf 3211559)) (node (lf 99516071190661) (lf 3557187603) (lf 1013431976714698912) (lf 3309933)) (node (lf 6375596059) (lf 69823350956091) (lf 7315742763) (lf 13892780056)) (node (lf 95119098552483) (lf 565257) (lf 16712130743) (lf 139650057355316))) (node (node (node (lf 647199) (lf 139654620758136) (lf 647199) (lf 647199)) (lf 11611234469) (lf 8120885273) (lf 3178801)) (node (lf 118207768879251) (lf 169328347856916) (lf 1876069) (lf 3473785)) (node (lf 35736342732817) (lf 105015911309487) (lf 1941733) (lf 13892812828)) (node (lf 8412526040113757855876) (lf 1679437) (lf 8523833403) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 14228676692) (lf 1335443) (lf 1335443)) (lf 6715398561535624495238) (lf 1827023) (lf 3195139)) (node (lf 14027071633) (lf 16040452263) (lf 15101305045) (lf 3408193)) (node (lf 1269787) (lf 1107986125593821334) (lf 13208364209916567142438) (lf 12482723847)) (node (lf 8265006124671490523280) (lf 12953460897) (lf 9372022478413690945710) (lf 126455112319016))) (node (node (node (lf 73735) (lf 1835215) (lf 73735) (lf 73735)) (lf 1044928033423917192) (lf 14698569875) (lf 3244303)) (node (lf 46732801155093) (lf 12953460911) (lf 123710025162911) (lf 3514795)) (node (lf 10478164982626875818004) (lf 1532061) (lf 66527500738601) (lf 16644104312)) (node (lf 29140078338083) (lf 125908377247941) (lf 679987) (lf 139649520484396))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 122609976533143) (lf 3375401)) (node (lf 117108525670533) (lf 12282405043) (lf 6913040483) (lf 3309935)) (node (lf 12819112095) (lf 34638576148527) (lf 16040943787) (lf 125354526933016)) (node (lf 125906229436579) (lf 876623) (lf 16577781975) (lf 13893025846))) (node (node (lf 1302673) (lf 1433647) (lf 991257) (lf 3473717)) (node (lf 118209782145171) (lf 12148170917) (lf 13134550210374361710628) (lf 3219847)) (node (lf 88521357631641) (lf 140200551866527) (lf 1941677) (lf 125354795368476)) (node (lf 30239724216359) (lf 5167947789) (lf 2089087) (lf 126456320278586)))) (node (node (node (node (lf 2483101701) (lf 1835203) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 14027432081) (lf 3350935)) (node (lf 1543675923) (lf 26941189365801) (lf 15101304989) (lf 3211591)) (node (lf 102814874558611) (lf 34638576050203) (lf 8781695141208057757862) (lf 1105999)) (node (lf 2886000675) (lf 811075) (lf 15638077617) (lf 100067101294636))) (node (node (node (lf 1122439) (lf 16643981391) (lf 1122439) (lf 1122439)) (lf 32438747504683) (lf 12544200348022960848916) (lf 3211543)) (node (lf 86321931657363) (lf 106114751733905) (lf 8265145767599913156766) (lf 3457381)) (node (lf 14832345237) (lf 1482925) (lf 128108608659625) (lf 94568200896536)) (node (lf 55528357437477) (lf 1630279) (lf 2023603) (lf 12080242740))) (node (node (node (lf 756683911430455428) (lf 15436873830) (lf 756683911430455428) (lf 756683911430455428)) (lf 26941055131661) (lf 1108003719927611542) (lf 3522857)) (node (lf 7822230220957683957892) (lf 12550856883) (lf 6913024035) (lf 3391859)) (node (lf 14966579355) (lf 69823216672815) (lf 59930565189677) (lf 92369446043676)) (node (lf 125906229469349) (lf 1794253) (lf 206716776947816) (lf 126456051843126))) (node (node (lf 1433759) (lf 7449485359) (lf 14832853147) (lf 3408183)) (node (lf 7896026205551422750854) (lf 1499191) (lf 128108474179749) (lf 3408255)) (node (lf 123708011454623) (lf 9371810785588751483038) (lf 69826438291503) (lf 94569274638376)) (node (lf 56628540137507) (lf 15906513101) (lf 14093889002893577273406) (lf 12885549120)))) (node (node (node (node (lf 11074084997) (lf 16643981379) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 5839167571) (lf 3457285)) (node (lf 10403111059) (lf 26941055115281) (lf 14832738461) (lf 3244363)) (node (lf 981886983952621714) (lf 11585104749883086422042) (lf 1908841) (lf 14362001415)) (node (lf 15235063971) (lf 1859779) (lf 130857723101360) (lf 11543371820))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 96218878664867) (lf 120960574963908) (lf 3490077)) (node (lf 117110136283283) (lf 1466419) (lf 123710025212065) (lf 3408231)) (node (lf 2214846487) (lf 1564735) (lf 15638241449) (lf 105563317338136)) (node (lf 29140078338053) (lf 1035941177349128326) (lf 135255098540210) (lf 15033860148))) (node (node (node (lf 95117487743109) (lf 136354743648356) (lf 95117487743109) (lf 95117487743109)) (lf 59926672416805) (lf 8120885333) (lf 3440941)) (node (lf 47832447049751) (lf 12550824083) (lf 15772475619) (lf 3375481)) (node (lf 1318945) (lf 106115691372703) (lf 15906726117) (lf 102265050841116)) (node (lf 6641602578041397330052) (lf 1794243) (lf 16712122600) (lf 12482797626))) (node (node (lf 1187857) (lf 11879702699) (lf 51133398294557) (lf 3359035)) (node (lf 88520954929289) (lf 105015642841255) (lf 1062975421309026468) (lf 10200743943)) (node (lf 123705863938193) (lf 70922862469153) (lf 17114718443) (lf 11274838056)) (node (lf 96218610196643) (lf 15906611405) (lf 140204243271902) (lf 15033958464))))))
set_option maxRecDepth 524288 in
private def p1862648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15fc30046418e6a06ec3a7462b80d618ac37686408d9b01c4037837881d703ac257845288b3103c20584c888a7114c2da84588c631b3431849ab83761ea24d4c2c112ad269e22f884a934b15fc2b1859e8cab195410b49a381ce1152489c30d061603a448949a181da041a4cfc2050615267601480d688eb11d4239845093370d7c1ae807c933307040d9878c932f0b0444d49958a66149c3c748db8a661c1a15bc2b711b5264e1b8837300f926460298092931f104420585a08e23081c2c685148a9f1c4403e424f8a9e093a4c6c1d909f5262e2b685ec9313115c22c842b09710406043801d020201524c3c4cf0a4a25544b484ec930b12742204983891211ea472c30f061a0a34472498189aa135c43848dd83760ba2275c3a309d5195646e865491670804459497f81b60bea4bec3b90a1925ee28485750b3d18b6316806a92f3220c17549778d2219e44ab46218c4219524bac0e7014125ce13f82508ca71b9432949718a6a13ea4b7c0ef061d1a7e34f83d292db05941c2496b8aae21c24b4c6b30ca113ae26784ea92cf03b422b411f83d2085a04fc09f023d259620a84ca92c703b418649618a6e13ea4afc8eb08f1257607f822a82a70804185411f82a6047a43ac4db10e9256e161889a9273136429b8938913b05d444e495981da0c3a4abc1f305f1255629281f3042d22a616088a8929b07cc29582188cd719ac17241e7891225320f0c1e1000e079a4a9c181056e0e424a7c151011a01f24a6c4270889223e0ec83b109f91a6e34d85270ee214b43b784d90a661d5c3b6851f0ece1d94382894d082a1064234846308de1da43b58733084a173c4478515040e253a447c57d0b0a0f94447807d094e05d4262487590ea17b24a6c69b0a4e1dc4296876f0a661d5c3b6851f1299254625685fe929b1d9c3b2870508d2118c23787690ed61ccc21285cf129a0aec156894f80fa12bc0758454929b16842d1857d0ad2223c1f284a70985252e480876e929315fc49e49478ace1dba4a2c57d09be144a4a1c4a7085611424a0c0e900f924fe2e48583095217fa49ec5610b3124ee213843e9273072c27d49378abe136c27c49358192110a34dc5d70d361dd430487610eda24dc3b3876508d2118c3b4876b094e24d249bc4690ed2123c262818508de1cca34dc69b08c61daa15ec2bd055e01f249ac48f0bda158449a469b8d361db249ac56d07c91a6e2e584ad0ece1d9438285ff0c06161c2bf8875098a130c0a7841900f91836306869b07a511e616182e4831f133c276415582aa046a0c5c18b00de063a0abc15708f212e2499c5e7063524c62d485f6925f16942d484ef125b220c17246a38dca1a8a495c35105f524a62e9830c822f045c467463f89ba13ea041c0830711188e311863e86df075c17a436d86da0dbc03e4927895a172c3014925838e08aa491c4ad09892486062891f893a247621284409237181441e49198a82178248bc36b0619245610283670611197e132865f0d450d961b1836500f9244e102807c8bbf171c2ef4911839608ba487c66b0bad1ade27786b70c4219bc176490d89b213e231ec6f10c79242e1c4890991a60bb2483c47d0bd9235615988d4920b17341b9830c92070fec1fc85ec9203159c2f648ff8b92160c30048f383a623ca373c6b70bae188437348fd86820e0247dc3410fd523e634983888783170c2e283c091ef16cc27d48f584020b6418748f3856608ca174c2c105d123c6267852109dd23be0c2810a91db0ba4475c88309dd238610288e106ba0c462db831091d3080416c830891cf0a0c472c14f00f9238e156807c91c30d7418448df8556081411848dd8c4219ba330c6d30cc1236e155807c8d671bc435948d98ace13ea46bc1850209225e2e584548d271a4c44b85d691ab15bc2d1465d8de2197232fc6e50cbd234e333868e8cb31bbc32c480f901e0052468c71d104e01f2467c4290141233613284f10cbe1ad637286b48fc31f8438880149197107c21b48c9891e1efa463c5c11109231625685cb0bfd230e15c85a09183171c2ee48bf8a7a1782445c341111522f633a864e9177138c2df48b98b8a177245bc3510bed22d603583d30c5a1bbc34e48b386160c3c0ac80f49163170c29c85d8910f0e1444382fa915f124422048ad8a7a1762455c48f088122a61a4888991120e0a453c68d0705229621284568cfb1a4c45285f68c4f189c33e46f38dea1bca371c6e50dc5229631386fa8cf31b9433c46738c4e19ca451c42508a122862c984c6913f02ec2148440913b060c03e46d58daa16c231ac2b902e60e4230bc06b0c2e18d244dc1b305c922660e082e4912f189c375456b8ad613ea44ac1bb05c91a9631186a491270b0c1734891807e024a447c483091a0f92446c419098d1af637a86bc91170a740f9838111130be4443c68d0ceb1bd433a41e3800a003c0f148858a82176a097c133025e016c08981110c270004035860f0dde18b2308c0010c261842441c66f11031b4c35b487f8b82176a43ec2c105cd21ee1c088798c4e1a4a43bc36106d60cf243ac48509260f92439c06f00e20dd2438c00107a6184436e869e90df159c336c48f0bd9187630e866c90db106415d85a08cd71b84333c6f10cd50a9603582a50c561bb4333417f82fe05c403e486b8a76082411843e187c20052434c4631095) (ReplayFast.packedGroup 6 0x28f651f8a3d0fcd28fe51f848f0bba16d421f88ab09ea0fec50b411f8c42047a51fca3d0cda1f9a51ec8b908ba1fa251dc2b50cd128e627d84f9005a240c1d94a3785a622ca51ac1d7145528ce1fc850094631a441c047f58fca15942b887f4945f136428c4a2d81b2128438a4a2b8a7e2362147c28d051e1802471c2bb11c528a62ec85390515289e160834905f528960a680f294471824510c90f05cd287e24880c5088128760f989570a1e18cc33d4a1b887e28662208a1780560ed24b2c48d12c925064cd830b061a08344a049d38aae274a50ac2cf061d092e12581a494270b6416d8398942306dc4c346ed86d617343764a0f8b72110a2c5c58b0c01283644d81b30cde18844a64a0b859e0bd2504c5750b31274e26889d2827b0d1409e8384940f0b342118624827b04f418e4a058afe17fa501c69f09a6184214dc29b06960e0a32cc6590c5928062e884e1041614524ffc1ab0c1d206616489568d8f0d442fa43d387a61b1a393c83110321c9c45a49fd885616fa0d4c1a903d6085a0b4c1690c3d27ee237874893f30cec3b443a5904e0e924fbc6eb0bad260e2b388330ada004c004898293eb159c3d4421b85860c7200bc217002e086a4f9c347104527c619883390ec127be19b83390eb127b61ce839f0b7d27ae14d8343070505060a081430bed27a62e085dc8d2b1e14004801300221a524f3c64903f9279619d877293c7240442f43a580120e924b6c34712d927860b283390ed126063fc898093b7224c1a389da8d4f002435349df8b82171c3ed49ab836626aa4eec4150b45276e469838493b30d2c1a6861e93af133c29284ec93ab1aec27749a78ade269a4e9c1b709d92746185830f02b2273e04e80f4939b05943b649cb851a08424e4c84d036e1e924e3c3a309dd271619b8736938707cc4e0c4cf0a19067e0cf85be8feb00243fa481d801220724dfc23909ae066a4dec29f00b209924d3c7a10ada1a2e004868a9307004435049818026004400486d692eb11ac423488b8cce226a32dc0ad05cd0006000865b04791a2e00880130d15208e14e83828feb004c00887e08d4f004c00886a68ddf22c442243a580261bba0dac0b300b60e9402381b50c290d3e1a787f490430cc43df481d8026004436c481b846e184a40bc5c30b8a213a409c4fd09f60fec1d9480f91621d42405c3310ff520260db821c8feb0b240f782f88f6b2154297878a8f3b205441687230c2516262c484df0aa5090616b8241038e08040d285b3061e0c2c074836700fa014c158822a81c702ec07280e3020623cc029807c8f031b6c23386ae8ecb212c233874c8e870b0437882e70e3b199c33b471988c611bc3a5471788de1d3238ac45308aa173c145471389b616fa384c0bb12e90b1616282c70c211c1e027809281c70b7c21480e302320282382c5bd08891bd63ab81bb0edd1bc616082fa8a370b0417c45178a2e16cc28d46ef80221b02372c39908891b76164888a802b1c9400a46db8e021b6a36cc72f0db11b5e38986d68da71c2c36946c18e3a203a357c7210d811aae39586ae8d4f1c1435546a18e521a9a34cc7310d411a5638386988d171c2434a43e58e320f92340c7170d010e6e01e839a878310341e043bd881a0ef2145c40d05150e4e38c868a81c310141c980e087cb1c541f2401380260f92004c00907c9004600883e4802b205c00a46db8e86005236cc82100291b5e3fa80148da71ed400a46c190260052357c81d00291aae3b280148d4f206c00a46a19046005234cc78100291a563ce80148d17202c00a4681901200521efc3df00290e6e1cd8014873b0e7400a43d587aa00521ccc39900290e7e1cf80148c9b1a2c32643d38d560f4a035c6ab00d5000635580008c931b7432446398dba18e2307c6ef0c1d006e34a801a8caf1a5432b46638d2a198a317c6e50c5d186e372861a8c4b1bc431246158de21852332c6f10d0111c635784708c8b1abc34c46198da61862319c6d30d8109f637a827c83371bd40cd45b18db616c2317c6d90b61189636b85b088e31a9c23843d38d420f4a13ec66504f9066e322819a80d718cc035461f8c5e01aa00dc6250035186e30d801a8c33187c00d46158c32006a000c61500011006204840092570e5c4c04875873e21d2388c5c90e2124562138982831f14840c748f385ae24522bdc2c9125515e629f88f283fb00cc0fe41fb806607ea252c4090af50eee2048578809b101c252402f805e0132070c035077500c601880e08c0f0dac303494f881e253a1e0c39b07810ece1cc83b280af00dc02b4055806e015220dc40b083503d601c80f481ef00e407b40f3807203ca108c03b0421083e01d820e842700ec109458f934e210225cc40f097110c61ce8430876b0e641da44e5873e139225dc40f097512de20784b6877b0e6c1de43bf8822163a145c39b077d093e145824e820300dc0804157881e055a4ddc4cf0a1526e61b083908c6318c403546078b9a181a307c60f00012646027822a8d131a54344467f8dea19fa473c08d11cd1b5626e81a48d9303bc186469d8952180a15ac6f50da90aa615a82a900f910061e985790d3a1bbc364402380a6264408684010046018a4dbc5d301e20c324dac4730c0526ce0058039000600dc06b81029363161c2cf49af81da114a2a7c7e50a9d26b62dc85528ddb)) (q (ReplayFast.packedGroup 6 0x2b7441a84cf0aaa102c20888c30a3e0cc43dc82c3038224b427646078aaa0c9c19487f90f72070430387cf14c219bc4408aac8c0f103c208860714a620f441c8521031e18243734add8a762afa56dc6e7031d2b6629f82b9131d2b5e05c80c707252b56234882695a706ec4eb8ad1910611e2567c1bb125a275a566ca9d06ce01f2565c4650ff922f645e8954815f02bc3a949e793ce2762335c5d7058219aa564c2c112fd242e056816512152b1e1a882f8958b02c416243f78b420fdc2cd4ac39102063a520c4ff07f20eca518c55f09f5268e21689a28c572a7418581a505120dda0d5c1b9035618420b5c62b02d520263298a308ac714c440440f3884a228c520815b152a00140794245848a158c2be85528bb31ba42ec4a43891217b251bc5691485038e00580e29453003451b4241801a09021e0c3c114512b0621288aa8497138c1254abf881a104428b46978a761a5a506c2c11419296e0198a5a946f003c51b48e595262392459c00d116528a601e8a288cb70b0c32d49bf859626fa4c8c2b1132113ae29184ea86e317341b849678ba6259a4b8c4d912e121fe29c887e84970b741254709885a1c22353c5d30d4d2a7e2e98a9e94db159c53649f58ade27d2345c7a10d15207641c881c878300f41e0428b807a0a2a3f8ca3d0fe12af62d982890522154a559c6270b611ba62e085c510a61ba422e884895630ca451e4aaf81b200fc0518108850308cc140821290c3031c0ea82f48dd3170437488610f262abc00285c50b8e16d40648a1f80a2291c4efc70f01ed21862e08a1f10c22acc3e385c310ca133c37485c510a6277c2da81f30a4a06ec55887550192110c1d084ef0d620ee455bc6bd13812ace55986e90b6e034c17a4ab38b6a1ba401680290885287e37483b10b82171442985b50886032455b46e98b82171442986e908ca287c3aa4985818a261250fca1f10b52abe55787548dd31704374885a93ff0b9c17280b113fd1ba62e08ab30dd21f1c2e085c510a616dc55e81cf05ea032c55b4abd8b6a123c2f6843f07f60ed2374c8bf0dd12aee02480470c251ba61718ab3001e16d454a86e901a91cc607b810a8dd316d454a80a30b82170c43288610a46171442983b9099e277c1608731107a16dc2d982e70cd21af44e081e90dd2069c0e081a50f5e08fc1218ab9087e0ed41f9889d09952ae6241848d00251ba62da86e8838b0e9c0e284ee956f11943aa4ab38b822acc34c4ab58b6a22aa559c5c10b6a2ac43aa80bb11552ac62e08aaf8b8a11944294a1f8b6a287a556c4cf0a4613b2555c2db0db12aa610485d1145d26460e88990945f14dc51748df91be08141558aa9003e08b21dec03d07792aa6038805511bd2a9e4cd89b700f90d9e16b820506ce0c2a552c5bd08a12a8e27082030a29270629189c09167003c4594aa1876a111254fc42d01de116a4bec523099e25f254ec30f02b20c2a54dc36b0c012a66010822a952f18042ff815d096d2a3e214849b0b7a0bd224dc1c903aa0e72245c88f07622a3c26d849b0916002254ac44308820fe41da4a93807200ec1874371840a0dc41854a91845a007c11848b385b222ca0a9c2d902a52a3e44780cf0b721112546c429013a1112545c209061d2a260d78610950f0d2c2bb85f4950b076411948d983ae2362541c441087e02fc1cc4a8186c6161c3004a7f8822103c2ff4a7d86520cc43f88347100929ee26f857d0a3929e616c820b061d29de02b810a94eb041c00e810a94e70b641cd496f845a02241174767816a02b43a446a785b625ba188c7670d4d0c261888308943710942478a1a94e320e42b68561103927f62e589fc94470f940088013073a0e6c35784ad0b9611424a8c01312a1280e008800901a92546008800907ca0b844f647f589a2280a314c0ed0ba622922c6c5c90b1900be51e87f10c5228f43f884690fce00bc3ee87eb030a1fd453949418ba225022c6c58d06c618023efc0e902151c3e086814d02111a5e1048231021a04240a688e2805f00bc51e87f10a5a1a5c23184690fd21f9c3f584250dd3123c35bc441087e028c1d086b68d2f28f43f881c10f3211a43f387eb0ade19b2314c46f0e7913a610480e18ba20c2a041c6e30bad00be51e87f10e1e1f7c2d684cf09a61fbc511852d12a229c42eb86eb0dd221e4339864505ce0b9405380ad016213a430786970c5203840178167010503861e4846301c1254651e87f10c121fac3f985830b922544539c4630fd129c62d6852f037619ac2eb4a23882616b451e87f10a5a118c23487e90fce1fac212848f0986110425680a314461fca0d8c1b1038a0b143078a6f814e0b9a536c535121929ae0dd84f294d315f426f851494cf160c2e48a658bfe05743004a638a52175a530c2c105c9297e159859a94bb057c1c84a5b83de07ac3094a59874210fa52bc0d1115d29562da844294a7171c4424a51803a00a41174a4f804200b41174a4d8cce0bb23fac425091e131421f8441094e00ac2f689030fea0ed251eca3d0fd5290622b845102b60274079498988a6115c4c485bd02ba26da2f2ca4109f1178e2f185e49497109421f45e58bca22d2524c4df0b7d291e064844300420422522c4890881290e29e84f907e60a162d18599050a0efa4ebc1bb13ad290601683b2912b0b0444a4a3d947a178251fc0af0e85) (ReplayFast.packedGroup 6 0x5e60298179020517ce4d58a730611142e2d285f30a15272e4e58a14961b27cc585c3290fd528ee51d8478961304f458449eb8c120a7441181b3160a0a6c1a6821d010205aa09ec5e7058613b44f5813d02d60d1c042838296130cbc3f54b078ba2082450a80e501da0b3c54e830b15260bd419481c903aa0ddc1cf851d85221472581c6eb10f20cdc1948b030f4d2c1614e8388960727cc3f547ed805e1fb232cc0c10da508f632c823c96030a8c4ec4aff82c2059c30f41ab8356068257ec32b0f4d2bee0058003002906860d082e487f329b41fc8af895e703145794a798ba229e257cca6d0ace0ecc016897095ef01bc0a78103003e015a57ac0b9018e1b62579c0b701821b0208bc2d701ca045a469c1b308f2234c4f94af18392075436c4aef85ea075454a482785b610b40778827014118ae10482cf09c207243154ad589c22b5248fc0d1123d2bb605f80d313d9291e0e087a689fb03b43148a47073500ae01584fc95bf00240098ade95d71054261456b8ace15aa574c20906112b9e1d8893495cb06040b9807c95c7043422180211529297e29d8a5e95c312cc2ff456b8a6a29b42cc859b12060246048841a83b307640e586d883a7074c2b54adf80221b6a350c0090022004c35048e38012238a56ec1790206030405b86d890d7222443549918e5e0c3c184883d140524964c882b1124a1b6256cc4ad0516114a56bc5990122166a56ac20b0a312b3e5498839106924461008910959b01c40c6483d80a229d4084883d005208aa563c90310391b2650186c90db12b1624289008a3b0ef428e448d890612324b4c53b12d12afe2b284fe955716ec10485191522239a29bc53709b2223c55585be9573126453f4aab8412239c5174a73840a01f2473c2db14e5123624688e7001200441cd88a2954f002400880130d5d181e24784250b7e181c5254a7f8022002400980148827104c2cf43af87620ebc1f2801100260e6251fc011002600243554a23893215c42f64a17893212242bf881c922f160c462489785ae245a09ac4ad084a123c56088970fca131404e813501a9284624984851039280e16c8aaa93f300e401e8456896b20e43018601096a27062c3807c935700e401d83089337210424b876893270cec3d1498f8b0614524c4c53d0bb1261e4fc87a292d3160c28b4963891e1ee24a8c4270d2903ce21280f308ad25064cc89ab0eed24b62dc843909fd246e27a85ec9227074c26c856a80f301e456642b780f20ada473c0791571239603c8a0291c701e451148c380f22542454c079154d122e03c848a914f01e44c4469780f21a5a44ec0791281222603c88e2801301e4004401180f20042071c07901c5090603c8240802701e4009487580f2266a41ec07911cd20e603c899286db01e41b6436580f20d9241ac07912250aa603c82a8906701e447242bd80f20af2417c07910e920ae03c889c80fb01e403e417f80f205fa413c15708a91fe648087b88fcb10fc01584408f9f122424c881c8f7310fc2208903142d1e8604580910461091626f82448f0b0ccc3d64747865e1fc2309c96909dd181e220802b1425144e423849d0ee513de24e848909320c42276c3470709104616b830e881f0d041c1440b8ba60b5c4b1439381b628fa107c1930c25068656282ec831f10a41ce407b8342083a03cc0790ff220bc03d818f117211944154079831e01e42058411072615042cc4393831e0e4c46087ce8727063c208840b00f2166429c88350b3e0a543c284ed1066103c1c981f3105e22e441583b913821b0c264887902be0e02276c18f0822102c03c853d0b311166072830e881b174c4b14393881e10441c943dd888a13dc01683b487b70b24563407980f2063e41c882f0816103c56a848f098501ee3a3818508b101e61ed83dd130601e42aa856f00f6230429c87cf106a1e84206818f06620a743fc440d8f720b045674393867e0d2448d418f8f9e28443d0407b8f4206dc10a8555081610442d082950bbe1f3c03d8987106901ee206807b0822170c2898abf09c2083a03cc56f0f0a246441c87a10aaa102c20880790ff20ae456c85a1106614ec41a86070fca0cc43dc81c1058624b40c7407989da246441c83db07ba260c1bd87a10aaa01e41c988270f7101e603d8079081e104441e8a7f0c0a2b842e483750c0e20d2413c1c103d2182437388350a7608244c787cf052a22a21c9c88906f61554206840f0a76088c41a860711861f3c167820105ea229c1c980bf153e209c22e882a914f034c063882708d61d1a444c98f052a087c4538a7f1112103403d84110b760b3c16985130425222641e860906f607a403d807905ea0ca43f28377068e22243e78201061a02741c980d315a922261648888914f087c14a837b03d201ec03c840f082216dc17a83290fca2b5c3e7837506820b2430282f9107a19d430488a695af174c100882b08ce2b5c3a34adb85820d2417c44ed8f422b7441a83db07ba260c30384ec95872b0c33746e78a422b6a276c7e50dce2b7441a855509da1ee448c883911861f3c1678ae115be20f2570c5cd14fd2b7e03d80790bde0ddc18585d308c620aa461c5210fca1fe403d8079081e104417b82c906820dd4302883d0bce18242eb86df0dd61b8433f88790d660c6c1c18255031d13b626781c10a462b4427646e78fca))) (q (q (ReplayFast.packedGroup 6 0x2b6c1968a3d0bce0b241ed86770cf619943598625140e18cc18d84eb09de06f41ca89c3137609e42a381ad006a000256dc8b908ba1e92528c8c1149f22e422e87d292ab133c14e81b70c26255251bc45d0e95275622e803092e711fc21b490987b228da0b4c4650f79050e0a1816a82c7058c0b444a3894600c20cbc31b032e07ea08fc13f012d011614e890903660cfc176830b023e19ba00dc05b0386011400d89d4803b007411546c98ba6054c364425b8746133c33286b304b60c6a490c81d092617b228ec2090a7617443978a5114060c3c54e80fd10d511de49082f516460b3c17a81dd039e11dc108807100ae147223bc0e5059e0bd419c8a15061216d457b80a1120211dc08e42f18a760cdc19480b915ea0bc456d8203034a08b4534897285030a04527425b89d6096c27748f590c6147c291885f0ace13e4417898d07660f6420a828489f314fc2b3882f09f1196639785d301da259c4c888f5085a0e74102882b14e902de05b865895b7138443089ec957f174458383290c562bd2537c8c110c62916537893893f30b3c2e980ed163227e447a8afc870f059c1c34a2b8bce0ca43f84a1f8b66154a4fcc2cf0ba603b458c8967160223d406380b907390e1e15083869273117442849218ace20bc06380b9164613fc520898b0765244e0eb88eb8ace20bc51548bd95e21e42447c3c7086d0fae2f7837b07d518fe0e7863e910f10b40778454904f012c299821c86270c4c2e885d3109d16762b3853f0b391bc614e856287f3174c41343eb811a0faa1f8c3f912010fae235874c858b0b14172415787d60fc204bc0190de2025c0ab408d811a216a2c7c8eb14c1083e0248a5a832722f44ab415787060e1428d808504e6083a09ec5bb05e90236134808d12322162046c13d0faa09a40ab87bf06521fac16487ff0b1e032c1a48609011a064c0e4810d0212057c06c888683271c940658a8f05aa0b4c50f801482af09a448c8859027a1f543ff82e304d2055c447876d0326147c293852d10ae2154489833c911f21642c7892110d1055e42c87ff027a1f542c7872504d20cbc3b681930a3e149c296885710aa13642b3888f127200540ab88688327182416083490bae19ac36f86eb0cea21e433986f115b60e0c1c282e7012e064c1398161010a02c43ce47098ada0a6a2c7c26912322cba288c2d501720bd225cc4db157d126e2138a4482af109416f80e702ae1c220a8c0cb0392126c2148aee811b032c2128921088611042448b0302a212e42c785b705a62a9422a89f9073203fc0ea808d04560a2c28882328b1f072424d44b98016163a0a8c15109712bbe17a81d715dd2c0e065810d020e00dc02881c901ce2caa46cc53b11b1286650c8a4a836318b430f81b103410236086870f011a0632518c0510211236626c88d891ef136c518415782ae1c522c7c42d01ce1c52134c58f04d21efc06588f7143b17742f085b70b6a14f459648f784d21efc1c487ff10b218243c5813d0faa0d2441186910dc62c0a14dc56114fd09a609e87d505821ffc3c58349053622c442b89a90cee19ec333862116621e9c2b7889510aa22b429e85c511ee09a4425859b0aea14ac1dc8a1c966307cc14e81b30a56085a14dc7ff0f16216414d86091605163e420858f11722cbe5848858965b2b3417a4a2d945a17da595c2d307312ca627083e985ba16fa048c0910b350f4e1f483d2964f107c2118030964b15841d249a78ac2269a4ddc1f313752ba60f983da837b06f45744b23839e077436c467d8cfa208a2aec1cf03ba1aaa1e9c3d30ab92a962db8aa49573122455c4b2183e625f258fc0b510f9009e01383b4963b0ce43df4b1b932a14ac43143f187e213ca574c3ad09dd2b3654a802d088504f609e885a94f3070417648a7859e072428e849a8393014401b80cb05ea07240eb818f1529126e065810905ea218401c81c909360e64221451d81720394084413d827a294c28e458f88ba212a28ec13d0e4a216457485d10412229c28e858f163629e45664b1b8e4a031434b4acd959a042a53cc0e910d5147610485d10e4a01440298a7901ca03a400a807d0a3a054a53cc5d114f20c3c16d8014961311a44204ae990b22c6c434451d89c21472453c2090ba203b445386a715d223d441e839a959b10445668308960300e401d807300ea26ac208837694770b0c51d413d918204f2453c0ed114d04f609e885710b22c245808868961321643df87ff0c121e2c14d8b038a66175a14dc7ff10b218243c58723102a20b407c86df0dd619fc43c867305362c243b64b01859e17440768b19114e29e457ec0b9018e0e6a537c2cf01da2c6453c8af493d721e4339829a921306cc484882287130cdc3d3413d8ffe2164304878b0e46205441680f907121fac09e87bf14c61824581413d8c12298c36f86eb0cfe21e4339829b02790e263c5838906521efa1c4c6090a521c8c40a882d01f2298c37588790ce6195c14d876d13d62bf214dc29b035706ac1638a6e85370a6c57f838516020e2258dc5d301da0a2c4534b198ba603b40848107010e20ca58bc62f0d05239e2de88e712cd2c560e3822b054e0ac403e4acd829e2b341bb4b13840a08aa588c1c903aa0052587c3850706021414c816a94e70cbc3b6416f8392075436040c180a203040bc810302de01f2372c39d0dc9) (ReplayFast.packedGroup 6 0x28e2026c5d104121a5c0298078806b031c0ee82f4806700d4019850c80631fd40d687c5029606b40de886307d60cdc3d683290fe20ce43b98a2b106e207c397872d0ea617bc1bd80310f2214ec55f87d90592013414a82a106fe0a6402e86830cf215ec1ed80d903d208b411882f3117a014c035813b01be01f442885850b9e16844d184c1020d01ae318806b0c76192c054405d859224cc18e82390476095c0898111022a01ac30f88b50c9618442408197016619dc31e8132809b06b419487f106f617bc3a988630f222afc3ec82c911b2217c19b87ad06721dcc5158837103e1cbc396804d0d061a1433f86650cf2198434686f70af60f6c1c080d902be0584087823703ea09ec2fd805d012a037445e88510b9e0bc4083405d906e207c396805d0386183c31b89d480bb0984131805d00b6155c308860f0d3e18dc251410f82c22bfc31c864901532c9c0fd81990c5d01361648933063a08dc11c823b0226044408a804d0702059c57f8125116a19243088559032e070c13286610cf501361648933047208dc34686910cea065c323864b0c1e01ac059805b03860eb4021861a806306b443183370f5a0ca43f883390ee628ac41b881f0e5a1d4c14e8a450fb20b24018853509b2159c536863f09f60e8457a81a716460bbc04a804d12660c7411b8239021e02a433b86750d1a0e040af8aff024604943088615007e0432054c57b07b603640f480a10b6a10bc5348ac6809b0a74341867f0cf21a342bd83db070203640af816102ce040c52d803f0166016c30d4031859206b43d6829d106e207c396885f024e1a0c343867f0cca19e435186230d1a1bdc2bd834f070205840b38aff0c6201ac31c86a90d9e2c9c31784d1077617ec01881130152037409883a908fe0132018c44b0061049e0d687ad10be06dc164829d106e207c3968933063a08dc11c823b0226044408a81f10b5606d40b38aff0246049c09288b50c220eac2ac865f086d06d63d6829d106e207c1c0868d0d1e1a4433a865307b6158c0da820e83e30b2418e8111022624cc11c81ad10be06dc14e8837103e1cb40f8838102ce097a0f8c2c9103e1cb4346868f0cea0ad42bd8b270c6e06d430741bd835a0fac19b87ad06521fc419c8773145620dc40f872d0ea606f43ec82c903e21e44489885f099e148c1d1825b0cee15ec1ed81f903ee09f434186b50c5e13bc27584210846070c2ac896a84fb096c3478933063a044c088828d0702059c57f827d03861842146c4cf0542096431884eb0c761ac459382b483e30ca43f882c9066e1eb419c8773145620dc40f872d12ae1b7433b866512660c7411b823902262bfc0da8610837b06b42f7837b037a1e444fc8938837b06b41f583370f5a10cc2818215051a217c0db8525099e271c19b87ad053a1ac435d887b06521fc419b87ad053a07c433f82150a060ce43b98a2b106e207c396843302c2059c146885f099e14940db825f0b5e0b2c16681bc851b0b3c194847684fb133c12f41f1846e07c42bb827c837b06dc30f861101660eb402d81bd119a1ae42ac85570d4a25cc45a425f92660c7411b82390476044c08a81250c5a183c45a83ab0ab223320a5c1ad0f8a1fd414687d904be06b419487f105920cdc3d683390ee628ac41b881f0e5a052c326868d070e0e141c181610532185c03586ad0da2192c1e886fb0c4e1a240cb43d18bea17dc1dd83d10a9615240268933083e2c5a326c2c90cea19fc37983db126617d413d854b032e0eec200c64d0da1052e16489f30d1a1a3c33a867f0de618f42bd83db069e24cc18e85f50bee052c0f5854b022604541dd84010d961b44240805d0c22185c05981670265097e0d683eb06521fc416483370f5a0ce43b98a2b106e1cb446587911226217c267825b0a460e8c34786770dee0e141c1857b150e050457f8639164e0ad435884eb04be13ba465c2c912ee27ca243c48710390a360d687530f8a0fac2f7837b059e232c4f68a6f01da10342e98a15051a0ddc14580ea94df06b449c49ed8a0629ba465c1ad06521f123fac1ad14fa1f122f1c5d1151511c6004801313d9065e16485e7032e0f6a1d4c1610752178c45a842108e10ea63fa86170d5a0ea445a47f588420e8c21b43a9809a0ea4465414386521ec2055c385070602140a1401b8156006a303c5d30c0d01e616b807888071734567425b8a46096a178c88505e1006e1d3801a87a7100c1e94397872e1fd2315c5d10c5520f6001883c8a6f174429b44fd884a13f225ac5cd096901e654980788183000c0604aab801a2c5208bc5b71555030e05e8116816f030c05b48878ba6221a56ac21516352ae62478ab89563172c5704a518b82180244bc5cd112d27d62e88ad487fb139c4fa402787fa009a03dc28700f528f6029822a947317444314959858e0b9a37cc9eb13ed03c601c80f100f904c6240805d0261047e36f86eb0cea21e43398a27070a21f408f8a608107020c37c45738ba625620e9c573105e074a503c32f0ed5270e2358738835b24640d688b908ba1e2238ec9a90e3a22520b5c3a3053a158c2ac8381009204fc0b588b5016a25ca4ddc493131506b61f58433035a189629e8567105e28e20d6c1ad0a8f177422e8816835b06b45284395853a06dc0c982c9156106b60d688b908ba21320d6c52b03e60d241d184cf12aa)) (q (ReplayFast.packedGroup 6 0x6f60de832901d603e4247832f0cda258c21484270ada15841f288e50012004c37241bd835a06e20d5c5bf05be0e6a0ccc031068e1fc445f8349033206ac0de8a530fa906f64b185b5110906ae0d6834914a61f420ccc8b9035606641948169035a0df44cc81b9065e07bc23281bc83df1e2c247866d0f7215b42b08950837b012c426876b0ac602b452686508373119441f4199833206ae232832d0f490666194846504a61e243de89c9053a242c50340f1842a178c104853b01de03c445e896e82d7059405689da8257133c09541578de619d42f38a2d0af5049e3f28a82817b1244457843f0fca02f41cc40f38b8a03ca075c4651095012601383b507f609b2018c0310ea601242f7837b011a123c4808031009217bc1bd8753011a031e24787b90cda109c5384079805a0e62024c07900621f142f7837b0ea6023441b872d108e031c2b3882f0092069c47584ff12e21e441d08863036606e43d6832d06761fc43b983470bce0b0c05a88930cd219c433986750cfe1bcc35289a9063a1f6408a811301d616c421b8481125503ae423841d083e03ac42840498062031c2f7837b0ea602342b3882f009214fc27c898d07660f6420a859902ae0a12024c03100f21f1442381270cd219d40638791009205ac3ec89a907e2218a0b5c049006201e43e287530bde0dec0468847024e031c2b3816b120e16ac2d2866f0c4219c435286690de6211c22e885107e22404431828b15aa125c4d78773094202d42fd84370a0a0f1c10c416b818e159c48380310ea6031c0d5885102d6259c1f8828a82d700c403c87c50ea617bc1bd808d108e049c33786210ce21a94063841d03320fc448087f115aa125c19687730f5a02d414e8437078e0872075c0ed0ba6159c4b384550516128429a8af90bf610545044049806201e43e28847024e19bc31086710d4a031c41b872d103e0d1c3f8832d065e1eb41f889010ee60a744318ad508fa02d410e8217008e01240f689d90c22108c44740c7806201e43e285ef06f61d4c04680c710c603ac3c8853b10be1cbc0b581c10f5a15bc46a8a5f083210542be858500fa20744158485095613120b5c0310ea601e43e285ef06f6023442380c701d61e4402e87d90692218c29d872f024e19a433a86f30a3607a40b584cd0b4a24e42e78a690a2a15d42c281570bf620ac20a84a1103a121426241b58b2617b20b5c07900621f143a985ef06f6023442381270cd219d406380eb0f2201743ec8a2701b20d2428d81e90cde220433886a50de6217c1d188630a7613c42aa81ab10a2173c53481b502d61dcc05a8907086d06d6397841d0b4e1c5425084a7095e17ec40e88890aea0fda0d5c031032f1174423416b806201e43e281990e8d0176431853b0e5e017428e82090d2e264402880ed01ca0ef44fa86d882af1cbc2be85851056284426540eb806201e43e2884710be06ec093861d0d2219bc44086210ce21a94334867f0cea20dc396881f0a620e8c49784f3036a16b42d584d109a603ac3ec83490a36289c0f7816b0f5a0cb43f8831d0636026c0a2819681d700c442f80790f8a1d4c2f7837b011a211c29881bb074606d426984d10b5616b4093866f110213cc2aa892f0c3a1a4431086710d4a191433486f30cfe031c431872f106e1cb440f82f700ba24e407681bd0f5a0cb43f88347063a03ac1db89e509a216ac1d181bb0a6213cc05a8115022610dc1e981570792011c1cb40eb8e5e259c4d780eb035610b415481e9041608342f686d9043220ac03e84bd00be22420dec3a30a620a742b18217007e01240de838102be0414051843708fa132c2628419094212bc03e85fb04de0eec20081fc837b0d2c4f341ab928629ec49040c78062217c0de87d90bde00c403c87c50ea6211c28184cf03560dec046872f051623d41d1845d0b1e21440e080eb0f5a2224063866910fa02d44f240c78062211c2b780790f8a17bc1bd8753011a0d2433a86bd0de6146c51380d908a612840fa85090bf6179c06383c503e107d622985750b3e12f42f641f18ade21f4338864503e2141c2fd85e7065a1fc20f8c509079215d420941bd8062217c01887530356140c42385ef06f602341458659127106d62778883024d06ae01880790f8a211c3c881bb0a4a133c093866f1102271a0ccc5e71475049e23c82ed018f1fc405a832f0ee500c60638031024e17bc1bd886f0119049e06381270061065e0cb821d053a0a8c11e4197808e083a095ca3b083a1ada093c37b0bde0234092c48f0bba16d43dc403186f617bc0638031011a18940d688c10fa2210c0938349035a033e44a86690cea26a4377403180f200c43dd40c780f2031c39c88bf035a1d24067848f0e99033e407874f042a19043a287410dfe17b42aa89d715a61aec39e88790ce6198c197832d05da1ccc39b81ab053a26f413289d902560e02059c0bd019e1b6a054c4cf1566255a03cc2e3006217bc1bd80b300f2211c06580a880f302cc09280788297014454a413b956a1772092c0cb143901e6171803100f20494093c9190f0d04963e883490bba170c42288bf10860e54087c3370f4502ce03c87530166031e48c87348167203c39d83490bc214f43a78395138901e6171803100f2230442380cb0bde0dec054c08d091e126c53885ec80f323043a9406b81a602fc36d405d8b8e) (q (ReplayFast.packedGroup 6 0x4240ee818300ad01862e2845d0ff9011601882a30e9a182438087450e821bfc08f848f02ae175c37580610e6a011439989eb0e7203ac059860700d6082c16785d113a10116030803105461d340ab811f0ba20114059cac10e31011639a80310c12175c37586730546028c05980d105b21ce444980450e7a0cac39b406180620a8c3a6860902ae175c3758673023e17443808719084a2b0405182cb00c202f439c88930e790b2e38082a30e9a123c0188719084a1f9408f8a4b14262b0423182090c12055c2eb86eb0ce61b7c37985d10a060dec2f782cb001e13841f4862b01a90b2e05182a3084a00c4304870115061b6c39c809d110e0c4c25082e7067e24c20abc2a3023e00c416587190a5a109429b874e823f1c04018873b06921c6430482a30e9a0b3436f842502ae1cf42e787450e821bfc5608b2900d6047c39c42cd806218242eb874d054600c4296886f0e9d0b2e2998734854706b43a440e185ae038212bc5cd04ad051e1aa831d028e17da147c2c31131096e167836e824f10a412d848f024d063e17781dd039e063c389428986420a24126427986a60c6c13c85f4851b14ec2e4898e850316d4247843e84ef12a4242888c84c70804555425b87f21d92111c2ad051e08aa0eac021050106ae4ef810882e30d0440c40f5829a03d2095c18315ca0232078c3b90a4e1432030c42514ad013e235804f00c203c43c385ef0dd215bc2f6866d1486126434a857f140a29440ae88b9096d03c64638061809e11ac423856f0cda2162027c04f118204aa027c12b00c21e44078846b108e013c42c85cd0cda21dc34e8a70809f11ac423837b01f20b3c2e6872f14522bb454782f503ae07540b8844109361f3c027825b140905c624789bb1541053e104896881e30184095879108d6211c2e680f110ee23fc3008a1704c503c639784b5057601c421285cd059e16fc07882630f9e17ac2bf84e30b362bb417a8af104461a9a095c12b0f2211ac3c385ef131207ba095c8c7025504d60e5822c82570dec42c80ef03550186235812b00c20cbc19c87f114a61e1c3bc849d058617b42aa89010f1a2504172866f11022ab443f878e80c304ac42c846b108e19b439781ff14e2158403884a900c104ae0a785ef0256066c3bd412b829e0ce413b849d065e1fc4480813505920d0424e827d0bde1ba41bd8171025504d619c81350f7d09f621287b8826b03e409a816884ef053c19c846b0bde1ba41bd81711081053e3d6814f10b109ce0e08a60829f11ac09085130fb20dec1978339029e1fc43e2885106822b2433b866714c207044f1426d83822ab20f6c6e90bb9066e2a085d882ff07b40cd40618e5e05fc03084871119013e16783710b9a1cbc4da830d0c0618040ad857f00fa013c25b42638b9a17b4480856114e210ac259847b0c060c8c0aa800f05b613944fe41ff8b9a07fa130c5610b11097e22f87d2829f053c2f640ef924e12b42e585ff0522281448b89bb04be0dd40ac828b08b616f421580ee84bf26ec2e584ad140a249c22488e3090a10ac191847a84b70dcc25b4171892e17b4197820d0ac2096c46181710952098434e414f8b96249c256825f029e09862ff829106e9096e24b85ed065e08342b088c30952096a12fc5cb095a096e45085fe84b3053c1ba41ff907207fa12bc36b061509562af84db0b7e154c218800f049908f64818571121908e62b68310841f0cbc3f4420d8ada127c2f641fb91f61f52077c3e501dd062e19c89cc81df0044238404f859e24a4077804e819b20a40fd406182fe1254446404f936e085440e86c9117a222420b8061009e0bd404980cd031507fe3018601096227020fdc8110e3e22d20fcc2cb047224ca0f8c1ff0349074e4ee81a18bca13ea0a0c9130a7e074c19e404d835a01343b48993006206b4026876906721eec421871b104a07c430481c10a5a175c36f86eb0de621e43398140809b06b43a481f103f200c4421880d0e36209430481a10f460cdc3dd852d0bae013408f87d0809b1e1c412871b0f76048401886090bae1b7c37586bd0de621e43398383070a057c0b3816113660a9413982770bea17e42d485e70a160b9c0178845014601320d0c8430062203438d88250c1208343dd81c103421bac0fd41a190f219cc1c1838503420a6457f420d90860ca43f3820d0fa20b242f380310c1214b42eb86df0dd61b8433f864d10f21acc499838304aa0964556420d8f0e00c42f7837b13f206f20fcc031035a210c406871b104a07c4304852f03f2175c3dd86eb10f2208c08741fd86521d7a0a0cb0f070a0b942d4814083f714b42eb41f98062182429786f883eb002c00186da83e306b419f83490fa20d1c3f380310e92102c0dec463107d06b62348030817b2ca405e40eb8b72138409340c781b61d0a018c0eb10b206b40758031018e2162018c0eb12ea00c20dcc04b03e106b607580310ace11ac3368846835711944284199965206aa095c84b10aa1f5419d897f0f4e19dc0e0866714c103ae48c88b9006204ac075886f0c4904ae0cc8031037a1fc40d6812b03de1e1a095c0eb03ea06b42f381b9091e22c4232812a83ef06ec23c412b909a1ef442781bb0a6204aa0fac1f506720cdc0f7804b03ee0594232884d03e21e920fbc4650ed507d60d687871086012c19b87a313c207c614e88090ac5) (ReplayFast.packedGroup 6 0x2a8c05944718bc602ca22dc4e90165112e55480b288672ca405943f187e202ca20ec8d90165105e2818ad488272be40594411949202ca205c56b0165045e08b80b2880321ac05943f9922e02ca1fbc9f50165091612280b287df29ec05943eb8b1a02ca142c50305090fa634b80b287cb29a405943d392e202ca1e8c8ff01650f2653680b28783299c05943bf8a0624221ddc89d01650ee650080b2876f162405943ad916202ca1d5c50313290ea638880b2840f081c0594203840602ca105c20b01650e5e2c280b2872b15f4059438789c202ca104c20901650dfe2e480b286fb173c05943738b8602ca1b8c53b01650dbe281854286d7174405942118a060842109c50304250cbe28b80b28657145405943238a3202ca189c58301650a2e26f80b283eb136405941058a060a2a077c535016501d629c80b280e700ec45c872e80db00ec1b8403d858222640e08ac2807700ec1b7803c807700f4001800b001a00ec392848f0d8201b436b86090d3215fc462836a80db0cc4006800b00061c94247806c807b0034001800b007a0054242849307c900f6392837d007a00e4229898b094e0f92036c06d0d82035c23680ef0e0101b6006800300160054197806d001a000c00587e1059207d408280a300760bdc03a8073066a0ce436b83750e1618241a088930d3219a449386750e4225fc380845f15e507d6006817d08de07d2082c03b00da0bdc03a8073006e0034001803900160cbc19a86d706ea182434c8927020a1e0209fc13f070903be01b803911ad00ee0068003001600ec23486c0807700ec375867300da03bc231846f0e421c0456080cb014621f4385403b8bae00f401d83230a4e14b4231872b0e521c842e78a2e80db1c3403a8313062a01b42e6807306560ddc4d5432b86561c3403685c70e5e174c006800300161e02036c70d00ea01cc036803b00720dc4187837311a200f401c88a506fb118c39043738e1a000c235870108be239c39043718bba1cba1b5c45f0e410cae01b80390216061439243138e1a01d4039806d0a9e0c4c01c803b08210c8e46d85d686271c342e385d30e42118c3974125835a1b02077c00d15f502ce42b83130166218c0778125108903be059854710c502ce1898323109e02cc22e88448167215c24780b301de200c0c2896506d619b2191c31308d22114059885701de200c0c2848f0996292c1f98a1a86270c8c427831311720cac431432388ba0c8a1b7c5610bd903be07788570cda123c4dd890106d7158451f8359884e1ee2077c0ef065711a442241db8b0e23120e9c291077d02ce059835910c507362b3882f03a502ce2ea80b3039a200a059c8570ea202cc3e181db108a23043eb83270fde17742da88170dd222ac06d835101461d0a000c5e7000109de21e810c84ab0d44326417b857226e42e6817a83ff01445424135840204d20e6c32b0bb902ce1988803016603be018886513d2218a059c331100602cc42b81cd108a06b443280ef08be213a0e6c36b1582118c42741278bce22da08dc06f01121cc205cc5cb0c0102ce19880b9108a11ac3a880b30b9a215c46082cf0e56046c4dd81ff083201c4037818304ee28fc37685610afe25242cf8337111209542a1411b81da2b6205cc31301660ce442b82cf091e17b4194856d0ac228fc2e684a90d3a109c08d40b3839a02cc2358845017e230443180f9001e1cac09340b3839a219442b88030ea202cc026848f113d02ce0e6875101ca02e442b82cf04b602ca0e6c865100607340d68844839b230443181cd06d7032c1acc46f0ea1073646088631006219430482cf06d61d4417a88a7039a15743c787ab10ba14bc2eb86eb10f227cc1ac436b9182218c42b8ac108ce213a1acc3290fdd046e2df8373122a1394007811a86af0b3c00780e513960c321a5c2d9040228f420141db88d61d420e6c1db039a1aaa195c86300621ba2191c845062721bc42b40a5814a2562178c4d912c10ad616185e705690ba629d811709d10b7e21680e708ad04f61d881dd027a13fa166c38d060e041a125c5e7063a24cc08881131035033e48c802f019e22fc42140cf819e07be19887ba83c329d453b417b95022b92067c7871182033c3e8409987ea106a017c8b90bba23042f085b50a7a0084065802f12c61f52017c8b9118217742da85e10a7a008405d80c90146026437485b70b6622c40bd843f03de21743c786ab0f861dc446e82c10cd219d433f851b03d20ccc24c848903c2004c0d2824b046a24cc01741ef8bba16d445c85e10a7a2304010817b087e0b34464871d03dd0b364b1885482f7032448183b480432a54221800500410266062817b15c501160228750800309e400c8933063a17d42a5819501320002165c007039e2902132c0fb013a289210cc71d0e9d06ae1f28013001200441cc839d087d055e2ac826507de13ca09dc5e70d8d037626783a30a62184c4a64061923222c440185e10a7a200403088b90ffa23043be87b3037614ac3e5846503e62c8439f80dd0d85018603085dd0e7e1714565411f8bde2622079c4ad1409037616086730c4e195c17482fd155e0862068c3b90a5607cc16082e50cd219bc33a86bd0c42255c17e850d129a0d641ab80dd09ae2aea05ec3c101e5008601081aa80c301843fd80cb13d204ec046406180c21772059c2f5020e))))) (q (q (q (ReplayFast.packedGroup 6 0x34442c8723102a20b407c80990f16010c04d86690ce219fc311814503020cfc1b0835b07aa216c3f5807f0bce0b0c18e831b03f20cd411b823b0eda092c0888115016218c445a864307ce05b414d8907025d06062068868828b0b6416d84fd10d1026e4ad8242808702443d380d109ae022c04c878b0faa0b0444d80d109ae022c04880990f161c2406888590cd219d426b808b0ffe060419387eb069e02443d3866f0cc2188433f82c103661c8c40a882d04920f6c2bd83510bce07ac499831d046a08ec04d814504ee29fc1f383350eda0454438860d116a1b144de8043053e156c297821c84ef0a2c1ca85528493216c2f6837f07d60c4c55c8a9705160edc26081a30499060616080910f4e06cc068885901161ffc391882d0a5207cc0c08217053e0a5c44d86690cce19d4370895705fa298c0a486170dfa182c1ed8243864e1faa0c0c88b0ca102663d387ff10b206041d0809914fe0ebc1fd83f310aa070415c85a3064e0dc43f58ad111e102663ff809905c5083603c8a988133060404c82430fa902663ff820d087a10e42f5809902960a4c13b810909460e3c0728205049201e41154099887210f426d8ae7092a16fc1668098852710e421e814b04ee128c1c6838f040a1604149420d87b20832121c3d9041a060442c87a706761ffc121809992a602644a982b90c6a0c1c2cf424385ee10e421e832707160e3413b810700a6052c0ac809906c60de4148859c83031e9c3ff885904862ae40c087d506020cfc1ae833b020a21a4212844301461d0c06c832707c2115c0ae85cb157a0de21aec2e315710c0655c830105c70dc41714301957206043ea830105820cec43484250886028c05d80c910fa005433486bd12a602641ae8855099e13341e182b912f50d760e584b8867715542b2803d10a90c1e2c0807286032ae4293851f05c70ae42b083950b35092e0fc824a8303060455c84430176032400a84e305b216fc171835d07aa0c1c251805302150b8e47480e901f60adc1c841818b7a16d421d8181021a014c1ea8322830316d42de84a303020d7419142439316083614d85ec8173128c085409181160ccc3ff408b89ae0344048878b10b2022c2aa856f0ace15842b6829b0f4e21543da89411572109c21f86b7074216b453588831135022e3c5837b10b20b8c05c808b0f4e083442d83d10bda2ae424e833d06420982045c8590f1602e41bd832d0fd6090c42d837f06260f441e085ed14862a5c1548ab9093210942cf84110836022c439808f0e2e0c04085424390b217bc27584e881731c8c40a882d0172090c3048a630dd627ac274424390b617b45218ab90afe090c2e68a97020a18a438b424390b617b455c857f01720cb43f5833b0eda1f5426881fb0cee1c74333885508f2196c26d81a70e9a154c4968ae70486041443480150b960b7a05cc52906f60b8c3d3829d0366083442d85ed01722ae419e857f096e1f544cb81f30ca912de2e68a9a841b06cc14e837b0bde182404688d30e9a1fac4858a728123034442c84d709c212dc3d380910eda02e624e85ed1202083414d8855084e133c0e085210d6d024625b837b05c6048419e8121096e1e9c1bd8717011a17bc0488855099e070429080b9157217b42b6829b084e1ada05cc37b011a17bc04888550a4212dc3d381c1099e0b8c2b0857f020a02e443b83210faa154c4d6858f0b66138c1d0886905be24d400a40b9817221a2048c85b0ace14fc4808a23157225242bf80908a0714844878a78896f0cb419d876d056615bc1bd87eb09d617b45218ab9093226942bf8105083601c403784b70a061c5a25bca97096e17341ba86048a0702e4314887289d70dec42d808d0c1205ac3a644e181a21382274c33b0ed9139638b885889c30dec42c84e110d21c5c1be84df011913861bd856d053613841898ab110d113860468716868b0d140b0838489bf0c4c1b886010bfe166c56b815d06ca0a0c1b6837488170c4c20544d987aa0e4226bc0d1165d04fe0748308812f04fc04b44d18faa07ec4d444cd8666291c47642dd864e1fc2068c1ed0baa00c43ff83330f4e1c8c40a882d0bba171c1b985c50faa212c48c878b036603420f8c2dd048e07c2260c42506fa16fa0bdc1c10dcd000e001817a8257000c095418f8006063a03cc00300f103ae00180ea896b000c54744ab80061b92251c00315c910060018400893f000c25a42b780060ada24dc00311510fa600183e8892b000c50943bb80060eea243c00311110e660018398873f000c1cf43df80060f7a1cec00307390f86001871487ab000c43a436d800620e21b2c00306d90d8e00183648647000c41a42a980060aa215ec00305790496001894e80fb000c4154073800601f2036c8e701da29d201dc00307aa0f7c1f08039024900de001846b0d820f8455c803680732ae40d5403780060f541ef83e108d606ac360400d86e20dac10483228017161c1b186048007002c001800d002a0034001800b006e01cc3574037801a000c005803b007200dc47784650db500ee006800b000600ec36b8031090e1ba4036448780761cba059c93f0165074e28181d286af140c1ab40e181c202ca178c2f101650ba617480b2851b0a3405941d58a060752130c2610165053e0a780b2847b08f40594199833202ca075c0eb016511fe4a280b288ef) (ReplayFast.packedGroup 6 0x23e2128a1880d307ec1b140658476023c11b402d80d20a5c3fb8065005a059c0668141107601f62e581a9140900b614b87f700ca03cc0d4883b02820194016807d0f6e09bc0aa40f3852e0194016807d0f6e08ec11b808f020a114c0a680f3084a247c22080cb031103ce2348824819b064c0794069906e22e4032406782ce08dc2b385930f7216d42ff406582c2019413c883a80cb17bc0b081ed106d00b61e783cd079601a40338065005a20ec1bf8313075a17fc41b846303520332059c55502d9020e0b383f0805b02cc3db81dd039e00b40ee852d01661edc203840906620ca43fb87e3068e020c2fc41dd875a20da0e7c609052500b605987b7079e0f341e5806900ce019439381f5005a09e414081dd039e0f7c21782d5051a16fa140c3cf00ca01a41e583cd00ce0344393427980620a5c3fb402d81661edc14983cf00ca01a41e583cd00ce1c9c14083bd06fa02cc3db83c901a200b40e7803b04f20b542168410852f02cc19887b6850302cc3db828105270cc43fb428d86fa0582140c1f501661edc2b38a35079203bc13c847f072a09dc1b5807b065d09e61d7814084df032c0b3891c81e7055c0794269835217fa12ac5e704f1051e2f38146825701c4095424982ce266a00ac4c90029090e26380148477131400a423789860052111c4cb0029060e0c18014830f061c00a417582ea00520bbc1770029084e25380148407120c00a4185830a00520fdc419002907ae25f801483c712f400a41db895e00520e6c4b1002907262548014835312b400a419f882a00520c9c4930029063e248801482fb05f400a418d892e00520c5c3ff146506061ca893c82db17b40b3c48f0029055e2428014828306b441240f380260044004868081670054059878300fa0dc4079883b062621b41fc83bd065e081c1e0807281e701f4059878306e200540ab883708de118c2348745105220940a0818512ca0b8c0798a1a8283055c41b87f70c12109403e837d01661e0c00a8985091e2b0444f87e5014600ec21987e302820b0c418852d144103ce15c81cd09f22b141d740b382ae20dc23787450a6601f42318469002a20a4412837d084a02cc3758673091e2b0444f87e501461a0421988930fc502ce41485d701e602cc41d40f38c121fdc0c2848f12ca240450d40b390520df425680b301e6238c2468aea82af01f41b985db00ea01f603e88370bc2005403e883702ae209422e88b91051055e03e8837091e17742da828112361ee20a8c927002901f603e84cf02ce20c203ec167106214840a886bd0dbe175c0b381570fee182400a883b02da01f441289bb1436058203ec46b08be1d1441481db00f905b60b6883a82af055c199879e82af059c418852102a21b0c339828f02ad05b62348463104a20a4247892282cf0054234886f10490586231882882af0c9c3f1415588de1d120a8c4050812142206ac00f000e03520a7c2b1054e01ca0a2c4a3040a257447040978582175c3358a210dbe1bac33a8879012e0bea09ec053080504be16d845881cf0e1c101828c81b3114430281050625026e1688150812b0ef40a7408b83ea16fa021c0e903c1005600a885901161ffc01fc03103d9005e10a804e802b010c3df801506621ffa00ac0430f7e0e2404d837b002a216c1348716802b010c3df8329161200fc42a80150b9a010c3df82cf0ace240455c818f125a1c4a00ac0150e9a1fac01f885501361e2c02187bf0faa102c0c586dc802b00fc42a8b0900861efc06580d906721db400b8095002a073c17a40d980861efc0ee83b103ce12e455c8a7f088a15c42dc84fe812b010c3df82d3002a04f41d885eb0e09005e58480430f7e032c01f885501360b5421480d91096005c0fa837f0b7d005e04a87eb0f160a7429480e70faa07ec16481f30dba255c0b081670cee19ec33286210c6606a400b879d046e03c618d85a501e1039e2e6835681b3172c48e8713157103462b383d2806b0b3c01a403f961200fc3ea80430f7e03443a680d90b9a0b3c04d84e704a6032c17a81e3163204bc54b80e7148504be073857f157217b2073c56d0536109c0f3819f00f1034601f87d501b203442e6809b0f160a7407c846b139a21040738381067e1804301857f157217b42b6829b09661d92073c09b0f1606dc3488653104d036604d878b0a5e010c3df885b0c12175c37588791619023618985fe807f010c3df8b0b00861efc01f874d031600fc3a6809b0f160d040dc403f81361e2c14e82c9036e0d040c9831505ee14bc1bd80430f7e1c8c40a882d011a0f441e0887306ea09bc19c876d028a0bec06c80e7007e087432786510ca619fc32e86b30d2204ba0a2c1b7053a19dc33a865d0cca1acc346812f82ae274c1c0816102ce22d42f481150639039e19c818d0215026e38b80430f7e026c1778b1105e604bc08480e710d104be0e48b0881371c5c02187bf01360bd40658b088137010c3df87170a220ca404585bb0b6e0b3c169801500a20234111809b042608ac11784870b2a2992068c043163902c626e8a3481370dc41e883c107520dd2048c6090bce25b4346869104aa1b8c29085d681172084021c0d109ae022c04880430f4e1ffc42c8427091217b448083270aaa21543f581c1051e19bc440852d14b213ca04cc1550c05010e06884e501221e9c04587ff09ae)) (q (ReplayFast.packedGroup 6 0x8601a8021019612d4566409982ce227a010c0cb0a220bd450582bf05a20b4c3ed87f30d3201440108233045e0a540f480990662201a04cc34105f219d434688fd02be0432010c0cb096a144417a82d30d320144505803506e204142208021021a07ac55240358a7e107406680b1013200d434c409983ae159c058850103aa1a62042c08508d2118c424885302ce09f2042c90102ce020e234884880ff020c480402d847a059c20940018fce0004016401985861b7c375867f10f219cc18d8383070a11e444980a504e206540b180190c2100b604887bb06f60914424810f0c120bf43c382490326055c0db837102d60bbc14581a10099000604887bb0fce00043048849005a1e8c03f85750afe06dc48088430a42133c14781c10cd2257c35e83c30a1101fe0008609109201fc2e581bc80ff21240dc85fe805b00042b78609109217b407881bc800302443dd87e7058601fc0008a630dd619cc44d8986800301fc3f380910f761e1c00088430a42175c3758673051e261a000c769010a14fc04887bb05861c6c40685270bae2884375867308f2069c23787490002212415287d1068200b2000c6eb10f21b7c379867f05860d1c0a382930001021629f80910f760a5415d82ad090e149c2eb86eb10f219cc207838308f21f4419f8347034e21242e689fb064603a42dd80c1102501fe03f86910dc6021203fc7e700fe199c37080858a4e175a03fc0910f760d14161871b101a11e44498019014e01fc1c18385010a048c04c884905aa179c18e86650dee2a1c1408a89052d026604887bb0a4e224c053876708f20064161871b101a175c01686df0fa219fc04c8271063101fe04887bb1126029c3b3847900320d14161834706820d0c42487d1013201fc24f81bc8133069c38d880d0362077c42189ff0c1e1e1c0d7853f0f460acc15240918122159c048890103260cdc0488265109202643e885cd02ae0e9426d857f0aa60b2c1448600813309944248099107e024448080f18b960d5a04cc2f706621fec1328849013202440b28749023e211c2b3890106521f9c164834103161e1c0f981710cee19ec332863302ae064c1d284db0afe154c11a80f08317159c0eb853f0162144428081d50d81059619887fb0132024419b87a312020ce419487690fce059436e878703ae14fc47b818b0355099619887fb01320cdc3d1810504ca1e1c1418307006218242f3827513e61284346867515d21f4423189af107d0a0e3fd89fb006109963fd80310132024413285ef03ae14fc28088f709f60a142dd83f3076621844fd42658ace024204cc3f10123024404c829b108e0cc43fd804d1092091604681b9835206f2048c1b901321e1c122884906e20a6c423884306620ce419487fb0ed21f9c17e809103ea1f44145839506d60824195424586e20f4404683c10392091424382648373202c421829b108e026419b87a306f6043c42483d1067e0ce43b48165037106de0ab831482df0db430040f3850609fc50f858a8133202c14d884713f60cec41f80f9009a21242e588430536211c04c87d1020a0cdc3d181b70f0e0d3c0d482df154a114c11d816f01e50d3e07c804d1092172c0d482df08ea2814552845302de0e9407983f5002906de29081b703e6255414e821707862adc3274099867620fc2e98105069e212419c8329013217b41abc1570352281418a40998ba60bbc2f584b3085611ec54f8098869f0cc43fd829b05e6211a1a5c1930bd90cee14d8463108d070e0e183a709dd0a6e2ea8211007e1fea089c113022a0a6a197c39706260dda192c58700e50c560c983a485530aa42cf417782ee061c039430786521f9a17ec03112020bce237804c85df15b459242d5806214cc304871b101a1eec14689f684eb00c430483470cf909960cf81fb00e60e942c085610b35052619881490cd21eec4cb83330f4507be0fd8014829319d40f9814905fa0b0416487bb064a1f9a0a4c1ef0d7a19d4108884703e614a438d89a902920ccc3d181b3132e19bc33386210dc2085c4a685d704ea0a7c1e282650a1a143c36884d50be21292108c3ad05de033c16a884904220bcc3e8421185de2464067833f0b8e0c1c15e82af01d20c3418482d904210c1e17780cf067e0c060c2839085e70d4419387e685df1d2423288b9107d0b562e085db05aa16442b685610bfe07241d242d58bda064c0ab83a50afe281430081e30716167a166c15704850a962e6834b0466014402986c106da0b6c1914245839a17f424385a0821f1fec08780f907e20132087c5330ff6182415183f11086175c3758657021e1e8c0db829d104d043e3fd810f068e0cb43f3410f8ff6182429983f11086175c3758657009609143dd86f1021d091643c871b101a0a34411898683eb055c0c9803a8357055c1d2419d83ea0e5447b89370abe154c1228189033a01e2021c06f008502361bf808c812f07240d5402d805a025a125c02d04950a6e016887082c700b40b140ab805a02aa0d8c02d03610a5e01682a4852700b4587428d805a27aa140c02d15fd09e601689d884df00b445a4265805a185a0efc02d0c590776016861e815f02bc42341cf833e088a0b0c2e505da0b0c0b04189800a003c0ef41618fce02d43af403b930200440098009007505560d48450828305dc03940f384ca0bd2066c1d70a21) (q (ReplayFast.packedGroup 6 0x4ba013c027009200c4085805f81ca03a403982630172074436c80970d31012601380870892042c3ef80e500e6098c09380b8804f03f4072806f04c6021c460802708c61b62013c2b100be02c2001c003010e11743dd40238306008a001c027000603ec02481fb02ce088a024c087004e032405d86d305b20122001c077004e032405d86d3018a000c07e810b02ea01cc13188f3067901de01380c901761b4c16c808700a6012620187c708c600c2013c0c100a6009c03980e902ea041a013c0c100a20284013809900921b4c214814a809301dc0a7820505b2071c11f81a50092283a013c05102fa063c083844701ca009c1cc83b5027205c41eb809e81330304028800302ce026425581710679030600181090e1e0434072817d030601cc06086d304c6059c22085b506ce0cf2060c10901ca001c07180790181038e387810d030601cc1028487045502de06481088143028400284e7028e038c074817514e9028627380a101ca03a40a380e2814302dc07e84e7028e029c36982db01fe02ec21488cf020e1104050817d02ea080c08e40ff835a1eea05bc7c701fe080436982db01ca24142018053030602dc09081fb090e15e408780630125043e2738147090e15a42d140ff8f8e1734273812f0da6051c16c81cb12de100a071c487014e07fc36940df8f7606b43e3408781be021c07680e311ce15cc102820901fa01cc0ae8105135d03f6029813e81c7021c06f85d301da29d441e818305fe20ca06fc0870ba603b420685bd11ce115453a81db030617ca05bc75b016e05e2061c22f0456173415d859502dd02c60fd8092812f17342ee4087810e231c04b8850810f000c3fe871f01f2214c0188609010e1dac06f87bd01c621340b283bd0896149c2eb80ab0fd2030c05880e901fa1abc10081cb09ba07c4039853f12dd03f629f848a81c7000c3fe8853006214b4043876b00061ff442980f90062037c3de86090e3e175c10780ab85860d1c2f380310c121b7c375867f0de621e42fb82550155037e04383390ed5021e00187fd10a603e404387bd01fe000c3fe825b01960592043c0030ffa214c01880df109a0ef42258527010d037e00187fd10a60594018860901fa038c05180df0fd20b0c4ed8a2102be14843ef840081fb000c3fe88530062038c1f48521010d038e00187fd10a600c402883bd0a5a021c1b5820906e2003409783f7073d037e05880e905ae028c065811f018a03f43de820104821dac12b87a50802000c3fe88530062182404385030a3e244442640b1912e23cc058811f11d20da40398053028902c64798109020e014c06f408790a618242eb81190fd2059405880e50176038c0848087014102c642986090bae04643f486eb0ce621e40b2810f01d202c4357811f00a204340af812b11f201cc14a820506ce08ac03c8a54816318242eb81190fd21bac33988790dbe1bcc0b288110e3e09043d280b111f20e1414a82a105320d340d8884d0a7e04d2058c1910c12057c09180a305ce0bb42d482c7037e2a1c0584123821a05c4029807282331bac33988790dbe19fc30484ed0232048c449417184020b641b382470b6616d40d281cb0295043e0b888e9067e0e140af810b020e014c0518893021e1fa20b8c6af023e28c20b2c1ad107d025e234883f02da059c2b68561012e019a087c8f306d201ca050c2db11e6043c03980a106d216d418641458256042a09fc183021504662f383470435043e08c88f300e503fe453804c81730a9c58940238446063401140258576060c01240a785b208040e586d5026a09fc24382b301d20c241b488f704a1000e0018145014e089c07f810e8007000c0768164800702e409f82b7030a000c0b5c16b060212ec23983d503f6088a012c1fb004902e6053821f01720c141804025804a1c1a05cc205017104fe1af813e82d7061418081ef07a9059647080b882c70b0c175401f803e03b40b14137899e148c4e3401f803e061409b401f82c60394053801f00a608a407e83d50bbe280c42886d90646072c2da8a95032d04de0b1813707aa059209bc10d02c603a415b80e502ca0c14118854103f6249411181370045059607482b70601058e47084a302160516053822100a60f54184411f8176032435740a7814e051408f810a828f14fc3e0411f823e029c029822509b1051608f82050289047e08f82b7071604fa0a2c0e9060a254c03940a7814e0512093c10d0052118c357411f84560514087c05309b103c60c180df82ea01ca066c429073901962e581510bfe019411d836d06ca0a4412c40b18c220a02052c0a508ce1cca052c0a50eb602c43b086090d361b7c37586750de621e41a480f90e060ca43af83db024e04ec13d80aa8183059c22340b1814a0cc43ad40a581621d5c34d86eb0ce61b7c33a82c101f203041bd8327057202941ed833303d20b943ac81a7051e08b429f876e81831a6c37588790dbe1bcc33f867505821c0c3b086090692289c06f80cd065a1d7c12a80c0819b1c0c1498758818302ac09340b188be1da4058869b0dd619cc44a876e8163139c0b3894a814f0aac25140a58fba0cd43af40838ba60f544cf849a8043066c4338083109200840b380a4804300843aa8083109210942338852814b020c3fc88488107008423587548043066c4338021010500d61b8820907c9) (ReplayFast.packedGroup 6 0x25c19887390666005c480874f03821d4c19a82b90a5a11a438c8749084a11043f286b700f2035408084cf02ee079400d409782ce1d240c6873301061d54022873f012e1d4c48c8327075a1cd446083310e7a1cec39c8351135219dc3338b1e812f059c2348748812b14fc0d04083810617b42b6856115be072411b856d0ac22b7c0e485ef03f6164c2ff86050dd20d8c3a980950e7d020e0b380830e9201f451b4095808a1d5423485610ada2b7c3a480938392019a041c157010500ae26783a30055020e0c98ade80cb15842b6803a80bf00c408c80aa808b00c430482a3008a017c39c816712021d3c03c852102be175c375887909da1cf4196801700ca05ea02fc2a302ce0114018860905460ca4480873d0e9e0d1c290807902be017a03cc223033e023c38c40658aaa05b415140638352019202ec53110bd015616483511265014645f80510e7201543dd88c1017a05a202ac0511385012e02580dc80a32304028405380de05cc0ad81e080a31ec40f685d500621ecc028835105b901462ea80310f6622e43de845d019d013e127824d050e0caa019c333002d00be4f883330eb60a3c00b402188c611a4267852d0bae1b7c37586e10d7a21e433986b300662c1402788f900be0a84237833f020a014c01087890ef605441a48792804304140298055067e00840a8883f0fa609cc1a087bd01361fa2010c02100a21f6c13c834700ba00ba010c273069200843e34055867e1cec3a4874b069210943aa85cb03520362029c33f05ee014402980870e921d2c2e98425114606a402a87550e7209e402ec1c105890156167815300d62bba029c7890e6a18a43c340518efe1f340438740809f14b40e1402f82861f22014c3c106fe0c4c1b884df056e166a011c5e7063a07e4089401b840e08aa00bc017003611a43d1401b82ce006a00ec57f0aa60c84300401b92021ea427380250035002e00581770485006e4d3816c802f1eb446087970052171437487a5005e008c00e801b01f20cc400b8794804700743d688c10f2e00a437485c50f4a00bc00d832706621e643ca835107261e8c01185e0805f007400d816d064e1e8c3cc833106a20e4c3ca40298bba1eb2011c571004500763d6803f0f35006e3d680290e6e1eb41d6801d0eee00bc018801b0f3500be0f687ac805323043cb401b864e006c3cc402589120d62011c56509ea1a2c244893a803b1eb42a0801c803f059c3dc401d8bc21eb200bc01d0eee1eb439b80170f360c9c19a87990eb2007c46387ae803f02b444285c70b8a1e5c3d28351018d005e01880170f5d00763d683ad0f5215544eb86bb0ce61ea444a879711821eb200dc9e911721e942ea82c9042a1ebc01885e706a21e6c067802f083e006c05487a88037159c456853d0b660efc0d0400380460cc43c8801d004600940018361040a009a001c7910006007c0128023003a08140138753003600a41ea401b90ce1f140f4872d103e217c19a8333064e1dcc3d687f1015a07042f381630cd226fc05681c102c619bc44086710c4619a433f82c3099e148c136801b0056155c1f68113063e0c7412e833f14ba04b2013c05102820e4200ec023004a007c0018791004e1f1400e8847015e015402e835b0fe20b0c1ea804f10be133c291805280bb0c2c2e9885108c21d4a02ac027003a1f1400180af108e1e440118025003e0afc5018a910a7e147c42f84cf00a70e8c3c2802b838223b200ec0270f22008c012801f00061d4c015805300aa0b6c16c8a03041a059c00e405586120c2c04185b50722053407a8073139e001446f80550456059c0b68a8d07f60f72029c753005601460c38390805700ac3e2404f8a7e159c3d085a280570d6c3f882c3066a0ccc3b987ad015a059c0b685551202217c0e0897904d900a629f81fb0b42168c2a681d2804f0cc401140258f220ae4011c0030ea6008c402401d94061c14014801c803f1e44104800306e2007c1598231045a2a4402a87a1056609ac2d1401f8f220dc41b58209003e0b3c54e8487045a22f43538331100a00c404a8866803f1e441b8820900061d4c0118805057208b4548801f06d622cc1de844b03c9008e018804f10cd007e1b8836b04120ae4353811715220ba41c686d9061e020c1fb87a1089e0052001c79100ba009c3c8802b003e201401888670006008c00f88050062219c2e68a0300a2030c012836d0612180407483248007217c3d6801f100a00c443380030047100c15d81fb0045000e0f4808712fa1afc359801f100a0b3c50183030006014405b81c1026e211a015c53f012e081407880530b760b6c501830303b20144015810280a7025c10280f10a7e029c00f88050062219c201807900a60aec0fd830503fe168c0498add0ad2018a04bc53f014e007c402803110ce173409781d90db2014406140798a7e007c402803110ce1734201830d00a60aec07281d90465009e3c88079003e20140188867012e0b6c2018053004d01e600f88050062219c16c813d00f1025e36c801f100a01440134079801e0b641008925080501de0e482cc809307b44334027810e009c0af818302ea01cc0a78263040a02e411881d10a3e012403b80e501f601e41ce844308be1b0203bc5f3067e0db402f86090109017e3498384809301cc05c81d1040a098c018805f0be60db443386990b8e)))) (q (q (ReplayFast.packedGroup 6 0x1cb440f824b06a20d4c18b87d903ba00540bf8610801b016c023861880171584198803102da001442380b50e5a207c2a28001003206ec19387f10bce0b0c0b186690ce219bc33f86a51102002c2d584cf09a609dc11a831b063e0d4c1aa8115074610dc2408129022609bc020861880170ad421a84ee801300140048a71103a064c0058185039d002e002801b02da25d2004c009069600e423483a4801315b401c846905dd00060028001001e15b400481a903922a9c2318a7080130044004800b00d20032009c52d130500462f5800f801205b40008005001e067c0fd836302a217b40ab81b7002200d2007c009000a05b4000800f02ee01dc1118193036e11a440e400f855e26c2004c00f0696000400b800f02da007400485cb006a0e94002801188be2072004c001000a005c40e800f02da0e940048013002200ba00ec00f0bd9005e00781570bd9003e007800514e207240ab8067046e211c2c98016801f15b4000800f035207242318aa6801f0004033846308d206dc031883e801b06d430240018afe003c3028001001a0d8a000c00f0afe00142b0816d0c0a17fc2d985530642000400bc45d006d000642380010ff5003e2b0857f000a073401f89490b3e121c00782610aa6136c1b7400f8afe158401f859f039a03cc0398089024a01f400785cd004e15840b6807d000a020c23581bd108d003e2a881cd0afe158401f859f057a03cc00b816d00fa0f8c300801d015a0dd400782d9013d00fe2b081e30bd900de050800508d2214201ac15703262a9a018c0510f8900be1ce839b08be0554357402980622012013c097023500860c281e1021601c40448057004d007e0ab804480330214024401589b6159c1b580ef01a20e5413b819d0772013c053400d830e07ba003c00d0ebe0c9c003400d801a1dbc00287730d361bac339800706f600ba003c761001a1dbc00c8775002a00143b986090052001c37586730dbe1bcc00f85f71262179c3af832911321d6a00fc02102be007c12484a10475001e3b0800d0ede00643ba8015000a1dcc3048007003e1da401a875b016605ea01ac76100321dd41a381fc80431d84006876f00321dd400a80050ee6182401080068033007c3b482490bda024c00c4029800a1a6c3b940198bda158411c4015803e02ec3b4400d803e09244804007806a1d6c0068007002a07043b781b3007e1d5a00ac75b000a1dcc34d86e10d661bac339801f0ed20b9417685ad014600540b6876f003e1da42aa856d0ac213c418883a103cd00563ad80050ee61a6c375867305ca0afc00a801f0ed2022c06683b10791003601a875b000a1dcc34d86eb0ce6003423c805e801b069c00680190edd00360068775006a1d6c27380290de9003600287730ec200d43ad869b0ec61c0c304800d00bd00561b58036800f1d8401a875b000e1d5c025875f000a1dcc34d86eb0ce6018400a8997067e1d7410580e080c300d43ad80070eae012c02fc0a90ebd012e00287730d361bac339895b03ee11e43b781a700330ff41e9400d8032017a003c3870ec2012c3ae800d000e11241de40078ec200d43ad804b0eba0e1c006836b000a1dcc0738775000e1a6c00f87690ec61c0c3b58087084a1ccc03081990ebd018630480198bce0d1c00c404b800a1dcc07387750c120dc434d86df0de6007c3b4804b014a11dc3b58575084a04ec219875e806f012c3ae403593de00d43ab876106521d7c00a833f068e0d043ba875d06fe0b3c01b830a802b0a7400287730d361bac43c801f0ed20e0c304816d0eea15b42b08015011900de1678761006a1d5c14e80050ee61a6c3758657003e1da40f4820b006e0bd40d38533042d00de06580bf01a600dc035403586521d8400f876906e21d7c030875d06d60b3c22d820908e200d40ac832f09ee03ac1954061803e1da41b8804b000a1dcc1a082c90d361b7c33a82f903d20f9427b841d00c2032c25a844080c300143b9834105921a6c36f867505f6007c3b4827d0139012e002877306fe0df43ba80a50ed500fe0d3894705e100a60558028803f00142348772802b07241884005816201842f080751232005427380050036177446085b50b8a007c0198211007e11943c4804b0fa500fe0e0833100a1005645f80050bba171405c400592321754002803f00c1001600a82f713d217840298301000a015e19386cc800b17840298301030a01bc00a82f703c2001445c80f6800b001402b8096802b02dc48c85e100a60c0419f80cf017a02dc0c289190bc2014c180806f13d207ec00a822308e622e425d40bd87aa293a037c06f02b20782029c185057a165c02980148087061402182bd02d502de4f480b700c102ee055816c81732134232874e816f175401888c10fb502c62ea803e809f094c02740178552005a057c253031102b61298288815715bc00b40a9865a005a053c267002d02862e58268813f10c445d409d8e66036c3b5409b9202059c04cc4690ff5025e085809d0219023e04887ba80f311bc00d4045842608ea00dc0830eaa011439f801b06621ce4193873d075a246446085e10e6a1cec29e83510431006e0418755008a1cfc04b83310e72006c193873d0ea60ccc00b873512b619bc44089010e9e070438c84690e92292c03c808f07420fec0bb838f033e23c41cb859e8037020c3aa80450e7e) (ReplayFast.packedGroup 4 0x14b435040098a4e000e19a8007000601e40048335000e000c19380010ac20cc40c2801504ee0b8c00b81fb001e0df4008800b003a0614008837d08221134010401d834617b417081e31345004603683ba801f0b8c000804307b215840b6841304ee08d41718033064e0cd4003833100020064007801113320584334867f00aa1fb2008c011011d005e1718561072a0604029859e802b06140048335000e000c01983270ac205b40008019002a001c1988105002e11a419885450f761c6c40687e705861f440a483510f0e003442184cf007a0a3c2ac86690cde19fc44081c50045005e2e980ed05be041c53a80d6802b002419a8007000611a42b0816d0379004622f87bc801f097c3e8400b8ac209dc03d83ee800700242b08331006205b40028847016a002c00187910fb20b8c1608033001a00ac42f400d8ac20f6426d8094801704842b08331006205b40028847042a002c42f803309b600341d084ff079202bc4ce846b08ba0f1c506801b10a21f640c289a0801b1584198803102da001442380b5001600cc0d983270fe2058c33786210ce21a9431186690cfe0b0c2f6847d10be1cb440f85450002006421b85ab0842108c00680110496003c1a98355026209ba008c1b3053e016409980810439003e088867f00620b0c0d98215000a)) (q (ReplayFast.packedGroup 3 0x1c6c4068013001a1e1a009c609051a1bac531401180020064002809b00510026005800300020064002890102ce0024048400b8006000400c800b007615b4000801903ea17b2005c001003200142b0816d0016003e01482f30ff5002e0008019000a0026234802880070014001851f001229c400582b90b46067c40e82e302da148c006885e8017001400480030f22002c02e80030a3e00b4480400b800a105a004c00300120eac001800900160fc40048003001e14cc3c6400f8a5a000a005c167120214cc296878c8013000c293800900060b8c009816c8013000c00482e30026002417182b90006147c2d183f1033e) (q (ReplayFast.packedGroup 2 0xc0ab890100490006001815712020094003800100320014014800302ae2404236800e800f000c0ab8901004a000400c80050052000c0ab8901009a0262001c0010032000c032816d0002006400280030052001c234800e800f01fc0008019000a000c014800b120206340b381f5000e002400881ad01be) (ReplayFast.packedGroup 1 0x10036000c002800712e9000e03c8001800a000c0008007030a007c0048469037900260cb8850800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862648 : (runProg 6 (evenMask 217) (s1862648,get4 s1862648 0) p1862648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h48 h58 h59 h92 h94 h100 h120 h122 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1862648 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4073,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u101 Z1940 101),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u7 Z339 7),(R u71 Z1161 71),Z2347,Z3591⟩,⟨Z583,Z1379,(R Z2593 u122 122),Z3896⟩,⟨Z801,(R (R Z1627 u28 28) u30 30),(R u120 Z2836 120),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u57 Z2070 57),Z3335⟩,⟨Z436,Z1196,Z2382,Z3668⟩,⟨Z652,(R u94 Z1475 94),Z2649,Z3924⟩,⟨(R u65 Z849 65),Z1712,(R (R u120 Z2910 120) u128 128),Z4007⟩⟩,⟨⟨⟨Z153,(R Z4133 u48 48),Z153,Z153⟩,Z1054,(R (R Z2166 u108 108) u122 122),Z3469⟩,⟨Z477,(R u57 Z1239 57),Z2470,Z3789⟩,⟨(R u7 Z713 7),Z1554,(R u120 Z2691 120),Z3946⟩,⟨Z882,Z1817,(R u121 Z3026 121),Z4028⟩⟩,⟨⟨⟨Z286,Z4157,Z286,Z286⟩,(R Z1097 u30 30),(R u44 Z2227 44),Z3531⟩,⟨Z515,Z1282,(R u121 Z2529 121),Z3859⟩,⟨Z761,Z1586,(R u126 (R u120 Z2781 120) 126),Z3965⟩,⟨Z912,(R u101 Z1899 101),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4083,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,(R u37 (R u7 Z1974 7) 37),Z3271⟩,⟨(R u71 Z366 71),(R u71 Z1169 71),(R u126 Z2361 126),Z3596⟩,⟨(R (R Z596 u92 92) u108 108),(R Z1388 u92 92),(R Z2615 u59 59),Z3902⟩,⟨Z805,(R (R Z1632 u28 28) u30 30),Z2843,Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1012,(R u121 Z2100 121),Z3352⟩,⟨Z447,(R u120 Z1212 120),Z2411,Z3754⟩,⟨Z661,(R u126 (R u94 Z1533 94) 126),Z2656,Z3928⟩,⟨Z865,Z1729,(R u57 Z2925 57),Z4011⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4139,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1062,Z2170,Z3501⟩,⟨Z481,(R u57 Z1248 57),(R (R Z2486 u108 108) u128 128),Z3820⟩,⟨(R u7 Z722 7),Z1560,(R u37 Z2712 37),Z3951⟩,⟨Z892,(R u36 Z1841 36),(R u121 Z3036 121),Z4034⟩⟩,⟨⟨(R u7 Z316 7),(R u94 Z1113 94),(R u44 (R u36 Z2237 36) 44),Z3563⟩,⟨Z525,(R (R Z1312 u28 28) u58 58),Z2551,Z3863⟩,⟨Z775,Z1591,(R u120 Z2791 120),Z3971⟩,⟨Z917,(R u37 Z1908 37),(R u57 Z3124 57),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,Z966,(R u101 (R u71 Z2000 71) 101),Z3321⟩,⟨(R u71 Z370 71),(R u71 Z1175 71),Z2368,Z3616⟩,⟨Z602,(R Z1392 u92 92),Z2630,Z3908⟩,⟨Z811,(R (R Z1657 u92 92) u128 128),(R u120 Z2886 120),Z3996⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4120,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1021 u92 92),Z2112,Z3386⟩,⟨Z457,Z1220,Z2418,Z3775⟩,⟨(R Z677 u30 30),(R u126 (R u94 Z1539 94) 126),(R u36 Z2663 36),Z3938⟩,⟨Z873,Z1758,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4017⟩⟩,⟨⟨⟨Z181,Z4144,Z181,Z181⟩,(R Z1073 u69 69),(R Z2217 u108 108),Z3509⟩,⟨Z485,(R u121 Z1268 121),(R u57 Z2493 57),Z3825⟩,⟨(R u71 Z740 71),Z1566,(R u101 Z2745 101),Z3955⟩,⟨Z902,(R u37 Z1885 37),(R u121 Z3040 121),Z4041⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1132 7),Z2299,Z3569⟩,⟨Z538,(R u94 Z1320 94),(R Z2566 u58 58),Z3875⟩,⟨Z788,Z1597,(R u126 Z2796 126),Z3975⟩,⟨Z924,(R u37 Z1913 37),Z3220,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z994 u28 28),(R u120 Z2057 120),Z3330⟩,⟨(R u1 Z392 1),Z1184,(R u126 Z2372 126),Z3658⟩,⟨Z637,(R Z1468 u30 30),Z2644,Z3920⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2906 120) u128 128),Z4001⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4127,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1028,Z2148,Z3425⟩,⟨Z469,(R u120 Z1226 120),Z2432,Z3782⟩,⟨Z700,(R u126 (R u94 Z1545 94) 126),(R u120 Z2678 120),Z3942⟩,⟨Z878,(R u36 Z1773 36),(R u121 Z2942 121),Z4024⟩⟩,⟨⟨⟨Z261,(R Z4150 u48 48),Z261,Z261⟩,Z1080,(R Z2221 u108 108),Z3519⟩,⟨Z493,(R u121 Z1276 121),(R u121 Z2516 121),Z3837⟩,⟨(R u71 Z748 71),Z1572,Z2772,Z3961⟩,⟨Z906,(R u101 Z1892 101),(R (R (R Z3099 u108 108) u122 122) u128 128),Z4047⟩⟩,⟨⟨(R u71 Z331 71),(R u7 Z1145 7),(R u101 Z2317 101),Z3575⟩,⟨Z546,(R (R Z1363 u28 28) u59 59),(R Z2588 u122 122),Z3883⟩,⟨Z795,Z1605,(R Z2829 u56 56),Z3981⟩,⟨Z935,(R u101 Z1936 101),(R Z3236 u59 59),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u7 Z340 7),(R u71 Z1163 71),Z2356,Z3593⟩,⟨(R Z593 u92 92),Z1381,Z2594,Z3897⟩,⟨Z802,(R (R Z1628 u28 28) u30 30),(R u120 Z2837 120),Z3988⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,(R u57 Z2074 57),Z3337⟩,⟨Z440,Z1199,Z2394,Z3710⟩,⟨Z653,(R u94 Z1476 94),(R u36 Z2650 36),(R Z3925 u48 48)⟩,⟨(R u65 Z854 65),(R u36 Z1726 36),(R (R u120 Z2911 120) u128 128),Z4008⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4134,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1056,(R (R Z2167 u108 108) u122 122),Z3472⟩,⟨Z478,(R u57 Z1242 57),(R (R Z2482 u108 108) u128 128),Z3792⟩,⟨(R u7 Z714 7),Z1555,(R Z2697 u100 100),Z3947⟩,⟨Z883,(R u44 (R u36 Z1820 36) 44),(R u121 Z3027 121),Z4029⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1098 u30 30),(R u44 (R u36 Z2231 36) 44),Z3534⟩,⟨Z520,Z1288,(R u121 Z2532 121),Z3860⟩,⟨Z764,Z1588,(R u120 Z2783 120),Z3966⟩,⟨Z913,(R u101 Z1901 101),(R u57 Z3116 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,Z958,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3288 u48 48) u56 56) u62 62)⟩,⟨(R u71 Z367 71),(R u71 Z1171 71),Z2362,Z3613⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1389 u92 92),(R Z2616 u59 59),Z3904⟩,⟨Z807,(R u94 Z1634 94),Z2847,(R Z3992 u48 48)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4117,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1017 u92 92),(R u121 Z2102 121),Z3382⟩,⟨Z451,Z1213,Z2412,Z3756⟩,⟨Z663,(R u94 Z1534 94),(R u36 Z2657 36),Z3930⟩,⟨Z866,Z1730,(R u57 Z2926 57),Z4012⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4140 u48 48),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1067,(R u44 Z2177 44),Z3505⟩,⟨Z482,(R u57 Z1253 57),(R (R Z2487 u108 108) u128 128),Z3821⟩,⟨(R u7 Z723 7),Z1562,(R u37 Z2716 37),Z3952⟩,⟨Z894,(R u37 Z1873 37),(R u121 Z3037 121),Z4035⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1120 94),(R u44 (R u36 Z2238 36) 44),Z3564⟩,⟨Z526,(R (R Z1313 u30 30) u58 58),(R Z2562 u58 58),Z3864⟩,⟨(R Z780 u48 48),Z1592,(R u120 Z2792 120),Z3972⟩,⟨Z919,(R u37 Z1910 37),(R u126 (R u94 Z3204 94) 126),(R Z4058 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4088,(R u65 Z33 65),(R u65 Z33 65)⟩,Z969,Z2011,Z3322⟩,⟨Z386,Z1177,(R u126 Z2369 126),Z3619⟩,⟨Z605,Z1393,Z2641,Z3910⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),(R u120 Z2888 120),Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4121,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1022 u92 92),Z2117,Z3388⟩,⟨Z458,(R u120 Z1221 120),Z2420,Z3776⟩,⟨(R Z678 u30 30),(R u126 (R u94 Z1541 94) 126),(R u36 Z2667 36),Z3939⟩,⟨Z875,(R Z1760 u100 100),(R u121 Z2936 121),Z4019⟩⟩,⟨⟨⟨Z184,Z4146,Z184,Z184⟩,Z1076,(R Z2218 u108 108),Z3510⟩,⟨Z486,(R u121 Z1270 121),(R u57 Z2497 57),Z3830⟩,⟨(R u71 Z742 71),Z1568,(R Z2748 u125 125),Z3957⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R u121 Z3041 121),Z4042⟩⟩,⟨⟨(R u71 Z327 71),(R u7 Z1135 7),(R u101 Z2304 101),Z3570⟩,⟨Z540,(R u94 Z1331 94),(R Z2567 u58 58),Z3880⟩,⟨Z790,Z1598,(R u126 Z2797 126),Z3977⟩,⟨Z926,(R u101 Z1932 101),Z3225,Z4064⟩⟩⟩,⟨⟨⟨⟨Z61,Z4092,Z61,Z61⟩,(R Z995 u28 28),(R Z2059 u100 100),Z3332⟩,⟨(R u1 Z398 1),Z1187,Z2373,Z3661⟩,⟨(R Z646 u69 69),(R Z1469 u30 30),Z2645,Z3921⟩,⟨Z833,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2907 120) u128 128),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4130,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z2150,Z3427⟩,⟨Z470,(R u120 Z1227 120),Z2434,Z3783⟩,⟨Z705,(R u126 (R u94 Z1546 94) 126),(R u120 Z2680 120),Z3943⟩,⟨Z879,Z1791,(R u121 Z2943 121),Z4025⟩⟩,⟨⟨⟨Z264,(R Z4152 u48 48),Z264,Z264⟩,Z1083,Z2222,Z3524⟩,⟨Z503,(R u121 Z1277 121),(R u121 Z2519 121),Z3841⟩,⟨(R u71 Z749 71),Z1580,(R (R Z2774 u56 56) u62 62),Z3962⟩,⟨Z907,(R u101 Z1895 101),(R (R (R Z3100 u92 92) u122 122) u128 128),Z4049⟩⟩,⟨⟨(R u71 Z332 71),(R u7 Z1148 7),(R Z2325 u125 125),Z3577⟩,⟨Z573,(R (R Z1364 u28 28) u59 59),(R Z2589 u122 122),Z3886⟩,⟨Z796,Z1606,(R Z2830 u56 56),Z3982⟩,⟨Z940,(R u101 Z1937 101),(R Z3237 u59 59),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4076,(R u65 Z21 65),(R u65 Z21 65)⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R (R Z3261 u125 125) u128 128)⟩,⟨(R u7 Z342 7),(R u71 Z1165 71),(R u126 Z2358 126),Z3594⟩,⟨(R Z594 u108 108),Z1384,Z2607,Z3898⟩,⟨Z803,(R (R Z1629 u28 28) u30 30),(R u120 Z2839 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1002,(R u121 Z2093 121),Z3338⟩,⟨Z443,(R Z1205 u56 56),(R Z2404 u48 48),Z3713⟩,⟨Z654,(R u94 Z1527 94),Z2651,(R Z3926 u48 48)⟩,⟨Z859,(R u36 Z1727 36),(R u57 Z2923 57),Z4009⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4135,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1058,(R Z2168 u122 122),Z3477⟩,⟨Z479,(R u57 Z1244 57),(R (R Z2484 u108 108) u128 128),Z3810⟩,⟨(R u7 Z716 7),Z1556,Z2700,Z3949⟩,⟨Z884,(R u44 (R u36 Z1827 36) 44),(R u121 Z3028 121),Z4031⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1102 u30 30),(R u44 (R u36 Z2232 36) 44),Z3536⟩,⟨Z522,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2537,Z3861⟩,⟨Z770,Z1589,(R u126 Z2784 126),Z3967⟩,⟨Z915,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4085,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u101 (R u71 Z1997 71) 101),Z3318⟩,⟨(R u71 Z368 71),(R u71 Z1172 71),Z2366,Z3614⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1390 u92 92),(R Z2618 u59 59),Z3906⟩,⟨Z808,(R u94 Z1635 94),Z2850,Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4118 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1018 u92 92),(R u121 Z2106 121),Z3384⟩,⟨Z452,(R u120 Z1215 120),Z2414,Z3757⟩,⟨(R Z673 u30 30),(R u126 (R u94 Z1535 94) 126),(R u36 Z2661 36),Z3933⟩,⟨Z868,Z1732,(R u57 Z2927 57),Z4014⟩⟩,⟨⟨⟨Z162,Z4141,Z162,Z162⟩,(R Z1070 u69 69),Z2211,Z3506⟩,⟨Z483,(R u57 Z1254 57),Z2488,Z3823⟩,⟨(R u71 Z736 71),Z1563,(R u101 Z2729 101),(R Z3953 u48 48)⟩,⟨Z895,(R u37 Z1879 37),(R u121 Z3038 121),Z4036⟩⟩,⟨⟨(R u71 Z319 71),Z1125,(R u44 Z2239 44),Z3566⟩,⟨Z529,(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z2563 u58 58),Z3866⟩,⟨(R Z783 u48 48),Z1594,(R u126 (R u120 Z2793 120) 126),(R Z3973 u48 48)⟩,⟨Z921,(R u37 Z1911 37),(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4089 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z970,(R u120 Z2051 120),Z3325⟩,⟨Z387,Z1182,Z2370,Z3620⟩,⟨Z609,Z1447,Z2642,Z3914⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),(R u120 Z2892 120),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4123,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R u44 Z2119 44),Z3390⟩,⟨Z459,(R u120 Z1224 120),Z2427,Z3778⟩,⟨(R u94 Z690 94),(R u126 (R u94 Z1542 94) 126),(R u120 Z2674 120),Z3940⟩,⟨Z876,(R Z1761 u100 100),(R u121 Z2937 121),Z4021⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4147 u48 48),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1077,(R Z2219 u108 108),Z3512⟩,⟨Z487,(R u121 Z1271 121),(R u57 Z2499 57),Z3833⟩,⟨(R u71 Z745 71),Z1569,Z2753,Z3959⟩,⟨Z904,(R u101 Z1890 101),Z3052,(R Z4043 u48 48)⟩⟩,⟨⟨(R u71 Z328 71),(R u7 Z1137 7),(R u101 Z2307 101),Z3572⟩,⟨Z541,(R (R Z1338 u92 92) u122 122),Z2579,Z3881⟩,⟨Z791,Z1600,Z2806,Z3979⟩,⟨Z928,(R u101 Z1933 101),(R Z3233 u59 59),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z996 u28 28),Z2064,Z3333⟩,⟨(R u65 Z415 65),Z1193,(R u126 Z2374 126),Z3663⟩,⟨(R Z649 u69 69),(R Z1470 u30 30),Z2646,Z3922⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),(R u120 Z2908 120),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4131,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1046 u5 5),Z2161,Z3452⟩,⟨Z473,(R u120 Z1228 120),Z2463,Z3784⟩,⟨(R u7 Z707 7),(R u94 Z1547 94),(R u120 Z2684 120),Z3944⟩,⟨Z880,(R Z1813 u100 100),(R u121 Z2944 121),Z4026⟩⟩,⟨⟨⟨Z267,Z4153,Z267,Z267⟩,Z1086,(R u44 (R u36 Z2225 36) 44),Z3528⟩,⟨Z509,(R u121 Z1279 121),(R u121 Z2523 121),Z3854⟩,⟨(R u71 Z751 71),Z1584,(R (R Z2777 u56 56) u62 62),Z3963⟩,⟨Z910,(R u101 Z1896 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128),Z4050⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1151,Z2329,Z3579⟩,⟨Z574,(R (R Z1365 u28 28) u59 59),(R Z2591 u122 122),Z3892⟩,⟨Z797,Z1615,(R u120 Z2833 120),Z3984⟩,⟨Z943,(R u101 Z1938 101),Z3257,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R Z3263 u125 125)⟩,⟨(R u71 Z365 71),(R u71 Z1167 71),Z2359,Z3595⟩,⟨(R (R Z595 u92 92) u108 108),Z1386,Z2613,Z3900⟩,⟨Z804,(R Z1630 u30 30),(R u120 Z2841 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1008,(R u121 Z2096 121),Z3339⟩,⟨Z446,Z1209,Z2409,Z3739⟩,⟨Z656,(R u126 (R u94 Z1530 94) 126),(R u36 Z2655 36),Z3927⟩,⟨Z864,(R u36 Z1728 36),(R u57 Z2924 57),(R Z4010 u48 48)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4137,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1060,(R (R Z2169 u108 108) u122 122),Z3500⟩,⟨Z480,(R u57 Z1245 57),(R Z2485 u128 128),Z3816⟩,⟨(R u7 Z720 7),Z1557,(R u37 Z2710 37),Z3950⟩,⟨Z891,(R u44 (R u36 Z1833 36) 44),(R u121 Z3029 121),Z4033⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4166,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u94 Z1107 94),(R u44 Z2233 44),Z3545⟩,⟨Z523,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2541,Z3862⟩,⟨Z772,Z1590,(R u126 (R u120 Z2790 120) 126),Z3970⟩,⟨Z916,Z1905,(R u57 Z3118 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4086,(R u65 Z31 65),(R u65 Z31 65)⟩,Z964,(R u101 (R u71 Z1999 71) 101),Z3319⟩,⟨(R u71 Z369 71),(R u71 Z1174 71),(R u126 Z2367 126),Z3615⟩,⟨Z599,(R Z1391 u92 92),(R Z2619 u59 59),Z3907⟩,⟨Z810,(R u94 Z1646 94),Z2858,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4119 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1020 u92 92),(R u121 Z2109 121),Z3385⟩,⟨Z456,(R u120 Z1217 120),Z2415,Z3763⟩,⟨(R Z675 u30 30),(R u126 (R u94 Z1536 94) 126),Z2662,Z3934⟩,⟨Z869,Z1755,(R u57 Z2928 57),Z4016⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,(R Z1072 u69 69),Z2214,Z3508⟩,⟨Z484,(R u121 Z1265 121),(R u57 Z2490 57),Z3824⟩,⟨(R u71 Z739 71),Z1564,(R u101 Z2742 101),Z3954⟩,⟨Z899,(R u37 Z1880 37),(R u121 Z3039 121),Z4040⟩⟩,⟨⟨(R u71 Z320 71),Z1129,(R u44 (R u36 Z2243 36) 44),Z3568⟩,⟨Z535,(R u94 Z1319 94),(R Z2565 u58 58),Z3868⟩,⟨Z785,Z1595,(R u126 (R u120 Z2794 120) 126),Z3974⟩,⟨Z922,(R u37 Z1912 37),Z3211,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4090 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z992 u28 28),(R u120 Z2053 120),Z3328⟩,⟨(R u1 Z389 1),Z1183,(R u126 Z2371 126),Z3644⟩,⟨Z631,Z1461,Z2643,Z3919⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1678 1) 37),(R u120 Z2904 120),Z4000⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4126,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1025,(R Z2142 u58 58),Z3424⟩,⟨Z467,Z1225,Z2430,Z3780⟩,⟨(R u94 Z697 94),(R u126 (R u94 Z1544 94) 126),Z2677,Z3941⟩,⟨Z877,Z1765,(R u121 Z2938 121),Z4023⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4148 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,Z1079,(R Z2220 u108 108),Z3515⟩,⟨Z491,(R u121 Z1274 121),(R u57 Z2503 57),Z3835⟩,⟨(R u71 Z746 71),Z1571,Z2760,Z3960⟩,⟨Z905,(R u101 Z1891 101),(R (R (R Z3074 u28 28) u58 58) u59 59),Z4045⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1139 7),(R u101 Z2311 101),Z3574⟩,⟨Z545,Z1341,Z2583,Z3882⟩,⟨Z794,Z1603,Z2824,Z3980⟩,⟨Z932,(R u101 Z1934 101),(R Z3234 u59 59),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4097,(R u65 Z64 65),(R u65 Z64 65)⟩,Z997,(R u57 Z2067 57),Z3334⟩,⟨(R u65 Z424 65),Z1194,(R u126 Z2375 126),Z3665⟩,⟨(R Z651 u69 69),(R Z1472 u30 30),Z2647,Z3923⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),(R (R u120 Z2909 120) u128 128),Z4006⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1050,(R (R Z2164 u108 108) u122 122),Z3456⟩,⟨Z476,Z1235,Z2465,Z3786⟩,⟨(R u7 Z710 7),Z1553,(R u120 Z2686 120),Z3945⟩,⟨Z881,(R Z1814 u100 100),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z4027 u48 48)⟩⟩,⟨⟨⟨Z285,Z4155,Z285,Z285⟩,Z1089,(R u44 Z2226 44),Z3530⟩,⟨Z512,(R u121 Z1280 121),(R u121 Z2525 121),Z3858⟩,⟨Z758,Z1585,(R u120 Z2780 120),Z3964⟩,⟨Z911,(R u101 Z1898 101),(R (R (R Z3102 u92 92) u108 108) u122 122),Z4051⟩⟩,⟨⟨Z334,(R u71 Z1158 71),Z2336,Z3589⟩,⟨Z577,Z1378,(R Z2592 u122 122),Z3895⟩,⟨Z799,Z1626,(R u120 Z2834 120),Z3985⟩,⟨Z944,(R u101 Z1939 101),(R (R Z3258 u125 125) u128 128),(R Z4072 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1862648 ok1862648)
