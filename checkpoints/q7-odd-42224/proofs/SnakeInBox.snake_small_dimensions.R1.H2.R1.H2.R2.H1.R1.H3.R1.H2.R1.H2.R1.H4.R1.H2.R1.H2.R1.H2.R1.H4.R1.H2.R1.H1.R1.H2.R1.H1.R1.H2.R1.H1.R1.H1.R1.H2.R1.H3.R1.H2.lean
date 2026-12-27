import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201194520) (lf 57349) (lf 57349)) (lf 8486322024707295297670) (lf 13758931085) (lf 69826438324327)) (node (node (lf 253959) (lf 126456722931776) (lf 253959) (lf 253959)) (lf 12953460911) (lf 8191327264458147414166) (lf 16980599019)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 69825498701911) (lf 3260675)) (node (lf 53328528744465) (lf 46734143692805) (lf 9003074083391570215076) (lf 3277139))) (node (node (node (lf 1089541) (lf 1278031) (lf 1089541) (lf 1089541)) (lf 11745452195) (lf 53331750395921) (lf 16175194289)) (node (node (lf 2214731785) (lf 15302418532) (lf 2214731785) (lf 2214731785)) (lf 417827) (lf 1008925627905638552) (lf 68726725247036)) (node (lf 119307280507017) (lf 12953575583) (lf 140202699579551) (lf 3211543)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 1892553) (lf 3285391))) (node (node (node (lf 319495) (lf 13892943916) (lf 319495) (lf 319495)) (lf 792728653582860428) (lf 5839151123) (lf 2056437)) (node (node (lf 1237139) (lf 16107765832) (lf 1237139) (lf 1237139)) (lf 34088551858214) (lf 53332555817045) (lf 69827176415294)) (node (lf 121506840682651) (lf 35738356260913) (lf 123710025179297) (lf 3195179)) (node (lf 11476983971) (lf 13490512009) (lf 16040943787) (lf 548871))) (node (node (node (lf 13490135177) (lf 117659958689846) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 14832836821) (lf 16443547861)) (node (node (lf 116558702772356) (lf 16913129596) (lf 116558702772356) (lf 116558702772356)) (lf 12416639129) (lf 123709890928845) (lf 141304358772929)) (node (lf 3468267126628559306774) (lf 1153027620231053472) (lf 7181492323) (lf 3195205)) (node (lf 11611185285) (lf 1925315) (lf 132507057823949) (lf 15301927012)))) (node (node (node (node (lf 548899) (lf 123155503644696) (lf 548899) (lf 548899)) (lf 1515687) (lf 8707854109071898083468) (lf 13503584176538449985582)) (node (node (lf 9961593105864873607174) (lf 13422362691) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686289) (lf 9076798001593970114710) (lf 17114816731)) (node (node (lf 7895918115861830975622) (lf 139653010145376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211759) (lf 69825364418591) (lf 3350935)) (node (lf 10625756950164884619280) (lf 55531042021381) (lf 61029808136231) (lf 3244381))) (node (node (node (lf 9463472261) (lf 15033663584) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 132506252353741) (lf 132507057660081)) (node (node (lf 5436088337) (lf 1966275) (lf 5436088337) (lf 5436088337)) (lf 12282388643) (lf 1794139) (lf 1153060609606975724)) (node (lf 155037179559963) (lf 140200686117047) (lf 9371950412022486253726) (lf 3326235)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 1974473) (lf 3187075))) (node (node (node (lf 1368199) (lf 125355869110316) (lf 1368199) (lf 1368199)) (lf 1062946280693858444) (lf 14698586323) (lf 2056439)) (node (node (lf 14161240211) (lf 14228774996) (lf 14161240211) (lf 14161240211)) (lf 135802505339063) (lf 68725987057749) (lf 140204310388959)) (node (lf 14832378013) (lf 35738289045536) (lf 141302345474257) (lf 3309873)) (node (lf 1351717) (lf 745549) (lf 68726792478821) (lf 13422362631))) (node (node (node (lf 95117487743109) (lf 16107618358) (lf 95117487743109) (lf 95117487743109)) (lf 16040452263) (lf 9003002018649834406084) (lf 17114783927)) (node (node (lf 47830836387863) (lf 123159530176596) (lf 47830836387863) (lf 47830836387863)) (lf 16845889707) (lf 123709890863261) (lf 141303419248833)) (node (lf 14966595743) (lf 565315) (lf 15772475619) (lf 3227975)) (node (lf 1368103) (lf 5436448837) (lf 132507057627309) (lf 1966215)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 1351817) (lf 778319) (lf 132507192058031)) (node (node (lf 1695889) (lf 1695939) (lf 1695889) (lf 1695889)) (lf 132503030833297) (lf 123709622509769) (lf 2072701)) (node (node (lf 1677901832) (lf 139653278580836) (lf 1677901832) (lf 1677901832)) (lf 69823350956063) (lf 123710025195735) (lf 3326217)) (node (lf 123705863954589) (lf 125908377215173) (lf 60480052314150) (lf 3244383))) (node (node (node (lf 11074117765) (lf 16912711804) (lf 11074117765) (lf 11074117765)) (lf 3984766962290204688420) (lf 123709085524113) (lf 1007715)) (node (node (lf 11879587985) (lf 17047249022) (lf 11879587985) (lf 11879587985)) (lf 4094058533) (lf 14832853203) (lf 1153060609204256988)) (node (lf 120407060603027) (lf 12819292319) (lf 53332622934096) (lf 3178789)) (node (lf 8265006124671490523280) (lf 44535120453701) (lf 7315742819) (lf 1277959))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 7449485359) (lf 14698569875) (lf 2056419)) (node (node (lf 10537345157) (lf 15034081376) (lf 10537345157) (lf 10537345157)) (lf 7010591510958326464662) (lf 12839492374438441861196) (lf 9445881521099197104318)) (node (lf 2214846487) (lf 141300197744817) (lf 8302034753247350751392) (lf 3309885)) (node (lf 3020201989) (lf 12175328519692063703106) (lf 68726792233005) (lf 1695879))) (node (node (node (lf 95118293049477) (lf 13087801408) (lf 95118293049477) (lf 95118293049477)) (lf 35737416622125) (lf 52232641372183) (lf 1144050110474928310)) (node (node (lf 47832447049751) (lf 138552693194836) (lf 47832447049751) (lf 47832447049751)) (lf 104465551409306) (lf 139103053717661) (lf 1157564758318907584)) (node (lf 12819095703) (lf 1614019) (lf 59930162520101) (lf 3195211)) (node (lf 10846928735012479320070) (lf 7315497029) (lf 139104127393965) (lf 17046757502)))) (node (node (node (node (lf 1335443) (lf 12886179904) (lf 1335443) (lf 1335443)) (lf 1342130966160048171) (lf 1827023) (lf 16175194349)) (node (node (lf 1695903) (lf 14362894422) (lf 1695903) (lf 1695903)) (lf 132504104607889) (lf 123709622493337) (lf 68726792364093)) (node (node (lf 10268893321) (lf 16913399932) (lf 10268893321) (lf 10268893321)) (lf 11732696719620923834398) (lf 123710025162911) (lf 3244303)) (node (lf 88521223381137) (lf 8412634141899923931268) (lf 9076870067985174806694) (lf 3178861))) (node (node (node (lf 13221798021) (lf 11543273516) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 5839167571) (lf 811059)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (lf 491556) (lf 16846151899) (lf 69827243532351)) (node (lf 14698111123) (lf 140200551833775) (lf 123710025212121) (lf 3227943)) (node (lf 3615787041520735256611) (lf 40136872591368) (lf 15906726115) (lf 12214255623))) (node (node (node (lf 10268778629) (lf 109963377180726) (lf 10268778629) (lf 10268778629)) (lf 7449600047) (lf 50583239802948) (lf 1728691)) (node (node (lf 85772108710020) (lf 15436734566) (lf 85772108710020) (lf 85772108710020)) (lf 9076653869361651826838) (lf 123709890977949) (lf 141304359002337)) (node (lf 6375596059) (lf 141300197630113) (lf 9445746396616225063072) (lf 3277119)) (node (lf 10773348923200854310916) (lf 1925325) (lf 132507057873069) (lf 14362402902))) (node (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (lf 1369129474381414416) (lf 51682885550102) (lf 8389615707)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 137450900242586) (lf 9298154428528259072156) (lf 3195139)) (node (lf 35736342749209) (lf 1613893) (lf 59380406698020) (lf 3342667)) (node (lf 12282355879) (lf 14832771277) (lf 9298240007368015970476) (lf 105563317338136))))) (node (node (node (node (node (lf 155653) (lf 13892780056) (lf 155653) (lf 155653)) (lf 1368229) (lf 15906611405) (lf 69826438324271)) (node (node (lf 385031) (lf 16107700288) (lf 385031) (lf 385031)) (lf 16174686383) (lf 9076798002144061571222) (lf 16980599003)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 8389107757) (lf 53332690001951) (lf 3285391)) (node (lf 53330676293657) (lf 55530236715013) (lf 1892455) (lf 3342675))) (node (node (node (lf 2483101701) (lf 1695900) (lf 2483101701) (lf 2483101701)) (lf 15772016811) (lf 53331750363153) (lf 17248952557)) (node (node (lf 3288473609) (lf 15435874371) (lf 3288473609) (lf 3288473609)) (lf 417811) (lf 977398781112287384) (lf 141304224653533)) (node (lf 14564139161) (lf 17114341567) (lf 8265145767599913156766) (lf 3227927)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 16175112393) (lf 3309935))) (node (node (node (lf 581639) (lf 116559775957036) (lf 581639) (lf 581639)) (lf 1062946280693907620) (lf 6107586579) (lf 2007267)) (node (node (lf 1269907) (lf 138551887888456) (lf 1269907) (lf 1269907)) (lf 34088551858198) (lf 68725987057755) (lf 69826371108926)) (node (lf 10537361549) (lf 35738356260897) (lf 123709890961617) (lf 3178801)) (node (lf 15235080355) (lf 14564335817) (lf 16846250155) (lf 1597447))) (node (node (node (lf 7379382255801213173892) (lf 123157516910646) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226795) (lf 14564368581) (lf 138554908639444)) (node (node (lf 1237015) (lf 17046683727) (lf 1237015) (lf 1237015)) (lf 12953526425) (lf 139103322218709) (lf 141304224686305)) (node (lf 10805829787) (lf 9445602264933327044768) (lf 6913024035) (lf 3227973)) (node (lf 15369347237) (lf 1925339) (lf 132507057823917) (lf 15435874311)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368201) (lf 1695823) (lf 132507192090855)) (node (node (lf 1187975) (lf 13423370312) (lf 1187975) (lf 1187975)) (lf 16174686381) (lf 123709622509781) (lf 2089211)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 35738356211743) (lf 105784551419033653416149022) (lf 3178761)) (node (lf 10625756967207516225552) (lf 97926090784102505085681668) (lf 60480052543558) (lf 3277149))) (node (node (node (lf 1122437) (lf 15302099044) (lf 1122437) (lf 1122437)) (lf 59926672416805) (lf 123709085556881) (lf 17248952529)) (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 12282388627) (lf 6376104027) (lf 1153060609606975708)) (node (lf 10671595675) (lf 140200686117039) (lf 1843297) (lf 3178785)) (node (lf 123708011454609) (lf 8486430125394151096454) (lf 131956832239816) (lf 3219847))) (node (node (node (lf 1630343) (lf 126455380754476) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 14295916691) (lf 2023651)) (node (node (lf 10537345171) (lf 14362001487) (lf 10537345171) (lf 10537345171)) (lf 105015642841255) (lf 68725987057741) (lf 9445881521099734106334)) (node (lf 14832345229) (lf 35738154827808) (lf 141302345474209) (lf 3326257)) (node (lf 3020202019) (lf 745539) (lf 68726792478765) (lf 13422878792))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 16040583343) (lf 1761367) (lf 16577781975)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 16845889691) (lf 139103322218653) (lf 1157564759124345056)) (node (lf 10671579287) (lf 581699) (lf 15504007331) (lf 3260743)) (node (lf 30239724199971) (lf 6241787981) (lf 139104127590605) (lf 16912449543)))) (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 1515657) (lf 909391) (lf 140203907735727)) (node (node (lf 1302663) (lf 14227767363) (lf 1302663) (lf 1302663)) (lf 12953460881) (lf 123709622509721) (lf 68727732019293)) (node (node (lf 17593863946248) (lf 16108011622) (lf 17593863946248) (lf 17593863946248)) (lf 69823216672815) (lf 140202833862875) (lf 3244301)) (node (lf 106113677910169) (lf 125908377247941) (lf 495452590436827174) (lf 3277151))) (node (node (node (lf 13221601413) (lf 17046929534) (lf 13221601413) (lf 13221601413)) (lf 97318390292645) (lf 132505178546321) (lf 1007699)) (node (node (lf 14027071633) (lf 13422420040) (lf 14027071633) (lf 14027071633)) (lf 4026941476) (lf 16846135515) (lf 2089087)) (node (lf 14698127515) (lf 17114325175) (lf 53332622934048) (lf 3227941)) (node (lf 1335331) (lf 40136939708425) (lf 7449960547) (lf 1278087))) (node (node (node (lf 9739988966106397196292) (lf 105565330604086) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243499) (lf 8043744303020015894674) (lf 2056403)) (node (node (lf 14295474329) (lf 15301640271) (lf 14295474329) (lf 14295474329)) (lf 9076653869361651925158) (lf 12839492372788973043788) (lf 9445881518900173848766)) (node (lf 4228128799) (lf 141300197744801) (lf 9445746397716005191840) (lf 3326269)) (node (lf 6778363941) (lf 1695949) (lf 13429720636300764741676) (lf 14227767303))) (node (node (node (lf 112711552835717) (lf 109964048269376) (lf 112711552835717) (lf 112711552835717)) (lf 35737416605713) (lf 51682885648454) (lf 2056315)) (node (node (lf 84022336846697872777953286) (lf 139652204838996) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 137451705614506) (lf 139103053652125) (lf 1157563658807279808)) (node (lf 14966579351) (lf 1630403) (lf 55531981545509) (lf 3244363)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 9298240007368016167116) (lf 10470227992)))) (node (node (node (node (lf 1597587) (lf 1278019) (lf 1597587) (lf 1597587)) (lf 11745468587) (lf 1958095) (lf 132507192107217)) (node (node (lf 1695919) (lf 15033172035) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 119311307448473) (lf 68727664902236)) (node (node (lf 12416393367) (lf 17047617662) (lf 12416393367) (lf 12416393367)) (lf 11732696719070564040734) (lf 140202833862815) (lf 3260687)) (node (lf 106113677893785) (lf 8412670170696942895236) (lf 16175128805) (lf 3309933))) (node (node (node (lf 1105927) (lf 13087637548) (lf 1105927) (lf 1105927)) (lf 130303739125925) (lf 6107603027) (lf 679987)) (node (node (lf 3422740499) (lf 123158724870216) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 14967070875) (lf 69826438225983)) (node (lf 981871590655615122) (lf 140200551833759) (lf 123710025212113) (lf 3260711)) (node (lf 11476967587) (lf 43985364631560) (lf 16846266603) (lf 12214919222))) (node (node (node (lf 10268844169) (lf 12214460470) (lf 10268844169) (lf 10268844169)) (lf 4058562945784431853606) (lf 6174711890) (lf 9224480056518695862450)) (node (node (lf 116558702772370) (lf 1966159) (lf 116558702772370) (lf 116558702772370)) (lf 9076653868811560468630) (lf 139103053766869) (lf 141304359002305)) (node (lf 4228112407) (lf 869299194036617376) (lf 6913040483) (lf 3326271)) (node (lf 11611185315) (lf 1794255) (lf 139104127639781) (lf 15033171975))) (node (node (node (lf 918828892453707908) (lf 117660629778496) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702701) (lf 122610110881991) (lf 8523833451)) (node (node (lf 118207768879251) (lf 16107880534) (lf 118207768879251) (lf 118207768879251)) (lf 1126004372394033306) (lf 9298167940976408625308) (lf 3219847)) (node (lf 53328528793625) (lf 46734412161093) (lf 55531914428452) (lf 3178833)) (node (lf 15503581351) (lf 15906513101) (lf 9298226494919463764140) (lf 10201096216))))) (node (node (node (node (node (lf 286725) (lf 116558433779736) (lf 286725) (lf 286725)) (lf 12416589991) (lf 14832738445) (lf 69826438291503)) (node (node (lf 385055) (lf 138551351017536) (lf 385055) (lf 385055)) (lf 132504104607919) (lf 9076770979996205891734) (lf 2072827)) (node (node (lf 118209782210711) (lf 16107962464) (lf 118209782210711) (lf 118209782210711)) (lf 1423205656265465900) (lf 69825498701855) (lf 3293443)) (node (lf 53330676293649) (lf 55531042086981) (lf 61029808365639) (lf 3178845))) (node (node (node (lf 4630585349) (lf 14228357204) (lf 4630585349) (lf 4630585349)) (lf 15771984035) (lf 12396576851988690042896) (lf 16175177937)) (node (node (lf 5435957257) (lf 15436636262) (lf 5435957257) (lf 5435957257)) (lf 3691405331) (lf 1008925627905540248) (lf 139104664527069)) (node (lf 119309428072601) (lf 106115691372719) (lf 9371954918371161129118) (lf 3277079)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 1974501) (lf 3342703))) (node (node (node (lf 1122439) (lf 117659287601196) (lf 1122439) (lf 1122439)) (lf 1062946280693907596) (lf 102157552558725185994768402) (lf 2007251)) (node (node (lf 1466515) (lf 139651399532616) (lf 1466515) (lf 1466515)) (lf 30239925518358) (lf 68725718605909) (lf 141304358953183)) (node (lf 14832345243) (lf 35738289143856) (lf 141302345474265) (lf 3244337)) (node (lf 15235113123) (lf 7969930299079227113608) (lf 9224444023324234498218) (lf 1105987))) (node (node (node (lf 1155085) (lf 125356540198966) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 16443449557) (lf 17114783975)) (node (node (lf 30238247673875) (lf 17047347326) (lf 30238247673875) (lf 30238247673875)) (lf 105565532897432) (lf 123709890928797) (lf 141304224686273)) (node (lf 10805829783) (lf 1153027619828400288) (lf 15772459235) (lf 3342661)) (node (lf 125905692565637) (lf 1053962173398220994) (lf 139104396091597) (lf 15436144742)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 1450149) (lf 663631) (lf 140203907735787)) (node (node (lf 1302673) (lf 1695811) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 119311441764553) (lf 2056427)) (node (node (lf 18143619768329) (lf 16107995236) (lf 18143619768329) (lf 18143619768329)) (lf 69823350956087) (lf 105785658228184424664121374) (lf 3211529)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 60480052543526) (lf 3342685))) (node (node (node (lf 11074084997) (lf 15436316774) (lf 11074084997) (lf 11074084997)) (lf 59927477723173) (lf 132505178579089) (lf 17248952497)) (node (node (lf 9731940489) (lf 16913031292) (lf 9731940489) (lf 9731940489)) (lf 1466531) (lf 6241869907) (lf 1153060609606910172)) (node (lf 120407194837147) (lf 140200686117023) (lf 53332690051105) (lf 3244321)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 1925227) (lf 10200743943))) (node (node (node (lf 1122313) (lf 16107536428) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14698602707) (lf 2023635)) (node (node (lf 14295441555) (lf 14362992726) (lf 14295441555) (lf 14295441555)) (lf 105015642742935) (lf 68725718556749) (lf 9445881521099734106302)) (node (lf 990879889489084556) (lf 106115691389105) (lf 123709622460577) (lf 3244349)) (node (lf 55528357404707) (lf 876611) (lf 68726792429645) (lf 1695751))) (node (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715651750) (lf 52232641470487) (lf 16577781943)) (node (node (lf 30238650327059) (lf 126458065109076) (lf 30238650327059) (lf 30238650327059)) (lf 12013887643) (lf 139103053717709) (lf 1157564759124345024)) (node (lf 12819095707) (lf 680003) (lf 15772442787) (lf 3342663)) (node (lf 56628540137507) (lf 7315529805) (lf 139104127590573) (lf 16912539772)))) (node (node (node (node (lf 1204359) (lf 11544002604) (lf 1204359) (lf 1204359)) (lf 828759099600830600) (lf 1712335) (lf 8855513644349823500462)) (node (node (lf 1433735) (lf 14228676692) (lf 1433735) (lf 1433735)) (lf 16174817457) (lf 119311441666201) (lf 68727732019261)) (node (node (lf 2147688456) (lf 138553901154406) (lf 2147688456) (lf 2147688456)) (lf 69823216672799) (lf 123710025195679) (lf 3162383)) (node (lf 123705863954585) (lf 125908377182341) (lf 16040911047) (lf 3318163))) (node (node (node (lf 1351813) (lf 100067101294636) (lf 1351813) (lf 1351813)) (lf 97318390292621) (lf 132506252353681) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 13893173320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 491570) (lf 14832853147) (lf 69827243663455)) (node (lf 10671579283) (lf 17114325167) (lf 53332622835744) (lf 3309861)) (node (lf 2617548835) (lf 44535120437257) (lf 8255299691) (lf 11543085063))) (node (node (node (lf 9740205138888510980100) (lf 12214362166) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4228243495) (lf 1744981) (lf 2056371)) (node (node (lf 14295441541) (lf 15302516836) (lf 14295441541) (lf 14295441541)) (lf 9076653869361651925142) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 6375612447) (lf 141300197695665) (lf 9445746397716005126304) (lf 3211583)) (node (lf 55528357404677) (lf 1679555) (lf 13429788191944845393964) (lf 14228185172))) (node (node (node (lf 112711552966797) (lf 12885549120) (lf 112711552966797) (lf 112711552966797)) (lf 1369121227842879504) (lf 51682885648406) (lf 8523849851)) (node (node (lf 84023517438318590189256710) (lf 123159664394326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 137451705614490) (lf 9298167940976811344076) (lf 3162371)) (node (lf 14966841503) (lf 1728707) (lf 59930162274341) (lf 3260747)) (node (lf 12282290339) (lf 7315496973) (lf 9298240007368016167084) (lf 94568200896536)))) (node (node (node (node (lf 1597603) (lf 1597596) (lf 1597603) (lf 1597603)) (lf 11611234467) (lf 1712209) (lf 17248952559)) (node (node (lf 927837191354318982) (lf 15033983072) (lf 927837191354318982) (lf 927837191354318982)) (lf 1466419) (lf 123709622395033) (lf 68727664902204)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 12953575607) (lf 140202699612375) (lf 3293455)) (node (lf 123705863938201) (lf 1630279) (lf 1892581) (lf 3211631))) (node (node (node (lf 73735) (lf 109962706092076) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 5704933395) (lf 67076786634802)) (node (node (lf 5570224147) (lf 125357748158536) (lf 5570224147) (lf 5570224147)) (lf 34638307680279) (lf 9224371956933029675162) (lf 69827176546398)) (node (lf 10805813403) (lf 9371810785588483047582) (lf 123710025179345) (lf 3309863)) (node (lf 12013838499) (lf 43985364615176) (lf 15906726059) (lf 12885426183))) (node (node (node (lf 110511187435657) (lf 13893025846) (lf 110511187435657) (lf 110511187435657)) (lf 11879702699) (lf 5704925252) (lf 16980549861)) (node (node (lf 116558434287748) (lf 1966287) (lf 116558434287748) (lf 116558434287748)) (lf 12953526455) (lf 121510733455517) (lf 141304358904033)) (node (lf 6375596055) (lf 1153027620231119024) (lf 7181475939) (lf 3350935)) (node (lf 15369281699) (lf 1925327) (lf 139104127639725) (lf 15033491552))) (node (node (node (lf 139271) (lf 123158187999296) (lf 139271) (lf 139271)) (lf 106114751783085) (lf 135804653084887) (lf 8523833435)) (node (node (lf 100615985504407) (lf 138552827412566) (lf 100615985504407) (lf 100615985504407)) (lf 4362575917) (lf 1826911) (lf 3227907)) (node (lf 53330676293663) (lf 55530505183301) (lf 59380406452260) (lf 3342673)) (node (lf 15503646887) (lf 14832738501) (lf 9298240007367613317292) (lf 13087473688))))) (node (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 1450151) (lf 15906480269) (lf 13503516619794991923246)) (node (node (lf 647215) (lf 139650862661696) (lf 647215) (lf 647215)) (lf 12953460909) (lf 9076798002144061472918) (lf 17114816747)) (node (node (lf 6715326495144419672198) (lf 138553498501216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1564735) (lf 69825364451415) (lf 3326211)) (node (lf 10625612834976808763408) (lf 55530505150469) (lf 61029808365607) (lf 3195229))) (node (node (node (lf 4630814725) (lf 14362574934) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 114912724066449) (lf 141303419347153)) (node (node (lf 3288604689) (lf 1966147) (lf 3288604689) (lf 3288604689)) (lf 1499315) (lf 1008925627771322520) (lf 9445872513900345131228)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 9371954918370892693662) (lf 3326231)) (node (lf 123705863905425) (lf 127008023060679) (lf 1876169) (lf 3252619))) (node (node (node (lf 1237127) (lf 123156845821996) (lf 1237127) (lf 1237127)) (lf 1062944631225090188) (lf 14430150867) (lf 2007219)) (node (node (lf 10403111059) (lf 14227767375) (lf 10403111059) (lf 10403111059)) (lf 34088551759894) (lf 53332555767885) (lf 140204578824415)) (node (lf 121506572230797) (lf 35738289143840) (lf 123709890961569) (lf 3260721)) (node (lf 8338730055520019054755) (lf 630851) (lf 1941613) (lf 1597575))) (node (node (node (lf 1207006482650996740) (lf 126456051843126) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 12819226791) (lf 16443482325) (lf 17114783959)) (node (node (lf 30238650343447) (lf 117661971955796) (lf 30238650343447) (lf 30238650343447)) (lf 12819194011) (lf 139103322218701) (lf 141304224555201)) (node (lf 12819112095) (lf 1597507) (lf 15369789603) (lf 3211591)) (node (lf 1026915284114751620) (lf 1679437) (lf 139104396091565) (lf 1966087)))) (node (node (node (node (lf 1204357) (lf 16107372568) (lf 1204357) (lf 1204357)) (lf 1515685) (lf 647239) (lf 140203907735783)) (node (node (lf 1433745) (lf 1597519) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 119311441764505) (lf 2056411)) (node (node (lf 2147688470) (lf 138553766936676) (lf 2147688470) (lf 2147688470)) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3227913)) (node (lf 106113677910173) (lf 117111747322053) (lf 56631426072614) (lf 3211615))) (node (node (node (lf 1155205) (lf 1966236) (lf 1155205) (lf 1155205)) (lf 2213825486369090469900) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 10805715085) (lf 17046683715) (lf 10805715085) (lf 10805715085)) (lf 1466515) (lf 14967087323) (lf 1139548161054703836)) (node (lf 10537361555) (lf 12819292335) (lf 53332689952801) (lf 3277089)) (node (lf 8265006124671624773784) (lf 1646665) (lf 7449976939) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 138550008840236) (lf 40133852209157) (lf 40133852209157)) (lf 4228259887) (lf 14430134419) (lf 2023603)) (node (node (lf 14295474323) (lf 15033172047) (lf 14295474323) (lf 14295474323)) (lf 135802505322663) (lf 12839366271999406669900) (lf 9445881521099733975230)) (node (lf 2214846491) (lf 141300197744825) (lf 9445746397716005191888) (lf 3277117)) (node (lf 6778298403) (lf 876635) (lf 68726792429613) (lf 1105999))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 1450033) (lf 47834326425623) (lf 16577650871)) (node (node (lf 47832446984211) (lf 16107864148) (lf 47832446984211) (lf 47832446984211)) (lf 16845725851) (lf 121510330736797) (lf 1157564759124213952)) (node (lf 14966579355) (lf 811075) (lf 1876069) (lf 3162443)) (node (lf 56628540203047) (lf 6241755205) (lf 130307497500845) (lf 17046683655)))) (node (node (node (node (lf 1335431) (lf 12215091254) (lf 1335431) (lf 1335431)) (lf 58827026554915) (lf 1695943) (lf 9372022478413690945710)) (node (node (lf 1433759) (lf 14362001475) (lf 1433759) (lf 1433759)) (lf 16174686353) (lf 123709622493385) (lf 68727731888189)) (node (node (lf 10805780631) (lf 139653412798566) (lf 10805780631) (lf 10805780631)) (lf 11732417495893667069982) (lf 140202833862871) (lf 3211535)) (node (lf 123708011454623) (lf 7822338331541218279556) (lf 15503777959) (lf 3342687))) (node (node (node (lf 1613957) (lf 105564659515436) (lf 1613957) (lf 1613957)) (lf 130304007577771) (lf 1728595) (lf 811091)) (node (node (lf 1204243) (lf 116561655005256) (lf 1204243) (lf 1204243)) (lf 409636) (lf 14967070931) (lf 69827243663423)) (node (lf 14698143899) (lf 17114325151) (lf 53332488618016) (lf 3211559)) (node (lf 6644080675) (lf 43985364631620) (lf 16040960235) (lf 11543830572))) (node (node (node (lf 9731907717) (lf 13087719478) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 51132995625029) (lf 1859763)) (node (node (lf 14295474309) (lf 15435874383) (lf 14295474309) (lf 14295474309)) (lf 9076626847213796245654) (lf 139103322218715) (lf 141304359002353)) (node (lf 2080595991) (lf 141300197695649) (lf 9445746397715736690848) (lf 3244351)) (node (lf 6778298373) (lf 1794253) (lf 139104396091627) (lf 14362001415))) (node (node (node (lf 918820095555379332) (lf 13893107776) (lf 918820095555379332) (lf 918820095555379332)) (lf 11215908654132681342992) (lf 47834259308566) (lf 8389615723)) (node (node (lf 84023517546408279781031942) (lf 125358687682646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 137451705548954) (lf 9298167940976811344028) (lf 3187075)) (node (lf 1318945) (lf 1859779) (lf 59380406698052) (lf 3293515)) (node (lf 15503515811) (lf 3984911095072614285324) (lf 8855504637150434525356) (lf 100065759117336)))) (node (node (node (node (lf 873787397950718084) (lf 13423050824) (lf 873787397950718084) (lf 873787397950718084)) (lf 15772000427) (lf 53331750395977) (lf 16175194321)) (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 450611) (lf 1008925627905638600) (lf 68727664771132)) (node (lf 119307817394327) (lf 12953575599) (lf 122610245099679) (lf 3326223)) (node (lf 106113677893777) (lf 56630687899719) (lf 1974503) (lf 3244399))) (node (node (node (lf 188423) (lf 11543371820) (lf 188423) (lf 188423)) (lf 130303739076749) (lf 6107619411) (lf 2023669)) (node (node (lf 369322658980085779) (lf 126457259802696) (lf 369322658980085779) (lf 369322658980085779)) (lf 34638307581975) (lf 1810525) (lf 69827176546366)) (node (lf 88521223397517) (lf 1581121) (lf 141302345490649) (lf 3326247)) (node (lf 15235063971) (lf 14564270279) (lf 16846282987) (lf 12886007872))) (node (node (node (lf 13490069641) (lf 116560447045686) (lf 13490069641) (lf 13490069641)) (lf 12819243183) (lf 6174711876) (lf 16980549845)) (node (node (lf 116558702723204) (lf 16912449615) (lf 116558702723204) (lf 116558702723204)) (lf 106115288719513) (lf 139103053766813) (lf 141304358904001)) (node (lf 6375858207) (lf 1153027620231119008) (lf 6778806307) (lf 3178821)) (node (lf 125905692565667) (lf 1794243) (lf 139104396091621) (lf 15301640199))) (node (node (node (lf 253969) (lf 125357211287616) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 9076798002144061571270) (lf 17114833147)) (node (node (lf 118208171548823) (lf 139652339056726) (lf 118208171548823) (lf 118208171548823)) (lf 8389140541) (lf 69825498701915) (lf 3252619)) (node (lf 35736342700049) (lf 55531042054213) (lf 130307497681093) (lf 3227987)) (node (lf 127005875298467) (lf 15906480325) (lf 1957999) (lf 109961363914776))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14b40874a3d8306043a51dc57b0c6e117251cc37f12dd28de1bf845e937b040416a492182020b8416a46b18cfe22c447286810c8220cc49089bd0d6128d62d28910937b19fc45888e5137a28ce2f2891a823b047410a4a3183ea0b4a3bac78b0e070f443818774945f01d41244a2d8c6215e2515c21f048d28a608082d6944f00fc02082c4944b19d44e443fd8af218c434e41b183621aa41fe89bc94470a9c18e82f494430c0c159476f834a0a4c3b74a1f81120c6c3acc71b0f421d6250ec169143702c404e41df83ca077c00f4a198dd206a42ac4a1782ee0d1a50ac30d06890a0e141809c933719fc4cd4a138b52207a508c299050a02723b7c2e306c51bde37b876f07a1283e08083a7090928362ad857894170b0c16080ef03de07b44a243ad8f561be21d4c3ad0b420ea24ddc6750d3906c635686ab0bae17944dd41af835e02340d84a09814602841a44a078b5e16cc2bb4a0582de12ec2924a03887211d2500c3b9014a0eda4ffc2b50c7611724fec6350d8127ee323864100d627c24fcc8ef0dc623a24fbc19b033a21f2356c6ad0c821ac24fac6010d7927ce31a869e93e327a404e89ef82560cc417a49e9843627a24ecc21b13b127b61d3848893d71dc41e849e9865e0bca4f3c23d029927962d0888093c719a416a4937866a24da4f0c6850d161baa4efc5a91209277636c89db8a2e199c36749d9825602724ebc6530905275635585a90de1274e10e82f893a30c1c18689cb05e9273e2d4891a939b04cc1f249cb8d0a1a2c48e4983863e260a4e4c5010d81271e0b189a185ea0be40b389a0938b09ec04e49c386660b524e0c1f9065e0b424dfc9b3103d26f634089bb8d060f924dcc65f12a526de275819d136b10bc24e8558936716a441749b186560cb404e49af863a0b524d6c1f9013926ae17f881093530bf417f884e934f0c1c17a49a5893a067409349a3855e0ab400f49a184c602724cfc4bd07c9267633f86a69337183c366476b8f421daa4ccc7cb132f16a43f44995874e19ac24249938cea173c34e49918c661a7a4c7c2d5131b192417a498b92fe21ca4c4c1f505520b5a4c3c3290cd21b324c2c29f056d260e190809c92f307e44bc832505b3193c16c498183ea0aa4168497f8b52220a4bec25f12f7059c04e4979864a0b424bbc5a9109925d6140809c92e70c8c17a49718bce1aa24b7c43908b925b6333848292cf259c4b5c28712d30a2c4414967906e0a5442649658cba17b435447418f561d024b1c2e3050e085244ac895003d25862ad857a92bf1f54464809c92bb16a4477495b929a22f24acc5a711d51cee3d0873a92af05bc09d495581120f4438b87ab0ee1254e27886aa92a3111c242494d8b4a23024a5c16b018e041a493c5010a651c7e27886ae8e1313a426c83e48c43111c23f461f8112015438a87a90e150e1e09582f485f70224384871e80530e1c461894b0052216414f832310e6073617f82b48053073430c86210c3e252c1c388c30c1e183430985ff0d9e193c42c829f0052072415982ff10e625341b04029917e193c42c829f0f9622d42d288bd0ab6163401481e9042a02b441e82fb05ca0a7c056883d0f9622d4493809d103e06644a7c06b0169249e14f80ad107a193c3e588b511160bd41798249026a04dc10e83e500e6007a17dc2f504920d840b180af013902b618181d3056500a62d288bd0426082c0148303124e20f2014c2b303a620f4327864b0f9622d444580ad013a00a402c82fb043a007c09a82f485f70bec0e38135003d00a63e5806300520922056c0ad049108060e08200929b1f2c45a82f5103e058c0cf809c929719a44a4c3330d9d251e0c183468dff10d42aa4387928e18fc36783870dfd22ce14b86fb80d609221c3c9470c7e1b3c32e88bd039a183c45f83070c8a1f2c45a888b07561834309829f0df622e41c384888df70a7c2ad8307116a222c16182c101de03c40f781ed0df6171c3568921103d1bee3e588b5116622243e4857903ae002c37c86fb0e2e022404f8936928f073430c86a8928b002c04486f90f561c5a4a1c29f0dff0ccc42c46fd80161bfc37e4941853e0ad21c3c0e3058507360e688c3070e20f43658665117e18fc35485c70bbe22f449fc55b03a615e249ec4390d5624ee25f845a92730e1449ac00b07a21bf43d38772839b1b4449c87c9111222cc36586d1060e199c45c866910b2199445f8387107a07342d288bc839b0c042e7855b0af215dc34e86a103aa073431a86770cf20fbc16183d101de1de4383c00b0e121c1a1c3c6d10d960e1c2f388c30cd2216433288bf0cce22e449a8939864621ca49ac5c704520c1c45987c905fe1a7431a8934870f1b4419a8386926b24d407882c2870f1b2c33288bf0c7e19a442c86d10cce1f2c45a829f070e24de19b809c926b0b041a2834703de24ce0538931811209d438a87a90e850e1e42c88b9060e22cc44487c9013e0a44317843511761aa446189310c6219dc33c832310e60b04161850303de07b407780890b4a1c5c45e86fb0df21dc400583d10b9a0e1c2bb4931858603ac3ff85a5117a156c31e8439125f22dc069881e925b0b9c122492b8342064404e492983460d82493c2ff10e61b7c147835c924b0f8400f492381d611da490c4df09e60f92281c0f10a060c2c48fc4750c760b0a1c8c39108d1) (q (ReplayFast.packedGroup 6 0x2bbc441827f852209fc04e45498f3a1bb20efc7bf10ee21c449489f703320634264809d04360bdc09f812f0482077c2a449e7843a0bca376c6ed14de29c403a80710472279a538cadf029929be0358a71048924a6494888294bf01c411e89e793460bdc1798133159d27660a689d9048124a63df887710e2051c3ce8a930dd91e762f485d907ca04cc4f382f68ddf1a3417946ed8492090c038821d14dd10ce02e843288e308a44b384708aa31544315c289013915460b3816d029a01d411a80711346297c17c447190a611c43df88770d2215440ce8199126e1bba2a8c85308e21e74315830710a61a4437688870cea0a7c0a3855105811e763df8877028e1a443778929126d18ae36e88828aa32a4435f84fd0aa1161e1e886070ee21eac3ce45518b0e124c31585508b0f21ec21c863d0b0e167c440492980d62a4c3a3c14d0e5f0b9c120447188e224a444147098e8e1e843974471828e132423889f710fa0c1c3df887710e213dc27e81751522221c19a8513013a032c54c44f78246154a238c14713ee21f4183829f0f7e21dc16082c3152607a410a804d00b601844398471152224dc443447189fa154c2aa8493083a11c443d41479556051c27b8709106d2786369840515751c2640a884110762784384814514f127865858a75063a21043db829505260a044f0809d02562ab253ac31d10821edc5618a750fe92c3e27e847e94eb0b741ad8177033e063c53a809c95870c74348845515860b7c1ad4b0b863a210452b82dd05260a041af818f1615295e18e82dd06b913de0a38a57161e0a1c27b4b158cde041416a44b3896612bc367454b808e01243f8866905b513de18e869108aa13dc16e854a8b7f16fc36781f90caa0b4a2a5c35b0a960d72589c6e906c92c46309862e961f295c40c4b0d82021202585c09d16130a9c023804905a12c1e1538b058d1a087c1794b038c1a1b32573c3f9080618ba572c2dd06b5295e555896715c9051e555814714ae2052570c68d0b6e16f457386cc94af2aac0a3883715c22134374884103461edc25f8af910a219d434d85c712ce1ba41b0830713061afc21a8a5695f32be456c4ae78c9e0bca565c3230da1051e25f814715962b9c40f845f06fe20ac580c5a5105d2bfe284850712a92b9e1438ae495972b8425f887110ee1efc40c8709043e1a345658ae7048e17644414ae1955612fc570883515922bf64248afb8b4a213257cc68b06460a1436f8a1102560bdc17a864f055a2a6c3664ae985c62ba41b24aed95da022257bc531076211ca574c5a50dd52b865748ae095eb1f6427e848095c3214c5708882830f02240c38aed8e2a1ea43954ae1897e24a62d28549959221fa0a3caab12fe16a4576884d105e0a1c0a345458036004c06e4147897e051c3e387d10e12298c10f845b0392090c3198ae089f32b84122414788aa1a4446e84d9034613e42a2898312520d6c2a4814706e20dcc10983c4828f1c2410f868d05ee0bcc0a389a315e7078412044f9886213e22a2c1a309b2150c2a28361130613e602f84f8890f1b8456c4481890219342434af18cd60e9c2434aed955616a4576884c95df04ac17b8a71843a29c2576cae912fd2bae171835a86330c643acc75901111c6e3d0871a95d30a1c348845515ca13da573c1c914c50bde17b865505e12b9625f814b14c6116c0e4863315c70924570c5c70d352b7e4ec8244929f12cc25a82f4886710cc4a74add860e2a443f8898289f302d4202806b09f12b6e183836095b30c8c1b04ad780be02d256ac60d0bb218ba4ebc6670a2e12444eb86ce95a70e9c23f4ad188721162567c68d07c92b3603881e1048d2b2e038814713460be2564c98508be116c2ba8ac78c661a6a07dc0fb09052b161818aa2935b0b5416980fd13592b0e0cd81a909ed2b0601a80de896312c4257847e957f038c23a4abd864e0c9404e4975852625d22dfc6690da21b3c20d86550b7e0b4c0fe8614957700bc03d4ab986720cec04e4ab78202049a55ac8a907c917ee2d285fa8da7016c05a46d18da619243684ab385c60d92558c5a910e52abe31f86ca955712fc5554aad854e0bd2555c303153d2aa634f863308b12a9e21c847689f70a4c1b244f789f60f5c27b4aa58b4a2402551c6750d3d2a8625f8a84953f27cc15a4a9d81c613f42414a9b8b82089a54cc06b152e007c02b81e1016a0904215821f07c92a5e0ed821d04812a5610e81c6952707244c24a918cea1b02547c7a90dea002a3b1c7a70ec52a3612682c08e1f1e9c3874a8b8cca15ac32d4a898c9218fc2f286a692f30b744bc4a87890a121c226852480ef101403b4a8594c20ad2541c2ff110d1de63bc83d09503171c3574a7f853e0b1253ec64d08d129ee21183ba92f70b5c16a826712f529e63468a2294ef045415b804d0392085253ac97914e7038c0874a7181a229be065801e94db0dfc22e45638ac2158c49a4a6b8992116a534c63308b5299e14f8a2094cb039c072894494870dfc5214a63856e298631d845a94bf1a3434783e494bb03ac1614a5b873e163a52cc28d04fa0272238c4710775295e2ff862e94ab23cc06988328e2f1c5c0444a538ab6162a528c1d312c1293e2f88a2e949b16a44624a4b83fa0b4a524c43908b5291e372891a948b040c16b47738ee60f42521c55b0aed29060808484947f) (ReplayFast.packedGroup 6 0x21c600d87c68eb31b7c3ac48578126271a00fc7e9003d20ee3ee8870903b1fb442b47fd8f5e1ff23eac7bb10751f1e3df881c8f871f5444a47b38fb21f0a3d5c7e50f551ea63d987a88f4f1f843d347a18fe21e823cac7b70f291e1e3e587868753105c1d443e58fa20f923c0c7cf0f011d7601d875c86e7012c1b943678f8a0d9a100c04904010eae20b83aa8f071f443c143a5881e0e921d1c40f07450e8620783a0874b0dac1d243a386d60e8a1d0c36b07410f963e383e4803b00741f2401380260f9200dc01b07c9007e454801e90e3227400f4857915a007a3fec7fd003d20ee42b801e903b21c400f47c39132007a3d5c8a5003d1ea640e801e8f4f228400f47a19162007a3cac83b003d1e1e445801e8f07224400f4781911e007a3aec7c3003d0f7e1ef801e86e70dcc00f436786ce007a1bac375003d0f561ea801e86e30dc400f437786ee007a3adc75d0eb51d4e3ae87528e971d743a5473f8eba1cfa394c75d0e511c9e3ae87268e231d7438843d18f2a0f42044c7950111002e3ca800a8e031e8438044458f4e111239cc7a70e711cce3d387328e471e9c39147698f4e1da23bfc7ab13d50bc63d582f08eef1eac3c347618f561d8238ac7a90e2911163bf84448e3b1e0c22247198f0211121e8c77707a1022638e80888e2b1c5404447058e320222005c70500151c06380800a8eb31d6457c49ad85c226b2532c03f14c927c615389f08b0f104c2c3456386de158a0d8c3710361271e04c89c68c3f00f430f498f854e263a3acc28f0eb128ae2ee8a2a87530dcc1d449e9854e27a24e0c2a7138107c602081f081e700fc07941f3808207ca222c36d088918262098608884b1034212438d86d20e32303c4130c0d143e208850e8a171044285450d882214321c5c3690715015601e805480a700f402943a580860e921d1c04307450e8602183a081ef00fc07b40f5807e03d237cc3330df1287620c8a1c872f0dc41cb4063808a018a084c0470211041e023810684030984100461588361852292c4190a49114e1ba845287330dc41cc439b86e20e6a294c4190a51148e20c85228a4f106429346178836185a1d5c3730755297e1328a9a940b1064502494b808e252a4fbc3290dbe0d8a4b5c55b0b191bb6534869e88e31b8411cc5170aa5077e0ef86ed0472205c11c81df12d611c24e2c4390c4f03ac23a44718fe620bc4c2829f0eb220cc31384711346117c2ba897d8b4a20aa238c675053e208440d87b1099220a4374847106c125ae0ef87710472077c4b58817105e1acc4be499f8e4a1c6e38d8088875b002c1d6872092fb1a4417183650dd220a457484c9159220aa4b5c23903be20bc41987598dbe2b6237cc6690d161b5237ac759062d08e611c81df0ddb0c745724471860e29741608a9108e21afa11cc23910ba077c0a389850dda234420c841512f91bb60e48417112210642648a6b08be10dc319843906f217cc46685c70aea090c12488d5043a01c400f80c109121516325863f0b0107ee0fd826c85e31be400542398a8a0bc40ef814708aa25ac1b086e9133e215c37686f503c2076c11c801f025e0bda4cfc455028e077c178896b1152267a2a2c2f103be051c2a2455180ae08522a2c45512d6151422a885710c61544376454588aa15144cfca930dd925ae4cf898285e3077c0a382f112d61dc442e496b882a10644b5897d8aaa1ba446e496b8d2223444b582e306ca0d6c19186ea92d713242d28ac911a91dc616f8747863a0d6a178c1df05e22baa313c3150586057454845f389921a6a2a8c1c907c10bc60ef81470d22260c0358747029a032c06882f112590f862648a6285e30b8c3698a9703c60d9431383fb003e0f842f940b1816225f2174c2891389077e4b5877110320ba40ef87bf10ee21c41538b070aa2132443e81a1125627c410d868f05e20f9409f82450bd2220a4ecc6390af115460ef88190ee20a9c17487bf10ee21c453181c90aa2171c4d188870d1604f417a49a38cea1a6a3b8c2e902ce20640ef87bf10ee0ccc1978887013a24ac33a80af10fa132453181c915c50ba617481df0f7e21dc438814708aa20644d18770939b040c16a4771854e2c1c37686f500ea08e41f2813305e11bb62a887710dd9268e17481df0f7e21dc0a38455065e0cc404e899f80d61d1c37ac14d006a04bc06e44f98016076437a87a90e610ba617481df10320a9c3df887710e227dc0cc818d099227c404e86730d1e1a3410d83e500ea13e2174c2e91105152631c82b685d3077c3df887710e2051c40c8549065e0cc404e806b14de05342f485d91399077e40c885303be0b9417449698a2e24a621784910a9d0ba617489690f7e21dc438814708aa26140e485510b8e1dc412086ed043624ac43e879d89922b1c535477180ea297a376c9d9029a0904099812f0b7a03741f2802b07f602d22a8c243145e092410e821f00e2007c1f289a3025e1a3c17a42e98f7e21dc438814705d2097c2a842e9860e1fe41748177053e0b040f48a7685d31fe4183829f0f7e21dc43a886f10e21ef40a38a5d05820b0c4c280e703921d1c03a806b126e221c33a86bf152213f417484c908e10ba634d845b0b8e10dc12182e705d2087c4cf447184ae06d426284cd0a161e443c787a70f561ce43b883d10c0207ca0efc85308e221dc3df81df10e2))) (q (q (ReplayFast.packedGroup 6 0x31be1318267038d31b61f2801b003a0dd41b987b30a2e199c244847f0926041a635c451018612f2634c29f0565319e534869a98cb19dc2e4869c98c7173c0e989d91441318622e86370aed317e27f853298bb1dcc38c867b0c79316e25f8536976b15745da4c59820219bc247895098af074c2e78a210c6a1a7262ac4bf0d59314e30689868a9311a41bc85490af53146547875f0715313e0518a1e989b0b8407e81269897093c29b85330156057c3824c4984a209342c64c4783fa19b417082d293371b5c332899a988b0acc31c857a9887073c37e4c4183a609d261fc4f30bca1aba61dc19f187530f61458a2e9877063c04e4c3983362aca61bc5170dba1b2a61ac0a5014214d25dccbb908e530ce1bf89fe985b0c2418582fb0e2a1d0c61684c309961de4618c275185f19dc2e5869c985b1c543a1869f0d4219dc33c89550ba209d2615c18306952646264899114d530a61cf8478984f18ec23b4c25898619e434f4c238d3e1a741f984c30ee530860c2834a979f13f45e74c1f8e0a307653a82b4983727641594c19982a15da60bca750c7916460f48590982b18c434d4c1386f215da608c3010689303e05b82f0981b121423f81730182041a58ac481090a2a1c32c81751629300e33d8c02981710e42394c0993fa0b02603c38314e930162238468980719f44aa4c01809a09bc10a4bff8c6e162a5fec5690cb52fee33e86bc97f303ac52e863b08e92fde23a863313912fd61cf858a8ecb0e34383876497e71a0c26d86aa81c3194c35440db81b6003c07044fb833e13ea5f8c75106092f3e5e786ca97df0c2c5f6c17d068d037e093819901bd070613081c097d7075c15b4be997ce20744f3c2ad13cd2f9e157812f05e907060e0822685070a5c1414be5853e0c3416149af854e26ba5f1c3a117c31da43b94bdf82ca041a5eec46917b700dc1cc4bd9887e110449a4bd7844a071a5eac5170c412f4e34686dd066619a45814bd1861a1b025e7c5ff0b152f3614783609797140435e4bc9898a1a7a2d9c5b30c792f1e21c8a6a978b10f422e4bc389fa2a425e0c15102ba14ca5dfc43d0c792ef61288586977718042c54bb98c6e163a5dbc60d0d0e1b2a5dac7730abe1bf25d9c7b1103625525d8c28f03bd1e6e2e983d187a21e6a5d7c7e7114e25525d6c90d12021b7448847758eea133a4f1c32913c5103620684110a612eae1b6836908b12ea651387b8974f2d145b28954974b234c44f87df12a927b633589ec87eb2dc449a423182fe1c12117c5670b01019e118822f07ea019a5d1c179068d2e8603a8408973f238400e8013003620725cec4fd0d8122464648890963f1a0c340880300262c7a5cdc65d0bbe1a9a594cb9316512e6659185e511052e5e2148554972b179c2f88ab49727177c2f58ab591ba2ad2594c90d11aa179400e801316512de62f38b78972310bc2aa4b8f909a177c424487190e220da5c6c0e305a92e2e18a83130e2d2e2653a8772970f056c0874b1f90061a043418b1e970b2d6422d8b6f96e22dba5c1c4c10a652e0601f803d02252dfe5be891b0dc624225bec6d90dae24125bdc3eb07d2117a5bcc5ed12192dde1ba83770cb51d46005875096eb1034208853496e70fc422f4b7188b60fbc22e4b6f8e061e2c2684b6d96b21c5438d87850f26142c21c896f08b60fbc2684b6b804e0bc439b4b698dce1b944824b6796b2142a5b2c36d06d211725b1ca47110e1b5c4414a478db6291a5b0c5ed0cba1aba5afc2f116bb1e3c2854b5b82f205740874b59887612ac22d4b578a0203da5aac439087a0eb61d680f696a7054c0aa86c083172bb40c54b518826104435e4b4f86da0dbc31e4b4d82d605325a5c43b0982116a5a4c6810bb61aba448c01311212d1e1b2835f064e2962591c87716452c760098b1c968b00fc01e81109687141407b4b41861e0c44382477b884a1bdc3bd4b3f81c604422dbc5b70c292cf60c188289677217400e801300361f5259cc4c1098e1de259bc423083e2cb259ac7050ed20e8a599c55b0b1d2cc61bf8a3a965f179c3564b2d89fe14144aa40bf887a039405f4b2b908221342f28b2180262c82594c01b0f4d2c9e21e845a9647007400d80130f8d21c635586830d5a17c42ee8877164600744384b2581121e8c3034b238d561ab434086830be2004a590c01b003a1e5258fc01d00361ff258ec01d00361ea2448c01d11212c6e27e86ce963301ac12049459202073c44d88cf0fb6251258bc4350dba1562585c67515220d1c1a2869f02aa12ac28580a70f2f0bec3cb4af986ce1e044a24aef854e08740ed81f5038e192c16b82d301fa0cbc04e805b05120852575c31d15d30a1c5754ae3843a1bbc00e4adf851e1ba41b04acf855e2c1400d4ac988960abc23480c3158f190417a4ac38d1e12f255dc481090619ac1d54aab8aca196a54dc2af055a0f7a1c8c66107212a66099868f144529d615082a30df929c634781371445084e105821305a529be347889905e927ae1538333138f1a2c179405780ae02d24b9c68b12e509f613e828d11512636327898c916313fc28087790e061c64383855f0c7922b633085809153260c04e812b05ed229615682f891430a7c161489d853e0b0244cc13907bd2256464821d043e004c448c01b0f85223e10d821d0f060272445ca8f0dfa1cc43b985cd03b1) (ReplayFast.packedGroup 6 0x344c66589189a2b087411f81db048d2b8e17f8852847f005c00889d300ea08fc57141f783ee2a52315c21d002e00444e9862b15c60bdc03a8c6f82560ba600b82e9152d2c6634289b88c57005c11f8b190162097c637816d0c5515b62b6834898df087400b801113a6053445284ef003926ae14f8a5c8adb060c4d58344847f087400b801113a60ab403a806b003a260c49b856d114a1a340b689f1067a31bc135823f0b892c6610e80170022274c15681db152e2c6403a801d0ada2294637816d0139344e2f885dd003934460a284689a1f1aa420186aa9a1b17b434186ae93a704cc3478a9b13a5342e4ec82b688cf119c43449c78646271a680c31f05ed33f62758cfb8d0a1aaa61cc43708b5119e42e8c39033e1eec4c1846699ef2f8c2c549a18caa3202233cc39034621743dd818f142230ec67e88351a022634683886d08ce0d743728cfb10d5119e3dd885d187230ec680818f142233f40cf883508ce0d5c4d0868519ed26863dd885d13420a7432386ab10d6342618182b49a0f1a2c6404d0587561222681c3031325340609e8c3899ff0c0c4dd4cfd84360bdc099813f19fa091261cc467067e30e41478cc910d633fc3dd81df10be340403880cf02861f5410e82f69a03035c0678a970fa933fe61c828f08ce1eec42e898300d60534496813319fb17a42ec8b3a99f7218c33a885b0f72215466bc303056a0ae46178c231977074453a4c39987221ac562883499730dfc6304c3988ce1b9467586ad0bca2cec34186ab0cbe32e414c8cd7197630e406e4cf983a60ada30bc59f0c2d32e641a87bb10ba260c65c8cf790d62b166318ac499eb04cc0a64cb988ce1eec42e86e50d5a1a141b08cb914220ab41c34cf383a60ae2678c29506b533be14a836099d7175c3564ce98d82096435e4cdd81121e8a111c31f04460bca66cc36506be0a644d84b038d0e2c0a233c7bb10ba05243ac8466958b1694432446799ba20d425f886d08ce3364562886a99b31b9426f84f319b233ac354446799ba20d425f846710be33a4435865d10ca074c5314ced852a0d92675c6811675229634688a499b3100c66c4ce9867e051a673c1c9097e298a66ecce7051e052c25f833f19d20914124821d03921f540678cdc99d3179c20185d910d62cec26e814710bd339e147814b067e035c01a885f0492179c0a3886a99cb086c1204ce38d1e338609982f48ddf16f43774cdf80e200d41244cd78dca00443428cd719721aa4356865f0cba12fc41a886503a63376531885e99731a1437285e50bae2cec26f81330d56191c65c82f499b71aa461f8cd989be175c59d4cd78dca179c1478cc900e232a426f8245043e2cea07dc44f01f53356488830d10c9334e2e684cb0d41334633a8c6513761a7c2e684c312a9333e17f82b8999b0b7c16a4aed95da062254ac2ad0ad6076c54a4cc585f205d46624ccb8bd217645cf460b843e176430585c4958704cc5614c2d8d62197c26d86a691632d3c4584b8596ca2e125f1c36b17c52d561b68b5495df005c5774a0f8cde283a537c01514dd2f5e2b68bd68bfb132455145f58bea0f642fe48b1882222c21a0c34118592db62088b6c970b10445c24c4b96ea312a64ec36919392cde2088b3695ff104457f4af98eba2be2596c41116592f8e2088be282d70b740b54cb185ba32c2628c36918a12f661b68bd896ab00fc5aa4baf91b62eba5d9c82117652bbe1708aee95c70ab4571497b992225ea507c495141d30f62f48c3c979319e45e440bf854a02fa537c68f14dd32ee00a8cba8aa30a242a84c818dbe320219cc669067130de3338c36948319bc5204bd7855a2f5a595cb951655215e0468856904719bc41141038cde040a5a4c65d16912e562ee8b949727176c5c94b8f96f22e3a664c6e5165d2c864208b208b2f01242cb4c718d1a31c21d4c04b07510eae02583aa84772394009823a998f179c48d4cc584c60cf2661c21b05e533062ad837f0af532fe10f82f8997b1354270801c87070e0c0eb857a8477239400e801b0f4108ce264814185fe2a7a016c069001e00e4016823304760bd405a8409028204ea643c175096e1492537c139055e006400783e314de321c17c4cbb82720abc00c800f07c61a145378cb985f232de18f822697ff2ffc23b4cb5863a0a9c169455183c21542659c66f14f10efe24483bf09052f8e28084ff17c532c665384fb157932be2ed86a8995b12fc51b4cab854e07e419782d2995313cc3564ca786ba0d7c1408c3a8207113c0818488994b108c0c285369947108c29a4ca18ab6296a64fcc65184532761be83831269326e28089c90c6611ca64cc2d702e20b4a64bc81105fe1fe264ac6750d79324e34583330d993246023804905ad0ce60fc833905a528c61548a3098ef072c37e4a79818e31da0b5c2a7063a0b5416981f903ea32241438293013a22a40b58a79044d323e18786050d7d323625f86aa99170c044c94c8998760d6a643c263044d321618e835c990716f41134c81865631fe30986cc98fb2e2c38b8c7b8a0a1b0263cc41b08321b2a0d8c65d0bbe06c435486510b0131de0b5810898eb013c08a46898a261a2436741ff855207fc16b4b1d8056049a2cbc59707552916154837290470aac52242d990462c72168c2d905a1286e0b18a1a98e710dc3198b9d097931c6342868f173d)) (q (ReplayFast.packedGroup 6 0x34a61b8846889f7074460f4091812213ea452c091114908fe048823e848f02441234975812225d266cc09119b132f60488cbc9a270244689462b812218aa644c0911911286e0488a1a994f024465341b1812206c2636c09118d905ae048816a996302446584b1581222c5261dc09118750a0e0488282968f02445a340138122004a00dc09100352b3e0488ace94b3024452c4aef81222bba13ec09104f922a604888a8803b024400e4abd81222af2058c09101612ae60488ab8926f024449b49b1812226c23acc0910eb12b760488adc935b02444d6427f812209fa4bdc09112f52a1e0488a869423024450849fb812227ea4f8c09113e1260e0488982813b024404e492b812224aa693c91505fe2202571cae310d5348626f85dd047532ce428830312392bce03a8af298df26a44428303106d317641882ff10312a0e541891c984302444a7801b00260f945bb4a8189e2232410f881494af00dc234446790a6119c40b460b8972196a2b4c5690d1a182a50ac4bf0d5d26f626c8921889a2b0a472cb8f109e178c48c48e18de21ab246ec86b10be13c440b48d590862d8447548d18a660fac29a48cd91e220c427784dd173d232627884db09da0b62447cb8f0d5d22360718877854e0b5a420c59f0de1200e33782a712411f463a983048f9b066c5744783850e077a316c0630429106e05083bc882b0e7c239440b897e2a021eec2d319660b421edc2df03360d6a1e9c50114050b9e34286ae8373157c0dc414181c611e204dc66f137902460a088e101220b9c46e86e307b60f741e982d9013313ac356409182822384342884111ba0b9c20a841b1a560f4c1ed83dd10ee23740a088e105b22104048833f05ce026c04c862d0dae0cf45f389e719be1e0a048c8e105ce1a1404881c908161f3435784bf07b60f741e98a63119213c416c47cd91a2295c0718101147a200a205c09111a2233420588dd11aa239428081c9054e1a1417384bf0d5e18fc32f88c91406038c20b830708330b6c10482d4882f14044fe82b688170f741ed83d30d0a0b640e482e7082e1abc278840a882f072432f840b94c62322048c8dd11a22354472868505ce0244466840b0c5a1aa4356865f097e2924464440b87b60f741e982d905ce090c10e82490a021a14038878317ce0c1c4e486c30c6619ec33e84750816032c401440b911a1f34205818301d20d24299853504a20fac055895481230b9c3e8841707b6026404883dd08320f4c08182d9142a090c4478248942b0a2c46e488f80e2223a46ac66918b9210643b88dd10820bf42d28cf311a923665a0885d84e630820a0c8770282210417f88dd18ae31ba0a0c87705fe23740a088d910ba0ae40eb8c6e916b045401182b890bb0bfc69088e51a360fcc33a8a1510ba237425f8d270a560b9c44687d10f9a105c1ed809901220f7420c83d3056a0ae431c82a1054629d40e4800b0f3e1cf469483cf09560b6467486bd0c0e07c412182490b52163c03888b5073e223c08188cc9a531e4433a888d08161dcc2d78d290d7e1af4188850a91b321dc17f88d91a4b18d415a48d990ee237446882ff0b4a167c2d488d511b222d42ad83831a4934b637b874304e934ae145862e942b22343e6840b1a42239433a830d142a1b0435f89bb15460d1c2d7825107e612ac5a980a712a934a62d885af0b9223542d1859b116a2fd446c4d27882a1064137862d069605dc2aa4d2185ce237420a841908361b7431786d104de0c1c1a24d17830a0bea43bc2e711ba105420d88770b4a16a414a88d5116a18bc37486e511a2238468b88c918c634844204d25911a1f342058c1d193d34861ed83dd07a6348c69080cf05b1348e0f0802f049134863e8809901221e0c44781db0485345e2648a3694af105c20c863f0c8a1222237c46f0b1d17ee1bf857c85cf237417385fb07b6295c2f188d50b3e236414585c707ba0f4c50681c9048216a445a8a4311920b6403880cf02861e0c15681c70ca20be252bc8dd0bf60f6c5ca8ccb0516171c68b8a570516106c10481e90832217444e83070da2239468d835d10ed347e33786209a2f188c46e4c9984e60d0263cc27312a931be2d288d495970a7c18682c08bf7210446e8acb07ba0f4c2fd4acb91ba0f6c1ee8aca98bb19fc36b8c7885cf23741ed83dd05ce2cac565cb2918de171c49f42e791ba0f741e985fb11c223742f188d5046e345c2e3862314ae217417388770ab608a446e888d0816106420d85a9116a15dc1be82ff0d3a26ec63286350cf223943bc86d10e960c1c1608347068a0934053827485cf171c11b85e30c46295c42e88d50ab608f444687cd08162b2c47286750b5222d414f863d141a290c2bb83830d36073c1be82e7095a05dc64c8803021e039407584450e023172565c41908362b2a68ec2a501ca0b1252bc41908361be44728d1b14ae21da68dc2ff1375345e46c859f11b90b9e25f83db07ba0f4c1b082e7029a0b6264cc3db07ba0f4c0cd82d898df167c46c49d3897e153a27dc4fb1306329a452cc9919560272174c8ef04662412123c27f0bd2091211fc8a5002e087411f89d3152e02c40ed82e9048e04ac68b49d3843a08fc63782f6914b005c00889d3043a08fc00e8c6f11491cb639681889a330bfc2fe4d178806053268ac63905812a7654e86c09a27005c00889d31a2a) (ReplayFast.packedGroup 6 0x18044aa8185194534b65dc8145108234b424f8e0501a6381a702c0d31c1220b415d810b18ba37b45f6882701761c8c15a86350c762f2c5a884730c020e7c61188c29a5b34b47024bb9828a21045dc80e30202380c24f89531c1214044134e09904e379423c4bb9828a2ee4701c49b12b92ee60a28bb91c06381e2808e05104d380e0a28d2d12a6127a5dcc14510822ee4476895310592ee60a28e031c0a127c32f82e10d0a033423080d51c0e0c1c4c082d10f0e1ecc0f4839f1771381e4fe82b505fa1abc41785e71029105e3608633082e209a702c48f1049380e0a28d2d01a6127a4a9c4f10cbe1a144a98df98d5e376631186f09a5b0b84337848f131236b20a2c1451a5a12546fc8e010a0237640718a029c03346447e4df99a3220c26ecc2e11bb2370a6efc18d1b1d37664c083070b522a4448c4dc39a3236c2696c14508aa0b8442083ab093e19bc08089891a5a13f424481030cb219143298c9116ee03446b6cc5d1ad934b622a849f028a040433782e1100621dc18381f5152236c462e8dc293ab2a4441841459bf2051424a826781c6099a1e9c3d311f1099e4ea8a03059d05161338df9092a210415d810b028a209c4168501087234b41888dd9030a0d0c3d8882116820ad439182a301e611d26ecc827087214043d8882108ea14cc6ef84bf1bb934b621c85011a5a05f40c2881b0f62208436086c30c0a3762696c4390a0214d420b88d981560d220a2c26711b20c1c17082d10c922f9c068814491b337e4133849511b2275628082cf8b5223ea0a2c6490c9e012416781f5124a0bcc17a81c1028a377246cc6490c7e1b04319845b097e2752219c2bb1382027400a800d002e00ec3e787b30a0210e429984bf1bba11d446c879484cf37e415382e105ae07d413389b2882f140440d87b1104211d436086c30692234446c867b0cfa1814696426785aa0b5c13383071922125406580d10f661a141988b77013a19743d3841703a6007c21987949bf30a9c22a88411bf20b8424f81010cde0b5418383ab103e2e7422d845d097e0dfc4158dff8d0a379a6fec2b5068e14b44fe4b9d886e18cc5ce84889bf71afc6478601165937e622a849f02020eac1708df781960344153866f19220b5416b81f506ea0f7c24483310a4937d629683469be702a40c34df1868614ca6f7c64913e137b61b5836d112e14042394deb8efe1c8405d4de99796161431e4de78cba1abc35585df0de137964168de3873e207a6f0c03f008611e26efc82d11b220526eec63f0c9236f26eccb711805236617e8bed01761c9439188d91bb1376e139834a9bb32fb436183470c0a061438d4dd7865e0b4413082f280bb011402e4dd58bda2594124827f0de1374647e83d311e135b66e18824952b21ec28081fd0cda22361d48633111a11d2420cd6d10823744452c2e103fa19b417e8815054e21dc54a8c91114a03e42a887a8908321046e84d418cbe35026e9cd25075314040fe866d13921af418385ff05a6195c1d44dd18cda07f417082a710ee0b4c0908307068a09bc10a8dbf83920ae26dac29d056921066e88dd31ba236d46df88411631374e22a8db49ba30b840fe866d020221da3c6c78d0f4a134c1e786069b9f130c26585af0b0d2fb61888bec817703cc05d82b49b9b14046054b35881e2cd26e5c5f111c137261b58c9b112d371e01f8043154e1f5a5f0c5011392326c56885310cf619f41d183e917c1371615180f29b8717f44184dbd9b7a1aaa6e0c255143d36fe0698d7a9b7b1abc2f386f09b77034c6d641ff8cda07fa6dcc17d0a6536de34286a89b6b168424f4db399d2161c35e4db18196034440e4daf819603443d94dad819603443e14dab88922b0a6d4c19912f52ff63408bfc9b4f073c1784da58b3e203a6d1c3b91402014a290c5210d9d36860e988469b3f13b46c9c013003a364a6cec5f11abd365e1708d968a43148404e4d9b8d162f9a6ccc4890d0614926cbc1fd05a136560d281930139364e00d87fc9b23113c1ba4d8f833202726c6c013003600743d34c6d802631b2219c291033210ca6c5cc91157226b2058c3070bfe13f4368405d80ba027202cc059163a02c401a82148417082c0934bbd8b5e2ef26c4c0cb0f8d348617e86ab1a1e1aa44198d2110a1361e288823a88e3122c0d184e508e1361633f86d90d950ea61d48598997b135465e4d83839e1c1a6c0c9031aff167c4824d7d8be2089a6bdc87905fe23c26bcc4df09e62cea6bbc5a5122505ae16e816b009232d26bac5db0b0135ce2d2890a9ae3167c47d4d6f910235b62cf88829ad71b5c3554d6989da35726b3c1331ab935961f783b69ac70ccc15382da919b115446488cc948b0aac5224cbd89c2122c65e801300360dcc3104d618922155a6afc013003600743d94d5d8036004c00e883a9ab710942984395872a0e4c1f2801b003a0dc26acc01b003a004c3d54d578db6254a6aac60f186d270e15389c295a712445694d538db21b7448c4d5181c6044a6a6c68b1a99353e00e87869a9b0a9c32d4b999106175c5cc4d4b8dae2e6a6a4c047009612126a3cab90d9e1b342908d458c2602726a1c12b0a45350635889529a7f23a427588249a7b242427588329a771aac2ee8d3989be224269bc15b022534d62e386fa9a67093c60f4d3183d20c1c1684d2f860e276a695c687173d)))) (q (q (q (ReplayFast.packedGroup 6 0x140446c80611c092366413850118ba35b446c80e308ea26b631d82b491b30b8409380d5019a05dc62e82b513aa0a74183853316120b544c084bf0c7e193469448a581a6037c32882e111b2011402d8061137e038c4e0809d0662260445248d981be194444689ad01c614046438ded140637446f088c71af623624dfc88d0a02328a4d6c0df135a0b8408188a5002e363a4d6c0df0ca2034c4468501190e37b46f089ad01c6374423c82ff081e23624d6c2e1131222924acc8c31a3222da452cdc31b59223670088e68ca30b84081866f02022c5416789891ada10ce06680d506e5037e170810301be0e763df839d02322a521cec881073a21ec20bc2e10a0237dc4c5439d91020b84081866f162a0eac170866f0202040c43b81e9162a0e742d38b3310fd0ea628084750c660ea2133c10305c219b47038119114a374a06fc10301be0b843368e07023207f433682e11ae21404446411983fa19b41708101162a208c6cb898900b20dca06fc1190cba197c31f864705c2040c06f882b04ce26b4030841684cf20b42ad8101162a0b5c1ce81e90b1d037e08c865d0cbe18fc3238103059e099c280865f05c2037c0308a3b0c7e191c6d4812681bf10cc280865f01be375c47640df8c7e0b843238c910cbe382407182d506620cbc04e80d100b6032c06f44338a0218fc170865d0cbe23ac50180e3131203441e9c0cb0f4d099e47b88e705c232441338a5111710b3e0658e0a82330464167882d0a020b840a0839f137d0b3e08c86510cde209a08cc65101a62564337811900c20b8408182cf11da0f4c07187e51b1d0b3e08c8433059d379625f8a48886714040308a3b08650b3e33782cf023319bc08c88ed11f2375e51c88be8233375c2808e0901c604642194dd78cde22e44738a5186fe294411f8dae92b319446eb8e0d01a619bc32489591bc938362d3890a92b31404030843301c6280c4ac4dd781a6194433786491bae23b448588f9117e14045c184bf1bcd375e6eb811980b60114324864f05c227bc04e81191381375e33786491bca140470480e308670b840818127033205dc33786490c9e042c4f78dd70866257a704ca0308f20e7c45b4d8f8c92193c4f781271bae363a6f2c8f71bce137c2798d5f1a63176c3548bf78b4a1bc2328c65117ee26ca20bc8270a0220b44128a03054e038c15d810b024e25ec16a8177013e0c1c20b4bf78ca20b8470381030196382c0698bf699370de42be4bf784ce14041708061054e32ac34289ef013a06640938a3b81c616a450188ee84cf0b8403088e7054e32ac34289ef013a066413381268ca30b8408183ab162a326c170865102060eac58a8e0701a628ea528c8f914a2211251dc2e1054e32ac34289ef013a016c0cc80cb024e03440718d3116ee28c41838a3b0a022fda51dc8b911ce21141bf81d3147519463288de50b4e20aa6f2c2e102060eac58a8c9b904e0b8415385011c12038c16a83071bca326a4d6c9ad104d19461708e070206194403080cb0b4e382c1538cab0d0a27bc04e819901a6049c13388ea9c170b840808b15131203441b94e07808e012443b465185c2040c1d58b150ca223dc48588bd1c0714046fbc39f028119462d286f10d0a379c35484df17250e5e6f781e301a617b44b286ad0ca21a0434184f30b02004c1cb4def8d0a1aac68786a909be176c17e8b209b9f18d415949ad904a37946e64141828226b258ac101162934c61538685047e32445bb4c8791da245469385fc970710e457b8ad0948b027c4f849cf990e0bd24bfc3f118a1254e342865f0cb5236633a85011546132c2618c8f192a2fb43008955030a0d2c420c0ab0a69126e46c8534878713fc5c141218cb229145204103820629540818841024211544e7849e8537076c10a81c784f60a2404e4121892a0eac08082e11bee20ca081c1031082240c170897f01c6040407c80fd023e048447a8953093623a421c8a030a1220a443e83c3054e21f43ee87db119e0b8415d810b1a6220ec0fa8aef108e3624183830f1462192c3248dcf042a071c137828304420d2c14d809f15d9373e0dd82f29b130d1c1a280a704e22bb2698c7db11360084698830f0d761ae42d389010ab618f42c682a105462ee2698c7db119e0d1c1a280a70b4e2bb4480855b18910f0e3ee82ff05fa241c423868513e201ac14483c30169254e47a887d0fba22ec24f839f08ee18ec31b858f120a07a4141821503920acc17f882912a6241a4bfc97f13be127c696c0d31051164618386bb0b220b425dcc2f10e6e07c24bfc2e10cde2624414814581a2032c41d410385c221040a287bf12fe13f4280887b0cde040424a8989075612240818bb906e925fe0a28841110225fc071810110f634b443c849b185221ca696ca0310f525fe0a2897f103126b623986330c6e1b04698858e92ff05144bf80d310f125fe0a28455135a25fc24f4c318f8e2ee60688818935b2064170866f13121d260688d88828b05144208bb91c0634b4071804702020a9c651850111fa23e43eb88970cea0bfc34e8aa307e614b4413834b068e323c1838749013e09cc4d68def10891d26282841101122cb43a48c30994737b465189151a4e19d45518c95137633a46e74ca39bda328c23a84790c760e7c0e688c29947232c47e87d7117219d417f8aa3192a323c5f684cb0986) (ReplayFast.packedGroup 6 0xada1e9c6c304ae0f4a281c0850a0a0f4a133c34904ce14da076c30d0a0203b4604449f987a372a1cbc5051b710b5e1a4853704a22582133c24d12c107ae69480f503d6267a001ca95061a1a4405d872d159629ec0018dc914a203b468b884481db0c3453d872d0a02285c1cb85031b9a1b0c0c2839f04ae0b5a001ca9517ca038c00180bb01da191c31f86410c8a120c502826687a729ec59c874b10820d241d4827484cf331417a40ed88d62a541868003021603b413383d3093e12fc6ee8dbd0ca619cc315449f861a29ec5658be50e5a2eac5938bc101ea34a439281eb0e36126e0c28349015614da1e9c3d3130903b62358a9517ca038c1868a7b15961cb414f80030216127c1d785a7190e212441c86850baa212c2ad81ed17d634a421e80ed16e2273c31e81851302126a24fc30d14f62b2c5f2849f190e21240ff8839107a2f1435b81d70ed5127e24f84bf061a29ec396829f11b2379c5288673169d127e1868a7b0e5a2eac528883d11b228dc4244397861a14041cb8dcd0d8627f42c482c080071a44001849f104a35a66898dac893f000c348849f1032344c3a44d3181a21f1a696c967049134a6383870105e21c9407a808500fe2f0463e867b167134562f68ce509be13cc591868114172fdc4b2449f9a2a127c1d78a95061a0a7c51380031b9229ec2d3898507a6282c3488d17904e344c6d74a0b942e0e5c28181851415345624a846b152a000c348810b04ce26141e98d15103e344c06580d10f0d34565658be50452042c5b28d15016e10f422e837f1056344c06887a687a71a4401081d71056344c1e94d15861a1dac53dc41308221b0a3b5c30d0e5a1dac042807f0a0a05f45e08bd1069219ec13a874b16711dae07a87210e4a1c8c178876b03d607b41d28705141229ea133cacb17ca0c342f68985036a1cb467284bf164e2f0422f80f5004e099c3904cf78692258429b4ce597ee1ab2001ca95053e000c43c8cd590860bf415a4003952a000c6438ca293cb140444e86c30b122792651cca310fe32960e989849947197440c86851bce137c2798d31164532462d2859d1225321e17e894080072a540858837061a2b2c6438495000618fc32e81ff08162f94071830d0b060eac5ce845c800720f441b830d1596321c235883f10721a145f288d9109207fc35b81cf0005236641e8837102a20fc3da88390d0a2b2c46c8be4990f127c42283af0a0237340a28396800711ac41f87b5106e000c205c84b0b3e2132001c1ef1486102c00148d991b2379c28284bf09be13cc5938ca5164203d42ed87250d521c6c37881ef0b36212a5f0c1e103b61f5254ac0bb10be02ec3488a95102e20d46898b2581962c5606887d495e309ec6724a9d8b4a21a254ac85310b621543dc82fd102e1a145288a9519e6335254ac65d1bce34c46bc4a5185fa2fb41a2834704e209cc54284c70a5a300c360462b953a2282225c62b0896035c1ba4a3b915619d45a749c185e6270417c4953855a254a50bc501061a2f4431a86330cf619f4160850308e61b0c29a82570b12108630385870f4a108417d49df8cea0c345518df517a1275621c843d01e9273e14f863d159607bc60149c182da04ea4dfc6ab1a1e1aa426f85d7112126b62eb8b2a932b0abc0978cbf003507963428b6109be13cc03881e51456004a328c4bf099219424b0c0ab12612366186872d0d86104c46c43d18ab613fc4b0837f070a260435f8dfb0c020f440c282730691260633d86b519ed236618686c113fa1b0c33986330cf619f41608de704ae12fc298853308b20fa442087788bab2bc44ca8a050cb2273a1e8ca0d12c20e141e885d4911b136c6b4484182fa345a396c03f00820b1a1ccc6851b7900ce01983988d6f25841ce46519bfe22122c8c5331be614c22bec1670679000e6528bc10e2e1c141338723000603d22afc3f30af90f062f68db68753029c420439d86fe15f451b857b07e61304318855d0abe34543b986bf04ae1ce40f9439788d637246e689c9081e0e8c33d867d17c21d9c263877e85af2f444fe86c30cf62ea42098b2484cf2eac59382f083ff21241bf883c831b18f435b858c828b1624361410390be17f443540bb817620cc06980bb020623ca08cc3c10755040e05d8103110e2424419811911fe032c52484bf0992247434280d10f422bbc4288de705fa33cc48840df8a020b846fb40bb81be35fc06f818d120e02ec69688e8817719d4481887d191e0bfc3ed88cf05c2040c414811911ea07fc05d8145117502ee28482bb02160e7c1338aa7009a038c05d83bb0b221c941a380a90e35063606f818d1051099e6fb839f04ce038c4d6847684cf164450b8126831b034c081811901be23d4481887d04ce0b5c0a2c1450b4e24020a2c061031a03f43ee82e1028a0ae40fa829b1b410b5e17e82cf908e08fc0a242678206037c43e88e903fe142421c82e10576042c45d839f08ee038c2c8818d009a0ee41dd837f1202099c1a380bb01521c8c39642678cba21f45fb8396831b1f741708127028a06640c68981065e02720ffc2e11bee277c45d40df85c2040c06f839c823319bc16740df81be0b8408186510cda381c08c81ff04ce209a0ffc0d305c222340ff80e3075107fe0fe866d05c2365c0ff82d700b20aac3e188a59a322072328c0df020619444528d6d104e)) (q (ReplayFast.packedGroup 6 0x2e121e9c11518020d221e1c1c90d0a1f744f882890df6179c48241eb90521f743ed889b119e261415b88630c6a18ec4f88b7108ba027c1c48a750f122d0426884ab0d8103b600188090fb6226c5938a6308b6292422f86330876009c076886315962f940738bd1036a2d7a076c1c905fa211c41486850fba1f6c44d88cf0006202415389ef13e2027c0358dd51202073c37e879116821b045ad850a8177000c4f28a51017607ac25f80ed100a060c4a3834b060e0c34137885f054e0ae441286851bce23ac0e9849f108503b600184c7076603b43f943b3830604544a382b5147a0c34133c3d1076503b625f80030d0a379c40582b903a603b43fa87f704ce0c1c6fe41eb817607ac542882483d7000c52889e5081a02ec5f681eb100a060c4a38685069614dc183830d061e09bc055841d10be0a9c17a813317ee210c27d82b883d72a1405dc00314a2279417e80bb0fe6209441088150306045451e83c303d612fc26383d31056115c186829f159626141a48a0917d6126e0da824d14c907ae4128a3d01c6060c08a8821072e298c22d85370a66292422f8023086e18cc05283b509fa209c40f861f13da323c41640bb85fa000c52889e5017612fc0f588051086060c3428dbd11aa126c172885f061a0a7c565834903d209bc53b449b8c8a191c34288c7097e1a444f489ef12be027c144806b093e0c1c24d83e711a2157c27e81c9158628ac448449f8d22344c34282f517ce0bcc09987c3112a0784527449b952a134c3c587030cf61b0435f85050c061c6a1e9c5ed19c907ae17e81eb061a2b2c5f28a7b01da060c08a8349141226141268023077f06d453240ed97ca038c565830d14f6000c15d80ed053e12fc3428de70fea202c4038ddd1b7a2fac3228985039e34a421e8bc50ae60dfc31e87ff0cf60f4c27e83be83d712fc3428de70982131c17e869103d6060c08a8a3d01c6115c4248d131bba0ecc15b81c909360c1c4328685054e2c1c17a82d505b604cc1028a4f1b19126e5ba8a090936141450b850289370d2413781c91092126c05b87a700e22de4124449b8936272435f80f704a2267a24dc4c70cf6300c59c82510e4e2d5c36143b38c760a84151845d004a0bc454787210ebe0e341da83b30a6a37345a1445783062dd451e811507a22fac15b81cf09360c445aa845d08ae15cc61a86b90c79126e15b81cf17d6060c5ba8a3d022a282422b863318f62d5222bca6d08ba01542b9870d0c7a19ec3bf43d18c760a841518a6d08ba0e24178870d0e42015403f8b57186907ae25f86851bce130426382fd0d22000c3fb87f51016344c133830703d6072415881d7039e0f4405b87fd001a27c414486fb0bce203a1e8c801176a1bf43b9867b0d7e18f42d7845718c1099e3488d13054e1a1458382f517ce04cc3fe8d9303c2127a0f5c8010982131c0f5857b0c722fac5e28bb483d720041bf82b70ffe0f444fe40bb85fa000c52889e5072e02ec15d830d15962f9424d82670306201459380ed141607aa133c397081a099a0f5c29f081a202c5f581ea8177000c1cb80bb0fee217c0c18115147a298c22d8a0b00462d540e7886481771a1400182fd14a2279415389ef01762014421818313d214dc299895f083a13f4144806b0eda36f43228ac317ee0c1c5ed81c9172a1bea5fbc2a70d0a27bc4f4895f0d22344c5838be705e622443e185f1005a1bea5edc183072e103416b86bf0c6a0ada3b6c4f309be224444a85dd048902ee1cb8b270176060c08a8a3d14c6116c29b80231492117c5aa8b7b01ee0ed40e787210ec20e3205dc00314162c9c05d840d1016298c0eb81cf146e116c22f87070dfa1ffc31b8439070a1db43b983a10b422eec40643d187a216844064acd843e2b32505c685141619745fb8dee952b19f427f86c094a30db41b4845d1125285e33d86c08abf0fbc2af49e5807e28f43d640bb8cfa13fc6f886c08007000c05d886d13ca2a0c4a049e5800602ec436829f1066279415a485d83960bc442e871693cb1a4444382fd10a2344c4e7c0cb01a21e824b0c30d05fe22844b08aca930313c46de40038176000c431887d061a1f6c467810b11422b2c4b082cf85fa0b3c41445658aca35d24b0c345068e0934053815115d901de0e98c68800701dc00180d310311756383871c8b3b074c41b4077800602ec03b859d1282034c62e433d97b6301203bc0771282175203bc00301760bf4069865f102a1a146de84db09da2a0446485dd1b6e1bc41458243048a076c0f080770f52023c046833d159d23666fc86aa914b20d43a9c1d31835175605d80030b3b034c40b40038176000c2ce885f10f223c417f89de8b3b000c05d88a50b3a1d4c2ea8d6c914b221433a88190bfa17cc63783030b8e08fc06587c70ed701c40f08d2c8bab03442ea4753861a346445587eb11be294442745d5819608fc452459d90a63464435459183a624321cec95d116d000e54a800310f21a4414f88251ad23352001c003152a0e741838ca3106e1a144f3881917ce34c21cec7bd10de21d4085889d114217542808dcd139203c436189e50b1219ec12b8873110216442ce8b3910fe1cfc1ce86b7836a07ca2eac8a1113a042c65185d5106e0a7c3de886f10ea1a4440c8d1510fe2fac694843d164e2f144c282b50ae618f433d83050ea62ce22eac29f036a) (ReplayFast.packedGroup 6 0x33c1b84d4d8956351e21f8472974310a42f48ba09a631a145b04d2d8dc62e6a694c39f13be346635d858a8d6b179c04c4141873e050435a4d17854e2c1c6718d929a2b033c06b87fc9a27010c020858e9a1b17342bb4cf58cda07f416d4ce589220eaa66cc5110b390566009801d16ed017602e83c482a305445a986350585055e0ac815713fa0b0a53bc347068a029c53b442583a210920f5c27103d5142e181850a805b0f5c0164b2d8cba2cb2651c66919b1321e33f8ca290bb197464345ed87f20fec356442585fa2172206c40d084907ae18085ec807b00f40f5402d811a00b23b6c6750ed910862098420976b0dbc5da4059801a0162670c6691a8d140e58c85028537005c14d4cd985c2362a66ac6df19b12cd60218b3493df0a9c4f74ccb8cfe35aa662c68505e932ee3348d4c9947197c6ab4c8789be34321e0c65d07812236271888c8acb19742b24c798cd2358a4e1c669138510062f38cca806710040194c6180b6085258acbe713ce2c52623c4eb09ce135c40a8b0705b10f4632e83d098130a8c15a4c01808e041404e43b392321f9c46d88a705fe0eca5fbc6bb0b5e37ac50149338cea1afc472852b12660d14585c251161524ce55184c5099a19d454886bf068a0d1c28482510bda24ca5f8c7fb188e228a5edc9fb04912dae21c82b5057218e415082a30b1a07c45b5845c971319b4169476d8cf619f4319876c96f70344065801e8efb13343be4a298cde28a25b7c4d915852d7e2f38db696af17ac5904b2d8d0a33f45964b558036004c6a74b438d021a0c16c4b3989ce17c43564b2d8d521aac68785db161f135c16c445188a22b0a53bc15515d908c60bc823094970da41b78576948b24ac0a64a1798e233845cf49ed804e29d24cac4d909d21cee4ca868d00351ad62ad839f08720aec31e89ed1666323c15087250e7607c20a0c6310d6a0502505ca0115fd27b621c82bb028218f455385091b891ad635a858a93cb0dac1b7858a93bf10e420a49bf9b4a20324cfc5a90ffd25662d2880a927337dc1cf86bb17fd24863368a4a91cb1acc19f845501752356013845e9167172434d477d8b9a1a6a1e8c4f307a11db65b78a688ca319bc16d45ef814604522d1c2511261167626f8920876b179435640bb800602ec43c83b5110a167444181c910fa21e42648a9f060619d443788750be6171c5e38b4b14d6117c43d843706f215d41f8887f0f3615142d7859b0b46325425383ab161d167643e83e11109109617d8b2d0efa356a1dac0bb10fa21e4441842503920ed418386850b3a20645f3865110fe074c41b89670bce279c46a82488b3b21f45a58a8508be2c9c013859d0bde206235cc2550b1917be34286910f7a21bc35c88b28b3b1a143b686470cba16741794425817621e4441887d14c60adc31d845d0ca221fc1bf8ab087a317ac35743b58176000c43e85ef10f21fe43de886f076a109415a894113fa14b432883d0884b02ec43c85ef076a220c43e881903921a443df87bd10de000c3fc86850ca221fc0e781d703a620dc18285e70abe1d3442986fd01ca22821dac87d16962a1422d845f164e18cc35f85ff11ca2062052c45f0a6e04540528b7b076a109402a87110ef9239634280270d221ef443788e51167379c45948e58d0a137c35c8b990eda190c32e85c50b3b21fc10f859c91ab01c43e348b390fe073c0e98bf08f231d34182476d804e0de40e487bd10de21d42d6856510fe1cce0e789388d7313cc26f8b2287a3043c08a83d110fd17be05d80030ff221f443c87bd10de298c15b89850c6a18ec15082a313fa272422e85050a5a04540878025075917b66178c788af730d4089457394ea111431e450b985e142a2afc8b313e1142e54f82b5098a2e22281c685137d127e15a8cbb0571126e37e878909a1115e342823f0fba35744ca8a2b00e224921e1c5dd043e090a1c2c4df19e9099e0b48ac282070e1422f40ed89e617c435740bb800602ec076880511d235ec478818313be0d2c412810304de0a9c68d82b90b8e08ac0e48843048628bc37d821b112a257c34789ee81db02ec00180ed04ce233c44d87db120e0ece15a8a9f0c760a8415184c5099a0ae422e8d1b004e15d453a8a8f0ee61cc461781d884cf099c11988ab0fd60ecc2638a8484cf346440840ed8176000c64b82ff18ba31bc48388ab0fd6237c0c18a3d022a099c158802301da0c34160856d1412126a076c183022a0bfc45587eb11be099c01182b1169628f417e80ed06220c3c1e184c708ae243c24f80510b4e256224fc30f06222d0460187230e66076400381b701ee10e431e43c38046117c29b83b5014a187a076c2ff10d607245a588df0fd622ac17e856d04de03b42638457121e0f0c63885ef145d0f0e48787ed13e2239437d40ed8306116c1cb863301d9099e0c18115147a261453182b7098e099a16bc24d141224c20f5c63b05420a8c53682f10e1a0152076c2d70d7d02ee00180bb1012233c44d87db11d203b415a894105722a1431d886316e211740138a7503d62cf41a3834b022a028c5a041eb8f1212fc34287dd0fb6233c34884d11bce12ac48089fd03a62d04522884681db000c40486851136233c34882fd1052211c07684bf1bce24040f581c903ae073c1e182e510c60c345658be503d20f4c0bf8a6504ae1afc36186330cf6))) (q (q (ReplayFast.packedGroup 6 0x126a623c2a719c529de53b85a507652a7635f86c104ae2db253bc8e5148215bc32e82fd105e2e3c27582e694831b8c5964151948200dc1cd81510b4a20bc42684eb1a6105465208037073614ac54e834514f609c40a888a70fce29dc3b686c0953b0c1c1868a9d0cba15bc2d2882f09d61a141538b4919c62ca43574aed847e20d2546c23f0f5529060a883b294431a0c26b8d2c935b169440748c782821ad60e882b88313203c0a8c5a5006d050637e8a750396288201bc141100a209401b82fd0312210a01bc141104a0e6c0a884eb0a5600dc42188ef13f22cba01bc14111d61f4c4638037073614ac623415182820cfc6bd814111e219d401b839b0a5634a40a08150831308fc6dd415191e2264c4754141806e0e6c295814102a22194486882b0312243c37184eb165e212417e8d9083130bfc520415182a20e6c68b814103120bf454689ad0d692a3617e882f126721340658709847e2c520a8c933006e0e6c2958da10e5a29ec1a28347014e1c240a88635151a2bb26d0c933006e0e6c2958d918e5a29ec1a381511b11345e4998141031225045ae8dcb10611df63be884e96bb0bfc4a04b0f8d32117a520c52b14811c2605386bf16a609443844a418cea1cb453d8a910d7e345c1a24933806e05040c4839b10d2205c49989b7135a2162499c86b10aa1ee442d833f15c624ca0c4c39b0fee203c0c486e30fe613ac59787f512c30bf403b418990021eb429589611021050601b839b0a562d740a087df113e234c48686e3105613ac597884905fa36241a3876d16a505066d08b5d006e0e6c0a089ad03120bf435ac5a90d69062652081890d6929061a28a7b0a56074c13882b313fa29dc2d487c8935b1b8c4d2c37f1972171c35684bf08bd1d0e59c83c30d5a026458746b58dc6207c35a883c8e57175c5874189885e12743718345068e09bc0bb89b50aae135c27e86c30bfe26b43174141806e0e6c5ae8da10d2214ac45387e7105e0504489872b18121684460837f03111cae17e884d15de2dea0c4c345068e311405381cf03ae074c547872b0e860624042827482830e6c417819d05c2229c53d852b028201844d280e3020223ec21c8a030eda370c5c241418b060b841cd88c10756050447d866f092604045208e0713122c746c84da196ba00dc1cd852b0f5a2004405880f0dc61fcc2758b2f0fea0bf4623c1d31b120d1c159863516a52d7601b8b5d0fbe227c4698c47121d345e1288a7696bb345c01b839b0a5636844188b5d1b971df44d44b5d868a09bc0ce87ed07662d741978331013a10d4369806b109e16a46e84b5d85c20a9c1d988030b52248447e8b5d1185368633a82ff132634a635f8345068e09440538b530e1309d438481889a3316a44614d17806e1eb43fd88011022311e17f89329273005400687fc806f0e6c2958307061a00dc49c885f054e34fc4128ce311de27e46758da1013124e601b830d060e0e6c49c88690dc6205c275809919fa33ac2f2864719c62cea5fbc5a910b124e61cd8307006e0a9c49c890d13b327644154b6b8b5222f24ecc6e309d6338c04c8ceb165124e601b893913b216a45b549b78dc626da5b5c685060e2dac5f8c2fd19e527661538685060e0e6c4ec82fd188e2dac3718be096d720bc4268be713ce2c56068801e93b30a9c1cd8b150dc627640e98c4717c127661598c4516d627625f0cceb0d5a179c5958ce310292dae1bf85c70132207a58ac2a711820b84401892111f605044894939806e0c1c1cd880f054e1fcc371809919c617946c984eb19d500de1cd833f006e12fc49c88f10cea35ec34f4939873600dc25f830d12722c544354939873600dc25f8939162a243a49cc3b30b5224e41cd8037097e0c1c58a88c306fe2b4440188fc962b0bfc5514939873600dc183830d0fee204425f8aa30fe60c042748d170fe90e6e359833f000623944024037806e25742d483b2806f0c441868307006e202c45e890f11d621941d9882b07360bfc49c884887370a9c5838ce31b1a2e84068839a9273302455184c51376219415388d3113e202c1838d6d0e4e03cc1708803124223dc49c890a806f0cfc01b89a9192e0bfc62e877d847e36c201bc30d060e372c01b87f710be20d41d98817162a1a343478b3b01962f8461e4037860e00dc40288b7054e0b84401892111ce23b42ad8d18806f372c01b8307054e1df446182e11006248447e8b5d828224523bec307061e0c44186867518ca26ec5518b510efa13146048b5d08722dac51c88890efe1d9c39083a301e611da5b5c46b1b8e2d442ad8d2911122fdc5b54b5d8cea2d44153852b1ba62fc45a8877f16ba36ca6e9c55b1a26374c40188b89ba7156c6608383039e222c4018896806f0ecc6e583070fea1fcc68b8ba1006e0e6a6e5cdcb1ba3322c461837f03a631126e5c99311e134661cf8d191bed372616082c303de07b45324dc5868e0d140bc81ea97f314045fc4dc38c021afa6dcc835047e1cec3ea4dad86220c3c49840b98172043a6d4c2fd068d36962de82f89b4317944484d9783820b6a6c7c489129612f25dec9bb15460fcc2558bbc9b17130c6b64d7f93fe0e042854d7593762a8c6178d7187e61dd26b6c5d10b961de26b5c21b1ad301d45224c2781d6309a6b1c0cf01ae20ea6adca571aaf033c00f4c27984e29726a7c46914ae) (ReplayFast.packedGroup 6 0x8c3ab882f098e1f74323884d014a2e5425f82e68fbb0c1c4e88ce3109a2e540e347578cce1b5c05286cf0d9a12fc28e860d16561ab22cac29f06120c1c4e882f30256086c04e809f14ca073c15b4401848e25045c08b750a15091e18380870d0a27743ee84010b2a0bf4414884713de27c458382a719c6357412389048b2b0aec18380870d0a277446787db0a1708ac6274401860e021c34289dd10c60c241858a4501ca250417e8829108e261420081c90c8e03b4263845688031f7417982f5043e086c10e8133025604bc6ae809d07aa0f4404f80211289082617a812b05e6086c04e8ce3080209fc2168208810f1a2c04382a7010e1964327829d00160c1c19f886b0612291415f82af055a207415a834318de261408a8c5d0392008407588fd01c601c418d89070a161bcc14586230491142e45588df0d9e1b3427e85ff186a29940e781b70b1a243c48c859b12290c6e28b86d50912120c24885950755021e50b80870a16002c21c8b67057622ac3f5830704560ad4542863913fe2dc44f687570f120c6c12c8255049e0d2c0c184d10956280c0718ba50b1a2452043c669060e0d0c08780e3010e0b52285c2bb0016237c3f5822b0a16241c0c18c4f8696093c5c38c4f0229142e00588fd060e142a50bc00b067e21ac14f8a1718ba0ad250bc00b10d60a7c183833f056a31bc179821f130a285c0e48c3d12312916522894080af10ac14480569a5b30d408a4d29804a117268bc5c104ca1852682c8691676175c6f2899c99cf139c5444c7390d218346398b3a8ebf0f943af4ad7923219a43f6846b08aa2d446a9808d034210d436686890c1a2e7c2748ad6997f1b6467e4c738bca139c4ce4a8f8876116a3afc01b02b11d5641884e9120d142e6a989da898f14742ce4103898e040a005c00b060e08ce115823312121a4419f8a83115e238c3f78a9f056a12fc26284cd053a0a841518833057227fc01383790a1624d448d88510b5a2e84671823a8e6b05bc25d8522848f01b421687dd047e0a4412385e917ce28bc016883a85d308cc3ed889b0fba233c17f8455056a2a7c31a84cd10520ae44ff869d0392009c2e3850b108e157c17445458c1e1b52104c02d0df5021e1048c7880170bfc2a282bb0456115415a8a9f0c6a0a8415184cd05722e1c5a28a5113fe1a74013857505e2002c54787550e6a1d7c18d838d010e35fc0ec4ba788d6371a5d2c2a719e92d9e0af8b66970f054c5c34b85979224d22a2c2ff0a8a2db64a08b6c8a8b0c1c4a0885b10aa1ee415a8a9f0c6a0a8415184bf098a133440b82b913fe1a740e4802706f215d42e3850b126a219443488350b5a151436e8ba10d122cea5b6c23310c52d9e0ad84749483232c5204ad780da2b5c58b49d78dba145c3688b670c1e011c4eb4b67885213a436885550c2624aa5b2c92b09d21bfa4ebc5170c92194c4eb8d0496a31b7436786cd0a36351256bc4a305062b5a53dc8cf03062dd24abc4bb12ad29161a1810e9483225c3eb89548b4713342e886a0843313f44e241b9843206e224fc833105220bc4168d55104d0e262d28ba48457127c520838911ca14ac1158345068e029c0bc8a7b0fd622ac52282710eda168a53dc38904560d1c0bc8345014e127c5208675154626ec35f84c5099a09442d78ba684570c44187822b148b127c52083890fd622ac15c82b513fe009c4f68c1f046227662f7834a84570c3c188849f14820e2455184c5099a27646178a45071226ec1a5822b057127661c489bb154613342628675061e0c4424f8a4111ca14ac4ec817f16ca2d145d382310e3616c42d787930d7a2d9c21c896f0c7a27b64f682b893b3127c52089d8948b05fc5d34a4196a219d446f49d987120d2c08a80a3170236b224fc691071223942958455148a276453d8345068e029c0bc849f148209c45288b4516d9127e1c488a70fce213424f82710e092766522838911ca0c1c6398a4105720ad40e9829d0b4a2762520c7b514822e12639c30f0712229c3f388db109a127c60bcb410462376a522c69107122394295845514a21d0c15c82b5150a27fc5a2802714ea12fc1f787891a62134448684a9172a29125b6c76d16da1b02395c6e30d0a1aa43558d0f19fa1caa2d1c6bf0b461b02228c4eb08a1018e10a85a900c52d6e3468da48b472d6c2d14137826e0b62587c68d197d29de1bf8b0f197111463718b2e871329dc472852b08aa1144348868505fa29445a28b85121a236c417884d0eda13ac5228b9502660e24183830d198a0a9c4344a45905e08fc275852b08aa294446d876d0d0a1a441738647038e331417c821b148a007c00a892b029a0c1c03a83890e75291600680711489071e11f812b025e007c00681c719bd2e1622a8a510d0a1a4429586e30e86212440a883f09d6026467e876d19d6191c5958ce302660c1c1c447438dc6179c14586ad19ce1d0a228ca7711ca14ac22a833f076626a417f8c5d14a22d1446f890f0eda114420084d902661a3c1c48307061a338c1538ae2871312a422a8a510d8231cc22e845b16e22e141c484d10aba305c3c444518a56115452888df0eda08fc3f6828b19be2074157812f132a1144360830719c60bdc6b58ace88a308fc1458cdf103a02dc27e8b591a2e07241218c3d043e11445cf4d1788aa294453182b70c760a8422e8b710712)) (q (ReplayFast.packedGroup 6 0x2e4c59485d7121910ae0058689106210ac3b2891902161b74345833315ae134447e4765928221aa344c0210d120ba634582e88d13008400584550d120ad41a2863505420a8c1a3817902fe0ae45a289ff14a21a7420080270aea13e2344c59f08aa1a241d782b5153e18d415082a3099a0ae45a289ff14a21d9246fc6dd12d11bfe005834702ee1bfc46f836912de225a46fc00b068e05dc37f83af114a2e9c54f84cd056a18d415082a3057227fc3b2c69d004e15d43b248a580160d1413786690fae232c41387d9056a2a7c31a84c5099a37143458333108a0ae434e8b51039234d237fc6dd085e145c6b046898d121bfc460800b068e05fc0bc8345056a30cc15082a313fe0ae45a284010f2f009c27c468988aa042c344846b09461b74334800b153e0d1c25f81770aa615642898429056a0a743458bd30ebd1a26005868911f21f5c465889711720ad41a28639068e27fc0bc817f18920e0460f468980161bfc1a381790d111bfe1b489fe8d13145c36e800b068e2a7c0bb84bf0dfe229434487cf0f2d229636e803b0f2f1a2c670468980160d1c0bf8177068a145c36e83ab0cd22a7c25f84c5099a1bfc2aa8dc5085224c41258c0109121964329844d186e18343af4087935623ea010cb6d058e021c352800b085e1b741a3834502ee05e4137894110aa1ee442d8a9f13fe008425f8379106a2e445d08ad50a262cea163c94110d1021e295800b04561b7404382470d12166c1a38345179205e40bf82c710b230cc4324087810e1a964a088168d13002c22a810b0946091c2ca81770d121a944d588588d4b10e41cf8c0b09fa24ec2a946899356219a123c94110c1021e36e85170b2a05dc123851708d61b7434589bd13b630dc19b80868b2b002c1a3450b86660b4a163c46b1b8e03ac61389c5058e103c286824d0f2d134633389db0d12275c695442b928e241a213c00b128d10065e485a3185e09c45d7424789d22e5a102c92b0dfe13645b280878c1a31b2036c8630dba21a2026c3450043168c5e481ea801708ac08583070016021c48e87f10d0a0084235843900da0134323863f0cba0814488886d05fa20cc428824719c627ec58389f108b61174536823b097e0de4462842708110136043822b004201b41a1800b123a1a14183883305fa013408788510bba17c4075823b188e21b2036c06d09a22292036c22b010e01b4005891d0cba244448d85e719e62142123cce305ea0bcc3778a7904760b6c2f881c0840b00840758a4480db1344115800b010e2474342893d004101366f286ae804308ac0058087123a1a1445787f111c60c1c19f82470802191c31f865d12220bd4179850b06860bf408a810f1066214402680e319c62f9c09589e7043e086c11d83d5013a01b401082090b2a1bc4436892b08560b5416d82050169142e26882468803021c115833f0016247412384010d4623fc34284d105fa20cc4288dbd0bba17c466c823a89a308ac043800b123a25042858b7e8803021c115800b123a1a14183840105fa1abc419885109e6137c5f389e704762b343d044018456002c043891d0d0a28545424247810e08ac47f800b123a1a143f88307067e091c268864708020bf44198851160e338c5f389e704761e8459c85f109e608244704401810e08ac005891d0576142c48488a50d4a1002285c22b010e238c3f7850a914b021c115800b123a2a8435644d1810e08ac47f82470cde002c48e8685060e134417e86ab1a1e1aa442889e70bba0a9c61044d1810e08ac12382bb11c61fbc268850b8306142a268c087045623fc005891d1212134448d85d70bca08ec26b840089a308ac043800b123a1a1455086a6880308ac0058087123a28cc48d85d71b0e171c2ef8911125232e44624247810e08ac005891d0d0a22bc3f888e310da091c323865d1222291414f8833056a0bf44288beb0b29099e2f8823a848f08ac043800b123a1a14690822b010e2504436408780160c1c22a824708722e9c13381830686021c15a8a8514a227fc5b889ed0f1213442558a0301c61702043c2670686060c1238087056a0a7c43186d90801099e123830704ce043c07180eb0b82292425f82fd010e20d443487dd8dae2cba133c267048d1d5e34284390cd21b3c27e847501c636d420c45c18cd20a9c20c4401810e218c43484010c7e339c68284d71442267443285c70bce2292200c087060e21a44cd88670f76216c21c8b67174e08ac34286cd0d122d442ff8c73013e1974432855b1b821632133c941174e142c20784111815091e0438685060e042c123834304ce1b644ee8941056a218414e86690d121b3417982f50b8229e46af82db16720702133c307010e08ac1238343030605fc0bc87db119e0ad431c829f143e096412a858d1206266c4824247810e1a140058307048e100417e8827108a08fc5f387b3021e038c13388610cd20a9c58387dd19c63672133c30717ce08fc3d981e511ee01c4010800d112e232c18489850b2a07240e786470cb228ac5328af101da027c6af809d09be099c1c24401848e232c3eb89410a15091e0438685048e100417e8757060e237c417830711be131c18381c790d221341538b95038e0bd246fc6670dae1b3c36684fd0a3a18342998b2b18a91f7615382d518f2081466f4757848e100417e8307010e1a140058985022a) (ReplayFast.packedGroup 6 0x8e618482711821009601289a9084e05dc11c84e5105d109e2138346804b145c3338025176e32f446f88e0893f060c180834b04e609c44a38b87143d10ae00588f1108623bc63185a511d5109e3458d2e88330c040c1834b04e60d044a344019b6e1aac26d8b94877f03b469d86a884cf0aac4e64239891608e2115c67f0cd20a9c19983d11692338c5f3815884131dcc33c8c2283c719fc6a541c79856229c46d87e71931015e11382f8807b173c49f402589162f52010c4fb14cd002e115802500420bf44288833067e2a0c34287f1001627c402b818304560084012833f15060bf4428868510661fc400589f10512027c08a803d198e1bea01ec8af0392078c15b89110c7634a401e4057851220cc035823f121234f40d0814d070a04bc3d081e119be28ac133400b804a08ac01082fd10a20cfc541800b030624243a1891a80170cfc08582e504560094436800b00ad01360eb8c42804b01343428025038e20bc153833305ea19a436b86cf12ae031c20c41c780420094153833319c608ac02686850a9619a415d82fd048e082458383bf0fba071a1dfc4bf09e62ad453181c90abd0826671842b0dae2f8436684f30c1a2c82012c22b009a1a140058025041205fc0c18b3d102e1b6459683bf135622740f7849e84130824010802505ae0134342882f0dae179c4b286ad097e205c414855110550efe40d8821102e20ac450829f113a26145f583be8413013436c8021004a0b5c342800b0802082440b44018d561aa426b8b94841320bc10488a085af0bf440a4025809a0084005802503060b5c43182fd1356261442388f50392131c22b8c3d12090b5e0108025009a060c34286d9197e02643228401172a0b5a1c3c21f0c1a171216bc42b084e191426c82fd108d09360118054804b2e040058349049a08a4012886911b60b5a012c04d049a08a41c3865d047e002c1a486d708a2179c59784bf09e6137c39d811508be15b401280a510c515b61378cdf10761e9c2a8c29f17d602921c3cb8100160d240268685197e0e1c53d82d79142045444e80e705ad09360268685004210ac213864509b2093417e8834849b29ec0108b8100160d24087811501ce282417e8931049a227226cc6d7013210041e9442b85fa2132213cccb0dae137c35483d385fa091a1c3c86919961b5c66d404d8d16008419f804d18b90c6e416859f105d082607180eb104e35541c3404d80420bfc3f6833f18de002c085804d120e060c2b68a3d04de038c18d8669054e0ccc4f48b0719ea338c5f4801319be08242db86f30d990c6e010800b067e042c57182e500af22744c281e903920f4a026c02105fe1fb419f8c6f009a0a9c19989e9160e27c46718be91256004c0358056809b008417f833f18de002c22a810b15c60b9418d87ed126e042c4d5889d11fa07a428b89bd0aa2013406e431b867e042c172802115c631bc17f800b17d207840388af10fda22844d5889d01c623f40f486670636154432c824a8803144c5b743878a2e1a22174c4e909b20f92125c3870139091e5ca8b2b0bae2132119c6d712e10136345812f132a2f9c39d83351ad100861158021123608ac0108247009a19744888c3314990136115802112360084115891d1066091c3f8800b08aa198c54f82b5068a01342ca84bf053e09bc428817710da178c4fd8233125a0532123c22b0042109c4848205123a20cc5bf8cfc840b008411588330fe2238c3f7800b056a0d142ca804d0c6a0a7c137817902fe2144436893104660ae434e824b066207242e386fb013901361158021115e238c3f7800b0b2a05e40264171897214a2010c42702e22414010833308560084102817105d21b64320824685d3002c48c82b5068a165431a826f02f205fc20082b90d3a21340e485c70fd22f6c417417180420ccc215845502e215bc33186d7040a1d5c010417182e2109c21582e91202197448342e980420ccc215864100421b741028247887218fc32386cf09fa2afc20c4171840a00840b8842b0c821154085869105d22a7c37f86630b2a1b7425f84a302ee154c2cd8b1709fa24ec60587e5073e1f2a102c17111f605c4215820511fa197447b842711ea1f6432080211276027c44b82b50572075c01e8333167e1702102c42702e223d444b88a50041021e58b893a804305c400580870856008400582471356081449e424782e2091a37cc24d06891a962d488be840b28e45fb4171840a109c482820508561e5c48c865d121a1914320863f0a2e1b644ee8d850bfe09ac35284910df225b40b88c010862274c54246a5856a18ec536894282e3002c34480e3008e05c4450809d10ce027c3524205884e08142158797120e197448086d7150a12fc15c81d3165e211a4a2c09d126e31fa102c46b0856190431f85170dba355461b86cf0d1205c4023833304091a964f282b5057204440eb803c840b184c04e86dd040a1a9249ec86b0cba21923cbc42b0016115434886630ade24f415a83450b2a0a84151817902fe100415c8b4513fe29443cb493d804224f417446898c8a18fc344493d8856190436e833313b51be6322863f15a5187630e86f8927719a455c8b508d131a2424448e18b3e0eaa344cce5090510ae005842b0d122382494c94110c523862158685191a2a12043c08710d11d96226851d1b1d1a264a38b7c89a3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb744fb86e50dbe245448b867518c620b44258a3d12da0c744f48c88947b302464f804d057127de0ac8881105a1f94658476f85ba0a5436f89f70cd21dbc6ca89a11945277618e83da92e701ac038807513061eac4b98be6870f30ec2ca821b027e09120acc52b02b20cfc69382fd105a212c34285e70e3e23b447289170fba08cc26f84f30c860e1c6ac471f8cbe1c7a0acca3d0a560cfc3598003101a251c0ac89dc947b28f448b4a4586f2159251ec94110ce235c45187e3056a0ae414e863b066628cc406882d01a6032c06888ed0f5629ac22d823f122a12fc42586d70d5a074c67184d094730ccc4014a338572060c0878115068e0d2c0ad80a3004634ca515c4c90d41288636b899c943f19e4261869a942b139c26b8a15195e356250bc5c713450556073810f170e055448f4a158d061a046ac4a0b83462c4a504c6750646245a4f8c28106b927b633386cc93cb0d941af832712e927766bb890a93b70b8415481f518c2328a4ebc9150606274e425882d13a308fc06b80cf0f5527360bb8a72937b1b8c48949ad89ca20b24c0c595029925b634887e50606349c425882d047e25cc4c081c903c225b43d58995819e23b24c0c075050e28bc5788241080630ec177814c840b1154102815092e71a3c3468d5892db20b4181884b0d1e1a346ac80750d22349c17f87e512da068c1f0890292db051c0ef814d05de09f21d4c69f1b161a720acc30f1812002c47688d711461f8c489882d02b2240c23d89150cea346c5518c650b9a1dd425586bd0c0e1e343cf41598fc6228c46b882d1226250443382a7060e302400588ed0fca0ea447c866f12d22454342865f198a13c409781330d5e30fc2eb815892d319d464f878d809a333a23dc65f0dc6140a1d4c00b0a022fb40c1894706962344493830f075211ec66882fb0f1902c61cf80b092cb30245c2474998de08fc3a44943982a15e22d1c4ad0c7910ce170866f020231644c48432824730bc2d18bc90ee5046e091811b090924f61b2835d034a260a495c441087e2f6464e8d0c92471b6c1918cfb0c8e18fc4b98ce31a861b3a471c2c50582056c07a41178c7e29f2060c11701822f7a46fc7bf05fe1fb2467c3e5003a004c00d837106ea11a2465cdcf0d3922ce36682630b8922963078c92913713f4614485b80a20604089483f926e2514367816f05e915462a88836816303ac6138bff016211e2400c0bb110d1f6e06182f48ed708a43b547d78cee22ca3cbc68b05e6345c36647578cea2a4435f8bbd06891bfe28084788de7062435987f30dfe1bcc25f84f115462042379c6b3031220243fd87ad10021fcc37f86f315461d5c3c9c7f50f1708fc68a47578986132c33a8bed185e07ac6d9852d06951bce35981890fe61bfc19f88110cbe1a141cc8de70d5e1fd440585c70de6306a37fc33f05fa325c37f87f48e870a9c5c446ff8d0a197c4c0450b8cd2142a37dc6410c8e0c7c66146f383a61a264d6880a8cc7136c6cf45c1985e1a8426587728b2b30ec10d8d008adb0e7c50584728aa308fc215454589e2206227dcb631a81136634689c0898f122c602449f88ea11cc0788b3488f71af4361824f180510ae06b80cf0f8d0a6e0fa829a8833210c27881830cbe1a4441f88390d0a1abc12384a9089204cc56184fd0a662344269878b0e0619ec5e886c1106a0c1c55644118b4a1fa2084c16502110d0633a82ff0d7e0d144a38b0a82a70574450406d834e3654001402582a634da010c025004220d442d87b90d66127c0364021804a00841a089a90d6610642ca4341804200943598301082214ac36e84c6804326a421584470cce009419f80210f6a20e441f84190de6211c0c1834b128e1364183834101c60ea434584fd12da1224246847a88331b74426430b87de15da010c025067e0084379856d0df60c24185866309f62e045ba841900ee169444f447b8cce11ec2a283aa838f104c66e860880431b742b682390b821f9c45388db004100962a88025038e20d443186b310b61ee424f41c7804a1acc0e389a90b2b10443da883f108a211c075818309b110462e082390ada165420845c186162e8a2cac18316ea2e0420c836b06da248c44b441191361f6c47a80eb082115b60bf8dda838f009433389a90ada165437d8309038e170444d88cf0fb61a222b6c6670ada16562ca88468adb1bec345856c8df708e44a3872d068e226c46786898a1a08c22b6c239060e0c2c36685ff0c1e15b40bf86638306226c46787db004115b65c0834b0ada09cc27d8b7513ca0d0227dcb811136233c27d45c186022e041a588a711b632644824595907e20e43da894718560c1c1a083a90d162c6a2b6c9031146235c20c4025804a1546435842793522502012c42b004a26a4213854b928220d2213c52b0d66109c43484c7898e05e40bf854b11f5109e2138ac48a1b30740e88cce884f14ac359842702f205fc286854b81d6152c11c8411053e289a286c7d71196225c11c8020884f14ac359850d01d60d2c1398271068e2e04185854b0823109c207841108f1152e1b5836d08ed14363eb88cb112e13ee1a5827304e20d1c1858020898f08e41a5834704e60c2c3f388a711b6131c47d44d982260d2c1a380a306120c2c49844c781d6109e38d82fb0f26109c34f869d1ada10fc2558474884f18cc33c850d08e9) (ReplayFast.packedGroup 6 0xa9c63c87f101b60b6c183831d040a015c3f68017002a00343e388df06821f0c0a8c00b02a10d06235804b0f9e00ec00b8c59068224e202bc205008e012463c8017002a003415382db063a1f1c04a80930116012c342838f1272002c4af89510cbe111c2458489140a14941f184af0732015a102c017002a00343d482050fda022c04a8093002e005400682a7008e012416d831d0f8e0e3c49c800b12be2c6434284f10cbe1abc63c8dd9040a1fb404580950126005c00a800d054e011c02482db063a1f1c1c789390016257c23d87e8871f011c02482e110ed0816023804910ee0b84023804918f21fc400b8015001a0a9c16d831d0f8e1a443ec83070f8a24e410288df0ead0816023804918f21fc415382db060e19d400b8015001a0c743e386bf0c021b0428389c900161f143e78205154635c44dd4205854e011c02482db063a1a4446f40db8f76011c0248c790fe2005c00680150cda19bc3ec80db060e0c743e3838f0fda0814512883a840b1fb404c852b0cea1f643e287cf05fe081455186c10d7e346c28386011ae10e3e00b8015001a18fc3d4838f0e561fa21c7c7f1002e005400687c7012a024c045883b0006239449c895f030613c41cc8da90f6d036e3dd8b0901b60b741c744718dce33f21c7c66f0fb20e3c33680990c92011c0248c790fe20a9c00b8015001a1ea400b8015001a1f1c04580950126002c4af852b07ce1fb446f8d1b15460fcc4cc87c50f9e0e7c6a687750ac22eea1f3c095002e1c7c1798ce30dde35f41f2438f96120b843d740db8f762c24023804918f2036c3d782df0005036e3dd866f0fb2011c02480930116025463c87f1002e003400a883b0a0219b404c864d0c7e0a9c3e287cf0076036c23887ed0cea2f1c64a8ce912be18043d48cd70f2a2c1c4c68ce307ca34441f384ef071e0e4c1bc87cb0fc215b42ad85490706073c49544718f762c2433787d90c7e011c0248c7905ba1fc400b800d002a20ec3e287cf00761f1c0c18927097e0e643db82fd1465036e08587bb0cde1f6400b800d002a20ec023804918f21fc4584866d0132192431f82a701b612941d7847109421fa43d4871f187e338c37783e48943005c00a800d0f8e060c28087c50f9e1fb464a89270a6a234430084c31a5a1dea238c2dd0f75036e153810b0092005c0068047002a1f0c00587bf063a194425040ad8096011c52e87d9091611c42408bc30fe102660568903013222043d586e701b606a43f2880c8f57244c06d80ad1206026444081a90dd21f8c3d58a19086a1f94171829513060d8a3f1c0ad120612fc04c888112261ba448a87e301b606a4171829506c6282434f47ab8f561f8e04c888101b602b448187e30dce20fc48a47e381b6026444082e3015a240c0d487e50fc60d923d5c0db015a240c04c888103521f943d589150dce2036171893d0fc70d7c14989828f57036c0568903093223b44ff8099110206a446b88a30fca1f8c399878310951cce6048a728133244c6b98099122a036c4168c630f56212a1aac68b0d9a1b3c1aa8a5f05e60bdc157895686ab0064156895705e9026604c882d10961eac06d4099815a240c4de896d122602b448182fd11da036c0858151122e1b6441680ad120602642e380db015a240c2ef89b7121622fc0e985fa81b702b448180db11da0d54550891486ab20b44898d7301b623b41aa89d110950d561aa888105fe315a1aac913015a240c40683550e65203606d88ed015a26b44814733815a240c3748cef015a240c06d88ed0dd21f94399848b0ab210d44c1473391f224ec183880d1356219a1aac1a31059036e3998915101a002c440893b015a240c3f2882d034625cc42580db06aa077a4b9c733122a2034005888112760c0c4a0886681b7203400588810e662454416814708aa1f944b980da93a729dc6194733815a240c406800b11021b9c39989af0e66203400588811276242c4898cc91096074c4c2886785ba219a399c0ad1206203400588810dce235c45187e3097e139c26b8d590b5a274c4858a6308be2a3c59381d70e65274e05689030cba285249dc9131ae62ab449d89d71a4a2ab448a893b156e173c4e94ab7955a245449d89d70d392ab649d80ad12062a864de896c9417138c67d493b91da20340058881122602b44818295141620b206dc0db1301021e49d81a1010d2a36334867f06521b6c3674a858d0a2bac4f48d9494fb0c7415382f292e708fc3f28972823f365408f897893ff27fc53dc027057129ce0a0812294cf26146d38b8a93ef01343b949af8cba33ea397c495156d036e06d8987018604ac0a180dd14b200d43978360930f04f42ca428d86ca0d7c1468982907f0c0c425882d0f57032c0688a8c815b02b448947918db6261a352c66f05ba26ba125c65f05cd08b632389830df6092a0acc68b0c8e18fc41f40ad8d4a056405687ab1ae6228c3f1882d13ee23b41bf8b31146e32e45e2822d009a13243c849f792da274448a830310952656171893c92db2c6441645218cce26c429047ab92da250443340ad92da219c14f8d7302b2220437286df122a245c3d585fd015a274c47647ab82b2220436f89170dca245433a8303105a212c11f89950f561dac2e385f301ae23b24cac303109620b444087e5025e16543c1899492db056444082951ae6235c45187e50fc6)) (q (ReplayFast.packedGroup 6 0x1efc0d1803b01ea0c1c450889d0d8206d427e8b590aa6124c24e87d90f9610e44b780ef07020fd207ac04500ca115400a800d01ba1efc0d180f4821b019422a8015001a037402287bf0346043206dc06508aa005400680dd008a1efc0d1801701b61e84086c32301eb0b8c1af40db808a16b4174806508aa005400680dd0f7e068c29587c50f9e1db406d86010b5e1f943f489b50b361f2c65c87e081b71afc35e830709fa13dc1af40658f7e0e3c022404b898a2a3a024c94100ad011e56f87e8808b005c00a800d00961f0c023810b01b620ec02b808b0f8a1f3c01d80450fda13240248b2700ca0c1c19188a1113a1fc456e8bc1144a19d44d184ff0fb203d435f84950e421c9412b85af0f961dfc38d8b3706f6106c29b40658092011c0068015002e1ea402287ed00ca0c0c3e6879480cb005c00a800d00961f0c0238049008a1fb402b829f0f8a1f3c01d89ff05661ccc0e480650f29012602287ed00ae005c00a800d16ba1f1a022c00d002a005c3d48045002e005400687c700ae011c00189850392250417e87950fd21f7461e828b09be0f0c1f24045808e0b8c02b8049008a26140e4810c80cb0124022896280971584023c057053e011c0a280da808f015c03280470fd2179c2ef87b7194a1f82023c65f05ce1f642238017001a00543f482270126012c0238a210d5e19246cc4065849a019400b893905ce1f6406d848d0f9631d4223800d002a20ec3e287cf00761fb41d882b307720fdc3498cd707cd0fde0258017001a011c00a8533154613f43d0866709110f9e3f48057181211543e287cf0076132c2618693147a1f843cd859b0b6216bc04c863d0e3216340f68700877330243e287cf0076287c34e86a10cee132c3f48773009a12821d8c00d002a005c41d87ed0f520b9c3ec80db11be0c0c3ca83b10772171c50f83e70fd217a41f28dab09fa14cc468869707ed0f9e2ec87e88773005c006801510760b9c3ec80db07620f9c26584c30d2e0fdc14383b887ef022c24687cb00ae012c02487c50f9e00ec6d584fd08fa147456e85350fe2338c2118a91192a33a432b83150bfe25542cc860101310f9e1d8853309fa1fa46d5828f077328bc121821f07c90ec626e84ef07ca1fa42ec821f051e090a126ca9300ad089e27887a883b3199c3b2410d821a0852032c0db00ca05164cb84a6821b0a543f4406580ae005c49c8065130a07244a0810d001a005441d87a903061efc0bb82e70fb2036c0258047088e12343e581d9091219ac33380990fe2051418383e6828b060402b87c50f9e22746e48027077a0ee4297814483b3005c49c8065001a005441d87a9030605ec0c0817703b2015c3e287cf08221f845f58dc90fca167c3f441d981b6015c00b89391282261407287bf001a005418381d906261e8464387ed06061e54143865106c1076618381c90126022c3e287cf007600343828481009a281429287e108c2118c1eb84b9029a0bd417b80790cae08f44564065801a005400b883b12721ea40c187bf02f606040bb82e70fb2015c06d80950126012c3e287cf0076011c16182c5060e095438d871501121d3c398873d049a1f2c25384470762013c4c28941039206d435b84810fe20f9c24484fd140a149423082f707c612a40a6822700ca08a418281d9192a18044aa841f09960df42e683f687cf005c00680150c9e19241f382f319c61fb41818795050e087c1b083e5187a1baa240c7cf00761acc18c43b1802e044449c424d802e003400a883b127206040bd8255075e1f3c01d87150e16015c088824d13090b9e06d846b132e12920c3c1810af5055650680270aed036e06d8057002e061c49c800d002a20ec3e7803b01ba0a7c17386b307621f64075815513560b14088810f04aa02840c183188763199c37342e781b6005c0c38939001a005441d80930096011c3f883b10fb2120437385250c7e12bc17346e78096005c0068047002a25442428c390f850ec602b89ab01d60a7c16282550f8a00ec28086ff062a249c2988475030218cc21f8bcb0b121f942108b350762281c3f4859b0fc1194636f87e881b7005c0c38939001a005441d80db0ca21f622b6c6df0d9d036e025804701b618fc322848481b712fc00b800d002a20ec17387c3001613243df87ed0ada352432480da85cf012c023848109fa2544602866706f21fc450286e715221b043f687e90c620b9c2e385df0aee1f82373c3071319194602b8017001a005407581550222043c050852d08ea247c31d8441058a09544c28023036a2be22b6c0930096011c3268653150e11ee36d86aa878b039c0bd810e830f005c00680151076011402385610f860f140938187097e13243f682e30ca1061e0068561002a011402383c5024e005c3e1810b1076012c3e7803b0ada292422d8a690fb210dc240811b09fa199c29887f1015223945a98ce9030d0f1600b8015001a15843e1883b0096011402381770dce14cc29b84fd083a12043ec8ad106f20f143e5837f08f51b9e00b8015001a15843e1883b097e13243d487ed033619463e3800300ae005c00a800d12820bf43ca87dd0fd115b6025804714922bd42994561802e003400a854981a61ea2250c5a50fc111ee20887e0871f1ba43f44341802e003400a87a8840b192431f86e512e1036e35586e50fd1015e3dd8049008e) (ReplayFast.packedGroup 6 0x338c6d583210a4d0266434829f0d0a197c46d88a70bda26140e8882f19c60c1c176809f01a637244074095812a197c40786850b6e236c4538099045216f418382ed063a027c434829f13562fac47d8dc90bd9026632f86850b8e21340e98a0d0bda2614434831d144629f40458a791b2d025632f826507ce1a142db85c7012a23ec2dd8869063a29f416f859f0b7a07040e98a0d013116ee2e385bb060e32942dec5b70d0a0bd4426824713ce11ea04ac447012a196a2ddc7e7114e140445080f1113a272436186310c6619f433d825708e616242108587061614c204ac48f012a045c2ad8c128b7316dc48d85c707c616ec2dc86ef060e16f432f84d1048e0f9c0e98a0d0bda23ec51689c88bdb111c04a865a8b7b246c2db8b5b0b7a16ec1f185ed025e20ba2f6c9190b6e171c00f89c1047e33fc42645b7855a0abc00f43e78cbe24145b48a0a84cb13b426d8ab48237171c4dd891a8023220c19183e710d2004408d86db04c900360068bb08b5700344f245a1801a20322cfc00d1509047e006811e8b3700344c3428d801a0a32116c00d0459056600681588b3300344ca4521801a14822cac00d0edd0e1e00683868b0700344c0406d801a01b22bdc00d0b2915ae0068dde8ad3003449e4561801a1e0a115c00d0455157e00689448a8300346a74535801a157a225c00d089513ee0068d9489ef00346704091801a0242263c00d19a912e60068a1a894b003465344a1801a32c2243c00d18750a0e0068282890300345bb447d801a2d1a23dc00d113111c60068a9a88c7003452c4371801a0dc21efc00d07bd1186006892484fb003413e43d5801a0f52228c00d1151108e0068aba83bf00340ef441b801a2af2208c00d1571100e006893687ff00344d843f9801a1d6213fc00d04fd0fde0068a1087eb00344fd43a7801a2872176c00d13050276006809c84cb2464191882f1b36035c00f823f109a08de14f8d0883fb035c4174145801a25d208dc01111060c8c345811b138e0bdc32782ad055e1b3c00f80d712ad046e44183230d16046c36886cf027b0e9c056411b801a220c191801102362b8425d816f156a100c1ff81451592255c09e83f4828b00344418323023605bc0a2854107e9051644183230022046c176868b0d661cd43338447002a0e04132814506aa297c27d81fd0cc217d20a2c00d046e0d8461d882e823700341918ae10d16263417a86cd02360ab452f823d130220ba08dc40309662ad2008c00d11de220c191868b0b8e20bc6cd80111232051c08d89e7003e01c44c0812b14b205143ce8904828b068c243411b801a246419185c7109a0c0c51589050dc2068c57083610bf2101c1fd814d0aaa05bc4ba4011801a0c8c6cd88ef0d16171c36d8ae107ee213420889af19f60fe448686470c7e191400a81d3138e0e0452f85fb04ca00444608c3b028a0d7c08d80dc8823100c26f8ab487f3003419186db15c21a2c4d789230bee068c2f683610aaa146c4ba43f7801a279c5ca801f0266137c038898087cf0a9c34588830dde288c1f3822907ee246454684bb16550fde00689eb11060f9c11b868b13ce27a44178d9b1876007c0ef80d711dd0f9e4f582a70dde19a40e082dd19690bbe17e8883153220ba016c00d07f2100c038812b14b22bcc124892d04360bbc176802d01390f965768816875b00fc1d643b98a0a2d4c2994377801a021c3fe833f07aa0f7c49286b300060ddc32f83e686ef0cfc04387fd0d66000c01b865d0e56007a043c08706ee2072043c2ff06ea042c3c0875d06ce28cc043883a86ef0034492800b0f860dd4464800b0f86197c1f287a086eb0cfc1ba800b0f86197c1e94375801a002c3e1881d06ea190433087a71a360bfc64585c71282007c3ca87a90faa36fc2af4375801a207400587c30f021d741b3837106ea1ecc17f8aa3097e131c519883a86eb003400587c306ee0f543c0875d06ce0dc41ef89251a360bfc2e38aa3097e233c51982b91076072424b88ad0f0e1e9c00f83b90075021e3d087a90ffa002c3e1800d07ee2074272868b06ea0ddc0e6829f0faa32ec2328087003d0fde36c8b1887eb25d41b043e78a56126444688ce87cb19fc23d83d38f8e002c3e187a916320f4c41d86e3003d0f4e00687c700161f0c1ea869118e2249446686af0f021d741b383df07a628ca1dcc52b00161e041b3839f0ab6162c30087a917e21e54228881d05fe19d468d869f0b9a35343ba43b18cea335a1d5c61306561b421d3c5831a2d02663a18098871f229404c43818b061e5a1a0c5830b6d0ba649080988233160c08c42e797fa0262126c569013107de0fb8098844f283c04c4201933602620fdc1fb013107f65458098828b0e9c04c410d8c22026207ac56b013103be0fe8098815b199404c40958cd60262049c5a10131022e336809880cb160c10040578b061852024c60f0131011e2c185aa808b160c1d5403b8b3e026200bc5830ce10056191868b13d9003602b8045053e00ec1a082b5067e005c006801511be0bf43ca84510fd100ee00b800d002a1ea402487bf00ae0a7c02280950126022c00b800d002a068c01d895f00ca1fb4181879501a624e40568307008d036e143836080cb197c238403b808a00ec0a384eb0fd900ee02b80450a561f3c3e2810d0fe21db406d8065130a115400a800d01ba))) (q (q (ReplayFast.packedGroup 6 0x2cc288453d88a21b2a29dc3990d55003619f800c8a730cfc2b0435580822ee208ec2e302390696191835482cb059c0b24099834a026229bc2dd0b550eae36f83aa8a5713746d5406d811e01b2292c3991a7d000e37280028a4714ac37544a78a56129a0d6c52b035913d629584f48a3714ac37841af8a5606ba28cc52b0a49145e2958522837f155c0df45158aaa06fa289c553037d14462a781be89d715640df41a7834e06fa0d5c1ab037d06460c881be832b06540df4197832e06fa274c511037d135e26b81be89ab13540df44e78a8e06fa0d4c1a9037d122e24581be8927124c0df4491892206fa24ec49d037d139629e81be89c7150c0df44e18a9a06fa21ac435037d10c621881be885f10bc0df44d98a7606fa263c519037d126628d81be892f14540df446d8a2606fa228c517037d10a621481be889713840df441989d206fa209c4e7037d103e36e81be87f313940df419d833a06fa0d0c1a1037d0f3627581be879714e40df43c78a7e06fa1d6c6e9037d0e6e24c81be8733138c0df43978dc606fa1c4c6e1037d068e0d181be86eb125c0df4097812e0234228401587f2068c36f848707561a2c640864f033e0f9c30980150e69000e36b86e300050b9e37282950b31093646d803b049a156c46985a511b5093620784130b15030e40d83e307b220e411f873b0bb2337c1b340bb847e112c2a0407f883e132c29b400380fe000c44288010a8a000c03f88851002197c46c800300fe1a144424009970e31ea001c009106600240df800303062dd45c0800b00fe02ec418865f05ce0b5c17e8399097e136c4648a81072e17746db86f1049a030c46e8acb061a07bc67b40c3854e13640618b0e85cf002440d81bf0006251c1868307017601fc00488310cbe205c13b881507322c1c4644009837e000c03f8009115609dc03f80090006247400588f1109e08fc06780d706e90026001800b001223cc32f84f105ce0e6442842e7800600244578277037d00260df80030176197c004838905fa251c183830d04ee37b44538855088e19bc3428c3f054e0b9c671875e871302ec278865f0711002605d84f10cbe06fc001807f00120e261cc81bf0006002c20c400983062dd45c0800b05fa2fb44a3834b049e0c341398c170e2e1ce43bb827706d600241b783c7079607c426985930d7614ca13bc18305fa2dd45c08a32800701fc001881110261bcc1cd865f0d0a1fcc27883990d5e379c3fa85c7127e202a03fc00300fe09dc1c48813075a1fd43c5839a875b318c34441eb9546130c2658bed03d50e2613b800b071202ec4794389837e09dc17f8183069609bc4a3824f00fe0eb41e383cb079a22bc1888d1b0b8e11b41398c630712229a236c839047e033c66f8374875b06fc13b818316ea2e0417f8a3284fb11b431e427780fe221c4008875037e21bc33a87bd19ae1542042c9f70f3501fe3488c5d103220cc40d81bf10421ec44178c0912d225f2012c113075a021403f8025068e09da120c27d04810a2636f84c684f70a2413d809c823b13ec0fc811d12f114866408520837f06fc414416582ca058c4c741c3854e1a2c19c8857013906fe0df89050c2a08fc43e8287038616f430a83870af617a42ec8d6687030a9c1998669070106fe48285a50ca2202448081bf05c2196c43141bf867e194440480030b5222ec32d8863054e0ccc285809b037e07a465088f48cb72d740e1465781f2270a328c00b11d220a406b8615047e033c41d460f811632d21aac6df1a0e183c1aa44c7898e0d740d283fe8ad30a542b446159b02211c48281c3007a2a92308c2a70a15183e24383f88bf3096430445f5990202722f6c0ad00921b322decd6303be23a22ddc27d08c608d409585828b730124365459f8d4e16562e38a0d007512e616e8685190a0c74511835f050212e21a0c4fb024d070e0e18907120a36041a0884710520b3c2e385df127e240222bc5c718350d0641483258bce0b3e342871e8387241c47481c3064a21f400588e51012242422b82cf0b2a0ad4494829d05c219a42858cab19260d0407745958b8e179c2ef88470ea62402167c32511d221f400582cf1011115e474887d0016202435684bf149223d42ca82fd1052115c423459591d221f447289090016202415a829f1472218a22bc23f09be13cc065845703c220ea293cc5514c50c9647481c3120e24141928863094220a21f3c2ed05e90c964c281c9036224040e98847199212fc22f85a906fe22ea16fc2e3052a0b7c1ae832509f50d46194859485bf0b7c1af83650532106a177c65d195d070e48381c316d221f2174c2e306a2051411ec0fd05a107f61ad82f5025605120e1c8e9120e23945bf41bf85c20ba208dc23f1aad026614986d28023004402f809881eb006410e823f1381026648c81fd0132007c08d8303105e08fc4264099819e20ba04ac14506b5017e441801103fa16e404a80990cbe099467d86850b6e017c07a82f905ea32dc11e8583105d03d6061801e80bf15bc0df81c3038a03d417982ed06a20d3c10a805f008d02664868b7909a2159c537801e812b004448d88830cbe07f42dc826507ce16dc34288db0fce02545c78b7909a229bc224801f0cb6026415d8a7d14e219bc177822111f6027428082b5013e18d431d86c119d211d40ad86f481330f9c2958099105e) (ReplayFast.packedGroup 6 0xc3415a82bf0e92206215fc005009e099418386b305c6061c291835e857b09940028919057a11bc2d488c3073e296c15f86fe857b00ec48c418785c633c2027c2bb053e2ea40028313062a140415e8c95009e0b1440280eb030e29fc23a8479011218dc2c4873d0f4611ca162c2bd04ca14042358b830589013e15e8501192a0aec14f8ba904ca28ec002898512820c0c0c680eb009e06d453f418d8f261fca027c50108ea11040c3818d0222196c02782f0857b0aec14f8ba904ca001418983150a022044075818714fe11d423c80890c661cf45e585890d6e26120c6c50101d6061c23c8501057a0c4c18a8b3508de16240c6446b938a13244084421850213ea20fc501000a0af4237818d057e162423c42c58cea001418983150a0210e426482bd1b9a37a460585af16690996002830d084235bc0028307061a108416289bf06260c542808de108d637b434282e70cfa14c42d780890f461ac4477865f00221abc13285ad0c0e2f2c31986e3083e127a358c5af0872116457b849e8cfb0b9c34284bf105e0b8c0cd835b028a071c09585b70cc700bc0a640c5818a1f6a307c685111d16be30785328b0b16bc30342c58a0203ac00282bd058a108423a863317960c4c18a8de1030e02243d1873d0c6e11ce0f981b50c0e16bc2bc8c9100762432210c0050a02108407582bd08ea11e416286330b122f2a15ec63b057a11d20c6c18d058911be28086370b0a11ca0c6c46f031910862108439000a14045018dcd057a0afc2c2818c8b0f16dc0e345858c6216145e54421800a0c34210865f100a21e417388ee88431acc2108587100a203c3728db719f6175c33145878d0a0b9c47780110e3e20ba210c77f10f22c6440c43a38bbe1aba002cbf90a0211ac3968ded123e272436189fd01e218cc33e867b058211cc12b8589084214c41d185610112127c371870b0e7a0fbc1de8053000a07ca1d1c501139219f4396846b1bda1b0c33d891f01e227f416082570c6611cc2c484210a620e8c61a83bd07de161a307c0a90a610e8e28089c90d8618cc33d847307461da4392460b875a06a41b1458380062d7a1fdc2dd052a0fec1d6835c87f70eb430540a1821e02840884209919617241598c45180e0822120c2dd01de183a11dc691196600ac419402d85c6016c44e81e915260852015c23f00560f641f1821f0e761e8403881e1048100ae01685bb0b3600ac11d868f0266160c035807108e20f9a015c23f00ea0534097812b0f4200d4579802b0492086c1fd80b5013900b6016857b067e052c3bd402d826608ec11f812f005a1e822fdc0030bf629343588d410d5a1aa447984bf0cba28dc48845fb949a171c2ef85e7122221440e98d410bf623ca3c0c42f033a1274275477f8006146a3bdc8870b061dfc11d84ef09e61dea3bfc38509ba1dee48e814711e50f6e18e8a2307b60f723bcc6770d3a16c62d885af17e9071e0a2829302560f9a0aec39f0ab60dfc4ef8aa71942162c500815d04ae281c0e3472f8e5e0404036897a8eef290c01d412382463024463477598122f2434f8aa90d4227cc33b83f10566342404247738cbe0e64353476f86120d123b6c2830c5d12460d0809c886312442184765831e0c841b044af89ae104c4484431885e114421883ab095e06fa3b1c3070eb3027c377460b883606ac29b432d865a051219dc33b09321b3a2dac03b11dd15f6228847e827b1a2c36782f3027a1b42269c27f0c5d065e0cb81ab01390cbe3428b9a829304cc671814905fa210a0a4c33f047e0cbc6bd86850b6a2c3c17c821b0292134c038814b00d601d43e1809d112a05d463541498d0a16d417c821b067e05242be87dd11dd134e1c284d3029916d634286470eb1134e2798890865f0c1c19882a706660cbc587809d00d623cc19f82ff1af61d8c32284d3112217c427986ad029a000c28d81a089a7224c25484df070a2b0c0bb81a109fa1b04361853311a216d4269860b0f091d8e03588f30d0a0efc07680030a8e146c0d083848eb30efc00188ee8e9f10d40df474383460d8239ac4350c5d1cce2f485d911211cc633384510d9d1cae604804c8e4b1e7c303471b87e616bc30f471785fe054238ac4bb0a310e4622484d507211c160d5829906c116e605685b887171a1c555424d87161d8c2ac418b955e1aa2050c0a103150826126820883d709340f54085849a02121d4c24d07511c0e1268a668e0309344b443b1849a0ec237bc24d14651bd612689648b8309342e04123849a048a379c24d12691bc61268d748ddf09346e44231849a08c2375c24d0ed9109612684248dd3093449846e7849a3622371c24d18051b861268bb48dbb093442046db849a1bd236cc24d19a11b4e1268c9e8ce3093463e466d849a308a335c24d17b10c661268318831709340c54665849a2d0232dc24d1715194612689548c3f09343cd4615849a1dd2305c24d0ded16f612687028b5709343bf4593849a1de217dc24d05f5158e1268716811309340444561849a1c522acc24d0ee5155e12687048aab09344454553849a158a2a8c24d14c9153e126861e8a9b10a427545479646006c00e801306ed101e0a1802f080e03740628a6f16b6006a25bc4b70c1515163fa800b106d12be0cb809c886310c40d581be88d312bc25b84688a8710a422585108a7f10d41ff40b38a26)) (q (ReplayFast.packedGroup 6 0x74c66041b3806a047c43d413d806a21ec09e882711fe00d443d810b0ade05c60698036827b23dc08fc5a50115037e170883301be23fc080866f1312273a06fc8330576037c17e88af139e0ad415c81b30c720a8c0e88bf514b603e612b835481bf20cc4288aef139d026604c80cb106501ee03d80cd006a21cc0858099118a253401b409985c2195a03dc8c1006a21cc085895b0b4a01ec04c878701fa231401b80f917e2037a07ec2a913b60a5c65140f998c62bbc41e40df903e20f419288c28133034440f407b92b602643c3803510e6078403d4099806a21cc0ed807b97e220f201ac13d0069011e27d835304d900d606f803501320b84023814501fa01ec07c845513ba2b0206fc11f01320b8402381450e8d026610180fc808f0c9c11e4035806a16a4115804680f70b840b8404792ba00d607e8203125e037c0fb803501fa080c106824105c21f0c0de81db03ba28a402388e706a223cc70181a90c160eb420d84a1086a01ec04c41f784820b8415580f91046278c47388f31c060fec47740df819a07dc06f82070f420d4400f4207848203f40ed81dd008e0d4442882071221037e0fb80cd0482011462c892f01fa037c3d981db03ba211402388f71a0623f437284a1104d037e35980cd0482011462c80fd041a0b8406f81a907363134069821107be14a400f81a90c160eb43a7841a842306a407e820d04820b840ed81dd008e182c1d6841b086a082e4f084ea81bf037c120420785be291c01e891c83ef00d407e417192f20d0209ec21101f9035606680d50f6501ee03d840502e10476030849d024d03f607e85370842047207ec1f703f204f417080fd028a13ec166835a827b04f40fb81f909f60b8410541f785c20ba408e821500b6106c1ad413d827a081c174413d823e1dc2045c82f03ee246434283d305fa04f4477871f0b8e089c11781f7123204f44778b1916fe197c342871f07a60bf4114839907ae0f8c2248ac30bee13f41e384e908d20e4452b8d5b11f615fc46085b712a60b1c671808b059237da1e9c84d027a23bc229882e845f04f4477822f0456203a117c1f7123208bc342813d11de229c41784f116c209dc426422f921a12a40fb8919027a23bc11781d30d0a20bc22b871e845f0f4c43481f7123204f4477833f045e20ba254c1f7123204f4477833f05fa20bc1e98869045f2c64342871f054e091c29d851a84131a7c265869d0b920824395866c83ef20bc09e88ef03ee034c40741f785fe07dc45387e70ded07de2b581f7027a23bc17f88a7045e1a744dd86790cee246c350861507d60fbc2d388c1008a0edc1cf88fb0727122c22386670af908be09e856b05fe302415a88ef105e0bfc14f82a113e621a41f985c70cc20bfc45387e701ae033c15c801f039207d411f822f17ae21341c9801d03a2172c25486f28ad704f4477882f121a318c25bc84d08a708fc22941f7827a23bc4178c91121a318c42681f708a7035c6ab43b39a4a1a721c5c3f107da0eda115c0d3105d06560d38195013904f645387e7027a246417f812304550e062648774845708ac1e98869109a002c40780f90e1220ba115c3d310d204f41d9891b0016203c17089c2827b002c407882f126604f45f8890c827b1a1409e838116fe20bc48d800b101e12dc17e86b518120f4411582b318d20a74434853b066627ac55a8d9b044a2c52115c2fd0cba229c3f381cb0dfa0e2c5f7817d10d20d1c1a5822b097e312a1c5c68507a21974005880f08aa1f9c235834506960c1c0c28d9b0aae0c24434866904560a9c40184df0ebe114c1c544b7905e119442643818016115419f86b3006e054420f877f0ade0bf441783cd0c1d04f6292891b105e15ac17e813d0d521aac2e384df044f1d4c268413d8016203c292891b096e20bc2b586470c8a1974486896103a621a459888c106660e044f7853b027a089c28b456b909a0f4c434856b048e1ab42798ab506662c1a2b5c3d310d2137c35586470a770ccc67145258016115401b8151083e15bc17e8b8f0d5112de25b83cd105d12de48d800b101e1aac356863f0cba24345f883d3048e21a423682e1066616fa24fc65f0a7511d631f847388061b3a237c63f0d9d11ae13982710aad119611f86850cba0794076885d0e76007a1e9c3d316ba24621e9c84d105e08fc1e988ef00162dec40743d3847e0cfc32f80d3019e063406b83d282cf059c04e441f8cbe197401b44018a2a144c21784a2858b10d417641c586ea10bc275417187ae10a428a81750a51005e1fc83ad034603c400b82ed086a1194275401787f20eb40d1829501e21d9417684350a2a14a40b88133019e035c1ef847105f2071425b801700750afe34285250cbe1aaa15ec7d10b2503c61d68cee805b00b43f980eb0f62228418a8313000a2f94050402d800a03c4418802d18ba2502016c1a912820c0c40a828715d20c1c01682ec81e3042c002882f000603c40d482e319d903c60028819061a2f9407882bf105e000c1e082bc857f1ec440a82d70dcd0af6342882f000620ac01b89610cbe100440a41fb8cf616ca002c2bd000a013c15f82c50336140414f8c95056a0c0c40a84fb043620bc14285ff060e07ea162c005061a0a7c132804f057a140415f8c95056a17fc1838819110631bc2b5828b043607ee20f81fa857f0a7c132804f000a) (ReplayFast.packedGroup 6 0x22740ad85630aae1d04178804d0371014e108800b08aa1a1400c883510721ed44268afb109200dc42886d7053e25dc41e81ff17d62f1440a8b31039e0bc438687770b8e1aa43568159097e137c279809f08b22c84029843b0b5a0894042415781ce055c2828160837f10bc0df425d801600da128c397093d04861e68120812b2284183809483b719740ed423d82de1c52115c7b51072006441a802504a20a7c5f580050cea082411787d70d360ee42e6884d116216bc2988ce91522325417d8563047a1e94178822b0b0a07b453f422f89861a641174251853e001c68e80e5078a073408788a110b6095417d808906321cf433a81f30ab618f42218241099614b43288601192909063eb869b0b9a164a11ec29f17d60144381422f8cea268c26586e10c7a15e46c1871c8457006441a80e5053e2fac41c87b5056a261408a80ef039e013429788510aa2037c67442198e72155a105c0190a9503be3488815002a31ba06fc6770cf21562012c0250f3a213422a869101be2144077883713520542077c0df10a2009407783ad052a268c25f836103bb0c1c54884fd058a1452077c1a31029037e00c883503ba211421c820b01be065c0d483ab0fea13f431340df83ba21142078455003220d406f87f5149212fc10c840081bf082c14a840f05c60d8c1ff843501be1274077420b8d22006441a8427106d0776207802508a207742a2849318ce12fc289819d10290776207843101df20f40128cb90b4a212206ec3f715b5012e1528bbe804b0094025884d01ba20e430f85a913a620f2012c5c915f9006601282dd003103762668b728033009418e8019055603bc32482d305aa08ac06382f68033205407786550c920b4c01282d50416006422a81dd01b908ae2e181c081bb0d6c01a814501ba00bc5a6420b804a07e4243881481df205401282a714fa03bc0fe81bb94fa0a9c1ac848704c20f6a077c35d06be0974243401980320c7401240198032213c4268003004a128440a4019909a082c428802510860cfc077803512ce0b7401d8977107a08ac422839f0376380c599856f075a07a400c422b804a0b74337826714621e5406b8814844b0fc41f683bc837720e41cf85b10716187c2838d4681df082c4288675109a009442187b51376205434d82a719c608ac0778601045e192c31f86490cde29f45f3884503762124506855b03ae073c15885770c7a0fbc33541bb8376035c3ca41bb844a06ec1ca8b210bc21602117c16b004903be40a8afb054e009419f884912ce0b740b580ef0c920f6a115c2410049082e105884c844f1b7c1d581970a29083636f868718a5082e0128015102903e60018502804b0aec41b80f90fea151457d884912ee20f4113884f18de0094428866910721ed4604878d0f3e319442680a301de083401d855b0b1a312412a834481df07a44b580ee8147082c304402590721ed4604878d0f3e1e243a28c650cea26ec55187010b9a133c25584ad0d7a33a45488607046219942ad8415069631d4051863d05420092113c0f90a8a084642181f71029079e34581e6841b1d1407c87f5054e20dc3da823106960d1c13a83070146354416d420b84b209441a242078b16163c12b81f081f303e457e41718566311460d82a1054629ec4bf40f9840e15bc03682e102160a9c41b80f918de0b5c0b88ca103d2142c428803703ef07dc58c417185c2042c15380ef0a1605c442840f980da0aec41c82b50c720a8415183830816328407c8bf4840f25dc41e41f780062132055c0ab0dd107d6207873083cf103c2f641dd90860cfc0a3884f097e205426f84f3079a2c8459385ad10721ed45318b4b08be07241bc85651092040c026855883b71a1435486ab09be176c5ab41bd817a03ac2224175875a065c1b14109854e32d4031c3dd1319006616e82d106c604240d5800f0032079c0314127892e1452090cb7d0d55047630e86ce820311b426b851481fb36ec41240df834e016c05a820b029613aa06ac1c91935026639f859280db035408e84950132011407782e100da36d4514409981aa03f40d981010cde037c24484fd060e01b404c89fd056903f60d980d5020219bc06f848902ea0164170898901fa0f7c4e1851881fb0354080811d091e03f403682e101a220940a889c31065037e06a811d091e1964322844f0cde0b8408089890ca6120451480d101de125407e806d00f620940a889c301bd04760d9811d01aa05dc07e806d060e0d1a08ec1b301aa04041708127163a018402d8121145207e407781db013901660d980d50cde0404170849300b2048451481f901de06f44bd809d023a076e0ba8045161906f602d81a7024d016606a8493036619bc08082e1163a01640d382cb12f506ce40180d481fb00d406a82e10cde04044c48c31006a032c40c406d81fa19bc080803505c20a9c40189c3195621dc1988307110e03bc04e843300b601b443c872f024e0114439849311062e745368a6b08b621fc44284bf0cba1a141d140fd85fe19bc17081010866200c1988cab013a016c4e1803500da049c24980fd106220944198685027b1dfc29240fd85c219bc0808989019603446d88377139d035647d80d5108a04f407e8daf104d03f60ed80fc81ab23ec2d488b9007606cc47b81bd01aa0b8409e82a90a1506f645c81f501ab06f406a88e6837b)))) (q (q (q (ReplayFast.packedGroup 6 0x21a2029c08b0d6600444418b63090e0cac252401181fe004447782dd10d20a7c19f80531a120e2c00b81a305de18cc535405381fe246408d809700a5046e34280ff002223bc16e8869053e0adc0e4833f069e2f9c08d84bf0d4613cc26f845f07222ad41bc80170aca164208dc0ff0d0a0d3c5f3835705ba21a414f82b7067e039c00b81d3121a2d241e88ab50266338c331847081cf08fc1c88b95003e00bc1c2405392321a1407f805b101e004447782dd10d20a7c15b80e700a60d840bb819f022a008c05284bf19f626bc116832d1219039e48c829f056e229c3f3830706460bb44d588a10582246c04f88fb01ce06d408d8b4b004e1afc0e382570d5a19c405cc4bf0371009e319867b08ba2dc401380b8838f06d436086bf09fa095c2ce8551048e0754268411b8dd62a7204bc685050e05141a68281038e04ac04b82ad19060a42008c0ff067e0044167891901ae046c00b830303d10e4611f876b003d07a607f82dd058d016e02d82e301ff022c441405b8116220c01a8869053e0adc0e480ff060e22740f48391042a016c17643918116220c190814481ff022c441803510d2034c14f88ef03360e2c48c80d106b61a142c3409581c603fc04a438b9a120e1e29c801686ef0cfc00b89670b360d6a1b1c3c1002d0d7e191835c86b3123c1ac421b8436005a1acc447180a033452b837082f705ec2cc415f84ae096444e415382be054a1a9c06d10a508ee348823b150502ee05d801681bb0eb427e84c701ba1b02193c831143e132c5d942db8fe603ac41340bb87f202ea169c14710321e04439429185ea191c6db42838d0a1344357427f83121fe205ac80f016a1fe437284a10fe502d60c48813101e1b5c2d480b50ffd098e20d835c84272e345014105901e0e5c08286ad035e204c19387f91992005c4d7880b03a616520d7c67f072e04140d785d70c1a2674321863f0b8a2edc3668263093202741418734835f04140d7820d8c7e332a0d7c3970cfe04140d786cb0c321ab20d7c39709fa11442368499100e364c2f28317100a10e40d780490b5210543ff41af88521db2082c3cd0fe502d64ac81af016a204401d820d0ff22fc400b85e70cfe19a436685ff14a60e7c403810509ed06be05a8811007608343fc8bf1002e179c33f8411020b0a443f9871f00d6092440281c9198102d6199803b06b2171c2e7801706a619a401d855b0d160a9c64986cf0bfe184c306858d14a607a41cf82d305b6201c0828c010a3a09fc6c9842d00de0b74109820f016a14d40d74359948620141aacc6303190d4e334803b06661a2c36687310bfe0cc440343518b8e179c49f801686630e7c529432d83a6005a106c67f007619a41948a8d041a1e442ff832d1b261474259880703c60e7c529880a865b179465487f283d7103c22885b8831307ac408818906a20cc4196435183d6204434281890e3e1fca198c6b3067e0c9c311851a83d70624198832703121eb43fd818d068219d40f583a90dba0d2a193c327031a06221a0c675191e0c3c3ab4327864e204418089930d110c9e1a08b1f064e1794407432783120e6419386ac8683203c128818886630c040c6432d96321fca193c397101d0c962f1801686332cbc00b43178cbe13b4510431581ae033c3d342ef828e17cc2dd85c7070e077a174c85d002d0b7e005880a85af201c00588e685a30f541ef84f4859b0b342098754859b2e7c1e682d885970b8c0d4838906c50b26217840f0a210b1632086430bba087c2e242bf8b261d6c18b42ab99d216bc2b142a988fa005a152c39f179e277a14bc68b06461b32147c28f002d09b620886ce84cf0cd4179425f84be1b32130c5af19d2103212ac2e304aa13ec19589f084ab0d7c1968364845717ec4194225819e1e82089c4b90dca1a14077882e815301441dd80a90225088e2ad8d1308aa05440ae420b891618820fec4ff17f507de3cf86650c1107c60be81850ac5076e26084588377096435c414f84aa07c2094c685079a2d8205fc5c10d3a050431a81d10565013e0c88490804b00941ce8017004a013a02fc685135e0f4405f8d38809f21e4027885f00be1282077c2dd03760c7415381fc809f013c02fc6e511dd013e1d7809105c6017c1e684df09e6129c44880bf009e23aa05fc68105dd013e02f84df09e622441e6809105c60ebc0e9804f141a16d2027c6810b8e1aa447786470c7e191401d801504460114479847f009e239a02fc29f135e33e44754025804a1a1438f89b90dca017a012c025002e10ac05f887f03a61a1438f85c71a1502fe2788685135e02fc2b3844909e21dfc56186c512a502fe1e88b4916450096012868513720e5c441402596d20afa00bc017102a00940fb884280a72da43a14025802e20544bb883d00a620dc42686e503b626944244019995a1ab200bcafb109e005c40a8977107a009442180d30fea082c424822b109a03bc4284017902a213c012884307f2014c41b81a30416006442683ad01de03c44288017060e0bb4548848b09fa02ca05cc6f30b2602fc39480b9029e04a2111c1c704461d942438ad90a3105ee21085a082af05ec18a815682df12ec0b7851684230f8c12341ff8cea26ec2e485cd05662a8c39585710b461562029c019106a014c21341c183d2070444e830705ed06e659382f111aa26120b0c29f14fe) (ReplayFast.packedGroup 6 0x127436a82a1059209a437a85ad00ad0146028883110361ec4052805110620e1c0bb80bf0fe6032404b8196819301444188387017e1fcc0bb810f01c6075418f821b12f2205c4a0898503920704007882e817f075402881a905c6166405f8833051220ba05fc8310d6617f4006852280ff000c41740519602206c415882f0dca05ec08982950fe6205c1ee82b70392073c0eb81d3065609141ce805106f2014c32380bf129e0b6202dc4bf08be0dfc509405183aa044c40b817b0fe61a4419f881b0f622b640bb894103ae043c18280e50ea1008e158882f001a1fcc33a87b106060cfc04b810f022a008c4d9881f00fe014402d80c90986317a02dc675000a140402d8a248193038c3d8881b067e209c064863d01ee0394352846681f70b7416a40f7836e1b8427c40c9817a1c7438c87270e961c1c17d85bd01ee09e410b81b50626180c12d4089841e05aa02ac5cd0b921a5434c87b110360c0c1dc804705460adc2b885750c7a110422180bd048216ac08781110e221d9c15581810a5e01545d983b7074a18140dd86be808f0ee40238a9509fe07f412c82ab0b5e022417886db0f4605840f68606808f156453a83b90b560aac0428a63116100be16e82d5139a0d6a007c303028a046c16c868f050e003c23d847105e9003e00780470606003407780c9032e00bc1bb40c98606051408d82d9001a1fcc0238177012e20942248325105603241ee8beb067e119c2e3881b024a04ec0b480fa82772634181814502360b6434785c7097a15b425f89a304750496181800d0fe6011c0bb8325105603241ee8beb067e119c2e3881b02c603ee0d6809f007628342ad86ef021e073c0dd855081930c0c14782dd0c460d72023c303051e188c1b0400d81920cfc18180470486119c1ee830706460b0c11d80e3005a2a44006882709fa209422380fa821b191c56340fb891e16a421140c9830e011e181828f067e06a427d819304360c7c17b821d02760abc06380c9138e0bcc11d823d0c9233342338005104e03ec2448125092a15a4022810d0b2e011a10ec30309f6086c18f82f706f206a4147833f09761a3c25a81390756087414383df0476119c33a8005104e0d6441285f30b8e00c60e380310381016e67486da805728d402d82251066060c443822b123a318c01542258b4a2444115891d04ea221c419800b11e6318c11f80d7044909d6115891d04760f8a0a0c4eb0a2a13a4251405b80b608ec115891c817f0f6430b8ae680b709d4115891d1066302405f8887116a309445787ef00b600aa05fc2750456247445787ef07c228d202dc0bf185e050402d866c84eb09d451a402f805e0362127c24f022a2e1c02886e884eb0ae413a888707c725041fd886c84eb22bc3f78c09009a1d140e9834b068e093c2f7827487c330243c683da87bb0cfc14f846687b71b4c66980de86030c0428643178d6630b418b8086878f204400588f0878b1ffc00588b6814f156c053414f839e075c2ad8d13054629d417887450f3e1cdc0a780a7868a0d1c62480a71881053e2fc814f0b19021e00e8086878719742f5841313390f0628c8488877f214c42f800b0fed0b7e16f88ea877b060432d40878036004c04387fc85df156c15242df85be21fa00bc7cd002d0b16177801684530b1400b402584520092094c129002d00ae01580168777134c00b43a98e66005a1d1c583002d0e765af8016834b08a40d243998b76005a07ac0f5002d09ee13d8016872b08a42034391960a005a006c00d002d0816102801681b7036c00b428d851a005a1c5ca4f002d0de637d801685370a6c00b4021845200821bbcaf1002d08ce119801686af1f7400b434f877e005a196c535002d03b6076801686570f0c00b41e583ca005a163c73b002d0a461148c6e847f08fc00b428b9a46005a143c9e7002d0a0e61e801685032f3400b4265912a005a12bcacf002d09262318016848b332400b424395d6005a0efc1df002d08de54b8016846b08a452f422d960e005a10fc3f5002d08764f4801680d701ac00b406980d2005a10ac235002d07a610f801680e301c400b41e1843a005a0eac287002d01e61148078838f091400b407580ea005a039c073002d01be0378016838717c400b41c18486005a0b5c249002d05162ec8016823717a400b41198bce005a077c1e1002d039e14580168123199c29e4011802220ba02dc5d10282037a029c3070eb20bb2008c0ff002203bc48c805316d20242029c0ef1232044c434829f056e0724077891900a6246c089886904ca23ec14f868500b6203c19f8011114e1f9c15a80e7002e00940e981cb08aa2d2c013890d07a2197408d82830232167428f8144823712fc26f845f148a2ad208cc65d16920a0c53781330b3a11340e084fd0a3e085464886c1020e169c08c8307094e263424240e7839203bc48c833f114e1f9c114828708ca293c1e18305121a2ad43a68133009a15ec05b80e681df0044048811b11de12dc18182c701de19240b5411b80a61a4400888a70fce024429181a30a72005c052c3030245014e008805b101e014c05288ef0016220c04886b3148e0e2448c84c914c20e2a052c0ff0022321c48c809106461a2c0778377046e21a2029c08b1106121c195801100a60dda04bc3e10992045401180a480a7022c44180531232067c00882370386)) (q (ReplayFast.packedGroup 6 0x21c0ec804f072e19fc27184e1011f1004312807e809f0e5c03b8691017619fc02783970d9e1b4431f84e70c322672027c39700ee100c04780a70132013c28a40a788060e5c03b8691014e002c08281a70177145408082cc815f0bbc2d28d8c814f100c03b8397014e0e6c0d384af0a29029e03b8397014e0c5c25786ac814f100c047839700ee17940438101009f013c006409989ae104c59140778cfe0e5c30685d700ee062a04ac3c510e501de2eb860d072e12643b684990bae19fc1cb84d9086a288404e86430c7e22ca00fc4d70826357a00bc3970bca104c317854d1512097c1d340158c8e196415682af01a2005c04c87c3002a00ac00f80770e2e1f1a03bc2af055a034400a802b0c8e005c00f865901321f0c0ce829d1a120cfc0a38076803f0f5423083df103a0b340538546802b005c06882af055a195432380150242207200ac2ad055e034414e801f002a07343e340778732077a00bc2ad1b760abc15680d1054e1f541ea846107be01dc057802b000a1ecc00b87c70a8e2d7440e4017855e0ab4068837307be0a9c3ea86590c9e066c00b82e3012a0c841e040af80ee0abc15680d10eba0d9c32a8647015e207405d87c70646005a05dc2ff070102be119801e80ef0abc15680d1054e1f5423083df0caa191c14e8d09103a007c17380030f8e1aa417e80771651029e5b48cfa81330fe41cd854081130b4c441407381de0dda030c2ed05ed015605d8c5c805f034c006402585fa0092015c055123a08ec4a0802a804b0094006402b915e1fbc0178055123a08ec015838111e500ae006802b01a6204a02cc03b0021015e2d28010805f00bc02ac00d0bf60042017c02f123a08ec43688af0fde0b8402a849d00c200340ce8c4d01a6273c4798123053501564368035110e016448e823b115e23140e68a9f0c6a18e4150869d07e601544888c91073e1de41038d4d0131015611d8c3314a901461fc800c805f204c015c02b002100b61b1877f0251008e0d1800d801a20ba007c24906c100360538051104a022441981610d2205c4147800d0c8e18fc322837902760434011823d001e015c3f9802f102e252c0168163104d008e1d681970501003e044883302c219d434e85c702e20034320864702760bcc0f48287021a029c1bc828f001e05ac07b87a900d201cc09b809c801f0034320817102760a1c086863f0c8e029c0e480ef05661ea41ee80c701f500360538171051e022441981610276003440b83fb05ba00d4678810902ca06b405780230b8e003c4dd4023840605aa006c13b014e05c414780891066058433a8b0110560cfc028882510361ec4016829f104e057c00687f317d6055c0ba848d103e082400780550d3626140e78023030214b4548865b0516303c06c417582be02244198161001a1fcc0ab8b0110560a7c5f58051104a00b441384470cea1a44053833f10361ec415a817500aa060434d8a1f097e14b452b8ce901b2155c19380b70aba15ca006c29f02c2029c00682b482eb057c044883302c2055c14f80a7056a008c4c2415f853e04ec0538171051e058407882b5032e003c10d8a93038104ee044883302c2029c0288825063a0bb409d881709fa00b4413815f075a122c0d5874e82bf029c176809f063a205c044883302c204ec0a987b10cea0c1c35f815f0aae0bec45083dd0d222c04415805110362a5436c824100ae1a643f98327037a07ea0b8c1611602318c4154161814e20c43728051104a197c0b086a90d56175c4664161814e20c43728051104a1a045a188cd07690226580882b02c201242ff8089104e294c2d48de282c3058404480a70dbe1a2c19182970da2193c0b782f48113029c14a86670dbe05c45818175030e1b1c28e852105b2064c1af811b00de02220c9c1a5014d061e053868b0ad905d63338297014d05c619180a682c7120c244848d11c105860538323014e0a540b188170596058427e8451104e0b6c23c85a91bc600ea0b0c0a70dbe2c044158051104a0eac36881970bfe01245298161104e378c1ba81be82c7029c0b1866906520b740ba89a10671058e14a80a682c30e4c21880448277029c1838323152220ca053c0a7160220ac5f888188273171c0e041158e5605c205fc5770d420fbc30a40a780a2209405388310cbe02fa053c819160220ac18d881b0f620bfc4a082b50572319440b863b05420a8c0eb804d05e220bc0a787450e42029c183831102721fcc07981b30b52045209cc31b160220ac40c82ff1282206c15c82b518ca053c3d882a3009a1d140538665068204d611889d8824b26ec33a86bf152212ac38d41159bc611da07bc2af05e60bd410d8139026a027412b827b00de05aa064cd4d0c2a0fac6b240978602155a03fcb7d0ee5016e04b817703bd015e0068c5c80a30c6c03f80511032015c41882fd00b602fe1d1882e80b720bc02b883100a2206432e882b00fe0bf4001811900b61ab203fc9411366015c418807f102e014440c800b0fe601b440f8051103211540a88833102e19a402b88310d0a0a9431c82b4813719a419d405780a2206417f83b300a2206417f86ed1282205c02888190d26131426684c9097e002c3f987b113fe30242a982e100a220644ff82a708aa054441983330cd21a2c00587f310361ec430889c30136038c4138a03154e10e46f184fd0c7a) (ReplayFast.packedGroup 6 0x20443be800c814f026405380110072002c408800d0efa22ac3f5803905fa1ad40a88c09016221ac0a9805798d2109402b876e8163272c01584fd0cd20ccc08e40a789fa00e434280ab014e19a400880031291029e0538010815f00341df83e51649029e01c80ab014e13f405d8153053e02c45d4889d061202ba05dc0030d0a003419f83bf017202ec05fc2fd057102ee08c8357031618346bc40b9801a000c0e481b110ca074c08c83e50746032c0ac80690fa902c60208685015613f400185b902a607bc057c985015e02ac359836d087610e421e850f084a1e3c05c8356815f02ac4a0845b05fa12fc1ab40ab8d0a0cfc09e802a814f1a1427e800d014e0bf4008800302320d5c11985b9031618fc30686cf1af20c1c0f6889c814f0a8434284fd001a0acc0e581cf036a029c16083070022000c2378232814f219417483d103ca36e2037c06f081203540b54069811a09ec03480ef02d5027e0f1801081330bfc4c8803880af31dc235403980ae23ac5f88038812f086c133403980722014006823f1b750206065800c807323ac01c802b0fa60204478867f0022005c36b811903060e7431f81590d5a027c25f853309fa062c36785b90bfe0c1c199855b0b1a0d2442f81ef02a61ba2040c07d11d500e601c805711d601f401b405f8cea1a7434f83f300be0c44332856106021e143cc8081099d017e33a869f068e04940bc8096807323c404a88f10d0a1acc449833f001a1dfc02f803704ee0d3c32388f1001a0cfc359877f1126017c01b8277015608fc0c180990fa6029c0a48039069209bc163854708c203bc19540ab838632a201cc00d11e21f4c449868501320cfc359877f00be00dc053814904ee0d3c11f841d060e0c3417a82f317ce217c09582650f86087c13d81c309e60e2c01c8408814f09dc0c1834706962fb418780aa8133026447886b3067e1dfc4fc409980ae00dc47880990022005c08c818318b61ab204cc057006e23c444988ef04ee005a04ac0170021020e207802a81030f241e785d280fb0bfc04087c1114e01f44a381830696318c2d4824f1111020603e82ff03062e041f0407d85fe042c631807d114e020431a829f0d3a21542e382b90392039c00680c3065a0a0c3478086810301f417f88a7021629446318691056628ec0e4802b001a039c0618283010e11b4295407d80fa333c17f86350d3a27cc1508c6518c630240eb8b450f1a1554255808100560d0454881350cc9020617f833f01fe0a7c63286b3029e00ea03ec2ff18ca318c604800b067e0acc5f580950ce618c431986750cf200ac05f81cf0b9a155407f803f008601f404080831a2607ac23b8a40812b319434f869d0b9a15c42d18614812311440154079867e19d403c408f89a21aa203fc65f01f1013e33a83ad086a06ac38280dd060e145435f84bf0bfe268c2e3804e80f30b14006401d852a0eb400e407789be003202ec4dd0019013e21a82990c5d006e21a81a109d5005e006805d002e0e5c26b8013003609140d186ad009e10bc28a84bb072a0532027c397002e135c34180130d56191431f81a30d5a017400d824507ae050421a8629009e0d8425d812d0262106c200810711c2122202ec01303520b8c009801709ae0e5c356836507ee18a4093404f829a198c03c401b802e1a0c1284013872e005c341849f072e005c26b8319002600ac1cb801709ae0cbc02785c70035013e1cb801709ae1ab200dc01b003d00a61cb83cd0631007e43f825d11d5005e00b800d072e0f346754017802e0e5c34882cd0d5900760d48ab2802f00ec1a88b28802701dc00b85c70232004c2368b290037074c68540138036004c1cb82270a7e026200dc07709ae029a00bc013002e0e5c12a4017802619fc03f8397035e007400b8197003e16a400d401f835e00741cb8013002e065c0808077014d007633f801300ee0e5c2148435085e0ffc10081f5003a136426b801f151a2d540588b3a803b004c21a83ff0cfe0e5c51080990c7e12642fa401b844e13ac22884a2802f0a1458840138cfe0e5c014804f00fe004c20983c308522a242a6808f002e036422885ff009206542d482df012a156c359801b0f7a21e40ae887a80372fd416b4013812219fc027807f005201dc1cb8b23003a004c00d808711220dc41b980bb09fa114424c8d5f015e288431f805d16aa277c01d405d885e036402e40af807601dc04880291646021c00d801d00260dc41b980bb093213641cb867f009e031c06c805d16aa01fc4488451015e357a06cc61304be18ba063c0bb09b2013c24c83970d921db205dc0770122023c053c6910599023e02780290cfe0e5c0474091809e00a433f839708da135c047c0b308ea2882027c04f0232074c01d85c7141a013e2f285df005201dc33f83971b1a11b426b80b3041a11ca014c0770cfe0e5c014846d07962e6c02785e50232029c5cc404f80520f2c1cb86ac805301dc33f83970b72013c2148435085e138c5cd8091011e124c0148099041a1b2c2ff861b0c26288404e864502da12f46af83311b19029e5f88d8c813319fc36786d10c7e186c4ce40918cd209b2047c3970cfe013c27184e1013217fc048808e81330e5c33f804f09c62e6c2dc842f008a10a403b809910fe2c8c439855b17ea076443d40998cfe0e5c2dc804f085e0114271842900ee))) (q (q (ReplayFast.packedGroup 6 0x243c06d834d03bd003e011868f0d1a363403a8107001a0bac06a800e811f0434076887f02e20104342865f026a023a086c003121903b607686e5121903ee156812a81db03b4089886481db05ec405829f01da227c4c280fb03a22434268803b00ee0374029810d19f503ee5c780ed81da197c09940ed91d603b42d6889f0fbe243400b8c5501f6149c0e581d1164e2d2c22f86f306f62daa07dc90d11d6091407d81c90a4d03ee14780fb02d504ce07686810d5103b609980ed1b1905c600b890c82df19d426184ff02a505b603e80b90176022c0b7406780ce2d4c0874167813624320b1c16310fd05961f380d50139058e1d6890c82c3122c04885430679057e154810101f20924131415b81f202720acc07d015e05620a5c07d0162052a018c0dd019a36343d381e90061056606a82f4822f122c08b820a82ab14242838aff05f61734185824082a70ee4130415181ae20720a7c3a114a50536009887a8297086c1794063854e07e40318caa829301ac03882ed050e207415780cd07cd051e46185a9018d050e14980f906b5050632f80f50d5504fe017827e827b197c35486ad026a1a042768546826f04dc09dc013031104de017802c80570244045802a825b01fc0964087810e2c8a09ac65f17e504ce03b86ac81db03b435641319106005c442412f80d60032096c09f017504ae0f0803701ba0be2094c0d505ed030e2428173018504960768124824f07843e3412580ee2c8a091c145077502ce059866110fe190431f802b0bfe02840248b230ab6150c1ba848b10e62fd443d40b38cc221fc320863f09aa006c059802b06ea122c2ff804910e60cc443d4121814602ea08fc5ff06620122059c6410c7e00ac05980bf0a26028c0b3400d829a003208ec191001904260d0800c820f10640064101831e0032035c06b001903ee0a5800c80e301c400640d181a2003206bc0d7001903e60cf800c81ef066c00640f589e20032067c0cf001901d603a800c81e713bc00640ed89e6003206ec133001903660a1800c81ab04ac00640d3827e0032066c12f0019032e359851a818f1acc29140c38d661462015c6cb005502fe367802a81771b3401540b98da200aa05ac389005502c619a802a815f0cdc01540ad8a3a00aa055c3230055029e194802a8147184c01540a18c1a00aa024c0490055027e199802a81371b7c01540978dae00aa046c0ad0055022e333802a80ff19a4015407d8d1600aa033cb450141017e2ad815480ab0a4402a405786d2093201cc43b03b500de15680f4805b097401c4029807221e2010c64d0c7e13642728bdc8027047c009401b88da00aa009c02917e200543ef889f0dee0cfc01b800b113e1f7c0148015060230bc486801300560d0433a8aa30de208c4255834b068e1af413981f680271acc3ef889f002600a4180879f002a30bc0058039091623dc1ba88bd081e028c00d80ad03ce0e3c18389ab10c9006e5fa839f0c62032434f4013801a002c01c83f900520cfc4868013121e00b40158bad0d16006c010402d805200b41388273067e2434009890f113e1f7c005801500bd00b619f890d0026243c0148c11067e2434009890f113e1f7c014800d002a0c0419f8013121e002c01c83f90fbe0d2c0bf82310cca08e40158bad10ca1a2c00dc09b003619a42af4029801a002c01c806700fa00a411f80568053019c03e802d001a00a4045402d805a060c5c0801511561bda033c00d001600e411f8314806f243c009890c805b002c01c810b0d0a00dc26d808d005900de01b8087038613b4016c65f005a1a9a01bc2110cbe1aa4016c00307a5005601b802b00ce003400a802d05fa0624005807f07a500de03382fd001a00543458037011b04641e940378e3e00b601c800b0082041200ac067001a0bf400a808d00d600b40f4821104f6071a016c00d002a066417e806b00ce0e14342810b067e029c00680d3001a019c0168041079900b617e806706ae0f4a00ac10b00ce003417e833f002a025c1c8821108060b3c015802d006d025e006801500ce1a1408582fd067e027c099812b013a025c053c02b083e03b42a3409f801a005403382fd047e042c19f8cc5080600ac0168037019a035c2a44067801a0bfc17e823f1b62003417e823f05fe0f1c02bc0d7019e2072020c039013202ac03380b5014e074c0208bab113e12fc04f4041807200fc17e8c090d6a02ac19f8057077e02e4008403f807e010453f87b8814f02d403380390132029c19f80bb016202bc299817d164e14c42d7800b053e2ea405f89ff0186227418481f10aae1d84391804d11c62e0c56883e90719030e0be80bf036a06e40f883090df102fe005834308b6227445089d5036a06e439040b18162026205dc039015602ec5d540b580ce0cfc05f8985015d02c601c80bb0155019e04c80a700ce00e400580b500da379401c80b1015502ee25f80b186ae0042033c039001602d417e80bb00ce05f41a3815b016102ee6f0806c80cf002c05a806706d6302c036406785fa302435a800b016a0aec03381cb05e21c8407980b1940601b2033c2fd05660a8453a82f10e2611ac1a58345030a07c412980668133029c01c800d0132002c40887eb115602c417e86b502a23024015801500ae02ec435405785fa2fbc02b40bb8cd20ccc170821300d902c604c80390016) (ReplayFast.packedGroup 6 0xebc1bf8039178a01ac2538a510032119c16e815f00061fac0208c3314da25bc01d8b310206018c21b88fd008a0214337860108fe13f435e40198062003c4428119003101ae007837f002201042e3806b006a119a035c88506a6000c62a8ad080cb009c018800b005a00444c5846705ba057c001814680c700c4005867b0579009e018800b005a004400782bb053e00fc5f5802706fe2cc45e281cf14a21bf43a683051865010665c800e8033000c00c402780c6294401d829f001e002c5f582bb007e00142ad899f056e040c5a581cf004e0102031c0610b520b9c4614061801600b4558405985da01ac11b80fc807b1b9401e404d802e3462025c0bd021d009603180248093347407281f310b60862020c04b05e21bcc3b38601029d00c6018800b1a06003a018c059001e00c4008800b026e074c024804108ce0b7418e8063004a33c2024c00b001e04dc4428a0d0006171c032813d005100c602c8011001604dc018803508ce0106652800e8063002c09b8077001e074c6608ab0803f0c4c2a7400b8062002c0ea80110156026c00f80db0c9e03e4024403d83aa1662012c10102b5002e02c80310016003c012803d12320a5404d80ab00fa007c1b0864f131a03e4179816d02ca088411a4025801e00c452381d300ca009415c401f813601f4055801f06c202fc0b4815a806301040268031001e220c0e98685012e0184014865f01ea167a032ca0d0b8e149a030c1d316622ac2020c011009a002c0208685012e050202ec0130fed0136007803117e2221400780310b9e0a440e983fc8063002c018804d0022025c34280610cbe0102026c031002204645b1868500c21ab409280a1045100c601880130062002c026809880870f6c15c85710e561f24689809280030f6c034870f008600046d185750571016e349829f144e2d3c034404d805e0632018c00b001e2214036805b00da22144b38011156201f443787bd00ba12fc034806500620a9c02680491646046c216806e80cb1ef4437810b00ba01a425f82e500c901a634c8693041101960858853075e01f468581c90076019408d8145010e112406e84bd09fa02b443d80eb185101761d7805d00fa02bc2e3807b013e00c4153804d05ea012459180cd00d20f5203dc05d00fa042c437885305ca0a7c5f5803b00ca03bc3e382af019a01243b182f480cb05ac0e0806b00e20194316405b801600a44b3805a80db1fe40368077805e00a2036c8850992028c008404d813e0132030c6a90d5601dc123404d81ba0bd2015c1d50055002e008804d00160a5405a802a809b02ac00540379356217a015c02306c1006e225854c8017025400d8013001e002c0158355102100ae017800b812a002c0078bf10035002e00d80290016003c015806d00c100ae007801b006e023c0488493002200ac0d3874e806f00a400580370f5a0b5c008803b02ba0132036c00b0f5a1fec00a8775098a133460489ff18ca0ae40e786f2809b16a41e24037805200dc6e380110b5201b4008803b02ba01ea01bc03711fa005400885a91186088c01d404982b2052c04e40378022005401f8c0918ca2f2401b85cd0b5200ec026815d10b22224024404d90c2225c024c085130900de6048a4b18361a8434e804d099a037a00dc095006e006c0078883110a173c0e98048806f00bc041402b8122022c03e802b006e02fa041c08f005204c400d8089001e173c3bb8882803704c40468051001e02943fc88830106006c43980b110f6047c05980a710a502ce14f8a5d01d60c1c05c889b007502c6041809101660582053c07d01f6027c15382f5019a029a057c07d01f621bc3de894318321a6c3eb81cf03ae0df433c86f3016e029e06b87c6814b00bc04640a38b5228dc439408f81060042046c00f110600a403fc9d3156101ce15886970c79018608288108037014404181c5085e0dd408e81090a22027400d80a302460eec08d8b228093020c3fc8a0d011a012403e80bb00c200ac183885313560532030c07d0259017603e80fa806f09ac057809c803f01f40588120801f003c047890f113e1f7c01b83b100ba007c1fd890c806f017403f801f014e0b7403e82a71956050c0b2401f803e23ac01b887e80bb219414f808f121e3424007401f811e243c007889f0fbe0292007c01f0026202c007802f008100de009802f101500c604f822c803f017406a801f10fe003c04780c7051e033c06b87a7055a0784095868f0062046c03a81c680630a3c6c6868d03d2051401b81c7006201ac030405d90fe017407c8101013a0924176821b05ee03340698073046e1e9a02ec0d5003e21fc047890f051a034406282ed069a12fc02e80f31b1a01ac0f48a17038d034643f836101a209240f0812881ab21fc03e80ab050e0346083801f90fe003c475801f011e01e4487408181ee0d6c12480d505ee078410a800d01a20204168401f90fe059c007808f121e21fc47584c901da03e40808249013a298c633821b039204e2007c00f0026202c017801f001d04360ea8ae4820f033c06b87a6801f058c00740c585da041c175812e801f003c009880b005e003c00fc01310160cfc00f810d00fa0a1c06280d10f4d043619f801f002a027c4a08864801f21fc011800f01da23ac028810705da036a083c12f01ba033406b80370f4d03b643f828d011e)) (q (ReplayFast.packedGroup 5 0x19d4007800d0ab618f400b803d17d6055c4d187d7004e17340728d1d0886216c0f78650800f003c005800d053e2fac0ab8005002e07fc00f8007045e009e007800b001a19d401889a30fae17340234007801a002c00380e500920c4c450401f853e002c00781ff001a2fac0ab80270986132c34c801f1a15009e007800b001a0a7c5f586750062268c3eb85cd008e05bc07285ab021e0ef4450401f839e007a011c01711e21f4c00e885f004623bc007855b00620754085800d001600144738675053e2fac01e863d075e10dc0298045094e30344c2898d0392036406e83a902d5007e006800b004e039408788a10222060400f4027802e003c3708c510aed0076018801d031a00bc00ec017003a2012011c03b002e23ba00ec0390019005e22a8027001b003400b8029004600744774023802e0034402800b002e003401588f10052008c47780f107f60c1c01b88e7009e0bb2015c00d002e00aa010c0750041005e0058017001a00b4019800f00fe0042019c017004600c41c34017801e004400b8a370099005e00780171972013200bc01711561fac1f985a911860dfc598845d039e075c21d843d093500ae00b88ee804331c40a4401b819e0542006c02f002216a4010801b00220104006803b001609fc007855b002600aa006c0170076003c005855b1a260114223848b0cea015402e805117a213f408b84230066252c060800c80ab111c245800b0cea003c4378853053e07fc02a86470c7e19044a8862b1296269a015c87310f6214c1cf8bf501d600aa020c0210036004401d82bb001609fc33a800f08aa156c6898041029a004c437887317ea0e0c1cf86050c0203244d185cd00ae141c0aa8559015229d413e4057873e2a4420a8479087e03a415f4041801609fc0228675091619bc4a88d1f01c613f4674801300cd00ae23c86bb184d008600d801100160eb401880510056008c0ee401b8022002c09b8131003a0fec2d4803b001e005c408886b0016230c14f855b003623f4075839f17ea297435d84788037111c2458045075a0144011801b0a2613ac0108c0c807b002c007829f17d6156c0ff803d0986132c34c8a0d0aee073c02b8c510c02039451f8c94807b0a7c0058675001e156c31e89a30fae17340b781530ab22f8c0de8a530d760b0a01cc011004e006401482e300620a3c34880590101009e00c8027001600c403c402780321324008800f146e018200cc011001600c400c88f10052046412282050dca00ec25f803d0b5201142538039004e239c002892710be05dc16e82a8804f12c401340398c8a0382013c0c308fd0066008800b001e00b4018802700ca) (ReplayFast.packedGroup 4 0x110b4a005c0038029005e002c0038001027621ba000c017000e00a400680310016000c003800b0032000468d80010016001c00c8005057600340078009082e0d4a004c00b04fe00244d1400f800e35ba000c0070032006c007800d0026002c00a8aa30002010a00dc00f000e006407f803b0ab600c407387bd0b9a17240058675156200841c18031000e1ef42e3800d0016003c02380b705460adc0e4816b038201c40934005802e001c014800d0062002c002800381ea197c09b88710006032a002c0070032002c00b8029000a04fa00cc00b026e2212002c013007e00144294007802e001c449836f06d2003c00c80f50aee171c1254019800e22ac0188019006a006a00cc00b0cea001c42a836f06da0a7c31e4007800e1a4400680310032004407a8244800f001c00e80310216006a004c00f001600342ad8d130cea130c26580210d3a283402f81cf00e6002400f86bd152233a430082be8043003426584c3002e003c2e480690d3204542ac401f801a002c00b85010a5a012c2ea401b85ba0c74012810c800f008c003803103aa008411b801a800f007419f803f08ce0016005800d0cea003c00b800502ae0a7c5f580070ab600f431e801f0986132c02d8a0d039e17540728d1d021e216c0f7852d13ea194200fc29f0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3949,(R u1 Z3 1),(R u1 Z3 1)⟩,Z969,(R u101 Z1938 101),Z2817⟩,⟨⟨(R u7 Z311 7),Z4074,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u84 Z1213 84),Z2218,(R u121 Z3136 121)⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,Z1515,Z2388,Z3323⟩,⟨Z776,Z1727,Z2592,Z3703⟩⟩,⟨⟨⟨Z35,(R Z3969 u14 14),Z35,Z35⟩,(R u93 Z1060 93),Z2026,(R u116 Z2892 116)⟩,⟨⟨(R u7 Z339 7),Z4092,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 (R u26 Z1244 26) 57),(R Z2272 u124 124),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z581,(R u93 Z1582 93),Z2427,Z3424⟩,⟨Z799,Z1787,(R u116 (R u84 Z2683 84) 116),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4007,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1123 u94 94),(R u57 Z2080 57),(R u121 Z2931 121)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4110 u56 56),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z682,Z1608,Z2468,Z3519⟩,⟨(R u65 Z849 65),(R u116 Z1854 116),(R u101 Z2742 101),Z3911⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4042,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),(R u74 Z2156 74),(R u121 Z2980 121)⟩,⟨⟨(R (R u74 Z492 74) u90 90),Z4129,(R (R u74 Z492 74) u90 90),(R (R u74 Z492 74) u90 90)⟩,(R u84 Z1428 84),Z2366,Z3300⟩,⟨(R Z728 u143 143),(R Z1656 u94 94),(R u57 Z2499 57),Z3633⟩,⟨(R u84 Z902 84),(R u101 Z1899 101),Z2791,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3953,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u116 (R u84 Z1005 84) 116),Z1957,(R Z2830 u56 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4079,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1220 84),Z2222,(R u121 Z3143 121)⟩,⟨⟨Z541,Z4152,Z541,Z541⟩,Z1558,Z2401,Z3328⟩,⟨(R Z780 u14 14),Z1732,Z2613,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3973 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z2051,Z2901⟩,⟨⟨(R u7 Z343 7),(R Z4096 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1276 121),Z2276,(R Z3206 u94 94)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1586,Z2434,Z3449⟩,⟨Z803,Z1813,(R u116 (R u84 Z2692 84) 116),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4011,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1128 u94 94),(R u121 Z2096 121),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z431 65),Z4115,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1374,Z2341,Z3254⟩,⟨(R u74 Z691 74),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2475,Z3550⟩,⟨Z864,(R u37 Z1875 37),Z2758,Z3915⟩⟩,⟨⟨⟨Z285,(R Z4046 u56 56),Z285,Z285⟩,(R u71 Z1174 71),Z2164,(R u121 Z3038 121)⟩,⟨⟨Z500,Z4133,Z500,Z500⟩,(R u93 Z1488 93),Z2370,Z3310⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3645⟩,⟨Z917,(R u37 Z1906 37),Z2795,(R Z3932 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3958,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 (R u7 Z1973 7) 37),Z2839⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1224,Z2254,Z3158⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4157,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1563,Z2409,Z3359⟩,⟨Z788,Z1752,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1098 u150 150),Z2055,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),Z4102,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u26 Z1293 26),(R u101 Z2307 101),(R Z3210 u94 94)⟩,⟨Z632,(R u93 Z1591 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3488⟩,⟨Z810,Z1819,(R u37 Z2706 37),(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R u7 Z1139 7),(R u121 Z2109 121),(R u121 Z2939 121)⟩,⟨⟨(R u74 Z477 74),Z4119,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1388,(R Z2353 u14 14),Z3261⟩,⟨(R u7 Z710 7),Z1641,Z2483,Z3603⟩,⟨(R u26 Z881 26),(R u37 (R Z1888 u5 5) 37),Z2773,Z3920⟩⟩,⟨⟨⟨Z290,Z4066,Z290,Z290⟩,Z1184,Z2188,(R Z3050 u124 124)⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,(R (R u93 Z1494 93) u94 94),Z2374,(R Z3315 u124 124)⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2548,Z3663⟩,⟨(R Z938 u20 20),(R u37 Z1911 37),Z2799,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3965 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1047 u5 5) u29 29),(R u101 (R u71 Z1999 71) 101),(R u116 Z2886 116)⟩,⟨⟨(R u71 Z331 71),Z4088,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1228,Z2262,Z3178⟩,⟨⟨(R u74 Z574 74),(R Z4163 u56 56),(R u74 Z574 74),(R u74 Z574 74)⟩,(R Z1577 u29 29),Z2415,Z3385⟩,⟨Z795,Z1761,Z2646,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z398 1),Z4106,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3227⟩,⟨(R u93 Z644 93),Z1597,Z2462,Z3501⟩,⟨(R Z833 u145 145),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 Z2732 101),Z3905⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4038,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1149 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨⟨(R (R u74 Z487 74) u90 90),Z4123,(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,Z1392,Z2359,Z3293⟩,⟨(R u7 Z720 7),Z1652,Z2487,Z3610⟩,⟨(R Z887 u20 20),(R u101 Z1892 101),Z2783,Z3924⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4070,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1208 u20 20) u56 56),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57)⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,(R (R u93 Z1498 93) u94 94),Z2380,Z3319⟩,⟨Z764,Z1712,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3670⟩,⟨(R u84 Z948 84),(R u101 Z1933 101),Z2803,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3950,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1939 101),Z2821⟩,⟨⟨(R u7 Z312 7),(R Z4075 u56 56),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u84 Z1215 84),Z2219,(R u121 Z3137 121)⟩,⟨⟨Z535,Z4148,Z535,Z535⟩,(R u26 Z1518 26),Z2389,Z3324⟩,⟨Z777,Z1728,Z2594,Z3706⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3970 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1064 93),Z2029,(R u116 Z2896 116)⟩,⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 (R u26 Z1245 26) 57),(R Z2273 u124 124),Z3198⟩,⟨(R u74 Z588 74),(R u93 Z1583 93),Z2430,Z3425⟩,⟨Z800,Z1788,(R u116 Z2685 116),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4008,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1124 u94 94),(R u57 Z2083 57),(R u121 Z2932 121)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4112,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2332,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z683 74),Z1609,Z2472,Z3545⟩,⟨(R u65 Z853 65),(R u116 Z1861 116),(R u101 Z2746 101),Z3912⟩⟩,⟨⟨⟨Z189,Z4043,Z189,Z189⟩,(R u71 Z1169 71),(R u74 Z2158 74),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,(R u84 Z1437 84),Z2367,Z3304⟩,⟨(R u71 Z733 71),Z1657,(R u57 Z2503 57),Z3635⟩,⟨(R u84 Z903 84),(R u101 Z1901 101),Z2792,Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u116 (R u84 Z1006 84) 116),Z1958,Z2833⟩,⟨⟨(R u71 Z319 71),Z4080,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1221 84),Z2250,(R u121 (R u93 Z3144 93) 121)⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,Z1559,Z2404,Z3351⟩,⟨(R Z782 u14 14),Z1734,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3974 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1089,Z2052,(R u116 Z2902 116)⟩,⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R Z3207 u94 94)⟩,⟨(R u93 Z628 93),Z1588,Z2435,Z3469⟩,⟨Z804,Z1814,(R (R u116 Z2694 116) u124 124),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4012,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R u121 Z2100 121),(R u121 Z2936 121)⟩,⟨⟨(R u74 Z467 74),Z4116,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1378,Z2343,Z3258⟩,⟨(R u74 Z696 74),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2477,Z3551⟩,⟨(R u26 Z869 26),(R u37 Z1882 37),Z2762,Z3916⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u71 Z1175 71),Z2170,(R u121 Z3039 121)⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u93 Z1489 93),Z2371,(R Z3311 u124 124)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3647⟩,⟨Z928,(R u37 Z1907 37),Z2796,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 (R u84 Z1016 84) 116),(R u37 (R u7 Z1974 7) 37),Z2841⟩,⟨⟨(R u71 Z327 71),Z4085,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1225 84),Z2256,Z3166⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4158 u56 56),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1571,Z2411,Z3375⟩,⟨Z790,Z1755,(R (R Z2620 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3979 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1103,Z2056,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),Z4103,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3211⟩,⟨(R u93 Z635 93),(R u93 Z1592 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨Z811,Z1822,(R u37 Z2712 37),(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4035,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1143 7),Z2112,(R u121 Z2940 121)⟩,⟨⟨(R u74 Z479 74),Z4120,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1389,(R Z2354 u14 14),Z3262⟩,⟨(R u7 Z713 7),Z1642,Z2484,Z3604⟩,⟨(R u26 Z882 26),(R u101 Z1889 101),(R Z2776 u56 56),Z3921⟩⟩,⟨⟨⟨Z292,Z4067,Z292,Z292⟩,Z1196,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105⟩,⟨⟨Z514,Z4139,Z514,Z514⟩,(R (R u93 Z1495 93) u94 94),Z2375,(R Z3316 u124 124)⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1698 65) 101),Z2551,Z3665⟩,⟨(R Z940 u20 20),(R u37 Z1913 37),Z2800,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3966 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1051 93),(R u101 (R u71 Z2000 71) 101),Z2888⟩,⟨⟨(R u71 Z332 71),Z4089,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1232,Z2264,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u74 Z575 74),(R Z4164 u56 56),(R u74 Z575 74),(R u74 Z575 74)⟩,(R Z1579 u29 29),Z2418,Z3386⟩,⟨Z796,Z1762,(R u116 Z2674 116),Z3816⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1109,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z401 1),Z4107,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1341,(R u101 Z2317 101),Z3231⟩,⟨(R Z647 u69 69),Z1598,Z2463,Z3503⟩,⟨(R u65 Z843 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2734 101),Z3906⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4039,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1151 u151 151),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z2945 121)⟩,⟨⟨(R (R u74 Z489 74) u90 90),(R Z4124 u56 56),(R (R u74 Z489 74) u90 90),(R (R u74 Z489 74) u90 90)⟩,Z1393,Z2361,Z3294⟩,⟨(R u7 Z722 7),(R Z1653 u94 94),(R u57 Z2490 57),Z3612⟩,⟨(R u84 Z891 84),(R u101 Z1895 101),Z2784,Z3925⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4071,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u84 Z1209 84),Z2201,(R u57 Z3116 57)⟩,⟨⟨Z523,(R Z4143 u56 56),Z523,Z523⟩,(R u93 Z1499 93),Z2381,Z3320⟩,⟨Z765,Z1723,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩,⟨(R u84 Z950 84),(R u101 Z1934 101),Z2804,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3951,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z1001 84),(R u101 Z1940 101),Z2824⟩,⟨⟨(R u7 Z314 7),Z4077,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1217,Z2220,(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨Z538,(R Z4149 u56 56),Z538,Z538⟩,(R (R Z1524 u14 14) u29 29),Z2392,Z3325⟩,⟨Z778,Z1729,Z2606,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3971 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u93 Z1067 93),(R Z2034 u56 56),(R u116 Z2897 116)⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1251 57),(R Z2274 u124 124),Z3201⟩,⟨Z591,Z1584,Z2432,Z3427⟩,⟨Z801,Z1791,(R u116 (R u84 Z2686 84) 116),Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4009,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1126 u94 94),Z2086,(R u121 Z2933 121)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4113,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2335,Z3243⟩,⟨(R u74 Z685 74),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2473,Z3547⟩,⟨(R u65 Z856 65),Z1866,Z2748,Z3913⟩⟩,⟨⟨⟨Z247,Z4044,Z247,Z247⟩,(R u71 Z1171 71),(R u74 Z2159 74),(R u121 Z3036 121)⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,(R (R Z1443 u90 90) u124 124),Z2368,Z3305⟩,⟨(R u71 Z736 71),(R Z1658 u94 94),(R u121 Z2519 121),Z3641⟩,⟨Z909,(R u101 (R Z1904 u69 69) 101),Z2793,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3955,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 (R u7 Z1962 7) 37),Z2834⟩,⟨⟨(R u71 Z320 71),Z4082,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,Z2251,(R u121 (R u93 Z3149 93) 121)⟩,⟨⟨Z551,(R Z4154 u56 56),Z551,Z551⟩,Z1560,Z2406,Z3352⟩,⟨Z785,Z1735,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1094,Z2053,(R u116 Z2903 116)⟩,⟨⟨(R u71 Z361 71),Z4100,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 (R u93 Z1279 93) 121),(R u37 Z2281 37),(R Z3208 u94 94)⟩,⟨Z629,Z1589,Z2439,Z3471⟩,⟨Z806,Z1817,Z2700,Z3895⟩⟩,⟨⟨⟨Z141,(R Z4013 u56 56),Z141,Z141⟩,(R u7 Z1135 7),(R u121 Z2102 121),(R u121 Z2937 121)⟩,⟨⟨(R u74 Z470 74),Z4117,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1384,Z2346,Z3259⟩,⟨(R Z702 u94 94),Z1637,Z2479,Z3601⟩,⟨Z871,(R u37 Z1883 37),Z2770,Z3918⟩⟩,⟨⟨⟨Z288,Z4049,Z288,Z288⟩,Z1177,Z2183,(R u121 Z3040 121)⟩,⟨⟨Z505,Z4135,Z505,Z505⟩,(R u93 Z1490 93),Z2372,(R Z3312 u124 124)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3651⟩,⟨Z932,(R u37 Z1908 37),Z2797,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3961 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1017 84),(R u101 (R u71 Z1988 71) 101),Z2855⟩,⟨⟨(R u71 Z328 71),Z4086,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1226 84),Z2258,Z3167⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4160,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1572,Z2412,Z3382⟩,⟨Z791,Z1758,(R u116 Z2626 116),Z3756⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4000,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1105,Z2057,(R u57 Z2925 57)⟩,⟨⟨Z386,Z4104,Z386,Z386⟩,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3225⟩,⟨(R u93 Z637 93),(R u93 Z1594 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u1 Z814 1),Z1831,(R u37 Z2714 37),Z3901⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4036,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u7 Z1146 7),Z2117,(R u121 Z2941 121)⟩,⟨⟨(R u74 Z481 74),Z4121,(R u74 Z481 74),(R u74 Z481 74)⟩,Z1390,Z2356,Z3263⟩,⟨(R u7 Z714 7),Z1650,Z2485,Z3608⟩,⟨Z883,(R u101 Z1890 101),(R Z2777 u56 56),Z3922⟩⟩,⟨⟨⟨Z293,Z4068,Z293,Z293⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,(R (R u93 Z1496 93) u94 94),Z2376,Z3317⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1703 65) 101),Z2560,Z3666⟩,⟨(R u84 Z945 84),(R u37 Z1915 37),Z2801,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3967 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u93 Z1054 93),Z2011,(R u116 Z2890 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4090,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1235,Z2267,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z577,Z4167,Z577,Z577⟩,(R u93 Z1580 93),Z2420,Z3388⟩,⟨Z797,Z1765,(R u116 (R u84 Z2677 84) 116),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4005,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z402 1),Z4108,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1353,Z2325,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z679 74),Z1604,Z2466,Z3505⟩,⟨(R u65 Z845 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3909⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u71 Z1158 71),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z2977 121)⟩,⟨⟨(R (R u74 Z490 74) u90 90),(R Z4125 u56 56),(R (R u74 Z490 74) u90 90),(R (R u74 Z490 74) u90 90)⟩,(R u84 Z1425 84),Z2362,Z3298⟩,⟨(R u7 Z723 7),(R Z1654 u94 94),(R u57 Z2493 57),Z3613⟩,⟨(R u84 Z894 84),(R u101 Z1896 101),Z2788,Z3926⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4072,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1210,Z2202,(R u57 Z3117 57)⟩,⟨⟨Z525,Z4145,Z525,Z525⟩,(R u26 Z1511 26),Z2382,Z3321⟩,⟨Z768,Z1724,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3696⟩,⟨(R u84 Z952 84),(R u101 Z1936 101),Z2805,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3952,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨⟨(R u7 Z316 7),Z4078,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1219 84),Z2221,(R u121 Z3142 121)⟩,⟨⟨Z540,Z4151,Z540,Z540⟩,Z1553,Z2394,Z3327⟩,⟨(R Z779 u14 14),Z1731,Z2607,Z3743⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3972 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2050,Z2899⟩,⟨⟨(R u7 Z342 7),(R Z4095 u56 56),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 (R u93 Z1274 93) 121),(R Z2275 u124 124),Z3205⟩,⟨Z597,Z1585,Z2433,Z3430⟩,⟨Z802,Z1799,(R u116 (R u84 Z2689 84) 116),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4010,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1127 u94 94),(R u121 Z2093 121),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z424 65),Z4114,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2340,Z3251⟩,⟨Z687,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2474,Z3548⟩,⟨Z859,(R u37 Z1874 37),Z2753,Z3914⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4045,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1172 71),(R u74 Z2162 74),(R u121 Z3037 121)⟩,⟨⟨Z499,Z4132,Z499,Z499⟩,(R u93 Z1487 93),Z2369,Z3306⟩,⟨(R u71 Z739 71),Z1659,(R u121 Z2523 121),Z3644⟩,⟨(R Z915 u90 90),Z1905,Z2794,(R Z3931 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3956 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u84 Z1011 84) 116),(R u37 (R u7 Z1971 7) 37),Z2837⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,Z2253,(R u121 (R u93 Z3150 93) 121)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4156,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1562,Z2408,Z3353⟩,⟨Z787,Z1749,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z3976 u14 14) u56 56),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1097 u150 150),Z2054,Z2909⟩,⟨⟨(R u71 Z362 71),Z4101,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2304 101),(R Z3209 u94 94)⟩,⟨(R u93 Z631 93),(R u93 Z1590 93),Z2444,Z3472⟩,⟨Z807,Z1818,(R u37 Z2703 37),Z3896⟩⟩,⟨⟨⟨Z156,Z4015,Z156,Z156⟩,(R u7 Z1137 7),(R u121 Z2106 121),(R u121 Z2938 121)⟩,⟨⟨(R u74 Z473 74),Z4118,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1385,(R Z2351 u14 14),Z3260⟩,⟨(R u7 Z707 7),Z1639,Z2482,Z3602⟩,⟨(R u26 Z873 26),(R u37 Z1885 37),Z2771,Z3919⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,Z1182,Z2185,(R u121 Z3041 121)⟩,⟨⟨Z509,(R Z4136 u56 56),Z509,Z509⟩,(R u93 Z1493 93),Z2373,(R Z3313 u124 124)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2541,Z3661⟩,⟨Z935,(R u37 Z1910 37),Z2798,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3963 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1036,(R u101 (R u71 Z1997 71) 101),Z2858⟩,⟨⟨(R u71 Z330 71),Z4087,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1227 84),Z2260,Z3168⟩,⟨⟨(R u74 Z573 74),Z4161,(R u74 Z573 74),(R u74 Z573 74)⟩,(R Z1574 u29 29),Z2414,Z3384⟩,⟨Z794,Z1760,(R u116 Z2630 116),Z3757⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4002,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1106,Z2064,(R u57 Z2926 57)⟩,⟨⟨Z387,Z4105,Z387,Z387⟩,(R (R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58) u154 154),(R u101 Z2313 101),Z3226⟩,⟨(R u93 Z641 93),(R u93 Z1595 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u1 Z821 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3902⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4037,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1148 7),Z2122,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z484 74),Z4122,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1391,Z2358,Z3292⟩,⟨(R u7 Z716 7),Z1651,Z2486,Z3609⟩,⟨(R u26 Z884 26),(R u101 Z1891 101),Z2781,Z3923⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4069,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1206 u56 56),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3110 57)⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,(R (R u93 Z1497 93) u94 94),Z2378,Z3318⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3668⟩,⟨(R u84 Z947 84),(R Z1931 u166 166),Z2802,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3968 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u93 Z1058 93),Z2022,(R u116 Z2891 116)⟩,⟨⟨Z334,Z4091,Z334,Z334⟩,(R u57 (R u26 Z1239 26) 57),(R Z2270 u124 124),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z579,(R u93 Z1581 93),Z2421,Z3390⟩,⟨Z798,Z1773,(R u116 (R u84 Z2680 84) 116),Z3821⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4006,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1121,(R u57 Z2076 57),(R u121 Z2930 121)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4109,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1358,Z2329,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z680,Z1606,Z2467,Z3506⟩,⟨(R u65 Z847 65),(R u116 Z1852 116),(R u101 Z2740 101),Z3910⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4041,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1163 71),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2978 121)⟩,⟨⟨(R (R u74 Z491 74) u90 90),Z4128,(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,Z1426,Z2365,Z3299⟩,⟨(R u7 Z725 7),(R Z1655 u94 94),(R u57 Z2497 57),Z3632⟩,⟨Z897,(R u101 Z1898 101),Z2790,Z3927⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4073,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1212,Z2217,(R u121 Z3132 121)⟩,⟨⟨Z526,Z4146,Z526,Z526⟩,(R u26 Z1513 26),Z2385,Z3322⟩,⟨Z775,Z1726,Z2573,Z3701⟩,⟨Z958,(R u101 Z1937 101),Z2806,Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
