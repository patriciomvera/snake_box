import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2261708 : Store4 := (node (node (node (node (node (lf 155653) (lf 112163609419970) (lf 2023635) (lf 100066027552796)) (node (lf 10256524826167014998022) (lf 14698586323) (lf 3482023) (lf 819267)) (node (lf 87046200935750735069642768) (lf 68725987057749) (lf 3227975) (lf 87046200935750735069642768)) (node (lf 11437512784544503578662) (lf 1892455) (lf 3187075) (lf 11437512784544503578662))) (node (node (lf 1237127) (lf 8560262142083443769480) (lf 25233924214) (lf 548904)) (node (lf 1261025489527668744) (lf 120960776315090) (lf 3227927) (lf 14227767375)) (node (lf 56628540203047) (lf 139103322218653) (lf 3342673) (lf 56628540203047)) (node (lf 12752216234) (lf 109412288176133265261609002) (lf 10200743943) (lf 12752216234))) (node (node (lf 13758603405) (lf 6241755205) (lf 2072701) (lf 12214460470)) (node (lf 2214830101) (lf 136904298930391) (lf 3424553) (lf 126458065109076)) (node (lf 15772016811) (lf 1843297) (lf 3514795) (lf 15772016811)) (node (lf 4228341815) (lf 1957999) (lf 1695879) (lf 4228341815))) (node (node (lf 14026940553) (lf 1695943) (lf 141304224751841) (lf 123157785346106)) (node (lf 12819095703) (lf 1794139) (lf 3522875) (lf 138553901154406)) (node (lf 16040583343) (lf 9445746397716005126304) (lf 3408241) (lf 16040583343)) (node (lf 1614019) (lf 202317522370608) (lf 10200875032) (lf 1614019)))) (node (node (node (lf 1204359) (lf 12027736546106338197510) (lf 8121147495) (lf 109961632350236)) (node (lf 118209782210711) (lf 14698569875) (lf 3326217) (lf 16643981379)) (node (lf 123705863938193) (lf 105180088500219139439820828) (lf 3424585) (lf 123705863938193)) (node (lf 105015642742935) (lf 13208400242012120989734) (lf 3416479) (lf 105015642742935))) (node (node (lf 22541666164741) (lf 1679555) (lf 3080313) (lf 1695784)) (node (lf 972865490711134344) (lf 119311441748167) (lf 3424537) (lf 15033172047)) (node (lf 100067236438150) (lf 139103053652125) (lf 3473749) (lf 100067236438150)) (node (lf 1024059) (lf 15772442795) (lf 327687) (lf 1024059))) (node (node (lf 1433735) (lf 14832771277) (lf 17181941996) (lf 123157516910646)) (node (lf 120956816408716) (lf 136903762043033) (lf 3195179) (lf 1753188)) (node (lf 15906201741) (lf 1585320401457348688) (lf 3424613) (lf 15906201741)) (node (lf 4228309023) (lf 7449927727) (lf 1753223) (lf 4228309023))) (node (node (lf 82814444134824463330082835) (lf 53331750395977) (lf 3162371) (lf 138550948364346)) (node (lf 2214846493) (lf 104576584825608357357961242) (lf 3350935) (lf 2214846493)) (node (lf 3288670225) (lf 7181475939) (lf 3506545) (lf 3288670225)) (node (lf 1613893) (lf 1007735) (lf 13087473688) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 44535120437257) (lf 7986798647) (lf 14362574876)) (node (lf 18143619768341) (lf 46734814781461) (lf 3260687) (lf 13893173320)) (node (lf 6644097059) (lf 139103053766869) (lf 3162443) (lf 6644097059)) (node (lf 16711606425) (lf 9076843046387410583718) (lf 3539325) (lf 16711606425))) (node (node (lf 40133852274697) (lf 1794243) (lf 16712016089) (lf 819240)) (node (lf 102814874558611) (lf 9076770979996205891734) (lf 3277083) (lf 15436734566)) (node (lf 162730942472230) (lf 9298154428528259072156) (lf 3211615) (lf 162730942472230)) (node (lf 4228341815) (lf 8389501035) (lf 12482723847) (lf 4228341815))) (node (node (lf 2214731785) (lf 15906611405) (lf 8255299679) (lf 138550679928886)) (node (lf 6375612447) (lf 136903762026697) (lf 3359031) (lf 15033204832)) (node (lf 7449485359) (lf 141302345490653) (lf 3359079) (lf 7449485359)) (node (lf 516145) (lf 7449927727) (lf 1106020) (lf 516145))) (node (node (lf 46730922074131) (lf 53331750363153) (lf 3252619) (lf 1597519)) (node (lf 2214830105) (lf 14967070931) (lf 3473729) (lf 2214830105)) (node (lf 3959873587) (lf 15772475619) (lf 3252619) (lf 3959873587)) (node (lf 46734143692805) (lf 1007715) (lf 116558433779736) (lf 46734143692805)))) (node (node (node (lf 188423) (lf 1477224663142137864) (lf 16577781975) (lf 136349911810076)) (node (lf 10330320810210796666888) (lf 1531270608053633044) (lf 3490067) (lf 13422592072)) (node (lf 30239724216359) (lf 139103322218709) (lf 3342667) (lf 30239724216359)) (node (lf 4228341811) (lf 16644907208) (lf 3441023) (lf 4228341811))) (node (node (lf 79791760605864921497911300) (lf 1679437) (lf 1007707) (lf 102266795671606)) (node (lf 120409073868947) (lf 119311441764553) (lf 3309863) (lf 16913129596)) (node (lf 58827831861283) (lf 6376087583) (lf 3375457) (lf 58827831861283)) (node (lf 516151) (lf 8389501005) (lf 1597575) (lf 516151))) (node (node (lf 5436219409) (lf 647239) (lf 1720442135784570942) (lf 12482895930)) (node (lf 12819112095) (lf 123709622395033) (lf 3506487) (lf 15435874404)) (node (lf 11745452199) (lf 141302345441441) (lf 3359083) (lf 11745452199)) (node (lf 565315) (lf 7449976881) (lf 16644104312) (lf 565315))) (node (node (lf 1237015) (lf 1728595) (lf 3326211) (lf 1753155)) (node (lf 2214797329) (lf 53332555817045) (lf 3178821) (lf 2214797329)) (node (lf 11289668611578869858322) (lf 195720318328930) (lf 3449251) (lf 11289668611578869858322)) (node (lf 55531042021381) (lf 811059) (lf 126454038577176) (lf 55531042021381))))) (node (node (node (node (lf 548883) (lf 116561924366530) (lf 1859795) (lf 102265050841116)) (node (lf 10256632915856606773254) (lf 14295916691) (lf 3547567) (lf 1597540)) (node (lf 123705863954589) (lf 53332555767837) (lf 3342663) (lf 123705863954589)) (node (lf 11437512784544503578646) (lf 13208400242012121219142) (lf 3219847) (lf 11437512784544503578646))) (node (node (lf 1368199) (lf 8560262142083443753096) (lf 25233924214) (lf 1597480)) (node (lf 10805780631) (lf 118761551708356) (lf 3277079) (lf 14228774996)) (node (lf 88859811084653856798556166) (lf 139103053717709) (lf 3375445) (lf 88859811084653856798556166)) (node (lf 12752216218) (lf 16040960235) (lf 10201653272) (lf 12752216218))) (node (node (lf 9961593105864873607174) (lf 7315497029) (lf 8389615709) (lf 13893025846)) (node (lf 6241394717) (lf 123709622509721) (lf 3457321) (lf 136353669906516)) (node (lf 15772115115) (lf 53332690051153) (lf 3539297) (lf 15772115115)) (node (lf 4228341807) (lf 909419) (lf 14227767303) (lf 4228341807))) (node (node (lf 1204243) (lf 1827023) (lf 17249042680) (lf 12483067962)) (node (lf 14966579351) (lf 6376104027) (lf 3195197) (lf 138555109113976)) (node (lf 3288719401) (lf 9445746397715736690848) (lf 3441009) (lf 3288719401)) (node (lf 1630403) (lf 1657385143260282928) (lf 100065759117336) (lf 1630403)))) (node (node (node (lf 1597587) (lf 127008023060679) (lf 8121147447) (lf 10469629980)) (node (lf 6715326495144419672198) (lf 1744981) (lf 3162383) (lf 16644595832)) (node (lf 1008894837821472912) (lf 105181121531399715726917660) (lf 3457353) (lf 1008894837821472912)) (node (lf 1107989974220062870) (lf 9076870068535266394310) (lf 3441021) (lf 1107989974220062870))) (node (node (lf 40133852209157) (lf 1925325) (lf 17249018103) (lf 14227767336)) (node (lf 1269787) (lf 9076798002144061571270) (lf 3473689) (lf 15034081376)) (node (lf 126455515504774) (lf 9298167940976811344076) (lf 3539285) (lf 126455515504774)) (node (lf 1024029) (lf 1071986469458690218) (lf 1105960) (lf 1024029))) (node (node (lf 1695903) (lf 14832738501) (lf 17181941980) (lf 12214632502)) (node (lf 120957017759884) (lf 123709622493385) (lf 3309867) (lf 15436791910)) (node (lf 1941645) (lf 1585320401457348640) (lf 3457381) (lf 1941645)) (node (lf 105015911309487) (lf 909359) (lf 15033171975) (lf 105015911309487))) (node (node (lf 10403111059) (lf 5436448841) (lf 3187075) (lf 13422362691)) (node (lf 2214846489) (lf 14967087323) (lf 3375425) (lf 2214846489)) (node (lf 401449) (lf 6778806307) (lf 3539313) (lf 401449)) (node (lf 46734412161093) (lf 974947) (lf 109961363914776) (lf 46734412161093)))) (node (node (node (lf 4630683653) (lf 1477224663142154308) (lf 16712130791) (lf 123155772080156)) (node (lf 13745439023113) (lf 51132995510293) (lf 3293455) (lf 116561655005256)) (node (lf 1368103) (lf 121510733455517) (lf 3195211) (lf 1368103)) (node (lf 2039961) (lf 9076870068535266164902) (lf 3359103) (lf 2039961))) (node (node (lf 40134926016521) (lf 1925315) (lf 1153058410315186392) (lf 15435874344)) (node (lf 120407060603027) (lf 9076798002144061472918) (lf 3178785) (lf 16643981391)) (node (lf 162730472685576) (lf 1826911) (lf 3277151) (lf 162730472685576)) (node (lf 4228341807) (lf 68726792478821) (lf 12483354682) (lf 4228341807))) (node (node (lf 3288473609) (lf 14832738445) (lf 7986733119) (lf 12482797626)) (node (lf 4228112407) (lf 119311307448473) (lf 3408183) (lf 126458870415456)) (node (lf 4228243495) (lf 141302345490641) (lf 3424615) (lf 4228243495)) (node (lf 516129) (lf 131407411994799) (lf 15435874311) (lf 516129))) (node (node (lf 46731190542357) (lf 5436416017) (lf 3260675) (lf 1695939)) (node (lf 53328528777241) (lf 14967070875) (lf 3506497) (lf 53328528777241)) (node (lf 3691405347) (lf 128658297348290) (lf 3375481) (lf 3691405347)) (node (lf 55530236715013) (lf 1007699) (lf 14362542104) (lf 55530236715013)))) (node (node (node (lf 319495) (lf 8560262142083443769540) (lf 16577781943) (lf 138548935098396)) (node (lf 1261025489527685140) (lf 12544200348022960848916) (lf 3227925) (lf 126457259802696)) (node (lf 56628003282983) (lf 123709890928797) (lf 3178833) (lf 56628003282983)) (node (lf 8254906427) (lf 7449976939) (lf 3473791) (lf 8254906427))) (node (node (lf 83572548509830) (lf 5436448837) (lf 1007675) (lf 12214362166)) (node (lf 981871590655615122) (lf 136903762043093) (lf 3326247) (lf 14363033684)) (node (lf 1342104577880973346) (lf 12913153249393756454942) (lf 3408225) (lf 1342104577880973346)) (node (lf 516143) (lf 68726792429645) (lf 13422878792) (lf 516143))) (node (node (lf 82209907429036952849055752) (lf 778319) (lf 1720442135784439870) (lf 13893058618)) (node (lf 10671579287) (lf 136903761928345) (lf 3522871) (lf 16643981412)) (node (lf 12819226795) (lf 141302345375905) (lf 3391851) (lf 12819226795)) (node (lf 581699) (lf 7449747505) (lf 16912449543) (lf 581699))) (node (node (lf 17044108140563) (lf 6107603027) (lf 3350935) (lf 1753283)) (node (lf 53328528744465) (lf 53332555816989) (lf 3227973) (lf 53328528744465)) (node (lf 1499191) (lf 195719848542276) (lf 3473785) (lf 1499191)) (node (lf 97926090784102505085681668) (lf 679987) (lf 136349643374616) (lf 97926090784102505085681668))))) (node (node (node (node (lf 548899) (lf 1630279) (lf 16510632146) (lf 10469531676)) (node (lf 118207768879251) (lf 14698602707) (lf 3178761) (lf 15435874371)) (node (lf 88521223381137) (lf 68725718556749) (lf 3375433) (lf 88521223381137)) (node (lf 11437512780695877238806) (lf 13208400242012121219110) (lf 3375485) (lf 11437512780695877238806))) (node (node (lf 1630343) (lf 12175328519692063703106) (lf 25233924214) (lf 13422362664)) (node (lf 14563877015) (lf 120960574963908) (lf 3326231) (lf 1753167)) (node (lf 88859811120685952352403462) (lf 121510330736797) (lf 3391829) (lf 88859811120685952352403462)) (node (lf 12550750362) (lf 15906726059) (lf 10469212167) (lf 12550750362))) (node (node (lf 1187975) (lf 7315628109) (lf 8389501021) (lf 116560447045686)) (node (lf 87971467575436) (lf 136903762043081) (lf 3506473) (lf 138552693194836)) (node (lf 1400973) (lf 53332690051105) (lf 3375461) (lf 1400973)) (node (lf 4228341791) (lf 7449960495) (lf 14228185172) (lf 4228341791))) (node (node (lf 1543675923) (lf 1958095) (lf 17249042656) (lf 126456320278586)) (node (lf 14966841503) (lf 6241869851) (lf 3277117) (lf 14966841503)) (node (lf 3288719401) (lf 1859683) (lf 3457393) (lf 3288719401)) (node (lf 1728707) (lf 202317522141232) (lf 102264782405656) (lf 1728707)))) (node (node (node (lf 13020315782) (lf 8486430125394151096454) (lf 974951) (lf 13892812828)) (node (lf 7895918115861830975622) (lf 51132995625029) (lf 3211535) (lf 16912449603)) (node (lf 2886000675) (lf 139103322218715) (lf 3490121) (lf 2886000675)) (node (lf 1499289) (lf 9076870068535266394278) (lf 3473789) (lf 1499289))) (node (node (lf 40134925950981) (lf 1794255) (lf 17249018089) (lf 1753128)) (node (lf 10404368998033204142098) (lf 8191327264458147414166) (lf 3490073) (lf 819279)) (node (lf 26940786663433) (lf 8265136760400524181660) (lf 3490139) (lf 26940786663433)) (node (lf 173731159162908) (lf 1941613) (lf 12214255623) (lf 173731159162908))) (node (node (lf 927837191354318982) (lf 15906480325) (lf 16980476124) (lf 126456051843126)) (node (lf 2214846487) (lf 136904298930389) (lf 3227955) (lf 16644751480)) (node (lf 1433647) (lf 1585320401457250336) (lf 3506533) (lf 1433647)) (node (lf 105015911309471) (lf 7449960551) (lf 15033491552) (lf 105015911309471))) (node (node (lf 14161240211) (lf 6510223437) (lf 3195139) (lf 13423370312)) (node (lf 6509830175) (lf 14832853203) (lf 3408193) (lf 6509830175)) (node (lf 3288670225) (lf 7181492323) (lf 3359091) (lf 3288670225)) (node (lf 55530505183301) (lf 974931) (lf 10201194520) (lf 55530505183301)))) (node (node (node (lf 1105927) (lf 1477220814650114056) (lf 16712130775) (lf 10469802012)) (node (lf 18143619768329) (lf 1531274456545771588) (lf 3326223) (lf 14362935368)) (node (lf 30239321546787) (lf 139103053766813) (lf 3244363) (lf 30239321546787)) (node (lf 16644489368) (lf 9076870067985174806694) (lf 3383707) (lf 16644489368))) (node (node (lf 40134926082057) (lf 1925339) (lf 1024123) (lf 16643981352)) (node (lf 120409073885339) (lf 9076798001593970114710) (lf 3211559) (lf 16644694136)) (node (lf 1333091880732508168) (lf 6510338139) (lf 3318163) (lf 1333091880732508168)) (node (lf 4228341791) (lf 8389501029) (lf 1597447) (lf 4228341791))) (node (node (lf 5435957257) (lf 1695823) (lf 7449862207) (lf 13087752250)) (node (lf 6375596055) (lf 136903762026649) (lf 3424567) (lf 136354475212896)) (node (lf 7449468967) (lf 141302345490593) (lf 3457383) (lf 7449468967)) (node (lf 175926021586976) (lf 131407344681134) (lf 15436144742) (lf 175926021586976))) (node (node (lf 46730922074117) (lf 6510223377) (lf 3285391) (lf 14227767363)) (node (lf 2214830097) (lf 999920078253867162) (lf 3522881) (lf 2214830097)) (node (lf 3691405331) (lf 59930162520133) (lf 3408249) (lf 3691405331)) (node (lf 55531042086981) (lf 1007667) (lf 123155503644696) (lf 55531042086981)))) (node (node (node (lf 581639) (lf 7969930299079227113608) (lf 16577650871) (lf 12214255656)) (node (lf 1261021641035644936) (lf 1531274456545656852) (lf 3277077) (lf 136352864600136)) (node (lf 56628540153895) (lf 139103322218701) (lf 3211601) (lf 56628540153895)) (node (lf 94905178124557991190806554) (lf 7315742763) (lf 3506559) (lf 94905178124557991190806554))) (node (node (lf 1155085) (lf 6241787981) (lf 8255266875) (lf 13087719478)) (node (lf 1286173) (lf 119311441764505) (lf 3375401) (lf 123159530176596)) (node (lf 1342130966160039970) (lf 123710025195735) (lf 3440993) (lf 1342130966160039970)) (node (lf 516127) (lf 16980484331) (lf 1695751) (lf 516127))) (node (node (lf 9731940489) (lf 909391) (lf 1720442135247568958) (lf 116560715481146)) (node (lf 12819095707) (lf 9150593986187843240136) (lf 3359035) (lf 16912449636)) (node (lf 16040452267) (lf 8302034753247350751392) (lf 3285391) (lf 16040452267)) (node (lf 680003) (lf 7315529777) (lf 16912539772) (lf 680003))) (node (node (lf 30238247673875) (lf 5704933395) (lf 3416479) (lf 15033172035)) (node (lf 6509830169) (lf 68725718605909) (lf 3162439) (lf 6509830169)) (node (lf 34638307680279) (lf 1603340847750594628) (lf 3506553) (lf 34638307680279)) (node (lf 97926681079912863791333380) (lf 13651140118577370775602) (lf 138548666662936) (lf 97926681079912863791333380))))) (node (node (node (node (lf 9518817198302440767492) (lf 12027628456416746422278) (lf 991351) (lf 13087506460)) (node (lf 118209782145171) (lf 14430134419) (lf 3227913) (lf 15436636262)) (node (lf 123705863938201) (lf 51132995575837) (lf 3408201) (lf 123705863938201)) (node (lf 11437512784544503480342) (lf 13208400238163494748198) (lf 3391869) (lf 11437512784544503480342))) (node (node (lf 1122313) (lf 1695949) (lf 25233924214) (lf 647208)) (node (lf 14563942553) (lf 120960776315076) (lf 3375385) (lf 1753295)) (node (lf 127005875364007) (lf 139103053717661) (lf 3424597) (lf 127005875364007)) (node (lf 483357) (lf 16040943787) (lf 10470088732) (lf 483357))) (node (node (lf 1302663) (lf 14027432133) (lf 1711436586065690716) (lf 14362787894)) (node (lf 120957017759898) (lf 119311441666201) (lf 3522857) (lf 15034138720)) (node (lf 1941675) (lf 53332689952801) (lf 3391845) (lf 1941675)) (node (lf 4228309039) (lf 909415) (lf 1753095) (lf 4228309039))) (node (node (lf 1812127763) (lf 1712209) (lf 17249009888) (lf 136351925076026)) (node (lf 1318945) (lf 6376087579) (lf 3326269) (lf 1318945)) (node (lf 401455) (lf 6913040483) (lf 3482023) (lf 401455)) (node (lf 1859779) (lf 202317387923504) (lf 10201096216) (lf 1859779)))) (node (node (node (lf 1409359877) (lf 1646665) (lf 974903) (lf 116558702215196)) (node (lf 1253401) (lf 51132995624981) (lf 3244303) (lf 16913031292)) (node (lf 3422871587) (lf 123709890977949) (lf 3539273) (lf 3422871587)) (node (lf 2039991) (lf 8781695141208057757862) (lf 3506557) (lf 2039991))) (node (node (lf 22541666230281) (lf 1925327) (lf 17249018073) (lf 15033172008)) (node (lf 102815008792731) (lf 9076798002144061571222) (lf 3522841) (lf 1695844)) (node (lf 1333091880732508168) (lf 9298167940976811278492) (lf 3277149) (lf 1333091880732508168)) (node (lf 1564735) (lf 7315742821) (lf 12214919222) (lf 1564735))) (node (node (lf 1187857) (lf 13758931085) (lf 140754468831452) (lf 136351656640566)) (node (lf 4228128799) (lf 123709622493337) (lf 3309875) (lf 16913186940)) (node (lf 3288719399) (lf 1585320401323032608) (lf 3539301) (lf 3288719399)) (node (lf 105015575691422) (lf 61030076833839) (lf 819207) (lf 105015575691422))) (node (node (lf 115459056910483) (lf 6510223433) (lf 3227907) (lf 1695811)) (node (lf 18143888220177) (lf 14832853147) (lf 3440961) (lf 18143888220177)) (node (lf 401425) (lf 7181459491) (lf 3391859) (lf 401425)) (node (lf 55531042054213) (lf 974899) (lf 13892780056) (lf 55531042054213)))) (node (node (node (lf 73735) (lf 1477224663142154248) (lf 16712130743) (lf 126454307012636)) (node (lf 18143619751945) (lf 1531274456545771540) (lf 3457297) (lf 123158724870216)) (node (lf 56627600613411) (lf 123709890928845) (lf 3260747) (lf 56627600613411)) (node (lf 1531963) (lf 136904835915977) (lf 3408255) (lf 1531963))) (node (node (lf 79791760533807327459983364) (lf 1053962173398220994) (lf 1007723) (lf 16912449576)) (node (lf 102815008776339) (lf 123709622509781) (lf 3227943) (lf 16912449615)) (node (lf 162730942472200) (lf 6510338079) (lf 3342687) (lf 162730942472200)) (node (lf 516155) (lf 7315693645) (lf 1105987) (lf 516155))) (node (node (lf 5436088337) (lf 663631) (lf 1720442135784570974) (lf 109963645616186)) (node (lf 10805829783) (lf 136904298930377) (lf 3473719) (lf 138553498501216)) (node (lf 7449600047) (lf 141302345474265) (lf 3539303) (lf 7449600047)) (node (lf 1597507) (lf 7449976913) (lf 16643981319) (lf 1597507))) (node (node (lf 10182981046450943836164) (lf 101553310987325458780586000) (lf 3293443) (lf 14228676692)) (node (lf 6509830173) (lf 1810525) (lf 3547567) (lf 6509830173)) (node (lf 3959840803) (lf 1603340847750594628) (lf 3424633) (lf 3959840803)) (node (lf 46734412128261) (lf 811091) (lf 10201366552) (lf 46734412128261)))) (node (node (node (lf 1122439) (lf 8560262138234951729288) (lf 2039929) (lf 12482723880)) (node (lf 1261025489527685128) (lf 990910679573217476) (lf 3211543) (lf 138551887888456)) (node (lf 56628540137507) (lf 123709890863261) (lf 3244369) (lf 56628540137507)) (node (lf 104466155389082) (lf 7449960491) (lf 3539327) (lf 104466155389082))) (node (node (lf 10537279629) (lf 7315529805) (lf 8255135803) (lf 109963377180726)) (node (lf 2214830107) (lf 123709622509769) (lf 3408169) (lf 14227898452)) (node (lf 12550791339) (lf 1008928926708908190) (lf 3490145) (lf 12550791339)) (node (lf 34638576148527) (lf 16980484301) (lf 1105999) (lf 34638576148527))) (node (node (lf 10805715085) (lf 1712335) (lf 1720439936224313406) (lf 14362820666)) (node (lf 14966579355) (lf 9150593986187843141784) (lf 3391803) (lf 136354877866086)) (node (lf 16040452263) (lf 9445746397716005191840) (lf 3375473) (lf 16040452263)) (node (lf 811075) (lf 202317522370640) (lf 85772107743256) (lf 811075))) (node (node (lf 30238650343447) (lf 14430150867) (lf 3449251) (lf 15033983072)) (node (lf 6509830161) (lf 53332555767885) (lf 3211591) (lf 6509830161)) (node (lf 11437260579116744491030) (lf 195720318328900) (lf 3539321) (lf 11437260579116744491030)) (node (lf 117111747322053) (lf 2023651) (lf 10469310492) (lf 117111747322053))))))
set_option maxRecDepth 524288 in
private def p2261708 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x142e2df850a89d3005427441d78b6e075a0f1c26103c514362e0850c84130964104420784b2081a104c1db0411081e0ed8206846f16e411b400b801608da006c67f0019159e347800c8acb17a4006455d8d1600322adc63d0019156633d800c8aab1a1c00645418c0e003229ac683001914b6311800c8a2719b4006450d8ce60032285c671001913a62da800c846308c400641d783ae00320f2c1e5001908a6114800c83c3078400641e783ce003223cc4e908f1139e27484e6897713a425d44a589d21292244c4e90911010e29a8042800f14d400344738aba11ca247c571091d12de2b884b6894315c4250449b8ae2126a280c5710a0113f62c1851288db160c23644e38b06138a245c581091513de2c084fc898f13dc26345098af214221fec58907f9124e2c4849289bf162426f42e98a820ba2034c54100d1133e2a0850c80b7159c02d44cd8ace159224cc5670aa9125e2b3850a874316541d043fd8ade0ff21d0c5590741124e2ad83a085d314b41744179899e05e2247c4cd02f101a624c806880b7125c02d40438926010a245c48b008511de2478042800f11dc003447388e6001a23cc479000d152e00c878a82bb09940ae42478a96091a242c01709091d6e20a879486e70b143b2433b82e21d6a092c01b0249048e00d812283fb07640fe427784b60cea0fdc1d903f500e600b8038806f005c01b4209803a0822103c01d040d020e12b827681030064041403b8032020200fc01f00750236010808c81170084045412b804604aa094c02302510cfe131833e84030784100420d83ce0dca0f1c1e30419117e131845e8e23008438847af878e0d9c1c247ad8832082c1c547ab8946124624880428e57082c32f4225844a1cac298446d88da001a23ec30108f91bce2bd86f306fd138627b84e089bb165426e447d88fa111a2b6c5950ad91ea62bb87a78e3215ca2d9c65b0b651bb60a181a08dd310d43ae86ed088d12ce14882948803010c245858109650ace2ca86e8855b0ab420082b28f4b106410582b28923157424847a385de068a3d0c03f0189080e0f0820285230fdc148837a8f3f0214157479d8496092410d45b38b6601323cdc07906660aba3ccc0b1018d1e5e2c584468aef10d422d44698b0211a400344fb8ae213ea243c5770af2158a176c571090d094e06380c505da094c195479585820aba3c9c55109790b7e15282a704fe0b7a28cc51904491d9e1b387670efe0de23c8c3ad0899161e138821688fb11f42c3478f88060e5223fc26f085211fc2bb453d8a7a0d3a257c2210726009c257478d87e60a5a3c5c07f00fa11c2257c113026912a62bc84a88907120c257448d891a010a3c4c36707051d1e1cb843289871d1c26144818902130a3c3c0430a36160424544c18af213023c2c721069d1bd609b81d50dea13023c1c26f01fa08640ea86f50a111e06137834e8a2b1454112477f8e7a12fa3bec1ef06fd1dee07e809a8ef30dec1fb82988eef07bc14e477581e61dce01a80a08ee3102421345178a5e11d611284750a2d06fe08c81bf03011dbe214809b0edb15f4256c54109591dae13782168ecb104c1cb87648ed3104408e8180830b006400d81848ecf04740984133823a04ca288c33d050a0aaa235c281053d0f56235851104490e8e1b3837882c305bc13a83e682bb0e8c1ea816102ba06823b2c20b0e8a100c1c84763881e06e41e386e48ec3014c02881d488bf037c179833e88bb117c1f4845c8ebf0fbc1fa845a8ebb101c21245278af2149a3adc40f0382060a3aac279055d1d3e3a7804d027f04fc3aa43df878e0f7a3acc20b05691d5e05887328a27144c1124755839606823a9c46708951d46193827f05411d3e05781cd0345056e0d181a501b2056a3a6c40305411d2e20584248e931c642c2415b82b6013223ec47d0aea10923a1c4090e851d1e240857a8e8b082c20c82b08e871cfc3a0c54708451cfe1b3837a8a9707840f1821e8a53152c2b385288dd715841f345478dd6151a39ec5890a8d1cee14082a0848f088410f8247040511fe1a7847f0a791ce620182a28def1bdc0ea470188fe15dc21144f583aa1c0427a4737893e13262c184c88cef19dc00647358b8a1a8c0264733850601ba2a4c5790a91195632a85b300190b6e16d82c70d991cc638c85388e5f1be425e44d181be02ea253c4d10b2a129a396c043044a1234395c5830a2508d611a832e8e5309fc0f482a28e4f0c6c1504725864e112a391c31905411c86279853f8a8214fa38fc27f05611c7637f85608e0f1c642af459383aa1c1c2c9470d89ea1c3422d45538af2154a26dc48309b51c6e18180f706951c662ca85928e2f05ac0ea47158aa615e42cc47138af215da388c0db00d6022a387c3c707c11c36241859e8e17166426ac57909a91c2607e81d48e0f1654275470584fe0aaa381c283054115b62b683fc890b010c01c848b0b021212281c2f7088d1256281847b808611ec24a4701884e120c2bf46ff8b12161a37ec6f90ae51bee2a285518b2a154237cc59509a11bde2bb86f58af213ba238c007008611b42c1848c88df001c238846e8de7159c2a546f1890613d2292c5890a491bbe003822508de15c428a46ed8b0e1bae2c485748dd313440c141038212040c02646e78cae198c32e81ef052908ce119800c8dcb04741c283f90301) (q (ReplayFast.packedGroup 6 0xa5c14c824103f91f8e06780d108b51f861b684fc8fbf097412d84568fbb07740ef856c8fb305dc3ec47db88760cdc0e247d986d60a442b6477587ce0f841368774838710ec0e183cb08b11f563e587d50ef11f5e3e5837f0fab07d427e403d807a187c3ea86368d1f18a434747d5834e1f4e2ff87d18196052c22647cf8676129c3bd468f801614b220bc1b70d1d00f601e84170dc6188e0c78650882f105c31147cd869a0f6c22e47cb875e0da41bc47c984f60be414b47c787ca0d1c22e47c587860ebc1f041c5838a116a311c667073a188a3e1c37902620d94089838c8f831c1c1f0439d873a113220bc03d082e063c32247bf822601e40c547bd8032005c04e47bb87820e2a3dcc1bb037a11da3dbc4790a41141e39e8506882f105c225477d81fa03c430945938c86002c2ad450982d603f428481d485cf10541734417807a105c0c78638882f00f420b45698a7e15a2257c07306060a5a20bc4610f0605ac2578413082e193432480fd036e164c34744af8f06063c257468f88761daa284c4f30a7e13bc28484a90ef912be0b584610c9203f421d81b703aa13ac27784f109e61c6425484c10a12133429f876b0d1e193431f8647072e0b14105879107c20f9c1e08267095d1ed609881370226009c1c8821f06ca07a41bd47b185f20bfc28c436184ce0d823c1c18f0bc51dd61e184fc8ed710341e384588e1b104408e8367070d19ee0f787788cdb0e5c1c644cb8086124426584b1027a02b40ce45c5866a0cdc39645c1805e03ec0504505868e0f9a26fc035026d12ae3c782b4873b0efc1de86b5018e181c059855c86e7028404d802f0a95019e13e8296807b00f40bd8194807b019c334803d07390b9e1cb821d858a10ca01ec6c50bfa1adc34685db043a0dcc36782c505821a7c01e86d680b700d40b58782807b03f401a81b102e2103c19d82e70302075408c811509de13c425480a100ea032c2a5803d04e2016a1b9c3730dae0b0436743738df213ac0d886870bf908761b981b102e217f435b868d0bb608743b4866d006a1b740f7816b0f061b5c1af8333036205c43b4840f08760cec0c0811909561c340ea437386e60e760d3861a86e710bc2fe821d036205c43b486e10d9e1adc34685db081e0cec0c08079022604641b9869f006a0e740b586f5095700d403f843b081e06c4282439d86821192173c03502e206c4207818102320cec03f876902d219dc12c80750955087626a8599081e06c421d845b066605ec36784150b8a159a033c21d00ce19742f2844b08c2198407e840f037205ac0ea84eb09de13cc37c85510e3212a4284853f0ec61a3c3328657082617041cb83f50ebe1164199865f07820b143ba416188060e2a033c161089610bc21d840f036205ec03384d50b3211641e385f90cf60b9a033c16b0876103c23085f50bda16840d881710ed20cec0c085f900f2044c08c811505ce167c2cd86f109c213340ea80ff01da010c24884cb094601e42f9803b06e6019c2f5819d04de04f41ce83e685cf104c22d83330f2a17ca0b0c44b085e11840b084d309ae1be426a84df090213ac2cc81b1081e10ec22c845b0d0e0b9a2e2c287018e1c4415742e784ba10ec0d885cb02d60f2c1e181d501d603e40218491099614cc13b817105ce067409e8115026105860d881710ed21184207843b067606040c2807900fe044c08c876b02c21a1c2e244ab814207c42558497042917160b881b1081e060408c8113067601fc03c818508761da433e86a90d8e1b4c1b9816b0d2e075401a850581f2024433b849104b207c429982150a0a141c38c852508b60a74171827682c313ac2788719099a116422d83330f620cd4226825d0b8a0eb40b583c30f2a19e41f381610f6709b43964795855a0abc01287948f63171423085cd0d8e0abc3cac28703c91dae35e86bb0d8203f40b5837303aa1a4c27584ef006a1c64284845b0ed60ccc10282ac8f17104c3a3477d81fa1a3a3bac20b07161d9620182aa8b8306040c185c10cbd1a3e01a826f0ee60864149834e8d170eb41f3468781fa1c5a341c03502d61df433fc77f026d19ee38880c68cef07042078171067618f62f48180843b0874339863d0c36069c334463d885e112a10ec63d043a19ce3338623834e186210ec21d0bca069c2ef421d8c46180c334807301e2112c2308661060606e40b581d509d613b427784f30df2154429284a90a7e1d8c14e877501420d3c33281e90cae009c133865f0416087232ac00b0ca9188e0b881b1034e186c22584610c2603f4207843b02d6075427584ef0df21c6428487690676060422d86110c2e01e4089833306e60ab430482050c4519c600585408cdb1714219844b0dc20e5c34f463d8cba069c3074623806a1daa2f4c1190bd1181e005855c8bd304542a5453d895214f212cc259092a08222e2c413082a1b2a2e0c07902260dca2dcc40f030116d6313862108e1142e0eb850b08e116ae376800a8b4f02c40d145a3855a0abc20c81e28b2b094412682a48b130dac2b64583876a18c21ffc2ef03490e3e1c783ff0725160605c82308af31a8c0a18571801615ba006c5cd0019159e2ee85668acb168c2b2455d8bb215722adc5af0ab515be2e286768ab317242ac45558baa15522a0c5a70a8114d62e885348a5b16ac29645138b76144a11bc5c1046d) (ReplayFast.packedGroup 6 0x18e241bc1930bc920d61da837e8a7b14f4050483380b619a414e865f06020b043304813837606f439647bb87960f0c39647b5903a14ea3c4c40d078e1e22394c76b08b21eec332419184de0d3202dc8130cc2064421787b50cbe063c31c81b90326187c2f2850900b61ca432e47b58cae0644215842f085a204c330865f0326063c30f85e50c7205ac07e840f0372075427584ed09de1be42a887190e7a13043b188330cca1ed43314833840a082c33283c710631dac1f88382905f0f6c3d9843708b10f8e0ea880d07c5209e21b8826905b0aec32f482b8376059c0ea413b887a04ea414c3c70ed6117421b85c4904f10e4396482586e21012411c3110541208621c84568f6709d43d9467f8cfe0de21fbc3f706f906460c8861e8e431c840ea480f84de0f920c8c191101e197240cc31108951d1e20982d10e8d06460c886391026198441186571032180c07b866310420e5c332867b86ce19ea40cc449077a196c22583bf10310946128844a904711241d6816b1026198413783e70ac2149439e86630ffe207e17b844a903b149414b419183220eb422441919026198440f81910bca207432b8821843a197a40fc81f0322179240fc16b1026198440e8657072e198c332870f86ce1c3c2b0873d06f120760b5826f0ad70f9c2b5881b898e204210ec4150439206618a8654902f0c8422548139026205c32d831d061a0ef432a481788c211222b4c30304de03dc2b4480f8892112c1de865b0622203a33dc16b078e19ea40ac319102711842254569869e15a41f3481182d6137a407c3230ca90b4e16982a2901b13342784705882a0aec38244ff89fe081a405c43b0cd119ee206811d037207541c2849909e11536405854d0cf614ac24182208cf701cc33d480b895a088224ac3850706046c24a820690130fd422c480782e605d4236480586661c6421a81b9081e116a401c4cd07cd057e0af81289003105416084328fff07bc3b9c37707ee0a52110c07301e21dca02ec2bf0416088402e80ca8ff7021c143874480bb017400f47f9807e032a3f9c7a708b51f6606680d506951f560aa815102610f161b48376837f05c40df416582ca0f123e9c51506d611ba3dfc5a50c0a1cb23acc3b50cc5140628a8501040d145e39e852503f21de2184c517061117a618283b9088d10fe12b825b069107760ee81d9052907f63f681fc830b06142d6443d86d60de20e2c6ad0d02173c396403d82a6187c01e81c5089618da0e2c1c50c55082620c8758838b178431b81c500e61f4a0e2c4290aea14942bf84830de215cc38c85a90c4e107c203843b038606dc0e2846708b60d043fb87610fe506d60c085e90305066608c818082a700f40a981990d8906c607c847683371efc04f41998bfa19a40da84290afe15d439e86f10ae61c6435b868d0bb6066403880750dba101c0e181b70fe210f20ccc5fd0cd206d421485750a4a15fc24185730e321adc34685db0fea101c21d81c3036e1f64214857f09061fd40b581b50af613342ba873d0a4a1bc42b987f901fa10fc3e48479014206c40cc847b091a066c014856d0a321f541b78208838b15fc24185730e32101c0e247d98fee116a21fc0fd0ff510f623d847708de0dac3ec837b087a10fc0fa85188faf00bc0928134878b0f141f047bf8f7e04d23d6c7cb0fae0edc27e407b80e201ec3b747878f0e020a245c6b90016159a0a9c03d02a617c4245844a8f230ccc22d457187821eb2245c65d089a1afc1d686a10b86122a297c6a30ae1122e20384230ae61c640e1857b099a15d439e857f098e1bc420f81b702d6119c27a87f107ce0d04075848b0a36137c1bf823b0105054e0a9844a81df00bc07780a082a700f42978152838f07240e3848c82a717943ae857f098e1bc43c880730cb216c40b581310ffe04dc0a981bd005e1ff624684e303591e463ae857f09061fd42bd84cd0aea14942b987190cb2194c2d8841f02d6119c1a087fd08f203ac3c8840707ce0f840d983c3079612343fb84fd0872116a3fec75d0afe120c3fa857b099a15d429284c70cb216c43c881bb02d60f9c0d981bd02d611ec29084df010514be29787fc8eeb0f9c3ba827509191ff60d387d10bbd0c2e23a830a8a5f00f42978407084a15fc26387fc8fff04dc04b81d48ffb06dc0b58479012e04da3eec7dd02e218ea3d5c2f906951bde1a0841f08cd162600c8017013d14be297803c847b095c12e83e4836b06d40758478836708f411d829c836310a42bf84830f7a15cc37c809b014211e401481b30f5606c223cc16b0dee10a21eac1e503ce10120bbc51907aa11e427c81770b1207f23fdc1b303a918f612b825b069906c61fd827d010206c431e47f984da0bfc1f3824305391fb601481368a5f101c21d84250ae615fc2ba87190de2120c29287bd038a06dc22d87f10fd21fb223ac29704820a62185c4750a5e0c2a3fbc7e90fd51fb6203843b0fd91f963f482768fc307740ec8298841310942ba85250f9215cc3ee857f09061ef42be84cf091a11dc3f2846d0a0200d41378219042e09f40f582090fc215b23fac02f0fe703e405045318a6209da0e2c43b0fc6071404d47f182d203e40ea47ef81d6035404d47ed8fbe107c3f381c30fd7124429982768fd309ec17182968fcf0d0423341c5887603540e247e58916123427c846d04fa))) (q (q (ReplayFast.packedGroup 6 0xb060fb838f058112ae1da847c871f08bc1168227071e1954058850c871f06a40fb42c1844e08b411781ab0c1907de0fb864304c2098c353865b0a19097e0a3844c83ef012c35a86b90816097c23386fd0d5606e402586b5081605ac33785bd04aa0b04351842308f215cc2ba871301fe03b438c85250f8e0f2c1e186a70896123425582f707f61d7c403829503ee1712160c6ab00961ad4116822f044e1c94306826581ee11e212fc1b9058215cc37c816b0afe1bc40ea80e70aa21d8c35884c702f6097c131826506ba1a4416c804b02d604c40898399071d1a46025819484cb08b411782270642183407885ef04ca1a9a160c04b0e961ad2025c2c10d561a9c13082630e0a1a8c02582c505921a442f785090372063c321404b882a098413182ab031e064c02542c184c2098c0c781930d4e105416082ab00970984025826310c1203640683e490c30ab4143808a8ecb196c353426584c2098c13282c3055a01e40bf8113023a1ac420c83958eca0e5242fc0ff08f521760a280c490b705140d24859823a05fa0e0c171038112ae130826304ca1da40c081830d62044c03c84aa831306241ca46f383de1bcc21348578cde095414983728957106425546fd8dfa108a42ac461102d214e3198635078e1d74243c48707c121461da870e87df039c0ea418783f220d20bfc18707de05fa427c6f10e1121361e5849084470b5c1cb82228cdb104c336484b87f20fac0c047c789de158c3e381d488d3019402e42118022084423448498db60ed437147418e820e8a2dcc16b0c5d161e0ff8325053d09461288448846b00cc2c341c1838216e2115c22b0469211e18883230b25211603a851680cf01c403344c38852130c26f48438a921c4c1bc83eb084521063ad838282af116c0ab8456907f0c941898592907b02d40d1483b874a06823cfc2870f3d1e660838798907312442518080880306e432541018802040241bc1b90ca120be1b3840f023a0e1c2ab855309b616643e9c75f0ed1129e04f84a7030d1efe13f808c85eb02d417a47bb84ae20ba280c1db0a011d6e0ed875a871f0984132838e82ef07640bb47b384b61fda280c25b0a01196600b865883e707640f946e584ba1eea285c2570f65017600d805c8823104437244e989d2142a2e2c25b0b891d6e12d87d288d30764234460b8c161efa2dac5a90b69096600e82588cb710743ad46558cb61952303c6b50c0d078e01281e28ccf016c333482d82d604c232cc02f0cb1206e04e87f50cb300a432c48058a8a0dea3f9c14303491fc61de844885e313bc0ea40e581ca0bc419f47d3866a1402281c6ff0a051ed61d688028eb70a1c04382b48eb309c407f834e8e7302c406441f383da07cc377473188be0ad2046c2a30542092c100406b80d6023238ec3b506020f8438e84468ce303dc18186708e5710d41da883a8e53103c0e3848d066e116a338c7b50695036e20687ae811b036c046460d8c1a19c2391c4070eba06e43f9454784fe0adc39143d5801608dc1ea451b87ee0a6227cc3ef07f210ce219842685f70bec19a834a869309bc1a444f786d21f4a238c1310986109a234c46909f207ea219c54706f110c627b851a869b0154028834c872709fc15d82a080b7016c30f405d82320454238405b831e18e40dc805d0726195c0c7863900b619a421a843308621dac38a87628867016c334843500ba0e4c32b84d50b321dac218c72b0cc90d4e2cf859b09b612643b1405d8726195c218865f082a0b14219835300ba09fc382850f098b0d441504353831e18e4207805b0cd210d420a84d30b2e11642bb83c106660aac156840300f20e2c0c3811d0cc9017632e818f0c72103c02d8669086a197c20a8431106e0e4c32b82c508661cf402e82ab05620ccc03c845b0b3e167426d853f03061c2c1fc866106a6086c33181e9076a0dda02ec65d031e18e4207805b0cd210d432f8415086220dc04783930cae0b1421984c50666116c2cf859d0b36136c29f84990e1619841a8835306aa1d8c0d5866500ba180a385c0fd0e15131632f840300b619a421a818f082a10c41c98657058a18e41568079081e1ca4262859f0cca136c1c88113030d1c2e180834a8cb3201c24644c5823a13143b5439382d60e4a329c45b0e620d2a287c27f05761054382871f01c60a84283c2eb067d131638581868727063c31c81b9031e18e420784c50cba20b42188837006a131432e818f0c72141c08e86650826044c02d8669086a206c287859f08b20f041c9838d040a08540f487388a0f20dc0c7863900b619a409a8833097a130403c871909de197c2bb870904fe0ccc3ad8660898b20dc01a8431031e18e402d86690ca6196441c8435081e197c20a8507026a20cc25e84bf098a130437c87190a4a12b426784ef0302116440287f102e60f2c2a545078cbe10540c78639081e016c3348435106e00d4089811d0cca1d643e083c107260e3410283650cc607bc10a850706ed1f063e08458906704d43978186900b20dc03a81f1013a085414c883300f2081413c82b10cbd1d9e038807508d910c60c78639037220dc3b38665072e195c408816b00b619a433183b5106e063c31c84bd098213bc2b181d50e120f9c073866104ce10b4218880506c51d9e0b5818f0c72016c3348663076a1d9a41dc76b078e1f0241cc18f0372) (ReplayFast.packedGroup 6 0x8563b2875284271d643ec8259042a084c096826903aa209c1a3845a896f05ac01b40018afa14fc0004399886a17a437242c981b2073a0b0c28d0965019611d829480031d643ec848d08ee01942508001007502ae05582c9011e02ac0c68649014a05841c5c2c70d8d0916122837e855302d4431415f8722057c1c5416185ba1aa42e5862f0daa10942b9857f098e0b6c369841903720e640b082a90d2e1b5435e86d1084a15d439e81ef087f10141b2837a82c3106436a84250aea14942b987190f2210fc36b84350aee116419983c102c20ad221fc6970d7a119c36881ef103e0a5216dc5510df206e408e87690a9e2164208817501aa0f4444140ab832602aa069c449077e034a055c0ab0c5a0b1c312818d0c6a187416d83810c4e188431581b90eba15d42b986f90e3218c41cfc1ef0e7a0dfc259837b048a0be41f8836906d6212c28a845902aa12dc09141858162216c06240b38aea10fc40e40ab831a029405581b90266191c392855a81570b6c05280a701561b3420c855d050e1c940378667016606a437188250c521a42055c2db031a21ac05e808f01560b7435d86c9041e1d742ba873d0afe131c37885730df219e42e386a5006e05a40b18185066e156423b848d00c6128401d818307f2201c11cc1f906f500de0ea8471026e03b407f811908ee0bb401b800f0a2d02ae43580a5014e023c16380aa827b07bc1098343096502ae214857d099e15cc38c84dd0df2106405e813d0b861a8434981850ade0cd419b8063050e1cc4392806f040a1974055823502e210ec0e081bf033a116408a839f099504f6214857d0a7e15fc26386f10ae61c6426e86f90aea02f40c283370472144c03182870e4a01bc32b80ab02e210ec0e0833b037e067422c811500760e7c39b813c8473096c39e82390d6207bc259837b0602077c2ed87d28d6314d436e872508d306a4331423984720bdc3e842398a4a10640ee87590966173c29a82870e4a01bc4128663015602cc3588171087606fc0ce823908b20e7c2e24185885215fc26385730e321be4391875f08ba15dc21d818504ba1f540d684e508f203b443340658aea14940ee85730df211b4403827d0306019414b443f8afa14fc21f85730e321be43af834b0302060c07680ff08d121ae3238645058e18fc32581ef0eba15d439e857f098e1bc42b987190c8218ec2d687630fa70cdc19a81ef0e7a0dec25983f106d20bfc1a2845909fa07543ea816909191d8e22d83f106f5153e37c87190fa50b6e16d86df0d961b043ae82c70aea1a6c36c86f309660eb417b8301089a1b8216dc18d0ec6023c2a782c705b6191c2a2862c8a9f18fc312869d0a8b06e44434133837206dc31c402d910a10a435986890bae1b0c36d864f03de0d9c1bd85450a9e1be42a88719098e1da4208813302e605d43af83d1005a00cc43548858aea221439e86450c9607bc39f47638ec618ac31a86310ee207bc1b385750e7a0dea443c88508491d8e0c68762910b15fc26385730e32154437c811d0ed2216420881750ebe006412e83d1066e220e01d84a3092205a40984731850e1cc40374725850e1c923b1c3c70d5e157c2b186f90aa21c4c3b187710c9d169e2d3855a892f125c2bd4881876a1b423c9c793071121fe0d586128887013c221487d851609fc41282270541039622f80e5034521ee0d58618844f089c30747558eaa0a5a3d5c3350f5521e60d586e090ef0f1c22e479184f20fcc3c882b490eb0fc4228838490e71c042cc48718d9e21be0d5861085930b24363486d859218b2435c46d066e1232434c1d306950146028810090cf03fc24847a1801202c43d0804c90cb12843dc4863862a031a430c18b034204ae0ac812a90af06ac36b485583521982407c1af08f120361df844c8eef0c0c259434985ee0d22259c1ef0e7a1494259877683e307c414a477f81da0d2a2b4c6d508ce05ac2b483ad0356112437147658c5205961de81648cb70a1c043806f08be196a3abc1ab03521864333855d010e1d5a3a7c287010e0f540374725816201ba37ec259042d1ae620786508d6b001c2b246b1800e14d2294c3770a520a6a357c16b101d1aae206840f0c99190e321844c8d4f103c32346a3881e178a348c0cb0082181a1e2c31d078919be1df83290899195600485548c870c5419485928c530c54194860681af0c8c2f7405f818e032406b805f0215161e13f82b90b0d17be003800c8b7b001c0f045ab84b20852286c6bd0642183a069c44b077a0c54297400b81a6027a003c0070015121600385aa82b7001c0ad4443800e1d3a026c0070099040e003810287ab117c15743c5800e1e8c1ea438f889609442248855061a0ef430642c186660642146c467103d098e18883230c0d098614282f484ab112c18e830d0fe2181a117c77f102108b62a386c2844f0c9c18883230c1907de40681d482f30044242416588ce1122025c4670e49001e314850d000e07dc02586b504c2108c2ba86ff0e7a1abc1da844707e20de2003c1f700961ad413084230af613342ba873d0afe120c03182c10cde16f412a822d045e089c17b8443088a098c30680c701ce1abc21e838f0d460c0417e8305030e1aac003846f020e14542f78165078a0da40d48857051a05e41fe438f85060a940f4837e84c706ac0fb426184c2098c20587650c85)) (q (ReplayFast.packedGroup 6 0x29c04782d50372000430c85ff0b4a1814307875d0ae615d42be87190dfe14fc016861b086a0c042bb845910e215141998335066e185c1a28568805b000430880a705aa00042ff860f0c321d742ba873d0a4a15cc0dc808f0a8a185c20c8615005a0ccc1a286a50c1100b630c875d0aea1cf430281b90e460fc41f98239051a02ca000c001005a18b201bc129071900b600086bb00020b54366808f005a1b2419b825b03721d742b986f90e6215fc26386f10cf21c642ba87d3006e05a40b183490922128c01d80630ab100b60dc875d0ae61be439885750e7a19e438c845b0ebe11741f883f3086e060412e81190d9208e405980ab0f61000616a80010c5618d421285730e321be42ba86210c4e06e4053863103e60ccc1098633068a00b2109c367084a15d439e85730e32154439f81ef03ea1dac21b8451108107ce21285730e321be42ba86210c4e06e422d875f08ba10ec0c1861f00f20f1c31980e5005b0e7c312400185aa06e4053818d011e000436181f30dc610d418082130aee0ccc0f8802c84271b8c2cb86ff1092111a0f9c001042907c620c879f0ab900b619b833506661b6c36185d70d1206e436f811d06ce00b40b084d309ae1cf424c8385070e0f341bc837b048614020b0c367023a1da442c817500f200ec156849f040a201c1c386fb0471000616a81b9014e023c00085c30cea1a840b08381083207c436286bf084615cc38c81f30aed07c6047816108320e0435086750b8606e405386bf084615cc2bf85750afa1be438c86f1099e14fc0f8865d02e210ec19d845b00f20ccc3d282ad055e1a4c1028279046a084a0f8c4230ae610641c086a10cea170c0dc81f103e70ccc1a281f30d250d1638c86f90a0907ce19b83350666108c2be853f099e15fc37885730e321be42ba81b903e606040c18119068a01e43ac82af04f2084a0f9c4230aea1cf42b9871907ea0fe40b9817509f211641bd839b03e5084e19b81b9030204641a2821303da1714413836907f90d2621185750e7a15cc38c86f9030605fc1fa83f909f2046422c837b0736090c2e241f1884615f429f85750e7a15cc38c86f90ebe116c0c183f100f20de407283ad0d260d2422641618a8a1b02000c2d50372029c047875d0a8a15cc37c8719000212ac0b082dd066614140f844ab8eba15cc38c86f9011e15140dc8691096e0ccc0f885050dc212ac36c41f18eba15140f8869f0d3212ae21a84aa83e30cdc12d8333037215cc37c87310afa133c2bf84c70e3207c40c0817f07ea05d403c845900760ab42518205046a1f5424844b78eba15cc38c81b90aee159a0f8c57d099e15d4292857f0de204641a281dd03e10b7637081a90cc905860dc857710161c8a000c75d0ae61c6437c808f05aa15140dc80a70002083c0b082dd0666096c25b8505841604f43d244b78eba15cc37c85450db206e4398857f098e1bc425b857485bb06e4391875f08ba10ec0c081830782199408980790832082c3c7874482c306e43ae85730df21c6404785450d22155410580e5027b01e416e40018eba15cc37c808f02c21064000813d0cae141419d833300f21e5209ec6910a2500063ae857d099e15d404785450002141409e833704b606e42b986f90e6215fc26386f10e3215d40f881c10fa6198a0f8c25b0afa133c2bf86f1023204541a281f08a0b1d742ba85250e460fcc21d828d0dcd00063ae857d099e15d404786910002141409ec1db027a1a02282c25b03721d742b986f90e6215fc26386f10e3215d43e98534800306e43ae85730df21cc42bf84c70e321d7c22e8181030609743ea8115051a00020b0c75d0aea151436c81610d350d161a2834303aa05a409686fc83e315cc37c87310afa14fc2ba85250eb200042468183100e0fec0f842dd883205fc0c1811307ea1d7c22c833307820e52072c7a501ca1d1216ac18d0c8a193c16a8651086a11f41da864a85ab0634323860105aa04cc348855a85ab0634322861d0c9e1d742bd84cd0c960b54233844908f205ac1d6850485ab1d742ba873d0afe131c2b987190c8218ec2d6845b08ba10dc21c876303ea1f5428c80ab8e6e11e2053c0a701560b5416e861310ae1c860b2838b8ea6035e18880d685bb02ac15e862d031a02ac16a82bd014e184416e8646832305ac390819085bb06e407b84790d9902ae0c980ab0c5e029c30981ab0dae0e2c16e477782d203d40ea42dd85ba023c0c686490b961b5435e84250ae615fc26386a90d2e0b6c36984190aea1cf429286d10d4b07bc3a982f7052a09e421f40ab814e02ac2ff886d0c560c0c31a875d0d4a15d431284b30c6102ae0c980aa8e2f03dc38b47658de21c5a39bc0ed10bd02ae053818d01561cdc43d86e28e6f1cdc13281b90356194239bc75d0afa14fc2ba86ff0ae61c6430085a50c0a183c30d81b9086a0c042bb845910e20cd419b82c70ad318243ac8398815702ac36680a70156186436182c70ad21a72358c0f7037211e2055c0a7015606e435882650c211ac605581b904ca1ac2398c019003605fa358c2c70c12183c212857502c21852196c32d08ce0942055c18d0c9e1914300875d0aea191c163863f0eee192a053c0ab0d62029a0c2c1a90ccd029e15e86cf0352197c05381850ab102be05780c68d6302ac16a804a8d4b0b1c3164691810a1c9228bc1a90cb9) (ReplayFast.packedGroup 6 0x6b4271849e86a703f4212857d0a7e18f40dd81bd036e1ff20bcc353070e1864181803300e61acc07e838d0b3e165c2ce86f10906149429f81d51056028414e8145020a1e040b58178871b0e1c1a98619060600cc03985d70d1203f41c684ed09de13cc29284a90a7e1e3405087ab028a0d3c192845900aa1b921c6c0fd03aa05ac31a438786a600cc07e8425048e15cc2bf857d0e321bc429f83870f56034418182ff0c0a05221c3c0fd084a15f429f87ab0ae61c6406885750a4a15fc37881dd069e09b40a443538066119c1a9838588961fc4314435388ce03f421282470ae615fc2ba857d0e321bc439e853f0f560d4c17b82ff089e0eb4068814906fb077c1974353817a1104212857d0a7e03f41a785750a4a15fc37881d50ae61c64068806507b61162032c1dd07e60194130432f83b20df4340411d828a047422c8261887610dc21c81ad09ce14620f9c23b047e07ca123c5d70b121db421241f783aa20ac0a4816f0e5a165c39e87ca832303f441587fc829307540b7814882bf0c5413040d9883a1d3a030c3f108b500ce00085e1000217d4197821d00c20c0c2ef82f905fe0bdc01985eb02d617dc0c785e3014e17e41a9844b089a0eb40af403382d617d42d085e7088209bc06c803d01ce06440ea81f7066e13bc37284c1006604da10ec1b90f05086e05385f880c30cbc00085f50bc2063c2f180a70bf217dc2d085e7043a0eb41db83850bd60d4c1cb8449089a10bc3ce82470406007c030821a870b12cc276853b0ac2165c082814505f61b94357421d831e178c05385f90bee05ac1c285eb06a6057c1cb821d0be5057e209842d085e091c0af802706ca19fa1c2c26f09661baa1a9c20b0be50cbe00085f508ce0d4c40f832e86a706bc0db85e503461124225825105de20ec35a432f8bf610942be853f0aea14942bf86f10ae61c642d085e7020a0cbc3e48297053a0fcc08581f50bed0cbe2fd84250afa14fc2bf86f1020a05142ba873d0a4a15cc38c87130b42179c2fb82910f960a540fa8239066a1714372832e869b0ee4372410b88b2042c22d4349869a027a1a1c02901410cbe0b387c686570bdc3c0432585fe09b41a7419f8dca099411c816706860f8a0a4c82b03aa099419b87cc82170cdc37240d9889a0efc1de86b5016a0aa4064803f0292042c06c819e8147051405142458f421592120c24104890bee21c833510d2116a16dc3c70aa21c644184281834e184a129c281104507ce2a485270ee5051619b877e823b07541a781510f75041607f81d500b20d3a068c25d04b61172051c7bb069d00060c680010c92028c36b80d103261b52068c62f086a06e42e586a9011e05ac21185730afe1c6437884c70aee11640ea80d1079606ac19281008147064c05180010e41029e0dc80a68147064c05140a7823a07ca051c001014e041436b81ab0c2606a4330800d016201bc05180c5818a031c020814507fe0caa082c6d70356184c2e6800d00da06a41298661020a056a053c001011e1aa42e5818d0c9218bc36a86bd042a1b4c05382db0da20bec00086c6864b1d8409b42fb8daa108c2ba873d0a4a15cc38c86f9037204f420c86a50d2d0b6e00086c7050e003210ac7710ae615fc26382da8167068410a81a48003064c000404b8df2153c3cd88588003000405380b300960bea16ec87b030a0b742ae42fb8d9e21bc36781a90cbe156416ec2830542092e192822b86260582025c0b30c5a02cc366822b037202cc00084230afe1bc402587170c2108ae059818d0c8d02ce059822b0c6e06ac2ff824b052706a430f424b8d2214b2115c0b30002029c0c6822b0dc606ac30c81850d221572115c27f011e0a4c2a282dd017a03dc0d586e108320a8415182f70456092c24582eb0556082c23f869e85bb023c2a281b904fe0a84151824b05ba0cbc3ae861705d615cc1a2808c85bb108c13f808f0a8a06e42b986f90e320bec16e813d01190bee2b987190df209fc0dc8691011a155409ec745041604f2149c27f0ca20a842d781ab0352180431c883f0d2208ca059c001014e02cc31a827f05420c44191868f05260bec319429384fe0a8c0f487430c6102ce00080a7031a02cc3a8827f0542098c36d82930dbe0bee20c882485ab069c33342938c3203dc33d864e8167063400080a7011e0b540dc85450526108c07b80b285271d4414942d584fe0a8c0f4864b084615d439e843f08321cfc32642938c2e106443e4279860215dc259859684cb1b9441384588473117422d84390dc9085606e80ba823b047410a83f50ed108d60d4805a80770c0421a81b90966134c29d87590076111c2c585270a921ffa01dc337066a096c1d983bb0b8a146408c84a5030205fc0ba803a842b0f1c3b5811d0e2a104208ec4d50b32135c24c811d10ea1daa109c7b5089907ce0dc83c706a611720b0c0b10fe6001a000c1930001053e0a181470c8500b614984f706f500060c6800101ee00b431085a90c3a18ac31a81b9060610942b9857f0afa1be438c86f10a7e075438d82fb069e0cdc3dd814f02a202ae4048180805b02ac36d8001014e00b404786cd0d860c0c0dc85d70d1207cc27584ed09e61be429f871b06660cdc0b086df068a12cc34e41f383721c5a059c7650afd02ae00086b1005b063405e864f0356194413281af02661d4c3d1832c8003)))) (q (q (ReplayFast.packedGroup 6 0x41436d81d1028105161dd81f30f2d05061808435076a111c38e858f08aa14fc3854105860210d407e81bb037a109423e85750afa149429f81dd0f5604141a74139831604be20d841d0d9504161d8850a812703f412381bb037a06dc0dc86b70bba186c3288669035a13942218490806f17f42fd843508fa0ed42fb40338002000c01980fd048e00dc31b86350c42189c21a8301084a11f432985730afe15f41dc83350e321bc429f8148806f03f4123847902d61a243718709086a0c0427584ed0ca6037438c86ff066a17a408540338bce16842fe85fb086a0c04212847d0ae615fc2be87190de214fc17d8459020a05141a640038066000c0408037025e063c324862f01e216e404940378102000c01b812f8372063c3244037800602040198001006d03be25e84bf0df2211414640378c5e063c32480a70da616e433e86a90126039c07c80eb012204bc20986490c2618bc2e5867d0d521104077845907820f2c24884e5035a065c01e8315065217bc1de837108920eac2168141006d04be33e86a90b3e165c26d84c70da2211408ec131026e06d408c865881df0fd41f9843b04c206b423a84e50a46124437c8198812301d40388097012201740bf872f025d024e2e5867d0d52075427584ed09de1be438c873d095213043688845026204dc3e58119022a00bc1b98767036a01c424683f90ebe11bc19c837906f6090c28a4081800600cc04986d50eba15fc378848300e615d429285730e32172c354875305ee019c14b878d04f618bc078809b01de04740de87b9094206e4040411d83aa116c0b187ef0fd50446185878c8127000c0498661036e000c049862f0c261b54000875d0afe1bc422085b903aa039c0a98315065205942f740ad826e1f5404b87b28127184c2e687530cde0c542f78161046501b606881b5051a0fd4394400581fa0754279853f064a1eac27784a90b1213ac38c80d109821be406e814506961e0419980050c4218b4312810b04ca0b141fa83450302048431940058e32034437c8093014e099433c866b000a1a12001c1790002000c0d781b9036e016c0d181a108be063c38881470ab61124036842b085e0abc32340598342063c0a7400382f200cc0008059015a000a086c0fd0b8205a425482f0815b0bdc22683ad01fa05bc13a81d5100613c2002c2c50689000e000803302f2016417c82ff06060444086843b01fa063c05684eb09de137438c84a901a21f6c22c81c30b1209941e18003000a18ec0b884ca815b10ec07e81d5105605ac2d4861d0c42189c0b887cf00fe01f4085862d00f21cb424884770b3e1054258848309c202b4050819d027211bc015852d0c4a0a1c03782c507a9043607e810d03aa13bc254858909da1cf427587190df20472088c001006605e402c82f905fe03f40c7811103aa13ac27684ef0df21c6439e84a90b12047421d87dd02150476068818f05f20bfc18182f701fa016c22683ad023a052c0c1807f06fa067a0a5c3f507f20cbc085411d8c02052c39c855a8223063c147807505f20bfc086843b02ce05ac31385a90c3a18840b8810b0b3e165c26d83fd06760604088854a821b0c0c17b805b089a05ac2ff814b0e7214b202cc05901fa03760b782750f0a075202cc0fd00b20acc0c785ac80b3016402d80fd01ba075421d8653066e0cd412d810d023a14e42a1853b0e32120c292845901420a740a8847705da0764008816b0dca07ac01c411d81fa0164086805b01ba11040c781a701fa075421d8653066a096c0b583250c3a188408e87cf0b3e165c03e84830a4a057c05080110539043602d80fd01ba069c0ea843b0ca60cdc19a825b00ea01c40c781910a721be426e871908b20544248816b096218742da80ad02e20704086819c832303f4038807500b603740d3844102bf0d3c0ea843b0ca60cdc19a825b02ce05ac19283db07ba11ec2da8621023a14641b785970272124a06ec4eb09da13bc27987190a4a12a429f85890876194c19a832503ba042a02cc0fd01ba057c0fb82c903220164029853c859305ac2d441f7866e0514329853b0a4a1e320c8c0dd02be063c07e838d032214e42a1853b0df21c64241852501a202840ee829d0f1a00443298459066a05441648477091a07ac176828d0071064607e863d0f5606440b586210c620c940fb4191869e1eac27584ed09de1c6429284a90299057e07e818f071a0644159816f02bd0ace00c80170036129a0c8c0fd066e051403f86530a720fd4159415f80e6065c220815f0a72150c38c86f101a206420afc07301fa0d2c199816b0c5a17fc337815f02c214b21c6c16b0c39037607e81d509d613b427784f30df21c6429284a9098214fc0a2834f04ea0d3c3d5858901a20534039807501ba063c0ee81a303421c440a78387051a024c24643878c5a17fc392852c85930344132414d8b120a743c681b303b2042a06ec7ab01a201cc0c781dd01ba0c9413240dd829a073c16480dd034a053c049885d0bfd024e08c812f012605fa0a7c14f0c010a3640381b482f30a3401980fd048e05e40db81af08820d4c333832d8dda068c3a982ef0c520cb21a9c1bd037203f4212857f0aea15f424185250a7e019c31e834f06a601cc04d80a101020154432435381fa10942be853f069e15d429280670afe120c0de81b703720d4c02a809f0102) (q (ReplayFast.packedGroup 6 0x641e3818d0bc205ac2fd85f708460ed4243414b83de146c1bb807100ea13da091c4fd096a048a016c0eb00590476224811d077a112c186868e80330064001805b88c2056c0a5805a82b7118440b844b0892094418683bd000e051c059414b834e0e3a08ec31d077e113a08ac461031e112c2248251061a0ef42c940ef835e04cc0d181a10896112412882ef074a164a063c36b0f6d031618686b4812b086c2f140938bfe01bc296830f05120bd2037c5ff00de14b2040c5af010202d418780c70212056a048c4db00f22162040c6010ab601be04080698e7201040b04067818a185a02ec0eb0361006600c86dd003201bc31b80930296063c328816b00ba04540ea405d803218dc049814b031e19440b586b70d1a176c07880eb01f203bc26984d709b2149439e848102d61fb425680f901d6024409b8131012a046402e881b091a09f4033806905ca1eb2077c6b70d1a176c08e805b037e19dc24680ef0fd9047635b868d0bb6065c08e84bd097e1c6439e815f076e09840d68459109a13920afc37906fe0fe40fc81b4823b1fb408e411589e213340b587c509de13043f684eb0e321be435b868d0bb6057c1db8131026e159c08a802f00c606d402e846f0ebe0ce428a415f89de13040b587ed09e21334276873d0d6e1a3420983e107ce0f040af869f072e1f0a0afc4ed0e7a13ac37c81ef04e60ddc1fc81b4829706e431140938032064c2fe40198032000c0d585ff0352016c049852c821714b41bc837f00c60dac0fc85b4803310d40b58105029601bc1c0810b0352016c0c7801880871f040ea83cb01d603e4021839905fa111a00cc1ab000605541da801882ab18540498534803310d40d5816b0f820f0c1e580430bd2111c17b82fd02aa075407380eb01f2182c0af83990032005c00d88330b59057e06380b103ad055627584ed0df21cf40a8807d0e6216b203ec16b09e213341f384ed0e7a10f427784c1086a1f041e58043088e0bf42f483c300060d04341851909fa145425d851d00fa1f5c041404382d6000c1a085910b16163437884c70a4e152426681d5087a0f9c07580f9029a04d400d8043097204940a7815183b2077c1bb407d89d613b437c873d030e10f4237807d02ea060a0a7c5850b221be437884c703aa1fb407580f9051a1232085c1ab000606bc0db81b900b6063c300883d0ab6020424280410e7102662c8858b0216120c2a48113087a062c0928079096a12e43b38043005e0262085c5910b16163426385270a9213343f68135087a0f9c017810b091a0c140fa876708da09f414d414d802e025c0d9810a8297000c09dc193027505260588081018d051621a844702d61f041e585850b22163438c86f1098e13340ea83e70fc6015c0808017003604d209dc1a90356177c02d80930ac9043e0dd81bd091a13240db816b10261b943e283690abe15841d0873d027501be03786370dc2029c311406f80de18cc21a818f0c3a06e43b585970e7a160c1d1863081270024049410d82d620b409b811b021700bc01a8786820b1f7c383823c803b007400b801b0f2604d2037c003031e01bc0d586170352016c062c6550aaa024e05880810e7200fe063803f02b50206187831f02c101be0b580a710a2192a029c0a70ca100ee1fb829a806f1dac3d38770800b076c0ef838280070014001862e805b03e42464003800a000c145802d01021b5a016c001000a000c43f88550daa00b417b88810dd100b6019800c80070a2c00280030dae08d414580050002000c36b887f001a00cc17b802c806702c402f873900de01041448160805b0a2c00280030dae21fc00680b1018a039c002802d0516000c36b86d1086a16e40ea84ed0dfe0ed4223402d800a06e4324802d031e1b52016c001000a0a2c00186d70bea10942ba873d0a4a15fc24181bd037606e433e85cb0d521b4401687f50ef207d401982fd0e5a0da41d983788067019c01b81d30edd00b600080050516000c36b85f5084a15d436888450e7a19f42e586a900e200cc18282fd005900ce00080050516000c36b85f5084a15d439e86d1052201c4292857f098e15cc21a81b9036e172c35486e9052a07441ba8471026e15b4017810f091e1ee2002c28b000600cc002818f106e043201bc019107100161458033000a107c0db8667037206bc0c781ab0b4e1802002c28b00760a2c019841f086a06a4333830101fa194c19b81ab006e00141c3852d00f2018c04985390a861be438c86f10906060c0bf845903aa027c3bd817302aa014c03a85b481270a2c0198301086a03f400286310c4200dc1598092800b03f41458033006e0acc18080050a76042c29281dc800b0a2c0198037060203f41a784350ca60cd40b58709000a041201bc18f0c3a00dc2a186f10d0d00de07e83010c7616b419280370c9504360198003031e00ec31b86510d9e051428480a70d3e0b9c370410b81fa14e42a186f90e321bc42418709021604320a2c00308c904360b4816300d9042e03a8342820b13bc25484ed0a4a13ac38c80fd021a053201dc0330002178410e8003006600042fe818f0bc611942f985a10bce17dc01d85eb05ce086a01dc03b04f103761438087055d024e1a78145006f10d4329833501ba0ed40858749088d00ce0008003006600dc0498303035603f412383530dc5024e07e82470126) (ReplayFast.packedGroup 6 0x1be438c80ab0de2131c06881d500a203343f183f5030501f601c803b00fa000c30085e3015f041c19087d08153069c30f403b807613bc3898425003217ec03e864f007613bc2608039000618d40b580a70dbe095436682c3083202a2055c7190df20f2c08c80aa8153157409b80850f3e009c1aa80a8807700ec439803b00fa006c05781d501ea0302057c16702d602bc3ae85730aea1be439e863101860edc0fa837e8187187431080c308b611741f883d906f1030e068833901aa060c0bf83f502e611643b583c30245030601d801b03aa030406180e90036034400183410eba15fc2ba857b098e14942668017026a0f2c23d8537026104d6068845d08b20f841f283f3086e10e411f829b04ee076411241318fca1e3422d40bf80fa00640ca403b80fa000c1a0801b0032193c2eb86890d6618d40b5877703aa02fc06080c30db604d42cf85970b3a166c26385250e7a13343e2803b027e0464098413f81d21fdc413872d04f60ba201dc1f5076e00ea09ac019000617ec36d80e900fa193c05386df00361a242eb813508b608e41f883f303ea0edc294413586661b3416181f0815f03440b5816702de18742d48621091a18c43a585750e7a042c3d683d90872116203ec18d0006006c01c8019051617ec03e80af0bbe0c8421284410afe1bc42f0803d02d60fba057c07d034e179203ec039015e006c03e410d84ae0432094c3b51085029e20680a6810310d40404125881e0d12088c40d05b5043e204874081bb107406e40d78632035a082c24f040103160ac812880fb006400185fb0bbe1784190816b084615fc37881d501ce04fc03e40af8072006c0c685e1003217ec211857b099a15d4292857f0de215cc38c80bd000605ac3bb81d5018203a42f9841d018a0c3405783bd02861124059835706a20372062c5ed0bce168422683ad077e0ef41f083e70d6a0f2c17081b304c9006e01c80c5037206dc31c81af000606840d181430b5e051c2ad8581089a0c740034017802e006c2d4816b026903e61f083e5047e020a062c1b7018a06342f240c5807206340d7800303421bb412f80af863a0312056c18d0c9d014e1f980ac8087010c22d87ef00a501fe04c8003068203c4039809f105601fc24885330fca116c11c83070f1902b623a8826813f03c4039809a813303e40b781d480fb02bc1224043886e10e4021405388b2116c1e587b280870fcc088403980a600e402186370bb61a3435b80190dc601f436e8097884615fc378816b03aa03e407580f10af613342ba873d0a4a131c2b9871900060d040408459015a116a03ec0190dc61b8435b85db0372194420d805d837a06ec0b584230afe120c26381af03a6066c017848d09c606dc0d681af00e61dbc03c818b022604c2021c019007218dc23185fd00861b7400c86e3084605ac2bd84cd0aea1cf435b868d0bb601741f9843900fa020604083b704c102061f883e706ee08ec130407d884615ec266816b0f8a15fc37881d50aea14942b9871900060d0406080c30eee03a414d81f509fa14c411c405d80321b8c211857f0de205ac0ea85fd098e15cc38c86b700060d0422c845b0fc60f2c02e805180a204da02ec33301ce1adc2ed8341051602f43bb847b0d9e14dc161827706be0d8c17082490661010e0dc80808073043c0218435003218d421285750dfe17a439e85250afe120c37885730e3206ac31386210b52000c31885830dd206a417e861f0296015422c845b07860f2c28c84fd091200b40ea816f08f61fbc06a80750072027a02ac5ff035e20f40374043821e014c0b584350032118c0018043084615fc2ba857b020a131c39e86ff099a015421a84230aea1bfc2f4857b099a15f426785250afe131c2b9871902d60414001847908b2116c07380eb01f20f0c1e58333024a0ed422283d70b9e071402e827b0fd213ec12c8295012e085c0fe4055886a17a40d581b702aa05ac02a404382d610d400c800306821a242eb86b30db6212404c807d0085026621a81ab0c321b7c35985d70d1205ac0d781b7037206ec0de86670c9e074c20d883d01321bb4223860705ee054602087390ab9043e21a80190006043c31a85e102a206ac21285730e32116c1998093052505460dc818d0c390516033866480a3005c028410f80a605140d48435084615d437f85e9035615ec266873d0afe131c37885730e3205ac082801908c6000c087845b03aa0ccc0738125076a0552092c6e907ce0bdc1b0410f82d6043c02ac7c500a9043e2fb818d080101560dd81b902d610d41da86e902a210f41f382fd0a3212ec0928135002e015408741458032000c1a086b3109217ec0d481ab0cce18640c6864f0372051417b87990ab9045e1e3816b0ee215ec26683e107ca08fc2bf84c702bd02060c6865080f70204300405380a6056c00c8003068218dc2ed868d0d6e1b8c36e816b08460f1c2b9857f0aea15ec2a884c7108a13343d787c507ca0f8408d8117047e058c21c851509fa11bc016807b0219058e11f815f806e06f4086415b800606a40d58155086a0e0400c83b502b618d442981d1006d05560aa866282b70ed40b5870e80a7056c0af80530c6d057e00c815f086a0f1c0b181d102d61164439863482c70ed41e3872b07c206e42b187010c9d057e36d86310b9e1ab410a864a82b7056c0c685fc82b7))) (q (q (ReplayFast.packedGroup 6 0x13e02780550d9e06a4333804f003a01540d5808f00ba0192035c0330019019630880330ab101760d582cd00b3184439382830ab1015615d87be809f013c00e80050d261b1435f862b0d7a09bc1da816b0ad5014e00286c0809f00741a0804f07d6001434986c50d7e18ac1da822f06f1013e00c86a10cea1a4c36286bf0c5610d41da8811097a12fc38c873d0dfe1f2c41a844703da06ac18482e3031e15dc0dc8644808700143614037814e194200ec005006e1b0c2fd818d003a193c207800105ba1b8c01cc3190e06157201bc1930be2064c01b85fd0072094c0c786a30bc20254209804305420c8c41286b480870a0c2b2403983260aec2f94037831e064c2f0813b0bee06ac01b85de8067092c01940378bea10d422086a302d60ed404a846503521d1c2f285eb04de0f9c2b285610a0600ca013c0a70c89007615e86cc803705242ae40058086009c00e8407003610942ba873d0afe1bc42b987190006001401c8441011e0a2c31385a90bfe187c19081b70876070c01e8099006e116422d80e700e201d41e181d507b218c41bf86f302160a440fa833902ed010e0138005015100de203801b084a15d4292857f09061ef43f08036804f007420380270072000c00285ff102e024c0378355055100de00d8407084a15fc37880990ae61c6406885750a4a120c0018341007211040214027806e00e400e8407003610942ba873d0a4a15fc24186f10ae61c64001800501e201cc04f85890fc201e402980d100fe187420d811d0c5a009c22683bd009d014e01c81af0372006c00e8407084a15fc241809f00f201cc01b85750e7a149400180050c3a106c31686ed078a013e22683ad077e18c4347851b03de0cf414282090c4900de00e8407084a15cc38c8003000a00dc02a8633078e11741998092809b0ea41064037803a101c00d84250aea14942bf84830de215cc38c80f100e616243f080370372034403f4037809a006c00e8407084a15fc241809f00f215d429280730fc203c42c486f1105615cc38c80050c3a189c319841d078e21840d78099006e11743f78052809b0014316403b824a04f419984030ae21172013c2f706a20d5c3aa401d804e00740028019081e1872013c18f003b18d4002c01b011e001400e841f03290076002801b02d6007400183eb081e1aac353864f0c9200ec28487090c7e13b42778397058a082c39e84c10c960dec0f4821f004e04da01dc039000a0074001840f0c9200ec32781af00b204ca01dc01b07da05ac03984af0ce214ac229884e803b001401c801d081e0454327401d8032006c0028017811e0652002c16b0072006c0c7800507da101c00b801d0daa119c38484ed0a4a12bc1c28618803b005c0c78005080e103436f86cd003600e4220808f0516007401d832102a609541ac835501ba157201dc005080e006c01c818f0d9a103436f80170ce600762ec816b0099005e0028407031e103436f86cd0072006c14581af036e199c035832c800b000c1a0801d000a006c23c84250afe131c2ba85250af613342b9871901a2005c01d83ad01e200e4220844d05ee0c840ee80970c2900ee00d80eb02d60f9c1f083cb029a04da00ec0050006063c00d816b00721104047828b0bb200ec20d801d0cce10ec366804f0c320c840a980e70206075409384eb09de1c64260845b08b20ccc1e0805d09be1a7202ec20b057e0e52027c2d5003b00ec0c785d9000a000c0b5803900360074026c06b039a072c0268065083602f407881d509de12a4110869d04160afc3fd85110166013c224844d063a0d4430387a506e20e9c0c4404f874a0efc303403b800a000c0c7801b02d600e4220808f05161b7c01d8667082e167c0d386f10c32075419080e702a500ee0c786df0bb20014001801d007607340e5804d009e00e42ec83410db60174032c6190642040c3fc405d878e006c0b580f10a9a075427584f102221334103843101f100ee0c7803a800b06dc002841b00ca01743334065800a106c0d78003031e006c01c806500d601760b5801b084a15ec266823d0afe131c00b803908820172035c1a300d61864190883d089a20ec337860680d71b6c20d80bd0a9a1a7410582bf0ff6144405d808901be1e92032c1af0346001420d801b02d6023c035818b022611c400ec18f0d9900160db80050cce16c400e8664800b00e40d78005083a063c00d816b088200ec212857f0af6131c2668017047a017201dc41d10c2021c2ae401d82d6006c212857b099a15fc26381bd00060d041e383e107ca08fc0864005835e0684095801b011e068c0358139007206ec0de81af00060d040c7801b02d611041e3801d007610942b9857f0aea15ec2a884830a4a1334002823d07c20f9408b83ad047e113441382f70fea01cc032403b8342068c376855d028e02e4226831d0c0d00e601c840f0076187401d8039081e101c3288185003600e4207803b0ca206ac203864f0d4e1aac03e807b08ca192417385090c7d01f6200801b081e06ac0b5814100f6192201dc039080e063c3718185031e00e420386e303561864366855d010e1c9200dc03b0036101c20780ad032600ee00d8407081e178c0c785fa803700e400d8003015e02fa00dc03b0bfe00ec0018341003605ac03e80c1007600e400c80030bf618640838321073903063ae85730afe) (ReplayFast.packedGroup 6 0x8c20584250afa14fc004800d0656017c0048023004e102c21280650b9200ec15c85bb04fe15f429f85730df200340338023004a16dc2df80210036175420c82c10569019e00485c900760ae42dd8023081610942be84cf001a107c16f81e904de0862032c027001203f4006406181f60d2201dc023081610942e4800900a6009401082ad066615cc38c871f0076017e0dc802280bb0164011c5af0092011c02280250046008402e818b035e005c20385c900be1774002873504fe0ad43ae83330f51017e2e48021002e107c0248047008a009400287350e3e09fc15b82b5067e0bac3a9405d8b5e10742e4405b8012014e002856e8077106443b80038076193400c86df0816000c00081948007014c02d80030dc20c6416787030aa9016e00c803b0329000e02d86d3000606ac033405b868200ec00c81950076193400c86df00b3102c0004003802e199400186d300a606a437085470d95000e33281a7068200ec32686650816016400186c080b3185c0d486e1064e0d0420f87528077155400286c1050600ec36980050d820164165805b0c2e0c6c1528201020a093402e86e10352051202ec44f06b2032a02dc0050d82016416581ab0dc20c6422682a50b2a080202cc2a10e4e185c18c887880770d0400c86df080e000c36085550d96196c01d80d880a30a1c04282b0809f07fc2de404d846e001c0f081e5053d012e1e4811b0711010e27d851e8033107c00c400b819e002a020c27f00e100fe1da86be80770ae40f1401b806200ac00d403985e6134201bc0350c11007e01f80c8803b00143158005006e007400b86bf080e108c2bd84cd0aea1cf42bf84c70de215cc38c85f10cea1a8400f8341031a1914055816b010207543f18050806f001431580bd002e001435f85c30d4217c400f801d0682101c21185730afe15d42bd87190de21cf4266877703561b140b581d5034e039c074865d031a191401b80ab0d8211ec290803b075a0efc1de803907ce14bc349826701060c3416c823b06ba0ddc19980608077113418e830d0af214bc05981a1034a0dc41d580b707a6073a01cc6750b860eb41df83bd07c20f9c297826b05c21b9201bc215002d009e0048564803f00140dc8645031a17c200ec017080e000400185f0803706040c18121023e152a00bc01b002e007c00c8092803700640278017003e0b2c01c4017803e006400b86e30356186400e808f0aba06a40198666802f006c00c80170039006e00c86e3030a006400d401f80860066027801d003e009c020818f0a1e081410580190c5e18740dc80fd0c6618842d486270c621e24088855309d6157c2cc8099105620a413683b707bd006600e801f0032009c02782d100821d443be818f0a1e082c01d820504fe00dc355816b0e1213ac27786f90e32044426086850ba619343f680ab00b1010600e818f0d4e18b4020804b009a191c0b5870909de130427580ab0e321be42e3867902d603f43f6805980da00bc37a404d803e1b1a025c0270032013c0d781b902660684062804b108e0dc41d3866c80970b443a6844d02ba19b2020c18f00fe191a01dc6d3014e192201bc019035e06e409980ef034210ac0268404804f063c00f804f00fa0b1400e805d000a016c35e8645072e06e4207816b0e1213ac37c87190075007e00c804f05ae11843c58815004d006600f8637009e01041628415006e063c32886b903720064362827f0a1e081410586e100e61b7201bc01f009e010400286c500b2063c01b401f803e013c020818f00be06a40d58667009617fc2c3852d04560e4a025c04f0a1e082c102827f058a1054032858707260a8c18981e900de01ec043804b02c214d2043c1610aa9012e1b3804b100901ee0b0855a80cb1854300861700ca01ce417870d0666155c04882ae80df06bc0dc81330b2610141d481a080cb06bc09984050342050c106405f809e0104162801f031e105400e808f035206ac3338027072e082c032805f08060a1c1c880e50116031407081a080bf082c3a282ab0e22038c283805e80cb183c0398600804f063c3558019004e18aa00fc04f00820b140d481ab0cce007c13f87270bfe063c03d80a700ce01661cb820b00dd007e002818f0c8a103c00f404180fa0104367801d011e06a40d580650ccd010603e86cf009e0b440d58058803f013c16b80190c56029c360878b02d606e433a85c30d4210d400e808f0d7e0ed40d487c10356199c1e5860f029e111c17b856f02921ce41ad81090082007c101822280b7001401340378c6e00dc3704055800a183a027c04f00aa021c02d80938ea60594131408780aa021c02780050459021e02a86cc80b701540214027804e1b0202ac05b010e001402a862a80e7103c00c405b803a021c039805b00aa024c01a800502d61af407e86f480b7016c0274093800a1a4a044c3bd0a5d021e039804f003a1a5403e88150d8e18b407e803502d61bd203fc0a70d9501f60c786a700321aea039c01d009e06dc333808f00e606e40d7818f034601f42d7871108c210bc22f80050b4609fc322407d8372063c07740738372063c3234071856e1c9a027c04f003a023c0ca804f0dc601c43ab804280e3013c366401b8dc617640d580710c32072c081801a80e306ac30c86ed107a181c18f815080df0b3413f8705098a200202ec0050c55)) (q (ReplayFast.packedGroup 6 0x5c20384230af613342bf84830de215cc31b86dd000a17f4001803902d6002c07881a703aa19a40d780068017003402a40078072068c376856700aa00ac0034003806606e432880170d3e1a342ed86cf057209fc20e800b0006009c202403381fa11e400b4031802e18dc018805b0bf900c610780050d9e0af43df402d805a1cea00fc7f3000302c4000401d8032065200ac28300a100460088040801f0c8c4064005800a005c20f800f0882118c00f400f8c561b1400a865d002e101c211857b099a05ac01a801d07ce0f941d683c1078e11340248143001d007636280170d7e007420384230afe15d439e857b099a05ac01a8031098e1fb433a85c309be04dc00d802f00c600cc04180c706f500c61db803107cd00d600f86f7002d00c611d823f06fd005600e8017032e18ac047865d036e101c20f801f034e00040b587e7002a00f407384f4805b0c4c0004015808a011c034401380be07a441a400d808e0006006861b0c2a0ed400c86190c2a043c000400d803218643ae800d000a183c2ba873d0032185400083670fce010c0278610801b0014224804d089500062ff80190c321d742bd84cd0aea1cf42bf84c7000a16940b58541026e018c0008615076a0f9c21e883500e2090410840018002065c0b58019000a186c0d684e3001a014c11383bd0069003630d80190c321d742bd84cd0afe1bc4226880d075a0ef430683e1079600340ea81af0056068a006c0050c1e169402c802d0062177a000c6150c0606a430d816b003218643ae857b099a15fc26386f10ae61c64002860f0b4a06dc0ea80e7002600341f3826700ae101c21d845b0fc60ccc1a3806f00a6000409b8039006d004e30180190c321d742b98719080e070a006c3af02d6006430c875d0afe1bc40ea86030af613342b987190c0a1694203843b08b2116c3f183d70026182400a803f00de0964006401380321864203845b0666001430780130c21002e38c855108120f1c06d804b00ba046c1f283df02da04b41d783b700da002c0304069800a1b12033c0050d7d017e01282a4804300842b2404d877a089a021c03b009a20341d683bd00460ddc0f48042809b00ec226404b878e09bc13685510e320174025845707e210dc1c1805f09fd012e1e3826f04ea09b419b806b06da17143ad804a800f0134003405d866a208202cc0ed01fe017202ac0250541010e188846a801f003c1d540318086015401d8031054d0096141802480ab010c01d8702802b005c00a827302de015430d805907ce0ed430a405582de09cc00b8055083e019c07f87e70eba11fc2bd82f7099a1a2c2274067802e1d74145805302de084c2bd405185420a9401c8200807f0cdc19a85c5076e019a00fc03f0d8a034c307801f034e197201fc517003f170c33a8017002a007c36280690896034c17087a305ee014430781af084203dc27a85730afa059c38c853f0145007e00b803f0dd20bdc0d5801f0c1d01c61da81290b16111c1f483f1086501a6362844904a2022200fc01f00d215ba00fc0b5003d012602880490045004e008827f002500d63f38448805b00d4016406f806a0402036c035105101ae01a849480cf00d43ba4065806a1ee2030c0350e59017e01a84fc80bb00d42464023800e006a009c0130045016e0b584c2806b005c313840704ba095c01a40598e02158a020c2c70081014e01d850c80030d740004051861a0002027c2b70001013618b800080930c74000404786360002022c3210001010e167800080770c6400040398596000201ac4230af613340b583e4801b00d410b8497084d00060068855001a00e400a8001035601ac3094033847607ec0218082801b005c01d80330cc200e43ae85750e7a107c00681950da20a0c02282a503d21cfc1bd812f06ca1012022c6d7064e0a02019c00d007617d436b80390c5e107c019877d0716203c376403b831a00ea020c01300a100ee02c86488073001435e40098012013a018c00903c1007e004801e805700242c040278012079a012c00903c9008e15c82aa803700240108565045208c411980150002006c0294021802e107c004808f03ca079c2ac8405083a065200dc341059e035c0264015880e005a001c7fb0005004e105800280231064001400f86e2000a004c0170b92003c0228049008e004439a82b7001201040128021055a00e4199802302f61c8c0e7843b034616ca008c28b00b5003e02e8047008a0124011801b02ea05cc1fd83f50b92102c01384250afa14fc26785750e7a14942bf84830ae61c6401d8009001a00540ab845b039205f403084e9002201d400780130e6a0ae42dd805f0b5500460248047008a027401580110b760a6415c8734802b011c02280490046006c2e4840b004e10942bf84830ae61c6401d8009001a00940108333066e001439a827f05720ad42dd84190006005407e802302ea05cc1fa8009013602840be802b006211641e884e8802b172401d80450092011c0028735057216ec0128333004209fc15a8419000600240068337066a008c00d840b004e10942be853f0aea1cf42b98719083e019400a82f705be07a402f40658026017a00ac02302ea05cc1fa85b70b7e0054004880708e6127403b80f3069e09c413484e9038e1bbc1e784588037002400d805280bf1cfc2e8401b8b9200ec15c85bb00ca) (ReplayFast.packedGroup 3 0x50002000c00b83b50eba1ba42ba82f70e7a004a000c003035614d40338025000e000c00e846900021ccc00f80a5005a0a8c004808c800f019c00180190db606342fb80070042002c07e80630c620a2c2e7816b08f210a40d4857f0cc6120c26380010e6604dc03c8029005e026c032849b00ed002e0c68067000e17dc31880190db6002c01c805b0d31001e0d580038006001400b841f001e001c3f3803b002a006a003c00f089220641de80228007005c20380050dba108c2ba873d00621a7c00186cf04fe0b4c0f4873f0022159a001c0310d3e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2261708 : (runProg 6 (evenMask 217) (s2261708,get4 s2261708 0) p2261708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h86 h89 h90 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u86 (R u82 Z895 82) 86) 90)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have good : Claims4 f s2261708 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1761 u66 66) u114 114),(R u121 Z2937 121),Z3963⟩,⟨(R Z515 u43 43),(R u121 Z2096 121),Z3335,(R Z4091 u114 114)⟩,⟨Z780,Z2341,Z3645,Z780⟩,⟨(R Z1363 u28 28),Z2594,Z3866,(R Z1363 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1869,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3985 u84 84)⟩,⟨(R (R Z572 u28 28) u44 44),(R (R Z2166 u74 74) u122 122),Z3425,Z4114⟩,⟨Z935,Z2371,Z3696,Z935⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z2722,Z3895,(R (R (R Z1495 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u86 Z293 86),(R u37 Z1910 37),Z3158,Z4039⟩,⟨(R u30 Z664 30),Z2255,Z3510,Z4135⟩,⟨(R u86 Z1053 86),Z2435,Z3763,(R u86 Z1053 86)⟩,⟨(R u63 Z1566 63),Z2806,Z3920,(R u63 Z1566 63)⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z1997 71) 101),Z3302,Z4058⟩,⟨(R u71 Z748 71),Z2276,Z3596,Z4160⟩,⟨(R u71 Z1175 71),Z2485,Z3827,(R u71 Z1175 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3940 u84 84),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1791 u43 43),(R u57 Z3001 57),Z3968⟩,⟨Z538,(R u121 Z2109 121),Z3359,Z4097⟩,⟨Z799,Z2351,Z3654,Z799⟩,⟨Z1384,(R Z2619 u52 52),Z3875,Z1384⟩⟩,⟨⟨Z155,(R u101 Z1890 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3989 u84 84)⟩,⟨(R Z594 u74 74),Z2198,Z3434,Z4118⟩,⟨(R (R Z964 u81 81) u84 84),Z2375,Z3712,(R (R Z964 u81 81) u84 84)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R u101 Z2745 101),(R Z3899 u84 84),(R u32 (R u30 Z1504 30) 32)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1933 101),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4043⟩,⟨(R (R Z703 u74 74) u94 94),Z2259,Z3519,(R (R Z4141 u43 43) u114 114)⟩,⟨(R u86 Z1112 86),(R (R Z2456 u44 44) u64 64),Z3778,(R u86 Z1112 86)⟩,⟨(R u63 Z1572 63),(R u56 Z2813 56),(R Z3924 u43 43),(R u63 Z1572 63)⟩⟩,⟨⟨Z410,Z2022,Z3317,Z4063⟩,⟨(R u32 Z761 32),Z2299,Z3613,(R u32 Z761 32)⟩,⟨(R u32 Z1199 32),(R u57 Z2493 57),Z3831,(R u32 Z1199 32)⟩,⟨Z1712,(R u57 Z2919 57),Z3947,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1831,(R u57 Z3014 57),(R Z3972 u43 43)⟩,⟨Z547,Z2126,Z3386,Z4104⟩,⟨(R u1 Z827 1),Z2361,Z3661,(R u1 Z827 1)⟩,⟨(R u92 Z1430 92),Z2644,Z3879,(R u92 Z1430 92)⟩⟩,⟨⟨Z159,(R u101 Z1898 101),(R u92 Z3098 92),(R (R Z3993 u84 84) u114 114)⟩,⟨Z631,Z2220,Z3446,Z4123⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),Z2380,Z3752,(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u32 Z1554 32),(R u56 Z2755 56),Z3907,(R u32 Z1554 32)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1939 101),(R u63 Z3225 63),Z4048⟩,⟨(R u7 Z714 7),Z2263,Z3572,(R Z4147 u114 114)⟩,⟨(R u7 Z1139 7),Z2464,Z3784,(R u7 Z1139 7)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R u63 Z2824 63),(R Z3928 u114 114),(R u32 (R u30 Z1608 30) 32)⟩⟩,⟨⟨Z444,Z2029,Z3322,Z4083⟩,⟨(R u32 Z770 32),(R u101 Z2313 101),Z3617,(R u32 Z770 32)⟩,⟨(R u57 Z1248 57),(R u121 Z2525 121),Z3854,(R u57 Z1248 57)⟩,⟨Z1727,(R u57 Z2923 57),Z3951,Z1727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1844 u44 44) u52 52),(R u121 Z3039 121),Z3977⟩,⟨(R Z567 u28 28),(R (R Z2141 u44 44) u58 58),Z3408,(R Z4108 u114 114)⟩,⟨Z922,Z2367,Z3670,Z922⟩,⟨(R u30 Z1448 30),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3883,(R u30 Z1448 30)⟩⟩,⟨⟨Z164,Z1905,(R u63 (R u57 Z3117 57) 63),Z4034⟩,⟨Z644,Z2251,Z3505,Z4129⟩,⟨Z1041,(R u63 Z2398 63),Z3758,Z1041⟩,⟨(R u63 (R u32 Z1560 32) 63),(R u56 Z2767 56),Z3914,(R u63 (R u32 Z1560 32) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 (R u7 Z1971 7) 37),(R (R u63 Z3233 63) u64 64),Z4054⟩,⟨(R u71 Z739 71),Z2267,Z3578,(R Z4153 u114 114)⟩,⟨(R u71 Z1167 71),Z2480,Z3801,(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u56 Z2863 56),Z3934,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z493,Z2064,Z3327,(R Z4087 u43 43)⟩,⟨(R u32 Z775 32),Z2330,Z3632,(R u32 Z775 32)⟩,⟨(R Z1256 u26 26),(R (R (R Z2563 u18 18) u52 52) u58 58),Z3861,(R Z1256 u26 26)⟩,⟨Z1732,(R u57 Z2927 57),Z3955,Z1732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1763 u66 66) u114 114),(R u121 Z2942 121),Z3964⟩,⟨(R Z519 u43 43),(R u121 Z2100 121),Z3339,(R Z4092 u114 114)⟩,⟨Z788,Z2342,Z3651,Z788⟩,⟨(R Z1364 u28 28),(R Z2615 u52 52),Z3868,(R Z1364 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1870,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),(R Z3986 u84 84)⟩,⟨(R u92 Z578 92),(R (R Z2167 u74 74) u122 122),Z3427,Z4115⟩,⟨Z940,Z2372,Z3707,Z940⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R u101 Z2729 101),Z3896,(R (R (R Z1496 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z1911 37),(R u30 Z3168 30),Z4040⟩,⟨(R u30 Z668 30),Z2256,Z3512,Z4137⟩,⟨(R u86 Z1058 86),Z2437,Z3764,(R u86 Z1058 86)⟩,⟨(R u63 Z1568 63),(R u63 (R u56 Z2808 56) 63),Z3921,(R u63 Z1568 63)⟩⟩,⟨⟨Z387,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3312 u96 96) u120 120) u127 127),(R Z4059 u114 114)⟩,⟨(R u71 Z749 71),(R u37 Z2278 37),Z3599,Z4165⟩,⟨(R u32 Z1187 32),Z2486,Z3828,(R u32 Z1187 32)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R u56 Z2883 56) u64 64),Z3943,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1799,(R u57 Z3003 57),Z3969⟩,⟨Z540,Z2117,Z3382,Z4098⟩,⟨(R Z809 u96 96),Z2353,Z3656,(R Z809 u96 96)⟩,⟨(R Z1393 u89 89),Z2641,Z3876,(R Z1393 u89 89)⟩⟩,⟨⟨Z156,(R u101 Z1892 101),(R u92 Z3085 92),(R Z3990 u84 84)⟩,⟨Z599,Z2217,Z3436,Z4119⟩,⟨(R (R Z966 u81 81) u84 84),Z2376,Z3715,(R (R Z966 u81 81) u84 84)⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z2748 u125 125),(R Z3900 u84 84),(R u32 (R u30 Z1516 30) 32)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1936 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R Z4044 u114 114)⟩,⟨(R (R Z704 u74 74) u94 94),Z2260,Z3524,(R Z4142 u43 43)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2458 u44 44) u64 64),Z3780,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1590,(R u63 (R u56 Z2815 56) 63),Z3925,Z1590⟩⟩,⟨⟨(R u65 Z424 65),(R u56 Z2023 56),Z3318,Z4079⟩,⟨(R u32 Z764 32),(R u101 Z2304 101),Z3614,(R u32 Z764 32)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u57 Z2497 57),Z3832,(R u56 (R u32 Z1200 32) 56)⟩,⟨Z1723,(R u57 Z2920 57),Z3948,Z1723⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1839 u44 44) u52 52),(R u121 Z3027 121),Z3973⟩,⟨Z548,Z2135,Z3388,Z4105⟩,⟨Z917,Z2362,Z3663,Z917⟩,⟨(R u92 (R u90 Z1436 90) 92),Z2645,Z3880,(R u92 (R u90 Z1436 90) 92)⟩⟩,⟨⟨Z160,(R u101 Z1899 101),(R Z3099 u122 122),(R Z3994 u84 84)⟩,⟨Z632,Z2221,Z3469,Z4126⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z2382,Z3754,(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u32 Z1555 32),Z2758,Z3908,(R u32 Z1555 32)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1940 101),(R u63 Z3230 63),Z4051⟩,⟨(R u7 Z722 7),Z2264,Z3574,Z4148⟩,⟨(R u7 Z1146 7),Z2469,Z3787,(R u7 Z1146 7)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z2845,Z3929,(R u32 (R u30 Z1609 30) 32)⟩⟩,⟨⟨Z453,(R u56 Z2030 56),Z3323,Z4084⟩,⟨Z771,(R u101 Z2317 101),Z3618,Z771⟩,⟨(R u57 Z1250 57),(R (R Z2537 u81 81) u114 114),Z3858,(R u57 Z1250 57)⟩,⟨Z1728,(R u57 Z2924 57),(R Z3952 u43 43),Z1728⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1865,(R u121 Z3040 121),Z3978⟩,⟨(R (R Z569 u28 28) u44 44),(R Z2142 u58 58),Z3415,Z4109⟩,⟨Z924,Z2368,Z3689,Z924⟩,⟨(R u30 Z1451 30),(R u37 Z2703 37),Z3884,(R u30 Z1451 30)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u37 Z1906 37),(R u63 (R u57 Z3118 57) 63),Z4036⟩,⟨(R Z647 u69 69),Z2252,Z3506,(R Z4132 u43 43)⟩,⟨(R (R Z1044 u5 5) u22 22),(R Z2404 u43 43),Z3759,(R (R Z1044 u5 5) u22 22)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z2770,Z3916,(R u63 (R u32 Z1562 32) 63)⟩⟩,⟨⟨Z360,(R u37 (R u7 Z1973 7) 37),(R (R u63 Z3234 63) u64 64),Z4055⟩,⟨(R u71 Z742 71),Z2269,Z3579,(R Z4155 u114 114)⟩,⟨(R u71 Z1169 71),Z2481,Z3803,(R u71 Z1169 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u56 Z2869 56),Z3935,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z494,(R u57 Z2070 57),Z3328,(R Z4088 u43 43)⟩,⟨Z776,Z2333,Z3635,Z776⟩,⟨Z1341,(R (R (R Z2565 u18 18) u52 52) u58 58),Z3862,Z1341⟩,⟨Z1734,(R u57 Z2928 57),Z3957,Z1734⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1765,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z3966⟩,⟨Z523,(R u121 Z2102 121),Z3351,Z4093⟩,⟨Z795,Z2346,Z3652,Z795⟩,⟨(R Z1365 u28 28),(R Z2616 u52 52),Z3873,(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),(R Z3987 u84 84)⟩,⟨(R u92 Z582 92),(R (R Z2168 u74 74) u122 122),Z3430,(R Z4116 u43 43)⟩,⟨Z943,Z2373,Z3708,Z943⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R u101 Z2736 101),Z3897,(R (R (R Z1498 u89 89) u94 94) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R u37 Z1913 37),(R u30 Z3178 30),Z4041⟩,⟨(R (R Z699 u74 74) u94 94),Z2257,Z3514,Z4138⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2439,Z3775,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u63 Z1569 63),(R u56 Z2810 56),Z3922,(R u63 Z1569 63)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4060⟩,⟨(R u71 Z751 71),(R u37 Z2285 37),Z3602,(R u71 Z751 71)⟩,⟨(R u56 Z1189 56),Z2488,Z3829,(R u56 Z1189 56)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3944,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z1814,(R u63 (R u57 Z3010 57) 63),Z3970⟩,⟨Z541,Z2122,Z3384,Z4099⟩,⟨(R u1 Z823 1),Z2358,Z3658,(R u1 Z823 1)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z2642,Z3877,(R u92 (R u90 Z1423 90) 92)⟩⟩,⟨⟨Z157,(R u101 Z1895 101),(R u92 Z3096 92),(R (R Z3991 u43 43) u84 84)⟩,⟨(R Z621 u5 5),Z2218,Z3437,(R Z4120 u114 114)⟩,⟨Z976,Z2377,Z3739,Z976⟩,⟨(R u30 (R (R Z1525 u22 22) u26 26) 30),Z2753,Z3905,(R u30 (R (R Z1525 u22 22) u26 26) 30)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1937 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4045⟩,⟨(R u7 Z710 7),Z2261,Z3557,(R Z4144 u43 43)⟩,⟨Z1129,(R (R Z2460 u44 44) u64 64),Z3782,Z1129⟩,⟨Z1591,(R u63 Z2817 63),Z3926,Z1591⟩⟩,⟨⟨(R u65 Z431 65),(R u56 Z2025 56),Z3319,Z4080⟩,⟨(R u32 Z768 32),(R u101 Z2307 101),Z3615,(R u32 Z768 32)⟩,⟨(R u56 Z1201 56),(R u57 Z2499 57),Z3833,(R u56 Z1201 56)⟩,⟨Z1724,(R u57 Z2921 57),Z3949,Z1724⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1842 u44 44) u52 52),(R u121 Z3028 121),(R Z3974 u114 114)⟩,⟨Z551,(R (R Z2138 u44 44) u58 58),Z3390,(R Z4106 u43 43)⟩,⟨Z919,Z2365,Z3665,Z919⟩,⟨(R (R u92 (R Z1445 u84 84) 92) u96 96),Z2646,Z3881,(R (R u92 (R Z1445 u84 84) 92) u96 96)⟩⟩,⟨⟨Z161,(R u101 Z1901 101),(R u63 (R u57 Z3106 57) 63),(R Z3996 u84 84)⟩,⟨Z635,Z2222,Z3500,Z4127⟩,⟨(R (R Z995 u28 28) u52 52),(R u63 Z2385 63),Z3756,(R (R Z995 u28 28) u52 52)⟩,⟨(R u32 Z1556 32),(R u56 Z2764 56),Z3912,(R u32 Z1556 32)⟩⟩,⟨⟨(R u7 Z341 7),Z1958,(R u63 Z3231 63),Z4052⟩,⟨(R u7 Z723 7),Z2265,Z3575,Z4150⟩,⟨(R u7 Z1148 7),Z2471,Z3789,(R u7 Z1148 7)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2856 u120 120) u127 127),Z3930,(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨Z455,(R u56 Z2031 56),Z3324,Z4085⟩,⟨(R u32 Z772 32),(R Z2325 u125 125),Z3619,(R u32 Z772 32)⟩,⟨(R u57 Z1251 57),Z2547,Z3859,(R u57 Z1251 57)⟩,⟨Z1729,(R u57 Z2925 57),Z3953,Z1729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1866,(R u121 Z3041 121),(R Z3982 u84 84)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3417,Z4111⟩,⟨Z926,Z2369,Z3690,Z926⟩,⟨Z1473,(R u37 Z2710 37),Z3885,Z1473⟩⟩,⟨⟨Z247,(R u37 Z1907 37),(R u57 Z3123 57),Z4037⟩,⟨Z652,Z2253,Z3508,Z4133⟩,⟨(R (R Z1046 u5 5) u22 22),Z2409,Z3760,(R (R Z1046 u5 5) u22 22)⟩,⟨(R u63 (R u32 Z1563 32) 63),(R u86 Z2788 86),Z3918,(R u63 (R u32 Z1563 32) 63)⟩⟩,⟨⟨(R u71 Z361 71),(R u37 (R u7 Z1974 7) 37),(R (R u63 Z3235 63) u64 64),Z4056⟩,⟨(R u71 Z745 71),Z2270,Z3589,(R Z4156 u114 114)⟩,⟨(R u71 Z1171 71),Z2483,Z3823,(R u71 Z1171 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u56 Z2875 56),Z3936,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z496,(R u57 Z2074 57),Z3331,Z4089⟩,⟨(R u32 Z777 32),Z2335,Z3642,(R u32 Z777 32)⟩,⟨Z1353,(R (R Z2566 u18 18) u58 58),Z3863,Z1353⟩,⟨Z1735,(R (R u57 Z2929 57) u58 58),Z3958,Z1735⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1787 u43 43),(R u63 (R u57 Z3000 57) 63),Z3967⟩,⟨Z535,(R u121 Z2106 121),Z3353,Z4094⟩,⟨Z797,Z2347,Z3653,Z797⟩,⟨(R Z1366 u28 28),(R Z2618 u52 52),Z3874,(R Z1366 u28 28)⟩⟩,⟨⟨Z141,(R u101 Z1889 101),(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),(R Z3988 u84 84)⟩,⟨(R u92 Z591 92),(R (R Z2169 u74 74) u122 122),Z3432,(R Z4117 u43 43)⟩,⟨Z961,Z2374,Z3710,Z961⟩,⟨(R u32 (R u30 Z1503 30) 32),(R u101 Z2742 101),Z3898,(R u32 (R u30 Z1503 30) 32)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1932 101),(R (R Z3179 u58 58) u64 64),(R Z4042 u43 43)⟩,⟨(R (R Z701 u74 74) u94 94),Z2258,Z3515,(R Z4140 u43 43)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2444,Z3776,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u63 Z1571 63),(R u63 (R u56 Z2811 56) 63),(R Z3923 u43 43),(R u63 Z1571 63)⟩⟩,⟨⟨(R u1 Z398 1),Z2011,(R (R (R Z3315 u96 96) u120 120) u127 127),Z4062⟩,⟨Z758,(R u37 Z2291 37),Z3604,Z758⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u57 Z2490 57),Z3830,(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3946,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1818,(R u63 (R u57 Z3012 57) 63),Z3971⟩,⟨Z546,Z2124,Z3385,Z4100⟩,⟨(R u1 Z825 1),Z2359,Z3660,(R u1 Z825 1)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z2643,Z3878,(R u92 (R u90 Z1424 90) 92)⟩⟩,⟨⟨Z158,(R u101 Z1896 101),(R u92 Z3097 92),(R Z3992 u84 84)⟩,⟨Z628,Z2219,Z3439,(R Z4121 u114 114)⟩,⟨(R (R Z991 u18 18) u28 28),Z2379,Z3746,(R (R Z991 u18 18) u28 28)⟩,⟨Z1553,(R u56 Z2754 56),Z3906,Z1553⟩⟩,⟨⟨Z334,(R u101 Z1938 101),(R (R Z3210 u94 94) u122 122),Z4047⟩,⟨(R u7 Z713 7),Z2262,Z3560,(R Z4145 u43 43)⟩,⟨(R u7 Z1135 7),(R (R Z2461 u44 44) u64 64),Z3783,(R u7 Z1135 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z2819,(R Z3927 u114 114),(R (R Z1604 u96 96) u127 127)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R u56 Z2028 56),Z3321,Z4082⟩,⟨Z769,(R u101 Z2311 101),Z3616,Z769⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u57 Z2506 57),Z3835,(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1726,(R u57 Z2922 57),Z3950,Z1726⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1843 u44 44) u52 52),(R u121 Z3029 121),Z3975⟩,⟨Z557,(R (R Z2140 u44 44) u58 58),Z3395,Z4107⟩,⟨Z921,Z2366,Z3666,Z921⟩,⟨Z1447,Z2681,Z3882,Z1447⟩⟩,⟨⟨Z163,(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3116 57) 63),(R Z3997 u84 84)⟩,⟨Z637,Z2250,Z3501,Z4128⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u63 Z2392 63),Z3757,(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R u56 Z2765 56),Z3913,(R u63 (R u32 Z1557 32) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R u37 (R u7 Z1962 7) 37),(R (R u63 Z3232 63) u64 64),Z4053⟩,⟨(R u71 Z736 71),Z2266,Z3577,Z4151⟩,⟨(R u7 Z1149 7),Z2473,Z3792,(R u7 Z1149 7)⟩,⟨Z1659,(R u56 Z2862 56),Z3933,Z1659⟩⟩,⟨⟨(R Z465 u26 26),Z2033,Z3325,Z4086⟩,⟨(R u32 Z774 32),Z2329,Z3620,(R u32 Z774 32)⟩,⟨(R u57 Z1253 57),(R (R Z2562 u52 52) u58 58),Z3860,(R u57 Z1253 57)⟩,⟨Z1730,(R u57 Z2926 57),(R Z3954 u114 114),Z1730⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1868,Z3052,(R Z3983 u84 84)⟩,⟨(R (R Z571 u28 28) u44 44),(R Z2164 u122 122),Z3424,Z4112⟩,⟨Z932,Z2370,Z3691,Z932⟩,⟨(R (R Z1494 u89 89) u94 94),(R u37 Z2716 37),Z3886,(R (R Z1494 u89 89) u94 94)⟩⟩,⟨⟨(R u86 Z287 86),(R u37 Z1908 37),(R u57 Z3124 57),Z4038⟩,⟨(R u30 Z655 30),Z2254,Z3509,(R Z4134 u114 114)⟩,⟨(R u86 Z1051 86),(R Z2432 u127 127),Z3762,(R u86 Z1051 86)⟩,⟨Z1564,(R u86 Z2799 86),Z3919,Z1564⟩⟩,⟨⟨(R u71 Z362 71),(R u101 (R u71 Z1988 71) 101),(R (R u63 Z3236 63) u64 64),(R Z4057 u43 43)⟩,⟨(R u71 Z746 71),Z2274,Z3591,Z4159⟩,⟨(R u71 Z1174 71),Z2484,Z3826,(R u71 Z1174 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3939,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z499,(R u121 Z2093 121),Z3333,Z4090⟩,⟨(R u32 Z778 32),Z2340,Z3644,(R u32 Z778 32)⟩,⟨(R Z1362 u28 28),(R (R (R Z2567 u18 18) u52 52) u58 58),Z3864,(R Z1362 u28 28)⟩,⟨Z1749,(R u121 Z2936 121),(R Z3960 u84 84),Z1749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2261708 ok2261708)
