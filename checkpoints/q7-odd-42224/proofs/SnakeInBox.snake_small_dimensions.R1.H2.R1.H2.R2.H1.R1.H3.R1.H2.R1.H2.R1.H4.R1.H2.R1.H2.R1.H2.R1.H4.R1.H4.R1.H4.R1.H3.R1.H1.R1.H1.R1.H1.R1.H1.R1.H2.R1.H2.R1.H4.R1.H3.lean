import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 855784546461073558) (lf 1957999) (lf 12080144436)) (node (lf 12013707411) (lf 1630279) (lf 1148555359906676926) (lf 139652204838996)) (node (lf 981886983952629915) (lf 121510599237781) (lf 3195219) (lf 981886983952629915)) (node (lf 12282290339) (lf 105784551419033653416149022) (lf 3473791) (lf 12282290339))) (node (node (lf 13221601413) (lf 1482925) (lf 1657386792661942320) (lf 116560447045686)) (node (lf 99516071190675) (lf 1794243) (lf 3482023) (lf 17046683748)) (node (lf 12819095703) (lf 999917878962176150) (lf 3342687) (lf 12819095703)) (node (lf 26941055131685) (lf 1585320401457348640) (lf 1106032) (lf 26941055131685))) (node (node (lf 9731907717) (lf 17114325179) (lf 8389615707) (lf 138550948364346)) (node (lf 1237015) (lf 1712335) (lf 3309863) (lf 1237015)) (node (lf 10805780625) (lf 14967087323) (lf 3441003) (lf 10805780625)) (node (lf 62125695688749) (lf 7181492323) (lf 10201464856) (lf 62125695688749))) (node (node (lf 1302673) (lf 565315) (lf 1711436586065690716) (lf 15034081376)) (node (lf 10330320810210796666888) (lf 5704933395) (lf 3178821) (lf 10330320810210796666888)) (node (lf 55528357404707) (lf 123709890928845) (lf 3473785) (lf 55528357404707)) (node (lf 12550856883) (lf 109412288176133265261609002) (lf 139648446742556) (lf 12550856883)))) (node (node (node (lf 1597573) (lf 104465886920854) (lf 62129856897071) (lf 116560312827956)) (node (lf 15944596496403) (lf 1712325) (lf 141304291885280) (lf 14362280022)) (node (lf 10478164982626875818004) (lf 972894631594852500) (lf 3424597) (lf 10478164982626875818004)) (node (lf 11879637129) (lf 123710025162911) (lf 12080021511) (lf 11879637129))) (node (node (lf 7231862348606289805445) (lf 2072749) (lf 1007667) (lf 12214796342)) (node (lf 86321931657349) (lf 5436448837) (lf 3211529) (lf 17046683750)) (node (lf 53328528777241) (lf 123709622509781) (lf 3514795) (lf 53328528777241)) (node (lf 4228259887) (lf 123710025179297) (lf 16912539772) (lf 4228259887))) (node (node (lf 10268844169) (lf 17114325167) (lf 8523833403) (lf 15033983072)) (node (lf 118207768879251) (lf 1712209) (lf 3326257) (lf 118207768879251)) (node (lf 8264866511433774596240) (lf 1810525) (lf 3441009) (lf 8264866511433774596240)) (node (lf 1450159) (lf 59930162274341) (lf 98966515908636) (lf 1450159))) (node (node (lf 927837191354318982) (lf 1614019) (lf 208915598770268) (lf 1695846)) (node (lf 88520954929289) (lf 14698586323) (lf 3211591) (lf 88520954929289)) (node (lf 55528357404677) (lf 8265136760400524181660) (lf 3219847) (lf 55528357404677)) (node (lf 3557072917) (lf 62129722712109) (lf 13892943916) (lf 3557072917)))) (node (node (node (lf 1597603) (lf 8120606745) (lf 139654017663182) (lf 12080431156)) (node (lf 46732801122323) (lf 972891882010476680) (lf 3227907) (lf 15033221216)) (node (lf 2214846487) (lf 52232641470535) (lf 3359063) (lf 2214846487)) (node (lf 32438747504683) (lf 8265145767599913156766) (lf 1597575) (lf 32438747504683))) (node (node (lf 581639) (lf 34638576148527) (lf 1666398938913718322) (lf 13893058618)) (node (lf 117108257235077) (lf 13758931085) (lf 3293455) (lf 16912449656)) (node (lf 123705863954589) (lf 123709622509721) (lf 3457381) (lf 123705863954589)) (node (lf 7449468967) (lf 8302034753247350751392) (lf 98966247473176) (lf 7449468967))) (node (node (lf 24740957888517) (lf 140200551833775) (lf 16980599019) (lf 1597552)) (node (lf 100615985488019) (lf 12396644407632502292496) (lf 3473717) (lf 100615985488019)) (node (lf 11476967587) (lf 68725987057749) (lf 3391859) (lf 11476967587)) (node (lf 1466419) (lf 13134568224772871192612) (lf 13892812828) (lf 1466419))) (node (node (lf 5436088337) (lf 1613893) (lf 1720444884832075838) (lf 16913129596)) (node (lf 972861642219094152) (lf 1744981) (lf 3162443) (lf 972861642219094152)) (node (lf 11611185285) (lf 9298167940976408625308) (lf 3441021) (lf 11611185285)) (node (lf 1499191) (lf 62129722662957) (lf 11543543852) (lf 1499191)))) (node (node (node (lf 10000343173) (lf 1532085) (lf 62129722499121) (lf 139650057355316)) (node (lf 46732801155093) (lf 1794253) (lf 3326211) (lf 835684)) (node (lf 6375858207) (lf 1540282755446259734) (lf 3359067) (lf 6375858207)) (node (lf 1053937981860438178) (lf 53332689952801) (lf 15033491552) (lf 1053937981860438178))) (node (node (lf 1630343) (lf 69823216705567) (lf 137454121795762) (lf 12483067962)) (node (lf 7822122132367603810436) (lf 663631) (lf 3522845) (lf 7822122132367603810436)) (node (lf 10805813401) (lf 14564368537) (lf 3424615) (lf 10805813401)) (node (lf 16040452267) (lf 9445746396616225063072) (lf 13892780056) (lf 16040452267))) (node (node (lf 774704907479523460) (lf 17248542897) (lf 17114816731) (lf 16913031292)) (node (lf 7895918115861830975622) (lf 1008921229322190992) (lf 3408183) (lf 7895918115861830975622)) (node (lf 15235080355) (lf 68725718556749) (lf 3375481) (lf 15235080355)) (node (lf 3691405331) (lf 1612349146651181094) (lf 10469818396) (lf 3691405331))) (node (node (lf 14027071633) (lf 11953940561512599404548) (lf 1153061709118554334) (lf 14227914836)) (node (lf 32437539397651) (lf 1531270608053633044) (lf 3342667) (lf 32437539397651)) (node (lf 56628540137507) (lf 53332690034719) (lf 3359103) (lf 56628540137507)) (node (lf 11437260579116744491030) (lf 68726792233005) (lf 138550008840236) (lf 11437260579116744491030))))) (node (node (node (node (lf 1106053) (lf 104465887019174) (lf 62129856929895) (lf 13087703092)) (node (lf 10403111059) (lf 12027664488512300269574) (lf 17249067261) (lf 14362116182)) (node (lf 1286173) (lf 121510330671253) (lf 3277139) (lf 1286173)) (node (lf 12282355879) (lf 105785658223678075989245982) (lf 10201653272) (lf 12282355879))) (node (node (lf 11074183301) (lf 1482909) (lf 1657386792527724592) (lf 12214632502)) (node (lf 117108257235091) (lf 1925315) (lf 3514795) (lf 917606)) (node (lf 14966579351) (lf 972895731106496662) (lf 3375457) (lf 14966579351)) (node (lf 8707655931444491223180) (lf 1585320401457250336) (lf 983047) (lf 8707655931444491223180))) (node (node (lf 10268778629) (lf 12819292335) (lf 8389615675) (lf 139650460008506)) (node (lf 47830433718291) (lf 1695943) (lf 3309867) (lf 47830433718291)) (node (lf 123705863905425) (lf 16846135515) (lf 3457387) (lf 123705863905425)) (node (lf 62125695672337) (lf 15772442787) (lf 10201530392) (lf 62125695672337))) (node (node (lf 1302663) (lf 581699) (lf 208915598884972) (lf 819279)) (node (lf 88520954929301) (lf 6107619411) (lf 3195205) (lf 88520954929301)) (node (lf 55528894275619) (lf 139103322218709) (lf 3506553) (lf 55528894275619)) (node (lf 12282388643) (lf 16846282987) (lf 98967589650476) (lf 12282388643)))) (node (node (node (lf 1204359) (lf 3691421721) (lf 69826572574767) (lf 117659824472116)) (node (lf 29138736029715) (lf 1777861) (lf 3162371) (lf 138552827412566)) (node (lf 10478164982626875768844) (lf 990909030104334484) (lf 3473749) (lf 10478164982626875768844)) (node (lf 1450151) (lf 140202833862815) (lf 12080701492) (lf 1450151))) (node (node (lf 73735) (lf 2072733) (lf 811091) (lf 138550679928886)) (node (lf 99516339658901) (lf 6241787981) (lf 3162383) (lf 983152)) (node (lf 53328528777233) (lf 14564384981) (lf 3375461) (lf 53328528777233)) (node (lf 7449485359) (lf 123710025113761) (lf 17046757502) (lf 7449485359))) (node (node (lf 1187977) (lf 17114325151) (lf 8255266875) (lf 1597540)) (node (lf 100615985504407) (lf 62128917192781) (lf 3375413) (lf 100615985504407)) (node (lf 1335331) (lf 53332555817045) (lf 3457393) (lf 1335331)) (node (lf 1450157) (lf 1603340847750594628) (lf 100066027552796) (lf 1450157))) (node (node (lf 1187857) (lf 1630403) (lf 17249050845) (lf 1695856)) (node (lf 119307817394327) (lf 14295916691) (lf 3227975) (lf 119307817394327)) (node (lf 55528894275589) (lf 9298167940976811344028) (lf 3375485) (lf 55528894275589)) (node (lf 1387137825643986964) (lf 68726792478765) (lf 116559775957036) (lf 1387137825643986964)))) (node (node (node (lf 873787397950718084) (lf 11585104751532957909034) (lf 131407344681134) (lf 12080513076)) (node (lf 29139004497941) (lf 12175328519692063703106) (lf 3252619) (lf 15033303136)) (node (lf 6375596059) (lf 1540282755446358086) (lf 3408215) (lf 6375596059)) (node (lf 58827831877675) (lf 9371950412022486253726) (lf 1695879) (lf 58827831877675))) (node (node (lf 1122439) (lf 34638576148511) (lf 2056403) (lf 116560715481146)) (node (lf 117110136316053) (lf 15906611405) (lf 3326223) (lf 17046683768)) (node (lf 10805829785) (lf 14564384921) (lf 3539301) (lf 10805829785)) (node (lf 7449600047) (lf 9445746397716005191840) (lf 100065759117336) (lf 7449600047))) (node (node (lf 86321394720901) (lf 140200551833759) (lf 16980599003) (lf 983107)) (node (lf 118209782145171) (lf 12396716465226540220432) (lf 3506485) (lf 118209782145171)) (node (lf 12013838499) (lf 53332555767837) (lf 3424627) (lf 12013838499)) (node (lf 3691421747) (lf 1603340847750348836) (lf 116558702215196) (lf 3691421747))) (node (node (lf 5436219409) (lf 55531042086981) (lf 1720444884831944766) (lf 17047347326)) (node (lf 972865490711134344) (lf 46734814781461) (lf 3195211) (lf 972865490711134344)) (node (lf 12148056197) (lf 1826911) (lf 3473789) (lf 12148056197)) (node (lf 4228309043) (lf 68727060930605) (lf 11543560236) (lf 4228309043)))) (node (node (node (lf 13221568645) (lf 1532077) (lf 1657386792662171728) (lf 102266795671606)) (node (lf 29139004465157) (lf 1925325) (lf 3350935) (lf 917604)) (node (lf 10805829783) (lf 122610110881943) (lf 3211615) (lf 10805829783)) (node (lf 1053944578930204834) (lf 53332555735073) (lf 1106020) (lf 1053944578930204834))) (node (node (lf 1188959098322862084) (lf 69823216672815) (lf 3080313) (lf 12483084346)) (node (lf 7822230220957885309074) (lf 647239) (lf 3178785) (lf 7822230220957885309074)) (node (lf 123705863938201) (lf 15101272217) (lf 3457383) (lf 123705863938201)) (node (lf 16040452263) (lf 6913040483) (lf 116558433779736) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 2105521) (lf 17114816699) (lf 17047249022)) (node (lf 7896026205551489900678) (lf 1728595) (lf 3359035) (lf 7896026205551489900678)) (node (lf 8338730055520019054755) (lf 68725718556701) (lf 3408249) (lf 8338730055520019054755)) (node (lf 12282405043) (lf 1612345298024710182) (lf 10469900316) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 14295867589) (lf 1153061709118554302) (lf 14227996756)) (node (lf 50031738724379) (lf 12544200348022960848916) (lf 3178833) (lf 50031738724379)) (node (lf 56628540203047) (lf 69825498701911) (lf 3383707) (lf 56628540203047)) (node (lf 105015642841255) (lf 138554371817676) (lf 139649520484396) (lf 105015642841255))))) (node (node (node (node (lf 1204357) (lf 104465887019158) (lf 69826572574827) (lf 12080242740)) (node (lf 7748434236364146507923) (lf 12027736546106338197510) (lf 17249067233) (lf 14362132566)) (node (lf 18143888236565) (lf 990910679573217476) (lf 3375445) (lf 18143888236565)) (node (lf 819750800901554310) (lf 140202833862875) (lf 10470088732) (lf 819750800901554310))) (node (node (lf 13221666949) (lf 2072757) (lf 1007715) (lf 12214648886)) (node (lf 99516339626131) (lf 1925339) (lf 3547567) (lf 983142)) (node (lf 1318945) (lf 999917878962077846) (lf 3408225) (lf 1318945)) (node (lf 1433647) (lf 1585320401323032608) (lf 1106040) (lf 1433647))) (node (node (lf 1122437) (lf 12819292319) (lf 8523833451) (lf 14228676692)) (node (lf 47832447000599) (lf 1827023) (lf 3178801) (lf 47832447000599)) (node (lf 15100813465) (lf 14832853147) (lf 3375473) (lf 15100813465)) (node (lf 1369121227842879504) (lf 128658095751330) (lf 138548666662936) (lf 1369121227842879504))) (node (node (lf 1433735) (lf 680003) (lf 208915598884956) (lf 1695844)) (node (lf 84122774184073) (lf 102157552558725185994768402) (lf 3227973) (lf 84122774184073)) (node (lf 29140078338053) (lf 139103053717709) (lf 3539321) (lf 29140078338053)) (node (lf 12282388627) (lf 16040943787) (lf 100067101294636) (lf 12282388627)))) (node (node (node (lf 1335431) (lf 8120623157) (lf 69826438324327) (lf 123157382692916)) (node (lf 46730922074131) (lf 1613961) (lf 3187075) (lf 139652339056726)) (node (lf 14832345237) (lf 990910679573102740) (lf 3490133) (lf 14832345237)) (node (lf 1450149) (lf 140202699612375) (lf 12214919222) (lf 1450149))) (node (node (lf 188423) (lf 1135009372759752860) (lf 811059) (lf 139650191573046)) (node (lf 117108525703317) (lf 7315529805) (lf 3211535) (lf 16912449648)) (node (lf 10625473221738958618640) (lf 119311441764505) (lf 3391845) (lf 10625473221738958618640)) (node (lf 7449468971) (lf 141302345474257) (lf 85772107743256) (lf 7449468971))) (node (node (lf 1253513) (lf 105015911309487) (lf 8255135803) (lf 835651)) (node (lf 118208171548823) (lf 53331750395921) (lf 3391797) (lf 118208171548823)) (node (lf 2617548835) (lf 68725718605909) (lf 3482023) (lf 2617548835)) (node (lf 11879686289) (lf 1603340847750594596) (lf 102265050841116) (lf 11879686289))) (node (node (lf 3288473613) (lf 1728707) (lf 2089087) (lf 983119)) (node (lf 720660063086346376) (lf 14430134419) (lf 3293511) (lf 720660063086346376)) (node (lf 11611185315) (lf 9298167940976811278492) (lf 3391869) (lf 11611185315)) (node (lf 12148056213) (lf 68727060930661) (lf 117659287601196) (lf 12148056213)))) (node (node (node (lf 4630585349) (lf 11585104751532957909018) (lf 62129856946257) (lf 12080578612)) (node (lf 46731190542357) (lf 1695949) (lf 3285391) (lf 15033368672)) (node (lf 4228112407) (lf 1540282755446358038) (lf 3424599) (lf 4228112407)) (node (lf 10994736874783114616866) (lf 1843297) (lf 14228185172) (lf 10994736874783114616866))) (node (node (lf 1237127) (lf 69823216705591) (lf 2056371) (lf 117660227125306)) (node (lf 99516339626117) (lf 14832738445) (lf 3490065) (lf 139654889193596)) (node (lf 123705863954585) (lf 15101272277) (lf 3359079) (lf 123705863954585)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 102264782405656) (lf 16040468655))) (node (node (lf 95117487743109) (lf 1564849) (lf 16980598971) (lf 1597560)) (node (lf 118209782210711) (lf 15101206733) (lf 3522869) (lf 118209782210711)) (node (lf 11476983971) (lf 53332555702301) (lf 3539315) (lf 11476983971)) (node (lf 3959857203) (lf 61029808365639) (lf 117658213859356) (lf 3959857203))) (node (node (lf 82209907429036952849055752) (lf 55531042021381) (lf 1720444884026638398) (lf 117661971955796)) (node (lf 972865490711117960) (lf 1531274456545771588) (lf 3244363) (lf 972865490711117960)) (node (lf 810742502000967812) (lf 53332690034775) (lf 3506557) (lf 810742502000967812)) (node (lf 4228309031) (lf 62129722466349) (lf 11543642156) (lf 4228309031)))) (node (node (node (lf 10000375941) (lf 1532061) (lf 1657386792662171696) (lf 13087719478)) (node (lf 46732801187861) (lf 1794255) (lf 3416479) (lf 983140)) (node (lf 14966595743) (lf 122609976533143) (lf 3244383) (lf 14966595743)) (node (lf 1053944579064422562) (lf 1585320401457348688) (lf 835591) (lf 1053944579064422562))) (node (node (lf 1188963496369373188) (lf 69823216672799) (lf 2056315) (lf 12483166266)) (node (lf 7822230220957683957892) (lf 778319) (lf 3162407) (lf 7822230220957683957892)) (node (lf 10805813393) (lf 6376104027) (lf 3506535) (lf 10805813393)) (node (lf 8781505959783715651750) (lf 7181475939) (lf 10201366552) (lf 8781505959783715651750))) (node (node (lf 9961593105864873607174) (lf 2105505) (lf 9372081034554964132026) (lf 14228774996)) (node (lf 7896026205551422750854) (lf 5839167571) (lf 3440955) (lf 7896026205551422750854)) (node (lf 1351717) (lf 123709890978005) (lf 3424633) (lf 1351717)) (node (lf 12148170915) (lf 1925227) (lf 10469965852) (lf 12148170915))) (node (node (lf 10134659219) (lf 14295801989) (lf 1153061709118423230) (lf 14228062292)) (node (lf 837756402579759250) (lf 1531274456545656852) (lf 3244369) (lf 837756402579759250)) (node (lf 10846928735012479320070) (lf 53332690001951) (lf 3408255) (lf 10846928735012479320070)) (node (lf 100617327796375) (lf 138554371817644) (lf 100067638165556) (lf 100617327796375))))) (node (node (node (node (lf 1335429) (lf 100617260679318) (lf 69826572574823) (lf 13893009460)) (node (lf 1220629) (lf 963883583311200390) (lf 17249050849) (lf 14362214486)) (node (lf 15944730714125) (lf 990910679573217428) (lf 3391829) (lf 15944730714125)) (node (lf 1368229) (lf 140202833862871) (lf 11543830572) (lf 1368229))) (node (node (lf 13221798021) (lf 1417373) (lf 1007699) (lf 12214730806)) (node (lf 117110136283283) (lf 1053962173398220994) (lf 3383707) (lf 16912449638)) (node (lf 53328528793629) (lf 999917328870719638) (lf 3490145) (lf 53328528793629)) (node (lf 3288719399) (lf 123710025212065) (lf 16912449543) (lf 3288719399))) (node (node (lf 10268844169) (lf 17114325175) (lf 8523833435) (lf 14362894422)) (node (lf 100615582834835) (lf 1958095) (lf 3211569) (lf 100615582834835)) (node (lf 15100813457) (lf 9224371956933029675162) (lf 3408241) (lf 15100813457)) (node (lf 1369155862660497452) (lf 55531981545509) (lf 139648178307096) (lf 1369155862660497452))) (node (node (lf 1433759) (lf 811075) (lf 1711436586065690716) (lf 835663)) (node (lf 119307280507029) (lf 14430150867) (lf 3162439) (lf 119307280507029)) (node (lf 55528894341157) (lf 139103053717661) (lf 3187075) (lf 55528894341157)) (node (lf 1482805) (lf 62129722712165) (lf 102266124582956) (lf 1482805)))) (node (node (node (lf 1597587) (lf 8120623129) (lf 140203773485231) (lf 12080414772)) (node (lf 46731190509587) (lf 1777873) (lf 3195139) (lf 15033204832)) (node (lf 1302559) (lf 1761367) (lf 3539285) (lf 1302559)) (node (lf 96768164659336) (lf 140202699579551) (lf 12483354682) (lf 96768164659336))) (node (node (lf 319495) (lf 1564735) (lf 679987) (lf 13087752250)) (node (lf 99516071190661) (lf 14832771277) (lf 3244303) (lf 17046683760)) (node (lf 10805829789) (lf 15101272279) (lf 3424613) (lf 10805829789)) (node (lf 4228243495) (lf 9445746397716005191888) (lf 94568200896536) (lf 4228243495))) (node (node (lf 1155085) (lf 140200551866551) (lf 17114833147) (lf 1597542)) (node (lf 118209782161559) (lf 62128917192721) (lf 3424565) (lf 118209782161559)) (node (lf 11208532131) (lf 51133398294557) (lf 3359091) (lf 11208532131)) (node (lf 1450129) (lf 1603336999258325028) (lf 13087506460) (lf 1450129))) (node (node (lf 3288604689) (lf 1859779) (lf 1720444884832075870) (lf 1695864)) (node (lf 972865490711134356) (lf 14698569875) (lf 3342663) (lf 972865490711134356)) (node (lf 12148056227) (lf 9298154428528259072156) (lf 3416479) (lf 12148056227)) (node (lf 99517749035156) (lf 62129722662989) (lf 123156845821996) (lf 99517749035156)))) (node (node (node (lf 4630814725) (lf 9224227823600260169882) (lf 62129856716849) (lf 138550545711156)) (node (lf 29138736029701) (lf 1679555) (lf 3293443) (lf 138553498501216)) (node (lf 6375596055) (lf 1540278906820018198) (lf 3490135) (lf 6375596055)) (node (lf 129204361715875) (lf 53332690051153) (lf 14362402902) (lf 129204361715875))) (node (node (lf 1368199) (lf 69823216705583) (lf 1728691) (lf 123157785346106)) (node (lf 117110136283269) (lf 8707854109071898083468) (lf 3522841) (lf 117110136283269)) (node (lf 15100813471) (lf 123709622493337) (lf 3408231) (lf 15100813471)) (node (lf 11745452199) (lf 9445746397715736690848) (lf 13087473688) (lf 11745452199))) (node (node (lf 95118293082253) (lf 2105535) (lf 17114816747) (lf 16912449603)) (node (lf 6715326495144419672198) (lf 15101206673) (lf 3359031) (lf 6715326495144419672198)) (node (lf 12013854883) (lf 68725987057693) (lf 3252619) (lf 12013854883)) (node (lf 3959873587) (lf 1612349146651181126) (lf 10469802012) (lf 3959873587))) (node (node (lf 14026940553) (lf 11953868503918561476612) (lf 141304358756543) (lf 14227898452)) (node (lf 32437673631771) (lf 1531274456545771540) (lf 3260747) (lf 32437673631771)) (node (lf 1368103) (lf 69825498701915) (lf 3539325) (lf 1368103)) (node (lf 4228309015) (lf 68726792429613) (lf 11543707692) (lf 4228309015)))) (node (node (node (lf 11074117765) (lf 2072763) (lf 13577312605488510795824) (lf 13893025846)) (node (lf 86321931657363) (lf 1925327) (lf 3449251) (lf 16912449636)) (node (lf 10671579287) (lf 999917878962176198) (lf 3318163) (lf 10671579287)) (node (lf 1417261) (lf 12986944728738600452128) (lf 1106022) (lf 1417261))) (node (node (lf 84122371432581) (lf 12819325111) (lf 8523849851) (lf 12483231802)) (node (lf 7822230220957885309060) (lf 909391) (lf 3227943) (lf 7822230220957885309060)) (node (lf 15100813469) (lf 104576584825608357357961242) (lf 3359083) (lf 15100813469)) (node (lf 1450033) (lf 6778806307) (lf 10201382936) (lf 1450033))) (node (node (lf 1187975) (lf 140750240481440) (lf 2072701) (lf 14362992726)) (node (lf 1253401) (lf 6107603027) (lf 3350935) (lf 1253401)) (node (lf 29140078338083) (lf 139103053766869) (lf 3449251) (lf 29140078338083)) (node (lf 12148170899) (lf 7449960491) (lf 138548935098396) (lf 12148170899))) (node (node (lf 10403094675) (lf 954875284410613892) (lf 1153061708313116862) (lf 138552693194836)) (node (lf 981871590655615122) (lf 121510599237829) (lf 3293521) (lf 981871590655615122)) (node (lf 11745419427) (lf 69825498701855) (lf 3441023) (lf 11745419427)) (node (lf 105015642742935) (lf 138554371571884) (lf 102266661453876) (lf 105015642742935))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x104e1638412830b00dc0c24411858e10421e2c26f07890e4e162839287230b141c8428784d60a1a0ccc1b903311576113821b0ab91db620387368abb1db41ad809d0a0f10ec2ae855b0abe15bc2b885070eff1d54232476d8b9a110c2ed876b8e92175a26dc4db08751b8e12386d5890a097a2c3c45b0901123e247800089b7101c2ae86e308e112760238728885b15ec26d436f885a0f32069c0d304090dae067849c80af15ec36a401d8eda015c10885af0eda007402b876b08be079c11681e10eda007402b836b06de17a42c381cf0e390dbe2f48587039e1dc21b5c76b08be0bc41b5834906de12143bd85fa86df1dac178845f03ce0dbc3bf878104bd1dae1a4821d0bce0dc4389436f842216ba02bc01d044e072c02b434381aa08121a0c343068211f202bc05708da086c1b7405780ae1dac22f82f106d6153c242825f074e1e2e1f1847d03061dce21a82028ed708fc123836e8deb08442c1405788be0bc41b5877f00ae097c10d848506df0dc43c8405783ce0bc422f877f0dea0dbc02b87708deb002c01a8003006602f4076405788be0bc41b581e700ad1af60b8818e897718c43b5415986e211820abc15902ae10e2159c04701d906de35e8466825b017409684ab0ace12ea00ec76d0f1e16cc3c5845f05e20cec3bf81e70ee6072c02680f50dea01f411386c1017a001c0b8801d031e06140db81a305660fea3c9c2c505820eda3c8c3490e261e24321436f852a0a741b7405786761dfc16b804900f6015c02a86f501ea01f405e478f8eda1e2c22f82f1044e0daa3c6c37b0ed116ce10682110b6509fe134827e8f1708342f245358af614d23c4c43f08c91e1e06483208f0b033c190478385ba0bda38ec2050406032c38e4781847e08b23bfc139028a0daa3bec02301791dee21f877986e211923bbc04d01e51dd602680f48ee700d401986f48ee3091412180688e07073c38143e388fe11f416383e30825094e128825300d11dbe023807a8d830a6c360476d869215b4383c3f707e61a6a00dc01b031d15b623483718e0e15b21b5c37105320daa3b5c58f00d106661f281988ed310fc239448b8ace122c00044e58aae13923b3c4d70ad51d9622184f986ae1192149c4f905251d8e0c182028ec30d4416e84430a1b14343ab475f83b607ba3aec1ef086e0c223adc3ed08d11d6629883cc8eaf0d4417b4755884e0bda3a9c2dd0ea30bdc286c50d0a5215d4232474f88ce1c3e39982f68d77118c3738422898b0714262805c8a631c3c29844b787da118a252c4a5096d171e22785c70d6512b6256805c8b8f113c2e382250c31171e22784510a9f08442e344f787760f5a228c44f078e1a0419c8450878f08941e344f5887613c635d8742894713d414943c7889e0f1c3594323819e0c8a1cfc373073d0f1e2278619078e128c34644cd81a6081a253c0cf0409128e22786730b5610d410682110c5a171c067870b040a09140348141008e127619980f2878f113c1e3809d0456178222ac16703d6114e38384cc878f113c350844f08aa190c0ea82dd078e0be428684a309a607ac0b382290bf503a6074818e878f113c22a864303aa0b7421d843d0ab2156c253849d0a9e133421881eb078e1a82228c44f0cb619cc2298451086613c224ac18104050676149849509ed05560db815503391d361e6842508c514462bd85108e9705040e7825e8e930fb43a3c43b0d7a118a36cc6d909b51b1e058830889e31b1c13d8304891b123427882928e8b101c1bd84748e870eec1e64741859e108a39fc43f08c51cf60ea81eb0d9e118a39dc2dd06291ce60bb86a50e6f0eec1ec47358892084a399c5710a13157c284472983961ca2398c42908c91cbe203841a89e713cc149472d8dea1662395c1d503d51ca60b6818e8e4f0dec2394725849e0812229c45108a60a9a391c5790ad51c86124824b00d11c7e11f82048e3b060c034471b8a92127e24f855d08751c6622d82168e2f10fc1fb84628e2b0d6c389c44308c91c4621384648e1f15342b943cf87760f3a250c4a10a611c36123847a8e17060c12182088e130eec1e7852d8a5a1c1e24e87058ab610ea250c1eb0942134225cc4a50971151e283856f0a8d1aee35d852c8e07072403447018a8e1bfe2b7852c8dfb0ba41834085814e021237dc339014603c2322c64500251be619c867c8def165432e8068810b0bac042452f8abe14ba317c62f0b1e004a37ac33b028a03ca379c48707711bc619986888ddf102420186ed80ba0a4c256856909e5149e29485268dd70e842b6856f0a491ba617383228dcf1b2c2a346e58af2151229cc55f0a7115e62bd85788dc7157c2bf46e18abe157229ac53507b11b7e1ec84d70ab1145618a857f0abe145226ac4a509a91b76173831e8db710c4232854f0db315ec2b546d781460bac18346d58a9e10c2369c2dd06b60bda259c4ef0937017424d84b28da30d5c1d046cf899e15c2366c4a30a191b2e2b7856c89af15ec29a44938af6135a028c10b0212014407c80f700020174247856909591246000849309211b262a685308d8f0d7c1b282a68d8b15bc28346c380020a4c248855709e91b06152836e899f127c26744998002126c24c46bf8886118a35ec56d0d7715bc2ad44c58956159c26246b983c60812151c2a3002505ee0bd840907b11ade16583550749) (q (ReplayFast.packedGroup 6 0x1fbe17587ed086e07ba3f6c16f02e609b229ec15d0fd5145e01a8037040d09460c1825104050c5e1f683bb07b614dc29e86cb0a2e118c21383168fd70fb43ce87de892b078c24a470f81061c3a399c04b0ee107a61a881e908d21ccc3ab47e5880e1f923f4c2350b410da615283688fcb0fb43cf451585ba0dec3f2840702ee1452298c3ed0a621f7a3f3c42903d51f962038737017e14e4060857f040a08bc3a247e3860e0c1405382688fc30b7404a835b07ee1d3a3efc3ed0e850f4632884ad06fe11ca179c4610ae214bc1e882f30db51f761f6843f0fb91f163e285048e63079439847dd8fba1182398c7710e6201a23eec4070ad6135c39b40bf86f6101c39b853d0a72145c2bf80bf06291f6e1f68477880e11dc39b473181a20812258c6cb0e29105e2c8841709611c3e08f80d886df0dbc0f5442f83d610bc38787308fb3134c26786cd0ae21dfa3ebc1e304d51bae1f9855689f30d5c37544cd887e13e2177c1e5099901fe177807f068d1f563aa846085f30be43e9c42b07951d660e781c90ee201a4374c0cb0411186e06386fa8b1f033c19686e8840301340c740818c7e10ec2ad86ff0102190411485e70c7a059c1f887430c750206040863706ae18f41f684690ae21b8421d863e810318fc10682110c3616d41008641028a0cec040858e8dc71d6438b458f8dc6190c21f863f0e9218f2100c63f042216d4106861b0206079c19d8487028a18c42c7808104be1dc402380f501e607fc03e818f004602f41b182d707710206318858f039e07243b8806901961f3435c80ef0086062431780810401122e24587d189c200ea3e7c3f10bcd1f3606580f2835703d408d80f0834f06ac0d383d8827b058c248412f827a04bc03447cb87da1cfa298c5310e7d1c4636586c506a21c443ab461d8c3a11c23e4c57d0dfe0f2a3e3c08909211f162bc879a86eb0df41ba86ec8f870fcc234440b88161014376450d85ba0d4428646eb8dd611923e0c1290da11efe36584688ecf0d2418244778ece1cfa192c0cf06460c9421b8477040913de20384f68ebb02cc3ae47bd85221eee13883ca88630d4423443c98862015c26a85050ad607ac17d83c908cd1ee603e80d68a2b080c103822f0182145423a47b781ea1ed603e80dc8f6311143d8464987ce19223d9c0c101e5164e203859508ea11142c947b1888e1bb23d7c44708dd1b1e13e86c68b230b3c2c840bf884e1e6a05dc0bb000a02fa3d6c32b06111eae30d84430c551ea610b821d01fd140628085708e3f078438f47a7850613ac25144b389660a0a3d2c11b01ad1e8e0f181e504d1138e01d84e309511e8611185cc8f3f1cfc373c6e708391e76364857308c51e6e1bd846e8f33118c373841a8f2f0f2c21582f48ddf077c0ee854a8847108c20e82cf05961bba3cac23304620e0a08bc2e105f10446088811707411e4611a84708f1f1014238478183be150a39ec40307ad1c660ed82470405196e12382048cb319c40088009001e15422b3c65d0acd195633580110012003c0094651847a08ec256434f82560e9219fc2b9057e1082137c26d04de10e219ec2df01f60d3c19e833e84ef0cf413b464f89061aba325c4830c310cf616f833d05ed0996132826700ad013e08582fd009e09c4014464987de128a323c40708dd13fe16884ff098119161f383bd07990d2e16f834b05ed1876372841c8acf00242b3460380fa03622e7c701083916de04a835305ed168622487268b3711242ca41b5836a104a2ccc5270749165620384708b0b00242c2457b801215ea2c9c37706fe1bb205ac2e105ed029605a80a50a95164616586ec8003000426181948b0b0044007862e8acf00442b3457b8022003c2a5456f83c2093c38c4569808201ea185c4370615159e00785548abf09a4185455788861cf2009c5a10025154e2cc85528aa316a42a8454d8b0615322a5c5a50a95150e2c685428a83162c2a045558b2a191229fc5970a7d14ee2cf853a8a531614294451f8b36147a26fc5ab09bd0a9e2c982a684d700e4135428785860a1a142c2bb05090a0e15d8282850b098c142428384c60a0a153c591054d004600882a680130024153400f801e0a9a009c6510025154e32480128aa31964009454d8b6e004a2a5c6550025150e30e80128a83180c009453f8c8e004a29dc64f002514a62e780128a3f192c00944df8cb6004a150c2a1002509ae135801284db09b40094297852e004a134c269002509be13780128993137c264405d8a3e0172000c51f000113fe28f84fe89db147c27644bf8aae12fa275c55709d512ae2b484aa89e715a4279448f8ad2123a271c56909c5125e2b38496897b159c25e44e78ace139a280c55f0a0112d62b784b480eb14a403a45178a52145a257c54d095d14662a6854a8a07153429d44b18af612c219fc57b067d10c62aa84308a03154c21844b58aa210c21f0c54107c112c629f83e0895f150c1f0433f8a320cfa172c50305c912ae28082e480eb12d403a405d8962017224bc4ab00b90e0e257805c8003125c000417d805e05f2172c26505c90b4e15c82d284f3098413c4381857a0e0a13bc2bd070100ee1308276805700ac01d403d805600f2142c03105090a0e018828285a30ae41684587849e161a16cc2c105b1036601a80d881bb00d406e40d7806a035a06dc03501b5) (ReplayFast.packedGroup 6 0x35403447a9815e02842a847a78b2a0eec3e4426782ee1db2130c26104ce0f2a3cfc019031d18c624a863085f71f4c17d47938892136a330c0ef01ea032c330478782de1542137c26f0bb91e0605285dc8ee305bc0b9854c8a430b8402b447787da05dc23b42fd84e60bf224cc4990a41111e223837708e51d6605080af09bd045e0df82008123024408b44d1880e13422a1c17102da150a399c4070eb10e8e0ae8742816b024405a406f80de0e8a20cc1db009a1ccc05980f103de106401a816f0fda09a4184475989ae15e41ec84250c8d1cce05080c701e11c9639983148c3f1c9421d41958162152a0a5c14b03290e8e03983a2864710dc30f83228e731abc3fc85fa8e4b149c2b1455f899a174a18cc1150bbd00c6136855e805b00b401883188cc300cc33042c386a60b0a390c55908751c0e05687028e3b0284057854a84df10fc1374715813e02a42a84703813e02a42aa46e782de05cc2a546cf8d9e11f236ec21d0c7d1b3e1c780688ce7010c07a4671808e03ca337c141026601a2335c0cf0e3d012602480f48cd303bc07a80cd0cc10d0e054809f0a95094e03482530685199628b8253093d00fe01f80f48cc30124034465f8dce118a32ec023031d18c62a280d30a95187e0f287d68c0f003c00880090a7517a60f087248ba309f4186454583c61512102c2050e05173e10287588a47081429145b9840a1ff2097c205025d00261028008801f08140074011840a00422c2c2050ee1094e1028252895f0814390449f840a1c72034c20500d111961828025060d0f9e1af83650af50d3e1f386ec85570e8415583a285830784103420588ca08143374285880a12ba102c205050a19cc12382c0858b0b3c1a742858cd6081411785590af20a1430f823f0c62166c33442c385ba027417b4205840a0b0630f8285850a19c410682c2840b19ac14286710e7219cc33484070ab215e426b82c102ee0f642128647040a16e4142867104220b0e1128606840b0a1433887390ce6081432f837b0cc2121c2c2420585860b14067880104090b06334855b0dfe080c0ed86070cca0a14338866b0ff208a42f4428588ca0a142ad86cb0cd6173c142821d0c610a162ad86cb0582198424f86730ba21d9414245cf8886118c1f982270bd115fe221874885830b0432e849f0ce612142bf85b9066e1b722bfc49f0ce61b3c2bf861e8583127c3398285058215c43708465887619ba160c4430e2a1744232849f0ce60b04162834906a2198424285ce8b0b0cec36e442387da108a24fc49f0cc915fe107866e893f19ac33782c7887e1d2214fc4430fd50a76203879e852b127c2bf4285853e0a7414a8585058a0b1c142824109011d4e1f984628e7b0dec39d4739858a0b1c22784808e67109c3234731818e081a367c2c5058e1b3a36ec1450f251b3e123847e8d7b14b41e645cf827e0ed2268c3f10b9e1fe2226c44d0e85133e26884cf0d9215c43a645918132170a22ec69d0d560fb4358408d811a02d2226c4070b9d108e1a8815887fb0d441fe43ff83ba1e020d9c473036611ba1fec3f702ce110c39586cf08cd0bb6176878684df0d6c3a9426384de0a8c150845c829b098c0a6428588b6115c22c8584822b0d4421f84650ad615e43cd851105ba0dec18985710a120bd42ba85270e4e06cc39d8115057e00b41d0839d00e20e0c27582850552125c27d840705a50ae61fe829b07fd085e15c8216867f0cfc211440b857e102a1bac2b90b210af615e8374867b113419e414d857a0532291c00b0e61122e130848a839b073429145858c6216122bdc66f0af50a1e01c82868c0b0b7c170849909de0a4c141873c8b33113402b4419815e05cc0f741ab8356037220bc2c90b310c761ab84688637018402380dd01e5085e20c8416823f085c08f87a883e30c7418d8290834f1fdc0d3821103e21a722a2c1e50a9512ce0b385f6872f08fc1cb41f1842207c4259452380961af2259c6a5080e12cc29587f90bee148c11382290bba1f0435844b389ae15e439c846f08ea1124117863f072f078410141f18cda168c1bd837f0d1218141cb81f10bee1a9420387f90e0214ac29782cf09ae152427b880509650e5e0bb86a5080e1cdc29b84d70dfe1b2c2a287f9083617dc1cb846904521ac2302c3ed07e213b635884c1845217da0f8c1cb0cde169417781f10a96123602286bc83e312543998728834f1fdc00bc0171006183a0a6c37b06ee1e9a00bc6150c1e201c2c486010c0a005c30486110876158428c841b059e0b2c20e855b0dfe15642bc84d70a2207c41dd873707ae1d0c0d38177029a164c0be822f09820824276805d01820a0c1bf873a802f10ec2b085190ab61bfc2ac857905e21804302841b05961b742378425088a111c1e683cb091a005c3e846dd87320e5c36e4807880e184236ec43b0ab2158c26b852707420dcc1bd860b06561b7414084f70c2120161f881c10839200e1f683f10ff71fec30b45398a7215fc2cd4801886e07f4193470187e21fe4380872e8fff1bfc3ef47fd8ee20d0c034424d83c2060c12682028ff708a42f147f982ce0fc43a147f78fee082c10886288fef185410785fc8feb1c8c2cd47f3840e048410147f1887e11ba29ec53d0ebd0f86201819307c11d3e16e835b012a1d3a1b4c29b06d112861f8816709421d0a3cec4430f39))) (q (ReplayFast.packedGroup 6 0x34001800b028a04e42a987a50a5100c62d4800d0016000c07785550062163401c8037006a01dc2c18207041210dc191822f048e0c9c19885ab06e6154c3b48723035101de03380770b1503be033858b0b1a00e4006858f016e01de10885a480cf163400183ff0a2d00c62c6806500c6017c01b8035058212ea00ec6a500ee00c40338691003a121c0998813028a2024308859f041a189411580ef040a095406581b30fa503be12f8585008e03cc03e81ff0cba02f203bc0ef0d4900c60338691003a04cc4098145101218442cf83630de61b5c40b86a5041a03d4312803100ee0c0200ec6a50d46007433c86a71026202430882b1034a083431280ef010e028c058853b0682060440988090c22167c11f85850c76011c24e818f0be6057437543419026007433c80b1014611ba077c0670d22204c0a288090c22083431281330b3e03bc07a80c7008e010c29d83018b0a1252158c0670d22204c0a2813300c2007433c859f056218942c287d30196010c07786b9014614ea00ec6a70d4a0c0431d86a3003a086c2f9401d80ce1a44409814502662024308801d068206941af86a907e60d3c39f435f890a0e2c1d94341901218442ae85f307e60d041a7c5710a120d3c10e85d8869f204c4048611013a083436984410c490d06033869110260514231873f101a1b5435443018d4a2024308855d0be61a8c22183710ea506ce0c48208834b167c102413380ce1a4419d8812816b110c3a940679012184440888090c22019c40a862480cf1a9403386a70d4602d41a48699024f0fb42b640678b3e0d2c02680b5072a049c3548451048e120c181847b068208ac1c880670266032c3e6841301da0c041b441278d4a167c1a586850d4602d41a4864d0b3a0dec1a780c1034a19e41b3836506be176430383dd087615642b185110af2149c18a839d0742109c171812703660dd20d2c8090c221cec28986c5058606921a7c59f0d4a0d2c342804d016a0d24385866f01da03cc04383010cf21e0c362870486970134067836b0e1619ba181c44f048e120c23e42ff85fe0c0c07a41a986a21c4a05ac6a51012184421d855b0d961bfc05a85d90d3206a411385f302ce06aa0d4c1a90d4d0cce21d855b0d960d443ad41a9816a069611585d8827b0d441f687d4816b1a6435188090c22115432286a707a619e41a9809d0876156c36286ff016a1e0c1a582f705f61a1416d81a90d520f1c40786990c8a1a9c24188090c2210ec2b185270ab61bfc199871106661a6435188090c22199c326859f0b3a0494093812b027a069402486ce827b0e0c09e86ec83532024308809d06a61a8c21d855b0d8a0bdc16d87830d0a1bfc17d834b0eaa158428c85590af2199c326859d042216fc1998785024e04ac1cd840b07321084238841b03520d3a3c2c8090c2210ec2b185270e230e841b9820d0f0a18921e9c8090c22203c19c86a30876156c37f84550d321914353830d04e22024308880b07a6059c388480b87e21c4611485f28c8b1a8c1f6847586ae15b2075c66f01d61c2a237c4950a75115640b84550d4a10ec237880a827b04f4322446f8cf2021c388855a8737102c23784750eaa0e6c210480b84521a9a335c353101511562f988170cf21a9435180871012184422a863b043e1a9c1a883f308d2084410685710b7e1894284866b0f061a1222ac6a5010e202430881d508aa1a62220c66b0d090d36220834c902f1a944048611102e18ec0ea88190b7e028c058853b041a18940c088090c22021c34c843b0aca13540f581670be6013439448199012084430848179012184440b8811902216fa40bc0b1014614ec40b862503020e5a40bc8090c22205610686a48d9f12bc36742b190120ac2409c5bf10121844408c2110d49203e10885be865b0b9c1968306810b077c042480d888610fc31d82410d51202e09383a09013202440582250d4d202e35283711015028606380a1009a1c2c33780ec9017110c11085f308c60fdc34c4809843218ea3a6c4430e991b6610a86d908c50ac61068610850b11240c9828480430084158827e900f075422480568f870d5c3e147a58f1a15f436584cc81c7038c03e87a48fdb1fdc2d883058b66170a153c2a700220024007826904da0c12392c5110af21c923c8c4490f211f9e22180568a03140423344fd89ca13f23bfc6c50d961dfa239c239042a044c23947b188061fb211bc52d0ff106b611b8213035a11c2267c3ed0fd6133c3f3444d87e2113223ac46f08ea06a43d8474d86ae1de2069c1db01a506ae1fb874c81e306ac07840318066010c01847bf8ef2110c21d85e70c72156c1fb87be9007046c06c4801879e18e23fec0b3066e03d2085c45b021615ba3a8c1e501a5068e0b881a28a9b059c3f5413d82d604f215ec27305790f96127820283730f940dc841285bf0b7c17b41a380aa068a1fcc35302110fae2b7870f0bd1066604a850c8217066423d40b78016000c2a6406d80da042a053c0b7014e152a149c3f907d60a4a1a6c34d05be1d42371c1670dc51fb61e083d68faf11943f146e387ee1b8a0cac0a303291f4e09a87cc8ba302c42e847d1804e09a23c3c0b1002500fe058803e8c0b05cc3c343ef8d16033c2e242fb84e60fbc17d444b85ba18121f0c3e908960f82363c3390d8d0ace0a082b287ff076c1ff47c9806a) (q (ReplayFast.packedGroup 6 0xe543558229081500e60ed81e103c614dc04381d1087615642b2855b09ae13543628039003a0e54114822b092e1574309876d0c1d157600e81eb08821db40b385f4888311042eb403983b600740f081e30a6e10ec2ad86cb010e07940e880390a7608a424b83390cf6182420586768a7719fc058855080731c0c01c80b10abe1a0201cc0390c5d14de043844f0906000c19c85130876156c36286cb0a3a18cc38185d30eca19fa28ec087090a1c5434586170586177a289c6f90c7e1a243b086b089f7062c13644978d5e186435084a10bf51106001833b05861a0a205c01d080e07840e88737077614dc37f87f90bce17ac22484b505ba000c2f644058c1e1a7c31c85f10e0e155a1f7c6150c7e1ac422e855687ab10ec2ac857908e2110422487ce8017002c1f683cd0a5e1bfc2b8855b0f96144a005c6b10d6a0fbc33f86170c8210ec22482dd03aa002a1cec69f0c7217c438386be86eb147c0d280b702ea137c3e582290cb1050e0c780e9008e0d2a09ac143026a0192175c2eb01dd0d560a182d7069d0b4e16b83b8855b0cec1d9423b85d609f407741f781461e1a0f9c145036f0cec3ba412d828a01c60598552805b08341aa853b046a0dd41aa820f0a7607dc0f9856d047608f411a851d0c3e0d5c21f837b00e20e741ea85110af2099401683150fe2125c17184fb025a0b4c21d82ad036d0f562b587888743083c2e2437584321e821aac56d0c2e10fc30787490c250aae0e482a080e301c41d0412d880a102c1ba82ab073a0d5409643138af214441bd842b062610941ea879a8a7708342bf843f087615642bc853b0aba185a2bfc2950e4d15b6112855d841a10ec2ac85790fd2087c2ff4553809a0ce407a453b8fd21e34112851d84321902038c0710739146e10686190a2f089435a82190d66190c28b86ae840f01dc3b182068a2f110c3a486a0882b0b2420a87bc8a2710ec35945078d8a1bfc3cb44558152027c26f41b5836a115402f40d1848a03441044389826e0e241a744fd87660abc1a744f38e5e1b942cd44e38cfa138c10c863289c719ec33b82250afe19fa1fdc299054a0fea196c137028e0192084c0f901120422015c4e3005503c619686d701e10aee15d864885270aec14944c585761b0a096c2bb0259112e15d844a89770aec26243d185760f42258c2bb0b2512be15d8794895b0aec32844a385761bb20cec2bb0339126e15d849a893f0aec256405d8576017224bc2bb092d127615d84a287070aec1c1405185760142244c5910cf90e6621a8398890f08442d6438187020aec28e851b09d613cc14187b0890b0d44283447386a21efa237c32f009a0514079825f019a017a235c2d7028e0d3a231c1db02de060424a87f300ee017c025818e88ab0e2c23f4079876601e41d7445188861b620d6c4490359093e22484728217093c085432382820c8a1dbc3390ba10e561ca848882930e540a4436d872a0db216cc39505b10e461ca8390869f0edc1a743b187620d3a1dac3b5069d0ece1d9834e875f0ebc1a743b987720d3a0a1c143069d051e0a3834e826304c41a74135826a0d3a09bc137069d0d761ae834e828b05141a743a987520d3a194c329069d0cc6198834e865f0cbc1a7433b86760d3a1d6c3ad069d0eae1d5834e85af0b5c1a743a7874e0d3a1c4c389069d0e2e1c5834e870b0e141a74387870e0d3a1b0c361069d0b5616a834e827704ec1a74337866e0d3a1b1c363069d113e242834e827f04fc1a74369890e0d3a19ac335069d0aee00e82bb0cd90afe02f825e85770aec1dd866285770aec26b872085770aec15f83d6869f1a541a7868e81d30a840c180e90e150d3e3498369069e0fb421d855b0d961afc10d863685a3079439841dd83ba05bc0f742a9855200ec27e82d08883109435e442188861d1a1b4c5ef069e1a3c1fb844106d21084306444186e21a52213c1d70fcd01260a0804888430d3c2318443043218da1ffc35b0ad90f761dd86e287a707841f2434f8d2e0d3c112860c869f0d3c1b4401b8582006a1e3c46b04bd0e6e023839980ee019a1b5c43705420504121806686d31a542f786930d1e0d9611b801c86bf0a84079434f84521a5a1a5c07704bd096612c86e900bd0d0638382250d590c8e0e7876e8573067c15c430184221aaa001c003069503ae00180ea8143000c05042c180061f42158c0030fad0a8e00187ee84a7000c12942a1800619ba14bc0030cd1098e001826284db000c2e7426980061f8a103c0030b7104be001812e840b000c3d141b3800609a20d2c003054104ce00182a281df000c13640b780060a5a03bc0030b0901a600184ae80cf000c24f4065800601a2031c20d0c25017e0018204806f083c2e04033841a189a018c20d0d55003610885c08007000c2d2400b80ae1562001c031006e017c032806300061bdc03380310066003403b81450ff9000e0068003001610ec10c82250446156c31785a9096214a2033c031001a000c0058553041a162c21d855b0d96019a03bc20f016d019e00680030016086411282230c5e16a401cc7650a5100de106858a806b0d6c3bc403180ce00c42c68035006e0824019800d000608a412a8175031d00c62d480670b1600c42c68037006a082411782470b5616942cb8033006a1bd401c80ed0e5a0034001800b022a1e9438185288073) (ReplayFast.packedGroup 6 0x6f42008411054a047c38486a10d0618e422482950f3503a6014833908320074012815d0aa6021c056805b064601dc01f8395043e03a421d413d8bda18d408ac1d5094103a62b2855b09aa1bfc1e788010e56183a072c145013e1f3417f80ad07720ec402d844f07260c8c152807700ca10440de40cf8cf619dc014802502ba007421d855b0dfe1d0c3ef83f10cfe08a42f54027850e05cc013802302e2033c19c83b7013e012414882af05b1033e33d86770c1208dc2f540a1848e1e2c12f83910289027e0a2833701e9019e229872a80731c2c1af4029805204e401c80ad0aa500e6014802500ce1b9c30a869d003a0eec00186890cfa0b7401c834302da17dc35587f90a56027c123823f0d66201c31f409f805219f401c8495068500e60148139003a0094033869d07761b9c30a815d036e087431f81d5007208ac11386b10bee0d4422183f705e500e6014804d043a04e407a81b7000608ac2894029804a019c37386150d3a00741dd80030d1201340ae85dd013e18fc01c867d05ba027439584cb09a6201c36686b30586091c0144039804a019c373861503aa1a7400e82f10072021c205816d0bee128435540398672154c12d804906d6090c3638038813f019c012809f0a9602840118339049a096a050c02500ce027c2a581710bee08fc2ee869d0dce18540018689003a19f405082c30a161b243fc86aa817f1c2c15080ec81430134014c145067600a204fc1e1004a1a740ae801d029e0f9410f86ab0d6614c4358406780061a24026802502ba028430d80c70c2a19f438582a1015203b4043809f0bba0b0c28784d50e56157201cc54500cd00a6012815d003a00fc1b4844f0d561ac435985310d39009605f80cf01d203cc01c86f1000600a400e8039017e03940bb80250d0e0454117818b04bd00a601c802900061a3201cc0bf019e00e40544115880e136c21d84250dbd03a607280bf004a011c0c4834a8153013419d80f28073007406780e5030202fc0148039009a03cc07683390d5e19ec16e81150d5a02a4112821f0bb6184c31e84a70585033e0728183004a033a072c02504da050a067c0cb03fe1d2c03240a984561c5201cc0bf0052009400e80a90286097c0bb818100ee07fc02380390566033c07940a9817e00a400e805f04aa032c35c820902ee06243e680ed0152033e19c843b0ab2156c36280cf0eb2115434084970c31033e1bd8732815302fc02f80cb004a095410481890f9a00a400e86b3080e02a205fc2ab01d100fe01f825e8153013407586f904be017c06581150d7203b4358871d0686087c30a85dd0c7e0b0c22487c48073007401486b3009a009401c8141039e1d2c0c781ff01e61a7428a86f88053009401c8665048e1d2a012c039005209640c181810542096c04380bf004a1a24054844f09061c7420586b10c2a0b741a8850d0fb210a40f5845d03d102a601286b3005209640c0818304b600e415080bf004a1a2404380a906d2102c1a1826f0d6102a601482590302060c12d8039054202fc0128689003a0dec05482250c2a102c1a186ab0bba0b0c282804d0f661c92054c0250d6200a412c81810306096c01c82a1017e00943448115081500fe3e6805e804b00e4014825903060a8405f828704b60604012803f01521a3205fc0cf0ce2081a054c0870cb6113c2418325018e1a2c29f8485016219d201fc02904b2060c12d82a1004a1ddc07280cb00ca031c00e830f030205dc05f844f090610ec2ad86cb01520bc401f80ad03ee14ec28f831d0a5102a621d855b0d961b1404380a90a3e004c2a8813d0aa902a605780a90a3a14da05fc30f050e0af426f402584b2060c14580cb00ca00a412d80e5018e030417a818102ee007405f80b1004902fe1878287036604cc0d280b70522195416b80bf0a3d009601482590306096c14580e501960a8403280c7003a0bd4187828708da06040bb8313004a1552189c0c1010e10ec2ac855b0a221b1439d873d0f060dcc1a482d707610a2e014825903060a8401c828a85eb11b401482590306096c150818102ee007402680f30f9a031c0678065050e14fc15ec0b1004b0094148843905ad0a2e1cd80f284b70a843304259807209641cd818e80a71c942ac4029809a00a412c818e8053096c37c86f105ba00742d1865306760134075803902ee060c0c083130182031c06580e70a960194355806b0d3a0a2c05f80290d66014c02a84830bba17dc35883530f8615ac2b8851109ae142418a873705ea100c20482bc8627060416e801d0cb603b4359871d068618542ee82c30a0a0c4c403855d8e3e18fa27dc6870d1a166c31a44a788920754282831300ad096e00e80eb0072096c12b84a7009a0ce419d828f031e05dc0c084390cca196c241876f018e039c21d855b0d96157429b84fb0d0e1a0c199868a8abb08741138053073a155400983330aa113ee21d855b0d961b1429b81ef09f514de33d86770ba619fc18ec3ed063913ee27d85df0bb60ccc2eb44fb86a60b0c309860f0eb6185a21cc395044a08ac21d85590ab61b1421c864b0d1a1a0424bc2c30bc110e626b84390d0e1db4341443986f61ccc33d85db0586184a0fdc43909020ba41c84039809a13ec0c780e902ee07f40fd825f01e600e4076440b832a19f201cc1e303c2076c29b833b00721acc30a869d032a)))) (q (q (ReplayFast.packedGroup 6 0x97c1c6812f01fe1774085803880cf0cb412f405d8052007400c8177004e1ac41148177004e1ac435586150b8617dc115821f0bba00e631f809300cd009e35586b30fb61a7200dc61502ee170c00d86b10d56009c35980a10132168c329834d0072177411385f70dba0fcc21f8099012e045405a82390aae15ac2b8857302ca057c2bc85090c8e01741ac8077093a13142728279012101de1e0828480bb1e0c046849904ed00e61ad87dd0d39009e00d86b10b86185404c81830072113c1a887d9004e0574217402780361ac42e181830c2a026401c844f004e087431f82270bee0ff434e40278c2a170c04c83510efe149412382f10306177405d81290f820dcc00580270c7e078438f845b0ade161c041811f054a104a013c35108861c4c28685770ae21a2425c8509004e18c201cc24707c6097c1b98125025e0cb42ee83510efe14943684027808a013a00dc01b043e18fa00dc5c30c2a026402e4019804a007401485c30032185400d84890072080c11f863f004e017634e86ab0c2a04542604027847e01dc03582470096063c22e815d004d00e600c801b0c2a00a42448025003a15140f0863f008a1a740c786ab02e204542fb401b8032009400e80290b860174358808b041202dc10181e503c6151405c80d5003600e41e3836702920d8a05cc54503ca082440183c704fa00e205bc5c301160824030804b031e080c21b81e503c6151406c82c100461eb2045c6b101161852050c6b3034e1aaa045c23f0c7e08ac11485dd0bee024c3558067822a1a7202ec0190c2a009400e8067014208bc03b8247047e022c02e814704ae0b5c19a83b880bb17dc02e8357014b089c2ee405d8bee0734035805c81170d2411f863f0e2615ac2bc808b0d55017631f81d50d6610fc2a2845f0b461c4c2b5842d0af2093c10985a1035a11c41ef868900ba0bbc261814b04c5028603385f7040612342a240978fea02d2033c0670d39022e11782470b361aca033c61502ce0f7435983d30c7e0a7c355401980321a740ae801d0e321acc3558531044a1ac200cc1db004a00a40c7846303de00fc05280190172034403e870b00960192012c18b003a009402f8245039617dc35581bf0412048c18186b3044a1854268869c804b017c12281cb0bee06fc0c582090fe6048c012405388861532012c1e10c7e10d435586b107e6110c14e86b3004a120201fc0a70ebd00e62a2830b00461e7a013c69d0c2a18fc0ea86b30b46194c35880270e7e0fbc1df856b012e022c2168579092206b41278382804f1a74358845d0f3a0f32012c4010cbd007e07d80f70945002e0dc84810b0e115c0aa4003809a000c067805300be00a40138025003e00e406080c7001600fc03380870046069429f843b05ba15642ad85110d8a1cf43ab84df0aa2120c0504067803e012407a8139024a096c0128039018e00fc1608029004e002c14380cf00a6017c14882c905b20a6414d80b702e2019c05084830876158c29383a506a60d442ef40678486104421d81bd0ac6066c29383a5043e0d4c065403f8016007c14380cf00a6017c01382f1004a001c0a88153007e096c024824304a206f4208829b04fe0b64148403f804a05bc0b68029004e002c00f8039018e0304178801d02ba1df424a821d045e091c296814f00ce10ec0c485590d0e144439e400b804a007c0a280f50072031c01382f1017e05bc3be821d02da021c0ae801d007e0da400584050c1604f4343403f828a03d401f8077021a0b4a005c029004e0b74012814501ea00e406382f102de1df410e816d010e00740ae80df06d2113c21d84050ab2156c1dd86ff00ce002c30988070c7902fe012801f028a03d40118039018e0a1c067805300be00a416081330522004c16b807704be113c0f6837106e9007e06780bf05a2007a05fc02502de05b4014801d067612541178247047e053c296843b0ab215e427d80670b421d1431e40678e72186200fc0eb019e014c02f8029004e0074012815d01ca039c0118171017e030400f80770676097c21d85590ab6144436286ff0d9603bc0a1822b00ce110439e87f90bd9050e1cb8473073a1fe42fc40678906087c11585e1013a019a077c5f50d0e1a6c0d5873d0c9e1ab200fc28f003d039e07281e701d6033c0148027004a10ec2ac857901de039c0db801302ea147c19982290aa103be00e8209045e091c11f84df0c5e166c00940e58052007401280e500520074012815d02e605c4309860f0bc603a621d83f109e103960ae80130a8210ec112855b0a3e1ffc302401f803e15a2033c0670c85033e0c380248197175418c85e080a709143744027803a00a4012818d030e000c1438027019e0ce430d80e505220b2401c80c101d2032c07781430a7e004c26f837b00a610ea0a1c049010e00a420c802502ba00740b68495045e08fc2968143029e06cc1f881890bf506ce014802502ba184c033863c8313101c1ea414f8d421a6c3c9863882871d0c350869b09e618e2077c07705b2125405b40e980060a1c19c82910c36051416b82d500ee00fc1d684950266069415340cb848e082424a80cb0266069405b80ef01420a9c1848483015a0db2072c61b0672000c0128187031a09c41608205051209ec0a8816d01ca03a4123849481d300a430d8003003a00940ae80e902820a841cc80770e16) (q (ReplayFast.packedGroup 6 0x4c04540c78a36145c30c86b30a9e000c31640b9827e022a05bc3f7084102ce19c875c815f0f341e5816902c2122a046c0af0ce5022e2ed808d0b92086404585cc811b02342ee409f89360a4a048c0cb0b89023e108800a81070b8404782f680d309d404840638d961bfc1dd83ed0f76075c22184b508ce0b6c3b340198a86006202dc729003101660cf805a806f072c00c4035833e0162019c19f045900c60b680188027089c00c400d8d56004c2e0800d0066184a013c43f02b1003610c800c8027003435582110432184a006c6ab0026184c013800d0c4d009e3558063002718f407385db0026031c35540138026189c04180130c4e009c35786ab0062184c11282210d5a006405c869a801b000c0064031800603aa009c0350d5600c43098069006a00c4309801303de05740ee82a3044a1ab411080190e0e1a6c31e8443066a0ac41a484670ae214bc06740138d5600d4018861303ba077c00980370086027a034c0b3006d00d600e863d00d21abc224867b016e00d430940698d5618f407385db00d202dc30980c7844a1d3435640b78d560834077406980d21aac077822500c501a607786ab00c6039c356863d0886113c07781d70d5601a410785c1028a02dc02f81b507161b04156406984420064227867b00d203fc063868681ff039c2ed835b05ba1a6c1a083bb0a0103be35580e70bb619ec31380030b82020c1088613012a03bc11286ad090a009e227802681df1aac31e80030b82084430986af089200d611286ab01ce00d42ed40838d56000c2e081db0105009e1238251004e0f8a01ac0350d59039e07382230c25039e07380eb86021702073c0030c4e088c01886128067000c01940e58a721db206ac3c302fe065c0ad400182c605ac00040d3888a1e3a03ec0f300fa03d2068c221003101761dd84070ab2158426b85790a3213dc0bd80770506017427784eb09920aec20d841d059e0712067c7430039032e11285b10b7a170c2e0822906ca0062033c0670875031e197838708d500260088009001e09aa05fc3f3083902ee1e083e081730dc438b40b7828a113c12f40a583ae08d439a40a186a21182013c38b004d026610d8018812f123c256408b81161772049c229003102461dd82730895022e04585df08861daa046c211041a16b400185ca8117022c2e5820d0119022e045808d844a1722045c003090d020e108861280ef0ddc3d74073835e05f2037c1c30551019e2b2855b09aa1bfc1b7406183861d0202ec407050613bc275805d0e5e107403982cb093608f4258405d87d20fd40a687af0939015e0f387f7060901561f8841a807f002c31440198bea00642f182250bf217c41f685f70876156c10c86cb007d013e1738329060d01063d884c4803300642f2820d0bed00a620e8029083500fe35f85e68073076429040198072156c36580190bc608942fc82190bce110c2fa84b70be100e621d85f6805301cc25d402780be019a012c3d707b606c40be401b856208ec18640198bee084400185ae80170064005801b02ee007411280270d61002e00d80190302060c012801d0052170c123803f00160c3c06986310dce0104123822500ce11b4027400b807e002c030801b004a00640c1824700ce0e4410c82a502aa00e4355403f8036091c11286b1004a00640c1806703b6060401485c304a6148c34486e7043200fc111863f0cfa177422181988017018400d801d048e089401280190306019c23681810052170c355800b00720c3c069863100961b9c027c6b1007e19f4355804f0352014e10c863e809f0d44329856b0aee15c42ba84d709721424293804f010e1e0416f81290f820fe435b81130701013e2b885090aee12e411185dd012a04a402740398036007411286b103b6196c014860307d618fc221853d0d39006e014801d004a006402e8183048e185400d867d0b8600e402a806700ae0c0c358800b0d121aac0bb869d00de11741dd837d00a61c3c2b780830c7d019e227806680af0184123818103060e44152841300ae07f403b408388861afc3f5857502ce149c2fb87c1014901de22c82a5078a07ea02bc45903060a94209870d09061ac4355865b0bd2151431f815508861a741fd87eb034612ca02ac0190302060c02e85230a960194087801d0052170c012801b0cfa00e41438247008a09f402a829100ae0f8c037844e80af048c1c5865b05b210dc157846480ab00a400e802500320174355869d0c2a0eec08785c3003619f401c8689048e05dc2d18653066a01bc1b9811d0246097c32d85e90906074431f86b108ba110c35f87eb0ad615cc2ba816709ae015c28c85270e6e0b8c02a406f80520074012801900ba1aac34e86150776170c00d867d00721a2412381770b46194c181800b0d62117402980c10e1e0c5c2b7863f03aa110c35f87eb0ad615cc2ba816709ae015c28c85270e6e0b8c1888055867e102403784ba80a7091c32d85e9086a18fc24086bf080214d42b5403983060b9c01c80650f920e3c19583208073091c31880390452089c10d80550d62177431f844300a61e2c12f8373070e049427c4053889e09743b2812906ae15a420b85748073018435586150302060c2fb80390906113c3588077043a18fc029869c80ef17dc35886150bba1f0c2b8852f0ff21a7201cc5f7048e1d4435586150f16) (ReplayFast.packedGroup 6 0x2bc01d80150112138407084e7097a083c004402580d216da00fc3f708e9006e09f8154802305dc0fc4009804a030c141400782220df439d400580120894002800701b21fda003c0090b8e00440038004802305340b280d70085001e11287f6800b00240a680cb00060514002833706c600441d940058012032c0a681450b8e001400d825e800b002406581450006056c11281490286095400f810b06620bb407780bd000e0614002401f80120524065814500060372008c0a9036e053c08587b480130534004813b01b20192004c0b500121ac43158011003e0e84358814d028a097c0df805f001a053c23783f102a21a2c200816d00e20cec0db867f07660d3c043834905921e0c2a3841e803f002435880d102d9004600486b10c56053401180110216046c1d0401180461ac40a4862b028e083c06e80908013002406c8043006e00d40064009801a0024008814d016a007c0198035028a1d2422187ab041e16d201ac0110012053412f81bf00be053c0a884010e3602fa019c03701a200ca00fc14d0432007c019c25f028a1fb200fc11f029a006e02f814f02a90026006801f003602d41fb80350046051c0a18149027604f4008814d00660114004832907fe138a022c0b5028e0114080834505ae0ed2025c0810bfd006e01a8023028e052409d814d016a00341f6801b01a2002419887ec801301e427e834f06920b2423485730a32106c2008009018d006e0a380d10035007e01a80230292050c09d814d003e05643f6833101de04340454035804605240a1813b027a004405a814d0216044c01a8101009e0034022c033008a1d2410787aa808b0fdc0a3805f07fe138c02280db010a1dc419a82d700960162022c1470089013e085802301a2051c0a4813b0035011619b80ce806b008c0a4810b0276007e0ac8147003703743f64011829a02d4008801b02a2007c01a804f0d120114068821907ee18fc22187e10cfa0cd40068063026e0cb40a5806b01d615ea035c13306ba0ba4071807f01fa0d1a031c14d02a2100412f83b3069e06fc1a482c908ce15cc28c841e809f00d400f80df003602d4008800b029a055421a8433087a04cc097857b00c603441fb804f0cfa0d6c2338571065e0b54297832107121ee400e83a303dd013e1948361009d018e00f804580161fda01ac01f001600d200fc01b016a004401f814d0b86051412f803707ee11bc344801f008a086431f806300e219f2031c44305ba0d6c233856b084e0eec00e4045829a0334019401f828a06dc19d810d0765006e05a801100160534117813d004618fc221801b003e1a2401a87f701a21f8433e833508d5007e035863f001600fc2d18653029a00d43fb80d1003e19f4194846a803f0fdc0eb8443012a0d6c04f84670a1215ac216821303260bf400f403582b21fda00dc0230022053408d85c28023053c02f801101b2010a008c0ed01be053c02f8113021602d40a680db00c6097c05c832d028e0e9c1d483ab0d121fdc068821907ee18fc08084430e9e19f404286e7057200440bf80a7003500460c78045051a00d43778119056e0354008406381da037c0a7810b01b6017c08980b5045e04f4011863f088603d4344803f0fee03140eb815902021f8433e80850dce0cd4025801d001a063c031817709b207e202cc3b900f6063c1b08185000e016207ac0ed01a21fda076c14f01da053409d80d9057d03b60a7814d01da0afc0a285c281db053c0858023028e03742e140eb86c203ea027c10b0206013c1d940dd809a0cec3db80a8815b02b42a940ab81d602ac0db40d9827605340018137065a060c38582030ee607940b2810b01b102d634e80ff016a089434f40cd823e055205ac69d043218e4068843b0ab61b2c05a869a80cb097c02f81c9029e0544209812f02a901560a28003067602a406e812307620ecc164814d003a101c02a869e80430cc40a2804d0152033402f820102fe019416b832300b2008415a81f10761014611884af0f8e014206bc14f00bd010e09d814d04bd003e10885c4801310cc099812f001e0024085831f064e0cc40a881210276035a011c14902860192002c0050086063c01180f501da0cc406e416d8c56083430b41658276055207fc0ff0c1d04c6112861482070b9c194810b064100a6203856b0ae6135c2bc851902f6191c014859481170ecc03c808b00c900ce0818032817b040c05e40598206016201ac10300690406081810081fb040c07e408b8262022a086c10d011504e609c808a82bf0874045415b8456022a0acc223011502ae055808a818f11e4063415588fa031a0a9c47b018d054623f80c6829f0e2c063414d889e031a0a5c40f018d052612580c682870924063413f871e031a09ec241018d04ee12380c6826b120c063413388b2031a097c457018d047e22d80c6805710ac225400182ce000200ac015005504761f4828482370cec1aa411985d609a2047c1e7011d044e1c280c6821f110c0ea826482170e1c06340ff81fe0834001862281ff079c04785bc81f70ebc16a82a70acd038e1ae86fc809f046c071804f01b503be09a8331052d023e04787f6803f084c10a8191003d027e22184dd0ae2084c10a8467032203ec07b809e81d704ec04540e783420dfc10b40cf808e01f418d4029823200a2056c0ad0115031e06386b28027))) (q (q (ReplayFast.packedGroup 6 0x135c00e82670401007e004801f000f005c003401b801200560498014800f0024003801a803f002c00f40298ef60012010c0210012006e00d80d10c2d00860108011000e00240018025812618aa010c20d0021007e02b80d10c29006e00480928023004433e801d007e168c00680b50776001421f800907da00a405040138012004a008c4ed001300240088017816a003416380048013005c004801d005602d41dd8005001a101c00883f1087615642ad856109ea135c37f851902c21db41e5841d083620140be8273038613fa00bc009002e004400d80210cfe04b400f40218036002400b800d0022007c178814501560cec026808d036e01f404387a90c0a0084345843b0ab6158436285190f060d2402a4009802e004400680b5004a006c315801d000600240ac40258022006c1d080170cae169c00e8219004a19040ae802c8037089400bc01700360074015c005002202d4006843b0ac214642ad86ff07e2101c1dd84f5083a00ac20d401f841e024200dc01f0c2e18040068011016a0fc400d85fd043e000c2ff809102b610ec04a85590ab6158426b85790d8a1bfc018833d05f209cc24e84bf003a00340028011016a0fc427a859b0eda0584039401b803e185c300821f0bfe006c00e401f802e00441088091000602d4006801107e216cc0b38145036e021c0334017803e0034002802f002e17f2018c00d000a02d41de811c805f02d40068365002100b6002800d080e02d41f88449046a039430e8177022d00960068005016a0fc422687430382070c295852f09ae15e42a4876d0e5e07d416584b0803f0014008802d001a02d41f8843b0ab61bfc130801f0b12017400e401f841a004200dc0b5001a001411a80e5005e006a008c02505e2007c008801d000a10fc00680b5096e15c429783f1080e0eec3f587e50f3200ae1e5816900dd009600f867d0b46194c01f801d000a10fc00680b5096e15ac2bc83bb0fd61f942ca803902c205a40e18096802300fc00f8005087e003405a84b70b46194c008801c803f1ac4112800b0d62003405a8615003e087c31f801d022a1fb404381f2803f194c2d1803f0c2a0074002800d016a1c0426887f9059e0b2c0e0852b09ae15e43b681f50961006e05a800d0776075c002844907e2166c07287a70afa16040bc84b50a0601a2008c0050ae614642b8852f0ad615e426b800d087e02d41f8840707761f7c323817b083a106c03b80e6800f08440484005800e034400d8005003e0d5c0088615016a049c3094011811e0042011c0a301621502008c01b000a02d400f83570022049c0064011803e18542e18025001a001c0158007000a006c05a81d5002219f40ea86f904ba013401f85a308860d5c1f684690ae214bc2bb84b90ad6135c249855301e6021c0ca80c100b600740bb83bb07b60f640fc817b0502105411986bb097604ac03640118036001c0028357016a0fb423485750a4e15c4297856b09ae124c01f867d006e013437c8011024a05041508023003a0eec3ef815d031e05dc0dd83db07b205441408415073d004601b8553002200c40ca4025800e0094015c0990c7d009600d8005016a00341f684310ae214bc284856b021e135c04e855702c605ac0ea844306ae0bec00e85a3077600ac1e4401184be08bc0118047031e0044079401f800e004a00dc00701a2006c30b801f0b8a0844358401f802a1ac200dc00701250056001816c801f000c3104007803a006c05a8015000e0014006800f003e00262d385c50cae0022007c159001d006e00a800f000e001405a800d00a605642e1812907e20eec32985a30d6200fc3e183570886075c2b585770ae61fac26b84b90a3205840b4817b02120184028848f08a203dc24f4015844a003e0038005016a006c012800f0c2e007c05b815f0bfd003e00781670029009600d80b5000e00140ad80250b1218042d880090019009610880ca8037001c00587ec802b0fdc27a4007816a0eec0028003002a00341f880250036089400380e902ba10ec00f855b0cfe1bfc3dd80b280230304008400787e20eec1a9843b09ea007c2ac855b0ac605840b485a70cae18ac28884d70d8a141c293817b010609cc162848f09d2127c335800706f20a0c020401b816a00140068025046e005400d801f0c2d006e00180b5000a003401282370bfa0fc400a804d077604d42e3821f0096075c0198609067200d40ae801b050e10ec2ad85610dfe14641e5827105220b2420d84010076008c0a9403b80060504067401b8b8e013417386c7003608040ab854101921bea00dc5c7026a073c02f8023003500d605a800d01d20092019c2370c0216241f883bb06a610ec27a85590ab61b840b0816909ae1b1428380bb00d2020c13985990989009605a800d07e2001400a8003077618a432985a3004a185409886b10f8615ac2b884d70a5e1d0c1e5815d02c209c4059867d00d2109c0294025800618a400a804d02ce1fe40e985330a5e13542b881eb0f86021c04e86b10cfa1be409a85c70aa6012407882a100460f9c0a58152802b04e4006815b002a02b40ac82370c2e0ccc304401582b604e400686b1002a056430a401587e2059c3fc852f099e15c404384310aa619f2004c3bb07e204a421d84f50ab215942ad85630ac205840b484d7094a1b1437f85270a320f2c35b8061004a) (ReplayFast.packedGroup 3 0x7c00c800f0cf9007e007800909da003c00480d10c2a168c329803f0026027400a863f001a001411a81d3016a0fb43e584510ad615dc216857909aa02940d680d3000100560048098801f004c00a8019003e1824108820d001e16ea00fc01909c6005600480d1002a00341ad801e802b0054004809104221fea00ac015003700240684015802a00a400d401f800a02d41f68026802b00241ad801480031cac07c80008033003400f804d0012001405a8145036e0064276802b032900660a281b7066a013403e812d0012001405a801b0032008c015c01d08ee016a00cc005087e02d40018009006e12dc106856b0032)) (q (ReplayFast.packedGroup 2 0x15d40e98357087e00741dd86db0b4600340048015010208d40d680a50b421e442ca8215088e103407c84ab05ca000425484c707a2067404d8105020e00f40e382cd00e9000e0088003000d00460088009041a005c01240118012034400b87fa801b003c1788021000a10fc178800f016a0044211800c801f) (ReplayFast.packedGroup 1 0x80030ca5000600080030015000600186290012024c001801b0c2a004c35880b5001e0014266857709aa082c2b58579085a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h64 h84 h92 h94 h96 h100 h116 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u116 (R u100 (R u84 Z2683 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2689 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2692 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2693 84) 100) 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1388 u92 92),Z2806,Z4020⟩,⟨(R u65 Z421 65),Z1765,(R Z3263 u123 123),Z4139⟩,⟨(R Z649 u69 69),Z2156,Z3699,(R Z649 u69 69)⟩,⟨(R u84 Z945 84),Z2404,Z3884,(R u84 Z945 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u96 (R u94 Z1537 94) 96),(R (R Z2884 u52 52) u64 64),Z4041⟩,⟨Z469,(R u101 Z1898 101),Z3335,(R Z4157 u114 114)⟩,⟨(R u71 Z748 71),(R Z2219 u123 123),Z3757,(R u71 Z748 71)⟩,⟨Z1077,(R (R Z2458 u44 44) u64 64),(R Z3932 u120 120),Z1077⟩⟩,⟨⟨(R u84 Z179 84),(R u96 Z1583 96),(R u57 Z3111 57),Z4063⟩,⟨Z493,(R u101 (R u71 Z1988 71) 101),Z3505,Z493⟩,⟨(R u96 Z801 96),(R u101 Z2304 101),Z3805,(R u96 Z801 96)⟩,⟨Z1186,(R u57 Z2499 57),(R Z3956 u120 120),Z1186⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1666 1) 37),(R (R Z3179 u58 58) u64 64),Z4119⟩,⟨(R Z568 u44 44),(R u57 Z2074 57),Z3632,(R Z568 u44 44)⟩,⟨Z871,Z2366,Z3862,Z871⟩,⟨(R u121 Z1274 121),Z2722,Z3979,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1392 u92 92) u123 123),Z2813,Z4025⟩,⟨Z441,(R u116 (R u100 Z1856 100) 116),(R (R Z3311 u120 120) u124 124),(R Z4144 u124 124)⟩,⟨(R Z675 u30 30),(R Z2167 u122 122),Z3710,(R Z675 u30 30)⟩,⟨(R u84 Z1002 84),Z2415,Z3903,(R u84 Z1002 84)⟩⟩,⟨⟨Z87,(R u96 (R u94 Z1541 94) 96),(R u57 Z2925 57),(R Z4047 u124 124)⟩,⟨Z477,(R u37 Z1906 37),Z3352,(R Z4161 u115 115)⟩,⟨Z771,Z2250,Z3763,Z771⟩,⟨(R u7 Z1137 7),Z2468,Z3936,(R u7 Z1137 7)⟩⟩,⟨⟨(R u100 Z185 100),(R u96 Z1588 96),(R u57 Z3118 57),Z4090⟩,⟨Z523,Z2011,Z3551,Z523⟩,⟨Z806,Z2329,Z3828,Z806⟩,⟨(R u96 (R u84 Z1213 84) 96),Z2560,Z3962,(R u96 (R u84 Z1213 84) 96)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1692 65) 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4123 u115 115)⟩,⟨Z577,(R u121 Z2096 121),Z3644,Z577⟩,⟨Z883,Z2377,Z3868,Z883⟩,⟨(R u28 Z1302 28),Z2757,Z4007,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1410 28),(R (R Z2853 u115 115) u120 120),(R Z4029 u115 115)⟩,⟨Z450,(R u100 Z1866 100),Z3321,(R Z4148 u115 115)⟩,⟨(R u7 Z710 7),Z2181,Z3716,(R u7 Z710 7)⟩,⟨Z1025,Z2430,Z3914,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1564,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4055⟩,⟨Z481,(R u101 Z1938 101),Z3388,(R Z4165 u124 124)⟩,⟨Z788,Z2256,Z3780,Z788⟩,⟨(R u7 Z1148 7),Z2483,Z3942,(R u7 Z1148 7)⟩⟩,⟨⟨Z264,Z1597,(R u121 Z3136 121),(R Z4096 u120 120)⟩,⟨Z531,(R Z2033 u36 36),Z3568,Z531⟩,⟨(R u65 Z843 65),Z2341,Z3835,(R u65 Z843 65)⟩,⟨Z1235,(R Z2566 u58 58),Z3970,Z1235⟩⟩,⟨⟨(R u7 Z343 7),Z1712,(R (R Z3233 u59 59) u64 64),Z4129⟩,⟨(R Z596 u92 92),Z2117,Z3661,(R Z596 u92 92)⟩,⟨(R u84 Z902 84),Z2381,Z3876,(R u84 Z902 84)⟩,⟨Z1341,Z2766,(R Z4011 u114 114),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u96 (R u94 Z1527 94) 96),Z2875,Z4033⟩,⟨Z456,(R u101 Z1891 101),Z3327,(R (R Z4153 u114 114) u115 115)⟩,⟨(R u7 Z725 7),(R (R Z2195 u44 44) u59 59),Z3733,(R u7 Z725 7)⟩,⟨(R Z1072 u69 69),Z2444,Z3926,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1569,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4059 u114 114)⟩,⟨Z488,(R u37 (R u7 Z1962 7) 37),Z3458,Z488⟩,⟨(R u96 Z796 96),(R u100 Z2264 100),Z3787,(R u96 Z796 96)⟩,⟨(R u71 Z1171 71),Z2487,Z3950,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z294 u69 69),(R u96 Z1641 96),(R u121 Z3143 121),Z4100⟩,⟨Z541,(R Z2061 u120 120),Z3574,Z541⟩,⟨(R u65 Z853 65),Z2346,Z3858,(R u65 Z853 65)⟩,⟨(R u57 Z1251 57),(R (R Z2616 u52 52) u59 59),(R Z3975 u115 115),(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1735 u36 36),(R Z3258 u123 123),(R Z4135 u115 115)⟩,⟨Z605,(R (R Z2141 u44 44) u58 58),Z3670,Z605⟩,⟨Z932,Z2386,Z3880,Z932⟩,⟨(R Z1367 u59 59),Z2773,Z4015,(R Z1367 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1389 u92 92) u123 123),Z2807,Z4021⟩,⟨(R u65 Z424 65),(R Z1787 u36 36),(R u96 Z3294 96),(R Z4141 u114 114)⟩,⟨Z652,Z2161,Z3703,Z652⟩,⟨(R u84 Z948 84),Z2408,Z3896,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u94 Z1538 94) 96),(R (R Z2885 u52 52) u64 64),(R Z4044 u114 114)⟩,⟨Z470,(R u101 Z1899 101),Z3337,(R (R Z4158 u115 115) u120 120)⟩,⟨(R u71 Z749 71),(R Z2220 u123 123),Z3758,(R u71 Z749 71)⟩,⟨Z1125,(R (R Z2460 u44 44) u64 64),(R Z3933 u124 124),Z1125⟩⟩,⟨⟨(R u84 Z181 84),(R u96 Z1584 96),(R u57 Z3112 57),Z4064⟩,⟨Z497,(R u101 (R u71 Z1997 71) 101),Z3524,Z497⟩,⟨Z802,(R u101 Z2310 101),Z3806,Z802⟩,⟨Z1198,(R u121 Z2532 121),(R Z3957 u124 124),Z1198⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u1 Z1672 1) 37),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4120 u114 114)⟩,⟨Z573,(R u57 Z2076 57),Z3633,Z573⟩,⟨Z873,Z2367,Z3863,Z873⟩,⟨(R u121 Z1276 121),(R u101 Z2740 101),Z3999,(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u28 Z1397 28),Z2815,Z4026⟩,⟨Z443,(R u116 (R u100 Z1858 100) 116),Z3317,Z4145⟩,⟨(R Z678 u30 30),(R Z2168 u122 122),Z3712,(R Z678 u30 30)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2418,Z3904,(R u116 (R u84 Z1003 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u96 (R u94 Z1542 94) 96),(R u57 Z2926 57),Z4048⟩,⟨Z478,(R u37 Z1907 37),Z3382,(R (R Z4162 u120 120) u124 124)⟩,⟨Z773,(R u100 Z2251 100),Z3775,Z773⟩,⟨(R u7 Z1139 7),Z2470,Z3938,(R u7 Z1139 7)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u96 Z1589 96),(R u57 Z3123 57),(R Z4092 u114 114)⟩,⟨Z525,Z2025,Z3563,Z525⟩,⟨Z811,Z2330,Z3829,Z811⟩,⟨(R u96 (R u84 Z1219 84) 96),(R (R Z2562 u52 52) u58 58),Z3963,(R u96 (R u84 Z1219 84) 96)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1698 65) 101),(R u94 Z3200 94),(R Z4125 u120 120)⟩,⟨Z579,(R u121 Z2100 121),Z3645,Z579⟩,⟨Z884,Z2378,Z3873,Z884⟩,⟨(R (R Z1313 u30 30) u58 58),Z2762,Z4008,(R (R Z1313 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1469 u30 30),(R (R Z2855 u115 115) u120 120),(R Z4030 u120 120)⟩,⟨Z452,(R u37 (R Z1888 u5 5) 37),Z3322,(R Z4149 u120 120)⟩,⟨(R u7 Z720 7),(R (R Z2191 u44 44) u59 59),Z3718,(R u7 Z720 7)⟩,⟨Z1032,Z2434,Z3920,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1565,(R u121 Z2940 121),Z4056⟩,⟨Z482,(R u101 Z1939 101),Z3390,(R Z4166 u124 124)⟩,⟨(R u96 Z790 96),(R u100 Z2258 100),Z3783,(R u96 Z790 96)⟩,⟨(R u7 Z1149 7),Z2484,Z3943,(R u7 Z1149 7)⟩⟩,⟨⟨Z284,Z1598,(R u121 Z3137 121),(R Z4097 u124 124)⟩,⟨Z535,(R Z2034 u36 36),Z3569,Z535⟩,⟨(R u65 Z845 65),Z2342,Z3837,(R u65 Z845 65)⟩,⟨(R u57 Z1239 57),(R (R Z2567 u52 52) u58 58),Z3971,(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z344 7),Z1729,(R (R Z3234 u59 59) u64 64),Z4131⟩,⟨(R Z597 u92 92),Z2126,Z3663,(R Z597 u92 92)⟩,⟨(R u84 Z904 84),Z2382,Z3877,(R u84 Z904 84)⟩,⟨(R u28 Z1342 28),Z2768,(R Z4012 u115 115),(R u28 Z1342 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u96 (R u94 Z1528 94) 96),(R (R Z2880 u52 52) u64 64),Z4034⟩,⟨Z457,(R u101 Z1892 101),Z3328,(R (R Z4154 u114 114) u120 120)⟩,⟨(R u71 Z736 71),Z2203,Z3752,(R u71 Z736 71)⟩,⟨(R Z1074 u69 69),Z2450,(R Z3928 u114 114),(R Z1074 u69 69)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1571,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4060 u115 115)⟩,⟨Z489,(R u37 (R u7 Z1971 7) 37),Z3469,Z489⟩,⟨Z797,(R u100 Z2267 100),Z3789,Z797⟩,⟨(R u71 Z1174 71),(R u57 Z2490 57),Z3951,(R u71 Z1174 71)⟩⟩,⟨⟨(R Z298 u69 69),(R u96 (R u94 Z1647 94) 96),(R u121 Z3144 121),Z4102⟩,⟨Z544,Z2064,Z3589,Z544⟩,⟨Z859,Z2348,Z3859,Z859⟩,⟨(R u121 Z1265 121),(R (R Z2618 u52 52) u59 59),(R Z3976 u120 120),(R u121 Z1265 121)⟩⟩,⟨⟨Z386,(R u100 Z1749 100),(R Z3259 u123 123),(R Z4136 u120 120)⟩,⟨Z609,(R Z2142 u58 58),Z3689,Z609⟩,⟨Z935,Z2388,Z3881,Z935⟩,⟨Z1378,(R (R Z2800 u114 114) u120 120),Z4016,Z1378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1390 u92 92) u123 123),Z2808,Z4023⟩,⟨Z436,(R Z1788 u36 36),(R u96 Z3300 96),(R Z4142 u115 115)⟩,⟨Z653,(R Z2164 u122 122),Z3707,Z653⟩,⟨(R Z969 u115 115),Z2411,Z3898,(R Z969 u115 115)⟩⟩,⟨⟨(R u65 Z70 65),(R u96 (R u94 Z1539 94) 96),(R u57 Z2923 57),(R Z4045 u115 115)⟩,⟨Z472,(R u101 Z1901 101),Z3339,(R (R Z4159 u115 115) u124 124)⟩,⟨Z758,(R Z2221 u123 123),Z3759,Z758⟩,⟨Z1129,(R (R Z2461 u44 44) u64 64),(R Z3934 u124 124),Z1129⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u96 Z1585 96),(R u57 Z3116 57),Z4086⟩,⟨Z503,(R u101 (R u71 Z1999 71) 101),Z3545,Z503⟩,⟨(R u96 Z803 96),(R u101 Z2311 101),Z3826,(R u96 Z803 96)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z2537 u114 114) u115 115),Z3958,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 (R u1 Z1677 1) 37),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4121 u114 114)⟩,⟨Z574,Z2086,Z3635,Z574⟩,⟨Z881,Z2372,Z3864,Z881⟩,⟨(R u121 Z1277 121),(R u101 Z2742 101),Z4000,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u28 Z1398 28),Z2817,Z4027⟩,⟨Z444,(R u116 (R u100 Z1860 100) 116),Z3318,Z4146⟩,⟨(R u94 Z697 94),(R Z2169 u122 122),Z3713,(R u94 Z697 94)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2420,Z3906,(R u116 (R u84 Z1009 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 Z1551 94),(R u57 Z2927 57),Z4049⟩,⟨Z479,(R u37 Z1908 37),Z3384,(R Z4163 u120 120)⟩,⟨(R Z779 u32 32),Z2253,Z3776,(R Z779 u32 32)⟩,⟨(R u7 Z1145 7),Z2475,Z3939,(R u7 Z1145 7)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1590,(R u57 Z3124 57),(R Z4093 u115 115)⟩,⟨Z526,Z2026,Z3564,Z526⟩,⟨(R u1 Z814 1),Z2335,Z3830,(R u1 Z814 1)⟩,⟨(R u84 Z1220 84),(R (R Z2563 u52 52) u58 58),Z3964,(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 Z337 7),(R u101 (R u65 Z1703 65) 101),Z3211,(R Z4126 u124 124)⟩,⟨(R Z593 u92 92),(R u121 Z2106 121),Z3649,(R Z593 u92 92)⟩,⟨(R u84 Z891 84),Z2379,Z3874,(R u84 Z891 84)⟩,⟨(R u94 Z1331 94),Z2764,Z4009,(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1470 u30 30),Z2862,(R Z4031 u124 124)⟩,⟨Z453,(R u101 Z1889 101),Z3324,(R Z4150 u124 124)⟩,⟨(R u7 Z722 7),(R (R Z2193 u44 44) u59 59),Z3719,(R u7 Z722 7)⟩,⟨(R Z1046 u5 5),Z2435,Z3922,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1566,(R u121 Z2941 121),Z4057⟩,⟨Z483,(R u101 Z1940 101),Z3397,Z4167⟩,⟨Z791,(R u100 Z2260 100),Z3784,Z791⟩,⟨(R u71 Z1165 71),Z2485,Z3944,(R u71 Z1165 71)⟩⟩,⟨⟨Z285,(R u96 (R u94 Z1634 94) 96),(R u121 Z3138 121),(R Z4098 u124 124)⟩,⟨Z538,(R u100 Z2048 100),Z3570,Z538⟩,⟨(R u65 Z849 65),Z2344,Z3841,(R u65 Z849 65)⟩,⟨(R u57 Z1242 57),Z2606,Z3972,(R u57 Z1242 57)⟩⟩,⟨⟨Z360,Z1732,(R (R Z3236 u59 59) u64 64),Z4132⟩,⟨(R Z598 u92 92),(R (R Z2138 u44 44) u58 58),Z3665,(R Z598 u92 92)⟩,⟨(R Z915 u114 114),Z2383,Z3878,(R Z915 u114 114)⟩,⟨(R u28 Z1346 28),Z2769,(R Z4013 u120 120),(R u28 Z1346 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u96 (R u94 Z1529 94) 96),(R (R Z2881 u52 52) u64 64),Z4037⟩,⟨Z459,(R u101 Z1895 101),Z3331,(R (R Z4155 u114 114) u124 124)⟩,⟨(R u71 Z740 71),Z2214,Z3753,(R u71 Z740 71)⟩,⟨(R Z1075 u69 69),(R (R Z2456 u44 44) u64 64),(R Z3929 u115 115),(R Z1075 u69 69)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1572,Z3105,(R Z4061 u120 120)⟩,⟨Z491,(R u37 (R u7 Z1973 7) 37),Z3498,Z491⟩,⟨(R u96 Z798 96),(R u37 Z2278 37),Z3791,(R u96 Z798 96)⟩,⟨Z1177,(R u57 Z2493 57),(R Z3954 u114 114),Z1177⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u96 (R u94 Z1648 94) 96),Z3155,Z4115⟩,⟨Z545,(R u57 Z2067 57),Z3593,Z545⟩,⟨Z864,Z2356,Z3860,Z864⟩,⟨(R u121 Z1270 121),Z2700,(R Z3977 u124 124),(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z415 65),(R u100 Z1753 100),(R Z3260 u123 123),(R Z4137 u124 124)⟩,⟨(R Z646 u69 69),(R (R Z2143 u44 44) u58 58),Z3691,(R Z646 u69 69)⟩,⟨(R Z938 u20 20),Z2389,Z3882,(R Z938 u20 20)⟩,⟨Z1381,(R (R Z2801 u114 114) u120 120),Z4017,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1391 u92 92) u123 123),Z2811,Z4024⟩,⟨Z440,(R Z1817 u115 115),(R u96 Z3306 96),(R Z4143 u120 120)⟩,⟨Z657,(R Z2166 u122 122),Z3708,Z657⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2414,Z3902,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u94 Z1540 94) 96),(R u57 Z2924 57),(R Z4046 u120 120)⟩,⟨Z476,(R u101 (R Z1904 u69 69) 101),Z3341,(R Z4160 u115 115)⟩,⟨Z762,(R Z2222 u123 123),Z3762,Z762⟩,⟨(R u7 Z1135 7),Z2465,Z3935,(R u7 Z1135 7)⟩⟩,⟨⟨(R u84 Z184 84),(R u96 Z1586 96),(R u57 Z3117 57),Z4088⟩,⟨Z522,(R u101 (R u71 Z2000 71) 101),Z3546,Z522⟩,⟨(R u96 Z804 96),Z2325,Z3827,(R u96 Z804 96)⟩,⟨(R (R Z1204 u20 20) u32 32),Z2551,Z3959,(R (R Z1204 u20 20) u32 32)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1678 1) 37),(R (R Z3183 u30 30) u58 58),(R Z4122 u115 115)⟩,⟨Z576,(R u121 Z2093 121),Z3642,Z576⟩,⟨Z882,Z2374,Z3866,Z882⟩,⟨Z1288,Z2754,Z4001,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1404 28),Z2847,(R Z4028 u114 114)⟩,⟨Z447,(R u116 (R u100 Z1861 100) 116),Z3319,(R Z4147 u114 114)⟩,⟨Z705,Z2170,Z3715,Z705⟩,⟨(R (R u84 Z1017 84) u92 92),Z2427,Z3908,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,(R u57 Z2928 57),Z4052⟩,⟨Z480,(R u101 Z1933 101),Z3385,(R Z4164 u120 120)⟩,⟨(R u96 Z787 96),(R u100 Z2254 100),Z3778,(R u96 Z787 96)⟩,⟨(R u7 Z1146 7),Z2482,Z3941,(R u7 Z1146 7)⟩⟩,⟨⟨Z247,Z1592,(R u121 Z3132 121),(R Z4094 u115 115)⟩,⟨Z529,Z2031,Z3566,Z529⟩,⟨(R u65 Z840 65),Z2336,Z3833,(R u65 Z840 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R (R Z2565 u52 52) u58 58),Z3967,(R u96 (R u84 Z1225 84) 96)⟩⟩,⟨⟨(R u7 Z342 7),(R u101 (R u65 Z1704 65) 101),(R (R Z3232 u59 59) u64 64),(R Z4127 u124 124)⟩,⟨(R Z595 u92 92),(R u121 Z2109 121),Z3651,(R Z595 u92 92)⟩,⟨(R u84 Z892 84),Z2380,Z3875,(R u84 Z892 84)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2765,Z4010,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1499,Z2869,Z4032⟩,⟨Z454,(R u101 Z1890 101),Z3325,Z4151⟩,⟨(R u7 Z723 7),(R (R Z2194 u44 44) u59 59),Z3722,(R u7 Z723 7)⟩,⟨Z1062,Z2437,Z3924,Z1062⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1568,(R u121 Z2944 121),Z4058⟩,⟨Z486,Z1957,Z3439,Z486⟩,⟨(R u96 Z794 96),Z2262,Z3786,(R u96 Z794 96)⟩,⟨(R u71 Z1167 71),Z2486,Z3947,(R u71 Z1167 71)⟩⟩,⟨⟨Z287,(R u96 (R u94 Z1636 94) 96),(R u121 Z3142 121),Z4099⟩,⟨Z540,(R u100 Z2055 100),Z3572,Z540⟩,⟨(R u65 Z851 65),Z2345,Z3854,(R u65 Z851 65)⟩,⟨(R u57 Z1248 57),(R (R Z2615 u52 52) u59 59),(R Z3974 u114 114),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1734 u36 36),Z3247,(R Z4134 u114 114)⟩,⟨Z602,(R (R Z2140 u44 44) u58 58),Z3666,Z602⟩,⟨Z917,Z2385,Z3879,Z917⟩,⟨(R u28 Z1347 28),Z2771,(R Z4014 u124 124),(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u96 (R u94 Z1530 94) 96),(R Z2882 u52 52),Z4040⟩,⟨Z467,(R u101 Z1896 101),Z3333,(R Z4156 u114 114)⟩,⟨(R u71 Z742 71),(R Z2217 u123 123),Z3756,(R u71 Z742 71)⟩,⟨Z1076,(R Z2457 u44 44),(R Z3930 u115 115),Z1076⟩⟩,⟨⟨Z178,(R u96 Z1580 96),(R u57 Z3106 57),(R Z4062 u124 124)⟩,⟨Z492,(R u37 (R u7 Z1974 7) 37),Z3501,Z492⟩,⟨(R u96 Z800 96),Z2299,Z3801,(R u96 Z800 96)⟩,⟨Z1182,(R u57 Z2497 57),(R Z3955 u115 115),Z1182⟩⟩,⟨⟨(R u71 Z319 71),(R u96 (R Z1657 u92 92) 96),Z3158,Z4117⟩,⟨Z546,(R u57 Z2070 57),Z3613,Z546⟩,⟨Z869,Z2361,Z3861,Z869⟩,⟨(R u121 Z1271 121),(R u37 Z2716 37),Z3978,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z1763 u114 114),(R Z3262 u123 123),Z4138⟩,⟨(R Z647 u69 69),Z2154,Z3694,(R Z647 u69 69)⟩,⟨(R u84 Z944 84),Z2392,Z3883,(R u84 Z944 84)⟩,⟨Z1384,(R (R Z2805 u114 114) u120 120),Z4018,Z1384⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
