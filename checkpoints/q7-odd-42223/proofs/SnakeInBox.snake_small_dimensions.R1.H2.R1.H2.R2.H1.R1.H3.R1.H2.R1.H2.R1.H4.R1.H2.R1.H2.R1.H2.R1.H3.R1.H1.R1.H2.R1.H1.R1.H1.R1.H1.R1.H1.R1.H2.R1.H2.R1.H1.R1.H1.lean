import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2295880 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 12819308695) (lf 123710025212121) (lf 3539315)) (node (lf 1237015) (lf 175926223028256) (lf 62129722499121) (lf 1237015)) (node (lf 14966595743) (lf 14832738445) (lf 3449251) (lf 14966595743)) (node (lf 1044936280432255112) (lf 104576584825608357357961242) (lf 3440961) (lf 1044936280432255112))) (node (node (lf 9740205152083120300036) (lf 105016045559963) (lf 195720318058532) (lf 3473791)) (node (lf 1261025489527685128) (lf 46734143692805) (lf 679987) (lf 1261025489527685128)) (node (lf 53328528777233) (lf 123709085524113) (lf 3326223) (lf 53328528777233)) (node (lf 1433647) (lf 68725987057693) (lf 3293515) (lf 1433647))) (node (node (lf 112161730035853) (lf 864795044787617948) (lf 68727060930667) (lf 123156845821996)) (node (lf 10404368998033204142098) (lf 1477224663142154308) (lf 208915598884972) (lf 10404368998033204142098)) (node (lf 106113677893777) (lf 990910679573102740) (lf 3522847) (lf 106113677893777)) (node (lf 26941055115281) (lf 139103322218701) (lf 3359067) (lf 26941055115281))) (node (node (lf 5436088337) (lf 140200686117051) (lf 132507057627309) (lf 138554572243056)) (node (lf 8117288054694580748428) (lf 8560262142083443753096) (lf 14093884494345342271550) (lf 8117288054694580748428)) (node (lf 368677) (lf 119311441764505) (lf 3326257) (lf 368677)) (node (lf 132503030833321) (lf 140202833862875) (lf 3408231) (lf 132503030833321)))) (node (node (node (lf 2483134469) (lf 1507478) (lf 1013431976714764496) (lf 3219847)) (node (lf 1252017190694215698) (lf 106115691421873) (lf 132507192107217) (lf 1252017190694215698)) (node (lf 12819095703) (lf 62128917192777) (lf 3547567) (lf 12819095703)) (node (lf 1342130966160048171) (lf 122060556427418) (lf 3547567) (lf 1342130966160048171))) (node (node (lf 110512261243017) (lf 12617998490) (lf 196819963920422) (lf 102265050841116)) (node (lf 119309428007063) (lf 11953868503918762827780) (lf 974935) (lf 119309428007063)) (node (lf 53330676293657) (lf 6107603027) (lf 3277079) (lf 53330676293657)) (node (lf 7449485359) (lf 68725718491165) (lf 3375445) (lf 7449485359))) (node (node (lf 1302673) (lf 35738356244527) (lf 8389533805) (lf 131953878499386)) (node (lf 102265185861787) (lf 119311039013063) (lf 16980476124) (lf 102265185861787)) (node (lf 123705863905425) (lf 12618104422856248672326) (lf 3260711) (lf 123705863905425)) (node (lf 35737416572945) (lf 121510330736797) (lf 3408225) (lf 35737416572945))) (node (node (lf 11879456905) (lf 140200686117039) (lf 1957999) (lf 139654889193596)) (node (lf 2214846491) (lf 1679437) (lf 17114710206) (lf 2214846491)) (node (lf 161631296618535) (lf 123709622493385) (lf 3473717) (lf 161631296618535)) (node (lf 106114751733905) (lf 140202699612375) (lf 3539303) (lf 106114751733905)))) (node (node (node (lf 1122313) (lf 12953526425) (lf 1013431976446263456) (lf 3441021)) (node (lf 14429659287) (lf 869299194305118368) (lf 1085498367919390896) (lf 14429659287)) (node (lf 18144022470681) (lf 12396716465226405969936) (lf 3195149) (lf 18144022470681)) (node (lf 11068532859376786292772) (lf 53332555816989) (lf 3342663) (lf 11068532859376786292772))) (node (node (lf 24740957921293) (lf 139101174472891) (lf 16108036296) (lf 94569274638376)) (node (lf 7969714099905612644488) (lf 1630279) (lf 8389615675) (lf 7969714099905612644488)) (node (lf 106113677910173) (lf 12470404365078758055954) (lf 3490073) (lf 106113677910173)) (node (lf 12819243183) (lf 139103322218715) (lf 3490133) (lf 12819243183))) (node (node (lf 1187857) (lf 69823350956063) (lf 68727060930605) (lf 139650862661696)) (node (lf 1279039888305635340) (lf 119310502125705) (lf 139104060407996) (lf 1279039888305635340)) (node (lf 8265006124671624773784) (lf 103367511432038389123694614) (lf 3522857) (lf 8265006124671624773784)) (node (lf 91882494582086001678942224) (lf 1826911) (lf 3539297) (lf 91882494582086001678942224))) (node (node (lf 14027202705) (lf 17114325179) (lf 69826572574767) (lf 14027202705)) (node (lf 2080595991) (lf 7315497029) (lf 3187075) (lf 2080595991)) (node (lf 26940786647049) (lf 1008925627905638600) (lf 3391803) (lf 26940786647049)) (node (lf 483379) (lf 1144036915530088606) (lf 3408241) (lf 483379)))) (node (node (node (lf 40134926016521) (lf 1531963) (lf 23891640356) (lf 3359103)) (node (lf 1261025489527685128) (lf 1613893) (lf 974931) (lf 1261025489527685128)) (node (lf 18143888220177) (lf 132506252353741) (lf 3211535) (lf 18143888220177)) (node (lf 129754989985965) (lf 53332555767885) (lf 3162443) (lf 129754989985965))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 7315742763) (lf 139649252048936)) (node (lf 17044376608787) (lf 1753287) (lf 8255266875) (lf 17044376608787)) (node (lf 123708011454623) (lf 186922681647172) (lf 3391773) (lf 123708011454623)) (node (lf 35737416622121) (lf 139103053766813) (lf 3424599) (lf 35737416622121))) (node (node (lf 2214731785) (lf 11732696719070832476190) (lf 68726792233005) (lf 1753174)) (node (lf 103914654638235) (lf 7969930299079227113608) (lf 14093884496544902529118) (lf 103914654638235)) (node (lf 2751766533) (lf 118761685827734) (lf 3457325) (lf 2751766533)) (node (lf 132503030849709) (lf 69825498701855) (lf 3457381) (lf 132503030849709))) (node (node (lf 10109185075051814371347) (lf 17114325151) (lf 16108085422) (lf 10109185075051814371347)) (node (lf 6375596055) (lf 15906513101) (lf 3285391) (lf 6375596055)) (node (lf 128105521160329) (lf 1794139) (lf 3326271) (lf 128105521160329)) (node (lf 2523186) (lf 1585320401457348640) (lf 3539313) (lf 2523186))))) (node (node (node (node (lf 872488965) (lf 12752191638) (lf 123710025212065) (lf 3252619)) (node (lf 17044108140563) (lf 1441187619047604256) (lf 1657386792662171696) (lf 17044108140563)) (node (lf 10671579287) (lf 8707854109071898083468) (lf 3482023) (lf 10671579287)) (node (lf 32438747504683) (lf 14967087323) (lf 3473729) (lf 32438747504683))) (node (node (lf 92919001391241) (lf 12752224443) (lf 7986536487) (lf 3506559)) (node (lf 153933775577096) (lf 4899512325) (lf 1666398940255895602) (lf 153933775577096)) (node (lf 53330676293661) (lf 132505178546321) (lf 3490067) (lf 53330676293661)) (node (lf 3288719403) (lf 68725718556749) (lf 3342667) (lf 3288719403))) (node (node (lf 253969) (lf 1135012671898730652) (lf 8389501035) (lf 131952938975276)) (node (lf 10404369013426501148690) (lf 1477220814650114056) (lf 208915598884956) (lf 10404369013426501148690)) (node (lf 123705863938193) (lf 120960776315028) (lf 3178785) (lf 123705863938193)) (node (lf 62125695672361) (lf 123709890863261) (lf 3277149) (lf 62125695672361))) (node (node (lf 5436219409) (lf 12953575599) (lf 139104127393965) (lf 139654083887216)) (node (lf 8117414157133615939732) (lf 181426532859980) (lf 115457101795695841518534718) (lf 8117414157133615939732)) (node (lf 3020201989) (lf 123709622509769) (lf 3375413) (lf 3020201989)) (node (lf 106114751766673) (lf 140202833862871) (lf 3424615) (lf 106114751766673)))) (node (node (node (lf 4630618117) (lf 12752191638) (lf 8302034753247350751392) (lf 3375485)) (node (lf 10256777031044749778962) (lf 106115557171361) (lf 1085498367919587536) (lf 10256777031044749778962)) (node (lf 14966579351) (lf 53331750363153) (lf 3178761) (lf 14966579351)) (node (lf 1417261) (lf 1810525) (lf 3227973) (lf 1417261))) (node (node (lf 92369178460297) (lf 12752216218) (lf 196820500791334) (lf 116558702215196)) (node (lf 88520954912905) (lf 117111747322053) (lf 8523849851) (lf 88520954912905)) (node (lf 53330676293649) (lf 5704933395) (lf 3375385) (lf 53330676293649)) (node (lf 4228243499) (lf 105180088500219139439820828) (lf 3391829) (lf 4228243499))) (node (node (lf 1433745) (lf 35738356244511) (lf 7584194637) (lf 1523770)) (node (lf 119857371906203) (lf 128107132035271) (lf 16980476092) (lf 119857371906203)) (node (lf 123708011454617) (lf 12618104422856248672278) (lf 3309863) (lf 123708011454617)) (node (lf 62126769446953) (lf 139103053717661) (lf 3440993) (lf 62126769446953))) (node (node (lf 14026940553) (lf 140200686117023) (lf 7584211051) (lf 14026940553)) (node (lf 2214846487) (lf 5436448837) (lf 17114579134) (lf 2214846487)) (node (lf 1384489) (lf 123709622493337) (lf 3506485) (lf 1384489)) (node (lf 132504104607913) (lf 140202699579551) (lf 3309933) (lf 132504104607913)))) (node (node (node (lf 40133852209157) (lf 12416524441) (lf 1013430876934635680) (lf 3473789)) (node (lf 14429708439) (lf 869299194305052832) (lf 1085498367650955440) (lf 14429708439)) (node (lf 35736342749213) (lf 12396716473473078755344) (lf 3244301) (lf 35736342749213)) (node (lf 11068532859376786243596) (lf 68725718605909) (lf 3375433) (lf 11068532859376786243596))) (node (node (lf 24740957888517) (lf 103916399599773) (lf 16108036264) (lf 131952670539816)) (node (lf 7969822190145161576584) (lf 5839069255) (lf 8523833451) (lf 7969822190145161576584)) (node (lf 123705863954589) (lf 1744981) (lf 3522841) (lf 123705863954589)) (node (lf 16040583343) (lf 123709890977949) (lf 3539285) (lf 16040583343))) (node (node (lf 1140957193) (lf 69823216705583) (lf 8389501005) (lf 1638472)) (node (lf 1279072873855819802) (lf 128106595147913) (lf 2089087) (lf 1279072873855819802)) (node (lf 8265006124671490523280) (lf 122060287959238) (lf 3195179) (lf 8265006124671490523280)) (node (lf 91882494649641645491191824) (lf 53332690034775) (lf 3375461) (lf 91882494649641645491191824))) (node (node (lf 7674638256168252833928) (lf 140200551866543) (lf 8523735147) (lf 7674638256168252833928)) (node (lf 4228112411) (lf 7315628109) (lf 3195139) (lf 4228112411)) (node (lf 1333091880732508196) (lf 977398781112287384) (lf 3522875) (lf 1333091880732508196)) (node (lf 417811) (lf 1843297) (lf 3441009) (lf 417811)))) (node (node (node (lf 40134926082057) (lf 11585104751532957909034) (lf 195720318058532) (lf 3383707)) (node (lf 1261025489527685128) (lf 46734412161093) (lf 974899) (lf 1261025489527685128)) (node (lf 35736342732825) (lf 123709085556881) (lf 3244303) (lf 35736342732825)) (node (lf 1062952877965025420) (lf 68725987057749) (lf 3195211) (lf 1062952877965025420))) (node (node (lf 112710479126669) (lf 139101174472877) (lf 7449960491) (lf 102266124582956)) (node (lf 32437673631771) (lf 1646665) (lf 8255135803) (lf 32437673631771)) (node (lf 88521223381137) (lf 1531274456545771588) (lf 3440925) (lf 88521223381137)) (node (lf 62125695688745) (lf 123709890928845) (lf 3473751) (lf 62125695688745))) (node (node (lf 3288473609) (lf 12953575611) (lf 110016824881924623630434348) (lf 1835104)) (node (lf 86322065875085) (lf 8560226109437932765320) (lf 14093884496544902529086) (lf 86322065875085)) (node (lf 335909) (lf 122060220711062) (lf 3522861) (lf 335909)) (node (lf 106114751783081) (lf 69825364451415) (lf 3506533) (lf 106114751783081))) (node (node (lf 117108525703317) (lf 1581121) (lf 17047609518) (lf 117108525703317)) (node (lf 6375858207) (lf 14832738501) (lf 3326211) (lf 6375858207)) (node (lf 101166882300040) (lf 6376104027) (lf 3350935) (lf 101166882300040)) (node (lf 20669939748) (lf 12986944728738600452128) (lf 3359091) (lf 20669939748))))) (node (node (node (node (lf 2483101701) (lf 1556664) (lf 123710025179345) (lf 3449251)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 1657386792661942320) (lf 47830433718291)) (node (lf 12819095707) (lf 1712209) (lf 3514795) (lf 12819095707)) (node (lf 58827831877675) (lf 14832853147) (lf 3506497) (lf 58827831877675))) (node (node (lf 110511187435657) (lf 104466222637210) (lf 196820501119046) (lf 3539327)) (node (lf 101715094462613) (lf 5704884293) (lf 1040503) (lf 101715094462613)) (node (lf 35736342700049) (lf 132506252353681) (lf 3211543) (lf 35736342700049)) (node (lf 3288719399) (lf 51132995575837) (lf 3178833) (lf 3288719399))) (node (node (lf 385055) (lf 1135012671898615964) (lf 7315742765) (lf 1409068)) (node (lf 102815008792731) (lf 1477224663142154248) (lf 1711436586065690716) (lf 102815008792731)) (node (lf 123708011454621) (lf 118761551593620) (lf 3211559) (lf 123708011454621)) (node (lf 35737416605713) (lf 139103322218653) (lf 3318163) (lf 35737416605713))) (node (node (lf 9731940489) (lf 12953575583) (lf 131957301805228) (lf 2064508)) (node (lf 8117414157133615939724) (lf 1794253) (lf 140203773386943) (lf 8117414157133615939724)) (node (lf 303109) (lf 123709622509721) (lf 3391797) (lf 303109)) (node (lf 132504104607917) (lf 123710025162911) (lf 3457383) (lf 132504104607917)))) (node (node (node (lf 4630814725) (lf 1556630) (lf 1013431976714764448) (lf 3391869)) (node (lf 1252047977422446610) (lf 7121298999747529801888) (lf 1085498367919587504) (lf 1252047977422446610)) (node (lf 14966841503) (lf 62128917192721) (lf 3211529) (lf 14966841503)) (node (lf 59926672416811) (lf 53332555817045) (lf 3211591) (lf 59926672416811))) (node (node (lf 109962438312073) (lf 106115557187757) (lf 1612353545167224870) (lf 1277980)) (node (lf 101715631349897) (lf 13691846853) (lf 8389615723) (lf 101715631349897)) (node (lf 87046200935750735069642768) (lf 6107619411) (lf 3408153) (lf 87046200935750735069642768)) (node (lf 7449468971) (lf 105181121531399715726917660) (lf 3424597) (lf 7449468971))) (node (node (lf 1433759) (lf 69823350956091) (lf 7584194605) (lf 131954281152576)) (node (lf 119859250970779) (lf 114912455614601) (lf 16980345020) (lf 119859250970779)) (node (lf 123708011454609) (lf 12618104419007622332438) (lf 3424553) (lf 123708011454609)) (node (lf 62125695639569) (lf 139103053652125) (lf 3490145) (lf 62125695639569))) (node (node (lf 11879587985) (lf 12819325103) (lf 69826572574827) (lf 11879587985)) (node (lf 4228128799) (lf 6241787981) (lf 140203706269886) (lf 4228128799)) (node (lf 22542605918217) (lf 119311307448473) (lf 3522869) (lf 22542605918217)) (node (lf 132503030800529) (lf 1008928926708973726) (lf 3285391) (lf 132503030800529)))) (node (node (node (lf 22541666230281) (lf 106115288604825) (lf 7315431461) (lf 3506557)) (node (lf 117658348617879) (lf 869299194036617376) (lf 1085497268139327664) (lf 117658348617879)) (node (lf 35736342749209) (lf 123709085556937) (lf 3293453) (lf 35736342749209)) (node (lf 130304812884109) (lf 51133398294557) (lf 3457353) (lf 130304812884109))) (node (node (lf 42334217805837) (lf 139100906021037) (lf 15638003880) (lf 1376296)) (node (lf 7969822190145161560200) (lf 179226167279687) (lf 8523833435) (lf 7969822190145161560200)) (node (lf 106113677910169) (lf 1531274456545771588) (lf 3195163) (lf 106113677910169)) (node (lf 1450033) (lf 139103053766869) (lf 3359063) (lf 1450033))) (node (node (lf 2214731789) (lf 69823216705567) (lf 8389500973) (lf 1736788)) (node (lf 1279072873855819788) (lf 128107668906181) (lf 69827243663455) (lf 1279072873855819788)) (node (lf 3020234789) (lf 999917878962077846) (lf 3309867) (lf 3020234789)) (node (lf 97318524526761) (lf 69825498701915) (lf 3391845) (lf 97318524526761))) (node (node (lf 1812127763) (lf 140200551866527) (lf 8523735087) (lf 1812127763)) (node (lf 6375596059) (lf 7315496973) (lf 3227907) (lf 6375596059)) (node (lf 1333088032240467976) (lf 1008925627905540248) (lf 3244351) (lf 1333088032240467976)) (node (lf 20669939748) (lf 1585320401457348688) (lf 3457393) (lf 20669939748)))) (node (node (node (lf 9740061028098951421956) (lf 11585104751532957909018) (lf 23891312676) (lf 3408255)) (node (lf 153933775577110) (lf 5167980613) (lf 1007699) (lf 153933775577110)) (node (lf 53328528777241) (lf 132505178579089) (lf 3260687) (lf 53328528777241)) (node (lf 129754989961356) (lf 53332555767837) (lf 3244363) (lf 129754989961356))) (node (node (lf 112711552868493) (lf 139101174472861) (lf 1941613) (lf 116559775957036)) (node (lf 32437539397651) (lf 44535120453701) (lf 2072701) (lf 32437539397651)) (node (lf 106113677893785) (lf 186923151433796) (lf 3490077) (lf 106113677893785)) (node (lf 62126769446959) (lf 139103322218709) (lf 3490135) (lf 62126769446959))) (node (node (lf 5435957257) (lf 106115691405487) (lf 139104396091597) (lf 138553498501216)) (node (lf 121508719730843) (lf 8560262138234951729288) (lf 14093884496544902398014) (lf 121508719730843)) (node (lf 2751766533) (lf 123709622509781) (lf 3178801) (lf 2751766533)) (node (lf 132503030849705) (lf 69825364418591) (lf 3539301) (lf 132503030849705))) (node (node (lf 10470228117) (lf 1441187619047604256) (lf 1974385) (lf 10470228117)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 3350935) (lf 86441664369572614550798358)) (node (lf 127555698294953) (lf 6241869907) (lf 3375425) (lf 127555698294953)) (node (lf 20669939748) (lf 1585320401457250336) (lf 3391859) (lf 20669939748))))) (node (node (node (node (lf 4630585349) (lf 12752191638) (lf 123710025179297) (lf 3187075)) (node (lf 47830836387863) (lf 175926222913568) (lf 132507192107241) (lf 47830836387863)) (node (lf 14966579355) (lf 62128917192781) (lf 3522821) (lf 14966579355)) (node (lf 58827831894059) (lf 14967070875) (lf 3522881) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 104466222637210) (lf 196820501119014) (lf 1245208)) (node (lf 88520954929289) (lf 5704818693) (lf 8523800663) (lf 88520954929289)) (node (lf 53328528744465) (lf 5839167571) (lf 3227927) (lf 53328528744465)) (node (lf 4228259887) (lf 68725718556701) (lf 3277139) (lf 4228259887))) (node (node (lf 148437157003280) (lf 1564735) (lf 68726792478765) (lf 123157785346106)) (node (lf 120409073885339) (lf 110514274869385) (lf 208915598770268) (lf 120409073885339)) (node (lf 106113677861009) (lf 1761367) (lf 3227943) (lf 106113677861009)) (node (lf 62126769446957) (lf 139103053717709) (lf 3375457) (lf 62126769446957))) (node (node (lf 10805715081) (lf 17114341567) (lf 138554371571884) (lf 2080894)) (node (lf 8117414157133615890572) (lf 1786060) (lf 17114710238) (lf 8117414157133615890572)) (node (lf 3154452519) (lf 119311441666201) (lf 3424565) (lf 3154452519)) (node (lf 132503030833297) (lf 140202833862815) (lf 3506535) (lf 132503030833297)))) (node (node (node (lf 9592613182895642705925) (lf 12953526441) (lf 1013431976714698912) (lf 3416479)) (node (lf 10671562903) (lf 869299194305118384) (lf 8892402629997261095088) (lf 10671562903)) (node (lf 1318945) (lf 12396644407632368042000) (lf 3227913) (lf 1318945)) (node (lf 59926672416781) (lf 68725987057755) (lf 3227975) (lf 59926672416781))) (node (node (lf 1155085) (lf 106115557187741) (lf 132506789159081) (lf 138548935098396)) (node (lf 6789122479188201341064) (lf 14228750533) (lf 8389615707) (lf 6789122479188201341064)) (node (lf 88521357631641) (lf 5839151123) (lf 3424537) (lf 88521357631641)) (node (lf 7449600047) (lf 123709890978005) (lf 3473749) (lf 7449600047))) (node (node (lf 11678236816) (lf 69823350956079) (lf 68727060930637) (lf 1572928)) (node (lf 1286173) (lf 128107668906183) (lf 139104060407996) (lf 1286173)) (node (lf 7084274890716363292816) (lf 12618104422856248573974) (lf 3457321) (lf 7084274890716363292816)) (node (lf 62126769446929) (lf 8265136760400524181660) (lf 3514795) (lf 62126769446929))) (node (node (lf 14027071633) (lf 12819325087) (lf 8523751535) (lf 14027071633)) (node (lf 6375612447) (lf 6241755205) (lf 140203706269886) (lf 6375612447)) (node (lf 26940786663433) (lf 123709622395033) (lf 3359035) (lf 26940786663433)) (node (lf 132504104607889) (lf 1144037465621479582) (lf 3375473) (lf 132504104607889)))) (node (node (node (lf 40133852274697) (lf 105565532782744) (lf 23891640388) (lf 3539325)) (node (lf 1253401) (lf 869298094524989600) (lf 1007735) (lf 1253401)) (node (lf 53330676293663) (lf 132505178579145) (lf 3162383) (lf 53330676293663)) (node (lf 103365905588364) (lf 68725718605853) (lf 3490121) (lf 103365905588364))) (node (node (lf 9887797121270329483268) (lf 139100906021021) (lf 7449976939) (lf 138549740404776)) (node (lf 1269787) (lf 1638599) (lf 8523833403) (lf 1269787)) (node (lf 123705863954585) (lf 186923151433810) (lf 3244315) (lf 123705863954585)) (node (lf 35737416622125) (lf 121510733455517) (lf 3408215) (lf 35737416622125))) (node (node (lf 3288473613) (lf 11732417495893935505438) (lf 7315497005) (lf 131955757547606)) (node (lf 88521223397517) (lf 8560262142083443769540) (lf 69826438225983) (lf 88521223397517)) (node (lf 3020234789) (lf 122060287959190) (lf 3326251) (lf 3020234789)) (node (lf 106114751783085) (lf 69825498701911) (lf 3424613) (lf 106114751783085))) (node (node (lf 5570256915) (lf 17114325167) (lf 140203907735727) (lf 5570256915)) (node (lf 4228112407) (lf 14832771277) (lf 3252619) (lf 4228112407)) (node (lf 1333091880732491784) (lf 1008925627771322520) (lf 3277119) (lf 1333091880732491784)) (node (lf 20669939748) (lf 12986944728738600452128) (lf 3482023) (lf 20669939748)))) (node (node (node (lf 9740205143287027277828) (lf 11585104749883086422042) (lf 195720318058532) (lf 3441023)) (node (lf 153933305790472) (lf 5704851525) (lf 1007667) (lf 153933305790472)) (node (lf 35736342732817) (lf 132506252353737) (lf 3293455) (lf 35736342732817)) (node (lf 1062952877965025420) (lf 68725987057741) (lf 3260747) (lf 1062952877965025420))) (node (node (lf 112711552966797) (lf 139100905906333) (lf 7584194667) (lf 117659287601196)) (node (lf 50031738724379) (lf 44535120437257) (lf 1711436586065690716) (lf 50031738724379)) (node (lf 123705863938201) (lf 120960776315076) (lf 3522845) (lf 123705863938201)) (node (lf 35737416605737) (lf 123709890928797) (lf 3539287) (lf 35737416605737))) (node (node (lf 3288604689) (lf 106115691405471) (lf 139104396091565) (lf 1966192)) (node (lf 103914654638229) (lf 8560262142083443769480) (lf 14093884496544365527102) (lf 103914654638229)) (node (lf 3020201989) (lf 119311441764553) (lf 3309873) (lf 3020201989)) (node (lf 97318390276241) (lf 123710025195735) (lf 3359079) (lf 97318390276241))) (node (node (lf 14228324501) (lf 175926223028272) (lf 62129856946257) (lf 14228324501)) (node (lf 12819112095) (lf 15906611405) (lf 3416479) (lf 12819112095)) (node (lf 127555161366664) (lf 6241869851) (lf 3408193) (lf 127555161366664)) (node (lf 2523172) (lf 1585320401323032608) (lf 3424627) (lf 2523172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a335c1c704fd 0x13a336c3b9079a 0x66a337c1430266 0x181c2ae46718466) (w 0x183c2b2455d8a2e 0xc940f684928ce7 0x19de28085668ceb 0x167233cc3bd0991)) (q (w 0x417184f50c06 0x19f630785aa8cf7 0x19fe13382710481 0x7da2c3c5090b0d) (w 0x17dc2ec468183e2 0x1064342c5690d07 0x427b84f48d0f 0xdc05e851309eb))) (q (q (w 0x146227bc0d501a6 0x402384f30c12 0x1a2e30285808d13 0xe22346c61b0bbd) (w 0x8c0bd468f8192 0x1a4e192840e8d23 0x15fc34ac60f0c19 0x7e234cc2810d2f)) (q (w 0x14142d8469b83e2 0x1a7e33b86108d3b 0x1a860f884c503f2 0x7da351c1290501) (w 0x1a9e0f886a582b6 0x7da354c03900e5 0xe841fc46ab82aa 0x11c27e85208d5b)))) (q (q (q (w 0x892290c59109fb 0x181c2854591818a 0x1abe02380210a2e 0x13a2fdc5fb0945) (w 0xe9c26146b18292 0x1ad634e856a8d67 0x14b235bc26709d5 0x1aee2b286b98c1e)) (q (w 0x15f22b6c5090ad9 0x10f426546bd8c36 0x16e630285b88d7f 0x1b0e1a586c18c3e) (w 0x120a362c3d707f1 0x91c10246c788de 0x178c302861e8d93 0x1b3630d86188d97))) (q (q (w 0xfe2367c0b70439 0x178a368c39d0246 0x1af430c45e38c0a 0x17ba35ec4db0c33) (w 0x1a542f845ef8d9a 0x1b562bf82868da7 0xfe4306860f0b91 0x17362e785cc8c1b)) (q (w 0xd0a36bc697050d 0xf2c26646d9877a 0x1464304859a8db7 0x152236ec04705c6) (w 0xd9c32c45498bda 0x175e30285d68dbf 0x1952370c31f0825 0xc7c16f436d86da))))) (q (q (q (q (w 0x1b96339857e8dc7 0x1b9e13e81f583ea 0x149429ac6090a69 0x1bae19383388dd3) (w 0x1752376c3a101a9 0x1bc62f886ef8c1e 0x1562379c1db009d 0x1bd630985598bee)) (q (w 0x15a229fc5090a7d 0x98c10146f78a06 0x6c407f804e8df3 0x1bee2e7861481ff) (w 0x1bf62ec85f70b5d 0x107212fc25f009d 0x1c060fd86ff8d0a 0x822381c1d502fd))) (q (q (w 0x17dc30947058426 0x64c37a84c08e0f 0x1c2624e84c28deb 0x12c4261470b8676) (w 0x12ac22a84c08e1b 0x159427f86d48e1f 0x132236ac1ff0acb 0xabc17ec2fd05f6)) (q (w 0x104c080814e8e23 0x117c24a47138812 0x1b940ff471583c2 0x14e630785388e2f) (w 0xce238cc271040d 0x91c101471b8d6a 0x104a38fc2850e3b 0xf1409f831f06de)))) (q (q (q (w 0x1c8e1e583428e43 0x1332392c23d0999 0x19dc29d4727878a 0x80e13682028e53) (w 0x1332395c2730445 0x1ca40ff472d846e 0x7560ea804e8e53 0x97a397c3d709b9)) (q (w 0x9bc103425d84ba 0x1c8e03d872284bf 0x13a398c3e309d5 0x8a2139c27304ea) (w 0x141429e4733818e 0x1cd621e84c88a7b 0x13c39bc26d0445 0x1cee11480c50e73))) (q (q (w 0x6622cdc59b05c5 0xe4c19d473d88be 0x9bc112473f8652 0x127c2614741818a) (w 0x18442d8870a8e87 0x159c2b585010a0a 0x141630285ac8a03 0x130c19d85ad8c22)) (q (w 0x14040fe849f0942 0x1a140fb45018736 0x1c2e24f87008b63 0x1d1624d849f09b9) (w 0x137a3a3c4b70435 0xce226fc4e1092e 0x1d260fc84e18942 0x176161805d0581)))))) (q (q (q (q (q (w 0xfba3a5c3270695 0x54a3a6c107070e 0x3220a8c1510092 0x181430840c9820a) (w 0x1d3e34f84c082a7 0x13ca3a8c4ab0981 0xf5c26f47538c12 0x1664171475588de)) (q (w 0x117417344f189e2 0x7760ee804e8b33 0x13a3abc3df06a5 0x15da3acc10100da) (w 0x9642bbc51d0bda 0x96c112475b808e 0x16d630d85b48ebb 0x8222eac5d50831))) (q (q (w 0xc24162475f8122 0x1ac609b86b08ec3 0x10623b1c1f10d55 0x14ba3b2c5030bb2) (w 0x173c29847678d16 0xb8c27c859e8ed3 0x5ea2cfc5c309f3 0x84c10340a7814e)) (q (w 0x6c051476b8122 0x1dbe04882068edb 0x1baa3b8c29f0679 0x113420c4773853e) (w 0x1dde1ce87708eeb 0xd623bcc1290139 0x1ae42d5477b8122 0x16762ce82e28b57)))) (q (q (q (w 0x1ae620e86fd0671 0x15360bb868b0a99 0x153a27fc4ff0ba9 0x13fc2bf45038a06) (w 0x33608380cc89ff 0x28a083c2b30849 0x146402345d58d76 0x142628485328a33)) (q (w 0x1302297c6050a5d 0x1bec29845338892 0x176638385d88a63 0x4741ff468b897e) (w 0x1c1e2ec84168df7 0x13a2aec55d008d 0x10aa3bec1e303ae 0x16b419b477f8566))) (q (q (w 0x153a3c0c4c50b5b 0xf441ad454f8dee 0xcda3c1c0810def 0x1e1e0fd87858942) (w 0xcda3c4c29f082d 0xe6c19b478b893a 0x11ae235867a8f1b 0xa7c19c86fd082d)) (q (w 0x176420c478f864e 0x1e4e24f84c50f23 0xd6a3cac2470419 0xe22168c35705a2) (w 0x10f42684797876a 0x1e6e35d81f88f33 0x56c0bb479d8146 0x168e2d182e28f3f))))) (q (q (q (q (w 0xcda3d0c3a10985 0x1e960fc87a38d6a 0x2ae03380ab0055 0x132237cc20f0df1) (w 0x180c28747a788ba 0x162e301858a8a1f 0x1ea601c813b01cd 0xd223d5c4ab09b9)) (q (w 0x6021e9c32d07a6 0xd5a3d6c1ed004e 0xa6417047af87a2 0x159c0a984c28f63) (w 0x1e922b3c1f902a7 0x8123d9c49b0932 0x23c10547b584ce 0xd36193834c8417))) (q (q (w 0x10623dbc22f0449 0x1ec420f47b982c2 0x1eee04883568f63 0x13a3dec3210821) (w 0x1bca3dfc27704f2 0x1a1c0fb46f383d2 0xb5a3e1c7930f83 0x98c02742d78532)) (q (w 0xbfc17347c584ca 0x54a3e4c4950f8f 0x115426341538956 0xb5e15882d68f97) (w 0x12423e6c327066d 0xc8c35447cf88c2 0x1f461c282248d53 0x11a28ec5ed0a39)))) (q (q (q (w 0x12ac26145778aee 0x13c12e85908bdb 0x78e0f181d70472 0x150e28b86070a85) (w 0xaf61fa82bd0691 0x1b722a1c543008d 0x88a2c8c3dd07b6 0xe433847d384e2)) (q (w 0x1cee119873a8ce3 0x177e30d85df0849 0x130a3eac2130409 0x24410645ad8b5a) (w 0x13be1f184ee8faf 0x130c3ecc69f03fd 0x1e163c281f88fb7 0x6223eec211040d))) (q (q (w 0x13a2a9c6090aa6 0x7a40ed82910262 0x1aa601286a88fbf 0x13a3f0c0c7044d) (w 0x17ea3f1c1e703b2 0xd8c20445fb8c36 0x1f9e1f1831f0fcb 0x158a3f4c26d0409)) (q (w 0x1fb634d87eb8bf6 0x3fa3f7c3e109d5 0x186c2b740ff80da 0x15ce2c485728adf) (w 0x1a0c21047f1843a 0x15c4307861c8fe7 0x13ce27980008ae3 0x3ec0e6857704ad))))))) (q (q (q (q (q (q (w 0x120c0dd84d90906 0x56427a425789b6 0x159a3fac1f30aef 0x1d4c2924567874e) (w 0x147402347538002 0x1fde23784268a3b 0x1eda3d6c42f0f59 0x13ec00047b784b6)) (q (w 0x3e283800e8003 0x11a27dc51b008d 0x147c02345078a2e 0x1e62918078808f) (w 0xb8a07ec54101f9 0x169c19842e38b42 0xe062e083808663 0x128a28bc5fd0945))) (q (q (w 0x1804251451b8bfe 0xe0630d83808947 0x179228fc5f70b29 0x17dc2fa45238bee) (w 0x16562e785968a83 0x1e22cbc5cf0b79 0x183c28b40798b9e 0x146e302851a8a2f)) (q (w 0x15422adc5890ab5 0x162400745518b12 0x3f62c480fc801f 0x1442283c6070a0d) (w 0x182427945118c12 0x1626304859a89e7 0x149a2c7c6030b1d 0x180c2a345278c06)))) (q (q (q (w 0x14562e285148a8f 0xb8a023c5c5008d 0x15ec2ab42e38b8a 0x15862bd85608aaf) (w 0x22bcc57b0af1 0x114c2ce40018af6 0x5e4102457b89ea 0x166e0f984f482f3)) (q (w 0x1ca2d0c0c70f6d 0x8aa2d3c0250646 0x82c3be422b84e2 0x96c1168211051a) (w 0x16f60ef817a851b 0x23c136804f0046 0x7522e0c209040a 0x110436e41d583be))) (q (q (w 0xc9420945c5837a 0xe8409180d28b9f 0x17d60ab81768bcb 0x10622fbc7670145) (w 0x55c3ba45fd887a 0x18060ab84188bff 0x1d82301c1830d11 0x6fc13f46058036)) (q (w 0x18262aa81888c0f 0x190a307c32b066d 0xc40c9461b8b32 0x49c05141c18382) (w 0xf6436e4127802a 0x117c267464387aa 0x10723b3c23b0ec3 0x11bc26d4775853e))))) (q (q (q (q (w 0x129c39747b7894a 0xf44182840e8e5f 0xe341cc85a28ff3 0x1ff639a84188ff7) (w 0x10723ffc5690d06 0x12dc3db48018532 0x20161ce83369007 0x14aa378c6f10905)) (q (w 0x93439748078b6a 0x177420e4809896e 0xc4427885a49017 0x93c12884fa89e3) (w 0x203e0aa86d4901b 0x7ec21285230ad1 0x163e2c7859b056a 0x4a4408c6e50501))) (q (q (w 0x159434d48138d36 0x205611f84cc8acb 0x201240bc15b0831 0x2143444819864e) (w 0x934408481b810e 0x1aec3b648118d36 0x1ffc0ff46bb83fe 0x162c289481d82b6)) (q (w 0x2f404180788a27 0x168c27a84fd0656 0x7c40c181850b3a 0x20e040820c80f3) (w 0xa5c14882650ef9 0xd401980788b17 0x15ac0e081930322 0x5540ff85690ab2)))) (q (q (q (w 0x1a7427081fa806b 0x10742ee85db0ada 0x64e3ff81f680f3 0x19620e0c5ef0905) (w 0xbc03944e1894e 0x17be12a84dc8ab3 0x1ffe194838d066d 0x136240fc43f0831)) (q (w 0xa02410c46f094a 0x208e12688090c32 0x162a40ec81d0cc9 0x1c6c0fe48258476) (w 0x209e0b2841c8e37 0x109228dc51b0c3d 0x136a414c6210a46 0x20ae25b825308e2))) (q (q (w 0x20b625b83d90bdd 0x20be07680ef09b9 0x17be25b80f90bdd 0xcda3a9c7530119) (w 0x2721bdc32906f6 0x17be25b882f0bde 0x20be0dc824904fd 0x20c608a824b0501)) (q (w 0x2fc1ca837b0701 0x13cc2a2437b8652 0x170c1d64833801a 0xbbc19c43ad89f2) (w 0xe641fa42ef866e 0x9343034307860e 0x20d62b6869a8b87 0xa0241bc2ef0759)))))) (q (q (q (q (q (w 0x49405148398246 0x56c0ff483b802a 0x20fe2cd859c907b 0xb9a420c31f081d) (w 0x464051484388c6 0xc642074845802a 0xb9c22e864c908f 0x212e0e5827e9093)) (q (w 0xcac19c484d849a 0x10542d18001109f 0xc0a000c44b087e 0xbbc2d14851807e) (w 0x214e24e84b90976 0x143242ac12509f5 0x86010850d89e6 0x12fa42bc2670e61))) (q (q (w 0xeaa42cc3a3089e 0x49414343ab8b3e 0x17aa42dc1c90b3f 0x157c0e9485d85c6) (w 0x110c26041d3808e 0x21860e486dc90bf 0x576153815d0839 0x218e0dc824f04fd)) (q (w 0x872432c129050d 0xc3c24240e981d2 0x219e0d281d2861f 0x3a612580e90501) (w 0x1eaa434c2770419 0x444069486b87a2 0x1154300486d8176 0x21c634f870c90df)))) (q (q (q (w 0x14143b848738d36 0x1dc61cd84c30c22 0x56c260869f03ed 0xf5c26c48758892) (w 0x184c2604877894e 0x21bc22a86138d06 0x1d44369848290f3 0x1b5e36b84c68da7)) (q (w 0x1f3e0f3831d0f9d 0x21ee196832f0cf5 0xad2222c4450c01 0x11ac21245218a42) (w 0xad4279858c88d7 0x59c29042b588d6 0x1e2235c427084a 0x163614f852182b6))) (q (q (w 0x3cc01b85110a31 0x1d22288c0d301aa 0xb023a4c6730cfa 0x1a3428f842508fe) (w 0x1e3c37585a90b5e 0x11fe14f84a90566 0x1c6a0eec1ed03b9 0x7ea38dc005000e)) (q (w 0x3419c478f82ca 0x14b4339867d03f6 0x17da38dc71b0146 0x1636a8287000a) (w 0xa042fbc6e50d35 0x21fe094879c90fb 0xa1a440c1170501 0xbf4156454d8a9a))))) (q (q (q (q (w 0x220e1de84cc85fb 0x272442c11d0139 0x272403c34b100e 0x16ae08d83370b56) (w 0x15a203cc29f00f1 0x1bf419a48878fe6 0x22260d984788dfb 0xa5a445c15b0839)) (q (w 0x21da0f4c14103d2 0x165c30f8349093a 0x179e21285e70bc6 0x1074161816d0855) (w 0x16ec377851f0a46 0x1a14300416d8b6e 0x19cc41e488d83fe 0x5540ff488f8afe))) (q (q (w 0x224e33e83369123 0x13aa44ac4a9020d 0x174a44bc4e71112 0x56c35d45df8bbe) (w 0x22662b6883c8d77 0x1b7244dc3b50685 0x6f4142489d896a 0xc9c1a4489f849e)) (q (w 0x2276259889c9143 0x137a451c1cf050d 0x82412380810d86 0xc241fe46c3840a) (w 0xbf617e833e914b 0x1df414748a7877a 0xcec20a84c49153 0x15b42d4860b03fa)))) (q (q (q (w 0x1d42455c4a30bf6 0x19cc0ff48ad8892 0x41e2378106915f 0xadc3bd48b1894e) (w 0x129423784249167 0x22de2938088916b 0x1bbc45cc449102d 0x224c2e448bb8afe)) (q (w 0x1ab608e86ac9127 0x7e2306c60d0985 0x13023fac1ff0fea 0x171436e88bd895a) (w 0x110445e48bf837a 0x93c12886dc917b 0x5640f984f29183 0x1c2c30948c38a32))) (q (q (w 0x1e8a210c15b0842 0x1d0c26181f9093a 0x15b428287848c27 0x184e30986170c22) (w 0x50409887c51151 0x22a62cd81f88f47 0x22bc29648c589f6 0x17540ff40a18142)) (q (w 0x1752463c11b0bab 0x4ac14348c982b6 0x1c2c3b848cb8392 0x130a385c15b053e) (w 0x23361c78771895e 0x7063db846f0381 0x1622467c3930db9 0x1712468c38f073e)))))))) (q (q (q (q (q (q (q (w 0x1e322e2c1cf089e 0x1a5433e839b0e12 0x17662ec87508e13 0x111e25684470981) (w 0x5a2469c56d1189 0x124a2a2c4f30a8a 0x59445448d5863e 0x235e1b0877a9153)) (q (w 0x13ea46cc45f0cf1 0xffc1fc806301f6 0x1bfc0ff48db834e 0xbc415446ff8532) (w 0x2ca154c41d0832 0x1302059c213011e 0x58422a81f7093e 0x1dc61cb877091bb))) (q (q (w 0xfe23dcc44d0f71 0xce21c8c39107aa 0x620a80010652 0x7ea1eac4ad10bd) (w 0x12fa20ac15b03e6 0xda437044bf8f16 0x129c1eb85e68dc3 0x12ac3d045e78566)) (q (w 0x18361d0860c90bf 0x106246fc3a70f99 0x3cc04448e18bae 0xf6c1c083510f56) (w 0x1b342da84ab094e 0x238e38e84dc86a3 0x13ea36cc35d0db1 0x2520c3c59d030e)))) (q (q (q (w 0x4a43b641038206 0x239633e87cc8edb 0x1062449c89307f1 0x11242ec88e78892) (w 0xf5c23786c291d3 0x812361c3270952 0x112436948eb84e2 0x12ac22481c091db)) (q (w 0x48c1ce88928383 0x93c23a84da9127 0x96c10248ef894a 0x40e081822a91e3) (w 0xe22444c88909cd 0x1c1c26248f38766 0x23d60b087c08e0f 0x139a44bc3d1112d))) (q (q (w 0x9c427448f788f2 0x23ee25584d891f3 0x42610481090409 0xf5c397849d0691) (w 0x23f618583fc8413 0xc2e185812b07fd 0xa3a1ffc46f0bcd 0x7a43e247df8fbe)) (q (w 0xb3c1ab41e98fbe 0x1b43e442cf86b6 0x1b619284110812 0x2723e4c39b0c25) (w 0xa8c413479b8f36 0x1ae614f86b88fbf 0x153c0fb4827864e 0x16ae1d385aa8a9f))))) (q (q (q (q (w 0xad6194832b0569 0x170230dc8430c35 0x83c0f445c18426 0xdee25d837a83d3) (w 0x8223d1c2390f45 0xcb41a84209894e 0x22fe0e788be86a3 0x141c2d2846f0621)) (q (w 0xfe41fa806105d6 0x1cbc0d7874b01ee 0xcd430a85cd057a 0x129c1eb86110a0a) (w 0x1b3443b85b5064e 0xe6c25584c30c16 0xaf610787b4835f 0xb9a188c3b50991))) (q (q (w 0x150c09643f588c2 0x1474294808c825b 0x1a0434f84c4894f 0x150e22a81610962) (w 0x166a3c3c67d0f0d 0x11bc37847b582be 0x1e3c00081fa91ff 0x1cce11987328003)) (q (w 0x19cc34a874303f1 0x132c17f84cc8e87 0x240e08d86d49203 0x1342482c3c905cd) (w 0x8cc1e589079086 0x41402749098e66 0x1ccc01f82e69217 0x8cc48280e4921b)))) (q (q (q (w 0x12ac39749058e66 0x24343f181968e5f 0x8cc1118229020a 0x8a645d884a820b) (w 0x22ee31981c10c71 0x18dc31988e90c71 0x187437788e68c73 0x1994473c4ab0f6e)) (q (w 0x1942487c6670cbe 0x212a114c8e70452 0x9c448744ff89fe 0x112433248e7848e) (w 0x56c319490f8cbe 0x24460ad86348c67 0x3fc0d8890b1209 0x2434119819703be))) (q (q (w 0x41448888e6920b 0x65a082c9051212 0x11bc47648e783aa 0x8cc0828222920b) (w 0x24340f18196820b 0x1d0447341e38466 0x24340ce46378c6e 0xfd40ce49098466)) (q (w 0x242e1238222833b 0x17cc3e986c70cd1 0x8cc0ad84190bae 0x10f431b81b50cc2) (w 0x1ccc48689091086 0x23fc40b46378466 0x243431b81968cc3 0x1ccc119819d0466)))))) (q (q (q (q (q (w 0x1af4425419d921a 0x1ccc17346378956 0x6d43f188ba8cd3 0x8a6114864c8d7b) (w 0x13fc33185d9102d 0x8a625e86390452 0x8cc0cb815b0d79 0x176638b827e89ff)) (q (w 0x176432881c10c99 0x8a421e819b036a 0x6740f1823309fe 0x24343a088e70fa6) (w 0x11840cd41c18466 0x7020f1c7e30337 0x19a43a081e31216 0x10620e0c233121a))) (q (q (w 0x11bc33341e391fe 0x13fe07b809c8453 0x176613f86970e1d 0x1ee231cc39b0dad) (w 0x71c326c44d0de2 0x56c2d888168ca3 0x198e34286808b63 0x1a160ad8669902e)) (q (w 0x106235ec1f111e9 0x71436e46c78cc6 0x1bc612682808daf 0x13ea399c35d06a5) (w 0x8dc26748bb8a1e 0x135c21248e7878a 0x23fe040834e91eb 0x7a484c11d0f39)))) (q (q (q (w 0x8dc111450f8a1e 0x244e0f88874921b 0x1b7248ac23f09a1 0x96c111491785da) (w 0x246e0c4821e9233 0x185a48ec44f098d 0x1124260891f906a 0xdfc2e249218962)) (q (w 0x249615983489247 0x11460e384510da5 0x228a493c20f0409 0x1ec1a148a38256) (w 0x24ae2a3880c9253 0x88a496c2350999 0x8d4268492f846a 0xa6e14d83349263))) (q (q (w 0x197a19ac29f0671 0x24ce33286450ec2 0xed449ac3c705cd 0x24e6293808c926f) (w 0xbb61fc82ed07f9 0x195431683cb0cc9 0x81e10b82069277 0x21d624b849b10e9)) (q (w 0x7d624d81f5050d 0x153e24d854f02ed 0x2320c9c15b0325 0x24f603a80c10dd2) (w 0xf0449fc3b105cd 0x1c024a1c4cd1283 0x251624d833f0532 0x219a0a9c15303ed))))) (q (q (q (q (w 0x5dc0ba886f01d6 0x1a0c093809f0146 0x15ac2b487690a06 0x219e00d849b03f6) (w 0x1ae03580710301 0x1912038c2370db5 0x1ad419a4947846a 0x252645e86dc8d6b)) (q (w 0xab23d0c4970f41 0x21ba156c33f08c6 0x704325486f8d06 0x5840ad86309297) (w 0x253611f86da8c63 0x253e26483111269 0x219a4a8c5fd0cf1 0x2224398486782b6))) (q (q (w 0x69c357488987c6 0xa04451828701ee 0x4a443f87790e36 0x16042b587690932) (w 0x21fe24d81f90cee 0x153e0aa81bf0a9d 0x1d962b4843d0ec9 0xb9a4a9c7170501)) (q (w 0x8fc48084cd0772 0x2422315c62b0c7a 0x21bc2b4463d8936 0x242624b853290df) (w 0xfac4aac477009d 0x255e3df84eb09d2 0xb9a4acc4a50ccd 0x12a432c495b8fc2)))) (q (q (q (w 0x257e1da82e692bb 0xd7c0ad89371289 0x258e31a895d12c3 0x6c463893b0325) (w 0x126c327865302b6 0x18d44b184bd0666 0x3a4082864a92c7 0xe7c1c7862d0dba)) (q (w 0x191426187a107aa 0x6fc0dc856f0c22 0x15fc2b186770392 0x56c45781f703ea) (w 0x199409484970936 0x18d44b1864f0cb6 0x8fc2fe84d092c7 0x19140df871e8bfb))) (q (q (w 0x204316838b0bfa 0x16043bc8805066e 0x19dc3b4869d0d06 0x56c0fd856b0ad2) (w 0x195409487c90cca 0x126c31a864f0cb6 0x258c04b82170932 0x19e43b281f68bfb)) (q (w 0xe2c3fe471f8936 0x12642b5869d066e 0x19540fd85690d06 0x17f40ad849b0e3e) (w 0xf8c3f2471f8c6a 0x1f9618f84a90cb2 0x1cca3fec9410811 0x12a4399c65907c6))))))) (q (q (q (q (q (q (w 0xb9a4a0c655056e 0x10244b1c3bb075e 0xc7c254865907c6 0x25644a0865506d2) (w 0x18d42fe88750cbe 0x1f924b2c71f0cca 0x16343d986530716 0x256443a865f12ca)) (q (w 0x1c7c33286350bfa 0x103406f807c8bfb 0xd741de86d9099a 0x24044af46d987c6) (w 0x414322471f899a 0x1f9643a8664820b 0x2c01b85130551 0xf24316811d0dda))) (q (q (w 0x1a0c01e841d0606 0x15a415586450a7a 0x10f422984550ad6 0x16c40fb83e905ce) (w 0x255c27580510646 0x56c33282bb0936 0x19544b087e50cbe 0x17f4252866704ce)) (q (w 0x8f431e862c8553 0x108c30243038e3e 0x176c2a8859502ea 0x56c48784190bba) (w 0xc0c329847d0036 0x257415486530036 0x219c2fe865b0caa 0x194c00d83030cca)))) (q (q (q (w 0x9ec32a895d0552 0x1c92154c65b0bfa 0xcdc332862d0716 0x15ac34e878d100a) (w 0x126424d815b03f6 0xaa632d82a90bfa 0x256425488570cb1 0x1962154c2a90bfa)) (q (w 0xaa431a43038e62 0x5840e381f48553 0x144e49b86648847 0x10f4268823f00f9) (w 0xcfc1a18299082e 0x19142b486830a26 0x126c1af842303f2 0x19643328129012e))) (q (q (w 0x1e0c45244178952 0x15ac3b485cd013a 0x194c15b849b03f2 0x196432d8129082e) (w 0x5843f944178952 0x10f414c86450ad2 0x1254170871503f2 0xd7c21780270646)) (q (w 0x108e15481ed0936 0x3540a883050ab1 0xe2c49d83cb07ee 0xf441f485990992) (w 0x173404e808106b6 0x15ac00887690a7a 0x25c24d81f90f3a 0xadc15481ed0252))))) (q (q (q (q (w 0x105c32f89570846 0x12a432c83330c9e 0xfde32d866512b2 0x19dc308890f0981) (w 0x12f424b849b03f2 0x246a211c3f7082f 0x16c12c8099127a 0x15842bc81d10086)) (q (w 0x11541c785a30aae 0x1e841ea81a705e6 0x219414084c10986 0x15bc3b485810c22) (w 0x7e42b1856b0cee 0x5ac25284970936 0x25741a381290552 0x196c1fb842308fa))) (q (q (w 0x9c410640438c9e 0x108e1f4859887ef 0x10c4ac82bd0551 0x13ac21184948087) (w 0x255c0f68323085e 0x5ac15d887f0cbe 0xaf615487c90cca 0xaf415b837706b1)) (q (w 0x1de4040895d012e 0x25640fc856b0ed2 0x196c02186550936 0x874078893c857b) (w 0xaf412382710c96 0xe342b787690ef2 0x1ecc2b1856b073a 0x196c24b849b03f2)))) (q (q (q (w 0xd1c4ac80430caa 0x8f40f442bd92ba 0xe74332862d03d3 0xaf432787b30736) (w 0x10c154865b0caa 0x119417c840e8087 0x1efa15ec23f0cde 0xb9a1c6c4ed0cea)) (q (w 0xc843fe44238fde 0x1a7419a865306c6 0x19543df81f90ad6 0x126424d86d90e62) (w 0x199c4ae83e3012e 0x1992289c043094a 0x10bc46a4417882e 0xd5c049841703ba))) (q (q (w 0xaa4199835d1282 0x1294333895d07c6 0xe322abc5130086 0x2424329865f085e) (w 0x19dc34e8611066a 0x155c32a81f90ad6 0xf8c15484990936 0x10c252866712ba)) (q (w 0x10221c6c5130cca 0xc7c027806d075e 0x105c0498477085e 0xccc1ae894106ae) (w 0x199c4ae83e30552 0xe342898043094a 0x12540f0864480db 0xe2c262843d08aa)))))) (q (q (q (q (q (w 0xd8c217831f0812 0xcd448486530cbe 0x15ac33b869d0c22 0x1994036865503f2) (w 0x126424b849b0a26 0x199c4ae83e30552 0x1cea021c043094a 0x170c322406d8f52)) (q (w 0xaa611b823f0c96 0x13a1c6c79504fd 0x126c3804417804a 0x155e3df87d48a27) (w 0x7d2036c23300d9 0x3a427e81c90256 0x1ec036864b105e 0xe3c32286550b46))) (q (q (w 0x114c22a838b0736 0x13041ea84c30c5a 0x10c31384970f42 0x18442c085630ade) (w 0x1b624d81f70cee 0x212a0fac94b0c89 0x7dc33b85810f2a 0x24d44a245598936)) (q (w 0x189c32a83610622 0x4ec35445618086 0x45c13e457983ce 0x142c1068507048e) (w 0x153c0b9801f02ce 0x197c2bc8645037e 0x16042b485030ab2 0x14424d81f70cee)))) (q (q (q (w 0x142e02186270ca6 0xfdc288821b0c95 0x10a422d81670872 0x124428a84690bd6) (w 0x126c0c581e7006e 0x354028843d092e 0x59c07988ba806f 0x153c0b986e7003e)) (q (w 0x34c01b8645037e 0x142c3168123073a 0xc8c01282d90562 0x1dd4153865306ce) (w 0x1a0c4ab80510ac2 0x15bc346853d0a06 0x158c2b585690cbe 0x156414c843d05e2))) (q (q (w 0x56c28985b103ee 0x10c31380910936 0x1ac43de401f897a 0xd5413b87bf056e) (w 0x196c1f183650e62 0x24431a801f006f 0x1b200fc0430c4e 0x7c332863502b6)) (q (w 0x25644ae8091006e 0x7e32780430c4e 0x7c109875f12b9 0x132a00fc0430c4e) (w 0x19b43164037846a 0xbc61fa864480db 0x4d60a38135009d 0x1dba0a3c7910981))))) (q (q (q (q (w 0x129433382670422 0x10c313801f12ba 0x10e109875e803f 0x170a1aac4e10ccd) (w 0x130a1fac6810dca 0x10a6255839b123e 0x125e255839b0fb5 0x191421482330c95)) (q (w 0xfd2214c49702aa 0x191432583f582aa 0x126e332823f046e 0x12842d644298852) (w 0x203a270c4ab0ace 0x144e322850b837e 0x192c2708665046a 0x18b4091839d1022))) (q (q (w 0x161c1c644298852 0x6fc25584c30c2e 0x5542b181fe871b 0x195419388928a2b) (w 0x1566255860c8a9f 0x24ca2b0c1230a15 0xa1c0e58567926e 0xe2c49945a38cca)) (q (w 0x16142e683f9114a 0x186440445ad8b46 0x6bc24d45c39072 0x20d4312449b8caa) (w 0x1a022fec8090bd7 0x183642686058dca 0x1ae230cc1230ab1 0x1bbc445463d82b6)))) (q (q (q (w 0x7cc044466d853e 0x1aa61eb88a08ceb 0x13ea358c2511101 0x203235cc113023e) (w 0x48447e46d98392 0x1b960df82868243 0x4b4126805f04fd 0x7c4378882f01d2)) (q (w 0x16409646e7896e 0x12dc0f885fa8e4b 0x1e0e45b880c8edf 0x197c0e586bf0cc1) (w 0x91c38b86068d7f 0x7043228155041a 0x18723d0c0910c0f 0x1bdc26e466d8cda))) (q (q (w 0xadc048866d0def 0xd9c32983610caa 0x1e84325824d096e 0x19cc3a286aa86cf) (w 0x19b628a857f0d9a 0x1afa355c33306e1 0x9fa2bcc73b0af2 0x242c336c1bf0cda)) (q (w 0x1b7c1eb85790c8a 0x1afe2fe864a8af3 0x1aac36f849b0af2 0xdc22bcc3670666) (w 0xdb4355c2370db6 0xaa403d80e28db7 0x33c25e83711276 0x87408780b706da))))))))) (q (q (q (q (q (q (q (q (w 0x18942c385730de2 0x12dc12681f11012 0x15e432c86db0c96 0x19f43c2436786ce) (w 0x10a411145798ce6 0x15e42bf8281048e 0x48c1ce88110c96 0x8d42d644298c5a)) (q (w 0x192a2d6c4bd0c8a 0x15842d686db9046 0x194c1b0865907ae 0x18b4091836d0caa) (w 0x199c31a83670852 0x15dc195878c86cf 0x1ac4185849709f6 0x161c28285cd11de))) (q (q (w 0x185c30886150d9a 0x1b7c2f686530c16 0x199425581af0736 0x642a644298c6a) (w 0xe7c1c786dd0256 0x554336838d04a2 0x2a40e08645037e 0x179c23a847307ae)) (q (w 0x2a61b086590c6a 0x70432286c90cd9 0x19641eb86350152 0x186431686bf06c2) (w 0x194c1b0865907ae 0x10a41b686550cca 0x5b2054c3670cce 0xc9c31e416d853e)))) (q (q (q (w 0xe363f5868086cf 0x196a214c3a709c1 0x1072054c64f0152 0xdc224bc29f0dfa) (w 0x190a1b8c3330086 0x138626d88ef08e6 0x1bda1b8c3710151 0x1c140544577893a)) (q (w 0x6060ee81808b5b 0x190e014863d885e 0xc1c25984b51181 0x190c32f87551042) (w 0x8dc39c83d700a2 0x171c30f88090c96 0x1d2c31685b50b72 0x23c36f83d70a9e))) (q (q (w 0x84c1b885ad0102 0x1daa183c3330152 0xa6c2704371848e 0xc2c1b887ab0aee) (w 0x194c36685050b9a 0x184430a8091056e 0x17b432c86df0c16 0x1994255839b035e)) (q (w 0x2ba14dc0a9060e 0x13a057c0230276 0x1ec057820304be 0x4ac47e40af8426) (w 0x222101c4730dba 0x1d407880c10dd2 0x165c10e834f07a6 0x7c431286230ae6))))) (q (q (q (q (w 0x192c25b824d1012 0x2a404b80cf015e 0x11cc43b40af87ae 0x30612786dd113a) (w 0x7440fe815f09e9 0x16742af80fd0172 0x12cc23a82e30dba 0x13743a284df0506)) (q (w 0x30205cc56d0b0e 0x48417680b904a2 0x16fc2da85c70722 0xf5c1ff82b3069e) (w 0x5a421540b98246 0xbb4060c2e30a96 0x16ec2da85230b8e 0x82425984b508ea))) (q (q (w 0xf5c15984dd09be 0x84c0b5871d0246 0x11cc0d2842c81fb 0x149429485890a3a) (w 0x11cc06042098112 0x25c10480450bce 0x1e0a022c2b302d6 0xcbc022828304a2)) (q (w 0xf4c1a4812105da 0x165c2e68523069e 0x189431186210b0e 0xf5c159809701fa) (w 0x2bc31680458246 0xdb432982b30152 0x2be32a83610cb2 0xd3c2dc861f0171)))) (q (q (q (w 0x80a05cc2b307ae 0x23bc179838f04a2 0x1d442f687ab11f6 0x18b435586650956) (w 0x187c404864b0172 0x16d42dc86950b8e 0x2bc040834f0b6e 0x194c32c82b307ae)) (q (w 0xa6c32a836d06c2 0x238a054c0a902d6 0x2be2da8349093a 0x2ba054c0a90c9d) (w 0x2a432d40af8d9a 0x188c2cb86a88153 0x5ea060c8090566 0x2a433340fd83aa))) (q (q (w 0x48630286f08153 0x9b431a864b02b6 0x4bc09d804f041a 0x2a404880b1021e) (w 0x754169877a83ab 0x1dea0eac0a91166 0x124c32f42038562 0x9b431a864b0c1a)) (q (w 0xb3410681b10366 0x2440548359082e 0x161c378864a8413 0xb8418283fd0ba2) (w 0xf441f782e5055e 0x13c106826d06ae 0x2c4087812f0276 0x2a445980910666)))))) (q (q (q (q (q (w 0x109436584de84bf 0x654247863308de 0xfbc1c180e101c6 0xb4431883d10e9a) (w 0x83412381b10366 0xd6420b8209059a 0x22cc12f80ad0122 0x4341ab40ad8152)) (q (w 0x75410180ad041a 0xa02056c0a90122 0xe742bc857f0f2a 0x244056862d0246) (w 0x145432240ad8cb2 0xacc35481970b6a 0x9403280690ca6 0x9b4027813b0162))) (q (q (w 0xccc31a849b04de 0x2a42fe864b041a 0x153c3164025815a 0x2b41eb8333004a) (w 0x192c1548222804b 0x202433286350c5a 0x171c30f86d1035e 0x16fc2da85b90b0e)) (q (w 0x9404082010696 0x9605683d7064e 0x13ea032c7af09b9 0x1d142cd88ef07b2) (w 0x7e40ff8009093e 0x1b3429c867301aa 0x13c2be857f00a2 0x91c137826d0502)))) (q (q (q (w 0x261ce820d0246 0x18b2012c0250c9d 0x9405286070012 0x189403240098c6a) (w 0x9342fe88350cb2 0x2a4004864b096e 0x263278025014a 0x2c2012c06307f9)) (q (w 0xe0c16383ef0202 0xadc1ab8343068a 0x1a6048806586b2 0x12f437289470b45) (w 0xd0414c888a815b 0xf5c1fc80b18716 0x173432c86550246 0x2b42bf85850dde))) (q (q (w 0x386038862d0246 0x2432a86350152 0x18d443c81048203 0x41632a862d0956) (w 0x43642f88990c2d 0x1940808665020a 0x2432a86350152 0x185c2b6889080cb)) (q (w 0x18d40e086450e1e 0x2c42f641058c5a 0x2c630e86ef0d2a 0x1994082c10d0209) (w 0x18d403280910202 0x2b644780ac80cb 0x7fc0fc81c91185 0x15b447786b1050e))))) (q (q (q (q (w 0x182c30b86cd0b0e 0x2b433284ab10be 0x1ec056c62d0246 0x2432a863500ca) (w 0x12f449d834280cb 0x1a432c41018caa 0x20e42be86cd1012 0x192c12686550202)) (q (w 0x196405888088203 0x2a4080866500d2 0x1962086c64b0caa 0x1b3440484dd0f5e) (w 0x1ec31688390afa 0x12dc126810d014a 0x18d432a80650c96 0x2632780090152))) (q (q (w 0x1912032c1bf0be9 0x16d428a80a58382 0x18b430380810e96 0x19541eb86350a9e) (w 0x436004875f0cb2 0x11c3a384730c11 0x4ac2b784db11de 0x20442b18625022e)) (q (w 0x1a6c41a81f107ea 0x192c12684b70c6a 0xccc070410d821a 0x243af8635021a) (w 0x41431a40e18152 0x18d2070c0e10cca 0x434070807b015a 0x4040588664815b)))) (q (q (q (w 0x1a432c88090666 0x1962034c64b0152 0x1ec316875f0b86 0x18d4325824d00d2) (w 0x26004810d015a 0x193a034c3a10e85 0x1b6414340098012 0x2b643186b90502)) (q (w 0x2b2058c1f303f1 0x2432d40e18fea 0x161c2b680e08013 0x41619182de8203) (w 0x1b34339874503ed 0x436140857d0afe 0x4ae36686c90ea9 0x2be2da88ff015d))) (q (q (w 0xe320cac49f0f81 0x154096419783e2 0x9441278587050e 0x115437a85d90c2e) (w 0x15625581bf0e1e 0x19dc2b785810dcd 0x192a0d8c6810ac6 0x30632986550182)) (q (w 0x18b405c80810089 0x19c2022c16b0ca6 0x774322804f08be 0x8dc32f81610e82) (w 0x3041ff88270fd2 0x84c32986590caa 0x2a415b877b0e46 0x11432c40b98012))))))) (q (q (q (q (q (q (w 0x2a415b877b0172 0x190c32f40458012 0x84c11b86c30e82 0x7c428d88088173) (w 0xc9c05c864b096e 0x10c39186590caa 0x2e600480450152 0x412060c0430011)) (q (w 0x1ee43224105885e 0x197c09585d30b7a 0x4ae3f4804f020a 0x7f428c816509e5) (w 0xff405d81a300c6 0xa0c10e8747065e 0x15b42b985170b9a 0x189430e86230b0e))) (q (q (w 0x12dc12681f11012 0x48c1eb812b0c96 0x191411a871e80c7 0x1c1404780628257) (w 0x30415c86590c5a 0x84c02280290172 0x1942022c0a90012 0x114327406388de)) (q (w 0xacc3218652808b 0x165c3a8834f121e 0x202430e86230d2a 0x4ec02787e90c96) (w 0x23c04083d70426 0x1cba05cc6650e0a 0xacc123834f0d82 0x2d401486530faa)))) (q (q (q (w 0x1ec1eb82130172 0x1c1404081af0caa 0x186431640b58cca 0x10c32c83d7016a) (w 0x11400480a90cca 0x257c26640098c9e 0x26004865a8087 0x116382808f0301)) (q (w 0x199a054c16103fd 0x12c40cb40098012 0x2e64688518816b 0x17b2012c05f0049) (w 0x47c14240c18d32 0x217422d41818392 0x6ce19587a4835f 0x1d820eac30505ad))) (q (q (w 0xcac04541f7847e 0xe84060408b864e 0x22a40ff42018246 0x826089820389f6) (w 0x30a12fc5710e8d 0x7cc0d9426d8a6e 0xf5c293808d0367 0xa1c3bc83f911b6)) (q (w 0x14b42e486b10d46 0x195409485790afe 0x23600486270cb6 0x18b2137c2a70671) (w 0x2341c5839d0e5a 0x195409488110c96 0x23600486270cb6 0x23432d87c90cc9))))) (q (q (q (q (w 0x19cc3c3408d8caa 0xa1623184d08507 0x74214dc2a50679 0x1ed40ff41d18aba) (w 0x160433542a983f2 0xabe34d824d0cee 0x9f2163c1611205 0xb460df81550e2e)) (q (w 0x17b442c88bd119d 0x1b5433b81250c22 0x20fa169c4ab03fe 0x19cc3a181f90726) (w 0xe4c30885ec85af 0x216c46286dd0cee 0x113c22082d70afe 0x15b442d88c485bf))) (q (q (w 0xb7c3a886170b0e 0x1622169c2d302b2 0x146417984370726 0x216c3a885ed022a) (w 0x184426d828110c6 0x158c33b86cd0b02 0xe9c06042df8956 0x11cc0b282d68183)) (q (w 0x1b343a184db0746 0xb86255857d0afe 0x1b5a176c1f30bf5 0xa9c2cd4305888e) (w 0xc2e046864e860f 0x18b2191c8370f15 0xd8632583458382 0x134c13d83330615)))) (q (q (q (w 0xdc6092851886db 0xc121c6c1bf0bb1 0x11543c84305836e 0x11340f143d38e1e) (w 0xe4c261415782ae 0xfbe193892483c7 0x116014842f0089 0x10921fac42f0dc5)) (q (w 0xf7433a443789aa 0x16d405785fb069a 0x10dc057434d864e 0x15240b440af8d1a) (w 0xd3421588ef0a52 0xd36159868d0d9a 0x13221fac2b907e9 0x1664173842b8782))) (q (q (w 0x4c007880a886f 0x1aca007c03302c6 0x58e25581010c2e 0x1124220c68703fd) (w 0x24ac0b4445b82b6 0xa1c128812c8937 0x13460e588631096 0x30226ac6970d65)) (q (w 0x22f416b40c18236 0x14c404e42d78d2a 0x1d2415082d689bf 0xb5a150c6130746) (w 0x17c42a8817702b2 0x18402c84850bf2 0xdb41f9828709a2 0x72c369844f02c6)))))) (q (q (q (q (q (w 0x93c12882d280b3 0x342cd41598396 0x14140fc873f05a7 0x130c30b86110ada) (w 0x1416b444f8726 0x1f6a268c2870afe 0x4b2227c393089e 0xa0423880ef039e)) (q (w 0x161c26d87ab04fe 0x12ac30586170d9a 0x138608a885488e3 0x107228ac0ef0259) (w 0x12ac26186110bae 0x110c41d86dc8a37 0x1a1c3b4824f04a2 0x56c0ff856b05be))) (q (q (w 0xb7e30983930746 0x245228ec3c50e59 0xf041424529878a 0x15260c584648a63) (w 0x1196265890108c9 0x152e3db86cb1161 0x136a2a7c54702d1 0x1a3436687f70936)) (q (w 0x241430581cf037a 0x11bc22484ab0ea2 0x73c0de82088937 0x161c2b6827f0502) (w 0xa941d2833a8413 0x73c0de81130dba 0x19dc2c0827f0502 0x127425984b503f2)))) (q (q (q (w 0x16cc31287b7093e 0x4541b841138412 0x1c3c0b087d88677 0x15760f887ec86e3) (w 0x126a2afc45f006d 0x15ce23788ed0396 0x208424283c30ff1 0x1b342a087e105ce)) (q (w 0x19142be85830466 0x12ac237845100b2 0x58c316813f0396 0x91c325862706da) (w 0x16631a8159049a 0x21641c987f50b39 0x11b433986950bda 0x12ac42586370afe))) (q (q (w 0x16632f80590c6a 0x12d409fc49d0645 0x16433241598966 0xc8e0b5849a80b3) (w 0x109c0b488330671 0xc9c0fc81ff03e6 0x166191805888a3 0x82630b820908e1)) (q (w 0x826104890f0ea1 0x27202cc0590cbd 0xbbc44e43238236 0x16602c866488e3) (w 0xdb41f98107061d 0x135c2fc85e90396 0x16cc193834b05de 0x93c28385a50b7e))))) (q (q (q (q (w 0x1f5c32c410784a2 0x47c0808247020e 0x11c2083c1cb050e 0x22c176430f893a) (w 0x47c18781070112 0x2b414385630a4e 0x72c128824f01c2 0x223c31381010b66)) (q (w 0x22e486862c8113 0x93432582470112 0x2b649786448113 0xb4c0fc40e1838e) (w 0xc1c2fd410783fe 0xbb619c81070ac6 0xbb42d9856d0405 0xe943d242ed864e))) (q (q (w 0x93c176849f113a 0xbb6406832704a2 0xa1a031c0630c89 0xbb40e78307823e) (w 0xbb6123876b0cb2 0x1a34339867d08a1 0x93c176857d0afe 0x91c237876b0cb2)) (q (w 0x70403142ed8c6a 0x192c04482ed0c5a 0x22612680590c4e 0x2a2176c2170409) (w 0xc3e335857f0ce6 0x1dfa089c0890225 0x9c082434b8952 0xe9625483ee820b)))) (q (q (q (w 0x3a0cbc01f032d 0x7c455400f8546 0x566255815887df 0x163a15ec3c50579) (w 0x126415a4451803e 0x2d600f80b4856b 0xad20abc1c302ad 0x17c28a42b5864e)) (q (w 0x44a238c28104fe 0x15c4074411388fa 0x11c425b81f109ba 0xc3c322412d825a) (w 0x12f4316819d061f 0x44c23e808900b2 0xa04096864a833b 0x67413f81cf037a))) (q (q (w 0x2241b683f30226 0x1a6c325408988fa 0x674044857f0ce6 0x105c16c4089894a) (w 0x11f400f80588227 0x4b61b182b680b3 0x3820cec5130c69 0x46c1438059048e)) (q (w 0x22408d82810112 0x3541ca80c281c3 0x14dc406803101a2 0x944058811b0552) (w 0x16410c8247015a 0x3842bf86730a72 0x7e424f87b70112 0x15f42bf86cd0ce6)))))))) (q (q (q (q (q (q (q (w 0x1d4253403181c2 0x22c02c40ad81e2 0xc3a02cc2470062 0x164018862d0382) (w 0xc4126864a8063 0xcec236855280b3 0x1b343a3882b09b6 0xabc0f885630ade)) (q (w 0x192c34d8811096e 0x7c02c80310112 0x16639281768063 0x19e2044c4a50935) (w 0x23a2045c89b0b32 0x16040c040e182b6 0x23bc22986770b22 0x205c1ea81ff0f56))) (q (q (w 0x4042ee86170c4a 0x15120c0c4ab003e 0xd2c477832f0fbe 0x1a3436685fb0bae) (w 0x7c400f860b0c22 0xd2c47781688433 0x128a0b4c68d0d9a 0x15ec43d80bd0fe2)) (q (w 0x151c0b485d30fbe 0x7c400f87710b3a 0x8643a8845307aa 0x11cc48b41698956) (w 0x1094160805d02ce 0xf7434685950696 0xe942e985db07b6 0xc9c0b6841d092e)))) (q (q (q (w 0x194c32c82b3053e 0x7d20b6c36f06ca 0x58c43c862d0362 0x189c00483f30956) (w 0x7c32a84d304f6 0x12dc0cb416382b6 0x133c298893e8433 0x86432582c1846a)) (q (w 0x440bb81bf0c8a 0x196415c832705b2 0x1954018865f063e 0x134c13d86270012) (w 0x143c35c4219803e 0x834123827d023e 0x6fc0bb817302ce 0x6ba0b9c62d0c8a))) (q (q (w 0x87410d80bf0872 0x192c12684b703e2 0x19940b9818b006e 0x244316843d0062) (w 0x194c10c87210c4e 0x10f414c82a5053e 0x16040ae8817083a 0x19dc2b785030d06)) (q (w 0x19940ff85630ad2 0x5b4018865f02c6 0x2432a863502b6 0x189c00f84d304f6) (w 0x7c057834c806f 0x143400e40af8566 0xb0c02e884f0fbe 0x2bc2c985a90ba6))))) (q (q (q (q (w 0x196414f801d8566 0x241b783650ca6 0x195400f84d304f6 0x189c01b821302d6) (w 0x1dec00e865880bb 0x195432982b7053e 0x189c01b821302d6 0xdc109804500ba)) (q (w 0x1954018865f0c4e 0xde22f8528803b 0xdbc014876b07e9 0x116109804480bb) (w 0x15440808059050d 0x16612782510b0e 0x1b7400c811f0a99 0x1f642f640198ee2))) (q (q (w 0xf544308018815f 0x4041cb83a90c2e 0x2bc1a2824f04a2 0x199425588790c8a) (w 0x93432586350ca6 0xadc46b86588033 0x2be00e86270302 0x2bc31681b11295)) (q (w 0x241f988790c8a 0x7c269827b0c4e 0x6431a86650956 0x167429283508033) (w 0x1e4c2cd84f30886 0x182c14e82a303e6 0x2be2f6851b02a6 0x91c00c87d50c4d)))) (q (q (q (w 0x47e15b88d68033 0x9fc140805f0b21 0x1b342c087ab11de 0xf540ff85630cee) (w 0xacc05783a90fb2 0x197a02fc4ab003e 0x17c32c40af8412 0x1994313801d023e)) (q (w 0x24a200cc0190ca6 0x7c00483bf06d6 0x189c00c862d00bf 0x6600e84d304f6) (w 0xa020b1c1c9060d 0x230436e87ab01de 0x19dc2c0886302c6 0xbcc00f83d503fe))) (q (q (w 0x18943a884c30ee2 0x199425581010c2e 0x15405240ef8c6a 0x3bc31681b10c96) (w 0x189c00483f30c6a 0x199400f84d304f6 0x174044865e80ab 0x134c13d8009048e)) (q (w 0x176313816b003e 0x189c00483f3015d 0x199400f84d304f6 0x189c332805d008a) (w 0x229a00cc01900aa 0x189c004804586d6 0x7400f84d304f6 0x75420e40558032)))))) (q (q (q (q (q (w 0x8a421988b5090a 0x17a42ee847d09a6 0x72c02c805d8bf2 0x189c004836b07e6) (w 0x7400f84d304f6 0x67202cc0550c6a 0x250c3708235021e 0x641de80590cbe)) (q (w 0x134c13d86270012 0x192c02a801d003e 0x161c02e4059849a 0x9ec004836b1096) (w 0x189c00e801f09a6 0x16402a86350396 0x43c1e8810c80bb 0x197c18f86e10812))) (q (q (w 0x641de836b00ba 0x134c13d86270012 0x16402a801d003e 0x16609b80b28033) (w 0x84c02c80fd00c5 0x134c13d800906d6 0x189c014801d003e 0x16431e865f00bb)) (q (w 0x6410980550052 0x134c13d800906d6 0x66313801d003e 0x640ad80890cc9) (w 0x47c2a5865880ab 0x93432584b70ca6 0xef415689310c96 0xdac0b0864500aa)))) (q (q (q (w 0x134c13d8009003a 0x15600c8627003e 0x1540ad805d0c69 0x244400c40558032) (w 0x19142e0862680b3 0x17602c801902c2 0x17c32c81690c59 0x134c13d801d023e)) (q (w 0x5ac32986650c4e 0x174325824d00b2 0x10bc0f0817e80b3 0x58431a86450052) (w 0x197c00c862702b6 0x1c52014c05900aa 0xc7c02cc645085e 0x56c02281610c6a))) (q (q (w 0x6402a865f0052 0x189c00f8009003a 0x1082004c4d304f6 0xeaa00cc29d08a6) (w 0x1f040a9844306fa 0x166c3f5401d8942 0x2142014c01f03fe 0x72022c31908c2)) (q (w 0x46c4a9405588a6 0x185c3b888c080bb 0x17e48181010392 0x7fc01480550d0d) (w 0x5c0e8880d1206 0x93c12884ab0026 0x1e6a014c3d30112 0x93c40d880d0b36))))) (q (q (q (q (w 0x1a3447a834880ab 0x1e7429584a10b6a 0x15ea031c01f0146 0x1d441ea877103e6) (w 0x226339869503f2 0x59408d82810afe 0x15400b8062815f 0x118424a40558566)) (q (w 0x2260b280888167 0xa1c04c801703a1 0x3be044857f0a5a 0x15b442d87f51019) (w 0x46c40840fd8b0e 0x43626f885e8203 0x47e28385a50625 0x25c13d824705d9))) (q (q (w 0xd120b1c00902a7 0xe34322815b00ba 0x2431a866502c6 0x18c009805482c7) (w 0x19141a282b30236 0x4e32c800906e2 0x256a02ac0af00b9 0xdc405240638466)) (q (w 0x4c057c0550c5a 0x4e33286530012 0xdc432284290689 0x46c01480a082d3) (w 0x93c128811b01de 0xd1400f857306e2 0x19541ae83590102 0xfcc32982b702d2)))) (q (q (q (w 0xdc4322801302d6 0xa6004866502c6 0x199401480af0011 0x40400e81968053) (w 0x12ac0ad858d0032 0x199432986350012 0x66014864b07e6 0x6a40d1825f09b5)) (q (w 0x234c30b401d83a2 0x23a40de875102ca 0x9fc092801d0892 0xdc400ec6f11062) (w 0x12ac00f85f703e2 0x640b580a1849a 0x2433280290c96 0x1604297876c8033))) (q (q (w 0x58c325824d0d46 0x2431a80190cb6 0xadc1ad40298ca6 0x156408683d10102) (w 0x4c1b88645068a 0x6432d81290cca 0x28432540138012 0x5ac33280090026)) (q (w 0x23bc0e840138052 0xafc20e40198f6e 0x15a42e6868307fa 0xf5c2ea81ff0ad6) (w 0x2860e382c68053 0x584322845f0581 0xcd42d9856d03fe 0x4c01883270cbe))))))) (q (q (q (q (q (q (w 0x1a0c4a840af8ca6 0x19140b081ff0ad2 0x19544418013046a 0x2be0098659015e) (w 0x19140b086050cd5 0x4c080862d047e 0x1a6a077c24d0012 0x1062086c3270d6a)) (q (w 0x160410d827f031a 0x15a433b856f0d06 0x19140b086810ac6 0x4c080862d047e) (w 0x7c425b824d0012 0x1f7c22b887a8203 0x15a43418419032e 0x86c0c281610d02))) (q (q (w 0x58434085630ade 0x196432581f10c8a 0x3bc32f88d90ca6 0x43432a84b7049a) (w 0x194c32c80af0c96 0x2be00989430026 0x1914014c1610051 0x4a401440ef846a)) (q (w 0x2432c80af0cb6 0x12f41ff85670ca6 0x134c1aa827b0616 0x2bc32d812901de) (w 0x2400986530cb2 0x2bc32d81290db6 0x231a014c6590012 0x8dc322862d02aa)))) (q (q (q (w 0x60c25340af846a 0x27c11f80750c8a 0x1da4316821b043a 0x46c08a81250ade) (w 0x1a6c3ce85630ad6 0x192c12684b703e2 0xd1c009801b015e 0x2be00486530052)) (q (w 0x8d4322816100f1 0x1e600986550ca6 0xca420f84570759 0x58414f8335067a) (w 0x62c0c28241019e 0xfcc32a8653097a 0x68c0e840ef8c96 0x2ec3ce827d002e))) (q (q (w 0x191411f862d0236 0x160410e821b01de 0x19dc2b7869d0d06 0x1a6c2b1856b0ad2) (w 0x192c12684b703e2 0xc2c01880af00f2 0x4c269827b0caa 0x5e004801f0ca6)) (q (w 0x106203cc35d114d 0x71405680d1031e 0x1a8c481809d049e 0x1a0c2c080790cb6) (w 0x15a433b87690a7a 0xd1c0b081ff0ad6 0x8d432280170052 0x4c11b862d0236))))) (q (q (q (q (w 0x40432540178012 0x250c1854017802e 0x7c00984d304f6 0x5c38f4029802e) (w 0x17a009c0130052 0x73c101401788a6 0x154143889f04a2 0x185c2b685870236)) (q (w 0x5a014c4ab0a66 0x1c4a00bc75107aa 0x217a02fc31f020a 0x15c37640798fb2) (w 0x15b429f88c510ca 0x1e430b81650b0e 0x200416e40af90be 0x30e06180d081df))) (q (q (w 0x352080c23700f9 0xaac173410580ae 0x94409480ae821b 0x18c32540af849e) (w 0x80a031c247049a 0x15b429f8287020a 0x1acc1d386170b0e 0xfc0cd41638236)) (q (w 0x58c31680630466 0x934128824f0c96 0xdc432281e10956 0xb7c31a80310cbe) (w 0x22ba031c009003e 0x58e00f857f05c2 0x49432585eb0031 0xa0413f80a5022a)))) (q (q (q (w 0x18c060862d02c6 0x7c16f83710956 0x6632a86650012 0x13ec30b856d0551) (w 0x45409281b7060a 0x1baa031c28104fe 0x5a060c1ff001a 0x240ad80fd0c2e)) (q (w 0xe5c2cd826c802f 0x354068816503e6 0x15b429f81ff03f2 0x53c026847a81a3) (w 0x11a426c83d10816 0x1d441c5843d091e 0x34430b86250bda 0x9ec0e8805100ae))) (q (q (w 0x7c255809709a6 0x4c217831f0236 0x18b4014865f03c2 0x18d400483710c8a) (w 0x240c044857e8053 0x46c00b8029050e 0x93c32581c10c5a 0x641b4824d04a2)) (q (w 0x19941b886450026 0x21ac20540178012 0x4842b1810f0d9a 0xefc0e0864b0d4e) (w 0x17432f862d063e 0x641b4815b01c2 0xdc4322801f0026 0x6600b80090cca)))))) (q (q (q (w 0x192c2fb81f10039 0x6402a862d0382 0x191400f84ab002e 0x5e004866506e2) (w 0x196c12680af06c1 0x19941b88645002e 0x17dc1b040198012 0x191400c82810402)) (q (w 0x196c094866506e2 0x1aba00bc009002e 0x15ac0e2869d04de 0x142c0ff8903118e) (w 0xb9a00cc11b02c2 0x8d429884cf0fa2 0x1f842cc401d88be 0x18b4014c23711ce))) (q (q (w 0x192c00e86450032 0x91c1268251049e 0x197c00982bb0012 0x18d200cc0170062) (w 0x1560ad816100b2 0x137408783d11081 0x1a742c081590502 0x15ac33b83c50d9a)) (q (w 0x1740ff862d0ac6 0x1964193801900aa 0x2341f9831f06c6 0x24269827b003e) (w 0xc432f80170026 0x198caa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12545173140937447743538),(2,292760366205837317),(4,8523358232),(7,328787513756033029),(9,13422813249),(11,16912474177),(12,119311239733313),(14,9335137992515039748269),(15,119),(16,2656511300495948718084),(18,1585320401456996369),(20,9335137992515039748253),(24,69826572361793),(26,2190723092093302373044876547956761),(27,1139543211976794269),(33,139102516773052),(34,72846082657519208192385181),(35,222654191878160),(42,1139543210836172837),(46,292768063055699993),(47,40047557459940318993382022675451576472),(49,792319407395262575674837540889),(50,1333101226849804296),(52,229256563793949),(53,1044950024864473233),(54,16980353052),(56,139102516633757),(60,572025878662643741),(65,1556503),(69,9335137992516784791700),(70,76775054641742657115570241),(80,508942495040905241),(82,12550643756),(83,6789194545579070529687),(84,2523181),(85,92369782481033),(86,387334858533429264),(88,2523155),(89,8892375593004521881773),(90,68724980146212),(92,37782843009601082367393808),(96,1531393203935813637),(97,5760902552822202262649451906744332),(100,105015843979419),(102,122610177753243),(116,96725650673923516201844767),(119,107602958207840231500087332),(127,12819243169),(128,1139514622124163221),(129,1148535565274251415),(130,10478164991972926005265),(131,26644742213),(132,1507487),(134,119861063262405),(137,534852968530387177594783252633),(143,33853465088905123471802384),(144,571992890763673632),(147,1261061224729354257),(149,139102516633644),(150,123709622509767),(154,106114550341785),(159,841836707952843116911469961244),(163,68727664902180),(168,1008911880453062808),(169,92363339325465),(171,69826572034089),(172,12544357994901579407388),(174,195718774333445),(188,128105856704649),(195,119686976898087566174306320),(201,139102985273385),(202,8255275044),(206,94569274810400),(217,6174711827),(224,12550774941),(232,33851730937318615227285520),(233,33852284353152725176008720),(238,132503030800542),(241,1711436586065551445),(244,139101174309021),(250,10536566828),(251,1139543211641249949),(259,864795593335308438),(261,104465953972377),(277,17114292378),(299,520012603719168191003018890156446969184297),(302,106115691405456),(313,140200551866512),(321,229254349103140),(322,1139531665762648237),(326,869297544030847129),(333,186923151433805),(336,1878069771674230857),(340,26644742189),(343,572019279445581869),(346,108203030202521572654776324),(350,626470204172349419762400739485),(359,1049460773398061206),(360,292768063659778080),(361,218257689042981),(363,15385147569555299205124),(369,222658218901580),(375,186922681647181),(376,132507057733676),(382,1139531666501050568),(385,140202833592406),(392,139104060399829),(401,1261043631738003478),(408,14757800630218742456338),(435,47834460659753),(445,15238541878790879404061),(448,124826092304153396034289690),(456,12987079838376621506589),(466,1540282755446382665),(490,25502392427),(503,4612235508165166907442),(507,17114292374),(522,20669866003),(529,140202833707198),(533,139104060448973),(539,139104395993306),(544,884772),(546,195720250761257),(547,208915598762029),(551,1787997779730849877),(552,14647210237768226865156),(557,8389533737),(562,139104328581292),(565,886400735498681953757652303888),(575,62128246136905),(595,3173047162755119988752),(607,14021056788619290443861),(616,309519165112037983838619828249),(618,1445724208050642973),(624,1783461189653897241),(631,1148548761964437694),(632,33853834064321745101848592),(634,26642366468),(635,5760432131376070397026230587228164),(636,220459195646028),(637,217706389553168),(638,224853215133712),(639,1261042532427751449),(640,563003285440069668),(641,3481897),(642,3449173),(644,3547417),(645,35737148137504),(648,47189460020233977692099516740254433284),(651,1878068122742308914),(652,215507366297616),(654,139103321940125),(655,3481929),(656,5704810537),(657,3481959),(663,3449113),(666,3219739),(668,3416349),(670,3514653),(671,3547421),(673,68725651234861),(676,131957301805101),(679,218256145448999),(683,140199075192976),(684,4686035998008269864989),(685,3547437),(686,67078128812091),(687,139104395681965),(688,436884901003075613),(690,35738087718944),(691,9335011871380078460972),(694,3547445),(695,3383611),(700,27985150037),(707,3547457),(709,869298094524965024),(710,5704851497),(716,139104396091610),(718,217710416576588),(719,1441187618107891729),(720,120409476784285),(723,72845197015620544632070284),(725,37782068178780597851987990),(728,7248166953),(730,3383639),(732,3449175),(738,37783101318059661837344798),(742,3514721),(743,8892344074404938121361),(746,19793356988424),(747,3449189),(751,196270745305158),(753,3449191),(754,10478313637151122890778),(757,3137595),(759,115462746521900391355113497),(765,1860053724232826930),(767,195720653414441),(768,195720317870121),(769,17833316239953692046000132),(772,1819512526661320747),(775,186923151433747),(777,8389361749),(781,1139541012483276844),(789,1139527259594784796),(796,37782916796572980434305056),(806,62129789337645),(816,572019282331172905),(817,23958347812),(820,59377587658788),(821,1441214007528112173),(823,123706736386205),(825,3416373),(827,3449141),(828,139104060448981),(829,477431043624943620),(830,3416405),(831,1148522921024913564),(832,20670013476),(833,3481957),(834,7248240681),(835,20737523748),(836,207182076741550084),(837,1607853794636169308),(838,3383655),(839,8191345281054069211292),(840,828759099802067089),(841,8892344075504718184593),(842,3416445),(845,2523195),(846,3514709),(847,3121461),(848,563017030879117371),(849,1441205211435089945),(850,20669939753),(851,20670013481),(854,12987070831177568067609),(855,21762362033678585266511876),(859,17114579137),(861,40134926139417),(862,7248240685),(866,12987079838376689066016),(867,7248240676),(870,3383679),(871,11585253403306211369010),(872,12986944728738130567197),(874,35737349423136),(878,3911115109377417396240),(879,119310501748822),(880,8892344074404737130656),(882,1441187617906696224),(885,186922815889476),(886,10478313637148908298252),(887,3416421),(889,106114751733918),(892,106114617516182),(893,12986944727638283100185),(895,1613860),(896,4563812388),(897,1044931332428603528),(899,563017030879117380),(900,229256563794005),(901,563003285440110633),(902,208915598639163),(904,16980279493),(908,140200283406486),(909,3136315815190006538245),(911,16980287676),(915,139103321948317),(916,2334756),(917,140200350539951),(918,139102986395805),(920,140202833797310),(921,1148541614333411414),(922,16980344941),(923,12617998511),(925,102815948316816),(926,1139543209493790893),(929,27985420380),(931,11585127269531094761514),(932,27985092676),(935,169882936098924),(937,387326062171930628),(939,1013430327178879174),(940,122607426191521),(941,4648863265240255807504),(942,106115490078874),(943,14429913241),(945,169328750469161),(946,20738580516),(947,1139543211641413805),(948,3514649),(951,1860056473011896379),(953,186922815889481),(954,195718774595620),(955,1531277205324767261),(958,106114751766686),(960,4612235516961729716306),(964,195720318197833),(967,20669939717),(968,25569361956),(971,1139532766214004890),(972,139102986403949),(974,27489938382856),(975,162730942472200),(977,869295894763413661),(978,50583239802930),(979,139104395952333),(982,1085478023464296593),(984,881483433638658703295375048740),(988,23891681325),(989,122060287959193),(991,17114325136),(993,68726725247012),(994,12953575568),(995,15906611418),(996,8389402709),(997,208915598639149),(998,186923151450197),(999,1085498365838729361),(1001,17114300603),(1006,106115624018070),(1009,132503030833310),(1011,9408924968811891450057),(1015,140202833830078),(1018,26644742185),(1021,1837526928593756245),(1023,186923487027285),(1025,1720444884227702843),(1027,35666780058375667755196438),(1032,69823350923296),(1033,436884902144073753),(1034,139102986281117),(1035,23891640361),(1036,1531277205459083293),(1037,3209940648153760006148),(1038,14764965929),(1039,195720653922340),(1040,1720444884832100446),(1042,1139516820946264224),(1044,210564396466246),(1045,14093884494345543311407),(1046,14093884494344469569567),(1047,1441187618846269481),(1052,1441205211435089949),(1054,2523177),(1056,8892344075504718520480),(1057,139104127500461),(1058,1261030437598470161),(1059,8892344075504718553248),(1060,9335119974268373172288),(1061,1441214007528112169),(1065,1837655573198970939),(1069,1441187617638129681),(1074,1441205211434975257),(1076,17114194070),(1078,10478164997470417035289),(1079,169882935468073),(1080,169882935853115),(1081,8389361723),(1086,35738289135648),(1090,1261061223924047894),(1091,169881794805796),(1092,140203840512215),(1094,59376648134692),(1096,20669898793),(1098,196819964059721),(1099,17114726495),(1101,1139531116745236628),(1105,1441214009675620369),(1110,208915733127281),(1116,195721459277865),(1118,208915598811243),(1119,940872212958121492495670321182),(1123,292753768934744072),(1124,22542136057864),(1125,1441205211434917905),(1126,208915598680155),(1134,208927879831597),(1135,1531292598621872157),(1136,28253716516),(1138,229254349119573),(1141,17114292408),(1144,12953542840),(1145,1013431976647172250),(1147,140203840487598),(1148,17114710203),(1152,16980222140),(1153,292760366474305561),(1155,1139531666635063469),(1157,12617998399),(1159,16913399917),(1161,563017031214391337),(1164,12953551035),(1166,1711436585461579853),(1168,8389533755),(1169,309519165997558260570410696731),(1171,12953567401),(1174,139102986395821),(1176,1139540462862295213),(1179,16980353237),(1180,1787976333079535634),(1181,121504357056540),(1185,16980385980),(1188,940872212958121492494395097104),(1189,11611119674),(1190,139102516519069),(1191,16980476117),(1194,1148550412170936464),(1195,140203907539088),(1198,1753207),(1201,15101305045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2295880,get4 s2295880 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2295880 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102402f83df0571 0x10bc24a85990762 0x46c481819d036a 0xc7c04b827b019e) (w 0xac416c401d803a 0xa400e862c80af 0x134c046831f00aa 0x934325801f04f6)) (q (w 0xc432f8019048e 0x2400980170caa 0x12542178634803b 0x1ec2014c1b5037e) (w 0xa431a843d085e 0x5bc31a402985a2 0x12442178469084e 0xa4322845f092a))) (q (q (w 0x231c0da801f0022 0x7400c811b04fa 0x15a434185630d1a 0x1540ff86770b02) (w 0xc432f8013063e 0x9ec2698017011a 0xa60048655003e 0x124c234815909c5)) (q (w 0x9f431a81b5085e 0x191408783d105a2 0xf140fb84130812 0x1a742c080290c5a) (w 0x158c2b586770d9a 0xfcc18f805503fe 0x6400e801f011a 0x5c00984d304f6)))) (q (q (q (w 0x6632a80310cbe 0x226a00ec0270c69 0x24c423182e700fa 0x28440886450c96) (w 0x2408d80cf012e 0x5c00c8369077a 0x221c0ff40298026 0x10f419f829900aa)) (q (w 0xa432f831f0cf2 0x6400983bd06d2 0x2840954029802e 0x5c00c80090cbe) (w 0x21401980c28063 0xe4404e86590d5e 0x4c15d835f118e 0x1da428588110032))) (q (q (w 0x7fc2b585cd0a7a 0x17412885190a6a 0x46c36a81c5036e 0x4041a140558012) (w 0x19140b08055126e 0x6400b8097046a 0x2408d88110c96 0x172014c0290cb6)) (q (w 0x204432581611216 0x159c01480090236 0x192c018847d0052 0x12f4004811b1022) (w 0x1b82014c019002e 0xabc32f808b01be 0x8dc11f864b0c8a 0x4c00c8369002e))))) (q (q (q (q (w 0xa449d862d1286 0x5c00c84bd0666 0x484038864a8027 0x64014862d02c2) (w 0x196c0048129002e 0x205432240098026 0xa4316893b0012 0x5c00c8333097a)) (q (w 0x4e01380728013 0xdc0ff81610c75 0x5e34d86490c52 0x78a00cc2d303fd) (w 0xe8c48e4029895e 0x1904398863e8063 0x15622c84c6806f 0x16632d84ef0cb1))) (q (q (w 0x1ca02ac3a300a9 0x760da81bf003a 0x252009c1dd0025 0xf9c106805d812e) (w 0x22fc2cf405f89d6 0x1c645e80310dba 0x13ac27483e712a9 0x4940e784d080fb)) (q (w 0x201a044c6130746 0x1baa045c0ed01ee 0x15b428281f90032 0x196a046c6170c22) (w 0x2041fb40af8f92 0x34623c84e88187 0x173c1b98013040d 0x1f433783190076)))) (q (q (q (w 0x25c173805d0c5a 0x1cc43f7833304f6 0x13a423b84eb07ce 0x184c1c583a70027) (w 0x252201dc65f048e 0x19dc04e8611022a 0x12841ad81f90102 0x17630983a30726)) (q (w 0x13fa06fc4ad0ab9 0x37c36e40e181da 0x7c004805d0eb6 0x184c1d183930112) (w 0x37e150852d01c2 0xadc06f81a108f1 0x37e1f182bb08fa 0x19dc076c611117d))) (q (q (w 0x12c434d8565089e 0x3f600484fb0eb6 0x1cec2ba82a90c89 0x15fc32582590ce6) (w 0x3f40e782870aca 0x241e1840b021e 0x73c2b2410185d2 0x46c11580fd0c96)) (q (w 0xec080862d0196 0x102a07ec2e905ca 0x8ac06580dd01b2 0x3f4125864b0446) (w 0x11e40d0804b009a 0x11f412382e5062a 0x184403840cb8076 0x153c2ba40718b02)))))) (q (q (q (q (q (w 0x178c34d8259085a 0x7c00480710cee 0xb2c166870281b3 0xe140a782450816) (w 0x192c111822b018e 0x13415880d90496 0xde43ab81a10096 0x9ec04b82e708f2)) (q (w 0x11a423e84bd048e 0x194c1b180cb02d6 0x1361f1803b01be 0x15fa065c02900e1) (w 0x13432c40d98e86 0x54c12383f300b2 0x1c433b869a809b 0x22a02cc0090eb6))) (q (q (w 0x22402c407181f6 0xc9c03886130726 0x11f423c4059803e 0x13427480590342) (w 0x32a01dc2470076 0xfdc325404d8c22 0x226258855c80b3 0x2ca045c0030d5d)) (q (w 0x7fa059c31d03ce 0xec05740cb90de 0x34a01dc0090cce 0xf0c32e40dd873a) (w 0x117421540df8c5e 0x4063f7843681fb 0x13ac1e88083100d 0xf9c04a820c8243)))) (q (q (q (w 0x11741e684c8829f 0xee01d866482a7 0x56612387310cb5 0x15fc33980b10ea5) (w 0x17ea002c005050e 0x6cc2b187fb0972 0x1d6c05881f30656 0x69c02d84fd094e)) (q (w 0x38404e80a3000a 0x1f4a002c01f0012 0x192c31680b1846e 0x19cc2bc869b073a) (w 0x56401d80050a5a 0xee061809c800b 0x196a002c0050cb1 0x91c18180050252))) (q (q (w 0x1c6c02d881a800b 0x192c12481f10aca 0xc9c04e80a30076 0x15d412c403b800a) (w 0x1bac1438019034e 0x19f42c081f90d36 0xec296852f0ce6 0x7c19380710012)) (q (w 0x2541fb4019800a 0x17ea01dc347012e 0x158c2b5869d10a6 0x92434d81f109fa) (w 0x13ac1f3803b0c96 0xc9c03882470cb6 0x4a40928005003e 0x118c26440058032))))) (q (q (q (q (w 0x2b201dc3c10033 0xc8c06980d500a6 0x28c08d85090a7e 0x2433340538a12) (w 0x1e92002c00500e3 0x14bc191409583e2 0x1994384865a813b 0xc401488be815b)) (q (w 0xb9c1e1884681c3 0x21041b9840c82b3 0x1a4c1d9815882c7 0x1a4c4ab41598cde) (w 0x11dc0ac827282d3 0x5a20acc4e709d6 0xa04309810f0716 0x192a0b4c3e3000a))) (q (q (w 0x19cc316869b02b2 0xf8c0b481598afe 0xc6417341698cb2 0x43c206841307c2) (w 0x1430982810716 0x25c0b4834706e6 0xf441d2416d8666 0x15f42da81590ca6)) (q (w 0xce20acc16d02d2 0x13842b68505020e 0x185c308852d00ba 0x3841f182a1037a) (w 0x45413f86590cbe 0x1760028281024a 0x6f4070808d09c1 0x174046c1150cbe)))) (q (q (q (w 0x14140827f0ca6 0xb5c32f405d856e 0x19cc0ff8749001a 0x1742bf87430746) (w 0xb5424a400d82b2 0x1914173804508c2 0x9fc0da862d00c6 0x21041f0831f0826)) (q (w 0xe8c0028281021e 0x116309838b0726 0xe2c32582710025 0x15fc33987430d36) (w 0x252a006c00d008a 0x191402686770d36 0x9fc3358115037a 0xda009c0050502))) (q (q (w 0xb5c138815f0382 0x7fc34d80310c96 0x4c2bf86730d2a 0x23413f401387e6) (w 0xb5a018c0050502 0x15fc339867d0182 0x4c30983a30062 0x36006862d0cbe)) (q (w 0x2ba009c02d00e5 0x103a006c665001a 0xb623b84890cde 0xc6002887d0c95) (w 0x132201bc3990535 0x139c15e83c5005a 0x1c9c39883e304ee 0x1a4a016c3c50992))))))) (q (q (q (q (q (q (w 0x4043df83e10286 0x1161e2815305ce 0x13625c84bb027d 0x195c0f883270bf6) (w 0x12f401680450c92 0x1a7428e83f3003e 0x147400b85630ad6 0x1b3c4794017801a)) (q (w 0x103c18d82e7009a 0x12f439883e30f7e 0x1b72016c3c507e6 0x8740c2818306fe) (w 0x1f34177804d0436 0x4940168659064e 0x71c13e810f022a 0xfcc25e80050c8a))) (q (q (w 0x19dc2b7869d0b02 0x1a6c0f885630ad6 0x147411f80170c96 0x5e316800d0e4e) (w 0xb632381290061 0x19dc2c086a30cb5 0x2c4002802d0d36 0x363168017001a)) (q (w 0xd5a00bc4d50501 0x24e40c3402d825a 0x19f419b860f0652 0x14bc10d886d0646) (w 0x15fc2c0856f0a72 0x12c41d380050afa 0x67c2a186448063 0xada022c1b50c96)))) (q (q (q (w 0x1a3a026c35b059e 0x27429d405d87c6 0xbc02680d50102 0x46c0da8045092a) (w 0xbd4262402f874e 0x14e434a804581aa 0xe9c08d857f0062 0x90c01740318962)) (q (w 0xbe33280cf04f6 0x15bc02981a30435 0x10f4262860b0c2e 0x14018827d005e) (w 0x1441a383a70236 0xbe332864b0962 0x16ac040802d06b5 0x1994006802f0942))) (q (q (w 0xc94398827107c6 0x30c2d5402d92ae 0x343328659064e 0x13da017c65f005a) (w 0x192c2588781031e 0x16c19382e9005e 0xc002858704fa 0x14fc06a85090146)) (q (w 0xe9c32c87cd0b66 0xb4006811b0cca 0x9c4211402f8cbe 0x63c17a84f68063) (w 0xc432584b10f02 0x9f402d8327005e 0x28c00180050b0e 0x16cc29f80d50a12))))) (q (q (q (q (w 0x197c01686590f9a 0x3408d8665074e 0x10dc1d8805c8007 0x3f4018873104f2) (w 0xdcc38882da805b 0x121c24480670812 0x13240b184e70f7e 0x25c1d883e10fde)) (q (w 0x10dc01682b90666 0x34067865f0006 0xb63df807c8007 0xc0a017c11b0241) (w 0x19f432587cd04e2 0xa0400b857f0962 0x46c0028665074e 0xc23e8888802f))) (q (q (w 0x2574017800c8063 0xbe0188659064e 0x17fc05182a70041 0x19f4377852f0dd6) (w 0x201c2bf8581010a 0x11fc0e383d104fa 0xec23c864509ce 0x5c23e811b000a)) (q (w 0xc9c4ae800d0006 0x14413b80310cb2 0xb9a00bc02f0f7e 0x11f400b88f707c2) (w 0xe01782770006 0x14056857f1071 0x88406440178cb6 0x16641f4838909d6)))) (q (q (q (w 0x14b2010c4cd0992 0x44051802f8af2 0xf3c17b830100e6 0x54408d833307d2) (w 0xe7413d80cf012e 0xc32f89570cb6 0x1252018c1b5001a 0xd6c02683770592)) (q (w 0xbc191404d86ae 0x25c199804d0102 0xc0da865b073a 0x10400e402f801a) (w 0x14c2d987770ca6 0x11742448645036e 0xc4273802f08be 0x9ec04b81510236))) (q (q (w 0x255c1a3865b073a 0xc00b865f0042 0x1d4a00ec00d019e 0xc8c07880750016) (w 0x14bc06e80d5067a 0x15fc2c085390cfa 0x141a3801d04fa 0xc32d839d0236)) (q (w 0x21c045401d801a 0xc8c05180d50f12 0x16bc284853f0d06 0x6fc0db81c50b66) (w 0x10f422f86450f9a 0x196c1ce811b0992 0x5e0068003002e 0xfb413c810b0419)))))) (q (q (q (q (q (w 0x25432540218706 0xe7401084eb04e2 0xc9c00680030cb6 0x197c00e8659002e) (w 0x9f4472857e802f 0x1400e8659002e 0xc32d839d0236 0x225c3684017801a)) (q (w 0x11f414085850b9a 0x46c002865b002e 0x1d0a001c00d0006 0x3641404005874e) (w 0xe0018070801b 0x193200bc16509e9 0x1d3c340401d88d2 0x2372010c64b0962))) (q (q (w 0x1a1c0b084550f22 0x1994017c16108aa 0x192a020c6450063 0xdd417e404d8d8e) (w 0x584058804c80a7 0x191402083cb0e6a 0x1ee2026c0030caa 0x195202ec1610cc6)) (q (w 0x258c3f340638e66 0xd1c32a8063056e 0x1c6050865e80c7 0x13242cc83870455) (w 0x19fc12084eb126e 0x195413d80710e3e 0x10431686450006 0x7442b24041809a)))) (q (q (q (w 0x11f40c5895700a2 0xc031865b0252 0x704325824b0492 0x196c094887d0082) (w 0x704325800300c6 0x16c3ce404d8082 0x1040c5856503a2 0x92c12481f108fa)) (q (w 0x10431681c10c96 0x1c60a784ea80b7 0x13941f087cf05cd 0x1c401681430d26) (w 0x16c43e402d877e 0x134016865b0252 0x25c31681c10c96 0xb602080030caa))) (q (q (w 0xc74059817900e5 0x255c1f482e7007a 0xe84006824709d6 0x9ec031865b02a2) (w 0x1ab201ec0cf03c2 0x196c1d087430b92 0xf427583d100be 0x10431a802d0236)) (q (w 0x13612380970006 0x199202dc05f0cb5 0x9c402d404d809a 0x21f4006864b0742) (w 0x18d4016811b007a 0x13404b80030082 0xe3c076402d8cca 0x21cc2b28677073e))))) (q (q (q (q (w 0x704325824b0d36 0x91c32f87310cb6 0x14fc2f2403d8cca 0x1d6c26380f30c2e) (w 0xa1c1fd81bd0902 0x21cc2bf85c91146 0xf4432d83a10e86 0x91c26984eb0e62)) (q (w 0x199432f803d0c5a 0x17141968088807b 0x159433b86110982 0x92c258801f0d36) (w 0x192c0818058809b 0x40c4344059812e 0x197c026805880b7 0xf601e86590cca))) (q (q (w 0x192c33289210cbd 0xf408d862d0382 0x196c1d0800c807b 0x360e083e30c5a) (w 0x13ac006805b01a1 0x25c43e864b04e2 0x104016803d0cca 0x9fc49184c0801b)) (q (w 0x15bc2c08611043a 0x1a6c43985630cee 0x70432581f10962 0x3408d81150c5a) (w 0x1994016865f007a 0x117c4a7400d8082 0x1e5a016c0030caa 0xb9c1f087ef0192)))) (q (q (q (w 0x1c7c11a894d0076 0x24dc00c82e68077 0x106a00cc4eb07d2 0x1abc3418165000e) (w 0x15943ce8569039e 0x10f402982bb0d36 0x46c04b89370992 0x197c0f8894d0c5a)) (q (w 0x192c1258249005a 0x91c00c871f046a 0xc32a800d0076 0xec32d88130082) (w 0x3438f82350c96 0x1e00186550082 0x136a006c2e508cd 0x66129821b035a))) (q (q (w 0xa1a016c0070c4d 0x3d426e403b8246 0x156201ec255043a 0x172c3624041823a) (w 0x7c2ef8816809b 0x1660ca814680a7 0xa5202dc82909c5 0x9943ee405f8f8a)) (q (w 0x2f43014063811e 0x12dc10e87470176 0x1ce00f876e80e3 0x167203ac3870199) (w 0xa622380550052 0x155a02ac1551119 0x81203ec2130d22 0x84c03e81df0f7e)))))))) (q (q (q (q (q (q (q (w 0x136282804c8103 0xa5c14882650de5 0x22e1ce86fa8113 0x1332046c1f1043d) (w 0x5c2ce40958462 0x2860e5803a813b 0x92c12480b90e19 0x2b61cd870c8147)) (q (w 0x2be37982890415 0x2c624f84a10f01 0x19dc34e8611097d 0xe9c05881fd0ad6) (w 0x1061eb80408163 0x12dc129847500b5 0x15a4281879e80b7 0x1be205cc8910036))) (q (q (w 0x29e10a8135014e 0x95a060c4b11225 0x174c2eb86cd0be6 0xda432d40c388de) (w 0x3360a2865a8193 0x196a068c3bd0cb5 0x100432d40d986d6 0x3b60a1865a81c3)) (q (w 0x196a078c3bf0cb5 0xeec32d40f58782 0x40618c865a81fb 0x196a083c3e30cb5) (w 0xf9c32d410b87c2 0x46e1f2865a822b 0x196a090c4030cb5 0xc8432d4125863e)))) (q (q (q (w 0x4fe192865a825b 0x196a0a1c4050cb5 0xd8c32d414586de 0x53e1b2865a828f) (w 0x196a0a8c35d0cb5 0x52c32d4153880e 0x5661d7865a8297 0x196a0afc3b10cb5)) (q (w 0x4e432d416387be 0x4de09b865a8273 0x196a099c1330cb5 0x52432d414d829a) (w 0x596209865a8293 0x196a0b4c4090cb5 0x103c32d416d881a 0x5ce208865a82df))) (q (q (w 0x2220bcc3f3079d 0x12dc01e4089841e 0x6625b8018807b 0xb9a02dc4a900b5) (w 0x13320bfc0f502be 0x1f14147418181a2 0x5b403781688307 0x5b63ac816880df)) (q (w 0x162a013c02702f5 0x70c05c41858f46 0x61e08081648173 0x13a0c6c4b10d41) (w 0x12420c7c139029a 0x51c0b441958fc6 0x66e1ea86dc832f 0x2f605e80bf0cf5))))) (q (q (q (q (w 0x222038c56f00e1 0x13a05fc7c5029a 0x34426440ed81da 0x6760ad844081a3) (w 0x83c0f580bf051d 0x4e4379828e8343 0x68e1078089017e 0x4d20d3c14b0529)) (q (w 0x4940b241a983b6 0x4b40b941ad8192 0x1efc27541af8292 0x6ce0c582408363) (w 0xa634a82a90051 0x4de0a48137009d 0x5ec053802300bd 0x6a405340238426))) (q (q (w 0x84c057802280bf 0x194a011c05f0112 0x4fc218405f8dbe 0x29e09f81648113) (w 0x1f603e81ed0aad 0x5ba044c12d0111 0x199a057c10b02be 0x8c32780090102)) (q (w 0x17432540818c6a 0x199c109864511d6 0x18d4011864f0012 0x1f433340818102) (w 0x197c011864f0012 0x199a03ec6350102 0x1f43138009000e 0x83c08440818c9e)))) (q (q (q (w 0x18d404086f30c6a 0x4b635e864a8213 0x6a6107845511e2 0x91c13388030ccd) (w 0x444410811e836f 0xb0c04d806105d6 0x5ec008805b058a 0x16e4284851f0c3e)) (q (w 0xacc1a785bf0b76 0x10602084b1003e 0x136c21d80470c11 0x1b3401e821b0032) (w 0x7c386860b0ade 0x192c0f886670956 0x3f40ac82e6807b 0x96c123803c808f))) (q (q (w 0xe2c3e2826700a2 0xf6028803c80c3 0xe8431682390309 0xf6322820f007a) (w 0x1a02035c08900d5 0x10c400b84910eca 0x21c0be805b09f6 0xacc020847b010a)) (q (w 0x54406486590ca6 0x1ac0b7816507a2 0x53405f82390c5a 0x199c3258061007a) (w 0x99c131825b00a2 0x191449382470f8a 0x42403e86270352 0x5e31a8081041e)))))) (q (q (q (q (q (w 0x192c32f85eb036d 0x1c42b1403d84b6 0x7c40b081fd001e 0x194c316823b0c8a) (w 0xf43d681e90e3e 0x96c02886670c96 0x83c12387c504ce 0x189c00b89270cca)) (q (w 0x3e31a808100fa 0xcac22184530139 0xfbc38387010652 0x5e2588653053e) (w 0x18b201ec1610e01 0xe6c1d381a10472 0x19143b38665002e 0x194c218829f007a))) (q (q (w 0x1f1410780268083 0x1041c58016804f 0x83c332802702fa 0x5e12d864b03e2) (w 0xf4322823b0e79 0x83c3d68653053e 0x96c32581f10f8a 0x43c482b4804f)) (q (w 0x145c291878f006e 0x18842b6867d0dde 0x68c40186250c3a 0x7c02e86450476) (w 0x197c33384b703e2 0x96c3258017004e 0x1954493824704ce 0x2040848635001e)))) (q (q (q (w 0x3e08187188003 0x132200bc12502d1 0x4fc0b74027878e 0xf63ff867a806f) (w 0x872020c13301d9 0xca433d4051817a 0x5441a9405b8656 0x1ae0b5800080c3)) (q (w 0x1912038c23b0c89 0x8b4322407d8166 0x1be03781b08103 0x1912042c1e50c89) (w 0x4dc0b94087904a 0xb9c07a80de8113 0x2762b488908137 0x9fc2b687630eb5))) (q (q (w 0x161c14381171196 0x21c434040b3837e 0x7941168292817f 0xf5c1ec846a81bf) (w 0x3b62378309061a 0x232044c1250111 0x41c276408d8312 0xb9c07a87a68207)) (q (w 0x4460bf84c88213 0x191208bc2310449 0x8e4322411f8466 0x53622f86448267) (w 0x19120a8c19f0c89 0x118c322417b8332 0xfe01f864482fb 0x19120c2c23f0c89))))) (q (q (q (q (w 0x764322418983ae 0xe601c86448333 0x19120cfc7e30c89 0x1d9c32241a1851a) (w 0x6a63be86448347 0x19120dbc8430c89 0x62c00641bd920e 0x7064968644801b)) (q (w 0x19120e2c58b0c89 0xa1432241c78abe 0x6560ca8644839f 0x19120c5c18b08c9) (w 0x1343e640df81be 0x746342864a809b 0x1a9c32541d5887a 0x766288883883af))) (q (q (w 0x2b6056869f0d4d 0x1ca20edc0110f3d 0x3cc04c85e502e2 0x624147409981ee) (w 0x1c4043813504c6 0x57c04d40878422 0x52c0d0409b897a 0x5c60c780de81ef)) (q (w 0xa4a0c4c081044d 0x33431641a18352 0x3c6078862c819b 0x18b2052c0a50c59) (w 0x1ec31641338266 0x776052864a80f7 0x193a0efc10b05cd 0x19cc01441e18012)))) (q (q (q (w 0x19540d981808053 0xb9c057804104e2 0x1efc025845d029a 0x2bc4a78654815f) (w 0x5240bf816e815f 0x1efc05780030c4e 0x13243478848815f 0x9c40bf804908fa)) (q (w 0x2bc0bf816f0082 0x10627587bf0096 0x106020813f0361 0x166402080e10991) (w 0x1ba020c0410216 0x104173810b02be 0x1322024c45d0083 0x1adc024804101ea))) (q (q (w 0x106088845d03be 0x61a024c10105cd 0x199a025c10102da 0x68a057c04103c2) (w 0x34421e815f025a 0x2bc08481810462 0x3d60b1819681c3 0x4240af8095015d)) (q (w 0xc9c07a8658812b 0x1a6c2b1812500e6 0x4240af80950c96 0x10433380e10caa) (w 0x1043ba86528083 0x192c34d85690d06 0x38432a8161012a 0x4240af80af0346))))))) (q (q (q (q (q (q (w 0x194c2c680008083 0x43c01b81b0812b 0xb400d815b0baa 0x564085864f0c4e) (w 0x199c32980950caa 0x364037403783c2 0x25432a8159006e 0xde0f086670216)) (q (w 0x42c0a281af0361 0x5a037c1e10cce 0xc32a81590192 0x42c01b806f0c4e) (w 0x5e0f086670c9e 0x195415c810d05b1 0x193c01586270006 0x1bfc16c402b82d6))) (q (q (w 0x41c01580670572 0x49406481ad02d2 0x19540ad81e10cce 0xae32786270006) (w 0x1aec087818705cd 0xb400b802b0ca6 0x189c32781e10cce 0x65421e8058806f)) (q (w 0x7fc2b4850300ca 0xb423b801b02b6 0x189c32781e10cce 0x1a9c007864a80cf) (w 0x6d401c8012801f 0x15a4281817700ca 0x54c033804f001e 0x231c31680370286)))) (q (q (q (w 0x1043328107022a 0x6c0b5821702b6 0x5c01586530c4e 0x193c0f08667005a) (w 0x5bc08786ba801f 0xac329800f0c4e 0x784333802d002e 0x3e00b80490c9e)) (q (w 0x195400780fd05cd 0x5c32786270006 0x66407e804a801f 0x115419384910caa) (w 0x192c34280b5087a 0x1964020866511f2 0x56c00b82e70202 0x4e0f086670002))) (q (q (w 0x61c08a82fb0225 0x4c23b81370112 0x3c0f08667028a 0xae400b82e70202) (w 0x1efc047820c8027 0x115424a807d033e 0xae1598053087a 0x11a447c81d50915)) (q (w 0x4c32984350056 0x196400780410cca 0x5ac00b82e70202 0x4e0f086670002) (w 0x11dc24880ff0205 0x5cc0b4813705fe 0x53c08382e70202 0x199c00b800f0026))))) (q (q (q (q (w 0xedc316401383c2 0xae1dc862c802f 0x1e431685a10041 0x2214313402182b6) (w 0xde073862c805b 0x12640c877700bd 0xf5446580a30501 0x1a9c33b86110b02)) (q (w 0x14e08386668097 0x18b202fc2710ccd 0x1cac3334065823e 0xce01980bc80cf) (w 0x1be0f889370325 0xce069803301a9 0x9a03ec3c7039d 0x1a013c2e702fa))) (q (q (w 0x10f400486670b62 0x192a044c62703e2 0x9c1da80890382 0x195404b80270622) (w 0x46c1ab40278006 0x42c33340898126 0x25c13d800e811f 0x199c04c8006801f)) (q (w 0x219429681290012 0x1d6c034857f0d46 0x2194351885b0372 0x199c00380690afe) (w 0xea402240698012 0x1c22d865e808b 0x199400780090cce 0x199c0258006801f)))) (q (q (q (w 0x3c09486650012 0x142c003404b83ea 0x3c09480090cce 0xe8443980688127) (w 0x3c049804b0c5a 0x1584316400f8cca 0x199c003800f004e 0x1a04325404b8012)) (q (w 0x195402583cb0e5a 0x15fc33981550006 0x3c01380070dca 0x12e09480090cce) (w 0x10f401386830c01 0x3c001865501a2 0x2433380070096 0x199c0138007013a))) (q (q (w 0x632003c00f0012 0x1294076400f8716 0x12e23b8666804f 0x199a034c2670ccd) (w 0xfac333409384c2 0x26613c8666812b 0x199a04ec2690ccd 0x9d433340a384d6)) (q (w 0x2d608a8666815f 0x199a06ac4ed0ccd 0x13ac33340e189d2 0x3b626983f081cf) (w 0x18b206bc0d70c59 0x36c31640c5818a 0x31e063862c81b7 0x18b207ac3c90c59)))))) (q (q (q (q (q (w 0x8f4316403f807e 0x3fe117862c81fb 0x18b2080c2370c59 0x4ec3164103827a) (w 0x4260a0862c820f 0x18b201cc0390c59 0x4bc316410b8262 0x4460c2862c821b)) (q (w 0x18b2071c0e30c59 0x33c0bc40e581ca 0x45623480e0819f 0x392062c0c5044d) (w 0x3f426740e58072 0x47e1c5839d0237 0x39a094c06901c1 0x1d7c076412d80d2))) (q (q (w 0x99409f81730706 0x3b60a580690f8a 0x13a06ac04b01a9 0x63a097c0a3013a) (w 0x1d7206ac12101aa 0x340c6864b0102 0x10f41c587c7070a 0x192a006c0410cca)) (q (w 0x10f4073805f001e 0x3e1c180410cca 0xb9c007800d03c1 0x14c030400d85fe) (w 0x63c04e80d4801f 0x10e03e804280c3 0x4b203ec1ef0529 0x194062408f811e)))) (q (q (q (w 0x240401582e6813b 0x2bc04e40c5899a 0x4240d48182815f 0xda06ac1c50216) (w 0x46a07ac0f5007e 0x28c0d4409b8136 0x19403340a38522 0x41e083810d009e)) (q (w 0x24e04980ff0445 0x4b207fc069124d 0x91c08a410d816a 0x19c057804e822b) (w 0x193c001862680cf 0x2be00386268007 0x194a089c2b10225 0x3ba08dc65906ce))) (q (q (w 0x1e7c00882b90866 0x1dcc329865f0396 0x15a428186830cb2 0x7fc2b5869d0026) (w 0x46a008c64f02b6 0x4632a8011028a 0x440a780530f75 0x197a001c6550006)) (q (w 0x4e22d80118026 0x17cc42581150905 0x34421e88e10b02 0x4c0e5815b0cca) (w 0x18d4008864f0006 0x4603280668007 0x352001c06b0005 0x6a2009c1330422))))) (q (q (q (q (w 0x3340348293021a 0x192a033c0030266 0x32c33240938126 0x19e03381610c6a) (w 0x2c60ad84490161 0x51c0b4806102e5 0x1a7446f865900a6 0x7fc329856b024a)) (q (w 0x56c058865f0b1a 0x199432a86350006 0x67431a405380ce 0x11a444a865880c3) (w 0x10d415b848d001e 0x11c0b2400f8ca6 0x494248804b031e 0x243c042800f0192))) (q (q (w 0x158c3468061087a 0x14c001815b03fe 0x15431a400f8c6a 0x3e332800f08aa) (w 0xa023c04b0251 0x1d4072405380d2 0xc07f800e80ab 0x2d409081a0801f)) (q (w 0x23c0968071037a 0x186001800f00d2 0x62a033c17f001d 0x1d600780610082) (w 0x15ac01a869d06f5 0x2a40e1844d0ac6 0xd631a865f0caa 0x18d432f80b90ca5)))) (q (q (q (w 0x152417c81650192 0x192c033803501a2 0x1d407e82310516 0xc108862700c2) (w 0xc107800f0082 0x169a001c053040a 0x274008819f0072 0x72429e81d8801f)) (q (w 0x15fc15282a70372 0x1428086d50ad6 0x3c0918005907a 0x192c02f80af0cbe) (w 0x194c0ad839b017e 0x642007c45b0e16 0x156c059827f0356 0x1f2c01486170afe))) (q (q (w 0xe6c00781bf08aa 0x1954001866502b6 0x18e2007c0010c9e 0x41a008c1bf08aa) (w 0x56c056864b000a 0x43c008839b015e 0x3c00186650caa 0xb9a002c0010c9e)) (q (w 0x89407a800f818e 0x1ec02f8065020e 0x1b7407985e48023 0x232c41c803b0372) (w 0x15ac33b853d0b02 0x114c22188cd03fe 0xe02014c15b00b2 0x13ec2ce80f301f6))))))))) (q (q (q (q (q (q (q (w 0x1fd40dc849f0942 0x232c41c803b0d4a 0x182c30b85870ada 0x16422184530052) (w 0xbc00883a102b6 0x20bc0cd40118006 0x160430880e91196 0x19dc1cf838f0ade)) (q (w 0x12c435380bf0ac6 0x56c008864b03e2 0x193c00280af0006 0x193a002c6350cca) (w 0xac30d4007800e 0x4608884cb099a 0x132c266802b036d 0x11aa014c0050222))) (q (q (w 0x9f40ca81c908d2 0x109201ac2470132 0x11a402580950226 0xd601a80e101ce) (w 0xc5c067838306ad 0x2ec20e8299006a 0x534048864b0992 0xccc32f8659038e)) (q (w 0x189c02486530246 0x3743bb88190142 0x14f434e86830b02 0x15ac2b486770d1a) (w 0xa4091883d0ac6 0x14001801f02b6 0x4ac0ea40298c9e 0xa40028655129e)))) (q (q (q (w 0xd603680048053 0x133421e810103a1 0x1600280350992 0xa400285610005) (w 0x1ac31a80070c9e 0x13a003c023000b 0x1a409a807d00c6 0x197c011c0470422)) (q (w 0x70c00e81288053 0x1c00280290c6a 0x13340158598800f 0x7607e865f0996) (w 0x1400e805d0125 0xcc08f86548053 0x15ac29e811d00de 0x1952015c6271122))) (q (q (w 0x45c38f80b701ba 0x1a4015864b0462 0x1114300843d08ae 0x15ac2b4853d0d06) (w 0xa43138891023a 0x400380050006 0x183c01e40078062 0x4240974029873a)) (q (w 0x12015c28f052e 0x11442ce40318422 0x1409980c48067 0x21a01ac665000e) (w 0x221201cc005000e 0x189c141852d0106 0x14001839d00d2 0xd4000865502b6))))) (q (q (q (q (w 0x10a01ac6650072 0x1994003800500e2 0x40c0514035806a 0xc4313402b8056) (w 0xe606081dc8063 0x1c00281330055 0x197c01180048057 0xee22487c28047)) (q (w 0xc01583a10046 0xc4313815b006a 0x20448c40238002 0x424023804e8057) (w 0x1a404282930216 0x1c00281330cbe 0x401a80070072 0xe606b82268063))) (q (q (w 0x2f201ec1890c95 0x114221841d0016 0x15a434184b1031a 0xe8406986770c22) (w 0x7fc2b5853d0dda 0xf4001803502b6 0x14f406980b700d2 0x40ad81ff0ad6)) (q (w 0xe8408e8005000e 0x8c01880350006 0x1602d80728007 0x24327801d0cc9) (w 0x1c7c32a40078006 0x1e01780068017 0x57422284570051 0x15a434e86830c02)))) (q (q (q (w 0x10400080a90ad6 0x1e33280070cbe 0x8c4325806f0001 0x2432786550016) (w 0xbc00386650006 0x33407881ac800f 0x1c0ab8000803b 0x3b405340078006)) (q (w 0x602011c1a70f8a 0x5c2014c66500e2 0x1c014402f8e6e 0x197a018c00108b6) (w 0xbe040825b005e 0x232404f80eb03a5 0x15ac3b48007108a 0x41201ac15b03fe))) (q (q (w 0xf643681d30232 0x1e7c0ba81a50069 0x6c0ff85690a06 0x9ec01886270ca6) (w 0x5ba00dc00102b6 0x96c3e2813f00aa 0xc432f80850526 0x6c0788133019a)) (q (w 0x15c212401b800e 0x12441a084690156 0x205c20e843d0532 0x7c064816b035a) (w 0x76a01ac12502b6 0x59c14c82d9007a 0x1094213841d0562 0xe2c006849108d2)))))) (q (q (q (q (q (w 0x9ec0428125006a 0x158c346801f0192 0x1a0c281856b0a7a 0x189c0ad81ff0ad2) (w 0xc4017864b0002 0xc432f80070036 0x74018865e801b 0x8a006c01b001a)) (q (w 0x116c32f80850422 0x36400080070052 0xc0f0800d0296 0x4e0038012801b) (w 0x1c09c81a902f5 0x6e00180090c9e 0x6a4149824700a1 0x194c32c81470112))) (q (q (w 0x12dc004864f000e 0x197c225843f0006 0xe2c0ae87cd0036 0x19940388041099e) (w 0x7c42b7858d087a 0x1c00180090c9e 0x15a434e86830832 0x56c0eb85630ad6)) (q (w 0xca00dc64b0002 0x57403984690652 0x197c04281250922 0x24327815b000e) (w 0x1200ec6530006 0x110c229868302ba 0x75c0c685630ad2 0x192c000801b074e)))) (q (q (q (w 0x193c003802b0006 0x19a2002c0030012 0x56c04d864b087a 0x193c00086650056) (w 0x1400380030012 0x38c01f800e8037 0x1543e2400f806e 0x214092829302de)) (q (w 0x194c30888ad0cbe 0xe2c34d858d0cee 0x1406680070266 0x6c00180090c9e) (w 0x72011c64b0002 0x114c34e86830f9a 0x15a421e84490886 0x6342c685630ad6))) (q (q (w 0x6c32580230d36 0x1fc007401d8002 0x33400381330716 0x24327801d000a) (w 0x197a011c003001a 0x8c0ad803b01be 0x1c000801d04b6 0x243278005019a)) (q (w 0x72002c01b0006 0xc004864f01ee 0x1952002c007000a 0x1f24002c005001a) (w 0x24043864e801b 0x3431386650006 0x207c36e401b800e 0x15a434e86830ffe))))) (q (q (q (q (w 0x17bc41581fb0ad6 0x49c052864b03e2 0xa0c152852d0c3a 0x1c00f815b0a42) (w 0x14000801b0006 0x741c5881c803b 0x68a00ec00d0002 0x199400e865f00da)) (q (w 0xc004864f001a 0x9c1fc4009800e 0xa0c2f085c90116 0x4741ce800302b6) (w 0x1400d80090002 0x13c4239846a801b 0x22c1c883f901f2 0x14b42e4802d024e))) (q (q (w 0x148414182a50bc2 0x34252815b0b1a 0x25c0008003009a 0x24002811d073a) (w 0x1c31540098036 0x1dc046400d8012 0x4e00986268037 0x6a412e803902a1)) (q (w 0x76099810b0212 0x3c07a801705cd 0x89c06d8150801f 0x4cc32f800f010a) (w 0x5da007c25b003a 0xcc400a83d7004a 0x6403986dd0036 0x1c001882d03e2)))) (q (q (q (w 0x13e40ad8009000a 0x1b342b782e30aaa 0x140c2b585cd0ac6 0x562ce87f50ad2) (w 0x110c00a800f0c95 0x12942558013087a 0xe7c1c780010006 0x3a009c007000a)) (q (w 0xc32f802105e2 0x16200ac007000a 0x4e000815b0026 0x112445c80c10185) (w 0x1294255827b0026 0x1952009c0010006 0x10f400a40178012 0x192c00b8007001e))) (q (q (w 0x112434588b8801f 0x4c0ad80bf001e 0xc2558001002e 0x1c008400f8cca) (w 0x1e3c20a86888023 0x734366856d105a 0x19842e985dd0376 0x40ad87990832)) (q (w 0x24dc0ee81f1003e 0xc007800d0022 0x7840038133000a 0x1e4001400d8006) (w 0x40ad800d000a 0x1c4004800a8003 0xc0f080010cca 0xe))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h91 h105 h122 h123 h124 h125 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2295880 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u91 Z1373 91),Z2462,Z3841⟩,⟨Z493,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2875,Z493⟩,⟨(R u71 Z740 71),(R u101 Z1940 101),Z3333,(R u71 Z740 71)⟩,⟨(R Z1021 u83 83),Z2299,Z3616,(R Z1021 u83 83)⟩⟩,⟨⟨(R Z164 u3 3),Z1476,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3884⟩,⟨(R (R Z571 u28 28) u44 44),Z1727,(R u57 Z2928 57),(R (R Z571 u28 28) u44 44)⟩,⟨Z773,Z2055,Z3390,Z773⟩,⟨Z1129,Z2345,Z3668,Z1129⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1547 u90 90),Z2755,Z4010⟩,⟨(R Z621 u5 5),(R (R Z1839 u44 44) u52 52),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z621 u5 5)⟩,⟨Z798,(R Z2165 u105 105),Z3467,Z798⟩,⟨Z1194,Z2369,Z3733,Z1194⟩⟩,⟨⟨(R u7 Z343 7),Z1583,Z2795,Z4163⟩,⟨Z700,Z1870,(R Z3236 u64 64),Z700⟩,⟨(R u50 (R u26 Z882 26) 50),Z2253,Z3551,(R u50 (R u26 Z882 26) 50)⟩,⟨Z1221,Z2411,Z3786,Z1221⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R Z2482 u128 128),Z3868⟩,⟨(R (R Z514 u3 3) u27 27),Z1634,Z2888,(R (R Z514 u3 3) u27 27)⟩,⟨(R u71 Z748 71),Z2028,Z3339,(R u71 Z748 71)⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2325 u105 105) u125 125),Z3620,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨Z187,(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3964⟩,⟨Z582,(R Z1734 u33 33),(R u57 (R u51 Z3013 51) 57),Z582⟩,⟨Z777,(R u57 Z2070 57),Z3427,Z777⟩,⟨(R u7 Z1139 7),Z2349,Z3707,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1555,(R u50 Z2764 50),Z4061⟩,⟨(R (R Z646 u69 69) u73 73),Z1849,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R Z646 u69 69) u73 73)⟩,⟨Z802,(R Z2191 u44 44),Z3503,Z802⟩,⟨Z1199,Z2373,Z3759,Z1199⟩⟩,⟨⟨(R u71 Z366 71),Z1588,Z2806,Z4167⟩,⟨(R u7 Z707 7),Z1905,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u7 Z707 7)⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2260,Z3568,(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨Z1225,Z2420,Z3792,Z1225⟩⟩⟩,⟨⟨⟨Z141,(R u91 Z1426 91),(R Z2486 u128 128),Z3876⟩,⟨(R u91 Z529 91),(R Z1655 u128 128),(R Z2909 u128 128),(R u91 Z529 91)⟩,⟨Z759,(R Z2034 u39 39),Z3373,Z759⟩,⟨(R Z1098 u30 30),Z2333,Z3651,(R Z1098 u30 30)⟩⟩,⟨⟨Z261,Z1530,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3980⟩,⟨Z594,Z1765,(R u57 Z3112 57),Z594⟩,⟨Z787,(R Z2086 u33 33),Z3437,Z787⟩,⟨(R u71 Z1163 71),Z2358,Z3713,(R u71 Z1163 71)⟩⟩,⟨⟨Z334,Z1563,Z2768,Z4078⟩,⟨(R (R Z673 u10 10) u30 30),Z1853,(R (R Z3209 u122 122) u125 125),(R (R Z673 u10 10) u30 30)⟩,⟨Z807,Z2196,Z3515,Z807⟩,⟨Z1205,Z2382,Z3764,Z1205⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1592 91),Z2815,(R u71 Z370 71)⟩,⟨(R u7 Z716 7),(R u37 Z1911 37),Z3318,(R u7 Z716 7)⟩,⟨Z982,(R Z2270 u124 124),Z3591,Z982⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z2434 u103 103),Z3827,(R u57 (R u26 Z1242 26) 57)⟩⟩⟩,⟨⟨⟨Z160,Z1447,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3880⟩,⟨(R (R Z567 u10 10) u28 28),Z1712,(R u57 Z2921 57),(R (R Z567 u10 10) u28 28)⟩,⟨Z769,Z2051,Z3384,Z769⟩,⟨(R (R Z1124 u82 82) u85 85),Z2340,Z3661,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨Z287,Z1540,(R u37 Z2710 37),Z3998⟩,⟨Z600,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R u57 Z3123 57),Z600⟩,⟨Z794,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3452,Z794⟩,⟨Z1187,Z2365,Z3719,Z1187⟩⟩,⟨⟨(R u7 Z339 7),(R Z1579 u27 27),Z2773,(R (R Z4144 u60 60) u124 124)⟩,⟨Z681,Z1866,(R Z3232 u64 64),Z681⟩,⟨(R u26 Z878 26),(R (R Z2220 u105 105) u123 123),Z3531,(R u26 Z878 26)⟩,⟨Z1212,Z2392,Z3780,Z1212⟩⟩,⟨⟨(R Z410 u10 10),(R u91 Z1598 91),(R (R (R Z2855 u103 103) u115 115) u117 117),(R Z410 u10 10)⟩,⟨(R u7 Z723 7),(R u101 Z1934 101),Z3324,(R u7 Z723 7)⟩,⟨Z1016,Z2276,Z3612,Z1016⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z2458 u44 44) u64 64),Z3832,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2465,Z3854⟩,⟨Z494,(R (R Z1630 u30 30) u64 64),(R (R Z2881 u52 52) u64 64),Z494⟩,⟨(R u71 Z742 71),Z1957,Z3335,(R u71 Z742 71)⟩,⟨Z1025,(R u101 Z2304 101),Z3617,Z1025⟩⟩,⟨⟨Z184,(R (R (R Z1495 u85 85) u89 89) u125 125),(R u51 Z2614 51),Z3885⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u50 Z1728 50),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨Z774,Z2056,Z3408,Z774⟩,⟨(R u7 Z1132 7),Z2346,Z3670,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1549 u90 90),(R u50 Z2758 50),Z4013⟩,⟨(R Z625 u5 5),(R (R Z1842 u44 44) u52 52),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z625 u5 5)⟩,⟨Z799,(R (R Z2166 u105 105) u122 122),Z3469,Z799⟩,⟨Z1195,Z2370,Z3746,Z1195⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1584 91),Z2799,Z4164⟩,⟨Z701,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3237,Z701⟩,⟨(R u50 Z883 50),Z2254,Z3563,(R u50 Z883 50)⟩,⟨Z1222,Z2414,Z3787,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2483,Z3873⟩,⟨(R Z515 u3 3),Z1644,(R Z2906 u128 128),(R Z515 u3 3)⟩,⟨(R u71 Z749 71),Z2029,Z3351,(R u71 Z749 71)⟩,⟨Z1076,Z2329,Z3635,Z1076⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R u51 (R Z2618 u49 49) 51) u52 52),Z3971⟩,⟨Z583,Z1749,(R u57 Z3106 57),Z583⟩,⟨Z778,(R u57 Z2074 57),Z3432,Z778⟩,⟨(R u7 Z1143 7),Z2351,Z3708,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1556,(R u50 Z2765 50),(R (R Z4062 u60 60) u124 124)⟩,⟨(R (R Z647 u69 69) u73 73),Z1850,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z647 u69 69) u73 73)⟩,⟨Z803,(R Z2193 u44 44),Z3505,Z803⟩,⟨Z1200,Z2374,Z3760,Z1200⟩⟩,⟨⟨(R u71 Z367 71),Z1589,(R u51 Z2807 51),(R u71 Z367 71)⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z710 7)⟩,⟨Z970,Z2262,Z3569,Z970⟩,⟨Z1226,Z2427,Z3816,Z1226⟩⟩⟩,⟨⟨⟨Z156,(R u91 Z1428 91),(R Z2487 u128 128),Z3877⟩,⟨(R u91 Z538 91),(R Z1656 u128 128),(R Z2910 u128 128),(R u91 Z538 91)⟩,⟨Z761,(R Z2035 u39 39),Z3375,Z761⟩,⟨(R Z1102 u30 30),Z2335,Z3652,(R Z1102 u30 30)⟩⟩,⟨⟨Z264,Z1534,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3995⟩,⟨Z597,(R u51 Z1773 51),(R u57 Z3116 57),Z597⟩,⟨Z788,Z2117,Z3439,Z788⟩,⟨(R u71 Z1175 71),Z2359,Z3715,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1568,(R u50 Z2770 50),(R (R Z4111 u60 60) u124 124)⟩,⟨(R (R Z675 u10 10) u30 30),Z1854,Z3211,(R (R Z675 u10 10) u30 30)⟩,⟨Z810,(R (R Z2217 u105 105) u123 123),Z3519,Z810⟩,⟨Z1206,Z2383,Z3775,Z1206⟩⟩,⟨⟨Z386,Z1594,(R u51 Z2817 51),Z386⟩,⟨(R u7 Z719 7),(R u37 Z1913 37),Z3319,(R u7 Z719 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2273 u124 124),Z3596,(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2435,Z3828,(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨Z161,(R Z1469 u30 30),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3881⟩,⟨(R (R Z568 u10 10) u44 44),Z1723,(R u57 Z2922 57),(R (R Z568 u10 10) u44 44)⟩,⟨Z770,Z2052,Z3385,Z770⟩,⟨(R Z1126 u85 85),Z2341,Z3663,(R Z1126 u85 85)⟩⟩,⟨⟨Z288,Z1541,(R u37 Z2716 37),Z4001⟩,⟨Z602,Z1818,(R u57 Z3124 57),Z602⟩,⟨Z795,(R (R Z2142 u10 10) u58 58),Z3454,Z795⟩,⟨Z1189,Z2366,Z3721,Z1189⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1580 91),Z2777,(R (R Z4150 u60 60) u124 124)⟩,⟨Z683,Z1867,(R Z3233 u64 64),Z683⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R Z2222 u105 105) u123 123),Z3534,(R u50 (R u26 Z879 26) 50)⟩,⟨Z1213,Z2394,Z3782,Z1213⟩⟩,⟨⟨Z479,Z1606,(R (R (R Z2858 u103 103) u115 115) u117 117),Z479⟩,⟨(R u7 Z725 7),(R u101 Z1936 101),Z3327,(R u7 Z725 7)⟩,⟨(R (R Z1017 u82 82) u83 83),(R u37 Z2278 37),Z3613,(R (R Z1017 u82 82) u83 83)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z2459 u64 64),Z3833,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2466,Z3861⟩,⟨Z497,(R (R Z1631 u28 28) u64 64),(R (R Z2884 u52 52) u64 64),Z497⟩,⟨(R u71 Z745 71),Z2011,Z3337,(R u71 Z745 71)⟩,⟨Z1032,(R u101 Z2311 101),Z3618,Z1032⟩⟩,⟨⟨Z185,(R (R Z1496 u89 89) u125 125),(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3886⟩,⟨Z575,(R u50 Z1729 50),(R u57 (R u51 Z3010 51) 57),Z575⟩,⟨Z775,Z2057,Z3424,Z775⟩,⟨(R u7 Z1135 7),Z2347,Z3689,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1552 u90 90),(R u50 Z2760 50),(R (R Z4014 u60 60) u124 124)⟩,⟨Z628,(R (R Z1843 u44 44) u52 52),(R (R Z3183 u30 30) u58 58),Z628⟩,⟨Z800,(R (R Z2167 u105 105) u122 122),Z3500,Z800⟩,⟨Z1196,Z2371,Z3756,Z1196⟩⟩,⟨⟨(R u71 Z361 71),(R u91 Z1585 91),(R (R Z2802 u114 114) u117 117),(R (R Z4165 u60 60) u124 124)⟩,⟨Z702,(R u101 Z1891 101),Z3257,Z702⟩,⟨(R u50 (R u26 Z884 26) 50),Z2256,Z3564,(R u50 (R u26 Z884 26) 50)⟩,⟨Z1223,Z2415,Z3789,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R Z2484 u128 128),Z3874⟩,⟨(R (R Z519 u3 3) u27 27),Z1653,(R Z2907 u128 128),(R (R Z519 u3 3) u27 27)⟩,⟨(R u71 Z751 71),Z2031,Z3352,(R u71 Z751 71)⟩,⟨Z1080,Z2330,Z3644,Z1080⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1528,(R u51 (R Z2620 u49 49) 51),(R (R Z3977 u60 60) u124 124)⟩,⟨Z589,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z3110 57),Z589⟩,⟨Z780,(R u57 Z2076 57),Z3433,Z780⟩,⟨(R u7 Z1145 7),Z2353,Z3710,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1557,(R u50 Z2766 50),Z4075⟩,⟨(R (R Z651 u69 69) u73 73),Z1851,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z651 u69 69) u73 73)⟩,⟨Z804,(R Z2194 u44 44),Z3510,Z804⟩,⟨Z1201,Z2375,Z3762,Z1201⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1590 91),Z2808,(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),(R (R Z3262 u123 123) u128 128),(R u7 Z713 7)⟩,⟨Z973,Z2264,Z3570,Z973⟩,⟨Z1227,(R Z2430 u103 103),Z3823,Z1227⟩⟩⟩,⟨⟨⟨Z158,Z1437,(R u50 Z2560 50),Z3878⟩,⟨(R (R Z541 u67 67) u73 73),(R Z1657 u128 128),(R Z2911 u128 128),(R (R Z541 u67 67) u73 73)⟩,⟨Z764,Z2048,Z3378,Z764⟩,⟨Z1122,Z2336,Z3656,Z1122⟩⟩,⟨⟨Z267,Z1535,(R (R (R Z2697 u114 114) u115 115) u124 124),(R (R Z3996 u60 60) u124 124)⟩,⟨Z598,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3117 57),Z598⟩,⟨Z790,(R (R Z2138 u44 44) u58 58),Z3443,Z790⟩,⟨Z1182,Z2361,Z3716,Z1182⟩⟩,⟨⟨(R u7 Z336 7),Z1569,(R u50 Z2771 50),(R (R Z4137 u60 60) u124 124)⟩,⟨(R (R Z678 u10 10) u30 30),Z1858,Z3225,(R (R Z678 u10 10) u30 30)⟩,⟨(R u26 Z875 26),(R Z2218 u105 105),Z3524,(R u26 Z875 26)⟩,⟨Z1209,Z2385,Z3776,Z1209⟩⟩,⟨⟨(R u1 Z398 1),Z1595,(R u51 Z2824 51),(R u1 Z398 1)⟩,⟨(R u7 Z720 7),(R u37 Z1915 37),Z3321,(R u7 Z720 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2274 u124 124),Z3609,(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R u26 (R Z1309 u10 10) 26) u28 28) u30 30),(R (R Z2456 u44 44) u64 64),Z3829,(R (R (R u26 (R Z1309 u10 10) 26) u28 28) u30 30)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R Z1470 u30 30),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3882⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u50 Z1724 50),(R u57 Z2924 57),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z771,Z2053,Z3386,Z771⟩,⟨(R (R Z1127 u82 82) u85 85),Z2342,Z3665,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨Z289,Z1542,Z2753,Z4008⟩,⟨Z605,Z1819,Z3158,Z605⟩,⟨Z796,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3456,Z796⟩,⟨Z1191,Z2367,Z3722,Z1191⟩⟩,⟨⟨(R u7 Z341 7),Z1581,Z2793,Z4151⟩,⟨Z688,Z1868,(R Z3234 u64 64),Z688⟩,⟨(R u50 Z880 50),Z2250,Z3545,(R u50 Z880 50)⟩,⟨Z1215,Z2401,Z3783,Z1215⟩⟩,⟨⟨(R (R (R Z487 u66 66) u73 73) u90 90),(R (R Z1627 u28 28) u30 30),Z2859,(R (R (R Z487 u66 66) u73 73) u90 90)⟩,⟨Z728,(R u101 Z1937 101),Z3328,Z728⟩,⟨(R (R Z1018 u82 82) u83 83),(R u37 Z2281 37),Z3614,(R (R Z1018 u82 82) u83 83)⟩,⟨(R (R (R u26 (R Z1313 u10 10) 26) u30 30) u58 58),(R (R Z2460 u44 44) u64 64),Z3835,(R (R (R u26 (R Z1313 u10 10) 26) u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2468,Z3866⟩,⟨Z500,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2886,Z500⟩,⟨(R u71 Z746 71),Z2025,Z3338,(R u71 Z746 71)⟩,⟨Z1038,(R u101 Z2317 101),Z3619,Z1038⟩⟩,⟨⟨Z186,(R (R Z1497 u85 85) u125 125),(R (R u51 (R Z2616 u49 49) 51) u52 52),(R (R Z3957 u60 60) u124 124)⟩,⟨Z577,(R u50 Z1732 50),(R u57 Z3011 57),Z577⟩,⟨Z776,(R u57 Z2067 57),Z3425,Z776⟩,⟨(R u7 Z1137 7),Z2348,Z3703,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1553,Z2762,Z4058⟩,⟨Z635,Z1848,(R (R (R Z3184 u30 30) u58 58) u64 64),Z635⟩,⟨Z801,Z2170,Z3501,Z801⟩,⟨Z1197,Z2372,Z3758,Z1197⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1586 91),(R (R Z2804 u114 114) u117 117),(R (R Z4166 u60 60) u124 124)⟩,⟨Z704,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R Z3258 u123 123) u125 125) u128 128),Z704⟩,⟨(R u51 Z924 51),Z2258,Z3566,(R u51 Z924 51)⟩,⟨Z1224,Z2418,Z3791,Z1224⟩⟩⟩,⟨⟨⟨(R Z61 u10 10),(R u91 Z1425 91),(R Z2485 u128 128),Z3875⟩,⟨(R u91 Z525 91),(R Z1654 u128 128),Z2908,(R u91 Z525 91)⟩,⟨Z758,(R Z2033 u39 39),Z3353,Z758⟩,⟨Z1092,Z2332,Z3645,Z1092⟩⟩,⟨⟨Z247,Z1529,Z2692,Z3978⟩,⟨Z593,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3111 57),Z593⟩,⟨Z785,(R u57 Z2080 57),Z3434,Z785⟩,⟨(R u7 Z1149 7),Z2356,Z3712,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1562,Z2767,(R (R Z4076 u60 60) u124 124)⟩,⟨Z652,Z1852,(R (R Z3208 u125 125) u128 128),Z652⟩,⟨Z805,(R Z2195 u44 44),Z3512,Z805⟩,⟨Z1202,Z2377,Z3763,Z1202⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1591 91),(R u51 Z2811 51),(R u71 Z369 71)⟩,⟨(R u7 Z714 7),(R u37 Z1910 37),(R (R Z3263 u123 123) u125 125),(R u7 Z714 7)⟩,⟨Z976,Z2267,Z3589,Z976⟩,⟨Z1228,(R Z2432 u103 103),Z3826,Z1228⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1446 u90 90) u124 124),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3879⟩,⟨Z546,(R Z1658 u128 128),(R u57 Z2919 57),Z546⟩,⟨Z768,Z2049,Z3382,Z768⟩,⟨(R (R Z1123 u82 82) u85 85),Z2339,Z3658,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1536,(R u37 Z2703 37),Z3997⟩,⟨Z599,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u57 Z3118 57),Z599⟩,⟨Z791,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3445,Z791⟩,⟨Z1184,Z2362,Z3718,Z1184⟩⟩,⟨⟨(R u7 Z337 7),(R Z1574 u27 27),(R u50 Z2772 50),Z4143⟩,⟨Z680,Z1865,Z3231,Z680⟩,⟨(R u50 Z877 50),(R (R Z2219 u105 105) u123 123),Z3525,(R u50 Z877 50)⟩,⟨Z1210,Z2388,Z3778,Z1210⟩⟩,⟨⟨(R u1 Z405 1),(R u91 Z1597 91),Z2841,(R u1 Z405 1)⟩,⟨(R u7 Z722 7),(R u101 Z1933 101),Z3322,(R u7 Z722 7)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2275 u124 124),Z3610,(R (R Z996 u28 28) u52 52)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z2457 u44 44),Z3830,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z1472 u30 30),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3883⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R u50 Z1726 50),(R u57 Z2925 57),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z772,Z2054,Z3388,Z772⟩,⟨(R Z1128 u82 82),Z2343,Z3666,(R Z1128 u82 82)⟩⟩,⟨⟨Z293,Z1546,(R u50 Z2754 50),Z4009⟩,⟨Z609,Z1831,(R (R Z3179 u58 58) u64 64),Z609⟩,⟨Z797,(R (R Z2164 u105 105) u122 122),Z3458,Z797⟩,⟨Z1193,Z2368,Z3724,Z1193⟩⟩,⟨⟨(R u7 Z342 7),Z1582,Z2794,(R (R Z4162 u60 60) u124 124)⟩,⟨Z690,Z1869,(R Z3235 u64 64),Z690⟩,⟨(R u26 Z881 26),Z2251,Z3550,(R u26 Z881 26)⟩,⟨Z1220,Z2409,Z3784,Z1220⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2862,(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨(R u71 Z739 71),(R u101 Z1939 101),Z3331,(R u71 Z739 71)⟩,⟨(R (R Z1019 u82 82) u83 83),(R u37 Z2285 37),Z3615,(R (R Z1019 u82 82) u83 83)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R Z2461 u44 44) u64 64),Z3837,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
