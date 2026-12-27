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
private def s2296182 : Store4 := (node (node (node (node (node (node (lf 1161964988953313284) (lf 13893173320) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 62126769446929) (lf 14967087323) (lf 3326235)) (node (lf 14027071633) (lf 1135011022429847708) (lf 1585320401457348640) (lf 3342667)) (node (lf 88521223397517) (lf 14362984647) (lf 62129856929895) (lf 3375485)) (node (lf 2751766533) (lf 123709085524113) (lf 139104127525053) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 1695846) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607913) (lf 68725718491165) (lf 3457321)) (node (lf 696345) (lf 12953575583) (lf 23891640388) (lf 3490135)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 1657386792662171728) (lf 11274616839)) (node (lf 127555698294953) (lf 120960776315076) (lf 17114710238) (lf 11543273516))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (lf 12953526441) (lf 121510330736797) (lf 3522869)) (node (lf 1253401) (lf 1441187619047604256) (lf 136355549880488) (lf 3457381)) (node (lf 53330676293663) (lf 7315628109) (lf 1085497268139327664) (lf 94568200896536)) (node (lf 103365905588364) (lf 118761685827734) (lf 3449251) (lf 13893058618))) (node (node (node (lf 1187857) (lf 138554572243056) (lf 1187857) (lf 1187857)) (lf 104466222637210) (lf 123710025195735) (lf 3227973)) (node (lf 32437673631771) (lf 5167980613) (lf 68727060930637) (lf 3375473)) (node (lf 123708011454623) (lf 1827023) (lf 136904768684216) (lf 94568469331996)) (node (lf 16040468655) (lf 119311307448473) (lf 3326223) (lf 12885737536)))) (node (node (node (node (lf 4630585349) (lf 13422608456) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 68725987057755) (lf 3522847)) (node (lf 221203) (lf 69823350956091) (lf 123710025212121) (lf 3277139)) (node (lf 8117414157133615939724) (lf 44535120453641) (lf 62129856897071) (lf 3473789)) (node (lf 56628003282983) (lf 8855378520966094717072) (lf 139104060407996) (lf 11274936360))) (node (node (node (lf 79790579942186610048679940) (lf 2031823) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855234388183685070992) (lf 139103322218715) (lf 3309867)) (node (lf 10182981046451145162756) (lf 12819325103) (lf 195720318058532) (lf 3277149)) (node (lf 12819112095) (lf 630851) (lf 1657386792661942320) (lf 13422362631)) (node (lf 1044936280432255112) (lf 120960776315076) (lf 140203706269886) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 16711622825) (lf 9298167940976811344028) (lf 3522875)) (node (lf 88520954929289) (lf 106115691421857) (lf 7315742763) (lf 3408231)) (node (lf 53328528777233) (lf 14832738501) (lf 1007699) (lf 109961363914776)) (node (lf 1062952877965025420) (lf 136903762043093) (lf 3178761) (lf 12483084346))) (node (node (node (lf 5435957257) (lf 139654889193596) (lf 5435957257) (lf 5435957257)) (lf 106115557187757) (lf 140202833862815) (lf 3342663)) (node (lf 50031738740763) (lf 5704818693) (lf 8389500973) (lf 3482023)) (node (lf 106113677893777) (lf 62128917192781) (lf 8389615707) (lf 109961632350236)) (node (lf 62125695688749) (lf 136904298930329) (lf 3227927) (lf 139650862661696)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 132504104607919) (lf 53332555767885) (lf 3211559)) (node (lf 5570256915) (lf 69823216705567) (lf 123709890961569) (lf 3424597)) (node (lf 2214846491) (lf 1477224663142137864) (lf 110620845065368920025317422) (lf 3383707)) (node (lf 26940786663461) (lf 6107619411) (lf 69826975096895) (lf 123156577386536))) (node (node (node (lf 110511187435657) (lf 17047347326) (lf 110511187435657) (lf 110511187435657)) (lf 20669939748) (lf 139103053766813) (lf 3178801)) (node (lf 47830836371475) (lf 140200551866527) (lf 1612349146650951718) (lf 3440993)) (node (lf 14966579355) (lf 1794255) (lf 132507192074417) (lf 15033171975)) (node (lf 1342130966965370923) (lf 12618104422856248672278) (lf 3227907) (lf 131952938975276))) (node (node (node (lf 385041) (lf 16644833376) (lf 385041) (lf 385041)) (lf 136902151184537) (lf 69825498701915) (lf 3408193)) (node (lf 101715631349897) (lf 869299194305052832) (lf 68727060930667) (lf 3539303)) (node (lf 53330676293657) (lf 8707854109071898083468) (lf 8523800679) (lf 117657945423896)) (node (lf 4228259887) (lf 123709622509721) (lf 3178765) (lf 139650460008506))) (node (node (lf 82209907429036952849055752) (lf 139100906021037) (lf 8265145767599913156766) (lf 3457353)) (node (lf 120409073885339) (lf 14228750533) (lf 139104396091597) (lf 3391859)) (node (lf 123705863905425) (lf 62128917192721) (lf 8523833403) (lf 117658213859356)) (node (lf 35737416605737) (lf 1794139) (lf 3424537) (lf 14362001475)))) (node (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 106114751766673) (lf 53332555702301) (lf 3326247)) (node (lf 1946361861) (lf 106115691405487) (lf 1013431976714698912) (lf 3359063)) (node (lf 4228112411) (lf 119310502125705) (lf 1974385) (lf 3506559)) (node (lf 1333088032240467976) (lf 5704933445) (lf 14093884496544365527102) (lf 138549740404776))) (node (node (node (lf 109962438246537) (lf 131955623329876) (lf 109962438246537) (lf 109962438246537)) (lf 12752191638) (lf 139103322218701) (lf 3391797)) (node (lf 118208171548823) (lf 35738356162593) (lf 136905372803241) (lf 3539297)) (node (lf 1318945) (lf 6241787981) (lf 1085498367919587504) (lf 16912449543)) (node (lf 11068532859376786292772) (lf 122610110881943) (lf 3293443) (lf 105565599039546))) (node (node (node (lf 1433745) (lf 2031718) (lf 1433745) (lf 1433745)) (lf 11585104751532957909034) (lf 69825498701855) (lf 3522881)) (node (lf 972878684850667656) (lf 581699) (lf 68726792478765) (lf 3244399)) (node (lf 106113677910173) (lf 778319) (lf 16712007896) (lf 16644243480)) (node (lf 4228243495) (lf 123709622493385) (lf 3211535) (lf 13893107776))) (node (node (lf 10805715081) (lf 139101174472861) (lf 53332690051153) (lf 3195211)) (node (lf 1946378253) (lf 98531217785703672605851654) (lf 138554573168844) (lf 3252619)) (node (lf 3020234789) (lf 132505178579145) (lf 208915598884972) (lf 16644276252)) (node (lf 62126769446957) (lf 8255168603) (lf 3162395) (lf 2031683))))) (node (node (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (lf 91880723694654925561987088) (lf 14967070875) (lf 3490077)) (node (lf 14027202705) (lf 1564735) (lf 12986944728738600452128) (lf 3178833)) (node (lf 121508719730843) (lf 1646665) (lf 69826572574827) (lf 3391869)) (node (lf 3020201989) (lf 132505178546321) (lf 16980476124) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 16107044943) (lf 40133852274697) (lf 40133852274697)) (lf 132503030800529) (lf 105180088500219139439820828) (lf 3506473)) (node (lf 237573) (lf 17114341567) (lf 23891640356) (lf 3539287)) (node (lf 86441664369572614550798358) (lf 8560262138234951729288) (lf 1657386792662171696) (lf 11543085063)) (node (lf 127555161366664) (lf 14765719765) (lf 17114710206) (lf 109962706092076))) (node (node (node (lf 9887797112474236461060) (lf 14362132566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953526425) (lf 139103053717661) (lf 3359035)) (node (lf 2214797335) (lf 1441187619047604256) (lf 131957033337000) (lf 3506533)) (node (lf 35736342732825) (lf 6241755149) (lf 1007735) (lf 102264782405656)) (node (lf 129754989985965) (lf 122060220711062) (lf 3482023) (lf 116560715481146))) (node (node (node (lf 1140957193) (lf 139654083887216) (lf 1140957193) (lf 1140957193)) (lf 104466222637210) (lf 140202833862875) (lf 3162439)) (node (lf 32437539397651) (lf 5704851525) (lf 68727060930605) (lf 3408241)) (node (lf 88521223381137) (lf 1958095) (lf 136904768684216) (lf 102265050841116)) (node (lf 16040583343) (lf 136903762026649) (lf 3457297) (lf 131954281152576)))) (node (node (node (node (lf 106501) (lf 131954818023496) (lf 106501) (lf 106501)) (lf 132503030849709) (lf 53332555816989) (lf 3178785)) (node (lf 417811) (lf 69823350956079) (lf 123710025212065) (lf 3342675)) (node (lf 990895282651873420) (lf 1477224663142154308) (lf 69826572574767) (lf 3506557)) (node (lf 1324083581899038726) (lf 5839167571) (lf 139104060407996) (lf 13892911144))) (node (node (node (lf 79791760533807327459983364) (lf 16912449615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483379) (lf 123709890977949) (lf 3440941)) (node (lf 1237015) (lf 12819325087) (lf 195720318058532) (lf 3318163)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 1657386792527724592) (lf 1695751)) (node (lf 32438747504683) (lf 1761367) (lf 3162371) (lf 117659287601196))) (node (node (node (lf 112711552868493) (lf 139652339056726) (lf 112711552868493) (lf 112711552868493)) (lf 16711622809) (lf 9298167940976408625308) (lf 3277119)) (node (lf 119307817394327) (lf 7121298999747529801888) (lf 7449960491) (lf 3424615)) (node (lf 53330676293661) (lf 15906480325) (lf 1007667) (lf 10201194520)) (node (lf 1433647) (lf 119311441764505) (lf 3211529) (lf 131953878499386))) (node (node (lf 3288604689) (lf 106115557187741) (lf 140202699612375) (lf 3375433)) (node (lf 10404368998033204142098) (lf 97926090784102505085681668) (lf 7315497005) (lf 3506545)) (node (lf 123705863938193) (lf 62128917192777) (lf 8389615675) (lf 10469629980)) (node (lf 35737416622121) (lf 136903761928345) (lf 3277079) (lf 13422362691)))) (node (node (node (node (lf 73735) (lf 14227767375) (lf 73735) (lf 73735)) (lf 106114751766697) (lf 68725987057749) (lf 3227943)) (node (lf 204819) (lf 11732417495893935505438) (lf 1013431976714764496) (lf 3473749)) (node (lf 4228128799) (lf 110514274869385) (lf 110621361578709332567638062) (lf 3408255)) (node (lf 22542605918217) (lf 5839151123) (lf 14093884496544902529118) (lf 11275124776))) (node (node (node (lf 110512261177481) (lf 117661971955796) (lf 110512261177481) (lf 110512261177481)) (lf 12819308695) (lf 123709890928845) (lf 3309873)) (node (lf 10256524826167014998022) (lf 17114325167) (lf 1612353544697462822) (lf 3473761)) (node (lf 12819095703) (lf 14631420108) (lf 132507057856721) (lf 835591)) (node (lf 1417261) (lf 12618104419007622332438) (lf 3252619) (lf 16644407340))) (node (node (node (lf 385055) (lf 138553498501216) (lf 385055) (lf 385055)) (lf 136901614182553) (lf 53332690034719) (lf 3440961)) (node (lf 828750302635278472) (lf 869299194036617376) (lf 62129722712109) (lf 3309933)) (node (lf 53330676293649) (lf 1695823) (lf 8523800663) (lf 123155503644696)) (node (lf 7449485359) (lf 136903762043081) (lf 3244301) (lf 12885450816))) (node (node (lf 9731940489) (lf 139100906021021) (lf 9371954918371161129118) (lf 3490121)) (node (lf 119857371906203) (lf 1630279) (lf 139104396091565) (lf 3424627)) (node (lf 123708011454617) (lf 101553310987325458780586000) (lf 8255135803) (lf 123155772080156)) (node (lf 26941055115281) (lf 6376104027) (lf 3473689) (lf 15033172035)))) (node (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 132504104607917) (lf 68725987057693) (lf 3375401)) (node (lf 237593) (lf 106115691405471) (lf 1013431976446263456) (lf 3408215)) (node (lf 6375596059) (lf 128106595147913) (lf 62129856946225) (lf 3539327)) (node (lf 1333091880732508168) (lf 6241820741) (lf 14093884494345342271550) (lf 139649252048936))) (node (node (node (lf 109962438312073) (lf 16644735060) (lf 109962438312073) (lf 109962438312073)) (lf 1507478) (lf 123709890863261) (lf 3424565)) (node (lf 14429659287) (lf 1441187619047604256) (lf 132506789159081) (lf 3375461)) (node (lf 35736342749213) (lf 7315529805) (lf 8892402629997261095088) (lf 17046683655)) (node (lf 11068532857727317475340) (lf 122060287959238) (lf 3326211) (lf 12482797626))) (node (node (node (lf 1433759) (lf 16912449638) (lf 1433759) (lf 1433759)) (lf 11585104751532957909018) (lf 69825364451415) (lf 3547567)) (node (lf 7969822190145161576584) (lf 680003) (lf 8389533805) (lf 3285391)) (node (lf 123705863954589) (lf 909391) (lf 16712007864) (lf 138548666662936)) (node (lf 7449468967) (lf 136904298930389) (lf 3244303) (lf 116561118134336))) (node (node (lf 11879456905) (lf 139100905906333) (lf 53332689952801) (lf 3244363)) (node (lf 6241361947) (lf 98531217821735768159698950) (lf 131957301805228) (lf 3449251)) (node (lf 3020234789) (lf 132506252353741) (lf 208915598884956) (lf 138548935098396)) (node (lf 35737416572945) (lf 6376087579) (lf 3195163) (lf 16912449603))))) (node (node (node (node (node (lf 73733) (lf 117661166649416) (lf 73733) (lf 73733)) (lf 91882494582086001678942224) (lf 1810525) (lf 3522845)) (node (lf 7674638256168252833928) (lf 35738356244527) (lf 1585320401457250336) (lf 3342673)) (node (lf 990879889489084556) (lf 44535120453701) (lf 62129856929839) (lf 3416479)) (node (lf 368677) (lf 132506252353681) (lf 16980476092) (lf 11274838056))) (node (node (node (lf 40134926016521) (lf 16107823216) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607889) (lf 105181121517887267174711324) (lf 3522857)) (node (lf 696349) (lf 140200686117039) (lf 195720318058532) (lf 3359067)) (node (lf 10805829787) (lf 8560262142083443769480) (lf 13577312605488510795824) (lf 12482723847)) (node (lf 127555698237576) (lf 14497259716) (lf 17114579134) (lf 11543371820))) (node (node (node (lf 9887797121270329483268) (lf 131955757547606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16711688377) (lf 139103053652125) (lf 3391803)) (node (lf 1677910025) (lf 175926222913568) (lf 136355079848104) (lf 3539301)) (node (lf 53328528777241) (lf 14027432133) (lf 974931) (lf 105563317338136)) (node (lf 1062952877965025420) (lf 123709622509781) (lf 3514795) (lf 117660227125306))) (node (node (node (lf 2214731789) (lf 16913465468) (lf 2214731789) (lf 2214731789)) (lf 12617998490) (lf 140202833862871) (lf 3211591)) (node (lf 50031738724379) (lf 4899512325) (lf 62129722466349) (lf 3441009)) (node (lf 106113677893785) (lf 1712209) (lf 8523849851) (lf 105563585773596)) (node (lf 1450033) (lf 136904298930377) (lf 3178773) (lf 16644571200)))) (node (node (node (node (lf 303109) (lf 16644636744) (lf 303109) (lf 303109)) (lf 106114751783081) (lf 68725718605909) (lf 3277089)) (node (lf 679955) (lf 69823350956063) (lf 123710025179345) (lf 3375445)) (node (lf 990895282853224588) (lf 1477220814650114056) (lf 69826438324327) (lf 3539325)) (node (lf 1324114368627269638) (lf 6107603027) (lf 2089087) (lf 116559507521576))) (node (node (node (lf 79791760605864921497911300) (lf 16913129596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 417811) (lf 139103053766869) (lf 3457325)) (node (lf 47830433718291) (lf 17114325179) (lf 1612353545167495238) (lf 3375457)) (node (lf 10671579287) (lf 1695949) (lf 132507192107241) (lf 14227767303)) (node (lf 58827831877675) (lf 52232641372183) (lf 3187075) (lf 123156845821996))) (node (node (node (lf 112711552966797) (lf 15033221216) (lf 112711552966797) (lf 112711552966797)) (lf 106115288604825) (lf 1826911) (lf 3350935)) (node (lf 119307280507017) (lf 869299194305118384) (lf 1941613) (lf 3457383)) (node (lf 35736342700049) (lf 13758931085) (lf 679987) (lf 13892780056)) (node (lf 3288719403) (lf 123709622509769) (lf 3227913) (lf 16644522042))) (node (node (lf 5436088337) (lf 139101174472891) (lf 140202699612319) (lf 3408201)) (node (lf 10404369013426501148690) (lf 117111747322053) (lf 68726792233005) (lf 3539313)) (node (lf 123708011454621) (lf 53331750363153) (lf 8523833451) (lf 13892812828)) (node (lf 62125695688745) (lf 9150593986187843240136) (lf 3375385) (lf 1695811)))) (node (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 97318390276241) (lf 53332555767837) (lf 3260711)) (node (lf 237587) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 3490133)) (node (lf 6375612447) (lf 128107132035271) (lf 140203907735727) (lf 3441023)) (node (lf 10920688686960707141640) (lf 102157552558725185994768402) (lf 14093884496544902529086) (lf 131952670539816))) (node (node (node (lf 110512261243017) (lf 123159530176596) (lf 110512261243017) (lf 110512261243017)) (lf 12752191638) (lf 139103322218709) (lf 3326257)) (node (lf 10256777031044682629126) (lf 17114325151) (lf 13208400242012120989734) (lf 3490145)) (node (lf 14966579351) (lf 1679437) (lf 132506789224625) (lf 16107044871)) (node (lf 59926672416811) (lf 12618104422856248573974) (lf 3260675) (lf 138550008840236))) (node (node (node (lf 9961593105864873607174) (lf 139653010145376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1116998273120665752) (lf 69825498701911) (lf 3473729)) (node (lf 972865490711134344) (lf 869298094524989600) (lf 8389501035) (lf 3162479)) (node (lf 87046200935750735069642768) (lf 663631) (lf 7986798679) (lf 10201382936)) (node (lf 4228243499) (lf 119311441666201) (lf 3326221) (lf 109964048269376))) (node (node (lf 10805715085) (lf 106115557073053) (lf 9371950412022486253726) (lf 3539273)) (node (lf 119859250970779) (lf 56630687899719) (lf 132507057627309) (lf 3506547)) (node (lf 123708011454609) (lf 101553901283135817486237712) (lf 2072701) (lf 10469818396)) (node (lf 62125695672361) (lf 6241869907) (lf 3490073) (lf 835651)))) (node (node (node (node (lf 22541666164741) (lf 15034081376) (lf 22541666164741) (lf 22541666164741)) (lf 132503030833297) (lf 68725718556749) (lf 3408169)) (node (lf 5704491033) (lf 140200686117051) (lf 1013430876934635680) (lf 3424599)) (node (lf 4228112407) (lf 8560262142083443769540) (lf 62129856716849) (lf 10200743943)) (node (lf 1333091880732491784) (lf 1531274456545771588) (lf 115457101795695841518534718) (lf 102266124582956))) (node (node (node (lf 1155085) (lf 138552693194836) (lf 1155085) (lf 1155085)) (lf 12752191638) (lf 139103322218653) (lf 3473717)) (node (lf 14429708439) (lf 175926223028272) (lf 136904835670185) (lf 3391845)) (node (lf 35736342749209) (lf 7315497029) (lf 1085498367919390896) (lf 85772107743256)) (node (lf 11068532859376786243596) (lf 999917878962077846) (lf 3350935) (lf 109963645616186))) (node (node (node (lf 1695903) (lf 17046683750) (lf 1695903) (lf 1695903)) (lf 11585104749883086422042) (lf 52232909938719) (lf 3178821)) (node (lf 972878685320454280) (lf 1613893) (lf 7584194637) (lf 3309935)) (node (lf 106113677910169) (lf 1712335) (lf 16711876792) (lf 139648178307096)) (node (lf 7449600047) (lf 123709622493337) (lf 3260687) (lf 117660629778496))) (node (node (lf 14026940553) (lf 864795044787617948) (lf 1585320401457348688) (lf 3260747)) (node (lf 6241394717) (lf 117661570236615) (lf 138554371571884) (lf 3187075)) (node (lf 2751766533) (lf 132505178579089) (lf 1711436586065690716) (lf 139648446742556)) (node (lf 62126769446953) (lf 6107586587) (lf 3244315) (lf 17046683715))))) (node (node (node (node (node (lf 2483101701) (lf 123158724870216) (lf 2483101701) (lf 2483101701)) (lf 97318524526761) (lf 53332555817045) (lf 3440927)) (node (lf 188435) (lf 35738356244511) (lf 1585320401323032608) (lf 3227987)) (node (lf 990895282853224602) (lf 40136939708425) (lf 69826572574823) (lf 3441021)) (node (lf 303109) (lf 8265082710607389065360) (lf 16980345020) (lf 109962437656616))) (node (node (node (lf 40134926082057) (lf 2031695) (lf 40134926082057) (lf 40134926082057)) (lf 7084346957107568115856) (lf 123709890978005) (lf 3195179)) (node (lf 696325) (lf 140200686117023) (lf 23891312676) (lf 3178845)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 13577312605488510795824) (lf 12885426183)) (node (lf 1044936280432255112) (lf 14765695172) (lf 140203706269886) (lf 13892943916))) (node (node (node (lf 9887797121271134789636) (lf 16644751446) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12416524441) (lf 8265136760400524181660) (lf 3440955)) (node (lf 1261025489527685128) (lf 106115691421873) (lf 7449976939) (lf 3359079)) (node (lf 35736342732817) (lf 14832771277) (lf 974899) (lf 10201096216)) (node (lf 129754989961356) (lf 119311441764553) (lf 3547567) (lf 123157785346106))) (node (node (node (lf 2214731785) (lf 17047683198) (lf 2214731785) (lf 2214731785)) (lf 12752216218) (lf 123710025162911) (lf 3227975)) (node (lf 32437673615379) (lf 5704884293) (lf 8389501005) (lf 3457393)) (node (lf 123705863938201) (lf 53331750395977) (lf 8389615723) (lf 10469531676)) (node (lf 35737416622125) (lf 123709622395033) (lf 3211543) (lf 138551351017536)))) (node (node (node (node (lf 565253) (lf 138551887888456) (lf 565253) (lf 565253)) (lf 132503030849705) (lf 68725718605853) (lf 3162407)) (node (lf 1812127763) (lf 69823216705583) (lf 123710025179297) (lf 3391829)) (node (lf 1302559) (lf 1477224663142154248) (lf 69826438291503) (lf 3359103)) (node (lf 1384489) (lf 5704933395) (lf 69827243663455) (lf 117659019165736))) (node (node (node (lf 92919001391241) (lf 17046683727) (lf 92919001391241) (lf 92919001391241)) (lf 417829) (lf 121510733455517) (lf 3522861)) (node (lf 47830836387863) (lf 140200551866543) (lf 1612353545167495206) (lf 3408225)) (node (lf 12819095707) (lf 1794253) (lf 132507192107217) (lf 14362001415)) (node (lf 1342130966160048171) (lf 12618104422856248672326) (lf 3195139) (lf 11543560236))) (node (node (node (lf 253969) (lf 131956428636256) (lf 253969) (lf 253969)) (lf 136902151184553) (lf 53332690034775) (lf 3375425)) (node (lf 119309428007063) (lf 869299194305118368) (lf 7584194667) (lf 3506535)) (node (lf 53328528744465) (lf 15906611405) (lf 1666398940255895602) (lf 116558433779736)) (node (lf 3288719399) (lf 136904298930391) (lf 3326217) (lf 138550948364346))) (node (node (lf 5436219409) (lf 103916399599773) (lf 140202699579551) (lf 3424585)) (node (lf 102815008792731) (lf 13691846853) (lf 110016824881924623630434348) (lf 3359091)) (node (lf 106113677861009) (lf 62127843385361) (lf 8523833435) (lf 116558702215196)) (node (lf 62126769446959) (lf 8265118743802991411352) (lf 3408153) (lf 14227767363)))) (node (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 132503030833321) (lf 68725987057741) (lf 3309863)) (node (lf 696339) (lf 12953575611) (lf 1013431976714764448) (lf 3539285)) (node (lf 2080595991) (lf 114912455614601) (lf 131957436039342) (lf 3473791)) (node (lf 1333091880732508196) (lf 1744981) (lf 14093884496544902398014) (lf 16644374568))) (node (node (node (lf 92369178460297) (lf 14227914836) (lf 92369178460297) (lf 92369178460297)) (lf 1556664) (lf 123709890928797) (lf 3375413)) (node (lf 10671562903) (lf 1581121) (lf 136905372803273) (lf 3514795)) (node (lf 14966841503) (lf 5436448837) (lf 1085498367919587536) (lf 2031623)) (node (lf 11068262641749675245580) (lf 103367511432038389123694614) (lf 3285391) (lf 139649520484396))) (node (node (node (lf 1302673) (lf 16107044966) (lf 1302673) (lf 1302673)) (lf 1531963) (lf 53332690001951) (lf 3506497)) (node (lf 972878685320454294) (lf 565315) (lf 7315742765) (lf 3211631)) (node (lf 88521357631641) (lf 647239) (lf 136904835801273) (lf 131951596797976)) (node (lf 7449468971) (lf 136903762043033) (lf 3162383) (lf 12885549120))) (node (node (lf 11879456909) (lf 139101174472877) (lf 1843297) (lf 3162443)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 139104127393965) (lf 3539315)) (node (lf 8265006124671624741008) (lf 101553901350691461298487312) (lf 1711436586065690716) (lf 131951865233436)) (node (lf 35737416605713) (lf 6241869851) (lf 3522841) (lf 16107044931)))) (node (node (node (node (lf 40134925950981) (lf 835663) (lf 40134925950981) (lf 40134925950981)) (lf 106114751733905) (lf 68725718556701) (lf 3424553)) (node (lf 204805) (lf 12953575599) (lf 7315431461) (lf 3473751)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 62129722499121) (lf 10469212167)) (node (lf 101166882300040) (lf 120960776315076) (lf 140203773386943) (lf 105564659515436))) (node (node (node (lf 24740957921293) (lf 139652204838996) (lf 24740957921293) (lf 24740957921293)) (lf 1556630) (lf 139103053717709) (lf 3506485)) (node (lf 117658348617879) (lf 175926223028256) (lf 136355549880520) (lf 3424613)) (node (lf 53328528793625) (lf 5167947789) (lf 1085498367650955440) (lf 92369177608216)) (node (lf 130304812884109) (lf 122060287959190) (lf 3416479) (lf 12482895930))) (node (node (node (lf 113261375897744) (lf 16644964464) (lf 113261375897744) (lf 113261375897744)) (lf 12752224443) (lf 69825364418591) (lf 3195205)) (node (lf 1269787) (lf 46734412161093) (lf 7584194605) (lf 3342703)) (node (lf 123705863954585) (lf 1695943) (lf 136904768684216) (lf 92369446043676)) (node (lf 12819243183) (lf 136903762026697) (lf 3293455) (lf 123158187999296))) (node (node (lf 11879587985) (lf 1135012671898730668) (lf 12986944728738600452128) (lf 3293515)) (node (lf 10478164982626875817996) (lf 13826064583) (lf 1957999) (lf 3219847)) (node (lf 335909) (lf 132506252353737) (lf 208915598770268) (lf 94569274638376)) (node (lf 62125695639569) (lf 104576584825608357357961242) (lf 3277083) (lf 13422420040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcca435c1f90579 0xe72436c431088a 0x1ef43e1886f85c6 0x21ce28a85a290e3) (w 0x21d60b5815b00bd 0x18c243bc26f0389 0x18e243cc5d70dfa 0x15ac2bc46398e0a)) (q (w 0x21f62e0863a90f7 0x19ea43fc4350b05 0x419585b10df2 0x1a3e382868e9103) (w 0x220e216843f0665 0x8c232cc5c70cb1 0x1ba436048858456 0x128c444c63d110f))) (q (q (w 0x16c62d985b09117 0x1bfc2ec45b38002 0x223600080550b5e 0x156a447c6fb0ca5) (w 0x1c4436348918972 0x67a44ac6bb1127 0xe1424c4897805e 0x226e1f1855c9133)) (q (w 0x1c14381489d8496 0x15ec450c651113f 0x229638286509147 0x1a52453c8a1057d) (w 0x21f438348a98b8a 0x22b60a882be9157 0x8c2457c3d71009 0x22ce11588b182fe)))) (q (q (q (w 0x21245ac1850461 0x5e411848b78092 0x1542de85e09173 0x9822f0c6690b7b) (w 0x1bf42e448bb81de 0x22f602a802d0bae 0x17a45fc6ef0a9d 0x107c2bd48c182e2)) (q (w 0x1bbc38887009187 0x1692377c54f0af6 0x171c32048c58546 0x231e388864e8c83) (w 0x1a72464c4cd0b09 0x233638a88cb8df6 0x50c16248cf8762 0x234e22a848091a3))) (q (q (w 0x12ba46ac5070a45 0x2ac11c48d78d8e 0xa0c11b48d98506 0x1b2c37d871491b7) (w 0x237e055823a91bb 0x1202470c7110e1d 0x1b2a471c4150296 0x231c38746cb8df6)) (q (w 0x1b82472c595118f 0x227c37148e791c2 0x1c0c38286ae91d3 0x157a475c4810e07) (w 0x1adc35a48ed87c6 0x1204477c6570d6b 0x23ce45082c491e3 0x161a47ac4350745))))) (q (q (q (q (w 0xf6c47a48f78886 0x23ee21b83a291f3 0x2fa47ec2dd0749 0x23fe11b823b0266) (w 0xcac2ec86ff0cf1 0x240e280890180aa 0x24162ae83c911fd 0x1572483c7110dc1)) (q (w 0x4c407949098792 0x243647086ac9217 0x239415e490f8b26 0x185636d86149223) (w 0x244e1f583d5108d 0x127235fc6fb0d7d 0x205402f491586fe 0x94c12687e4922f))) (q (q (w 0xfac1f0883a9233 0x24761bf83249237 0x189a48fc3eb0ac5 0x18e432846278dfe) (w 0x229645286bc9243 0x179c2fdc6ff0bf5 0x17062e086b09247 0xc94191834505e1)) (q (w 0x249e2798584924b 0xfac494c4bd0abd 0x24b638286bc9257 0x83402f492f8dc6) (w 0x18b6374862c9263 0x171c30249338e12 0xd741af83248c0b 0x24de2e1863c926b)))) (q (q (q (w 0x17a49cc29f0469 0x1c2a094c1df0252 0x1ba4349493b8d6e 0xa6c02f493d8d82) (w 0x250644484a6927f 0x8ea4a1c2a30b45 0xf7c2af4945848e 0x25263748708928f)) (q (w 0x24ce0de89330af1 0x8f24a5c6af0909 0x15ac2bd494d8546 0x15942748578929f) (w 0x254e279858292a3 0xf7c4aac2490abd 0xd2c1a4858292af 0x6a24adc2f112b3))) (q (q (w 0x13cc2a041a9842e 0x10142c1495d842e 0x161a4b0c4cd12bf 0x9dc2c2496384ee) (w 0xab411c496589e6 0x25a614b823492cf 0x121a483c9070d8d 0xa9c02f496b8826)) (q (w 0x2384380496d854a 0x25c6141823492df 0x59c1bf83e70939 0x110c1d14973887a) (w 0x13c4231833292eb 0x25e613c858692ef 0xa0c160497b8886 0x25fe25b855892fb)))))) (q (q (q (q (q (w 0x6dc0de84c90361 0x6de129892a8363 0x97a4c0c2a90469 0x9cc2c34983855e) (w 0x261e103805e930b 0x24fa4c4c4550b2d 0xaac11c42998532 0x262e23285a4927f)) (q (w 0xabe15782b100bd 0x180a4c6c0f104c9 0x13342c145c58b8a 0x263e154825e8c07) (w 0x264613280ef00be 0x14aa4c9c6790655 0x141c2904995925e 0x2666125823a932f))) (q (q (w 0x266e07782ab04c1 0x1a424cec54b0af5 0x267e38386918df6 0x129c4d0c8890461) (w 0x165a4d2c54b1347 0x9624d3c5470a96 0x150c2cc49a98ae2 0x1a418545998b36)) (q (w 0xe2c1d8459b861a 0x4c420184729357 0x26be37d8706935b 0x15e24d8c8ab0af1) (w 0xdc429549b38aca 0x1bfc2d749b58402 0x141c22a8598936f 0x16b433b832a9373)))) (q (q (q (w 0x1fc0f0805e9377 0x26f6278833283c3 0x26fe112821100bd 0x17a4e0c035034d) (w 0x1c4431b49c3841e 0x4e415f470f8e1e 0x271e0b9849c938b 0x17924e4c4610775)) (q (w 0x405485ab0dfa 0x179603f805e8153 0x1b6c32549cb8256 0x15414a89cd8bba) (w 0x5540138372939f 0x175c2d6860b0d06 0x65c0ce81d900aa 0xa5c130437380da))) (q (q (w 0x1a6638886988b5b 0xea621a83db0751 0x17424e8c42d074d 0xcac02186770dfa) (w 0x15e233bc36906e2 0x24424e9c15111e6 0x128a488c54b0a8e 0x228415e46bd8d7a)) (q (w 0x275e05d823a93ab 0x23024ecc36b061d 0x8ac45c48c182be 0x170c36084a293b7) (w 0x277e44785f093bb 0x7222fac6b70be9 0x16dc33e49e1809a 0x19f635485b78656))))) (q (q (q (q (w 0x67a354c4bb0a81 0x268425040c98192 0x91c11c49e3830a 0xfa42ae49e58176) (w 0x15724f4c24b13cf 0x27b612889eb87ae 0x8da4f7c0bb0471 0x137c25149f18496)) (q (w 0x27d600d819c93e7 0xf024fbc2e30955 0x50c15f49f98176 0x19ee33d832a93f7) (w 0x19ba4fec36b090d 0x54418882c3111e 0x223c30f49ff86d6 0x674500c2c3111f))) (q (q (w 0x187e37d861e9407 0x1af2502c88f0339 0x196416045bf8b7e 0x170e2e186208d7b) (w 0x1942503c3eb0ab9 0x4c407a4a098b7e 0x2836129889a9417 0x12b2507c2511135)) (q (w 0x176402a4a1185ea 0x171e2e385f68bb3 0x15e22f8c6fb0be1 0x252436045f789b6) (w 0x12824a4c5770d83 0x21e402a4a138d82 0x17a101c20310f3 0x12ca50ac2190412)))) (q (q (q (w 0x23a42954a1785ea 0x218a50dc5791433 0x157250ec4b909b6 0x24dc3104a1f879e) (w 0x24de22683c28c43 0x1582510c2e30941 0x2202511c4b707ca 0x1b042514a258a02)) (q (w 0x28a62a5857d144f 0x8fa515c01b033d 0x267c2bd4a2d8506 0xefc18c83c2945f) (w 0xf0e1b6830e8633 0x28c621b83d90741 0x162a519c1270469 0xf942ac4a35899a))) (q (q (w 0x5fc0ce4a37896e 0x1a06340832a9473 0x15ac51dc41b0af5 0x28fe22183a6947b) (w 0x186a2b1c4b90ac5 0x224c3804a419126 0x29161e783be9487 0x24e2523c2130599)) (q (w 0x13c42c149398482 0x17062e0869c9493 0x1a64335469d8902 0x292e17a830b075e) (w 0xfac25e8035064d 0x173637c85cc949b 0x2330c6f90cc1 0x4322d5c6fd0b56))))))) (q (q (q (q (q (q (w 0x165a527c04902c6 0x113c1d74a518aca 0xcc0d34a538722 0x11341df4a558446) (w 0x296615685a494af 0x18ee31d89af0af5 0x9344d7c2a3046d 0x112c197844894b7)) (q (w 0x112e1b5852a8893 0xeca11ec0b70479 0x15241ce4a5d8716 0x24ec2bf4a5f8af6) (w 0x9ac13046958d2a 0x29860c284a29277 0x14fa531c2a305a5 0x126a532c36306ba))) (q (q (w 0xad402f4a678702 0x87c4984a698566 0x29b6052873c94d7 0x8c2537c4650775) (w 0x29ce5148a719116 0x17a53ac2dd0639 0xc7253bc2a1053e 0xeea53cc349068e)) (q (w 0x5cc2244a7b8802 0xd3c1994a7d82ca 0x159431d4a7f8a82 0x2a06274857e8c77) (w 0x129a53ac2f314e9 0x93416a4a838732 0x235e38888d6950b 0x22da543c4f50a79)))) (q (q (q (w 0x11543e248b78706 0x1772544c7c70fa2 0x273402a45dd8db6 0x2a2e4dd865c939b) (w 0x126a546c5650af5 0x14a2547c36106ba 0xa6445d4a9189fe 0x82413a88bb80be)) (q (w 0x1bf43054a938432 0xc141d74a958bae 0x2a5402a430588fa 0xb8c541839c952b) (w 0x117c22d8900952f 0x2a6e156825e9533 0x12443b4a9d84de 0x2646137899090ef))) (q (q (w 0x2a7e1a3834f0a79 0x8f2550c17f0e7d 0x2ec1de4aa38486 0x2a9e383857a954b) (w 0x1b1e38886c70959 0x8da554c4cd0385 0x10042d24aab848e 0x2abe1218238955b)) (q (w 0x17a558c0bd0471 0x8341678ab382b2 0x90c11b4ab5843e 0x19e437f86d6956f) (w 0x17f233cc32b0a22 0x16c607580010b62 0xc445b45fd814e 0x2ae60788262916f))))) (q (q (q (q (w 0x223255dc26f04bd 0x82c02f4abd812e 0x1c4445f4abf843a 0xdfc1e68492917f) (w 0xaa411b43cd88ca 0x2b0e45f86369583 0x4a2562c4630b49 0x1c44321412980fe)) (q (w 0x192632d86488c87 0x1c143894ac784b6 0x16bc00046458c8a 0x7fc4e682928b5f) (w 0x7b42c985230242 0x16ca149c5950a46 0xa5c16849cd82fa 0x2b2e15185a89593))) (q (q (w 0x26de00089b70bcd 0x12ba2eec5dd00a9 0xd844d64acd8a0e 0x11c61b08470935b) (w 0x11ca23ac36108e9 0xd8c28b447386c2 0xe1e1ae83868a2f 0x272a1c4c35d0711)) (q (w 0xd8c0f049cb86c2 0x16a615685a883c3 0xdda05ac0150169 0x6417b437786aa) (w 0xbe600c82f885ef 0xa217dc01905f5 0x4c01540298026 0xb6009802c8057)))) (q (q (q (w 0x1442175c2d705d5 0xd541ba451186b6 0x144e1ad851286eb 0x2ca1cac2db0729) (w 0x5c0c540b3802a 0x63600b818c8317 0x24ea52ac4bb14a9 0x4c45e493b852e)) (q (w 0x19e61ad8678917b 0x292a33bc3550ced 0x299453f4a4b8aaa 0xdce1aa837294cb) (w 0x22ddc5bb0001 0x16e400045b58b6a 0x16e62ed80548003 0x1522ebc5d700a9))) (q (q (w 0x178c03840558bbe 0x176e303812280e3 0xcaa091c6090245 0x1a241ca432b8cfe) (w 0x178e34583948bbf 0xffa1cac6870729 0x1bc42a743ff8d4a 0x1826379854e8c0f)) (q (w 0x153a33fc6f70a9d 0x1c441ff454f8dea 0x19c6374867087ff 0x1b9a343c6e90d99) (w 0x1ba403846898dd2 0x19ce35b867280e3 0x181a345c6b70d41 0x1bec33746078e0a)))))) (q (q (q (q (q (w 0x182637d86088cdf 0x1892317c65b0c5d 0x196c09146258cb6 0x196e37e86628247) (w 0x183a2fcc6fd0bf1 0x1bf436a460f8dfa 0x175e37e85d68cc7 0x16ba32fc6ff0cbd)) (q (w 0x1bfc4c945af8dfe 0x199e37c86668d43 0x184a2f4c6f90bd1 0x1be41ca46138df2) (w 0x16d636d85b4872b 0x152000c6ab0001 0x1aac19540558d56 0x173e32685ce8657))) (q (q (w 0x18022eac64d0ba9 0x193430c46018c9a 0x18d632686348c33 0xbda2ddc64d0b75) (w 0xb6417c42f785b2 0xbee16c82fa85f3 0xbe217bc35705ed 0xd5c17d42f986ae)) (q (w 0xbfe1af82fe85f7 0xc0217ec35f05f9 0x44c1b9430186be 0x16cc273867a86e7) (w 0x1a960bf875e8c9b 0xe9a355c4db0f29 0x16ca1a5c34f0696 0x3c449d46b7845a)))) (q (q (q (w 0x1b5615682668d9b 0x90c165823d1429 0x67a36dc29704d2 0x17c01786e7842a) (w 0x8ec11b80b70552 0x1bc610a89868dd3 0x1bce0f784d11201 0x1bd63c487851119)) (q (w 0x8a237bc17b0339 0x1334251422980ae 0x1bee0fc852a8df3 0x14aa37ec17b13e5) (w 0x5ec25146ff83ea 0x1c460d5888c8e0b 0x16922d8c3fb0b61 0x276249dc283089a))) (q (q (w 0x7c415e4987804e 0x276631481ae9327 0xda448049f38002 0x9c0fe89fe94ff) (w 0x2b3e1e9855893ff 0x22e2568c4df13ed 0x19d2569c6510c72 0x26f43d84ad58c4a)) (q (w 0xfc0de4ad78f4e 0x9c0ce403f83e6 0x114422c890083e7 0x2b6e279858895b3) (w 0x19bc38a4add84ee 0x2b8617184a695bf 0x2b8e2a885070b29 0x1d524c4c5531311))))) (q (q (q (q (w 0x2b9e4708ae595c6 0x1262574c5030d41 0x2af2575c44d06ca 0x2b8a55ec15302fa) (w 0xa24576c2bd118e 0x23341d74aef8ae2 0x180c2514af18b26 0x2214579c63d110e)) (q (w 0x129a57ac7431542 0x15c45714af785ba 0x2bee2b8898895f3 0xeea57ec6b50dd5) (w 0x148a57fc0bd08e6 0x1a642f64b01925e 0x5440a187729607 0x2c1e46d82bc960b))) (q (q (w 0x2c262b882891311 0x129c585c92d0cd9 0x2c3e1718b0d861a 0x1874588c92d094d) (w 0xa2c14685b89627 0x2bfe57f83c0962b 0x67258bc27b0b0d 0x5fc2514b198c42)) (q (w 0x160c58ec4cd1637 0x2bc056888c963f 0x2c8e122855a9643 0x221c37e4b258f3e) (w 0x2bd60508af4964f 0xb5416782a11429 0x2b82595c2451653 0x1742596c63d110e)))) (q (q (q (w 0x6e402181ad1376 0x2a2c17541ad837a 0x2cbe04d876e9517 0x2cce2c38b3184f6) (w 0x148c14184ff0b45 0x5440a18372966b 0x14ac16282bd067e 0x1a2432881bd0956)) (q (w 0x18e42e1862d110e 0x5e426f88b90c7a 0x1cb40fe8b330f52 0x25dc2d243738456) (w 0x54441f88350b06 0x264c16282830512 0x20544a987a903e2 0x25de490823092a7))) (q (q (w 0xdcc41c895302fe 0xdce3e1822b0e9e 0x1ea40bc8af30461 0x8ac1b987db12c6) (w 0x148a1b9caf50f86 0x154c423495391ce 0x2bd6266870495e7 0x148a599c2910b2d)) (q (w 0x128a59bc503099e 0x15442c94b39899e 0xf942ae4b3b8a0e 0x2cfe050883c967b) (w 0x12dc5914b418eb6 0x2d160bf8ae09687 0xa2458488c7057d 0x2d26050875a968f)))))))) (q (q (q (q (q (q (q (w 0x2ca21b9c3731681 0x61c2534b2984ee 0x2d361448af89697 0x2d3e3c680a10e7d) (w 0x1c525a8c4dd0cf5 0x1a1c2564b538c12 0x1e2c1994b558e2e 0xdce1b98b4e96af)) (q (w 0x2ce425382e70d41 0xa3c2858594969f 0xda45744b598ae2 0x1a82574c52b0a46) (w 0x7d457484d309ca 0x15c422c8b3289a7 0x2ba616d88be89cb 0x2cce1ad83590b25))) (q (q (w 0x2d6e08981150b2d 0x2d760f582850579 0x2d7e09e8287057d 0x11f25b0c38b117d) (w 0x12125b1c3690822 0x31a5b2c35506b2 0x31a5b3c0150026 0xa244c94b69816a)) (q (w 0x1764282867a96d7 0xafa282c5af0b66 0x2be43aa4b6d8296 0x2dc60a4848696df) (w 0x2c520c6c18d0335 0x1adc33d419b8b66 0x2dd614185a296e7 0xcca5bbc4ff1285)))) (q (q (q (w 0x13cc27b8b79904a 0x8ac550823096f7 0x2dfe13d873c96fb 0x16e25c0c8150665) (w 0x7f415e4b838cc2 0x165a5c3c289170b 0x2e264708497089a 0x6ba5c5c82d0665)) (q (w 0x6040ce4b8d8996 0x5342dc401d803a 0x2e4609e82be971f 0x172a5c9c6990765) (w 0x14042564b958b5e 0x2e660fc877e972f 0xe725cdc2a31315 0x15da5cec2db05ae))) (q (q (w 0x96a5cfc41d09c2 0x19f42114ba1822e 0x19f644f85f68847 0x2e8e0fd814d0589) (w 0x2e9639a87f71201 0x15e2369c32b0da5 0x27c2d74ba789aa 0x24025d4c5d90126)) (q (w 0x6042534bab83f6 0xa2c15e4bad85d2 0xa3415f4baf83d6 0x2ec65d78901027a) (w 0x7c45d9c1510589 0x446088825a976b 0x2ede0ed81d3032d 0x4461438111057d))))) (q (q (q (q (w 0x2ec25dcc44d14a1 0x7c44e94bb19746 0x1c1c348839c9777 0x91453b82ce977b) (w 0x91415182ce977f 0xec406184809783 0x104c1c5855308aa 0x23460fe88d09787)) (q (w 0x1dca5e2c6710d25 0x11f25e3c7ad04ea 0x2ef42bd490f921e 0x1a025e4c38d081a) (w 0x96c26480eb0c02 0x96c047860184b2 0xdfc1f2849c9797 0x2f3e1e78558979b))) (q (q (w 0x253a5e8c4e90e09 0x6042dd4bd39156 0x13541c78a830d02 0x28845e4839d09ce) (w 0x1c1c35f869105c6 0x8c20c0c4130af6 0x136c0bf85791156 0x15e447485209507)) (q (w 0x154c22a859297ab 0x221c384857897af 0x2f6e5e884e917b3 0x148a5eec4ff0959) (w 0x1482474c9b311d2 0xb52473c59311ce 0x23cc2bf4bdf84ea 0x8741be8a8691e7)))) (q (q (q (w 0x16cc05889aa950f 0x2f86480867b08ae 0x117633d845d0b71 0xecc1da83930b66) (w 0xe441c9888097c7 0x2f9e26b870497cb 0x2fa62138463092d 0x2fae219837b0939)) (q (w 0xbda5f6c2ef073d 0x9142ae45e18bc2 0x2fc651284ac97df 0x2fc417b85af0cc9) (w 0x12b40c485e097e3 0x199c33d45e1895e 0x5f44464bf385ee 0x2fde1e78a6e97eb))) (q (q (w 0xbfa5fcc249143d 0x270a5fdc559096e 0x199417b49c38446 0x2ffe1e483ba97fb) (w 0x1952600c8a10af1 0x4e406e4c038d12 0x301e0a082be980b 0xe92604c6090e0d)) (q (w 0x2a242404c0b87c2 0xb12606c7c70792 0x2f742d04a05940a 0xbba607c89317bb) (w 0xd241774c1192b2 0x300c1624c138746 0x305e0fe81f2982b 0x14aa60cc6710d65)))))) (q (q (q (q (q (w 0x161a57ec48715fa 0x1a2c3674c1b886a 0x220e3e08882983b 0x52c57e4c1f8b0e) (w 0x157257ec41506d6 0xe5c4384c2187b6 0x9243c04c238716 0x309e04e8762984b)) (q (w 0x30a6050824b0e85 0x1d0c2c1843d184d 0x309e614855d07d2 0x309e613887f0f85) (w 0x9ec615c09b0ec5 0x23e461487c2985b 0x1d0a618cc21185f 0xd94062849307d2))) (q (q (w 0xebc185830d089a 0x1b0c34c86730766 0xe2c17184a10d76 0xe72619c2f50aaa) (w 0x30d6250893d927a 0xe2c61982e3080a 0x30cc59e87bc9867 0x1f1461887c30f92)) (q (w 0x309c2668c2f143e 0x309e0f18516967b 0x308a617c3db17dd 0x5fc2534c318d1e) (w 0x30de05087c29867 0xb5261ccbef0792 0xb3210fc169043e 0x2efc53b81591262)))) (q (q (q (w 0x145a498c24f043e 0x1d0a5dfc5a1054a 0x2f5a61ccc3913da 0x1a2c38a83af0a92) (w 0x30ee25686cf0d96 0x19ac2268c0f1511 0x155417a830b1496 0x1f2c3e482e306d6)) (q (w 0x2c8c59e87c70972 0x1f0c1c583eb0f7a 0x30e43e28bef07c6 0x10143478870981f) (w 0x14b425685830d92 0x113454485a109fe 0xf8c3e1838b167a 0x1f143de82f50aaa))) (q (q (w 0xfac59184c31872 0x12ca61ecc0f17de 0x1a1c253830d0326 0x1a6c34f892d0ce2) (w 0x30f4620c3af187f 0x1f141c5855505ea 0xb8c60787811872 0xf8c3e183eb0f7a)) (q (w 0x30aa607c7c917de 0x30e6607874304f2 0x1d0a61ec3030985 0x303e3e18c0f0142) (w 0x303a483c9070959 0x2fba607cc39183e 0x310e2618c3987be 0x1f0c60b889d0e85))))) (q (q (q (q (w 0x1894496817b13ee 0xdac29586ed0dc6 0x311e0a882c2988b 0x1d0c503c24b140d) (w 0x1f442d18283188e 0x1b9429184ff0a0e 0x1c1436286bf0cb2 0x7f459e87c70f92)) (q (w 0x1ef2624cc0f0f72 0x2cf43e38c49188a 0x311660787b903fa 0x2c6a624c6590589) (w 0xa0c6238651125a 0x13fc28387d10b46 0x5443e48c150a46 0x1ee40fe8b3d0f8e))) (q (q (w 0x10146184c4b981e 0x1d8c2958b170dc6 0x1ef43e28afd06d6 0x226c1f583d70f86) (w 0x312c3a1824b0aba 0x2cf43e38c450f3a 0x2bf660787b903fa 0x30b43ce4c319192)) (q (w 0x30c657e8c3109be 0x1ee43768659160d 0x101c2694b07981e 0x9ec22a879d08fa) (w 0x7743b189cf0bb2 0xaf40a0814b02a6 0x1c943dd87bf058a 0x303c3dc81fd0a52)))) (q (q (q (w 0x2232269cb3d0f8e 0x22e45db822d014e 0x1d8c13d879d02f2 0x1efc0a0814b02a6) (w 0x2cf43e387250f76 0x194431c8c0f0f72 0x121a622c6530c3e 0x1f142698c4512be)) (q (w 0x303c3dc81fd0a52 0x22e2269cb3d0f8e 0x26ac3ce80b3045a 0x154c22a827b0bd2) (w 0x7744e787630b72 0xaf40a0814b02a6 0x1a6432c8641058a 0x1efc26986ad0d72))) (q (q (w 0x7f429487c50e4a 0x2cf43e38c0f0f72 0x1ee40fe8b070b0a 0xdac57e84cd181e) (w 0x2cf43e383eb0f7a 0x226c3e1855d07ae 0x134e61887430496 0x14a24afc4df0a45)) (q (w 0x9242ad4afd86d6 0x1e04618c4bd160f 0x23bc1614c4589a6 0x113414184851897) (w 0x14a2626c5a10b46 0x30543dc4c4f920e 0xdac0a8852b181e 0x303c3dc8c450f7a))))))) (q (q (q (q (q (q (w 0x10143018b3d0f8e 0xb1432b86b5090e 0xdac60787b902a2 0x2cf43e38c450f7a) (w 0x10041eb8470982b 0x168c2c1855d026e 0x13fc28387d10b42 0x1e0412987c9167a)) (q (w 0x15545084c5189a6 0x1f242ae83d70f8a 0x14a4370889304a6 0x24b451087c298a7) (w 0x133429586e31136 0x1d0c1298c5318a2 0xdac2698781182a 0x2cf43e38c450f7a))) (q (q (w 0x168461385a4982b 0x134c6124c278fa2 0x113422a8c2689a7 0x309628c8b3d0f8e) (w 0x2843e18c2d183d 0x1ee460a81f90f3a 0x30945254c15981e 0x1f0c3e282e30716)) (q (w 0x30543a1889b07ae 0xdac269855d0f92 0x2cf43e38c450f7a 0x10143468c2289a7) (w 0x14b425685831126 0x113454485a109fe 0xbd41c58c3f075e 0xf5c3c087c50aaa)))) (q (q (q (w 0x1f2c2ad855d1122 0xb8c59e830309a6 0x22743e14a4b8496 0x1562525c7c91496) (w 0x1ef460ac4b707d6 0x292e26987cb1496 0x1e742798c2d0b09 0x134c3e58c1f83e2)) (q (w 0x303c3dc8a4b0e86 0x12042028b1e9847 0x194432b892d0d6a 0x5445448c23058a) (w 0x1f1c2c68a4b0e86 0x308e60787b9167a 0x26c3e184430ec5 0x19444968b1f0142))) (q (q (w 0x30963c08a4b0e86 0xb12613c4b7159d 0x134c3e58c25183e 0x1e04525874302a2) (w 0x303c3dc8b3d0f8e 0x19640f882ba983f 0x2c7c27986c50f3a 0x4dc238842d0b06)) (q (w 0x1f2c2d185a10506 0x292c3a1815109a6 0x303c3dc8b3d0f8e 0x309636386ba981f) (w 0x303c27f8883163e 0x1f141f7855505ea 0x220e1818a4b167a 0x1f4258fc249183d))))) (q (q (q (q (w 0x1e043e48c231106 0x2c7c26987cb1122 0x24242ae83df0f7a 0x292c3a18c37163e) (w 0x220e1b88a7e89a7 0xe8a525c56f0b25 0x7940cf4a7f885a 0xc44294801b163f)) (q (w 0x1c6438b86730d12 0x1c6c32c82bc967b 0x307e2b78900981f 0x2b8c2cc856d15b1) (w 0x10141cf4c238a0e 0x30de05580da985b 0x2d42622c2e50d6d 0x224c3354b51899e))) (q (q (w 0xeba628c30b095a 0x15b460f4c538716 0x315610082c4983f 0x17462eb85d10085) (w 0x1d0c54481510909 0x315e3e383e30792 0x316618083d305fd 0xa0c05588cf0b31)) (q (w 0x1212467c2370476 0x312435c48ef91de 0x316e1b584849893 0x10d4608cc11073d) (w 0x317e50a82cc98bb 0x9145e082a302b2 0x318660e83b49783 0x12742d1813912f9)))) (q (q (q (w 0xd943e8857f080a 0x148c29584ff0a0e 0x25f632987070dca 0x7f44be86bf1635) (w 0xb74250497d87ca 0x319626d89b298c7 0x319e22a8457139d 0x2ac3a189990f99)) (q (w 0x266404f8b209333 0xdb439287bb0f7e 0x15dc3e749998312 0x12b448084d3098e) (w 0x11e41b3836d0f9a 0xed4187854908ae 0x227c3388a530766 0x17bc2f986991126))) (q (q (w 0x1efc0a880c70bda 0xbd42aa87250f76 0x131c28945f3804e 0x31ae58a82be98d3) (w 0x31b60a881fd0589 0x28424bec4db12f9 0x27e2637c5530a0e 0xbfc1e04c7185fe)) (q (w 0x31d628384ac98e7 0x17a40594c778aa2 0x17062e083ae98f3 0x31ee35a83050739) (w 0x26ca63ec0870165 0x136c6378a439486 0x25bc4d94c7f8f92 0xb74616496f89b6)))))) (q (q (q (q (q (w 0x320626d8b1a985b 0xb14641c651125a 0x321e381857e990b 0x286a644c3d31251) (w 0x2f141884c8b89b6 0xd242178332978b 0x26c1d183a50ec6 0x323605087c30f82)) (q (w 0xc3a647c36b132d 0x1a6433783b5018a 0xdac62d86ad0d62 0x32462848c66818b) (w 0x1a2425682bf136a 0x1ae435988930cb2 0xafa359c5550d5a 0x224c32c84ad1922))) (q (q (w 0x32462aa86e10dda 0x14ac29081ef1205 0x1acc24384171922 0x15ea359c457089e) (w 0x159460687038e06 0x240e26987cf0fa2 0x31a606c24911fd 0x8c24efc2bf13be)) (q (w 0x23845284c918c82 0x23ae475857a9927 0x2ec64d984c71761 0x238444f86530b26) (w 0x15942f685ef0be2 0x142c28189008bdb 0x325e2b38578992b 0x1bce0f786f31202)))) (q (q (q (w 0x251a64bc4d1192d 0x2ec45eb4c99897a 0x1abc4708659113e 0x2ec62b286ad0d72) (w 0x326e26984d50f9d 0x176264ec2dd074d 0xed405784b50a1e 0x327e2a988cb0d96)) (q (w 0x3286145828d1201 0x1a8464f8653057e 0x134c63f87ce993f 0x328e11685ae98ff) (w 0x2f62652c17f032d 0x329e0bf84ab134a 0x8e2614cc290ab9 0x19ea1dcc5a50772))) (q (q (w 0x76c5f04ca989aa 0x12cc27384d5030e 0x129c529859b095a 0xb8c2aa82f51442) (w 0x224c33888870f92 0x21c434686930d32 0x1f143e3838b0826 0xfac1eb83e90f7a)) (q (w 0x1eec3df80a10e86 0xe5c26987cf0e4a 0x28642bf48719852 0x56453b8c5e9433) (w 0xf6c4814be182d2 0xb345198a149853 0x1d8c20d8c290546 0x134c3e787c117c2))))) (q (q (q (q (w 0x2fbc1ed87c7048a 0x30a609c88710f86 0x28cc62fc0bf0471 0x24245078c290592) (w 0x30a643887c3048a 0x9144848a0f18bd 0x91451988710f86 0x22445ed878098bf)) (q (w 0x1f3c2b28c7f0f96 0x91448487c509a6 0x1f0c5f783df0f7a 0xa8c62f4c7f90e2) (w 0x30a43ce8c7f0fa2 0x14c629889429853 0x113462d80c30761 0x152434c86b50b4a))) (q (q (w 0x286c37086eb0a86 0x1f2c1b584e30a56 0xa8c16981e50a62 0x134c3e78c7f0fa2) (w 0x1f1450787431646 0xf7c3de82451212 0x1f0c5f783db0f8e 0x30aa061cc2910e2)) (q (w 0x30c3ce8b2b04ea 0x1f0450787431852 0x14aa061c8710f86 0xb1432a868909b6) (w 0x1bae0a884d30f9e 0x155417a86b30189 0x1bac10087c909b6 0x1ef43e3815106d6)))) (q (q (q (w 0xf7c1ed87c50e86 0x1efc2ae89091136 0x21c43e187250f76 0x30c3dc84d30f9e) (w 0x1f3c0a88c84818b 0x7f4125874309a6 0x1ee406282490f02 0x25f43e446b38186)) (q (w 0x30c3dc84d30f9e 0x1f1c06282490f02 0x16fc30e46eb8d66 0x25f626d817f1472) (w 0x286e2ec80930b5d 0x1bac3de802712f9 0x1e043a18c2983fa 0x1f3c06282490496))) (q (q (w 0x30ae06187b909a6 0xf6c5f58be90665 0x5fc5024be98f82 0x1ee40a880c30f72) (w 0xf7c4bf4beb8186 0x31fe04f86b698bf 0x31a42514c858462 0x1944449892d095a)) (q (w 0x16f415f86df0c9e 0xbd42aa80af139e 0x54439287bf0be6 0x1b7e20283a28be7) (w 0x31c2f886b10902 0xf041dd80ab089a 0x5fc2f987c50792 0x7ac0fd87c905fe))))))))) (q (q (q (q (q (q (q (q (w 0x5442c6802717d6 0x317c3de80c30f72 0x17ce43887c30f96 0x1f1a5f5c2491121) (w 0x15641ed8c698be6 0x21c43e1889d0e86 0x2edc0fd8b209957 0x170c25680c7033a)) (q (w 0x18fc31e88930bea 0xc32656c5550c6e 0x144a657c67311fa 0x12b425184c7176e) (w 0x32bc36786230d86 0x32b411886b70db2 0x1c943dd87bf013e 0x5fc2aa82f50b1a))) (q (q (w 0x2fa43e34cad804e 0x30c3dc8cad02a2 0x22743a18c5f0f7a 0x1f2c3e488710f86) (w 0xeec2328c6897d3 0xbfc5f487c518d3 0x1f2c62f8cab0aae 0x21c43e1889d0e86)) (q (w 0x2fa661582490f02 0x1f1c5f585f30f01 0x157406283db0f96 0x21c43e1889d0e86) (w 0x1ef465687c88be7 0x1f2c6558c5f0aae 0x22743a180c30f72 0x9243c088710f86)))) (q (q (q (w 0x30a42f98be90272 0x22743a184d30f9e 0x30c3dc88710f86 0x2fa62f982490f02) (w 0x1194615c2ff17fd 0x1f1435986eb0f8e 0x1ace43887c317d2 0x1f2c62f82ff18d1)) (q (w 0x2fa43e283c90d66 0x1d0c2f982490f02 0x17ce43887c3113a 0x1d8c359c3db11f5) (w 0x1f0c44e87430136 0x32343a146eb90e2 0x2fa643887c3113a 0x327c64d8a430965))) (q (q (w 0x315c063899906da 0x105c17a8bb10bda 0x240c3e28a890812 0x1f1c0a88be90792) (w 0x1efc3e485510dd6 0x17cc3e887250f76 0x134c3e780c30f72 0x1d0c62f87bd004e)) (q (w 0x17b643887c3113a 0x1f2a2f9c28d1435 0x22743a185ed1852 0x30c3dc88710f86) (w 0x1f2a061c4d30f9e 0x1e041248891018a 0x7d450c40c38186 0x134e2268bdc818b))))) (q (q (q (q (w 0x17b622b844f1201 0x1a6a2e0c5c108f9 0x54c16246eb913e 0x26940c0472583f6) (w 0xe723ddc17f05c6 0x21c636487bd8d1e 0xd04481c4090cf5 0x15ea4ccc57b0af2)) (q (w 0x2a262048a438ad2 0x15a452986eb0af5 0x1284585830a8dd7 0x2b8c28389529617) (w 0x165c486848092a7 0x31c2e3871a921b 0x29925d8c1511312 0x1ec5e6849b0802))) (q (q (w 0xdfc192803700f2 0xb741cf4bdd87ca 0x30a636f857a97d3 0x315e20484170d41) (w 0x22b2634c24f0ac1 0x1b044d94c8d918e 0x327e25e82fe9937 0xf3c5fb8cab8ab2)) (q (w 0x159c26c857897ef 0x32be1e483a2995b 0x2f42658c3c90abd 0x18440c54cb3925a) (w 0x19c24246118b5e 0x2efc556406980d2 0x28cc0f04bbf8802 0x78615182cf059a)))) (q (q (q (w 0x14fa542c1651509 0x85c4f04cb586fe 0x2ace0b48ab293c3 0x32de22284f10b15) (w 0x16ba65cc17f0955 0x27e265dc187012a 0x4842dc4cbd8796 0x744243848100de)) (q (w 0x128c19e82ea997f 0x49c06c4cc1894e 0x2dc06d4cc381ba 0xa0c5554cc5848e) (w 0x16ac32e82ea998f 0x332e22783049993 0x15e2666c4050b11 0x61427482310a96))) (q (q (w 0x103c2108ca8999f 0x152c4ce85b30af2 0x32a611880950146 0x2982521c40f1485) (w 0x30c3e64cd189be 0xbee22a82fa8f9b 0x1202669c36b08f9 0x2e9a205c40b08a2)) (q (w 0xf6448a4ba78ace 0x26f641489bc922b 0x30ea092c1250bc9 0x179617a855308aa) (w 0x154c1d785490b25 0x1b2c38a86cf0d16 0x33563b683329877 0x23aa66bc5651475)))))) (q (q (q (q (q (w 0x26c3a74cd98836 0x1ec0d24cdb814a 0x1afc2514cdd8342 0x294408c80b299bf) (w 0x154c22d83ff076e 0xede47086990aca 0x36a670c8db15c5 0x25c42cb40398072)) (q (w 0x338e1e288f481b7 0x2232096c12d017d 0x54c15c8259039a 0x270625e89c08573) (w 0x339628388d70e01 0x1682673c89f12a1 0x3392674c36306c2 0x136c2514ce58aa2))) (q (q (w 0x33b6152887299d7 0x26aa677c2970599 0x139c3404cf18d32 0x136c64d8cea99e7) (w 0x1f840fc87ae99eb 0x1f6c0fc87a899ef 0x115428388ce99f3 0x1eaa467c38b0aaa)) (q (w 0x8da67dc7dd03f2 0x136c4744cfd855a 0x12f41f28c6899ff 0x159426d895298d3) (w 0xa2c287859492a7 0x236c4a94d018aa2 0x341614b82369a07 0xc2a683c4e31365)))) (q (q (q (w 0x4b411c4d0985ea 0x136c5ec8cea9a17 0x15e42a483b29a1b 0x1b24367889f0d16) (w 0x343e2aa84db0966 0x15242598c1d0765 0xacc11b4d118aaa 0x345609686d49a27)) (q (w 0x106c643cc87090d 0x304c1d24d17828a 0x3466360857e9827 0xe8c16e84050942) (w 0x227c52f4d1b874a 0x52c6434a5f8d1e 0x11342414c878836 0x104c68c8a209a3b))) (q (q (w 0xebc60e84ac9a33 0x168409b8470983b 0x241c2904d1f8b46 0x348617a8750920f) (w 0x348e3b882750f55 0x345a509ca130af9 0x145c2d04d1786d6 0xb341528ab29a4b)) (q (w 0x1a2c2a74d2785aa 0x168a694c3b30a9f 0x15942c94d2b855a 0x8ec09982369a5b) (w 0x26242a483ae9a5f 0xb944404d3188aa 0x2e9c4cc4d3385c2 0x34de1b684849a6b))))) (q (q (q (q (w 0x1d7469cc5510ea9 0xdb40a984869a77 0x339e67387129a7b 0x179269fc44d121d) (w 0x2ad41664d418a0e 0x350e59e8af8956b 0x2bfc197840117d9 0x35161e482ff17fe)) (q (w 0x24c2523c277148d 0x11142c4493184f2 0x16b26a4c2791a8f 0xe722d6c26d1a16) (w 0x30447f4bc5978a 0x16b614b85ac9a17 0x137c668892f132d 0x353632086b89a97))) (q (q (w 0x353e55a821f14ed 0x2fce22a845117e5 0x126c249807f14c9 0x136c6534a65870a) (w 0x354e25e855a9aa3 0x2d2a6aac8310665 0xdac1854b4b85ca 0x356600280a89aaf)) (q (w 0x1aea3dec7bd0cd9 0x6c06c4d5b917e 0x19cc1d9830d0156 0x129c35d86c30d32) (w 0x357617a838b05c6 0x3016162801b1809 0x11d2310c6210461 0xe726afc49b0802)))) (q (q (q (w 0xe3c5f84d61880a 0x54c2dc438d871a 0xe3e15e82c5050a 0xcca5f8c8290665) (w 0x2dec56b4d638f82 0x270612989c095af 0x2f725e4c5691791 0x13d44f04bdd896e)) (q (w 0x28ce15a8a3293c3 0x22ea37ac7210de9 0x91c37448bb84d6 0xdce0c783728dd3) (w 0x2f925d2c8231749 0x9d45e04be585b6 0x332616b8cc89783 0x34126a7c2411a9d))) (q (q (w 0xd645f94d658482 0x2b661ac8ad897e7 0x2a62578c55315e1 0xd6422e4a9986b2) (w 0x2c8600a8b2088bb 0x220a2f6c3590bd9 0xd6c64a488386aa 0x2f8613a8be0992b)) (q (w 0x34c2633c35918cd 0xb5c6994d318aa6 0x35762aa8d5c9a67 0x332a65fcb65197d) (w 0xd6c2824ccb8722 0xede1c883b68a0b 0xa4a379c2010de5 0x141c1ba42939666))))))) (q (q (q (q (q (q (w 0xbe419b85d70d06 0x11f403685b90cce 0x4741ad80150902 0xc144c481dd1356) (w 0x1a441ce870b0d6a 0x154c22a83af0e0e 0x23845eb86990716 0x104c2b2857b0e02)) (q (w 0x2fce16c8bf285f3 0x160a6b3c241135d 0x13d45c54d69885a 0x31ce4bf8c729ad7) (w 0x150419381e513e9 0x2c6c25384cd05ba 0x27d60bf85c3110e 0xe8c1a484011715))) (q (q (w 0x28441e83bb074a 0x156425b82ff0eb6 0x552639cc730176 0x12dc4a34a95952a) (w 0x8c463f8d349adb 0x240263fc639113e 0x35c62738d6f8812 0x15945d389b30af6)) (q (w 0x35d655d876e9ae7 0x3044428cdb0f86 0x1f0a6bbc17f0506 0x1dbc48082871576) (w 0x15ec273841b0812 0x21f43838ba70af2 0x7ac0f887a91aee 0x31fc3288bb31746)))) (q (q (q (w 0xa0c3f788130e5a 0x336c6ba4abb82fe 0x105c2bf4d758506 0x35d43d44d7789ce) (w 0x21f43298bb303e2 0x152c2b582310f86 0x2aee55d817f0182 0x193a6bac97f1071)) (q (w 0x2d2649c8ad1926 0x284a6bcc5dd0bd6 0x15436e4d7b85c6 0x53c01080c69afb) (w 0x36062838b009aff 0x2b626c1c29d04bd 0x26326c2c1ff03da 0x28c35b498d84de))) (q (q (w 0x8c40fd8b151b0f 0xf0a6c4c2c5057e 0x150c2bc43c3804a 0x16141a785869b17) (w 0xbb4220839e9b1b 0x12ae26d84aa9b1f 0x1f826c8c4f70665 0x1f543f48d939a82)) (q (w 0x212a6cac7df0fc6 0x365e424884519ea 0x36664c6804d0665 0xcca6cdc5651311) (w 0x21821a5c98d0696 0x71a6cec8631b36 0xd2e1378d990696 0x367e3c881fd109d))))) (q (q (q (q (w 0x1e4a641cc831709 0x36863ca879b12a6 0x1e643ca8cf50f35 0x1c4c4968cea9b47) (w 0x1fa26d2c56515c6 0x2e12641cda51906 0x136c4324a099412 0x5fc3ca4da590be)) (q (w 0x36a60bf87969b4f 0x33fa6d5c6f10381 0x228c15e4dad8a0e 0x702451c8630aca) (w 0x36be1378d991526 0x36c63cc899b1b55 0x71a4dbc9b718f9 0x35aa6d9c26f1b32))) (q (q (w 0x1d620e3c1c71b22 0x25c2d74db58142 0x275a6dccb9d1b6f 0xa0c12f4dbb8496) (w 0x2a6c46a88689b7b 0x128c35f86e510b6 0x794430826f02fe 0x36cc6c884cd1b62)) (q (w 0x2356137898d1b32 0x34126d8cd811635 0x23540e04db3848a 0x9bc0e3826f1b32) (w 0x2e120e3cd99131a 0xcca46ac56511ca 0x2afc6d048e5931a 0x320c3f1498d83ca)))) (q (q (q (w 0x326c58d4c838fc2 0x320c50488631937 0x2632504c5751b46 0x263613781c102fe) (w 0x8c4641c0a70d6d 0x19ec15e86510c72 0x20e445184d5081a 0x136c41187350fee)) (q (w 0x1fa44a987e29147 0x7140f288a30fc2 0x9bc4c68a09099a 0xcd40e3834b1b5e) (w 0x266c6d58a9b11ca 0x71219ac26f1b32 0x1d5a0e2cabf09ea 0x254e41c88a38142))) (q (q (w 0x266c0e28dbd0669 0x7161378d9911ca 0x219a19acd810945 0x2542472c8590a0e) (w 0xbf2450c2bd1142 0x17a17ec3e5079e 0x2ad24c6cd2f1582 0x87e135821f0532)) (q (w 0x282626f8b0119a1 0x20c255ac249046d 0x2c061b183610b42 0x33ec6c0cd410f45) (w 0x1eaa67dc2b703f2 0x141c67d8a091b02 0x36060fc8a0899f7 0x33ee2838cfb0f5a)))))) (q (q (q (q (q (w 0x1d324cac36b1329 0x10f424c4d998142 0x268458d4da182da 0x22244424dab82fe) (w 0x36fe0bf8b1b1b5f 0x6e26e0c2490341 0x20a26e1c1f102f2 0x6145384dc597d6)) (q (w 0x22126e4c22b1b8f 0x36bc2514dcb8c82 0x373e2668dc89b9b 0x24026e2cdc51049) (w 0xd449a4dd183ee 0x37166e2878a926b 0x15946b185a91061 0xd8419683630ad6))) (q (q (w 0x12e46e04d638662 0xa2415f4dd3842e 0x2f665ec8b1a9bab 0x35ac2668c9b1601) (w 0x35ee2098d7a9ad7 0x20941988b7b1ad5 0x9cc0794d6b9b8a 0xcc402e825f04ce)) (q (w 0xa5c4c987d880bb 0x276c3e6805d0506 0x2c6c36286590c82 0x37664968a209baf) (w 0x35ac3d38dd709f9 0x35ae6e284cd065a 0x124a547c173151d 0xd8c5654dc5886a)))) (q (q (q (w 0x1612565c83106c2 0x27344cc4dd784da 0x70e13481c29bb7 0x16226eec3c50775) (w 0xeea6efc43d04e6 0xed26f0c35f06c2 0x1b7c4754de38156 0x9c0a88a049bcb)) (q (w 0x37a66cc88149bcf 0x37ae4148c2107d2 0x200429e81e51bcd 0xd746b58537096e) (w 0x2094414817f06c6 0x115417a8c409bcf 0x2064620c2e30716 0x22746f6c3d7102a))) (q (q (w 0x37ac40e8de70e9a 0x208440085510aba 0x33a429b8831096e 0x20941ae83630f16) (w 0x14da6f3c8291ad6 0xd741b18de70972 0x379e4148d6b104a 0x15726b1cd6317b5)) (q (w 0x12e43c5889b1bda 0x20c42a884b71002 0x35ac29b882119d2 0x20a4412836306ba) (w 0x9e404d8cd499d3 0x1d342c28331065a 0x33a46b58de70fb2 0x12e43c58d63105a))))) (q (q (q (q (w 0x14f410d87a70a6e 0xd746b583631052 0xcc64128de70fb2 0x9c6178b0f1029) (w 0x14f410d87a702f6 0x206417a84b90f16 0x2084198881d143e 0x1f6429b84b71002)) (q (w 0xd8c1ae8d6b1bce 0x2a3a587c8251052 0x2c3c3a68a8f87d2 0x379c3ec8331103a) (w 0x155c6f043319052 0x144a587c8290662 0x34cc36c83af08b6 0x16cc263833b17ca))) (q (q (w 0x129c5a5830f0312 0x12cc25680931636 0x1a64449892d0ce6 0x67430d861d0c46) (w 0x20642aa82f502fe 0x20844008027161e 0x12e425b81e50f16 0xd741b185370a7a)) (q (w 0x20943f6872b06a6 0x1d3230dc8291ad6 0x20a4198861b0496 0x186e60185288663) (w 0x227c2c983f30af5 0x159437086e311c2 0x141c0fe8cfe8c47 0x209619888210db3)))) (q (q (q (w 0x2c3e1388b1d0b09 0x1f34412805d1059 0xaf202ec2830512 0x2c3a412c91115a6) (w 0xaf43e68651125a 0x154446a882d15de 0x7f428388250f4e 0x2c04410805d0662)) (q (w 0x17456587d880bb 0x2b2e6d987cc9223 0x30bc569c0a11029 0x1743ec8a8f0e9a) (w 0x2fbc1ef8ad2961f 0x2082569c05d0fb2 0x2b4c58ec8011a82 0x207440c89110662))) (q (q (w 0xfac5f74ad3961e 0x2b4c3a68b1d1807 0xcc440c8b0f103a 0x2446488805d0fb2) (w 0x1743ec89ed1b31 0xd844888bff102a 0x267c2bb405d86be 0x244617184db073a)) (q (w 0x267e1b58c49090d 0x16a61b083630b51 0x2a32569c5cd0055 0xf5c5524b0f880a) (w 0x2c761af8361154b 0x97a617cd411001 0x8ac5414ce984e6 0x7f46248c5a99ff)))))))) (q (q (q (q (q (q (q (w 0x25c4e64c4982a2 0x17602e88289ac7 0x24026b5c4e30af1 0xa5c12f4de18672) (w 0x37ae270857e9bcf 0x126c1f483db1bd1 0x20826f4c35d06c2 0x19f43894ded95c6)) (q (w 0x19f641885650662 0x20c42b283311bda 0x2ad441445a98b52 0x16a4141805d0f16) (w 0x20c433e8b4c8b53 0x19f62d487c10662 0x24042aa84051995 0x7bc28088190742))) (q (q (w 0x14ac5ea8bff07c6 0x35ec1b582e1102a 0xd741b08a4d1002 0x1fb4395835f06a6) (w 0x1ad434c805d0f16 0x8ac32c81110e16 0xb7438687010c86 0x26d438386bf0942)) (q (w 0x136c2bc87090d12 0xcc42d487c10ad6 0x37b60f78a1a9063 0x26d4418874d1766) (w 0x61c3f6872b06a6 0x44438486891a1a 0x190c115870d0cb2 0x15ac26d85790e02)))) (q (q (q (w 0xd4e19885a90f82 0x169c6f482831389 0xd841b18353103a 0x15e438686590cfa) (w 0x16a43e0856b09b6 0xeba1a9c8290662 0xd4c410436385ea 0x7e427188e886a7)) (q (w 0x17602e878a8b53 0x35ea33ec8e119c1 0xcc41e9880109b6 0xd845ff88150aca) (w 0xd7c1b083bb06be 0x1d3416e8a4c8e57 0xe2c2098bc3073a 0x3504400805d06ba))) (q (q (w 0x1ad434587130d1e 0x1cac40c8bd70e32 0x159419888210a0e 0x1fb626d84a08f17) (w 0x20541ef831d05ba 0x1c4c25e892d0f16 0x20646a08bd71002 0xd742b285070e56)) (q (w 0xcc4410805d06be 0x31bc44a8a208e57 0xcc4610881509b6 0x206463488011042) (w 0x2c04395881d143e 0x1741a987d9049e 0x1cae1c5891086a7 0x16ee049809f0b75))))) (q (q (q (q (w 0x8da1a9c3531051 0xdc45b8478b8482 0x24460a98c549063 0x2c524e2c2f51aad) (w 0x9c42c34a4d8c26 0x2f0e138858a96e3 0x205262ac2df0739 0xdac6a14c699442)) (q (w 0x287c40a881d05c6 0x141c1af836117fe 0x2c0402e824f1042 0x33866d987c10662) (w 0x1b24610892d18d1 0x20646a08c6f103a 0x2c8c25e880119c2 0x208458083310506))) (q (q (w 0x31a6266805d049e 0x13ea617cc2f1039 0x14641968c69148e 0x20b402e824f0662) (w 0x24b4668432d86a6 0x27443f881498d3 0x350440e8da10eda 0x1d3459184bd1002)) (q (w 0x2c04198835d06c2 0xd4c416805d1042 0x6dc5478c2e9a87 0x208458083311a86) (w 0x352c3d34a8f80ba 0xdac6708283148e 0x322450f8801103a 0x20841968a8f1032)))) (q (q (q (w 0x20b402e8331049e 0x1612196cb0106a6 0x1db45a687c104e6 0x174171809d167a) (w 0xcb43ec8353105a 0x2ffc40a8b010a0e 0xcc41b5835f06c2 0x1db6124805c865b)) (q (w 0x1db4644832d1001 0x2fe402e432d80ba 0x207419688208edb 0xb0a196c74d0eda) (w 0xcb440c461b8c36 0x14846ec86e2865b 0x141c266836b0e9b 0x287c40e476d8662))) (q (q (w 0x208464488010eda 0x2c0402e832d0492 0xd8440c8bff102a 0xcb640c8b1d06be) (w 0x17425e83eb1269 0x17412488ce86bf 0x1db61988b01065a 0x12f43b689571029)) (q (w 0x1741988d411002 0x176410832d1602 0x31dc171838b10e1 0x101421a82f5102a) (w 0xd7c24988011042 0xcc41ae836107d2 0x36641a9882d1602 0xcb6196805d103a)))))) (q (q (q (q (q (w 0xcb440a83db1b89 0xd741b0805d103a 0x1764148353105a 0xcb642c84b910ad) (w 0x2424198c0a1106d 0xd4e42c88430492 0xd764248caf1079 0x21943d98adb10bd)) (q (w 0x10b421f8cd486bf 0x10bc5c543618886 0x1db641e877b0882 0xdd4013809316d1) (w 0x175c24285e90d06 0x22b41468591162a 0x1ad43298b6716ca 0x8c431f887d0bea))) (q (q (w 0x7ac0a885530a8e 0x12121bac1fb03fa 0x1644341c4810672 0x21f435a8653115a) (w 0x5442a382310c7e 0x1de422188648b23 0x16441ba47a79076 0x16464d6826086eb)) (q (w 0x1f064218caf106d 0x1f662a185471505 0x20062a389770589 0x20563d48b7b0b09) (w 0x5fc0a883751001 0x20662a8885886eb 0x20761ba85511099 0x18862a386210339)))) (q (q (q (w 0xcc2410c0a11071 0x20b621a88298aa2 0x216a49acc7310c1 0x20762a8881d105a) (w 0x219442983cf1091 0x154c05087c0905b 0x207640e88190aa2 0x2a9a1aec0a106b9)) (q (w 0x2c3a4bbc87d080a 0x8c443e83a30e0e 0xf3c2a3817f151f 0x15444148843109a) (w 0x216440e83750aa6 0x1dc08643758aa2 0x20762148bf080ef 0x20ca580c5870872))) (q (q (w 0x12dc2b04b1d8142 0x24244214b3d87a6 0x154c2a887e1048a 0x8c21bac82906ea) (w 0xdd442c463b8c76 0x4fc44643758aa2 0x3262414cd7f018e 0x1e4c4048c2f8492)) (q (w 0x350e124890899c3 0x1e4a6bdc2490ab9 0x15442a9837506a6 0xdd621f8bf086a7) (w 0x9cc47b4d7f885a 0x368613887b29b33 0x36aa6aac4311aa9 0x37162a38585099a))))) (q (q (q (q (w 0x37660fe817f1001 0x9ec6f4c09b0ef9 0x37161a9879b1b8a 0x15e42bd8ba71ae1) (w 0x7ec32187070222 0x18dc43e865103d6 0x5fc4428c7f1002 0x1ff439d85430a8e)) (q (w 0x35c60a88353105e 0x21d20e2c05d0389 0x17402f487580ba 0xa6602e829880bf) (w 0x23024c8c05d1321 0x1744df48c180ba 0x2afe02e8abe937f 0xaba4b6c05d12d9))) (q (q (w 0x17453442af80ba 0x4a602e812894d3 0x1b6a53bc05d14ed 0x17419946db80ba) (w 0x22ee02e88ba8667 0x1ba2549c05d1525 0x17437846e980ba 0x285602e8a148de3)) (q (w 0x270a594c05d1651 0x17459549c380ba 0x2ace02e8ab29657 0x2f825e0c05d1781) (w 0x1746a74be180ba 0x24c602e89309a9f 0xd2a092c05d0249 0x1740e3434b80ba)))) (q (q (q (w 0x349e02e8d26838f 0x29aa6c8c05d1b21 0x1744c64a6b80ba 0x87e02e821e931b) (w 0x1f3202ec05d10d9 0xd4c42a81c51ae2 0x35c621b8cae90db 0x35c46f7c0a1107d)) (q (w 0x21b442e85551096 0x28ea436c3530fd2 0x21b46f44a3b8a86 0xd4c3cd8dc510d2) (w 0x13dc177486d848a 0x9244364d71873e 0x9145da87e890db 0x151c45c887d0ca6))) (q (q (w 0x37161a9886d0f6e 0x37146f8c2490f35 0x2bd443f4dc586a6 0x22e431e88871bde) (w 0x215443687b70a8e 0x217257ac3531b8a 0x2f426e2c84b0aaa 0x18f44348df3910e)) (q (w 0x9243cd88b915ea 0xd4c2a3886d0f6e 0x2bd66ec886090db 0x32ba6ecc1c50f99) (w 0x10142414df5880a 0x133428f85831bef 0xbdc0c584b08a3f 0x19742aa865b0c1e))))))) (q (q (q (q (q (q (w 0xdac00882eb0f26 0x148425084a306d2 0x169427f844d0a3e 0xa0c12487990b46) (w 0xb1415f81fd03de 0x1ad444386890ca6 0x18fc31e887d1126 0x5441cb886d0c6e)) (q (w 0x6140bf877e8963 0x183e13d88f68a3f 0x147c3078af50f31 0x8c404d82490d4a) (w 0x54428c85470962 0x2b1427b8b568963 0x7e4141887f0efe 0xb1415f8d9f03fa))) (q (q (w 0x110c5824df98a32 0xaf26fdc58310fe 0x183c3af4b35966a 0x2cd40fe81f90efe) (w 0x37e40a18dfb099a 0x33040ec8b82966b 0x74652813d182e 0x7f45d18b8502fe)) (q (w 0x1ce4415879915ea 0x221c3448653166a 0x21b431e887d0b86 0x12c62588519072e) (w 0x2bd628f860f0d49 0x1e6259ac55510b5 0x8c404d8af502fe 0x12c612485470962)))) (q (q (q (w 0x35a45c1c43f0665 0x15642968cc18b06 0x8c404d8af49bf3 0x37f66d384a295eb) (w 0x37fe3d585550f5d 0x37f4279851f0945 0x12042028583099a 0xafc14185a5089a)) (q (w 0x21f435a88870ca6 0x151c57a863f0c7a 0x37f60a884b110da 0x31cc59acb351091) (w 0x38041e48b349c03 0x1be443f4e0190c2 0x1e4237cc84f1b4e 0xd846ff849d03e2))) (q (q (w 0x50c6fd853309e6 0xafc15e83c10272 0xbfc2d182830466 0x194c37c8c5f1bf2) (w 0x156431e887d110e 0x14ce436854715ea 0x1be642085551099 0x37f429983c907b6)) (q (w 0xafa258c4b11c02 0x12c2299c15111de 0x15543c744b18492 0x8cc5224af58f26) (w 0x215c2aa8844948b 0x30462168c109bf7 0x37e41e082330b45 0x30a644f8c289bf3))))) (q (q (q (q (w 0x1aac68d4dfd8a86 0x380e3ec8af49c03 0x12c428c87d91c01 0x38141e48e029c0b) (w 0x32ba701c2490962 0x37ec4bbc23112ee 0x38162a185471b4e 0x381e40485551009)) (q (w 0x1c1c2538c2d0af5 0x8c431e887d110e 0x30b62a1854702fe 0x150c2a3817f12ed) (w 0x30b661684b092ef 0x1e440a88df50901 0x37f422684650d5e 0xbfc6168af50776))) (q (q (w 0x12c44368e0518be 0x15543ba4c2d9c06 0x9246164dfd8ee2 0x35be08e8d6e985b) (w 0x129c15f857b05ae 0x13545b380c716ca 0x221c329870709ce 0x7ec0f585f50d6a)) (q (w 0x18fc31e887d1116 0x5440bf82311002 0x2bd470386f9004e 0xf2425885430a8e) (w 0x92461683df07b6 0x30b612287828963 0x1f82701c2450fbd 0x914702c7dd0aaa)))) (q (q (q (w 0xe944438af69c13 0x151c0bf82310c7a 0x3822616c4b1185a 0x9242588c2d0792) (w 0x161459887a88963 0x36ac26684df1663 0x12c40508547107a 0x13340f88b30985b)) (q (w 0x5fc0138dab0c42 0x151c41e8d751006 0x2cc661680a10962 0x20d42aa8a6f1065) (w 0x194c15f4c2d906e 0x35d643e81511576 0x5fc17f8231185a 0x2842a38839096e))) (q (q (w 0x12c44368b310fb2 0x2843c6486d8ab2 0x21b6258886d1663 0x21b4616c0a10fb5) (w 0x20ca436c4b1048a 0x1882704c8370aaa 0x2eca705c17903e2 0x9ec3d44e0d83f2)) (q (w 0x9c04d8e0b0ede 0x2b3c26688030b0a 0x151c704883d1b56 0x36aa707c5570962) (w 0x2847074e118c06 0x35d441a4e0f90da 0x38240bf8bcf0462 0x383c05084b10a8e)))))) (q (q (q (q (q (w 0x12c4616886d0aae 0x9242588b31048a 0x21b62aa884a8963 0x35d664c8d451b89) (w 0xafc50d812118b5 0x1c3438586590d6a 0x362c0c3820103de 0x383e26d8d0d1916)) (q (w 0x150c39788170fe2 0x384e1b5855502a2 0x31a70ac1c50f3d 0x13344ee4e17823a) (w 0x10c45ab49dd8c7a 0x212c4848dee9c33 0x12c41a9885d0aaa 0x38760508e089c37))) (q (q (w 0x12c42ae83d307be 0x2d946b782be9c3f 0xb8459a857b174e 0x2d9c06384a705ae) (w 0x221c32987070c1e 0x7ac6ff85f50d6a 0x18fc31e887d03f6 0x37f411886211c16)) (q (w 0x381c013817f0136 0x150c2a383c915ea 0x387c0a884b10aba 0x2b5c20085a09adf) (w 0x14642c285870a5a 0x388e05088029c43 0x1ea43b7827b1c41 0x28404d8e0b107a)))) (q (q (q (w 0x130c7118b31004e 0xafc63f86509663 0x1cb455d817f1c43 0x2843c688130fde) (w 0x386c70f8d6f1662 0x544258855b0a86 0xd4c6ba8dee9663 0x35be2588b3108ee)) (q (w 0xafa6bac2830b49 0x1ad43298c5b1276 0x24ee0a8863f10fa 0x6146fe860f1bfd) (w 0x151c49d82310136 0x316c22b8a1a9c3f 0x7bc38586b5013e 0x1fd440f88430402))) (q (q (w 0x384c6458d8b0e66 0xdac70f8b3509b6 0x150c1e48e071bf6 0x12f444881510aba) (w 0x35bc258855b1662 0x161c2188b809b17 0x387e13d8e139b1a 0x389e3b78e258f52)) (q (w 0x284118809b030a 0x24ec4104e298a8e 0x362c7118d6f1c52 0x12c4448855b097a) (w 0x1cb4707493b9662 0x2cfc05088130fde 0x254c0a8854306d6 0x12f46c58e231276))))) (q (q (q (q (w 0x156c0608b311122 0x10f43b7493b8962 0x7143524b31906a 0x21741e7886c967f) (w 0x308437c486d90aa 0x28441a4d6f8792 0x362c1e78e1c9b17 0x12c42ae893b1ade)) (q (w 0x204425e879a9277 0x383e1a98dee9b17 0x250a595cbe11655 0x242461641e183c2) (w 0x38a649d84b11c0a 0x38ae1ef83c91c0d 0x38b6258855d1c3a 0x38ac71683d31c45))) (q (q (w 0x38b6258855d1c57 0xf2404d897b1bf9 0x38be71484b10aba 0xfbc1dcc2a30771) (w 0x30471683031c5e 0x386c23b84b10aba 0x137c6e34e1b9c52 0x5e45e08dfe9c53)) (q (w 0xa8c16681e50c42 0x22e46f9863c9c5b 0x37f471682751bfe 0x38ac2a380270136) (w 0x24ec70284b10aba 0xd4c6e28e1b166a 0x136c5bb8bd49be7 0x2bd44488dfb06d6)))) (q (q (q (w 0x381459a8dc51be6 0x38ac49d83530a86 0x2dde258855d1c36 0x242470783b91859) (w 0x24ec258855d16ee 0x2ddc6b78e1c96ef 0x1f7a6b7c4b10aba 0x21b46b78a1f0772)) (q (w 0x12c42ae893b16ee 0x150c2fb44b186a6 0x24ee28a805e90db 0x29a42d285a308de) (w 0x35be124856296ef 0x37ce1a984b110cd 0x211c6fdc55510b1 0x2fc2707c4b11c0b))) (q (q (w 0x35fc1d14e1b885a 0x384270ec3c70962 0x12c42a3809b0f4e 0x12c43cb8575072e) (w 0x4441a587cc9c57 0x105c20487791202 0x1ecc2bd8a3b174e 0x7c40f586430e0e)) (q (w 0x194431b887d03f6 0x5fc63f82311002 0x1fe441385430a8e 0x21940a884b10e6e) (w 0x38ac25887e510a2 0x38b605580c69c57 0x38ae2588e2b0f2d 0x12c4717c0a11075)))))))))) (q (q (q (q (w 0x8c2715ce2b1c63 0x38bc2a3887f13ba 0x12c43cb8e2b02fe 0x37762328ddc93bb) (w 0xbfc2aa8e33908e 0x2fc271ac83b10b2 0x124c71bc433084e 0x21642aa884708ca)) (q (w 0x38d441d83d906fe 0x38ac3ec885f1be6 0x12c44ee88650f2e 0x363470d49dd8142) (w 0xd2c3d94e1b8b0e 0x12c43ec88648697 0x38ae04d87788fb3 0x1ecc02583510882))) (q (q (w 0x2fc426684e905da 0x16941c18dab08d6 0x217c432854716ee 0xa8c41d8e1d0fb2) (w 0x27741a984b110ce 0x2ac151823e8097 0x170c0cc81cf1052 0x188431f863d0bea)) (q (w 0x1fe441385470462 0xd4c25888670e6e 0x9c0bf809f0126 0x2774707804b101a) (w 0x12e05084b110a2 0x37ea1a8cc971bb5 0x2e6c42346218962 0x27746f984b10c42)))) (q (q (w 0x12e25887970096 0x5da310c3c71b1d 0x41c085812700ea 0x1ecc26689e28217) (w 0x28fc307858305ba 0x219404d87790f4e 0x5de25883970a8e 0x15d41e38da51a35)) (q (w 0x27f23ecc4b11c1e 0x2f52381c5430e06 0x105c2048da5144a 0x1f64406836b0e06) (w 0x150c42f809f0126 0x54439b87f9104e 0x1f9442881770aea 0x381c4b110b2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(14,1333091880732401669),(20,9740061028098951421956),(21,9740205143287027277828),(22,9740205152083120300036),(28,534850550051423522048869318800),(31,90673421170501635002310673),(37,11275264025),(42,14942214005766452543494),(46,16980353181),(47,11678236816),(52,1585320401456734217),(56,128451320029296518781566984),(59,8117414166479666126993),(84,25389877308238927243558916),(89,1252017190694215698),(90,1252047977422446610),(97,16711630906),(98,37783101313557162728202281),(100,6789194545579070529687),(109,115459204850625982581620830),(133,554663635604325655115828756631),(136,96725650673923516201844767),(145,130869688240410236721250326),(146,97318457319579),(148,12819243169),(150,117658147291287),(187,117106310832153),(192,2535603287145631859248677446295558),(197,161631296618535),(198,89471357796391453502808072),(205,2576059158259565047271822003847172),(212,8892375579808234807432),(214,27404360062709763976092039114932252269254893764612),(216,742854090684827965437199548428),(219,136902687924377),(225,1062955627482316973),(226,12550774941),(227,102815948316796),(240,140200686092472),(249,10920801280799883427865),(257,1582186420220897410657437207363590),(271,869297544769118365),(276,8855234388183685071007),(286,104465953972377),(329,4259943249667425820696730748161613571557761030),(332,106115691405456),(343,140200551866512),(348,234973840262091569683185329389895085646608710825459716),(373,11953868503918762827780),(379,179226167279687),(380,572025878663061589),(381,12027849149292907061319),(382,136904298930375),(383,1638599),(384,1753287),(386,58492968690803916469930165103328043077),(396,999917328266346633),(405,14942340130748496445506),(406,128104446951526),(408,14227914777),(409,1786060),(410,4685981960860659482660),(421,1117009818126884908),(424,517249969381994379188554927935670475440134),(425,8523800601),(430,9298280530411430527001),(431,9150575955840374538284),(432,139103053717532),(433,103367511472574634396368969),(441,8117522257817988202537),(442,1139547059999424725),(443,12396716473473078755344),(451,1008921229187940496),(452,1080978823225868432),(454,32702415033070411504780415825524840391599739420676),(455,8032626513990533241755717719015430),(458,14647120165776485146642),(468,1139547610023633092),(475,68627034106740649407997228771019259922),(476,1148537216421077176),(481,12101501001654193168401),(486,9408924968811891450057),(511,124826092304153396034289690),(517,12987079838376621506589),(529,2150173130585465956269840052797468),(548,1135030266232471708),(549,13577312604388260913200),(558,8032096675049588280127517135863814),(568,1008928926708973726),(569,1144037465621479582),(570,1144036915530088606),(597,1603350194404491300),(600,16711082009),(617,13209017239559117463622),(626,14093884494344469569567),(642,18777597010780121137229795922674761732),(648,13503521126143666995246),(649,13503584177088541573166),(651,16108085422),(655,11544100901),(664,1148550411768570033),(665,3579091732649453535257),(679,1544801750316892210),(689,1121528812863422633),(712,9371954918369281933499),(716,1720444884026638398),(717,1477220814650114065),(724,4686036006805436899373),(725,1751936540138848260),(726,9335016377732713349272),(727,1769950938648330244),(728,235228555847176653668970708996),(729,1787965337157812228),(730,1805979735667294212),(731,14794766178158820032578),(732,14610172612439680614406),(733,224854557270022),(734,15089787958356128956422),(735,27985281060),(736,292183169190877664491053121606),(737,3481897),(738,3514653),(739,3547417),(742,3252489),(743,3350793),(744,1582216129874555527191914881269764),(746,3350797),(747,14351918195407746891782),(748,14462598659850004201478),(749,126940679326662691903455254),(750,14794640053176776130566),(751,14757800630218742456338),(752,487303957775041805233237442038999193616390),(753,15052948535398095282194),(754,4685968447312595968073),(756,3252503),(758,2150175607069896720337866078683142),(760,3449113),(761,21103076624462356867376871593555836932),(762,3514649),(763,208915598884977),(764,3186971),(765,3219739),(766,222854899180140601465261670406),(768,28683330126454147512456834814838538996538088325138),(769,16980344941),(770,3547421),(771,1878068122742308914),(772,1896082521251790898),(775,139102516519069),(776,19948973304261589440970756),(777,3252519),(778,3285287),(780,3350823),(781,34156213048133198765490208),(783,3449129),(784,968391031631978653),(785,13614269152277721628763),(786,3547433),(787,3219755),(790,3481901),(791,3547437),(794,3350833),(796,3416373),(797,572025878327214116),(800,3547445),(801,3383611),(802,3137851),(804,3547451),(806,2535571103424878000931331295461380),(812,3547457),(813,3187015),(815,3219781),(816,3252549),(817,3187055),(819,3252551),(823,3449161),(824,3481929),(825,3514697),(827,2292174757820739162940198795452420),(828,277332120402588647808542720046),(829,14610298737421724516418),(830,15237839337042702377063),(831,1945622117152866354),(832,15053020595190753755202),(833,1585320401457225760),(835,3481959),(836,3481969),(837,3514711),(839,3416405),(840,3449173),(842,187475122028636),(844,3383639),(846,1544788004811014176),(848,14499618272979467206722),(850,92369446019100),(852,8892393607402762928297),(853,1080956277935153192),(857,136904298897565),(858,3514721),(859,1787965339372404740),(862,1950094376940470304),(863,3449189),(864,3121509),(867,1860051524672872518),(869,3449191),(870,120409476784285),(873,13466600604851732316226),(874,17114292378),(876,4686036006804967137321),(877,869297544030847129),(879,14497259613),(883,828757450534559880),(884,102815948415129),(885,37783285731458304661184582),(887,4612235522459287830578),(888,97318390276254),(889,517249969199395741771411336494911381028870),(890,50776581704429685593735172),(891,1333091881000968200),(892,123159664582752),(893,13577312604387119996973),(894,195720653414441),(895,13577312604387119833129),(897,8855446078807990001689),(898,195720317870121),(903,3137845),(904,12961311744027297408760744597151334404),(914,1441205211434917905),(917,37783433377468488107073609),(934,4169459615996702228553),(950,1135028610454421532),(965,12953567401),(979,1117014211944939548),(989,309514329408768536920430288902),(990,1481734860644696132),(992,1121517260340117588),(998,1523770),(1014,195721459277892),(1024,535964093006512160),(1034,76472601825907915277107244),(1036,16644038775),(1038,1139547060267884748),(1040,131955623329817),(1042,38387453349228756259414057),(1046,1135026411431264342),(1048,12987016787981905403921),(1077,1441214007528112173),(1078,208915598860401),(1079,1531274456545771593),(1080,1616842849465811012),(1081,140203907334319),(1082,123706736386205),(1083,8707705472689861009553),(1084,11252865191024542220294),(1085,208915598770235),(1086,3449141),(1087,139104060448981),(1088,262470492037476332790507159556),(1089,2292174757820739162940200003551238),(1090,20670013476),(1091,3481957),(1092,2924853),(1093,20737523748),(1094,193138595101778536932424335364),(1095,2629929),(1096,136905372401833),(1097,3383655),(1098,2941285),(1099,828759099802067089),(1100,8892344075504718184593),(1101,136903493353625),(1102,16711852185),(1103,3416445),(1104,4686035980413936468013),(1105,131951596798037),(1106,2924865),(1107,209461327675424),(1108,3514709),(1109,3121461),(1110,1441205211435089945),(1111,9187455939787927240776),(1112,20669939753),(1113,20670013481),(1114,20669939757),(1115,596747853952022052270171693201),(1116,169328146489385),(1117,869297544097931408),(1118,193140408490553001469529890820),(1119,1860053724232826930),(1120,123706736386201),(1121,1711436586065502237),(1122,17114579137),(1123,3137857),(1124,16980082797),(1125,3449175),(1126,3137879),(1127,55615273684231053514563669),(1128,11806425149668885504025),(1129,12987079838376689066016),(1130,314474553264290115616936280105),(1131,1860051524672872486),(1132,12348547095),(1133,1507391),(1134,3137895),(1135,1507351),(1136,3383679),(1137,12986944728738130567197),(1138,139654620651631),(1139,314473646569925404647941193808),(1140,4686036006805437251632),(1141,4612235510914550038560),(1142,1121523864859771033),(1143,1445708813008764960),(1144,1445708813008863264),(1145,4612172457769041264672),(1146,139103322177749),(1147,139102516641949),(1148,139104932864213),(1149,123709555384477),(1150,14497259589),(1151,14362804376),(1152,2150158270771006118235229424582662),(1153,980486293957030778804621639746),(1154,136903493353624),(1155,35667481138247558564020294),(1156,136903627808952),(1157,122610177507483),(1158,314473646569853338256736239648),(1159,314473646569911886701293961296),(1160,1441214009675620369),(1161,119310501748822),(1162,8892344074404737130656),(1163,954858789118541908),(1164,101716168220736),(1165,119310501748820),(1166,72846340934460285912662152),(1167,1121523864054464665),(1168,2629941),(1169,2318615),(1170,8560262144282467025032),(1171,139104395690157),(1172,1121515067961442473),(1173,1121506820483260569),(1174,3416421),(1175,3023205),(1176,1139547607875788957),(1177,37783433354926297895436300),(1178,9298280528218514489456),(1179,118210788769887),(1180,106114617516182),(1181,1148550412170936464),(1182,1607835650211070020),(1183,102816686530710),(1184,20737196068),(1185,17114710209),(1186,11342651542),(1187,1121523864859910328),(1188,1607853794636169308),(1189,1873550777608962080),(1190,140200686059670),(1191,208915598639163),(1192,208915733127213),(1193,131955623657584),(1194,136904768684201),(1195,1121523864859910313),(1196,16980222149),(1197,16980279493),(1198,9335137996364538290345),(1199,1657386792661680173),(1200,16979435613),(1201,139102986444973),(1202,139104395731117),(1203,140200283406486),(1204,106115422945430),(1205,12987070831176964505632),(1206,140200686117008),(1207,210565000568945),(1208,12349259839),(1209,9335137992515777699993),(1210,139102718173341),(1211,9187446939733619302441),(1212,139102986444957),(1213,139102516682909),(1214,563012079049842696),(1215,136905372664009),(1216,102816686661782),(1217,140200350539951),(1218,139102986395805),(1219,99136086609449551411879961),(1220,14093884496543493054526),(1221,140202833797310),(1222,12550865040),(1223,12617998511),(1224,102815948316816),(1225,1441187619047579689),(1226,13171484234766650777648),(1227,13577375657532561612880),(1228,980563363679120083354257047618),(1229,103366643671197),(1230,208915598639155),(1231,34155733486834876093431840),(1232,23958274084),(1233,4563812388),(1234,8254947364),(1235,1720444882952634419),(1236,11585127269531094761514),(1237,12618104422856248696854),(1238,139653010940059),(1239,17114341560),(1240,169882936098924),(1241,208915733127276),(1242,13577312604388260847633),(1243,19948382936384840604368900),(1244,115457101755155197662519358),(1245,14352044320389790793794),(1246,1139547061341757658),(1247,132504104607902),(1248,1121506819946389657),(1249,132503030800542),(1250,99136086636484344456749124),(1251,8302025743848535761049),(1252,1013430327178879174),(1253,122607426191521),(1254,14647012054643261980678),(1255,311984466277949301900057903110),(1256,139102919499972),(1257,37783433354953237272592409),(1258,209461327675440),(1259,14429913241),(1260,1819512526661320747),(1261,169328750469161),(1263,2398355970353002627080),(1264,8892253984817319059613),(1266,118210252054681),(1267,136904298659993),(1268,16711950489),(1269,136903627571353),(1270,136903627645081),(1271,118210252177561),(1272,16711663769),(1273,262463237301822896465588043780),(1274,128457260709651752582455337),(1275,1603340846676647972),(1276,118761685827737),(1277,1441187619047448601),(1278,12987016787981905764384),(1279,279803768023152512159233417241),(1280,1337604827618082848),(1281,19647332181198188591710216),(1282,2398292924906760044552),(1283,16711753881),(1284,62129789337645),(1285,122610177753243),(1286,136903493230745),(1287,136903493427353),(1288,13208400242012121129033),(1289,563017030879117380),(1290,106114751766686),(1291,13208400238162756575270),(1292,4612194984565083340848),(1293,193138595101778540780715032580),(1294,76775977073509290317160557),(1295,136904298913976),(1296,195720318197833),(1297,1121528813467541688),(1299,25569361956),(1300,563009333223645220),(1301,101166882299913),(1302,1228863),(1303,187475122143324),(1304,1013427027637207197),(1305,140200081891487),(1306,139102986403949),(1307,136905372737737),(1308,162730942472200),(1309,1711436585864273949),(1310,1711436584387567645),(1312,2941225),(1313,208915598630941),(1314,9187491980683735720121),(1315,9334921800491069710505),(1316,139104395952333),(1317,14093884494345342271579),(1318,89162965020890133151481862),(1319,8117414164280441512081),(1320,14093884498194169839678),(1321,12618104424505784590406),(1322,1085478023464296593),(1323,118761685434463),(1324,17114579131),(1325,140200685936793),(1326,12618104419007823659030),(1327,1878069770264944708),(1328,23891640365),(1329,1148524020201029792),(1330,72846340934463585588543633),(1331,8302034751047320469649),(1332,17114325136),(1333,106114751733918),(1334,85772108210200),(1335,1148541614534877382),(1336,7248166948),(1337,68726725247012),(1338,8560262142083442729029),(1339,12953575568),(1340,8560284664479895593158),(1341,995415928669397190),(1342,9298154425228448768153),(1343,139102919524565),(1344,208915598639149),(1345,563017031214317609),(1346,7121289985950198505625),(1347,1085498365838729361),(1348,208915598680155),(1349,2150158272584468679683760567369732),(1350,208915733127260),(1351,7969952776390533595172),(1352,1657456062095818800),(1353,869297544299389085),(1354,1947304454500553425822304321011718),(1355,13135613054937746448420),(1356,2576128491667288936085706539925510),(1357,17114300603),(1358,140200283316381),(1359,1085498366912733360),(1360,92369177583640),(1361,106115624067225),(1362,1121518367435964569),(1363,230905831440476),(1364,103365905588333),(1365,12752068761),(1366,140202565394622),(1367,106115624018070),(1368,118210252177567),(1369,106114550341789),(1370,16711663785),(1371,12953567385),(1372,986392784616775837),(1373,524924359167910882125646471193),(1374,132043682994970715371696767758147099279366),(1375,132503030833310),(1376,12550865071),(1377,1391679362986295346),(1378,140202833830078),(1379,15975429841075831193626),(1380,869298094726316192),(1381,16711688250),(1382,13208440778807485194278),(1383,136904768676041),(1384,13134590733973237112868),(1385,14647039066893768007684),(1386,2695465),(1387,1139541012483276844),(1388,2576128492272046993798200480104454),(1389,1139543211641372845),(1390,1139543211641413805),(1391,3137865),(1392,195718774595620),(1393,14093884496544566927422),(1394,115458024155419724357287960),(1395,124827199257433100461260824),(1396,1860053724232704050),(1397,1013430873175613521),(1398,38387896287281848531796016),(1399,4685981958109330366512),(1400,38387896273766103323918406),(1401,136353804181623),(1402,117659019436072),(1403,23892369444),(1404,14093884491596093177915),(1405,14093884482798926413883),(1406,13577312605487772540976),(1407,9371954915622247915718),(1408,139104865755324),(1409,2810137),(1410,1008892082800304153),(1411,16712007849),(1412,14093884482798926438459),(1413,486432745120645188),(1414,328801260268716040),(1415,208922041376893),(1416,27984953380),(1417,19931889700),(1418,119688341966159519812812806),(1419,139102986281117),(1420,1391638675888308232),(1421,23891640361),(1422,117661971955737),(1423,101166412267569),(1424,215425143324316050159313223684),(1425,16712007873),(1426,1121523862107324460),(1427,233653804572713),(1428,1139516820946264224),(1429,9187347846801881669789),(1430,169880251342884),(1431,116558702215193),(1432,9335047913369357680668),(1433,1720444884832141391),(1434,138552827412599),(1435,1657394489444884528),(1436,195720653922340),(1437,14093884496544566927454),(1438,1121528812796453048),(1439,842268249348677660),(1440,138552693424252),(1441,136905372541121),(1442,195718774595625),(1443,4685909891719199416352),(1444,138548666662997),(1445,23891353605),(1446,14093884491596093202491),(1447,973128469445624129426561712164),(1448,14610330273065281896514),(1449,1724945735411712050),(1450,1724943535851757638),(1451,119860459012136),(1452,14093884494345543311407),(1453,14093884496544901898271),(1454,1441187618846269481),(1455,1441187618846138393),(1456,15237560108915654041650),(1457,12987016787982040080461),(1458,193520556695584),(1459,153933775577095),(1460,693330445517260283031622664200),(1461,11806488200064876781609),(1462,1441205211435089949),(1463,115458024155414773132386328),(1464,139102986395821),(1465,262470492037476332792721752068),(1466,17114710079),(1467,140203907539088),(1468,131956026736752),(1469,1139541012483776624),(1470,1387201054407876632),(1471,9334903776744562720792),(1472,119860996178004),(1473,139103053758677),(1474,1441214007528112169),(1475,11806488226453558616105),(1476,8377192305824708099104134078054462),(1477,138553096503420),(1478,1342133714939117611),(1479,980472087565787576298069237766),(1480,1441187619047464985),(1481,15237542077474378661910),(1482,1193490186344906756),(1483,13208400243661657137222),(1484,6346436628220253446184),(1486,186923151433795),(1487,14020088513050473832525),(1488,94905178124557991190716439),(1489,1441187617638129681),(1490,594245072691046850945888796688),(1491,25502392427),(1492,23576488659885075778895878),(1493,144294678971646624732516993322805027389446),(1494,195718774333445),(1495,1441221704109383721),(1496,2576168106353008928520021565685768),(1497,1441205211434975257),(1498,11806353092075116109849),(1499,1333126515751460900),(1500,14094316844858378993726),(1501,309521886043776919736875819033),(1502,1715922041267961924),(1503,1148549861207662785),(1504,1148554807130562717),(1505,1139540462862295213),(1506,27808430166968156451012616),(1507,8265010643660253265948),(1508,68725584339012),(1509,28683330126454147512456834814838538996538088325143),(1510,9187564039927376715936),(1511,136904768757975),(1512,195721458720809),(1513,169882935853115),(1514,4612235519711716933712),(1515,14093884496544365551703),(1516,68727664902185),(1517,68727664386089),(1518,75264524615074624495222936),(1519,7121271971551957483677),(1520,869295894763413661),(1521,31240913386208943694517320504715989772413727457284),(1522,32039744327098153717252100),(1523,195720250761257),(1524,120960776314949),(1525,16712081577),(1526,990910679573168328),(1527,16711876801),(1528,16644784332),(1529,38387305919409498479984711),(1530,1582191371074175688496132072275974),(1531,1148554809278390441),(1532,136904298913961),(1533,136905372664007),(1534,215510050996295),(1535,1121518367436087494),(1536,176480005865580),(1537,136902688120985),(1538,96722035391356624940957705),(1539,1441205211435089951),(1540,1715938536156971058),(1541,117111478845593),(1542,136903560339608),(1543,210560839303216),(1544,1139531116745236680),(1545,14497259720),(1546,136905372541081),(1547,89464679944441726964629529),(1548,2892105),(1549,139103322153148),(1550,35667370426250221259997254),(1551,2576170576490284032236265043787782),(1552,136904298897592),(1553,4259615215139179625607818890244983145778774022),(1554,1607849945540124742),(1555,136905372655817),(1556,1878119806164508794),(1557,1121518367436087496),(1558,116561117970457),(1559,136903493492905),(1560,16711753897),(1561,23891312681),(1562,486439342995816516),(1563,7969822190145161461783),(1564,136903493492929),(1565,13245334262555582586950),(1566,131957033074761),(1567,103669742927466745676988457),(1568,314472437090631397567514615849),(1569,9187559540725326028968),(1570,14647043595235762790406),(1571,11806353092076257017881),(1572,34155733495842075348115481),(1573,1589806406750830624),(1574,77077802087504844316606496),(1575,35667481138244808241365040),(1576,35667370426242523738980420),(1577,12618104422856248696902),(1578,12544200348022960922697),(1579,118781573940590636859768898),(1580,16711884999),(1581,12987016787982039982112),(1582,1139534415280120008),(1583,136905372639433),(1584,13245293721362373328918),(1585,23892369516),(1586,208915733127281),(1587,240189082819596848264240037894),(1588,27985322029),(1589,980545229865414659283519406086),(1590,11806425167262682259481),(1591,13208440776058034905161),(1592,118761685844121),(1593,9298280541962477691004),(1594,13208440778807485194310),(1595,1612358493171146822),(1596,1787945546351304722),(1597,583981373029461656867476285911297927299145),(1598,152834129723415),(1599,8458074326608384429768275283615750),(1600,195721459277865),(1601,1787975785739870214),(1602,14648101939496913936390),(1603,4612172460518827106333),(1604,1121514518205628585),(1605,563017031214563376),(1606,1724931987959431193),(1607,111225861386506744732852297),(1608,29058547748),(1609,314474553264218049226805329945),(1610,2576145827663652890332513010057222),(1611,208915598811243),(1612,1121513418694000809),(1613,69827377856553),(1614,14765695045),(1615,136904835653801),(1616,21103644591356310488466182758950109190),(1617,1769950940862922756),(1618,162730942472230),(1619,68726725050409),(1620,940927521757036670854409461766),(1621,136903694803113),(1622,208915598762029),(1623,136903963369685),(1624,1121523864994226360),(1625,229256563367977),(1626,8892402627797768020144),(1627,1139543210634739869),(1628,195720318058537),(1629,1769950939923587078),(1630,118211795796121),(1631,980554900165229981190756499462),(1632,16980476117),(1633,972878685253345416),(1634,7969754636151153696904),(1635,11342651455),(1636,25390246441303524050518020),(1637,7140254967139149950700523096711237),(1638,139104060145757),(1639,208927879831597),(1640,23891681325),(1641,12987016787982040137801),(1642,119860458913820),(1643,1711437685778554909),(1644,4612235510914549547037),(1645,14228324381),(1646,127555698237585),(1647,28253716516),(1648,1121513412049305640),(1649,139103322169557),(1650,1715941284600668198),(1651,210565000568877),(1652,139100973129885),(1653,195721459277860),(1654,140203907358895),(1655,869298094726381744),(1656,15237542081323005026326),(1657,123315045777661242748026946),(1658,69827377897508),(1659,864785694039261233),(1660,7822284272946888998961),(1661,554661822510672064261955313729),(1662,17114292408),(1663,563017031214391337),(1664,14093884496543895527471),(1665,6788973845004851929136),(1666,12953542840),(1667,1711437685778685997),(1668,12101528030949210136644),(1669,14362804249),(1670,68727664943140),(1671,37783101291036415141134358),(1672,4538362960727622598678),(1673,17114267823),(1674,1148535565274251415),(1675,37783101313559911037378585),(1676,563009333559468105),(1678,12987512183940916576288),(1679,1148548761897353430),(1680,7895891067320796766232),(1681,7896075762185391144988),(1682,140203840487598),(1683,9408708775686396313757),(1684,36876591321705837538721814),(1685,17114710203),(1686,14093884498194169970782),(1687,1507487),(1688,115465033918153988346789950),(1689,32039854985041848588976134),(1690,119697676230361337695944770),(1691,12986944728737324990481),(1692,83571407511576),(1693,139648178249752),(1694,12986944727637813633041),(1695,552159645417589406302116479056),(1696,4685981958111478079561),(1697,136903627808937),(1698,9372067508911399936200),(1699,1139540461855670429),(1700,1139540461855711389),(1701,572019281995890733),(1702,2892085),(1703,106115489931421),(1704,68727060594729),(1705,136902688047273),(1706,9372085521659903320190),(1707,12101573072442572193860),(1708,25389877308238927243583494),(1709,1607852145100079154),(1710,534845713204154156849660764196),(1711,628941550188760278300670296222),(1712,1531345375045763140),(1713,14647097636780345958406),(1714,12953542825),(1715,17114341545),(1716,139104060399829),(1717,1711436586065731629),(1718,1121528812662235320),(1719,136905372663977),(1720,76473302838226913200767149),(1721,63140905975317496875534738511374712838),(1722,17114579007),(1723,208915598680141),(1724,212949262507803467967247810566),(1725,16711876777),(1726,13540261456164526620678),(1727,139104865722581),(1728,62129789476909),(1729,140200686092475),(1730,21103786607843360405955800021114101766),(1731,1787965339372593158),(1732,435612607512698110753791242287010984206342),(1733,9372067513853228417064),(1734,16980222140),(1736,139104127500461),(1737,58033125323457012657889344),(1738,76775644991600613758001216),(1739,9372081028506306920484),(1740,139102516633757),(1741,14093884498192760496190),(1742,945862966101815997614869110846),(1743,8855446054062535483441),(1744,1139547057851686956),(1745,9372081028503219535908),(1746,138555110064237),(1747,131952670539813),(1748,16644374565),(1749,7248166953),(1750,572025879736934448),(1751,23958347812),(1752,4685981960860659482665),(1753,16711688379),(1754,16644243541),(1755,1769961387230019588),(1756,14500672116392252719108),(1757,16711868569),(1758,12617998399),(1759,7248240681),(1760,136904768356521),(1761,11068532868722635128873),(1762,139652339056759),(1763,7248166957),(1764,7248240685),(1765,29058621476),(1766,7248240676),(1767,15905284141),(1768,144294678971646624732516993322805295824902),(1769,136905372311721),(1770,1441221704109482016),(1771,139104060186811),(1772,11611119674),(1774,1148541614467752134),(1775,1139540463197839517),(1776,17614157431096965618529854730591666182),(1777,12618253054838561235014),(1778,65289853135182405844058144),(1779,12953551035),(1780,139648446742553),(1781,1711436585461579853),(1782,18776927631838753573214317580159860740),(1783,139652204838937),(1784,1144051206965936168),(1785,17046626329),(1786,136903627808861),(1787,12987503176741796053024),(1788,5172640921855578935075573471953081),(1790,117658214129692),(1791,117659287871532),(1792,8855410050009360474152),(1793,1121519464933490752),(1794,16644751479),(1795,117661166919752),(1796,117661972226132),(1797,535964092805226504),(1798,11806425167262682292249),(1799,14362271769),(1800,139102985273385),(1801,1139527266575032404),(1802,864793943328948268),(1803,10330460425648139870216),(1804,9335047908976143605800),(1805,139104865657020),(1807,1139527265568399444),(1808,170161456154991821848764016833254897426438),(1809,116561654906905),(1810,1139527264494059564),(1811,1139527259594784796),(1812,7583711277),(1813,16644276249),(1814,1261090910939324424),(1815,16644735001),(1816,14228054041),(1817,9408956494008813142102),(1818,9408956494007940079700),(1819,136354543149269)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296182,get4 s2296182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18841d1842f17e1 0x383c04d8779078e 0x8c5b443c78962 0x18d4027c205009e) (w 0x2e9c27485e90d02 0x7441a084091a6a 0x2ecc15f85790af6 0x21f42fa86530e0e)) (q (w 0x12c0c785430c7e 0xeac406809302a2 0x209c3fc88511c1e 0x74402746358962) (w 0x19642e38bb3057e 0x18cc2f58d350e1a 0x22d400085b50b66 0x203404f80930c6a))) (q (q (w 0xeac3818519078e 0x21440a881771c1e 0x209c3fc87370fca 0x63c25885430a8e) (w 0xab411f40018096 0x5de204864c809f 0x46f98d670095 0x10c42228bf08003)) (q (w 0x16d613c8d4e878f 0x38ba000c0011c61 0x12c40008e0519c6 0xb7451887788c67) (w 0x1c1c35f84a10136 0x442f8da510da 0x32d231ac4b110ca 0x2f431a89c30976)))) (q (q (q (w 0xe5c1e28e35077e 0x219c70284650096 0x18cc258800106a6 0x124a381c4b11c5e) (w 0xdfc02f8a65084e 0x18d405e85150976 0xe5c1e28e35077e 0x219c70284650096)) (q (w 0x18cc258800106a6 0x62588e2f0e06 0x34ea025c4f71a8d 0x210a05ec0010496) (w 0xd4e6e285510aa6 0x1d0a258ca4f1321 0x34ea319c741038a 0xf5c1a946358002))) (q (q (w 0x2f605e855d0c6a 0x1eca31ac9eb06a5 0x9cc13d87cd16d6 0x1f6651682bc8e07) (w 0x2f605e881910cd 0x206605d8cab0781 0x52c400482987d2 0x27762a2886e90db)) (q (w 0x3724f1c1fd15f9 0xc402f4a2582c6 0xae60a082b89463 0x268a51fc0311449) (w 0x2cb411849a38a8e 0xf2455087490e9e 0x2b3c2ad85590496 0x1d52527c0010a8e))))) (q (q (q (q (w 0x268a532c7510aaa 0x3824703817f05c6 0x2bd42ae889d07d6 0x2b3e0008a650496) (w 0x1d02553c413154d 0x7f426f886d16fe 0x37e42ae486d8002 0x1d24171874f0792)) (q (w 0x21b43ab84b705fe 0x36ac4d184cd0b0a 0x1cfc3a98aa1149e 0x2b3c00085471b76) (w 0x21f4553874e90db 0x1d6c550823112ee 0x150c2a3873f0ea6 0xf5c4fc49778002))) (q (q (w 0x21b46dd8976949f 0x36ec3a2486d959e 0x4567886d12ef 0x27a4532486d817a) (w 0xaea553c86d0002 0x2a8409c82311242 0xc543ab849b03fa 0x29bc1418bfb05fe)) (q (w 0x36ec4c5873f0e8a 0x11940008547179e 0x2f44368aa7079e 0x21b65348aaa862b) (w 0x150c2098a2f13b9 0x28be218833293bb 0x29be13d85871b1a 0x6140528dff1bfa)))) (q (q (q (w 0x277459a82e31346 0x28340db8e091c0e 0x279c0008a650df2 0x1be6124800114ca) (w 0x336c3a08a6f0e79 0x27743ad89a3030a 0x1d2450f82e30ea6 0x43a7855b097a)) (q (w 0x277637c82491212 0x293c553cc9f0ac1 0x92437c89dd07ae 0x9bc2584315862a) (w 0x7ec0a988008963 0x1f345ae81110b7a 0x10243d986810962 0x1de427384e9080a))) (q (q (w 0x28ec2bc8ba70af6 0x1cdc3fc88270a86 0x18dc32180010eb2 0x8c443e87070ca6) (w 0xc5470246f98a8e 0x14dc04185389003 0x14e66ec87b28107 0x21f43298a2d1709)) (q (w 0xe8a4eec5470462 0x20ec1e58d6906ea 0x22da1bac0010eb2 0xaea45bc21d02c6) (w 0x8fc2eb82830282 0x65c01581890b92 0x22dc3d981f11c16 0x277442f8737104e)))))) (q (q (q (q (q (w 0x21f4329863d0b86 0x203403085470462 0x1de2516c0010eb2 0xba45168acf814a) (w 0x221c5bb837515c2 0x2774266863d10be 0x5fc4d18dab0462 0x43ac80bb0a8e)) (q (w 0x230453342e990b2 0xef41598a6905fe 0x214423283d11316 0x2ec3cb82e906eb) (w 0x1be2174c0010eb2 0xba4432879702fe 0x2f440080bb06ea 0xc543f280010eb2))) (q (q (w 0x91c4eb8e04817b 0x418a8759017a 0xba670c875e817b 0x17a18ac2710b09) (w 0xf5c2b0437582c6 0xf1c3bc454784a6 0x1ecc27a8bf0878f 0x21a42a988488df3)) (q (w 0x218c2a988449003 0x91431a8d3a9347 0x27761dc8bee8c6b 0x453282450c6a) (w 0x299629882d2945b 0x431a8251135d 0x17a31ac0bd145a 0x15e24d7c16f02ba)))) (q (q (q (w 0x90c4f74a2d944e 0x21642a888670546 0x18d43ac80bd1c0a 0x11bc02f40018002) (w 0x18d60ee89ce817b 0x27be3da82750ef5 0x1692533c0890571 0x166c01440bd817a)) (q (w 0x13fc5ea4af5861a 0x2da612389d6966b 0x219a5bfc27b0b09 0x154c4194af395e6) (w 0x2e845e54b9b907e 0x22144908b6a9743 0xaf404b82b89797 0x190c11582891baa))) (q (q (w 0x15ec38686590e02 0x2942655c5650826 0x16cc2ec8b1508b2 0x8c404580a70b5e) (w 0x1c34320870111c2 0x32d62b284130af6 0x32ac671c26f0f99 0x32d40bc817d0f66)) (q (w 0x196435a8baf1a7a 0x15942bd870d0e16 0x1cdc3fc88270826 0x2f2e0bc8bca9957) (w 0x9ec13987b30f9a 0x2b3c6558d1b90ca 0x7e00f86b69957 0x15ec38686590fb1))))) (q (q (q (q (w 0x66a3ecc1f10aca 0x22e415e808b014e 0x22e0f886370c9e 0x33620cdc0a51075) (w 0xdb458a4d478aca 0x22e424289a70d6e 0x28c47086390d6a 0xb1432786510cae)) (q (w 0xd7a6b3c14b03e2 0x219416281fd1afe 0x316c202835e9b1f 0x363c32b86b50902) (w 0x2db44638b0886bf 0x20ec17c8d1a9b8b 0x22c0558cf09a37 0xb1414181530472))) (q (q (w 0x33c60f88455057a 0xae26edc0cb0475 0xaf404b8df3814e 0x1c6c32c86491baa) (w 0x17ac63e4df99612 0x1cd441c85dd1356 0x2e1c08881531046 0x19243458baf1baa)) (q (w 0x2c2438d87190cb2 0x31f6115857108aa 0x1c64347868b18f5 0x2212347c38b0e26) (w 0x37ee5c38c7b9242 0x2eda588cb110e25 0x19e633c8baf111e 0x2ede3c782f90f19)))) (q (q (q (w 0x351a6fec0a50ed1 0xbe44074e078296 0x2bec46689aa9c13 0xae415e4afb88aa) (w 0xb8c4968c329c17 0xaf40be8a669c1f 0xa246ea888504b6 0x1cb43e1822b0ae2)) (q (w 0x1e34533c8130fde 0x361e6c382309c33 0x1cba70ec22d0165 0x38c600a801914ba) (w 0x1a6416c8d310fe1 0x320c45c4e3591c2 0x1fc440b87ab0b72 0x38e622a8c529907))) (q (q (w 0x361a71dc28d180d 0x51c2dc4e3d939a 0x7ec58a4e3f8276 0x390e04389cc9c83) (w 0x26320a4c1491a6d 0x1de1238ddb00ee 0xb126edcbb70f31 0x52c66c4e4583e2)) (q (w 0x391e218810699b3 0x39263b78e0f0ed1 0x392e00a80190769 0x39363ba82f50ed1) (w 0x2a54144806b0579 0x8ac6ea8b5d0222 0x19c54a4e4f8ae2 0x394e0e287ac9ca3))))))) (q (q (q (q (q (q (w 0x39562b8822b117d 0x1ed272bc1c50f51 0x11541d74e59838a 0x396e16c82db0fe2) (w 0xe4c63ccc791629 0x397e0e287aa9cbb 0x397c0e28c410f45 0x7f44648db09cbf)) (q (w 0x7143d74e6190be 0x395e1f18e569cc7 0x29c2d784590bb1 0x18e445c822d134e) (w 0x1944287806111c2 0x264c412805f0c9e 0x7c411f82830552 0x2ec4cd81c50f66))) (q (q (w 0x216439b87f9104e 0x39961eb83cb1076 0x165a733ce0f0e25 0x2ec7338937926e) (w 0x20341e5883b05fe 0xa242b883d707aa 0x20ec6558e650f9a 0xf5c1e583d5101a)) (q (w 0x262422c8c8287ab 0x18e445c854b134e 0x193c328850f11c2 0x6cc0f882bd104a) (w 0x17c03082831cbe 0x9cc4cd825f0552 0x18e44d388b8904b 0x22c641c65111c2)))) (q (q (q (w 0x210c731845519e2 0xa0c41287f5103e 0x97c154805f00c2 0xfb412582731336) (w 0x34444c44825872e 0x1cbc71888cb0e2a 0x5400c80170e66 0x9cc12f8283104a)) (q (w 0x2d344938844904b 0x32ae40287ab1cce 0x15c4584838b16a5 0x9ec6554cf18456) (w 0x32ae5e58cf10f56 0x9ec2798ccd0d1d 0x1ebc22a8b0918fa 0x2f2c1cb88431012))) (q (q (w 0xfb441280c31956 0x3982347c3970182 0x209642c8991116e 0x7c415e8c830c9d) (w 0x1ecc63ecdbd116f 0x244c22a83eb104a 0xa241158df8904b 0x346c41287cd0ae2)) (q (w 0x244c41387f90e6e 0xf541cb868f07d6 0x211c1f188328d1f 0x9cc47b83ec904b) (w 0x320c63e8e569907 0x209422a891b04e6 0x1e9c381810698fb 0x3862655c0f70aea))))) (q (q (q (q (w 0x4e406f8cab07c6 0x19043248dd504b6 0x8ac584871b0cb2 0x31f43e685710512) (w 0xf561ea868f104a 0x1dc2347c9270eed 0x392434d4c7d814a 0x2943ba82f51c72)) (q (w 0xfac6fe8c7d072e 0x1dba655cacf07ae 0xd7a666c77907c6 0xd7e2ba87b304e2) (w 0x3752678c4551acd 0x2d1c3e648c7918e 0x1154678835f168f 0x20ec40683cb108e))) (q (q (w 0x246c41387f90e6e 0xc545a3435f8296 0x20e467887a909e6 0x1cb43f788031a82) (w 0xf8c41288371026 0x33340a5835f07ae 0xd7e1ea8cab1236 0x13343e683150a3d)) (q (w 0xb8c5108b09094e 0x1a6c465892d0e2a 0x11541c582f5075e 0xf8c3c787870f1a) (w 0x1e5c3c983d707d6 0x237c52e435f86be 0x35521eac64f0d32 0x264a46fc5871b1a)))) (q (q (q (w 0xa0c0e287b707aa 0x217417a827304be 0x2943be4b478f36 0xb7c2824b47968e) (w 0x278c22b817d012e 0x294c11883c31aae 0x18e43378689075e 0x194432986550d32)) (q (w 0x8ac17a838b0c9e 0x17640538db685bf 0x2d7415e8911050e 0x249c43181fd05be) (w 0x1ff439d87b704f6 0xb7e052877d105e 0x194c52e88d91325 0x276c31b887d0d32))) (q (q (w 0x2d1c3e682f505be 0xf8c4258811107e 0x217412583d707d6 0xb7e1af88670f36) (w 0x32d42ec817d1b71 0x1ad46808e3b1a7a 0x1c2c47086590d22 0xd7e380870d0e0e)) (q (w 0x104c4898a8d101a 0x1e5c432856505f2 0x209c3fc873710b2 0x104c1af8a8c8a0b) (w 0x201442488430aca 0xd7e39788170fe2 0x23661eb83eb1882 0x38225a3c2f910b5)))))) (q (q (q (q (q (w 0xf5c1af8b4711b2 0xf5c6ed850507d6 0x28121afc3970a0a 0x10244808153004a) (w 0x22dc3ec828d082e 0x7143d981f102f2 0x1cdc3fc8827019e 0x1794287850d08aa)) (q (w 0x21641e588470f2e 0x1ecc46d88b6819f 0x11543cb80cf038a 0x2662067c3cb108e) (w 0x227c45c819d003e 0x1a8c34d86410c4a 0x1c1c4cc401f82f2 0x2cc11885e910fa))) (q (q (w 0xebc1da854d0726 0x5e445b828d003e 0x7e22a856503e2 0x22144cc8e430769) (w 0x1c64320889f0d16 0x1f34584871b0e26 0x14347038779019e 0x211c2f2845505ea)) (q (w 0x219440683cb0aca 0x1cdc42c87971076 0x33e48d88270ff2 0x1964320864914cd) (w 0x7143e68b090e36 0x1dbc286801f0f52 0x115417a8e070bca 0x204c39687ef1006)))) (q (q (q (w 0x20943c68837107a 0x30406783d707c6 0x264a00fc35f1236 0x20fa067c3d511b6) (w 0xfac1f188110f76 0x1ff4417879b10d2 0xb7c00f88670e76 0xb7e1718c3e803f)) (q (w 0x1e4406781c70f59 0x2943b9435f8aea 0x20d4125835f07ab 0xf5c42082f507c6) (w 0xd7e42683eb100e 0x2212282c27b124d 0x8ac0bf87d99586 0xd7c3e68571116f))) (q (q (w 0xf5c420838b0f22 0xd7e42883e3106a 0x2943b980cf1ca5 0x22dc3e640cf8f22) (w 0xd7c4298565019e 0x201c41a838b05ea 0xf5c1f583e31082 0x215442687910496)) (q (w 0x1f6a00fc01f10a2 0xf8c3ee87d51882 0x1f7c3f083d707d6 0x7c3f287e90f06) (w 0xb8c49e84a6803f 0xe5c5b483ec819f 0x34042868ad886bf 0xd7c00f43ed8b2a))))) (q (q (q (q (w 0x22de2a4893686bf 0x69a46cc945003d 0x299e25d89379386 0x15bc6504c41806a) (w 0x26e459d8b630ada 0x209c0308c4110be 0x2d8e22a87370ff2 0x9cc5b1898f00bd)) (q (w 0x1ab438a8b090f9a 0x26ac3bc86991196 0x216448984550336 0xd7c46c80ab016e) (w 0xd7e1cb801f048e 0x27921bac15706e9 0x31541f64b638506 0x34f45b18a51116e))) (q (q (w 0x203447086910d6a 0x1c1c38580bb05fe 0x2a3442389130e02 0x21942b2841305f2) (w 0xd7c3fc873710b2 0x58c069435f803e 0x24fc02f43ed805e 0xfb612383ed1302)) (q (w 0x143448081531a6d 0x3ac49180b2916f 0xed4529808f022e 0x1c64324868b04b6) (w 0xa24584822b0e36 0x3dc1f687cd0ae2 0x23e22a801f0182 0x240460f850d17ad)))) (q (q (q (w 0x52434181178516 0x1ab415f8e3b0816 0x115435186990cb2 0x181435c43ed8296) (w 0x1064020868301fe 0x17ec35085dd01da 0x2cc28685e70bd6 0xe4c146828b17ae)) (q (w 0x294c1d78d310a92 0x115417a83ed076a 0x52472e40418296 0xafc71d83b5075e) (w 0x1c6432c868b0d6a 0x115417a80410e36 0x3ec09140418296 0x16642b6850f1202))) (q (q (w 0xa3408b40ed8b2e 0x524240868301da 0x1a8c34c86ad0816 0x52c22a82f5076a) (w 0x185c0c584b281db 0x1ab434181178656 0x143c34f86990d0e 0x1664698856d0ade)) (q (w 0xbd43fc88270b2e 0x63c4b8814b08aa 0x73c25a4123848e 0x17ac35085dd0a1a) (w 0x45a059c0b30bce 0x2cc02985e50a1a 0x1fe4413818f0182 0x31e2029c2f50e6e)))))))) (q (q (q (q (q (q (q (w 0xe4c02982c1051a 0x294c1d781490d06 0x1a2c35a8687076a 0x1c6c38c87170cb2) (w 0x1cdc41380c10246 0x14e0a5845505ea 0xbd400f808f199a 0x209442c891b101a)) (q (w 0x3b2047c83b0796 0x11541da88cb0e2a 0xa3445b40b385ea 0x34b468083410812) (w 0x15944d98a8d14a2 0x2cc3bc8c8310ca 0x1ab438a8b090f9a 0x1a6c34c88cb113e))) (q (q (w 0x115404780ab076a 0xf2c406882505ea 0x1cdc42c883b1236 0x23e1af88270ff2) (w 0x1a641d7854901b5 0x23e04787e481b7 0x214206dc8e101b5 0x33ec422408f811e)) (q (w 0x1c643458e3881db 0x1dd208bcb0905ea 0x52641b8123814a 0xd7e1eb8c7d1049) (w 0xfb64018d411071 0x133426d8b7f1091 0x21141b585070e9a 0x102e40284b901da)))) (q (q (q (w 0x270c02f821501d9 0x102c11b81a703be 0xfac1eb8247104a 0x2322205c0cd016e) (w 0x202c17184a104e6 0x2e9220cc4b91b3a 0x10140a085c106ce 0x9cc17a80770582)) (q (w 0x7944e18d9d1016 0x15bc2878419034e 0x26244dc85990ada 0xe2c06683eb0506) (w 0x1a6c49686a30cb2 0x1f34560805f00c2 0x26ac46587151612 0x2dc12380ab08aa))) (q (q (w 0x24da03bc247046e 0x350441c84198972 0x91c20580771006 0x23c1f183eb003e) (w 0x1de46c80cd016e 0xcb42c3840519a5 0x2c243e682730ab6 0x1a6446586ad0e2a)) (q (w 0xe2c5a384550762 0x1dc41b88091086 0xfac1eb801f048e 0x2364055808f07c6) (w 0x2946a0877680ef 0xfb625c83ed1bfa 0xfac123835f0ab6 0x7c03b814907c6))))) (q (q (q (q (w 0x365203bc08f07c6 0x33403b87dd0832 0x7c12388d9016e 0x1de04783eb07ae) (w 0xd7e25c8c6f109d 0x69c4e18c75109d 0x297434f868706be 0x91c05580b7019a)) (q (w 0x201c17a83e3106a 0x8ec1eb884107d6 0x91c0478077109a 0x1bc40cf4077803e) (w 0x69e6688862811f 0x102e1c980870765 0x355a25ac07710cd 0x69425c886305c6))) (q (q (w 0x33452e869f0ce2 0x20fc12389450156 0xfac40882f507c6 0x21745b4884b096a) (w 0x7e00f807710aa 0x5fc03bcc7b1ba9 0xaa43cb87cd096b 0x55c0b1805f047e)) (q (w 0x7c05d80d50272 0x17ec18d89f88bf7 0x27e218dc01f18e2 0x14fc42f45fb85e6) (w 0xaa43cb87cd1bf6 0xc5c11f81df03c6 0x2ec00f83c11462 0x19646ea87cc8c0b)))) (q (q (q (w 0xc9c1b284850d72 0x1134239832f05e2 0x17c11f82a9077e 0x35409c815702c6) (w 0x7c63880bb072e 0x12b446e8598864f 0x6fc29d8da70a0e 0x11cc2008105020e)) (q (w 0xc6428f844d135a 0x8fc14181df03c6 0xf045188605062e 0x31c419380d10176) (w 0x4dc1df41bf803e 0xc6c2fd81bf047e 0x211c567801f0176 0x1a6404587b2837f))) (q (q (w 0x203417a8e390382 0x354018807300f6 0xaa402f806102c6 0x1cdc3fc88270556) (w 0xc61cb87971a36 0x2ebc71d8abd1109 0x1c6c32c86411baa 0xc411f40739612)) (q (w 0x1cdc3cb80730f9a 0x6fc00f88270ff2 0x78e0cd87788063 0x97a018c3970062) (w 0x1e5c3bc87cd0e06 0x238c17c8b0910ca 0x232c32c86ad0e2a 0x8cc1d886a30d32)))))) (q (q (q (q (q (w 0x11541c580310156 0x7ec2dc4031837e 0xc601887e4837f 0x3562154c3610edd) (w 0x22e40ce822d0026 0x1212155c1f102f2 0x227c66b431780de 0x11cc09580d48633)) (q (w 0xe8c1d284010626 0x3561e082ff077e 0x36846c743138176 0x30ca18dc5751c8a) (w 0xc9e20283a105ba 0xefe0a584550902 0x20ea29dc33d1991 0x24b435a8847077e))) (q (q (w 0x52c18d86510cae 0x7c18dcd990ef2 0xefe018883b0f2e 0x15943cb8bdb0695) (w 0x36221a5c83b0ef2 0x1c3432c864102fe 0xd2c2fdc14b19ae 0x7c06a83bf10ca)) (q (w 0x1e5c39b87f9104e 0xaaa06ac0311076 0x254438686410c4a 0x1e5c3fc81c50f66) (w 0xc9c54642ab8ef2 0xc9e389892d113e 0xefc43285fb0555 0x209c06080d50176)))) (q (q (q (w 0xc43cb87370ff2 0x15d43d383a281ab 0xc4c423434b9076 0x2db432788e11612) (w 0x1f34144883b0696 0x211c1938b088697 0x7c1a588650626 0x1e5c06a87cd1076)) (q (w 0x1bda018c7e50062 0x1e402f40d583e2 0x1e606c80d71302 0x22e72281530115) (w 0x22c1dfc1c50f65 0x26ac35186990cb2 0x266c22a80790156 0x1e5c3bc884704e6))) (q (q (w 0x275c41387f90e6e 0x66c41d801f0062 0x1cc4eb884680f3 0x1cdc3cb883b0f9a) (w 0xc403c88270ff2 0x219417c884680e7 0xc403989d71076 0x1e60e2877e80e7)) (q (w 0x1e5c03983970635 0xc600f803113ae 0x3dc1cb80c10555 0x22c2fd87788117) (w 0x1e5c39b87f9104e 0xc6039803110ca 0xe5c1a5832710c9 0x7c18988471612))))) (q (q (q (q (w 0x1cc01887970f9a 0x390416240318fca 0x1ce5d78e3f057e 0x1cc045c0951c79) (w 0xc6018885080e7 0x1ccc3fa881f00e5 0x335a155c6410cb2 0xaae42d82ab0e1a)) (q (w 0x1ce32c864100e5 0xc442c43138e1a 0x47608e83b08063 0x157218dc1fd15dd) (w 0xd2e00f83278496 0x5fc6ae40318062 0x185e0fe8d028c0b 0x1da2381c3830649))) (q (q (w 0x1c5e3ba87771a82 0x238431c89a70461 0x22de15f864f0ca2 0x2366421831b1089) (w 0x238e47088db1371 0x318248dc17f1bf5 0x1f72491ca1705ea 0x24fe17f8d9513f2)) (q (w 0x1b2c38a8a571675 0x36a4b8c2f318ee 0x29c206dc6991bc6 0x8ac3ec49818a96) (w 0xb140328a948fb3 0x1c34146828b0cb2 0x254427489331142 0x393a499c56503e2)))) (q (q (q (w 0x18dc43e86430ca6 0x45c3e649ad910a 0x14a08bc80d1076 0x20343bc80b30156) (w 0x209c3fc873710b2 0x17c279887680a7 0x6144cd89c30f66 0x3574560827310be)) (q (w 0x211c41d81171a82 0x25d41238859101a 0xc400f82ff13f2 0x45c0298846822f) (w 0xc400f82ff13f2 0x266c620885e80a7 0x45e1238273119e 0x15c41158b531611))) (q (q (w 0x20ec1c581170f9a 0x2da44ba8859108e 0x45e0188053003e 0x1c0a43bcb690061) (w 0x33443d947038976 0x217c47186bb0dce 0x1b9e560805f0e06 0x1c6c32480fb04b5)) (q (w 0xa241158b09121a 0x115437387cd0ae2 0x1de44a280b70296 0x21dc1808859108e) (w 0x91c0298035022e 0x200a029c01f0062 0x360207dc3b505ea 0x14c3f241178a0e))))))) (q (q (q (q (q (q (w 0xbd4620880c80a7 0x1a2c4d983b51b4a 0x2c243898719113e 0x58c02f8ac10f9a) (w 0x2dc0558455048e 0x366a373c865128a 0xbd414183b5119a 0x37401a880d1556)) (q (w 0x2ac22a82470dce 0x1de2373c865128a 0x211c22a86e71c0e 0x7c432885916d2) (w 0x14e3f280530062 0x1b9e2c3842d0665 0x1f1a029c05310a1 0x58c6ea805f1582))) (q (q (w 0x91c66180dd0272 0x3ee4d580fa8e07 0x3b6421808f01d9 0x1c6441b868b01f5) (w 0x3ee22a8b0915f6 0x30c144841901da 0x289402f44199582 0x251405b80ab0832)) (q (w 0xc4029824716d2 0x91c0298929003e 0x14c44e801f0062 0x12e41078dc08833) (w 0x2d3456f8310841f 0x201442282e306d6 0x83c07d88431066 0x17c56080c30512)))) (q (q (q (w 0x14c4a280ab016e 0x3ee0188b69048e 0xd407d80351825 0x106407dc01b005e) (w 0x522107c031003e 0x294419414987da 0x20642af81490ee2 0x91c029801f041e)) (q (w 0x12f449241498062 0x7c40c83010292 0x3b20a4c03100a6 0x208c05940ed848e) (w 0x1ddc40587350fee 0x2cc0478cfa8167 0x1ae467b86bc8167 0x8dc242808f0506))) (q (q (w 0xcb43ba836b0296 0x3b422a80b319c2 0x12e44a280ab016e 0x5244768c9916d2) (w 0xc41238053031e 0xc400f80fb041e 0x251405b89368167 0x3ee25c81a881db)) (q (w 0x1b4432c870307a9 0x91c426855f06be 0x201a0a4c8191082 0x91c41a81491252) (w 0x2d3437487c68293 0xd7c67d86cb0e2a 0x326425c8807109e 0x91c426814911da))))) (q (q (q (q (w 0x14c05988191082 0x26da0a4c01f0062 0x29741d7811f010e 0xc340c3866b0d32) (w 0x3041c582e31aba 0x26343e3411f85ea 0x213c3658715169a 0x20d447684b906be)) (q (w 0xbc01a8807023e 0x206442081490036 0x2cc3f98731109a 0x7c0188053048e) (w 0x61407d879e8167 0x1f8449f87d51aba 0x20643ee87db048e 0x24fa07dc2471252))) (q (q (w 0x91c4768c990972 0x27e408f87dc8293 0x6c01a82ff0faa 0x1c9c0a487db01f6) (w 0x14c05987e10fa6 0x7e0188247003e 0x2fd2018c4790615 0x7c433405396ba)) (q (w 0x2ce2668dbe803f 0x1eda07dc8a519a1 0xd2c00f4149838a 0x6a62b587d8803f) (w 0x2e4a107cc570bb1 0xb8c3d1434b8156 0xc5e035831686bf 0x32e21f6c0f11c8d)))) (q (q (q (w 0x161c2668405127a 0x229c54644198b0a 0x7ec0a382c28d7b 0x7f46258c5a8d97) (w 0x20662168b828e07 0x1f32277c6d309dd 0x358c65a46d38ae2 0x1c3432c8baf0b72)) (q (w 0x21de2b284130af6 0x229642d85651505 0x3ca466c36514e9 0x9ec56d412f825e) (w 0xb8c3de830a91c7 0x235e28388d68f7b 0x1af60a5841b0d79 0x4be12f812f04c9))) (q (q (w 0x2b42132c45519a5 0x243626f81f9132a 0xfb2492c5071411 0xd642cc43ed84e6) (w 0x1c3c584492986b6 0x1bc243470f910a 0x37520a9c1530586 0x1bea49bc5711c16)) (q (w 0x24da37dc4df06d6 0x2bba49bc6590c92 0x9cc13d80c319f2 0xef4419493d8fb6) (w 0x24fe04480ea877b 0x361a0c1c1830b5d 0x25162ec85b91976 0xf0409a8c1108e5)))))) (q (q (q (q (q (w 0x26365538c8917fe 0x254238bc7170ee1 0x2a524cac8b51156 0x192415f8111014a) (w 0x1c6c10081ef0cb2 0x19262b88b4d15de 0x26a24cdc13b1289 0x22c0df49b78c8a)) (q (w 0x6fe32c8641058a 0x269a512c575038d 0x131c33d49a788b2 0x29d6717875894af) (w 0x13dc2c54aa7803e 0x2b3e5178586957b 0x152c5724ad1996e 0x18e432788e10462))) (q (q (w 0x1d5c0c2886b0ca2 0x1cf2568c74115a2 0x7c5688adb99b6 0x7e4577875495a3) (w 0x2b7c5f5875695bf 0x9cc3a18bcb0e7e 0x1d0466d873d15a2 0x2894568caa7003e)) (q (w 0x24da512c01f15b6 0x1c6c5b749378456 0x1d2c0538097126e 0x1d5a49bc71d0e8e) (w 0x28943a18937124e 0x2b6a49bcad1003e 0x7c49b8a2584f6 0x97c061493795a2)))) (q (q (q (w 0x3222568c2830512 0x9cc56d4adf8492 0x24dc14480c315a2 0x81249bcaa7003e) (w 0x1a3c3b0487990f2 0x24de05089368d1f 0x2552568c1c50185 0x7143b94955897a)) (q (w 0x2bee050875295cb 0x1dca49bc01f126e 0x13745454b478136 0x2a2e2b784a70946) (w 0x384a5b1cb2f0e9d 0x2fac3c64b6f84e6 0x2e0e5b78b2e96ff 0x61c049818513e5))) (q (q (w 0x132c3f7872d110a 0x18e44d4859503ae 0x193c328864311c2 0x15c4144822b1baa) (w 0x20d40a88b830186 0x2a9c00f89370e9e 0x2a345738700926f 0x1d4c3ad85650826)) (q (w 0x27ce49b801f0142 0x2ad439f891110ed 0x104c546870d0cb2 0x1d1c38e87530eb6) (w 0xa34050801f0e96 0x2a9c49b89f30506 0x1cfc0a9887693e7 0x196438e87470e96))))) (q (q (q (q (w 0x116438586b50e1a 0x2a3438088e114a2 0x60c1024ae78826 0x32d42ec85d70c62) (w 0xaf404b815303a6 0x165422c8ae7031e 0x1c743a3874b14a2 0x196438088e10aca)) (q (w 0x2a3438586b50e1a 0x1c9443b41538826 0x1c743a3874b0e7e 0x104c546870d0cb2) (w 0x54c141828d156a 0x28400f87530eb6 0x54e553893713e6 0x9bc4f08ab90665))) (q (q (w 0x816049864c8307 0xd0433d8c85030e 0x16544d98a8d098e 0x11444708639113e) (w 0x22b4649864f0ca2 0x159440987ef0e5a 0x227c64289988c63 0x274c32884d10c72)) (q (w 0x1c1c6b948779766 0x2c5464289f390fa 0x1fbc39688770402 0xa2c14685651026) (w 0x2b9e04989cc90ef 0x1944268889f1332 0x2e0e0fe8bb313a6 0x21dc5c18ab50f19)))) (q (q (q (w 0x159440987ef0e5a 0x20d441e86310506 0x2a9c49b801f0e9e 0x11e4038487782a6) (w 0x32b426380470b26 0x227c5468999082e 0x194432a89d311c2 0x2e8c0fd80210c9e)) (q (w 0x32142e98b15013e 0x20f2023c56502a2 0x1a406340719576 0x1a8c34c85c70d5a) (w 0x2ac441984550762 0x2c542a6806100be 0x1fbc3968c850462 0x1d3c41a81511026))) (q (q (w 0x3bc02f40698506 0x21e413780610216 0x42e409872d0f52 0x10240858cad1ba1) (w 0x2a343b78405082e 0x194c3838bb319ae 0x8e4055806910fa 0x1c43c682491582)) (q (w 0xa0c40987ef0e5a 0xa24061828b051a 0x1d3c41a883d0c62 0x278455c8b8080d3) (w 0x1ea2085cb2f04de 0x1c43c6810b030a 0x30c43b883900d2 0x20f431882830512))))))))) (q (q (q (q (q (q (q (q (w 0x24dc0a9874f106a 0x1d12034c01f154e 0x1a400f8071985a 0x42e2e7868480d3) (w 0x12ba0a9c9850ec9 0x1445e43b183b2 0x12a626684a88b9f 0x1742318c25f0f99)) (q (w 0x1e43af46858006 0x1cf40e2874080f3 0x22f60e2877890ef 0x546bc49378f9a) (w 0x2a9e35a8b6493c3 0x236a4f0cb2113c1 0xe5c0344ab18492 0x176255dc58d056e))) (q (q (w 0x7c44504b93829a 0x25442748a26974b 0x5ec26f833497eb 0x30b6206857a866b) (w 0x12b2619c38b06c5 0x12ec0764c4185b2 0x12ec48e40ed806a 0x163e2c784ac923b)) (q (w 0xb8c20f8bbd1185 0x2dc5184bbd8eee 0xf9c46080d701ba 0x297422f8e1c9897) (w 0xe2c34c80db117e 0x224c2c780da94bb 0x17ac30a818a81b7 0x238452e84b31a02)))) (q (q (q (w 0x257a2c7c2f51126 0xc0448e45eb83f2 0x247650f88fe8c2b 0xc8211dc34b0475) (w 0x7f4576434b8602 0x1cc38688c2943f 0x6a45684a5d8aca 0x2ec6cb4ad18716)) (q (w 0x1ec40b380d715a2 0xfa452e8bdb0eee 0x1cd441187f71b4e 0x2aec2c686170eae) (w 0xe6c51446178aca 0x5fc6a888a509b6 0x312a1cdc61710ae 0x365c6ae880f1582))) (q (q (w 0x5fc6fd80c313ae 0x1d6c430885b07d2 0xe6e2c68abb0736 0x2b8c30bca4d0315) (w 0x1c0444988e1159a 0x36b44d9820103de 0x1e543c985650d56 0xe6c39087890f32)) (q (w 0xb141468a948737 0x22960fe8baf170a 0x192611582890c91 0x2b8a1cdc0a10735) (w 0x7bc38088e10be6 0x23a44d981870402 0x1c842c686ab1b46 0x1e642b287890f0a))))) (q (q (q (q (w 0x17ce3c987950a0e 0x189433d8d630339 0x19c29486ed0c46 0x11dc16288a500da) (w 0x13842688a5d1576 0x1d52033c1fd11d2 0x92c36c84d18142 0x92c45144e18736)) (q (w 0x1cfa270c39b09c2 0xe6c27080a10496 0x13841258b4889c3 0x325c5b9439b8736) (w 0x138631c889f0462 0x142c08a82011529 0x165452882bd057e 0x1c0438688e10cb2))) (q (q (w 0xb5c25046238aca 0x228e0e287768db3 0x2e3a452cb13182d 0x45454a48e9827a) (w 0x12cc0c984a6949b 0x193c3288893125a 0xf945fd8bdc8327 0xc341d68a5095a3)) (q (w 0x356a1d6c6750e36 0x135433d84a70d6e 0x329c5e480a709ce 0x1d1c38e8aa105c6) (w 0xd6457846758e96 0x1d22576c35706b6 0x153433a4af193d2 0x129c36286410462)))) (q (q (q (w 0x19d62b28aa105c6 0x15ec38386bf094d 0x19d25b9c5651627 0x2aec5788abb13d2) (w 0x2ebc22f85b88ceb 0x238432c8a511746 0x19d2578c7010e1a 0x29e45e646758142)) (q (w 0xc7419280d105e2 0xdfc1f284b71446 0x19d451b8aba81a3 0x27a439f42f18736) (w 0x92c511431d9576 0x284178831c864b 0x92c302885a85e3 0x203c1f48c731092))) (q (q (w 0x2aec1cd82f10f32 0x2d2455d839b064a 0x10f44c242f185e2 0x30c1cdc73d064b) (w 0xb8c4a0888519b6 0x2aec17883971542 0x181655d89e90e92 0x1e8a33ac4391579)) (q (w 0xc6c3ba49419b22 0x2843024a238eee 0x28de4f487568c0b 0x2943bb83350ee9) (w 0x13346d84a7983e2 0x1ddc3ba831503fa 0xc9453c80a50ec2 0x5fc6fd8a3694f3)))))) (q (q (q (q (q (w 0xbc455d8a790186 0x2b445fd80d085e3 0x18141f2839705e2 0x34618e80a11576) (w 0x1614178cd8d09f5 0x2b8c46e8c6e863b 0x237604d875e8c0b 0x2552068c0a101a1)) (q (w 0x184c0c54a3787ca 0x165400b861694f3 0xd5444988e1159a 0x2f54380820103de) (w 0x136c2b289b31b5a 0x2b360c786178a0e 0x1ccc0528cc70c45 0x34455d84770eaa))) (q (q (w 0x26cc38088e11666 0x344566856509b6 0x8040f7899a959b 0x196432082bd057e) (w 0x714052877a9337 0x2b3442d81170f6a 0x4f45c94acd8142 0x3ac2fc860a971f)) (q (w 0x29412d815507f6 0x454100822b012e 0x196452882bd057e 0x1c04386864311c2) (w 0x2aec23b84db0af2 0x216a2fcc2890ae2 0x17e439c882b0c92 0x30c0508abb08ee)))) (q (q (q (w 0x6c06e45f9959a 0x2304422880b023e 0x1cd45608829146e 0xfa412988570fee) (w 0x182e0688abb0eae 0x34a400d8167186d 0xbd408f822b177a 0x211440580c30716)) (q (w 0x215c4148a370c16 0x2aec3ab83e904a6 0x15943fb873501a2 0x47e2fc88610142) (w 0x8ea2fccbeb01a1 0x17e408f423b85ea 0x30c052839a823f 0x1d5c38e874b0c92))) (q (q (w 0xe6e55d847713d2 0x30406882491239 0x47e55d811f0736 0x13421cdc0a10e91) (w 0x47e08f8abb13d2 0x47a2fcc4f30629 0x15da068c0d117d6 0x394208fc41d09ce)) (q (w 0x10ec575460b8026 0x2ae45f88b3b0a52 0x195413788e10d12 0x16a403387b30c9e) (w 0x59c0fe85650a0e 0x209c39b8a5d0ef2 0x3443ac8abb0ff2 0x19ec4e684e080cf))))) (q (q (q (q (w 0x2e7c20680a7012e 0x194444f8c97151a 0x13860fe8565058a 0x3443e6806710b1) (w 0x1e5c05082890506 0x182c0c6406781a2 0x138430c80a116b6 0x10343fc87370d02)) (q (w 0x187c4618a8d173e 0x140c28588e1113e 0x193c328865306b6 0x2e1446a81fd143e) (w 0x15940688abb08ee 0x217c06880670f2e 0x344432406781a2 0x2754683406780ce))) (q (q (w 0x185c42c418d83f2 0xb0a206c18f01a2 0x19a270c14d0402 0x266c3114067881a) (w 0x209c39b87f90e1a 0x81e103805e881b 0x10362068da51365 0x2194068806710bd)) (q (w 0x45c3d9406781a2 0x16a60a382c48a07 0x2943bc81c50a05 0xa2406887cd10b2) (w 0x188e12a82368a07 0x2fea324c34d05dd 0x155450b42fd85fa 0x23062aa8c329053)))) (q (q (q (w 0xba2025c27b0095 0x154c71c42e9869e 0x23561448dc49187 0x248a48ecd9916dd) (w 0x18c34249238aaa 0x26361e4898c8d0b 0x20f246bc55111ad 0x43ec4815902a)) (q (w 0x1bae20486ea8fb3 0x1a121c6c5450719 0x40d446858026 0xcd60fa83348353) (w 0x29321c6c38b0719 0x273615f82bd00d6 0x4422d8c11b0b61 0x15c411585970c8a))) (q (q (w 0x21aa322ca95139a 0x1de40e387b301f6 0x9c43b040fb8aea 0x34407d41c784e6) (w 0x29428c850300ce 0x1cdc413864480cf 0x8040f782bf0f9a 0x11dc0528067057a)) (q (w 0x3ee06885031576 0x165c12d80a70b61 0x1cdc3fc85710456 0x238404b80d10f9a) (w 0x19c07d864f0c86 0x34e4033c503014a 0x21646dd835281f7 0x140e518831e86a7))))))) (q (q (q (q (q (q (w 0x19c2a8858d06a5 0x4068406781f6 0x19e050806681f7 0xd4e42480bb0eb5) (w 0x12ca2d8c4e70941 0x672322c019002e 0xd0430049cd8c16 0x185e2a8861693ab)) (q (w 0x21fa50bcd910b15 0x2fa43fca7f137a 0x10439e4127824e 0x1c3c3194a1f8eaa) (w 0x15940c78aa117b6 0x1d1c3a585fb0e7a 0xf243a887530e3a 0x4068874f07b6))) (q (q (w 0x1d0c6cc8a1e8c67 0x43a587470e3a 0x1d5c2828740943f 0x1c6c32c8b8716d6) (w 0x287c46a8b090e7a 0x1d443a486330eb6 0xf6c1e483df0ea6 0x18ce00080d10e9e)) (q (w 0x10dc2bd83130e79 0x1d2c3a3871d080a 0x3443a783a30aca 0x10bc19948d58002) (w 0x1cf41d18441143f 0x1d1c3a587530bf6 0x4068874f0e3a 0x1d3a46ac63311aa)))) (q (q (q (w 0x293600080d111ea 0x406883a30e9d 0x2540518cc8952b 0x1d4255dc50713c6) (w 0x1d2417f804115fe 0xcf455d875718be 0x1b143768b1b094e 0x1cf40a5807300ee)) (q (w 0x1d5454a842d0886 0x1d2c3a3871d0b1a 0x1d4c00080d10e9e 0x1d6c0c78aa1149a) (w 0x1cfa020c63311aa 0x1d3c1e48041181a 0x1cfc6bd800101a2 0x400f40418082))) (q (q (w 0x27a400f463387d2 0x2356000858d056e 0x102526c17f19e9 0x194c365404191aa) (w 0x3404273887d1532 0x2c6c5d38ca914a2 0x1cc362870d0e36 0x1dda365c5650002)) (q (w 0x101421b857b0626 0x139c5d386788627 0x1c6c4d98a430b2a 0x159400080730e1a) (w 0x184233cc17f19ea 0x20a468083931696 0x224c47088bf0d7e 0x8ac00087010e0e))))) (q (q (q (q (w 0x20a4680818a91ab 0x19fa54ac89311c2 0x19345f280e3158e 0x184c54a86bb1696) (w 0x8ac0008a430cf6 0x23544d984e7174e 0x4e45c446138aca 0x25645ab467f8c6e)) (q (w 0xc4a4acca7f0752 0x1cd43fb88230aca 0x6242868de08627 0x20a4256830b0b36) (w 0x116c22f88930ce6 0x33c46086bb0d86 0xb8c1c582df094e 0xf44406884705ea))) (q (q (w 0x209c39b87f907ce 0x1de44d68538952b 0x1fe42b28a5d17b6 0x7c23b88270e6e) (w 0x20ec2c682b70eb2 0x14e6020817f0002 0x59c6ef83ed1379 0x22143e680a50ef2)) (q (w 0x26f62b887d887db 0x9c42c486751039 0x7c43d989bd0f9a 0xe2c18f801b033a) (w 0x217c1bf88470602 0x1d6400f883b00ce 0x104000858d056e 0x51c5698e3e8b13)))) (q (q (q (w 0x62411f82830576 0x1ecc0f8819d032e 0x19d63bc88270e6e 0x96407284c909dd) (w 0xa242b8822b04b6 0x19d40d983150f9a 0x19c43288270ff2 0x2ec0208779099a)) (q (w 0x16244b980410eb2 0xb7417382e3101a 0x2eb458d84a7099a 0x190c2e188870ca6) (w 0xfb431b863d10fa 0x19c42f853910ca 0x20ec3cb817f152a 0x42c682b7003e))) (q (q (w 0x163a072c0410eb2 0x36e17a800101b6 0x25c5a58b950051 0x19ac35d830d0b36) (w 0x211c17182f501b6 0x1fe41f383d1101a 0x163415b801f0e6e 0x91c0c7883b0002)) (q (w 0xc36020875901ca 0x19ac57a80971729 0x357417a80db030e 0xbfc17189f9108e) (w 0x20ec39b87f9101a 0x1d640728247031e 0x91c076830d0082 0x19c42f875901ca)))))) (q (q (q (q (q (w 0x10442c80411076 0xd44f2861481b7 0x91c07640e587ce 0x1cc4e682c481db) (w 0xa2c14686590c4a 0x940a38a04861b 0x2a20a3ca431202 0x1c34172822d00e6)) (q (w 0xfb65468b730c76 0x1c345d38bab028d 0xa34039840f0842 0x1ecc1f688bd0516) (w 0x209c39b87f917b6 0x21942b280db072e 0x1f340208797101a 0x32f442341478512))) (q (q (w 0x1fe433c86cb05fe 0x36c41387370eb2 0x26b46ec43ed8082 0x2f6c3d983ed0ef2) (w 0x7c23b88270e6e 0x42c682b70eb2 0x1043cb88650aca 0x179c1db4147828e)) (q (w 0x1adc2d784d50cf6 0xb84172822d1452 0x2a345b9863b0e02 0x361c52b84a2876f) (w 0x224c32086bf095a 0x4380870d0e0e 0x51c555875887db 0x32f20a3c0410506)))) (q (q (q (w 0x1ac54c44ef85fe 0x294468082bd057e 0x18dc43e88e10ca6 0x10841f68ba71952) (w 0x417a83b7081e 0x103442f406b8aca 0x211c0358858876f 0x209c39b87f909de)) (q (w 0x2034432875901b6 0xe8a035c041028e 0x400f843707ba 0x1d640358779028f) (w 0x10406d858d056e 0xfb60fd85a880d7 0x24045288115057d 0x194c5d783ed1942))) (q (q (w 0x45d38ca910fa 0x26cc2bd8a430682 0x1fe4039870d0e36 0x21942b288270e6e) (w 0xefa1f6c0410f2e 0x1de44d687cd1266 0x209c39b879707da 0xadc3ac801f08ee)) (q (w 0x10443280010b1a 0x103630b885887db 0x7c14180e510be 0x63c000858d056e) (w 0xeda072c0410eb2 0xadc3ac801f08ee 0x10443280010b1a 0x1d6443280e501da))))) (q (q (q (q (w 0x1ae03583ed0082 0x7c072c3dd18b9 0x42c682b70eb2 0x3b6035804101b6) (w 0x31dc29488cd094d 0x163442c88e50982 0x1bb436886c50a32 0x1fe40fe830d076f)) (q (w 0xf7423b88270e6e 0x163415b8759003e 0x3b43cb80db0002 0x21fc42f430d8082) (w 0x1ac1ee830d07db 0x163415b8759003e 0xc3606d80410002 0xf745c28659076d))) (q (q (w 0x42c682b7003e 0x1e5c0fe875901b6 0xede18680ed0082 0x124c09c844d116d) (w 0xedc42f837f122a 0x7c035843507ba 0x42c682b70eb2 0xc3402080ed01b6)) (q (w 0x1ecc08b885880d7 0xede3028858861b 0xc32207c15f1989 0xf74123840f011e) (w 0x42c682b7003e 0x1043ac803501b6 0x103c533885f011f 0x1ac12380ed006a)))) (q (q (q (w 0x163415b801f07ba 0x1043ac80db0002 0x5fc206886480d7 0x211a076c04100d6) (w 0x15c440684ef076e 0x2f0c3e682890f9a 0x1ecc07684351ae2 0x7c06d83dd030a)) (q (w 0x1d64000858d056e 0x1e5a076c06b0082 0x104076817f011e 0x36a4035408f80d6) (w 0x1ba43ac40ed8082 0x3b403581850f66 0x184c3bc430d8082 0x13bc0a38859108e))) (q (q (w 0x36c41387370ff2 0x21943ac858d056e 0x104076818f101a 0x3b618687cd0512) (w 0xd425d82170345 0x5fc0c287970f66 0x23c42f806b0eb2 0x2572076c0ed0082)) (q (w 0x1e5c1bf87b30976 0x3b40bf80e5030a 0x36c035808f10be 0x1043ac8001003e) (w 0x268a020c58d056e 0x1ae2c68b9b00ce 0x329a047c4e91775 0x108a06dc2e109ce)))))))) (q (q (q (q (q (q (w 0x29c431d84d507ea 0x116c1d740e58a9a 0x8b43808d330d32 0x2dcc000863b151a) (w 0x2c5452840ed82fe 0x190438a8ba3190a 0xebc35188cb0cb2 0xbd4076842307e6)) (q (w 0x39464d84d50002 0x3b60bf80db0136 0x34045d18b8f18d5 0x16bc2d988e10cb2) (w 0x8b417287010e1a 0x159431d8b73151a 0x1adc561414782fe 0x22da0d1c001190a))) (q (q (w 0x245a186ca051c82 0x125c0e5838508ce 0xc3409c88e9093a 0x42c682b700d2) (w 0x2d2a186c8130e5a 0x32140d1863d110e 0xf3c21183f3061a 0x26c07280ed163a)) (q (w 0x20e4013856508ee 0xadc034817f19ea 0x326c26a80db0b1a 0x1fbc4018147080a) (w 0x4068872d1026 0x40688041106e 0xc365f588388347 0x4068878d0c2e)))) (q (q (q (w 0x34441e81a3106e 0xe441d741a38002 0x23f458943b787e6 0x179440d440d8aca) (w 0x324a207c35b102e 0x5c491442188aa 0x30fc72d445b802a 0x121460c830e88cf)) (q (w 0x294c204869c8977 0x24040578bb08983 0xd9c1b684c11942 0x1794286850f0976) (w 0x5442a9856505ea 0x2812057c02708aa 0x23ec3b844c183e2 0x1dac076877489df))) (q (q (w 0x13bc47d871f0ece 0xf6c23b83970136 0x1da2277c1a30082 0x13bc04d852991f6) (w 0x13be02081a307b6 0x206c42080ed1099 0x11a076c7310fe6 0x1fc4397853993e6)) (q (w 0xa340bf8001102e 0x116c05745538516 0x135444540af88aa 0x2bc3998901008e) (w 0xa2c14680db0002 0x9c0a88a0503f6 0x119c3fa404782fe 0x207a057c2d905ae))))) (q (q (q (q (w 0x10240578047081e 0x7ec2a9845511d6 0x40768151140a 0x9c0bf809b0aca) (w 0x2d9c5818e4a808f 0x1041cb8046815f 0x1041cb80ec808f 0x5471a8c7e81db)) (q (w 0x277c327865106b2 0x3b40a888ad1926 0x1040008027008e 0x14e200ac17f0aca) (w 0x324c5d18baf1c76 0x31fc22a85fb0ca2 0x1fac3948805100e 0x5fc27780150ffe))) (q (q (w 0x159402080010346 0x11e0008420802b 0x1e3c076c2491841 0x108645187b0881f) (w 0x119e2108beb00f1 0x164a277c0ed0e41 0x2e9c27385111532 0x21f447087071366)) (q (w 0x15464286dd0c6e 0xa342b28001162a 0x2fac3c945118516 0x30ec256453990ae) (w 0x1e122c4c35b06b2 0x8ac547458f81da 0x2fd404d84670f9a 0x119e1ed804119ea)))) (q (q (q (w 0xdbe100836f1915 0x1b641b787331435 0x1c1c47086bf1666 0x136c30b89b30e02) (w 0xa2c14685650002 0x179e55a87948b53 0x1dfc0e2809b0d49 0x1f342d485e717d6)) (q (w 0x61402082830512 0x4c18745e7830e 0x147422f8a1b0032 0x165c15e86d90a16) (w 0x19bc35f89290b2a 0x1c3438388e10cb2 0x136c1b789b30e02 0x1dfa1b7c5650002))) (q (q (w 0x117e2108beb167e 0x108c303869b076d 0x15ec5d384e717ca 0x1f3411588d51366) (w 0x41cb809b08be 0x13bc0c284770aca 0xdbc29c82f50b1e 0xbd42c48041030e)) (q (w 0x61c2f3836f0a72 0x103c000804108ce 0x3b60768786876f 0xede00a81a3076e) (w 0x31c0118bf510f1 0x19442f780ab1766 0x9240a88c7f0472 0x15943c7872f1082)))))) (q (q (q (w 0xdb4650402399ea 0x1abc34184850a1a 0x31fc22a85e50dd6 0xbd42b2800102a2) (w 0x103c55a8790881f 0xa0c146828b0046 0x1cc422a845a881f 0xa341458023081e)) (q (w 0xdb44a5440f8506 0x5342b28c7f08aa 0x54422a80af0a22 0x4011840f109a) (w 0xa2c146828319ea 0x1c6c2a68c908047 0x4599881715da 0x103e55a878486db))) (q (w 0x15941b682830046 0x194445640238082 0x1594397884118fe 0x11c606879088b7) (w 0x15941b680c108b6 0x6db 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,119),(10,623997043328209922515823763497),(14,1333091880732401669),(15,1144037463540572278),(17,41376765158433449339236298007177920548),(20,9740061028098951421956),(21,9740205143287027277828),(22,9740205152083120300036),(24,99135496304642988769329220),(28,534850550051423522048869318800),(31,90673421170501635002310673),(32,8523358232),(35,38388006895679900658155545),(37,139101979648157),(39,17114292374),(41,435574390970560120042166296027261120413702),(42,14942214005766452543494),(46,16980353181),(47,11678236816),(51,69826572361793),(52,9371954912322101698678),(53,8855401042257598406721),(56,116561118691392),(57,1072094460293901431349914607622),(59,571992890763673632),(60,842265492248133660),(65,1085498367919587473),(69,14648101939497249513478),(71,37783433305396047843237913),(84,25389877308238927243558916),(87,4353854987591330504711),(89,15905284137),(90,1252047977422446610),(94,1148536115231572112),(97,16711630906),(98,37783101313557162728202281),(100,6789194545579070529687),(103,414377900465791012),(104,1121466134123159617),(106,1333101226849804296),(109,68724644716585),(114,21104029971995873988666689274253705244),(118,9187491975734925787176),(125,136897721180225),(133,2760969),(136,96725650673923516201844767),(139,572019281995767853),(142,103367511432038389123637279),(143,1711436586065502285),(145,10469818453),(146,97318457319579),(147,117658549944471),(148,12819243169),(150,117658147291287),(151,119859385426076),(163,172884213672586872470005990591146240450566),(164,1144017120226426924),(169,9335043398780720775196),(187,20771398479258716757270183369374744580),(192,2535603287145631859248677446295558),(193,8892186430273152688285),(197,161631296618535),(198,4686036006802416975917),(201,97020650919584635814223881),(205,16644735005),(209,9298280526018484625473),(211,1603421121427783725),(212,68724980146212),(214,27404360062709763976092039114932252269254893764612),(216,742854090684827965437199548428),(219,136902687924377),(223,71946047463235388378735678994247819270),(225,1062955627482316973),(226,12550774941),(227,1139514622123278364),(240,140200686092472),(241,16644735132),(249,10920801280799883427865),(257,1582186420220897410657437207363590),(258,2535571103424878000931331765223428),(259,797232253143072912),(263,20771337609745775615846075549136060422),(271,869297544769118365),(276,8855234388183685071007),(285,124828379808510974121099337),(286,104465953972377),(306,106390158108042179981795401),(329,4259943249667425820696730748161613571557761030),(332,106115691405456),(340,1139532212229275676),(341,76167012568136852900749341),(343,140200551866512),(348,28683330110118599814841959154039927447094984491012),(367,103669742927473342948098089),(372,9335119975916029411356),(373,11953868503918762827780),(376,1139542663026409644),(379,179226167279687),(380,572025878663061589),(381,12027849149292907061319),(382,136905372737735),(383,1638599),(384,1753287),(386,58492968690803916469930165103328043077),(390,1121512866790113364),(393,4868335444695089741580586755563561),(394,139104060137645),(395,1585320401456996369),(396,1878070871991263261),(397,4685981958109330366505),(398,139104328581292),(402,139103321940125),(403,16711876761),(405,14942340130748496445506),(406,128104446951526),(408,14227914777),(409,1786060),(410,572019281995604009),(421,8560253134884189012104),(424,517249969381994379188554927935670475440134),(425,1134990127547465752),(430,9298280530411430527001),(431,900814489178906668),(432,139103053717532),(433,103367511472574634396368969),(438,338958460177886816986765498857219835592729),(439,2576175538828947955290636428713988),(441,8117522257817988202537),(442,95668317429913),(443,12396716473473078755344),(451,1008921229187940496),(452,1080978823225868432),(454,487303126865523005687146563822530865446916),(455,8032626513990533241755717719015430),(458,14647120165776485146642),(461,109961364021320),(468,1139547610023633092),(470,71780887947925797242035391827303129096),(472,13208400242012120932399),(475,623997043734101382664526209089),(476,1148537216421077176),(478,67103352936923744443220052),(479,136351992487980),(481,12101501001654193168401),(483,139104865722396),(486,9408924968811891450057),(490,123155772080213),(502,9335169517714176385136),(511,124826092304153396034289690),(517,1540295949585793043),(518,7969952776390533939236),(519,136901948891176),(524,9334899224761726435369),(528,1080966722422669340),(529,2150173130585465956269840052797468),(548,1135030266232471708),(549,13577312604388260913200),(557,304928560186223640431150425071092152696857),(558,8032096675049588280127517135863814),(559,75262531857721583703728156),(568,1008928926708973726),(569,1144037465621479582),(570,1144036915530088606),(596,195728975101988),(597,1603350194404491300),(600,990894733969825945),(602,571992890763714592),(605,29319919473868721944264712),(608,2398279414107877933064),(616,10201382997),(617,13209017239559117463622),(624,11806425149670294757393),(626,14093884494344469569567),(641,534852968530387177594783252633),(642,139104395567261),(649,13503584177088541573166),(651,16108085422),(655,11544100901),(660,8302007727800220975132),(664,1148550411768570033),(665,3579091732649453535257),(669,32946327961800135745257476),(675,1121523864993865881),(679,1544801750316892210),(681,291302810114297797082514660858840270184464),(689,1121528812863422633),(712,9371954918369281933499),(716,1720444884026638398),(717,1477220814650114065),(724,2576175538828431410426674554281988),(725,1751936540138848260),(726,9335016377732713349272),(727,1769950938648330244),(728,195721458982980),(729,1787965337157812228),(730,139101174309021),(731,14794766178158820032578),(732,14610172612439680614406),(733,224854557270022),(734,15089787958356128956422),(735,27985281060),(736,292183169190877664491053121606),(737,3481897),(738,3514653),(739,3547417),(742,3252489),(743,23576710020819458187198473),(744,1582216129874555527191914881269764),(746,3350797),(747,14351918195407746891782),(748,14462598659850004201478),(749,126940679326662691903455254),(750,14794640053176776130566),(751,14757800630218742456338),(752,487303957775041805233237442038999193616390),(753,15052948535398095282194),(754,4685968447312595968073),(756,3252503),(757,1657386792661819437),(758,2150175607069896720337866078683142),(760,3449113),(761,76171181829551579340275737),(762,3514649),(763,208915598884977),(764,139104395681965),(765,2576175533992912603913594157113350),(766,222854899180140601465261670406),(768,28683330126454147512456834814838538996538088325138),(769,16980344941),(770,38387896287281850008281150),(771,1878068122742308914),(772,1896082521251790898),(773,237708063293524588113074257929),(775,139102516519069),(776,19948973304261589440970756),(779,4686036006804967137320),(780,3350823),(781,34156213048133198765490208),(783,3449129),(784,968391031631978653),(785,1116998273456210072),(786,3547433),(787,3219755),(790,3481901),(791,3547437),(792,12752224314),(793,1144051209113960601),(794,311994440469385969397242396678),(796,3416373),(797,572025878327214116),(800,3547445),(801,3383611),(802,196820501061639),(804,13423386765),(806,2535571103424878000931331295461380),(812,3547457),(813,3187015),(815,3219781),(816,3252549),(817,3187055),(819,3252551),(823,3449161),(824,3481929),(825,3514697),(827,2292174757820739162940198795452420),(829,14610298737421724516418),(830,15237839337042702377063),(831,6267821707044934226392083193118753),(832,15053020595190753755202),(834,23576857594766550171230217),(835,3481959),(836,3481969),(837,3514711),(839,9334899263796402290716),(840,3449173),(842,187475122028636),(844,3383639),(848,14499618272979467206722),(850,92369446019100),(852,8892393607402762928297),(853,1080956277935153192),(857,136904298897565),(858,3514721),(859,1787965339372404740),(862,4686035998006323953693),(863,3449189),(864,3121509),(867,1860051524672872518),(870,120409476784285),(873,12483289211),(874,17114292378),(876,23891640387),(877,869297544030847129),(879,14497259613),(883,139102516773052),(885,4612217496515839189062),(887,4612235522459287830578),(888,97318390276254),(889,517249969199395741771411336494911381028870),(890,50776581704429685593735172),(891,1333091881000968200),(892,1117025214645616684),(893,13577312598339336282157),(894,195720653414441),(895,13577312604387119833129),(897,279803768797938281253171437600),(898,195720317870121),(903,4685909891719199416356),(904,12961311744027297408760744597151334404),(907,72543445284146994075148316),(914,1441205211434917905),(917,37783433377468488107073609),(934,4169459615996702228553),(950,1135028610454421532),(965,12953567401),(979,1117014211944939548),(989,309514329408768536920430288902),(990,3394583760616230035526),(992,1121517260340117588),(998,1523770),(1004,67075712704548),(1014,195721459277892),(1024,1144052858179518583),(1034,65894279435229450054828076),(1036,16980353237),(1040,131955623329817),(1042,977398777151930452),(1044,1612345297286537254),(1046,1135026411431264342),(1048,12987016787981905403921),(1077,1441214007528112173),(1078,140199075192976),(1079,1531274456545771593),(1080,1616842849465811012),(1081,140203907334319),(1082,123706736386205),(1083,842256696155013144),(1084,2271823009066154195719340926566406),(1085,208915598770235),(1086,3449141),(1088,262470492037476332790507159556),(1089,2292174757820739162940200003551238),(1090,20670013476),(1091,3481957),(1092,2924853),(1093,20737523748),(1094,193138595101778536932424335364),(1095,2629929),(1096,136905372401833),(1097,3383655),(1098,2941285),(1099,828759099802067089),(1100,8892344075504718184593),(1101,136903493353625),(1102,16711852185),(1103,3416445),(1104,4686035980413936468013),(1106,34154847935028547320840217),(1107,209461327675424),(1108,3514709),(1109,3121461),(1110,1441205211435089945),(1111,9187455939787927240776),(1112,20669939753),(1113,20670013481),(1114,20669939757),(1115,4685896368825487884320),(1116,169328146489385),(1117,869297544097931408),(1118,136351992619036),(1119,1860053724232826930),(1120,12618036868861838139465),(1121,12618144956902162473030),(1122,17114579137),(1123,1724948480633823264),(1124,16980082797),(1127,55615273684231053514563669),(1128,11806425149668885504025),(1129,12987079838376689066016),(1131,1860056472676524070),(1132,72543444955345734209069097),(1133,1507391),(1134,92369446043673),(1135,1144053406190772350),(1136,3383679),(1137,1139543211641249949),(1139,314473646569925404647941193808),(1140,119686534126683053747281926),(1141,4612235510914550038560),(1142,1121523864859771033),(1143,1445708813008764960),(1144,1445708813008863264),(1145,4612172457769041264672),(1146,139103322177749),(1147,139102516641949),(1148,139104932864213),(1149,123709555384477),(1151,14362804376),(1152,2150158270771006118235229424582662),(1153,980486293957030778804621639746),(1154,136903493353624),(1155,35667481138247558564020294),(1156,136903627808952),(1157,122610177507483),(1158,34155733455309678701813796),(1159,314473646569911886701293961296),(1160,1441214009675620369),(1161,119310501748822),(1163,954858789118541908),(1164,101716168220736),(1165,572019279445581865),(1166,139100771557460),(1167,1121523864054464665),(1168,2629941),(1170,572019281995628589),(1171,139104395690157),(1172,210015244378174),(1173,1121506820483260569),(1174,3416421),(1175,3023205),(1176,1139547607875788957),(1178,9298280528218514489456),(1179,136351052152860),(1180,106114617516182),(1181,1148550412170936464),(1182,42041886211633885816437594734830870612),(1183,1270064574955225115),(1184,9335119974268909715500),(1185,17114710209),(1186,762594640688454134413907853318),(1187,1121523864859910328),(1188,1607853794636169308),(1190,140200686059670),(1191,208915598639163),(1192,208915733127213),(1193,131955623657584),(1194,136903694819497),(1195,1121523864859910313),(1196,76473745582602680366596136),(1197,16980279493),(1199,1657386792661680173),(1200,16979435613),(1201,139102986444973),(1202,139104395731117),(1203,140200283406486),(1204,106115422945430),(1205,12987070831176964505632),(1206,140200686117008),(1207,210565000568945),(1208,534855084076568316182245810279),(1210,139102718173341),(1211,1121514517600665624),(1212,139102986444957),(1213,139102516682909),(1214,563012079049842696),(1215,136905372664009),(1216,8255275044),(1217,140200350539951),(1218,139102986395805),(1219,99136086609449551411879961),(1220,14093884496543493054526),(1221,140202833797310),(1222,628950013702551278179738648745),(1223,12617998511),(1224,102815948316816),(1225,1441187619047579689),(1226,69827377381421),(1227,13577375657532561612880),(1228,980563363679120083354257047618),(1229,1072090229053532780149212422150),(1230,208915598639155),(1231,34155733486834876093431840),(1232,23958274084),(1234,8254947364),(1235,14093884482797248602143),(1236,11585127269531094761514),(1237,12618104422856248696854),(1239,106114550341785),(1240,169882936098924),(1241,208915733127276),(1242,13577312604388260847633),(1243,14130777951703012884522),(1244,115457101755155197662519358),(1245,14352044320389790793794),(1246,69824491773988),(1247,132504104607902),(1248,1121506819946389657),(1249,132503030800542),(1250,99136086636484344456749124),(1251,8302025743848535761049),(1252,1013430327178879174),(1253,122607426191521),(1255,311984466277949301900057903110),(1256,139102919499972),(1257,37783433354953237272592409),(1258,28683330126454646216349121162268064532652305383442),(1259,14429913241),(1260,1819512526661320747),(1261,169328750469161),(1262,1148554808607121592),(1263,2398355970353002627080),(1264,1582191371073769806079466642997252),(1265,111225344864155832655814697),(1267,136904298659993),(1268,16711950489),(1269,136903627571353),(1270,136903627645081),(1271,9298028311789867204636),(1272,16711663769),(1274,128457260709651752582455337),(1275,1603340846676647972),(1277,1441187619047448601),(1278,12987016787981905764384),(1279,279803768023152512159233417241),(1280,1337604827618082848),(1281,19647332181198188591710216),(1282,2398292924906760044552),(1283,16711753881),(1284,62129789337645),(1285,122610177753243),(1286,136903493230745),(1287,136903493427353),(1288,13208400242012121129033),(1289,563017030879117380),(1290,106114751766686),(1291,1139531666635063469),(1292,4612194984565083340848),(1293,193138595101778540780715032580),(1294,76775977073509290317160557),(1295,121510330728605),(1296,195720318197833),(1297,72541305133021638626189340),(1298,9335007368333495566360),(1299,25569361956),(1300,563009333223645220),(1301,101166882299913),(1302,68727664902180),(1303,139103053643933),(1304,905319193217540233),(1305,140200081891487),(1306,139102986403949),(1307,136904298799273),(1308,162730942472200),(1309,1711436585864273949),(1310,1711436584387567645),(1311,7969898764533234868369),(1312,2941225),(1313,208915598630941),(1314,9187491980683735720121),(1315,9334921800491069710505),(1316,139104395952333),(1317,14093884494345342271579),(1318,69827377897513),(1319,136903627686041),(1320,14093884498194169839678),(1322,1085478023464296593),(1324,17114579131),(1325,140200685936793),(1327,1878069770264944708),(1328,23891640365),(1329,1148524020201029792),(1330,77077913380520966692995232),(1332,17114325136),(1333,106114751733918),(1334,85772108210200),(1335,16979959965),(1336,7248166948),(1337,68726725247012),(1338,16644735128),(1339,12953575568),(1340,218256145448999),(1341,995415928669397190),(1342,9298154425228448768153),(1343,139102919524565),(1344,208915598639149),(1345,563017031214317609),(1346,7121289985950198505625),(1347,1085498365838729361),(1348,208915598680155),(1349,484583194484865645248995371119973111201796),(1350,208915733127260),(1352,1657456062095818800),(1353,869297544299389085),(1355,13135613054937746448420),(1357,17114300603),(1358,140200283316381),(1359,1085498366912733360),(1360,92369177583640),(1361,106115624067225),(1362,1121518367435964569),(1363,235851754364960),(1364,103365905588333),(1365,12752068761),(1366,140202565394622),(1367,106115624018070),(1368,16711491647),(1369,106114550341789),(1370,16711663785),(1371,12953567385),(1372,986392784616775837),(1374,1139531665762648237),(1375,132503030833310),(1376,12550865071),(1378,140202833830078),(1380,869298094726316192),(1381,16711688250),(1383,139101912662173),(1384,9187564039926101377176),(1386,2695465),(1387,1139541012483276844),(1388,2576128492272046993798200480104454),(1389,116558702772248),(1390,1139543211641413805),(1391,136903627710633),(1392,195718774595620),(1393,14093884496544566927422),(1394,1008909132478808092),(1395,14647012054643262038022),(1396,1860053724232704050),(1399,4685981958109330366512),(1400,4416066160740280918708532627948238704124043270),(1401,139654621479031),(1402,812168457568843949980946464772),(1403,23892369444),(1404,14093884491596093177915),(1405,123155503644757),(1406,13577312605487772540976),(1408,139104865755324),(1410,1008892082800304153),(1411,16712007849),(1412,14093884482798926438459),(1413,486432745120645188),(1414,328801260268716040),(1415,208922041376893),(1416,25703252004),(1417,563017029805178916),(1418,119688341966159519812812806),(1419,139102986281117),(1420,1391638675888308232),(1421,23891640361),(1422,117661971955737),(1423,101166412267569),(1424,215425143324316050159313223684),(1425,16712007873),(1426,1121523862107324460),(1427,233653804572713),(1428,1139516820946264224),(1429,9187347846801881669789),(1430,169880251342884),(1431,116558702215193),(1432,9335047913369357680668),(1433,1720444884832141391),(1434,8818106684264380465232),(1435,1657394489444884528),(1436,195720653922340),(1437,14093884496544566927454),(1438,1121528812796453048),(1440,138552693424252),(1441,136905372541121),(1442,195718774595625),(1443,123155772080153),(1444,138548666662997),(1445,23891353605),(1446,14093884491596093202491),(1447,973128469445624129426561712164),(1448,14610330273065281896514),(1449,1724945735411712050),(1450,1724943535851757638),(1451,119860459012136),(1452,14093884494345543311407),(1453,14093884496544901898271),(1454,1441187618846269481),(1455,1441187618846138393),(1456,15237560108915654041650),(1457,116558702772308),(1458,193520556695584),(1459,153933775577095),(1460,14429790361),(1462,1441205211435089949),(1464,139102986395821),(1465,572025878327361572),(1466,17114710079),(1467,140203907539088),(1468,131956026736752),(1469,1139541012483776624),(1470,1387201054407876632),(1471,1121528812594167848),(1472,119860996178004),(1473,170161456479557420855497953912440024670214),(1474,1441214007528112169),(1475,11806488226453558616105),(1477,138553096503420),(1478,1342133714939117611),(1479,118477608307068424572575750),(1480,1441187619047464985),(1483,13208400243661657137222),(1484,6346436628220253446184),(1486,186923151433795),(1488,3501383072076922303766703468608220092350824471),(1489,1441187617638129681),(1490,4686035980413936443433),(1491,25502392427),(1492,23576488659885075778895878),(1495,1441221704109383721),(1497,1441205211434975257),(1498,11806353092075116109849),(1499,64685353525544478472675368),(1500,14094316844858378993726),(1503,1148549861207662785),(1504,1148554807130562717),(1505,1139540462862295213),(1506,27808430166968156451012616),(1507,8265010643660253265948),(1509,571992890763747369),(1511,136904768757975),(1512,195721458720809),(1513,169882935853115),(1514,4612235519711716933712),(1515,14093884496544365551703),(1516,68727664902185),(1517,68727664386089),(1518,75264524615074624495222936),(1519,7121271971551957483677),(1520,869295894763413661),(1521,31240913386208943694517320504715989772413727457284),(1522,32039744327098153717252100),(1523,195720250761257),(1524,120960776314949),(1525,16712081577),(1526,990910679573168328),(1527,16711876801),(1528,16644784332),(1529,38387305919409498479984711),(1530,69827377340452),(1531,1148554809278390441),(1532,136904298913961),(1534,215510050996295),(1535,1121518367436087494),(1536,176480005865580),(1537,136902688120985),(1538,96722035391356624940957705),(1539,1441205211435089951),(1540,1715938536156971058),(1541,117111478845593),(1542,136903560339608),(1543,210560839303216),(1544,1139531116745236680),(1545,14497259720),(1546,136905372541081),(1547,89464679944441726964629529),(1549,139103322153148),(1550,35667370426250221259997254),(1551,2576170576490284032236265043787782),(1552,136904298897592),(1553,4259615215139179625607818890244983145778774022),(1554,1607849945540124742),(1555,136905372655817),(1556,1878119806164508794),(1557,1121518367436087496),(1558,1711436586065551445),(1559,136903493492905),(1560,16711753897),(1562,486439342995816516),(1564,136903493492929),(1566,131957033074761),(1567,103669742927466745676988457),(1568,1612353545167495235),(1569,9187559540725326028968),(1570,14647043595235762790406),(1571,11806353092076257017881),(1572,34155733495842075348115481),(1574,77077802087504844316606496),(1575,35667481138244808241365040),(1576,35667370426242523738980420),(1577,12618104422856248696902),(1580,16711884999),(1581,12987016787982039982112),(1582,1139534415280120008),(1583,136905372639433),(1585,23892369516),(1586,208915733127281),(1587,240189082819596848264240037894),(1588,27985322029),(1590,11806425167262682259481),(1591,13208440776058034905161),(1595,1612358493171146822),(1597,21542428708),(1598,117658213859413),(1599,8458074326608384429768275283615750),(1600,195721459277865),(1602,14648101939496913936390),(1603,4612172460518827106333),(1605,563017031214563376),(1606,1724931987959431193),(1607,111225861386506744732852297),(1609,314474553264218049226805329945),(1610,2576145827663652890332513010057222),(1611,208915598811243),(1612,1121513418694000809),(1613,69827377856553),(1614,14765695045),(1615,136904835653801),(1617,1769950940862922756),(1618,162730942472230),(1620,940927521757036670854409461766),(1622,208915598762029),(1623,136903963369685),(1624,1121523864994226360),(1625,229256563367977),(1628,195720318058537),(1630,118211795796121),(1631,980554900165229981190756499462),(1632,16980476117),(1636,25390246441303524050518020),(1637,7140254967139149950700523096711237),(1639,208927879831597),(1640,23891681325),(1642,119860458913820),(1643,1711437685778554909),(1644,4612235510914549817373),(1645,14228324381),(1646,127555698237585),(1647,28253716516),(1649,103915459944506),(1650,1715941284600668198),(1651,210565000568877),(1652,139100973129885),(1653,195721459277860),(1654,140203907358895),(1655,869298094726381744),(1657,123315045777661242748026946),(1658,69827377897508),(1659,864785694039261233),(1660,7822284272946888998961),(1662,17114292408),(1663,563017031214391337),(1666,12953542840),(1668,12101528030949210136644),(1669,14362804249),(1670,68727664943140),(1671,37783101291036415141134358),(1673,17114267823),(1674,1148535565274251415),(1675,37783101313559911037378585),(1676,563009333559468105),(1678,12987512183940916576288),(1679,1148548761897353430),(1680,7895891067320796766232),(1681,7896075762185391144988),(1682,140203840487598),(1683,9408708775686396313757),(1684,36876591321705837538721814),(1685,17114710203),(1687,1507487),(1689,32039854985041848588976134),(1690,119697676230361337695944770),(1693,139648178249752),(1694,12986944727637813633041),(1695,552159645417589406302116479056),(1696,4685981958111478079561),(1697,136903627808937),(1698,9372067508911399936200),(1699,4686035998008269864989),(1700,1139540461855711389),(1701,572019281995890733),(1702,2892085),(1703,106115489931421),(1705,136902688047273),(1706,9372085521659903320190),(1710,534845713204154156849660764196),(1711,628941550188760278300670296222),(1712,1531345375045763140),(1714,12953542825),(1716,139104060399829),(1717,1711436586065731629),(1718,1121528812662235320),(1719,136905372663977),(1721,63140905975317496875534738511374712838),(1722,17114579007),(1723,208915598680141),(1725,16711876777),(1726,13540261456164526620678),(1727,139104865722581),(1729,140200686092475),(1730,21103786607843360405955800021114101766),(1733,9372067513853228417064),(1734,16980222140),(1737,58033125323457012657889344),(1740,139102516633757),(1741,14093884498192760496190),(1743,8855446054062535483441),(1746,138555110064237),(1747,131952670539813),(1749,7248166953),(1750,572025879736934448),(1751,23958347812),(1752,4685981960860659482665),(1753,16711688379),(1754,16644243541),(1757,16711868569),(1759,7248240681),(1761,11068532868722635128873),(1763,7248166957),(1764,7248240685),(1765,29058621476),(1766,7248240676),(1767,15905284141),(1769,136905372311721),(1770,1441221704109482016),(1771,139104060186811),(1772,11611119674),(1774,1148541614467752134),(1778,65289853135182405844058144),(1779,12953551035),(1780,139648446742553),(1781,1711436585461579853),(1782,18776927631838753573214317580159860740),(1783,139652204838937),(1784,1144051206965936168),(1785,28683330110119763132729663893048109453856804585478),(1786,136903627808861),(1787,12987503176741796053024),(1789,4685981937218206638116),(1790,109961632456776),(1791,117659287871532),(1792,8855410050009360474152),(1793,1121519464933490752),(1794,16644751479),(1796,76169705905361606656303176),(1798,11806425167262682292249),(1799,229253879242793),(1800,139102985273385),(1802,864793943328948268),(1803,10330460425648139870216),(1805,139104865657020),(1807,1139527265568399444),(1808,170161456154991821848764016833254897426438),(1809,116561654906905),(1810,1139527264494059564),(1811,1139527259594784796),(1812,7583711277),(1813,16644276249),(1814,1261090910939324424),(1817,9408956494008813142102),(1819,136354543149269),(1826,1441187617906696224),(1830,900805693220118556),(1834,1860056473011896379),(1836,1135009920971669548),(1837,12618536786564498595907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb43f880470fe5 0x1e3a011c0410046 0x2d1a1b6c283156a 0x1e4442787ad0306) (w 0x24c2d941838506 0x2bc277c67b08cf 0x1794475850d082e 0x60c0a884550dd6)) (q (w 0x1594000861705ea 0x1ad418b8a1a8307 0x2e9c26a870b13a6 0x23ac20b840909de) (w 0x21340a88455015e 0xa342b280010306 0x54455341838516 0x1594599881b0e32))) (q (q (w 0xdb420781828a17 0x142c14182890f9a 0x8120c1c0410002 0x114444f89b3174e) (w 0x21044568c930ca2 0x61c00087f10e5e 0x213c6e987ac840b 0x814023836f0f22)) (q (w 0x6140c3850b0306 0x8e02080010046 0x2ecc06383170b9d 0x54432885ef0d5e) (w 0x1adc5f286068307 0x31fc69a8ba7030e 0x8e40558183113e 0xa0c146828b082e)))) (q (q (q (w 0x54422a804711d6 0x1ca440288070492 0x8c3c387ff0fd6 0x15940208001076e) (w 0x2ba431b4015802a 0x60e27a85408047 0x8161248d0b0081 0x1c7c3ba86df028d)) (q (w 0x2dca0a3c09b11f6 0x5fc0a382d70dbe 0x10dc5f441478082 0x51c599876b1622) (w 0x26c1e485650002 0xf24294804102fe 0x16346a280410136 0xe8c202840c828f))) (q (q (w 0x26c2d4845e8473 0xf2411c8187030a 0x190464240ed81da 0x25440fb870d0b72) (w 0x1f340768d448473 0x51c020858d0512 0x1594614871281db 0x165c2268c2a828f)) (q (w 0xf242b28001028e 0x560d1801501da 0x1dea076c3db0745 0x51e020809b0d66) (w 0x1dec50281f11cb1 0x1dc04d87cd02fe 0x9c0a3885302a2 0x203c02081a302fe))))) (q (q (q (q (w 0x9244824147802a 0x51c3cc836d8182 0x5602081a3002a 0x2344401888f03e5) (w 0x32120a3c06703fa 0xdbe58a81a395ce 0xede32c86411746 0x2752207c00100d1)) (q (w 0x253c08d83fb0126 0x227c12d8a511366 0x193c328864311c2 0x8ac14480010aca) (w 0x142e26384ac88bf 0x15943278ae908bd 0x117e04d822b0002 0x19640568d330759))) (q (q (w 0xeb601382bf13be 0x1302288c649074d 0xa0c311451d82f6 0x5402080c1056e) (w 0x14e604d88bc8a53 0x21942948ba50f66 0x14a602080150f2e 0x19041628c8511d1)) (q (w 0x61438682390cb2 0x1626145828d12a2 0x1de41df818517e9 0x5443280410136) (w 0x8e432c8b90877f 0x614450870d03ce 0xfcc1d6423992a2 0x227c5288ba7151a)))) (q (q (q (w 0xafc327865111c2 0x16344238af30512 0xeb641387370082 0x36c04d80e50fb1) (w 0x209c3fc817f0142 0x20343cb80410aca 0x1f3423b801510ca 0x26dc2ca43f3877e)) (q (w 0x73643c81d3039a 0x33d40f781871435 0x2d7c15e814d039a 0x117c11582391baa) (w 0x163e14485650002 0xefc3e683f3031e 0x1fe439b882710ca 0x2d21f9c0150082))) (q (q (w 0x10240438ba1134e 0x26cc54685e909ce 0x190c470889f1a6a 0x277c1d5864f0ca2) (w 0xa241d686bd115a 0x209c3fc85290f9a 0x21440a888650aca 0x1043cb802707e6)) (q (w 0x1f32043c015101a 0x1fe402083bf0b1e 0x5443288270e6e 0x1dba00ac087031e) (w 0xadc04d8069064a 0x3172043c0d10b1a 0x404380b587b6 0x9c582851c875b)))))) (q (q (q (q (q (w 0xa0c67483ad0f22 0x237401384c0875b 0x33a41d68151030a 0x26c3b443ad8506) (w 0xeb41f9cce9077f 0x4b411f43ad8506 0x4043412d84c2 0x26c05a8772810f)) (q (w 0x14a604d87708983 0x26c62481c70d1d 0x190448889448b1f 0x1e5462d86b90cb2) (w 0x1d7c3bf8271124e 0x2bc2c787890f0a 0x13040a8852908aa 0xfcc000808719d2))) (q (q (w 0xa2c1468283075a 0xeb605a8790815f 0x147441085f90f51 0x5fc0138143028e) (w 0x344192878d0ede 0x163415b800100d2 0xf2462e8d44828f 0x2bc0a3858d07e7)) (q (w 0x3441f98802828f 0x163405781470002 0x2fe403440af9562 0x51e2c682b70002) (w 0x1f32260c2491319 0x540208289015e 0x187c06a81c6815f 0x9c15f86530136)))) (q (q (q (w 0x161c04d83608b1f 0x247458288dd0b1e 0xefc04380b5072e 0x21e0438397123a) (w 0x20e205ac605106d 0x1bda035c06b01a2 0xe221dfc1f11402 0x124c1d483450102)) (q (w 0x23842cb844d092e 0x10d41ed82c30c9e 0xea41bd82ee8587 0x23842cb844d0926) (w 0xbbe21a83db0c9e 0x165a1a2c91b00d5 0x4e424b844d181e 0xf6c2b881fd0586))) (q (q (w 0x19fc44242c3886a 0x15c41618da700ee 0x41a2843507b6 0xd161ed89588587) (w 0x406882c30f1a 0x194c30f8a388587 0xe2601381fd170e 0x213c6d3815100ed)) (q (w 0xdac22a85328753 0xea41c4878f0f22 0x2cc41b942c38586 0xdce2ba80c10136) (w 0xbbe2b882ef057d 0x1c6c1c4c6411165 0x4e424b844d0b2e 0xdcc1ed843505de))))) (q (q (q (q (w 0x40688571010e 0x22ca177c4770586 0x1a21b9c17f1632 0x18e4459458f8b1a) (w 0x2f2c3d645a98ca2 0x12d40a88b050a0a 0xeb2161c2c305de 0x323458442ef88ee)) (q (w 0x1e341778791075b 0x406882c30f1e 0x1c3c47c88068587 0x1e1c402880302fe) (w 0x1f3400080d10586 0x2bc00a8041010e 0x200c033880a810f 0x21c2618bce8587))) (q (q (w 0x11444da8c9485df 0xb8424f868908b2 0x195450187030c36 0x311c0a8836b13fe) (w 0x7f439687ef106a 0xb0c410802700ce 0xdca161c58d07e6 0xbbc16143f3804e)) (q (w 0x10404380af002a 0xbbe07d88028587 0xefc3d482711029 0x4068876f0286) (w 0xefe0138575064a 0x132404883fd1a65 0x221c4d4825b094e 0x26f431b863d0c86)))) (q (q (q (w 0x5fc459822b1b7e 0x1f342b8872d1026 0x2bc00a82ef077e 0x40688c5d0082) (w 0x21c1e782fd1392 0xb0e00a82c30a32 0xadc17ec0010b1d 0xb0c6a282c3077f)) (q (w 0x1e32161c0870b1a 0xf3c00080d118ba 0x46a2806887fb 0x163415b82c307fa) (w 0x20da043c087002a 0x1cb44cd86d118de 0xb0e18687ef1026 0x1f3418685710169))) (q (q (w 0x20cc161876f064a 0xadc00080d10b1e 0xbbc04380af002a 0x3032057c087028e) (w 0x81404340b58182 0xb0e1b58532828f 0x2bc0a38bf90981 0x21e00a858d010e)) (q (w 0x21aa057cb2117c5 0x128a0a3c18518f6 0x194c12c82bd036a 0x18f443e8643110e) (w 0x1ecc0c288850c6e 0x5404d877904f6 0x15c41448041010e 0xa240a342ef8456))))))) (q (q (q (q (q (q (w 0xc9614483ac828f 0x10400a82731c55 0xbbc3e643ad810e 0x2c0403442ef875a) (w 0x400a858d056e 0x386a034c2ef010e 0x5403482ef010e 0xc6c5cc8aee802b)) (q (w 0x19641db8b8480d3 0xbbe30b8836810f 0x1cb42fb870d010e 0x406887ef1026) (w 0x8044a240878aca 0x1dfc2c4818c8637 0x1e1404d875f04de 0x63652687890e42))) (q (q (w 0xeb64d48b8d0b29 0x176432188e10c4e 0xaf4270870103de 0x1c8422f85f716be) (w 0x8ac0d98a4d0f12 0x6343e6827f0512 0x10400082b70aca 0x1ed419a885a831b)) (q (w 0x26c3e6877b04de 0x6343cc817f1bf6 0x26c210418d8082 0x1fdc39a88230b12) (w 0x26c11c842087fb 0x1fdc39a882307fa 0x2e9c1fb8cf287fb 0x190c383825b1366)))) (q (q (q (w 0x2d7c31b887d0b7a 0x22cc31d8ba3175e 0x1f34144822b08be 0x1e546d3856507fa) (w 0x21843fb87351046 0x1040608ad1031a 0x68c57843fd802a 0x190c47083ac8843)) (q (w 0x159400085f70e02 0x28dc1fe43ad8456 0x24f459743fd802a 0x34402082b7106e) (w 0x1dd225ac3fd0002 0x130604d81c7022e 0x51c3d744e184e6 0x26c511406980d2))) (q (q (w 0x1a413d83450a32 0xff402084e10f9a 0x1a600a8a37096a 0x30456888f51071) (w 0xff400080d10082 0x28dc034801507ca 0xbbc41e4069802a 0x12f44ab818f00ce)) (q (w 0x3420c6c015031a 0xbbe2c6883d1002 0x1c921a2c069077d 0x9bc3d043fd8ca2) (w 0x248472244b58ece 0x9bc0d487cc89c3 0x139c3d6877301ca 0x5fc64d8bdb0136))))) (q (q (q (q (w 0x1043c887f31036 0x1c3458740e58aca 0x1c7c1db85058746 0x1c345d18d728a67) (w 0x1c8c63f83b70ca2 0x26c25a853304de 0xa342b2808f02fe 0x9bc3b5428b8516)) (q (w 0x17c45b3428d8f4a 0x22b4328865318fe 0x26c25a828d0516 0x23c0bf80770f9a) (w 0xf7c02081510aca 0x9bc46e408f802a 0xa242c487cd0efe 0x1e1439087890082))) (q (q (w 0x1d7c671877e8517 0x22b404d823908be 0x1e2439087850516 0xd141cb80e5011e) (w 0xc8a047c0690082 0x194400d892d15ee 0x3960bf8e450a3a 0x9bc145c09b0ef5)) (q (w 0xb740c9428d8f6a 0x39428e82f3074a 0x216c14680011c8a 0x5fc25b80770f9a) (w 0x214c3cc886102a2 0x1041a283df011e 0x23e0c68069002a 0x1cc43f983b70841)))) (q (q (q (w 0x1c3432087911082 0x159438088e11666 0x255c1a240e58002 0x54047818d897a) (w 0x24940e387cc811f 0x367c4268dfb0136 0x5402084b7109e 0x1a43c8817f011e)) (q (w 0x26c3bb41938ab2 0xc8e13984c1051b 0xc8c3e6832511b1 0x9c43bf43b78082) (w 0x1e5419281170f9a 0x12dc1db878f0f26 0xf7c0c9808f0082 0xf7c2ac8015068a))) (q (q (w 0x540c68015068a 0x6341e98192831b 0xc8c0204193802a 0x2d3445987928647) (w 0x193c32888e10c72 0x1f3414483a9115a 0x317c0c980410646 0x23c15b806905fa)) (q (w 0x6341e98955002a 0x21c0354069802a 0x10400a80c115a2 0xc4c1d1406b85de) (w 0x2b441f285f3149a 0x104060806b010f 0x45c42d406b802a 0x1f343bd81c50f6a)))))) (q (q (q (q (q (w 0x1040bf8dfb0136 0x1040608ad110c2 0x1ae0358799002a 0x17ec63f83fd0aa5) (w 0x205c3f8872f1082 0x2a32047c17f0aca 0x3792072c0e50dbe 0x23c072815108aa)) (q (w 0x102047c5650082 0x1fc422d40e581ca 0x23c0728047102e 0xefc1ef804102fe) (w 0x1e2047c01500d6 0x11c3e68d470b12 0x1e3c0a8832508aa 0x1e2439087850f22))) (q (q (w 0x11e0358041011e 0x26c03cc76d0745 0xf7c00080d10082 0x1ac0238015077e) (w 0x2e8c1b782bc808f 0x150432a863d03ca 0x13341bf84b713ea 0x1045268c9b1072)) (q (w 0x1fbc3968813002a 0x541e9800101a2 0x11c00080d10f1a 0x5402080c1010e) (w 0x21e2c88bfe80d7 0x1fcc40d80730a09 0x64420640738e62 0x2ecc15585510966)))) (q (q (q (w 0x1c0438688930cb2 0xbcc0398cd70836 0xa0c14487cd010e 0x1042c680730d7a) (w 0xefc00a83d300d2 0x1a942998e2080e7 0x1dcc3b3876b0e3e 0xefc2b283d300e6)) (q (w 0x1ac5828015008e 0x1ce02088dd0082 0x18841e98a1f0745 0x1ac1df8073002a) (w 0xa2c020406b808e 0x3dc03c407380d6 0x34441e83d300e6 0x1ac00a80470002))) (q (q (w 0x1ae1768332808f 0x3ec04d8b310b0d 0x1a402084771836 0x1e61df8073808e) (w 0xa0c144812d0f99 0x2f0a043c0410182 0x26c3e687730886 0x5fc3d684cd1bf6)) (q (w 0x367c42681171b62 0x2a2a047c041109e 0x2b8c0bf801d166e 0x39649487f11086) (w 0x5fc2b6801d1515 0x24a407289891cb6 0x2384496861f0d12 0x194432986550d32))))) (q (q (q (q (w 0x1040fe8c470c9e 0x39600080150606 0x21146d38455116d 0xe5c047815101ca) (w 0x32344dc40e58082 0x1e443c787930f2a 0x104034808701ca 0x54023807918be)) (q (w 0xa24318408780e6 0x29fc09740e58506 0x162c0e284fa822f 0x45e08b84430c42) (w 0xea40fe85a9188d 0x39404781170f9a 0x309c03c83df00d2 0x1cc00a8047010e))) (q (q (w 0x231c57c408f8082 0x5407281170f9a 0x1e443c9879502a2 0x1cc0348041011e) (w 0x540238c2707be 0x814023c079010e 0x11e00a804715be 0x11c41d80a10081)) (q (w 0x1ce2c4823880d3 0xa2403cc5390f99 0x209c43280730f66 0x11c02087f90e6e) (w 0x23845dc8494810f 0x22cc03b86370272 0xdfc21b81c50f9a 0x293404d885f0ef2)))) (q (q (q (w 0x5403483d902fe 0x219403987b30002 0x1043fc8737104e 0xeb2047c087008e) (w 0x1cc0f78b8f0c4e 0xaf415f87f90e6e 0x104023882708be 0xaf45af814d039a)) (q (w 0x1f3422f822b057e 0x23c04d8779038a 0x1ecc0008565010e 0x1cdc413886500e6) (w 0x23e02380410ff2 0xafc35e845f126d 0x1fe403987b3010e 0x54443288270e6e))) (q (q (w 0x104023808f10a2 0x21e16e84a480e7 0xfb2047c09b0081 0x9ec3e687b3028e) (w 0xf64039804704e6 0x1de4580801500d2 0x560398047011e 0x1dc072cd990f99)) (q (w 0x1a40478779030a 0x2144020815100e6 0x1eca00ac047002a 0x1de43d38015162e) (w 0xe5c2ba8047011e 0xcca00ac07300d2 0x29c2d9404189e2 0x1a62b48c2c808f)))))))) (q (q (q (q (q (q (q (w 0x15fa039c41d1bd5 0x774291407789da 0x1de20e8076811f 0x99c08bc4031215) (w 0x24ea097c5a5025b 0x51e2d285a308d2 0x6361ab8c53102d 0x270c0c9c4b90a81)) (q (w 0x8161248d12839b 0x60e1be821d0305 0x214a10ec4db11e5 0x160a11cc77b0876) (w 0x2fc11f42898a5a 0xcca145c469017f 0x3634199404b8096 0x145a155c587155a))) (q (q (w 0x12f41f742ed840a 0xbbe124855b0aba 0xbf627884450b05 0x6f2189c2731535) (w 0x34540274323830a 0xd166df87d0864b 0xdbe0e281850f6d 0x15e21d4c4451aa9)) (q (w 0x32cc32843ad914e 0xefe36284a4876f 0x2121f6c4b70ab5 0x1134161403b8076) (w 0xb0e0c289f6810b 0x1eb2155c2ad0555 0x256c19043fd94de 0x51e5348146881b)))) (q (q (q (w 0x10762328a451315 0x21ca210c8f1057d 0x1f3221dc05f055e 0x45c2d2445b8626) (w 0x117e0c385b2822f 0x12e443084e91b8d 0x20e4610884e892b 0x13062748a60896b)) (q (w 0x105c204856709dd 0x13ee47989d3013e 0x274c31c854b1169 0x13a470681f90ca2) (w 0x15fc20b84ee8a0b 0x145e2b484ef995a 0x149c2b483390845 0x227c3448579192e))) (q (q (w 0x23cc16286510caa 0x227c04f84ee8673 0x38344e986510ad2 0x2ea2211c4e303f2) (w 0x79c32186590222 0x274c380870d03ee 0x13be115856b0af2 0x31c24283090059)) (q (w 0x1a642e386b5076a 0xb6380870d0e16 0x172401685170af1 0x2c8450d85ab08ae) (w 0x79c000809f0126 0x54427d815103ee 0x19ec2b48998805b 0x13ee27f8a088613))))) (q (q (q (q (w 0xaf40dc81d511d1 0x1c3432c862f058a 0x6142748ccf190a 0x15ac4d888848a2f) (w 0x289c66745278f9a 0x13a4445818509d2 0x14e64328533830a 0x37343e645538f66)) (q (w 0x110c30181850626 0x28441d87b30aa6 0x6144c08d0c8aa7 0x20f444880a11072) (w 0x16262a982490142 0x21143fb88230059 0x203a2c7c8610e6a 0x222c28b45918896))) (q (q (w 0x206c39881f9030a 0x28442984b50fe6 0x162412488911842 0x1b7c51444b58aa6) (w 0x6141e48cb1092a 0x125612488610b1e 0x1a240fc85050b21 0x12d424a8e0d0caa)) (q (w 0x162412488911932 0x137c43044958aa6 0x92424a889109d2 0x1acc3c644958aa6) (w 0x26046f244b58142 0xab41e485a5089a 0x13bc01687cd0f1e 0x147c25a879102a2)))) (q (q (q (w 0x1e243c2872109d2 0x28424a878d0f32 0x2b4687402d8aa6 0x1a0430c88810316) (w 0x142428082e505c2 0xbd437589071616 0x1c8c3d78d430f56 0x1eb41b587a50f42)) (q (w 0x1ec464c87a31842 0x43bf82491122 0x1ed405085530f52 0x22443d884db005a) (w 0xb43da877f0492 0x36bc668402d8aa6 0x1256186818b830a 0x12542218dcf0b05))) (q (q (w 0xa0c04244958142 0x13fc042c5a30b42 0x13341b582f5120e 0x42c187ad0f56) (w 0x1e8c2218c211212 0x12543d487b10f5e 0x9245f5855b097a 0x125618987cd0142)) (q (w 0x160c266851f14e1 0x12543c684430456 0x154c01683130f9a 0x38cc41d402d8142) (w 0xf3671b83cc892b 0x12d641a83c91081 0x13be1b58a911899 0x20ec24a83cd05fd)))))) (q (q (q (q (q (w 0xb471543cd8756 0x14160508b2e892b 0x92446e4509805a 0xb424a85091212) (w 0x145e2168b568a13 0x12522a9c4db1a2d 0x237205ac509016a 0x682016c0b5005a)) (q (w 0x2ea205accdd040e 0x209c39b8b7700c2 0x1f3414382850ff2 0x5da0d0c02d038a) (w 0x15e42648089013e 0x227c12c825b129e 0xafc32786510c86 0xf3442881510342))) (q (q (w 0x1fe441387370142 0x7143e6822b0ad6 0x3d40824177805a 0x2b14234804901eb) (w 0x16940a3843710ea 0x4120d0c5a30a2a 0x4c40958bf1009a 0x190c12e412b88da)) (q (w 0x17fc264864f01d6 0x17744808bb313a6 0x4ac02f806110f2 0x23ac2028409082e) (w 0x113404981a110a2 0x6cc2d185a50a2a 0x20ec3fc88270e6e 0x8ac2b585190142)))) (q (q (q (w 0x1f3414382850506 0x3ae0168779038a 0x1932095c28b0b49 0x132404483f7013e) (w 0x96412d894f0af2 0x193c3288643113e 0x226115856b057e 0x167c2318a8717e1)) (q (w 0x4ac0a3816b1132 0x3ac044412b886e 0x5dc095885102a2 0x3043bc81c50f9a) (w 0x20ec3fc88270e6e 0x219404d802d0142 0xce4100888c81d7 0x1fe441387371b4a))) (q (q (w 0x168c43284ff10be 0x23ba095c47701ee 0x2144446891106e2 0xa1c04f80930256) (w 0x1cdc0e287cd050a 0x217c05087f9104e 0x38ac14185a5089a 0x1fe404f84668257)) (q (w 0x7143e6828511d2 0x50c3bc88270e6e 0x22403c412b8256 0x21943fc88270e6e) (w 0x1e601680eb0256 0x11a45f8804d01e9 0xaf207acac50b4a 0x27c321864f1bda))))) (q (q (q (q (w 0x12453480f4828f 0x51c12d80df020a 0x7143e6856b0456 0x5443bc8851086e) (w 0x4e40a1813d029a 0x3ac42f812b00f2 0x209c39b802d10ca 0x1e6050883b0ff2)) (q (w 0x38aa06fcd7f0b05 0x20ec01680790c1e 0x80450d40798142 0x3ae3868659058a) (w 0x22207ac4f717e1 0x2fdc41a815111b6 0x9243f7872d1026 0x23fc03c80a10f1a))) (q (q (w 0xb43b781c50f9a 0x304050878d0492 0x30441e8cdb00f2 0x106c4fe412b8142) (w 0x113464f8bfe827b 0xdb409541479962 0x2e9c5f2414d80f2 0x105c364889f0c0e)) (q (w 0x113427f88eb095a 0x54400085a50b46 0xb40e288dc82ef 0x1b4425641a1829a) (w 0xa2e6fa88ea840f 0x2ffc3c8844d02a2 0x15ac61382ff1bba 0x4ac03c81a10f9a)))) (q (q (q (w 0x37b219cc14d0f32 0x16cc3c8838f1222 0x1e2404f809311f6 0x19645af87210f0a) (w 0xdb62b585f70e1a 0x27ec16282850635 0x2d7c1b6875f0286 0x17dc38686590c82)) (q (w 0x4ac1e483390f2a 0x1c843c2878900f2 0x1e640d087cd0ad6 0x3b40954143829a) (w 0x3b6095843700f2 0x1e4c3c382f502ed 0x5de390878918be 0x5dc3ca80eb0bed))) (q (q (w 0x15ac39087850f12 0xa1414381510456 0x54404f80890506 0x1e443c487210f0a) (w 0x6843e6878f01da 0x1e4095814d0f32 0x2260a688dd0286 0x3ae0508e1f0a09)) (q (w 0xc542c3842d16f5 0x2fac14640ed84e2 0xb403c80eb0c1e 0x9c4155412b8112) (w 0x127c6e586d08287 0x13fc4838c51095a 0x39343b4808506d6 0x1ab2042c0010eea))))))) (q (q (q (q (q (q (w 0x26c042414d8d8e 0x50c3e68529168e 0x9246108c991212 0xb4075860f0256) (w 0x237203cc0790112 0x22403c878d0c1e 0xeca03cc0a1005a 0x22fa042c2d905b6)) (q (w 0x35f42894089811a 0x44c70b408d86b6 0x21a400a87e681d7 0x3432095c2ad052e) (w 0x32b44cc41778ad6 0x9c66c987d48343 0x164c2cc81d1183d 0xaae19784fc851b))) (q (q (w 0x1f7216dc3c9073d 0x75c2ca431b9a82 0x1d920ebc28f04b2 0x28404d87db0886) (w 0x20fc050875c8673 0x1e43ac436d802a 0x22604480a88767 0x22d2054c14b0589)) (q (w 0x46c2cb43cd8456 0x182a1fbc29104b6 0x11541da44678226 0x12560a884ee876b) (w 0x127e2b384d50aed 0x13be0ff81ed1201 0x1fa20a2c1451a8d 0x309458d440f881e)))) (q (q (q (w 0xfac03844fd8002 0x1c2282c55907be 0x14263ee83c907ae 0xf0c5a58189015d) (w 0x221c26a84e70966 0x222c34c88930ce6 0x431b863f0c7a 0x38543b2452985ea)) (q (w 0x28a404d87b909d2 0x1f4c29482310456 0x1f7c3ea87270fae 0x54c3dc45298e8a) (w 0x8c4115809b0672 0x131c1b380ae82a7 0xc3c2518b4b0312 0x221c25984ad0786))) (q (q (w 0x18f434c88930ce6 0xbd400086370c7e 0x13545ec40af804e 0x14a420b84091102) (w 0x54c2a5809f0fce 0x1d1405780930462 0x142439387d70fa6 0x1f7c28287d50ab2)) (q (w 0x54e125855a815f 0xf6c03840af815e 0x5fc2ac80af07d2 0x25da057c7e100e3) (w 0xce648487db0142 0x1e0c3f184b700e1 0x19b401840718fc2 0xb7c70780cf075e))))) (q (q (q (q (w 0x1f6c3ef838b05c6 0x5fc00083e307d2 0x29040cc403185ea 0xc447f45059052) (w 0x1f843c183390fba 0x2fac038855d0faa 0x1c612480318fc6 0x1f6a057c557015d)) (q (w 0x156425b80a11826 0xc412587450fc6 0x1c43c18031015e 0x1c64c08a2c8063) (w 0x117414380e70bb5 0xbdc2eb8b8f1642 0x198c28984ad06ae 0x197432f86610cb6))) (q (q (w 0x840c48cc905d6 0x740cb833d05ae 0x129c3228a3917ce 0x8ac0008dab19a2) (w 0x18dc449887d030a 0xf3431e88870b86 0x760f883f30142 0x212c4338d430f35)) (q (w 0x2be0508079107e 0x13ac0de833f0949 0xbae5aa859c81cf 0xce641c82511121) (w 0xe445f28d330b61 0x283419c433f8726 0x366c18c87128673 0x117650788388633)))) (q (q (q (w 0x12965e884e91291 0x245c1f483851abd 0x9d414f82a10892 0x94453e82d505a6) (w 0x29da284c21b1b76 0x5cc4e382d3070a 0x1dbc18c883507d2 0xc666dd883304a2)) (q (w 0x142418c816517bd 0x20f42c682510436 0x14266738d9a8633 0x20d2294ca7705a5) (w 0xc643d4850913d2 0xc666dd8833107a 0x2aba1a3c347070d 0x245c1c3c0b70542))) (q (q (w 0x14f42c082cc8b13 0xd1c2c48211053e 0xed46998c3e868f 0xfc404a80d30156) (w 0x14f43b7844700fa 0xb5454f858104f2 0x14341a3816f044a 0x1e34396881309fe)) (q (w 0x200c41b82f50002 0x375c3e1407d906a 0x13f417584cd0ae2 0x8ac70840d38002) (w 0x161c13687c3068f 0x1154069878d00fa 0x279c41b883505ea 0x1e3412888030632)))))) (q (q (q (q (q (w 0x247a03ecdbb1066 0x94403e80d3896e 0x298c67689ae80fb 0x1f441f8b230a62) (w 0xce422e8a0f04a2 0x384071871080fb 0x38e2b8825b1352 0xb54166816f0531)) (q (w 0xc660008e5482df 0x19ea19cc4031415 0x1de656807700d2 0x29c21dac0310fc9) (w 0x33f2223c4df02f2 0x117c642445d8496 0x163e0e287c88b13 0x182a2c8ca9b10b9))) (q (q (w 0x65c0ce811303b2 0x165e3128659057a 0x157a2cec0790ea9 0x12f42ce83eb04a6) (w 0x21722d5c85d0f26 0x21b22d8c01500f2 0x8da2e4c247112e 0x172410a85cf94d2)) (q (w 0x12a42c14215848e 0x175e39588428953 0x29aa043c4cd010d 0x176e16a82cf0542) (w 0x130a2f2c2110599 0x27ac42145e787d6 0x21e40d185b88bd3 0x164600a85908be7)))) (q (q (q (w 0x40c00a86d510b9 0x297c35741038b22 0x29622c8c41308fa 0x261442d8591089a) (w 0x20dc00a885d0206 0x164641b82e306ca 0x21642c88c151011 0x164641b80a10eaa)) (q (w 0x207c3fa87330f75 0x2024081898510b6 0x20dc0508755182a 0x85c3d745f990b2) (w 0x15fc26684e90a82 0xe2c1ce86910e0e 0xcb42a3884305c6 0x305440485f90f26))) (q (q (w 0x261442d84130b22 0x20dc05087550206 0x1672081c8590a32 0x6822a3c18f141a) (w 0x227c45c81a30a96 0x1ebc5da86510c72 0x1fd43998755038a 0x1e4c6cc885b103e)) (q (w 0x5442e81030a8e 0x2164081889d10b2 0x68644e88588207 0x1c940888b5d13c1) (w 0x190c2fa8653018e 0x15ac31b863f10fa 0x8ac0a88093013e 0x1d5401388b10b23))))) (q (q (q (q (w 0x1fd4307885b0342 0x40c3e4822b103e 0x151c3c98c5f1012 0x167642c801510ba) (w 0x40c3e483f30ea9 0x1ebc0f88c5f1012 0x21742a387930b3a 0x6860d08859002a)) (q (w 0x151e0bf8b2d1109 0xcb425b87931012 0x40c3e488590a32 0x2162081c1a1106e) (w 0x20dc050875502a6 0x14a081c1030342 0x40c09140538e4a 0x26c44e875482a7))) (q (q (w 0x54c41b81030eea 0x8ac12e410390b2 0x6865f5885882a7 0x1f8205ec96d0179) (w 0x1d52196c1030486 0x33bc196c32d0136 0x16763ba81030fc2 0x844167812504c5)) (q (w 0x40c3f089bf0536 0x4963ba859d065a 0x5fc514888b1171 0x13a420d81a10f26) (w 0x9b4134885b0f5e 0x40c3f08775024a 0xa6e12880d2824b 0x2b22196c2250531)))) (q (q (q (w 0x1676135822502d2 0x40c3f081251176 0x17ee2788d488bf3 0x844166824510b1) (w 0x167414c826b0bf2 0x49608187e1024a 0x846167832d05a9 0x5a455982990bc9)) (q (w 0x1e4a108c26b0422 0x1f82196c1a117a2 0xf0a2cec1031782 0x35cc333831705f6) (w 0x167442e84e51a6a 0x9c51c8199039e 0x207c3fa87330eaa 0x19cc31b88e10002))) (q (q (w 0xcb43d785c30d6a 0x18f4443887d0e0e 0x5fc11582310c7e 0x6662b581a10f26) (w 0xbee0b2825105a9 0x1ebc10d82750332 0x221c08187e1065a 0x1f2411582310c7a)) (q (w 0x6843c9817f024a 0x66462f88088333 0x40c3f0897b10b6 0x104c5e982308333) (w 0x8ac0d0879302fe 0x66441b81250f92 0x9e42fd8ace824b 0x1f84092885b0333))))))))) (q (q (q (q (q (q (q (q (w 0x20da081c8590206 0x26c0528755113a 0x40e42c81030eea 0x16c2092c26d0b0d) (w 0x686081885718da 0x210a062c4e30189 0x914595432d954a 0xb3c10c82988787)) (q (w 0xbc2e7421985aa 0x7f4054459d848e 0xa14107894e8b9f 0x52c09e420f850e) (w 0x16ae0bf85aa827b 0x1e4c2f2c17f00e1 0x8c414380528bf3 0x19643208b85012e))) (q (q (w 0x104c4a745fb8456 0x1f840fe83728c07 0x1eba1b9c10310ae 0x3342ae46058962) (w 0x92c1b987c912ce 0x16743c9801b10b2 0x3360008477003e 0xfac06e81390439)) (q (w 0x17ec3868602843b 0x52c3ba84b10f92 0xdac06287af133e 0x1ccc0fe821d1012) (w 0x40c42b881f0fea 0x104c06688590496 0x138c30243738fc2 0x215c301857f0f92)))) (q (q (q (w 0x21ba2fdc4130206 0xe2c2fd87070d22 0x3743ba83d71086 0x92c4cf81390296) (w 0x1f8420980cd10b2 0x25aa302c10310ae 0x1ad4115856b1be6 0x1c0438587c90c86)) (q (w 0x1fd439985fb0962 0xdac3f08097103e 0x40c42b860519ee 0x7944e044b18246) (w 0x1e4c2588809043a 0x40c42b841306e6 0x33442c824b0fc2 0x87613d8122819b))) (q (q (w 0x14ac371892d0585 0xdac10e87af19ee 0x160c1f584cd1012 0x33442d855d0b0e) (w 0x40c42b88590496 0xbe452d885c819b 0x216412889d71086 0xbe4196421d819a)) (q (w 0x11f45e0844d10ba 0x1c2c05286b50eea 0x1ebc6d987c90c06 0xbfc404836b018a) (w 0x2164209810310ae 0x31610e8793019a 0x48c51f8a77046d 0x33412880c507d6))))) (q (q (q (q (w 0x24c426140c590b2 0x216408180a50eea 0x9442ad855d07d6 0x2164062885b019a) (w 0x20dc1f183a2818b 0xcc2062c859018a 0x33606287550746 0x1dd2091c0c509a1)) (q (w 0xcb64bd821d8136 0x48c41b80c50eaa 0x195434484948663 0x540d081fd10ba) (w 0x40c42b83310fc2 0xf7c40480c50eaa 0x21640668123106e 0x16c419687e0819b))) (q (q (w 0x1d540918837019a 0x136c2fc40cd818a 0xcb60c7812390ae 0x10240a7813f1929) (w 0x11541328c5b082e 0x23845eb870b0d6a 0x20da09fc5650e02 0x3143aa80a1074e)) (q (w 0xcc614c825e829f 0xdce135810d02d2 0x53c55c834d0665 0x87414b826b06e6) (w 0x16c20a7c0c50eaa 0x216c0a787e1065a 0x3143aa8103019a 0x6845c18c7a829f)))) (q (q (q (w 0x207c3fa87330b62 0x3143aa810310ae 0x216c0a787c90ad6 0xd44442432d819a) (w 0x15ac31c889f0126 0x40c5418856869b 0x53c3e4856b0456 0x349a1a8c0cd10b6)) (q (w 0x61442e87af04ea 0x1dd453881e5027e 0x1ccc1b585531916 0x1d5405087c10fea) (w 0x1e4c127822b018a 0xcb43f0885906a2 0x1f242b585f709b6 0x216c0818857029e))) (q (q (w 0x326440440cd819a 0xd443c9824f019a 0x28441b832d0fc2 0x31642c80c50eaa) (w 0xf7c2b084bd0245 0x53e13a83c2819b 0x152c59a432d90b2 0x190442e88b51a3e)) (q (w 0x138c2bf870d027e 0x1ccc217832d0f5e 0x210c06284050fea 0x20241b5890908ee) (w 0x28441b8859019a 0x4fe10e810310ae 0x3340fe899f1011 0x40c42b88590b62)))))) (q (q (q (q (q (w 0x28441b80c5080a 0x33609f87e102a2 0x33442d805d0189 0x110c10e40cd843a) (w 0x4fe06280a1106e 0x1ebc328834d0b1d 0x1f8421185b10342 0x215c40f87f50e66)) (q (w 0x93c09141a18206 0x216c42c81030342 0x33610e80cd027e 0xcca091c6c30945) (w 0xd3c27c413f977e 0x6862ba80c50206 0x6860d082130385 0x40c42b84db00e1))) (q (q (w 0xdac58f8a188387 0x21640e185ab1012 0x215c062840509b6 0x7c2c687e10206) (w 0x4066875508ee 0x167400f41c38342 0x3343aa84770342 0x91c3aa41a18002)) (q (w 0x6860d081c3019a 0x215c3f08cf70151 0x283c42c41c38206 0x11dc3ba84490386) (w 0x19642ba80cd0eaa 0x1ebc271857f0e1a 0x314202810310ae 0x283c37d87e08387)))) (q (q (q (w 0x87642c810310ae 0x1d5410e82c3106d 0x1a2438386bf019a 0x1ebc271857f0e12) (w 0x215c0d080c5080a 0x37210ec8090206 0x94c1f58ac106ea 0x70c10e803510b2)) (q (w 0x68606687550342 0xe6416e83a5106d 0x101400086ef0fda 0x15ac0818857018a) (w 0x253c383822b0d7e 0x31420281a10f92 0x20dc2eb88088387 0x70c1f183eb07ae))) (q (q (w 0x15ac066875510b2 0x40c42b81a10f92 0x3120d0c0c5080a 0x70e0d0885b1032) (w 0x24443f0896d148d 0x16bc2e5802900c2 0x99400387af10ba 0x221c35884a719a2)) (q (w 0x1a5c34986910cb2 0xdac171839d178a 0x6dc1c58809012e 0x1fd439982530bd2) (w 0x314202810310ae 0x216c0c780cd0eaa 0x21640e188370342 0x1b6c4c789ae800f))))) (q (q (q (q (w 0x179c2ae402984ee 0x1d54062c24b0ab6 0x1c0818859019a 0x26c3598774800f) (w 0x28441b8007109a 0x19041e640cd8eaa 0x33606688588207 0x21620d0c56b1ad5)) (q (w 0x1c42680cd13d2 0x33636085f6800f 0x70e53582c70479 0x87617184131869) (w 0x136c10e85491425 0xe9210ec41305c6 0x2d6c240423d87be 0x136c41c42c788b2))) (q (q (w 0x1f2c6f387e2865b 0x51622a8144869b 0x8640b7815d1429 0x32c464f83c082df) (w 0x143c17543518792 0x218a147c571051e 0x1f8c3ab801500f2 0xbae0c7824f04a6)) (q (w 0x36645a343739212 0x213a1bac89d0ea6 0x2d1a1d3cbeb19a2 0x1a1e1c75312f6) (w 0xf0c3ef802d003a 0xdd406187530f5a 0xdd642a8853113a 0x1d4c1ba860f168d)))) (q (q (q (w 0x30a1bac853113a 0x1f7c40c8125068e 0x221c1d34347802a 0x49406183cd0c7a) (w 0x1e4440c89630f5a 0xdd400a87df068e 0x33c403412590a6 0x21041c581851806)) (q (w 0x1a321a3c25113d6 0xe2c171839d0632 0x5bc06189eb1082 0xd1c3d6825104ee) (w 0x300c4034375880a 0x9e41ea437586ea 0xdd61ba83a78b0e 0xdd41e1cafb1069))) (q (q (w 0x213a1bac8350fbe 0xfb43d6822b088e 0x1e441f782770186 0xbbc5f781e1064a) (w 0xdd442a87df1c06 0x2772177c853024a 0x215417787df1c06 0xbbe429812506ea)) (q (w 0x249c2c38d8d027d 0x10141d3413f84ee 0xbbc09f87ad068e 0x214c3ef837510aa) (w 0x1dca09fc125106a 0xbbe052888508b6 0x201c1c5823b000d 0x15744f583eb1082))))))) (q (q (q (q (q (q (w 0x1d4c00086370496 0x34442a82ef0142 0x4fc42981850002 0xf52068c125106a) (w 0x20d442980d107fa 0x2dc02f40d1824a 0xb541128a76824b 0x26ba09fc243059e)) (q (w 0xbbe09f82cd053e 0x9344d780c91271 0x168c0418a688193 0x34606888508107) (w 0xd1e143813b057d 0xbbe177815d137d 0x21541bac18f00f1 0x2dc01c43a7802a))) (q (q (w 0xff620f857e87ab 0x342211cdb30f8d 0x714223c7ad0a66 0x3442fb884e8893) (w 0x1256129889088b7 0x325c03480731101 0xe2c60480a7012e 0x157c41a83d71082)) (q (w 0x206c3f9873111da 0x344000856b0ea6 0x2e5c19f44b18456 0xbd444988bf0d7e) (w 0x21043808707001a 0x201c527845b1a1a 0x1cc425884bd193e 0x4129856b1036)))) (q (q (q (w 0x213c3e3822b01a2 0xe9c3a98007092a 0x1d4c00f8cfd10a2 0x91c00082b7074e) (w 0x353a006c3a70ea6 0x111c00687df04ea 0x116e0528834874f 0x20d4507809b0ea5)) (q (w 0x1f7c1d38773014a 0x29e2006c851001a 0x12cc256867b03b6 0x2f1c17d43a7972e) (w 0x1dcc22381b30436 0x34c2a3880685f7 0x12c6125800d0f22 0x7c2588a9d0f8d))) (q (q (w 0x20d4223800105f6 0x21441e1845b0ee6 0xf0e22487c685f7 0x213c0068a830f21) (w 0x344115856b05f6 0x108a1e1c3c308b7 0x213c03387df08b6 0x19e428883505f6)) (q (w 0x215422382691b05 0x108e22d87c700ce 0x1a2415e86350a45 0x4ec38687090cb2) (w 0x2864479857f00da 0x116c40d873109b6 0x1f7c6cf80d100ce 0x3417d884f0846))))) (q (q (q (q (w 0x19c1e1877280cf 0x19c20f8ae480cf 0x34422d87c7088e 0x92c06e4067906a) (w 0x33fa09dc3e300db 0x136c2f242fb8ad6 0x343c880d10787 0x213c62f80668847)) (q (w 0xe92211c8510846 0x129c16e8be5096a 0x135445f88871696 0x36ac31b863d09ce) (w 0x1cc42b5822b110a 0x19c06883971036 0x343c8817f0002 0x1f1c2248b46801b))) (q (q (w 0x201c44e8753001a 0x3642880670846 0x1d12033c26902dd 0x5be3b280d18136) (w 0x1f7401883df04e1 0x25d2138c4430746 0x103c0b782710792 0x1fa43f28001003e)) (q (w 0x61467a416f801a 0x242418d87d484e3 0xc41248c99000e 0x1fa4006840f0f06) (w 0x1b94149431b8fca 0x141c35d86bf11c2 0xc41e1831a881f 0x5be0b787e70fca)))) (q (q (q (w 0x1f3218dc3c310d1 0x183c6cc87b7003a 0x26c3be831b0847 0xf7c43185591b16) (w 0x54433830318be 0x108e00a8422888f 0x1edc6ec85911109 0x1df421188690a3a)) (q (w 0x20bc0bf80270136 0x111c40881510ffa 0x400f836d0eba 0x108e0b78015001a) (w 0x1c20a4c4e90291 0x54434814906de 0x2fac431414982de 0x224c1d3436f8aa6))) (q (q (w 0x17dc585870105c2 0x156c4318a1d06d6 0x1f342b5824917d6 0x1bac1b7877d0292) (w 0x219c3fe882f10d2 0x108c05782f50f36 0xdb43ae84471022 0x540068001003e)) (q (w 0x183c6f4414982de 0xdbe1158e290f6e 0xdbc3e68d991bd1 0x1e6c4338beb10c6) (w 0x1d742118149002a 0x54000801f06da 0x105c243401f82de 0x7c003414986ce)))))) (q (q (q (q (q (w 0x5be0498588803f 0x1e621b7ccf91071 0x240a211c7cf1166 0x111e5b28cbf082e) (w 0x11261ab835b0959 0x1ec43d48c5f0f45 0x183c3d2445b8f66 0x12c64c287bf079a)) (q (w 0x101425880fd0ed5 0xd641aa847d16ca 0x12c6449844881fb 0x20ac07e80010c6e) (w 0x224c000844881fb 0x208a07ec0fd0d5a 0x13f448387891ade 0xf6c21a8583099a))) (q (q (w 0xd5400080fd001a 0x209c415835b06ae 0xc3c258866a81fb 0xd5c1aa830f804e) (w 0x284527874a8963 0x1d2a25ac2ff104e 0x12d41e980a1064e 0x1a1c22444b5904e)) (q (w 0x425a818d0d3e 0x3f607e881306b2 0x208a0c6c41d1841 0x1ffa20ecbdd0786) (w 0x634180841d0962 0x204c417807906ea 0x43eb80a1002a 0x2fbc3a580fd104e)))) (q (q (q (w 0x284409418d904e 0x63441383db083b 0x93c2ad418d8e96 0x208c26d89068963) (w 0xd5c1aa84b9096b 0x441384b106b6 0x134612289468963 0x12dc41184db09f9)) (q (w 0x13e6413835b06ae 0x209c27c84d10839 0x3f43a584b10f12 0x107418787fe883b) (w 0xd5400084b10f12 0xc3e3a580fd06ae 0xd5c1aa80270975 0xf7c2ac441d86b2))) (q (q (w 0x204c20e87ff09f2 0x7c050815100f2 0x634006830f0fae 0x7e07e88270e96) (w 0x22cc0c6c45d0f99 0x422486d10c82 0x1702187c01f104e 0x205c00684130716)) (q (w 0xf8c1eb83e91026 0xd661ac835706aa 0x1e9444280670f99 0x5fc36884e90c82) (w 0x1f5c128844909fa 0x4187882f002a 0x3f4413835b06ae 0xd642b0430f803e))))) (q (q (q (q (w 0x94c07e80010972 0x209c00f830f0f12 0xd5c1aa8001096a 0x7e00380fd06b6) (w 0x3207ec3e50019 0x5b4006430f87b2 0xd561ed800c82db 0x321abc3cf0019)) (q (w 0x10d4006435987d2 0xf3e1ee800c86b7 0x321ecc4890019 0x5ac00643db887a) (w 0x59e0b3800c82d7 0x321eec4370019 0x10cc00643e58872 0xdee1bd800c87d3))) (q (q (w 0x3220ec4650019 0x11a4006443388c6 0x10de245800c886b 0x321bfc37f0019) (w 0xe1400643818702 0x10e6246800c870b 0x321f3c3e70019 0xf1400643d187a2)) (q (w 0x10f6247800c878b 0x320b9c1730019 0x109c00644498922 0x10a6214800c884f) (w 0x32215c42b0019 0x584006446188c2 0x57e0af800c82c3 0x320adc15b0019)))) (q (q (q (w 0x5c4006417582ea 0x118e24e800c82e3 0x32232c4930019 0x12640064469892e) (w 0x3624d800c8913 0x11ca238c47708e1 0x11dc1f7447388ee 0x11de1ad8b3087df)) (q (w 0x298a245c2410bb5 0x137c161448d848a 0xd8e2aa83628587 0x81a177c24305dd) (w 0x5c30842078aaa 0xfde2b883f6891f 0x48a0ebc57103ad 0x1554147412389b6))) (q (q (w 0x23e0e8808e851f 0x8ea248c01f0f75 0x10a4199423b8aaa 0x118a24bc3e50927) (w 0x161a24cc3e702e6 0x3634249449b86b6 0x29dc16644938b0e 0x12c663183a0893b)) (q (w 0x119225ac3570ab9 0x1192040c4690102 0xe7a268c37b07d2 0x272c23244f98802) (w 0x147605087408a1f 0x28522a3c46b0ea1 0x157e16782d50542 0xbbc09f458f97c2)))))))) (q (q (q (q (q (q (w 0x8a602d8228827f 0xbbe3b780a10e79 0x273a2c8c37b08c5 0x7c2dc459d803e) (w 0x16be00f867a8b57 0x176202ac01f00a9 0x7c2ee45b1803e 0x16f600f85bc8b73)) (q (w 0x1a822e0c01f0d01 0x7c2db45cb803e 0x175e00f89ba8b6f 0x6b2195c01f0655) (w 0x7c5a741ad803e 0x176e00f89008bb3 0x17820c0c01f0301 0x7c59045dd803e))) (q (q (w 0x179e00f86008bc3 0x2f922f4c01f17c5 0x7c2e845f9803e 0x17ee00f8a1a8ba3) (w 0x308a300c01f1331 0x7c3794605803e 0x184600f8ca88c17 0xae2309c01f1a65)) (q (w 0x7c69a42b9803e 0x185e00f8c7e8c2b 0x80a1c7c01f071d 0x7c1c64203803e) (w 0x186600f8c1e871b 0x1a120dfc01f037d 0x7c4a2461b803e 0x188e00f88e88c43)))) (q (q (q (w 0x119a318c01f1101 0x7c1464467803e 0x13be00f84ee851b 0x1da31ac01f16a1) (w 0x7c19f4077803e 0x14e00f8052867f 0x165a107c01f041d 0x7c2f94597803e)) (q (w 0x38e00f80e28be7 0xc221d3c01f074d 0xd642ae401f803e 0x7cc56a89868613) (w 0x18ee1aa8bee83e7 0x11ca1eac05707a9 0x10a45c040b98172 0x19366d987da8c93))) (q (q (w 0x86416681750531 0x3a412d421984d2 0x186c0318287035a 0x32e407380090356) (w 0x221c51c81b9037a 0x18f432185c30c5a 0x2604459822b0c6e 0x10742d2400982fe)) (q (w 0x3a61f2864881cf 0x26fc02f81750919 0x192667688c5086a 0x2cba32dc53114c5) (w 0x2f41128a631566 0xfbc2ae40bd99da 0x12dc324874f017a 0x1f41418a64817b))))) (q (q (q (q (w 0x146467680bd135e 0x190410340bd848a 0x91405e855a8c93 0x18f444384c0817b) (w 0x1f0c41e87a913b6 0x1dbc108827904ea 0x6d437b44c199b6 0x18f432185c304b2)) (q (w 0x1ea44ed8dab0c6e 0x2d8c11580270b1e 0x130432687c30ae2 0x2f441f82b71006) (w 0x2f65bf8b430e9e 0x26fa0dac5190619 0x9e416682cf02b2 0x1ea46d584e9107a))) (q (q (w 0x8443e1822b029e 0x1e341418cdb0ede 0x2aba05ec0bd036a 0xa0c1698bef0196) (w 0x32e05e851900fa 0xa0c0658aa3137d 0x91405e851900fa 0x10942eb86a680fb)) (q (w 0x5840ba805e817b 0x58655f853c8197 0x176a0dac41d0775 0x85c354430d974e) (w 0xa1e1438c06884b 0x5d653b81750915 0x1a260c1dd0b39 0x3f42b04335866a)))) (q (q (q (w 0xbc46eb45d7897a 0x19360b5805e85e3 0x197620e83570775 0x11a32fc35b0b05) (w 0x8746c54047812e 0xbd461284a28cc3 0x198e29e800709fe 0x161c1398dc90fa1)) (q (w 0x133427983a90f6e 0x19d631983268cdb 0xea633683a90b05 0x19b61c582f50f79) (w 0x298233cc1851219 0x1bec26f86e3125a 0xe9e44983a68cf7 0x417a86eb0c61))) (q (q (w 0x19fe0bf807109aa 0x8c42538c45003d 0x135431c892d113e 0x5d4166468180e2) (w 0x28e2110c2410442 0xb4a012c02503f6 0xf8406e468382e6 0x8344d74035806a)) (q (w 0x1ec454987ca841b 0xdfc23146858eee 0x79c2d54687861e 0x21c2c141e783ee) (w 0x5c41c0800c810f 0xe0653485a483ef 0x29a2347c1b304f9 0x1a5e1e880e70102)))))) (q (q (q (q (q (w 0xa1c2d981e7071d 0x227c023807683cf 0x5c40af805e808f 0xcf419d830a80ef) (w 0x6d61e281b482bf 0x14a234dc45f197d 0x91c0cf80c9005e 0x1a7620084708a53)) (q (w 0x1a7e26d841b0afd 0x1a8641c876f107a 0x14a2064c20d0191 0x32424582470386) (w 0x244c457880c8193 0x83638b877c8387 0x122e17084eb1615 0x21b2294c38508c5))) (q (q (w 0x692111c5c90446 0x5442541a5897e 0xc9a25fc0c90fba 0x85425f45c986b2) (w 0x33f40c587c48d47 0x91c25f86a30f56 0x211411184be8d47 0x33425044bf8d46)) (q (w 0x12fa066c4db0ad6 0x24bc2f544bf96d2 0x12222f5c4df0946 0x219a351c4330852) (w 0x3243f28015042a 0x14640d242158f2e 0x219c123886d005e 0xd406487e5002a)))) (q (q (q (w 0x91c41d819f00fe 0x54433886d005e 0xe7201ac0c90fca 0x15cc0d682e70686) (w 0x8ac45f80a7014a 0x22a435d80610ff2 0x1b1431781bd0d86 0x1fe26f818519a2)) (q (w 0x54433824719f9 0x1fa0cfc0c90fca 0x54433886d03f2 0x67c3e680350716) (w 0x38143d980c90fca 0x8543cb84bf0756 0x541118866806b 0xd442f80c90fca))) (q (q (w 0x102c31840358f2e 0x29845a584eb09ae 0x1a2c364892d05ea 0x219a03fc8290d9e) (w 0xd43ac801500f2 0x904697419f8fca 0x1e5c0cf8a6b0f2e 0xb340b68280834b)) (q (w 0x49c16941ad85a6 0x11d210ac241046a 0xf7424486630556 0x29541c28281101a) (w 0xa8453b82970592 0x33d442f8221042a 0x15d4000824110ce 0x6141d584e90366))))) (q (q (q (w 0xa8c67e81ac8443 0x6cc2ba82410442 0xa8c2848866835b 0xeac0d682150506) (w 0xfd42dd85e2835b 0x22fc383857d0126 0x15ac53086bb0d7e 0x6b468287cd0456)) (q (w 0x1d6439b87f909d2 0x6b61cb80010482 0x1654265805513b1 0x23841fb825903ae) (w 0x1cdc4a787010c86 0x8ac43385650002 0x163a02ac0610f9a 0x15420d877904ea))) (q (w 0x38aa02ac7b30482 0xa5c02a817504ea 0x1e2c1418a770546 0xd43ac81ad0f66) (w 0x1563cb819f034a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,119),(3,102),(4,267414998160008249111149355036),(6,999917878492004448),(10,1040449),(14,38084963639906417563213849),(15,119697676230352541602906178),(17,1391679362986172466),(18,1333105626238492689),(20,1139516821147590809),(21,9740205143287027277828),(22,1148512467341869081),(24,136902083477568),(26,16644251688),(28,534850550051423522048869318800),(29,515043509127709532471063355532),(31,90673421170501635002310673),(32,139104396091610),(35,15385147554160861093894),(37,139102852063389),(39,17114292374),(41,53171087388555921535322807930789707782),(42,136353737056296),(46,16980353181),(47,11678236816),(51,869297544769151129),(52,208915598630997),(53,119861063262405),(54,1121515065209725064),(56,8389492772),(57,1711436585461522509),(59,95668317397088),(60,140192094945305),(62,1121528812595060820),(63,2393579376083030901959446466183174),(64,999920078052008032),(65,1148550412104466664),(66,1540295949585768470),(67,1603420570330374180),(68,68623870028547166591207826246294618116),(69,14648101939497249513478),(70,311994743918519630106273644550),(71,1657386792527585327),(84,1441205211434975261),(87,567500836411080729),(89,15905284137),(90,1044936280230928542),(92,76775017775288753589510241),(94,307041169708493863709141647388),(95,117660496150680),(97,16711630906),(98,136905305161881),(100,12953395353),(101,106114550341728),(102,68727060594747),(103,414377900465791012),(104,105563317338141),(105,1121528811856789657),(106,1333101226849804296),(109,68724644716585),(111,139104865845461),(113,427415755685924351888863206407067406483460),(114,139102516387898),(115,140202162503776),(116,1139532215987470420),(117,1261042532360593416),(118,1139527816263868528),(122,1139547061073166509),(125,136897721180225),(126,136903761928288),(129,29058621485),(133,2760969),(136,96725650673923516201844767),(139,140200484503707),(142,103367511432038389123637279),(143,1711436586065502285),(145,235303877877796),(146,95667780509840),(147,117658549944471),(148,12819243169),(149,138551284424828),(150,122608298713244),(151,140200484757660),(157,1121513415942283400),(158,106390084321065883868340253),(159,132504104698009),(161,140204712616109),(162,4686035998007800078361),(163,9187446939737579135071),(164,12987070831176427577376),(166,1589835547030642758),(167,136902151086237),(169,1414197357163397146),(173,88521357631584),(175,1477240606329217094),(176,8892402629995650195614),(179,88521223381088),(181,88521223315552),(182,106113677893728),(183,1788098381286154246),(184,88520954880096),(185,106113677860960),(187,68727060520996),(192,309521885637894511319193034758),(193,1085495067303846033),(197,7583785005),(198,140204443902010),(201,9187564045973885157545),(204,139104395731101),(205,16644735005),(207,16644571176),(208,1711436585461309485),(209,14648101939497249480710),(211,1603421121427783725),(212,68724980146212),(216,742854090684827965437199548428),(218,1148536116775272544),(219,136902687924377),(223,8782446786113100817623130780704774),(225,119307279974472),(226,12550774941),(227,1139514622123278364),(230,9187564045973885100190),(235,115464000900497403604779055),(240,140200686092472),(241,16644735132),(243,6490611253485830265544532700479492),(249,279803768023161510011229995033),(251,8191327256757740380256),(257,158471136067117589551607054342),(258,140204444082345),(259,1945615519076507718),(262,76775644946564615068459036),(263,63140865363456567636623088149843804166),(264,1085473625619234973),(268,7121285486749087539296),(270,563012082338537545),(271,869297544769118365),(276,1080961228892078239),(284,9298154421375527026716),(285,15237839323846213779529),(286,136903493492932),(306,106390158108042179981795401),(312,69827377897517),(323,1441205211435065375),(324,1139543212916809948),(325,616559127185799655648314245152),(326,519972560543223766163619605086582148825094),(327,38387195225429858891292719),(329,4259943249667425820696730748161613571557761030),(332,106115691405456),(333,1121528811856863385),(340,1139532212229275676),(343,140200551866512),(348,3501383070082593500067262472654713996869419012),(353,1603343595455717421),(355,945892580172179116144766713887),(365,1121517267924459716),(367,103669742927473342948098089),(372,9335119975916029411356),(373,1121528261027111024),(374,1148554810285220009),(375,116558702772252),(376,9335133471323092115628),(379,179226167279687),(380,572025878663061589),(381,68727060521001),(382,139104395829405),(383,1638599),(384,1753287),(386,58492968690803916469930165103328043077),(388,136901546942560),(390,7707625161601091249859906739765254),(391,119311307448416),(393,140204712616093),(394,139104060137645),(395,1585320401456996369),(396,227057674633275),(397,1144052852273848361),(398,139104328581292),(401,1351139265060642828),(402,140202095370392),(403,16711876761),(405,1824016129241743426),(406,1080980467190964308),(408,106115490078864),(409,1786060),(410,69826572034089),(412,14966800539),(415,881451090814155315318523740164),(418,1144016568390090793),(419,1441187618846138397),(421,8560253134884189012104),(422,1080967272178647098),(424,9187446939737579135126),(425,1134990127547465752),(426,136903762026592),(427,136903762042976),(428,136903761535072),(429,139103053717600),(430,9298280530411430527001),(431,900814489178906668),(432,139103053717532),(433,12618036868861838114889),(438,139652205051969),(439,8855392024066247000113),(441,9187559530829721182320),(442,140199074471961),(443,12396716473473078755344),(445,132505178579040),(447,132505178546272),(448,17114579088),(450,132505178087520),(451,12953313433),(452,29058621481),(454,59485244978701538780160248880436396036),(455,980545228758551464768329465862),(458,14647120165776485146642),(461,109961364021320),(467,8376927354313366073593301930885160),(468,1144053409747542142),(470,4612235516959917588512),(472,13208400242012120932399),(473,1148554254622400552),(474,12885819456),(475,176480005234729),(476,1148537216421077176),(478,67103352936923744443220052),(479,237501759914020),(481,8389533737),(482,119311441764448),(483,139104865722396),(486,20670013485),(487,119311307055200),(488,119311441272928),(490,65289373785574160406405273),(492,122610379333728),(493,139103053258848),(494,121510330343520),(498,139103053652064),(499,119310501748832),(500,121510330736736),(502,136905372541112),(503,8006850814871858249825),(505,328795211612626969),(507,115464000900497403604779039),(510,1711436585125978141),(511,124826092304153396034289690),(518,76473118334752980234453128),(519,485944323932279371016095793555233139138566),(524,9334899224761726435369),(526,140202699579488),(528,3579091739246523301920),(529,1387247236178837628),(530,8892393607402762903721),(531,121510733455456),(532,139103053766752),(533,121510732996704),(537,140202699612256),(538,140202699120736),(539,122610378874976),(540,122610110832736),(541,1148550408681275536),(542,122610110439520),(547,65803925509050871031258157827204841478),(548,121510598811744),(549,13577312604388260913200),(557,774680714196615212),(558,140204444180633),(559,1787965338432978950),(560,122610245099616),(561,990910679237263456),(562,999920078052524128),(563,29016544167688114276597769),(564,999920078052130912),(568,1004422578033639521),(569,1144036915529629793),(570,1144036915530088606),(571,1139532208202743836),(580,999920077515260000),(581,360330306286829613),(582,1148554807130587296),(583,2435177405305369804804),(584,37782510914153566293008390),(585,16980082784),(586,136905372278937),(587,16980353120),(588,8117504251668567629920),(589,139102516641888),(590,869298094524989584),(591,208915598762076),(594,563017029804990505),(596,1603420570329317412),(597,1603350194404491300),(600,1603402428120211564),(602,136903627571296),(605,29319919473868721944264712),(607,11342651478),(608,38085258778803846898647046),(616,8892330561406831796320),(617,13209017239559117463622),(624,1391648022005620768),(626,14093884494344469569567),(631,2292174755704602402217194485432326),(636,1004423127924121796),(637,131399223214125),(638,495455339551440937),(641,534852968530387177594783252633),(642,31133049917330842047512584),(645,13208400241462633881670),(647,66498890009090488085520480),(648,120960574881933),(649,13503584177088541573166),(651,9335047913926361940008),(654,94568201232428),(655,11544100901),(659,102262970875940),(660,8892321554204019794016),(664,1148550411768570033),(665,1024045),(668,16913465389),(669,32946327961800135745257476),(675,9408843900715499438104),(679,1544801750316892210),(681,4612194978516493901849),(687,869298094524965024),(689,1121528812863422633),(708,14648101939496175681542),(712,8892321554207039815776),(715,8782521062515531727418118790938648),(716,1720444884026638398),(717,1477220814650114065),(718,38083487868848175575072774),(724,21542428713),(725,1783450743219552262),(726,9335016377732713349272),(727,1783483732595408962),(728,1765436344710070278),(729,1787965337157812228),(730,139101174309021),(731,1806001730732261442),(732,1805968741356404742),(734,1841997538375368710),(735,27985281060),(736,1837526928123854914),(737,3481897),(738,3514653),(739,3547417),(740,16711360608),(741,1769972933713297474),(742,3252489),(743,11806425167262682259485),(744,188180789725234124029280960516),(746,3350797),(747,1121506820483260512),(748,118790096367874039236542500),(749,262470491963644309505084358662),(750,59485346408086157865358391295468503046),(751,14757800630218742456338),(752,26296571754015242508697604),(754,8389492777),(755,3501383072076922298811920849330194082114535442),(756,3813588059839958942131060157138357775140700164),(757,508967235394838564),(758,2150175607069896720337866078683142),(760,3449113),(761,51177549631017766318143159066247168006),(762,3514649),(763,208915598884977),(764,3911101602428839051268),(765,19948973259217896451653636),(766,222854899180140601465261670406),(768,119697676230361338300080194),(769,1711436584387780667),(770,519972560441794387891505622361117085007878),(771,1878068122742308914),(772,1896082521251790898),(773,63140865380785612935373472570034864134),(775,139102516519069),(776,114859316620725416402067462),(777,3911115107729693360134),(778,14611532742964030480450),(779,1032479776197312545862864543750),(780,314473947251642101741538902022),(781,2804112281281264459785),(783,3449129),(784,93089723287726253592936454),(785,14610114065644726198278),(786,3547433),(787,3219755),(790,3481901),(791,3547437),(792,32039854976030797620887556),(793,1144051209113960601),(794,1783487582161289282),(796,3416373),(797,136903493427296),(800,3547445),(801,3383611),(802,196820501061639),(804,1391672764909936710),(806,783714856452989024),(812,3547457),(813,9408924973208125767840),(814,1148554808607162464),(815,139104060350560),(816,5152348603891666542130308162691112),(819,3252551),(822,3800443658184346435657),(823,3449161),(824,3481929),(825,3514697),(826,139654688407705),(827,2292174757820739162940198795452420),(828,4169401056556357263405),(829,508960089106292781),(830,15237839337042702377063),(831,170158299238524118616882722095333554307076),(832,1032479775274880770435516235782),(833,7121298997547969486944),(834,72542670417288912957702172),(835,8892321552557503938656),(836,3481969),(837,3514711),(839,864795044787486765),(840,3449173),(842,187475122028636),(843,9408839397669856288864),(844,3383639),(845,58487999436068769448842695510788816902),(846,1004424227301081185),(847,1711436585461620765),(848,114857251103383390482341972),(849,9408979008708079255648),(850,92369446019100),(853,1080956277935153192),(858,3514721),(859,1787965339372404740),(863,3449189),(870,120409476784285),(873,12483289211),(874,17114292378),(876,23891640387),(883,139102516773052),(885,4612217496515839189062),(887,4612235522459287830578),(888,97318390276254),(890,50776581704429685593735172),(892,1117025214645616684),(893,13577312598339336282157),(894,195720653414441),(895,13577312604387119833129),(898,195720317870121),(914,1441205211434917905),(934,4169459615996702228553),(950,1135028610454421532),(965,12953567401),(990,3394583760616230035526),(998,1523770),(1036,16980353237),(1042,977398777151930452),(1044,1612345297286537254),(1046,1135026411431264342),(1048,12987016787981905403921),(1080,1616842849465811012),(1083,842256696155013144),(1085,208915598770235),(1086,3449141),(1089,2292174757820739162940200003551238),(1090,20670013476),(1091,3481957),(1092,2924853),(1096,136905372401833),(1097,3383655),(1098,2941285),(1101,136903493353625),(1102,16711852185),(1103,3416445),(1106,34154847935028547320840217),(1108,3514709),(1109,3121461),(1110,1441205211435089945),(1112,20669939753),(1113,20670013481),(1116,169328146489385),(1119,1860053724232826930),(1120,12618036868861838139465),(1121,12618144956902162473030),(1122,17114579137),(1124,16980082797),(1127,55615273684231053514563669),(1129,12987079838376689066016),(1131,1860056472676524070),(1135,1144053406190772350),(1136,3383679),(1137,1139543211641249949),(1139,314473646569925404647941193808),(1141,4612235510914550038560),(1145,4612172457769041264672),(1147,139102516641949),(1151,14362804376),(1154,136903493353624),(1155,35667481138247558564020294),(1156,136903627808952),(1159,314473646569911886701293961296),(1160,1441214009675620369),(1164,101716168220736),(1170,572019281995628589),(1171,139104395690157),(1173,1121506820483260569),(1174,3416421),(1176,1139547607875788957),(1178,9298280528218514489456),(1183,1270064574955225115),(1184,9335119974268909715500),(1185,17114710209),(1188,1607853794636169308),(1190,140200686059670),(1191,208915598639163),(1193,131955623657584),(1194,136903694819497),(1199,1657386792661680173),(1200,16979435613),(1201,139102986444973),(1202,139104395731117),(1203,140200283406486),(1204,106115422945430),(1206,140200686117008),(1207,210565000568945),(1208,534855084076568316182245810279),(1212,139102986444957),(1213,139102516682909),(1214,563012079049842696),(1215,136905372664009),(1216,8255275044),(1217,140200350539951),(1218,139102986395805),(1224,102815948316816),(1225,1441187619047579689),(1226,69827377381421),(1227,13577375657532561612880),(1230,208915598639155),(1232,23958274084),(1234,8254947364),(1237,12618104422856248696854),(1239,106114550341785),(1247,132504104607902),(1249,132503030800542),(1250,99136086636484344456749124),(1256,139102919499972),(1259,14429913241),(1261,169328750469161),(1262,1148554808607121592),(1265,111225344864155832655814697),(1269,136903627571353),(1270,136903627645081),(1271,9298028311789867204636),(1272,16711663769),(1282,2398292924906760044552),(1283,16711753881),(1284,62129789337645),(1286,136903493230745),(1287,136903493427353),(1288,13208400242012121129033),(1290,106114751766686),(1291,1139531666635063469),(1292,4612194984565083340848),(1296,195720318197833),(1298,9335007368333495566360),(1299,25569361956),(1301,101166882299913),(1303,139103053643933),(1304,905319193217540233),(1305,140200081891487),(1306,139102986403949),(1308,162730942472200),(1309,1711436585864273949),(1310,1711436584387567645),(1313,208915598630941),(1315,9334921800491069710505),(1316,139104395952333),(1317,14093884494345342271579),(1324,17114579131),(1329,1148524020201029792),(1332,17114325136),(1333,106114751733918),(1334,85772108210200),(1337,68726725247012),(1338,16644735128),(1339,12953575568),(1341,995415928669397190),(1343,139102919524565),(1344,208915598639149),(1346,7121289985950198505625),(1348,208915598680155),(1355,13135613054937746448420),(1360,92369177583640),(1364,103365905588333),(1365,12752068761),(1371,12953567385),(1374,1139531665762648237),(1375,132503030833310),(1376,12550865071),(1381,16711688250),(1387,1139541012483276844),(1388,2576128492272046993798200480104454),(1389,116558702772248),(1390,1139543211641413805),(1392,195718774595620),(1393,14093884496544566927422),(1396,1860053724232704050),(1402,812168457568843949980946464772),(1406,13577312605487772540976),(1411,16712007849),(1413,486432745120645188),(1414,328801260268716040),(1417,563017029805178916),(1421,23891640361),(1422,117661971955737),(1425,16712007873),(1426,1121523862107324460),(1427,233653804572713),(1428,1139516820946264224),(1430,169880251342884),(1436,195720653922340),(1437,14093884496544566927454),(1438,1121528812796453048),(1440,138552693424252),(1442,195718774595625),(1444,138548666662997),(1445,23891353605),(1449,1724945735411712050),(1452,14093884494345543311407),(1454,1441187618846269481),(1455,1441187618846138393),(1456,15237560108915654041650),(1459,153933775577095),(1462,1441205211435089949),(1464,139102986395821),(1466,17114710079),(1468,131956026736752),(1470,1387201054407876632),(1474,1441214007528112169),(1477,138553096503420),(1483,13208400243661657137222),(1486,186923151433795),(1489,1441187617638129681),(1491,25502392427),(1497,1441205211434975257),(1498,11806353092075116109849),(1499,64685353525544478472675368),(1503,1148549861207662785),(1509,571992890763747369),(1513,169882935853115),(1514,4612235519711716933712),(1515,14093884496544365551703),(1525,16712081577),(1526,990910679573168328),(1527,16711876801),(1528,16644784332),(1529,38387305919409498479984711),(1534,215510050996295),(1535,1121518367436087494),(1536,176480005865580),(1537,136902688120985),(1538,96722035391356624940957705),(1540,1715938536156971058),(1541,117111478845593),(1544,1139531116745236680),(1546,136905372541081),(1547,89464679944441726964629529),(1550,35667370426250221259997254),(1555,136905372655817),(1559,136903493492905),(1560,16711753897),(1564,136903493492929),(1566,131957033074761),(1568,1612353545167495235),(1569,9187559540725326028968),(1575,35667481138244808241365040),(1576,35667370426242523738980420),(1580,16711884999),(1581,12987016787982039982112),(1583,136905372639433),(1586,208915733127281),(1587,240189082819596848264240037894),(1588,27985322029),(1590,11806425167262682259481),(1591,13208440776058034905161),(1595,1612358493171146822),(1598,117658213859413),(1600,195721459277865),(1602,14648101939496913936390),(1603,4612172460518827106333),(1605,563017031214563376),(1607,111225861386506744732852297),(1611,208915598811243),(1612,1121513418694000809),(1614,14765695045),(1615,136904835653801),(1617,1769950940862922756),(1618,162730942472230),(1622,208915598762029),(1623,136903963369685),(1624,1121523864994226360),(1628,195720318058537),(1630,118211795796121),(1632,16980476117),(1636,25390246441303524050518020),(1637,7140254967139149950700523096711237),(1640,23891681325),(1642,119860458913820),(1643,1711437685778554909),(1644,4612235510914549817373),(1645,14228324381),(1647,28253716516),(1650,1715941284600668198),(1653,195721459277860),(1654,140203907358895),(1658,69827377897508),(1662,17114292408),(1668,12101528030949210136644),(1670,68727664943140),(1674,1148535565274251415),(1675,37783101313559911037378585),(1676,563009333559468105),(1678,12987512183940916576288),(1680,7895891067320796766232),(1681,7896075762185391144988),(1682,140203840487598),(1684,36876591321705837538721814),(1685,17114710203),(1693,139648178249752),(1694,12986944727637813633041),(1695,552159645417589406302116479056),(1696,4685981958111478079561),(1697,136903627808937),(1701,572019281995890733),(1702,2892085),(1705,136902688047273),(1710,534845713204154156849660764196),(1712,1531345375045763140),(1714,12953542825),(1716,139104060399829),(1718,1121528812662235320),(1719,136905372663977),(1722,17114579007),(1723,208915598680141),(1725,16711876777),(1727,139104865722581),(1730,21103786607843360405955800021114101766),(1733,9372067513853228417064),(1734,16980222140),(1740,139102516633757),(1749,7248166953),(1750,572025879736934448),(1752,4685981960860659482665),(1753,16711688379),(1754,16644243541),(1757,16711868569),(1759,7248240681),(1761,11068532868722635128873),(1772,11611119674),(1780,139648446742553),(1783,139652204838937),(1784,1144051206965936168),(1787,12987503176741796053024),(1790,109961632456776),(1791,117659287871532),(1792,8855410050009360474152),(1796,76169705905361606656303176),(1800,139102985273385),(1805,139104865657020),(1809,116561654906905),(1810,1139527264494059564),(1811,1139527259594784796),(1812,7583711277),(1813,16644276249),(1814,1261090910939324424),(1826,1441187617906696224)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15443285b51c55 0x1e5c0cf80350eb2 0x319201ac03514ea 0x34544b3405599ca) (w 0x26c44e874082eb 0x67e3d980a50f52 0x67c0e38dbf0f39 0xdd43db419f899a)) (q (w 0x26c3b041a5802a 0x1d040d2879f04f2 0x2c2a0d6c19f0efe 0x1ed43de81c792c2) (w 0x87417a838b06d6 0x15743d887ab06b2 0xd7c129889113d6 0x6dc3d18a0d0f52))) (q (q (w 0x1eca10ac7b3000e 0x1d02110c741113a 0x230a111c7b30b92 0x1eac17a8dff05be) (w 0x11e443842418f46 0x168427f8c51095a 0x91e16f88c1089a 0xbd412087b706be)) (q (w 0xc9c1f587a31bfe 0x92c4f587ab0716 0x8543bf8223000e 0x8843d487410f66) (w 0x126c0cf865e842b 0x14743d481a50efe 0x67e3cf82150182 0x1dfc110c3c30f69)))) (q (q (q (w 0x67c3cf8215034a 0xb741ee839e833f 0x147c04d8b0d0ec2 0xbfc32e87ab05ea) (w 0x116c00384b7004e 0xd542ac819f0f62 0x6943d487b70efe 0x1ecc3cf851d002a)) (q (w 0x156a0cfc2150182 0x1ea2111ca630a62 0x67c10a80a10c76 0x9143d9419f8f66) (w 0x96612785628483 0x160a155c0a10429 0x1d8447b8443035a 0x30428e87a90136))) (q (q (w 0x88611081ad842a 0xb2610a81a50efe 0x15ac2fc80ad1a51 0x1c435b879d08be) (w 0x1bac3b085af043e 0x14043d087230aa6 0xb841728dff120e 0x24243d582f51616)) (q (w 0x1ea4003836b049e 0x1dfc164879f043a 0x1ed426d87b30442 0x2b610a819f035a) (w 0x1ecc1558c390f51 0x2b43d182c90f3e 0x31c34085ee815b 0x1e7c0a880db0a3e))))) (q (q (q (q (w 0xf0412080270156 0x1e8c25c82ff0efe 0x309c48483c90ab2 0x67c10a87a10e46) (w 0x2b43d881ad0f6a 0x24c33f421f8f66 0xb8417287a10e46 0x6b43da82f5161a)) (q (w 0x67c10a802702fe 0x87c3d187ab000e 0x69425c8b24833f 0x1ecc05687b1042a) (w 0x2b462f87b0834b 0x6943bf819f0f66 0xfbc5f740ad8f52 0x2b4060851c833f))) (q (q (w 0x141c00340ad842a 0x6b61bf8464834b 0x14ea10ac2850c41 0x129c251822d001e) (w 0x2e8c2fd421f8462 0x90621f85828443 0x744037c06f0405 0xc42142c5230a42)) (q (w 0x87a155c33d0676 0x5b416a42c9925a 0x148c037852085bf 0x159c2b485ae80df) (w 0x100c09884708623 0xdac6a58006867b 0xd7e6b287d08687 0x1ee43f2818b0061)))) (q (q (q (w 0x2b447b827904e6 0x102e2da87da8757 0x18f44ed82f10185 0x1f441c8279164e) (w 0x1e343ed883b015a 0x1e1a178c3ab0816 0x62c3e643ab9b56 0x56e0ad864c8817)) (q (w 0x23436b84530b95 0x12b40ed8ad90a26 0xec222dc6450966 0x114452543b183ba) (w 0xddc0858af48997 0x22fc1fc83628217 0x1d721bbc6990722 0x199c31a43f98136))) (q (q (w 0x132c5eb806f05ee 0x15c42838b5918ee 0x13ae2a8864509ca 0x29aa284c3610b0d) (w 0x144e16782d5054e 0xb344b680750381 0x1d6109824f0a26 0xfdc5ac81a500dd)) (q (w 0x2b403a877d034b 0x1c7c15b818f0a66 0x2384321822b0002 0x21ec38486890e02) (w 0x1a240d2407589b6 0x1c04384864311c2 0xadc0c781a598ca 0x136c11580010e3e)))))) (q (q (q (q (q (w 0x1a7464e43f78366 0xbd4065836b1616 0x326469182050ed2 0x32451982ef1a86) (w 0x1df41278007118a 0x1df403a84db091a 0x8161aa855c8197 0xb9e17182e70719)) (q (w 0x6cc10983f70195 0x95c2ba80750502 0x93c6a9876880eb 0x84c13b8aa88197) (w 0x352c3b780ad0e9a 0x1464106836b1212 0x141c2c68303049e 0x9dc284420d800e))) (q (q (w 0x33441c580ad0ede 0x31bc364892d0c0e 0x12d43b8438d8002 0x93c2b8820d071a) (w 0x1dec06580070456 0x71c33640cb80ea 0x2b20e3c2f505c6 0x137c2c2820d84ee)) (q (w 0x38a4056438d899a 0x2efc66a427784ee 0x1df413b85871b1a 0x8ac03a877b0196) (w 0x343203ac7790a32 0x13aa065c56b030a 0x13e423943f7991e 0xd445ff83c9026a)))) (q (q (q (w 0x2f54280833f1096 0x326417f881106d6 0xb7417383f7107e 0x1afc34486450942) (w 0x224c4708ae9117e 0x1c043838709030e 0x4115887b02ee 0x15ac15b827505be)) (q (w 0x32c056821309b6 0x2e20bbc18f049e 0x212c1a88bff14f6 0xf8c280839f067e) (w 0x345c1b5875d17aa 0x326440882ff05ba 0x343400882e7107e 0x1b6425087011126))) (q (q (w 0x136c2fb87070d7e 0xb9c41f82050e76 0x1cec000822b117e 0x1c044498075049e) (w 0x1afc25080110db2 0x343426d85f70e0e 0x1ba008c56b02ee 0x16545ac86450522)) (q (w 0x1a2400885070aa2 0x1c04384889311c2 0xadc0c780cb0bee 0x16aa008c4db0ad6) (w 0x77c2d140b98cce 0x2b2065c5150a7e 0x52c47941778306 0xc5405641838836))))) (q (q (q (q (w 0x17020efc4cd09be 0x2ed2022c0450baa 0x2441ca42df876e 0x57409a8038862b) (w 0x9a4056415d80ae 0xcfe4b180ac84d3 0x91a1a8c43f1491 0xe2c17182f50aaa)) (q (w 0x2060408380848f 0x2b21cfc433084e 0xad42d2421b8436 0x196414188ac876f) (w 0x15ec226870d0b4a 0xfde0a8856b11d6 0x2302246c1351299 0xbd434c889309a6))) (q (q (w 0x104c2bb44d38aaa 0x13e60a782f089d7 0x2b20a7c14f0159 0xd5c2ac45139652) (w 0x147e03b800c8a3b 0x121208ec4570239 0x3352242c4570226 0x8e229dcb8b07b6)) (q (w 0x1cfa11cc53b07ca 0x327c658453b80f2 0x4600880068aa7 0x2cea2b1c0c911fd) (w 0x135c2fc456796a6 0x1f9c12289048ae7 0x1d422bec0c1002a 0x70c1ef858f963a)))) (q (q (q (w 0x2ba410741c38606 0x83a2dac0010ad6 0x22142b5822b0046 0x17440d840238002) (w 0x6c62d886270652 0x4c65680230b39 0x8e15e82c50282 0x18f444280150b39)) (q (w 0x5040098179057a 0xca639281f1058a 0x21f438380150045 0x140d886b70462) (w 0x5e419485ab0c5a 0xb140a087250152 0x65a0d8c01303e2 0x1d1a194c1790b86))) (q (q (w 0x18c43f787f90276 0x267420484170826 0x32b41188005045a 0x76419487090c7a) (w 0x4e45d982bd02f2 0x6c00981f1058a 0x2f2c45580228277 0x7c409d81b1110a)) (q (w 0x1672011c72502f2 0x5e40118195002e 0xaf4312864113b6 0x196416281410e4a) (w 0x2f4c442402383e2 0x6561bf84988277 0x6c643180150061 0x8e2116c07d1071))))))) (q (q (q (q (q (q (w 0x11642ee43298856 0x141c1b5837108aa 0x172c08e8bfc8933 0x15242b68619095a) (w 0x235c2cc85930312 0x224c47084cb0932 0xdac1b883690d32 0x107434b44998a0e)) (q (w 0x147e1bf851e8b33 0x74e29581d30a41 0x116a0a9c1af02a5 0xbfc24f83bb1a42) (w 0x25fc3a480071a7a 0x121c19d869f0eae 0x227c35a8a3b0afe 0x194432b844d1126))) (q (q (w 0x1d1c5b684210c9e 0x1d720d7c41b0296 0x1842210c0151aea 0x13fc25782c50322) (w 0x224c32c8641113e 0x1ab435c86af0b46 0x113466c84810a86 0x35bc003873f0842)) (q (w 0x543ae871d0e8e 0x646141841b0296 0xb140fe89550e7d 0x196435a813d0e92) (w 0x52c34f870d0e16 0x6440d7413d8e8a 0x4f63a2813d0eae 0x23cc0fe82490e7d)))) (q (q (q (w 0x1a641b1419189b6 0x336424085490d5a 0x7ac6ba82c0835f 0x196444f849f0bda) (w 0x1c743a386d10d92 0x6fc38642c1889a 0x12cc22d8189174e 0x115c2aa82f50582)) (q (w 0x52c28c871d0e8e 0x136c50c41bf8836 0x6ba160c1fd06d6 0x321a0d7c41b0296) (w 0x6bc0df84e706ce 0x1d741e48751000e 0x1d5c3ac8015027a 0x106c15b873f0582))) (q (q (w 0xdac26d8c86827b 0x6fe0e280ac835f 0x29220e2c41d0b4d 0x160a160c33307ca) (w 0x10cc2d04363892e 0x160c278852d0666 0x14bc2d04421892e 0x115e27883330866)) (q (w 0x2884240c4d30d75 0x1d243a8874f095f 0x1d6407e851d06aa 0x1334210845708ca) (w 0x13c41998433000e 0x336a210c4970b06 0x9e439e8bef06aa 0x543a284930eb2))))) (q (q (q (q (w 0x2b6a210c4210eba 0xd542c3845784f2 0x336a249c49717de 0x22241e644b3872e) (w 0x26143a1851d8586 0x1d5c259873d07b6 0xc4c39e44b38842 0x190445980a50f9a)) (q (w 0x137c39f87050d8a 0x1d2407e8559097a 0x1d7421087570966 0x10862498745002a) (w 0x1d3c1aa835b0745 0xf6c53644218842 0xf6c512858687b7 0xd543a78421015a))) (q (q (w 0xccc219808087b7 0xf6c24b858309ee 0x543ae8421015a 0x8521edc4930e8a) (w 0xf6c3ac4215868e 0x1d0c1158276868f 0x108626f86fe84ef 0x1d32249c1f512bd)) (q (w 0x1d441e4874f071a 0x141c3a4836b1a82 0x15745918007097a 0x1d5c1a380150e8a) (w 0xe363ac82491122 0x9de6b2827703c1 0xe343ae82ed0b45 0xbb63ac82491122)))) (q (q (q (w 0x294056804b0e79 0x11ac3a783470cf6 0x156c25e87491a86 0x9243ae82770e8a) (w 0x924448875711fe 0xacc692838d0eb2 0x22441c6875d05da 0x29b2025c7590492)) (q (w 0x137c6df427784f6 0xc943a18277015a 0x1d3c025873f06da 0x9dc22b874484ef) (w 0x784467875c84ef 0x1d0a0f0c751068e 0xdb419285850166 0x1d3c13b81e10e8a))) (q (q (w 0x1cfc26183d307be 0x15742ad87570096 0x2a439e40b38eb2 0x21f42c2865304f6) (w 0x1d0c6df88b3099a 0x1cfc0fe83470286 0x543ae87570096 0x1d6405982450e8a)) (q (w 0x78669587cc8287 0x137c2f58dbf09fe 0x1cfc5508143015a 0x543ae87570096) (w 0x1d6405982450e8a 0x50e40c8a248167 0x160c0a1805d04f9 0x1d0c6df84cd0b0a)))))) (q (q (q (q (q (w 0x176025873f056e 0x543ae831315b5 0xccc17a85468287 0x160c26684f109fa) (w 0x50c62f88190e92 0xab469585a509fe 0x12c39f875900ba 0x17600a875d0166)) (q (w 0xee4246869d0511 0xeba0a1c8c51286 0xd9c24542778a9e 0xa2605185f884fb) (w 0xa2426b850d09f9 0x15c4115827704fa 0x11544bd87430e7a 0x1d441f785ad05ea))) (q (q (w 0x12dc3a4873f0e3a 0x2c8c0a18d3b0eba 0xd1c02582450aba 0x1d140598965015a) (w 0x29b2025c75900ba 0x12c484874f0332 0x1d6402e8745048a 0x137c004404b8166)) (q (w 0x12e025800680bb 0x16842c1844d1bed 0x278c22584ff099a 0x195432b86890d6a) (w 0xdac0fe814b0b9e 0x50e4d782d28167 0x1d6a0ccc4bf0f05 0x70405642898096)))) (q (q (q (w 0xbb604b85fc8383 0x158a192c0c90ead 0x284116837305d6 0x1a346b04325864a) (w 0xb8c26684d30b06 0x202c422838b095e 0x1c0db89eb1072 0x1d5c17588611136)) (q (w 0xc943f181b106ea 0xe74269868c86cf 0xe2c171841306e7 0x1574405884506b2) (w 0xbac00381b713d6 0x1f8c0d883750eae 0x116a175c367064a 0xc2c510849f0676))) (q (q (w 0x221c38388c10b36 0x1a4434c88930ce2 0xb8c1ce868d0d26 0xcee17a838b0826) (w 0x1d5c1758a0d1071 0xc943f181b106ea 0xbae6ec80ac8363 0x11a2192c1b110bd)) (q (w 0x6cc13f436787a2 0x9be13780ac84ff 0x2b213ac2750159 0x13cc0564217842e) (w 0xebe27a80ac871b 0x2b2140c1b30501 0x13dc05641c98392 0x13602680ac8773))))) (q (q (q (q (w 0x2b2113c1b3044d 0x9ec05642138426 0x82610480ac84f7 0x2b2105c20b0159) (w 0x264405640498092 0x115e55f80ac87df 0x2b222dcadd0159 0x291c0564469942a)) (q (w 0x123630780ac8917 0xb224fc8e30159 0x2d4056402d8366 0x3b607680ac816b) (w 0x2b2259c9270159 0x259405640f581ea 0x135e50b80ac897b 0x2b2014c0290159))) (q (q (w 0x157c05644f396e2 0x13de37880ac89eb 0x2b21b7c1b306dd 0x6cc114406780ce) (w 0x109621280ac8453 0x2b210cc2190159 0x584056450d957a 0x5860d982f0815b)) (q (w 0xdb20d9c1b30639 0xbc6102855d06b2 0xc761c582e306e5 0xcea0c8c14b0321) (w 0x1a345ce433b8aaa 0xc943ca437395d2 0x22a454b880a864b 0x14b631e88870c7e)))) (q (q (q (w 0x14be1da82451121 0x53c10884e90689 0xd16122809b0efa 0x212c209838b019d) (w 0x1d7444d8dbb00fa 0x20440bf8245068a 0x1d74050807c868b 0x1e6c1a280d31ada)) (q (w 0x49c11140d3848a 0x2772093c245129a 0x26bc32d4223848a 0x250c09385151646) (w 0x91429780d30446 0x9440a140d3876a 0x14c4591414399da 0x49e1118126868b))) (q (q (w 0xd641858479019d 0xbd46ae838b1182 0x19cc35d869905c6 0x50a067cae10d86) (w 0x49e09382a3068a 0x1aea0a1c0fd12fd 0xe2c0bf8ae10476 0x8ee448873e8447)) (q (w 0x1d243a8874f0446 0x1c102835906ae 0x178428585e88447 0x18dc0fd86991126) (w 0x1f344598dbf07e6 0x33f417082e50312 0x9c17a8b0d0a0a 0x200c39687ef02fe)))))))) (q (q (q (q (q (q (q (w 0x88c05080791066 0x49c0188357000e 0x7ee10280010a32 0x1572111c17f019d) (w 0x94c39041fb83f6 0x42c18543458e3a 0x12bc1a0866b0b36 0xb8c17a831d09a6)) (q (w 0x2b82085c079030e 0x49c018810b0902 0x19743a8410b8a32 0x94c32e878e8617) (w 0x1e417f810b0616 0x7ec28c81270062 0x1cfc1aa8d6e8217 0x1e4085824b0e9e))) (q (q (w 0x7ec28c81270062 0x94c3a4410b800e 0xc403c810b0f0e 0x42e0fd8519024e) (w 0x17e2185c24b03f5 0x191417a84ad098e 0x10d407380be87e7 0x307205fc30b0b4a)) (q (w 0x81c32088b90a9a 0x1d22073c00105ea 0x13fc04144819c46 0x46df8a11099a) (w 0xe2436840838902 0xd541ab858f0106 0x2fc15687cd0aae 0x7ec085830b000e)))) (q (q (q (w 0x167c50883bc8107 0x1d3c00e80ad09fe 0x42c6848115c2 0x36fc266817f05fe) (w 0x18f444386371126 0x134419943579166 0x1334056859f073e 0xe1404183571b7e)) (q (w 0xad415687cd14d2 0x1c05f81fb0466 0x49c018810b0616 0x13a43ad40838a32) (w 0x36fc041801d07b6 0x1f3428c80310b1a 0xc2c00380bf055a 0x276a041c1270216))) (q (q (w 0x7c40ce861d0c72 0x50c04140bf82f2 0x42e27485e48107 0xcc29d41438a76) (w 0xce02b80591462 0x13340fdcdbf0f99 0x36fc52c80c28467 0x146409380310066)) (q (w 0x36fc13380c28617 0x11c42cf84030066 0x146409380310616 0x13341e980570106) (w 0x12dc03d853f0a82 0x1a541ce403392fe 0x1d6c3a784130716 0xc41ba81428617))))) (q (q (q (q (w 0xd2a0a1c1270a32 0x13a40a1830b05ba 0xcc1e981c3096e 0x317c4bf83eb1682) (w 0x1e418541438106 0x133419085e505ba 0x50c22b854118b2 0x15c25b80831682)) (q (w 0x146401883d30386 0x25fc1f581270066 0x3164206414398be 0x50c019897f18be) (w 0x11b41db4033896e 0x89a0a1c4f10666 0x49c0a185410492 0x12dc065805f0ab6))) (q (q (w 0x26c15441438066 0x160c13d804b0142 0xfac0a1838d0966 0x1f320a1c4b70ab2) (w 0x1dbc1f781c39166 0x2ecc32886390136 0x14c44242278142 0x1c3404b86590c82)) (q (w 0xfbc08b40538c06 0x1d3c02980c304ce 0x29a4113871d0e8e 0x7940188b410a76) (w 0x1464093824b021e 0x317c0a180330106 0x12dc2a08457084a 0xbb412d405387da)))) (q (q (q (w 0x1e41a282830e9e 0x11b445985a519b6 0x190c5748641021e 0x32c380870d00be) (w 0xccc2b583f110f6 0x12dc28c80311682 0x133462f80010066 0x49c0a18053075e)) (q (w 0x92c3e683ed0456 0x11b419940cb87da 0x32c157843b0b4a 0x14e0198053075e) (w 0x10ec2d281310da9 0x1c32019c033055e 0x1f34274887b0206 0x50c5a080530066))) (q (q (w 0x17a019cc1518be 0x1694199851508da 0xde41c18a690b46 0x9c05f40338066) (w 0x8ac266838d0756 0x146409380310066 0xc4025853b1982 0x14e5f58519024e)) (q (w 0x7405fc09b1c4d 0x14c003878d0142 0x16345f5804b0142 0x7628c81270062) (w 0x30c18982ad025d 0x4f443b401d803a 0x36c34086510e4a 0x1cfc3a3871d1542)))))) (q (q (q (q (q (w 0x1d2439f875b0216 0x20c28c81270062 0x14e5f5801d0066 0x1e200fc5b3003d) (w 0x1db41ae40cb85be 0x32c407809b01ce 0x6fc09640cb80f2 0x13fc22680530196)) (q (w 0xab469580070b4a 0x20c28c81270062 0x14e1cb801d0066 0x212421182f50c91) (w 0xe2410340cb901e 0xe542d740e785ea 0x5fc03881a909aa 0x102404980e70fe2))) (q (q (w 0xafa073c3f7082e 0x19443838ba3041e 0x22cc26a861710fa 0x1ca43f583ab02fe) (w 0x40e2b581510456 0x1f341cb80cb01ce 0x24d42b5828a81cf 0x22b2085c1510792)) (q (w 0x2fac29d8b750b52 0x49c01880530f9a 0x39c27f80830a32 0x1f3400380330216) (w 0xc45f5853b00a6 0x740418519024e 0x19bc15585e681cf 0x96c32983fb0236)))) (q (q (q (w 0x15ac0a888ad075a 0x21f45b385f28217 0x35d4085410f8be2 0x1134000864315d2) (w 0x9c049809b0ad6 0x22ca081c1030456 0x13fc06581030c6e 0x39c2268bff0b42)) (q (w 0xcc00382ff003a 0x2fac29d80530f9a 0x20c28c81270062 0x22fc18a825c8197) (w 0x170426384c91422 0x16ac2de84170812 0x2d74392894f10f6 0x224c3298707050e))) (q (q (w 0x431b887d0c86 0x2df4073c56b0456 0x1c743a487470eb6 0xcc041853b0196) (w 0x49c018801d072e 0x1c02987cd0a32 0x133468c405397d6 0x2d0401984810197)) (q (w 0xdd4029874f0106 0x7428c81270062 0x10ec1be81cc8207 0x40c235846f0666) (w 0x120419d858e8217 0x20c00e8b410066 0x1d3c3a380070a32 0x40c0c9411780a6))))) (q (q (q (q (w 0x1c2c35a847d06ca 0x42c4e187cd0c06 0x1d3c209844d08de 0x740298b410106) (w 0x49c0188375022e 0x117c1c741038a32 0x64c1b284870572 0x22140f382170196)) (q (w 0x196432086b5050e 0x1c3438580a70c86 0x15ac11586030e02 0x25c3a3871d0f9a) (w 0x12040418b410826 0xdd43a7801d0066 0x14c28c81270062 0x1202065c10314b2))) (q (q (w 0x1c7401980830922 0x32c050873f0e8e 0x40e00e80531682 0x40c065817f0f19) (w 0x39c442410b80a6 0x13c2f78e2c81cf 0x39c06180db0d02 0x1e340a880270216)) (q (w 0x40c3a7872d0fde 0x12045a080070196 0x49c018801d00a6 0x7601980830a32) (w 0x2c4046404f88ba 0x131c0c486130bd2 0x28442538b4b02be 0x36fc41482f506ee)))) (q (q (q (w 0x946dd80071066 0x224c33985c3110e 0x18dc31f863d0d32 0x1f34115817f1166) (w 0xc42c6878d009e 0x200c00e8519024e 0x43f7872d0066 0x7444e801d092a)) (q (w 0x15ac20986ee80a7 0x125400e408d8002 0x21241eb89348163 0x39e6dd801c8197) (w 0x22cc07384bf0f1d 0x32c301870d0c82 0x1464029801d0106 0x236115808c8207))) (q (q (w 0x1c11184950f31 0x234407801d0496 0x20c02981030716 0x13c06141038066) (w 0x28bc2c1404f8206 0x36fc3b484cd05fa 0x74029818d014a 0x13c05880330f0e)) (q (w 0x9cc6dd87708207 0x294061854d0832 0x1b1432088b30462 0x40c171824715c2) (w 0x14c00e808302fe 0x1a92081c04f000e 0x101420a8185093e 0x92c3c7831d019e))))))) (q (q (q (q (q (q (w 0x1e1c003801d01ce 0x13c05880330206 0x204200ec0530106 0x9e46fe40339c12) (w 0xc4402813f0066 0x146440880fb1b76 0x88a019cc15003a 0x1cbc0c0404f8496)) (q (w 0x104c2b583731b76 0x14e019822b0002 0x20e00e8dbb1095 0x27b409f827918f9) (w 0x32c04180fb0062 0x1464019804f00a6 0x14e507807c8067 0xc400a889d107d))) (q (q (w 0x2c600e851900a6 0x13c40840338066 0x7460a80830162 0xc40198aca809f) (w 0xce28c804f002a 0xc400a84950f35 0x13e019801d0a32 0x1e6406781850419)) (q (w 0x1e6c3c3878f176e 0x4fc44e8dbb00a6 0x94414d801d0192 0xce0038033009e) (w 0x13e12586330ac1 0x12e400382230f35 0x2044058824b009e 0x146401880150106)))) (q (q (q (w 0x32029cc15003a 0x5cc4df853502ba 0x15c09980388107 0x10044f684748073) (w 0x741c2800d08c6 0x158404186830072 0x14c128817304b2 0x29dc0198359182a)) (q (w 0x9642b080830d06 0xd6460a805304a2 0x178406340338066 0xe631f85f5013e) (w 0x5440138ba30346 0x14e4568bb303a2 0x1d743fe873b02dd 0x18e400e80150066))) (q (q (w 0xcc1fc40578ca2 0x541d480838efa 0x7400a8869003a 0x32e00e82f08163) (w 0x7ac0758a890bb5 0x2e8c26a85f50e0e 0x18fc43e8bb3115a 0x5fc0d180db00e2)) (q (w 0x1ff439d80270162 0x35b4408875d0196 0x7400a803306da 0x22443cd405780ae) (w 0x7400a8057019f 0x18546bb831080af 0x7400a80ce81b7 0x3ac0f585aa819f))))) (q (q (q (q (w 0x171c5d988ad1746 0x1cec06d870d0cb2 0x9c05880150ffa 0x20440658057019e) (w 0x541b6875d1ada 0x37a202bc033003a 0x743ae88690752 0x15cc13b40b18066)) (q (w 0x411585711b56 0x16b406140cb85ea 0x9f458682e50196 0x1c7c3b8845505ea) (w 0x9c2be81610136 0x32e48480a102fe 0x15c01884bd0ef5 0x53c01840cf8a32))) (q (q (w 0x33a073c51900ae 0x1c06580e70136 0xc401980a100fa 0x32e058851900ae) (w 0x67a067c03311fd 0x26c3b48161072e 0x32c019880f097a 0xfb428c80570062)) (q (w 0x27604e822c81cf 0x3ae28c80570062 0x1f3411588c90755 0x3ac3b4821104f2) (w 0x39c4848b3d101e 0x146402b80310196 0x32e0198289031e 0x8ea073c3cd0f99)))) (q (q (q (w 0x284075c0cb0066 0x32c5f5879881f7 0xe44247807e8207 0x8ac13b80990726) (w 0x1c843c2855108b6 0xbd422a828f0ae2 0x1f343af83510a2e 0xcc3c385ad09f2)) (q (w 0x24245f5878f000e 0x146402b803100fa 0x3ec03e81031ada 0x15c01880cb01d6) (w 0xd1a03fc0b10a32 0xcc5a440998142 0xd5411680330132 0x146402b803100fe))) (q (q (w 0x146402b803117de 0x266019839a80ff 0xc404c820500f9 0x27204cc51900ae) (w 0x2760a288051212 0x1f341158995029d 0xc404e87690422 0xcc3a4851900ae)) (q (w 0x74408807f0132 0x34c03f409987da 0x8b204ec51900ae 0x1d7404e82050142) (w 0x15c0188033003a 0x2424067409d8a32 0x15c01880a100fa 0x60439f407d8a32)))))) (q (q (q (q (q (w 0x2742b2809917d6 0x8b43a3871d00fe 0x15c01880cf1212 0x12d403e80330a32) (w 0x9140184057819e 0x7428c875d002a 0x15a03ec0570066 0xf746f4407f848a)) (q (w 0x541b683550746 0xcc00e85190062 0x36a03ec07f00fa 0x24c31c889f0b12) (w 0x2765d986510133 0x1c1c10781bf0185 0x13542238c8510fa 0x5fc04e815100e2))) (q (q (w 0x2e8c00a873b0ffa 0x19443578bb5115a 0x27600a88690eba 0x21a43fe873b0131) (w 0x37c400a875d013a 0x541d4803300ae 0x146403f8031003a 0xc400a808300fa)) (q (w 0x7600e851900fe 0x21ec565403390ce 0x1d46b2876280af 0x86203ac01d0eee) (w 0xc2439e407d8426 0x1d9400a877d06ea 0x71c3b8407f80ea 0xdac10e877b13d6)))) (q (q (q (w 0x1da2041c01d0eee 0x1cf43b780831256 0x1fc00a877d06ea 0x1cf203fc0750eca) (w 0x1fc3be83751136 0x1c03a8765002a 0xdd400a877c80eb 0x94c127873d0eca)) (q (w 0xf0c3bd407580ea 0x1d43af801d0eee 0x9c31c82c880ff 0x7f46368a050ca2) (w 0x20e0bf81510142 0x1d7c00e87770e3e 0x27639e876500ea 0xd5403f84770745))) (q (q (w 0x914050876f013a 0x30f203fc24b0e7a 0x7403f855b00ea 0xfac1ef82ee80eb) (w 0x1fc2ae80750ed2 0xa7c10482cc80eb 0x90c1068513135e 0x15d4214823880ff)) (q (w 0x2d745af8220813b 0x1422058c88502fa 0x1d43bc40cb841a 0x33e23482d080eb) (w 0x20fa069c16d00e9 0x19d43ae40db814a 0x3ae43382b70136 0x26c3ae83e301b5))))) (q (q (q (q (w 0x3ac3f482450aba 0x9e446f40db90ce 0x1afc0d340eb8fd2 0x1fa402b801d0e0e) (w 0x21a400e886309c6 0x5fc686405781d6 0x30c2b5801d10c6 0x3ac4348057037e)) (q (w 0x15e43380db00ea 0x15c15b867510cd 0x1d4246831a81d7 0xcc43180a1107e) (w 0x244c287d081f7 0x1ff418d84df0886 0x7f4050883f00ea 0x1d7407d803310c6))) (q (q (w 0x15e02b80db01d6 0x157428984490b0d 0xd206dc245041a 0x8146f740eb803a) (w 0x3ee02b879b0492 0x224c45f8b970bf1 0x15ac066870105c2 0x40e17a84db10f6)) (q (w 0x37406b802f0249 0x40c6c5402f80ee 0x1cec0c3822f016a 0x74192879b0002) (w 0x1f442b58d0d030a 0x1c017805b1582 0x3ec3ae8359097e 0x1e6c00e8249064a)))) (q (q (q (w 0x1d2017c86900ae 0x6fc03a405b87ba 0xbe0178866816b 0x92417880db0fd1) (w 0xbe01780570f36 0xbc41e6835f0fd1 0x15c3cd8249005e 0x69c01740d790ce)) (q (w 0x18f44438033006a 0xdb2017c05701ae 0x24c43f4867b091a 0x1e6c00e8325005e) (w 0x35e4088057006a 0x35c06dc09b00e9 0x32431940d78182 0x9242ae80d70eba))) (q (q (w 0x35e02b879b006a 0x1e6c06b81b710cd 0x30bc43340fb80ae 0x1e6c050883f0217) (w 0x15c07d875d01ae 0x359400887d081af 0xc9443380d710d2 0x4602b879b0066)) (q (w 0xdac05784850c15 0xc944568bb30292 0x1ff439d803302a2 0x194c31f86b500ae) (w 0x1fa443e87071512 0xbc06b88690022 0x15c44e80348067 0x2042019c0330eba))))))))) (q (q (q (q (q (q (q (q (w 0x15c3cd80330216 0x2e5c0a485ae8067 0x162436486af0dd6 0x544049809905ea) (w 0x1c6a1875d1096 0x30bc1928811113a 0x1cec0198035003a 0x15c3cd80010ffa)) (q (w 0x21a401780110fd2 0x1984027403381ae 0x21a4017801d064a 0x20fc050875d01ae) (w 0x219c02b80110066 0xbe6cc80748023 0x1d2019c24f00f9 0x154c5ff404f84ea))) (q (q (w 0x203c6a0884880af 0x7417c884480fb 0x2be05a87cc8133 0x1d206bc16700e9) (w 0xdc410140fb829e 0x328c332410b8762 0x31dc17382f7117e 0xa1208bc5511126)) (q (w 0x12840c381170dc2 0x288466884a30db2 0xdc405c41178a0e 0xec4647899705ee) (w 0x1afc44986e518ee 0x45a05cc5510d76 0x16545eb80b91636 0x141c2a8859308b2)))) (q (q (q (w 0x27b4245878e8173 0x313a08bc19904a2 0xb5c5f984ef1106 0x141c2a884a715c2) (w 0x2bf45f9411b88b2 0x2ba43728c7709de 0x46c35d86bf1126 0x8ac5ac811702fe)) (q (w 0x13740ef84df0f9a 0x2f5c00a80b9099e 0xa0c2c984590996 0x2e628385510b2a) (w 0x2e439389ed0e5d 0x2e600a850717ae 0x45e6dd807f0fb9 0x1f340ef822f0945))) (q (q (w 0x45c1c586090456 0x1c4c38a892d19a2 0x2e62a880150172 0x1062033c25100cd) (w 0x2fbc1f5880b05c6 0x9e44f688450716 0xd6208bc01d064a 0x37204cc3d70132)) (q (w 0x218404c816500f6 0x9440528075022e 0x1ee00a801d0fc6 0x1a0a04cc4330665) (w 0x7419240dd937e 0x1f9208dc797022f 0x138445c4125802a 0x4b607b8328824f))))) (q (q (q (q (w 0x49c162854b1801 0x5540288294825f 0x16dc209860d0c96 0x684039806907fa) (w 0x138c00a8c970afe 0x194415e82c50226 0x7e438e8747008e 0x138c032832280a3)) (q (w 0x7e40238651058a 0x1c343a3871d0c5e 0x23c2d5405180a2 0x44c37184e300a2) (w 0x11c32882bd058a 0x1c7404b85b303f2 0x1463ad80a70e8e 0x1963ab801d0eb1))) (q (q (w 0x1a3c24d405180a2 0x1a8c0ad82ad1076 0x74278838d0666 0x20ea02cca6900b2) (w 0x16600e80591982 0xd1c0b884970911 0x169453480590142 0x1641c2838080b3)) (q (w 0x1641ec858280b3 0x16602c84330082 0xccc21984290101 0x1a6278805980b2) (w 0x1a402c83e50b05 0xd8c2788099118a 0x1a61ad80e880b3 0x1642039c37b17e1)))) (q (q (q (w 0x492040c37b0a1e 0x16602c8011003a 0x25ec03a809b068d 0xf3c608408f80b2) (w 0xb04214808f032a 0x25e400e81e300b2 0x166160842900b2 0x74596817f0069)) (q (w 0x1e5c13a8a84811f 0x86c052817f00ea 0x1d6404783cd0462 0x23e115801d0142) (w 0x442cc8b61108d 0x15ac115808f024a 0x1d64000805910ca 0x211a047c01d0142))) (q (q (w 0x44003859909a6 0x41a04cc01d024a 0x29403a80f104d6 0x23c3e6809902e6) (w 0x23e00e80a10eb2 0x23c21580a500e9 0xd9a047c01d101a 0x9ac073409988c2)) (q (w 0x44083812504ea 0x39e21584330806 0x12241b28d09000d 0x10ac04c884701ce) (w 0x29d4052807502ce 0xe5c04786370cd6 0x23e00e880d05c6 0x2c3204cc4270745)))))) (q (q (q (q (q (w 0xecc013817f193a 0x1f9404c83cf0eb2 0xbd40928011084e 0x20ec17f81b5108e) (w 0x44003880d011e 0xe02047c01d024a 0x4421983e703ee 0x6b2073c01d024a)) (q (w 0x28441d8427061e 0x10cc04780e70eb2 0x23e00e81250022 0x20ec180806b063d) (w 0x63c01b87590142 0x5ac06d4037803a 0x1a1c232841d006e 0x494008837f061e))) (q (q (w 0x743ac80a11076 0x2841d1883a806f 0x1c2073c01d0eb2 0x170c06a80ad099a) (w 0x5fc3118c850c7a 0x942f040ad804e 0x18f42fa85c3018e 0x782063c0270c7e)) (q (w 0x2b404f80c71166 0x1cdc3fc81cb0a2a 0x1f9409280110766 0x1f32056c01d0eb2) (w 0xe2063c8b302ea 0x18f42e1819d03d6 0xea01cc02702fe 0x67406a81e50092)))) (q (q (q (w 0x17c063863d0b86 0x39c21c843d015a 0x10d4423809b00ea 0x5fc02c8865083a) (w 0x1d64013818f04aa 0xecc0478037101a 0x743f281250022 0x122409c80388077)) (q (w 0x9401d87590ff2 0xdc406863d0b86 0x49400883b3011e 0x1ca01bc01d0fca) (w 0x23c4238037003a 0x13445f84037803a 0x31a01cc01d078a 0x23c01d8039006e))) (q (q (w 0x9543ac80a11076 0x49400883b3031e 0x2fc201bc01d0fca 0x28441d803707d2) (w 0xde047801d0eb2 0x20ec10583e90101 0x1334274838b0a7a 0x34ac3e68dbf0352)) (q (w 0xdec423805910ca 0xd40bf808f17e2 0xe600e81250022 0x164421a83490a05) (w 0xe428a80770a3e 0xdc092801107ce 0x23c00e8bf106f6 0x2dc11f40398602))))) (q (q (q (q (w 0x15040bb845714d2 0xbd427e84cd09d2 0x34ac11985368077 0x2034262803b09fe) (w 0xdc02c88650072 0x23c5f8837b108e 0x4940088035031e 0x71201cc007003a)) (q (w 0xd3c28a853d0252 0xdec006846500ee 0xe41e8841d17e2 0x494008808f006e) (w 0x10bc03a4039803a 0x1ce09680748077 0x149a03bc43100e9 0x5fc04d80750d9a))) (q (q (w 0x23e08680748103 0x2e9c39285b5057d 0x1c1c32986370456 0x172056c8b310fa) (w 0x1914003405d83fa 0x3566048578818f 0x42b5822b15d1 0x3a6156801081cf)) (q (w 0x14ec1e180bf1079 0x20ec00e83751072 0x2fe00a80110182 0x227c3e681bf0d41) (w 0x14845ea86e30ad6 0x20e441e832d06d6 0x40a086c83b003a 0x1f34066822b05ca)))) (q (q (q (w 0x1e346958007097e 0x2fc3a7872d0786 0x20e400080150022 0x12ea081c83b003a) (w 0x27ac41282f51456 0x94c00384f70aba 0x4dc0a580b30f1a 0x38942d08075089a)) (q (w 0xdac081883d0b46 0x5400880bf0e9e 0x172441d801d1072 0x40e41d80bf0e9e) (w 0x1e34129810d0611 0x2fc3a785750786 0x13fc41d801d1072 0xbd4412410d8206))) (q (q (w 0x1c2ae89eb120e 0xdac059878d04a6 0x20ec00e88390b92 0x5400884ff0002) (w 0x121c17a814c8227 0x1c2ae89eb104a 0x52c059878d04a6 0x20ec00e883906d6)) (q (w 0x1a400a80110002 0x44c2668583080a 0x43441e8e2500ea 0x2fc3a7810309fe) (w 0x40e50388028167 0x20ec05f874f0166 0x2e9c6bb80448167 0x14cc41e40459486))))))) (q (q (q (q (q (q (w 0x1bec2df86e2817f 0xb2089c4df021b 0x44396874f0106 0x7441c80b3002a) (w 0x26143e6402d9076 0x2603a800908ee 0x443a78c1700f1 0x20ec00e8839002a)) (q (w 0x1b1431281850b92 0x20ec00e883919a2 0x2fc05941258166 0x1e3404d8008817f) (w 0x2fc2e489550e9e 0x1fbc092880301fa 0x20e415b84df06de 0x26059883b003a))) (q (q (w 0x40a005c00b0ced 0x2cc004802d0cf6 0x2641d801d1072 0x42016c26f00e9) (w 0x35fc70840b39306 0x143205fc22b003a 0x743fb4103887e 0xee412041258ff2)) (q (w 0x36ac03c41298666 0x8ac26680150022 0x4c61aa839e825b 0x1f32096c12d0095) (w 0x4a4216812d09e6 0x1d2094c1291ad2 0x304094412d891a 0x42094c0a10012)))) (q (q (q (w 0x1ac00441338866 0x229440741378142 0x5fc16e8099026e 0x20c050800906aa) (w 0x218439c801100f2 0x2664328015003a 0x26405083a50011 0x74430808306aa)) (q (w 0x28400488650e72 0x20e00a801100f2 0x26606082b7006d 0xde060803710bd) (w 0xda09bc3550749 0x2415b81370786 0x5400880790142 0x18045b386b6806f))) (q (q (w 0x136444f85f1024a 0x1944329854b09c6 0x7c45da8127025e 0x54400a801100f2) (w 0x1d404f87cd037e 0x1cd209bc0370136 0x2c409ec737003a 0x39c32c864118da)) (q (w 0x4403c87010e1a 0x24fc12e40b1802a 0x176c2dc84c90bfe 0x2d7c5d1822b0e6e) (w 0x54008807916ba 0x202c02985aa8287 0xb6c1ef8735108a 0x43c3238143003a))))) (q (q (q (q (w 0x2e8c5af8b5d024a 0x49c2b58c6d1766 0x54008807902a2 0x105c43d8a890456) (w 0x2c44a784050742 0x14e0508009026e 0x5400885a900f1 0x43c51e8052821f)) (q (w 0xde01b81370162 0x1e4029c3c310bd 0x2c604c80150022 0xdc098806b0985) (w 0x156403c818f0132 0x4404180b106aa 0xde0508009002a 0x1e41e1813d0159))) (q (q (w 0x54404180150022 0x74405406b806e 0x1ae03582ea8133 0x227c092813d003d) (w 0x24c27684d909c6 0x2ed40978651013e 0x54008807903e2 0x7e01b81510106)) (q (w 0x7e00f806b01b5 0x1f3201bc0991019 0x36c2218985110a 0x18e40bc80a10012) (w 0x4a403c8e450ca2 0x54400a8011003e 0x4a4443870480d7 0x284004865f099a)))) (q (q (q (w 0x4403c806b003e 0x39403a406b802a 0x1ac31e809b1166 0x4403c80a10012) (w 0xc2200fc01f002a 0x243ed406b84a6 0x1e600e81b08013 0x27ba041c22d0011)) (q (w 0x7437c4093841a 0x2b600e8e1a8133 0x1a12058c33f0011 0xa1c1c740db8436) (w 0x43e2a8856681cb 0xfca093c5510931 0x2142f441298a8a 0x4be28a8010810b))) (q (q (w 0x42098c2a30021 0xad40084137853a 0x51615980108287 0x420a4c2a50021) (w 0xac4008414d854e 0x54621a8010829f 0x420aac5a70021 0x1694008415b8b46)) (q (w 0x462d0801082bb 0x11ca0afc58d08e9 0x40403a41618b1a 0x3be07780748203) (w 0x1d2078c0f100e9 0x110403a4167888a 0x136026807482d7 0x1d20b6c27900e9)))))) (q (q (q (q (q (w 0x9cc03a416f84d6 0x5960b2807482e3 0x1d20b1c16300e9 0x12403a416982d2) (w 0x5660ac80748093 0x1d20abc15700e9 0x41c03a417584f6 0x4160828074820f)) (q (w 0x3ca03ac10900e9 0x3dc14040f381ee 0x3de07b868e8213 0x1aa0bbc0e904bd) (w 0xdac0e34179843a 0x5e43f3806b000e 0xc405087450332 0x5e661887d5031e))) (q (q (w 0x1d140bc801d0189 0x13fc0ad40c58142 0xf0409a816082f3 0x5861e18782826b) (w 0x314004889d01a1 0x137c0ba858a81a3 0x241b08031099a 0xf343dc417d818a)) (q (w 0x220c0c17502e2 0x19040c080c50a12 0x3440be8b1b0d8a 0x5f648c889a81a3) (w 0x5f46a1855711fd 0x2c1c06280091af6 0x3140688782818b 0x5f6124820481a3)))) (q (q (q (w 0x98a0c0c0e9046d 0x3140b040ef81de 0xc601880d10fce 0x32e2062c05b0741) (w 0x1d2068c17f1342 0x21c4e840758092 0x4c40ad4087885a 0x576098815c82c3)) (q (w 0x3420089d702bd 0x4c453b82a1070a 0x52402f400d82e6 0x5140ad4149829a) (w 0x40e08186e6828b 0x57e0ba8a7f09ad 0x161a0c4c1750b0d 0x124198418d82e2))) (q (q (w 0x4c416940938126 0x66611282d28327 0x3ba099c13302b9 0x1dc19940ef805a) (w 0x3ba0cfc5871b1a 0x3a4555414f829e 0x5a4234849c8343 0x23a0d3c4f502b2)) (q (w 0x11fa0b5c16b009a 0x13fc0b041a986d6 0x2740c641ad8a4a 0x3be0778468831b) (w 0x536167814d08d1 0x55c02f802d0165 0x5bc12f415782c6 0x5bc16741b1826e))))) (q (q (q (q (w 0x2fba0b7c0d3026e 0x2dc4b440fd81fa 0x90c09f80dd0212 0x4fe098878a816f) (w 0x3720dac15102b9 0x5e206ec3d5052e 0xe6406a41798506 0x8ac00084db019a)) (q (w 0x14c3cb40d58ad6 0xb12029c0390b92 0x1f920dfc6590b2e 0x2740c440318062) (w 0x119a0e2c8610313 0x65c5c282c503b2 0x21f42e18653033a 0x20320cbc1fd0c7a))) (q (q (w 0x6fc3628b450b92 0x71e0fe817f0182 0x17c0248073011d 0x22143e680b3029e) (w 0xb43e6404982fe 0x1260bf88850092 0x35c02480c1032d 0xe401881c502fe)) (q (w 0x6243cc404980a6 0x12a2024c0530092 0x218401b809d05c6 0x3040df81c70d8a) (w 0x1ce2e4885e806f 0xde0f8817b006d 0x18940ce801b00d9 0x2c6a036c1f102f6)))) (q (q (q (w 0x218403684df0d8a 0x2761f380d710ca 0x18f444386fd00e5 0x2740c687cd079a) (w 0x137c1df4037806e 0x5ec432886100da 0x1f3411580d080db 0x1b432f802f099a)) (q (w 0x241e780c505ba 0xe402480d7006e 0x1e5a01bc03100a6 0x19201bc0370b92) (w 0x14e00f80498786 0x1b6018801f0eb6 0xc4036801f068d 0xd1c3ad406d806e))) (q (q (w 0x1cfa059c01f013b 0xdc0368783003e 0x1b60748266806f 0xde00480a5006d) (w 0xf0c01c889d10bd 0x5e429140c1806e 0x337c32986e5170a 0x2274432865f099a)) (q (w 0xdc06081fd02fe 0xe403940378062 0x14c0594037806e 0x1cfa01bc031006e) (w 0x1e0c00f80398b92 0xde01b8797006e 0x1ae0c7806b0069 0xb8c06681810f99)))))))) (q (q (q (q (q (q (w 0x19412485d70902 0x28404e818f006a 0x1ce01b800900d6 0xd2035c06b006d) (w 0x5f43ac40b3831e 0xc401b806b003e 0x90c0d3403780e6 0x6d4234406b809e)) (q (w 0x34c09882d100e7 0x2192060c037009e 0x6c43e640c581f6 0x1734015851d019b) (w 0x18c00180430ba6 0x260408f862b037a 0x614513897d19be 0x192001c1f509d2))) (q (q (w 0x172404e402b8b92 0x18e2e4874e8087 0x10c03180030071 0xe06080370056) (w 0xae122816f0815 0x20a001c0a10005 0x30401b80030056 0xdc0988ab68007)) (q (w 0xe001883b1b6a 0xc015c63b006d 0x18a001c0c10a72 0x20f201cc09b014a) (w 0xe40014043814a 0xae01580030336 0x5cc12180730325 0x26c01580370eb2)))) (q (q (q (w 0x4cc07940398006 0x2dc084822900da 0x90c09882d3059e 0xc01b875902e6) (w 0xc04d80390056 0xae09781608007 0x1d201cc131006d 0x4fc00140638672)) (q (w 0x10dc0674003806e 0x57410684d702a2 0xdc00181310266 0x1b402c81b280db) (w 0x26c0b640598006 0xdc121834700b2 0xe01c82370006 0x4ec3e680a50169))) (q (q (w 0x6e201bc17f0826 0x18bc01182bd03aa 0x2a04023870d0ca2 0x4f401b81f109d2) (w 0x5fc20983c3024a 0x92c09582368047 0x113c4d5403790ca 0x8d42ec80ab06a6)) (q (w 0x2d7414382830b62 0x221c3298b851222 0x18dc31e887d0d32 0x218401b80c30846) (w 0x1fec432801d0496 0x5fc0118b410e72 0xc400480030002 0x1bd40f780e48047))))) (q (q (q (q (w 0x221414380a708be 0x25c48887210f0a 0xdc0c08780806f 0x15fc38686590c82) (w 0x7412581170d56 0xd400187990826 0xc400480230e7e 0xde66586128047)) (q (w 0x2fc201cc0e913e1 0x9840b5804781e2 0xb6074802d02ae 0x46407f800f0089) (w 0x2db405481eb0bb6 0x26942e286530e4a 0x18442bd863f10fa 0x13540a5841b1512))) (q (q (w 0x3e0bf807109ce 0x16bc08c812107fd 0x7ac2a5854d0b56 0x2db405488b10116) (w 0x1c3432c86410e4a 0x1354273800f0e02 0xb420d817f00e2 0x49400180390a66)) (q (w 0xc32007c3c3027a 0x1c1c088872516ba 0x105c20486430ca6 0x22cc09d863710fa) (w 0x3c3e6822b0ad6 0x5fc1e18125027a 0xc401180530006 0x194c602819c801f)))) (q (q (q (w 0x108c31e887d0b86 0x92c1f1817f016a 0x219400e886103fa 0x2bf40ed8084805b) (w 0x2ac1a98307004a 0x87c59c8ca509ba 0x337c34480d9094e 0x1a6431c892d0c3e)) (q (w 0x194c32a80050036 0x2a4502864f0ca2 0x43ad87390296 0x1302002c1fd02fe) (w 0x2e1416284930282 0x337c32986e50e4a 0x1401684df00ba 0xf8c125886103fa))) (q (q (w 0x1ce41cb8865003a 0xc0bf875b0ff6 0x1600780230062 0x15ac43d80890e01) (w 0x3802007c0010456 0x1cfc1f18799003a 0x1601180050f2e 0x1400dc01f0061)) (q (w 0x161c03b8ad6800b 0x2502011c1750b0a 0x1b94193844b07d6 0x133403b8cdf01ea) (w 0x5fc0ba85850b0e 0x8c02581fd0006 0xb60528031000a 0x316c0ed84530b55)))))) (q (q (q (w 0x1adc318802513c6 0x87c65284dd05ae 0x1ad425388b11672 0x24b430f8cdf0d12) (w 0x25405180130c72 0x194432986550cae 0x52c0fe85cf140a 0x3b4119401382fe)) (q (w 0x10fc6b48b78804b 0x2fc201cc0250b06 0x10fc01c8045803a 0x4c0128d690b06) (w 0x4b400280090006 0x1401680090062 0x28e4634861c804b 0x5041b481dd0c36))) (q (q (w 0xb142108493037a 0x194c372862b1326 0x5ec0f884df19be 0x1042c081b2805b) (w 0xc9c1f5852c8073 0x1f34459804510be 0x59c01c858502e2 0x1940bd840500ee)) (w 0xc0188025005a 0x7ea01cc009000a 0x160c2c384cd02e2 0x1cc0050072))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119),(1,1032288),(2,138551351378046),(3,102),(4,14228652116),(5,279806488991789448601098485773),(6,596753900056949740349598933088),(7,2535568620894821892985499739537412),(8,15973728382),(9,4169401056006064381981),(10,1040449),(13,1572889),(14,2040049),(15,532505),(17,139095737466908),(18,7084306398314051739672),(20,1139516821147426860),(21,132504104591486),(22,4169401045559361740828),(23,139102516633628),(24,1572928),(25,9187347846251118592044),(26,2031656),(27,479174399515087967549069414077435322974214),(28,64080152745973660109733912),(29,121510733455388),(31,90673421170501635002310673),(32,139104396091610),(33,138552693194781),(35,1117004870324543516),(36,83571272654872),(37,16979787800),(38,112709404557340),(39,106115556016156),(40,9297843607026580955160),(42,572025879736934438),(43,9187478466036428636329),(45,121510329843740),(47,11678236816),(49,552187755378171936425761931292),(50,10201464856),(51,1121502422637944876),(52,139103052759124),(53,106113140097052),(55,61146779990770794793636717487437627398),(56,8389492772),(59,139103053766684),(60,16711491696),(61,75262163107543225411174485),(62,623986464710450696023807156321),(63,139101174177836),(64,8080543167739590942745),(65,136903425654868),(67,1603420570263396388),(70,563003285440184379),(71,990895282853085212),(73,7121285463106096824348),(76,132507057733676),(86,139104395894972),(87,3892674588),(88,1139531666231558188),(89,2031785),(90,12549718044),(92,5132066170109535359391126357024853),(94,307041169708493863709141647388),(95,1139543211170553897),(97,16711630906),(98,1135013217291304988),(99,24025939975),(100,12953395353),(101,1139527816665464860),(102,106111328272412),(105,106113677393948),(106,68727060734011),(109,7121240411162475331612),(110,40047374868729332716898314383076302944),(111,139104865845461),(113,427415755685924351888863206407067406483460),(115,227057540292667),(117,1974312),(119,7121298999197303144476),(123,864795044786577437),(125,136902150029340),(126,136902688120928),(128,88521089064988),(129,139102516641836),(130,990879889287643164),(131,990895282853199900),(133,32702415033070411727877012202427764908535597744134),(134,34156139337722495840395300),(135,38387896287281850478116914),(137,4169401049958750461988),(139,16711024680),(141,11275206696),(142,103367511445549188005748767),(145,235303877877796),(146,917571),(147,8376949637234073241966196017143814),(148,886398015157337913459365978116),(149,138551284424828),(152,12953575550),(154,67405658196827444154982497),(155,106115691405438),(157,68725651234852),(158,917511),(161,12819095678),(162,15973343358),(163,9187446939737579135071),(164,106115691053182),(166,58337607600937221424660524),(169,777516414146263070494477877274),(170,130856783429758),(172,106113677910044),(173,15973466238),(175,9335043411976604975132),(176,15973490814),(177,88520954880028),(178,106113677860892),(180,106113677795356),(181,7859236316688710729756),(182,139101174472732),(185,106113677860960),(186,139100904849436),(187,12617998462),(193,4612172460517820334109),(197,7583785005),(200,41375973990953737147179046127867764760),(202,8892321545959897243744),(204,8892199942722040365201),(207,16980082716),(208,102815679848574),(209,14648101939497249480710),(210,172884213976875019073042607104849283973126),(212,106389641527148872808865824),(214,111228296415274018663956528),(215,4612194978516494196765),(217,139104328581165),(219,136902687924377),(224,103365905317932),(225,20671053865),(228,1062952877964754988),(233,1657386792527724591),(235,115464000900497403604779055),(249,279803768023161510011229995033),(257,158471136067117589551607054342),(262,139101174472748),(265,106114751733804),(266,6491133664182408714042635960057862),(269,132504104607788),(286,136903493492932),(306,106390158108042179981795401),(308,106115557187628),(312,69827377897517),(319,1135012671898730541),(326,519972560543223766163619605086582148825094),(329,4259943249667425820696730748161613571557761030),(332,106115691405456),(353,1603343595455717421),(355,945892580172179116144766713887),(372,9335119975916029411356),(379,179226167279687),(381,68727060521001),(383,1638599),(386,58492968690803916469930165103328043077),(388,136901546942560),(395,1585320401456996369),(396,227057674633275),(402,16107044904),(405,1824016129241743426),(406,1080980467190964308),(410,69826572034089),(414,122609909063777),(417,572019281593180205),(422,1080967272178647098),(432,139103053717532),(450,132505178087520),(451,12953313433),(467,8376927354313366073593301930885160),(474,12885819456),(481,8389533737),(483,139104865722396),(487,119311307055200),(517,12483174445),(519,485944323932279371016095793555233139138566),(564,106114751643692),(580,999920077515260000),(589,139102516641888),(594,563017029804990505),(597,1603350194404491300),(600,1603402428120211564),(607,11342651478),(613,14093884494345342296155),(626,14093884494344469569567),(629,14020088513050138386517),(637,131399223214125),(638,495455339551440937),(644,139102516641820),(648,120960574881933),(649,1139516820946157612),(660,8892321554204019794016),(665,1024045),(668,16913465389),(718,38083487868848175575072774),(725,1783450743219552262),(726,9335016377732713349272),(727,1783483732595408962),(729,1787965337157812228),(731,1806001730732261442),(734,1841997538375368710),(737,3481897),(741,1769972933713297474),(749,262470491963644309505084358662),(751,14757800630218742456338),(757,508967235394838564),(764,3911101602428839051268),(765,19948973259217896451653636),(770,519972560441794387891505622361117085007878),(784,93089723287726253592936454),(786,3547433),(791,3547437),(797,136903493427296),(800,3547445),(801,3383611),(802,196820501061639),(812,3547457),(822,3800443658184346435657),(828,4169401056556357263405),(829,508960089106292781),(830,15237839337042702377063),(833,7121298997547969486944),(836,3481969),(837,3514711),(844,3383639),(845,58487999436068769448842695510788816902),(846,1004424227301081185),(858,3514721),(863,3449189),(873,12483289211),(876,23891640387),(898,195720317870121),(998,1523770),(1046,1135026411431264342),(1048,12987016787981905403921),(1085,208915598770235),(1091,3481957),(1097,3383655),(1098,2941285),(1102,16711852185),(1113,20670013481),(1129,12987079838376689066016),(1136,3383679),(1139,314473646569925404647941193808),(1156,136903627808952),(1159,314473646569911886701293961296),(1170,572019281995628589),(1174,3416421),(1188,1607853794636169308),(1193,131955623657584),(1207,210565000568945),(1208,534855084076568316182245810279),(1227,13577375657532561612880),(1239,106114550341785),(1250,99136086636484344456749124),(1269,136903627571353),(1283,16711753881),(1284,62129789337645),(1286,136903493230745),(1287,136903493427353),(1292,4612194984565083340848),(1306,139102986403949),(1308,162730942472200),(1337,68726725247012),(1339,12953575568),(1341,995415928669397190),(1343,139102919524565),(1381,16711688250),(1393,14093884496544566927422),(1417,563017029805178916),(1421,23891640361),(1425,16712007873),(1436,195720653922340),(1437,14093884496544566927454),(1462,1441205211435089949),(1514,4612235519711716933712),(1515,14093884496544365551703),(1526,990910679573168328),(1528,16644784332),(1537,136902688120985),(1541,117111478845593),(1544,1139531116745236680),(1559,136903493492905),(1568,1612353545167495235),(1569,9187559540725326028968),(1587,240189082819596848264240037894),(1591,13208440776058034905161),(1595,1612358493171146822),(1600,195721459277865),(1605,563017031214563376),(1607,111225861386506744732852297),(1612,1121513418694000809),(1623,136903963369685),(1630,118211795796121),(1636,25390246441303524050518020),(1640,23891681325),(1643,1711437685778554909),(1645,14228324381),(1647,28253716516),(1653,195721459277860),(1658,69827377897508),(1670,68727664943140),(1678,12987512183940916576288),(1695,552159645417589406302116479056),(1701,572019281995890733),(1702,2892085),(1714,12953542825),(1730,21103786607843360405955800021114101766),(1749,7248166953),(1750,572025879736934448),(1752,4685981960860659482665),(1753,16711688379),(1754,16644243541),(1761,11068532868722635128873),(1811,1139527259594784796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x102022c3e30961 0x221c022885f010e 0x1f3426688b30c7a 0xe41b0802f0b06) (w 0x14001802d00ca 0xb6018802502f6 0x1aec2a686990239 0x7543828dab0b3a)) (q (w 0x18ac15d8dc3007e 0xf2c66f88470ca6 0x52c0bd81f11822 0x10426680010006) (w 0xbc1f08a7e805f 0x3dc06f82570082 0x19444e885f015a 0x2940048013027a))) (q (q (w 0x94002802d0006 0x161a009c01b0062 0x2940ba858505d2 0x6c44e80088037) (w 0x4c3cb80050e7e 0x281c0868786800b 0x45c002818509be 0x1cfc3c180030f2e)) (q (w 0x4c3c1801f0026 0x2d406a87cc800b 0x4e00480a50012 0x224c07380c7001d) (w 0x2d43e6887b0e02 0x1c40c383970002 0x3322007c01309b6 0x12842418337012a)))) (q (q (q (w 0x30bc394821518ce 0x63c0d78035097e 0x52c0388187072e 0x19040c1820103de) (w 0x19645b6870b0d6a 0x1c1c35f86d90e1a 0x6e26d841b0afe 0x326409081a90e91)) (q (w 0x1c743ac81910c42 0x1ad45b686d90036 0x1c2c32c86410d7e 0x7bc100870d0e0e) (w 0x106c0a581830afe 0xc400984db001e 0x2ca007c003000a 0x3e002800f00f2))) (q (q (w 0x19aa009c1b7101d 0x27142038411074e 0xb8c1b582f50cda 0xc00380130002) (w 0x12fc03c87fb031e 0x14007875b10ca 0x144328a0d0012 0xc400f800f0eb6)) (q (w 0x3c0ba819e801f 0x283405280088037 0x12c012c18f006a 0x3c002801b003e) (w 0x234009400f8062 0x5dc3e684bf0716 0x7c00480510cf2 0xc00780350062))))) (q (q (q (q (w 0x142009c005031e 0xc400f80090342 0x3c009827f000a 0x6f4005852a8027) (w 0x343431786e50ad2 0x1fac36286bf0a02 0x19ec66885eb101e 0x7e426f8007036e)) (q (w 0x30bc3a4400b830a 0xd4009800b0226 0x63c001801f030a 0x2e018800f000a) (w 0x63c00580790069 0x58c082400b800a 0xcf434e805f007a 0x440a281bd0286))) (q (q (w 0x1b1427f862f02b6 0x94c4f58cd11412 0xc26f8185006a 0x140c7832503f2) (w 0x63c0758031001e 0x2c00f804b000a 0x2e00280250062 0x240898c990e91)) (q (w 0x194025824900a2 0x7c0c2800b0eb2 0x1600780050006 0x260dd80f904b9) (w 0x324002c0050061 0x3e29988608017 0x26bc0cc838700bd 0x4601582430262)))) (q (q (q (w 0x6e601801390be 0x58200fcc030f2d 0x6c00f81f509f6 0x46a00dc00b000a) (w 0x156a00fc0050192 0x1e5c012c4c304a2 0x146400d80050016 0x74012400b803e)) (q (w 0x1b940d6401f800a 0x33440fa836b0d7e 0x7c009880d09be 0x63c00d80050006) (w 0x740d9400b8016 0x161c03b80408027 0x26c025401b8b0a 0x5b400d885e803f))) (q (q (w 0x6c0c580cc8037 0x7c002816d0026 0x74007400b8016 0x3c0c58aca801f) (w 0x2e002800b0a72 0xb3416a81690291 0x9341288796801f 0x7e12180048027)) (q (w 0x2182012c0a50105 0x3a016c865003a 0x1e644328213049e 0xf1c2c3402f809e) (w 0x2c00280fb009e 0xe60058005018a 0xf6002800b00fd 0x10c01e8cdb0071)))))) (q (q (q (q (q (w 0x83408140398072 0x1060058005007b 0x283c3ad809b005d 0x310c591402f90ca) (w 0x2194017818f003a 0xe4020800b000a 0x4dc134825e805f 0x3c0b2814c8073)) (q (w 0x1cfc12787588083 0x1cfa009c0130087 0x13c020800f0426 0x1400f8042801f) (w 0x3e0058005001e 0x80a021c1170069 0x52412d806101c2 0x3472022c2b70506))) (q (q (w 0x11416981550272 0x322c0e9852109fe 0x6dc396880306d6 0x1c043218035141e) (w 0x1c2c35a87090d12 0xc20d84db0afe 0x15ac002800b0426 0x1f32022c22b005e)) (q (w 0x2c00280450072 0x1e5c507878c8073 0x1400980430072 0x4541014013814a) (w 0x11f40e98a19090e 0xdac34486b51062 0x15fc3a487090e16 0x1d640328c2f09b6)))) (q (q (q (w 0x4c3a7871d0e7e 0x2c00282b7014a 0xbc001800f0836 0x7c1228758801f) (w 0xbec0574013800a 0x140278040803f 0x4400240398016 0x283c012401190be)) (q (w 0xe40028011004b 0x4426d8a728023 0xbc00180390836 0x3ec3ac401182fe) (w 0xf7c01b87488073 0x15743a88b390956 0x1c1c04a89090d7e 0x15fc3a7868b0d6a))) (q (q (w 0xe420d80a50246 0x1c743ac806509b6 0x40bf80130022 0xbc00580050006) (w 0x91401a4003801e 0xb32008c005001f 0x4c4167815908d2 0x140088013809e)) (q (w 0xac02f40118016 0x86c168815902d2 0x14027885f0262 0x7c00282450016) (w 0x4c008802f0016 0x98a002c00b000a 0x26c002400b8202 0x20c41d40038006))))) (q (q (q (q (w 0xed400d802c800b 0x29da008c003002a 0x59416782d500f6 0x744a982450006) (w 0x541da802d02da 0x4600883970006 0x4e42f80ad1075 0x4400985090105)) (q (w 0x541da802d02da 0x294008c5330006 0x7e04d80648037 0x6ac07182910b55) (w 0x18bc00485b3007e 0x2c6c35d86c50c86 0x8ac0018571030a 0xd2004c0950146))) (q (q (w 0x4c13687cd017e 0x541da885f1076 0xae00d802d0006 0xac0418a0f003d) (w 0xc00a83b50036 0x90c06e401b8022 0x1d640ca8173079e 0x107c3e6883b0136)) (q (w 0x129400484050836 0x4f40928015076a 0x217c001856509d2 0x4400d8035031e) (w 0x7c01283b48013 0xc00a80110012 0x4606480308013 0x16f42b684591675)))) (q (q (q (w 0x6e33286690b96 0x2f5c14685490239 0x181400d82f708aa 0x31dc3228c410996) (w 0x7a434c889311c2 0x24941b883690d76 0x137c6a585070946 0x61400080030012)) (q (w 0x96181801b800e 0xc00483350069 0x2428c81b28057 0xc00a803102da) (w 0xc401280fc805f 0x960158003002a 0x24637882d0ab9 0x54018802b049e))) (q (q (w 0xd0c00d40378006 0x336a00dc0030012 0xac007802f0612 0xbe00180150062) (w 0x1c35d8893006d 0x20f43cc880f0586 0x24012801b005e 0x1e1c6b2840a8037)) (q (w 0x5401880250012 0xc00483430006 0x54018801b0c76 0x24138802b0006) (w 0xc00483350006 0xc00a80108013 0x2e403386d28023 0x1e5c3cc878d000e))))))) (q (q (q (q (q (q (w 0xc400480430022 0x1a6a00dc003002a 0x33ac291847b012e 0x265c2838ae31676) (w 0x238435f86890d6a 0x1c1c384870b000e 0x136c20984eb0e02 0x46c3c287210f1a)) (q (w 0xc00d85650022 0x336c00480fa8023 0x4400180150062 0x4d41dd4011806a) (w 0x14a2012ca7b0037 0x363418a77001a 0xae018863b0069 0xaa017c20d0935))) (q (q (w 0x2192015c003002a 0x54018402f805e 0x2431d802e806f 0x7c01cc02b0786) (w 0x1b9400c8292803f 0x1aec35f84fd11c2 0x18c24440198a0e 0xb4414b8a77070a)) (q (w 0xe407d885f0436 0x7c02d804f01a6 0x90c006401f8012 0xbc1e1885f0436) (w 0x5cc1e7802b0012 0xc01b801f141e 0x7e004806a801b 0x23c083804d008d)))) (q (q (q (w 0x29407d8db48057 0xc00a80310012 0xc4052806a805f 0x240178003002a) (w 0x20ec1e18082805f 0xfe006802f0073 0xcc3e1822b0349 0x1cb4196803f0f1a)) (q (w 0x540188083003a 0x2441d80010006 0x2c2018c02f001a 0xbc018883d00d2) (w 0x2192006c009001a 0xc641e875b141e 0x389a019c6251471 0x57a01fc02f0012))) (q (q (w 0x23c288836107c2 0xd84004804f02ca 0x323c33e86e08083 0x12439f8c990e92) (w 0x1d64032824509b6 0xc2b2802f0e9e 0x2440a94043801a 0x7c021875a808b)) (q (w 0x10401f401f800e 0x72200fc01f0096 0x5a423482990016 0x2fc2005c04f02b2) (w 0xae015816b0076 0x84c02780930381 0x3bc0e4403b8012 0x2f52020c04f0126))))) (q (q (q (q (w 0x45c26d856508f2 0x10e001800d006a 0x1594021896f1675 0xc01a81170a0e) (w 0xb1c0854043800e 0x2b8c4cb86450a46 0x1a2435a80070a0e 0x1c24385889311c2)) (q (w 0x136c02185770e02 0x2401a81170002 0x340018565056e 0x2c027802a8087) (w 0x672023cdb30057 0x177c0108455062e 0x75c18c85db008a 0x2400184e50456))) (q (q (w 0x16dc0bf802f001a 0x2384321832b0c52 0x170c31f86b50c6e 0x862d781a30c7a) (w 0x2c01582450595 0x843e680db052e 0x7c02784cd09aa 0x1c00185510aca)) (q (w 0x3420b84090086 0xaa005c13d0012 0x2442f80810132 0x8400e834c8043) (w 0x5fc00580708043 0xbec00c400b8086 0xadc00584db1902 0x1c00185510aca)))) (q (q (q (w 0xbec207400b8086 0x1cb400284db1902 0xc2a88565005e 0x11c2668020800b) (w 0xadc0028009009e 0x252464040198f9a 0x5fc09d801909b6 0x10c00380050016)) (q (w 0x7c15b80030aca 0x8ac0878006800b 0x4ac020400b8186 0x11441fa800b0033) (w 0xd0426780bd0ade 0xc006802d099a 0x24017800510ca 0x1f40a388e68017))) (q (q (w 0x15c41b580070a0e 0xec64c80c3101e 0x34122802f107a 0x265a010c0010006) (w 0x1aec35f86e5024e 0x5fc003802b8946 0xc00580210f32 0x21940168739001a)) (q (w 0x34fc02b400b800a 0x1f4283857106d6 0x326400380c3101e 0x914017883d0076) (w 0xca010c003001a 0x99448786b90a36 0xdac000800308aa 0x36144874033801a)))))) (q (q (q (q (q (w 0x9417981f30a36 0xcc42483c9195e 0x133c00c80c30ae2 0xc39c84cd09ba) (w 0x843cc802702fe 0xbc41e80010016 0xdac00f88650012 0x9e0068005005a)) (q (w 0x1aec25382dd0479 0x203c06185710cfa 0x91426680270032 0x843cc817f0006) (w 0x219401680010016 0x240178005107a 0x5fc003802b000e 0x400580210f32))) (q (q (w 0x1439c8865005a 0x8a002c00d0006 0x27c2fd400b8012 0x7b40ff88e109ca) (w 0x28d42518db10d76 0x1cdc01a817f000e 0xd84057800101f6 0x7c002803f0016)) (q (w 0x24027800d0006 0x31dc44a86d8800b 0x32c3fd84db000e 0x1416c87ef024a) (w 0xdc01780090006 0x25c465e40058006 0x2e00183cb0176 0x9400d832f17d9)))) (q (q (q (w 0x326417f807d0792 0x45c00680030f32 0xdc004803c8033 0xb1c037401b8006) (w 0x73c47086890d6a 0x1c04384870b002e 0x335c6d6805509b6 0x6c00c85650836)) (q (w 0x3c08b80070a0e 0x54002800d006a 0x2400180370002 0x5604d8004801f) (w 0x159458982dd1815 0x34002817f0836 0xc00780150eb2 0x11540948304802f))) (q (q (w 0xbfc1728cbd108e 0x543ac8017101a 0x1afc35a8b1b09ce 0x1c1c38586991126) (w 0x106c66b8b130e02 0x4002800d0aca 0x1c001800f02fe 0x28c26e85f88003)) (q (w 0x1c4c4968b1b1672 0x211c22a8bd7021e 0x1f342b8822b0016 0x3c0bf80050052) (w 0x4c283800d0e6e 0x2401b820d005e 0x543ac40058006 0x1c0008865000a))))) (q (q (w 0x19467a80308003 0x540018037005e 0x4507800f02fe 0x600d8003006e) (w 0x400680390021 0x35340e14005805e 0x4e441985ad11a6 0x144c26183d3080a)) (q (w 0x156c2ae807f0162 0x9140c78005107a 0x441d8011003a 0xdc017800d0012) (w 0x6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h10 h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h91 h105 h122 h123 h125 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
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
  have u74 := (R u10 Z440 10)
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
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2296182 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4104,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1202,(R u101 Z2304 101),Z3449⟩,⟨(R u71 Z369 71),(R Z1551 u90 90),(R (R Z2458 u44 44) u64 64),Z3670⟩,⟨Z680,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2807,Z3873⟩,⟨(R u50 Z880 50),Z2055,Z3204,Z3983⟩⟩,⟨⟨⟨Z158,(R Z4123 u115 115),Z158,Z158⟩,Z1226,Z2349,Z3512⟩,⟨(R u26 (R u10 Z456 10) 26),(R u91 Z1585 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨(R u7 Z725 7),Z1867,(R (R Z2880 u52 52) u64 64),Z3899⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R Z2165 u74 74) u105 105),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4003⟩⟩,⟨⟨⟨Z262,Z4140,Z262,Z262⟩,(R u91 Z1425 91),Z2373,Z3570⟩,⟨Z546,(R (R Z1630 u30 30) u64 64),(R (R Z2695 u114 114) u115 115),Z3780⟩,⟨Z768,(R u37 Z1913 37),(R Z2911 u128 128),Z3941⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2220 u105 105) u123 123),Z3333,Z4055⟩⟩,⟨⟨⟨Z334,Z4163,Z334,Z334⟩,(R (R Z1496 u89 89) u125 125),Z2409,Z3635⟩,⟨Z602,(R u50 Z1724 50),Z2767,Z3826⟩,⟨Z794,(R u101 (R u71 Z1999 71) 101),(R (R Z3103 u123 123) u128 128),Z3961⟩,⟨(R u71 Z1165 71),Z2264,Z3390,(R Z4074 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4109 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2332,Z3467⟩,⟨(R u10 (R u1 Z392 1) 10),Z1557,Z2462,Z3703⟩,⟨Z702,Z1825,Z2813,Z3877⟩,⟨Z924,Z2060,(R (R Z3208 u125 125) u128 128),Z3988⟩⟩,⟨⟨⟨Z162,(R Z4127 u60 60),Z162,Z162⟩,Z1231,Z2358,Z3524⟩,⟨(R u10 Z462 10),(R u91 Z1590 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3746⟩,⟨(R u71 Z739 71),(R u37 Z1874 37),(R (R Z2884 u52 52) u64 64),Z3915⟩,⟨(R Z1022 u82 82),(R (R Z2169 u74 74) u122 122),(R (R Z3263 u123 123) u125 125),Z4008⟩⟩,⟨⟨⟨Z287,Z4145,Z287,Z287⟩,(R u91 Z1429 91),Z2378,Z3596⟩,⟨Z577,Z1635,(R u37 Z2710 37),Z3786⟩,⟨Z773,(R u101 Z1936 101),(R u57 Z2924 57),Z3948⟩,⟨(R Z1128 u82 82),Z2252,Z3351,(R Z4060 u115 115)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4167,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1528,Z2418,Z3651⟩,⟨Z615,(R u50 Z1732 50),(R u50 Z2771 50),Z3830⟩,⟨Z798,Z2025,(R u57 Z3111 57),Z3968⟩,⟨Z1186,Z2268,Z3425,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1217,Z2340,Z3500⟩,⟨(R u1 Z405 1),Z1569,Z2474,Z3710⟩,⟨(R u7 Z707 7),(R (R Z1844 u44 44) u52 52),Z2829,Z3881⟩,⟨Z971,(R u57 Z2076 57),Z3230,Z3992⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2365,Z3545⟩,⟨Z506,Z1595,(R (R Z2617 u49 49) u52 52),Z3760⟩,⟨(R u71 Z746 71),(R u101 Z1895 101),Z2892,Z3925⟩,⟨(R (R Z1049 u5 5) u17 17),(R Z2193 u44 44),Z3321,Z4013⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4150 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1439,Z2385,Z3615⟩,⟨Z589,(R Z1656 u128 128),Z2755,Z3792⟩,⟨Z777,Z1957,(R u57 Z3010 57),Z3952⟩,⟨(R u7 Z1137 7),Z2256,Z3372,Z4064⟩⟩,⟨⟨Z360,Z1535,Z2430,Z3656⟩,⟨Z635,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2793,Z3835⟩,⟨Z802,Z2031,(R u57 Z3118 57),Z3972⟩,⟨Z1193,Z2276,Z3434,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1222,Z2344,Z3506⟩,⟨(R u10 Z451 10),Z1581,(R Z2485 u128 128),Z3716⟩,⟨(R u7 Z719 7),Z1853,Z2859,Z3885⟩,⟨(R (R Z994 u28 28) u52 52),(R u10 Z2126 10),(R Z3235 u64 64),Z3997⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4136,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2369,Z3564⟩,⟨Z526,Z1614,Z2691,Z3764⟩,⟨Z758,(R u37 Z1907 37),(R Z2907 u128 128),Z3935⟩,⟨(R Z1098 u30 30),Z2203,Z3325,Z4050⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4159 u60 60) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1469 u30 30),Z2392,Z3619⟩,⟨(R Z596 u74 74),(R u37 (R u1 Z1672 1) 37),Z2762,Z3821⟩,⟨Z787,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3957 u60 60)⟩,⟨(R u7 Z1146 7),Z2260,Z3384,Z4069⟩⟩,⟨⟨(R u71 Z365 71),Z1542,Z2437,Z3663⟩,⟨(R u10 Z657 10),Z1788,(R (R Z2800 u114 114) u117 117),Z3854⟩,⟨(R u26 Z875 26),Z2049,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3977 u60 60)⟩,⟨Z1197,(R u37 Z2290 37),Z3441,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4105,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1203,(R u101 Z2317 101),Z3456⟩,⟨(R u71 Z370 71),Z1553,(R Z2459 u64 64),Z3689⟩,⟨Z688,Z1818,Z2808,Z3874⟩,⟨(R u26 Z881 26),Z2056,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3984⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,Z1227,Z2351,Z3514⟩,⟨(R u26 (R u10 Z457 10) 26),(R u91 Z1586 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3724⟩,⟨Z728,Z1868,(R (R Z2881 u52 52) u64 64),Z3901⟩,⟨(R (R Z1019 u82 82) u83 83),(R (R (R Z2166 u74 74) u105 105) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4142 u115 115),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z1426 91),Z2374,Z3589⟩,⟨(R u10 Z547 10),(R (R Z1631 u28 28) u64 64),(R (R Z2696 u114 114) u115 115),Z3782⟩,⟨Z770,(R u37 Z1914 37),(R u57 Z2919 57),Z3944⟩,⟨(R (R Z1124 u82 82) u85 85),(R (R Z2222 u105 105) u123 123),Z3335,Z4056⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4164,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1497 u85 85) u125 125),Z2411,Z3642⟩,⟨Z605,(R u50 Z1726 50),Z2768,Z3827⟩,⟨Z795,(R u101 (R u71 Z2000 71) 101),(R (R Z3104 u122 122) u128 128),Z3964⟩,⟨(R u71 Z1175 71),Z2265,Z3395,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4110,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1212,Z2333,Z3469⟩,⟨(R u10 (R u1 Z395 1) 10),Z1562,Z2465,Z3706⟩,⟨(R Z703 u74 74),(R (R Z1839 u44 44) u52 52),Z2815,Z3878⟩,⟨(R (R Z938 u17 17) u27 27),(R u57 Z2067 57),(R (R Z3209 u122 122) u125 125),Z3989⟩⟩,⟨⟨⟨Z163,Z4128,Z163,Z163⟩,(R u57 (R u26 Z1242 26) 57),Z2359,Z3530⟩,⟨Z493,(R u91 Z1591 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3756⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64),Z3918⟩,⟨Z1025,Z2170,Z3317,Z4009⟩⟩,⟨⟨⟨Z289,Z4146,Z289,Z289⟩,(R u91 Z1430 91),Z2381,Z3610⟩,⟨Z579,Z1653,(R u37 Z2716 37),Z3787⟩,⟨Z774,(R u101 Z1937 101),(R u57 Z2925 57),Z3949⟩,⟨Z1129,Z2253,Z3352,Z4061⟩⟩,⟨⟨(R u7 Z342 7),Z1529,Z2420,Z3652⟩,⟨(R Z621 u5 5),Z1734,(R u50 Z2772 50),Z3831⟩,⟨Z799,Z2028,(R u57 Z3112 57),Z3969⟩,⟨Z1187,Z2269,Z3427,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1219,Z2341,Z3501⟩,⟨(R u26 (R u10 Z443 10) 26),(R Z1574 u27 27),(R Z2482 u128 128),Z3712⟩,⟨(R u7 Z713 7),Z1848,Z2830,Z3882⟩,⟨Z973,(R u57 Z2080 57),(R Z3232 u64 64),(R Z3994 u115 115)⟩⟩,⟨⟨⟨Z186,Z4132,Z186,Z186⟩,(R u91 Z1373 91),Z2366,Z3550⟩,⟨(R Z514 u27 27),(R u91 Z1597 91),(R (R Z2618 u49 49) u52 52),Z3761⟩,⟨(R u71 Z748 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2897,(R Z3929 u115 115)⟩,⟨Z1076,(R Z2194 u44 44),Z3322,(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4151,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1440,Z2386,Z3616⟩,⟨(R Z593 u74 74),(R Z1657 u128 128),Z2757,Z3816⟩,⟨Z778,Z1958,(R u57 Z3011 57),Z3953⟩,⟨(R u7 Z1139 7),Z2257,Z3375,Z4065⟩⟩,⟨⟨(R u71 Z361 71),Z1536,Z2432,Z3658⟩,⟨(R (R Z647 u69 69) u73 73),Z1765,Z2794,Z3837⟩,⟨Z803,Z2033,(R u57 Z3124 57),Z3973⟩,⟨Z1194,(R u37 Z2278 37),Z3436,Z4089⟩⟩⟩,⟨⟨⟨⟨Z141,Z4118,Z141,Z141⟩,Z1223,Z2345,Z3508⟩,⟨(R u26 (R u10 Z452 10) 26),Z1582,(R Z2486 u128 128),Z3718⟩,⟨(R u7 Z720 7),Z1854,Z2863,Z3886⟩,⟨(R (R Z995 u28 28) u52 52),(R u10 Z2135 10),(R Z3236 u64 64),Z3998⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4137 u60 60),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2370,Z3566⟩,⟨(R u91 Z529 91),(R (R Z1627 u28 28) u30 30),Z2692,Z3775⟩,⟨Z761,(R u37 Z1908 37),Z2908,Z3937⟩,⟨(R Z1101 u30 30),(R (R Z2217 u105 105) u123 123),Z3327,Z4051⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4160 u115 115),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1470 u30 30),Z2394,Z3620⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),(R u50 Z2764 50),Z3823⟩,⟨Z788,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3100 u122 122) u123 123) u128 128),Z3958⟩,⟨(R u7 Z1148 7),Z2261,Z3385,Z4070⟩⟩,⟨⟨(R u71 Z366 71),Z1546,Z2444,Z3665⟩,⟨(R u10 Z659 10),Z1791,(R (R Z2802 u114 114) u117 117),Z3861⟩,⟨(R u50 Z877 50),Z2051,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3978⟩,⟨Z1199,(R u37 Z2291 37),Z3443,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4106,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1205,Z2329,Z3458⟩,⟨Z386,Z1555,(R (R Z2460 u44 44) u64 64),Z3696⟩,⟨(R Z700 u74 74),Z1819,Z2810,Z3875⟩,⟨(R u50 (R u26 Z882 26) 50),Z2057,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3985⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,Z1228,Z2354,Z3515⟩,⟨(R u26 (R u10 Z459 10) 26),Z1588,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3733⟩,⟨(R u71 Z733 71),Z1869,(R Z2882 u52 52),Z3907⟩,⟨(R (R Z1020 u82 82) u83 83),(R (R (R Z2167 u74 74) u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4143,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u91 Z1427 91),Z2375,Z3591⟩,⟨(R u10 Z548 10),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2697 u114 114) u115 115),Z3783⟩,⟨Z771,(R u101 Z1932 101),(R u57 Z2921 57),Z3945⟩,⟨(R Z1126 u85 85),Z2250,Z3337,Z4057⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4165 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2414,Z3644⟩,⟨Z609,(R u50 Z1728 50),Z2769,Z3828⟩,⟨Z796,Z2011,(R u57 Z3106 57),Z3965⟩,⟨Z1182,Z2266,Z3412,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4111 u60 60),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,Z1213,Z2335,Z3472⟩,⟨(R u10 (R u1 Z396 1) 10),Z1563,Z2466,Z3707⟩,⟨(R Z704 u74 74),(R (R Z1842 u44 44) u52 52),Z2817,Z3879⟩,⟨(R (R Z943 u17 17) u27 27),(R u57 Z2070 57),Z3211,Z3990⟩⟩,⟨⟨⟨Z164,Z4129,Z164,Z164⟩,(R u57 (R u26 Z1245 26) 57),Z2361,Z3531⟩,⟨Z497,(R u91 Z1592 91),(R (R Z2615 u49 49) u52 52),Z3758⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),Z2886,Z3921⟩,⟨Z1032,Z2188,Z3318,Z4010⟩⟩,⟨⟨⟨Z293,(R Z4148 u115 115),Z293,Z293⟩,Z1437,Z2382,Z3613⟩,⟨Z581,(R Z1654 u128 128),Z2753,Z3789⟩,⟨Z775,(R u101 Z1938 101),(R u57 Z2928 57),Z3950⟩,⟨(R u7 Z1132 7),Z2254,Z3353,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),Z1530,Z2424,Z3653⟩,⟨(R Z625 u5 5),Z1749,Z2773,Z3832⟩,⟨Z800,Z2029,(R u57 Z3116 57),Z3970⟩,⟨Z1189,Z2270,Z3432,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1220,Z2342,Z3503⟩,⟨(R u26 (R u10 Z446 10) 26),(R Z1579 u27 27),Z2483,Z3713⟩,⟨(R u7 Z714 7),Z1850,Z2841,Z3883⟩,⟨(R Z991 u28 28),Z2086,(R Z3233 u64 64),Z3995⟩⟩,⟨⟨⟨Z187,Z4133,Z187,Z187⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2367,Z3551⟩,⟨(R Z519 u27 27),(R u91 Z1598 91),(R Z2620 u49 49),Z3762⟩,⟨(R u71 Z749 71),Z1905,Z2904,Z3931⟩,⟨Z1080,(R Z2195 u44 44),Z3323,Z4015⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4152,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1446 u90 90),Z2388,Z3617⟩,⟨(R Z594 u74 74),(R Z1658 u128 128),(R u50 Z2758 50),Z3818⟩,⟨Z780,(R u37 (R u7 Z1962 7) 37),(R u57 Z3013 57),(R Z3955 u115 115)⟩,⟨(R u7 Z1143 7),Z2258,Z3380,Z4067⟩⟩,⟨⟨(R u71 Z362 71),Z1540,Z2434,Z3660⟩,⟨(R (R Z651 u69 69) u73 73),Z1773,Z2795,Z3840⟩,⟨Z804,Z2034,Z3158,(R Z3975 u115 115)⟩,⟨Z1195,(R u37 Z2281 37),Z3437,(R Z4093 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z155,Z4119,Z155,Z155⟩,Z1224,Z2346,Z3509⟩,⟨(R u10 Z453 10),Z1583,(R Z2487 u128 128),Z3719⟩,⟨(R u7 Z722 7),Z1865,Z2869,Z3895⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3237,Z4001⟩⟩,⟨⟨⟨Z247,Z4138,Z247,Z247⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2371,Z3568⟩,⟨(R u91 Z538 91),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2693,Z3776⟩,⟨Z764,(R u37 Z1911 37),(R Z2909 u128 128),Z3939⟩,⟨(R Z1102 u30 30),(R Z2218 u105 105),Z3328,Z4053⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4161 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1472 u30 30),Z2395,Z3632⟩,⟨(R Z598 u74 74),Z1712,(R u50 Z2765 50),Z3824⟩,⟨Z790,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3101 u122 122) u123 123) u128 128),Z3959⟩,⟨(R u7 Z1149 7),Z2262,Z3386,Z4071⟩⟩,⟨⟨(R u71 Z367 71),(R Z1547 u90 90),(R (R Z2456 u44 44) u64 64),Z3666⟩,⟨(R u10 Z665 10),(R (R Z1813 u67 67) u97 97),(R (R Z2804 u114 114) u117 117),Z3866⟩,⟨(R u26 Z878 26),Z2053,(R (R Z3183 u30 30) u58 58),Z3979⟩,⟨Z1200,(R u37 Z2294 37),Z3445,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1209,Z2330,Z3463⟩,⟨(R u10 (R u1 Z389 1) 10),Z1556,(R (R Z2461 u44 44) u64 64),Z3701⟩,⟨(R Z701 u74 74),Z1822,Z2811,Z3876⟩,⟨(R u50 (R u26 Z884 26) 50),Z2059,(R (R (R Z3207 u122 122) u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨Z161,(R Z4126 u60 60),Z161,Z161⟩,Z1229,Z2356,Z3519⟩,⟨(R u26 (R u10 Z460 10) 26),Z1589,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3742⟩,⟨(R u71 Z736 71),Z1870,(R Z2883 u64 64),Z3909⟩,⟨(R Z1021 u83 83),(R (R (R Z2168 u74 74) u105 105) u122 122),(R (R Z3262 u123 123) u128 128),Z4007⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4144 u60 60),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u91 Z1428 91),Z2377,Z3593⟩,⟨(R (R Z571 u28 28) u44 44),Z1634,(R u37 Z2703 37),Z3784⟩,⟨Z772,(R u101 Z1933 101),(R u57 Z2922 57),Z3946⟩,⟨(R (R Z1127 u82 82) u85 85),Z2251,Z3339,Z4058⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4166 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2415,Z3645⟩,⟨Z611,(R u50 Z1729 50),(R u50 Z2770 50),Z3829⟩,⟨Z797,Z2022,(R u57 Z3110 57),Z3966⟩,⟨Z1184,Z2267,Z3424,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4112,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,Z1215,Z2339,Z3498⟩,⟨(R u1 Z398 1),Z1568,Z2468,Z3708⟩,⟨Z705,(R (R Z1843 u44 44) u52 52),Z2824,Z3880⟩,⟨Z970,(R u57 Z2074 57),Z3225,Z3991⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,(R u26 (R u10 Z1296 10) 26),Z2362,Z3534⟩,⟨Z500,Z1594,(R (R Z2616 u49 49) u52 52),Z3759⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),Z2888,Z3923⟩,⟨(R (R Z1046 u5 5) u17 17),(R Z2191 u44 44),Z3319,(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4149,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1438,Z2383,Z3614⟩,⟨Z582,(R Z1655 u128 128),(R u50 Z2754 50),Z3791⟩,⟨Z776,(R u101 Z1939 101),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3951⟩,⟨(R u7 Z1135 7),Z2255,Z3359,Z4063⟩⟩,⟨⟨(R u7 Z344 7),Z1534,Z2427,Z3654⟩,⟨Z628,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2777,Z3833⟩,⟨Z801,Z2030,(R u57 Z3117 57),Z3971⟩,⟨Z1191,Z2271,Z3433,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1221,Z2343,Z3505⟩,⟨(R u26 (R u10 Z450 10) 26),(R u91 Z1580 91),(R Z2484 u128 128),Z3715⟩,⟨(R u7 Z716 7),Z1851,(R (R Z2855 u115 115) u117 117),Z3884⟩,⟨(R (R Z992 u28 28) u52 52),Z2117,(R Z3234 u64 64),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4135 u115 115),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2368,Z3563⟩,⟨(R u91 Z525 91),Z1606,Z2690,Z3763⟩,⟨(R u71 Z751 71),(R u37 Z1906 37),(R Z2906 u128 128),(R Z3933 u60 60)⟩,⟨(R Z1097 u30 30),Z2196,Z3324,Z4016⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4158 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1447,Z2389,Z3618⟩,⟨(R Z595 u74 74),(R u37 (R u1 Z1666 1) 37),(R u50 Z2760 50),Z3820⟩,⟨Z785,(R u37 (R u7 Z1971 7) 37),Z3098,Z3956⟩,⟨(R u7 Z1145 7),Z2259,Z3382,Z4068⟩⟩,⟨⟨(R u71 Z363 71),Z1541,Z2435,Z3661⟩,⟨Z652,Z1787,Z2799,Z3841⟩,⟨Z809,Z2035,(R (R Z3179 u58 58) u64 64),Z3976⟩,⟨Z1196,(R u37 Z2285 37),Z3439,Z4095⟩⟩⟩,⟨⟨⟨⟨Z157,(R Z4122 u115 115),Z157,Z157⟩,Z1225,Z2348,Z3510⟩,⟨(R u26 (R u10 Z454 10) 26),(R u91 Z1584 91),(R u50 Z2560 50),Z3721⟩,⟨(R u7 Z723 7),Z1866,Z2875,Z3897⟩,⟨(R (R Z1017 u82 82) u83 83),(R (R Z2164 u105 105) u122 122),Z3257,Z4002⟩⟩,⟨⟨⟨Z261,Z4139,Z261,Z261⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2372,Z3569⟩,⟨(R (R Z541 u67 67) u73 73),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2694 u114 114) u115 115),Z3778⟩,⟨Z765,(R u37 Z1912 37),(R Z2910 u128 128),Z3940⟩,⟨Z1122,(R (R Z2219 u105 105) u123 123),Z3331,Z4054⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4162 u60 60),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2401,Z3633⟩,⟨Z599,Z1723,(R u50 Z2766 50),Z3825⟩,⟨Z791,(R u101 (R u71 Z1997 71) 101),(R (R Z3102 u122 122) u123 123),Z3960⟩,⟨(R u71 Z1163 71),Z2263,Z3388,Z4072⟩⟩,⟨⟨(R u71 Z368 71),(R Z1548 u90 90),(R Z2457 u44 44),Z3668⟩,⟨(R Z676 u30 30),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2806,Z3868⟩,⟨(R u50 (R u26 Z879 26) 50),Z2054,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3980⟩,⟨Z1201,Z2299,Z3446,Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
