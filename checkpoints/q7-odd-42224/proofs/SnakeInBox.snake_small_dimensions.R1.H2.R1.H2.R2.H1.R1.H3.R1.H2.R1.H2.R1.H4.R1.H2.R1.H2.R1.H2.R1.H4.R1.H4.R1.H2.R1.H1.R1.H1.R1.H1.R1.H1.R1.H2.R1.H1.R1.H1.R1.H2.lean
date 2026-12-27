import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 1351717) (lf 140200551866527) (lf 61029808365607)) (node (node (lf 3288473609) (lf 138552827412566) (lf 3288473609) (lf 3288473609)) (lf 8560118009301034107016) (lf 14027432077) (lf 139104127393965)) (node (lf 819742003801809042) (lf 4362477613) (lf 123709622509781) (lf 8523833403)) (node (lf 3468267126628559306774) (lf 549473243359494186) (lf 53332690034775) (lf 3195163))) (node (node (node (lf 10000343173) (lf 100067101294636) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 106115691389105) (lf 1071983720075411622)) (node (lf 10134659219) (lf 216197523944275980) (lf 5839167571) (lf 131407344877742)) (node (lf 119307280507017) (lf 864788446778294416) (lf 8255135771) (lf 8389607532)) (node (lf 53328528793625) (lf 9224218816401005428890) (lf 1144037465621479582) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 123157516910646) (lf 92918464454789) (lf 92918464454789)) (lf 56628540203047) (lf 1459221259950268420) (lf 4501501009324950700074)) (node (lf 46731190509573) (lf 8707709976289488486564) (lf 414379549934633028) (lf 1007667)) (node (lf 10404369013426501148690) (lf 34638307581975) (lf 51133398294557) (lf 572022031244836926)) (node (lf 123705863954589) (lf 1564735) (lf 1013431976714698912) (lf 3277151))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 57727112241161) (lf 1925325) (lf 7315693645)) (node (lf 30238247673875) (lf 11745452199) (lf 4353854988144777773078) (lf 7986667575)) (node (lf 121508719763613) (lf 855785096552431766) (lf 121510733455517) (lf 3350935)) (node (lf 8265006124671624773784) (lf 69823216672799) (lf 1876069) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 3020202019) (lf 9371810785588751483038) (lf 4353927054535982596166)) (node (node (lf 10805715085) (lf 138553498501216) (lf 10805715085) (lf 10805715085)) (lf 58826892337187) (lf 15906611405) (lf 1135037413527748780)) (node (lf 1253401) (lf 3288670225) (lf 14564384921) (lf 17114833147)) (node (lf 14966595743) (lf 138001528627387) (lf 69825498701855) (lf 3178785))) (node (node (node (lf 11074117765) (lf 116559775957036) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 7121298999747529801888) (lf 7047274537)) (node (lf 12013723795) (lf 97318390292645) (lf 5839151123) (lf 7449747505)) (node (lf 6789122479188201341064) (lf 417827) (lf 16846135515) (lf 139105067180221)) (node (lf 53328528777241) (lf 139101174472891) (lf 53332555735073) (lf 3342663))) (node (node (node (lf 92368641532036) (lf 139650191573046) (lf 92368641532036) (lf 92368641532036)) (lf 100616656707747) (lf 125908377182341) (lf 16040943843)) (node (lf 117108257235091) (lf 8707709976289488437388) (lf 414379549934518292) (lf 2056419)) (node (lf 120409073885339) (lf 531458844581576726) (lf 53332555767837) (lf 140204511707326)) (node (lf 88521223381137) (lf 69823350956091) (lf 7181475939) (lf 3285391))) (node (node (node (lf 112711552835717) (lf 1867876) (lf 112711552835717) (lf 112711552835717)) (lf 92919941079177) (lf 5436448837) (lf 7315497005)) (node (lf 47832447000599) (lf 16040452263) (lf 122610110881943) (lf 1900728)) (node (lf 8117414157133615939732) (lf 12953526455) (lf 123709890928797) (lf 3178765)) (node (lf 2885984291) (lf 106115691405487) (lf 468429893160960036) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 1376296) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 35738356162593) (lf 131407277777123)) (node (node (lf 11879456905) (lf 139653278580836) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 1712209) (lf 8523735143)) (node (lf 396330512580509704) (lf 106114751783081) (lf 15101272217) (lf 17114816747)) (node (lf 12819095703) (lf 105015911211163) (lf 140202833862875) (lf 3195179))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (lf 1026915284316102788) (lf 869299194036617376) (lf 15638257833)) (node (lf 1677893651) (lf 130303739125925) (lf 14295916691) (lf 60480119504944)) (node (lf 7969822190145161576584) (lf 3959840787) (lf 14967070875) (lf 139104999932092)) (node (lf 35736342700049) (lf 106115557073053) (lf 436900846807679008) (lf 3260747))) (node (node (node (lf 24740957888517) (lf 138550948364346) (lf 24740957888517) (lf 24740957888517)) (lf 100617059360931) (lf 21878194247) (lf 1941613)) (node (lf 117108257235077) (lf 3154468903) (lf 121510599237829) (lf 1859763)) (node (lf 1286173) (lf 101717107859607) (lf 68725718556749) (lf 3162371)) (node (lf 123705863938193) (lf 69823350956079) (lf 13060772241828668530722) (lf 3342711))) (node (node (node (lf 148437157003280) (lf 117661971955796) (lf 148437157003280) (lf 148437157003280)) (lf 128105521160357) (lf 5167947789) (lf 68726792233005)) (node (lf 10256777031044749778962) (lf 35737416622125) (lf 972895731106496662) (lf 15571026104)) (node (lf 2214846487) (lf 106115288604825) (lf 139103053717709) (lf 3211535)) (node (lf 11208532131) (lf 106115691372703) (lf 128108474425541) (lf 139648178307096)))) (node (node (node (node (lf 2483134469) (lf 125355600674856) (lf 2483134469) (lf 2483134469)) (lf 3020201989) (lf 35738289045536) (lf 1071984270166999238)) (node (lf 14027202705) (lf 129205167038635) (lf 123709085556881) (lf 140203773485287)) (node (lf 101715094462613) (lf 106114751733905) (lf 6241869851) (lf 16846119099)) (node (lf 1318945) (lf 7010609527555859234970) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 105565330604086) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 46734412128261) (lf 7449976939)) (node (lf 1946361877) (lf 130304812884133) (lf 981902380739747986) (lf 974931)) (node (lf 32437539397651) (lf 12550824099) (lf 53332555817045) (lf 572024230805094494)) (node (lf 87046200935750735069642768) (lf 864795044787617948) (lf 123710025179297) (lf 3244369))) (node (node (node (lf 9887797112474236461060) (lf 123158187999296) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1035923583082487970) (lf 876621) (lf 68726792478821)) (node (lf 954846693886673028) (lf 7449600047) (lf 990909030104334484) (lf 8523800663)) (node (lf 88521223397525) (lf 7010591510958326464662) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 123708011454617) (lf 69823216705591) (lf 15772475619) (lf 85772107743256))) (node (node (node (lf 11678236816) (lf 138552693194836) (lf 11678236816) (lf 11678236816)) (lf 8560118009301034123428) (lf 3984911095072614285324) (lf 139104127639725)) (node (lf 100615985504407) (lf 35737416605737) (lf 53332287348821) (lf 8389615707)) (node (lf 6375596059) (lf 864792845495894168) (lf 9298167940976811344076) (lf 3326223)) (node (lf 11476983971) (lf 105015911309487) (lf 1062977070778040484) (lf 102265050841116))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 140200551833775) (lf 56631493189671)) (node (node (lf 5435957257) (lf 139652339056726) (lf 5435957257) (lf 5435957257)) (lf 1400875) (lf 14832738501) (lf 1135037413930598572)) (node (lf 963857191877664914) (lf 3288702993) (lf 14564384981) (lf 8255266875)) (node (lf 10805829787) (lf 549473243359494170) (lf 69825498701915) (lf 3244315))) (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 106115691389089) (lf 1908841)) (node (lf 10403094675) (lf 486415151055323172) (lf 6107603027) (lf 139654017663150)) (node (lf 101715631349909) (lf 1466419) (lf 4501428942933745877018) (lf 8389607516)) (node (lf 53330676293663) (lf 9224227823600260169882) (lf 1144036915530088606) (lf 3211591))) (node (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 10847144907794660253730) (lf 125908377247941) (lf 16040960235)) (node (lf 5704491029) (lf 8707655931444491223180) (lf 414379549934632980) (lf 811091)) (node (lf 102815008792731) (lf 65425170161703) (lf 68725718605853) (lf 4686022498755334094910)) (node (lf 106113677910169) (lf 35738356244535) (lf 1013431976446263456) (lf 3318163))) (node (node (node (lf 112710479126669) (lf 1736788) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372964) (lf 1925339) (lf 7315693613)) (node (lf 47830433718291) (lf 12819226795) (lf 4353827965996922093590) (lf 13798732086115580952630)) (node (lf 121508719730829) (lf 855784546461073558) (lf 139103053766813) (lf 3178761)) (node (lf 8265006124671624741008) (lf 96114251527134608856825886) (lf 59930162274341) (lf 1245208)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (lf 6778298403) (lf 9371810785588483047582) (lf 4353927054535982596134)) (node (node (lf 11879456909) (lf 139653010145376) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 14832738445) (lf 1957999)) (node (lf 18143619768329) (lf 4362477585) (lf 15101272277) (lf 16980599019)) (node (lf 10671579287) (lf 103916399648923) (lf 12913153249393756520478) (lf 3211559))) (node (node (node (lf 13221601413) (lf 117659287601196) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 869299194305118384) (lf 7047258153)) (node (lf 14161240211) (lf 103915728511147) (lf 6107586579) (lf 7315529777)) (node (lf 7969714099905612644488) (lf 417811) (lf 14832853147) (lf 139104127525053)) (node (lf 35736342732817) (lf 103916399599773) (lf 53332287299617) (lf 3162443))) (node (node (node (lf 92369178402948) (lf 1523770) (lf 92369178402948) (lf 92369178402948)) (lf 127004935774371) (lf 125358554316997) (lf 16040943787)) (node (lf 117108525670547) (lf 1433647) (lf 119311307530437) (lf 2056403)) (node (lf 120409073868947) (lf 531454995955236886) (lf 68725987057741) (lf 140204511576254)) (node (lf 106113677893785) (lf 35738356211759) (lf 6778806307) (lf 3342703))) (node (node (node (lf 112711552966797) (lf 1884262) (lf 112711552966797) (lf 112711552966797)) (lf 128104984289447) (lf 7315529805) (lf 68726792429645)) (node (lf 30238650327059) (lf 16040583343) (lf 119311441649815) (lf 1769656)) (node (lf 8117414157133615939724) (lf 101717107875993) (lf 139103322218701) (lf 3195149)) (node (lf 2886000675) (lf 106115691405471) (lf 486444291670442020) (lf 125354526933016)))) (node (node (node (node (lf 872488965) (lf 116559507521576) (lf 872488965) (lf 872488965)) (lf 2751766533) (lf 35738289045536) (lf 128108608643239)) (node (node (lf 14026940553) (lf 138553901154406) (lf 14026940553) (lf 14026940553)) (lf 102816082665643) (lf 6510223437) (lf 7449927727)) (node (lf 396334361072549896) (lf 106114751766697) (lf 1008925627905638552) (lf 17114816731)) (node (lf 14966579351) (lf 138001528610971) (lf 140202833862871) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 138550008840236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1368103) (lf 869298094524989600) (lf 15638241449)) (node (lf 46730922074131) (lf 103915460059277) (lf 14698602707) (lf 59380607877168)) (node (lf 7969822190145161560200) (lf 12550856883) (lf 14698569883) (lf 1139548160517701820)) (node (lf 53328528744465) (lf 139101174472877) (lf 436899747296051232) (lf 3293515))) (node (node (node (lf 42333143932933) (lf 1572928) (lf 42333143932933) (lf 42333143932933)) (lf 127005875298467) (lf 21878325319) (lf 7315742821)) (node (lf 117108525670533) (lf 4228243499) (lf 990910679573217476) (lf 1728691)) (node (lf 144131132739452940) (lf 105015642841255) (lf 51132995575837) (lf 3187075)) (node (lf 123708011454621) (lf 69823350956063) (lf 15504023779) (lf 3187075))) (node (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (lf 128104447385737) (lf 7315628109) (lf 110016824868412175078228012)) (node (lf 10256777044239291965458) (lf 35737416622121) (lf 999917878962077846) (lf 2056315)) (node (lf 4228128799) (lf 12953526441) (lf 121510330736797) (lf 3244303)) (node (lf 11476967587) (lf 140200686117047) (lf 130307766132933) (lf 92369446043676)))) (node (node (node (node (lf 4630618117) (lf 126455112319016) (lf 4630618117) (lf 4630618117)) (lf 6778363941) (lf 4362469408) (lf 1071984270166999206)) (node (lf 7674638256168252833928) (lf 1053937981860438178) (lf 15034097868) (lf 140203773485231)) (node (lf 119307280507029) (lf 864788446912544936) (lf 8255168603) (lf 2072701)) (node (lf 18144022470681) (lf 9224227824150620029098) (lf 140202699612319) (lf 3178821))) (node (node (node (lf 1188963496839159812) (lf 1490998) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 56628003282983) (lf 55530505150469) (lf 7315742763)) (node (lf 46731190542357) (lf 130303739076749) (lf 1744981) (lf 974899)) (node (lf 50031738724379) (lf 12550824083) (lf 68725987057755) (lf 572024230805094462)) (node (lf 87046201075363972919820304) (lf 1135012671898730652) (lf 1013431976714764496) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 125357211287616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981531660455) (lf 876635) (lf 59930565189677)) (node (lf 954848893111279748) (lf 11879702695) (lf 990910679573102740) (lf 8523800631)) (node (lf 88521223397517) (lf 855785096552530086) (lf 123709890978005) (lf 3285391)) (node (lf 123708011454609) (lf 69823216705583) (lf 15504007331) (lf 92369177608216))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 8560081976655523119240) (lf 14027432133) (lf 139104127590605)) (node (lf 118209782161559) (lf 26941055115281) (lf 48934106603545) (lf 8389615675)) (node (lf 4228112407) (lf 1531963) (lf 8265136760400524181660) (lf 3211543)) (node (lf 12013854883) (lf 105015911309471) (lf 1044961022799544484) (lf 1277980))))) (node (node (node (node (node (lf 286739) (lf 126454307012636) (lf 286739) (lf 286739)) (lf 2751766563) (lf 140200551833759) (lf 65428391780391)) (node (node (lf 5436088337) (lf 125359358771296) (lf 5436088337) (lf 5436088337)) (lf 32438747504683) (lf 15906480325) (lf 1067481769849749676)) (node (lf 963870386419859607) (lf 35737416572945) (lf 15101272279) (lf 8255135803)) (node (lf 10805829783) (lf 549471593488007194) (lf 69825498701911) (lf 3277083))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 106115557171361) (lf 7047274597)) (node (lf 14161191059) (lf 486415151055323148) (lf 5704933395) (lf 7449976937)) (node (lf 101715094446217) (lf 450611) (lf 14967087323) (lf 68727664902236)) (node (lf 18143888220177) (lf 106115557187757) (lf 1843297) (lf 3227975))) (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 10847144912193109418018) (lf 117111747289221) (lf 15906726115)) (node (lf 5704425477) (lf 8707709976289488486540) (lf 396363501956268052) (lf 679987)) (node (lf 120407194837147) (lf 65425170161687) (lf 53332555767885) (lf 140204578824383)) (node (lf 123705863954585) (lf 35738356244527) (lf 1013430876934635680) (lf 3195235))) (node (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (lf 468396903785332744) (lf 15705260236) (lf 8389501005)) (node (lf 30238650343447) (lf 16040452267) (lf 119311441748167) (lf 15638143161)) (node (lf 6936696433977169445004) (lf 106115288719529) (lf 123709890928845) (lf 3211529)) (node (lf 8265006124671490523280) (lf 96114251522628260181950494) (lf 486445941139456068) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 100066832859176) (lf 1335443) (lf 1335443)) (lf 3020234789) (lf 9371806279240076607646) (lf 4353927054535982366758)) (node (node (lf 14026940557) (lf 126459138850916) (lf 14026940557) (lf 14026940557)) (lf 58827831861283) (lf 15906480269) (lf 7449960551)) (node (lf 48930482233353) (lf 97318524526761) (lf 123709622493337) (lf 16980599003)) (node (lf 12819095707) (lf 105015911276715) (lf 12913288357382577635358) (lf 3227943))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (lf 774711505958748292) (lf 869299194305118368) (lf 15638257893)) (node (lf 7748434236364146507923) (lf 97318390292621) (lf 14430150867) (lf 60480388137008)) (node (lf 7969822190145161576596) (lf 3959873587) (lf 14967070931) (lf 139105000063196)) (node (lf 53328528777233) (lf 139100906021037) (lf 436900847076180048) (lf 3195211))) (node (node (node (lf 1155085) (lf 123157785346106) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 116561924366468) (lf 15772442795)) (node (lf 86321931657349) (lf 3288719399) (lf 121510330785989) (lf 2056371)) (node (lf 981871590655615122) (lf 105015777091751) (lf 53332555702301) (lf 140203706269886)) (node (lf 123705863938201) (lf 35738356211743) (lf 7181492323) (lf 3228023))) (node (node (node (lf 918820095555379332) (lf 2064508) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716168335497) (lf 6241755205) (lf 68726792429613)) (node (lf 47832446984211) (lf 8781505959783715651750) (lf 999917878962176198) (lf 15571026104)) (node (lf 8117414155484147122316) (lf 12416639145) (lf 123709890863261) (lf 3326221)) (node (lf 6644129827) (lf 140200686117051) (lf 486445941139210276) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 117659019165736) (lf 2483101701) (lf 2483101701)) (lf 6778331173) (lf 4362584112) (lf 131407277777063)) (node (node (lf 11879587985) (lf 139653412798566) (lf 11879587985) (lf 11879587985)) (lf 102815948431523) (lf 6510223377) (lf 8523735087)) (node (lf 396334361072533512) (lf 97318390276241) (lf 1794139) (lf 17114816699)) (node (lf 14966841503) (lf 102816351084699) (lf 123710025162911) (lf 3309867))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (lf 30239321546787) (lf 1613893) (lf 128108541542568)) (node (lf 1946329107) (lf 130304007577765) (lf 14430134419) (lf 1007735)) (node (lf 1269787) (lf 12282388643) (lf 9224371956933029675162) (lf 139104060407996)) (node (lf 53330676293657) (lf 139101174472861) (lf 123710025212121) (lf 3342667))) (node (node (node (lf 42334217674757) (lf 116561118134336) (lf 42334217674757) (lf 42334217674757)) (lf 127005875364007) (lf 1753287) (lf 8389501035)) (node (lf 702645114753925252) (lf 4228243495) (lf 990910679573217428) (lf 137454121795762)) (node (lf 414348759850500116) (lf 105015642841239) (lf 68725718556701) (lf 3195139)) (node (lf 106113677861009) (lf 34638576148527) (lf 15772459235) (lf 3219847))) (node (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (lf 128105521225897) (lf 6241755149) (lf 139104127639781)) (node (lf 100615582834835) (lf 3288719401) (lf 999917328870719638) (lf 8523849851)) (node (lf 2080595991) (lf 12953526425) (lf 139103053717661) (lf 3260687)) (node (lf 12013838499) (lf 140200686117039) (lf 130307766132901) (lf 94568469331996)))) (node (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 6778298373) (lf 106115691421881) (lf 1044962122311188646)) (node (lf 1812127763) (lf 1053944579064422562) (lf 14027423888) (lf 140203773452463)) (node (lf 88520954929289) (lf 797232803100295312) (lf 6376087579) (lf 68727732019293)) (node (lf 35736342749213) (lf 9224227824150620029082) (lf 140202699579551) (lf 3227973))) (node (node (node (lf 1188972292932182020) (lf 116560447045686) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56628540153895) (lf 55531042021381) (lf 7449960491)) (node (lf 1677893637) (lf 130304812884109) (lf 51132995625029) (lf 1007715)) (node (lf 50029859659795) (lf 837769598262853778) (lf 53332555816989) (lf 572024230804963390)) (node (lf 88521357631641) (lf 1135011022429847708) (lf 8302034753247350751392) (lf 3277149))) (node (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 1035927981531652258) (lf 181426532859980) (lf 68726792478765)) (node (lf 1237015) (lf 12819243183) (lf 1761367) (lf 7986798679)) (node (lf 121506840682651) (lf 855785096552530070) (lf 139103322218715) (lf 3293443)) (node (lf 7084274890716363292816) (lf 69823216705567) (lf 15772442787) (lf 94568200896536))) (node (node (node (lf 1140957193) (lf 125358687682646) (lf 1140957193) (lf 1140957193)) (lf 8560118005452542083208) (lf 14832771277) (lf 139104127590573)) (node (lf 118209782145171) (lf 3288703017) (lf 53332287348761) (lf 8523833451)) (node (lf 6375596055) (lf 34638576050203) (lf 9298167940976811278492) (lf 3227927)) (node (lf 15235080355) (lf 140200551866551) (lf 1062975421309026468) (lf 116558702215196))))) (node (node (node (node (node (lf 141839281831940) (lf 138548935098396) (lf 141839281831940) (lf 141839281831940)) (lf 55528088969251) (lf 7084410014100092207262) (lf 61029808136231)) (node (node (lf 9731940489) (lf 126458870415456) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 13758931085) (lf 1135037413930401964)) (node (lf 963870386419851410) (lf 4362477609) (lf 123709622509721) (lf 114248139091603012690067514)) (node (lf 12819112095) (lf 105016045559987) (lf 53332690001951) (lf 3326235))) (node (node (node (lf 10000375941) (lf 1409068) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 106115288670369) (lf 57731273498665)) (node (lf 10403111059) (lf 486415151055273996) (lf 6107619411) (lf 7449976881)) (node (lf 119309428072601) (lf 483379) (lf 14832853203) (lf 8389492828)) (node (lf 35736342732825) (lf 106115557187741) (lf 53332690051105) (lf 3260743))) (node (node (node (lf 83572548509828) (lf 138550679928886) (lf 83572548509828) (lf 83572548509828)) (lf 96218610196643) (lf 125907840311429) (lf 15906726059)) (node (lf 86321931657363) (lf 8707709974640019669132) (lf 414377900465750036) (lf 549504032302579762)) (node (lf 102814874558611) (lf 531458844581576742) (lf 68725987057749) (lf 140204511707358)) (node (lf 123708011454623) (lf 35738356244511) (lf 6913040483) (lf 3195245))) (node (node (node (lf 112710479093893) (lf 1835104) (lf 112710479093893) (lf 112710479093893)) (lf 468400752277356552) (lf 1679437) (lf 8389500973)) (node (lf 47830836387863) (lf 12819226791) (lf 122610110881991) (lf 1900760)) (node (lf 8117288054694580748428) (lf 106115288719513) (lf 139103322218709) (lf 3227913)) (node (lf 1335331) (lf 106115691405495) (lf 486445941139456036) (lf 117657945423896)))) (node (node (node (node (lf 10872832132) (lf 105564391079976) (lf 10872832132) (lf 10872832132)) (lf 24741763391493) (lf 1581121) (lf 4353927053985891008550)) (node (node (lf 10805715081) (lf 138553766936676) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 8707854109071898083468) (lf 8523735147)) (node (lf 396334361072549908) (lf 106114751783085) (lf 14564368537) (lf 16980598971)) (node (lf 14966579355) (lf 105015911276699) (lf 123710025195735) (lf 3309863))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102818) (lf 869299194305052832) (lf 128108608659625)) (node (lf 1220629) (lf 103915460059301) (lf 14698586323) (lf 60480387940400)) (node (lf 7969822186296669536392) (lf 3959840803) (lf 16846151899) (lf 139105000063164)) (node (lf 53330676293661) (lf 139100906021021) (lf 436900847076180000) (lf 3244363))) (node (node (node (lf 24740957921293) (lf 125356808634426) (lf 24740957921293) (lf 24740957921293)) (lf 127005875314855) (lf 125358017388676) (lf 9224444023324234498218)) (node (lf 117108525703317) (lf 4228259887) (lf 117112149942421) (lf 1859795)) (node (lf 981886983952621714) (lf 105015777091735) (lf 68725987057693) (lf 1148555359906676926)) (node (lf 106113677893777) (lf 69823350956087) (lf 6913024035) (lf 3252619))) (node (node (node (lf 385041) (lf 2080894) (lf 385041) (lf 385041)) (lf 128105521160359) (lf 7315497029) (lf 59930162339885)) (node (lf 47832447049751) (lf 1450033) (lf 999917878962176150) (lf 15571026104)) (node (lf 8117414157133615890572) (lf 12416639129) (lf 139103322218653) (lf 3162383)) (node (lf 3615787041520735256611) (lf 106115691372719) (lf 130307766132963) (lf 138548666662936)))) (node (node (node (node (lf 4630585349) (lf 123156577386536) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 4362584096) (lf 131407143526567)) (node (node (lf 14027071633) (lf 139654889193596) (lf 14027071633) (lf 14027071633)) (lf 129204227498147) (lf 1513262256791060496) (lf 13503584176538450182190)) (node (lf 88520954929301) (lf 106114751766673) (lf 6376104027) (lf 16846250171)) (node (lf 8191210140627843104918) (lf 138001260044443) (lf 140202833862815) (lf 3277119))) (node (node (node (lf 22541666164741) (lf 102266795671606) (lf 22541666164741) (lf 22541666164741)) (lf 56627600613411) (lf 55531042086981) (lf 1925227)) (node (lf 5704425491) (lf 130304812916909) (lf 14698569875) (lf 974947)) (node (lf 32437673631771) (lf 12282388627) (lf 1810525) (lf 2089087)) (node (lf 53330676293649) (lf 139100905906333) (lf 123710025212065) (lf 3178833))) (node (node (node (lf 42334217805837) (lf 117660629778496) (lf 42334217805837) (lf 42334217805837)) (lf 819750800968704162) (lf 1884359) (lf 7315742765)) (node (lf 954848893111279762) (lf 7449468967) (lf 972894631594852500) (lf 8523800679)) (node (lf 414348759850450956) (lf 105015642742935) (lf 68725718491165) (lf 3227907)) (node (lf 123705863905425) (lf 34638576148511) (lf 15369789603) (lf 3277179))) (node (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (lf 6789194545579406164104) (lf 7315496973) (lf 130307900350637)) (node (lf 118207768879251) (lf 4362477615) (lf 1777753) (lf 8389615723)) (node (lf 4228112411) (lf 12416524441) (lf 139103053652125) (lf 3293455)) (node (lf 15235063971) (lf 140200686117023) (lf 1062977070778040516) (lf 100066027552796)))) (node (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 106115691421873) (lf 1071984270166769830)) (node (lf 3025491222364862709779) (lf 1417261) (lf 15034097808) (lf 139654017663206)) (node (lf 119307817394327) (lf 864788446912512144) (lf 6107586587) (lf 68727664902236)) (node (lf 35736342749209) (lf 9224227824150619963546) (lf 1008928926708973726) (lf 3293509))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 56628540137507) (lf 1459212463857246212) (lf 7181459499)) (node (lf 5704458261) (lf 6936768500368374268044) (lf 51133264076869) (lf 1007699)) (node (lf 10404368998033204142098) (lf 1499191) (lf 68725718605909) (lf 572024230268092478)) (node (lf 106113677910173) (lf 1135012671898615964) (lf 1013431976714764448) (lf 3211615))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 1384489) (lf 1794253) (lf 8389501029)) (node (lf 17044108140563) (lf 16040468655) (lf 4353854988144777773126) (lf 7986798647)) (node (lf 121506572230805) (lf 828762948696850582) (lf 139103053766869) (lf 3326211)) (node (lf 8264866511433774596240) (lf 69823216672815) (lf 1053968771944571042) (lf 100065759117336))) (node (node (node (lf 2214731785) (lf 126458199326806) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123400) (lf 15906513101) (lf 130307497500845)) (node (lf 118209782210711) (lf 35737416605713) (lf 53332287332377) (lf 8523833435)) (node (lf 6375858207) (lf 279255615845777434) (lf 1826911) (lf 3277079)) (node (lf 8338730055520019054755) (lf 140200551866543) (lf 1892455) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c38346e38f9a1b8a3b9c7d10dc517463e285d088bb1ecc22e40718eee01c23b7c76f00e11d763b98070800f1d74003475f8ebe001a1f1c30707c527fe1b589fe92f301cc4bc493f866624fa511c4fb144524562028914945b0ccc1ae489d8dbe22724c1c679130524e6199893886b30ccc1ac4941865a2502510c3fd144122f617088bc93d70b944f54a2b8d2228a62e3860a944f27343914a258b2616fa511c4a101d213821cfc39f00e1288638a874e8eab1d540034a1f852e0b02480c0951201287609f838494370a541cd4a198e2e0e6a3c1c29703fd1d5e09f80070eae1e0a50bc0ff06b924562cb8915142b1b343a545298a5214943a5448b8912122c1624a138d9a0d6a508c33307562832507c333141b1c5c14c839a94171c5c32187488f9307ec36a478980e21dbc3e987888f2f01d4039840c8eeb1a643a443e385ea0c241f1879700e10e7e3e4877487330e7c3668398941308544174a07864a25fa502c5290a560e72501c06102c9280625084c293ff0d741ad80f9123927f637a872293f71a2c39d49f98a4e149427649f787e20fbc03c49f58436083440c48fd863223f24f9c403080a01e24f8c6b9098527be06e84ee93db03742bf84ee93d7192c14d49e9843e0a5415f49e7852a07fa253c4a70b02137a4f2c6f50e79278e03081c902dd1d463e98751000d1e763e7879c8ecf1f3c3b349698d961cc4397852712d124161b2890493c313c427984b30b41212644186e11091277e189842a93bb1bec4edc54f0e451ed63da845c93b313fc05f811493af0854315826693ab194439949d3864a0d2a4e8c57509a909b61ae826d06c523fe1af835d05ce23fa4e7c5470985273635f84c29397039407088ae9393141437549c781d21b841a449c5862e0c3c03c49c38cbe1c823b8c77100e127062e38608937f0dd445b49bd86ee22da4ddc1b5111526e60c7814e936f01ac16349b5849e0d6a459c6cd001a0284459835f05ce0d724d9c47f08fa1cd23d7c7af08b926c62d3810e935f1c2443749ad86da0d724d5c0bf135313fc0da810e934f0ddc28486ec934b0c1c20d49a387820d6a4d0c375133f1424375499d86de266e28886ea93330ecc39a499786d60d724cac61d0c320ba4351462f8c5e17e24c9c0bf0989047608e827693231a0439a498f8cf617e23d8c24906b5083e10782668eb711743ad87b0931b01ac164498b84720f541a349898e4a261e35e85e6930b14244784983875a0a6416348c3838a230a4c0c0fb06bd25fe36f823d068d25f633388a492f7188c2f285ed0b8e086c10a88310c62202a4bcc075062e103421849778bce1af439049758c4e25ce11e826292e31a2c34888050c5a186a4b6c6d5074612bc4b6496f87360e6438c896d831605324b5c5670a16136a118c33307ce0e72117c22f001608c24b4c48912cf191c232496583aa0c641b8843092c7021413182d50ea701c43b787530f6e125a1f2c07107ca1e5e3ba87c90f2d09f6319822904f925860c4895f812a01e24aec22b0446003a4adc6cb09a61c2c3868959888611924abc229089217ea2c7c58f096613b24aac0f900f1254e1e7841492a312bc269494f81a2135a4a6c09505be01e23d5c7530f5611724a5c5c70bcd252624a86b2928f1bd439041e58c861a8c17582e5073507860f0807303c925160c785310b411d0625084e08e7f1d0435a873e92871c041c046c18d761b0439e49418db60f641a4493f927201e40a183fb073924e61498938927b0dd4375493b8ca20a9a3d6c7ad08b924e61fc839a926f0ffc2008078926b164c3a54933852a0e82498c70f0e2a225a1f5c3e907d524be2c2873c8307060c48cc39d0742061c48c492d861a01e2495c3af0e6124a61fe835c86b309341fc83588c770a84153863b0521249e36784d4924b1c342324923876a1cc2490c3f507ee01e248fc3e706b92476126807892370cec19c800e92330b8c03c49178ba617da48ac40506b9244e24284830e591bc628886f092231c2439647a78f921e9a487c7150745243637a866d0e41242e37d8722848f087c186824704f52426124833506bd241e1f9874887d70fac03c4905849a240e1f7836092030b7447fc18700f123f6188807891f712bc26a48f98942131247bc5550e4923d6318886a8ef71dec3c0c7d50f0123ce33e872e8f231f543c848f18c5a1b9a477c18f029923b628186ea91d701c422e87710faa1eb22bec4630af923a636784cb0bf5239e2b484d491cb1cbc471c7310cf222b2470c5750e61237e384872e91bb159c26a48db8c5a1ba246cc50f0dd9235e25684f091ab18cc2fc48d38a9206bc2d748d181d22192467c70f0da9233634886ac9197069c20d48c9895e1b52463c4ad09d9032606484b109a923162aa87229187075c03c403d80e200f43b787d30ec51de63d4876180e21d843bc48c180c201e245fc54f0b5d22f60fc825c91771424432429d836a105a0f9c2c9058a07cc14e48b986de22de28786ea916b12dc36a48b3801e0964050835e916304e409b88af800e01c43aa87d50ee11d6600387578eb21d5a456c55f0ae21192455c07300ea101a454c00708ba1d5c3e787ae914f159c39648a58df61c82451c3ab07220b12450c1d1038201e244fc5630aee119244ec2410d26182a2a6c4930a9a16ca44dc53d0b0216ba44cc3010829) (ReplayFast.packedGroup 6 0x99c01c803704c608cc4298605076a188c05f8869104e20ec3fd86630bda179c1b482a3086e1b0c37580df09ee150426146058c461cd439886510d921b34356868b0c6a20ec310836908aa1bac275835e8c03213c525862d0c020bbc17e882510462084418836908620f041f986048c03180410688268c0b29dc41a4601949618b4311884b04c608cc133882710a620ec435803700720da453383b50ff61804328872d0d9a26bc1ad83c114ed180619382a705461ab402b80df0c02181438284a30d8d299e39a87310ca223344d740df817e0c9c143828505161ebc3da87590ec2129409c80df013d292e429883b14130da437449bb86d225ee219842d062e27da427ca5d0766214a404c3c9082d1fe61068a088f870c1c525862314ce106c0da819f0362069c404884f0ff2085453588230cc60a9c4bd86b3082a11c43e14809860e10541e083c9135e1cc4396865110120edc31183070ca21ab43458415078a0f044dd8a9e94cf212c31183070836067c0d881a7082a0f041e483c5135e1cb4328867d0d5a2a7c34589bb8e9226ec2828a6694970c1c551841b036a067c0d881a710960c1c20a83c107920f144d787310e5a194440483b71541202640188090c56292c3a44aa3860e106c0da819f0362069c4258307082a0f241e289af0e5a194433e8aa195362a7e54f84fb10c92a7e43288270ee2128410682a70ed62a764c9801b08e2016254dc6e71533141443340ff81fe13c254bc3d107a61d724ddc41508360f244dd4a958b8e189c2f34a938e020f244974a918422179a547c6430d412a360da8a8b834e200207fc0ff0b4213b2544c4ff017615242614a878e0224ba540c5d30c5a17e253bc70112e129d62a484c894e70b7c3504a5b8a7215143da4a4b8d161ab2512c3c9082926c634787ac925f1b6449749718dae1a4439d404f809e21b2229c75d0f4a114a458c0e9094213fc3cc89b10985013e027884a9117194439a44ab8b061624475437f807206cc08a404f94e61f8c1bf83d9135e1cc43968651009e215453a8829076a08343fe80b90f7e0bf41eb83d50ec21d7419682a70546015c028837d050e0a2c3da8759139612ac04f404f87b226bc3968731078202fc42983b3076a222c106804e83df0a1c2e781ee809f19441ea83d7065a0bf415382a306fa0a1c3fd804f00a222bc25280e1013d222e41a87f50e9615fc3cc882b126a20b427f81a90d4b15242d7437f90a61a944d787310e5a0ecc1da865106fe20a43fe820d14960bf419682a70546013c028828711150dfe4d7872d0e620ed41d9837f104d1efe17d804f054d0dfe1968a4b041a271c32882fd054e0a8c143837f0f7e013c028888b91620e0c35a89cb0f991efe40088090eae1ffa1bfc20d05fa0a8c14382a7017e1fec0278051035213fc1bf810e8eaf141451246a590c61c0436d832d14ea1cf43e3823512820394070873b138e29dc3478971076a250c1c1851d0eae162c3df87c10f021e441cf813f051e0bec01c804f041a099c35282a68eaf1c0436d873d065a0e0c28e894101ca038439b888b0fea04fc3ab8785006e0e7c0d989d892e31c0436d832d0f8e08cc4a080e5138e1cec39b87350e6219443648827041a0bf41c18a81054e04d4026816b12e2013c4458a5a92e325c4401488b89fe16940d4888a950b1c2c3868a838cf61192540c62b0bda10f453080390612099a492c9250e6129fe25284c294fb1a0453dc67908c929e62a285b294ef1b6c11c834694eb0ecc52e4a7394de212a538c417036a219a537c3c314db0c1c20a4a6b876e2972534c49311d5001e0038795051d299e31186510b8a299624886b28ef704fc3bd80f094c70be420a4a6187b21b6c196894114aa0d1a445c0bb022a043c01b80391116152452a89f1068d222e4458a551499297e1bc86ea94bb1cc439a870b0e1a1a042324a558472295252dc3d90db60cb452583830e7a0e7c09d8a598f82162a3abc32d0db61c044a183830e7a0a1c28e875694af0a144574a55846a272a529c2fd0d650dfe4e583d506fd294632885e6949f18b42e985218bf617e4242844c86ff038405d832d0ebe272c142837f0702148435f87030986154c3da431d80e60c72526c6db068d292e1968239050a0d1c35a838094931a6430c4a478316029c0834a458756018415f4a438d961352520c2f70caa23aa51fc6990bb2193a496c31512590926199821f04920d7c1ad80f907f201e4022831504ed28f61f383a506ce10a44e280f9145928ee1898371085128e614a8a1908c9283619d8a0d08c928de19d8a050ae6051c2328717073928d638c85349467175436a490f86660ff4487432986520cac3ac44d99466122c162848709b128ce244848509b128c60a183fb073128be19983fd14471c541cd4963874a0c3c18b87d4927f172436347d78cbe20623eac3eb0fa701e40a18398829714ac38c814b0fa30ce41d047cf8da613623e6c32506911f1e192834682971c64007814b06760e820a5c14b001d1f1614c84648f8705cc4b147b3875624fa3ccc6e114451d7e3cc875e8f0f1e643c3476d8f321db222ec7c308b901c63e18070800f1f0c003479f8f861e7a371c7cf0dc51e363e7878c8efb1f3c3be47a58f9e1e922e8c7d50ba11eb63ea87ac8eab1f543aa47778faa1f1a3b5c7d50ed51dbe3e9876e8e0f)) (q (ReplayFast.packedGroup 6 0x237628088dc97bf1644389874a825b01240984021825a00840984bdd818602e43f249db8dea276a5edc3330ba618b430e89950c32094c38b86430c961b5454085f7074602ac5ecc031001d2f5e38c846497ab0b8c17381fe97a719f446f4ad58e262b5232cc6f70cb21c825e8c6c30bc92f3e29e85830b5d172e2e485ca979b0dc418c831113ee01e45e5c0f906c12e262a18b888ea31d443cd843e97931a741fa8748978f04cc0c2812e88df17a42f3846f087d2f163c6875c9787073c0df80788107020404186b2942b0fcc216842b142a253229ac08300fe16c20a2c1450a69042e08584169783140c3764bbf895a140c26a4a41879a290429d854b16d52ef637b865d0e41290639187270df229025ddc56108c92ee60da841a961f141458786e7176f18c422b4bb583a610ca5d9c54709fe2dca5d8c4fb01d202fc0884baf864a271a5d6c075008d2eae22b8ba093cb0f3c4f24ba9861629063328a40974f08e411a88ae974b064c0804ba38b2613b427986cb096a04040c8874a974312b42818b1f11ae2d740c984d5173f14942d04b9d8a7e23aa5cdc50b14bd2e6606784da972f08544ba4b958a1e2e4e31986ec9723174c2eb825c971f18c43764b8d86ee2de25c5c53b17131be43914b878cca1c9a2d3c6db0dea1c8c2d389e4970b0c1c1314b83882a106c59283cb036e23aa5c0c62d0dd92dfe18281b708352df60c981069297197c10a894a942b06140c48a1496f70db45bcc6330dd12dde333872696eb0db45a04b73817e289a571c62b15c52dc610a85ec96df18ac10a826286570cac3aa4b6d87a20f4c4754b698caa2da25b5c2f7148223ac5b4c6f70e411a3e34a868f11d52d9e3288726917f06a445f461f8c62187a573c9470e462b6c32a853f15cd270631286d70d222702515c62514552d9637a89c296c710d42f24b618a8e1c9a50aca1506b92d7e19a825306c511362eb85fb0bf219ec2264b5d89e213b40c980a102012d6e20c873f125e068c0db86950d1e1bfc47589b10bd611cc2d649e189e613c44f086d3032a285a5acc35b07821cfa5abc5d308c219d45aaca8116872d0c2fb4b538ede2d463b4805896971bf45a54b4f8942137a5a6c4ad09a52d2e37f88ea9693176436a4b478abe1352534c6ff0e7117ae24a8a6885a71b0c2f540e781ce0b4c1f24a95842a2a525a2c61d03e22bda5a1c03108992d0631886e8967f11043af87a0835f06bc20d4b3d8cc61ab252ec70d0abe1cc2411ca5d1045036e0da841881af035c00480da96770c642194b398e622a1439a4b378a161b9a584c0bf16112cd639d86bf13252cce0748b1096630c1c4a94b2f8a161baa596c1a9021d2cae2b3873096531b4c26a4b27906e1bec4234b25879a2c8e0d184169643066409949d9836a276258fc503118d2c7617382e90e912c6e3d1845085370b8414d4b19817a045458bc0170989286e19c8a1a962b0cec0a3839c853707e414d4b1386d21baa588c325079e0d22587c5050b2613b427986cb096a272449a836d0322040248fc333123d2c2658486c309892c362ff863482ef05540ab817700b61dac3b84b0b8466268a3d2c4510f4a1eba584c2150bd11de6305860904761de42284b07830a0402582c4d309aa2c0e017844e96030d9c4fb895586b60d7412a895495d3196c5744aff866a0cdc0074afd81ce038c4574afb8d361d22571c65f15c52be636c85850e712bde30e861905d2095a57ac5050dcd2bce1b489c891f313ec47c4af1860e232a500c4fb14012bbe09b819b02a92bb61ec8a8695d70da41f9842c939f13fc4e7497f865a0f644bf4aad82762ab2571c30715c61ab2573cadd15cd2ba62e48a90959705c40be85ae93170cb44c54a1d865a039456545cb8f5e172c3ac46c58d8a129450e4ae785e623ac0cf83d3082d0bce17983d108292b962ed82530c352b8e56e87210e4e106c20a86f70df215440cf82d911d52b86196897e95bf0f6439d4add860a2b5a0d0c1a101ca044a56dc5510cca1c7a103c5cb040d2b6633e880a95af06c420d4ad589661b52569c68d0c11083e01b820e95a3080c11a826294ab0d1c52a8348959f00dc10b8266959b1afc381870515761ed2565c3d706912aa65338aa90cc21eb2564c79d0eb92b1e17d8266834b00e40d2811487c30bf4183882487bf0f841ef8770840f081c2f34ac5807206c408a41ad835a16ca4d8c6b3136212543b84ac3835e105a560cabb15712afe29c85ae8bc70bd416a82d904c6178c356401d806e00741334abd892615142d64abb898611b42624ab98eb61ef42ac4ab78eaa1e2a557c4a3027615045578522956b067c1e3841695670bcc1e28414956319f43994aaf8946145c2614aad894614e42c1852295571dbc3b8879b0eaa129426184c508da11020ddc7890375213e3808589109d26c635986ad092626c21edc70107b61a5439d4aa994ce17b421b87ac809f013c4084aa78ca21cb2552c3c914ed2a8e1d9897a809f013c4364aa1860e289254fc6910dae1ce2535c0a301b1299e32985c90bcd233625185390985213e1ee873c906b18a4466483180ee01cc18f47c38e1619d4399404f809e218a302c3c10c031a2c3a4404f809e18021c2c1390709037e10687bf054e0a8c02b805101bd18063f187c3109e180417e88268c031f8c3e1884f0c02292c42587f90c46) (q (ReplayFast.packedGroup 6 0x91e5f88a6d10c1057e38788e08133206440e8be91035024642e894b10b5012e40f8bf11035011e14a83ab0672011c285815f0d9e1b2c1cd83a105760634025821f13d20c545ea807880970eac0058933052a0ce4023850b02be1b2c1cd82bb03ca1b3c2b4840b0132024402541e58446091c16340998ad2142c1ff83fd0dd622840b780cf07da0de2048c339052a0e6c1d0818d0b46024448082dd0b7a026403c4091852a0ce416282bf03e20792025c635166d011e2058c6706720a5400589330756011c067850f02be1b3c365839b07420f0415d818d0096024416282bf0ca2091c0f88249126e0fb44f1853710a6105439383071039092628781e50c6a1b9a048c18d12020b7403c8091025604cc1a78a4680970aec14a83ab13d2092418a8937055d011e1d5800b1266011c51c8a1b0672102c14a8399014e1b2c0a18c6100d61c54429804b09b221bc20a8c63879e20ea26cc35d16be0d8c1b681f1058e194412388c110d61ab4348886e8097102c02383ab14361c5414a83990d96002c4998a3902863184429806b0de60bbc26c89e9058a0afc0ac804b08fe07c404d807905da1a2c6318c69860e205a631c307102a2be440f4c61938a13640ac842e8beb0bbc1fcc3c108290e4e37a892e808f011c15d89010726063416e8079062a0a544b183c107f1102e256850302bd0e4e14a800b12660eac0b587d10ae61192123c67718c1011e15d83c106720a5400589330756011c123804b058a0afc2fa81f103ee18d420584650ae60e4c23f807501362f0c1fcc81114da214a1c9c3eb126e07941c9816b030e078a0f2c6d503ca0fe2205c7170c861b541fcc621095a115215dc295001624cc1d5833900d6018423283eb126e17743e88717031a1ecc2058bd505d60aec3274247852a002c49983ab0672087c4f48a4500d611942ee87d117aa318a023c295001624cc1d583f9043e27a4522806b008e119412387d118c7063403c43f987820a5400583ab0096318c51883e707f201e403082c5102231ac23f8c6898d7018424d8c698136066442983070831318e005804b052a0eac37483790846318a633c00b12660eac3878c658aea29f43994c6387d6018404d82c508fe126a630c67f08c9317e38b86d498bb210c598885a855f0b7415748c1918218ac314888c91832064312881a855f258c205415f852a002c49983ab06720abc0af82230bae2f5462e844308ca19dc3e882c7031a230262ec5d70446134c2fe85730cee11920afc2af052a002c49983ab17f63174269857302be1f442324c5d852a0eac19c800b089e12142418487136e0b140fb890102d60e4c36a42af852a002c49983ab143628e4387857309a610d42428443136e087c4368811055e316e3158868855f0abc4344c598a12115262bc70918ab1cbc244873098a70f64526457d88c215f2499c3ab02921c6448d893298a302fc26140b3816629fa627c78b0489288e1f68a22989b11243e74c4b8e7a0b6439c4c49836600e408947d18e2e1f42623c33b001d311637d872494330a4c15f46478c8e2862621c44b006531062b18730987f0e7c3bf80f2987b22441e788429877152c3934c39860e2ee232cc6f50cb2251c391866b0a7623aa61bc213040a1d623c4c36706b906e63c481b8986b0ce42ed821f13cd30ce5dd84d4918f12b44638b5d03262fec004810096231b6c5884c31829205b2617c5490186128427c84c2946b052451a48dd935e157c39646c589461b12344c4ad11b91a0e2a389fc86431a0c230868886370c6c03a832096b716145ad4b6b86162daa362c6bf0d89178e31585e2962f031458b4aaf8e0a2aba60cc6cf1831252e314894a889b002c226424986d609223eac3a70fa928e619c8a38955b1c1455641ef865e07ba459c0091165287e33b8a1e830701cc0c14a3f8e2228fa524c5d9149130b638b8bd6943f088c50f4ad3882a106c1e281b70eb91d7e25184a50ebe2b4a5c2c1f904b12b4e3d487b508a22b4a590c629170909f620d803516410976021827d05020b6c12e4c2b978e041a614c29907412eb61e187cc84f72eb413d4c278cf21cba612c0e909fa2cb2611c073008a041c09846ab8ab6159423246a98d561aa2157c65f16e10aa602f80090062008c15782a905620e7404d848f02ba05320cac1950a5a1682610c3e706660d6a3d2c5850b061e9260fc70b0cea1cba118c3e70e1e08c25aac5d30c322654230864316a9285e4fb8a1700f13076199824d07f20d6a60dc3331095306626984d5005e0284007423187520ccc11880a706b9305e1da85770e693056380884a93bf0ecc4ef4c13977e2c0c2694c118bb6092c30d44f5896a03f427a4c0f8756051c0b64c0d8dea1ce2605c71507fa1d22346c68d05161902604c4b90da9301e3318c0584362f92601c3370205300602e816497ff1ad43904bbb8ae62eea5fecb6309ad2fee26b84d50906113a5fcc24d08060d6a5fbc279004609fa5fac6490da91ec619a87b0851b0a34320418b8cce251a053c0a703152fce348865f0c4a1ab25f8c6f512e12fbe5f2888497db215c180882a96b316145f6869104662d625f6c6910db22f8a5f5c42905da2f0a5f4c65f17c92f9e36d83df0ee2162439e4be58b8e18942f34be38b8e189430546a98bd61aa43204be1873e1e14475813f0e060e0a0c5c18b0205) (ReplayFast.packedGroup 6 0x179a629cc530db21b6c432883b15e72bcc4334c5d842a21a2445c4ff0b4a314c35c8a8918a214dc62d8c3d0d6e21a43fd82150bce0ed44454c538d3e214a51ac4b3146930f635c80bf10da273c4334beb8d6e2faa61ac62b0bcd2fae331862b15212b9e28186e68d3f1b644328c3910ce1a7c57887fb15ce218c2b48bbf0196034c0078aa1128e212c3338047104d2b9e34f86b515cd1a7e43686d710d630e443386d918722fac5ea8af511e2188c43486b7042a2bc43fd85e71542194434f884a97d72a644324bd58db221925aac62d16a92c2e1838b6f161629b25e2caf10ff52ed661c88669643032c069800e949b15d43fd4a398d6a270a518c70f0e6511be35b846e8ce719cc3564a2d8c620ddc46c4a2386da1bb24f6c3a90e5d27a61d48c2107ce1ba4135842a92c706dc499c30b083506b624a81ac91ab14645d448a180ca05b2448c6650aae1c9a42cc6670e41207e5e282448fd71afc54f47d58ece00ea0fcc1f904ad1f4607a835e8d3f15bc1d787348beb00ec3b3875c89cb06dc3b044d9865a314a136c3e70859099610a8264822700d45c984f702260374136440b864a0f3c52642ed8f5a0bc417f877085770be410682a2855f0db413c41f78ac611920b8c5d702e10796603882682e3088446a412589ca115208cc50508a902660b8804a812305ec087404b90c20eac14a81f7145e0aec1578a3108c21a7c092811900960f0450d86f3001624cc0f284d908ce011c04c8090856b14dc3914099852a0eac0058933057607940fb8a2f146213641578119008e118434f812500960f0450d86c90672003410082c70816122404a816f01320362123cb65103102661b78a2d023618d4376409191821c6c04c82ef0122106c0b9826704c61c843918b6900fe0b5432f88eb0a7e21d20ffc875017e1faa08cc3ab052a0aec15781f71462012c1e08a1b0de61184517869f024a1364430871b008e002c49981e506720afc245820103e202641ad836305da04640b788a1052a0b1432881ff10aa31ac42c41ff852a0b143288c348233002c006811901b1012e1d582bb052a07dc51884d9145e0abc2308861001624cc0f2869f024a07fc0258a6d18dd07fe38d809914da07fa092c3e7024907fe123885c83ef0abc23088610756002c49982950576079419c81f712c6288c4f482c5057e1944100869f024a0f040ff8c6d108507fe0ff821f940e21aa092c29507560aec4b182bf03e20abc162847f0916011c005800d17d60bb43ea8bc3013605bc09280d883ff20645f2881a83ef0abc43083ab001624cc14a82bb03ca0ad43e881f7120207fc10f84d9058e050c4f641ff8fa20eac15d800b12660a540f28861056a203c1d585f503ef0a544f482bf03ee07fa3e8c2b510c20eac14a82bb14360e6438a814309b2203c406881f079e012a15ac3ab001624cc14a82bb03ca0ce415a8c6f042a317444887150b460e6a1f4c23d16410ad61d5800b12660a5415d81e510c2024443083ab0576002c499829503ca0ad450d871504be23045368c3d0cbe25da15ac3c105690abe43083ab001624cc14a82bb03ca28e41e083e9058a258c5da82af056b29b404842af87d20a541d5800b126611943e88143056a0aba5dac2950756002c49984650fa2050c15d84d90bba28e443081e518c10fa61d582bb052a002c49984650fa2050c26c886103ca2ed46338819101e258c1f482bf17aa206a633c3ab05760a540058933176a07946338c6f8756080415f8963042a216a633cbb50756002c4998861052a0aec0f28c6702e20242633c00b126619441d582bb052a28e41e081e507d20f9c6334c6d97d22112633cc671086281c4464c6797ca21aa5dac00b126611941d582bb052a1f440a184d9147217740f28861176a31860b881ff9032206c0ff8bd584022fa20ffc3c1052a0ce40ff8bd504b628bc0254bb58756002c4998a390b470f04536440b857e07fc16d831e82e30ad41f483ab001624cc14a82bb03ca05c42d18201042a216c630840a8b4705c415a83ab001624cc14a82bb03ca168c5da8a6d18c30f0461e871514352ed6430817118ce194431589768b470fa4429417187d2168c15a80470756002c4998295057607944308813101e20342d1829506721f5c4a3881f0e2a0e6c1e0893700f6105420b87210e4e2da45ff82f70df215443e6817111d5102e15f82ef08290ad61d5829508160ce42ed825303fe0ad40058933057607942d1881118ce21a2205c2bb10c2168c1d5829504a60b14630881087d30ce414a82bb0756002c49981e5008e21842d1896318da102c1f482c50ca200345da837501b205bc29b872488170eac511840a98db0eac0058933052a258c2d182bb03ca0ce4511886118da102e35e86f51122207c315840a98db011c14a83ab0576258c636886087d30eac14a89630576011c43081d317860fa450d86f318db219c162865110c631ae2a3871e98c319441d58c2118c1319e1d582950576218416289630cbe31864298c3594da0f0450d86f30e410abe14a82bb07560b14005893308ca28e451f82ae98430da46104861801624cc4308a7d10d927b6244816a90c3218443649819622252e4f6873c90c30eac387872e8b7b0dbc4c042bb801624cc1d5806b057628e22d1c24b1869136649689e888170b1415f86510402179a124c573091d)))) (q (q (ReplayFast.packedGroup 6 0x1aee00e86e90c6211be0da8345934a204217fcbb310c5043644a86dd1105039e053839c803b042435c8a2f003a0db43cd80bf01ce273c17f801d06da1e6c35c80bf01ce273c3b940e7803a0db4517810901ce043417fc6e50c62115c64482f18dbe21aa086c01d06da1dcc073c01d06da28bc1b9879b0d7202fc27f84c30a6e039c4ec87090e62217435c8a8918f60edc05f84ff119a2aec4d581b505e1039e00e837310a617fc084869f08de00741b685a50f36039c26e810d13550bc635d883b0ff6209c072834501c20ebc209884b05e20bfc5f0410d836a2ee44b1841705ee0d140bd86e30eb9039e2898ad90dce18c4643401d81ce007408686e50ee72a6c64b40e78f3602fc08684f70d72130c29b8109003a0de451785a51512039c61e476d8e621ade1da87fa81cf1fec3848922803b204400e8c9b003a043437280e70e361adc64c8af518791ade23787a115ea30e443940e7821a039c00e879b0d7202fc27b84c30a6e1b94517830711822ee45458af50d6d0076408836910a61db408680e70ee61ae405f84f7098614fc55d8c61060e2da462d801c8ee717fc073833f08de28bc62d87728d6f1adc4428889042a18ac52889108edb039c2378875147217fc073846f10ea0da442a833f145e18ac3b940e786d2043437284f708de1ae4073876d101e204c64a80bf09862bd429b881717662a2440e87f316720edc4058a9d86022ee23b6c10d01ce1db23d0c8770dba21c23b6cc9b176a08062828c9881cf043437284f708de28bc35c85d301ce204c4c984350bee19441008bff103908061b4880f0ba61b9433e86750cf6202c23283011772205c08c8bdf069a1872073c5d3021a1b9427b86b90f36264c21a85f701ce19445ff40e786d20cfc42985d30dca1ae427b8993086a17dc2fd82010ca2178427b8307176a21b4282867d10ca209c05f8ac50d722aec4c984c30d3e0a8c153801b08821e843b68a9d034e1504209810f01be039a3cdc46f10c50436373810d0f36203436f8c6710351e6e086810906f21e6c3738623145e2b2463088689593103c46f479b881e1e6a4ecc8930dbe211a086c369021a214a3cdc8f1193504360868810869f02fc35c81b509fe27644d48b19082e258c20d817b059e00f2086c33f0dce11bc5178ac9021a18d431184570bc21c6c35a830718fe0d3c20d872316d22b6c0cc85370a7e007427d88650eae219a00ec6b9132600743d5879b08810d3e43b88730dba21c42c984ed09e61b2c1a78934821b1b9c19f8ac902192a2e35b8c91042a179c328891115152fae1db88f2821b115c373862308de28bc4318c9910da1c2408689d910ce164c49a834f09e504362378863145e1c2405f83070d72043426185370e5a1944649410d89fe04344338413078224d2564c62308de28bc35a85ff0c5a222c3b9c69f154e2b243b6877295930c1c35c86b710c621a443680bf042a1c241338039006e17a42f38beb086e1944413805b0e5a1cbc29b83b718a21fec0868156954f1ae435b886310d221b405f84fb042a1c242618537154e179a237c10908de2b241b6837310721b7c37088570a06322a564c46f18ba140c5644c5d98ba11bc64dc85310d60da436f883a91bf21a410a88de98bb1b9c31686b511162044373862d18ba1b9c316862308de237c5174c818ace2c0a46fc6b710da214c4348beb0bce209c32883b311bd2b264298369192d11be64d836d08de140c64b446f821228bc64d836d159211bc37386331901326e64d88110a162ed264dcc9b18a611ba64dca2f11e2115c64c84ad09da164c5da88108c0b1ac43028414993321ac36e8864992f20ec3708864992b206c36e8814992321f436e888c95b31b7c56c4c87908a1b8443f4a8b95162202237ca2f0212321c237836d15932b24373863108ae322436f86e119153226420884517462b6636e883e9593140c285887b0dc22102545c6dd112511be64384bb145e2a2c64686e70c462b6440e888f134a0c1c56e8a6d042a2b3c5b7819f08de0b545644ad98e122b640d38c910ca2324c1838301101632243f94c938e12105430286ac99231cb4453857515192b66384841b082e31a418383010782229c4058bdf14f92a2e6438a2f15162074444830715e2142c20d880711e206642b488930eae1b744404a8b8e12323c3118ad9083610541e087490d161ab4328872d114e15d45454ad998d20c1c1808ad9114d323e3738c8d8a16219a643c40f0212321c19f86df0dc20de4645850310c9322e37386330c62115c43f88c7895a231c2784c898e120edc47047f993ea1fe44054c87836a106c1838811190b0db441d4c8396ba2efa5d2cba509d9320635a8bb90e421c8c32f86650a76210c5928b6a98ff30e440e8bb3102531f61db85750e6631c42698681089d217641c86df10b931ee3fb86df1009122e03582bf091600b40b74c7987da21ba63bc0d3088a136a63ac5630ff528be34f886e940b281423249678e62315439783fd145e14a44b34c7387fa21ba0afc3af02bd31c6269802f09a92c0e26984d512262c0a34fca4b0dae21ac5ba869f102131be180841a98db13fc4334c678c622042629c6b51117270c434469f8db61b6434f888b10a620ec432836911d9292e36d883a91171b5c4358863111618b434f86db1495222e4458c5298c31adc10a862b0cbe) (q (ReplayFast.packedGroup 6 0xd6606783588097012c3b143fb82f613821fcc53309710e260a18b1686bf226c47542fb85f614d21acc575076e290c399427f8b062afa025c86f10ce012c1b5827f02362424429850f0a1213dc54d8ac884ff09fc28788bb10c6161406e84f70e8109fe429804b04fe28bc1b5833706ba0d7c1268b8500f20fec1c4427f80960dac484850f0a120fe427b827f001e010c1ac887710fe269c402435986b20e264258a9311750d66025836b025209fc48483f906660d7447f89010112003c287850909ee1ecc01982810c66112c1ac845f08c2121425c85df0daa0e2416481e48f67143c28484f7045208940f28359900621d213fc04b0a120fe41ac884b079209fc543887e84ff012c1b5890904fe1026021800e84ff012c1b5890906b2212c5c2850902521ecc0de891d081209fc1a982dd0c6609dc00782251526079443e435986d62e141ac899707f601e24cbc333132d2e1602281c9025129460de8a50923b24741b0427f86660d4c20482dd04fd012e4298867009621bc49c8b4f8d0621b2025c86f1022012c517ca2f1271292e3878a4a945f13dc2848a2e809724e428483f90096212c5528a9310fd012e1b783af0e1e2d241e08a6300952d26199839b06b6278e1708b8480970ebc02549398a1e218a025c70f06de21944138585066613dc025893904b2278c1af45358a6a099a58bc1bd02c92c2e03f81b89407051c501807882d3158c0b446bb876e1aea093c11f024d2bae0ce81ab0eb92b662c28b4e954f15dc033816e87f30fe41b58b4087f314241fc885310de2a9c4334ac9945e218a553c50f10c613dc517c865134e1fea401c87d1006269e2c288d287f3143c1b784f707f2214c4378867154e20444d38333075e0eac4408ad910650fe6437886710a620441fc89a790962a4c43247b3823e28ba1fcc36f0a1e13dc56489a707f221b4413870f06661eca1fcc333053e0be41fc8ad990f20be42c2841507820d744f1c0dd0e81269e1b7833311021c3c56c882b0f6702643d98a9b00c207244f181650ac615dc0a384b9134e119256cc29f05f20fe61fc870f06662c5442e835b0736052414d84b9134d2b262878aa78d06218a54dc0c70dc92a2e17c841a888f111c0194127824e28be0e488fe934f1c2c5a446058bb618124aac14701590bc6178874a929f1a0416449078aba1192479c3b311e5240e066803f039204aa3f3c3670116095448147758892253a3b9c24f17990d0e388877485e3167403c40578cd2015c153410d849e2f3413f408b83aa070c03c401d821a28bc00e87e70a12326200eca2f06ea267c1788a2f003a0d0c3f38c970a220dd41f989551792241c3a5861518420d8408d811f01f21dcc21880790b3e271404585250a62059c1de49558d9a1c4c4aa835b00e618542cf874c8fcf24f45174343945e0dd4374401d945e0dd417889bf003a1ba43758b410a22325c3848bc907e6241c3a5861506c20d6c07a811b0242047c07c8335154610c403c859f045e022c22f8c43001d007600e88db06ea1f8a178c01d0fce0d0c00e82f10dd51f9e5ea886e868714243f142f186ea0da43f3410d821a0bc40868343192e18c44d38a2e95130f2c17b841494a3072403c4343821a0d0c178c2f110750d0e429810d06862042525c3ad0e5d0d0e5178343192d28c61d6882686872614183883b10d210541a18a30947329ec4164a31842a0c1c3158262942f1c243a44a0f8aea2e62372c0cd001d1816129861c821b043430286e4909327cc4ff46e596ea3262086c10d133a28ba086c10d0dc91d8e1b786ea8dcb3264302ca2f0bc70dbc4cf434594662562086c853109218b437288490c5a188c0868a2f06de22e437584f710ce20443848307003a1ae44318869068a08540d181b704ce181458b803b0b521d8c2608a6d0bc61dba4f0c86309f221924aac9f312a9212600e89f10dd104360868a4b10dd1fc642486db0db220fa3f3c7f10db61f7a086ca0f021a1f9c288836d0dd51f9e086801d142e1f9c3188505144504361b6810d145e142407d89e1176e288a086c36d168204323f3c7f10db21f9a507ca0f0dd628bc284810d11b621bc36c881510ae21f45508c1b161528be00e87e2821b043436b86d910fd285e3f886d70fd928562568c7c941f00744f8c36f0fc52766387833310ba283c0a484650d0215dc51849cf8e121d1a494c6990bb21882491c24f17ee2bfa470cb5d09ad237e3888a32912b0ff4199836283c71c4c4ac85fa82db05a40b681850112078a42ec3af07391e86280895916991e6e2b8867b1221175e2eb86d48d3f15cc63b434f866624a2100c71506661b5200ec01d0dd60d3c34f82008dbb2cbc433434f869e1a7c00e86eb09ee1b744368863017e151c4f8434f869e28bc34f801d0dd613dc36e87a110d6218c36f80bf13e220ec2a486b70f351e8600e86eb0d3e1b742d281090a250d3e1a788528f370fcc575842b012a1dcc366835b05b6285a3b9ca15120d1a7e00e86e911b60d3c311869f0d6a319c43788691386237a35dc9af11c10d3e00e86eb069e1aec100c20110cd1aee35d801d11b61b96629886c8d771c6c1a7801d0d763264371c9c910cd1aee1a7801d0dd2188c375869f11b6319c433886f165e1414553886488df219c2b787fa869f11bc12f86bb069e218a35dc01d0d761bac36ec5031931) (ReplayFast.packedGroup 6 0x1c3c49540f381e6214a236c011001d03ce23680f3004a1f944398879053a0f3c41e83d107a62ee4183830b10262dec32c887488e71bd439d841705e62b744a389fd033e1dc423986390a7e1eb2236c0f3004a14cc4258701079211b4404829d0362067c444890b07b62b6c29f89188a6703cc29983cf07a60f443038559111221043bd8b7b16ca22123bdcc690c3d1a0e4a386650caa2b74475853f13f9187e37a841b036227f456d8b691739181e079853307820f3c2ac8bb3108e0ccc61c881d06da0d7406e89aa8ab30094236453381e614cc44486f50e76105435389468a670094079846d0a3b2ecc436446d8fd21a0c3f740f381e6218a13fc4a3094a04fa102cabb0a321562079c867040a06d4404884b08da09fc1d683af07a60f3c27f80bf12c62a744d48a970fea1df4079427f88da0f4c1e783c1040a06d4404884b09fe02fc13f8bb912c626a41838a9701ba1df407987f70fe60ccc4d640f38a661524079427f88da0f441e983cf078208140da880910961c3c27f80bf162a2ee44b18a9d1352045413f830701ba147404c800f002200f228ec4ff10420ccc1ae836307360db414d880b0c6e00e447585eb14f111b614e8204855f10dc264424f8c62093c157444b8baa17e2205c577061b1a043994205804a1f8a00ac015017e085401c8205155503ce05b80f285db11b423985ec84bb2c941768b82832b18c42ed844a804b0094437400b80160652012c02510cd0656319837704b9012e2578b46804b00944de804a81ef1fac2568b1f11ae2e4c0c985a108be157c609404b832a2154025883d079e03dc43c830d072621c2186c02506ee267a0cac68310da03de4318853150e0f3c0128377032a13dc5c78ac30ff613dc27c89e106ee04245c9886b10d2301c41380f70619065654383cf15862a1c0128607032a00945438455081621920caca87021213740ca830d8a3a212a0cac025150e1fec1bb86ed176e0f3c0ca80dd0f9903de07b871b10c2003c112830c832b1c3c27884f30da625140ca885c8c0f316445d840b879e16142058ad90e7e08cc34586070c3e21aa38fc1490ac6228228ec701064a0f3c5888383109e1cf404e851d0ef505a61d781688b4f0ddc5c945338b0a13e446940f786ee12d407b86ed176e13c2225c24b0c390c361db83771726010c0668065178e04cc01981c900f20c344a7844a89af0c3450c4025804a219a24fc65f0e3d0d665df8457163e13c40c98b9e843f0cec36a4025804a214a0c6c94b0f9900960258025101a0f3c1ac881d031a087c191c3931029087e40e86f50096203410f8047895a2602012c3590096009402383cf00960d640128047158614cc4034047908e276c3fb402586b2063410f804b0646127c1e083cf1202211c2d380cf0756011c3e184d509ae2eec51b8299001e0e640128a4702ba04aa3e1c04707561b4c36584af0962003c1cd869f0f89169e0c58820893f0c8c1ac804b093e21b4299c5a7082d127e4238393107d0c8e0c680cf06b2012c5df853706460f3c24f4323831a033c5df85610ae6087c256835900961f0c417832310961c044c04323819e12b426b88ff0756011c007806508ca00c42998299058e0afc32288310daa1684191482f94c6105c2d388328f8714dc24fc9fd108d0d66025849f031a087c40683cf06b22b0c3f94359901a0f3c1ac85359132202a24fc18d043e2a1c24f8535079e2b0c3fd414d873605341d045358e1e0f3c29a8a0f0aea0ebc25784350e661944242835914c611943e187f9105e18ac2f64a29890a1a121acc53506b212bc53e4981879e26024eac5db12a925762eb800e92ab0ce446748038d22200a0c6c18d10a524663478b4b0e7506360c688108833128425280f0816f02dc53f418d916a10620a6c18d029922d618381ae911b257454044198ff6218c20c8b4e90fb0cec45a44b391262d94446448f91e221aa20cc86308322a1c247849f9542212a247c58510ca0f3c531821f11fe2a4c1e78a6318b6209c47f8099001e01942bf8b1110fa03740118025007e13bc4c1849f096611942bb8681091d21f606683070e1e0ebc2c485830afe0f3c58887c70646037411c8903025624640ae89d513611066543841910960f3c380873c88331064543469588aa269a20cc3cf0832255451484f910fa085434a4a2990ca21a41e783070c562d6a4aac3af0e1e255404c8ab1145215dc2b1800f157f0cec0a38c2908c92a6e5aa886a88332554183809911fe0f3c00780cd145e21ac54d819908312a6e032870f075e05bc2bb856308ca19e414c85d90c9e1a2c39f4a93904e02640078a298e1e0ebc5144955879e298c4134695860e18ac533873d0e7e1af437f86950bd2106421b8954950f012c41d4a299562227c1158065130527be11e8a2892ab13943da4217842e2552191c3230da627bc1a44a2f879e281a450c0cd114123fe06388fe89cb068c272421f8a1e087a4e8c02b089d087e43388110096087c42949a78c5a269a10fc83b18b2142443283cf09ee087c62d830716b5087e1e78b55043d23fe19d80f711fd05a60a48168934f174c57b861d001607c452749978cfa292a4aac43d0bd124263b3843d007524061e783c9106d23fe25a895491372fec01884d69007182c35e8a9e8fd72edc37647b38fd6138229ac0cf13a114ce36587171865))) (q (ReplayFast.packedGroup 6 0x69c404477b87921dea32ac3c90f41145e3d0878d0a1619cc2078025021219541bc8b81079e145c42246558a161cdc19986550c5a174c5c086ab08aa18741a68bda8d5712b436a87170d56094a32ac6550ef51e8653688108ef72fc4536881a8cab142c01286550ef620122c7c4ad0b1e28cc3d048318c522042402c18b104d195628b881b15e2201228bc8110dea2b744a386650caa2db44fe8517153d087e258821e8a6b14d426a477b87820f243bd884a905f12c45fd439390ca20ec43383cf07251dee3e1877a8feb069c20b47f185c2136a3bdc0990be315a4473853598e2032c007444f8e6e1fc440b8815101a16144f243058a06231a08cc2e1089e1214161404b8892012a068c30501b1012e06884da804b1cdc20787e30d12012c2d3804b0fc6009420787370d12123a012c7e30f1a007439b840f004a04644088691060e18a4552884b0e1e229c32886ac823321b440887e30f1a012c1238737081e1a241b7811911b10ad626985f10da9094e36587170e32256426941198bfe1bd45368aa503160f04425833306ba0d6c07a89e3104e1fd415a84d509a6033c22185f1185a25b2025c7e30e6e103c344877b0fc61e34417801d0e6e103c01286891172091c40e880d0ace0f3c4cd853504a6212c380804b019e048c40487f30b7e04642bf8c4a8097159c025896b1486244c53d88a6905f2d944344803945a21aa3fac6cf0d961f0c4b6478d803a012443146898a22007401245ef895a1a2457a8bb716b9011e37a801d008d0bce2f7867b0cea2324232416d82da15cc2b082f287f3220407d87ee815702ac1fc411995d61e34552832d0e02046426c47d9886e1984427475f875e0eb43fa46b989421ae2154c45f0551002e114800a8d1b195c34646df8dbe1f6235cc6b90ebd063600e818c855301cc154411386da044a086c36502191fb636b880281ef140c07b463980fa18e23efc3ab14051a36381868c8fbb0ebc4ec471f87561c7a3ecc62713dd1f3600e8bac8f8f18b45ab440b876e102a179c3ab05e51f16387885c8de30ecc5e946e5803a1f32341c01d0f8d121e38789ec85c3121c4e841f985c207e232cc6c3098d12ce35686b108d6125a1e8c30b01b306ac20d40d78d7e1962024c0d900920f4431987c50e6e12ec57a84b316f61a0c06b87d88d07035c3f640d98f8a01241e8863301b22dec259868315ea1b92341c7df154a0f3c425899711321f72259c3770de1036625980d910d912ce024868306ee0db43f787df0dea12ca341c7c500920f4441787e287a321a402487c507a211cc34188f515e91a0e3e280490d061b943f147d990fe2ccc42246838a220ddc5c7886a88e72dd443543d18f8a19cc341883b079e2a9423983d08d07171c3e2804906da272443284a10d06212c353c7010d4d1a0e3e2833304261a0c23987fa8ef70ddc375477784261ffa372c83b16662192353c3270d8d036606c8bf08d070f041ad8233145519ce3398868896f067c25b467396ca21b2239c0c312e21afc37e86ff082a105c18582f7033a23ac21b8553098d0f4e5a0886a8093012440842538e1e0eb452582550cf2241c39840498f8a012412983071542232c1e8c84b04261fea194ca7b104d09562b5899084a7094c3e240d781ae23c2129c7e3133a091e598883a842715bc299404990da01244084119870207ac121404988e6012206bc11916a9012637a80490f8a035c3ed8213128e1f5c418836f101a1cec35389528427144437a83c107920f3c425880d06de0ccc1ae835b01f203d412a8253001e01e4461803f0266033446287f281af29b41e7883b00921f144f883c910960ccc1e085a506ba0d6c12a87e301f201e403d80d6837315445c340d790c2035a024c1b9009220744498a2f108e0dbc3f78307082a1a44314830707a20f4c56e86ad0d6211ac5a587c50b4a0c1c314869107a20f4c3418213042a083454b87710eee30dc19484a50d8e173433941b980921bd40dc881b048e25c406cc6f507a603644118ba9128d187e24b86ae848f1bd43ed836f096620320dcc049048e0dbc0dc87ed08e7187c239431f85260c7a341c2670d6200e43a9461f87a60f4434142f3957e1c5c232404980920bcc40e8893145e211a179c0490dea0bcc406881b09670f3c4b842f38092091e0dc8b31108906e61838a6d07a20f4c30f86910c520c1c43087c50b4a106c06b80850d610126408804910da0c1c53680d987a20f4c30f40499022012443640d7860e0bcc536841b07a606e2024c7c5060e289442580d701b2144419987c514da251c1e0866706b6209c12381cd01320eac508813304b22d2403a829305b61c64024848b08c9091e43087fa81b30ccc4308a6d0fb2251c1e086510cce0d6c3ee80990756284412c8b4905260b6c38c82c500d6119206bc307144a212c1238333097629b44a383c10ca2199c1ae80a101ae209c43087fb01321b9206bc33306ba02843ee80d701b20eac017802d0ef617f2123c4b3048e2072259c86d09660c1c5f9886890c31bd4462484f97a2131a418c511170120be2888b92904714fc39147eb8b8e189c54847e98a3e12940a047c58e6e12ec20780f2896f06c43b8416d828e05b460780ad00d61b2c25b8abe8ef71b242e98b488cb32b044e6463980262d4a305c7310e1e208a303c5631469156616a860a8a67) (q (ReplayFast.packedGroup 6 0x285c169805b107e24d42cc88410bae0eb4252ca9d10410b4e0d381b505a62a3443d84c5075e315c397832f94161192169c9350eed016e207817700b50956489867b122d05de08484f709fe1bac3738379176e2194197886680b7106c02383c10c0a26bc3a5857f00b6234c2d785370e620c043af405b80b6106c05f811501020f341e583c10c0a285c3458047135e1d2c43d85050b32221c1a1846518de315c1d6824080b7106c05f81150102043c1e683cb06f60f043028047135e103c49a8bdf04261ffc3b8878102ee31bc5f6805b075a286c12a8011141a003a048c0bf022a043c048801d0c0e0c9c20d8c6f01021dc43b08c3f05a62b343c88005094a0a3c31f86c68c0f011c4b183e48c0b018c43642d3836a02fc023830705a517c642683c3108116ce24a85b28a5b0f0c423451386da144c37543638e9614b41b143c996ea0f2435045ef8e921cc429485d685cb192c17286a08baf31542c6452d963a09640fec00d03fa1b5429684b88b6307f40068c088b1f18ac10882628b1b1cbc32184648407080c0f7c23703dd13162cc860685a70e7c3e088cd022a16342d8803d002e131435f86c30d5106562a4815480c7018c052c04710dd018e0318bb310cd01be009803c80c7018c38a82d31095018e03783c10bae13745ef874b0e92165c0ca82cb059e0f1442580790b1e0d0c5ba84bb09f6106c0cc8b730aaa14dc26e88110ff62b8c43485d308ca018c05282008b1f12ec2c786a0832b007425084fb0bde06545b945ef82fe0fea2ebc3c1126a21922c7c64b0c92145e48780ab04010f2603a836d17f2300c48e409182e60242052c0ab097202940b3406f80de0b4e1e283c7121606560ca855116d20b4a037c06f07920f341e581b996d206e40ca82d28a0b1d843d480bf003a043c1a080e10a0a1b0c2e78b19115d1416228860e87932ecc420406f90961c541e486f90dee1afc35a85a50782141405f89350e9620fc2bf84fb140206e41fd871d089e1eac5b587b700dd14161e583cd0372113e37c86f7089e23aa1e4c3c91075113e0d8893287930f2c1e68b690372065439088eb17522b5a1c9c0bf09f60d66074810e865f14145d143238cce2d82169c8eb16d62b5a123c53111dd006615282a300320162037c06f05b2187a120c82d126a20aa10fc2d3098d065637c882282ef154c55d87e902a9016e3b78769073e1e140bb805b0a82054c04e8140831b0cbc143894281ef2d0c2fc40db868e0d24120823f1395012638081370b121b041c14047808e009408487370092036c3c6821f0a0612b419180f706da2e8422b8bb7048e174c4ab819510961c0414e818d108106564ea8194848f0094084804701b61e3410f83230a061cdc07b836d0092091c4258701053a0074256898110810c8e28189c906da17ba10fc049004a087c538424b90762ebc432421f8f1a036c0248047004a142c375836d05e6087c125884a85e718c4373424b90760cb44e38aa510fd091e125824681b70124023802501b61954425427b81720452123c7f50ff5036e3c6821f1022219c18380da843f1c3c59583ad042603ce3fd8393104d0126023802502121cdc1e083c9079e212c13d80f30c6601241ac8af5095a091c5d084570ba627544ab8195988e233a024c83b003a012410f86330e1e04241b68333032a288c1ae82f3151a13dc3fd80dd0172043a10fcb7b107903ce01280470792212c13d81090e6e103c10f80f30a06091c1bc89c917022eaa123c4ad0a061c3c19988cf0ba6115c12385670b1d03ce00e80f2843f009402383c9043e212a179c50b114e0bcc37340f380921cdc207881301e6084c4cb87fd1052069c545427b8e1e0f3c39b827b06460d6428184ad1902321407b43938602232a1acc737081e0074079804913920db441e432384f61c3c1e783c1021221a441d836d06662dd41ae886b014e301c518839c84f7087c408801d0092218c2818bc5049712b43878575142a0ebc29a8733169a25542ee8a28843f0f3c1e08109003a0124408886310762f140cac7dd06661c3c2ba83af0f8a1ccc1cd80a70c8e0a6c1b141718a7603fe338865d0f69021e0438166808f21b4339878d008e03fc3198ae716f60e4a07fc0470f1a19cc0128109081e06540b8884b14be1cdc10f80ff11e2115a07fc4ad11ae2c7c07f80fd0a4a14bc638800f15fe175a0b8c109081e297c39b817111e2091e256833308ae0d6446b8b1f01fe0284292871918e225720b8c8f102e1088643384fd10c90656023878d0ce6140c0ca884b043f0f24550821e832b140c0ca8247089d0656281819514da087e1918816832b140c22a873707822f6c0b8c6f510ce21942c28a9f10d5011e3c68673004a042439b850b0a2e18cc51186050ba6255c10f884b120220140ca84ad008e1fdc2f8841502e2092c60882ef0442190c13d86a2832b18cc2e989570a16288c22a877b032a15a4355c00f096214d210fc6330ba6255c2858737043e115448d86aa843f06544ca800f0e2e087a302c6730f1a142c28b863314462bd4302477b8fee2ebc3ff4605804a318c5f88845175e21fa28bc78d0a1619cc0128109081e145c425860506f22e043bd4605900a1dec31683c9003a142c37a873703162a8440587f30c0a115425685f113f62b92302c5d30c5a142c30289950be219dc258888c900b) (ReplayFast.packedGroup 6 0x197c393410b882e042c27e87ff07922202085c10b021e03a444040d5951a210443d822106b10136110810b10d9009e02d830501ae03cc084802701aa0034026402781ae1b9c597827504e20bcc02d830501e6009c08c80db10750466004871517be1d2c3a482470232119414c86430585046623085650d4231c414986d30745036e1928011003a0f0449b8baf00f6036c43f404d8dce18cc597827504e20424057871501aa12c419d86d5065e1914324864d0e92046416183c109a6013429b816d0fea1fda0b6c6e501d21ffc0d3815680b71c5406b80f3081e042404c83ab00b6142c590816d001e089403284d7089e060c2328299057e0c5449b87d283070eac112806509ae11142b980410f9e05bc0c1807882db0eac19d816c889f1584618405b90da035c079809908262c8422782250d3e11d425787c308ca24dc14c805a88eb01941d584d5186614dc14c8b67058d113e5fd844b8962003a209c6330dcd10462578464821706d40878115040a042a203c67708950f262a7841b059e258c1e6815716d21c9c5c4847711d50d8e05c87fa865f2cdc28582f30c66177a073c71506660ff41a783ab01cd051619386fb12160e0c20a88d50e4103ce0a280f2855f069c1574329980e21a2182c00102120a9443142d381723092157c0b901d213dc08742a58a061b9c3198bb706090a36244868683d321cc281887a83c71b240f14145828a20441b68b7b104e2d0400081e9165e2a744428c07110d07a643a8c0710ed057e1b686dc828b00040a28709054a20a4410880b0aea057c42583c3055e0a340f442af800220a43198b37053a20b2152c83b028a035c0af884b07862262146c503095a2c0a120c3af0a6631543978563065d06c6455849c828b05142528145036a105c0d88833028a08165dc8963148106c654e8144833f07d419e41458002103c0848145040a06640cf884b0362211c5938859104106c612083c3000206c441485690eae07a65d7882a836300044be828d10f1067e000819f10f220cc1468888833f00040cf883d1042210459b86670c4618cc42187210436261a0cfc82706f622640d8819f079610443b88791177a199c3938721089e11d415282a703d20a42146c50b166e0bcc3198893180e223a120c88912fa20b2109c3c3082d08164098b9b102d0516637882681af000443140638b36051202dc3151489010602082250065000600080a4809f209c34083288003013c00087f4809f0004031804f053a2002027c06300b6011c02789af0e3600040bb884b053a035c41683b708161cbc39885631471035e000829d017e0c04209819f036231b406b4177875e259a031c7fb0b4a016c05f801d008e013c4d7871b0002084c425832700c6219425084fb14022aec0bb40d7864e035c1c08383050a0e7c3c287bd04fe081426140638ade24d4031875682ef035c3638381070618fc28c8ab881af1c0c38280d680b7013c000840f021205dc3fb8baf0ffe0a7402d880082ef05dc0008a7082ef011c4d78001081e15bc109891102ee092a0fec545055d05de49a859302ee061c4e782eb080d06e61928327106d05de49a85930b8222ac23f849c8123061c203404f90da013c04880010f4102461b686eb09ee000420b841516e6067c29f855116d5018e0e889f280b727245878378809f20ec00086e501ca2a240dc40158dc2005200bc3fd06b50056074832d06910006023886f0782011c25d8109003a02fc30289af142e1d2c345857f0002137425084fb07f600540da89a9002e016c42583c509862c6429b85450a72137c488865112c613ec3b08afd11d6114c56685cf0519005600084fb0942137402383c10c0a26bc3a5857f142e02fc00e80630976042400a8199002e016c26185370e82244402780dd0c860db428989150791016e3a58a1700b617bc0538193075a243c081800d13d5005608484bb000213ec02383c10c0a26bc3a5857f094202fc00e83fb09ba138406e80e3002e016c42583c509862c6408a853709be23e455d87311222194404881770a26205c4168015158a19f45f7845282ef285c3218bdf104e187c2324091881e0a7c1dc81510c72024415282a7050e086c59f409181020be401e405b8e96285c199834f112a17bc1b681fd075a0d8c4f586170a2d005e00084a1003a13ec02383c10c0a26bc3a5857f09c203a441d4001808e0f0430289af0e96285c03184bb0212016c169884b078a0f1c0488199034e06d4208800110f61ffc2cb856f1222013c32183c8800306d40d881a7067e285c3458047135e1d2c49a85990b3a2a3426284b70ede0edc3c087b7048205dc00084f70dce188c2594001817e000423286430be21cb40888537016e130c26486c5002e0a1c457400188ce14142bb8111122230fc328800116a60a9a048c2d310960f1402d833f0782181430784ff0121183e30788648c3f15ac34089108c1f011c4d78607926a219a2f8c6430d361cb403c853700f6175e05b8c3e8a0b054423385770c7224ec48844c598ae1632169c047078218144d782d30bde1d2c2bf84c509fe1414352875e8a0b18141e08047135e0b4c63744c5808e0f0430289af05a617bc1d68c6f048105de10d820d110a2dec40b405b881e18140bb8047078226bc02d884b078a0f0c41f89350be206d4048405b8c0a011c1e089af0e96))))) (q (q (q (ReplayFast.packedGroup 6 0x219a2b3c56710cd1446288886683a7074c4334305844e0c12085c10b0dcd1956052885285730e9415c46278cbe18ac310c21512ed17a610a85c70c4e18842f4411d8116093408e89048c9b0dcc219464b81ea0d3a24bc3370fa10a6614c8677058d055e234843f02ae125a0c1c32d030507560ea858e8c930ccc00b46478c4625da2cec59d18b22a6a322c4c50da919062aa87268c7f03e401046378a7623240a6463586ca27a20c6c18d025918c60458130848713644a0824301c22ada317c10103220614217436387520d8a316c9f70861188621e80808bf719d44884059807601643b5876483c30bf40f042ab87820aaa2fac20d07d10e5e262848f096e14d462c836f06ee185c226859a86970dcc1e942db86e62de2020c7c30081099621682db030a257a040c23d064a00741a58a0702f625d413282cf010217d215cc3c90572070c4e2414d801a0a5404c814c86430a7c19042c9898a14d42fd42a9875611f42448065028605744e2848b0592228c1498397072a0aa403c4249888a092230fc0b9165917fe5d284f0828b0bf40a244178bfe105a30ec5ff14e50b962ff82e4860b0c1443541138bfe044a0bec17d10d5054e2ff815284ab0954435461b936a21aa127c24f10d5002e2ff800a8c3317fc5a44617968a21aa30ac69510d5184e4d3886a8c231dcc435460f924621aa306c7e710d50d0e1a1886a8c1724a4435410d821a21aa302cc6710d517c62ff89e28bdf17fc46045df949e21aa2edc99510d5176648b886a8ba72d7c43545cf8f8e21aa2cecb8110d5166e57b886a8b1f2c04435457d950221aa2baca3f10d515c6524886a8adf17fc4594565930a21aa2b1c69d10d5152e34c886a8a77176c43545358c5a21aa28cc5ff1179096e2ff825a84b317fc12c45178bfe1a8228ac62110d5144e30d886a8a17187443545058c3221aa27dc61110d5137e309886a8997176443544c58ba621aa22bc5ff08ad12de46d886a894b0fb438a874a8903120424e447782ba0e62051c0a305e90c661b883a9057210b418c83ea84db0d9c13644758e2a1d243a5847513d60e6c1cc833b048d11d60068339048e0e72238c5cb1869117e1d98c26882f0dd4610891f07ce0ccc51e83a513c603d40e5896e8827151c4854411876e31921e4c433085a0c5c1f543ad8e1e0ea4398437d853e0dec1d6860a86c70dc415c42f192420bc21afc10712050d1e3338a52865f0bf41074315886610b41f888fc80930f74024430b86ee2e520b8c72302e21c8216ac17305aa2c2a184c6150c6909ee0d4827a860b174c31742f58a6226e2179c01d0d4d0b4e10682fd054d0b0e2a78b76857b0fcc07a8788857310cc21581d507d504b63808383128604dc09c8a568043008409642b786960d1c0bd80f085671c445fa874881b32da45c4889111d62dac06c4117822e028458342af8e222bea155c2330d050a9653e8824853b188c37342758cde0a9c23885ec84e3091421f879f0f1d09be36c87b284431a4c11d860c840b1c0456f41e986de03ec1a741e1841a098a0dac6fb1385060e37d86c682fb174c47884cb0da905e6273845482bf0c2417a88ea82af1e743dc41538e2a0e6c1728748828b08344b9412f87ba0e0c0bc873c82332e2420a8417033a2daa089c90f13c62252085c50308a903ce22f84630d09039e387873081b7140c5a640d589c2137c0778452815f0bf42c740a7985604ba037c3c315c101a625884af029d017e1fe83e7112e011c42f404d82fa1b9201ec21504cd009e40880270e6e03cc207810901ae1aec01e836d16ea2cbc47681e1151a0884026884b0ff602e402f8537022a106c04082f702ae2bbc037405f86da1c2439889110d020adc15c82bd0936045401a8277013609344f98a8f142d013638483ad12cd00f6079802701ae1cdc35d8109054a01a442580a7151a017c01e891111ba14dc2b884650c6e013405784fd0172106c17b830b15de15341af403d804e03cc06b87370d7604241528069014e017c546884b0ca219f4340867908ca145402680af017213f416988430836045417b830b0a9a0a7455a83c111d6285c38185c90d1619041be803d0026054a057ca8d04261fda026c83f009a1ffa053c7090a16187c453867d0cf2104464040698e120eb44718a4a809b0f0c3fa4027804e2042020c33301320eac50885350ae62812013c0d7004e0104436884b009a057a02dc6fb111501360da841b1216152c29d8ab516d5010606b802706da2cbc079840f02121c5419983fd183a0d3c4da87b10082039c05381e1151a243c1ce829905560acc3508a21032601e42cf845f1192126c2ef8113013501061b683fd0f620ccc4da834f165e140c2568b93040230642ef8a110af9009e013884b060a20ec1e187cd01d203940a28880804f0c1402d80271076035c285804d0a16000440082af03d1009e02d830501ae03cc0138041151a104c02f810b0172201c3fb8205082d017e40080b901a901361b1804c80832cbc37382f304de188c319827104ea036c4238843108a197c2e38bfd096202bc0078069126e017c5b1804081b71b9c3198b2f04ea09c413782f30306036c034c71517be04643a5874900be01a42cb84650d3601e20c1cbfb0962003c057c6d30d9e279a013c05b060a02bc0138a8d01aa104c085c10b0fee211c421816d8a9e) (q (ReplayFast.packedGroup 6 0x8ec2c38049083e15344754227844e209a010c5110041161e2e6868c87f7161c1fd45af865a0f644a145ad9546209a18ac5350629163e5c684b706de03da020c3fd0081160e2c8855b012e27cc3a5434d86860d3430543a5874a209a2afc3730dd5156632886630a63292c413451993e60d6a270c3ff07350b7621684330f2e064416e807889bf0ecc413444f8b8e10dc35c441f8b0629a2204c1a3036e1dc20e8c2d90ab107060e081d086070c0c4a44405843617b218cc6c909961cbc62a868485030a0418c44018ad217120c7c531031e167a1f8c4ad0a0213521f1c3cd06910ee60db85b282d305a4066891a871b152c3a7436b82f60f8a1a9c0ad0c890996132842a863f132c62f40b181622e9a18ac4c50a0a176c30b86430af90af611e866e853314d42ec427791da140c256836911c109ce23d85c484d33234589424f875a121c2448404810317843fc80808493157c4a8418d865a06320f8c13b026e23aa0f2c5e310c904762888762821b0fc45e540f5821a03d445c8862821b047413982490242288a07ac36b01ea03ec28489050c6103d607a8b7b10d103d643284a1023a04341b585c703ca03d400781f10f6230841f9824e81eb04342e384a106d60cdc07a82bd123e093e43782f310950796086811d044a0792124c11d06d609a402289f706c104761b5811d049209dc09888bb023a09241b582770262093c28842498492093414c4249823a0c541b5824911fa107c5e5429981f20d5c4b28078849f0a64127810d06d62dec4378b5910d10476140811c8533093c42483f312c909de02289f7049e27fa135c5250b3d093e1b5824f04d609dc08e8353086100be0178afe84d72f34135836b0dd1093e19b833508110436308824f0c220dac086804504e6183c2c7410d91ea0432124c36b04ee0474022862c83af140425683b882831e040a041c583ae071403c409185d60242049c3ab08920194019844f0532119433f8249136e2634049831e86231c541d580c7162a24dc1ff840103921f7a076c4a901da1382140c3110115021604284a101a902162d780850b59085e3ad8a5881831444377408f818210f432c821681130e941e4870f062618d44ef83eb0112023c15f8277050225a41c6851909be1b5234fc4ff0a8e02fc32f89cd18d51a664d788e48d2714d426285128cdf00744e9463f8ace1cb22fcc4b701ee0de22b7ca9909d9055e2f681570d6507460e8807881ff03fc61d4565838e16542e1444d8ad61cb221fc8fd086104e609c813b1151101634284630af50f1e1e38b2287ab10142cb874a8773164c2764393838e076c03c436d9532115213fc0730c7d06ee3d387c0825b10fc3ce87ae81fb113419e407f803a0c9c50e88b1138e0e4c5d883d500fe06ea07bc5650c2902b638d86c90de61c3c385870d135e19bc2fc8a85008e212c056822705b618cc2328855104a17dc374832708ce10d4241836d06ee1b9c39a88390fc213dc1dc83d90dca02fc0a880e507020e0c4c984c90516128c13f8ab90f0e296a056c0ad0cde218a056c9af008e214c408812d150a266433786c9015a17dc24180f6815b04b454289990bf208ac11189af0e1a1c2c29a80ad01f913d61ba81e78a221baa07ec7e308ca268460b856b10ca30bc3fd40ad88ae1c3c42585370e121c3438586cb0d9a02fc4bf8a01001e20ec23283690ad615bc43280fd09ea02b40c785a0825b1c2c38685f908ca1a5454286c903ce2f642fb86990a6a188c4d7870f10962a1437986cd182e2044096836912fe20ea096c6eb025a1f8c34889a10d261442096c327017e209c3fd81e1046608dc09641e79022079c413420f891e2a6430a41e78bf207c40f389af0e1e212c193801d0e161c342328467150a1bcc3668699182e1fec061869f0fc604b41b4883b12fe0f644c58a1d091e0e041c184f7051604ec0d288ea825b12dc37586e912fe13dc311883b05fa06941ad820f02591a7e1ba84b712fe1a7a096c3c102591a7e1ba883b06b60f044b846998ce626ba34ac009001a08b22fcc70d0e162a0c2fc870d0e161b242fe8735090611922fcc66f10c61b2439485f90c4617f421a857d0d2a1c3c4258327135e011c366885310220ed41d987fb104e1a6410682fd0fc6098c119823d04ce083c41d803906d2268c0c64425884a171234cc69912fe1a7234cc0c30d311a763b186eb06ea20e234cc4f714ea144234ac70d0e161b242328633131d0c7603b831c8ce7011c429466f935e011c429870b0e1a256433789af0e1e1bcc42586330a6a19cc408869112fe20ec1b488ed0d272be443246738ace32344ad466f8e1a1c2c3648a830bed025e2df80970b7519762b587348b4b159c39840d58dc20352097c701025d04761b8811c844318a411042058db6081218ac3650629077e2d281de8af716942bd45798b4a15e224dc5a5093516862d285a08b3f16942cf45c38b86219a2e0c5c110cd16fe2df88668b7716ec43345c58b8a219a0ebc1d710cd076e0ed88668383070443341c5838a219a0e3c1c710cd15762ae88668ab7156c43341d983b2219a2dcc5b910cd140628088668a0f141c43344998932219a2dbc5b710cd16562ca88668b2f165c43345918b22219a2c9c59310cd15b62b688668ad715ac43345698ad2219a0e6c1cd10cd07460e888668b6b16d4433450d8a1a) (ReplayFast.packedGroup 6 0x10b41e0892e854b022c15c883b15da212a0f2c3750c0a1ba2050c0470a2202820ecc45d0f290086152852703ca1444024886f180e0cac1ba81d90116137c21983ed05ba0c4c010432b8d22011c375836f06ee0cac41c42a58a4e07944378049008e1564602837d0a621574152820b86ea0ae20f2c04910de011c255852702621c0442586fd0dfe1564603837d0a6e2f9410a8691083e082c0f28814841718942e38be50416087427c85e5086e02dc454444f89f21d0220fc5091342267c34e837706571b7c40741318d221b5c39d83c10e72107c57c80470656194c33085590cc6212c1ec83db02621624348862502be17ac358413182620dd44d084e310290cae3488af90c4a171c5f285e5043a082c31285c70dae270422784510d8e0cac3d141978c56065a22dc1cd0ff50126272845b0a4e21a4344851110de12ac1ba84bb0b3a088417e8629015a01243978651106907de0fb87fa8a4f12ac22d8511169e21ba272c45b10d21a241ba8b7910210b3e14f82cf01621cc2050c93d10a5011602280a1184512e618984df086512ae49c845b927a19521f7c5370a9e136c18ac0cf0ff50c3635587fa84931b9c2f982488233137c2ed40d99512224406c83cd023106ce18a87fa822b08e41e58682810706cc041811485d715a43fd40a38146170202bc2fd041a015a0e9c1d30ff50b3e2b5830c859b1254217417f82fe1ab416682cf0d05078e255800e83a32ef439187270d7a1be433881d111d505f6381893e81170d9c26f85ad01160fbc187842a81ef05f407b41c585d607120bec535098a042c2cd86170ae2142c16481e303f605f218fc46309720c7a0eac45b066607521f1c29f115901fe05f807e81df03bc1f140ff89ca03fa11fc14906220bdc04c8527001d08de11f8237101917763f7800110f1035e06b87e288bf048c2e2435981720d6214bc5dd052e193a203c2c90a6a101c4ac81e311910a7e385845e8443088441340418082209a079c29f01e5093e14f824e86330a7c18c4081853e0202188c311104d0c3618688268bb71a6441340938126209a044c089104d0c7614f831c85730ae441345d98c6e209a0a6c14d104d104620888268ba324b441345cd92f6209a2e1c29f0d290c16182882688bf117c413437d86fa209a20bc417104d0f261e4882688eb0a7c23a428d853e0a32154c2a9104d0a4e149882689af135c4134407880e209a2d9c997104d102e20588268a9b1c7c41345279142209a28fcbeb104d122e24588268133026441344eb943e209a273ca1b104d0c6e14f831a89c7277c413429b853e0a6a268c9bb104d0f8614f83e08957283441344a59476209a24ac9c5104d116e51e882688730a7c4f543fb9306209a1f6c979104d0efe4cc882680c3018441342ad855a209a187c30f104d0a5e14b8826877b0a7c34343b78cf2209a1d9c677104d0ac6158882687630a7c342406580ca209a14ac295104d0eae1db882686270c4c41341f383e6209a163c2c7104d0b16162882680d701ac413436d8cfe209a1b1c681104d08be14f822e85830b044134349853e0ef21a0c67d104d08961128826845708ac4134317862e209a18ac3b1104d0bde1d5882685e30a7c1df42bf80722b1a14ec2eb0a2d0a4e2ee87828503140427742618e1a3102116c4a909c5088e2e185bf08fa1272110c0ad11e50796441804703ca215a0ffc293104d0796140836282ff0b5c16c8682809b05fc02641a5857e209a098c1e51071028609880a10265068605d81a509862aec2a088ea833f0ba412c419785fa2cf20bcc66314a505d64b183c715a60bdc3ae417193ee10aa09fc32d0d8d044659c8c1f115903f626885f681e318a434884950926107c07887ed0e7e1ce411d86bd0d7e1bf45a586090f5a0fec58d40f18c521a4424a84930b0a16243bc85cd09561e9411040b18aba119204ec0b1013a03c405f886281e308f462d848f09ee08cc349868b01fa03c4058809d04c208e408881a106fe0d040708ba710c60074466813f0872246209fc01d166903f6058809d047a0cfc12f820f01fa042431581fe81fb0274130829d09ee2a6446881108163188c573823d0c4608cc22a850b098a316a04ec23d013a188c12f80b118b60cfc18a87e306ea316437640f190de027604e840f016308f4119862318b61314285833f04be02c205ec223104d02c608585f8813b08f4311823318b6131428985630a16178419f825f01fa214c374848f02160dd427b836d0c2a05e427584a510961bec04e87450fc60c9400e8261047a08d411c827b143a1fec5e180b1068203841c18135032e01e403d87710f0204fc22d851f0ba21b1a058c2610222312405e80b0813b08f41198623098a142c2478179094a212c12f833f0216185426e8125064a00741b684f70a26158c130823504721b54178874b00f60f041a48383070202740ba8771073e2e9c3c087910efe004407885df04f607d409f822d08b60a7c14740fd90a608f43118233098a144c2a5833f04be21b4384825508ca131438986e90a16042c24786f1033e139c56a874b07da107439880fd00121a542ef40fd82e203f20cfc10b0c2905c638985270a521b541f6819e81ff2ef40b886f901fe2e0a024c3b507660ea43fd8827109613dc02487e3117622dc61788628093083417e8691003a06a413d82630072))) (q (ReplayFast.packedGroup 6 0xf540958079191a1b9c04b8593161a11541a64113881e0424023886f004e097c436800110c61b741bc8055191a024c247844912b22bfc388813b02560d141ea80790962133400780970206045c3fd8247034e044c54583bb11960bbc27541178002218c049804710de103c084802704be01544ac87110dba0de42248aff068a133464683d5025601e404b84b1099e1b9c31181c10b8a1244046816705ea0d1c02040558e260152062c04710de30e40134093808e21bc01383070002218c0498bb91919024e023886f004e000443186e70c460c1c61c8a6d15e2106c1e087fb033215a408b84d309221b2c30086b0810b1644437402b8002218c08487090037006c02388dd06821f8c015886880ab323436e858306f100ae328804710de009c25d821515ba0c1c61c862b159e055a00dc4110ff61f8c023886f15e2009a00cc22b012500165c68810800722641e183c1008e21bc4258301035e1fec120830110c6106c1e583cd12c61d7407f81af0ec21dc43b5824f0ff6212c0238063003e000c0028219041a086c3ac802b111e02dc27b85a6800b0f2c1e68963060206bc20d87610ee21dac12787910c76001406280550036132426385ab0946006412e40058ee21e4431d825116a61164148400387960f343ae877d0f3a0c9418081af078221bc38a801d0002000c002820904a20a0c0f5828903da0e8c33782b70832137427c86c7031e130411f8abd0e9e02143458be30881094615182a10cd22d4a127c54514b616a400cc6570d5e18f400c42418e2a090211fc51b0e0e0e7c3ad8545077107e61e38963060210541e28761035e14e42a28a5b0cae07e2117c2f70ff507e620d81a316fe2acc20488eb0ed60a2c00c41f183fe13820f2c46908d617b20ecc59310dd075e231857883a330bc45d41bd8eba23ac3ac828b06620e120dbc6490536243a0c8c4af0a1a156c26a418582de1fea0a0c14107bd05a60fc864e82c7097c41841618ac21fea09dc4ad0b26075c140871111be115c1c6819106aa02a4080412b88060aba094c5dd10bd045e6468400820f0dcc21f400d801a040c2e9410587020e0c147813b03b1035e2a8866b0e4902960c2811707e20412040c5c90cb6179a03bc0bb155d01ce1c08383050a07c2033c80f0002204a031c4bb01ad00d605f8a00806714dc5bb401f803e246a015c81d0646204a00fc0cd014a00840de816902c20cec19c83330da61b34368837b0e921d2c21c807303a20e641d38035003e00ac28786e70eea0c8458685751865007e010874b019a144430385910b2e041c03c812b055e007c232856d02cd00ae06680210e9600d43a4802b02ce14dc019402b819a00843a580350e920044084816300ce00a4015808108ca0ef403185fd00f201dc2b14081804204241a186430bfa01de2f7881110d2020441d4033804203340b385290af211842448483006500d602183770252267c5be403380ee0a6411789f5102200cc62d803507c2099a03bc0210e6e145c16580770b3e14240db41d180e6008436680cd014a06f43a4874b02d21cdc0b086d306f60e2c0a1814900f20b2c15782df0ac61194217806702de14dc2b6818f133e14241bb81b78dce188c22b84f101ba214c00e8301082a106c0b981b707ca074415e881c80e71b3401080cd014a06f43a5816106760ccc039803f00ba093c11f838b031e05bc4d081e4847f1b34199833b00e603340528021037a093c02e803f0e9605840b28167074e09ac0f2c99f06ee0c6c04d847d093506f649b8387037905a601080a5019a1b341d78169154e11943978a0b126e06f61c78c0082c307940b081bd076e14c20f2c0cd03ca08ac369850f1135058617b8065019a0e240528165072a0ccc11f807903ca0cec115816f0a560e3c3668161049e15e41548852849f093c0104161808e21bc03c86cd02c2093e288860706bd058603c807b00ca0584066816f02ca14ac00881090af2119c24582ef049e204408a8627108d045608a8415079a1d743ea89d6849f210c4478819134a2a240d18b69171623aa11fc2f700ca0334052816f02ca14ac1ca838f0d9a08fc232848b05be1d24010423f804201d412841e5819a019417b80a502ca0e54163816f0a56122423283fb10da033403282f7014a05941ca82c702de194429b872682c3174411281a4814b2944052824f039605840f281cd019a1b4c152885f064608fc42a42a5833231ba11fc50f186507260338446837b1b342a6840b08c90296052816183ca227c29940a5839607940e48a51039a0334052885f101e008449b823f03fe05840de862710b508fe3138b7710b614dc2a38c4d10a9029601081c914a2066449b80a502c231bc0ff40a5814a0794528819918de06f617b806503fe08ac11f82c706da1192052c1c914a20664052893718de07fc0b0823f037a0292130c81d17d220620dec1cd14a206f40e489370d9a1d243a585630b3e142458686e6849f0bdc032824e83cb29440e481e510de094649b82ae849f089426b41e58e6e00820b0c16108ed0286023880e809301e412885188043149c010886f0956012405085e1097619541ba89a1069611540f28865054a065c345832b0e1e0ea4127831904c2072c28a842d05ce0f9c12b83390b610cae43784ab0a4e028432a89a110ca0dd44258701185e1fec0e583b505bb) (q (ReplayFast.packedGroup 6 0xdf462a83b70161048e4d785670c7e0edc1b184650322021409185be80930ce4024425b92c210aa112c0c90725052e63c80fe8113137c04482b1044a052a128c11f0c19093e0ef842e849331e408641cb88de072a10cc08503b9051e1968a6114aa03c410c406b828e01ac0c241718b9a05640a9849502e1091e215842d061e0e4a120c1db167508fe17a816683e304442da86ea81df026407781f0845b1cbc0fbc73118aa0edc0fb4229845e04ac1ce4219878203fa036c2c5058200a40364209818a03fa100c847078207e41e7809909cd07ee0ec810c83f314b4428416981e202ac0b4851483e7031421841f183fe0e6a0f7c7f103090026004882e831b0f640c6843b00e507b60ec811083d3086c4c441df81da038c03c41dd818a04320ebc29b0872144a0e7c35706a209920e6c53b0f91050e35b81430e69072e35b8734839312b428081d909dd07061d68852837f01840b341b782ce0ab41cc41a7842a26220b0c16111f5044e639811305ca0e6a024c22f052a012409d83a0822702646398112832713f42c280e904dd045e2788193022d062634580fe82f3132c07881110a2a076422a417786ba13a4086417582220a74086417383b215ba0a8c15103bd05be0a8857a82d705441a4406d82a201b20b2c1650ff5059e0b587fa82bb0eac3fd415b8ada1fea0acc1bf0ff5018603087fa80cb01943fd40cd819a1fea069c0d30ff5055e0ac87fa82a7073c3fd414f83961fea0a6c3af0ff505261d387fa818f031c3fd40cb81961fea035c06b0ff5051e2b987fa828715dc3fd413b82921fea099c15d0ff504ae0a187fa824f056c3fd4121828e1fea08dc7370819045e39b85a082271d3c43741118e8e21ba086c74b10dd03fe3a4886e81fb1d3443740f78b2e21ba078c54b10dd03be1ff886e81db0fdc43740e387ea21ba067c59910dd03262b1886e818b0fcc43740bd8e2621ba055c71110dd026638a886e812f1b5c078407f800201fa04ac0010bd1024e07a8416811b038c116408786721762037c1fb0b61017637080ee80ab18ac0bc404b8e3221f2024c3390299010637080ec807f0e941e4403386ce0432010c1e9004100960468480803f1194027844c80370ddc0f340178dba32342124005800a00ac00d80170ff6007c31983770b4e236427b88630a92030c513886c803f005c3fd801b116a204200cc2c310d9005e00d802b000a0034012886f0092007c00c836f03d20ff41a7864b0066005c2d3830b10921ec4093811b0242003c11481c900ba00fc0db81d702cd00fe0a480ab11be119200bc00d004a21bc002802b0036012400c803306de192c00f801707fa07a401f850f0082131418f8201015606da020c7150be20e8c0a4818f0b62067c3a7403f80561d8c00c4033807e143c0204019809200ac006802510de103c025850f019e169c01983110132006400740338056006c02580270a1e169c0028033108e17d440e4033907600cc408404b8092001400d802b001a0094437803f0007218c1918003108d00fe00f871505ee0c4404c81f1001e29441158065019a0e240b2816f00f2052401f81c90af10126425804912fa0152024c00510da212c024801b0826218a024c01b00560034012886f0a1e169c067884b0df61c8448586510a6e0fbc06488fb00962ca43558a43124e256405e840705260a5c34d825b14a20dbc13f8133029e021c0244055800a21b2019c30114c62a2c1e580fe804f163c287848e80370154013802b0a22123c002886d001a0094437811d0a221b9c3118715003600cc3fd82f7003e168c0a94033860e0034012886f14da0f4420d83c102e61d2434586ad0d62199441d8a890ea5006e006802510de103c01982f1003611d2019c667060214443738623039a00cc53285c480ab00ac0f383771021009e015811d03ce0ddc408884b14de20ea002c00d0fc62e34002881080370f0444c4005800a0e5c00d811d107617d403785b31095006e00d800d004a21bc0028397004e178c4f0836f02c6218c38481770a3e212c180820d03de098c119849714c605d40fc83c1016e0d6c3ac833508d9009e006802510de00141cb87090036015428f401b916a1fea002c00d004a21bc3848027003616cc45c8b8d01ee212c002806f1075009e0068025004e0034012886f01261e6c2fd8464812700340498005004a21bc3cd87db02221194319872b0baa03f437340938056143c24788b900ab17d441d402b801a1f8a013c8dd0492143c3f1400d881e04240008863008e21bc013825f001a1c24062863f00561e6c33a805508c900ae434840f0212011c437802704be0314006800110c61b741bc833f191a1b9c31187090c7e194401582f9041a2b3c13182bb04ea1fac5b8820705a209c2006c0c510da024c023886f004e097c00088630212103c64686dd0dce01541bc8113012e11945868483088a11ec2e285bb0312164c04a86ab0382100c006409582120004431804710de21b464686e7081e009c12f86dd06f2044c0498055012e2c34232844515fe120c23d85bb0b8a06242c981170332121417081dd00ea025454583bb03e5045e38a83fd1816003427d844b0da9025e2078109008e21bc013825f0002218c36e83790126025c29b84cd1216212c1fe83330565025e023886f081e0424013825f0002218c36e83790e22) (ReplayFast.packedGroup 6 0x10400081df03b610cc0408316810b11bc0c280a302cd02060208013135e1cc402281f0808300041b9804080df06fc5358184808300041b48040808b01bc3974041802626bc0228041021901be62a806e808302140408013135e011403e87e301fe024400bc83b0002004c43489af01fe021407b857f03f6301c02080c908ca01e42b58499002e21943cc886281231cc42b5858c8103004c00089af008a137c398810d01ee16dc166406f8c860ec2022c8690002004c02289af083a1694071872f18aa03cc1d8864303da301c0bc806f04ad011620e89af059d005662a8464802721b4009800110d2011400a401b885a10ac0e3894c802b0dcc00a80c50206077423980fd086202ac30e401586e61b8c32f812b002a03f408686f301560d2c00d86eb0c3a13dc218819903a61f8c43288f706b220f200ac08106e61b8c00a886481030dcc0ef81db0dc602043f140458026000407b88fd008a0d9408181f2808b01140098091000102560e98149085d024607b8090808b00040228095002b31e442583c1002a20ea04ac1d910c9011607b801300020114048c1070b72157a022c0010026076407b809103be1f8c0ed851106e20112048c0c50206041a040c511008900ce07c803304b20cd43c4407383a606cc21740598cc608444c3838100ae0a2c0394041815603c407f401390da21a40008059191e188c0098081017201043eb809503d2024204ac86900020164009808104d2010440683250fae00746478623191a26fc25d85370a86155c04a881501d219bc30285c704c208dc2f2821d025a1d4437b84a90d8d02560ec81c9014a16fa048cc450e4a212c3798c79074a019c099814b03320b940aa8135073101064348c8f0c460104336862080830004134883b000202040208868810300044df87e280b30164436407d89ea000202cc05910d219b410d817112ed0166009886d0002017440987d70aaa01643ed8035188a205442581d900d3026412440598aaa082c622884a8083085400e862b0cbe2fa44c48a6705da04cc2a1884b0f5a262c50e877102be00e44eb40138002004c6478069064221a404f886d03a60bac64685bf010a076407b8c8f0c461714134866d16e22a5421a84d308aa1b3c365816908ca12640ef80790057032407f4013802601a4040886c80270104034886900b201f4015862b002500ae01587da80fb1f9408e883c80b31f8c08e884680270bf4336821b13ae261c06b82a700fa004c02c404190da0104034808190d205c4431821b0cda07a41768081080a14fc21e88110f560afc5a882d2808301a443688690002074c0b887e306ea14444d081270182212c58688630c0a19b400e81a716e214dc29f8551087a12f425f81830b7e219402085ca80d3024400081d303660bac64680670b7e171407b849500d2093a048c00101220252058c0ef10790256077883a81230244436800103a606cc033884b10d2197c04a81d9188a14dc54c85be812b00040e981b300ce212c03fc86500fe218a048c7e304ca0002033c09904b901062bf80408003055c00d88690002203c04a8091103a26bc03385670c7e00343ed850d0dba04740c8880d0762301c32180ff055605e2033c09510d2000403387db0a221b9c04fcc070c0902460488869012a19b4646821b0c8e1b9a048c0010212024443140958002203c084800d0fb6144404a88630dba22e440680d90246207204ac001101e00343ed851110d2007408480c3012220744d7811d101a1b9c19286230162212c3e680950356067404f85c7113a2bac3be84190d8e05f438288eb0aa61f6204fc5110c0a1b9a04ac00d0fb6047440689af0162084c42540918fae1902015c11d10190006429802b10a621a4315800100ba042404888b9060e211c4d7863f0ca229b40b286ac81230c1c10a83e9082a0f2c1e68a6701a21d843dd87cb0d2e12ca031c0b5013d0006429886300c6218c000805d10a621a462d850703b20c1c5b78233012203ec27786d30b7902461838b6f0466141c43680910362301c2b5855d02f2119202ec62710d1000643188690c4e1444429810910d2316c4328095023a085417c803d04c6000441d8663064a017411c8b710f7e24243ae409590a621a462d811d01230854436883b135e0c1c04a8263046605e400f855d010a0df4088810d012216fa0d8c9af03b207b42df81c5021900c60188078821304240abc02b10a5053625d8627025104260ab845b03fe042440e89af08de144408e85c50e621cb40a6847f0762190c0d880fe83ff055c084881d135e07fa084c853021221a20bcc0ab02f10426315821502120c1c133826314da0b5420d41ff88de05743984189813201220b8cc5b102105961e0818882af21a43138810820703141b280f5038e0e4c126890506b6284c19b81dd03b2040a099c099074a052c112825c82570dcc36e412783a631e40a4842c822708bc04c833318e6044c114859e80cb08bc0b2839d00ca246a077c1b306d205c2018c09909ce07fc0778399067604cc0938157001e1f3c01881a4819b053c0d98429092a04ac1cc8295055a0594063c0cd018e003a132c1b3029e0dd4219842d01da12520dbc12b036d01a617581bf093201a4582415b83a62a642ca85650b7e056c24e425d98f2043421780f709290646242847f08be136a058ca310a62)))) (q (q (ReplayFast.packedGroup 6 0x4401eca77109500ae015803b90d2197c4a38000806321a432f80010dea31aa015c8110002011c429837510c60f4c0018001008e214c434886d0262082c60a401b90a626844f04019863a10c2001c0450006000402388530032006c6468b131075006e43480030002011c429801900760bf4331886d10c620ec0188369023a1f8c58986e309ee08c4425807701bd000e00c803b10da000c01840198002011c429801b137e00ec4348c07003a006431582110cc621b441d8369162623b427b898710ca08c42c28af9125e212c02a830318960f74249868f08a6129a00dc03b10d2000460380190c56011c429886d10c620ec58984f700361f8c05f802a803700040238853162621a460382511176006c42583a904d9006e000804710a62c4c01d82fd10d2301c12883690c56198c38080590d6e0b7200cc019007621a4000862b008e214c331886d000629345b883ad086a212c06d8aed10c9006601d88690002301c315804710a6218c00d87e31342278400c886480630004023885303a611bc35b81cb075a1cc43858031076100ee0008047007a214a018c9b30061000e434866304220bf4153805105461efc02b862b00020c94131898716e208e411a89d715d2000c14887930f2a1e443b3875900e211741ef803b01d604f40cd804d0301016600e8327155a04bc1ed89b0802721a42e380010d220cb438086db00260e0c4e08743094604dc22881bb0b150116000890d10d100c62468084801b0da4006401b817e13fc434821b0002198c00d402b8436198c46681e1040e065c55482d7189d006e46685e7010605fc55486bd17cd006625080010b0a0bf4434821b04c608e417d80d480271c0409f4011886610ac0a983ea800700040c688688003004c000886902da000a006c3731019000e00c8003001a011400888690026006400180010d3e18ac32f81b50036212c04c805902b2054c2138079006200ac02e80b0802300640018011001b06cc006842d02b21254215400d836603b424a800c80230044408401b98f2006a022c04510d2189c009405d847a2e5c341836b0cdd011600180450fc60064001805d0572212a02ec05b002500c663c81b302b2054c018405998f206cc21782ef0d5a1a2c020404586ea0dcc3ed4021817613fc315808f016607f42384013802621b400c81190005004e43680190006011401088630032000c26f89af00b2017c00188690032137c4d78001002619441b1873102de149408683c118f2212c0dc883b042a0074341898b013a08d45b885e7130e10dc2e4810480b3000400c800309be26bc0098363076e0164398402180ba008202fc0c509a20774015836904b5016602c816e80bb137c4d78013076e013c39880598a4a05d2022c86d0032000c0d989af03ee004a020c09902950066000805d003226bc02e804110d2086c19480010cc60bf431580570f7e0a9c1518051008a212c193828705160a140578c350d86017c02c8139103e09140bd878b00c61d52022c003135e0ea4022814a80bf198c10d8c350d8602bc11c862b15d20bf45688325054e014402b87bf130e016409c83c107ae04340de857f0a7a148a02ec04110d20174313886c80bb010412f83290006000443489af0d6e004c398804518aa194452682090296044407f83b110960f0407681df04d601ec4d08171037200745b8805d0fca20f41978a5480bb10f43f181471075010e4be884a8083000c01ec32900430d2c408401186e6000a006c42b0866054c0ef400982921862001c853001a1f8c004800310d2301c008400990a6000c0008009001a1f8c1bb89bd002f1bac0e88862802726bc397400980260022008c37707a50026429800d10da1f8c43480090c4a000c00080111006218a008c65f16c10026434800102da1f8c43480010cbe000c004833f06de004400d400990d2000400b865f0012006e452884a80130c54434865f0006062443488030a1e0ddc2e3800917fa12b42258043014d005e32f8b6110c500461178099107631cc19980110042044c30d40039022214c00b885310d2000c000821105f218ac3318a63083601540cb82a70346124c16c86390079005e45a80008007214c00088b50026000a008cc730021004e4d7815d0459000e001800d10a5004609d839c80072044429800300ba21a400080110fde22d418388690c560dbc2878215062a09f41334011908e08543f7850f164a2dfc536862b060e22d41f48a6715121d841e081f908360c540b087cb0132066434b8197022a08bc024806b0022078a001c811000606644d2885280072044001885310c60004434801d042a189c094836f0c560c1c009884b04c629b44b18ab3078e08cc1e0877106c22aa406e83f90b02113a009c36f00be0ccc1ad823316dd000e0008863003621a4000886310a629b40a68017013221a400b801b060e000c0d78012803720743eb8b60802701241178627060e211c0098121001e00445bf8114802f212c20981f880270f040fc8201018e0192000c0010026010400b88690036137c60383d2803709040ef801a802f000400989af002e077407b8209012207ec02084f500fa0c24374407d86b6300c1b040178002004c040807d0fc626bc04884df002e0432048c001018a0f0402086e309ea092c3f140818082004c0008081003726bc00d80fe8103) (q (ReplayFast.packedGroup 6 0x9a4646883b0abe20444bf8a0710960f040178033009900be175804e8053003401787e310c613fc0148045007620c401f8810808b00bc02287e28053218c05f883b176600a400ac86d0d6e01cc398807500290116431807d0a3900be006869108ae017c1b4802f10ca1614022886d0462212c3808af8808b0034348801d181900be58f84ad0a062f0402280510a5e00bc02b405f801a115c02f883b001a1f8c0c9886480bf12b42818051190501760a2800c809b003437a8a9f009a2e245b48891042d014e1b08335033d002600680c50011008e006814f06ce06cc01140098132002200cc1c3003100fe0068691007d012e11d8afc807f025c17e86b0805300342a481a909fe1a4405b84c3021e1afc25180e5035a08140148970806703a415e402b8a9e242c42588bf013215fc0ee402982820652013c00d004e281c42583c10199009e4bf800c804710a418780330929003e0c782e507310036002800d004e01c4039805f00ca01bc03683690dce01e403e806309ee00fc035849b024a1194015807700962f742a484c9086a01742e181f5001e0cf40eb802900460eb41d4852b07320fac21184210135012e013805f00e6018c006803f08ca1adc63a8730804f009c02f8a090009009e0068005004e012c1a58078809700ac4368bb30fc500ae0068862803701cc00d844c803f01cc237876c802313c405485fe801b0014006807300be019403780110dce042c30b859b0a16014c0e6400d800a0034008c05f1411003602f8065001a007c008864302161412008c05f000a0d2c03283bd051a004406d805d08aa185a00fc05f00ca0184042834b00090036002807b003e00ac0258bd70019012e03d886d10961944452400d801a01941d28087001e012c232400d801a020c02e407b80be0194030807b010b042c30b4005800a214a023c0ab008d00065c88000800b0014000408384560002040c227000101f6110800080f70c140004079841e0002013c027000101de1a9800080eb307c0004073815a0002038c397000101be16d800080db12dc000406b8c260002032c4c50001018e12a800080c315f4000405f8a6a000202ec2c90001016e1a2800080b3094c0004057856a0002005c00b00010156290800080a723a4000404792b2000201fc5cf000100ee5bd800080570ecc00040218cea000200fc36d0001006e33d80008023110c000400d88920002003c6330001000e05e82188003003443180010022001c00189db10d9000e00086730006137c1f1805e80230004339801b0022000c0d9805d0036000c0088a4d077d006e01d886c8023218c006c869000e12ec0068011000218ac01585490186006c27f8b09087a28041bf861f159600fc010801e807f00741ed8a610bad008600084bb10d2001c00d84ff001a004401581a9042a15245e7884b0ab2008200dc001008e214c001801b003e022c3f140318126075200dc00709760004023801b10d2001c25d800d00220854315802b018600c44258a67000200741ed81b9025e2ab42a481fd035a23aa018c001008e214c001820b0fc5006e00d87e28057000c000804710a6007c14f81b300561cc400acc750029007e436800d8062001e00388630002011c42984f50002001c023801f10a6000c0068055005a14dc029402d83a600fc0d9804f08420fac03081bf00de06141c8802d0349013e0e9804f00e5015600f805b1095014e00086f5093e21a2027c1b3036e125200fc0030002011c429800d10da06cc23780550395004e189864c801b000443080030002011c429800d10da070438784870aba0edc00f400d90d2212c00686271096003443487e3042a0c9c009886d18b62dc42f38207086e1b0c2e48053009e000402388530006137c268883a809f21a421e843701760004380804710a6000c0cc8393059604141ee81a1097e04e40aa40138006000402388530ca221b426f87350cba157414f8464801b21a400685550cbe3112006c00110d2011c42980030fc602ec027886d00ae14dc500800d09b216bc16881eb00b2004c121821d087a087a02cc8690cc2194c029400d89be003426884b91019014e19380010e02000c1ec84d90b5e0b44029405780060004023805710a5013e0018001008e214c0e3839303b6125443684df00b215742b58063009e01b2031c001008e214c00184df05060b8c2d7800d048d0166000804710a6000c436805789be1cd402ac3b706c62492009c00107b2004a003c0010ce626fc003405383d60412003c86900ae189c0018269191a001c17581b303a607bc02c85c50b7e034c06586cb001e0094024823e800f1f8c02b8c5b0006014c1928055000e212a029c84709be159c031400790d2085453380010e02007400183d9128213642d7898b01c208d400381050cc210ec17681e500a611e2031c84700bf0efc02eca5d009d015600183a500aa21b202cc4d304e62c1202bc00100ae028402b800300b200ec40e405989be159c52e804f0e69015e00080470256214a02ac56701cd00be594802f169901464fc8045822e13b2008c011102100ae386804f02861192008c001008e214c1b983d3005621b4000804710a60dcc00184e30972061c1e0801102a2011431a803c808b0dcc00184b900ea138c0c380010236121c0e08089009d00461b9800309c60f0426f80010626) (ReplayFast.packedGroup 4 0x740378008803f01bc408401d802201bc00bc00d1062204402e883a80130da4004804280230074000826501de06cc00881d3002e019c42587e300fe20ea00ec011191a007200bc00d0002115c54c81d902e6088c27984b5062e18ba008c07d002221b2007c00d0002003a008c00d000203bc132806f0fc620ec4088011002700cc432400f98f2010400780688023000413287e301de0bfc005c00d0002115c2818b1f095a09dc0678011008e016a000c01306ea079c4df80170001001e4318c2f10c9000600a818b00260dd40f3807d10da276c0068001002603d401183c1006200f2000c07d10da004c000837513b6079a000c00100260dd4013883a8003004c408800d0366053c1ba89bf000e0c4c04084a5001609e402a82e7000100760e981b305d616fc2e28025030a059c06580d305ea0c3402c804880270034014801d0fc6004c0178863017e00b41b48a0900762c4c311881109ee2a6417e820d0316219443684a1003e08c442582030b0e130c17982630a82154c301832f011a22a2016c00d002620ec037802c805f00341348c8d1076157c016c831028a2042009c7e3005201f4436802f10c6218400680290fc600bc43181d3036603bc009883b102225fc503884b078200b404a8537092a0c5c01a815b10c900be006807d10da))) (q (ReplayFast.packedGroup 3 0x73a007c00d0002002c062836900de004400a8019001e2c4c0ee82090b3e118c28b861d05d210c408f8360802b002400889bf001e001c03e8879185e2202008c00d00162c4c007801f09ee28243118369000e00243f1886d10ca01f4118884b04f6080c01b80390c3e012c0f0400f8016001c007807310d9003e0068001162603141b4806f03ba08240bb84e900a5002e003801f001a058c436883b028a01f2003c00f137e002c0038008801f1f8c000800f162613dc0158008801f002c004806f002e003c4ee884a801f0e94007400b93421f8c000800900162c4c27b802a8017268400582ff0fc5002600a80110002) (q (ReplayFast.packedGroup 2 0xc006886c80130024005800709ea09a457987e310ca218c2aa8034801b01cc00d81dd08ca16d4010872c801701bc00384f50016204400687e3002620ea005c00d000e13d40008457153207640b984f30d9612d40fd80ed0201001e0048001000e002c1b480c50022005400786cd00e624c4509878902d6) (ReplayFast.packedGroup 0 0x5001200040058b13000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h36 h56 h58 h64 h90 h100 h122 h123 h124 h128 h154
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3973,(R u1 Z5 1),(R u1 Z5 1)⟩,Z864,Z1595,Z2607⟩,⟨⟨(R u7 Z340 7),Z4145,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1022,(R u101 Z1935 101),Z2799⟩,⟨(R Z540 u67 67),(R u56 Z1197 56),Z2250,(R u57 Z3118 57)⟩,⟨(R Z728 u143 143),(R (R Z1469 u30 30) u157 157),Z2383,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1637,(R Z2646 u123 123)⟩,⟨(R u65 Z415 65),(R (R Z1097 u30 30) u150 150),(R u57 Z2067 57),(R (R Z2855 u103 103) u120 120)⟩,⟨Z581,(R Z1234 u120 120),(R u37 Z2296 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z765,Z1498,(R Z2432 u103 103),Z3641⟩⟩,⟨⟨⟨Z179,Z4043,Z179,Z179⟩,Z935,(R (R Z1735 u33 33) u36 36),(R Z2722 u181 181)⟩,⟨Z458,Z1124,(R (R Z2138 u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R Z625 u5 5),Z1358,Z2336,(R (R Z3236 u64 64) u191 191)⟩,⟨Z788,Z1553,(R Z2485 u128 128),Z3754⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,Z980,(R u101 Z1892 101),(R u56 Z2765 56)⟩,⟨Z496,(R u71 Z1167 71),(R Z2193 u171 171),(R u57 Z3015 57)⟩,⟨Z694,(R Z1392 u123 123),Z2362,Z3328⟩,⟨Z807,Z1572,Z2541,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u26 Z869 26),Z1603,(R Z2615 u179 179)⟩,⟨⟨(R u71 Z362 71),Z4151,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1030,(R u101 Z1939 101),(R Z2805 u120 120)⟩,⟨Z546,(R u56 Z1201 56),(R u124 Z2259 124),(R u121 Z3132 121)⟩,⟨(R u71 Z740 71),Z1477,Z2392,Z3469⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4008,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1653,(R u56 Z2654 56)⟩,⟨(R u65 Z427 65),Z1103,(R u57 Z2080 57),(R u56 Z2869 56)⟩,⟨Z593,(R u57 (R u26 Z1244 26) 57),(R u101 Z2310 101),Z3193⟩,⟨Z771,Z1530,Z2450,Z3651⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4049,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,Z945,Z1758,(R u101 Z2738 101)⟩,⟨Z470,Z1128,(R (R Z2143 u58 58) u170 170),(R u121 Z2939 121)⟩,⟨Z635,(R (R Z1364 u28 28) u155 155),Z2342,(R (R Z3259 u123 123) u128 128)⟩,⟨Z795,Z1557,(R u57 Z2493 57),Z3823⟩⟩,⟨⟨⟨Z292,(R (R Z4108 u36 36) u100 100),Z292,Z292⟩,Z999,(R u37 Z1906 37),(R u56 Z2769 56)⟩,⟨Z503,(R u71 Z1174 71),Z2203,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z701,(R u124 Z1427 124),Z2368,Z3372⟩,⟨(R u1 Z817 1),Z1581,(R (R Z2565 u58 58) u178 178),Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3987 u36 36) u100 100),Z35,Z35⟩,Z877,Z1614,Z2621⟩,⟨⟨(R u71 Z366 71),Z4157,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),Z2011,(R u56 Z2811 56)⟩,⟨(R (R Z570 u28 28) u140 140),Z1213,(R u124 Z2268 124),(R u121 Z3142 121)⟩,⟨(R u71 Z748 71),Z1487,Z2411,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4012,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z916 u90 90),(R Z1657 u128 128),(R u124 Z2682 124)⟩,⟨(R u26 Z443 26),Z1109,(R u121 Z2100 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z597,(R u57 Z1254 57),(R u101 Z2317 101),(R (R Z3207 u122 122) u128 128)⟩,⟨Z775,Z1540,(R (R Z2460 u64 64) u176 176),Z3666⟩⟩,⟨⟨⟨Z264,Z4063,Z264,Z264⟩,Z954,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2753⟩,⟨Z481,(R u7 Z1141 7),Z2154,(R u121 Z2943 121)⟩,⟨Z652,Z1375,Z2346,Z3317⟩,⟨Z799,Z1562,(R Z2511 u33 33),Z3857⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4132,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1011,(R u37 Z1912 37),Z2773⟩,⟨(R Z515 u3 3),Z1184,(R Z2220 u123 123),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u7 Z710 7),Z1437,Z2372,Z3384⟩,⟨(R u65 Z840 65),Z1585,Z2570,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3993,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z881 26),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2641 u123 123)⟩,⟨(R u71 Z370 71),Z1058,Z2052,Z2843⟩,⟨Z575,Z1225,(R u37 Z2285 37),(R u121 Z3150 121)⟩,⟨Z758,Z1494,Z2420,Z3613⟩⟩,⟨⟨⟨Z158,Z4035,Z158,Z158⟩,Z922,Z1730,(R u37 Z2703 37)⟩,⟨(R u26 Z452 26),Z1120,(R Z2112 u97 97),(R u57 Z2921 57)⟩,⟨Z605,(R u121 Z1279 121),Z2330,(R (R Z3232 u64 64) u191 191)⟩,⟨Z780,(R Z1547 u90 90),Z2468,Z3691⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4072,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z966 u67 67),(R u37 Z1876 37),Z2758⟩,⟨(R Z490 u90 90),(R u7 Z1149 7),(R Z2168 u122 122),(R u57 Z3011 57)⟩,⟨Z679,Z1388,Z2353,Z3322⟩,⟨Z803,Z1566,(R u121 Z2525 121),Z3939⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4138,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1018,(R Z1931 u166 166),Z2788⟩,⟨Z525,Z1193,Z2224,(R u57 Z3111 57)⟩,⟨(R u7 Z720 7),(R Z1441 u90 90),Z2376,Z3390⟩,⟨(R u65 Z849 65),Z1590,(R Z2589 u122 122),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3974,(R u1 Z6 1),(R u1 Z6 1)⟩,Z865,Z1597,Z2610⟩,⟨⟨(R u7 Z341 7),Z4146,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1023,(R u101 Z1936 101),(R Z2801 u120 120)⟩,⟨(R Z541 u67 67),(R u56 Z1198 56),(R u124 Z2252 124),(R u57 Z3123 57)⟩,⟨(R u71 Z733 71),(R (R Z1470 u30 30) u157 157),Z2385,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,Z1638,Z2647⟩,⟨(R u65 Z418 65),(R (R Z1098 u30 30) u150 150),(R u57 Z2070 57),(R (R Z2856 u103 103) u120 120)⟩,⟨Z584,Z1235,(R Z2299 u173 173),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z768,Z1499,(R Z2434 u103 103),Z3644⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,(R Z940 u3 3),Z1755,(R u101 Z2729 101)⟩,⟨(R u26 Z459 26),Z1125,(R (R Z2140 u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z628,Z1359,Z2339,(R Z3237 u191 191)⟩,⟨Z790,Z1554,(R Z2486 u128 128),Z3756⟩⟩,⟨⟨⟨Z288,(R (R Z4105 u36 36) u100 100),Z288,Z288⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1901 101),(R u56 Z2766 56)⟩,⟨Z497,(R u71 Z1169 71),(R Z2194 u171 171),(R Z3024 u60 60)⟩,⟨Z698,(R Z1393 u123 123),Z2365,Z3351⟩,⟨Z809,Z1577,Z2560,(R (R Z3948 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z873 26),Z1604,(R Z2616 u179 179)⟩,⟨⟨(R u71 Z363 71),Z4152,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u101 Z1940 101),Z2806⟩,⟨Z551,(R u56 Z1202 56),(R u124 Z2261 124),(R u121 Z3136 121)⟩,⟨(R u71 Z742 71),Z1479,(R Z2404 u39 39),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4009,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,(R Z1654 u128 128),(R u56 Z2660 56)⟩,⟨(R u65 Z431 65),Z1104,(R u57 Z2083 57),(R u56 Z2875 56)⟩,⟨Z594,(R u57 (R u26 Z1245 26) 57),(R u101 Z2311 101),Z3204⟩,⟨Z772,Z1534,Z2453,Z3661⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),(R (R Z4053 u36 36) u100 100),(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,Z947,(R (R Z1759 u97 97) u100 100),(R u101 Z2742 101)⟩,⟨Z473,Z1129,Z2145,(R u121 Z2940 121)⟩,⟨Z644,(R (R Z1365 u28 28) u155 155),Z2343,(R (R Z3260 u123 123) u128 128)⟩,⟨Z796,Z1558,(R u57 Z2497 57),Z3825⟩⟩,⟨⟨⟨Z293,(R (R Z4109 u36 36) u100 100),Z293,Z293⟩,Z1003,(R u37 Z1908 37),Z2770⟩,⟨Z505,(R u71 Z1175 71),Z2205,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z702,Z1428,Z2369,Z3373⟩,⟨(R u1 Z823 1),Z1582,(R (R Z2566 u58 58) u178 178),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3990,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z878 26),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2624⟩,⟨⟨(R u71 Z367 71),Z4160,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1051,(R u56 Z2025 56),(R u56 Z2813 56)⟩,⟨(R (R Z571 u28 28) u140 140),Z1219,(R Z2271 u100 100),(R u121 Z3143 121)⟩,⟨(R u71 Z749 71),Z1489,Z2414,Z3521⟩⟩,⟨⟨⟨Z87,Z4015,Z87,Z87⟩,Z917,(R Z1658 u128 128),(R u124 Z2688 124)⟩,⟨Z444,Z1110,(R u121 Z2102 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z598,(R u121 Z1274 121),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨Z776,Z1541,(R (R Z2461 u64 64) u176 176),Z3668⟩⟩,⟨⟨⟨Z265,(R (R Z4067 u36 36) u100 100),Z265,Z265⟩,Z958,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u56 Z2754 56)⟩,⟨Z484,(R u7 Z1143 7),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1378,Z2347,Z3318⟩,⟨Z800,Z1563,(R u121 Z2516 121),Z3866⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4133,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1012,(R u37 Z1913 37),Z2778⟩,⟨(R Z519 u3 3),Z1187,(R Z2221 u123 123),Z3105⟩,⟨(R u7 Z713 7),(R u124 Z1438 124),Z2373,Z3385⟩,⟨(R u65 Z843 65),Z1586,Z2579,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3994,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z882 26),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2642 u123 123)⟩,⟨Z386,(R Z1072 u69 69),(R (R (R Z2058 u100 100) u103 103) u120 120),Z2847⟩,⟨Z576,(R Z1230 u120 120),(R u37 Z2290 37),Z3158⟩,⟨Z759,Z1495,Z2424,Z3632⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4038 u36 36) u100 100),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z924,Z1731,(R u37 Z2710 37)⟩,⟨Z453,Z1121,Z2117,(R u57 Z2922 57)⟩,⟨Z609,(R u121 Z1280 121),Z2332,(R (R Z3233 u64 64) u191 191)⟩,⟨Z782,(R Z1549 u90 90),(R Z2482 u128 128),Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4073,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z968 u67 67),(R u37 Z1885 37),Z2760⟩,⟨(R Z492 u90 90),(R u71 Z1161 71),(R Z2169 u122 122),(R u57 Z3012 57)⟩,⟨Z680,(R Z1389 u123 123),Z2356,Z3324⟩,⟨Z804,Z1568,(R u121 Z2529 121),Z3940⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,Z1019,(R u101 Z1932 101),Z2796⟩,⟨Z529,Z1194,Z2227,(R u57 Z3112 57)⟩,⟨(R u7 Z722 7),Z1447,Z2377,Z3424⟩,⟨(R u65 Z851 65),Z1591,(R Z2591 u122 122),(R (R Z3968 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3975,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u26 Z866 26),Z1598,Z2612⟩,⟨⟨(R u7 Z343 7),Z4147,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1025,(R u101 Z1937 101),(R Z2802 u120 120)⟩,⟨(R Z544 u67 67),Z1199,(R u124 Z2255 124),(R u57 Z3124 57)⟩,⟨(R u71 Z736 71),(R (R Z1472 u30 30) u157 157),Z2388,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,Z1644,(R u56 Z2648 56)⟩,⟨(R u65 Z422 65),(R (R Z1100 u30 30) u150 150),(R u57 Z2074 57),(R u56 Z2860 56)⟩,⟨Z586,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z769,Z1528,Z2435,Z3645⟩⟩,⟨⟨⟨Z184,Z4045,Z184,Z184⟩,(R Z943 u3 3),Z1756,(R u101 Z2732 101)⟩,⟨(R u26 Z460 26),Z1126,(R (R Z2141 u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z629,Z1360,Z2340,Z3252⟩,⟨Z791,Z1555,(R Z2487 u128 128),Z3767⟩⟩,⟨⟨⟨Z290,(R (R Z4106 u36 36) u100 100),Z290,Z290⟩,(R (R Z994 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2767 56)⟩,⟨Z499,(R u71 Z1171 71),Z2198,(R u124 Z3098 124)⟩,⟨Z699,Z1425,Z2366,Z3352⟩,⟨Z810,Z1579,(R (R Z2562 u58 58) u178 178),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3982,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z875 26),Z1605,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z364 71),Z4153,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1041,(R u101 Z1941 101),(R u56 Z2807 56)⟩,⟨Z564,Z1209,Z2262,(R u121 Z3137 121)⟩,⟨(R u71 Z745 71),Z1484,(R Z2408 u39 39),Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4010,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z911 u90 90),(R Z1655 u128 128),(R u124 Z2675 124)⟩,⟨Z436,Z1105,(R u121 Z2093 121),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z595,(R u57 Z1248 57),(R u101 Z2313 101),(R (R Z3205 u122 122) u128 128)⟩,⟨Z773,Z1535,(R (R Z2456 u64 64) u176 176),Z3663⟩⟩,⟨⟨⟨Z247,Z4058,Z247,Z247⟩,Z948,(R (R Z1760 u97 97) u100 100),(R u101 Z2745 101)⟩,⟨Z477,(R u7 Z1135 7),Z2148,(R u121 Z2941 121)⟩,⟨(R Z647 u69 69),Z1372,Z2344,(R (R Z3262 u123 123) u128 128)⟩,⟨Z797,Z1559,(R u57 Z2499 57),Z3853⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z4112 u36 36) u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1004,(R u37 Z1910 37),Z2771⟩,⟨Z509,Z1177,(R Z2217 u123 123),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z703,(R u124 Z1429 124),Z2370,Z3380⟩,⟨(R u1 Z830 1),Z1583,(R (R Z2567 u58 58) u178 178),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3991,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z879 26),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2627⟩,⟨⟨(R u71 Z368 71),Z4161,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1054,(R u56 Z2031 56),(R u56 Z2815 56)⟩,⟨(R (R Z572 u28 28) u140 140),Z1220,Z2276,(R u121 Z3144 121)⟩,⟨(R u71 Z751 71),Z1490,Z2415,Z3524⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,Z919,Z1712,(R (R Z2696 u100 100) u120 120)⟩,⟨(R u26 Z446 26),Z1115,(R u121 Z2106 121),(R u57 Z2919 57)⟩,⟨Z599,(R u121 Z1276 121),Z2325,(R (R Z3210 u122 122) u128 128)⟩,⟨Z777,Z1542,Z2462,Z3670⟩⟩,⟨⟨⟨Z266,Z4070,Z266,Z266⟩,Z961,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u56 Z2755 56)⟩,⟨(R Z487 u90 90),(R u7 Z1146 7),(R Z2166 u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R (R Z675 u30 30) u142 142),Z1379,Z2348,Z3319⟩,⟨Z801,Z1564,(R u121 Z2519 121),Z3868⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4134,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1014,(R u37 Z1914 37),Z2784⟩,⟨Z522,(R u56 Z1189 56),(R Z2222 u123 123),(R u57 Z3106 57)⟩,⟨(R u7 Z716 7),(R u124 Z1439 124),Z2374,Z3386⟩,⟨(R u65 Z845 65),Z1588,Z2580,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3997,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z884 26),Z1633,(R Z2644 u123 123)⟩,⟨(R u1 Z398 1),(R Z1075 u69 69),(R (R (R Z2060 u100 100) u103 103) u120 120),Z2850⟩,⟨Z577,(R Z1231 u120 120),(R u37 Z2291 37),Z3166⟩,⟨Z761,Z1496,Z2427,Z3635⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4041,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z926,Z1732,(R u37 Z2716 37)⟩,⟨(R u26 Z454 26),Z1122,Z2122,(R u57 Z2923 57)⟩,⟨Z612,(R Z1282 u90 90),Z2333,(R (R Z3234 u64 64) u191 191)⟩,⟨Z785,(R Z1551 u90 90),Z2483,Z3746⟩⟩,⟨⟨⟨Z284,Z4074,Z284,Z284⟩,(R Z969 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2762⟩,⟨Z493,(R u71 Z1163 71),Z2170,(R u57 Z3013 57)⟩,⟨Z682,(R Z1390 u123 123),Z2358,Z3325⟩,⟨Z805,Z1569,(R u121 Z2532 121),Z3941⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4141,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1020,(R u101 Z1933 101),Z2797⟩,⟨Z535,(R u56 Z1195 56),Z2230,(R u57 Z3116 57)⟩,⟨(R u7 Z723 7),Z1461,Z2379,Z3425⟩,⟨(R u65 Z853 65),Z1592,(R Z2592 u122 122),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3978,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z868,Z1600,Z2613⟩,⟨⟨(R u71 Z361 71),Z4148,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,(R u101 Z1938 101),(R Z2803 u120 120)⟩,⟨(R Z545 u67 67),(R u56 Z1200 56),Z2256,Z3129⟩,⟨(R u71 Z739 71),Z1474,Z2389,Z3449⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4005 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,Z1649,Z2651⟩,⟨(R u65 Z424 65),(R (R Z1102 u30 30) u150 150),(R u57 Z2076 57),(R u56 Z2863 56)⟩,⟨Z591,(R u57 (R u26 Z1242 26) 57),(R u101 Z2307 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z770,Z1529,Z2439,Z3647⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4048,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z944,Z1757,(R u101 Z2736 101)⟩,⟨Z467,Z1127,(R (R Z2142 u58 58) u170 170),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z631,(R (R Z1363 u28 28) u155 155),Z2341,(R (R Z3258 u123 123) u128 128)⟩,⟨Z794,Z1556,(R u57 Z2490 57),Z3811⟩⟩,⟨⟨⟨Z291,(R (R Z4107 u36 36) u100 100),Z291,Z291⟩,(R (R Z996 u28 28) u148 148),Z1905,(R u56 Z2768 56)⟩,⟨Z500,(R u71 Z1172 71),Z2201,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z700,Z1426,Z2367,Z3353⟩,⟨Z811,Z1580,(R (R Z2563 u58 58) u178 178),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3984,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z876,Z1606,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z365 71),Z4156,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),Z1957,(R u56 Z2808 56)⟩,⟨(R (R Z569 u28 28) u140 140),Z1210,(R u124 Z2265 124),(R u121 Z3138 121)⟩,⟨(R u71 Z746 71),Z1485,Z2409,Z3505⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4011,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z912 u90 90),(R Z1656 u128 128),Z2677⟩,⟨Z440,Z1107,(R u121 Z2096 121),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z596,(R u57 Z1253 57),(R u101 Z2316 101),(R (R Z3206 u122 122) u128 128)⟩,⟨Z774,Z1536,(R (R Z2458 u64 64) u176 176),Z3665⟩⟩,⟨⟨⟨Z261,Z4059,Z261,Z261⟩,Z952,(R (R Z1761 u97 97) u100 100),Z2748⟩,⟨Z479,(R u7 Z1137 7),Z2152,(R u121 Z2942 121)⟩,⟨(R Z651 u69 69),Z1373,Z2345,(R Z3263 u123 123)⟩,⟨Z798,Z1560,(R u57 Z2503 57),Z3854⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4113 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1005,(R u37 Z1911 37),Z2772⟩,⟨Z512,Z1182,(R Z2219 u123 123),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z704,(R u124 Z1430 124),Z2371,Z3382⟩,⟨(R Z833 u145 145),Z1584,Z2568,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3992,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2633⟩,⟨⟨(R u71 Z369 71),Z4167,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1056,(R (R Z2033 u36 36) u39 39),(R Z2832 u39 39)⟩,⟨Z573,Z1222,(R u37 Z2278 37),(R u121 Z3149 121)⟩,⟨Z754,Z1493,Z2418,Z3610⟩⟩,⟨⟨⟨Z155,Z4034,Z155,Z155⟩,Z921,Z1729,Z2700⟩,⟨(R u26 Z450 26),Z1117,(R u121 Z2109 121),(R u57 Z2920 57)⟩,⟨Z602,(R u121 Z1277 121),Z2329,Z3211⟩,⟨Z778,Z1546,Z2465,Z3689⟩⟩,⟨⟨⟨Z267,Z4071,Z267,Z267⟩,(R Z964 u67 67),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u56 Z2757 56)⟩,⟨(R Z489 u90 90),(R u7 Z1148 7),(R Z2167 u122 122),(R u57 Z3010 57)⟩,⟨(R (R Z678 u30 30) u142 142),Z1384,Z2349,Z3321⟩,⟨Z802,Z1565,(R u121 Z2523 121),Z3870⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4135,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1017,(R u37 Z1915 37),Z2786⟩,⟨Z523,(R u56 Z1191 56),Z2223,(R u57 Z3110 57)⟩,⟨(R u7 Z719 7),(R u124 Z1440 124),Z2375,Z3388⟩,⟨(R u65 Z847 65),Z1589,(R Z2588 u122 122),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3998,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,Z1634,(R Z2645 u123 123)⟩,⟨(R Z410 u137 137),Z1076,(R (R (R Z2062 u100 100) u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,⟨Z579,(R Z1233 u120 120),(R u37 Z2294 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z764,Z1497,(R Z2430 u103 103),Z3639⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,Z932,(R (R Z1734 u33 33) u36 36),(R u37 Z2719 37)⟩,⟨(R u26 Z456 26),Z1123,Z2128,(R u57 Z2924 57)⟩,⟨(R Z621 u5 5),Z1341,Z2335,(R (R Z3235 u64 64) u191 191)⟩,⟨Z787,(R Z1552 u90 90),(R Z2484 u128 128),Z3752⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,Z970,(R u101 Z1891 101),(R u56 Z2764 56)⟩,⟨Z494,(R u71 Z1165 71),(R Z2191 u171 171),(R u57 Z3014 57)⟩,⟨Z685,(R Z1391 u123 123),Z2361,Z3327⟩,⟨Z806,Z1571,(R Z2537 u97 97),Z3943⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4142,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1021,(R u101 Z1934 101),Z2798⟩,⟨Z538,Z1196,Z2236,(R u57 Z3117 57)⟩,⟨(R u7 Z725 7),(R (R Z1468 u30 30) u157 157),Z2382,Z3427⟩,⟨Z859,Z1594,Z2594,Z3972⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
