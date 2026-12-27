import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (lf 155653) (lf 1126002723126591642) (lf 66528037642281) (lf 139652339056726)) (node (lf 117108525670547) (lf 15906480269) (lf 1144046262788374702) (lf 117108525670547)) (node (lf 18143888220177) (lf 1117015867454554264) (lf 68726792364093) (lf 18143888220177)) (node (lf 59927477723173) (lf 140202699612375) (lf 3178789) (lf 59927477723173))) (node (node (lf 2751537157) (lf 5704884293) (lf 62129722712165) (lf 2751537157)) (node (lf 117658348617879) (lf 14430150867) (lf 1007699) (lf 117658348617879)) (node (lf 11476983971) (lf 68725718605909) (lf 69827176546398) (lf 11476983971)) (node (lf 1450033) (lf 9445746396616225063072) (lf 3162443) (lf 1450033))) (node (node (lf 11678236816) (lf 15436792007) (lf 132507057873125) (lf 11678236816)) (node (lf 102814874558611) (lf 121510330785941) (lf 17114783975) (lf 102814874558611)) (node (lf 6912548903) (lf 139103322218715) (lf 141304224686305) (lf 6912548903)) (node (lf 132503030800529) (lf 15839568068) (lf 3309935) (lf 132503030800529))) (node (node (lf 10134659219) (lf 1925339) (lf 9298240007368015970476) (lf 10134659219)) (node (lf 121506572181645) (lf 9076798002144061571270) (lf 8389615675) (lf 121506572181645)) (node (lf 101166412513416) (lf 9298154428528259072156) (lf 3195149) (lf 101166412513416)) (node (lf 12349489300) (lf 66527500755045) (lf 138550008840236) (lf 12349489300)))) (node (node (node (lf 1327250) (lf 68723570745373) (lf 7449976939) (lf 138554572243056)) (node (lf 14295474325) (lf 7584096337) (lf 62129722499121) (lf 14295474325)) (node (lf 10625473221738958618640) (lf 6107586587) (lf 563017030879117372) (lf 10625473221738958618640)) (node (lf 96768634470540) (lf 53332690051105) (lf 3178801) (lf 96768634470540))) (node (node (lf 2751668233) (lf 6778560517) (lf 59930565189677) (lf 2751668233)) (node (lf 17593863946260) (lf 14430134419) (lf 679987) (lf 17593863946260)) (node (lf 55528088969251) (lf 68725987057749) (lf 1153061709118619870) (lf 55528088969251)) (node (lf 26941055115281) (lf 7181492323) (lf 3342667) (lf 26941055115281))) (node (node (lf 5435957257) (lf 7047094341) (lf 130307900350637) (lf 5435957257)) (node (lf 1286173) (lf 990910679573217476) (lf 2039929) (lf 1286173)) (node (lf 127004935774371) (lf 139103053766813) (lf 1157564758855909600) (lf 127004935774371)) (node (lf 417827) (lf 61029808365639) (lf 3219847) (lf 417827))) (node (node (lf 1220629) (lf 7315529805) (lf 69826572574827) (lf 1220629)) (node (lf 990879889489035404) (lf 9076798002144061472918) (lf 8255135803) (lf 990879889489035404)) (node (lf 96218878664867) (lf 53332690034719) (lf 3260687) (lf 96218878664867)) (node (lf 3422871575) (lf 7584161895) (lf 1736788) (lf 3422871575)))) (node (node (node (lf 2483134469) (lf 1423205656064000028) (lf 8255299691) (lf 2483134469)) (node (lf 47830433718291) (lf 123159329734800) (lf 508967238012370992) (lf 47830433718291)) (node (lf 123705863938193) (lf 14832853147) (lf 1153060609606910172) (lf 123705863938193)) (node (lf 401455) (lf 53332622835744) (lf 3277117) (lf 401455))) (node (node (lf 42334217805837) (lf 125908377247941) (lf 62129722662957) (lf 42334217805837)) (node (lf 88520954929301) (lf 46734814781461) (lf 2023603) (lf 88520954929301)) (node (lf 55528088969221) (lf 68725987057693) (lf 141304359002361) (lf 55528088969221)) (node (lf 11215841098488869093392) (lf 59930162520101) (lf 3211615) (lf 11215841098488869093392))) (node (node (lf 10805715085) (lf 57179302821896) (lf 132507057823917) (lf 10805715085)) (node (lf 51131384602653) (lf 990910679573102740) (lf 140754200477912) (lf 51131384602653)) (node (lf 1384489) (lf 139103322218701) (lf 3227907) (lf 1384489)) (node (lf 1532083) (lf 468430992672604198) (lf 139648178307096) (lf 1532083))) (node (node (lf 15944596496389) (lf 14027432133) (lf 13503521126143666995246) (lf 15944596496389)) (node (lf 778271) (lf 119311441764505) (lf 16980598971) (lf 778271)) (node (lf 129205167038635) (lf 12913153249393756520478) (lf 3211543) (lf 129205167038635)) (node (lf 16711622825) (lf 7047274537) (lf 1884262) (lf 16711622825)))) (node (node (node (lf 2508919334607006007301) (lf 1040431) (lf 16846266603) (lf 2508919334607006007301)) (node (lf 5838659603) (lf 6107603027) (lf 1085498367919390896) (lf 5838659603)) (node (lf 2617548835) (lf 9224371956933029675162) (lf 140754468831452) (lf 2617548835)) (node (lf 909359) (lf 9445746397716005191888) (lf 3195205) (lf 909359))) (node (node (lf 148437157003280) (lf 6912925767) (lf 68726792429645) (lf 148437157003280)) (node (lf 10404368998033204142098) (lf 414377900465750036) (lf 137455463973042) (lf 10404368998033204142098)) (node (lf 10773348923200854310916) (lf 68725718491165) (lf 141304358969569) (lf 10773348923200854310916)) (node (lf 132503030849705) (lf 468429893160960036) (lf 3342687) (lf 132503030849705))) (node (node (lf 14027071633) (lf 876635) (lf 139104127590605) (lf 14027071633)) (node (lf 3394471141484863324172) (lf 51682885648454) (lf 2056315) (lf 3394471141484863324172)) (node (lf 468396903785332744) (lf 121510330736797) (lf 3293443) (lf 468396903785332744)) (node (lf 12550824083) (lf 130857387475110) (lf 102266124582956) (lf 12550824083))) (node (node (lf 10182981044251920580612) (lf 15906480325) (lf 140203907735787) (lf 10182981044251920580612)) (node (lf 14966579351) (lf 123709622493337) (lf 16846250171) (lf 14966579351)) (node (lf 33538393350181) (lf 140202833862875) (lf 3195163) (lf 33538393350181)) (node (lf 102816283967642) (lf 8121032805) (lf 2080894) (lf 102816283967642))))) (node (node (node (node (lf 286739) (lf 33539064438813) (lf 7584161833) (lf 131956697071716)) (node (lf 14295408787) (lf 6510223437) (lf 1144045712696983726) (lf 14295408787)) (node (lf 53328528777241) (lf 1794139) (lf 68727664902236) (lf 53328528777241)) (node (lf 3984766960640735870988) (lf 140202699579551) (lf 3309861) (lf 3984766960640735870988))) (node (node (lf 22541666230281) (lf 6778626117) (lf 68727060930667) (lf 22541666230281)) (node (lf 1253401) (lf 14698586323) (lf 1007667) (lf 1253401)) (node (lf 12013854883) (lf 51133398294557) (lf 141304358985967) (lf 12013854883)) (node (lf 26941189365801) (lf 6913040483) (lf 3195211) (lf 26941189365801))) (node (node (lf 1140957193) (lf 5436399685) (lf 139104396091627) (lf 1140957193)) (node (lf 120407060603027) (lf 117112149942421) (lf 17114783959) (lf 120407060603027)) (node (lf 6912532515) (lf 123709890977949) (lf 141303956250849) (lf 6912532515)) (node (lf 1080961229026295952) (lf 1876164) (lf 3342703) (lf 1080961229026295952))) (node (node (lf 14161191059) (lf 15705260236) (lf 9298226494919463764140) (lf 14161191059)) (node (lf 990879889489084564) (lf 8191327264458147414166) (lf 8523833451) (lf 990879889489084564)) (node (lf 1400875) (lf 1826911) (lf 3162383) (lf 1400875)) (node (lf 1458324) (lf 7047274597) (lf 1523770) (lf 1458324)))) (node (node (node (lf 1409359877) (lf 1423171021246398492) (lf 7315742819) (lf 1409359877)) (node (lf 954848893111279762) (lf 6510223377) (lf 508967238281003088) (lf 954848893111279762)) (node (lf 10625756950164884652048) (lf 4501428942933745877018) (lf 68726725247036) (lf 10625756950164884652048)) (node (lf 129754184655018) (lf 53332555735073) (lf 3309873) (lf 129754184655018))) (node (node (lf 9740061028098951421956) (lf 55531042086981) (lf 68726792478765) (lf 9740061028098951421956)) (node (lf 13745371906056) (lf 14698569875) (lf 67076786634802) (lf 13745371906056)) (node (lf 55528357404707) (lf 53332555767837) (lf 1153061709118554334) (lf 55528357404707)) (node (lf 62125695672361) (lf 6913024035) (lf 3195229) (lf 62125695672361))) (node (node (lf 3288604689) (lf 5436383241) (lf 139104127639725) (lf 3288604689)) (node (lf 18143888236565) (lf 990910679573217428) (lf 141303956299961) (lf 18143888236565)) (node (lf 127005338427555) (lf 123709890928845) (lf 3162371) (lf 127005338427555)) (node (lf 417811) (lf 61029808136231) (lf 102264782405656) (lf 417811))) (node (node (lf 15944596496403) (lf 6241755205) (lf 69826572574823) (lf 15944596496403)) (node (lf 270367) (lf 9076798001593970114710) (lf 17114833147) (lf 270367)) (node (lf 102816082665643) (lf 69825498701911) (lf 3293455) (lf 102816082665643)) (node (lf 319511) (lf 62129454243881) (lf 1753174) (lf 319511)))) (node (node (node (lf 2483200005) (lf 483375) (lf 7449960491) (lf 2483200005)) (node (lf 2080579607) (lf 131955422757008) (lf 508966138500743216) (lf 2080579607)) (node (lf 725166411895472272) (lf 14967070875) (lf 140754468946156) (lf 725166411895472272)) (node (lf 7449485359) (lf 53332488618016) (lf 3326269) (lf 7449485359))) (node (node (lf 9887797121270329483268) (lf 14228750533) (lf 68727060930637) (lf 9887797121270329483268)) (node (lf 17044376608787) (lf 50583239802948) (lf 2056403) (lf 17044376608787)) (node (lf 55528357404677) (lf 68725718556749) (lf 141304359002353) (lf 55528357404677)) (node (lf 11216124826914795126800) (lf 59930162274341) (lf 3244383) (lf 11216124826914795126800))) (node (node (lf 14026940557) (lf 57179973926920) (lf 139104396091597) (lf 14026940557)) (node (lf 51131384569877) (lf 1761367) (lf 140754200477880) (lf 51131384569877)) (node (lf 26940786663461) (lf 123709890863261) (lf 3252619) (lf 26940786663461)) (node (lf 1466531) (lf 495453140528185382) (lf 1277980) (lf 1466531))) (node (node (lf 46731190542357) (lf 15906513101) (lf 13503584177088541573166) (lf 46731190542357)) (node (lf 10805829783) (lf 136904298930391) (lf 17114816747) (lf 10805829783)) (node (lf 129205167022243) (lf 12913288357932669026334) (lf 3227927) (lf 129205167022243)) (node (lf 16711622809) (lf 66528037642341) (lf 1966192) (lf 16711622809)))) (node (node (node (lf 1122313) (lf 1040415) (lf 16040943787) (lf 1122313)) (node (lf 10256777031044749778962) (lf 5704933395) (lf 1153054011731607728) (lf 10256777031044749778962)) (node (lf 2885984291) (lf 1810525) (lf 2089087) (lf 2885984291)) (node (lf 11879702695) (lf 8302034753247350751392) (lf 3211591) (lf 11879702695))) (node (node (lf 1302673) (lf 179227241136199) (lf 68726792429613) (lf 1302673)) (node (lf 10404369013426501156891) (lf 50583239688212) (lf 17114800375) (lf 10404369013426501156891)) (node (lf 1368103) (lf 105181121531399715726917660) (lf 141304358904033) (lf 1368103)) (node (lf 97318390276241) (lf 486445941139210276) (lf 3211631) (lf 97318390276241))) (node (node (lf 1204243) (lf 181426532859980) (lf 139104127590573) (lf 1204243)) (node (lf 88521223397525) (lf 51682885648406) (lf 8523849851) (lf 88521223397525)) (node (lf 468400752277372936) (lf 139103053717661) (lf 3326211) (lf 468400752277372936)) (node (lf 12416606357) (lf 135255433986214) (lf 1409068) (lf 12416606357))) (node (node (lf 10268876947) (lf 13758931085) (lf 140203907735783) (lf 10268876947)) (node (lf 18144022470681) (lf 136903762026649) (lf 16846119099) (lf 18144022470681)) (node (lf 26941055082509) (lf 140202833862871) (lf 3277083) (lf 26941055082509)) (node (lf 137451504287914) (lf 66527500738601) (lf 125358553464916) (lf 137451504287914))))) (node (node (node (node (lf 141839281831940) (lf 68723570860077) (lf 8121032745) (lf 138553766936676)) (node (lf 10537345173) (lf 7583965261) (lf 1974385) (lf 10537345173)) (node (lf 53328528777233) (lf 6376104027) (lf 68727664902204) (lf 53328528777233)) (node (lf 130303739125901) (lf 1144037465621479582) (lf 3326245) (lf 130303739125901))) (node (node (lf 1677860873) (lf 6778691653) (lf 62129722712109) (lf 1677860873)) (node (lf 18143619768341) (lf 14295916691) (lf 811091) (lf 18143619768341)) (node (lf 97867944738979) (lf 68725718605853) (lf 9445881521099734106334) (lf 97867944738979)) (node (lf 62125695688749) (lf 7181475939) (lf 3244363) (lf 62125695688749))) (node (node (lf 2214731785) (lf 4765294601) (lf 132507057873069) (lf 2214731785)) (node (lf 120409073885339) (lf 119311307415701) (lf 16577781975) (lf 120409073885339)) (node (lf 6912598055) (lf 139103053766869) (lf 1157564759124410592) (lf 6912598055)) (node (lf 1466419) (lf 15839568068) (lf 3252619) (lf 1466419))) (node (node (lf 10403111059) (lf 5436448837) (lf 1957999) (lf 10403111059)) (node (lf 990879889489084556) (lf 9076798002144061571222) (lf 8523833435) (lf 990879889489084556)) (node (lf 32438613270563) (lf 53332690034775) (lf 3211535) (lf 32438613270563)) (node (lf 1507476) (lf 57731273498665) (lf 125356808634426) (lf 1507476)))) (node (node (node (lf 2483101701) (lf 1423205656064114732) (lf 7315742763) (lf 2483101701)) (node (lf 1237015) (lf 62128917192721) (lf 508967238281003056) (lf 1237015)) (node (lf 123705863954589) (lf 14967087323) (lf 141304224768221) (lf 123705863954589)) (node (lf 129753983303820) (lf 53332622934096) (lf 3178813) (lf 129753983303820))) (node (node (lf 10201727113) (lf 55531042021381) (lf 68727060930661) (lf 10201727113)) (node (lf 17593863946248) (lf 981902380739747986) (lf 2056439) (lf 17593863946248)) (node (lf 24741763391493) (lf 68725987057741) (lf 1153061708850118878) (lf 24741763391493)) (node (lf 62125695672337) (lf 1876069) (lf 3277149) (lf 62125695672337))) (node (node (lf 5436088337) (lf 57179973926980) (lf 139104396091621) (lf 5436088337)) (node (lf 33537319477275) (lf 972894631594852500) (lf 136905775325369) (lf 33537319477275)) (node (lf 95668787273890) (lf 139103322218709) (lf 3187075) (lf 95668787273890)) (node (lf 3959840803) (lf 495453140528414790) (lf 1245208) (lf 3959840803))) (node (node (lf 46730922074131) (lf 7315628109) (lf 62129856897071) (lf 46730922074131)) (node (lf 253975) (lf 123709622509781) (lf 16980599019) (lf 253975)) (node (lf 102815948431523) (lf 53332690001951) (lf 3326223) (lf 102815948431523)) (node (lf 3355754518) (lf 8121032807) (lf 1835104) (lf 3355754518)))) (node (node (node (lf 4630683653) (lf 483359) (lf 7181459499) (lf 4630683653)) (node (lf 47830836387863) (lf 1728595) (lf 132507192107217) (lf 47830836387863)) (node (lf 1008894837821472912) (lf 14698569883) (lf 140754468946140) (lf 1008894837821472912)) (node (lf 385063) (lf 123710025179297) (lf 3277119) (lf 385063))) (node (node (lf 95118293082253) (lf 15302492357) (lf 68727060930605) (lf 95118293082253)) (node (lf 32437539397651) (lf 50583239802900) (lf 2056371) (lf 32437539397651)) (node (lf 10773096719422698307588) (lf 51132995575837) (lf 141304359002337) (lf 10773096719422698307588)) (node (lf 97318524526761) (lf 486445941139456068) (lf 3277151) (lf 97318524526761))) (node (node (lf 11879456905) (lf 57179973910536) (lf 139104396091565) (lf 11879456905)) (node (lf 2213753419977885646860) (lf 47834326425623) (lf 136905708208312) (lf 2213753419977885646860)) (node (lf 26940786647049) (lf 139103322218653) (lf 3260675) (lf 26940786647049)) (node (lf 1466515) (lf 135255904018630) (lf 1376296) (lf 1466515))) (node (node (lf 46730922074117) (lf 14027432077) (lf 13503584176538450182190) (lf 46730922074117)) (node (lf 10671579287) (lf 123709622509721) (lf 17114816731) (lf 10671579287)) (node (lf 1417261) (lf 12913288357382577635358) (lf 3277079) (lf 1417261)) (node (lf 136351858360472) (lf 7584161893) (lf 2031736) (lf 136351858360472)))) (node (node (node (lf 22541666164741) (lf 1432213954629058590) (lf 1126030764565946538) (lf 22541666164741)) (node (lf 118207768879251) (lf 6107619411) (lf 1153054011597390000) (lf 118207768879251)) (node (lf 6644080675) (lf 53332555817045) (lf 8523833455) (lf 6644080675)) (node (lf 11745452199) (lf 9445746397716005191840) (lf 3227975) (lf 11745452199))) (node (node (lf 1433745) (lf 1753287) (lf 59930162339885) (lf 1433745)) (node (lf 10404369013426501148690) (lf 119311307530437) (lf 16712130791) (lf 10404369013426501148690)) (node (lf 2751782947) (lf 105181121517887267174711324) (lf 141304224751857) (lf 2751782947)) (node (lf 132503030833321) (lf 15839568068) (lf 3244399) (lf 132503030833321))) (node (node (lf 1543675923) (lf 1794253) (lf 130307497500845) (lf 1543675923)) (node (lf 88521223348365) (lf 47834259308566) (lf 8389615723) (lf 88521223348365)) (node (lf 468400752277356552) (lf 139103053652125) (lf 3350935) (lf 468400752277356552)) (node (lf 1507506) (lf 1108016365720617126) (lf 125355869110316) (lf 1507506))) (node (node (lf 117108257235091) (lf 15906611405) (lf 140203907735727) (lf 117108257235091)) (node (lf 53328528793629) (lf 1117012018962530456) (lf 9372081034554964132026) (lf 53328528793629)) (node (lf 33538393350157) (lf 123710025162911) (lf 3326235) (lf 33538393350157)) (node (lf 137451504287898) (lf 7047258153) (lf 125358687682646) (lf 137451504287898))))) (node (node (node (node (lf 1335443) (lf 68723570860061) (lf 1925227) (lf 139653412798566)) (node (lf 14295441557) (lf 62128917192781) (lf 62129856946225) (lf 14295441557)) (node (lf 53328528744465) (lf 6376087635) (lf 68727664771132) (lf 53328528744465)) (node (lf 130304007577741) (lf 1843297) (lf 3227943) (lf 130304007577741))) (node (node (lf 2751602697) (lf 5704818693) (lf 68726792478821) (lf 2751602697)) (node (lf 13745439023113) (lf 14698602707) (lf 811059) (lf 13745439023113)) (node (lf 24741763391523) (lf 53332555767885) (lf 1153061709118619886) (lf 24741763391523)) (node (lf 62125695688745) (lf 6778806307) (lf 3260747) (lf 62125695688745))) (node (node (lf 3288473609) (lf 5436399625) (lf 139104127639781) (lf 3288473609)) (node (lf 981886983952621714) (lf 121510330671253) (lf 1144050661371723990) (lf 981886983952621714)) (node (lf 10847144907794660253730) (lf 121510733455517) (lf 1157564759124345056) (lf 10847144907794660253730)) (node (lf 483379) (lf 1892455) (lf 3187075) (lf 483379))) (node (node (lf 7748434236364146507923) (lf 6241787981) (lf 62129856929895) (lf 7748434236364146507923)) (node (lf 990878240020267148) (lf 9076770979996205891734) (lf 8255266875) (lf 990878240020267148)) (node (lf 58827831861283) (lf 69825498701915) (lf 3244303) (lf 58827831861283)) (node (lf 417815) (lf 66528037642343) (lf 131953878499386) (lf 417815)))) (node (node (node (lf 4630585349) (lf 1423205656064114716) (lf 7449960547) (lf 4630585349)) (node (lf 1677910035) (lf 132506252353741) (lf 508967238280806448) (lf 1677910035)) (node (lf 123705863938201) (lf 16846135515) (lf 141304224653533) (lf 123705863938201)) (node (lf 129754184654988) (lf 53332622934048) (lf 3195197) (lf 129754184654988))) (node (node (lf 24740957888517) (lf 11953940565911115702276) (lf 62129722662989) (lf 24740957888517)) (node (lf 17593863929864) (lf 1744981) (lf 2023635) (lf 17593863929864)) (node (lf 55528357437477) (lf 53332555702301) (lf 1148555360443678942) (lf 55528357437477)) (node (lf 62125695639569) (lf 59930162520133) (lf 3342685) (lf 62125695639569))) (node (node (lf 5436219409) (lf 43985163288584) (lf 132507057823949) (lf 5436219409)) (node (lf 33537319477269) (lf 990909030104334484) (lf 141303956054201) (lf 33537319477269)) (node (lf 126455515512999) (lf 123709890928797) (lf 3195139) (lf 126455515512999)) (node (lf 3959840787) (lf 495453140528414758) (lf 125354526933016) (lf 3959840787))) (node (node (lf 46731190509587) (lf 3984911095072614285324) (lf 69826572574767) (lf 46731190509587)) (node (lf 6375596055) (lf 136903762043093) (lf 16980599003) (lf 6375596055)) (node (lf 129204227498147) (lf 69825498701855) (lf 3195157) (lf 129204227498147)) (node (lf 12416524441) (lf 66527500754985) (lf 1867876) (lf 12416524441)))) (node (node (node (lf 4630814725) (lf 1040443) (lf 16040960235) (lf 4630814725)) (node (lf 5838675991) (lf 5839167571) (lf 1153054011731837104) (lf 5838675991)) (node (lf 1335331) (lf 16846119067) (lf 139105000063196) (lf 1335331)) (node (lf 7449468967) (lf 141302345441441) (lf 3350935) (lf 7449468967))) (node (node (lf 112711552966797) (lf 1630279) (lf 62129722466349) (lf 112711552966797)) (node (lf 50031738724379) (lf 46734747664404) (lf 1728691) (lf 50031738724379)) (node (lf 88255274378863047984037892) (lf 68725718556701) (lf 141304358969585) (lf 88255274378863047984037892)) (node (lf 132503030849709) (lf 486445941139456036) (lf 3318163) (lf 132503030849709))) (node (node (lf 11879587985) (lf 876621) (lf 132507057627309) (lf 11879587985)) (node (lf 3394345040695296950284) (lf 52232641372183) (lf 140754200232120) (lf 3394345040695296950284)) (node (lf 468400752277372964) (lf 139103053717709) (lf 3285391) (lf 468400752277372964)) (node (lf 12550824099) (lf 135255904018598) (lf 139649252048936) (lf 12550824099))) (node (node (lf 46731190509573) (lf 14832738501) (lf 132507192090855) (lf 46731190509573)) (node (lf 14966579355) (lf 136904298930389) (lf 17114816699) (lf 14966579355)) (node (lf 59926403964965) (lf 123710025195735) (lf 3326231) (lf 59926403964965)) (node (lf 4501275802401721630746) (lf 62129454227497) (lf 2064508) (lf 4501275802401721630746)))) (node (node (node (lf 1677795333) (lf 1613893) (lf 1941613) (lf 1677795333)) (node (lf 86871620378770) (lf 5839151123) (lf 1007715) (lf 86871620378770)) (node (lf 3615787041520735256611) (lf 53332555816989) (lf 8523735135) (lf 3615787041520735256611)) (node (lf 16040452263) (lf 9445746397716005126304) (lf 3342663) (lf 16040452263))) (node (node (lf 1433759) (lf 1884359) (lf 68726792233005) (lf 1433759)) (node (lf 102815008792731) (lf 119311307530389) (lf 16712130775) (lf 102815008792731)) (node (lf 3154452519) (lf 123709890978005) (lf 141304224751841) (lf 3154452519)) (node (lf 132503030833297) (lf 1933541) (lf 3285391) (lf 132503030833297))) (node (node (lf 3025491222364862709779) (lf 1925325) (lf 139104127393965) (lf 3025491222364862709779)) (node (lf 121506840682645) (lf 51682885550102) (lf 8389615707) (lf 121506840682645)) (node (lf 101166882300070) (lf 9298167940976811278492) (lf 3227913) (lf 101166882300070)) (node (lf 12349489300) (lf 62129454243941) (lf 131952938975276) (lf 12349489300))) (node (node (lf 10537312403) (lf 14832738445) (lf 140203773485287) (lf 10537312403)) (node (lf 53328528793625) (lf 1117015867454570648) (lf 2072701) (lf 53328528793625)) (node (lf 59927477755949) (lf 140202833862815) (lf 3178785) (lf 59927477755949)) (node (lf 137451504222362) (lf 8121098345) (lf 138552827412566) (lf 137451504222362))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a305c4b103b9 0xf3a306c287065e 0xaca307c14508da 0x171c2c44611844a) (w 0x15742ad46138ac6 0x1384282455b800a 0x185e20f83be8c2b 0x96c2a885c50b49)) (q (w 0x11341df4619800a 0x142a985508c37 0x153c2e485648aa3 0x134a2a9c0050072) (w 0x12ec269461d83e2 0x188622883be8c3f 0x15b2311c331071d 0x167c2aec0390aba))) (q (q (w 0x21c0f781e48adb 0x189618d85028b3f 0x189e20f831b0a15 0x18a61e784a703d9) (w 0x141a315c08903c5 0xa94165462d866e 0xa84170462f80fa 0x18ce0a083ce8c63)) (q (w 0xe3a31ac2a30971 0x19404f463786d6 0x13c425c406581ea 0x75404181de8c73) (w 0x18f615082e68c77 0x18fe0f982fb09a9 0xefa320c4eb0a25 0xaf41e146438892)))) (q (q (q (w 0x191610f82cc857b 0x782323c4bd09a1 0x9841af46498962 0x78425884d284c3) (w 0x15942e485a289a7 0x772325c03904b6 0x13b425c464d83a6 0x19460e981e28c9f)) (q (w 0x1752329c1f109ad 0x14d42f6465583de 0x195e0e881dc8a6b 0x144a32cc4b50a2d) (w 0x6f42f9465b88b6 0x17242bc465d8bb6 0x197e19582ba8af3 0x144a330c297056d))) (q (q (w 0xf841dc466388aa 0x12fc12046658746 0x13842834241897a 0x136c21d85048ccf) (w 0x107c18d85108cd3 0x19b622d83be8cd7 0x19be15084c305cd 0x1342338c16d0315)) (q (w 0x98a339c4bb0a62 0x19de276867589de 0x8020dac1b50081 0x85c2fc467982da) (w 0x17bc22685f28cf7 0x19fe29885148cfb 0x122a2d1c5a304b5 0xa5c16d468188d6))))) (q (q (q (q (w 0x110c22986748d07 0x141233ac5190a2a 0xa34249468589b6 0x1a261d183b68d0f) (w 0x15362a685a104b5 0xb820dcc1b90081 0xf522d0c377054e 0xa8c167447788ee)) (q (w 0x1a3611882c88d17 0x1652347c42d0a09 0x1a2a2cac5690b7e 0x9dc33b468b868a) (w 0x562348c6750a26 0xeda349c14107e2 0x1a5e2848695893e 0x63a34cc0290155))) (q (q (w 0x155c2d3469b806e 0x11641df455784b6 0x1a7601480ae8b4f 0x1a7234fc21f0575) (w 0x89415d46a18206 0x1a9611286608d47 0x1a9e1dc84a5056d 0xeea354c32b0d45)) (q (w 0x2a2355c22507ea 0xe8c1da43898712 0x16962d2825a8d5b 0xe4a357c4eb0bf1) (w 0x89435346b18512 0x1ad614482548d67 0xf12350c0730d41 0xa5c15a46b784f6)))) (q (q (q (w 0x27604e80668d73 0x31a35dc0370319 0xe8c1e640f781ee 0x15962b280388d7b) (w 0xe4a35fc2c50785 0x184c01c46c18206 0x8e41e841b18362 0x87c20f83c48c27)) (q (w 0x1ab611286ac8d87 0x1b16049808f0aa5 0xad2363c4a10569 0xeac30c46c98652) (w 0x12dc0f146cb8752 0x106e20d84988d9b 0xc6224cc28b04a5 0x107c28b46cf868a))) (q (q (w 0x1b4e0e881e28da3 0x141a12dc5a904b5 0x1b5627085a98662 0x17c22afc5c50abd) (w 0x25c05546d787aa 0x171c2a580048db3 0xa741b282d88a97 0x1b760b681248db7)) (q (w 0x141a36fc16d0311 0x11ec1eb46e189b6 0xa2424946e38982 0x1b9e14b82dc8dcb) (w 0x141c374c4a10565 0x14b4256852a8dd7 0x129415883b88a57 0x14b614b82b28563)))))) (q (q (q (q (q (w 0x7f21b0c0c906c1 0x7e2376c30f0622 0x15a20fcc1ff096a 0x165401c41ff8b7e) (w 0x12bc174421d843a 0x11441e042e385c6 0x158c2e3857e85d3 0x42601c8109095f)) (q (w 0xaca257c4af0071 0x136c28145698562 0x16560b781248aff 0x7ea377c4f903f5) (w 0x6dc02046f182da 0xca428141b7837e 0x1bce0b7818a837f 0x7b22a7c54f0009))) (q (q (w 0x5c0ac46f5812e 0x7fe0ff80388def 0x1be614b809705b5 0xf3a37dc6c70a0d) (w 0xf8434446fd8746 0x1b3e15186ce8d13 0x122aac5550009 0x159c01c40058ab2)) (q (w 0x158e2b180388ab3 0x158a01cc56b0071 0x17242b045638b8e 0x159e2e4856e8ac3) (w 0x16622b5c5c90b1d 0x17242d5456f8b92 0x153e2e4854e8b1f 0x16722ccc5c90b45)))) (q (q (q (w 0x17142b9459d8b8a 0x161e2e285868ae7 0x122aac5bf0aa9 0x16dc01c40058b6e) (w 0x15de2cb85768073 0x16122bec5970af9 0x165c2c945858b2e 0x165e27786ce8b27)) (q (w 0x4da2d1c17104c5 0x15442c085a50872 0x111413141378a96 0x16de25b82ce8b57) (w 0x2722dfc3a50955 0x75c004407d80fa 0x131411f45c583b2 0x98a2e3c2e305ca))) (q (q (w 0x5722e4c16d0dde 0x9e411946cf825e 0x1c061e183bf0dff 0x5622b6c56d0475) (w 0xaea381c13d024e 0x4f43624227844e 0x1c1e29f85ec8e0b 0x174a384c6af0a29)) (q (w 0x4fc382470b8d42 0x13bc22f82628e0b 0x1c3628a851909da 0x24387c1d503b9) (w 0x12b426847118c9a 0x1c560e984b88e27 0x77a38bc2870c95 0x2238cc1d500fe))))) (q (q (q (q (w 0x100c35a471b83a6 0x10c4355471d8052 0x1c8603481e48e3f 0x1c8e22f844b04c5) (w 0x17e225ac4b503c5 0x85c38487258a62 0xa6c047805e8e4f 0x5941d5811e80bf)) (q (w 0x1ca615384b882cb 0x1cae014840302b9 0x1cb60118107015d 0xdbe1b3836f0c95) (w 0x1c9e2f187270be9 0xf94397c3a307a1 0x1c9c2fb47318282 0xa2c141836e8e4f))) (q (q (w 0xf6c0cf84808e67 0x1c045473587aa 0x1ce619582b48e6f 0x111c28b473b80e6) (w 0xec0e1473d89da 0xc7415a403b807e 0xe941db403f8532 0x11ac290473f8842)) (q (w 0x1d0e21785a48e83 0x243a2c1d503c5 0x16623a4c6510e8f 0x1d2e39f83bb0456) (w 0x42a3a6c3a90b31 0x8440fb410b895e 0x46e0e681270236 0x12be14c83050569)))) (q (q (q (w 0x88411d874d0955 0x954129829b0122 0x167401486990512 0xfc2b285590a9e) (w 0x116c28b40918802 0x17e429985f28d33 0x1d3e0d081568e9b 0xcea257c4af06e1)) (q (w 0xada19dc5570b5a 0x242135c2b504d6 0x60018001039e 0x7dc24681ab0421) (w 0x166420784150816 0x1cec255826b0172 0xe32048c579007e 0x47a143c287064e))) (q (q (w 0x2e408d840b827a 0xfc2a781670d42 0x6ac0ad411b8af2 0x59e0fb821103d6) (w 0xe2c0f586f70575 0x59c20684130916 0x2ac05781030172 0xa1c2cc811b003a)) (q (w 0x244252829706ea 0x71c2008579007e 0x15942b1858d0002 0x1662000c1ff0b6a) (w 0x425084e704d6 0x1242000c03f0aca 0xa4144815b032e 0x1d340008401034e))))))) (q (q (q (q (q (q (w 0x3fc07680a88003 0x116c30140018002 0x99c13282ba803b 0x3fe29a85f88123) (w 0x1cb407f40018002 0x639382170002 0x132408dc1f503c9 0x6393800100d2)) (q (w 0x59e0ab800d02b5 0x98a108c26b0675 0x4141c942658d36 0x600085cc84cf) (w 0x9ae10d82190ac9 0x176a000c0010bc5 0x1c342ed433b8356 0x103610b87088803))) (q (q (w 0x10562ef844d0bb9 0x17ba00ec4550039 0x114c2f9458d877e 0x4bc39545b584c6) (w 0x179c2f285dd8356 0x1c3422984590bb2 0x13b427782630a32 0x114e000840d0a2a)) (q (w 0x4229840d0b95 0x7d40ee40018bd2 0xada229c1d3081b 0x10bc2cc45cb80da) (w 0x1c6a2ecc73f0e96 0x42fb45df83aa 0x17962c081388003 0x179e093813d02ad)))) (q (q (q (w 0x175234dc025015d 0x114c00446f78002 0xf12393c07f08a7 0x1cb620f85010d3e) (w 0x1c9e2e987270235 0xaca39dc6210bdd 0x162c0d9473f8532 0x1d2e0a0815a8b17)) (q (w 0x1d4611681310d4d 0x1d4e26481f50e21 0x1d5614d81cb0955 0x9aa3abc3290afd) (w 0x7ac0ad47598b32 0x1d7619486e08eb7 0x1d7e2d283a70aa1 0xf422f2c54b0bc9))) (q (q (w 0xe941da4761894a 0x1384103862c8ec7 0x73c14d84aa8c5b 0x1d9603f8008839f) (w 0x14123b3c21f0785 0x84c2ac47698c2e 0x10b40df476b842a 0x103e20784aa8edb)) (q (w 0x14123b7c07f03c5 0x12941594771886a 0xbcc2684773876a 0x67c0a64775897e) (w 0xf5625e83db07aa 0xed23bbc36b0a41 0x1db41128779893e 0x21c369477b885a))))) (q (q (q (q (w 0x1dfe11a82c88efb 0x13423c0c0f3013d 0x7040dc47838a86 0x7060eb86f08373) (w 0x1e1625f82ef0c61 0x155407685750135 0x12dc165455583da 0x1e262ef81e08f0f)) (q (w 0x8d23c5c25d0469 0x14523c6c2cb04ee 0x134a29fc34d0a7e 0x1a441de44d383e2) (w 0x40c05443bd889a 0x1ab61f186ac8d23 0x14523c7c2af0e01 0xf323c8c4ef068a))) (q (q (w 0xa5c16c47938472 0x1c5a3cbc2390f2b 0x13942904717851a 0x1e6e25283cc8f33) (w 0x192a171c08d05c5 0xa8416444e589ca 0x1d0e21087428f3b 0xefa271c4e309c9)) (q (w 0x27a272c735088e 0xb9c17080f900c2 0x1e8614483908f3f 0x140a3d1c21f0769) (w 0x11ac35e47a5893e 0x8e412946bd87be 0x40c31147a787d2 0xa241f486808f53)))) (q (q (q (w 0x11bc234864a8d03 0x108c26e85048f57 0x1e963d283b48f5b 0xe323d7c31b0595) (w 0x150c26b47b18512 0x1ed624f83d08f67 0x2b23dbc4df0a0d 0x150c3ba475b8eb6)) (q (w 0x25c11c86e68f73 0x109c09486188f77 0xb2c18683848f7b 0x1e1431e879f01f2) (w 0xc3615082ef097e 0xdec17084b30a51 0xb7425481ec870b 0xb9a3c2c0970472))) (q (q (w 0x7b41e8808d046e 0x1f0607c809e8f7f 0x4fe09f813d0aa5 0xb7a1b9c5b106e5) (w 0x7c438845b18472 0xa8417782ca8e23 0x1d863b082d88f87 0x11602480450721)) (q (w 0x8ba3bcc7790a09 0x124249422f801e 0xd9c1c64049808e 0xc943db47c5863e) (w 0xe961d2875e8f6f 0xe3a3afc31b0725 0xed218fc31f06ce 0x140a3e3c2b7094a)))))) (q (q (q (q (q (w 0x111437947c98d8e 0x1ade14086b6888b 0x1ca627a84c30e51 0xdac1e6849f0a41) (w 0x105c1df47cb8472 0x1f3e0e881fc8f9b 0x5823e8c4db0b51 0x2202ac15f00aa)) (q (w 0x48e09187d383aa 0xeda3eac42d0afd 0x221dbc3a307be 0x1f5e16583df8106) (w 0x17ca3ecc5430be5 0x17da29bc5f90a6e 0x1f3a3edc5f30a7a 0xcc41c947dd89e2))) (q (q (w 0x81c2e947df8206 0x1e363c682cc8fc3 0x12e23f1c2890fbd 0x136c29042ad855a) (w 0xb601681608fcb 0x8a611182290c31 0x184a3f3c28b04a9 0x39a309c3e30746)) (q (w 0xa2c1c847e98182 0xb602a802c8fd7 0xf5a02ac3e30e5d 0x1cc354472f8292) (w 0xefc16286fe8fdb 0xb1632984d30786 0xfa61f4846b0f95 0x134e32687190011)))) (q (q (q (w 0x144a329c41f037d 0x69424646ff888e 0x1e6c16e47198862 0x1f2e0a087848f37) (w 0x7c40f985d70ba2 0x180425e86070c16 0x1a4225dc4bb097e 0x112c28945d1812e)) (q (w 0x180622083be8baf 0x802303c1f10c91 0x7420a420182e2 0x10563ec85ec803b) (w 0x1dba03ec2a900f9 0x1124379460b83aa 0x17e0e5805e8c93 0x1b520b2c1cd02c9))) (q (q (w 0x75c2e441cd840e 0x16ae22b85aa8b93 0x17a000c1510001 0x9043c1405f80da) (w 0x1a461fa877a8483 0x134236ac0250931 0x1e7c3c646f38976 0xff4367476f8542)) (q (w 0x1b760eb86dc8d9f 0x18aa3bdc0690da5 0x110c289478383a2 0x1fc621d85088fdf) (w 0x2b23f9c0390b81 0x16dc0f147f58046 0x1fde19482ba8b6f 0xfe43fcc2250f8d))))) (q (q (q (q (w 0x126c13984968ff7 0x1ff603a87508937 0x31427d85c50cf1 0x116c27785168b8b) (w 0x98612f82608cf3 0x12623ffc1d103bd 0x14e42f64499804e 0x78a401c5f91003)) (q (w 0xff430146598cb2 0x117413148058806 0x20260c688078892 0x6d636f81bb0369) (w 0x17220ddc1490db9 0x63436ec5c5006e 0xa40ad46df82da 0x2142e788051017))) (q (q (w 0x6842d5813b0da6 0x75c0c4818d024a 0x17140b686dd1012 0x4940cd81c28b9f) (w 0xca43e448058312 0x17162e285c8901b 0x624092819b029d 0x5440b686dd03ae)) (q (w 0x2fc0da85d4829f 0x53c0b686dd03f2 0x3a4042840c829f 0x9f422b880500ae) (w 0x1b740eb8189031a 0x53c0dd85c502da 0x17341fb880a836b 0x68409d81f30be6)))) (q (q (q (w 0x75c0c4812503ba 0x1b7c22b816d0dba 0x17542e281b50b9e 0x19320a7c14f0376) (w 0x133c0ef41b583e2 0x1716179823c83f3 0x17261ae834904c5 0x173e0e5808f03d9)) (q (w 0x7b236ec3310a15 0x8e439846df80ba 0x13841028504901f 0xe1626183849023) (w 0xf42409c2250775 0x894375481585aa 0x74420646eb8652 0x205e10486e0881b))) (q (q (w 0x4840a648198662 0x53632b85e28243 0xe3a40dc4f10a2d 0x142a067c0d3019e) (w 0xb62069c4330672 0x160c09a481d8472 0xa341334005800a 0xd141ab826284cf)) (q (w 0x178422886088b07 0x8dc128401d803a 0xb863e082e08bc3 0x16d62f984430b69) (w 0xf02304c13b0e9d 0x98a22ec23108ba 0xaa425c474f8462 0x3cc02881148f83)))))))) (q (q (q (q (q (q (q (w 0x180a028c0e301ce 0x12e2073c3ff07f2 0x111c1e2411589e6 0x207e19d84928c07) (w 0x22410c4f10a25 0x15a4351407b80f6 0x9ec11a4823844a 0xcf412c8470904b)) (q (w 0x1faa12cc5af0b86 0x1140ae45af820a 0x1fae141838c8b87 0xe42413c5bb08e5) (w 0x1140ad4829809e 0x20b625881e29057 0xf3a417c6d30bc5 0xee228ec4ab0a3a))) (q (q (w 0x12c4144831845a 0x20ce0e886389053 0x17ba41ac2770465 0x1df42f148378e02) (w 0x20c609888308efb 0x17ba37ec1410df9 0x8dc17148398d46 0x5041f783d30c52)) (q (w 0x304100826285c7 0xa6c04d483b83b2 0x12f4272483d852e 0x18e60eb863889cb) (w 0x17c241fc217105d 0x7343be48418cca 0x210e14e830a8efb 0x1d82422c36b0f61)))) (q (q (q (w 0xf6a3b0c3f10472 0x6c2f048478292 0x79200dc16107b6 0x7bc0b0c64d00f6) (w 0x21261fc88228bc3 0x4fa425c2350f39 0x7cc0b04027804e 0x78c305871a82c3)) (q (w 0x213622f85168e37 0x2e2427c22b0575 0x2ba428c2990536 0x214e15d83930496) (w 0x208a0cac195079d 0x143400043cf87fa 0x106e221841a8003 0x93c12a83ed0475))) (q (q (w 0x84610886c6849f 0x140a286c4390a05 0xdac37c4823884e 0x215e39082ba90ab) (w 0x1724391816f0319 0x20ea42cc0e10692 0x19c01b84b30556 0x14606080510fd2)) (q (w 0x19e184829b0179 0xaae41d84f904c5 0xe92184c5b906e1 0x1f1c1da806d00ea) (w 0x20821b8c22507ea 0x7c401647e988aa 0xb162a182c4805b 0x842286c3330a19))))) (q (q (q (q (w 0x129415c42118942 0x4860ce81208573 0x18aa0cec5c50481 0xeb400e424183a6) (w 0x171625e8846803b 0x1bf233cc3490cf1 0x5443a943e587ca 0x1d4e1fe880a8dfb)) (q (w 0x196241dc3f91025 0xccc1b84659883e 0x178a1b8c42d0c22 0x10e41da4611842e) (w 0x78425b878c908f 0x135242ec08710b7 0xd1c15544d58c0e 0x142a028c05106b2))) (q (q (w 0x1c8c28b42ab8c2e 0xd6625b862a868f 0xb2a287c50f077d 0x8401346078d9a) (w 0x18ae27d8262804f 0x13e427d874f0591 0x4ec016485f8966 0xc1414e82d8805b)) (q (w 0x1a4e014869290c3 0x218e17784bf0edd 0x22432c29d05b5 0xea41e648678c76) (w 0x21ae27d874e90d3 0x12e23d1c3a30f45 0xc0c3a7486d89f2 0x1cfe190873e90df)))) (q (q (q (w 0xed2100c4f90401 0x1cfc1d283b90f7a 0xee61d283b88f7b 0x1232438c4390a15) (w 0x9260cc848f0492 0x213a1c2c2f30709 0xa6415a448f864e 0x1e00382ac909f)) (q (w 0x606246818102ad 0xaea156c4bb0c39 0xfe411287f90cd6 0x139c27482108c3b) (w 0x198e29986628423 0xf12335c4310ff5 0x201c1df4873900e 0x21de0e884b890eb))) (q (q (w 0x8fa028c1d900a1 0x14e41c281d98c8e 0x14e63f98472870b 0x1fce11c83ed07a1) (w 0x178a420c8410bdd 0x21e62fb85db040a 0x175243dc4eb0a2d 0x21f62f785db025e)) (q (w 0x176c2f1843b0c29 0x1b4a43fc5ef0bee 0x20402848818106 0x14840c884e280a3) (w 0x220e38385128103 0x146428a84ef0b69 0x14fc17b87128a33 0x5cc0fd453f8e0e)))))) (q (q (q (q (q (w 0x1c4e419861082e7 0x20ce2fc84bd0542 0x140a434c46710d1 0x74c3eb48858876) (w 0x221e26282a10972 0x222619b80730df5 0x142a411c4dd1045 0x223621a888b8412)) (q (w 0x1e32447c2250a59 0x1f2c2f8478d8d9a 0x17542e685430c8e 0x178c2ef886c8a87) (w 0x17e41a5821704c6 0xe143e182a10b42 0x8fc3e585eb097e 0x5842e686470be2))) (q (q (w 0xe163c481f10baa 0x12e22d0c419077d 0xcfc3a785a10bbe 0x1b5a2d0c2cb059a) (w 0x8f43a784170f96 0xa842f583c3077e 0xe1426585a10546 0x1e240f885d50f1a)) (q (w 0x18d21c2c1610b9a 0xb2c18785a18bbe 0x18041e1874f0546 0x13fc1c2851b0a8e) (w 0xa24201881e8bbf 0xefc3a7841f0892 0xe142f682a30786 0xb3410f871c8893)))) (q (q (q (w 0x17b40b085cd0892 0x7c426a471d870a 0x177c38e853689ab 0x13542ea87890996) (w 0x27c0ea81148bbf 0xb341c083830e9e 0xc3415086310c7a 0x17c43e585eb097e)) (q (w 0x5842e68647047e 0x27e26a85d5070a 0x1f6c224850f0595 0x175404f85df0bee) (w 0x13e4435409f89aa 0xe0e3ae85e8822b 0xaaa1c2c6110a6d 0x2242e982ab8662))) (q (q (w 0x10541c187da8893 0x7e404f43838a6e 0x10543ed83830892 0x17ba04fc38503a2) (w 0x14dc3ed809f0cd2 0x194c1df409f8bb6 0x22142f741f98bd2 0x136c2f4832903f2)) (q (w 0x8242e987830bb6 0x10542ed8385013e 0x2204fc5370fb6 0x98a028c24100a2) (w 0xb3413082770dda 0xa9431d84cf0fae 0x1440e880090106 0x13ec43b405182c2))))) (q (q (q (q (w 0x9fc16441f98546 0x98c22b818d04f6 0x7e40fd86ef0966 0x5b40ee84cb099e) (w 0x184429e805103a2 0x1f642f9809f0a6e 0x27c310883880a3 0x17cc02885e90652)) (q (w 0x27e03487db082a 0x17344448207105d 0x7e430585d283f3 0x194400481610bd2) (w 0x1463ed8051013e 0xbdc0b082c50a85 0x1ee42f5878f0bd2 0x7c42a1409f8be6))) (q (q (w 0x1ecc0ce88630bd6 0x67604f85f305ee 0x7e62f780690d49 0x27e0ce85e9013e) (w 0x14404f87750bd5 0x14642fb409f82c2 0x1a4351831b0652 0x676028809f0bda)) (q (w 0x76643182ef03b1 0x1440ec819d0bd1 0x174a0cec161075a 0x1a942f480890ba2) (w 0x5842e6819d0bd6 0x27e04f85ed00d2 0x7c42ea419d906e 0x98635f85ee83b3)))) (q (q (q (w 0x12fc2f587cb03b1 0x135c13fc4d10be2 0x5842e682610c8e 0x27e028809f033a) (w 0x135c2e6864704fd 0x1722028c16100a2 0x174a0cec5d30886 0x9fe33b826186ba)) (q (w 0x12e2162c09f0969 0x1b343e981df099a 0xb1404f865100a2 0x27e1f8880a80a3) (w 0x16c20efc075044d 0x20cc2a3422786c6 0xbbc02884850c8e 0xfa418685ea858b))) (q (q (w 0x17b402885f1047e 0x8f2186c1610bf2 0x14424284e5058a 0xe1c29f42c5861a) (w 0x56a162c673058a 0x1c8c2ed430d835e 0x2c4030878086bb 0x7b4076809a80c3)) (q (w 0x2c6275867e8137 0xa0c2a7802104a5 0xe0e24c864b0aca 0x3da1c2c3311119) (w 0x1442fa40f78626 0xfc61fc83f50627 0x7b40cc80990705 0xdb425383ab0752))))))) (q (q (q (q (q (q (w 0x1d843f986db07a6 0xe0e20281410472 0x2220ac15103e9 0x105404284438ca2) (w 0x132420ac4d30c16 0x10b41fa83b48893 0x115e145838c87eb 0x107c24cc21f0775)) (q (w 0x627f800089ab 0x149a26bc32b0d81 0x82434244e58986 0x146619b87d48a1f) (w 0x2bc32f824b09ad 0x3ec05444d780e6 0x4043fa45378126 0x14fe10287708a7b))) (q (q (w 0xb2a2a1c3370df5 0x12422d8c2a105e2 0x16bc07e87ab0102 0x21141b5832f0722) (w 0x14fa07ec2890f8a 0x25c1c4453f89c2 0x5c1da43898df2 0x11c0ac45c98d12)) (q (w 0xc84427404782ae 0xb4604382d08643 0x8fa263c3c7098d 0xf1c241423f878e) (w 0x11ee23d85f08907 0x17c21edc3db0be1 0xf642f843d787ae 0xf761ee85f087b3)))) (q (q (q (w 0x17c225ec4bd0be1 0x13042f844c5898a 0x11fe23f85f08983 0x17c20a4c1490be1) (w 0x191c2f8414b8296 0xf561ea85f08bbf 0x17c2305c7350be1 0x6c2f841bb8376)) (q (w 0x17162e285f08037 0x17c231dc72f0be1 0x1b8c2f8447788ee 0xf1e1e388408c7b) (w 0xf622f8c8870be1 0x1b1c284464788ca 0xb8617082e68ca7 0xf62173c1ab0919))) (q (q (w 0x4bc41d46738292 0xa8426284b88cff 0x5640bc815a8d0b 0x16c604385b08d7f) (w 0x2bc05581010d89 0x1b1e23d85248d83 0x18f236dc3370fe1 0xcdc32941498292)) (q (w 0xcb41c9463d8412 0xbdc2f646538506 0xbce17985ec85ef 0x17b22a0c5410bd9) (w 0xbe42f6434d869a 0xd561aa85ec85f3 0x17b2088c1110bd9 0xd3c2f6410f821e))))) (q (q (q (q (w 0x14ee29d85ec869f 0x17b21a8c3510bd9 0xd2c2f6435386a6 0xa3e14785ec8697) (w 0x17b21bdc37b0bd9 0xdfc2f6437986f2 0xdf61be85ec86ff 0x17b217ac2f50bd9)) (q (w 0xbb42f64397872e 0xe561ca85ec85db 0x17b219fc33f0bd9 0xd0c2f643418682) (w 0xdde1bb85ec8687 0x17b2086c10d0bd9 0xe642f643a18742 0xe761ce85ec8733))) (q (q (w 0x17b21cfc39f0bd9 0xe1c148439b8736 0x15261c385488523 0xd7a17fc38705fd) (w 0xe1c180435f870e 0x15161c385448603 0x21fa1c3c3870a8d 0x644124454790f2)) (q (w 0x84627082108493 0x145226bc10309ad 0x1641cc45ed869a 0x185c2454059873a) (w 0xa3c1a583988c2f 0x11b40d28490851f 0x18f436182ba8733 0x5a4020446d866e)))) (q (q (q (w 0x1b8e42c887a8d87 0x13ac34c87fb0bdd 0x178c03488590cf6 0x240da85f5029e) (w 0x1cea376c5db00fe 0x5c00246ef87c2 0xe8c34487c7039e 0x54408b81490dde)) (q (w 0x178c27081b50bea 0x19ec31085ef029e 0x53c2f185f70be6 0x5241f987f88293) (w 0x19820a4c1b50bea 0x21d439485eb0ece 0x5242f782170bf2 0x178c0e980690dda))) (q (q (w 0x176c03f8009029e 0x12ac1c482108293 0xa5c35c82b7075e 0x1a41df85ef038e) (w 0x240a785e30192 0x2142e685db00fe 0x73e2f58149083e 0x111413287290cf5)) (q (w 0x178c0e9865d0be6 0x84603f8009029e 0x10b42fb86e30cf5 0x73c1df85ef0422) (w 0x53c2f18149083e 0x5262ed807f0012 0x15e01d80570d85 0x216438680010a2d)))))) (q (q (q (q (q (w 0x1fc004814f010a 0xd40e140018baa 0x16540b7819b031a 0x1aec02b80e48337) (w 0x9920e1c2630d6e 0x31c0e141cf8c92 0x74c0e7803b0336 0x97411941c3829e)) (q (w 0xf1441a83c50386 0x42fb842d0bde 0x107c03f8009090a 0x70e02881f48003) (w 0x70a000c0850002 0xabc00041c3890a 0x63c02b818c8003 0xc5c25c405781ba))) (q (q (w 0x5a440241cf862a 0x37408681110082 0x17d410b84ba8423 0x1bd215bc5e30dfa) (w 0x614092813b038e 0x84415b81cf01ca 0x17dc22886c90686 0xa5c0fc8679077e)) (q (w 0x74c04285cd00d2 0x1fc004814f0bc6 0xd414941858baa 0x73c17980e50736) (w 0x21437e82b70bea 0xddc1a1825d029e 0x17ac03f800903a6 0x7e627f86f6839f)))) (q (q (q (w 0x121402886fd0be9 0x73e2ea8085039e 0x7e60a7885903f1 0x9762fb84e1037d) (w 0x21415781cf03f2 0x1fc004814f0bc6 0x178a0e7c1850002 0x12e212ec14f04ba)) (q (w 0x11541c08549097e 0x1c3427785170632 0x36c06f82a704ba 0x8440db818881b7) (w 0x434088804102d2 0x73c06e80db01bf 0x240e981850bd6 0x37a06dc00100fe))) (q (q (w 0x37403f800903a6 0x17dc34885ee81bb 0x17cc02b8723100e 0x2404280dd0386) (w 0x105202bc0db00fe 0x3762ea848500a2 0x17bc0d0813b0ea5 0x5bc4048189024a)) (q (w 0x1754070835304c6 0xec06380e481bf 0x12aa063c1870077 0xe6a0b4c1c70746) (w 0x52c020829306fa 0xbcc0c4803502d2 0x49425c8007052a 0x178c12f816f0832))))) (q (q (q (q (w 0x1e40385ef029e 0x3dc1cf84cf0735 0x98c140827301ca 0x1e0a780c7000e) (w 0x98c13280370075 0x66c0c5403b829e 0xadc003803b02de 0x178c27081d301be)) (q (w 0x36c06e86fd0bea 0x15c15781f90bee 0x2142e6814f0baa 0x17dc406807f0012) (w 0x1a4157800103f2 0x77403f8009010a 0x176c00481d30292 0x7a43f9400180fe))) (q (q (w 0x169c33b4007894e 0xa7c1b685528077 0x1e9c16e82df003e 0x1bca02bc2390512) (w 0x21c32840c785ee 0x37626086c681b7 0x98a06fc74d0779 0x1422072c34106a2)) (q (w 0x1b1207bc20709c2 0x1c0c09681a30352 0x5040148693013e 0xfbc04b86288293) (w 0x81c30a414b8282 0x5a6270868e829f 0x124a0b7c2070f6d 0x6ac0ae83bb0496)))) (q (q (q (w 0x6161f98431025e 0x2d605a80b70c31 0x19a205bc09905b9 0xde406e41878412) (w 0x446088804081bb 0x209a0c4c3ed0f25 0x4ac30c419b8b32 0xa6c03b82b10347)) (q (w 0x6de15982bb0532 0x156c191833504b5 0xe9c009806f0566 0x1fe41dd8763094a) (w 0x70e1fc8225076a 0x68e21e84290345 0x73e1f9842d0f8d 0x7a625b81d505c1))) (q (q (w 0x1452011c0230619 0x1c9435785d70b06 0x4a40e4840a83f3 0x20c2108c551074a) (w 0x92e03b822d0572 0x1ac05680fb027d 0x97609e86c10e0a 0x219a132c1d50f81)) (q (w 0xdac41442738c9a 0xa4e1b5882b0503 0xade3bb813b0c8d 0x178c32b86550b99) (w 0xf243bb42b9842e 0x205428e42e1893e 0x129417082d8861b 0xc340f642e186d6))))))))) (q (q (q (q (q (q (q (q (w 0x12a40f382da861b 0xfbc170830d03cf 0xb861b582b90282 0x7b425083cb0eed) (w 0x25c0f382db05be 0xada170c36b05c2 0xb7c0f684a1046e 0xdac04b81e705b6)) (q (w 0xcf41c742b785c2 0x3441c8430d8212 0x33c00c8243071a 0x6cc186802f0306) (w 0x158c09f858f0b12 0x9c0ae828104d6 0x6610c821b06d6 0xbe1b582810b85))) (q (q (w 0x11c412b84130031 0x128414f829d0eee 0x7ac34182db05be 0x170415b82e109fe) (w 0x86c1b5802f0072 0x103c04040198432 0x1f1419784e30b32 0x91c1c683910212)) (q (w 0x11c2040c36b05aa 0x12943bb811f0826 0x153c04082d90942 0xdac01c85c10042) (w 0x7b40ac81570132 0x86c017826b0032 0x79c15b82e10432 0x1c0c2a7401986d6)))) (q (q (q (w 0x860aa81b3025a 0x20606c838b01a9 0x8bc1068033049a 0x1e410882d50bce) (w 0x9c00681ed0a9e 0x15ac2b3856f0ac2 0x15e414e80bd052e 0x834040400d853e)) (q (w 0x4b4009801104aa 0x340ad813f002e 0x11c412b8413061a 0xa743bb8021017a) (w 0xdac2508297053e 0x163c2b585790ab2 0xe42e085630b12 0x42419784e2801b))) (q (q (w 0x4741c683910956 0x59c0ad854f048e 0xb6404c81eb0042 0x158c2c4800d05b6) (w 0x86410d821704d6 0xcf2006c36b03ce 0x461c68391020a 0x1142a780170fcd)) (q (w 0x96400b855a8043 0x16bc22b87e704ae 0x1ddc01085bb08e2 0x1a0c16d84a1053e) (w 0xa4c02281eb027a 0xb8427f8219001a 0x11c2006c36b056e 0x9b43f540218812))))) (q (q (q (q (w 0x1704010877709c6 0x3401780190072 0xdac17082190436 0x3f408487a0801b) (w 0x16b4008401986d6 0x1024136829d0aae 0xe34249868305b6 0x6bc14681eb0922)) (q (w 0xdac00680190526 0xadc27f82190436 0xadc15c400d880a 0x210c325400d801a) (w 0xe3406684090506 0x188c3e885af0afe 0x4626d836b0662 0xa0c04b88650c95))) (q (q (w 0x115c1c684090212 0x86c1b5857f071e 0x1f942fb40198432 0x1eba010c00d06d6) (w 0xb6c00c8089052a 0xbfc04b88550bd2 0x112426986550b9a 0xb4c26485f70ba6)) (q (w 0x66010800d06d6 0x17dc1b580110fc9 0x6400682190436 0x4622485d2801b) (w 0x6604482410e8d 0x22010c4d50a21 0x16641b94027854a 0xce17685f0805f)))) (q (q (q (w 0xdca03cc0f50631 0xb7440e8599012a 0x1342040c23910c2 0xbdc380409585ee) (w 0x1e7204cc7cb0bbe 0x90c24540bd85da 0xe8c23586bd076a 0x13e02781b0819b)) (q (w 0x18ca067c03b0a29 0x13c24540d187de 0x1d543de404f891a 0x3d60e586de81b3) (w 0x2e005801302b1 0xee207ec8470f79 0xa6c07e410580da 0x137c2d240fd894a))) (q (q (w 0xe8c23a410989ba 0x181a09fc3b50ec6 0x1942e34155810e 0x5760eb84b882b3) (w 0x7b4085807104b9 0x2ac0e382150426 0x10e412d4071815a 0xdba0c1c8230a06)) (q (w 0x13ac2f641af8432 0x97c11a41b38a6a 0x79e208840e8397 0x7ae15082ed0595) (w 0x83621683f30ef1 0x1ac2108c0870f11 0x75c0b9422f8206 0x1b540d8417389f2)))))) (q (q (q (q (q (w 0x8d627686fe83af 0x90e0d584310925 0x1a1a12bc4370915 0x15c404d4259835a) (w 0x436086811084bb 0x44601d83550d31 0x97e14c83230565 0x10a41fc8225036d)) (q (w 0xda42cc41b7887a 0xdbc23985390b76 0xe8c02a83cd032e 0x6560cc819480ab) (w 0xacc14d82990c31 0x9b618e82b28333 0x5e60bf81790d11 0x1e62140c3050721))) (q (q (w 0xa041c9428d86ce 0xa4e17686308503 0x94129804d0159 0x136c1948884809b) (w 0xfac21a82e6815b 0x4fc246425388d6 0xa7617485da827f 0x25c0a1814500ad)) (q (w 0x15e11c86d50f0a 0x18cc31483ab0d89 0xccc1d241438282 0xfd403a82a580da) (w 0xa5c35282b30e7e 0x3f415942b7844a 0xae61fe82250ffa 0xb4e25f82f309a1)))) (q (q (q (w 0x173216cc4350919 0x1f8c2e942db82c2 0x1440b085cd0032 0xec32d42e18bee) (w 0xc3625f85ea85d3 0x122a18ac6210bb5 0x145a0c9c4930326 0x11442ed4317869a)) (q (w 0x143219ac49d0647 0x14aa19ec22b0dd2 0x1fba1b4c53b06f6 0x15041a880e50cee) (w 0x3921b5c5410cea 0x176a067c0cf046a 0x64436242e785ce 0x29c052800b0eb6))) (q (q (w 0xdb61f285ee814b 0x18a41df81490039 0xdb42e6814107de 0xdce33685da803b) (w 0xf0c321886f0c95 0x5c12782850e02 0x15642ed81430b3a 0xea40498149034e)) (q (w 0x18a4014809f0d26 0x504011836d01a2 0x7600e83ef0b9a 0x122432583250a05) (w 0x50c00b8255050a 0x29405781a70216 0xea4014809f0d26 0x8c049849f0756))))) (q (q (q (q (w 0x5041f7862901a2 0xe601c858a814b 0x12c34e800b0bc9 0x1a4c0a480390097) (w 0x644049814107de 0xeac01cc141013e 0xfbc2e7862901a2 0x2941b683ad0282)) (q (w 0x50a00ec5cd003a 0xe402586b5002e 0x1a4c014836d075a 0xeac04f81910292) (w 0x52c00e85cf01a2 0x5041f786290b9a 0x762d48010802f 0x19f420f845b05cd))) (q (q (w 0x12e03d87468073 0x1a404382bb0bd1 0x74c1e281e3043e 0xe428b831b0096) (w 0x5c00e85f70076 0x34424f83ef07ca 0x18841b6401d86da 0xa2430b40398bb6)) (q (w 0xe41b685f307de 0x12e0d581808073 0x2142f487390ba5 0x240e981e3010e) (w 0x16c06884a5002e 0x5041f7862900ba 0x50400b80a30aaa 0x4b406883ab094e)))) (q (q (q (w 0x17ca02dc3830072 0x87410285f701be 0x12c1b6862901da 0x644023801d0072) (w 0xfbc0a0805b02ae 0xcbc196820e8097 0x96c399824504de 0x12c14682170a42)) (q (w 0x5f40ff855d0b22 0x55c023819102fe 0x7401c86bf00b6 0x50431480ed07a6) (w 0x3441d4849f07de 0x15440228558803b 0x176a01cc16702b6 0x19bc2fc404590e6))) (q (q (w 0x8e41e940478bd2 0x12e2f5814107de 0x190428a83410e45 0x17617a82e280b7) (w 0x12c17a837b05c5 0x12a049c017003a 0x5e00b801d00ba 0x34424f85210bf1)) (q (w 0x5e00b83630126 0xa5c3ca83c90955 0xda429585eb06c6 0x96a00ec4650a76) (w 0x12e14c883d0aee 0x1762e980850e35 0x742f940938c5a 0x7627081c70cf6))))))) (q (q (q (q (q (q (w 0x7d42e9800103c9 0x18b4049801d0a7e 0x7600b81510992 0xbb4261837b05c9) (w 0x25c2f485eb0542 0x102419c819a8127 0x81c0b785050a0e 0x24c2e6409f89c2)) (q (w 0x5040e381ed011a 0x22049c01d0cf6 0xbe41a7862f0482 0x12aa052c5e90ba6) (w 0x26c1e880d185aa 0x161409c8003023a 0x96c0ab81670ae2 0x14fc06984870b32))) (q (q (w 0x27c34785050f5a 0x28c052820702de 0xfbc270801d0126 0x7b410b8213002e) (w 0x7da001c1c70282 0x80c0bb8437016a 0xe8c0688730803b 0x12404d801d0272)) (q (w 0x152c3b585710b02 0x5040f685510a9e 0x6cc2fb401d838e 0x3fc2fb40498bd2) (w 0xdec3cb85ea8127 0x24c29583630092 0xc10b801708ca 0xa2414040038cf6)))) (q (q (q (w 0x119c011860d0c96 0x13943a681030282 0x17dc04b84eb0bd6 0xfbc0e685cd0cf6) (w 0x85c109801708ca 0x71c10a814103da 0x115a011c0110006 0x15cc0ff85b306ea)) (q (w 0xfc15a883d0aea 0x6a43b540498d72 0x4b409385510072 0xbc40234039842a) (w 0x17a411f83830bd6 0x71c0f6808d042e 0x11e01181410006 0xe43b581650aa1))) (q (q (w 0x13a4185403988ae 0xa1c06587170096 0x12e195838f071a 0x12c1b1882d0a5d) (w 0x119433185f308ce 0x72025c4eb00d2 0x56c2f382d70f6a 0x119c0d585eb02ae)) (q (w 0x14ac297874d0986 0x7b410b846506c6 0xe42758141038e 0x3d42fb804b0bb6) (w 0x11c19580490016 0x85c1098017039a 0xc0e3821503da 0x8c05183ef0282))))) (q (q (q (q (w 0x1ec2001c0110cf6 0x5ac2ed400b86ce 0x8e17485da803b 0x176a01cc18b0bb5) (w 0x8943de40478ce2 0x12e27881fa8093 0x24e19485690fed 0x176a04fc1bd0bb5)) (q (w 0x11542ed40a588b6 0x32e0c785da816b 0x176a068c45f0bb5 0x6342ed4037806e) (w 0x37e0b685da81a7 0x176a076c17508c5 0x5d4230410b8896 0x49e0b885da823b))) (q (q (w 0x176a01ac0350bb5 0x5d419d412d8b46 0x50622e85da8273 0x176a0a1c1c10bb5) (w 0x8042ed41498b56 0x55e32185da8297 0x151a0adc17510f9 0x5d443c416582ea)) (q (w 0x5ae1a385da82cf 0x176a0b6c8070bb5 0x1bc42ed416f8376 0x5d63f485da82e3) (w 0x176a0bbc84d0bb5 0x4442ed417d83f2 0x16e02d85da8223 0x5fe13c827d0591)))) (q (q (q (w 0x4561e181150c21 0x9e413d80df01a5 0xb243eb826309fa 0xb243c581cb0966) (w 0x17bc21686250966 0x13642f482f7022a 0x22417b82ca81a7 0x5a208ac359069e)) (q (w 0x17bc0b885e30fc2 0x4541ef82c3008a 0x11636682a3096e 0x45631680010ba5) (w 0x532022c0450971 0x18c004414d8cf6 0xefc27d816c80c7 0x14642f780630972))) (q (q (w 0x74400085d30e6e 0x1b4c15785f902c2 0x178c028814d0996 0x18e38385f70cf6) (w 0x77426580d30089 0x17e42fb80630bd2 0x14433d85e303a2 0x18e04a80458e0e)) (q (w 0x394276810b1105 0x11426840958802 0x26415b85ee81a7 0x17a406982f30bd6) (w 0x175416d805100c6 0x11404a85f703e2 0x12f43e5830c808b 0x7c416d85d5008a)))))) (q (q (q (q (q (w 0x18e32b8610808b 0x187a022c0450299 0x173204ac0451002 0x17aa04ac09503e6) (w 0x1c042f782b705a6 0x14415780451002 0x17a204ac0950bee 0x146c4008095018e)) (q (w 0xf7c3694095808a 0x254357805a8133 0x11602288010a36 0x16e20f842d0b19) (w 0x12e204ac0830e89 0x19ec2f140c7804e 0xfa4436860a81a7 0xbbc15f85eb047a))) (q (q (w 0x14424285f9099a 0x5a60818636829b 0x5340b4830d09a1 0x17dc2428331070e) (w 0x174c2fc805105b6 0x7443c186d303ba 0x193a069c04501a6 0x160c013800903aa)) (q (w 0x19dc28982730996 0x34c1a2835d06ae 0x74c16084b8804f 0x144c26580270ca2) (w 0xd141ab835d0cee 0x1842013c27301a6 0x18d20a6c16b09e2 0x132c0be814d09de)))) (q (q (q (w 0x34c013840104e6 0x5340ed8786829b 0x9cc0138401099e 0x642e9402781a6) (w 0x2c417080448033 0x42c2c140b1804e 0xb8401385310c82 0x1a9a013c0450162)) (q (w 0x1d9203ac22d00ea 0x1d24013808b0c9a 0x2c616d870f0146 0x175416d80010e15) (w 0x7c43a480450bd2 0xad2000c0270162 0x122013c29b00de 0x17b42f4404587f6))) (q (q (w 0x2c624280508093 0xbf2069c2090db5 0x5361d0839f06ee 0x4bc21d82090d2d) (w 0x144c30886ae82d3 0x164c12d416b816a 0x3bc017416d8416 0x5f627385be82e3)) (q (w 0x6061f987210ff1 0xb720c5c21f0b6d 0x15742dc417182e2 0x37e06f8124831b) (w 0x5aa092c2070ccd 0x4c407e416b82ea 0x24e19480930566 0x181a07ec1110ba5))))) (q (q (q (q (w 0x44604382f9069a 0x13a0bac34f0ba5 0x1d5a0c7c19501e2 0x43c2e94191886a) (w 0x19dc1ae8512821f 0x65620083510682 0x174a06ec0dd0bf1 0x66e03480850d52)) (q (w 0x220d3c1b70385 0xa2c0d741a98e2a 0x22604485d28357 0x17d4008c0110ba9) (w 0x4e609c85f2835f 0xf1c1da81330345 0x8f20d1c3a307c2 0x6ce31d8673098a))) (q (q (w 0x3cc03081eb0141 0x2861a5868c80c3 0x3ce1bb81590631 0x10720acc3490ba5) (w 0x100c2f941218242 0x3a607485d2836f 0xa8c17c833f0595 0x36c04a80088377)) (q (w 0x2e18e800a81b7 0x17e20dec37b0bf1 0x172400241c18a76 0x45c0b783a3076e) (w 0x5da002c15107e6 0xde42fc417786ae 0x43608685d28397 0x74e258865503c1)))) (q (q (q (w 0xcd20edc2f905a1 0x12c40f441eb813e 0x7ce14c826c83d3 0x1ad20fcc3f70485) (w 0xccc19e41ff87fe 0x1561f180548403 0x17e2101c4f70bf1 0x13cc2fc42058986)) (q (w 0x8b627a85f8841f 0x17e2120c4c10bf1 0x148c2fc42438a66 0x9b623d85f8849f) (w 0x17e213cc4790bf1 0xe042fc427b88fa 0xa1e23f85f8850b 0x17e214cc37f0bf1))) (q (q (w 0x149c2fc429b8a56 0xafe29485f8856f 0x17e2160c5250bf1 0x146c24042c38a5e) (w 0xb4628d84828593 0x1512169c51b098d 0x146c2a442d58a36 0x30606085d285af)) (q (w 0x174a061c0c30ba5 0x3142e940bf817e 0xde01b85d2818b 0x174a042c0850ba5) (w 0xd6c2e9407f80fe 0x38607085d285c3 0x174a01ac0350ba5 0xd4c2e942e38686)))))))) (q (q (q (q (q (q (q (w 0xb9e1aa85d285cb 0x22a071c0e30ba5 0x324089408b8192 0x326064835e8227) (w 0x119413683a30311 0x8e4434808085d3 0x67c3e682c88103 0x12f405883db0dae)) (q (w 0x29e0538250833f 0x2222128c15904c5 0x1fc00442c98412 0x17bc0ad871e80ff) (w 0xbce00080510f1e 0x77403f81d50115 0xabc17981f1036a 0x32a045c74902c2))) (q (q (w 0xc6c2004161806e 0x52e060814a836b 0x9420eec4650535 0x30400441f184c2) (w 0x98639282ac84a3 0x1f2c15e871507a9 0xb1417785eb047a 0x1abc25d808b0bd2)) (q (w 0xab616d82610baa 0x2c409c872b05b5 0x9840ad85d500a2 0x142130c2ad0002) (w 0x17bc16d80010bba 0xab40ec8062855b 0xaf438942ad84c2 0xbdc2f583e9097a)))) (q (q (q (w 0x14415682c505de 0x986130808b0bd2 0x5fe150817f1095 0x1f2c3c2802d0ba9) (w 0xbbc2f582fb0b9a 0x142016c08b0bd2 0x16e13085f700b6 0x764091c12303c1)) (q (w 0x17141ed80090106 0x8f405881b70baa 0x12f404585e905de 0x16c24541d9805a) (w 0x76402882f70512 0xb425e86d708ca 0x22c2f482ef047a 0x98c187885e805b))) (q (q (w 0xb40e8886d0d0a 0x184404585e90542 0x67c11e82a10142 0x1b3c2f785df1006) (w 0x4e4016808b0bd2 0xb6c01480010162 0x14421a86e4805b 0x2c409c82610bee)) (q (w 0x5d2016c02d0002 0x1b6202dc31b02d2 0xb2045c5eb00d2 0x1d2a016c0b1036e) (w 0xfac00080b10272 0xb6c016802900a2 0x12ec12984bc805b 0x9842fb8051005a))))) (q (q (q (q (w 0x1c442ea40018002 0x49c0fd40018002 0xbb40de85c6805b 0x85c09f40a18542) (w 0x3d4105821302a6 0x6040f7865502b6 0x16ec10683710b9a 0x166425283a50b26)) (q (w 0xed40e1801304b6 0x80439f83bb0ec6 0x17d421683f9039e 0x49e2f782250002) (w 0x17cc09cc36b0bed 0x14e0298290827f 0x861a280210d15 0xcbc018822304dd))) (q (q (w 0x3e403c4031887a 0x8b4107826280f3 0x54e12082b681f3 0x178a0b4c0b10be9) (w 0x1f3c2f140f781ee 0xc3c188850b040e 0x107c18d836b06c2 0xb8c131418184fa)) (q (w 0x60620b827d0302 0x17da0cfc33f04c5 0x9f41b5819f0302 0x8141494181882e) (w 0xa7c05b41b7837a 0x11cc09985bd0aa2 0x6243448119032e 0x6dc2ff86130472)))) (q (q (q (w 0x12140a9823f0746 0x7040b4841f06d6 0x88c0b8881c816f 0x82431341718472) (w 0x101c20c8417016e 0x5d41b5827d01da 0x2dc4458604816f 0x5d41b5841f0636)) (q (w 0x137426f8170816f 0x2dc0a440ed8942 0x81416040b7867e 0x1dcc2f44149837a) (w 0x17a20b8c41f0636 0x5c605b8171044a 0xfb413680f902a5 0x7040b4827d02e2))) (q (q (w 0x54e0e0815282e3 0x54c3cb83630535 0x17ec0e081490bfa 0x9f40b880f9016e) (w 0xcfc2f440b78302 0x9f405b844104c6 0x1c0f3802e81f3 0x1b2c373818901de)) (q (w 0x54037881d0442 0x1ae414b852d0472 0x3740a4888b0bfe 0xdac181830f05c6) (w 0xc8c0e0841f0636 0x5a407c8181016e 0x2dc220827d04c6 0xc6c2bf8138800f)))))) (q (q (q (q (q (w 0x8ca00ac007083e 0x224366402f858e 0x2de04486d280df 0x1bc167882501d1) (w 0x46a037c1750112 0x5d430340dd8112 0x2d416b40ef8112 0x1e44085826281f3)) (q (w 0x42e27881771042 0xb2c412839701d1 0x42a09cc6cd059e 0x5fa07cc81b01f2) (w 0x740fd410b85da 0x83c09083dc82a7 0xc2090c241050e 0x2fc0fe40318506))) (q (q (w 0x5a6121816a817f 0x2fa0a9c20302a5 0xd8c0ee40bf8406 0x35a0b5c2df0f36) (w 0x15f405780670086 0xad43ac825b0202 0x108c21985370642 0x10e19b80730afe)) (q (w 0x19e1f3846b05b1 0x2da021c62d0085 0x5d409c40d78412 0x7440a941398112) (w 0x119400b826c82a7 0x21c17c885a82e3 0x606173851482ff 0xa1a068c0d102c1)))) (q (q (q (w 0x5b200bc465002e 0x208c11584df09c2 0x17a20b0c7a50a06 0x49c2f9416d824e) (w 0x54c05f8040839f 0x2fe10181428083 0xe9c2a685810269 0xeec1da87630026)) (q (w 0x4e11283f90ff6 0x60209ac0010be9 0x142a0a9c6af01fe 0x1bf409a416182c2) (w 0x223c2f541d980ba 0x37626480dc83bb 0xa6a0ecc1d90ba9 0x17a409a81cf02e2))) (q (q (w 0xcdc2f781dd037a 0x73a0b8c1d90bd2 0x17a40b881cf8382 0x83c00b814882e3) (w 0x4d42d8834b04c6 0x178a00bc0870376 0x1b4c07b41bb840e 0x48207bc5ef085a)) (q (w 0x542f5823d101e 0xd2c0cf80f70be6 0x5c400b80870636 0x55200ac5ef03b2) (w 0x560b8801505f2 0x17cc07b831b0c0d 0xbe404380150382 0xae200ac1d902e2))))) (q (q (q (q (w 0x10342f14017866e 0x10b4000814f01ef 0x76400a81718be6 0x1ffc2f1419f8bde) (w 0xa436c807100d2 0x7d404b853d012e 0x542f585cd0002 0x9e40a4407183b2)) (q (w 0x16408941dd841e 0x8b419f8079073a 0xbb414781dd04c6 0x1660de80a10542) (w 0x5c2f4819f00e2 0x17bc00a85cd03b2 0x5c0e08170802f 0x562f781d9002a))) (q (q (w 0x654218812f0d55 0x1241b585f301fe 0x542fb86af01fe 0xce432540158bde) (w 0xce44384017824a 0x1c624c81da8093 0x1b4a00ac0150ba9 0x178a03cc14300fe)) (q (w 0x44e10184b5022a 0x1fc08a80bf0bc5 0x21432a81e4817f 0x1cfc1998012822b) (w 0x4e11283f90ee6 0x8140de8113057d 0x4c280852d0bd6 0x17a4112813502a2)))) (q (q (q (w 0x1060e880408227 0x7dc42885cb0171 0x178c27081c7042a 0x15ec0b180350082) (w 0x10e42ab80390196 0x4c39f841f084e 0x4542e682250226 0x19742f4813502a2)) (q (w 0x73c00a85ef02da 0x46412e40b98bd2 0x1dc15881370b32 0x9c21384390952) (w 0x4c15982bb04be 0xcdc112852d0146 0xaea089c13507f2 0x89408985cd00e6))) (q (q (w 0x17bc089c33702a2 0x17a405c8015024b 0x4de11288568173 0x4ec14d822707b1) (w 0x12c41ca82be82e3 0x78c0378139096a 0x1be05c80ef0112 0x54417c865510b9)) (q (w 0x220cfc0150273 0x80c0e7c8810286 0x10b40a781d98bc6 0x71c0b886f4829f) (w 0x17ac174809703b2 0x70402c823d026a 0x67c2e6814f0be6 0x1be03780b90bde))))))) (q (q (q (q (q (q (w 0x2e62fb80ff0329 0x4ec07a406f80de 0xccc0e983a50036 0x1fec39f86ad076a) (w 0x4cc0f78773010a 0x4d41fc82251076 0x6e2f7843b02a2 0x17bc00d8337034d)) (q (w 0x6e00a806f026a 0x17cc21881c302a5 0x4d400d85f706d6 0x6e2f4806f0bde) (w 0x9b423b849b04c5 0x7bc00a40f58482 0x5c40bf801a82e3 0xed409982a48037))) (q (q (w 0x1cfc41d87fb0ee6 0x5c611283f90876 0x3fc30e80730301 0x4d40b885f70d5e) (w 0x1bc00d85cd0bd2 0x1b4c0b2417f8bde 0x1bc0bf808902cb 0x6e411c80f48303)) (q (w 0xd8c14c81cb05be 0x4d411e82e90536 0x60207ac5eb012e 0x5d60bf81750e12) (w 0x5d60ba80ff0301 0x3b437a8249028d 0x2f409585870bd6 0x128c34a81090636)))) (q (q (q (w 0x1a3c024850b043e 0x10ec09a83f3041a 0x16407a40498412 0x17bc2fb80490be6) (w 0x1734037801502a2 0x1660ba817f0036 0x16435785ed02fd 0x17dc02485f280b3)) (q (w 0x5d402c80ff0382 0x540a885ef02fe 0x5600d85cd00de 0x6f405080610739) (w 0x16c038401b85da 0x112024c43b025e 0xfec10080270496 0x4d42ea85f7066e))) (q (q (w 0x17bc2f48001035e 0x17343be801480b3 0x16400081af0bee 0x6bc0e680f680b3) (w 0x16405180150002 0x1742e640598bee 0x14540ce851280b7 0x17635785f30e9a)) (q (w 0x1d0a030c32b079d 0x15440e183b303e6 0x9c12580610252 0x5a42f983fb0656) (w 0x17bc06d85e9026a 0x16c2e68059002a 0xcac0d3813480c3 0x17bc00a805b00c2))))) (q (q (q (q (w 0x842da851280b7 0xfec35781850e9a 0x1640ad85ef026a 0x18402d85e9010e) (w 0x28c39340218b9a 0x5641ae40598992 0x4d202dc5150a26 0x17a4350802100b2)) (q (w 0x1a72030c021002a 0x1be081811b00d2 0x28c264806101ba 0x8609a8021002a) (w 0x17a428987910b69 0x8601085d480c3 0x17dc1948655026d 0x1954108407182a2))) (q (q (w 0x5442e680710bd2 0x1efc11d80a680e3 0x4642cd820503da 0xec42cc85eb052a) (w 0x1cfc29682b30332 0x212435181df0602 0x8040518001044a 0x4d42f483291046)) (q (w 0xd402085e3038e 0xca40b0841f0196 0xd61f885e90cba 0x40c039832910a5) (w 0x842f48127006a 0x6201ac0150bde 0x840388035029e 0x1062fb85ef002a)))) (q (q (q (w 0x194c145824700a9 0x24034816f015e 0x208c2f188810da6 0x40c0e687a90fbe) (w 0xd402080190662 0x542f785f700e2 0x8ac3b940358042 0x1562f085cc8083)) (q (w 0x1d0c0c940718042 0x9411d856d0b3a 0xa240f981ff049a 0x28609a83f3044a) (w 0x108421780250c95 0x89435681f303fe 0x85405083a30c1e 0xfcc35780790bc6))) (q (q (w 0x7c436840a1826a 0xb0c2328287009e 0x1d7a053c6af0482 0x107c0d88517020e) (w 0x29c1e5804f0922 0x1b9c109817d0e2e 0xa5c37a836306ca 0x85405086f9012e)) (q (w 0x54403c85e3038e 0x1fb409a83f30d5e 0x5401a802100e2 0x64c0eb40a18bde) (w 0xbac11b82150926 0x19614480a300ca 0xa142cb80c50bc6 0xb8428b841f06ba)))))) (q (q (q (q (q (w 0xa8412086af02a2 0x2660b78098814f 0x107c1ae80650b2d 0x1e8418d83630a2e) (w 0x178c032c2a10d62 0x90435781510132 0x4d41f980a70206 0x17a42f780350042)) (q (w 0x29e00a80710142 0xd7415182ff0efd 0x1abc17081770a2e 0xd405085e90002) (w 0x5403880a70146 0x13c2c186d081bb 0x4ec1eb8465050e 0x71410a86f50426))) (q (q (w 0x1a404c81e30bc6 0xfcc35781510ba2 0x37409a85eb0482 0xd401085ef014e) (w 0x5403880a10bd2 0x87c044868a814f 0x145c20f835d076a 0x17a41f986af05c2)) (q (w 0x29c1d180350142 0x1206ec5ef026a 0x2a428b808f083e 0x2401680690b06) (w 0x4d444086d303a2 0x5441028064800b 0x15c2f5402d8d5e 0x8400285e3005a)))) (q (q (q (w 0x17a41f980350d5e 0x1c405381030142 0x3742f78135002a 0x140b485f2800b) (w 0x17840104005806a 0xd63458262805b 0x19601081510229 0x17a42fb81710b99)) (q (w 0x10ec408882e80e3 0x17dc03280710112 0x19609a80050bde 0x1d8c03683270c31) (w 0x89433581f30ee6 0x10c438f812b0266 0x1400a85ef07e6 0x17401685cd026a))) (q (q (w 0x62c1da406580ca 0x642f440718746 0x1b72032c0650143 0x182053c43b0412) (w 0x90c35785cd0fda 0x5405385f70be6 0x17bc0028065005a 0x21c091815e805b)) (q (w 0x2cc06a406183de 0xa04114864b00d6 0x5ec03085cd0206 0x17a423381a102f2) (w 0x96424584930326 0x4ac01883b50d5a 0x10c41fc83a30d12 0xc614481350bde))))) (q (q (q (q (w 0x122c1b184650585 0xa2421883f90722 0x17842e681030482 0x17da030c6af026a) (w 0xb40188061070a 0x17bc010800500ca 0xcac0d34005802a 0x861128092802b)) (q (w 0xb6193843d0081 0x16c2018c0ad0bdd 0x19fc2ea404185c2 0x1042f485ef0bc2) (w 0x206c18d884880c3 0x18420f82170bc6 0x342f580410bd2 0x17dc2e685e102b6))) (q (q (w 0x10600283130bde 0x18642bd80bb00bd 0xc74082405f8aae 0x89401680750d66) (w 0x1862f783f91092 0x85c3fd842900bd 0x86c034803f091e 0x4cc41f80050bde)) (q (w 0x142f780610256 0x17bc32c8070807f 0x186262871280bf 0xb8415083f900be) (w 0x17ac01f85e90112 0x17dc00285ef001a 0xc401fc3130082 0x1b4c0b34031800a)))) (q (q (q (w 0x22427f81648083 0xc6018803f0bd2 0xc418980150bdd 0xa841788644802b) (w 0x17bc00685eb0cca 0xfe1898087000a 0x342f582a100c1 0xfc030c00500bf)) (q (w 0x17a42fb85cd02b6 0xfe02a80150626 0x3c2a7802504d5 0x2404781170346) (w 0x1a404180a9015e 0x40c2f7831f0bd2 0x3e002883f000a 0x7442788639018d))) (q (q (w 0x3c26282170bc6 0xc4c00685eb0542 0x542f48031007e 0x17ba007c0050bee) (w 0x3e018800f014e 0x4fa00ac2a90139 0x34c08a4031801e 0xc400284db0bde)) (q (w 0xfc2cf85e8807f 0x1242f4403f82a2 0xfe40ad85d51026 0x3c2fa85cd007e) (w 0x2c42f780310876 0xc40b885ee801f 0x3e05885f5001e 0x13fc04480410cd1)))))))))) (q (q (w 0x17bc01880050bd2 0xc4002800f030e 0xaa007c5f30bde 0x186412a855f00da) (w 0x1fec09581330b4a 0x204c005802d044a 0x122c23481f904b2 0x39c14485ef0862)) (q (w 0x3c0028485026a 0xb623787188057 0xc605e87a30065 0x1a04015805f0bd1) (w 0x4d400785ef0862 0x15c0050bee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,249),(1,66527366176809),(2,1867902),(3,1085497817156272224),(5,572019281593327701),(6,69827109331031),(7,15301738541),(8,11275280412),(9,37783396461467290218889256),(10,7932901677101443350675),(11,309517049676244527334425862160),(12,1744924),(13,77379369991119727458500704),(14,102816082649132),(16,4612154448320481894441),(17,140754468773932),(19,50583239368723),(21,125352647860269),(22,4685981958661502001197),(23,121509726691477),(24,619036518495828219850516111456),(25,9224362946984592326752),(26,9335106460721517985940),(27,112709404557340),(28,129754184630316),(29,16980599013),(33,4686036006803758882841),(34,309521583554013561899165302788),(35,1062952328209129516),(37,139100771729578),(38,468412845831405585),(39,279807698323500464003736731678),(40,2039920),(41,114912656466017),(43,4169432591650964299801),(44,92367097135129),(45,1153060609605337116),(46,139096677548060),(48,9335079439118182957153),(49,1507455),(51,38388007003780587916230701),(55,74959599606716247667089433),(60,137451503190044),(61,10872889493),(62,7933059316282608001171),(63,10872856604),(64,20937633103420299190400785870915993625),(66,10268876828),(68,14295408668),(69,117657743597576),(72,46734680629268),(74,1745043),(76,959369536309346348),(77,10256777042040805589010),(79,132503030800428),(80,688156),(82,139104127590444),(90,139104396091436),(91,14295719964),(92,69277554835500),(94,990910129817288800),(95,5497697256243676413980),(96,102814740275228),(97,120406926319644),(98,120409073868828),(100,9298154428527721324573),(101,129754184384556),(102,4685981960860727042149),(103,140754468773984),(104,1139523417478103068),(107,959369533356220461),(108,20771662145633013182162759648620650500),(109,1745049),(111,842270997994561580),(112,121506035245084),(113,990879889287708700),(114,139103926198368),(115,131956697145449),(116,990879888884989980),(119,118761550774300),(121,619036518643415742070060679264),(124,626472621396745288073482084396),(126,1139536606248927260),(127,141304223744096),(133,8744783632614077145184),(134,95668316930076),(135,88520954478620),(136,139102516355168),(137,6235562502398291574813),(142,9298240007368015970349),(144,8707921657566266900582),(146,8412476474673762500637),(147,125352715100245),(150,981896881503559724),(154,120),(156,1026937824371482720),(159,8322416736),(160,125908377247788),(161,137451504164908),(164,9445858996502446194784),(165,8670811985640207777820),(166,5192910943293313884733216637780064),(169,139096677416988),(170,120960776315033),(171,15772459052),(174,1126035160867233955),(179,138550947848237),(181,77375901503273833922609174),(182,125358553669745),(183,842266049990410284),(185,15772115107),(193,15053106181177403474010),(194,544997684097163305),(196,544996034964373591),(198,192967377928208),(199,2292184664666116057853480571076648),(200,4686036006804564647981),(204,32039928803544990019239940),(205,689132663382745173),(212,137455463973010),(213,4685950429615417335884),(217,130853226438758),(218,140754467659820),(219,968391031161602144),(221,102262970490909),(222,122609975935072),(223,563017030879158357),(224,141303418437728),(225,544994935318421533),(230,68725986779165),(231,137453249191980),(244,972895730301034648),(245,9445818459157528125484),(248,139103926198300),(249,53332421550148),(257,16845856894),(258,16577650814),(270,567485441973141520),(278,16846119038),(279,508960090381066265),(282,140754468823269),(287,1630311),(288,16576921702),(293,31435797966661145585754117),(295,141304090452094),(296,102815210102812),(299,4169459613797343404077),(306,137455464013971),(307,508960090381066257),(310,132507191197798),(313,1745080),(317,132507191599230),(319,139105067048988),(323,131407411134566),(326,69826371133531),(328,114912656490593),(334,132506520682540),(341,1031393040654630941),(348,4612140932572991791129),(356,562996685685628953),(360,1076488965479981159),(361,1117028511636250727),(362,1157563659343356001),(363,1157561459783229537),(368,139103053717532),(369,121510732496924),(370,121509792972828),(371,139103052759068),(374,119311441764448),(380,119311307055200),(384,1117012018827821153),(388,15052975561944064507934),(394,16175112236),(395,1139548160517644384),(400,68725584338964),(401,132507057823788),(422,139103053717600),(430,139104127500332),(437,16980516960),(439,38387305919409498479771664),(441,16980418604),(450,563012082338209821),(460,4169432591649823121453),(495,14295515285),(512,140754468700204),(525,9335137998013805756587),(545,1212562),(553,136350717378706),(566,8449171782444660269076),(599,105784551419031454325391380),(606,16712130662),(619,53332018438169),(625,4686026979260921790480),(646,563017030409297997),(647,572025879400914973),(652,4686036006804833083421),(667,17044376592404),(671,68727060521005),(673,562996686692261908),(679,216056316706820),(681,1697253593662491852804),(684,217706389553168),(686,224853215133712),(690,215507366297616),(703,69827377856604),(705,139103926198485),(707,3252519),(713,3350845),(716,216061149134924),(719,14295572633),(720,137455464046805),(728,120960709206169),(743,2550341651),(748,118781131209727867397775396),(752,1384601),(768,16175161573),(769,139103993372868),(771,120960776315028),(772,797228950245154852),(775,508963939410526255),(776,1523839),(781,16980517093),(789,138004414431419),(798,4612172453919408234516),(799,136905708183705),(805,3911115109377417396240),(808,1335444),(814,97318121373740),(815,436895897662758932),(826,140754468872412),(827,16980598988),(832,572019282331623521),(834,1126018118638256230),(839,563017031214735420),(845,17593863929873),(847,108308070047764),(848,436895895850819609),(849,55531511914516),(860,50583374045204),(864,13903901434783382189965316),(873,1532052),(875,135255903748198),(876,47830433693704),(880,69827377725500),(884,67626139820100),(885,563005485268770876),(893,563000536660934676),(896,1876180),(915,136350717378588),(918,8449171795641484419092),(926,139103993372892),(928,572024230469492830),(932,148),(934,141304223744112),(935,1053968221517553861),(936,3837377677625946963973),(942,572025878663045180),(948,125902470987836),(950,4612235519711112863829),(951,74357350594493037107789976),(957,1531925),(962,56630687612953),(975,74356907868128918665101461),(976,62128917299232),(980,563003286043729945),(989,56630687997977),(996,563009333223923732),(1006,16980074650),(1009,563012082338078745),(1014,454916894382858265),(1021,544994935318421524),(1032,68726724976685),(1035,572025878327173149),(1036,572025878662717469),(1037,139104060407995),(1047,1212474),(1055,1212543),(1076,508965588745117766),(1088,14295720083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x10c43fd8069107d 0x1409a85ef001e 0x17bc21880cc807f 0x1409a848501ce) (w 0x51c2e74041801e 0x15942ac854f0b0e 0x39c01685ee8093 0x3c0028135090a)) (q (w 0x9400f8048805b 0x242f581170db2 0x20c04480310a6e 0x178c41784f100d2) (w 0xfc2f4834d042e 0x17842e6802d0082 0x175401584310bee 0x17bc007848501ce))) (q (q (w 0x17bc0c28005026a 0x3a015c00f026a 0x178a016c02b02da 0xb429f868f01ae) (w 0xac26d800f0bde 0x38428b400f800a 0x135c06886770e92 0x17dc2e680b50196)) (q (w 0x1784007865d0be6 0x82a015c5e90baa 0x7cc0c182170b26 0x175411286eb0226) (w 0x1426d85ef001e 0xb7a016c02b0652 0x8e40c480970a3e 0x26430840318bd6)))) (q (q (q (w 0x73a01fc00f000a 0x8fc3b78611095a 0xfc1768005001e 0x17bc1d180308083) (w 0x10401f80050b9a 0x175409c80510bea 0x11ac0c787408083 0x10b426d800f0746)) (q (w 0x1462f7800507e6 0xfa02ac25101c5 0x10609a804100a2 0x14dc36080250091) (w 0xe8c0858030804b 0xd34308803f1036 0x173400285ef0bee 0xc609c81350082))) (q (q (w 0x175201fc1bb01dd 0x13e40a140318062 0x20c229404184c6 0xc40a88607010e) (w 0x1262fb834d0992 0x1324028c1f500c5 0x54402482f900bf 0x17a024c0050062)) (q (w 0xc4002805f82a2 0x1b84369803e80c7 0xc6c0438049000a 0x17a01fc06302aa) (w 0xc4002803f05f2 0xae42f74031826a 0xfe01885e9066e 0xfc2ea81250bd1))))) (q (q (q (q (w 0xfe00780310b9a 0x1842024c6110009 0x70c20f805f9036 0xc42f480050bde) (w 0x18c18d86a280c7 0xc42f480730bde 0x19610b800480c7 0x173401f80630bed)) (q (w 0x10e40138044807f 0xcdc2f783fb0496 0xcdc2bf80310bd2 0x1401885e9027e) (w 0x1428c85ee808b 0x1418d805e80c7 0x17bc112819880bf 0x58c0ea804a80d7))) (q (q (w 0x85c08f84430bc6 0x4a40e4813d00f6 0x142f78117074e 0x17c125806a8097) (w 0x12c20f842f0842 0x17bc1fd80630bee 0x17e03b87508097 0x1142f7804b0385)) (q (w 0x11601f80310bd2 0x114025c5e10ba9 0x13c403c403f807e 0xfc00785f70092) (w 0x43402a4045824e 0x11c01c807f003a 0x7420f8012803b 0x197418d82170bc6)))) (q (q (q (w 0x17542f78045027e 0x4e01f800f000a 0x178c00e82e30259 0xe40658037042e) (w 0x19740098503083e 0x1754022813f09b6 0x4e002803f001e 0x4c2e6815100b1)) (q (w 0x1fc02a401d807e 0x11c30480de808b 0xdc33b404783a2 0x15604280e90a2e) (w 0x38c1ae80c30011 0xb9c04280550ca2 0x74087800f0bee 0xecc06c4055807e))) (q (q (w 0x18e1fd81310762 0xb8c131814b0011 0x18c023804505ca 0x4c286810f07f6) (w 0x1542f7841f09b6 0x74400e803f001e 0x102009c0050092 0xdc0248045018a)) (q (w 0xc6c04280e901c6 0x43c00780130afe 0x1402a803f003a 0x4e09a80310bd2) (w 0x4c2f7876d0059 0x7600284db055e 0x17bc09a83fb0041 0x17dc00ec01d0026)))))) (q (q (q (q (q (w 0x4f40e4809a8043 0x4a42ec8570805b 0x16a016c3f3005a 0x3c16b85e309e2) (w 0x4d426480050026 0x860328021090a 0xb410d82190aa5 0x99c013800b001a)) (q (w 0xfcc010805f0656 0x17bc00281350026 0x16a005c5cd0096 0xb5c3f6840104fe) (w 0x132400e800f0bee 0x4d42f78013090a 0x52005c00b000a 0x178c22181d10182))) (q (q (w 0x17342f58217010a 0xac0a88059001a 0xabc09a80130016 0x1b4a00ac01d000a) (w 0x178c2f780130336 0x1a8400285cd042e 0xabc00e800b0056 0x284005c013002a)) (q (w 0x109c0d587a8802b 0x40c1c9857f04d2 0x17bc00a83310b9a 0x762fb8013000a) (w 0x160c10b80f90bc5 0x4c00284c90836 0x9d40294021801e 0x2d406580390042)))) (q (q (q (w 0x4c00785f30cba 0x8bc16b81b48043 0x540078021090a 0x1400985cd0992) (w 0x9ca007c01d0baa 0x1324007815103ea 0x110a007c00b0bd2 0xc442f181d100fa)) (q (w 0x4c2fb80c9039a 0xbc41668277002a 0x562d880870542 0x540308003105d) (w 0x21c00685eb0096 0xe0078013000a 0x4d4001800b0bd1 0x143a002c3150007))) (q (q (w 0x80c342400b886a 0xefc001400d83a2 0x22009c41f001f 0x184444085d502de) (w 0x540a88050802b 0x82428240158146 0x1d241df8089083e 0x5400ec00309b6)) (q (w 0x8640885e2802b 0x8c413682870239 0x9041df83c30dae 0x8b42d040278006) (w 0x9040a0815704c6 0x13843b4402b8006 0xb600181bb0bc6 0x6ca018c2ab0005))))) (q (q (q (q (w 0x24019801b049e 0x8c43a48083005e 0x28c01383c3047a 0x82401885d50006) (w 0xc10482aa8037 0x3404581e0804f 0x7d4014802d03a2 0x64015801b02a2)) (q (w 0xa006c0a3002a 0x342fb40158c02 0x6e13281a8801b 0x3600680db0b99) (w 0xc1e281210e9d 0xae22680028053 0xa016c3230005 0x8c4001402f8782))) (q (q (w 0xce22c80028063 0xa01bc44f0005 0x111c00140398786 0x10614e8002807f) (w 0xa022c72d0005 0x186c00140478e7a 0x12e0a080028093 0xa029c74f0005)) (q (w 0x180c001405586e6 0x16e380800280b3 0xa02fc1eb0005 0xec001406188da) (w 0x18e11a80028077 0xa011c0230005 0x33c0014065814a 0xe07e800280d7)))) (q (q (q (w 0x572006c0010019 0xb1c328406d89f6 0xec04a85170012 0x26032802f00ca) (w 0x12401d82d70a29 0x3c01f8053068a 0x3ca038c00d0072 0x14a03ac2a305da)) (q (w 0xec05e8075008e 0x7c0124077869a 0xf7c10c80ab022e 0x20bc04b80690112) (w 0x1440a885eb042e 0x3403880770b9a 0xfc2d08052803f 0x90401d800f0072))) (q (q (w 0x98a00fc01f001a 0x7a012c033007e 0x1c4088401f8002 0x6a028c00d003e) (w 0x3401d801b8542 0x98a038c0510482 0xec28b80470066 0xfe01f8120808f)) (q (w 0xa203bc03b0b41 0x14c04380350066 0x167c01f824100ee 0x34038823d003e) (w 0x12f431f400d80a2 0x3602d801f001a 0x6fa00fc06303e1 0x87c20f83290dd2))))))) (q (q (q (q (q (q (w 0x1bea014c039001e 0x1142a14033808a 0x16201ac3370f92 0x7c28a4039843e) (w 0xc6c023401f8076 0x1160488256807f 0x192c1b780eb0f41 0xe6421b8425035a)) (q (w 0xa3414486810922 0xc22023c00d08d6 0x6b407883050aba 0x19c3a0857f034a) (w 0x146006843509b6 0x632029c1010d35 0x11ac29084af0432 0xcc3e44059801a))) (q (q (w 0x16a019c1e300d2 0x25c0b54063816e 0x19e00683ed0472 0xf6148803d05a1) (w 0x27c0188015092e 0x34016805f0082 0x2064044883e8063 0x132427f82d50062)) (q (w 0x1bc0084031826a 0x4d426480310baa 0x1242fb40318b9a 0x12018c0310093) (w 0xc41b585f7003a 0x125c138803c803b 0xb4020809f00be 0x744019402d801a)))) (q (q (q (w 0xca427f875d02ce 0x742f48015005a 0x4d426484ff05aa 0x17543508010805b) (w 0x17a42e68135005a 0x7f2008c049003a 0x178c0e884fb018a 0xdc007402d842e)) (q (w 0xb600a802d04c6 0xcdc039869f0081 0x17a40168337102e 0x1214008813f0b9a) (w 0xb5c0114011803a 0xe09a84c90006 0x54410c8013009d 0xf9c26d852101e2))) (q (q (w 0x17cc23580030bee 0x1c9c00681350022 0x142001c1350992 0x3409a81910f76) (w 0x178c06287dc8027 0xb9c28b8217004a 0x17dc01d801f05ae 0x173400c85e90026)) (q (w 0x442f980030992 0xe415d4003826a 0x4e16b831b01ca 0x12c0a181730c55) (w 0x85c2f186d307be 0x145c0098022803b 0x10c2fb803b00ca 0x173400e85e900e6))))) (q (q (q (q (w 0x442f980030992 0x1d41694013826a 0x941ef82a300da 0x184410b8317105e) (w 0x11c1a6803b0992 0x2c2fb813507ce 0xc00980110be6 0x135c001400b801a)) (q (w 0x762e6800b0bd2 0x16424f860f09c5 0x11429b87bb00a6 0x17a42e6800300e6) (w 0x4c09a83e70016 0x7400885f308d6 0x142f94003801a 0x107c05b8020800b))) (q (q (w 0xb8433a400b801e 0x17da008c5f30e9a 0x1400180110016 0x17cc01380488017) (w 0x17d2005c0050016 0x6dc2f5800100ce 0xc00581c1047e 0x2e00685f30b9a)) (q (w 0x174008c0290bed 0xbc10f865e8027 0xb242fb802b00e6 0x1400585e90026) (w 0x4e2f980030b9a 0x9ec24a810d0299 0x1e00180070382 0x1c0a487bb0bd5)))) (q (q (q (w 0x3c01b8263045a 0x17a42e68001002a 0xc00981c10016 0x1592003c00d0be6) (w 0x3ec1e683d1032e 0x23405580a9048a 0xa54252859905d6 0xc8415a843f0856)) (q (w 0x8140de80530576 0xfb435c85eb0c7a 0x1c0398337047e 0x2c2f48013027e) (w 0x17d42e68003000a 0x17da002c00d0002 0x6a003c0090fc6 0xf9c02b85eb040a))) (q (q (w 0x3400085f50076 0x6400383850bee 0x1e2e680050006 0x15400380110bd1) (w 0x1f243bd85e28017 0x3e21a83290a7e 0xa54153803f0569 0x7a40f180690f3e)) (q (w 0xc0402b85eb040a 0x2c00785f7047e 0x173400283e70006 0x42fa80070bd2) (w 0x2fc3a44007801a 0x54c2fb80190bd2 0x18c2f1400b8006 0x54c2fb800b0a7e)))))) (q (q (q (w 0x2e00380050006 0x3e00180ff00d5 0xc1c07880170439 0x13416e82df028a) (w 0x3411c80970f0a 0x6dc2f5823910d2 0x1c2e68003047e 0x17dc00283e70016)) (q (w 0x3400085f50012 0x2c03980348013 0x2e42e680090bd2 0x17aa004c0070006) (w 0xf9c11f81b70102 0xce400680010bea 0x10d4282850b0942 0xc00785f70412))) (q (w 0x2c00380050b9a 0x1c00740018012 0x2c03980610bee 0x173400085e90012) (w 0x5b01b6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h31 h32 h44 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u36 := (R (R (R Z4067 u32 32) u96 96) u100 100)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1498 u94 94),Z2665,Z4146⟩,⟨Z473,(R u101 Z1941 101),(R Z2856 u103 103),Z473⟩,⟨Z769,(R Z2275 u100 100),Z3178,Z769⟩,⟨Z1094,Z2420,Z3488,Z1094⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1723 36),Z2754,(R u36 Z157 36)⟩,⟨(R (R Z544 u67 67) u91 91),(R u121 Z2093 121),(R u57 Z2924 57),(R (R Z544 u67 67) u91 91)⟩,⟨(R u65 Z849 65),Z2335,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z849 65)⟩,⟨Z1182,Z2487,Z3661,Z1182⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2780,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z631,Z2150,(R u121 Z3036 121),Z631⟩,⟨(R u27 Z926 27),Z2358,Z3304,(R u27 Z926 27)⟩,⟨Z1227,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3824,Z1227⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1901 101),Z2803,(R u65 Z415 65)⟩,⟨Z696,Z2217,(R u57 Z3112 57),Z696⟩,⟨(R (R Z1020 u82 82) u116 116),Z2380,Z3373,(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2649,Z4015,(R (R u90 (R Z1338 u82 82) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1520,(R u37 Z2703 37),Z4163⟩,⟨(R u90 Z485 90),(R u36 Z2028 36),Z2875,(R u90 Z485 90)⟩,⟨(R Z779 u32 32),(R u37 Z2294 37),(R (R Z3183 u58 58) u190 190),(R Z779 u32 32)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2439,Z3545,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u36 Z161 36),(R u36 Z1728 36),Z2760,(R u36 Z161 36)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u121 Z2106 121),(R u57 Z2928 57),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z868,Z2341,(R Z3260 u95 95),Z868⟩,⟨Z1194,(R u57 Z2499 57),Z3670,Z1194⟩⟩,⟨⟨(R u7 Z341 7),(R u36 Z1830 36),Z2786,(R u7 Z341 7)⟩,⟨Z652,(R Z2164 u122 122),Z3052,Z652⟩,⟨Z947,Z2365,(R Z3315 u96 96),Z947⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2606,Z3868,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z440,(R u37 Z1908 37),Z2808,Z440⟩,⟨(R Z704 u94 94),Z2221,(R u57 Z3124 57),(R Z704 u94 94)⟩,⟨Z1050,Z2386,Z3386,Z1050⟩,⟨(R u27 Z1355 27),(R u36 Z2653 36),(R (R Z4070 u32 32) u96 96),(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1526 u26 26) u32 32),(R u37 Z2714 37),(R u1 Z41 1)⟩,⟨Z497,(R (R Z2059 u100 100) u103 103),(R (R Z2884 u64 64) u184 184),Z497⟩,⟨Z799,(R u101 Z2311 101),(R Z3205 u122 122),Z799⟩,⟨(R u31 (R u7 Z1137 7) 31),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602,(R u31 (R u7 Z1137 7) 31)⟩⟩,⟨⟨Z267,Z1755,Z2766,Z267⟩,⟨Z573,Z2126,(R u121 Z2938 121),Z573⟩,⟨Z880,Z2345,Z3291,Z880⟩,⟨(R Z1203 u32 32),Z2548,Z3752,(R Z1203 u32 32)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2792,(R u71 Z362 71)⟩,⟨Z668,(R Z2169 u122 122),(R (R Z3099 u116 116) u122 122),Z668⟩,⟨Z970,Z2369,Z3321,Z970⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z2618 u59 59) u179 179),Z3959,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z451,(R u101 Z1932 101),(R Z2829 u39 39),Z451⟩,⟨(R u31 (R u7 Z725 7) 31),Z2253,(R u121 Z3138 121),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1058,(R Z2404 u39 39),Z3424,Z1058⟩,⟨(R u90 Z1435 90),(R u36 Z2657 36),(R (R Z4074 u32 32) u96 96),(R u90 Z1435 90)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u31 (R u27 Z1571 27) 31),(R u101 Z2734 101),(R Z61 u130 130)⟩,⟨(R u27 Z509 27),(R u57 Z2070 57),(R Z2908 u116 116),(R u27 Z509 27)⟩,⟨(R u1 Z814 1),Z2325,(R (R Z3210 u94 94) u122 122),(R u1 Z814 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z2482,Z3633,(R u31 (R u7 Z1149 7) 31)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u36 Z1773 36),Z2770,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z621 u5 5),(R (R Z2142 u58 58) u170 170),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z621 u5 5)⟩,⟨(R Z889 u26 26),Z2349,Z3296,(R Z889 u26 26)⟩,⟨Z1215,(R (R Z2565 u58 58) u178 178),Z3757,Z1215⟩⟩,⟨⟨(R u71 Z369 71),(R u37 Z1885 37),Z2796,(R u71 Z369 71)⟩,⟨(R Z677 u142 142),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3105,(R Z677 u142 142)⟩,⟨(R (R Z994 u28 28) u148 148),Z2373,Z3325,(R (R Z994 u28 28) u148 148)⟩,⟨(R u121 Z1280 121),(R (R Z2643 u113 113) u116 116),Z4001,(R u121 Z1280 121)⟩⟩,⟨⟨(R Z464 u26 26),(R u101 Z1937 101),Z2834,(R Z464 u26 26)⟩,⟨(R u71 Z749 71),Z2262,(R u121 Z3149 121),(R u71 Z749 71)⟩,⟨Z1087,Z2411,Z3443,Z1087⟩,⟨(R (R Z1494 u94 94) u95 95),(R u36 Z2661 36),(R (R Z4078 u32 32) u96 96),(R (R Z1494 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1508,(R u36 Z2666 36),Z4154⟩,⟨(R u90 Z476 90),(R u36 Z2022 36),(R Z2858 u103 103),(R u90 Z476 90)⟩,⟨Z771,Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190),Z771⟩,⟨(R Z1101 u150 150),Z2427,Z3495,(R Z1101 u150 150)⟩⟩,⟨⟨Z158,(R u36 Z1724 36),Z2755,Z158⟩,⟨Z546,(R u121 Z2096 121),(R u57 Z2925 57),Z546⟩,⟨(R u65 Z851 65),Z2336,Z3239,(R u65 Z851 65)⟩,⟨Z1183,(R u57 Z2490 57),Z3663,Z1183⟩⟩,⟨⟨(R u7 Z335 7),(R u36 Z1819 36),Z2781,(R u7 Z335 7)⟩,⟨Z632,Z2152,(R u121 Z3037 121),Z632⟩,⟨(R u27 Z932 27),Z2359,Z3307,(R u27 Z932 27)⟩,⟨(R Z1233 u96 96),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3825,(R Z1233 u96 96)⟩⟩,⟨⟨(R u65 Z422 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2804,(R u65 Z422 65)⟩,⟨(R Z701 u94 94),Z2218,(R u57 Z3116 57),(R Z701 u94 94)⟩,⟨Z1023,Z2382,Z3382,Z1023⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u36 Z2650 36),(R (R Z4050 u32 32) u96 96),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1521 u26 26) u32 32),(R u37 Z2706 37),(R u1 Z37 1)⟩,⟨(R Z488 u66 66),(R u36 Z2029 36),(R (R Z2880 u64 64) u184 184),(R Z488 u66 66)⟩,⟨(R Z782 u32 32),(R Z2299 u173 173),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z782 u32 32)⟩,⟨(R (R Z1124 u82 82) u94 94),Z2450,Z3550,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R Z162 u3 3),Z1729,Z2762,(R Z162 u3 3)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z871,Z2342,(R Z3261 u95 95),Z871⟩,⟨Z1195,(R u57 Z2503 57),Z3743,Z1195⟩⟩,⟨⟨(R u7 Z342 7),(R u36 Z1831 36),Z2788,(R u7 Z342 7)⟩,⟨Z653,(R Z2166 u122 122),Z3085,Z653⟩,⟨Z956,Z2366,Z3317,Z956⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2613,Z3944,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z441,(R u37 Z1910 37),Z2811,Z441⟩,⟨(R u31 (R u7 Z713 7) 31),Z2222,(R u121 Z3132 121),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1051,Z2388,Z3388,Z1051⟩,⟨(R u31 (R u27 Z1358 27) 31),Z2654,(R (R Z4071 u32 32) u96 96),(R u31 (R u27 Z1358 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u31 (R u27 Z1564 27) 31),(R u37 Z2716 37),(R u1 Z43 1)⟩,⟨(R u27 Z499 27),(R (R Z2060 u100 100) u103 103),(R (R Z2885 u64 64) u184 184),(R u27 Z499 27)⟩,⟨(R Z805 u96 96),(R u101 Z2317 101),(R (R Z3206 u94 94) u122 122),(R Z805 u96 96)⟩,⟨(R u7 Z1139 7),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604,(R u7 Z1139 7)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1760 u66 66) u97 97) u100 100),Z2767,(R Z270 u5 5)⟩,⟨Z600,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2940 121),Z600⟩,⟨Z883,Z2346,Z3292,Z883⟩,⟨(R Z1206 u32 32),Z2560,Z3753,(R Z1206 u32 32)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2793,(R u71 Z364 71)⟩,⟨Z671,Z2170,(R (R Z3100 u116 116) u122 122),Z671⟩,⟨Z971,Z2370,Z3322,Z971⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z2619 u59 59) u179 179),(R (R Z3965 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z453,(R u101 Z1934 101),(R Z2830 u39 39),Z453⟩,⟨(R u71 Z736 71),Z2255,(R u121 Z3142 121),(R u71 Z736 71)⟩,⟨Z1067,(R Z2406 u39 39),Z3425,Z1067⟩,⟨(R u90 Z1436 90),Z2658,(R (R Z4075 u32 32) u96 96),(R u90 Z1436 90)⟩⟩⟩,⟨⟨⟨Z141,(R u31 (R u27 Z1572 27) 31),(R u101 Z2742 101),Z141⟩,⟨(R Z515 u3 3),(R u57 Z2074 57),(R Z2910 u116 116),(R Z515 u3 3)⟩,⟨(R u1 Z817 1),Z2329,Z3211,(R u1 Z817 1)⟩,⟨(R u71 Z1161 71),Z2483,Z3644,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2771,(R u71 Z320 71)⟩,⟨(R Z623 u5 5),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3026 121),(R Z623 u5 5)⟩,⟨Z917,Z2353,Z3298,Z917⟩,⟨Z1220,(R (R Z2567 u58 58) u178 178),Z3820,Z1220⟩⟩,⟨⟨Z387,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2797,Z387⟩,⟨Z679,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3106 57),Z679⟩,⟨(R (R Z995 u28 28) u148 148),Z2374,Z3327,(R (R Z995 u28 28) u148 148)⟩,⟨(R u90 Z1317 90),(R (R Z2644 u113 113) u116 116),(R (R Z4002 u32 32) u96 96),(R u90 Z1317 90)⟩⟩,⟨⟨(R u90 Z469 90),(R u101 Z1938 101),Z2837,(R u90 Z469 90)⟩,⟨Z759,Z2265,(R u121 Z3150 121),Z759⟩,⟨Z1088,Z2414,Z3446,Z1088⟩,⟨(R (R Z1495 u94 94) u95 95),Z2662,Z4134,(R (R Z1495 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1509,(R u36 Z2667 36),Z4156⟩,⟨(R u90 Z478 90),(R u36 Z2023 36),Z2859,(R u90 Z478 90)⟩,⟨Z773,(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z773⟩,⟨Z1112,(R Z2432 u103 103),Z3496,Z1112⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z1726 36),Z2757,(R u36 Z159 36)⟩,⟨Z547,(R u121 Z2100 121),(R u57 Z2926 57),Z547⟩,⟨(R (R Z859 u82 82) u113 113),Z2339,Z3258,(R (R Z859 u82 82) u113 113)⟩,⟨Z1186,(R u57 Z2493 57),Z3665,Z1186⟩⟩,⟨⟨(R u7 Z339 7),(R u36 Z1822 36),Z2783,(R u7 Z339 7)⟩,⟨Z635,Z2158,(R u121 Z3039 121),Z635⟩,⟨(R u27 Z935 27),Z2361,(R Z3313 u96 96),(R u27 Z935 27)⟩,⟨Z1235,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3854,Z1235⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z1906 37),Z2806,(R u65 Z424 65)⟩,⟨(R Z702 u94 94),Z2219,(R u57 Z3117 57),(R Z702 u94 94)⟩,⟨Z1028,Z2383,Z3384,Z1028⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2651,Z4059,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1522 u26 26) u32 32),(R u37 Z2710 37),(R u1 Z38 1)⟩,⟨Z493,Z2031,(R (R Z2881 u64 64) u184 184),Z493⟩,⟨Z788,(R u101 Z2304 101),Z3187,Z788⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1732,Z2764,(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z2112 u97 97),(R u121 Z2935 121),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z876,Z2343,(R Z3262 u95 95),Z876⟩,⟨Z1198,Z2541,Z3746,Z1198⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2790,(R u7 Z343 7)⟩,⟨Z655,(R Z2167 u122 122),Z3088,Z655⟩,⟨(R (R Z964 u67 67) u91 91),Z2367,Z3318,(R (R Z964 u67 67) u91 91)⟩,⟨(R u57 Z1253 57),(R (R Z2615 u59 59) u179 179),(R (R Z3945 u32 32) u96 96),(R u57 Z1253 57)⟩⟩,⟨⟨Z444,(R u37 Z1913 37),Z2813,Z444⟩,⟨(R u31 (R u7 Z722 7) 31),Z2250,(R u121 Z3136 121),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1054,Z2389,Z3390,Z1054⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u36 Z2655 36),(R (R Z4072 u32 32) u96 96),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u31 (R u27 Z1565 27) 31),(R u37 Z2719 37),(R u1 Z44 1)⟩,⟨Z500,Z2064,Z2888,Z500⟩,⟨(R Z809 u96 96),(R u101 Z2320 101),(R (R Z3207 u94 94) u122 122),(R Z809 u96 96)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z2468,Z3610,(R u31 (R u7 Z1146 7) 31)⟩⟩,⟨⟨Z287,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2768,Z287⟩,⟨Z605,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2941 121),Z605⟩,⟨(R Z885 u26 26),Z2347,Z3293,(R Z885 u26 26)⟩,⟨Z1209,(R (R Z2562 u58 58) u178 178),Z3754,Z1209⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2794,(R u71 Z366 71)⟩,⟨(R Z673 u142 142),Z2185,(R (R Z3102 u116 116) u122 122),(R Z673 u142 142)⟩,⟨Z982,Z2371,Z3323,Z982⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z2641 u113 113) u116 116),(R (R Z3984 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z455,(R u101 Z1935 101),(R Z2832 u39 39),Z455⟩,⟨(R u71 Z742 71),Z2256,(R u121 Z3143 121),(R u71 Z742 71)⟩,⟨Z1076,(R Z2408 u39 39),Z3427,Z1076⟩,⟨(R (R Z1445 u91 91) u96 96),(R u36 Z2659 36),(R (R Z4076 u32 32) u96 96),(R (R Z1445 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨Z155,(R (R u31 Z1577 31) u32 32),(R Z2748 u113 113),Z155⟩,⟨Z523,(R u57 Z2076 57),(R Z2911 u116 116),Z523⟩,⟨(R u1 Z821 1),Z2330,(R u31 Z3226 31),(R u1 Z821 1)⟩,⟨(R u71 Z1167 71),Z2484,Z3645,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2772,(R u71 Z321 71)⟩,⟨(R Z625 u5 5),Z2145,(R u121 Z3027 121),(R Z625 u5 5)⟩,⟨(R u27 Z919 27),Z2354,Z3301,(R u27 Z919 27)⟩,⟨Z1221,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3821,Z1221⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1891 101),Z2798,(R u1 Z389 1)⟩,⟨Z689,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3110 57),Z689⟩,⟨(R (R Z996 u28 28) u148 148),Z2375,Z3328,(R (R Z996 u28 28) u148 148)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z2646 u113 113),Z4011,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩⟩,⟨⟨Z470,(R u101 Z1939 101),Z2841,Z470⟩,⟨Z762,(R Z2273 u100 100),Z3155,Z762⟩,⟨Z1090,Z2415,Z3449,Z1090⟩,⟨(R (R Z1496 u94 94) u95 95),(R u36 Z2663 36),Z4141,(R (R Z1496 u94 94) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1510,Z2700,Z4161⟩,⟨(R u90 Z482 90),Z2025,Z2863,(R u90 Z482 90)⟩,⟨Z776,(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z776⟩,⟨Z1118,Z2435,Z3501,Z1118⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z1727 36),Z2758,(R u36 Z160 36)⟩,⟨Z548,(R u121 Z2102 121),(R u57 Z2927 57),Z548⟩,⟨Z865,Z2340,(R Z3259 u95 95),Z865⟩,⟨Z1189,(R u57 Z2497 57),Z3666,Z1189⟩⟩,⟨⟨(R u7 Z340 7),(R u36 Z1825 36),Z2784,(R u7 Z340 7)⟩,⟨(R Z651 u69 69),Z2161,(R Z3050 u91 91),(R Z651 u69 69)⟩,⟨(R Z940 u3 3),Z2362,(R Z3314 u96 96),(R Z940 u3 3)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2594,Z3866,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z436,(R u37 Z1907 37),Z2807,Z436⟩,⟨(R Z703 u94 94),Z2220,(R u57 Z3123 57),(R Z703 u94 94)⟩,⟨Z1041,Z2385,Z3385,Z1041⟩,⟨(R u31 (R u27 Z1353 27) 31),Z2652,Z4061,(R u31 (R u27 Z1353 27) 31)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1523 u26 26) u32 32),(R u37 Z2712 37),(R u1 Z39 1)⟩,⟨(R u27 Z496 27),Z2051,(R (R Z2883 u64 64) u184 184),(R u27 Z496 27)⟩,⟨Z797,(R u101 Z2310 101),Z3198,Z797⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3599,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨Z264,(R Z1737 u33 33),Z2765,Z264⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2117,(R u121 Z2937 121),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z877,Z2344,(R Z3263 u95 95),Z877⟩,⟨Z1201,Z2547,Z3749,Z1201⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2791,(R u7 Z344 7)⟩,⟨Z664,(R Z2168 u122 122),Z3097,Z664⟩,⟨(R (R Z968 u67 67) u91 91),Z2368,Z3319,(R (R Z968 u67 67) u91 91)⟩,⟨(R u57 Z1254 57),(R (R Z2616 u59 59) u179 179),Z3954,(R u57 Z1254 57)⟩⟩,⟨⟨Z447,(R Z1931 u166 166),Z2815,Z447⟩,⟨(R u7 Z723 7),Z2252,(R u121 Z3137 121),(R u7 Z723 7)⟩,⟨Z1056,Z2392,Z3413,Z1056⟩,⟨(R u90 Z1434 90),Z2656,(R (R Z4073 u32 32) u96 96),(R u90 Z1434 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u31 (R u27 Z1566 27) 31),(R u101 Z2729 101),(R u1 Z45 1)⟩,⟨(R u27 Z503 27),(R u57 Z2067 57),(R Z2907 u116 116),(R u27 Z503 27)⟩,⟨Z811,(R u101 Z2322 101),(R (R Z3209 u94 94) u122 122),Z811⟩,⟨(R u7 Z1148 7),Z2480,Z3613,(R u7 Z1148 7)⟩⟩,⟨⟨Z293,Z1765,Z2769,Z293⟩,⟨Z609,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2944 121),Z609⟩,⟨Z887,Z2348,Z3295,Z887⟩,⟨Z1212,(R (R Z2563 u58 58) u178 178),Z3756,Z1212⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1876 37),Z2795,(R u71 Z368 71)⟩,⟨(R Z674 u142 142),Z2188,(R (R Z3104 u116 116) u122 122),(R Z674 u142 142)⟩,⟨(R (R Z992 u28 28) u148 148),Z2372,Z3324,(R (R Z992 u28 28) u148 148)⟩,⟨(R u121 Z1279 121),(R (R Z2642 u113 113) u116 116),Z3998,(R u121 Z1279 121)⟩⟩,⟨⟨Z458,(R u101 Z1936 101),Z2833,Z458⟩,⟨(R u71 Z746 71),Z2261,(R u121 Z3144 121),(R u71 Z746 71)⟩,⟨Z1083,Z2409,Z3430,Z1083⟩,⟨(R Z1472 u157 157),Z2660,(R (R Z4077 u32 32) u96 96),(R Z1472 u157 157)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1712,Z2753,(R u36 Z156 36)⟩,⟨(R (R Z540 u67 67) u91 91),(R u57 Z2080 57),(R u57 Z2923 57),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z833 u145 145),Z2333,(R u31 Z3231 31),(R Z833 u145 145)⟩,⟨(R u71 Z1174 71),Z2485,Z3651,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2773,(R u71 Z330 71)⟩,⟨Z628,Z2147,(R u121 Z3028 121),Z628⟩,⟨(R u27 Z922 27),Z2356,Z3302,(R u27 Z922 27)⟩,⟨Z1224,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3823,Z1224⟩⟩,⟨⟨(R Z410 u137 137),(R u101 Z1892 101),Z2799,(R Z410 u137 137)⟩,⟨Z691,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3111 57),Z691⟩,⟨(R (R Z1018 u82 82) u116 116),Z2379,Z3353,(R (R Z1018 u82 82) u116 116)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z2648,Z4013,(R (R (R u90 Z1337 90) u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R u101 Z1940 101),Z2843,(R u90 Z472 90)⟩,⟨Z765,(R Z2274 u100 100),Z3158,Z765⟩,⟨Z1091,Z2418,Z3469,Z1091⟩,⟨(R (R Z1497 u94 94) u95 95),(R u36 Z2664 36),Z4145,(R (R Z1497 u94 94) u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
