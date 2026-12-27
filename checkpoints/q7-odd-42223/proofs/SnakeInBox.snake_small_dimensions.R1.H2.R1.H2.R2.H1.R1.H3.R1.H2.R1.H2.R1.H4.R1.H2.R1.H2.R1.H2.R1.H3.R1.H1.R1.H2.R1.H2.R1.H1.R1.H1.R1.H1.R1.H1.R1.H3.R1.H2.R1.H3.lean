import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 1531274456545771588) (lf 17114816731)) (node (node (lf 1204243) (lf 12482895930) (lf 1204243) (lf 1204243)) (lf 11437260579116744491030) (lf 121510733455517) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 139653278580836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216672815) (lf 57731273498665) (lf 3227975)) (node (lf 24741763391493) (lf 1477237857751433224) (lf 110621361578709332567638062) (lf 3424627))) (node (node (node (lf 73735) (lf 125354795368476) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 972894631594852500) (lf 16980484317)) (node (node (lf 46731190509573) (lf 126456722931776) (lf 46731190509573) (lf 46731190509573)) (lf 12953526441) (lf 140202699612375) (lf 3473689)) (node (lf 10478164982626875818004) (lf 35738356162593) (lf 1126030764565946538) (lf 3473749)) (node (lf 127004935774371) (lf 5436448837) (lf 62129722695761) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 126455112319016) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833297) (lf 972895731106496662) (lf 1153061709118423230)) (node (node (lf 47830836387863) (lf 16912449603) (lf 47830836387863) (lf 47830836387863)) (lf 94905178124557991190806554) (lf 7181492323) (lf 3375401)) (node (lf 14966841503) (lf 1614019) (lf 59930162339885) (lf 3408225)) (node (lf 10920940892388331929608) (lf 778319) (lf 1007715) (lf 12885426183))) (node (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 1810525) (lf 3285391)) (node (node (lf 18143619768341) (lf 17046683727) (lf 18143619768341) (lf 18143619768341)) (lf 1135012671697289372) (lf 61029808365639) (lf 3522871)) (node (lf 106113677910169) (lf 1630279) (lf 130307497500845) (lf 3506535)) (node (lf 1417261) (lf 6107603027) (lf 17181638840) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 1531274456545656852) (lf 9372081034554964132026)) (node (node (lf 82814444134824463330082835) (lf 125356808634426) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828762948696850582) (lf 995415378645057692) (lf 3457297)) (node (node (lf 7969822190145161560200) (lf 138554572243056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 96114251527134608588390430) (lf 7584161893) (lf 3424585)) (node (lf 10773096719422698307588) (lf 12175328519692063703106) (lf 140203907735787) (lf 3449251))) (node (node (node (lf 1122439) (lf 139648446742556) (lf 1122439) (lf 1122439)) (lf 35737416572945) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 10537312403) (lf 1695811) (lf 10537312403) (lf 10537312403)) (lf 1515673) (lf 6376104017) (lf 3244315)) (node (lf 4228128799) (lf 1441187619047604256) (lf 62129722712109) (lf 3408215)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 111225344864161882050265136) (lf 3539327))) (node (node (node (lf 24740957888517) (lf 100067101294636) (lf 24740957888517) (lf 24740957888517)) (lf 7084346957107568115856) (lf 14564384921) (lf 141304359002353)) (node (node (lf 84022336846697872777953286) (lf 14227767375) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1532077) (lf 13134568226422340206660) (lf 3506473)) (node (lf 2214846489) (lf 5704884293) (lf 132507057873069) (lf 3514795)) (node (lf 101166882300070) (lf 1827023) (lf 811059) (lf 1695751))) (node (node (node (lf 1695919) (lf 12214460470) (lf 1695919) (lf 1695919)) (lf 1515699) (lf 68725718605909) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738356244511) (lf 108202919607636519910162470) (lf 3277119)) (node (lf 1335331) (lf 1035941177349128326) (lf 9298226494919463764140) (lf 3285391)) (node (lf 11068262641749675245580) (lf 14430150867) (lf 8389615707) (lf 85772107743256)))) (node (node (node (node (lf 1409359877) (lf 102265050841116) (lf 1409359877) (lf 1409359877)) (lf 26941189365801) (lf 121510330785989) (lf 208915598884956)) (node (node (lf 14161207443) (lf 139650460008506) (lf 14161207443) (lf 14161207443)) (lf 12416639145) (lf 8523604059) (lf 3227925)) (node (lf 10404224882845128286226) (lf 140200551866551) (lf 7449976939) (lf 3162443)) (node (lf 30239724216359) (lf 1925325) (lf 8855513644349823500462) (lf 3391869))) (node (node (node (lf 1122313) (lf 105564391079976) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 122610110882003) (lf 14093884496544365527102)) (node (node (lf 117108525703317) (lf 14362001475) (lf 117108525703317) (lf 117108525703317)) (lf 12416524441) (lf 1585318752055590944) (lf 3522845)) (node (lf 6375596059) (lf 106115691389105) (lf 68727060930661) (lf 3539287)) (node (lf 26940786663461) (lf 14027432133) (lf 141303419363565) (lf 10470088732))) (node (node (node (lf 647185) (lf 13892943916) (lf 647185) (lf 647185)) (lf 3691405347) (lf 6376104027) (lf 17249050817)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 1581229) (lf 13134568226422339960868) (lf 3457325)) (node (lf 35736342732817) (lf 6778560517) (lf 139104396091621) (lf 3424613)) (node (lf 32438747504683) (lf 7583965261) (lf 2056371) (lf 14362001415))) (node (node (node (lf 5435957261) (lf 125356540198966) (lf 5435957261) (lf 5435957261)) (lf 12349489300) (lf 6241820701) (lf 3547567)) (node (node (lf 1261025489527668744) (lf 125358687682646) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 69823350956087) (lf 15973802182) (lf 3408193)) (node (lf 3422871587) (lf 7047094341) (lf 69826572574827) (lf 3408241)) (node (lf 11879686315) (lf 14430134419) (lf 8523833403) (lf 102264782405656)))) (node (node (node (node (lf 4630683653) (lf 10469629980) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 121510599237781) (lf 141304224768237)) (node (node (lf 46730922074131) (lf 13893107776) (lf 46730922074131) (lf 46730922074131)) (lf 12953526455) (lf 8523603999) (lf 3277079)) (node (lf 1286173) (lf 140200551833759) (lf 7181459499) (lf 3342667)) (node (lf 56628540203047) (lf 1925315) (lf 62129856946257) (lf 3506557))) (node (node (node (lf 1677860873) (lf 13892911144) (lf 1677860873) (lf 1677860873)) (lf 132504104607919) (lf 122610110881943) (lf 141304358887615)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 11584834533905444192282) (lf 193520221159456) (lf 3309861)) (node (lf 10805829783) (lf 565315) (lf 68727060930605) (lf 3277151)) (node (lf 26940786647049) (lf 15906611405) (lf 1085498367919390896) (lf 12214255623))) (node (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 1499315) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 16107044943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1417373) (lf 1876164) (lf 3408183)) (node (lf 2214797329) (lf 97926681115943859833552900) (lf 139104396091565) (lf 3359079)) (node (lf 58827831894059) (lf 7583965201) (lf 2097368) (lf 15435874311))) (node (node (node (lf 5436219409) (lf 139650191573046) (lf 5436219409) (lf 5436219409)) (lf 1396149973036711974) (lf 68725718556749) (lf 3195149)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 34638576148511) (lf 130857387475110) (lf 3522881)) (node (lf 97867944738979) (lf 1477237857751449668) (lf 69826438324327) (lf 3506545)) (node (lf 7449485359) (lf 51132995625029) (lf 16980599019) (lf 10201194520))))) (node (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 1531274456545771540) (lf 17114816699)) (node (node (lf 1543675923) (lf 13893058618) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 139103053717709) (lf 3260687)) (node (node (lf 7969822190145161576596) (lf 131956831289446) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823216672799) (lf 7584161895) (lf 3342663)) (node (lf 55528357437477) (lf 647245) (lf 110621361578709332299202606) (lf 3473779))) (node (node (node (lf 188423) (lf 126454307012636) (lf 188423) (lf 188423)) (lf 35737416605713) (lf 990909030104334484) (lf 1153060609606910172)) (node (node (lf 10182728842672787832836) (lf 131954281152576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1581241) (lf 140202699579551) (lf 3490073)) (node (lf 10478164982626875768844) (lf 1441187619047604256) (lf 1941613) (lf 3490133)) (node (lf 100617059377319) (lf 6241787981) (lf 62129722499121) (lf 3441023))) (node (node (node (lf 83572548509830) (lf 131952670539816) (lf 83572548509830) (lf 83572548509830)) (lf 106114751733905) (lf 999917878962077846) (lf 1153061708313116862)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 9224227823600260169882) (lf 6913024035) (lf 3408169)) (node (lf 1318945) (lf 1630403) (lf 68726792233005) (lf 3440993)) (node (lf 10920940892388331913224) (lf 909391) (lf 1007699) (lf 12886007872))) (node (node (node (lf 1433735) (lf 105565330604086) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 6241869909) (lf 3293443)) (node (node (lf 13745439023113) (lf 17047347326) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 61029808136231) (lf 3359035)) (node (lf 106113677893785) (lf 6912925767) (lf 139104127393965) (lf 3539303)) (node (lf 26941055082509) (lf 5704933395) (lf 2056315) (lf 16912539772)))) (node (node (node (node (lf 1597603) (lf 92369446043676) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 121510599237843) (lf 2072701)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 1135028616763637916) (lf 3490065)) (node (node (lf 32437673631771) (lf 139654083887216) (lf 32437673631771) (lf 32437673631771)) (lf 96114251522628260181950494) (lf 62129454227497) (lf 3457353)) (node (lf 1368103) (lf 1695949) (lf 140203907735783) (lf 3187075))) (node (node (node (lf 1237127) (lf 94569274638376) (lf 1237127) (lf 1237127)) (lf 62126769446953) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 117108525670547) (lf 1695939) (lf 117108525670547) (lf 117108525670547)) (lf 106115288604825) (lf 6376103969) (lf 3277083)) (node (lf 6375612447) (lf 1441187619047604256) (lf 68726792478821) (lf 3424599)) (node (lf 8486285992611741450374) (lf 5167947789) (lf 13577312605488510795824) (lf 10200743943))) (node (node (node (lf 9887797112474236461060) (lf 102266124582956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8855301943827497320592) (lf 14564368537) (lf 17249067249)) (node (node (lf 84023517438318590189256710) (lf 14228774996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1532061) (lf 13134568226422340206628) (lf 3522857)) (node (lf 4362346527) (lf 6778626117) (lf 139104127639781) (lf 3539297)) (node (lf 101166412513416) (lf 1958095) (lf 679987) (lf 1695879))) (node (node (node (lf 927837191354318982) (lf 13893025846) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416606357) (lf 68725718605853) (lf 3449251)) (node (node (lf 1261025489527685140) (lf 131955623329876) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 69823350956091) (lf 13208337187768711561254) (lf 3326271)) (node (lf 2617548835) (lf 5436399685) (lf 9298240007367613317292) (lf 3309935)) (node (lf 11068532859376786292772) (lf 14698586323) (lf 8389615675) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 121510330785941) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 12885450816) (lf 14161240211) (lf 14161240211)) (lf 12416639129) (lf 6376087583) (lf 3277077)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 7315742763) (lf 3195211)) (node (lf 56628003282983) (lf 1794255) (lf 9372026984762365821102) (lf 3416479))) (node (node (node (lf 22541666164741) (lf 11274838056) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 119311441748167) (lf 141304358985967)) (node (node (lf 14295441557) (lf 14362894422) (lf 14295441557) (lf 14295441557)) (lf 1531963) (lf 193520355475488) (lf 3522847)) (node (lf 6375596055) (lf 141300197744817) (lf 62129722662989) (lf 3359067)) (node (lf 22542605918217) (lf 15906513101) (lf 141303419347121) (lf 11274616839))) (node (node (node (lf 647199) (lf 116559775957036) (lf 647199) (lf 647199)) (lf 3691405331) (lf 6241869851) (lf 17248952513)) (node (node (lf 118209782161559) (lf 15302516836) (lf 118209782161559) (lf 118209782161559)) (lf 1581213) (lf 15839568068) (lf 3522861)) (node (lf 2214830097) (lf 55531042086981) (lf 132507057823949) (lf 3457381)) (node (lf 32438613270563) (lf 5436448785) (lf 1728691) (lf 14362402902))) (node (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 1499191) (lf 8389369933) (lf 3227913)) (node (node (lf 84122774184073) (lf 126458199326806) (lf 84122774184073) (lf 84122774184073)) (lf 69823350956079) (lf 15973802150) (lf 3440961)) (node (lf 87650737709102135901454371) (lf 5436383241) (lf 69826572574823) (lf 3441009)) (node (lf 15906250925) (lf 14698569875) (lf 8255266875) (lf 105563317338136)))) (node (node (node (node (lf 4630814725) (lf 13892812828) (lf 4630814725) (lf 4630814725)) (lf 62126769446959) (lf 119311307415701) (lf 17249050875)) (node (node (lf 15944596496389) (lf 116561118134336) (lf 15944596496389) (lf 15944596496389)) (lf 101717107875993) (lf 69825364451415) (lf 3375385)) (node (lf 18143888236565) (lf 7084410014100092207262) (lf 109412288176133265261609002) (lf 3375445)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 62129856946225) (lf 3539325))) (node (node (node (lf 2751602697) (lf 116559507521576) (lf 2751602697) (lf 2751602697)) (lf 106114751766697) (lf 119311441649815) (lf 141304358756543)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 11585104751532957909034) (lf 6913040483) (lf 3227943)) (node (lf 10671579287) (lf 581699) (lf 62129722466349) (lf 3318163)) (node (lf 10920688686960707141640) (lf 1695823) (lf 9445818464107209818288) (lf 12214919222))) (node (node (node (lf 1302673) (lf 131952938975276) (lf 1302673) (lf 1302673)) (lf 1532083) (lf 14967087323) (lf 3227907)) (node (node (lf 7895918115861830975622) (lf 16107823216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 2072749) (lf 15839568068) (lf 3424567)) (node (lf 4362346521) (lf 125908377247941) (lf 132507057627309) (lf 3408231)) (node (lf 10994736874783114616866) (lf 7583965201) (lf 2097336) (lf 15436144742))) (node (node (node (lf 82209907429036952849055752) (lf 105565599039546) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1396149973036711958) (lf 68725718556701) (lf 3244301)) (node (node (lf 119307280507017) (lf 126459138850916) (lf 119307280507017) (lf 119307280507017)) (lf 69823216705591) (lf 130857387475110) (lf 3547567)) (node (lf 24741763391523) (lf 1477224662940811272) (lf 69826438324271) (lf 3539313)) (node (lf 3154468903) (lf 51132995624981) (lf 16980599003) (lf 13892780056))))) (node (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 1531270608053633044) (lf 16846250171)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 855785096552530086) (lf 121510330736797) (lf 3293455)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 96111964126363120197550110) (lf 62129454243881) (lf 3375433)) (node (lf 55528088969221) (lf 745551) (lf 110621361574202983892762670) (lf 3539315))) (node (node (node (lf 319495) (lf 131951865233436) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 990910679573102740) (lf 2089087)) (node (node (lf 10182981046450943836164) (lf 138551351017536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12416524441) (lf 1004422578034032798) (lf 3522841)) (node (lf 1302559) (lf 175926223028272) (lf 62129722712165) (lf 3539285)) (node (lf 127005875314855) (lf 7315529805) (lf 13577312605488510992464) (lf 3473791))) (node (node (node (lf 24740152582149) (lf 138549740404776) (lf 24740152582149) (lf 24740152582149)) (lf 132504104607913) (lf 999917328870719638) (lf 1148555359906676926)) (node (node (lf 47832446984211) (lf 17046683715) (lf 47832446984211) (lf 47832446984211)) (lf 1581243) (lf 1876069) (lf 3424553)) (node (lf 35736342749213) (lf 1728707) (lf 132507057873125) (lf 3473761)) (node (lf 101716705222823) (lf 1712335) (lf 1007667) (lf 1105987))) (node (node (node (lf 1433759) (lf 12214362166) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 8389369947) (lf 3326211)) (node (node (lf 18143619768329) (lf 117661971955796) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244535) (lf 13208364209916567371846) (lf 3391803)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 9298240007368016167084) (lf 3359083)) (node (lf 59926672416805) (lf 6107619411) (lf 8523849851) (lf 17046683655)))) (node (node (node (node (lf 106663500726406) (lf 94568469331996) (lf 106663500726406) (lf 106663500726406)) (lf 16040583343) (lf 119311307530437) (lf 1711436586065690716)) (node (node (lf 10403111059) (lf 131953878499386) (lf 10403111059) (lf 10403111059)) (lf 855784546461073558) (lf 1826911) (lf 3358995)) (node (node (lf 32437539397651) (lf 139654889193596) (lf 32437539397651) (lf 32437539397651)) (lf 106115691372719) (lf 7047258153) (lf 3490121)) (node (lf 30239321546787) (lf 1679555) (lf 140203907735727) (lf 3219847))) (node (node (node (lf 1368199) (lf 100066832859176) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 14295408787) (lf 14227767363) (lf 14295408787) (lf 14295408787)) (lf 12953526441) (lf 6241787937) (lf 3326235)) (node (lf 2080595991) (lf 175926222913568) (lf 59930565189677) (lf 3473751)) (node (lf 8486322024707295297670) (lf 7315628109) (lf 13577312605488242360368) (lf 10201653272))) (node (node (node (lf 9887797121270329483268) (lf 105564659515436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1466419) (lf 119311374647448) (lf 17249067201)) (node (node (lf 84023517546408279781031942) (lf 14362001487) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 2072763) (lf 13134550210374361710628) (lf 3326251)) (node (lf 35736342732825) (lf 6778691653) (lf 130307900350637) (lf 3375461)) (node (lf 828759099802173576) (lf 1712209) (lf 1666398938913718322) (lf 14227767303))) (node (node (node (lf 1187857) (lf 116560447045686) (lf 1187857) (lf 1187857)) (lf 1466517) (lf 6241820749) (lf 3482023)) (node (node (lf 1261021641035644936) (lf 138552693194836) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356211759) (lf 13208364209916567142438) (lf 3350935)) (node (lf 2885984291) (lf 4765294601) (lf 1957999) (lf 3342703)) (node (lf 11068532857727317475340) (lf 14295916691) (lf 8523833451) (lf 94568200896536)))) (node (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 62125695688749) (lf 117112149942421) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 1515703) (lf 8523604055) (lf 3211543)) (node (lf 10404369013426501156891) (lf 140200551866527) (lf 7449960547) (lf 3244363)) (node (lf 56628540153895) (lf 1925327) (lf 9372022478413690945710) (lf 3441021))) (node (node (node (lf 1677795333) (lf 13087604776) (lf 1677795333) (lf 1677795333)) (lf 132503030849709) (lf 119311441748119) (lf 141304358985951)) (node (node (lf 14295474325) (lf 15301640259) (lf 14295474325) (lf 14295474325)) (lf 34638576115739) (lf 1585318752055590944) (lf 3178785)) (node (lf 6375858207) (lf 17248559281) (lf 62129722662957) (lf 3211615)) (node (lf 26940786663433) (lf 14832738501) (lf 1153054011731837136) (lf 11275395112))) (node (node (node (lf 647215) (lf 117659287601196) (lf 647215) (lf 647215)) (lf 3959840803) (lf 6376087579) (lf 1157564759124345024)) (node (node (lf 118209782145171) (lf 15435874383) (lf 118209782145171) (lf 118209782145171)) (lf 2072769) (lf 1933541) (lf 3178801)) (node (lf 4362346525) (lf 46734412128261) (lf 132507057823917) (lf 3506533)) (node (lf 58826892337187) (lf 925777) (lf 16778936498) (lf 15301640199))) (node (node (node (lf 5435957257) (lf 131953610063926) (lf 5435957257) (lf 5435957257)) (lf 34638307680295) (lf 6241755165) (lf 3326217)) (node (node (lf 101715094462613) (lf 131955757547606) (lf 101715094462613) (lf 101715094462613)) (lf 69823350956063) (lf 130857387475110) (lf 3473729)) (node (lf 11476983971) (lf 7046995977) (lf 62129856897071) (lf 3457393)) (node (lf 3288719399) (lf 8043744303020015894674) (lf 8255135803) (lf 10201096216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 116558702215196) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 35737416605737) (lf 990910679573217476) (lf 141304224653533)) (node (node (lf 46731190542357) (lf 117660629778496) (lf 46731190542357) (lf 46731190542357)) (lf 12416639145) (lf 69825364418591) (lf 3408153)) (node (lf 51129237069845) (lf 9371810785588751483038) (lf 16040960235) (lf 3391829)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 62129856913457) (lf 3359103))) (node (node (node (lf 2751668233) (lf 117659019165736) (lf 2751668233) (lf 2751668233)) (lf 97318390276241) (lf 999917878962176198) (lf 1153061709118554334)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (lf 11585104751532957909018) (lf 7181475939) (lf 3260711)) (node (lf 12819095703) (lf 680003) (lf 68726792429645) (lf 3342687)) (node (lf 10920940892388331929636) (lf 663631) (lf 1153054011731607728) (lf 12482723847))) (node (node (node (lf 1433745) (lf 138550008840236) (lf 1433745) (lf 1433745)) (lf 1466531) (lf 16846135515) (lf 3252619)) (node (node (lf 7896026205551422750854) (lf 16912449615) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 2072733) (lf 1892455) (lf 3473719)) (node (lf 4362346513) (lf 116561924366530) (lf 139104127590605) (lf 3424615)) (node (lf 129205167038635) (lf 1728595) (lf 17181638840) (lf 16107044871))) (node (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 1396146124410372118) (lf 68725718491165) (lf 3162383)) (node (node (lf 119307280490633) (lf 131956697071716) (lf 119307280490633) (lf 119307280490633)) (lf 69823216705583) (lf 62129454243941) (lf 3227973)) (node (lf 55528088969251) (lf 1477237857080344584) (lf 69826438291503) (lf 3359091)) (node (lf 7449468971) (lf 46734814781461) (lf 16980598971) (lf 116558433779736))))) (node (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 12544200348022960848916) (lf 16846119099)) (node (node (lf 5570256915) (lf 117660227125306) (lf 5570256915) (lf 5570256915)) (lf 855785096552530070) (lf 139103053717661) (lf 3326223)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 96114251527134608856825886) (lf 7047274537) (lf 3408201)) (node (lf 55528357404677) (lf 876623) (lf 132507192090855) (lf 3252619))) (node (node (node (lf 581639) (lf 138548935098396) (lf 581639) (lf 581639)) (lf 62125695672337) (lf 1761367) (lf 69826438225983)) (node (node (lf 10268876947) (lf 139650862661696) (lf 10268876947) (lf 10268876947)) (lf 1515689) (lf 1144036915530023070) (lf 3195163)) (node (lf 2214846487) (lf 175926223028256) (lf 68727060930667) (lf 3359063)) (node (lf 127005875298467) (lf 5436448781) (lf 13577312605488510992432) (lf 3506559))) (node (node (node (lf 24740957921293) (lf 139649252048936) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607889) (lf 14564384981) (lf 17249067261)) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (lf 12953542829) (lf 59930162274341) (lf 3457321)) (node (lf 35736342749209) (lf 1613893) (lf 139104396091627) (lf 3490145)) (node (lf 828759099802173576) (lf 1695943) (lf 811091) (lf 1597575))) (node (node (node (lf 1695903) (lf 13087719478) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 6241869853) (lf 3350935)) (node (node (lf 18143619751945) (lf 125358553464916) (lf 18143619751945) (lf 18143619751945)) (lf 35738356244527) (lf 13208364209916567371814) (lf 3522875)) (node (lf 864779649745649808) (lf 963883583311200390) (lf 9298240007368015970476) (lf 3211631)) (node (lf 59926672416781) (lf 5839151123) (lf 8389615723) (lf 17046757502)))) (node (node (node (node (lf 872488965) (lf 100066027552796) (lf 872488965) (lf 872488965)) (lf 1450033) (lf 119311307530389) (lf 208915598884972)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 12953526455) (lf 6376087639) (lf 3195157)) (node (lf 50031738724379) (lf 106115691372703) (lf 7584161833) (lf 3539273)) (node (lf 56627600613411) (lf 1794253) (lf 140203773485287) (lf 3375485))) (node (node (node (lf 1630343) (lf 102265856147496) (lf 1630343) (lf 1630343)) (lf 62126769446929) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 10537345173) (lf 14228676692) (lf 10537345173) (lf 10537345173)) (lf 12953526425) (lf 193520355475536) (lf 3391773)) (node (lf 4228112411) (lf 12953575601) (lf 68726792478765) (lf 3490135)) (node (lf 1384489) (lf 7315496973) (lf 13577312604388730732592) (lf 10469212167))) (node (node (node (lf 253969) (lf 13087637548) (lf 253969) (lf 253969)) (lf 3959873587) (lf 1794139) (lf 17249050865)) (node (node (lf 100615582834835) (lf 14362992726) (lf 100615582834835) (lf 100615582834835)) (lf 12550774941) (lf 13134568224772871192612) (lf 3391789)) (node (lf 2214830105) (lf 5704818693) (lf 139104127639725) (lf 3391845)) (node (lf 101166882300040) (lf 663629) (lf 2056403) (lf 14228185172))) (node (node (node (lf 1140957193) (lf 117659958689846) (lf 1140957193) (lf 1140957193)) (lf 1515669) (lf 8389369941) (lf 3522821)) (node (node (lf 1261025489527685128) (lf 139652204838996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356211743) (lf 13208364209366475784230) (lf 3375425)) (node (lf 2886000675) (lf 5436399625) (lf 62129856929895) (lf 3375473)) (node (lf 11068532859376786243596) (lf 14698602707) (lf 8523833435) (lf 100065759117336)))) (node (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 35737416622121) (lf 121510599237829) (lf 208915598770268)) (node (node (lf 15944596496403) (lf 12885549120) (lf 15944596496403) (lf 15944596496403)) (lf 106115288719529) (lf 6376054815) (lf 3227927)) (node (lf 10404369013426501148690) (lf 140200551833775) (lf 7449960491) (lf 3260747)) (node (lf 56628540137507) (lf 1794243) (lf 1974385) (lf 3473789))) (node (node (node (lf 22541666230281) (lf 11274936360) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783081) (lf 122610110881991) (lf 141304358985919)) (node (node (lf 954848893111279762) (lf 15302418532) (lf 954848893111279762) (lf 954848893111279762)) (lf 67624193450011) (lf 193520355377184) (lf 3359011)) (node (lf 86441664369572614550798358) (lf 9445602264933327044768) (lf 68727060930637) (lf 3244383)) (node (lf 57727649128487) (lf 15906480325) (lf 1153054011731837104) (lf 11543830572))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840787) (lf 6107586587) (lf 3187075)) (node (node (lf 118209782210711) (lf 15436734566) (lf 118209782210711) (lf 118209782210711)) (lf 16980123805) (lf 15839568068) (lf 3359031)) (node (lf 35736342700049) (lf 55531042021381) (lf 139104396091597) (lf 3539301)) (node (lf 58827831877675) (lf 663569) (lf 17248755897) (lf 15301927012))) (node (node (node (lf 5436088337) (lf 138550679928886) (lf 5436088337) (lf 5436088337)) (lf 34638307581975) (lf 8389369885) (lf 3178765)) (node (node (lf 119307280507029) (lf 138552827412566) (lf 119307280507029) (lf 119307280507029)) (lf 34638576148527) (lf 15503769766) (lf 3506497)) (node (lf 12013854883) (lf 7047094281) (lf 69826572574767) (lf 3482023)) (node (lf 4228259887) (lf 1744981) (lf 17114833147) (lf 13087473688)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 990910679573217428) (lf 17249050845)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 12416639129) (lf 105785658223678075989245982) (lf 3424537)) (node (lf 51129237020685) (lf 1581121) (lf 16846282987) (lf 3424597)) (node (lf 100616656707747) (lf 1679437) (lf 62129856716849) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 125355600674856) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030833321) (lf 999917878962176150) (lf 1153061709118554302)) (node (node (lf 30238650343447) (lf 16107724912) (lf 30238650343447) (lf 30238650343447)) (lf 11585104751532957843482) (lf 6778806307) (lf 3326247)) (node (lf 14966579351) (lf 811075) (lf 68726792429613) (lf 3375457)) (node (lf 10920940888539839889416) (lf 647239) (lf 1153054011597390000) (lf 12483354682))) (node (node (node (lf 1695889) (lf 139649520484396) (lf 1695889) (lf 1695889)) (lf 1466515) (lf 14698569883) (lf 3260675)) (node (node (lf 1253401) (lf 16913129596) (lf 1253401) (lf 1253401)) (lf 16979959965) (lf 61029942616103) (lf 3506487)) (node (lf 87045020344130017658339344) (lf 125358017388738) (lf 139104127590573) (lf 3457383)) (node (lf 1053944579064430763) (lf 5839167571) (lf 1769656) (lf 16107233392))) (node (node (node (lf 14027202705) (lf 13087752250) (lf 14027202705) (lf 14027202705)) (lf 1396149973036613654) (lf 139103053766869) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 138553766936676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823216705567) (lf 7047274597) (lf 3342661)) (node (lf 55528357404707) (lf 1477237857751449608) (lf 110620845065368920025317422) (lf 3391859)) (node (lf 7449468967) (lf 51132995510293) (lf 17114816747) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243e233848f0965 0x24461e884750971 0x244e21585cb04f5 0x2456063849705de) (w 0x9e248bc0c30859 0x65427389198b92 0x22141a684009237 0xa9c2ef491d9112)) (q (w 0x732490c843123f 0x18041ce4923834a 0x1e2c36a49258bfe 0x15c11986d58cfa) (w 0x249e2f5860e8467 0x199600086670cc9 0x1c52494c52309a9 0x41c4865b0f0e))) (q (q (w 0x16c02e831a9257 0x1762a884d480b7 0xe72496c7930e39 0x1be2497c47f0906) (w 0x1ddc3a946f98ce2 0x196e32e865a9263 0x43433d865d8002 0x19ee0918121009a)) (q (w 0x15c32c878d0cfd 0x43408589338002 0x24d609181210092 0x1bca49bc2950bb5) (w 0xa4c13849398f12 0x24f63cf86d69277 0x250613c893f8dde 0x250e10e81950646)))) (q (q (q (w 0x1d344a2c79f0eb1 0x251e15385da8e9b 0x73a4a4c2590ba9 0x2cc138494b8082) (w 0x253e12c8293129b 0x1e424a8c44b0bb9 0x255637889538f26 0x256619389578c22)) (q (w 0xc9a4adc7930de1 0x56c4ac495d92aa 0x25860ad832692bf 0x13524b1c0410399) (w 0xa8c2ed49658aaa 0x25a623b84b292cf 0x1a1e02b86670d0d 0x93c13e47038e06))) (q (q (w 0x25b63be85cc92d7 0x18424b7c2a90bb5 0x1e4c34e497188f6 0x25d61f4843c92e7) (w 0x17524bbc79f0ddd 0xd6c269497987d6 0x25f63c4872a92f7 0x69427b497f8f46)) (q (w 0x1b6e3c486da9303 0x123431449838f46 0x261e0a6832c930b 0x17524c4c4950965) (w 0x964143498b8bfa 0x1d743c487a2931b 0x26463cf879c931f 0x264e23881550965))))) (q (q (q (q (w 0x177a370c6710dc1 0x174c13849958892 0x1d724ccc41f132f 0x25dc3ce475d8f12) (w 0x18aa4bbc32b0f3b 0x26443b7499b8f3a 0x267e2d38629133b 0x13c24d0c9530ee1)) (q (w 0xfa422049a38a3a 0x269e3c98740934b 0x26ae25989a98f22 0xaa44d6c44b0bbd) (w 0x1d1e3a48746935f 0x26ce25989b18dee 0xc9a4dac9550659 0x153426a49b78dde))) (q (q (w 0x26ee20684d89373 0xcb24dec3470841 0x4f406d49bf8df2 0x9c24e0c2850512) (w 0x1c4a4e1c259052a 0x15c1c4867f0f1a 0x1b5c3cf869a938b 0x271e3cf876e8daf)) (q (w 0x1b024e4c4470bb9 0x264439f49cb927a 0x250a4e7c629139b 0xa542ee49d185ca) (w 0x27564cd832493a7 0x3235ec7690d79 0x1d424ebc87f0f7e 0x232c03547518f12)))) (q (q (q (w 0xf7c2e649d98f9e 0x22be457800c93b7 0x71a4adc95b0d5d 0x1c724eec23b0542) (w 0x277e25c89a7934e 0x1a9a367c7930d9d 0x19ac3a146a78f1a 0x278e3c9874e93c3)) (q (w 0x16bc26889e58ee2 0x8de11b806a93cf 0x1b463cb87770da1 0x1e62358c6710d61) (w 0xc3414549e98e92 0x1ddc39049eb8346 0x1d0425c49ed8ea6 0x67c131828893df))) (q (q (w 0x8ee11d81ce93e3 0x183a4f9c7770f2d 0x1842368c1ef0da2 0x14fc30749f58bd6) (w 0x180c16149f78bca 0x27e6152894c8587 0x188a4fdc58b0c7d 0x6940e549fd8bee)) (q (w 0x280611f81ce93ff 0x1352357c7930d5d 0x191c2ec455f8abe 0x28160d1806a9407) (w 0x12e23acc9c70eb1 0x26443c749c788de 0x12d2504c62d140f 0xe7225ac45508a6)))))) (q (q (q (q (q (w 0x27ba505c5f90bf6 0x2c408049ef8cd2 0x283618882868203 0x1c62507c4950c59) (w 0x180c48646678cce 0xfa420f4a118bfa 0x15444514a13890e 0xc540354a15913e)) (q (w 0x1c4c1c443138626 0x285e4f285ae862b 0x169250cc513099d 0x17143084a1b8ae6) (w 0x287e17d827a943b 0x1e5438fc7890e3d 0x288e2e2862c9443 0xde2512c5f10575))) (q (q (w 0x10aa513c37d00ea 0x14542644a2987be 0x179430745158a22 0x8bc1ed85ae9457) (w 0x28be3c68658945b 0x195e32b87110711 0x8e6123823900d5 0x13ca123c5f713f5)) (q (w 0x15142694711834a 0x28c628f85d493f7 0xc92519c93d0f1d 0x161c2784a3585e2) (w 0x28e61f58422946f 0x28ee34187690dd1 0xcda185c0570616 0x28f60b282430556)))) (q (q (q (w 0x28e2393c79f0e4d 0x26d43074a3988fe 0x194c2ed4a3f82b6 0x65428381be9483) (w 0x27562e289d49487 0x291628081950379 0x291e26585c10c1d 0xd72524c74f0f22)) (q (w 0x9413e4a4b882a 0x25541924a4d8046 0x293e2f582e50c1e 0x17ac17d8a090c1d) (w 0x89429c8a4e9413 0x294e0ca827894a3 0x295628783d506fd 0xc8c52bc9390d3d))) (q (q (w 0x296e3a486a294b3 0x1c5a52ec4d51201 0x70a330c3890cc2 0x67c14247178302) (w 0x29862ae84d494bf 0x164a07cc0f9038d 0xf40784a638416 0x299e1ef88f894cb)) (q (w 0x1772534c14f14c9 0xb8c1424a6b8892 0x29be069828694db 0x1012538c34d0811) (w 0x29c2539c4cd0b8e 0x56c0754a7588e2 0xd3428484d094ef 0x29ee069844094f3))))) (q (q (q (q (w 0x298a3bec79f0ef9 0x176c27884f70c9e 0x1c6a531c5f90bee 0xf7c20289db0efa) (w 0x12ec264477d8976 0x29f64f186c293b7 0x1a824b9c9730e39 0x29ca53fc6c70eee)) (q (w 0xc9a38ec71d0e9e 0x1c541c4474f829a 0x2a0616e88288e2b 0x2a0e0c182db10bd) (w 0xb74404809d1051 0x2a1e1ea84b8950b 0x874404803d0385 0x251c42f82a9108e))) (q (q (w 0x186c16d88a70bb6 0x1c7433486c305aa 0x1c22334c5f7069a 0xe04195871d9272) (w 0x2a0a544c3d502b6 0x251a334c6690bee 0x17dc33488470c36 0x2a0e30d85da8cd3)) (q (w 0xcac49cc9390d89 0x2a12546c1c31517 0x19a42fb8a830552 0x2a0e32789468cd3) (w 0x1424286890b108e 0x702334c5f70cd2 0xb940ca8a531396 0x29845054a85849e)))) (q (q (q (w 0x19a448088c711c6 0x27453446698bee 0x2a463c486c4951f 0x176a549c9390385) (w 0x6941424a958ca2 0x274612789d0952f 0x294a54cc66d0d8d 0x229a54dc6f30db6)) (q (w 0x20a40aa8a9d85aa 0x107a54fc5f705ba 0x24bc2e780b30896 0x17e4463866911de) (w 0x1392550c5f711c6 0x15744bd4aa38976 0x251c423850d1202 0x23bc46388e31416))) (q (q (w 0x176a552c5f70cd2 0x173c2118aa784de 0x19a447785f9125e 0x173e2fb88c711c6) (w 0x2e443c8295050d 0xc8c07782e305ca 0x19ac33686f30d42 0x60c0e186c50d8e)) (q (w 0xb6c453885f043a 0xd6c480803d05aa 0x17f444885d10b9e 0x23bc46388e31416) (w 0x2a844048a9f0cd2 0x15a2e7caa50bee 0x251c423466b8cfe 0x1a922e7c5f70b9e))))))) (q (q (q (q (q (q (w 0x1e2434f466d8ce2 0x19fe30d85ce8ce3 0x1a8a34fc5310c1d 0x27cc3a946a393d2) (w 0x1b1620d84d88d4b 0x15a363c14f0971 0x13aa118c2310daa 0x30c13d46d586c6)) (q (w 0x24be0cf89c08ea7 0x183c4f9c9a10b5d 0x2a7e29184da9417 0xd344ed4aa1868e) (w 0x2fc05d893293b7 0x2aa62e18402954b 0xc8c555c93f0ea5 0x100a556c2e5049e))) (q (q (w 0x130c4954aaf88de 0x15bc4954ab18982 0x2ac427584e5032e 0x12e2559c503069e) (w 0x174c2104ab58e86 0x28843084ab784e2 0xf5c1bf4ab9955e 0x29263c98a489577)) (q (w 0x14045228a7d0995 0x295c1964a458976 0xa544c64a7d81de 0x1d4c49f8326931b) (w 0x1c6638c8388957b 0x17ac55fc4770c21 0x2b0e37c83269583 0x1b02562c64f0bc1)))) (q (q (q (w 0x1b5c0774ac7928a 0xf544f787909593 0x110c1f784a68f23 0xa5c4f549ef8882) (w 0x1cae4f0872a852f 0x1c9c38249e18966 0xd8c1bc842913d7 0x162c2784acb8a06)) (q (w 0x19ce3c38672959b 0x18b237ec7870df9 0x1e543064acf8bca 0xf94247842895a3) (w 0x2e4246843e95a7 0x180c43f892495ab 0x24963df806a90ff 0x13ca56bc58b0c79))) (q (q (w 0xf542d74ad98b16 0x14fc29c88fc95b7 0x2b7e1ef842c95bb 0x1844570c5c30801) (w 0x1c8c4f4861695c7 0xf2c1e285bc8e47 0xc5c18c806a93d3 0x8de12182368633)) (q (w 0x90e187830d00d5 0xa1c14280d11409 0x171c1fe84cc861b 0xff61a384d6861f) (w 0x28164488495110d 0x1a0a27cc56d09f1 0x28ec02b46838ed2 0x8641168307860e))))) (q (q (q (q (w 0x2b962f286109477 0x16da573c56d0b59 0x155426b4ae98ada 0x19f43c586b495d7) (w 0x10a20afc05702be 0x73235ac4af06d6 0xd8452a4aed8316 0x2bc6187840095df)) (q (w 0x126e24e849b1389 0xa3224ec8831249 0x10f2492c02b005a 0x199c3664af3891a) (w 0x1d9a333c1db0712 0xe242bf87130f1a 0x432d86a88713 0x8d4035465b8226))) (q (q (w 0x1e7c4b642358482 0x1b8e3cf86e28483 0x1912373c6fb0dcd 0x8b44e24713891a) (w 0x25b62d285af0ae2 0xdf257ac195037d 0x19640004af7869a 0x2be606188868cb3)) (q (w 0x1a5257dc6030c89 0x15a517c001145e 0x30c21546838d06 0x2aa43084afd87be) (w 0x2c0625d84e695ff 0xd0c1b44b038ae6 0x16561e5859486d3 0x12921b3c34306cd)))) (q (q (q (w 0xf2c2c944a58792 0xd7e1a0835e8b27 0x129a1fac34507e9 0xb40d644a78792) (w 0x6a601681a8835b 0x6aa2c8c3cb0b21 0xac06c41ab805a 0x37601580dc81b3)) (q (w 0x10a06dc02b01b5 0xd041ae40438052 0x2c161568a4086bb 0x32a57dc31115f5) (w 0x8c06640cb8046 0xd960138364819b 0xd6201fc021007d 0xf0424f43598672))) (q (q (w 0x16161e18584893f 0x16022bfc3c30afd 0x940ce45818786 0x32601180c8833b) (w 0x160a0cdc0250335 0x93c50f45838786 0x292e1a08a4a943f 0xe22558c33f1561)) (q (w 0x8c55243898786 0xc3614d830c954b 0x2aca51dc22b1475 0x197c0004ab38692) (w 0x633180008cbf 0x15a00ec66f0039 0x19f402b46638d02 0x15e34280568cdf)))))) (q (q (q (q (q (w 0x1ea33ec68b00f5 0x1a34044407b8d12 0x4de35981368113 0x11620b9c6b702e5) (w 0x1d9428d44598e66 0x1a063bf85cc8a37 0x1732342c7810b99 0x1e0c2e646898f0a)) (q (w 0x2263cf80888b9b 0x11620b9c79f02e5 0x1e7c28d44598f3e 0x1a2e3bb870a8a37) (w 0x1dd2346c7770ebd 0x1ddc03d46b38eee 0x1ade3a4870c80f7 0x19f2385c7490e5d))) (q (q (w 0x1e4c372467d8e92 0x1a063c986808dcb 0x1a12384c7890e11 0x1bec36946858f12) (w 0x1b2e37d86ca8da7 0x4da00ec6fb0039 0x1e2c33741378df6 0x19e63c686788cdf)) (q (w 0x1962347c78d0d1d 0x1e3418a46598f1a 0x1bee3c38700862b 0x1a5a348c7870d21) (w 0x1e1c35d46978f0e 0x197e3b4865e8d77 0x15a000c73b0001 0x1bb433a40578e76)))) (q (q (q (w 0x1ab637686ac8ceb 0x1b3235fc6ed0d7d 0x1bb437546cd8dda 0xd061a0800c8dd7) (w 0x321c6c38d0019 0xe640064345868a 0xd0e1a1800c8733 0x321cbc3970019)) (q (w 0x213c00646ed9156 0x1c3641a800c8e03 0x32397c8c70019 0x205c0064733916e) (w 0x1d2645d800c8e77 0x323afc8b30019 0x219c0064765912a 0x1dd63fb800c8ed3))) (q (q (w 0x323bbc8c30019 0x241ce400d917e 0x2e005839c8013 0xd921cec7c70739) (w 0x1bb21b2c3bf0676 0xf1c1b446ed8f96 0xd9e1e3836686d3 0xe721a1c02f0685)) (q (w 0x1edc380439d8f96 0x1c363da870c8e03 0x1cca397c7e70e5d 0x1ec439d47338fae) (w 0x1d263ed87488e77 0x22ba3afc7d30ebd 0x1f0c3b2477f8f9e 0x1da63dd87688ecb))))) (q (q (q (q (w 0x1dda3bac7ad0ee9 0x1f7c00647778fc6 0x1e060048764801b 0x2b3a3c1c3410845) (w 0xedc2114785892a 0xc4416147878772 0x1a1c39e42c384c2 0x86c29389c48f13)) (q (w 0x20dc41989328f17 0x11dc0aa81208f1b 0x1e7e2c784f08f27 0x1ec602383d70cf9) (w 0x1f1e127819104f1 0x3bc3d8809b1549 0x2324456803d01e2 0x6340bd81ba8f97))) (q (q (w 0x1f1c01e87cb0f9f 0x1bdc49e86711522 0x53410e86ef0de6 0x70a3e5c2e50e9e) (w 0xb5444d47f78306 0x21b440e88530f96 0x22143fe883b11da 0x205e32785d88f97)) (q (w 0x20d625c83d51009 0x213e379867114c9 0x295c0784867864e 0x87444ac03d065a) (w 0x22ae43382e51096 0xd72457c09d029a 0x22ce26c84d5076e 0x299245bc2250b5d)))) (q (q (q (w 0xcb43798671013a 0x203c45dc21d029a 0xefc3818364917f 0x6340bd81be8e07) (w 0x231e15188a29187 0x16bc583ca910ee5 0x2c2e11085ae9613 0x2ad61ea86711569)) (q (w 0x228c238814f14d2 0x2c3604e86510c9e 0x2c3e43d82d5111d 0x2a92588c34f0811) (w 0x7444994b13831a 0x2c5e16a87f2962b 0x218a58cc2d51099 0x115432d4b1b85aa))) (q (q (w 0x289415e862d03a6 0x127a58ec24f0be2 0x1cdc25c84b708c6 0x2fc552865d07ae) (w 0x2fc58e87378f9e 0x22ac0778099013e 0x1d1c3a987c702b6 0x1b8c4c886711522)) (q (w 0x1bbc37986f7127a 0x93c172803d064a 0x20443d78819102a 0x1f1a3e7c21d115e) (w 0x22ae49a82f785ee 0x12e402383711186 0x2a643a181230812 0x19c449e86af125a)))))))) (q (q (q (q (q (q (q (w 0x29a434d869d0d42 0x1f044498897007a 0x259c0a78471013a 0xb8c2468640963f) (w 0x230c02388aa9643 0x24f43578a990246 0x29a434d869d0d42 0xf404e8471029e)) (q (w 0x229432989090a1e 0x2c343f088c111ba 0xb5440948ab963e 0x209a586cb0f1156) (w 0x22ae5868b0f1156 0x22aa586c1911625 0xe223e7c7cb0f9e 0x2894315849103ae))) (q (q (w 0x2b5a587c24f0be2 0x201458788090cd2 0x12cc1e783d5091a 0x1fd423881550972) (w 0x1d1c4c8880305ca 0x294c37187c70dee 0x87419286ef127a 0x271256bc2e5049e)) (q (w 0x75c1ed81330922 0x289448884b90966 0x20142388155143e 0x2b5c323864f1012) (w 0x24f437187470f8e 0xb9419286ef0dee 0x1fe43d587f5043a 0x1fc43f48b17049e)))) (q (q (q (w 0x1f3e3e587cf100e 0x1fbc40788bb1635 0x1f3e3e587cf10ee 0x212458c88af1019) (w 0x1f2c3e7885d0fda 0x22ee1b984088f9f 0x1d1c07884710972 0x1bcc37b892d0ce2)) (q (w 0xb940a6874f0de2 0x20c256bc7eb013a 0x202c4228ad705aa 0x1f2c3e7882f105a) (w 0x1f3e01e8a548f97 0xb6c4764ad786c2 0x2c4e5868278961f 0x2c6600580090e75))) (q (q (w 0x2c7e005800913ad 0x1d3a591c2db100d 0x213e04e814d109e 0x2740a682e510cd) (w 0x2c3c16d8827111e 0x2c4c50f48679646 0x2a3a589c2fb049e 0x2ad60a78471156a)) (q (w 0xc92591c2730f95 0x9742ea4b25843a 0x2ca61ff84b8964f 0xf545328b2b8702) (w 0x13ca596c03d0a1e 0x56c5964b2f8ada 0x2cce32785da9663 0x2cb2591c2dd1645))))) (q (q (q (q (w 0x2c8a59ac7090e8e 0x143457b486790ce 0x2cde1e889c495ef 0x219a59cc0b9143d) (w 0x1a8216fcb2305be 0x19c459a48678d16 0x8ac19586f30dee 0x2cee4848b2382b6)) (q (w 0x209a59ec25d0eed 0xf5c03d484f909e 0x8ac2878a8880f7 0xb644274b3f807a) (w 0x213e172880711da 0x13e58e804f1625 0x1cda58ec53514f1 0x3c405d809f009e))) (q (q (w 0x46401e815b01de 0x237446087e111da 0x2a443388991043a 0x1f1c37b87470de6) (w 0x1bbc49e87530dc6 0x201c172824f164a 0x13c4578826809f 0x201c447884f10ba)) (q (w 0x1e02027c2df11da 0x204a16fc8990016 0xb74455473785ba 0xb5416d889b109a) (w 0x194432388a68f03 0x213e1f184028f8f 0x7ba457c0090e65 0x2225a0c21f008e)))) (q (q (q (w 0x2c5a044c3e30176 0x2a923c0c04f0f02 0x2c5e07880eb006e 0x70a5a1c3ef0ba9) (w 0x27125a2c03d0a1e 0x11b45a3c4910932 0x2d2e16988269693 0x22ac42e4b4d813a)) (q (w 0x22ae45282d105a6 0x2d3e286834d14e5 0x6545a8c4bb09d5 0x2d56384877296a7) (w 0x2d5e0ca850116a1 0x1e0447688ab100d 0x15cc315404f809e 0xd1c1b083788f03))) (q (q (w 0x148c2b684d309e2 0x1a2c35985af0b5a 0x69c1f883449157 0xa5453184f70baa) (w 0x186c2ea4a6384b2 0x186e2ef8a630866 0xa5412c87fb0f5a 0x2d6e2b8831496b3)) (q (w 0x16b25accb591005 0x1e043d286b307aa 0x8ac40485730a0a 0x191c5ac87f3100a) (w 0x1dd25acc6510c9e 0x15dc33140818102 0xf5425b85ad02ba 0x20406486970a1e)))))) (q (q (q (q (q (w 0x1fe43d58803034e 0x2da040c22b0fde 0x6ac003827105ba 0xc74092808109ba) (w 0x2e414382890412 0x1c2c3a386b31452 0x125431687a70f4a 0x17c41758b590ffe)) (q (w 0x193c3f98809100a 0xa543f886510c8e 0x12e2040c7ef04b2 0x2d663bc81258e8e) (w 0x2d761eb83cf168d 0x1fbc14a80810bb5 0xc943ce87808103 0x169a5afc5f105d6))) (q (q (w 0x1c625b0c5230ada 0x279a5b1c46308da 0x279e110853507aa 0x2d96314897f0851) (w 0x13c427b820b0b25 0x2da6507886e96cf 0x2cc25b5c15b0655 0x1d1c37987090ce2)) (q (w 0x8ac0ad832d0dee 0x2db62f887809663 0x283a5b7c2950bbd 0x2cc40404b718be2) (w 0xbac4bb8b6c96e7 0x1f0c44c861a96eb 0x186e328829504b2 0x2dde14a844d0bbd)))) (q (q (q (w 0x2de604e84710805 0x1de230dc61b16ed 0x2d642d64b778e8e 0x8840a7847116b3) (w 0xb6c16e884d1026 0x22842b9850507aa 0x10f25bdc7c70ca2 0x2dea06bc0d7094e)) (q (w 0x2045b988630c36 0x2cd230dc651009e 0x1dec3b987790cda 0x1a6a59ac3d50b5a) (w 0x2dee2158b738e4e 0x2df6378892d16f1 0x20943798671151d 0xbac0ad82dd064e))) (q (q (w 0x186c44688a31216 0x20432886470c9e 0x243b4461b809e 0xe025bfc86b0016) (w 0x22c06d4b81869a 0xa14144813d1707 0x25405c80ec970b 0x7040c582710512)) (q (w 0x60c2654b8784b2 0x17c41758a0e9713 0x1b2c3368b869717 0x2c6e49b8b1a971b) (w 0xb6c16e88bf1091 0x1a744968a70917f 0x2e463ab84cc971f 0x2060408937117d))))) (q (q (q (q (w 0x2c6a45fc9e30e0d 0x2e3c54740818102 0xcb258dc09d08e2 0x186c04041b18362) (w 0xbd43314081809e 0x15b4278461b85e6 0x11025c9c361171f 0x2f432e40d781ae)) (q (w 0x24005800c972b 0x2e6627d88d6972f 0x19da5cdc2990bb5 0x7ac02581d70cae) (w 0x143c5c3465783de 0x1bcc3388a91007a 0xbac115832b173b 0x226c47788eb02b6))) (q (q (w 0xa5432886470c9e 0x1ff444282950bb6 0x2e86175874e973f 0x13c0408b9f10d9) (w 0x2e7e4ce85a68103 0x267e2828573133d 0x100a5d1c2ff0c59 0x12da5d2c3e108c6)) (q (w 0x15cc3144ba7879a 0x2eae2878ada9753 0x2eb60c182d110b9 0x2e45d7c2e31319) (w 0x24b44f18b4e9763 0xd341ea83810e0e 0x201c2858bad007a 0x15cc4558904975b)))) (q (q (q (w 0x12e43a286b30b5a 0x53c238850f07aa 0x2eb447f82d3104e 0xc925a6c807169a) (w 0x2d3445282eb173a 0x22925a6c295100e 0x884115885d05a2 0x2cc44524b4d969a)) (q (w 0x201c5a6890d0c9a 0x2e765bb85ac969b 0x53c23883d516b1 0xa545a685da96b3) (w 0x2d3643b888f11da 0x9c25d6c6531735 0x19c45328bb3812a 0xbac0ad83270de6))) (q (q (w 0xa5412c864b121a 0xa545d688a50bb6 0x201c4478b4d1212 0x13e027808110ee) (w 0x202a040c2eb16d9 0x12cc2388b4d85ba 0x2e2c24a87a70e8e 0x2ede24c8702976b)) (q (w 0xde425b822f0436 0x1a2c3a080810652 0x1c8449689910df2 0x1424202871b0e4a) (w 0x2ee61ea82eb069a 0x2eee2ea861909a9 0x20e43da8a630866 0x2a842d24a6384b2))))))) (q (q (q (q (q (q (w 0x1e9449686b3080a 0x140c04085730f42 0x2ee441f8a631082 0x211c5da883d0f66) (w 0xf5432888310c8e 0x4c401c870294c7 0x18ac1c0837903fa 0x1c2451282bd0c5a)) (q (w 0x1bbc37986e31322 0x20aa5dcc5cb0be2 0x2ee4194822505b6 0xf54175815b0f66) (w 0x2d225dcc509069a 0x12dc117821b0a26 0xca45128a710992 0x1b9c49689e30e8e))) (q (q (w 0x1ea43d087a70df2 0xd342848bb90102 0x56c41987b3106e 0x171c2e583d505d6) (w 0x20fc12c8bba9693 0x2ed453183dd1692 0x20c4323884702b6 0x2745a64a638ca2)) (q (w 0x2d2453185de9693 0x1fac2ed882f052a 0x210a531c2951076 0x298e14a8a631666) (w 0x44c0ce86bd0d55 0x2fc0ff816f08aa 0x204316862b0176 0x287c13c8a25057a)))) (q (q (q (w 0x1bbc49e86e31322 0x17c4172824f064e 0x1a1634287a28103 0x298c16d82dd0f95) (w 0x18aa027c04f108a 0x1af62f882fd0aee 0x16bc2d383d116b5 0x12fc18782408f97)) (q (w 0x12645d14a6382fa 0xf043144b498be2 0x4ac3164b4d8786 0x28bc066412b8252) (w 0x118c2488458945f 0x4cc0754b5b87c2 0xb9c1924ba3828e 0x11b42574bb5842e))) (q (q (w 0xf0425b4bb987a2 0xd142ea4bbb877a 0xb6c16e880c977b 0xef41e185ac977f) (w 0x1cde16a87369783 0x2f0e011802101dd 0x1fa25e2c4630965 0x2f262388bc785ba)) (q (w 0xc9a5e5c0a90ee9 0xf6c3354bcd82aa 0x132a3e5c5af0f96 0xc043354bcf82fa) (w 0x8ac4264bd18606 0xb8c31f4bd38442 0x155c00588ae97ab 0x2e5a457c8fd11a6))))) (q (q (q (q (w 0x15442ae8b9791b6 0x15642b18b9697af 0x2f6626a889e972f 0x188a457cbd7115d) (w 0x12343164bdb8aa2 0x2c004877697bb 0x2644954bdf91be 0xbe617c827a97c3)) (q (w 0x7025f1c25f1679 0xc9a5f2c1c302d6 0x6140e14be7828e 0x259442e4be98066) (w 0x2fb616c885c97d7 0x2fbe13c8b0d04f5 0x2fc60bd818d0379 0x197438bc0330e2d))) (q (q (w 0x8944154bf397e2 0x22d43ea89c497eb 0xb6442947d591a2 0x2f3e25f8bce916b) (w 0x1ee25fbc2fb04f1 0xce42004a4d949a 0xf042574bf9867a 0x14dc3064bfb877a)) (q (w 0x2ffe1fe840097fb 0xaf2600c03d06fd 0xb44406412d825a 0x2fc0774c0385a6) (w 0xb6442d4c058292 0x55c1964c07904a 0x22f44e24c098452 0x23144e24c0b8fba)))) (q (q (q (w 0xf842004c0d8fca 0x304612e872e981f 0x294a609c2fb0c55 0x9743ba4c15849e) (w 0xd5c0c28a72982f 0x1dd2539c9e3125a 0x9744eb4c1981aa 0xbcc1924c1b84be)) (q (w 0xbd41934c1d842e 0x51e60e89c5028e 0xcb260fc52f1095 0x308e10e8c2182b6) (w 0x307a612c2d91021 0x9dc0e04c1f85b2 0x30a6168884a984f 0x20544e24c2b8a72))) (q (q (w 0x12fc32e4c2d8f5e 0xb644264c2f8e2a 0x16242ff863c9863 0x30d62e384ea9867) (w 0xbe612780bf05f1 0xe2261bc4bd0991 0x17ac4b84c3983f2 0x7fc0fc81bc9877)) (q (w 0x95c1f18680987b 0x30fe054877e84af 0x12ca0f4c17b03d1 0x2e22093c1270266) (w 0x25944444133897a 0x51e60481469883 0x28fa621c34709b1 0x14bc4e24c45843a)))))) (q (q (q (q (q (w 0x1e5438f8400988f 0x1e5438f84089893 0x31360878b5a9897 0x1752627c9530c21) (w 0x28fa1f9c3f304be 0x1842628c5eb0456 0x17ac0ad822b136a 0x257e237895e98a7)) (q (w 0xe0462ac7090f29 0x315e23783d50c1a 0x2eda62cc64d0bb5 0x12bc10c822d0ae6) (w 0x1d1c52a85af0b4a 0x1e5c3cc87090d66 0xf54287860d0f2a 0x2dc44c18752976f))) (q (q (w 0x12ca62dc2fb049e 0x1254557842b01c2 0x315a62ec46f07be 0x14c4285803d069a) (w 0x317e2378c5298af 0x31861ea814f138d 0x318e1ed8159138d 0x319661d89a918c1)) (q (w 0x9c24c3c22b130d 0x312c3064c6784b2 0x273c2574c4b88de 0x31a64ce85ac939f) (w 0x282a635c70b0dbd 0x1842636c5390442 0x31be1f084691892 0x31c604e814d14c9)))) (q (q (q (w 0x144c08986ad0e31 0xaf404282bb057a 0x13242e384008a27 0x31d61a6850d18e7) (w 0x13dc278820b0351 0x2e2629f8b888353 0x7040c0821f1549 0x65452188c304fa)) (q (w 0x199263bc03d0a0e 0xc3c38c8a63030a 0x14f429585cb07c6 0x29c463a8c6f0802) (w 0x1c7c3c7834d0a1a 0x11bc30887950ea2 0x2e941a489c494c7 0x2544e14c6f8812))) (q (q (w 0x18a263dc0f118f3 0x1c9c4c884291726 0x31462988c509727 0x31f630789a10b49) (w 0x13c263fc4950c51 0x1e542b6870915de 0xf54287860f18fa 0x24c43cb860e95df)) (q (w 0xdf2640cb890a7e 0x320e283836307fa 0x28ac642c9a10b4d 0x18a44ce85a4990f) (w 0x132445f83809913 0x14c462b834d0b82 0x2042645c3d5007a 0x26d430b4c8d85a6))))) (q (q (q (q (w 0x294c2e58428936b 0x1d8c3b086e10e16 0x10a2647c19509d6 0x17242e38a5318d6) (w 0x1962635c507191e 0x24ca647c25104a6 0x24aa648c0c1017a 0xa22649c3e507ce)) (q (w 0x4ca64ac2590526 0x26c07841338a5a 0x1a3436e452d8066 0x3266058841e992f) (w 0x12ca64dcb1b11fd 0x296c3a380eb15aa 0x327e37d8714993b 0x19aa536c18b14d9))) (q (q (w 0x48c097804d0cf2 0x27b4268404d8242 0x824105863e8cf3 0x3286223897493db) (w 0x257c19385c51281 0x2554307494182b6 0x329635986f49947 0xc9a653c3290b5e)) (q (w 0x32ae1778ca98296 0x32b643085eb10ed 0x2c7a657c03d0701 0x173c5ed4cb18906) (w 0x2a4e549832c9967 0x62c0ca84f71115 0x32de4a284ea996b 0xd0265ccc1b04e1)))) (q (q (q (w 0x2adc65dc25f04ba 0x24e40e04cbd84e2 0x268e4d184d4997f 0x220c2a5855d163d) (w 0x107c1da835e9983 0x3316652832c9987 0x1d12663c22b1689 0x191c2ee4cc98d16)) (q (w 0x333614a88609997 0x2dde25c8b770b5d 0xf40e18a7f01dd 0x191c31f4ccf8a1a) (w 0x15cc448866919a3 0x2c8c59a82e30ada 0x334e282822b02b6 0x222266ac70b0ec1))) (q (q (w 0xd8c6354cd79166 0x336e4c88a0e99b3 0x175266ec14f01d5 0x11fc6584cdf8bee) (w 0xa444974cb19106 0xfa42ea4ce184ba 0x3396323893699c7 0x2dce2158b7301d5)) (q (w 0x16b41958627096d 0x19c435986f30e86 0xf5428780f10d42 0x339e0ad822b007a) (w 0x11c41ea815516ed 0x33a61b1888696ef 0x28d24ebc0ad13ad 0x33ae11582f11536))))))))) (q (q (q (q (q (q (q (q (w 0x33b61ef83f71239 0x3aa677c2a90fe1 0x33c60a6840312e6 0x20ba679c6cb1689) (w 0x251c4174cf5854e 0x33e61fb88b299ef 0x221467dc44b0fe1 0x9f436b80ec99fb)) (q (w 0x10a42e18c7e99ff 0x1d843ae870b0f46 0x6cc2754d0189ca 0x1a2c34684cd06fa) (w 0x6ce394872d13c6 0x1392681c573139d 0x138c4454d058eb2 0x16b445581c114aa))) (q (q (w 0x100a683c3d5007a 0xf6c25c4d09925a 0x343615489509a17 0x1dec3658cc70fe2) (w 0x142c0c183d50b5e 0x3262687c84b0456 0x5543f888110896 0x1acc5d54c9982b6)) (q (w 0x326419686f51a23 0x148c3108cc107d6 0x135416a887b0456 0x212c29a8d0e8c43) (w 0x21ec310888905b6 0x1d1c543462185aa 0xcb4687c6f71933 0x345623881551a27)))) (q (q (q (w 0x21ec11582dd1022 0x1886310888505aa 0x345e1ea850f0b59 0x12dc68cc9b10655) (w 0x18f431f848d05c6 0x347668285ac9a37 0x6ca310c62119ed 0x22320d9c4ff0976)) (q (w 0x113268fc62100ba 0x9a46588cdf0862 0x18fc32086230b12 0xb8c17888910b9e) (w 0x188444682d510f6 0x22122c4c5d912de 0xf74205832316fa 0x212c40885d5043a))) (q (q (w 0x188c16d82dd04d2 0x21ec4b787f102b6 0x14345c0440b85aa 0x16d444283cd007a) (w 0x18ac443856d088e 0x1bcc4c88709141e 0x178c2e789610dde 0xb5443d85890816)) (q (w 0x25bc3f88621111a 0x102e2ec8d1f1112 0x2c5c2e480e304f5 0x2fa426581c30322) (w 0x14340c181bd17e2 0x8740ad887d1102 0x24f44f186711522 0x258437786f10de6))))) (q (q (q (q (w 0xd84217458985e2 0x27b4061872709ea 0xc8c18d88870dde 0xb8c0a0848d0942) (w 0x22442c5863f0c7a 0x60c522888b0b12 0x2c7c42585fb043a 0x148c2a385570ab2)) (q (w 0x188444688830816 0x21ec4b787f102b6 0x347c444886105aa 0x170c507440b905e) (w 0x1c9c4c885598856 0x16522c4c9610dde 0xec42df85b5040a 0xa54205420589a6))) (q (q (w 0x133e2e384ce8817 0x102e2ed82a70815 0x16563a985cb0855 0xf6c59b46218186) (w 0x29162f7862893db 0x71a58bc5c709c9 0xde259bc031041e 0x12545a387030696)) (q (w 0x2e062f789c496fb 0x1e0431785ed168d 0xfa420e4be98ae6 0x8bc5ce84b697e3) (w 0x3c25cec3db02ba 0x19b438487471656 0x2cae3bd87730ef2 0x1bd41a688ab1111)))) (q (q (q (w 0x189c445832b1512 0xe459585ad0ae6 0x2a261ea815b045e 0xd2425c8cc906f1) (w 0x15c43818b4708da 0x126424a85730aee 0x86c3814b2b87aa 0x1a2c35983790b5a)) (q (w 0xbcc10d832a9963 0x348626a88889a3f 0x1dcc2d285230a4a 0x1c0c5a383790e12) (w 0x1d1425c846d1a3e 0x126424a8cb10dea 0x21f43de8b2b07aa 0x25143824cb19102))) (q (q (w 0x62c10781c89a47 0x1dcc27385ad1a4b 0x13043828709128a 0x17341fd80ea9a4f) (w 0x66c14581710172 0x73a0b8c6a10316 0x1dbc2d683fb841e 0xc40b884e7128a)) (q (w 0xbc44308d270702 0x2fa42f684c105c6 0x19ac23686bb062a 0x1e9468f84b90cc6) (w 0x21f444086f50e8a 0x20bc1ea815b0f7a 0x16b401883fa82e3 0x5c434586b30702)))))) (q (q (q (q (q (w 0x12646588cd3105e 0x2a2459583d50922 0x21ec22487f102b6 0x2814223888505aa) (w 0x223432388910bbe 0x21f43de840b0c9e 0x2a7c2d241719102 0xd3426c88888b9b)) (q (w 0x111c4428171068e 0x102c2ef8647140a 0xd342e6888882e3 0x17bc63f46bb868e) (w 0x111c2928887138a 0x1aec2e688851112 0x22041c083470752 0xc42d287bd10fa))) (q (q (w 0x83c115882f039e 0x2e7431785ad05ea 0x1d0c384873f1322 0x1be468f87450d66) (w 0x9e22e6c4b70e96 0x69443082f11446 0xf7c2144a898316 0x20bc115832c9657)) (q (w 0x15cc44584f31512 0x264437c85cd0ada 0x12dc39f874b127a 0x2e062f68b808b9b) (w 0xfa2e6c3d50b99 0x8ac1c084050022 0x1adc35985ad0d76 0x1e843d387a5125a)))) (q (q (q (w 0xf542f6857118fe 0x214088401187be 0x1cfc3938b5b1452 0x4462f78463095e) (w 0x2ee435dc9a70801 0x18ba5adc46d0692 0xbcc2bb821b18d2 0x440888314973b)) (q (w 0x198c33586730d4e 0xf541ef8b5b173a 0x11242258887110a 0x56c0aa815d0fe2) (w 0x22040b885cd0296 0x224444687bd10fa 0xb5443d864f0c8e 0x16aa008c40b0bbe))) (q (q (w 0x1e94088c6b31252 0xbcc2bb821b0c5e 0x10ec14541719112 0xb8c178836710c2) (w 0x1be4544832b09ee 0x1cfc3a5893d1322 0x19ac0ae822f096e 0x1efc3de888102e2)) (q (w 0x10ee21d84f682e3 0xbc443081a50516 0x2ca41bd45cd85c6 0x19c4384874701e2) (w 0xe419586f30dee 0x19ce0ad83d5045e 0x86c68f81110de9 0x17343398b470aee))))) (q (q (q (q (w 0xd943f8888502b6 0x281424a8449088e 0x1c5418a86fb02e2 0x22443de887d1102) (w 0x446445888907aa 0x56c1958ca50b55 0x221c22485cd0fe2 0x16ac3b7899118fe)) (q (w 0x24a42af884b044a 0x20bc08885ed0ae2 0x140c28788891116 0x224444683d50a12) (w 0xb5443d864f0c8e 0x446008840b0bbe 0x5c62b98b931115 0x12442f7899118fe))) (q (q (w 0x118c67e467387ca 0x2ca625b84af02b6 0x22242008cc107f9 0x2214284846307c2) (w 0x19cc4968887088e 0xf54594873f0e82 0x2244446844f0922 0xb5443d864f0c8e)) (q (w 0x19ce008840b0bbe 0x20bc2e185cd0c59 0x140c2878b5b1116 0x221c1ef8b5a9653) (w 0x191c448888d1652 0x177c16a887b0c9e 0x1cfc4c880110816 0x20bc54484f69653)))) (q (q (q (w 0xd9c281850f1116 0x26445948885088e 0x22343df873f127a 0x21ec32786471122) (w 0x4420585df05aa 0x22140ad8cfa9513 0x21ec5448bb9096e 0x22341e885df05aa)) (q (w 0xcaa544c40b0c9e 0x173442586f9044a 0x20bc25c855f0e96 0x143c23688891116) (w 0x22140ad85090a06 0x281422484470fe2 0x224444683d11512 0xb5443d864f0c8e))) (q (q (w 0x1736008840b0bbe 0x1be4317859d0655 0x2a2639f874b1322 0x2a24594c3d5096d) (w 0x44417a84990296 0x21ec00886730b9a 0x2244327888d05aa 0x13c2008c40b0c8e)) (q (w 0x19dc025411186ce 0x152c26a404b8cde 0x12da337cb670b9b 0x1e8c2ac46739362) (w 0x156636f86db0e16 0x1f2c4f683ad095d 0x15dc2b885ef138a 0x18bc507814b02ba))))))) (q (q (q (q (q (q (w 0x1d0c3b987a30656 0x267468b46778de6 0x188467747cb8c5e 0xbc433b86db12fa) (w 0x8ac3de887d1102 0x2814153882f0a1e 0x19de6668891110e 0x3624cec2950021)) (q (w 0x110421e813f0116 0xfa404a84209513 0x2cfc442834719ce 0xaa441787f11646) (w 0x267443082f1054e 0x224400885d70cee 0x102c3278647111a 0x10ba008c2d510f6))) (q (q (w 0x69c146440b99aa 0x2cc55b428d84c6 0x28ac178895c8cef 0x275e4eb89c2933b) (w 0x2ade29185311a41 0x41a5adc97f085d 0x125c1854b938286 0x18344474b9d892a)) (q (w 0x13944e280110a22 0x125c25483cf07ae 0x10bc1bf85c30b8e 0x254c3458ad3085a) (w 0x1a743508727128a 0x22040ad80ef0d36 0x141c1b187bd10fa 0x2d6c5674bb9807a)))) (q (q (q (w 0x31a632685d896b7 0x2a8a581c4fd1605 0x2042551c4fd0ae6 0x118423b841f0162) (w 0x2e40188b929963 0x1d1c216837f0972 0x1e543cc87270e12 0x10a25c9c6110f1e)) (q (w 0x11944b64cc18e56 0x2ca4257812908e6 0x19344488a05141e 0x2644359874710f6) (w 0x1e5c3cc81f90456 0x183c63e8a0b0f1e 0x223c3de887d1102 0x25b61ea88870022))) (q (q (w 0x333630689a9095d 0x110c2e9863b050d 0x177a53dc0d314f6 0x1ad42004cd3853e) (w 0x1c7c673c74719ab 0x1e3c3ca87990e4e 0x224450285e50c22 0x33be44383df08de)) (q (w 0x33ee281836306fd 0x6942918aef105d 0x33ec44584f709a6 0x2e456f4aef87aa) (w 0x2bbc018836d01fe 0x12e404a83470286 0x1d1c6768aaf0802 0x1e6439387090e3e))))) (q (q (q (q (w 0x11bc308878f0f2a 0x1e5a577c3d507be 0x185c287822b1156 0x134c0d28523105e) (w 0x20c06448ab89ee 0xd8c214842d092e 0x1c5434b88ab1116 0x2abc20083470692)) (q (w 0x220438f897d19da 0xf7c237827310fa 0x2adc30b40c987aa 0x179c2f480c90f2a) (w 0x33bc325888d15de 0x1efc1b3829f01be 0x22142378449110e 0x444478cd30896))) (q (q (w 0x273c0b8873e8193 0x22342f283d5095e 0x19343298891140a 0x11bc1ef80c910f6) (w 0x11242258887110a 0x326008888f19a6 0x271c0b8c9a90c2d 0x111c44283d508de)) (q (w 0x1fc4298815b16de 0x22ae008888f0192 0x184429185c317fd 0x1d0449689530c2e) (w 0x22141ea846f138e 0x56c008888f088e 0x1acc2878d069353 0x1fc44d48b6e939f)))) (q (q (q (w 0x22ae45588890192 0x149c4e78219168d 0xe045db88890692 0x143c01e8c57095e) (w 0x1ef443e888107aa 0x11bc32688910bca 0x1c243cd86cb0f2e 0x1e643a38c630f2a)) (q (w 0x300a4d4c011111e 0x6940e449cf842a 0x1694281888b15df 0x27141a4837897ff) (w 0x1e042b8859d0e06 0x1a0c374830517fe 0x5242488929139e 0xf5463084b9095e))) (q (q (w 0x9cc3de887d1102 0x1e54384878f1322 0x1d1c63187970d66 0x18444d4882f0f32) (w 0x11bc32688910bca 0x21ec14c8011111e 0x3243f888871156 0x13f44ed4305841e)) (q (w 0x22242988aef1116 0x1e543a8820f060a 0x179430889a9105e 0x223c237864d1122) (w 0x22ac43d82990022 0xc1606487f1110e 0x167629885091415 0x140c2b687111115)))))) (q (q (q (q (q (w 0x22244948a0b0b56 0x20bc18283d50b3a 0x18443cb86b31352 0x22442f280c90fe2) (w 0x22ac43d846f0c9a 0xc16008888f110e 0x177a374cd090e81 0x21ec14c89cf888e)) (q (w 0x221214cc8871156 0x1e6214cc299060a 0x332182c611193a 0x2994455c0ef0132) (w 0x22ac0784aef807a 0x222c0c584ec9157 0xdbc1bb8923039a 0x2bbc41788ab0062))) (q (q (w 0x1e4313861b0d2e 0xcb425c84b3041e 0x251437c866d0e8e 0xbd43c7879b0f32) (w 0x2214237895f0c22 0x220414a8b6f088e 0x56c44382730f7a 0x194c43d80c90fe2)) (q (w 0x223432588910bca 0x736008888f0532 0xc7214cc2d91095 0x270a1bbc639041a) (w 0x1efc4e089238116 0x3240e6842704b2 0x31744eb888495df 0x1e9c496870b0e8e)))) (q (q (q (w 0x222c2b98c7f0f42 0x3243f8819f034a 0x1794329888d039a 0x44447864d1122) (w 0x44615888e97ff 0x315e0a789689857 0x31761ea85031435 0x2bbe12c8aef0511)) (q (w 0x32761938a5701dd 0x1842669c991159d 0x56c2f289ab9356 0x192c43d8891140a) (w 0x1fc4008888f0ca6 0x33f60e684270192 0x341e5158511028d 0x26444a986f30c52))) (q (q (w 0x179434d869d0ce2 0x2bbe14a8aee9a13 0x22040ad8d0914c9 0x3243f887bd10fa) (w 0x73424a8011111e 0xf7c2378ab89a13 0x15c406089ec9a3f 0x18a407584b70aee)) (q (w 0x1e644c8866d0e8e 0x348624a878f0f36 0x22046908c2b1455 0x3243f887bd10fa) (w 0x342443d8653111a 0x4444781cd0bca 0x15dc2b889c49a43 0x1e3c4c886291a4f))))) (q (q (q (q (w 0x5640a48c2b1456 0x1ef443e88811a42 0x223c2f280c90fe2 0x22340e684950022) (w 0x3426684887b0ca6 0x275e44581a713ad 0x444478ab70b4d 0x8ac0ad88949a43)) (q (w 0x192c326888d10f6 0x3243f88d091122 0x2e7610d8b9c912b 0x56c193832d0966) (w 0x1fc413987bd1102 0x33f444681cd0192 0x28142f28ba89a13 0x21ec694c64d1122))) (q (q (w 0x1be43a18c631a12 0x1c9438f888d1322 0x11bc5578cfd0e36 0x1fc4008888f07be) (w 0x34ae0e684270192 0xc2a5ffcbff15dd 0x3ac117821b0182 0x1be43368327065a)) (q (w 0xc9c5ce832c8617 0x34b62f3860e973b 0x34be10d878b138a 0xd62696c5271a59) (w 0x33ec27580130976 0x1bf428183d506f2 0x1d8c3cd8d2d0e2a 0x56c312830b0e1e)))) (q (q (q (w 0x165c5ff887b0caa 0x223c3de887d1102 0x3243f882730022 0x73469583630316) (w 0x225441781a51116 0x2e44c6430b95de 0xc9c5d880ea9a57 0x1fc40ad86f90cda)) (q (w 0xbcc4e24d318192 0x18a406083d70a22 0x10bc25b8a2b159e 0x1cc43a5879b0f52) (w 0x28140ad85e51a62 0x194c325887b1122 0x222c1b1830b111a 0x220444a882f034a))) (q (q (w 0x4444787bd10fa 0x73421380c90fe2 0x193443d430b95de 0x4430b888e912b) (w 0x28140ad88949a63 0x1e643a384af0972 0x223429b83d11a62 0x44447847319fa)) (q (w 0x73421380c90fe2 0xcb41178d08912b 0x1e6c3cc86f90e8e 0x223406487f102b6) (w 0x1acc6904d0999fa 0x16642d18b9d0dea 0x12e425983db0b42 0x73413987bd1102)))))))) (q (q (q (q (q (q (q (w 0x223406487f102b6 0x223c684861719fa 0x30421543db8022 0xcb4117878b173a) (w 0x1cfc3a587270df2 0x185c2e185e907b6 0x33f44468d090c22 0x9cc3de887d1102)) (q (w 0x444478895039a 0xf6e06487f102b6 0x56c19682250531 0x11dc40880c90fe2) (w 0xa66008888f07b6 0x8bc69784971651 0x7343de887d1102 0x3243f8815b112a))) (q (q (w 0x4444783db08ca 0x1bdc3a386f112a6 0x56c59445998532 0x1bdc3a380c90fe2) (w 0x15d42d645a18532 0x275c5cec5050b47 0x44447846f110a 0x222c28185a299fb)) (q (w 0x168e67e882f034a 0x694445803919f5 0x20bc01b8c7a99fb 0x12a42d189c519fa) (w 0x34b42cc85a1092e 0x254c33887090d66 0xa6437886f30dea 0x7343de887d1102)))) (q (q (q (w 0x3243f8815b15de 0x223c1ed889508ca 0x341c63f42998022 0x1d044c886f912a6) (w 0x12a62f2873f0e96 0x16660088c1f111d 0x264463f857913ad 0x17942cc8a2b0f1e)) (q (w 0x27122ccc011111e 0x2b3c17982f507ae 0x16640a386ef1322 0x21f444084a9096e) (w 0x1fc40ad8aef0f7a 0x221423b88110192 0x223c1ed846508de 0x109c50288950022))) (q (q (w 0xa64446864b1122 0xd1c2114147839a 0x1c24214837b07ba 0x12dc39f87430e4e) (w 0x19aa254c3d70072 0x171c06084ef0afa 0x25f43ae8429085e 0xbcc17a89c48b33)) (q (w 0x166437983270b43 0x263c2774599862a 0x16642bc84c118fe 0x69444583630952) (w 0x28142f28147105e 0xa64446864b1122 0x11bc1858885012a 0x56c1ed846108ca))))) (q (q (q (q (w 0x223c3de887d1102 0x109c06487f10022 0x2254577818b039a 0x143c55b896c8193) (w 0x22342138bff105e 0x4444785e50ca6 0x32443d864d1122 0x11bc20440c9839a)) (q (w 0x736008888f028f 0x1e5426485c10c19 0x2474390871f1262 0x14c426283f708de) (w 0x176a14cc34d0a12 0x27cc30b430b853a 0x12a65dc888a87b7 0x1c82064c0c9126d))) (q (q (w 0x33b427585998d1a 0xde22d1c4c50976 0x290444683d51566 0x1a2c2168ad3018a) (w 0x1c6c3908727128a 0x21843de887d1102 0x22561ef83630192 0x25b624b848f1389)) (q (w 0x25b44c7ccc1095d 0xf5452a85750076 0x254c39449d786c6 0x148c214860d13e7) (w 0x170462c84d3140a 0x44447868d09d6 0x3244308195084e 0x281252ac3630a0e)))) (q (q (q (w 0x2954396842918b2 0x22542008347084e 0xd8c23785a31112 0x141c0648861032a) (w 0x22141ef8011111e 0x19342ee4ab38896 0x29543968429140a 0x222444a8401068e)) (q (w 0x44447846f0b46 0x3244308195084e 0x2acc1ef83630a0e 0x22564f5842e8b47) (w 0x194c44683d51a05 0x224450285e512a2 0x27ae2138011111e 0x27ac52ac64d12a1))) (q (q (w 0x22324f5c5a3110a 0x2d944a885730ca6 0x17944f58cb107ba 0x221452a8891140a) (w 0x444478ab30b46 0x31aa2d1c363084e 0x18941b18427140a 0x8ac4ea49eb85e2)) (q (w 0x27561788ceb0ae6 0x21ec06489eb10c1 0x26fc38749eb8b46 0xd1c56583790956) (w 0xf7440880b1084a 0xf541158cb108ee 0x22444a8864b111a 0x44447844b13d6)))))) (q (q (q (q (q (w 0x168c43d83630a0e 0x11bc44240b188c2 0x2c6008888f0162 0x34743b086b713ad) (w 0x141c2e085c309d6 0x32da255c3d506c6 0x18445c9878f0b8e 0xf6c29b85270956)) (q (w 0x192c44683d50456 0x1ef443e88810bba 0xd8c05889eb1122 0x32443081950a0e) (w 0x4444785a310f6 0xd3c1a48ab08957 0x2b4c2758401018a 0x1c9c4a2871f085a))) (q (q (w 0xf7c1b1878f0f2a 0x8a40ae832c92a3 0xbb41a489c5137f 0x24b46558a530802) (w 0x1d8c3ad86f90dc2 0x17042f385e909d6 0xf7c4a88611143a 0x2c4255844b110a)) (q (w 0x141c1b185a310f6 0x1ef443e8881032a 0x3244308011111e 0x177c22588b28163) (w 0x22442f28c7e8957 0x26442788acd0ada 0x33b414c871b111a 0x112c44283df08de)))) (q (q (q (w 0x109c1b38011111e 0x12ac2ef88890f7e 0x2712058c0b11116 0xcb465582ed02ba) (w 0x268450d4299864a 0x221a255c5e50c1a 0x2c63f880b1132a 0xa622d1ccef1109)) (q (w 0x119423985e70df2 0x16bc1ed8a0b0ef6 0x1fc415480b092a3 0x275e2f486108163) (w 0x223a4f5c2b10bb5 0x32c250dc011156e 0x221422580b3132e 0x223450d861708de))) (q (q (w 0xac4008888f0c96 0x1124502499793d6 0xbc456785df1563 0x4444789971122) (w 0x2ace15880c910c2 0x221423783df19a9 0x11242258ab1110e 0xac4008888f0bbe)) (q (w 0xac4559887b18b2 0x264449689530e8e 0x1bbc37886f70e4e 0x2ac63f880b1105e) (w 0x223c224844b0b45 0x62c0e445a38022 0x2b2e15885de9567 0x309442545a38b46))))) (q (q (q (q (w 0xc94193822502aa 0x222c224811095df 0x16ac281856d0bbe 0x1ef443e888112a2) (w 0x223c06488610f7e 0x22124a8c3d50022 0x4444789af138e 0x271c1908950938f)) (q (w 0x22341ea8a1b15de 0x1acc3a389eb0c96 0xac42d187970f32 0x25444cb85a292a3) (w 0x265e325894692a3 0xac44a88c5910f5 0x27cc30845a38b46 0xde24a8c5e915a6))) (q (q (w 0x168a45fc4c9117e 0x1fc4058882f1562 0x168e32585da8163 0x2e7a4e3c2b11329) (w 0x9f24f9c7810ae6 0x2a943358a1b991e 0x7040c2817d0452 0xbb437086cb037e)) (q (w 0x2e9c2dd4ab185de 0x1efc251823502b6 0x156c674848d1106 0x15b431f864310fe) (w 0x2e2427384eb1096 0x2ac43a587570ec6 0xb8c17888910c96 0x220c3de887d1102)))) (q (q (q (w 0x21840ca8011111e 0x12ec058803d0192 0x1b2c61380ee846b 0x16bc3bd8aef8cda) (w 0x8ac01e815b07aa 0x16bc5aa83809727 0x26404f8658973f 0x9dc33580ed174f)) (q (w 0x2bbc0e08be502ae 0xbbc176866d0d96 0x114c23d811482af 0x2261f180890806) (w 0x22432c818519ad 0x1a6c3508a99198e 0x9dc13a8ba701da 0xfdc008888f031a))) (q (q (w 0xf40ab872505de 0x1ef406488610162 0x226353888110fa 0x2c404f834f0399) (w 0x7360ad8a64822b 0x38459642758162 0x323c13a827d0162 0x1b2449e8a5b022a)) (q (w 0x1c3c04481c10d82 0xf40ab874b0e4a 0x1ef406488610162 0x19aa044c88110fa) (w 0x55c3a5808918c6 0x21f444082ed05de 0x2184008888f0f7a 0x226058803d0192))))))) (q (q (q (q (q (w 0x32d40e089cb04fd 0x38644383670186 0x22605880891645 0x218401e87bf01c1) (w 0x3c213ac0c90162 0x1bcc2108671012a 0x56c59f8b6b068e 0xf413a83e9088e)) (q (w 0x22604488850162 0x444478ab71725 0x32443080890162 0x2b3c56a80ee8113) (w 0x1bbc37989910ce2 0x192c448815b16d6 0x223c1f484470bb2 0x9d6058803d0022))) (q (q (w 0x70425c83d71619 0x2a443a3811501de 0x1bcc37b892d0ce2 0x56c2378b6b0de2) (w 0x21f44408275110a 0x3244308011111e 0x22444680b1007a 0x32443087bf01c2)) (q (w 0x2b32070c0b1007a 0xd34445837d06c2 0x2244058803d046a 0x335c064886105e2) (w 0x220444281570e1e 0x223401e87bd10fa 0x218407080b10112 0x2b3425441158192)))) (q (q (q (w 0x111c44383670186 0x224432585d9022a 0x223407082ed05e2 0x32443087bf0112) (w 0x260c13f40898162 0x15b42f282f10c56 0x13dc27888910316 0x221c1b380c3159a)) (q (w 0x2184008888f0f7e 0x2242070c0b10192 0x111c17885d90c96 0x141c44580e104ea) (w 0x2184044850f111a 0x143444488b30192 0x5f449540898112 0xf84187853d0a56))) (q (q (w 0x247463a809f0132 0x220449689e314e2 0x143405887bd10fa 0x223c442846f1112) (w 0x2fc38140e18022 0x1a7438380ef06fa 0x14341a6815b01c2 0x1ef426e89651112)) (q (w 0x109c01e80c910c2 0x2502070c0b1110a 0x2214070888b032a 0x3244308011111e) (w 0x223411482170162 0x22410e884b0456 0x107c22d84a6822b 0x32844d28a89027e))))) (q (q (q (q (w 0x12ca0abc3e9088e 0xdf213ac62d139a 0x24f4345827f036e 0x2e4077869b0d42) (w 0x118413a848d087e 0xf4210841f068e 0x11dc182430f87d2 0xc3c04a80b51022)) (q (w 0x22442f2815706c2 0xfa42ec864b02b6 0x444478115088e 0x2c4064886101be) (w 0x456044822b111a 0x222c28382351881 0x192c2ec844701c2 0x218408a82f11122))) (q (q (w 0x223411482170192 0x22410e884b0456 0x4562e5842c81c3 0x222c0ca836304fa) (w 0x1a6c566893d0e4e 0xbc4190889101de 0x30c115888d007a 0x8d605880c910c2)) (q (w 0x32443080c31771 0x2b3444543058162 0x19b43d44305860a 0xc3e0ad8a0f01de) (w 0x8d418288910bca 0x38444383670186 0x2241158217111a 0x4444787bf007a)))) (q (q (q (w 0x22605880c910c2 0x1e9c370870b0b29 0x109c5028a0f0f52 0x32443080b10186) (w 0x4444785e50c4a 0x8d623784b281c3 0xf7c48b430582b6 0x9f42e484ea87c3)) (q (w 0x1cc439686e10d1a 0x9f464b84ea88a7 0x114c21685cb0b8e 0x2232229c0c306c6) (w 0xb4442582211482 0x1d8c36581c10546 0x141c01e808910f6 0x32443080b1032a))) (w 0x294c05f83068953 0x183c19504fa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,1053962173398220947),(5,1053962173398220963),(6,131952268165232),(8,16980066362),(14,130868728892618215167950853),(31,9740061028098951421956),(33,10201727113),(37,1582216129874555527191914881269764),(38,25942680003083386629978382538154258800297690316804),(39,954865386859462780),(43,14942214005766452543494),(45,864796144299327633),(46,16980517093),(61,15679948653028559650824),(64,2576145813759862172041821817110553),(68,102258943934505),(88,12482723864),(100,12483747898),(101,10256777031044749778962),(102,10256777044239291965458),(107,76774833298840821064843447),(108,819742003801809042),(109,963857191877664914),(110,963870386419851410),(112,837739355518255162),(124,55617081717386495095152791),(128,65289853292827638014066824),(136,130857387606150),(138,1540278906014556182),(146,235851418828832),(147,193520220758039),(149,1720444884831445023),(150,94905178124557991190716439),(153,13134563722822712401961),(155,130869688240410236721250326),(163,1531292598487515156),(171,9371914380475614281880),(175,1582186419313723367543556622385158),(184,194072191795292),(185,124825206662251983023669283),(205,10846928735012546469922),(206,10847144907794660253730),(212,1040440377788924066),(213,1035923583082487970),(214,1035927981531652258),(216,11806208963692498034720),(217,12654930360856406949929),(230,1261043632543309844),(244,90671207561213339947524108),(258,633902075796053851399306125517),(280,1582186420220897410657437207363590),(281,2271823009066154195719340926566406),(282,1585335794620080160),(283,7600927850414539522182),(284,8892258491165993844870),(285,869295894763479176),(288,1860053722890649650),(289,7600927858112060326022),(291,9445881522748665946302),(299,15385134050510079746067),(314,4686022485559986339872),(326,1040435979809480854),(331,869295345141883030),(332,53171269989667405922270528087676813318),(353,1148520721598988442),(367,1053962173263904832),(379,1396148323769245737),(380,1396148323769114649),(386,12987070829527696941081),(387,28317999310443047912057692563639223274493819617286),(389,17181368489),(390,510088726914318432774606946438),(391,314473645426011072901985517576),(393,9408767324131020636294),(394,14499618272979467206722),(396,9408767324130752200838),(416,108312768168070),(417,13355991186),(418,116009349562502),(428,11953940565911115702276),(430,14228750533),(431,15302492357),(434,179227241136199),(435,14362927238),(436,15436669062),(443,9482702919763586662558),(452,277332120402588647808542720046),(454,112710814679174),(459,120407396073606),(460,129203489095814),(462,128657491853447),(493,37783101313563760603562032),(496,12617964806318856790041),(505,16779010195),(506,981902380739747986),(509,101166412267569),(510,15839567941),(517,1616843949111558166),(541,1040450825363964055),(553,3837386685925653004313),(556,124826092304153396034289690),(589,21103644603738431038246131263311314950),(590,837765198806908986),(591,12913288357382577635358),(594,122610177982622),(595,139652943790238),(596,1616894527720079401),(597,314474553079800153585719410768),(602,1585317101982449691),(615,13134568224771864559652),(636,127006881923183),(649,28683330126454147512456834814838538996538088325143),(650,13134581738870691110980),(653,124826092376219787239112746),(662,10330361346456203501573),(684,11474446822682902642710),(687,16980418733),(703,13503521126143666995246),(704,13503584177088541573166),(705,13503584177088541540398),(706,13503584176538450182190),(708,38386863152499239562715158),(712,1080995317913796782),(713,1144046262788374702),(716,2941269),(718,4612235519711112724528),(720,21103644591356310488466182758950109190),(721,17114734776),(742,16980467941),(743,140754468954238),(781,119688341966159519812812806),(784,103374594981762692249215001),(811,27404360062709763976092039114932252269254893764612),(812,14499438098204019703812),(813,1825580282690812405835944039596036),(814,14647012050793696116740),(815,14794586003383372529668),(816,14794766178158820032578),(817,14610172612439680614406),(818,15089733908562725355524),(819,2150158270771006118235230364327970),(820,139105066270805),(821,14462598659850004201478),(822,3547417),(823,9372085532107076313286),(824,3449113),(825,176477925146656),(826,3350793),(827,972894630655230105),(828,12581165904211053412388),(829,25942680000359466078481550488527759928556655788036),(830,129660245848911147956273160),(831,16980598910),(832,1878068121400131634),(833,14794640053176776130566),(834,1724945734069534770),(835,15089787958356128956422),(836,1945622115810689074),(837,3481929),(838,3481959),(839,3219733),(840,3252501),(843,3252503),(847,1711436586065731685),(849,3121433),(850,3121509),(851,3219739),(854,3350811),(855,3416349),(856,3547421),(857,3481969),(858,106398090122422733054296133),(859,3514697),(861,1589821251701588036),(862,1720444884227678255),(863,3350823),(866,125908645748885),(867,1585317651738239001),(869,3547433),(870,3350827),(871,3416365),(872,37783433354926297895436300),(873,3547437),(874,13208337187768711700518),(875,2547993),(877,3449143),(880,3547447),(881,3383611),(882,3416379),(883,3547451),(884,1589821251701587988),(885,3350847),(886,13892862098),(892,3547457),(893,3252551),(894,3252549),(896,94568872820780),(900,3449161),(901,3514711),(902,92369849565224),(904,130857387352233),(905,1148555359906414687),(906,14610298737421724516418),(907,89464347790447414392070149),(908,15053020595190753755202),(910,2695489),(911,3449173),(913,187475122028636),(915,3383639),(917,2892119),(919,139648849559678),(921,125355198398564),(923,16979066908),(925,89070912028700),(931,3514721),(932,126454710026342),(934,2941285),(935,1441187619047448601),(936,3449189),(937,11437373172956055093273),(940,3023207),(942,3449191),(943,117658617004118),(946,105563989098560),(948,100066430959670),(954,89070643593240),(955,138549337931900),(958,302088503152122026567353647124),(959,116559105376340),(960,14093884496544566927422),(961,66498779337624997000790150),(962,1720444885033214014),(963,1067470223769706644),(964,12949965645805820968966),(965,1393950400650569263106893410370587686361759750),(966,3407558715987607596069618431606788),(968,209464549146656),(969,10478313619556520902676),(974,3137857),(975,140203505017030),(984,129659065243779632468205576),(995,141304223744064),(997,38387564232372774873989161),(999,1477242804882448409),(1002,564532698138107373520033136656),(1019,89464348029139844178714632),(1035,16980517080),(1050,12987588775371151245336),(1063,1531274456545263635),(1075,2695449),(1087,1148555907514859578),(1098,1481735960290443286),(1109,5679763009679351701557106230632456),(1111,9335119983066211024996),(1113,1876180),(1114,116558769324076),(1115,111225344855152482161532973),(1117,12544200348022893346825),(1119,32644834507279763107266628),(1121,89464347821972611783745544),(1123,131953811390528),(1159,1585317102452211741),(1160,1585329196409028637),(1161,103374594981762692249214998),(1162,12618969110134936494111),(1164,1396170314471628838),(1165,886458763938104537795170590761),(1167,1769641),(1168,131955891765288),(1169,12282159251),(1170,104465887019143),(1171,208915598770235),(1172,1876077),(1173,2150158270771006118228631549427716),(1174,3416405),(1175,4340891272430838540123357421125766),(1176,3481957),(1177,1582191371073917402547305542893572),(1178,25942680003081725013854013281011702741382419578886),(1179,2097335),(1180,2629929),(1181,100617260572820),(1182,3383607),(1183,2629943),(1185,255035295425001064963609272352),(1186,3383655),(1187,2097321),(1188,16778936503),(1189,828759099802067089),(1190,117110337847449),(1191,14295687321),(1192,563000537063809094),(1193,3416445),(1194,3121473),(1195,176480005865564),(1196,4612235508163824566304),(1197,2629917),(1198,209461327675424),(1199,4612235504315533869081),(1200,175926223028249),(1201,6789194545579406074001),(1202,16175112365),(1203,2097345),(1204,1585335794619645981),(1205,1396148323769171990),(1206,2150170652891555898194181360844806),(1207,2097305),(1208,1711436586065502237),(1209,2793753),(1210,999917878962200774),(1211,1724914395571945504),(1212,137453652058290),(1213,129757741752525),(1214,3449175),(1215,3137879),(1216,127006882062505),(1217,3137847),(1218,1720497661725851758),(1219,11806425149668885504025),(1220,1585336893997506592),(1221,139102315307186),(1222,12752183446),(1223,3468402264857373179974),(1224,3383679),(1225,1585318751585706013),(1226,14429913241),(1227,17114734761),(1228,990910679573004436),(1229,1445725307562475582),(1230,4686036004053637849120),(1231,314473646385435442063478226985),(1232,3121521),(1233,129208120287430),(1234,972895731307823254),(1235,2892117),(1236,63309696356425831310463149016567062553),(1237,563017029939593248),(1238,14295695513),(1239,1745049),(1240,2892097),(1241,176477925244960),(1242,4612172457769041264672),(1243,226503757905952),(1244,15772459181),(1245,125908645748947),(1246,972894631594459205),(1247,175926222856209),(1248,529893954154155093579896340614),(1249,1499284),(1250,2150158270771006118235229424582662),(1251,14429790361),(1252,140751918506168),(1254,3137889),(1255,14430150840),(1256,31132238197548901095252000),(1257,17181638839),(1258,4685981958109330333737),(1259,208915598639195),(1260,954858789118541908),(1261,13134568226422474448981),(1262,869289847181066376),(1263,187472907206688),(1264,188572553150496),(1265,3416421),(1266,3023205),(1267,34155991781781554552184868),(1268,140753663287472),(1269,17181253785),(1270,2292174755704786923710473293774854),(1271,76774759507355977991307414),(1272,828762948092846230),(1273,314473646385435442613838135344),(1274,208915598639163),(1275,1711437685778587693),(1276,117109935120537),(1277,132506923606212),(1278,1153061709319864540),(1279,1040432681274646664),(1280,1085468676877262984),(1281,17114833112),(1282,1144031965579305018),(1283,3137917),(1284,4686036004055584038967),(1285,37783433377477285340905520),(1286,9408681751889541742742),(1287,1720444884831887422),(1288,138001259675772),(1289,9335025397028340605076),(1290,9335119959969353203776),(1291,13171484234767120597040),(1292,107598346003851213390831652),(1293,973114565064546966433114931204),(1294,208915598639155),(1295,1396185707433091094),(1296,3121493),(1297,1720444882952634419),(1298,11585127269531094761514),(1299,1477237857080344593),(1300,1540282755446382614),(1301,208915733127276),(1302,13577312604388730609681),(1303,1744450650320982405170890815881220),(1304,131407411822770),(1305,3121463),(1306,1441221704109449264),(1307,132506923622598),(1308,1139531116543770772),(1309,2555863408085367002833756348465158),(1310,9445602264932320223377),(1311,4612235516959917473817),(1312,16174817464),(1313,10920936392636995239944),(1314,1720444884026638427),(1315,114861087508179586827198500),(1316,15385147566807795408932),(1317,116012168552597),(1318,170436516528135),(1319,4612172442925231693872),(1320,4612194960923368546349),(1321,11437445230550093021225),(1322,1148535015921352857),(1323,2629913),(1324,1265547233580154912),(1325,3514649),(1326,139653815451748),(1327,7010591510958326489251),(1328,16980418765),(1329,309521885785468466657648517126),(1331,1144031961552691283),(1332,1261030437598470164),(1333,140751918268569),(1334,828762948696006695),(1335,7932955736791659724953),(1336,1531279404817883156),(1337,126034354072502717410082821),(1338,1531279404347662356),(1339,1261043631469543444),(1340,13134590746619500208164),(1341,636378257183647716534449004697),(1342,2398292919958219440136),(1343,2433305),(1344,139654956302364),(1345,16980517033),(1346,257522660409556646080314417160),(1347,193521630543904),(1348,65289927305006456155340949),(1349,1337604827618082848),(1350,257511175503540295367609548808),(1351,1261054627659620377),(1352,3449129),(1353,31434469602905265302405128),(1354,16980123832),(1355,8523251547150365376681),(1356,3481897),(1357,11843273600171703156777),(1358,139654956302400),(1359,15369535597),(1360,15368822853),(1361,13208440776058035019846),(1362,1582191373794443236556237485244420),(1363,2097301),(1364,1531291499445788692),(1365,11843201542577665228825),(1366,26296534919090384597680153),(1367,1531292598487629844),(1368,39553047836504921364108607900427073318759220445190),(1369,101166882299943),(1370,508953489888747545),(1372,4612235508165166907412),(1373,1477237857079926792),(1374,26296534932601183614009369),(1375,208915598884893),(1376,208915598368797),(1377,238048629997600),(1378,139104395919544),(1379,2941225),(1380,1400637077976170504),(1381,14496899225),(1382,140203907670214),(1383,1720444885033271358),(1384,1891580571160510556),(1385,188022595969094),(1386,972895731105652759),(1387,1477290086768123929),(1388,140203907670182),(1389,1657386792527921200),(1390,1080989263283986477),(1391,1540278907021344790),(1392,1531291499445788740),(1393,14021056788618216644676),(1394,208915733127260),(1395,13577880060690558484528),(1396,1153054011597127791),(1397,132506520682669),(1398,828759099801927719),(1399,8782540868951955669640180626825224),(1400,7221379649562506696173300260044821),(1401,972895731106496607),(1402,89464348038150891455676424),(1403,12101519022649772417032),(1404,7896044164967907401751),(1405,1148548761762881719),(1406,12617996332616766644249),(1407,14021056788618216644628),(1408,13208364209916567396390),(1409,13208440776058035019814),(1410,16174817449),(1411,3023145),(1412,10957874945921974403120),(1413,111225344855152482161369129),(1414,1582191373794258791633498526580740),(1415,116559843393620),(1416,1531274456545263621),(1417,51510160895823749418672850371321397252),(1418,106179065807071620372715647736749119029252),(1419,13208364209916567248966),(1420,8634058124478226071580),(1421,454910294360301593),(1422,13134590742770135441444),(1423,8634058124478226317370),(1424,1153061709117382719),(1425,4169347002364974145561),(1426,1441187619047579689),(1427,16778936483),(1428,193521630560288),(1429,1540282755446382662),(1431,15503507567),(1432,508953491499458585),(1433,16980517048),(1434,279807698175840944120450514969),(1435,828755251309191177),(1436,1396198906136059959),(1437,623994319924183908286225260569),(1438,138550478782588),(1439,4169270441171308847129),(1440,90673421170501635002310673),(1441,137453652074674),(1442,10920981424784978247705),(1443,2576128491666956894692379767996422),(1444,210015244214303),(1445,138551418126364),(1446,210015244730447),(1447,107606942186582413404307476),(1448,13208337187768912887846),(1449,108202698242202934377373737),(1450,3023177),(1451,13208332683067693391913),(1452,34156213156230583998980121),(1453,38388006882169102111588374),(1454,314468810017952585957522128902),(1455,4685981958109330366512),(1456,13577880128860883583024),(1457,15053020596840490975298),(1458,38387896273766103323918406),(1459,1144046262452805830),(1460,115460311799385593230114870),(1461,1441187619047604249),(1462,14093884491596093177915),(1463,1769655),(1464,1720444882482872379),(1465,28412966863725374375903252),(1466,38387564200831634362466336),(1467,34156139369254290301779997),(1468,1531270608053313561),(1469,1265563178176757782),(1470,245450340818129896449835099578030279812703852054052870),(1471,1053962173263822902),(1472,2576170576490284032236265043787782),(1473,963857191877664917),(1474,64684320575458385446764693),(1475,6004286544720233937447001899868168),(1476,107599010100150317097525289),(1477,1720444882482896955),(1478,1072111691360818322734651219976),(1479,15503769711),(1480,15938455309578213556260),(1482,982950687764291910316884803588),(1483,9335119983066211524720),(1484,1071970524056567910),(1485,17181450423),(1486,111225344832621287737516073),(1487,34156139369251541724037128),(1488,11806488200064876650521),(1489,10330604558978157584404),(1490,186923084324884),(1491,118780098020886115820675078),(1492,14093884496544566927454),(1493,1657386792527462441),(1494,16174817463),(1495,12282150975),(1496,12281438231),(1497,12349489173),(1498,1441187618846269481),(1499,21104030036377521666098929206665740294),(1501,23622967328),(1502,1125997774250328198),(1503,16978903068),(1504,1657386792259280944),(1505,153933775577095),(1506,1585318751988523040),(1507,139098421690392),(1508,1139494274850267160),(1509,729669461498568728),(1510,175926223028253),(1511,13134568226422339739683),(1512,118479416146543790589607942),(1513,864785694038827049),(1514,1153061709118554175),(1515,9335119983066950090864),(1516,129755257798720),(1517,9445872513900143747292),(1518,1720497661725851710),(1519,1135035763589218428),(1520,144294679113628446740587202770715113734148),(1521,16912900220),(1522,10920940892388331905032),(1523,1441187619047464985),(1524,519972560441794382149107979191628505153542),(1525,1135039612617457708),(1526,138549002207276),(1527,51509167028041400470556865141441429508),(1528,990910679707459780),(1529,540417582215828345356596821566431277760518),(1530,6346436628220253446184),(1531,11437553315291882471462),(1532,186923151433795),(1533,23623073871),(1534,14020088513050473889869),(1536,12101532530699875459097),(1537,12952371228),(1538,1261038134314082312),(1539,131948911886364),(1540,1441187617638129681),(1541,4868055635485055811972414025482256),(1542,5152044032257279188555372718964752),(1543,1531274456948449348),(1544,139649990410366),(1545,14093884496544365240375),(1546,11437445230550361497641),(1547,98416492429336),(1548,7932924199497559629848),(1549,12483715130),(1550,1441221704109383721),(1552,175926222913561),(1553,1441187617906696217),(1556,106115354804268),(1557,869296990248083514),(1558,3164318368661698062457567396986896),(1559,17614319712659435622169271163013873668),(1560,105563652882476),(1561,1153061708514549982),(1562,13208337187767704928294),(1563,13134568228071808999492),(1564,277332120402588647808542720049),(1565,1711436583582261277),(1566,10920972448372451778596),(1567,954852191981707348),(1569,1876037),(1570,37783433354935643744313369),(1571,170159296017521807157260225651225168838662),(1572,1715922041267961924),(1573,4612235516961259814932),(1574,124826276897694372537524253),(1575,229256563998812),(1576,37783101282017120520314905),(1577,37783101241484723873980441),(1578,3121481),(1579,1585335794619621401),(1580,17114341560),(1581,572004985391734809),(1582,1657394489444892775),(1583,37783101209959526482386969),(1584,12987070839973057110041),(1585,12987070839973057077265),(1586,4612194971918484611097),(1587,12349530260),(1588,17114529985),(1590,37783433377475084706750505),(1591,462801633149612617364626295085708894928902),(1592,10330559522982555000857),(1593,881516070650823149022048067652),(1595,421999318507089064353437917760836690321433),(1596,1499157),(1597,1261108503125368840),(1598,37783433377478385121165392),(1599,1720444884832075863),(1600,37783433336941040000933929),(1601,99140625102983328589750280),(1602,14056927951404959334448),(1603,38388006967750141965828144),(1604,314473646385444452012183502928),(1605,37783101295547712356556825),(1606,106115354804252),(1607,14499438109751106387972),(1608,14456936645532034035208933836733857796),(1609,2150150844642001512495152994762756),(1610,100616455266454),(1611,2941239),(1612,235852828213280),(1613,76170738909512335351848985),(1614,2398355970353002627080),(1615,12064648055249806393410),(1616,122060220833990),(1617,176480005865580),(1618,3023169),(1619,279807093712908628154984562720),(1620,175926223028255),(1621,175926222970911),(1622,1135009372893569078),(1623,12101532530699741241369),(1625,9445872508951536042110),(1627,15237479035876762239014),(1628,102266930626618),(1629,13221912710),(1630,972894629849628806),(1631,11843278096073809510408),(1633,8412688192243150397588),(1634,202864257794080),(1635,10920981434130827083801),(1636,2892105),(1637,140204712853688),(1638,4612235516961863991376),(1639,30527148017367840857464854),(1640,1148557009979556030),(1641,1860056473481756734),(1644,3800452665382057467945),(1645,1860056473280372798),(1646,1261023840260243476),(1647,140204712804530),(1648,64684283618911595967692934),(1649,137453383622834),(1650,17114833079),(1651,1062255929408642685728727933010),(1656,227806659927735559460143415316),(1657,15975389300981395390489),(1658,102266996998184),(1659,140749971079208),(1660,1876053),(1661,12101573075742046683144),(1663,16624574865259053319356424),(1664,314470019275912684102266576966),(1666,13614192579538177507398),(1669,1585329197415661585),(1670,17181614233),(1671,176479200313376),(1672,1914091971287580713),(1673,508957339790213152),(1674,508953491499515933),(1675,1657386792661680169),(1676,1589806406750830624),(1677,633902378359559070909156687904),(1679,563017029469773844),(1681,2941257),(1682,101166411554855),(1683,21103786620220644551435978661649580038),(1684,7748516834459783417742518626607162),(1685,12752183319),(1686,208915598811243)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc1c36e868b06fd 0x22042cf822d0ae6 0x141c01e80890f7a 0x7e406488610162) (w 0x167e1518a408b2b 0x21ec2ca86dd911a 0xf641bf45958112 0x167c4468573060e)) (q (w 0x24f435b8a530402 0x16540e086c10d92 0x12a427584ed0b92 0x22443d87bd1102) (w 0x2c40ca8507007a 0x1832183c0c910c2 0x11bc2e089531856 0x2a92254c011111e))) (q (q (w 0xe0463181f70036 0x9f452981c1037e 0x1b6436187070e82 0x111c44283d50952) (w 0x44447887d1102 0x221c01e808910f6 0x2c40ca850708a6 0x130c2e480c910c2)) (q (w 0x28ec4c284428953 0x294c0e080b9017e 0x1b6436187a104fa 0xd3c2024595832a) (w 0x2a944d28885013e 0x218443e88810172 0x18c21a7c0b10192 0x33fc4488ba717a2)))) (q (q (q (w 0x110c442848d18d2 0x22443d887d134a 0xd3c13e86db0f46 0x1654496822d0432) (w 0xf42e0830709c2 0x130c25488810f7a 0x141c22988870b8e 0x2c426e87bf06d2)) (q (w 0x32443085c9032a 0x2e9c5e887808c63 0x22046348cff1122 0x22443d87bd10fa) (w 0x12a426185c1007a 0x2c413e86db0f46 0x32443085c9032a 0x245e31488908e07))) (q (q (w 0xd6c04785d510fe 0x123409f842101b2 0x22141f489751512 0x1b6c3d186310e06) (w 0x8b410c834f04fa 0x130c2e380df1106 0x165449684bb1112 0x170418384e10952)) (q (w 0x65422988870b92 0x1efc1b4803d0a0e 0x32443080b109ba 0x245a1a7c8810f7a) (w 0x2e4221848d18d2 0x1b0449e899104fa 0x1384254834f0382 0x22443d85c90b82))))) (q (q (q (q (w 0xf426e87bf06d2 0x6542838453110e 0xc1c06488610162 0x15cc6348890860f) (w 0x22443d894509ce 0x32443081950a0e 0x8846144307860e 0x21ec18386c10382)) (q (w 0x654283803d0112 0xc1e06488610162 0x111c4428ab51919 0x221c044887b060e) (w 0x2c40ca850708a6 0x21ea183c0c910c2 0xc1c44680890b3e 0x44694888e860f))) (q (q (w 0x12a60a78c8c869f 0xa8c62c44e181de 0x224318c87b0b2b 0xdc6478bd08e07) (w 0x1cc433684e10066 0x2244502842b01c2 0x1ef443e88810e06 0x109c044887b0b96)) (q (w 0x32443080b10186 0x11bc4d4860c89c3 0x17140588011111e 0x176c329888d1856) (w 0x22443d82a309c2 0x21fe4e788848e07 0xa8c27088870e06 0x2eda270c08910f6)))) (q (q (q (w 0x224444685e51856 0x11bc2ed8c590ca6 0xf42ef8447110a 0x2c4008888f0f7a) (w 0xa8c443808910f6 0x362381c08910f6 0x11cc257413f827e 0xf942b88d2713da)) (q (w 0x3bc2158c7f02b2 0x296c38587470f46 0x1b7e2f286df0db6 0x6360c8818d1265) (w 0x21f4440803d0dbd 0x30c008888f0f7a 0x194c4468427140a 0x224407083030602))) (q (q (w 0xa8c2ed870318b2 0x2184058808910f6 0x13e464443018192 0x62c1ea850f06ce) (w 0x1794615830104fa 0x194c4488a05111a 0x1efc15185db18b2 0x22443d8011111e)) (q (w 0x109c27083071116 0x218405887030186 0xab462c40898192 0xc0c43d88910603) (w 0x20bc49e875305de 0x32443080b10112 0x1a6c0a480ee860f 0x218405880bf060e)))))) (q (q (q (q (q (w 0x323443d43078192 0x125c5bd80ee89c3 0x172c05880bf0292 0xc1e0648861060e) (w 0x13e6044891f105d 0x2232381c08919e9 0xf544488889932e 0x20bc11a84b90932)) (q (w 0x44447846f0112 0x52407786710e86 0x32443080b1017e 0xc1c4438447110a) (w 0x22441782a70bbe 0x1e2e29b878a860f 0x34b42f484731389 0x1e2a48bc60f0c2e))) (q (q (w 0x8bc5948917091e 0xbc444885a3111a 0x1bcc3a1832705da 0x3bc34e867112a6) (w 0x1ef443e88810186 0x56c18380c910c2 0x245e0588011111e 0x1c0c48b89cf110d)) (q (w 0x24762bc89c4922f 0x1e8c515859b18fd 0x1794394897d12a6 0x172c559827c8b37) (w 0x223436f859b0856 0x3840fb85db0ca6 0x21f44408891140a 0x20bc008888f0f7a)))) (q (q (q (w 0x218406183070112 0x83c05888870192 0x245c43d89cf18b2 0xab42ed40e18e06) (w 0x3860708884860f 0x166e058809d1919 0x2bfa36fc4a90161 0x1a74381c92d12a6)) (q (w 0x223c23786df01e2 0x1b7e05880e10022 0x254c496846f15fd 0x24ce008888f122f) (w 0x24cc34e815b01e1 0x2c407086df10f6 0x38404a8cb881c3 0x386044882f054e))) (q (q (w 0x44236fc4fd13e5 0xd3c63f888b0ada 0x221c008888f0bca 0x22441782ad139e) (w 0x349c2d541118f7e 0x3ba1a7c159095a 0xd3c4e784ad95f2 0x11bc2328473110a)) (q (w 0x21843de887d1102 0xab407080b10192 0x1e6c3368089105e 0x179430787970d66) (w 0x1e421a7c011111e 0x183c058834f0952 0xd3e008888f0bca 0x194c254c08919ed))))) (q (q (q (q (w 0x30141a786dc8f7f 0x19b405880c910c2 0x223c2f2860f0f36 0x30ac446434f8022) (w 0x12a21a7c34f0f7e 0xd3e1a788910c9a 0x17a43308739093d 0x18441d285e50bce)) (q (w 0x8d460284b9136a 0x19c4378895308de 0xcb437b87470de6 0x111c48f44a982b6) (w 0x109c25488850dbb 0xd3c43d8089105e 0x32443080b101c2 0x220443e8011111e))) (q (q (w 0xcb43798671095a 0x2c4064886102b6 0x3861a7887b01c2 0x2921a7cc210161) (w 0x1a44176875304a6 0x11dc2398715138a 0xf5459484b9091e 0x3ac444815b1a5a)) (q (w 0x30c48a8039006a 0xfdc27c8447110e 0x21843de887d1102 0x384044882f0192) (w 0x254c3778727127a 0x1d1c37986710de2 0x2c40ad834f0dee 0x1002254c011111e)))) (q (q (q (w 0x184425c85c306e6 0x56c254888508de 0x1bdc49689530e8e 0x44447834f0de2) (w 0x9f21a7c0e10162 0x14bc30744a995da 0x111c20f44ad8bce 0xa9c0e744f987d2)) (q (w 0x3841078031105e 0x22443188089069e 0x18c60c581ca869f 0x312c1b9837507b5) (w 0x444442846f0b36 0x28d443d8653111a 0x264407080c910c2 0x183c3cd86f90f1e))) (q (q (w 0x223c2ed834f0bca 0x38401883fb0022 0x20ba088c089105e 0x3840188089039e) (w 0x221c557887e86eb 0x9e406180e30b96 0x2c4008888f04fe 0x18c4064886101c2)) (q (w 0x83c51a86f1125a 0x224417893d06ea 0x218417880e10062 0x25821bac34f0192) (w 0xbc41ba83fb8dde 0xd3c05880c910c2 0x14e411d884a8163 0x2c443d8653111a))))))) (q (q (q (q (q (q (w 0x20bc008888f0222 0x176c07080310112 0x46044882f054e 0x10a2044c5c50ea5) (w 0x50431f40b1986a 0xd62064c58b0c7a 0xa840e440e18026 0x19241234111848a)) (q (w 0x7e40fa84e68477 0x42409c8104848b 0x4e614d89fe8213 0xa2a123c46b13ad) (w 0x12f4617434f81a2 0x166e1ea84ae86eb 0x119e23384910965 0x1014318c5c70991))) (q (q (w 0x179c295860e8d23 0x294c3a988028f7b 0x21f63008b428f7f 0x21fe2fe860717bd) (w 0x34042e085c716c9 0x2d9a440c363092a 0x1aec25748899346 0x250640d8b189267)) (q (w 0x69412c89230511 0x4e607d81389247 0xa2401585df1382 0x248c21d81a504b2) (w 0x177c0d282590512 0x24451885928877 0xa1410686390512 0x179455f409184ca)))) (q (q (q (w 0x248e23b89aa8c73 0x1f60e4807d0395 0xa224c2c2630685 0x18424d1c263034e) (w 0x26a61278a531466 0xaf206dc13b01b5 0x1aac4e281130be6 0xce4203413b8d06)) (q (w 0x43c3c545f3867a 0x184e11781210c26 0x1e2e25d84fd09cd 0xa0612782fb0501) (w 0x18f24e5c95313ed 0x1d924ebc3cb0792 0x283a4f9c17704be 0x30c17d82811306))) (q (q (w 0x2816238827493ff 0x28c644d865311d5 0x242a519c0951a3d 0x12ca51dc64d0ca6) (w 0x13f426546e98dd2 0x12643164a658976 0x2992559cbd10cd6 0x191c2ed4a658a62)) (q (w 0x19640ea851a956f 0x107405683408a37 0x194c006441d883e 0x14f438c4aed8eca) (w 0xbec5b64af98a56 0x226c32888ec95ff 0x227432988f49633 0x229c32588a2965b))))) (q (q (q (q (w 0x193c4524b439476 0x19444844b659146 0x21625b2cb650ca6 0x214a5bdc8a1044a) (w 0x217a5c9c89b044a 0x22925dbc85d0c8e 0x2ee65db82250f8e 0x2ffe48486471215)) (q (w 0x1fa2602ca331385 0xb744074c1f88ee 0x1a12613c471184b 0x1a162f88b8b049e) (w 0x25da614c25d0ed1 0xb340088b8b05d6 0x11ec391840292ef 0x15b42d54723813a))) (q (q (w 0x30be2f580109857 0x1b7a620c2c90021 0x1fa236fc5e50a62 0xb744bb8c4b82aa) (w 0x55423886e898d7 0xbcc2be862a8dd3 0x32364d0860c98eb 0xa144a2818b0f15)) (q (w 0x1b7c2d382e30ede 0x1e2e2b9853109fa 0xa14144813d06ed 0x36a09ec1a509e6) (w 0x30d4216408d811a 0xdde1318a5e81b7 0xa12497c263125d 0x92a52fc1a3062e)))) (q (q (q (w 0xb0a125c1c900fa 0x5c425c408d811a 0x30d60a7847702e3 0x32c612f80a904e1) (w 0x227a614c25f1851 0x1d9265ac4d90a62 0xa2265cc25f04ba 0x1082660c02b005a)) (q (w 0x1a9430b4cc39986 0x30be617860e99ab 0x2b8e496895315c5 0x5c623b815502e1) (w 0x33562378cd513b5 0x18f266bcd050b49 0x1d446394ce9886e 0x33ae30a87950e3e))) (q (q (w 0x1392676c3d51869 0x33be1b180c30816 0x329e0ad83d5194d 0x122267ac3f50ba9) (w 0xe6c28e862305ba 0x18f410685910722 0x30ba106c5f70c82 0xc4431f439b8596)) (q (w 0x179431444898c06 0x30be2f289228b23 0x10a267bc0430395 0x33f624a8a0f0b86) (w 0x33fe1a583511255 0x1b5627f84bb0da9 0x12da680c72b085d 0x57425c4d0387ae)))))) (q (q (q (q (q (w 0x3542224d0587ae 0x1f467b4d0787e2 0x185267bc19f00fb 0x1c4974d0992a6) (w 0x2d4627f8b50925f 0xbec4fb8a07141d 0x34762f28863109a 0xd724e5c9cb0f41)) (q (w 0x348626c84d50aa6 0x29d25b6ca0716d9 0x53c23889df013a 0x140c2b9888093bf) (w 0xd9e01783669a53 0x2df24e0ccc11381 0x12e42b8857702b2 0x1c2435987470b4a))) (q (q (w 0x1e543cb87990932 0x1794298860d199a 0x10b22bbc50907aa 0x2c5e3938945162e) (w 0x2df625d84ff0995 0x1cba696cd2911e1 0x34be471800b0012 0x34c60ca850708a5)) (q (w 0x33b2699c0b31985 0xb944d44d358a72 0x140c1bc49a98bd6 0x30c66e4d3787aa) (w 0x34e62a284d499bb 0x26f269dc2a704e1 0xaa413849bd812a 0x37608480dc9a7b)))) (q (q (q (w 0x5641bf886701dd 0x14fc52e410987ae 0x297636581bc90cf 0xd3427585990809) (w 0x101625d83df06c6 0x33c22ccc75909d9 0x1b84344475988f6 0x3bc53f81ba8d13)) (q (w 0x33c60ba81aa94ff 0x306a1b4c02f06d1 0x181443f4c1b84b6 0x2c7e4418b1e90ff) (w 0x2e5a5ebc54b17ad 0x2bc5e5454f8a9e 0x2f2e05a8c3e972f 0x134a52ac2af14a9))) (q (q (w 0xa7421d4c3f8aa2 0x276e27f89da8877 0x2e722fac5f51899 0x144974b9d8432) (w 0x1e363d9878c925f 0x13a3d8c1530f61 0x2064616404f835e 0x302e46c8c0a985b)) (q (w 0x324a606c8e11819 0x1c6704c4d867a 0x27fe2f889fe9927 0x126a5a3c3c1168d) (w 0x8c648449b8782 0x636012818c9923 0x27b24b6c3c112d9 0xf0c69349ed877a))))) (q (q (q (q (w 0x335627f8cd499c3 0x33fa5aec3c116b9 0x143c4f34cff8672 0x162624a858893cf) (w 0x31ba59ac50f1669 0xe442b545f38be6 0x1d1c35a45658aca 0x1e5438f84010f32)) (q (w 0x1e3c39383df092a 0x15ae23785e50c22 0x1ad61e383cb09e9 0x180c2ff8601163d) (w 0x324e0028c9298df 0x422645c5091915 0x60c4f341098072 0x8162a9820493cf))) (q (q (w 0x30a23acc09d0eb1 0x17ac3094c2984b2 0x173c23f86228c27 0x15242c385208c47) (w 0x15245ef41dd83ba 0x62c59745218ab6 0x8a410b8aa48a93 0x290c0e08251030a)) (q (w 0x1b843658a5304fe 0x330a597c195007a 0x2cba693c3e91512 0x2ac60ca803d1562) (w 0x9fa597ca8b0381 0x1fda69fc0ef0dae 0x288c52947f78a1a 0x1d7437087a31a83)))) (q (q (q (w 0x65428084eb0ec6 0x180c0084d438976 0x351617182e50c82 0x9ea6a3c8b311fd) (w 0x15145ef46d78dae 0xf7c55c4d498aa6 0x125413a4d4b88f6 0x27126a6c47702aa)) (q (w 0x28ac308853d08ca 0x185a6a7c5e50f7a 0x334c3774d5188e6 0xbc44384cd392c2) (w 0x1a640664d539202 0x15c3b54d558d06 0x56401b80ee80af 0x18b410086288ed7))) (q (q (w 0x14fc0c186d08403 0x16f41d985b68c53 0x1b461a689e68767 0x29ca427c099109d) (w 0xec55d49e7813e 0x355e224836694e7 0x3566287850d11f9 0x2d6a6adc5610015)) (q (w 0x1fac24a83630186 0x20f4422882d1082 0x356e2a68d5a96b7 0x165c6ac8509107d) (w 0x2ea41b08af29abb 0x2a8e4a289911546 0x69c14680f50509 0xc944aa89f681eb)))))))) (q (q (q (q (q (q (q (w 0x2bce23789b4851b 0x18f26afc9cf06cd 0xf2c1e488e30c8e 0x34b669688fa9ac3) (w 0x285e28483d5142d 0x28d46b1c9551455 0x359e14e81c89acb 0xa9c0e485b3128d)) (q (w 0x55423b89b49ad3 0x35b61578a6a9ad7 0x19aa6b7c14d1559 0x35c618a82130446) (w 0xb8c1728c6f0c89 0x35a66b488da9ae7 0x15ac465844b0085 0xf2468385df119e))) (q (q (w 0x168c47183c700be 0x67c2d981cf0dda 0xf2c2784d758616 0x106c6904d77878e) (w 0x97426c82710bbe 0x35dc0348d75035a 0xe541c5860b0ad2 0x7142ed4d21854e)) (q (w 0x348446f864f13d2 0x6b20e2cd6911b6 0xf2c12c825d09e2 0x27120d6c3c700d2) (w 0x71441c4d218446 0x2c7c57d88e2838b 0xe2c1e585eb0bca 0x35a61c983950792)))) (q (q (q (w 0x2f326bac1790dd9 0xb64441894105d6 0xe4c1ca838b0592 0x226432588e31af3) (w 0x1be411f89e90ca6 0x192c4718a2b0f36 0x153c290823f13d2 0x236c1c98839038a)) (q (w 0x35e444c41c58a46 0x1e6c37c89e90ca6 0x192c2de4d799456 0xf2c0f98d7911c6) (w 0xe4c2908523078a 0x148627888d683e7 0x236c1c9854f03e5 0x16f416a824883e7))) (q (q (w 0x1a402f83c50796 0xe2c2b4864f035e 0x236c0f984c5072a 0x10d41fa41f3838a) (w 0x13642ea82710836 0x263414281ab000e 0x1a414a8b6f04b2 0x182418e8d770726)) (q (w 0xe4c0348067072a 0xcb40aa8940863b 0x28ac3cd86f90596 0xc741c983950716) (w 0x8744f4864b11c6 0x17c5d688990492 0xc7642881af00d2 0x226221ac21d1ac9))))) (q (q (q (q (w 0x9222a7c4350b3e 0x190c2d185bd0662 0xf141e483cb0c96 0x238a198c06900be) (w 0xc7443583310a9e 0x22bc2aa8d4910a2 0xe4c1ca81f311a6 0x7140d7852311b6)) (q (w 0x7ce4a98a2a838b 0x2e6218ec24f17ed 0xf1c1e5818b032a 0x153e0ca827e8663) (w 0x35ca2b4c2e51799 0x18261e4838b0796 0x1ad249dc2591275 0x71426a49e9834a))) (q (q (w 0x2e661788cd29457 0x35325fbccdb0ddd 0xb64441894105d6 0x232c65088cf0592) (w 0xe541e4838b14c6 0x1f241e383bb0726 0x20e451588d31152 0x5544ac4cdb9ad2)) (q (w 0xb8c16c894108ee 0xf241c583cb0c86 0x9246b48393072a 0x256602f8069063e) (w 0x1a418f8cdb0491 0x16ec4ac88e300be 0xf140e283cb11b6 0x25661758cd28b77)))) (q (q (q (w 0x32044718cdb10a1 0x35a446d85bb0c96 0x20e446b85010976 0x30822ddca2b11a6) (w 0x26bc3fd803d197e 0x62c1078a631196 0x14342dd86b50b72 0x1f241dd83c50796)) (q (w 0x234c0e288db1152 0x16ee6b488391456 0xc6a35ac0b9085d 0xf2c32189d70c06) (w 0x32fe03480670792 0x236c1e283cb0b69 0xd8c6a14cdb838a 0x32844654d43892a))) (q (q (w 0xf246a18a63119e 0x22a43e483c70776 0xbc42f28a2b11a6 0x192c4718d7711ae) (w 0x236c2dd886b19b6 0x193c2da43bb9072 0xf141e583bb11be 0x233a1ddc1c511b6)) (q (w 0xa1c0c580d30daa 0x27a413088d7050a 0x21ac00889450ff6 0xb8c175878f147e) (w 0xa344fb85e51aca 0x214446f88e30a7e 0x83c11f864f0c96 0xf2c1dd85b90b6a)))))) (q (q (q (q (q (w 0x234c0e288db078a 0x194c2da423f9456 0xf140e2823f1132 0xa8c11fc8db0796) (w 0xbc45fb8b6a8777 0xeec44c829510d6 0x238c32788df0bca 0x336c2dc820f0c96)) (q (w 0x236c1e283cb047e 0xfc406c41c5838a 0xa5421e80d98886 0x336c2eb81c5119e) (w 0xf1c03383c901be 0xaa43fd41c5847e 0x238a0e2c23f038a 0x32942d6423f997e))) (q (q (w 0x19c1e480d88777 0x35dc46b4067878e 0xf160e28d2901b3 0x14c42008a210c19) (w 0x31b442845b9869a 0x178c2fb88df05a2 0x143c1e288e313ae 0x7141ea8d6d119e)) (q (w 0x236e5c6874a8b77 0x316c4ebc2c50021 0x2886169894093d3 0xe2c0618d3f029e) (w 0x2882515c393072a 0x288665088cb156a 0xb8c1988a2b119e 0xe2c1e588e30c86)))) (q (q (q (w 0xf1c1c983950792 0xf40e2893710d6 0x2882198c5bb0ff6 0xe4c1ca83c90716) (w 0x7142dd87fb078e 0x28844f488ce9443 0x1fec49b886b0662 0xaa403343318b76)) (q (w 0xf242ee843d052a 0xa5446d4067878e 0xbc4313886b1652 0xb8c59a864311c6) (w 0x143c01e8b2302b6 0x232c03384490ff6 0xf1c1e483cb1942 0x71419888990456))) (q (q (w 0x19c1e288ce80cf 0x19e1988937047e 0x14141108539190d 0xb44428423f8ae6) (w 0x194446f81c5047e 0x364033864d11c6 0x97412f86ec847f 0x34c60288ce8663)) (q (w 0xb8c059898d1196 0x270c4c383290ff6 0x26a43cd886b0df2 0x250423b81551582) (w 0xe4c1ca838b05b2 0x71411f88990456 0xf162f58d7711ae 0x21442ddc3d518d9))))) (q (q (q (q (w 0x35dc46b8505078a 0xf1644185eb038a 0x254c46dc4770c2d 0x182419149e98de2) (w 0x238c57d886b02aa 0x1e5c35985a70ae6 0x26bc465847b0c2e 0x14e44f489870ff6)) (q (w 0xb2c164894110a2 0xf241c583cb078a 0x22641158393072a 0x35dc46b8505047e) (w 0x5545ba43c5838a 0xb344a088e31106 0xf1446f82dd0c8e 0x22641158d7711ae))) (q (q (w 0xe4c1ca838b047e 0x28a2033c067038a 0xb5446f423f892a 0x169e29c860e878b) (w 0x29632f86930149 0x135232fc22b0649 0x234a349c2d10ace 0x17ac2d34a2189aa)) (q (w 0x28ae22484428b4f 0x71a51fc3630851 0x5e414481f101e6 0x29c17086ed033e) (w 0x20e41488271015e 0x71a079c25900ce 0x1bb40bc81f10086 0x19c41c829100be)))) (q (q (q (w 0x5e618f82e104b2 0x5e416c81df1ae9 0x1a41ca82890116 0x19c41c829104e2) (w 0x1a618f80f304b2 0x233a045ccb10dd9 0x2b468388cb1a96 0x2546b483c70792)) (q (w 0x67c04589410dda 0xe4c1ca838b00d2 0x19c41c829104e2 0x1a630582b304b2) (w 0x238c12c878b1441 0x159c1e583c915f6 0x2144112860b0b2e 0xe2c0348b1f0592))) (q (q (w 0x20e414883950726 0x13ea034c1c500ce 0xf2c03488d7034a 0x1a60338839078e) (w 0x20e4153833104e1 0x19c41c408b80ce 0xc9430488e281e7 0x106c1ae4179946a)) (q (w 0xa9c2ef838b09b2 0x3f402141df81e6 0x22e0ef808a8087 0x600086b90311) (w 0x90400d816d010e 0x12ec27e8a650992 0x78403388a90f92 0xaec15e87950ea2))))))) (q (q (q (q (q (q (w 0x14c4307878f0dc6 0x93c04588d3038a 0xb2444182e50bd6 0xf2c290806910d6) (w 0x5e4435401b878e 0x6c428822500d2 0x183c3cd86f9038a 0x71404588d30a62)) (q (w 0x27a4165881a80cf 0x22c4698531064a 0x71400d8851044a 0x238c30485eb1106) (w 0x1a443580670bca 0xe541c586928037 0x226430581c50b2e 0x10c0e740678036))) (q (q (w 0x177c02f8271066a 0x226407982ad0bb6 0xbec36f40438036 0x72443588d7041e) (w 0x10c0d6825909e2 0xf1c1e58c5911c6 0x220c03388d3038a 0x6c44c82ad058a)) (q (w 0x11bc255401b81e6 0xf12021c3d50a06 0x8bc196405f8036 0xd8c69b406782ba) (w 0x21e16e881a80d3 0x237c47185f71ac1 0x14cc5a3408b8036 0x5b6117821b0a4a)))) (q (q (q (w 0x21a0bcc3bb0655 0xb6c428822516b2 0x226406c85730a06 0x232c04581c500be) (w 0x1fec1e383c91942 0x6e00d88df119e 0x17e4ed89e50b49 0x3cc46789c70035)) (q (w 0x21e14e85de8037 0x6c0458d290389 0x22e24a85588037 0x148206cc2b11359) (w 0x6e1e383cb0036 0xb8c0778b370655 0x1be414482850172 0x13e447640f38cda))) (q (q (w 0x120c4a0418991ee 0x12da0d6c48708fe 0x132a0e2c4b30746 0xb427b41c98a16) (w 0x7c654c81be83bf 0x77210dc3611349 0x24c426441dd8c0a 0x3ac56a8b28845f)) (q (w 0xcc623785b88483 0x8e2035c01b00d5 0x6c4f742398036 0xc3600d830c866b) (w 0xc62189c01b0625 0x6c12143198036 0x2e00d800a8487 0x356a004c01b0011))))) (q (q (q (q (w 0x6c11b438b8036 0x4fe09f843c8037 0x136a073c0e706f5 0x123459442378822) (w 0x56c33983268727 0xe8e20b84d6872b 0xeee28684ff1081 0x23b21e2c2251841)) (q (w 0xa2a1e3c8ef0c8e 0x2e4145c18b05c6 0xf2e17186408793 0x10f6015802f0881) (w 0x3ba243c64917b5 0x2702255c66d0172 0x98450644cb834e 0xd6c2b084d689fb))) (q (q (w 0x120c2ae89fc8a43 0x2400587488ab3 0x2400583408c13 0x2612324c35b073a) (w 0xfc42ea467384ca 0x1a4e32484d887e3 0x19cc27b46b98c02 0x17fc2ea4673834a)) (q (w 0x1082376c6490dbf 0x152c26d478b9512 0x1fee23884b08f93 0x134a27dc58f09f5) (w 0x254c572458f8c92 0x20e61158d169037 0xc32428cc850c1d 0x13da186ccc10632)))) (q (q (q (w 0xd9c566486b834e 0x16d403f85b69107 0x22662fb8cd080ff 0x1dd2454c4810c91) (w 0x5402648cb8012 0x1804250863c919f 0x5940b0806a91a7 0x59623084b282c3)) (q (w 0x235e2ff86010015 0x2ef2465c00b1195 0x193c49b48df815a 0x132e00384ca91c7) (w 0x144a4a0c0b51425 0x1e745c5412d825a 0x339a289c2eb179a 0x1e843d3892d0e16))) (q (q (w 0x24e461e479d87be 0x20ea4c2c389183a 0x18aa4f2c83d0ad6 0x2bc4e14985930a) (w 0x12543ce8a0e93df 0x1cec3af85e308e2 0x26340d382e3177a 0x330405380f7192a)) (q (w 0x2836224829304b2 0x12545b8897f1451 0x23c42f28a6292ff 0x28344e14a1391ee) (w 0x14c45878852941b 0x1d1435985af0a6a 0x8ac1ea81551652 0x239c40e84951ab2)))))) (q (q (q (q (q (w 0x2834472883b11d6 0x355c22588890892 0xd3435d8a86941b 0x242c1ef815508e2) (w 0x23e447788291202 0x112c4448449141a 0x24ca506c9ef1aae 0xf7c238834d07aa)) (q (w 0x204c44f88a3092a 0x2834453889d1136 0x112c6ab84491112 0x17946a64a0d93de) (w 0x1352514c8ed1443 0x2bee2788ab58b62 0x1aec2594b1f926e 0x23fc0aa8471069a))) (q (q (w 0x12541ef856b104e 0x22c4509883c8d77 0x112435d87d1119a 0x12540aa8c2e8d77) (w 0x239440e88ed1427 0x112c2248b1f0d76 0x217a35dcd5711c6 0x444988b890592)) (q (w 0x10042e085eb0e42 0x2404286834d14c6 0x24341ef8471163e 0x211c47c88ef1052) (w 0x1aec3f288c511c2 0x238c2258d570892 0x2c7e2b588a48d77 0x1aec453889d1136)))) (q (q (q (w 0x112c4f78a0d11c6 0x346454346bb8892 0x69409c8c94941b 0xd7461f41398d76) (w 0x2c8e0a584b28d77 0x278c4968af114e1 0x26445c54af1869a 0x23dc5c5888e966b)) (q (w 0x1aee1da86ba966f 0x2d6640f8b8b1021 0x1c9c19d8cfd1161 0x12545954b759322) (w 0x2fde17a8ca8971b 0x5160a281510cc5 0x340a617c2290c35 0x125447b4c3d82a6))) (q (q (w 0x3216315862f0bca 0x23b24f2c9e51089 0x248a11fc8f7047e 0x32fe24a892382aa) (w 0x33461668b7110f5 0x336e0118027085d 0x10a2673c3631045 0xcec19e88b1092a)) (q (w 0x4ac03b815e867b 0x1de10084b3095e 0x2392095c20719e1 0x112c40e415f8896) (w 0x27141e784ae8403 0x1e640a5815d0e8e 0x125457289ab12a2 0xd340d942078bca))))) (q (q (q (q (w 0x340e16c885499e3 0x52c4e2847315c9 0x1c2c1948a7315a6 0x1e9c37c89530d6e) (w 0x2e2c10e87a90f42 0x15e45ae414b85d6 0x1d1c63a862b0972 0xca437786f71322)) (q (w 0x9d416d8855043a 0x23cc40f815508e2 0xb7422487d11162 0xb3400882eb0be2) (w 0x28160aa8a049a0f 0x1e9c3858b8d19ce 0xbac68384951716 0xb7416680110be2))) (q (q (w 0x321453684e69a0f 0x12e45ae84c10af2 0x27bc40f815512d2 0x25144c8874718ea) (w 0x141c572878f0f32 0x22c447985e508de 0xa4c12c88f70fa2 0x2e32536cd070892)) (q (w 0x1e9c482870b06c6 0xb2c0088b8b0ad6 0x11c44f08b8c990b 0x2414413836302aa) (w 0x29b424a8c850ad6 0x8744bb4a6d9a0e 0xb6c40e885302aa 0x52c4294c8585ba)))) (q (q (q (w 0x232416582d90022 0x20720a5c8ad0f9a 0x23b42f2814b1246 0xd8c2bc857d190a) (w 0x23a424a85071102 0x11242258a6d02be 0xb344f2414b8272 0x25f43d18b8b0022)) (q (w 0x12541ef83630852 0x1124225883d1076 0x52e09c814b1082 0x176c2bec56b16c9) (w 0x112c44e889b1a52 0x4e40a588a10892 0x874194414b8526 0xb6c17186f910be))) (q (q (w 0x3dc201898d0e4a 0xf7c42389c3012a 0x112c477844911f2 0x20a40aa8471114e) (w 0x112c47788a705ba 0x1c6c0c58cb693cb 0x2ae45578c950b82 0x11bc4e1809501ee)) (q (w 0x141c1b189e5121a 0x112c47c88ef07be 0x52c42389070892 0x15e45a3414b8272) (w 0x11124f2c62b18ea 0x29b61ee85c317ba 0x33f23c1c3450f05 0xa2c2754bdd86c6))))))))) (q (q (q (q (q (q (q (q (w 0x10a42e185c70c5a 0x2212145c727128a 0x2f7447b4c85859a 0x2f764c88727159e) (w 0x1ba264ac56b104d 0x9c265bc8271766 0x341e05982590536 0x1d7a145c9910515)) (q (w 0x270c05380f713e2 0x281269bc4490536 0x1dfc5de873b0bc6 0x3dc4c689f105c6) (w 0x330422580a7015e 0x12544e1829b04b2 0x34a42be8946940b 0x34dc50288a11136))) (q (q (w 0x4e6225814b0272 0x1cba2becd2306f9 0x270c05380f713e2 0x4e60a5829b0272) (w 0x2e220a5c4911789 0x2712502c4bb0a02 0xcb20e2c1c5121e 0x30740a28327185e)) (q (w 0x2f16164885c828b 0x134a617c45f07e9 0x216a50ac89f142a 0x2092691c8551a52) (w 0x102a69bc8231a52 0xa2a205c6d506c6 0x2e32145c7270d6a 0x320235ac81d19ce)))) (q (q (q (w 0x23c442a8ce78976 0x179447b883d11e6 0x62c2054d4391ee 0x9644c682850172) (w 0x4e609c8b6e9a9b 0x4126adcd2310b1 0xb644244d618052 0xbc417588609ad3)) (q (w 0x212416d887690c3 0x35ce16e88449adb 0x350649e89911a81 0x13326bac1910711) (w 0x17044c24d7786ae 0x4cc266846d08c6 0x1bc44c889e315e2 0x60c36883250dde))) (q (q (w 0x2616286834d043a 0x9e413d80c50319 0x1c842e0822e9af3 0x26164c2885c845f) (w 0x1254237879d0f09 0x262e12d898a9af7 0x35f637c8b251169 0x22226bfc6f91649)) (q (w 0x15ac43b4d819666 0x1124436886f05ba 0x35fe6bf879a9b07 0x11bc16c861110aa) (w 0x361647288f70bca 0x22cc47f82d91309 0x12546bd8cd91182 0x1ea24c2c2f11b0a))))) (q (q (q (q (w 0x261447687851afa 0x360c17882dd1b0a 0xd3444f49858892 0x1d0449688b30802) (w 0x1794237879d00ee 0xf7c24a82dd114a 0x225c3e0889b113a 0x46409c80df130a)) (q (w 0x35ec6b940778892 0x20b441d883d05e2 0x112409c80771062 0xbec165887a80ef) (w 0x1de2258076930b 0x9fa6b9c2db1091 0x18aa6bec023004a 0x259447f4ae195c2))) (q (q (w 0x36164ae8ae49b07 0x2ccc41286d1177d 0x80445988210552 0x8ac1a48c389b0f) (w 0xcac20083631b13 0x1be44968b8d0c5e 0x17b42f787271322 0x9d439f874b0e82)) (q (w 0x11c424a83df0966 0x554432886d10de 0x2a1c59988f49b17 0x1d1c4c984950552) (w 0x5542388bcd0dee 0xdac0c284cc9b1b 0x30f425b8d790b82 0x24545078cfd1446)))) (q (q (q (w 0x1c9c4c889e30e8e 0x1bbc37886f7127a 0x22cc473850d179a 0x22b446488e5092a) (w 0xdae6c581551b1a 0x361c1b582cd10c1 0xbc46bd436b8892 0x203c1008827103e)) (q (w 0xcac6c484008403 0x264437c892d0c5e 0x1d2c3a085ed0bde 0x264c66c82750e7e) (w 0x230447b849507be 0x24560aa84711b0a 0x362c48a8a2911c9 0x21dc2b5886e922b))) (q (q (w 0xbc448a499390da 0x11241b582011326 0x42100c0770272 0x24562f8836b859a) (w 0x12546bd8275108a 0x11c40aa8449107a 0x20b441d880b05e2 0x80603b81390402)) (q (w 0x17bc13c83cf1ae9 0x18bc257859b0bda 0x24f43168d411446 0xb3443d459b9322) (w 0x17be459889e8bdb 0xbec43d82cd163d 0x1e7466888a49327 0x264c24a84711af6)))))) (q (q (q (q (q (w 0x226c4098449113a 0x1dc09c820110c6 0x806166887680ef 0x28a61158d191651) (w 0x9e40ff84751701 0x288c317859b018e 0x1c9c49e8913141e 0x166e24a8c3d1322)) (q (w 0x12e203bc44b00ed 0x6146bb407580ea 0x2c7e2f880109227 0x18e25c0c25d0ebd) (w 0x65418e4c3d92aa 0x2c060ca8b0099a3 0x1dc67ec2a90bbd 0x346615485dc80ef))) (q (q (w 0x12e26bac2cb0021 0x18ac35e857113da 0x1bbc37b89910e8e 0x17c443287b90652) (w 0x35e64a986389aef 0x32a61ecc3d064d 0x9d26bdc3df07c6 0x9d62388155122a)) (q (w 0x245612f825d0e65 0x10fa61ec1551879 0x2b545674b399672 0x361649e899104f6) (w 0xe243b683d30d0d 0x153a1e9c9ed0afe 0x27b649e8d4115aa 0x17c450f8ad50c59)))) (q (q (q (w 0x141c1b180b09a83 0x8ac2988d648163 0x361e07e82709acb 0x2c720d0c1a109ed) (w 0x285e29a8225142e 0x112413a849510dd 0x17d45a48d76963b 0x55419486ef1322)) (q (w 0x8946b94d7788e2 0x2c7456288751aee 0xb34612801110c2 0x4e4431886d0562) (w 0xf043174ac580ee 0x64570462f8786 0x1a3c34180a303fe 0x20c06586950d32))) (q (q (w 0x7fc34140a38c5e 0x170c6bd862b0d32 0x28e31780a30806 0x12e2065c2251419) (w 0x1a3e0ae832b00f2 0x9ea34ac4991645 0x22da051c2790146 0x22de284853507aa)) (q (w 0x36045998821104a 0x1e9438586b30d6a 0x2efc40f8b590f4e 0x11246ab82dd059a) (w 0x1dc15885df0562 0x2b8669b881e8d6b 0x21540658a8311e9 0x112413a82db092a))))) (q (q (q (q (w 0x2b2c178815508e2 0x9d656280770d6a 0x11c44c9879d16e1 0x1254166873710f6) (w 0x9d45628449113a 0x9d603b82b10bbe 0xaf40eb810b0389 0x84c3738747144a)) (q (w 0x25dc3d487a70446 0x5542f8824f1716 0xb6c40e801110a6 0x239424a82dd059a) (w 0x232445687cd0892 0x1dc15885df05e2 0x71656282751136 0x1d4438f84cf0801))) (q (q (w 0x2abc00c840084eb 0x28c33585cb191e 0x35f451a868f03f2 0x18bc3cd86f9127a) (w 0x17943c789910c56 0x1e5438f8bf905e2 0x2b943cc87470d2a 0x9d43ca401988de)) (q (w 0x30f42b580188147 0x265443744cf85e2 0x4e443b856b0d6b 0x624bbc0770562) (w 0x1da00cc2f1187a 0x96c65b4993938e 0xf7c24a82b10596 0x2b2e3568b62958b)))) (q (q (q (w 0xaf428c8b1d8226 0x1b9c2388463144a 0x1ea43ce80c5018e 0x17c4127897f0d0a) (w 0xbc45628011166e 0xf7c24a88dd1182 0x25dc4c9807711ee 0x71406f8977099e)) (q (w 0x15ac4ca889c818b 0x1dc15880c5114a 0x22cc47340c5838a 0xb6442989f7018f) (w 0x1e844a98a21103a 0x1dc4e388e50f0a 0x21b417881c511da 0x316062889b0272))) (q (q (w 0x21ba0e2c35f17e1 0xd7e43988751a52 0x2d7a062c9af0189 0x29c13844cf844a) (w 0x14fc4ce451984be 0x1d1c543890a8d0b 0xb9419186f71666 0x22440aa8471043a)) (q (w 0xb6c166882910be 0x2832373c2a905ba 0x8940aa847105ca 0x242c414885f1122) (w 0x2a0c16e82db059a 0x23ba373c6e7108e 0x229c373879d935e 0x1b9e09c80c510f2))))))) (q (q (q (q (q (q (w 0x217a14ccd710531 0x148c44882c910ce 0x11bc30886170bd6 0xb94164889090cf) (w 0x25de16c8829179a 0x9e41928d25108d 0x24f4172824f164a 0x25fe3cd86f90f1e)) (q (w 0x211c2ef8d87039d 0x554196820f043a 0x2244165825b1052 0xaa44bb885f12fe) (w 0x23bc433879b0df2 0x4e443c86e7121a 0xa62062c0c5114e 0x26bc06241399956))) (q (q (w 0xa6624c8ce0818b 0x1b9e23683d10971 0x1aee5ed86bb187d 0x3c2433c68d0d41) (w 0x15ec38a40338066 0x25de2568d208af7 0xa6631582990c59 0x2b2a4bfc6a70cd5)) (q (w 0x1c524c9c1130a2e 0x19cc09e4ac58ae2 0x1fb40aa80ca827b 0x31416e82db0fd2) (w 0x2b2e175836a8ce7 0x3145658bc90ce5 0xc9410e87ec8ce7 0xb340274b2385b6)))) (q (q (q (w 0x1faa5afc60b16b3 0x19cc4028b5f1506 0x8740264673818a 0x307460480150756) (w 0x48c204832d064e 0x19c4357892d0de6 0xc9a5afc09d0d3a 0x259442a49b19362)) (q (w 0x2f2610e87f696e3 0x9d61d083a504e9 0x3c21d0c50d15e1 0x1bc0eb81d317c2) (w 0x1160f781eb008a 0x256e196895b0241 0x2fba578c00f0095 0x38c13f4be1991e))) (q (q (w 0x3c2071c1910376 0x24b433881919176 0x22ee25c86f10de6 0x3c265bc92d1551) (w 0x1bdc338874700ea 0x171455940758de6 0x2ace3178bef17c2 0x1bdc3a3815b1175)) (q (w 0x277a5f0cbcd1177 0x2745f04d2187aa 0xf463d4d2588e2 0x35c616e880b1a6f) (w 0x10ec41284cf1045 0x2efc16e8d711506 0xbac19386f30ce2 0x1d2267c2cd0022))))) (q (q (q (q (w 0x19743418b63013e 0x44c35486ab0d5a 0xaf40ff816f03ae 0x287c18e80bb144a) (w 0x52c267880f049e 0x26443a38b490c56 0x1bbc37b893d0dc6 0xbac2f8815b064e)) (q (w 0x20645df82cd0022 0x133e16e87af102a 0x11c404e82eb17c1 0x205605b89c28d53) (w 0x44267c6a9099d 0x257a339c673059a 0x9d45684be18bca 0x28c30642758a7a))) (q (q (w 0x9d44e2852b069a 0x11bc2f2814b0972 0x1fb416487f08147 0x2b46054877684eb) (w 0xddc6b8c0d50eed 0x2b946bf87ec9aef 0x30f43f4880705b2 0x35ee062880708de)) (q (w 0xb243f64d7f8ce6 0x1fa40aa832d043a 0x2b943cd86f90596 0x11bc6bf82eb0022) (w 0x19cc06288070fd6 0x24b40ad81909aff 0x64637986710de2 0x27c0718d051565)))) (q (q (q (w 0x24f44c88a910322 0x12e419586ef0de6 0x19742bd40e382b6 0x171412982510c56) (w 0x264449e8bef1566 0xce04f80328323 0x15ee11482171565 0x2c4a559c2cb104d)) (q (w 0x360636c869d0066 0x4b401980450cad 0x1b8c3678671143e 0x1bbc37886f3127a) (w 0x93c2f8821d164a 0x6443388032808b 0xb02096c6ef0de6 0x1a0408983f91432))) (q (q (w 0x271435584bd04ae 0x6464f186e50d06 0x95e17c89831691 0x2dac10b81911b05) (w 0x23040ad8d81025a 0x93c2f888dd0fc2 0x95c354885d08da 0x2dac019857a8323)) (q (w 0x24f44c886f90cda 0xb060ad873f0e96 0x8a41e7812d12c1 0x12e40a588dd01c6) (w 0x1f8414a88770582 0x4b6422815b1182 0x2a440e1850d1a8d 0xf40ad832b0de6)))))) (q (q (q (q (q (w 0x64400843f9908a 0x874114885d0592 0x2114160814b07f2 0x21dc0ad88c10fc2) (w 0x21140968b3b052a 0x17ca096c6731afe 0x1c4440185791766 0x1fbc2b681f904b2)) (q (w 0x18ac347832517ee 0x1be438f87470032 0x1e6c3ca87991322 0xa9c2b586110f1e) (w 0x2f843d58d7f0ff2 0x189418f83f7018a 0x354a0c8c46f0bca 0x28e051887512ca))) (q (q (w 0x8a410e822b1092 0x20b417a82f30c4a 0x21a443287b9054e 0xb060ad82f1052a) (w 0xfe657983a5188d 0xbd417986250145 0x21a443287b902b6 0xbcc1fc884905e2)) (q (w 0x21a443287b905ea 0x56c25c814b05e2 0x255461040a388de 0x341405143f98c22) (w 0x11bc25c82c107aa 0x1d02051c29502b6 0x11bc05182c19036 0xb0623782c08147)))) (q (q (q (w 0x1a722bdc2eb1881 0x2e401e80ef189e 0x17942bd8849050e 0x96c17882e308de) (w 0x15ee0ad82eb0022 0xa1c1bb80d50e01 0xb2441588551092 0x96c17882e30af6)) (q (w 0xc1424a82eb0022 0x14bc0ea81ec8af7 0x2e9c1e78b5d15e2 0x33453b80ef013a) (w 0x213c30d866b0d2e 0x1b4c38f8bc317f2 0x18443cd87950cda 0xbcc17885e50af6))) (q (q (w 0x56c25c8bbb05ea 0x336182849508de 0x12e4066807907f1 0x17940ad80a30582) (w 0x1ffa051c19108de 0xa1c1bb856b1832 0x28c6bf87ef054e 0xbac178801104b6)) (q (w 0xfdc062819105c6 0x3552051c625063e 0x19544a340cd8046 0x29fc10e8bc48323) (w 0xa1c05c815b007a 0xbc443b82850316 0xbac447825b05c6 0x7b66928ab283ab))))) (q (q (q (q (w 0x28c062880703aa 0x189418f83f70ce6 0x15ee37c896087f3 0x1d1c63d80e310ed) (w 0x87437986f70ce2 0x56c46087e1164a 0x209c0ea803d17da 0x201c1fc80110d52)) (q (w 0xfdc33980a3018a 0x34da071c625063e 0x1bcc43b861b8ce2 0x23043f08b25008a) (w 0x440ea815b11ba 0x38c231846d17da 0xfe400886a9104e 0xfdc33980a3100e))) (q (q (w 0x116312831f018a 0x1a6c3938d71047d 0xb2c413809d14ee 0x21dc14383770172) (w 0x31440382e305e2 0xfdc3398045108a 0x34940518625063e 0x31440382cb104e)) (q (w 0xc7c1fb86730146 0x7fc09d40e38c4a 0x1c4443b824f063a 0x22ec4f28099120a) (w 0x1f8425c8d05079e 0x24f435488dd1182 0x52c3168b490dc6 0x15b40ad86f70e8e)))) (q (q (q (w 0x258437789910c56 0x22aa09dc2eb0be2 0x279433080390d32 0x21dc38889050af2) (w 0x56c46e88c10fc2 0x756315856d0c5a 0xaf405d81d71639 0x7541278a1f0576)) (q (w 0x2d240a5813b08da 0x264433887471716 0x1bcc37b893d0dc6 0xb6442e89610dde) (w 0x17c435482eb104e 0x237446080e30022 0x2114062880702b6 0xfdc33980a3008a))) (q (q (w 0x28c5f18625063e 0x189418f83f70ce6 0x4b41788876808b 0x28c02282a7052a) (w 0x189418f83f70ce6 0x1a0c1798328808b 0x45c09186ab03c6 0x1fa41f181550f26)) (q (w 0xb241658aaf0fda 0xacc12d8271012a 0x1ac437c87f90f56 0x1a543ca871f0f36) (w 0x11bc57287990e8e 0x7f428b83888147 0xd24512829913ca 0x1b8c55784090b96)))))))) (q (q (q (q (q (q (w 0x1d1c68287950e3e 0xbac31584910f32 0x2b943c789910bca 0x441758acf08de) (w 0x270c04a8ba50146 0x1d1c68280190fde 0x1e543cc89910e3e 0x1fd42b58ae50f1e)) (q (w 0x189418f80c50f56 0x33200cc46f008a 0xf8c6108a7700f2 0x245c55c86f10d3a) (w 0xc1425c8095092a 0x96c16082711776 0xbc417982f50022 0x56c23785e505d6))) (q (q (w 0x662f2801912be 0x1fac3f782f11af5 0x189406282a7052a 0x28e00c860b063e) (w 0x213c0dc80cd01dd 0x19b438f8c091842 0x2b943cd87950df2 0x20b40ad846f0ad6)) (q (w 0xbc417982f510d2 0x1794153829512be 0x38e16c880e819b 0x334022412d9092) (w 0xcb200cc0a30032 0x1abc379812303c6 0x2e453b869d0ce2 0x56c413898d08e2)))) (q (q (q (w 0xb2c403887710ba 0x9c404a82cd0592 0xa5410040a384b6 0xbac17180110146) (w 0x1d1c5dd40a385e2 0x11400c80a2819b 0x11618f8625018a 0x31416681ed100d)) (q (w 0x11400c831f0c4a 0x28c1fb804e8147 0xc7c31280c50032 0x1d1c5418834809f) (w 0x2f340aa84710dee 0x201c3f582dd0fd2 0x2e43388a768297 0x1ddc4b089f10de6))) (q (q (w 0x209c65889c3012a 0x18ac05d89928373 0x264450f8a25057a 0x1bbc231893d0dc6) (w 0x93c12b89610276 0x237442281b910ee 0x133c35485f11182 0xc7c31280c50296)) (q (w 0x1140518011009e 0x273459440a38032 0x201c5ac87ea8277 0xc7c31280c507ee) (w 0x52e05182a70032 0x202a0dcc2cd03d9 0x6e416e80110d52 0xa9c0a5804f108a))))) (q (q (q (q (w 0x6602280190146 0x56c04e847112b5 0x13e2a4862a808b 0x28e49e8991063a) (w 0x62c18e414b8dde 0x75610989768373 0x78e178820110c1 0x45a0f6c2cd1789)) (q (w 0x202a100c45707c6 0x101211fc82f0596 0xb643f4425789fe 0x11a430842998fda) (w 0xd261ef8a3e8583 0xf8e41082d910ad 0x2e421fcc631080d 0x1240c38035003a))) (q (q (w 0x1264aa8970803b 0x101616482cb1019 0x20aa22bc6a301d5 0x152640584cf85b2) (w 0x1322318c03d0381 0x67232bc339067e 0x31c20cec2bb02de 0x2d84279467396be)) (q (w 0x2a445c3468189aa 0x2b4441346838ce2 0x27422b89708d1f 0x15f45a94457829a) (w 0x1a563328af88afb 0x1a5e29e852b1871 0x200a102c3910409 0x1a6640287ef13aa)))) (q (q (q (w 0x2092351ca571741 0x26400046a985ba 0x13243488035097e 0x61a68a790702) (w 0x132404c809f06e9 0x1a461a685090d22 0x1f2355c2d9103d 0x2754437407d854e)) (q (w 0x1be432f46e5907a 0x53404e80ea8e23 0x5460a8832c8f27 0x101a40dc2db0fd9) (w 0x15446a444078b8e 0x3d613180f4905f 0xc32265c2630995 0x1404580430d8536))) (q (q (w 0xcfe19f8374906b 0x17a037c06f15e1 0x56403a405f8a06 0xdd6232895080eb) (w 0x721e9c3c307a5 0x1434558401d86a2 0x1be010806e9157 0xfe200ec09b0039)) (q (w 0x10221a9c3530a66 0x67418e435586aa 0x2dba0cec24f0be2 0x55450643f98892) (w 0x11e4348453388e2 0x2ef223cc5310b72 0x24c61746918016 0x1b5e36b87928127)))))) (q (q (q (q (q (w 0xcb245dc291152d 0x25460a6898717ea 0x256e47b80d3100d 0x25de4ed81e50999) (w 0x6742bf86bf0ed9 0x289431581ff0a2e 0x24f43718991063a 0x16c41fe419d849e)) (q (w 0x9c01284ea87fb 0x264e165888e9307 0x1254259828b0e7d 0x11dc4e787ff06c6) (w 0x319a4eac50702aa 0x1ff44ea87e9016a 0xc7c06249d58032 0x2754506c62513cb))) (q (q (w 0x28662808ce693ab 0x12ec26686a50c21 0x19542ed46a58a02 0x29e63058625063e) (w 0x1fb453fc9cb1715 0x1fa416582d90fe2 0x2abe24a85e51246 0x1ffc5578afb1001)) (q (w 0x29e44e78d5f0bb6 0x275400c87fd1006 0x189418f807693ab 0x27564ea8077835e) (w 0x1dd253ccd290ffd 0x31ac3ff4aaf815a 0x2ccc402822b139e 0x644ea87fd100e)))) (q (q (q (w 0x2abc138407780ee 0x9642238c9313ab 0x643fe87eb16de 0x305a03bca0d00ee) (w 0x1fa405a82711962 0x2ac622387ff1442 0x1fa416685130fe1 0x1ffc558880705ba)) (q (w 0x177c3f782f1088e 0x283403b80190ffa 0x9c42e98cc280ef 0x8741464a0d8896) (w 0x70c1b985ae851b 0x278c54886b309a2 0x60c37886f30dea 0x35943f741c38a6a))) (q (q (w 0x32ac60e8d4e9563 0x1e8437c8953137e 0x7743f84ab38f52 0x24f44f68a1f1006) (w 0x2e430888cb0f1e 0x10fc23084850902 0x123422383e909f2 0x2acc3c28acf0ffe)) (q (w 0x17943fc87f50f56 0x30f43f4828d0fda 0x2d4558880505e2 0x1fbc1788c3d0fd2) (w 0xa36494861683bb 0x2f34242c6f112a6 0xbc405a87e908ee 0x232e14a82a90fde))))) (q (q (q (q (w 0x264422387850ffd 0x28d432a86ef0bb2 0x189418f85970456 0x27b630587ef05e2) (w 0x13e42308a1d1b09 0x1e143ff844707d2 0x1bbc378899112a6 0x20144b287ed164a)) (q (w 0x77440088cb13da 0x1fbc17882a70fd6 0x1ffa0eec2950552 0x1fd43d584470b36) (w 0x1bdc3a386ef0ff2 0x142c11581c28b37 0x12545c787ca9197 0xbc422387ff06ce))) (q (q (w 0x165c34c822b0fde 0xaa414a82a70fd6 0xcac465881a8f97 0x8ac3f782f102aa) (w 0x201c14a82a70fd6 0x201c5e382a903ba 0x206e154880103ba 0x1fa4591859b102d)) (q (w 0x1fac40d880505ba 0xa543f782f1054e 0x166e15481dd100e 0x157430c8a4b0ba9) (w 0x9ae13584d509b2 0x13e42aec61d09a9 0x19bc2ec826b06ce 0x18942cb87cb0d32)))) (q (q (q (w 0x201c15387eb052a 0x9ae2cd82a903ba 0x166c135805d1009 0xaa43fe81dd100e) (w 0x12ec3448a5283bb 0x640ee807684d7 0x29cc38e89be80ef 0x22041ba85790b42)) (q (w 0x11cc10341dd86c6 0xd8c44081dd0af2 0x199a0eec2f30a0e 0x5420fdc16f03f6) (w 0x7cc36141518452 0x261a0f9c531198e 0x214c16c881d1946 0x23ac2f281830a62))) (q (w 0x81e47688e71076 0x25400886a301e1 0x1dc0a689c30592 0xb6430cc81d0b37) (w 0xc3b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,266421887006847656529391893313625420625210059631304710),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,1523770),(12,8523522113),(13,869292046204256390),(14,31435797993660752312082437),(25,10330559509787811454981),(31,9740061028098951421956),(33,4686036006805302992981),(34,3136239252896628293657),(36,1445724208050642973),(37,1582216129874555527191914881269764),(38,25942680003083386629978382538154258800297690316804),(39,14094352873655196172327),(43,13540261456164526620678),(45,864796144299327633),(46,16980517093),(47,34156213174254881670340688),(51,175929444278289),(52,1477242807097417796),(53,95668115996806),(55,23576857594766550171230217),(58,1445706059598692369),(59,8523358232),(61,15679948653028559650824),(62,11342758040),(63,1153054011731837073),(64,2576145813759862172041821817110553),(67,14497013929),(68,11437535316287005581337),(69,1400689308939567126),(70,77076917049169904617586839),(72,77682339423856783353233555),(73,117661972979867),(81,124830113842996743147839543),(82,207993875130472236912331505668),(88,108211478892378172973981734),(98,17047224473),(99,14227898452),(100,9445881521099398504607),(101,4169378527562365771808),(102,28790349856),(107,76774833298840821064843447),(108,14295572633),(109,886468435123296013548869959702),(110,4381530368342877960579801465110664),(112,11953940565911115702281),(113,100067168403484),(115,99134869002740745380241429),(121,8782738975630554362969448880799769),(122,8523251546599267180693),(124,55617081717386495095152791),(128,65289853292827638014066824),(132,468412845831405585),(136,132504104542374),(138,1540278906014556182),(146,235851418828832),(147,193520220758039),(149,126455314186407),(150,100059182366748),(153,13134563722822712401961),(155,130869688240410236721250326),(156,53171269989667405922270528087676788742),(157,210564060790816),(158,77682007170795373673767081),(159,534855084482612888824553070738),(162,980545229865414659284123492358),(163,1531292598487515156),(165,97024819991860272129597495),(168,1441187617638162449),(171,9371914380475614281880),(175,977398777151930452),(176,869290396399902854),(178,193528878317600),(182,2576145827059595894463215301959686),(184,563009332418453533),(185,124825206662251983023669283),(188,279807698175818435469571915808),(196,9298149886439818182740),(198,1582191373794258791636246970105860),(200,1144052859924906153),(205,10846928735012546469922),(206,8376949639954488399999990738903080),(208,127006881947811),(212,1040440377788924066),(213,1035923583082487970),(214,1139539363417989148),(216,11806208963692498034720),(217,12654930360856406949929),(220,1396207702229082167),(225,97020466456664539434164265),(226,8412706208291262996684),(228,107598567396306946577735716),(230,1261043632543309844),(234,517249968732870609721648218416342255255558),(238,21104029989327941048505234114583273478),(239,15503769735),(241,819724959491825727),(244,90671207561213339947524108),(246,12550373420),(248,15680200859556904206344),(249,314474553079768606943689867289),(253,262470492037476332792252293159),(256,10404346509174138716187),(258,9445877012551230595277),(259,41875550210094463578622662542335713305),(262,77380661434356521609445588),(269,972895731307429959),(279,12581233460404688822340),(280,1582186420220897410657437207363590),(281,2271823009066154195719340926566406),(282,1585335794620080160),(283,1062975420973621459),(284,1085473624947933318),(285,1148557009375518910),(287,92362869375004),(288,7140101492197315107143092806033428),(289,869299743725060230),(290,13208337187768711389231),(291,208915598630941),(293,72542633555360055442088102),(299,3800484190580992426004),(309,302088503152099495923960660009),(314,83566776385560),(320,11437553315291882373142),(325,8377090783555639093826377032065094),(326,208922578231388),(331,869295345141883030),(332,83565836730392),(352,1711436586065551445),(353,1148520721598988442),(367,1053962173263904832),(379,1396148323769245737),(380,1396148323769114649),(384,17114341545),(386,12987070829527696941081),(387,17181450409),(389,17181368489),(390,9408663734191557648528),(391,314473645426011072901985517576),(393,1148522920890466438),(394,14499618272979467206722),(396,1148522920622030982),(398,1396185707433091110),(408,4612235519711112765522),(410,9371918885174753083542),(414,188030850687043),(415,250093812170447533423001124868),(416,108312768168070),(417,13355991186),(418,116009349562502),(420,1540287703718486101),(423,7010591510957521100953),(425,7221379652282700511306904238661652),(426,12544200348022624911365),(428,11953940565911115702276),(430,14228750533),(431,8855473100954839015478),(434,179227241136199),(435,1753287),(436,1884359),(437,2072634),(442,68725584355398),(443,855785096552456355),(452,277332120402588647808542720046),(453,1067479020399337635),(454,112710814679174),(457,193529012690976),(458,423382349800521753),(459,120407396073606),(460,129203489095814),(461,208917746393196),(462,128657491853447),(464,15385039471619369934884),(465,1062975420973654229),(473,1153054011731583152),(477,126455112343653),(482,1441214007527972889),(483,1157541660923494484),(484,828762940978290711),(485,1153061709118423103),(489,2251609940124593096610591969361926),(493,37783101313563760603562032),(496,12617964806318856790041),(497,125351036813340),(504,137453383336083),(505,16779010195),(506,981902380739747986),(508,14429905049),(509,226503757905945),(510,1157557611426259013),(514,12549718044),(515,12544231877068844466196),(517,3800484194429417340950),(526,8117540287063797284998),(538,38388006945207401260097577),(541,15503646889),(542,118761685926023),(553,3837386685925653004313),(555,37783433251352851240919062),(556,124826092304153396034289690),(563,1585336893929947165),(572,32522202727457796615533376603334396063664797065222),(578,176486985211996),(579,9408979025752724644060),(580,1153061708312830135),(589,2576128491667288936085706539925510),(590,837765198806908986),(591,12913288357382577635358),(594,122610177982622),(595,139652943790238),(596,767578441438653140432763371542),(597,1950141653927010312),(598,208915598762029),(602,1585317101982449691),(613,8523359633541422145688),(615,92369513185320),(624,102258876825628),(636,120960709206164),(637,1148547113099509926),(638,1148520721666203798),(649,572004985794420765),(650,13134581738870691110980),(652,12349284499),(653,4605638827650331662195449860890392728862507012),(656,125908377247917),(662,10330361346456203501573),(665,4169347002364974202909),(676,92361929850908),(679,11437445230550092947478),(684,9445881522747860492493),(686,141304224587997),(687,16980418733),(690,1135039063399366828),(692,1441187618846335005),(693,69827377684565),(699,21104030014091276154703722599948689414),(701,238048629997593),(702,257522661737771766130598551560),(703,13503521126143666995246),(704,13503584177088541573166),(705,13503584177088541540398),(706,13503584176538450182190),(708,4685864843628096200726),(711,1062978170289602773),(712,1720444885033402462),(713,1144046262788374702),(714,2089153),(716,13614192579538177277990),(717,6752287523536581664776),(718,4612235519711112724528),(719,1974465),(720,21103644591356310488466182758950109190),(721,17114734776),(723,1711436585461309485),(732,37783433377473436244942930),(733,4612235519711313764393),(742,16980467941),(743,140754468954238),(758,139101106339898),(759,116561118265408),(761,56494339984083571455552777497518145542),(762,15237582612070249488413),(772,1053968771273293926),(777,2329605747565473735624486010010651455923950755715811016710),(780,524941891396524686711972175880),(781,1896116051188645913),(782,64079820727098884116455432),(784,103374594981762692249215001),(785,9445872506202085826686),(788,37783433323401100503883788),(791,210015244378174),(792,10920940892388331929625),(796,208915733127197),(804,1053968221517553861),(811,1603340847951945795),(812,14499438098204019703812),(813,1825580282690812405835944039596036),(814,14647012050793696116740),(815,1441214007528112169),(816,14794766178158820032578),(817,14610172612439680614406),(818,15089733908562725355524),(820,139105066270805),(821,14462598659850004201478),(822,3547417),(823,9372085532107076313286),(824,3449113),(825,21103360625242458566285466991922978822),(826,3350793),(827,972894630655230105),(828,12581165904211053412388),(829,25942680000359466078481550488527759928556655788036),(830,129660245848911147956273160),(831,16980598910),(832,111229698831723519602917424),(833,1042401130417969196137072238600),(834,38388006913682203868504096),(835,15089787958356128956422),(837,3481929),(838,3481959),(839,1134996176539451420),(840,75566497784037700388667526),(841,128658230165717),(842,20771398466877200190775672020326727684),(843,2535578532576972072111705464258609),(847,1711436586065731685),(850,309521885859327508243240263716),(851,3219739),(852,139104327958556),(853,117659354710044),(854,3350811),(855,3416349),(856,3547421),(857,3481969),(858,828762397262659638),(859,3514697),(860,1148555909394112725),(861,9445872513900143747284),(862,1720444884227678255),(863,3350823),(866,125908645748885),(867,1585317651738239001),(869,3547433),(870,3350827),(871,3416365),(872,508962288934690857),(873,3547437),(874,1612345298226176038),(875,210469454010727375066166927382),(877,3449143),(878,14430150825),(879,140203504844978),(880,3547447),(881,3383611),(882,529893349137613251332679581761),(883,1585329196946268192),(884,3468370736910061248532),(885,3350847),(886,77077470591120199711760562),(892,3547457),(893,3252551),(894,3252549),(896,94568872820780),(897,1878069770264944660),(900,3449161),(901,3514711),(902,92369849565224),(904,1950120765420978217),(905,1148555359906414687),(906,14610298737421724516418),(907,89464347790447414392070149),(908,15053020595190753755202),(910,2695489),(911,3449173),(913,4612172453921891262489),(915,3383639),(917,2892119),(919,139648849559678),(921,125355198398564),(923,16979066908),(925,89070912028700),(931,3514721),(932,126454710026342),(934,2941285),(935,1441187619047448601),(936,3449189),(937,11437373172956055093273),(940,37782068178780597851987990),(942,3449191),(943,117658617004118),(946,105563989098560),(948,100066430959670),(949,1261030437330010129),(954,89070643593240),(955,138549337931900),(958,302088503152122026567353647124),(959,116559105376340),(960,14093884496544566927422),(961,8117526748223207784582),(962,1720444885033214014),(963,1067470223769706644),(964,12949965645805820968966),(965,534855084593347405261384892568),(966,415961757322706005379592093700),(968,209464549146656),(969,10330559522981749661718),(974,139648245416020),(975,140203505017030),(984,15827522612765866991624),(990,208915598762085),(991,767592343199765657278839406633),(995,141304223744064),(996,139103993372868),(999,1477242804882448409),(1002,564532698138107373520033136656),(1019,10920927381589718278152),(1021,12986931212991110316061),(1034,954863736786714770),(1035,16980517080),(1047,1085497817693896828),(1050,13208364209366676987945),(1052,1657386792661819433),(1063,1531274456545304595),(1064,37783433377478385121165360),(1072,837769594772398143),(1075,2941209),(1077,127006882062499),(1086,140202431144114),(1087,138002401026172),(1088,572017632795746391),(1089,140203907670230),(1092,1144046262251462854),(1098,1481735960290443286),(1100,140204713033918),(1108,8634107672321068671133),(1109,71946554610135212167364506447847301126),(1111,9335119983066211024996),(1113,1876180),(1114,116558769324076),(1115,1657386792057839661),(1117,1040435979809603753),(1119,32644834507279763107266628),(1121,89464347821972611783745544),(1123,131953811390528),(1127,212522434585259104270048712509895716488465103276056582),(1129,1153061708313092311),(1131,140204578537635),(1133,208915598770205),(1135,9224331401442813452422),(1137,16980517047),(1159,1585317102452211741),(1160,1585329196409028637),(1161,107598235323386772274356229),(1162,15302287460),(1163,229256563695636),(1164,1396170314471628838),(1165,886458763938104537795170590761),(1166,172881887523589297107181947861687311925254),(1167,1769641),(1168,131955891765288),(1169,563017029939372061),(1170,104465887019143),(1171,208915598770235),(1172,1876077),(1173,2150158270771006118228631549427716),(1174,3416405),(1175,7896035226495780937880),(1176,3481957),(1177,3468402263757861552196),(1178,25942680003081725013854013281011702741382419578886),(1179,2097335),(1180,2629929),(1181,12282175636),(1182,3383607),(1183,2629943),(1184,1139529467410686109),(1185,255035295425001064963609272352),(1186,3383655),(1187,2097321),(1188,16778936503),(1189,828759099802067089),(1190,117110337847449),(1191,14295687321),(1192,96720412005798554229776409),(1193,3416445),(1194,3121473),(1195,176480005865564),(1196,4686035996357056487449),(1197,9297983254902872915992),(1198,209461327675424),(1199,4612235504315533869081),(1200,175926223028249),(1201,6789194545579406074001),(1202,16175112365),(1203,2097345),(1204,1585335794619645981),(1205,1396148323769171990),(1206,262472003526792244405626601478),(1207,2097305),(1208,1711436586065502237),(1209,2793753),(1210,999917878962200774),(1211,7220795341561732568801488344064045),(1212,137453652058290),(1213,129757741752525),(1214,3449175),(1215,10441208451781321949190),(1216,127006882062505),(1217,1612345848116297735),(1218,7084256859269248835639),(1219,11806425149668885504025),(1220,1585336893997506592),(1221,16980263099),(1222,12752183446),(1223,3468402264857373179974),(1224,3383679),(1225,138549002207290),(1226,14429913241),(1227,17114734761),(1228,990910679573004436),(1229,1445725307562475582),(1230,4686036004053637849120),(1231,314473646385435442063478226985),(1232,3121521),(1233,1040432681274597526),(1234,972895731307823254),(1235,2892117),(1236,37782732306603249683062825),(1237,563017029939593248),(1238,14295695513),(1239,1745049),(1240,194068164886560),(1241,176477925244960),(1242,4612172457769041264672),(1243,226503757905952),(1244,15772459181),(1245,125908645748947),(1246,972894631593811989),(1248,64684320575458385446764690),(1249,1499284),(1250,2150158270771006118235229424582662),(1251,14429790361),(1252,140751918506168),(1253,1724948484660699181),(1254,3137889),(1255,14430150840),(1256,31132238197548901095252000),(1257,17181638839),(1258,7859141735599112912920),(1259,1581114),(1260,954858789118541908),(1261,1603340847884836949),(1262,869289847181066376),(1263,454910296977547289),(1264,188572553150496),(1265,3416421),(1266,17046904897),(1267,126034354072502717410123781),(1268,176480005750813),(1269,17181253785),(1271,12282208409),(1272,828762948092846230),(1273,105565130121280),(1274,208915598639163),(1275,1711437685778587693),(1276,117109935120537),(1277,132506923606212),(1278,1153061709319864540),(1279,4685864840329091661849),(1280,1085468676877262984),(1281,17114833112),(1282,13134644787066249257001),(1283,3137917),(1284,4686036004055584038967),(1285,37783433377477285340905520),(1286,1026937825378115732),(1287,1720444884831887422),(1288,138001259675772),(1289,572025877991792669),(1290,9334935312384631013440),(1291,4169419070954329710628),(1292,4612235514213554298921),(1293,973114565064546966433114931204),(1294,208915598639155),(1295,1396185707433091094),(1296,4686035992508765814813),(1297,1720444882952634419),(1298,11585127269531094761514),(1299,1477237857080344593),(1300,4169387534761620480032),(1301,999917328065044630),(1302,13577312604388730609681),(1303,1744450650320982405170890815881220),(1304,1157541659983642688),(1305,671105072142934101),(1306,1441221704109449264),(1307,132506923622598),(1308,1139531116543770772),(1309,141300197212272),(1310,9445602264932320223377),(1311,1540287703718486098),(1312,16174817464),(1313,10920936392636995239944),(1314,1720444884026638427),(1315,114861087508179586827198500),(1316,15385147566807795408932),(1318,170436516528135),(1319,4612172442925231693872),(1320,4612194960923368546349),(1321,11437445230550093021225),(1322,140202028310681),(1323,2629913),(1324,1265547233580154912),(1325,3514649),(1326,15975348768584749072420),(1327,9408668240540568248489),(1328,16980418765),(1329,309521885785468466657648517126),(1330,13134644792563942072356),(1331,1144031961552691283),(1332,1261030437598470164),(1333,140751918268569),(1334,115460348764943979406581822),(1335,7932955736791659724953),(1336,1531279404817883156),(1337,1477237857080123409),(1338,1531279404347662356),(1339,1261043631469543444),(1340,7895891080517620916248),(1341,636378257183647716534449004697),(1342,2398292919958219440136),(1343,38388006913694299167612973),(1344,139654956302364),(1345,16980517033),(1346,257522660409556646080314417160),(1347,193521630543904),(1348,65289927305006456155340949),(1349,1337604827618082848),(1350,257511175503540295367609548808),(1351,1261054627659620377),(1352,3449129),(1353,31434469602905265302405128),(1354,16980123832),(1355,8523251547150365376681),(1356,3481897),(1357,11843273600171703156777),(1358,139654956302400),(1359,15369535597),(1360,15368822853),(1361,8377170021392622178190477824417893),(1362,1582191373794443236556237485244420),(1363,2097301),(1364,1531291499445788692),(1365,11843201542577665228825),(1366,26296534919090384597680153),(1367,959355791273533464),(1369,63639366473738049253693291235192938502),(1370,141303419363557),(1371,17114833080),(1373,1477237857079926792),(1374,26296534932601183614009369),(1375,208915598884893),(1376,208915598368797),(1377,238048629997600),(1378,980486898678258051896658460738),(1379,2941225),(1380,1400637077976170504),(1381,139096744271935),(1382,140203907670214),(1383,1720444885033271358),(1385,188022595969094),(1386,972895731105652759),(1387,1477290086768123929),(1388,140203907670182),(1389,1657386792527921200),(1390,1080989263283986477),(1391,1540278907021344790),(1392,8855473100953094184988),(1393,1878069770264944708),(1394,208915733127260),(1395,13577880060690558484528),(1396,1153054011597127791),(1397,132506520682669),(1398,1157514174474879040),(1399,8782540868951955669640180626825224),(1401,4612172453920750567456),(1402,89464348038150891455676424),(1403,12101519022649772417032),(1406,12617996332616766644249),(1407,14093884491596093153335),(1409,13208440776058035019814),(1410,16174817449),(1411,3023145),(1412,10957874945921974403120),(1413,111225344855152482161369129),(1414,1582191373794258791633498526580740),(1415,116559843393620),(1416,1531274456545263621),(1417,51510160895823749418672850371321397252),(1418,106179065807071620372715647736749119029252),(1419,124825649627337670324174870),(1420,1157541660788949056),(1421,454910294360301593),(1423,12483289211),(1424,1153061709117382719),(1426,1441187619047579689),(1427,16778936483),(1428,193521630560288),(1429,1540282755446382662),(1430,1157542759495286848),(1431,257511175503540295367743766536),(1432,508953491499458585),(1433,16980517048),(1434,1860056470931382331),(1435,115461713896082819160965185),(1436,767589927709886211576308391991),(1437,623994319924183908286225260569),(1438,138550478782588),(1439,4169270441171308847129),(1440,90673421170501635002310673),(1441,141295700803648),(1442,10920981424784978247705),(1443,314468810017930061360973086726),(1445,138551418126364),(1446,210015244730447),(1447,107606942186582413404307476),(1448,1612345298226036774),(1450,3023177),(1451,13208332683067693391913),(1453,5111736737222538942674960850075688),(1454,38387305910394601972547590),(1457,15053020596840490975298),(1458,141295566585920),(1459,1144046262452805830),(1460,115460311799385593230114870),(1461,1441187619047604249),(1462,14056991003448674074683),(1463,1769655),(1464,1085493418639671340),(1465,28412966863725374375903252),(1466,1860104302371561534),(1467,34156139369254290301779997),(1468,1531270608053313561),(1469,8486367059600433004593),(1470,1603340847884836900),(1471,1053962173263822902),(1472,117659757854806),(1473,963857191877664917),(1474,64684320575458385446764693),(1476,107599010100150317097525289),(1477,1720444882482896955),(1478,1540300897388240966),(1481,7822284272946888998961),(1482,982950687764291910316884803588),(1483,89070979162136),(1484,4686035996357056454681),(1485,17181450423),(1486,13577312601638340780073),(1487,34156139369251541724037128),(1489,10330604558978157584404),(1490,186923084324884),(1491,118780098020886115820675078),(1492,14093884496544566927454),(1493,1657386792527462441),(1494,16174817463),(1495,12282150975),(1496,12281438231),(1497,12349489173),(1498,1441187618846269481),(1499,1157519670690938924),(1500,77680568234652642405392433),(1501,23622967328),(1502,1125997774250328198),(1503,16978903068),(1504,1657386792259280944),(1505,153933775577095),(1508,10920927390935567114248),(1509,89070979162196),(1510,175926223028253),(1511,13134568226422339739683),(1512,118479416146543790589607942),(1513,864785694038827049),(1514,1153061709118554175),(1515,1139541013222342768),(1516,129755257798720),(1517,9445872513900143747292),(1518,124830888998063758061060158),(1519,1135035763589218428),(1522,10920940892388331905032),(1523,1441187619047464985),(1524,519972560441794382149107979191628505153542),(1525,1135039612617457708),(1526,138549002207276),(1527,51509167028041400470556865141441429508),(1528,990910679707459780),(1529,540417582215828345356596821566431277760518),(1532,186923151433795),(1533,23623073871),(1534,14020088513050473889869),(1535,1157557054086283376),(1536,12101532530699875459097),(1537,12952371228),(1538,824227459473530965),(1539,131948911886364),(1541,594245072691046850945888796688),(1542,628911625031406149845175746576),(1543,1531274456948449348),(1544,139649990410366),(1545,14093884496544365240375),(1546,11437445230550361497641),(1549,1466426),(1551,702645113142878232),(1552,175926222913561),(1553,1441187617906696217),(1554,139100435169308),(1555,1139510767524683830),(1556,1466422),(1557,13577880060690826919984),(1558,386269332112014665571836854288),(1560,105563652882476),(1561,1153061708514549982),(1562,563009332418158617),(1563,13134568228071808999492),(1565,1711436583582261277),(1566,572025876515373085),(1567,139104396026052),(1568,1417274),(1569,1876037),(1570,37783433354935643744313369),(1572,1715922041267961924),(1573,702645109115854872),(1574,262469585527588075253608267780),(1576,37783101282017120520314905),(1577,37783101241484723873980441),(1578,3121481),(1579,1585335794619621401),(1580,17114341560),(1581,572004985391734809),(1582,1657394489444892775),(1583,37783101209959526482386969),(1584,12987070839973057110041),(1585,12987070839973057077265),(1586,4612194971918484611097),(1587,12349530260),(1588,17114529985),(1590,37783433377475084706750505),(1591,140204578537530),(1593,881516070650823149022048067652),(1594,14093884496543895527471),(1595,421999318507089064353437917760836690321433),(1596,1499157),(1597,1261108503125368840),(1598,37783433377478385121165392),(1599,1720444884832075863),(1600,37783433336941040000933929),(1601,99140625102983328589750280),(1602,139102448681018),(1603,38388006967750141965828144),(1604,314473646385444452012183502928),(1605,4612194980716322562073),(1606,1661896990164615260),(1607,14499438109751106387972),(1608,1764762774112797123438590556241924),(1610,9297861644516311343132),(1611,2941239),(1612,235852828213280),(1613,76170738909512335351848985),(1614,2398355970353002627080),(1615,12064648055249806393410),(1616,122060220833990),(1618,3023169),(1619,34156139369243294984175641),(1620,175926223028255),(1621,175926222970911),(1622,1135009372893569078),(1623,12101532530699741241369),(1624,12349317267),(1625,9445872508951536042110),(1626,7231988436749660299328),(1627,1878068670753316884),(1628,12886368320),(1629,13221912710),(1630,972894629849628806),(1631,4686036011751695720477),(1632,101167352135815),(1633,1026939476592181396),(1634,202864257794080),(1635,10920981434130827083801),(1636,2892105),(1637,140204712853688),(1638,4612235516961863991376),(1639,30527148017367840857464854),(1640,11437553339481406758953),(1641,4686035996357056512025),(1642,563009333962252373),(1643,279807698323500495343442329670),(1644,3800452665382057467945),(1645,188022797295623),(1646,10330568524683446263828),(1647,140204712804530),(1648,2576145827663652890332513010057222),(1649,137453383622834),(1650,17114833079),(1652,77380661420844622343233735),(1653,309521886043808464728631189572),(1654,563012083076276249),(1655,272378244514564324466885058585),(1656,12654930360857413599273),(1657,15975389300981395390489),(1658,9224353939235515285650),(1659,828762948092846232),(1660,1876053),(1661,12101573075742046683144),(1662,1769625),(1663,262473817026211139639362863110),(1664,1589822351347335190),(1665,117658280968236),(1666,193520221036561),(1667,117110270664857),(1668,1878069772278399068),(1669,1585329197415661585),(1670,17181614233),(1671,176479200313376),(1672,1914091971287580713),(1673,508957339790213152),(1674,508953491499515933),(1675,1657386792661680169),(1676,17181638809),(1677,633902378359559070909156687904),(1678,3894673306063916879247196864118843),(1679,563017029469773844),(1680,508962288934559769),(1681,8855401020267365720108),(1683,68916741679864736646611096),(1684,69826572509271),(1685,12752183319),(1686,8486529212277702140004),(1687,1144042962843959422),(1688,463918594066292761),(1689,1026939476592181401),(1690,563012078848417817),(1691,1261108503729405977),(1692,16175161573),(1693,11946762388),(1694,11946631316),(1695,18740379517029239962648584),(1696,7748648056709222342685702887006263),(1697,5111736741454959920970074975699030),(1698,9445881505694423179319),(1699,138552693194852),(1701,4612235505416387403796),(1702,57430765657729374349934679),(1704,208915598770253),(1705,9371972910221762240575),(1707,14564253849),(1708,131956697014313),(1709,8855473100954167926828),(1710,125355600781417),(1711,14295818424),(1712,7969822186296669536391),(1713,176480140107884),(1715,100617126486182),(1716,100066094661676),(1717,563009331411681309),(1718,100063880069164),(1719,26296534919090384597655577),(1721,139100435169324),(1722,1286202),(1723,623986766573227455825021427836),(1724,229256698241053),(1726,170428463505415),(1730,8377170021392622178192123668914226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199e312831f0321 0x331a344c18b00f9 0x3574298822b1612 0x20ec475820707aa) (w 0x81e00c88ed11ce 0x1dc41d803d0c39 0x1a6629f8c448c3b 0x9ac1c0825119fd)) (q (w 0x15e42488a6d16ba 0x2b3c63a80b90176 0x1ea44728d3f106a 0x6541b4870f0ec6) (w 0x1f3426e88ab1a62 0x179401e88ad1192 0xbc40ad80190a1a 0xbc4061830e84a3))) (q (q (w 0x18ac248869684d7 0x2acc669899d1526 0xc3e178815b0bca 0x143445688c90f9a) (w 0x1a5234bc03d11da 0x334c4ce80bb0922 0x1a56178815b193a 0x94434b818502fa)) (q (w 0x1a64429861d10da 0x239c41d803d0bca 0x1f3446488ad11da 0x1dc10385970032) (w 0x13241b680ee840f 0x12ec27f8b510172 0x69417188e9131a 0x3cc3a883270316)))) (q (q (q (w 0x1e544a286f90cda 0x14fc4fb878f0f36 0x94615382590032 0x280416c80310c31) (w 0x64153825110a6 0x1a1445a425180ee 0x21b41788c3d103a 0x23b4473815b04a2)) (q (w 0x81c03b80190cce 0x3bc0c78b94840f 0x1be433686d5028a 0xd443c7879b128a) (w 0xf42f286a515ca 0x16845674145829a 0x264427285790936 0x63c6484251928a))) (q (q (w 0x1b0429680ef037e 0x11ac23e82510d36 0x2a4c10b8229028a 0xf428084bb029a) (w 0x14f42d0414586c6 0x2df4128c7bd048e 0x8a434e89e312a6 0x53454980ef193a)) (q (w 0x30f21b6c03d0a02 0xdb61b680b9175e 0xdb44c188671785 0xdb60a685010976) (w 0x11f61e188811199 0xdb419c84770d49 0xdb6280847d0bca 0x334a24dc6ab1a85))))) (q (q (q (q (w 0x942054619892a 0x6cc19e440b8046 0x8a42d0833d8672 0x26ac2bc84730816) (w 0x22041ba8a9319a6 0x126c1b1815b092a 0x13740d7847d06da 0xdb601e85e50a02)) (q (w 0x35c1c7845b0389 0xdb422383e91942 0x35e26e83690c4a 0x251437c81b10da9) (w 0x10b20d8c78f0f36 0x31340d9865d017a 0x91c263853d0e2a 0x5340d8860f0f7a))) (q (q (w 0x6ce1b1817d030a 0x7160d7859b1a85 0x5340e281b10c71 0x140403b803d09ba) (w 0x102c19e81dc8363 0x126c1b1849519a6 0x13740d7847d0362 0x1dc10380d70a02)) (q (w 0x254c128860e81af 0x29f407782290d3a 0x6c60a685e5193a 0x35c0e2c44716dd) (w 0x24e419340d7840e 0x21ba0eec2f11486 0x21a443287b9028a 0x5160a6803d03ba)))) (q (q (q (w 0x1c5413c82530cb9 0x14ac3778247127a 0x2674193879b0a7a 0x1f4417888ab032a) (w 0x5f40c2814d10de 0x1ee40d941dd828a 0x5142f281dd1a62 0x23346778868828b)) (q (w 0x21920d9c3c30782 0x140419d83390afa 0x34c409641dd807a 0x6cc0ee81450936) (w 0x140425d84dd035e 0x51603b85e51432 0x5140d9c4471a4d 0x37c26e836901ae))) (q (q (w 0x261a06bc077040e 0x6fa0a2c5311ac6 0xb8c0c583271272 0x96414a898d0512) (w 0x7c60f886a083bb 0x2e40d880ef004a 0x534286803d03ba 0x2b42658700804b)) (q (w 0x60c2cd89c310b2 0x8a614a807701be 0x8a401283c11245 0x9603b803d0bca) (w 0x17940128cbf1161 0x91e05a89c2804b 0x2e1439d81a71045 0xa544e180ad016a)))))) (q (q (q (q (q (w 0x9403b80df04b2 0x6c2012c0d7040e 0x71410341b195aa 0x1f441874025804a) (w 0x284c128c86f119a 0x284c4584145828a 0x23343e88694861f 0x5f4509833b90de)) (q (w 0xf41878145030a 0x1a646b441458a1a 0x94413585e5101e 0xf428681f30bca) (w 0x22c4135886483e7 0xb244308cd284a3 0xcec1358849092a 0x7cc0c1818502fa))) (q (q (w 0xf42f2814504a2 0x1ee40d88922828b 0xf42f2886910ca 0x7ce1788c3c8363) (w 0x2d466141b18362 0x2b5464e430f901e 0xbc419dc15b19a6 0x111c1f481b1061e)) (q (w 0x81c01e8025028a 0x32012c0d700ee 0x189c27340d7815a 0x25140798c3d0316) (w 0x248c41e878f0f36 0x96414a8a130c72 0x53427f84bb0bca 0x91c40f40f380ee)))) (q (q (q (w 0x35341718cd2828b 0x3cc14a8145092a 0x91c40540f380ee 0x6c650988f2828b) (w 0x6c421d8a131079 0x4453f88588363 0x23cc41182cb05b2 0x8fc59a878e861f)) (q (w 0x20f440584cf13ee 0x3cc0d8830f0876 0x81c0e28025040e 0x284c0f9886e81e7) (w 0x207c3428d028363 0xb2c40741f390de 0x7ca187c2f110c2 0x6c40ad830f0c32))) (q (q (w 0xb6440541b180ee 0x20b424a8b9883e7 0x3cc0d8433d907a 0x1a1461e85488363) (w 0xa9c416815b05e2 0x3cc0d884470bbe 0x961038077004a 0x3ce25b8cc906fd)) (q (w 0x6c6569846513c1 0xdb6407803d04d5 0x8ac3e7871d16d5 0x45608a87528817) (w 0x208416589590021 0x23c403b84951426 0x7146a9833a88fb 0x111c03b8625007a))))) (q (q (q (q (w 0x126e103847d07d2 0x11f424d86dd107d 0x3ba012c207004a 0x2e4114818b03e2) (w 0xf44c68d4d050a 0x56c14a82590a1a 0x7720f8c49500ee 0x1bbc05c8bdd0452)) (q (w 0x7c417183270b12 0x1dc0ad850d007a 0x87454941dd892a 0x774123882683e3) (w 0x9447f820711ee 0x8a652c80ee83bb 0x30c135808b0111 0xf40ee887705e2))) (q (q (w 0x226012807711ee 0xa2c17186ef1799 0x24141b184ff1a9a 0x77624a82a70876) (w 0xbac135c57b0f51 0xb2c23ec011166e 0x23fc03b81dd104e 0x94044884511ee)) (q (w 0x78c06185888113 0x1dc47b808910ee 0x24f46a04089804a 0x26f41be41dd9322) (w 0xf43388709039a 0x78c379832683c7 0xfa447f850d02b6 0xd8443b82f1088e)))) (q (q (q (w 0x22401281c50366 0x126e03b80df040e 0x126c273c91f1089 0x81c0128089088e) (w 0xef41df80f2804b 0x9c010837e8113 0x1e9c0ad80cc8043 0x16fa013c5e5169a)) (q (w 0xd1c5f840cd8ab6 0x126e0c58b02840f 0x32822a4c8b30049 0x5344db457d891a) (w 0x1c542838bf28b13 0x30c1d684511162 0x15e421a8253143a 0x1bc44a98a530a9e))) (q (q (w 0x24f46be86f31522 0x28d437789910c5e 0x4521d6c2f1043a 0x1a0208ac93d0e4e) (w 0xf428781c10316 0x30c08a44358456 0x140c2878840822b 0x15e601e8a7c8a9f)) (q (w 0x168610e859b82b6 0x1e6c01e84ab1319 0x12ae5098639107a 0x12aa2cdcd2b0b35) (w 0x166a255c15b05c6 0x166e4058405043a 0xb2c17184470956 0x144463a8b5c8957))))))) (q (q (q (q (q (q (w 0x1e1430b84b911e6 0x18ac567847716ea 0x1d1c5e185e51322 0x1bcc37b89530ce2) (w 0x187619386ef0de2 0x1874333c619103d 0xb2c255844702b6 0x31fc4e68c568957)) (q (w 0x168230ec5e5092a 0xb244c688550172 0x166a2d0c61d107a 0x111c17185a10596) (w 0x5344cd83268b37 0xb2c33345a18bca 0x13c42b6859b0b42 0x12ae22383670956))) (q (q (w 0x24722cdc4c109c9 0x3cc44083cf07ae 0x12541b185070362 0xf5e30386488363) (w 0x13642d0c51d0baa 0x21cc27884d51376 0x96c01e815b0362 0x20b443287b910de)) (q (w 0xd9c17882f505e6 0x2dc230ec447004e 0x24f44a2891b075a 0x141c4b08cd30dde) (w 0x23cc37288f511e6 0x12ac30e83ad90de 0x12ac30e8619088e 0x26ec13385a08ccf)))) (q (q (q (w 0x13c40d484d509b2 0x18743338b5a8b43 0xd9c25585a101be 0x31e40e644ab888e) (w 0x18764b086f30ce2 0x186c379466785d6 0x20f451081448c37 0x23ca0a2c2eb0cce)) (q (w 0x125449e886f182a 0xbac4b08cd30dde 0x15b4135862a8d03 0x51419e868109e2) (w 0xd9c255801105d6 0x17940128077088e 0x181c4bc41458a92 0x161c269864904d7))) (q (q (w 0x176427886550b62 0x56c0d844ab84c2 0x1ee44378873007a 0xbd4179882d10ca) (w 0x2d6a013c02705e2 0x186406f8027075a 0x2ad432a4027804e 0x9c0d8c5d909e2)) (q (w 0x2dbc312831f06ce 0x18143038692804f 0x9c1f4825b0baa 0xcf40d88680804f) (w 0x6c6312831f06ce 0x28c416803d0675 0x55c1b489610dde 0xbac5b781b107d2))))) (q (q (q (q (w 0x18940a280270022 0x1794012807701be 0x1b144e140278a92 0x9c2043c087028b) (w 0xa9c12d81b18d8a 0x258423b830e85e7 0x19c44a986f30c2e 0x73c01880f10d3a)) (q (w 0x25426a85230b66 0xbcc32a802d197a 0x56c4a3807d054e 0xc7c04380df0c4a) (w 0x21bc0dc807c85e7 0x334c3778495127a 0x1b7417580df12c2 0x9c1798011010e))) (q (q (w 0x9e01280770a92 0x31ea0dcc1dd0b11 0x21dc14a828b0d36 0x56c1b185071a62) (w 0xbce47b8495007a 0xd6c206887f0ba9 0x134c135882e85eb 0x12ac130888905ea)) (q (w 0x30c69f426b863e 0x62c135887705e2 0x56c179890509ee 0x23b447b8367007a) (w 0x9423e86250032 0x19ca135c077004e 0x2374165882708e2 0x163a179c15b0fc2)))) (q (q (q (w 0xbd63028607105e 0xfa42ec85d50caa 0x98417988ed088e 0x1752179c625063e) (w 0x102c484825b05ea 0x23b41f4815706c2 0xbcc43b801905e2 0xbce42280df0c4a)) (q (w 0x102c5928beb1211 0x55c0ee83610dde 0x64476844707d2 0x44175866710ee) (w 0x1894422826b05e6 0x9c012807701be 0x6404388ec84d7 0x1f40c5827e85d7))) (q (q (w 0x21dc17880c30116 0x22e06f88f705d6 0x22c00c86dd11d9 0x1dc012802704d6) (w 0xdf462a860e804b 0x7c2013c34b0a7a 0x14bc38c408b8306 0xc2c43641f18a86)) (q (w 0xbae565802484d7 0x2072178c72b1651 0xb6c42942f385ba 0x64475408b8116) (w 0x87454587f685eb 0x203c6988822861f 0x2b2450f433b903e 0x209401e80c3029a)))))) (q (q (q (q (q (w 0xcf642188f510ea 0xdf6478830f10a9 0x8ac47a85131049 0x207c08f84b8875b) (w 0x2c3406183d90cfa 0x5c128833d16d2 0x18bc0788c7b0382 0x26443388a910e8e)) (q (w 0x8a437786f30dee 0x56c1d68a8d0656 0x5e16e803d0be2 0x56c09d411f9ab2) (w 0x20f442184951716 0xb6c1be411f823e 0x4ec289836c8277 0xf42f8815b11c6))) (q (q (w 0x2b0c3d4413b85ba 0x94641e815b1716 0xb34008811f0276 0x47e175802500ee) (w 0x1aa200bc50f002d 0x5c09dc8f50a26 0xf3408e84b8802f 0x30c2da82bd103e)) (q (w 0x2da4078856d049e 0x264433887470c56 0x1bbc37986f70dc6 0x56c2f88327193a) (w 0x154449b82dd007a 0x2f6a00bc0170c9e 0x28dc20b86490bf6 0xcf63278817187e)))) (q (q (q (w 0xb34008801704a1 0xbac0128077023e 0x12445168ce0802f 0xd2c26386b30932) (w 0x1bd45468a2902f2 0x2dac0ad83d5167e 0x8ac47387cd115a 0x356417a803d0032)) (q (w 0x31ec1b08156823f 0xcac37986710816 0x56c06f86250456 0x86c0f14251807a) (w 0x2f3464e86f30172 0xfa401e8251104a 0x47c223894102b6 0x5c17580251ab2))) (q (q (w 0x56c045411f80ee 0xf400c88e70a1a 0x205a045c02500ee 0x47c00b808b088e) (w 0x81c1bc408b804a 0x25d4543836108c2 0x1bdc24687090e8e 0xf543a783950de6)) (q (w 0x202c0ad88431aba 0x111c40b84471282 0xbac00b80191076 0x22e0458077004a) (w 0xd842b9888911d1 0xf54205815b02f2 0x64475822b0a1e 0x1dc04582eb0c4a))))) (q (q (q (q (w 0x47e045802500ba 0x2a44359843510e9 0x1bbc37986f50146 0x7140ab836912c2) (w 0x189416680110be2 0x205c03b82eb01be 0x22c012811f088e 0x6e4416408b802e)) (q (w 0xb340e2880b0022 0xfa417580771282 0x22c00c883b088e 0x16b200bc017004a) (w 0x1acc5948c5d02da 0x1e043d387a50e8e 0x22e28483d50ae6 0x28e4a382a70279))) (q (q (w 0xbcc2f8814b0e9d 0x5bc2b88cfe823f 0x289431583790176 0x1c24248831d143e) (w 0xe5449e86e31322 0x17c43a786ef0de6 0x2ee127850907aa 0x23a4051811f10d9)) (q (w 0x22b4475815b0116 0x17c400c88e70f9a 0xc7c54182cd0022 0x5c175802500ee) (w 0x89465340199166 0x34b46ad85090a6a 0xd9c16d89810117 0x22e16d808a8147)))) (q (q (q (w 0x18ac48886fb1589 0x12444c8874706ca 0xe5437786f70176 0x233445887d110de) (w 0x56c2f885130e9e 0x20461240bb87aa 0x23c2040c15b035e 0x137404085130176)) (q (w 0xb3400880a30116 0x9400b82eb00ee 0x22e06b89c28103 0x204166813b0021) (w 0x5c1538b33004a 0x1d3c5704081804a 0xd7c18e893d0dde 0xb74008808716ce))) (q (q (w 0x193c0c585cd059a 0xd9c040894700fa 0xbac03b80df0c4a 0x273c01280170032) (w 0x5e00c8017054e 0xc3a00cc3d50729 0x288c15e4025807a 0x1de2f8810b0932)) (q (w 0x210a040c48d02c9 0x2e0c4c640a3844a 0x9645c280650412 0x2743744065852a) (w 0x6640cb8aa48177 0x1dd208fc27904f6 0xb2c3f4413b8006 0x52e2348c0e827b)))))))) (q (q (q (q (q (q (q (w 0x59612a81d31449 0x23720b6c33f0999 0x21720b7cb4d0bca 0xb020dcc21d059e) (w 0xea433041e38bd2 0x185c5718bf90bce 0x254c0f1892d0c22 0x245c3a08234840f)) (q (w 0x115c2e187588437 0x3c1d7804c846b 0x1ac4078812300e6 0x185c55487250cda) (w 0x8c23d809d12e2 0xeac0264251846a 0x48c2048073001e 0x19b4358871f01e2))) (q (q (w 0x274128879b0f2a 0x3e11a802308f6 0x24b44a98aa912e1 0x274007832d0de2) (w 0x136202800f88f6 0xcb2039c09d122d 0x1cc378804d03ee 0x265c41e404d880a)) (q (w 0x9464cb883280e7 0x9440ea89970f65 0x8942568c0d1816 0xd520eac21d0446) (w 0x265c4124251813e 0x8fc16588290583 0x150c30b423f8566 0x8fa0eac1e303aa)))) (q (q (q (w 0x87411282cf802e 0xdc45f242eb809a 0x2b8c0f88665007a 0x2bcc25c884f17f2) (w 0xb3c5e1803308de 0x1bcc5488671125a 0x254c0f186f70e8e 0x134175832d0de2)) (q (w 0xcc29c8af28067 0x1c8a019c04d05d6 0x79c33586a70402 0x1ac40908123025e) (w 0x7dc23d809d0f36 0xcb411181f703aa 0x8d437881350046 0xacc00b89170436))) (q (q (w 0xcc23d809d009a 0x1361bb8bbc8067 0x1762019c15b0065 0x86a097c5d50862) (w 0x56c1658819013a 0x38a019c0330782 0x21d41128849001e 0x1be4325800f865a)) (q (w 0x1844246879b0c82 0x21a40ad846f1356 0xb8c17382e50bd6 0x190421c89d281c7) (w 0xddc0064135931a 0x263406a82951086 0x964492804c83ab 0x1e44308404d852a))))) (q (q (q (q (w 0x754100c15b08de 0x442f581350c96 0xa54658804c83ab 0x134602883c809b) (w 0xace68f875e8437 0xc7c0ea821b05c1 0x75600885eb0c16 0x2da167c2351049)) (q (w 0x37c06a89c305b2 0x207a06ac98d07ee 0x17ac11a89c31466 0x17ac0ea80d50436) (w 0x3564c680b90022 0x216c23789571845 0x86e62f81d58bd6 0x86c16c8c5f059d))) (q (q (w 0x2e406a89370c96 0x4417180e3131a 0x31e45d240d58066 0x3414343873d093e) (w 0x11bc47087e5084e 0x38c60288f881c7 0x1e543cc871f0e8e 0x56c23786111356)) (q (w 0x21e400885eb01c7 0xba417280d5002e 0x356019801105ce 0x21a41738997001d) (w 0x18443cd86f902b6 0x3542f182e508de 0x212432580cc801f 0x20b462f8c2310ea)))) (q (q (q (w 0x12e410783cd001e 0x1e6437c8747065a 0x56c23786110f36 0x17fc30085e316fe) (w 0xcc00882e501aa 0x245c34e8a76801f 0xa1c05c8271012a 0x1744171800f0522)) (q (w 0x168c42140cd81aa 0x75416c82ce8437 0xa5405c821b0b46 0xcc00882e3131a) (w 0x178c10080cd001e 0x29743ab400f81aa 0x3362808a050306 0x75643a89971059))) (q (q (w 0xb9443c801701c5 0x3c44882e705d2 0x5c01980d50bc6 0x89429c89b4801f) (w 0xa1c05c8235080a 0x223a019c261053a 0x221a06ac5f70c06 0x4ba071c8f7059a)) (q (w 0x44325864104b6 0xb8c00780d501c6 0x2424166888c81c7 0x482071c00f01c6) (w 0x2cc4422412f88e2 0x11544bf81168403 0x29dc03a84b3010a 0x11c402286710e8e)))))) (q (q (q (q (q (w 0x209c37986f7013a 0x7b416583c5044a 0x21dc17682ef02b6 0xb3400787e111ba) (w 0x34ac075404581c6 0x209c379809d0ce2 0x56c0f682cb078a 0x114166800f05c6)) (q (w 0x2632022c01101c6 0x24da03ac2951aee 0x1d410040e38c96 0x3c17180e31212) (w 0xb9400788f710ee 0x2f9449a4075808a 0x1a7435086af1532 0x212404e8a8f043a))) (q (q (w 0x1b416e82db101e 0x128c01e850700d6 0x190461388730b1a 0x8ec0ad81d51132) (w 0x21a443287b90c96 0x5c33488750f76 0x7b6323813480db 0x1b600b866900da)) (q (w 0x1d2c37c83c51ae5 0x1904613848d0966 0x5c334815b0c8e 0x142c0c181bc8403) (w 0x5c33481ec8437 0x1a42036c06d0402 0xb9c03641ed8012 0x1d402282e305ca)))) (q (q (q (w 0x1b4672886e80db 0x11602282e500ea 0x18fc2c58d311209 0xb8c4cb864b108a) (w 0x1b600782e501aa 0x1d600782e51325 0xf140338911119d 0x1bcc3a181230812)) (q (w 0x1a7433886af125a 0x209c04e879308e2 0x24240ad80750403 0x21dc17680c300da) (w 0x1b600788dd0fc2 0x21743c98a570789 0x3c16582c9104e 0x1bc0e981e880eb))) (q (q (w 0x19ac53b86e7174e 0xdc36786710e8e 0x29f437886f30dee 0x21745dc8845078a) (w 0xc7c08c82d9009a 0x56c46088dd0fc2 0x223c17482e7126e 0x2e4071890900ea)) (q (w 0x3c1718017131a 0x1d444782e70402 0x1f84071890902b6 0xb8c4c680b911ba) (w 0x31e453b4037801e 0x21741e286f30ce2 0x263405c800f05b2 0x19c467404d85c6))))) (q (q (q (q (w 0x1bcc0918409078a 0x1a7433886af125a 0x209c04e879308e2 0x38c484815b009a) (w 0x3545ef82e7073e 0x2e401b86010bfe 0x114171806d131a 0xde00788dd0fc2)) (q (w 0xdaa026c00719e9 0x1b6407806785ca 0x1b40a6809d16e5 0x1b632082dd091a) (w 0x123416e80bb101d 0xb8c06186470c82 0x1be00b866907be 0x1b203ac39d03d9))) (q (q (w 0x5c33483df05c6 0xdc672864700de 0xb9443b4037808a 0x1b63c4849e808b) (w 0x16b425b856d0e25 0x2ca401c806c80df 0x24e04982c280db 0x211a05dc2cd1219)) (q (w 0x2a0448640d5854e 0x7a601b8017001e 0x5c00780370175 0x2e433887928177) (w 0x21e41e2898d0de6 0x224416d82e510be 0xb8c3278bff0176 0x5c0078037121a)))) (q (q (q (w 0x24dc43c40bb83d2 0x2434166889105ca 0x2ec00b800f006e 0xc1405f849e801f) (w 0x81c3a3827b0e72 0x1bbc37886f7127a 0x257c19385c50bd2 0x3c00b815b08de)) (q (w 0xc9c2e28aaa806f 0x2ee007815b12be 0x183a05fc7110f35 0x17ac4af41e992ba) (w 0x7b600782cb0022 0x7b44078819006d 0x7b440780bb0403 0x8d64d88a86840f))) (q (q (w 0xca11dc3110509 0x257c2f580110622 0x2094103815b08de 0x3c0f6880b132e) (w 0x294c64b8b568067 0xef41e08394840f 0x2b3201bc00f006e 0x192c2ec858b19d2)) (q (w 0xecc16c824884f7 0x317c6ba42cf8412 0x11342ec42eb90ea 0xc161fb80df05eb) (w 0xbaa187c64b084e 0x804019830f0176 0xbac05d880e85d7 0x1940d542018402))))))) (q (q (q (q (q (q (w 0x180c188813480cb 0x26d429c8404826b 0x20942f5822b0022 0x56c071846f12be) (w 0x3c019820103da 0x1b45d380f08067 0x127c0cb81990e6a 0x1f8448282f904f2)) (q (w 0x93c3a988c111ba 0xd920f6cb2910ee 0x41bc8525193e 0x23fc284834d116e) (w 0x118c0f684dd1166 0x1d4c37383d5150e 0x19c438486b30e8e 0x1bdc49e892d13c6))) (q (q (w 0x1bbc37886f30dea 0x223c484824f064e 0xfdc42282cb132e 0x23743f0800f002e) (w 0x209c0ad88771182 0x6e459740018066 0x21dc48281950a0e 0x11320dcc03d104e)) (q (w 0x37c0dc85d904f6 0x40ad800f07ee 0x5c0198a110c96 0x24144e88bec8373) (w 0xb3c5ef41ed90ee 0x190c2ff805b09e6 0x1134469843704f6 0x7b42ec858b159a)))) (q (q (q (w 0x56c1fb831f01be 0x6e4447864b035e 0x2cec0008033104e 0x6019800f0002) (w 0x1f44e1819f0d1d 0xcc00080df108a 0x56c30d83228373 0xb6442e81b9043a)) (q (w 0x3c01988270002 0xe401a811e8003 0xd605d80368067 0xde12c829104e1) (w 0x2f5c457854711f9 0x47e16e80008177 0x2ab4411827b103d 0x2efc408821d13a2))) (q (q (w 0x19a44cb880b059a 0x20940ad80170002 0x2cc440541b9901e 0x191c49b81b9128e) (w 0xc9a000c001023e 0x2e436b40498092 0x3c1ee85cb088a 0x6e64b98792823f)) (q (w 0x1bc20f6c471150d 0x11ec1938049196e 0x2052100c8450093 0xa2418b81ab000e) (w 0xb3e14a8259131a 0x11145bc80b90371 0x47e25083ef023e 0x25141078ae91235))))) (q (q (q (q (w 0x65434d8b2f127a 0x20bc534803d0a0e 0x3c01a811f108a 0x192c000809d029a) (w 0x47c0248876823f 0x404e814d001e 0x241208fc99706d2 0x21120dcc873006a)) (q (w 0x47c02482eb9936 0x2740a6800f0372 0x2cba08fc9970002 0xf42838195043a) (w 0xc8a0dcc83f10ae 0x1c8437c893112ee 0xeec1a6882b0e4a 0x3c25d8b1b14ea))) (q (q (w 0x21c2187c09d029a 0x534007830f0372 0x210458d88fa8373 0x47c02e82db0372) (w 0xc1202ec9970002 0x17602e811f8c96 0x2ffc0dcc4711931 0x5c19380490dee)) (q (w 0x404e814d001e 0xc3e4d98326860b 0x17418bc305128d 0x12459d82008657) (w 0x806007814d013a 0x8342468471061d 0x3c1fb83050402 0xcac02e8001029a)))) (q (q (q (w 0x337452b832680bb 0x8360a6887711ee 0xecc104805b0491 0xbac5ef864312ca) (w 0x180c2ff843712be 0x9ec56685e30bee 0x2b642c5899711a6 0x3c18f864b0bb2)) (q (w 0xc5c02dc05d0002 0x157c10e885a80bb 0x19c447e86f30646 0x3c4218a691636) (w 0x3c11a809d029a 0x8061008471029a 0x16e000805b00ba 0x251c100405d823e))) (q (q (w 0x174024820d0c8e 0x404e814d001e 0x192c49b805b80b6 0x47e29889b480bb) (w 0x5c49b823517fd 0x174024847100b6 0x3c000814d013a 0x1264aa86168003)) (q (w 0x2f940e081931921 0x19c45478a8080b7 0x217c10e83230de6 0x243454182db108e) (w 0x21e4007815b006a 0x224201ac0170002 0x245c2f5809d047e 0xc9c48686f112be)))))) (q (q (q (q (q (w 0x3c0d7829d1666 0x40ad80350b2e 0x186c193405d802e 0x211c0ad8035001e) (w 0xd600b800100ba 0x418f860b0321 0xc9c0dc86f680bb 0x2434540815b001e)) (q (w 0x401a890b00ba 0x2cc4423400f802e 0x5c01a890b001e 0x17040e440018002) (w 0x3e4f189530c1a 0xd61f784a1087d 0x176014802d0395 0x11b423183ff02d9))) (q (q (w 0x12342b68cee82db 0x6461718d450c7e 0x35d20dcc68904f1 0x93c0dc41c985ca) (w 0x37c41d82cb0022 0x32c45c082708373 0x72e05a82a7139e 0x19242ff8cbb0ba9)) (q (w 0xfa427c84210902 0x72c3da883d088e 0x265c41f41cb816a 0x72c307853f15ba) (w 0x4412785eb0ea6 0x24f44a981b90596 0x56c19386ef0de2 0x6220dcc0010392)))) (q (q (q (w 0x8940658aad08c2 0x2d44cb80111212 0x6e447688450596 0x32e00081c902b6) (w 0x1a7c3a981cb10ad 0x93c2f5893d12a6 0x4442d86ef0de2 0x20ac1658997064e)) (q (w 0x724065885310ba 0x9c2065c15b0002 0x20b405a82a71852 0x32e065800110da) (w 0x32a0dcc5f7090d 0x140c2d740cb85ba 0x67c5e541c987aa 0x96452f89c30496))) (q (q (w 0x418f829d0b46 0x8260e489048403 0x32a11acca5116d 0x91c41d42018402) (w 0x32e06582010002 0x1a3413e85c909dd 0x806398872d0dc2 0x5fc1b98aa501dd)) (q (w 0x2df400e81710992 0x26d4109822309fe 0x1d443cd866d029a 0x14fc23b86170f2a) (w 0x32c160417f8976 0x180c12d85d4847f 0x23ac49089bb05c2 0x32c000831f132e))))) (q (q (q (q (w 0x179c25e851a8493 0x4e404d80970b06 0xf3c2478cdd02fe 0x1db461a8c5711ea) (w 0x32ac343866b088e 0x1d1c11182131242 0x1e644da86f90cda 0x23f430b878f0f36)) (q (w 0x23ac3ee88bd11b2 0x4124899715ba 0x75423b815b0c4a 0x265c42d4139847e) (w 0x265c48441398272 0x13c441141398272 0x16ac281856d1abe 0xa9c35983d50b5e))) (q (q (w 0x14e411283c50dea 0x440e8827101a 0x14e402483c482ff 0x14c426a88568093) (w 0x11dc0248ced0a46 0x254126827083ab 0x23dc0618cdd04fa 0xa9c03e89cf0316)) (q (w 0x4476887701be 0x1bcc33886ef127a 0xee42b3423f878a 0x75411f885c8493) (w 0x4e6065813902fe 0xdaa0eac27716a1 0x191c4a3423f955a 0x9de2238a028497)))) (q (q (q (w 0x6e62a883a30371 0x176209cc24b0271 0x12346a2424b888e 0x1c9c08a842f0583) (w 0xb0462b41158186 0x454377873f179a 0xd9c566884106c6 0x210c325824b107a)) (q (w 0xb0641680011076 0xb0429c89e912a1 0x32c09c880b1056 0xf545738d1a8583) (w 0x413b883a85d7 0xf3408e84b084ef 0x15b439885bd026e 0x83c24b8cef085e))) (q (q (w 0x6640cb83230f1a 0xeec25d84530322 0xe450181b9107e 0x3ac077809b012e) (w 0x45434d86ef0e7e 0xd9c566884106c6 0x534000883b1086 0x20f406186470bee)) (q (w 0x89411f4115905a 0x211413b883d022a 0x202c415814d0582 0x4560658139105a) (w 0x9aa09bc8df04e1 0x20ec13981398002 0x1220c8c001022a 0x192c475819788ee))))))))) (q (q (q (q (q (q (q (q (w 0x207442988ed0322 0x4e20c8c0cb0002 0x20ec13981910c8e 0x82209cc001022a) (w 0x1acc0cb88ff0a6a 0x64611283c50dea 0x215c0ccc53119d9 0x24dc08a420990ba)) (q (w 0x270c2078cde847f 0x96409b426b84b2 0x10f431a863b06ee 0xda422383e91942) (w 0x22a09bc43b053a 0x191c0c8408b8c96 0x21c045817f0412 0x4dc497843b0c8e))) (q (q (w 0x37c0658139047e 0x210a045c115053a 0x202c4158845032e 0x8fc323864b0116) (w 0x25545e6408b8196 0x45617280cb9582 0xc5209bc2e51881 0x11cc036873503b2)) (q (w 0x2e8c25c84b5093e 0x1d1c15e82bb01e2 0x1bcc37b86e30ce2 0xf5400c83270dde) (w 0x1f34464842702b6 0xb942f58001115a 0x24f41fd4019849e 0x64472875300db)))) (q (q (q (w 0x6600082e5049e 0x239a078c6130659 0x1bcc07841398a62 0x1a7433886af12a6) (w 0xba44c680b901d6 0x11dc065814d05c6 0x6443682d9103a 0x265c16488eb0022)) (q (w 0x22b43e688c90c4a 0x23b441d808b0002 0x11dc09240198002 0x5343a786f707aa) (w 0x4416c82e5103a 0x44cb82c911d6 0x21b4476883b0116 0x24fc3a740cb8002))) (q (q (w 0x270c06540f18ea6 0x22a00cc019012a 0x66443840cb8592 0x33b2092c80f10ea) (w 0x21d4092817f9252 0x11dc5434125901e 0x1d4c40f88f50323 0x1bbc37b893d0e8e)) (q (w 0x494172824f064e 0x1b744cb82d902b6 0x6404580cb0022 0x209c4e7820c83b3) (w 0x21dc15382d9026e 0x4de00c808b03b2 0x207c47a811d150d 0x1b8c3a38753057a))))) (q (q (q (q (w 0xc9c37786f7127a 0x56c2f5812505ca 0xa9c04a8271049a 0x23dc17280f0823b) (w 0x93408e8877104e 0xa9c4cb82d904e2 0x32c00886dd012a 0x47600c808b026e)) (q (w 0x1cca092c29d139d 0x35c3bb873b0332 0x270c16c8087015a 0xa742d18125125e) (w 0x6404580df023a 0x1084454841e81af 0x1bcc384837e823b 0x4de32585d8824b))) (q (q (w 0x9e429b852703f5 0x76608784770c2e 0x254c40582bb057a 0x1bc40e5893d0dc6) (w 0x210c0ad83270dde 0x20dc04581e1026e 0x109c42285eb1066 0xb941278019088e)) (q (w 0x32c00880d7105a 0x7ee325824a8397 0x210c34f857b0f35 0xb940e5883f03f6) (w 0x32c00885eb105a 0x2dbc00c80d7108a 0x3c200cc019088e 0xb9400c883d049e)))) (q (q (q (w 0x35c0658011105a 0x3c606b808b03e6 0xb9c03c8a870465 0x1d1c4b08c210972) (w 0x1e6c3cc84970df2 0x56c23b8ac11356 0x22c0f084cf1016 0x442f587b3106e)) (q (w 0x6441e88450196 0x22c16d801981ae 0xbb4109832480f3 0x32e1778be68117) (w 0x15e1e180570b01 0x2ef406bc2951981 0x87405141cb84b2 0x7ce1728c148147))) (q (q (w 0x227c42681831061 0x8360158d608413 0x291a06ec0dd0209 0x14fc49342138a7e) (w 0x227c452884d10f6 0x5c328884c8467 0x9de2868b88847f 0x7aa10dc2210435)) (q (w 0x24d40e8c1d10422 0x1e6c35886d31682 0x11dc29f85eb0c2a 0x111c5f84279829e) (w 0xb062238366853b 0x2272177ca691025 0x7f4315430599ba 0x332a17ec2fd0576)))))) (q (q (q (q (q (w 0x34c444e430f8896 0xc5e22584470fe6 0x5c47780011011 0x77438287ce8647) (w 0x262c1b0801105f6 0x218c1f48157088e 0x2ada193c7f3114e 0x1945c2432b8552)) (q (w 0xcb2032c29504b2 0x15bc2cd435582aa 0xaf4098862c86bf 0x1254217436585fe) (w 0xbae0ad82ea86db 0xd1c1a684d9113d 0xdc604e847b0812 0x214074836f0859))) (q (q (w 0x1ab439a8117093e 0x170c2f38719062a 0x78c3088131074e 0x4bc0918c3b0c72) (w 0x1c9438f86b10f2a 0x1d0425c896906e2 0x224c38187290d3a 0x53c23d809d112e)) (q (w 0x179c295860c810b 0x45e29c861681d3 0x21ec097c2cb1025 0x185c2f584770263) (w 0xaa44a641e38c1e 0xdc62d188a286df 0xdc21bec32b0189 0x1c7c3ca81e30a62)))) (q (q (q (w 0x112444e83df0802 0xdf4452846f19fa 0x227c1a682a9018a 0x8b410c89c483c7) (w 0x78e67c81e28433 0x78e0f189af1135 0x21ec1b8c2c90411 0x97c12e8aec86fb)) (q (w 0xfac20f845d12f2 0x165c69c84d90c92 0xe5630586250caa 0xf542878bd3173d) (w 0x1924291854d007a 0xfac26c84d5068e 0x1b7a1cfc1e30fe6 0x53c409811d1972))) (q (q (w 0xe043848743150e 0xd1c01e83d50a1e 0xe7c20f842108c2 0x229c5a181e30fe6) (w 0x47648f8831072a 0x2d941cf855d083d 0x20c42ec811d114a 0x15ac5a1411d923e)) (q (w 0xe5639f8c568703 0x177a1cfc60507ad 0x226a0a2c295028a 0x8cc308814508de) (w 0xe8e451864f16ca 0x22cc44f8c7914e1 0x11bc1d187950e3e 0x2d0c5b285e507ee))))) (q (q (q (q (w 0xe8c123889a8747 0xe8e451864f05c2 0xfa4567848d1671 0x227449e8991088e) (w 0x21344fb8d1d0f1e 0x218a1d3c86305f6 0x2d741bf43a998b6 0xcc26f84e303ae)) (q (w 0xaec17e862b159e 0x26440ce8709063a 0x1e3c3ca893d0dc6 0x1b7444d846f15ca) (w 0x1f0444b88931062 0xbec1278b650bca 0x1fcc1d4889d10c6 0xe22019cb4303c6))) (q (q (w 0x11540eb865b04a2 0x5943158acf109e 0xbdc52982bd0576 0x1b8c4c8871f05f2) (w 0x2b943c78795127a 0xbec12785e508de 0x111c08e889e82cb 0x59444d80b5074e)) (q (w 0x218c1d4889d0066 0x78c08c87f30746 0x2d943e0889305c2 0x193c43d884d1686) (w 0x1a6c17740339146 0x4746c28095016a 0xe9c22383e9113e 0x227443182fb049e)))) (q (q (q (w 0x3143f9887b0752 0x224c0428164833b 0x25e432441658f82 0xa3623b828c84a3) (w 0x4ba177c0b51026 0xcc5b2889b010a 0xc1217bc1e30fe6 0x9bc3cd89cf0cda)) (q (w 0x9c2177c09505de 0x204c177811d0bae 0x96c5b282f70596 0xbbe0f187f30066) (w 0x9c0778083067d 0x29a413b84670a5a 0xd84418850d007a 0x262444e81570dba))) (q (q (w 0x21423b814f1136 0x1fcc2f287c1112e 0x1e6c336827303c6 0x1e643a387950ea2) (w 0xbbc44f812f13ee 0xcc4268b4316ca 0x2272177c8a30c96 0x1d1c4c482f9838a)) (q (w 0x51444f89f70f32 0xb2c4098477029e 0x21345a18b6505ee 0xce0f187f30066) (w 0xce01982ef10c5 0x125417c414585b2 0x53c23b85e51356 0x51440980851136))))))) (q (q (q (q (q (q (w 0x78c3f98b651686 0x111c08e8cc2828b 0x7743c7411d87d2 0x47405a88131582) (w 0xbec44e844707d2 0x2d94164887b0752 0x51443180331686 0x204a08ec1e30fe6)) (q (w 0x226c16c8085810a 0x78c3f98033023a 0x219c36a403396ca 0x5160198936823b) (w 0x17620eecacd1141 0x141c31842ef8066 0x17ac5bc813085ef 0x27c58841318b86))) (q (q (w 0x11bc0988610813f 0x24b43f9889b114a 0xd1c50a413192a6 0x11c404e8b1b0812) (w 0x226c49681310e6e 0x218c0f187f3062e 0x4c61778033126e 0x7dc4098c771861)) (q (w 0x1b0c5298a8f05ee 0x225c44986d90d3a 0x78c3f9889b032a 0x218c18b813110c6) (w 0x4c61778033126e 0xbe64968b79025d 0xbe434e8a8f025d 0x4c42e5824f10f6)))) (q (q (q (w 0x1fcc43183171136 0xbbc01981e3126e 0x125456688a68263 0x30c56f8afd06c2) (w 0x14340e042f990c6 0xecc10788b3113e 0x180456c82df0316 0x228c2c580330bfe)) (q (w 0xf431e81311142 0xd841f0889d086e 0xcc451858b159a 0x218c36183f705de) (w 0x4c44508729028a 0x62c18e887a860b 0x10cc2ea84f304b6 0xc741be81be862f))) (q (q (w 0x13d444f818b0a1a 0xfdc0d783171166 0x2614315431790c6 0x15b439b88a50bca) (w 0x4c445082ef062e 0x13a18bc81310c6 0xb2c43d831d05f6 0x2a3c40983170bc6)) (q (w 0x229c17c889d007a 0x1e840a28863060a 0x1b64394869d0d86 0x13e09888a11146) (w 0x1cdc452846f0c21 0x2bdc2f741458bc6 0xfdc4518acd06c2 0x87c023807a85f3))))) (q (q (q (q (w 0x24f44b28b13109a 0x27c34d86a1113e 0x11c4547814f1636 0x225c449887b028a) (w 0x11e453803d1146 0xb2c45286391025 0xbe445380470bfa 0x254c49681311142)) (q (w 0x11e431803d009e 0xe845a7809902d9 0xdc428689e700f7 0x1f0444b88b3113e) (w 0xfdc4f1892d035e 0x229c0b288a48133 0x26413d86bb10f6 0x11343f988630066))) (q (q (w 0x259442683f703c6 0x2a3c0a240999146 0x264023870f0cda 0x13c4a981311142) (w 0x78c3f98033126e 0x24b403d404785de 0x1ee28689e713c6 0x204c03d82d90411)) (q (w 0x225c023889f1636 0x1fcc02781af0f82 0x10dc1b3404783c6 0x176420685d4809f) (w 0x2660dc85d880f7 0x22741b38d3103b9 0x6fa04fc8631062 0x51628386d5158e)))) (q (q (q (w 0x22920b2c58b0911 0xcf42d088a7033a 0x20c42238367013e 0x22cc4b281e30fe6) (w 0x228c17781311142 0x176c14a89471062 0x251c02388308263 0xf9c00e818c808f)) (q (w 0x10ac0df83030b8e 0x24f43938a990c42 0x3bc10f869b0d42 0x143401e814f199e) (w 0x213409784950186 0x21ec44f88971126 0xdc4418886318b6 0x229c62d887b0592))) (q (q (w 0x226c125889d013e 0x1fcc4318131008e 0x176c4a381e3052a 0xd1c5cf401d9146) (w 0xcc00e404789b2 0x15842a682de803b 0xa7c06984fc8067 0x34e0e28862813f)) (q (w 0x165c2ec83270ca9 0x34c1398447003a 0x17c460940d383c6 0x34a40ab889c8263) (w 0x229c00e88a106d2 0x34c1b3415783c6 0x742cb88310cde 0x280c48f8b6f02ae)))))) (q (q (q (q (q (w 0xec11681c081a7 0x7bc1d584d082af 0xabc2ed416d8a82 0x1b543a68b7c833b) (w 0xc7c518819c8373 0x6fe15785de833b 0x6760ce81dd8896 0x1e12081c0b30205)) (q (w 0xd8c10341ef9396 0x8b616a88ec840f 0x2c52177c2af1481 0xaf4512810b021a) (w 0x11dc08b410b8be2 0x5ec0c0892a85f3 0x14c428484c8860b 0x278c0c18212862f))) (q (q (w 0x1e4401421392a6 0x5c03c8906864f 0x23a40008802867b 0xc3219fc0b5015e) (w 0xa6c131819f12c6 0xca41718a6e833f 0x347c37c88f306e3 0x55456085eb0f36)) (q (w 0xb0c22f85d486fb 0x27c11d812b009a 0x23a41be888b0c06 0x25428c80b30e92) (w 0x964138833f1046 0x241c3238905052a 0x19c4534404d802e 0x200c04fc9870de6)))) (q (q (q (w 0x6bc3258903009a 0x208c04a8017120e 0xa5412c8271067e 0x240c115804c8257) (w 0xa5442085a3126e 0x44018017120e 0x3dc4f88748809b 0x13401b85df0a32)) (q (w 0x1360008803052a 0x1e542e08751062d 0x1424298861719d6 0x168c48182c3869a) (w 0x22821bec8fb08de 0x4ac49b404d809a 0x38c481412b8456 0x210400b89070256))) (q (q (w 0x22845d6890281c7 0x26b4401412b9a6a 0xb4441188590256 0xa5407188a105a6) (w 0xcf445040e3920a 0x23ec0cc89031482 0x6bc6838803010e 0x208c14a890501c6)) (q (w 0x9ac66540e3848e 0xb544508017120e 0x16ea071c29501c6 0x21045d689030a9e) (w 0xbfe17f80768257 0x241a095c5eb0255 0x1124479856b0602 0x240c5b78c651006))))) (q (q (q (q (w 0x241442c812b1482 0xb54168888b1046 0x23a402682c505a6 0x33da026c29501c6) (w 0xa3c63340e38522 0x9e60c182788257 0x23ca180c4710d8d 0x46c2f9433d94d6)) (q (w 0x273c47484b902a6 0x1c7c23b88d50fb2 0xbe43cc87470f2a 0x75c08783d31206) (w 0x289417e82bd0c56 0x1e3c371899100ee 0x22e43ec82fb05f2 0x21cc12782d31046))) (q (q (w 0xb1444585eb009a 0xb544828a411206 0x1de47982d110b2 0x27244018c6511d1) (w 0x1dc483864d067a 0x208c162888b11e6 0x240c16a890505a6 0x281c3c240779482)) (q (w 0x13443982fb05f2 0xb4c41182c51116 0xb4442c82d5120a 0x1de03b8a411206) (w 0xa8c03b8c59120d 0x46e29c8b0a80ef 0x75e2f484650c19 0x200c15488b306f9)))) (q (q (q (w 0x228400b89070002 0x241219ec8e900ee 0x200c154833d156e 0x241c19ec8e90002) (w 0xdf603b88a1002e 0x200c2a7822b194d 0xb944a389af1082 0x222c1be804d10e6)) (q (w 0x332a1c4c0771142 0x8dc20b85d504d2 0x27f431186090f92 0x156448183890a46) (w 0x17dc323837d0132 0x1dc4508017120e 0x9a635988b6846f 0x21645bd82350651))) (q (q (w 0x554026887305ca 0x228411b88fb1116 0x240c4a0882300ee 0x2ab447981fb088e) (w 0x222c026887302b6 0x3434193821d1006 0x5c483837d0c8e 0xb6c42c80771142)) (q (w 0x118419f84f8846f 0x240c0cb80491046 0x56c55688f303f6 0x8dc482837d043a) (w 0x5c48383271116 0x21cc03b88a11006 0x7644114197809a 0x23cc0fd890305b2)))))))) (q (q (q (q (q (w 0x254c3df82bb057a 0x1bbc378893d0dc6 0x93c46a88b912c2 0x24142f5837d05ca) (w 0x241c193888b046e 0x1dc4508803002e 0x65c42c804d10e6 0x338a0cbc37d135e)) (q (w 0x5c483860304b6 0x7660cb80771142 0x3c4061821d0af1 0x554479804d10e6) (w 0x5c48382c910b2 0x208c03b88a103b2 0x26bc40181970596 0x241c19e8197059a))) (q (q (w 0x13603b88a1002e 0x31203bc22b1841 0x642078c6510c8e 0x11bc4fa419182aa) (w 0x76607885dc832f 0x210c47a8d3110e9 0xb243804237900a 0x1eec61480d6864f)) (q (w 0xcf66528c2081af 0x1f8a19fc50f05d6 0xf457a437d85aa 0xc29c83268713) (w 0xb4c39d4327800a 0x44601681108743 0x43e9824b13b1 0x164154813b1a62)))) (q (q (q (w 0x1ed4325806300c2 0x35c4cb8acd009a 0x140018765005e 0x2c6c1d043a38b46) (w 0xea60028003074f 0x1f5a1d5c59f0745 0x2e346788205840a 0x83422487d306c6)) (q (w 0xc2cb800515da 0x1f0c08887b509ba 0xe821d6c7e7002e 0x141d6813b013a) (w 0x5c3e182a30006 0x1eb209dc0950fce 0x95c1d487d31456 0x35c0ca802f0056))) (q (q (w 0x129c10281110f6a 0x1f0c1c780610276 0x1f9c00b8aed09ba 0xeac0018597000a) (w 0x81627b87da8277 0x4ee017802d0276 0x3720efc02f03bd 0x34c43d6844b0166)) (q (w 0x13415189c90fa6 0x1ed409d89d903be 0x5c3e18aed0222 0x1400183ab0fce) (w 0x18c03080590052 0x3762cb80d704e6 0xbc01685070409 0x1d9400b87e68277))))) (q (q (q (q (w 0x140018111132e 0x1c04163849c8223 0x14001821b063a 0x1b84031806100b2) (w 0x65458187630d96 0x28ac3e9420581ae 0xbc01584a71a52 0x1f5a10dc7e700c2)) (q (w 0x13d4026820509aa 0x164c3f3802f005a 0x3743ef80630722 0x14c423b8ccc840b) (w 0x58c3f1873b0bca 0xa4157810703b2 0x58e00280030056 0x1f6a0ecc97b1165))) (q (q (w 0x35c698825783be 0x322c1be42c78fa6 0x1f5c16381b30efe 0xbc002800303b2) (w 0x3743ef80d704e6 0xabc62c41b381be 0x19a419887e283b3 0x1eb2163c3df0bc6)) (q (w 0x6ce10281b303b2 0x306c02682e5040d 0xb1c2ea81df049a 0x1f4c3bf801701ae) (w 0xe3c224844b07ea 0x81600280030eca 0x814103c8b30fad 0x59a102c7df0896)))) (q (q (w 0xaa4083820d172e 0xa401587ad040a 0x6cc06e806100b2 0x180c0374107800a) (w 0xb943598743093a 0x8a4350867105c6 0x1641ea815b01de 0xc397806300c2)) (q (w 0x35c0618017000a 0x26940b3c7d300df 0x143c115802f0056 0x276401e80dd0fbe) (w 0x6cc3b281070002 0x18c03080050006 0x22980b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(4,128657491853459),(5,128657491853475),(6,131952268165232),(7,1032479775865320711377205403684),(8,1523770),(11,1040449),(12,1148556447806980121),(13,869292046204256390),(14,12885819456),(16,180326886932487),(18,30527775301246887563362329),(19,37783433336941038591852552),(25,8744788135112649056320),(26,1148538315999994006),(27,12282306708),(31,9740061028098951421956),(33,4686036006805302992981),(34,9297978736455878959163),(35,69215172623544118340354056),(36,4612194975767178092569),(37,1582216129874555527191914881269764),(38,1884262),(39,14967054535),(43,311994743918519630106273644550),(45,27038940069582819687243708848268124998504821096452),(46,12349415559),(47,34156213174254881670340688),(50,69521130658555826892112021),(51,139092583505975),(52,1477242807097417796),(53,95668115996806),(54,170978420703257),(55,334277966598771403733466292232),(57,1148550410492624936),(58,1126028564334477490),(59,1441214007527940121),(60,140192094945305),(61,1153058957856121010),(62,11342758040),(63,1153054011731837073),(64,193529013575712),(66,7084252354571519131673),(67,125908377067689),(68,468426043594899464),(69,1441187618577834029),(70,77076917049169904617586839),(72,77682339423856783353233555),(73,77076917161775289605742762),(76,9445881522748665929941),(79,4169256917176072478740),(81,1080956273908129837),(82,207993875130472236912331505668),(88,108211478892378172973981734),(93,1139541012483276900),(95,1715933584797712425),(98,17047224473),(99,14227898452),(100,9445881521099398504607),(101,1441187618577702937),(102,37782732347126299540922406),(105,9335083944373252522048),(106,139650392899624),(107,1105974),(108,14295572633),(109,886468435123296013548869959702),(110,16174915719),(112,11953940565911115702281),(113,100616656674968),(115,99134869002740745380241429),(116,1711436585059000412),(120,17249050777),(121,3837346149681722556424),(122,8523251546599267180693),(124,55617081717386495095152791),(128,65289853292827638014066824),(129,7969952807728964640918),(131,1062962221061316632),(132,468412845831405585),(133,28683385836118142332270315980964047803659843584004),(136,16174620807),(138,562985691509088285),(139,1711436585461579821),(141,111225787599528249327460393),(142,1265568126918647846),(143,37783101282031964330000416),(146,1445712660359856136),(147,193520220758039),(149,12953510036),(150,100059182366748),(151,105565666148380),(152,1720444884026351671),(153,13134563722822712401961),(154,1153061706769326263),(155,17114734808),(156,8412670129459619012692),(157,9060556841),(158,102814537973784),(159,534855084482612888824553070738),(162,31133566489215300698144776),(163,1531292598487515156),(165,1531292598890307652),(168,1441187617638162449),(171,10920981455571303841809),(175,977398777151930452),(176,869290396399902854),(177,4381478365490318761537466712965200),(178,9445881516150924730551),(179,529879142229987322148426031112),(182,881503981245039526144649830436),(183,210023633379407),(184,563009332418453533),(185,124825206662251983023669283),(188,279807698175818435469571915808),(191,1031393041728118809),(196,9298149886439818182740),(198,1582191373794258791636246970105860),(200,1585335795894984733),(203,208915598581819),(204,563012082606514201),(205,10846928735012546469922),(206,106113140654164),(207,9408663733092046102681),(208,127006881947811),(212,1040440377788924066),(213,1035923583082487970),(214,1139539363417989148),(216,1031443625975152818),(217,1062962224954400809),(220,3984960646214058295332),(223,14497095833),(225,97020466456664539434164265),(226,14430150839),(228,1657386792527913008),(229,137451235721362),(230,1261043632543309844),(232,90673421233555328924459044),(234,108202661339690544803536919),(235,208915598770267),(236,17114341529),(238,14295769241),(239,1892487),(241,12886155328),(244,4612235516959917588512),(246,1585329196945899549),(247,4686036000206823604269),(248,123315045777652445849600045),(249,11437445232199628939305),(253,140203907539157),(256,103669447779559916049842198),(258,72543555987149227423752233),(259,14228185188),(260,8412580083309285474341),(262,972878684850651271),(265,15385147564608570368041),(268,18777495598732707710884511605890203654),(269,9371927858284919136359),(276,1062968273073659945),(278,116561185570900),(279,12581233460404688822340),(280,1582186420220897410657437207363590),(281,114857251049329201851498560),(282,1445717609571426349),(283,72543445203088799530090599),(284,1085473624947933318),(285,9408681751889541742758),(287,1157564203998896172),(288,7140101492197315107143092806033428),(289,869299743725060230),(290,13208337187768711389231),(291,14295687325),(292,9298240007368016109740),(293,17181630677),(296,9224426005075957686450),(299,1106022),(308,1914091970817957933),(309,1148557007764758711),(314,83566776385560),(315,13134644785966536302633),(316,1393934061945711749512518930373713777221861382),(317,1148555360108077271),(320,11437553315291882373142),(325,8377090783555639093826377032065094),(326,208922578231325),(331,869295345141883030),(332,83565836730392),(334,120960709206212),(345,64683508752056816002310164),(352,14564368583),(353,563012082607030357),(359,631418941092415519730204606614),(367,1053962173263904832),(373,7464560636522173712146738348163097),(375,16174817433),(376,188573828235296),(377,139102448680988),(378,140751851389080),(379,10920936388788704559129),(380,1711436585461194781),(382,115464000900499602628034607),(383,14094726672420039811101),(384,1585313803447541785),(386,17614096554156082120578501895277133830),(387,17181450409),(389,17181368489),(390,9408663734191557648528),(391,1148557007496085657),(393,1148522920890466438),(394,14499618272979467206722),(395,13134644792563807830084),(396,1148522920622030982),(401,139652205051969),(403,842247355742691437),(405,17114833049),(410,9371918885174753083542),(413,69521130654045622073786393),(414,202864257794073),(415,633902378358996112708257259545),(416,108312768168070),(417,13355991186),(418,116009349562502),(420,1540287703718486101),(423,7010591510957521100953),(425,7221379652282700511306904238661652),(426,175926222913565),(428,11953940565911115702276),(430,14228750533),(431,13208377722364784074822),(434,115464000900499602628034591),(435,1753287),(436,1884359),(437,2072634),(438,1540300897388118038),(439,14295646361),(440,6490903443002767261510097441259552),(442,68725584355398),(443,855785096552456355),(448,9482189465418621165632),(452,89464348038150891455676441),(453,1067479020399337635),(454,112710814679174),(457,193529012690976),(458,1855551772261851161),(459,120407396073606),(460,129203489095814),(461,208917746393196),(462,128657491853447),(463,1130529414847176891),(465,140203907350663),(467,58336648199066816212181017),(483,1157541660923494484),(484,828762940978290711),(485,1153061709118423103),(489,2251609940124593096610591969361926),(493,37783101313563760603562032),(497,125351036813340),(504,137453383336083),(505,16779010195),(508,14429905049),(510,1157557611426259013),(515,12544231877068844466196),(526,8117540287063797284998),(541,15503646889),(553,3837386685925653004313),(556,124826092304153396034289690),(572,32522202727457796615533376603334396063664797065222),(578,176486985211996),(580,1153061708312830135),(589,13208620927740382339173),(594,122610177982622),(595,139652943790238),(596,767578441438653140432763371542),(613,8523359633541422145688),(624,102258876825628),(627,138552961630248),(636,120960709206164),(637,1148547113099509926),(638,1148520721666203798),(650,13134581738870691110980),(652,12349284499),(656,125908377247917),(662,10330361346456203501573),(665,4169347002364974202909),(690,1135039063399366828),(692,1441187618846335005),(693,69827377684565),(699,21104030014091276154703722599948689414),(700,2398292924906491551766),(702,118211795796063),(703,13503521126143666995246),(704,13503584177088541573166),(706,13503584176538450182190),(711,1062978170289602773),(712,1720444885033402462),(713,1144046262788374702),(714,2089153),(716,13614192579538177277990),(718,4612235519711112724528),(719,1974465),(720,571997517159864928098424635560),(721,17114734776),(723,1711436585461309485),(732,37783433377473436244942930),(733,4612235519711313764393),(743,140754468954238),(758,139101106339898),(762,15237582612070249488413),(782,824194470097788953),(788,37783433323401100503883788),(796,208915733127197),(804,1053968221517553861),(811,1603340847951945795),(812,14499438098204019703812),(814,14647012050793696116740),(815,1441214007528112169),(817,14610172612439680614406),(821,14462598659850004201478),(822,3547417),(824,3449113),(826,3350793),(827,972894630655230105),(828,12581165904211053412388),(829,25942680000359466078481550488527759928556655788036),(831,16980598910),(833,1042401130417969196137072238600),(835,15089787958356128956422),(836,11342643239),(837,3481929),(844,37783433323410446352719897),(847,1711436586065731685),(854,3350811),(855,3416349),(856,3547421),(857,3481969),(858,828762397262659638),(859,3514697),(860,1148555909394112725),(862,1720444884227678255),(863,3350823),(866,125908645748885),(867,1585317651738239001),(870,3350827),(872,508962288934690857),(873,3547437),(874,1612345298226176038),(877,3449143),(878,14430150825),(881,3383611),(883,1585329196946268192),(885,3350847),(886,77077470591120199711760562),(892,3547457),(894,3252549),(896,94568872820780),(900,3449161),(901,3514711),(902,92369849565224),(904,1950120765420978217),(906,14610298737421724516418),(907,89464347790447414392070149),(908,15053020595190753755202),(911,3449173),(915,3383639),(917,2892119),(919,139648849559678),(921,125355198398564),(923,16979066908),(925,89070912028700),(931,3514721),(935,1441187619047448601),(936,3449189),(937,11437373172956055093273),(942,3449191),(943,117658617004118),(946,105563989098560),(948,100066430959670),(949,1261030437330010129),(954,89070643593240),(955,138549337931900),(958,302088503152122026567353647124),(959,116559105376340),(960,14093884496544566927422),(961,8117526748223207784582),(962,1720444885033214014),(963,1067470223769706644),(965,534855084593347405261384892568),(968,209464549146656),(974,139648245416020),(975,140203505017030),(984,15827522612765866991624),(990,208915598762085),(995,141304223744064),(999,1477242804882448409),(1002,564532698138107373520033136656),(1019,10920927381589718278152),(1021,12986931212991110316061),(1035,16980517080),(1047,1085497817693896828),(1052,1657386792661819433),(1064,37783433377478385121165360),(1077,127006882062499),(1086,140202431144114),(1089,140203907670230),(1092,1144046262251462854),(1098,1481735960290443286),(1113,1876180),(1114,116558769324076),(1115,1657386792057839661),(1117,1040435979809603753),(1119,32644834507279763107266628),(1121,89464347821972611783745544),(1123,131953811390528),(1129,1153061708313092311),(1131,140204578537635),(1133,208915598770205),(1159,1585317102452211741),(1161,107598235323386772274356229),(1162,15302287460),(1164,1396170314471628838),(1167,1769641),(1171,208915598770235),(1172,1876077),(1173,2150158270771006118228631549427716),(1174,3416405),(1176,3481957),(1177,3468402263757861552196),(1179,2097335),(1180,2629929),(1181,12282175636),(1182,3383607),(1183,2629943),(1185,255035295425001064963609272352),(1186,3383655),(1187,2097321),(1188,16778936503),(1189,828759099802067089),(1191,14295687321),(1193,3416445),(1194,3121473),(1197,9297983254902872915992),(1200,175926223028249),(1202,16175112365),(1203,2097345),(1204,1585335794619645981),(1205,1396148323769171990),(1206,262472003526792244405626601478),(1207,2097305),(1212,137453652058290),(1214,3449175),(1216,127006882062505),(1217,1612345848116297735),(1219,11806425149668885504025),(1220,1585336893997506592),(1221,16980263099),(1222,12752183446),(1223,3468402264857373179974),(1224,3383679),(1226,14429913241),(1227,17114734761),(1228,990910679573004436),(1231,314473646385435442063478226985),(1232,3121521),(1233,1040432681274597526),(1234,972895731307823254),(1235,2892117),(1236,37782732306603249683062825),(1238,14295695513),(1239,1745049),(1244,15772459181),(1245,125908645748947),(1248,64684320575458385446764690),(1249,1499284),(1250,2150158270771006118235229424582662),(1251,14429790361),(1252,140751918506168),(1255,14430150840),(1256,31132238197548901095252000),(1257,17181638839),(1258,7859141735599112912920),(1259,1581114),(1260,954858789118541908),(1261,1603340847884836949),(1262,869289847181066376),(1263,454910296977547289),(1265,3416421),(1266,17046904897),(1269,17181253785),(1271,12282208409),(1273,105565130121280),(1275,1711437685778587693),(1276,117109935120537),(1277,132506923606212),(1279,4685864840329091661849),(1280,1085468676877262984),(1282,13134644787066249257001),(1284,4686036004055584038967),(1285,37783433377477285340905520),(1286,1026937825378115732),(1287,1720444884831887422),(1291,4169419070954329710628),(1293,973114565064546966433114931204),(1294,208915598639155),(1298,11585127269531094761514),(1299,1477237857080344593),(1303,1744450650320982405170890815881220),(1308,1139531116543770772),(1309,141300197212272),(1310,9445602264932320223377),(1311,1540287703718486098),(1312,16174817464),(1314,1720444884026638427),(1316,15385147566807795408932),(1318,170436516528135),(1319,4612172442925231693872),(1320,4612194960923368546349),(1321,11437445230550093021225),(1322,140202028310681),(1325,3514649),(1328,16980418765),(1329,309521885785468466657648517126),(1330,13134644792563942072356),(1331,1144031961552691283),(1332,1261030437598470164),(1333,140751918268569),(1337,1477237857080123409),(1338,1531279404347662356),(1340,7895891080517620916248),(1341,636378257183647716534449004697),(1342,2398292919958219440136),(1346,257522660409556646080314417160),(1347,193521630543904),(1348,65289927305006456155340949),(1352,3449129),(1353,31434469602905265302405128),(1354,16980123832),(1355,8523251547150365376681),(1357,11843273600171703156777),(1358,139654956302400),(1359,15369535597),(1360,15368822853),(1361,8377170021392622178190477824417893),(1362,1582191373794443236556237485244420),(1363,2097301),(1367,959355791273533464),(1371,17114833080),(1373,1477237857079926792),(1374,26296534932601183614009369),(1375,208915598884893),(1376,208915598368797),(1379,2941225),(1382,140203907670214),(1385,188022595969094),(1387,1477290086768123929),(1389,1657386792527921200),(1390,1080989263283986477),(1392,8855473100953094184988),(1393,1878069770264944708),(1394,208915733127260),(1397,132506520682669),(1398,1157514174474879040),(1399,8782540868951955669640180626825224),(1401,4612172453920750567456),(1407,14093884491596093153335),(1410,16174817449),(1411,3023145),(1412,10957874945921974403120),(1414,1582191373794258791633498526580740),(1415,116559843393620),(1419,124825649627337670324174870),(1420,1157541660788949056),(1423,12483289211),(1424,1153061709117382719),(1426,1441187619047579689),(1427,16778936483),(1428,193521630560288),(1429,1540282755446382662),(1430,1157542759495286848),(1433,16980517048),(1438,138550478782588),(1439,4169270441171308847129),(1440,90673421170501635002310673),(1441,141295700803648),(1442,10920981424784978247705),(1443,314468810017930061360973086726),(1445,138551418126364),(1448,1612345298226036774),(1450,3023177),(1457,15053020596840490975298),(1458,141295566585920),(1459,1144046262452805830),(1461,1441187619047604249),(1462,14056991003448674074683),(1463,1769655),(1467,34156139369254290301779997),(1470,1603340847884836900),(1481,7822284272946888998961),(1483,89070979162136),(1485,17181450423),(1486,13577312601638340780073),(1487,34156139369251541724037128),(1492,14093884496544566927454),(1493,1657386792527462441),(1496,12281438231),(1497,12349489173),(1498,1441187618846269481),(1499,1157519670690938924),(1501,23622967328),(1502,1125997774250328198),(1503,16978903068),(1504,1657386792259280944),(1505,153933775577095),(1508,10920927390935567114248),(1511,13134568226422339739683),(1512,118479416146543790589607942),(1513,864785694038827049),(1514,1153061709118554175),(1516,129755257798720),(1522,10920940892388331905032),(1524,519972560441794382149107979191628505153542),(1527,51509167028041400470556865141441429508),(1533,23623073871),(1534,14020088513050473889869),(1535,1157557054086283376),(1536,12101532530699875459097),(1537,12952371228),(1539,131948911886364),(1544,139649990410366),(1549,1466426),(1551,702645113142878232),(1553,1441187617906696217),(1556,1466422),(1557,13577880060690826919984),(1558,386269332112014665571836854288),(1561,1153061708514549982),(1562,563009332418158617),(1563,13134568228071808999492),(1565,1711436583582261277),(1569,1876037),(1572,1715922041267961924),(1573,702645109115854872),(1576,37783101282017120520314905),(1577,37783101241484723873980441),(1579,1585335794619621401),(1580,17114341560),(1581,572004985391734809),(1582,1657394489444892775),(1584,12987070839973057110041),(1585,12987070839973057077265),(1586,4612194971918484611097),(1588,17114529985),(1590,37783433377475084706750505),(1591,140204578537530),(1593,881516070650823149022048067652),(1596,1499157),(1598,37783433377478385121165392),(1599,1720444884832075863),(1600,37783433336941040000933929),(1601,99140625102983328589750280),(1602,139102448681018),(1603,38388006967750141965828144),(1604,314473646385444452012183502928),(1605,4612194980716322562073),(1606,1661896990164615260),(1607,14499438109751106387972),(1608,1764762774112797123438590556241924),(1610,9297861644516311343132),(1616,122060220833990),(1619,34156139369243294984175641),(1620,175926223028255),(1622,1135009372893569078),(1623,12101532530699741241369),(1625,9445872508951536042110),(1626,7231988436749660299328),(1633,1026939476592181396),(1634,202864257794080),(1635,10920981434130827083801),(1638,4612235516961863991376),(1639,30527148017367840857464854),(1640,11437553339481406758953),(1642,563009333962252373),(1643,279807698323500495343442329670),(1644,3800452665382057467945),(1645,188022797295623),(1647,140204712804530),(1648,2576145827663652890332513010057222),(1649,137453383622834),(1654,563012083076276249),(1657,15975389300981395390489),(1660,1876053),(1661,12101573075742046683144),(1664,1589822351347335190),(1666,193520221036561),(1668,1878069772278399068),(1669,1585329197415661585),(1670,17181614233),(1671,176479200313376),(1672,1914091971287580713),(1673,508957339790213152),(1674,508953491499515933),(1675,1657386792661680169),(1676,17181638809),(1677,633902378359559070909156687904),(1679,563017029469773844),(1680,508962288934559769),(1681,8855401020267365720108),(1683,68916741679864736646611096),(1684,69826572509271),(1687,1144042962843959422),(1688,463918594066292761),(1689,1026939476592181401),(1690,563012078848417817),(1691,1261108503729405977),(1693,11946762388),(1694,11946631316),(1698,9445881505694423179319),(1699,138552693194852),(1701,4612235505416387403796),(1704,208915598770253),(1707,14564253849),(1708,131956697014313),(1711,14295818424),(1715,100617126486182),(1717,563009331411681309),(1718,100063880069164),(1719,26296534919090384597655577),(1722,1286202),(1724,229256698241053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44ec844702cd 0x8a402c806300c2 0x8ac2878107007a 0x6cc3b280dd0fbe) (w 0x172083c0050006 0x6ce3da8167855a 0x1e43974229820e 0x9360028003002e)) (q (w 0x1eb402ec2b100b9 0x8a4163c765049a 0x1400181070f6a 0x112c0598424820f) (w 0x8a608383b70772 0x1cec1548b970419 0x1f7c102822b16ee 0x41c291813b0746))) (q (q (w 0x1d9400b872f0f5a 0x1f5a102c0050006 0x86c3ed888902c6 0x1f9c017859707aa) (w 0x2bb42ec416398d2 0x110c3e9849502c6 0xac63487e7094e 0xc7c1c78061005e)) (q (w 0x1ed4114877f040a 0x1eb4002800300ba 0x60c33c840082c7 0x1f5c3db846f069a) (w 0x155c2a9855b0fc6 0x81609d81070a46 0x11bc2dc822f0801 0x1b443db420d869a)))) (q (q (q (w 0x148c10687e30ac6 0x8143ef813b020e 0x11243e9820707be 0x1ed4114877f02c6) (w 0x1400187ad00ba 0x15944ee87b480bb 0xb4014860b1916 0x1f5c2cb80010f86)) (q (w 0x277c16b873a82c7 0x43e187d707aa 0x17467c81630fc6 0x58e08380050006) (w 0x154c3da83a70fad 0x1f0c0b187df0222 0x1400181070002 0x34c40d9411180ba))) (q (q (w 0x58e06b81df009a 0xee41db829d0fa6 0x18408889d9020e 0x6ce02e805900c6) (w 0x8ac01e813b00dd 0x140018765049a 0x58e3ef816300df 0x3743ef81b300dd)) (q (w 0x4444ec829d0fa6 0xee4031806100b2 0x17602e8107076e 0x1dfc00082a30f85) (w 0xda206ec0050006 0x162c026410789ba 0x6ce278804c8223 0x1320efc4f70099))))) (q (q (q (q (w 0x13740d5420589ea 0x6960d2804c8357 0x1320d3c1a70099 0x1e7c0264207959a) (w 0x6a60d4804c841b 0x132064c0c90099 0x10ec026421b96ce 0x3d607a804c8453)) (q (w 0x132117c86b0099 0x13ec026424d9106 0xc76265804c85af 0x132198c9a30099) (w 0x260402643699112 0xe3e26e8ae086fb 0x1320d0c1a10099 0x22ec0264391952e))) (q (q (w 0xe8e2d0804c8743 0x13219dc4dd0675 0x1374167427b84f6 0x19626e8064859f) (w 0x176a026c1650099 0x25bc3ba40dd81ba 0x376001800501ba 0x134c2918c8d18b9)) (q (w 0x2bb4645873304ae 0x1ddc2f2846f063e 0xc326872f0ca2 0x34a412b4165800a) (w 0x1d7c2248334874f 0x1cbc0b28775074e 0xc18f864d15da 0x18401780050056)))) (q (q (q (w 0x1acc19385ae82cb 0x12bc4d487450022 0x110c1ce848d05ae 0xb40158449006a) (w 0x35c09d805d005e 0x43ba80170e5e 0x8ac1ea877708de 0xb600280030eca)) (q (w 0xa401582a90209 0x644057873a806b 0x254201871f0e86 0x11bc3b280010eea) (w 0x41600280030eee 0x175c07f81431a25 0x1d7c1ef8105006a 0x34237822b005a))) (q (q (w 0x1dd4323864b0eee 0x1d9400b80010e5e 0x276406e835d02ca 0x18402c80290056) (w 0xc386805d00c6 0x112c080402d800a 0x5540ad873b0eea 0xc014802b0286)) (q (w 0x25b43af4029800a 0x11cc594848d1942 0xbc3e2801f1a26 0x1bdc3a380050006) (w 0x2e740ab8029065a 0x16bc2888257032a 0x1bd454886b31072 0x8ac014832d0de6)))))) (q (q (q (q (q (w 0x1c3409d802d01ae 0x7e002800307aa 0xbc01584471349 0x19341d3872e8057) (w 0xac3af801f0eca 0xd601680050006 0x2bb432580170e5d 0x1660028003001a)) (q (w 0x1944078806f0ee9 0x1d7c02c80350eee 0x14001802d0056 0x35143a38392806b) (w 0x15b441c81790ef2 0xa439785cf1a36 0x4ec06b80170456 0xf5401a802d0e1a))) (q (q (w 0x1d92014c0050006 0x14001802905aa 0xac1d3875e8053 0x1660028003005a) (w 0x1cbc52a81630ee9 0x1ddc00f876500b2 0xac3af85970052 0x7e01680050006)) (q (w 0x81c6988d0d0ee9 0x1c3406b802f0e5e 0xd4016802b0ebe 0xc002801f001a) (w 0x5c4b38764803f 0xc0028035003e 0x1400182c6803f 0x7c0b3801f035e)))) (q (q (q (w 0x1623782c28007 0x337a00fc13f0881 0x43bf878304da 0xc1a282d50eca) (w 0x25433681cc8053 0x122c56087830f36 0x72c1238c6f0e76 0x1dfc305838d072e)) (q (w 0xc00b872f0002 0xb6223801e8057 0x640d78d310351 0xb43af860b0e5e) (w 0x37c000877f002e 0xc3b48343068a 0x5c39780190056 0xb6c380402b8c16))) (q (q (w 0x6b43af8d6f043a 0x306c6148029005a 0x37c1cc83430396 0x337c2fb80010efe) (w 0x1e41a2802b0eee 0xa600180170e5e 0x28ba015c6530435 0x4e447540238046)) (q (w 0x112453d85dc805b 0xc035402f853e 0x1660018238806b 0xc6202ec0030625) (w 0xc12140618006 0x1ae001838c80c7 0xe5a037c0030689 0xc1a040d78006))))) (q (q (q (q (w 0x3c60018bbc81bb 0x6a07fc0030839 0xc0b0401b8006 0xe00187828203) (w 0x2232082c19d1009 0x1f4162818b13fe 0x21d447a8805046e 0x1f406f810480fb)) (q (w 0x1e203ec3f71476 0x242c4d788051a62 0x21d403e88a3002e 0x251406d407d91ea) (w 0x62c077869b0e4e 0x9644c682850172 0xb8c30e40db852a 0x23d41b1815b01b6))) (q (q (w 0x36e4218507007a 0x125414583951049 0x228c5b28b4305a6 0x21c421850701b6) (w 0x1f414a89af100a 0x40a03ec8f506c6 0x25a440281430896 0x21d206dc73f18ae)) (q (w 0x1f44c688fd03aa 0x25144c8862d05c6 0x179405c836301b6 0x177a03ec495084e) (w 0x1f411440db855a 0xb4c4e788f5104a 0xc7c5cd8b651686 0x273c47a80c310ea)))) (q (q (q (w 0xe455d407d855a 0x112c03e88048207 0x1e4485407d81b6 0xac44518805002e) (w 0x273c06dc1af055a 0x4e60318336820b 0x17410180610635 0x18f42db807f0282)) (q (w 0x98c2ea405d8c7e 0x1fe088863c80c3 0x333a09dc1af00f1 0x94209fc0251762) (w 0x6a431984d902ee 0x50e0d9820d03be 0x9c20abc87d0dd9 0x84c36141618836))) (q (q (w 0x355c1b441638fee 0x98411d41658bbe 0x5e612d89f882cf 0xa5a067c0cf09f9) (w 0x3e608081a301f2 0x34ba048c0910409 0x120c23f841713f6 0x12e2080c8171966)) (q (w 0x17620c8c3cf08e6 0x2e4c47541ad8582 0xefc1e184e483ab 0x251421485c70407) (w 0xdfc382821b8e4e 0xefc1de803d0a0e 0x23c2ea42398782 0x238400b8896811f))))))) (q (q (q (q (q (q (w 0x94625d8cd68487 0xefc0618201085d 0x2f02100c3c10786 0x263a12bc22b198a) (w 0x2324466846f07be 0xefc1de844b0892 0x26440b742618782 0x2fec326873f11c2)) (q (w 0x182c000846f112e 0x2384326889684c7 0x2eec0b7826d82b6 0x1c9c4be873f0f46) (w 0x30c1be886882df 0x273c466816f085e 0xa2e1e083bf1abe 0x182c14582631191))) (q (q (w 0x81c6ab85e08517 0xff446c42978c96 0xefc1de87cf06f6 0x9b45dd429f807a) (w 0x1c244c887430b22 0x9b61e083c30e0a 0x3e204cc64f0131 0x26408040f98556)) (q (w 0x40628383888133 0xd920e1c5090385 0x17c417e42ab8be2 0xae326802a8583) (w 0x5c161c2d5112d 0x17dc13d824c858f 0x225c00087f884f7 0x20dc287825685af)))) (q (q (q (w 0x238413d813b11b2 0xb74616814d058e 0x1540298383070a 0xb5444b838700a2) (w 0xb1c19588e084af 0x86a12bc2570ff2 0x238210dc3c1077e 0x65410042fd858e)) (q (w 0x262100c83710d2 0x2342163c64f058e 0x95c163831389fe 0xc6428188d88633) (w 0x5543fd431984ae 0xb5416e8897185a 0x1540298051077a 0x1cfc1c383850706))) (q (q (w 0x23241ef84290e4e 0x23341e083bf0632 0xf041df8b2a8633 0x1fe42258d328637) (w 0x10a421783dd0186 0xc6c46483c1077e 0x12ec10187610e16 0x233412b831911a2)) (q (w 0x80e327893710d2 0x4470832b0ff1 0xb1c44b88c9002e 0x2382101c20305aa) (w 0x95c1548ab71a52 0x80e10188d9119a 0x802163cab705f9 0x1fe41638295054e))))) (q (q (q (q (w 0x80612b88cd0406 0xef45358c010ff1 0x80e3238201077e 0x2322163c50704ad) (w 0x225c3fc80010496 0x193c59982a30552 0x16642d642fd8402 0x225c434822b032a)) (q (w 0xefc1de82a3052a 0x2d5410143198786 0x5c11588e10b5a 0x236418c83c3077a) (w 0x80e12b82c705fa 0xc641018a95112d 0xb1c12b82fd11b2 0x29ac3fc4203906e))) (q (q (w 0xa9c47086470276 0xb0c1018201002e 0x80e29882508403 0x2eea0abc3e902ad) (w 0x21a40ad80c31a02 0xefc1518295112e 0xa8c4e442518782 0xdfc0ad826d112e)) (q (w 0xf041df83bd0112 0x90a044c20111ba 0x177c46c82a3026e 0x111c01e80890a1e) (w 0x22436e88368113 0x1cfa044c9af0ff2 0x20dc5dd828b0436 0xef41bf803d01ca)))) (q (q (q (w 0x5bc21788dd04da 0x26bc3fc82510bb6 0xefc04488cd0402 0x21c189421b8782) (w 0x30c43488dd0516 0xefc100816f085e 0x5be46687f90782 0x14343ea829f0365)) (q (w 0x86c0b788370472 0x1fe412885db04da 0x2244668367135e 0xe0c02a805300a2) (w 0x80446e8387070a 0xa8c15482d680a3 0x177a029c0511192 0x237413187f904c2))) (q (q (w 0x14c02888c90402 0x14402985da80a3 0x14e169882480a3 0x16b202ac2d510ed) (w 0x2132044c575042a 0xb640b7c7ed0002 0x148c62e4201815e 0x2c06e84d8842b)) (q (w 0x29842fd85f90012 0x8e632883068437 0x198a121c0511549 0x14438a425180a2) (w 0x9860288b0c84af 0x1a1a131c0510cd5 0x14438c426d80a2 0xa7e02883148517)))))) (q (q (q (q (q (w 0x2f42161c0511389 0x1445f742c780a2 0xbf60288a6285af 0x12a189c0511921) (w 0x1440c6404b80a2 0xc560288be8831b 0x2d8a18cc0510aed 0x144118431b80a2)) (q (w 0xc9e02884788463 0x7c219ac0511255 0x14402d41f180a2 0xc16028830480b7) (w 0x9e2085c0510215 0x14410c427980a2 0x8662b681b280a3 0x8ac112807910bd))) (q (q (w 0x64c4b64337802e 0x95e37e82568683 0x299a1a2c9af1165 0xd762ef84010892) (w 0x14fc30b87950e3e 0xd343278471121a 0x142429a8b7686cb 0xd94485837b844a)) (q (w 0x1c7c237835c86cb 0x243429f839b0f2a 0xd94414834d05ba 0x4821aec9010f3a) (w 0x22121b2c10d012e 0x87c1214383858a 0xbdc46181810422 0x8460ca803d0202)))) (q (q (q (w 0x23ba1c2c2d11135 0x167c4cb889b002e 0xaa40f98296870f 0x56c3c787fd127a) (w 0xb942f581e90c1e 0x167c44d801711de 0xb2444283871076 0xe1c49b886c870f)) (q (w 0xe264a3883a870f 0x24dc43682e50cbe 0x23ac307879b0df2 0xb2444285eb070e) (w 0x226a1c2cb0f070a 0x135401643878b2a 0xe1429182db11da 0xb9454d865e871b))) (q (q (w 0x1b45294393849e 0x1ff2036c59f1136 0x265c41d806d12de 0x167c44d801711de) (w 0x143401e812480db 0xd843fe83cd12c2 0x81c15488e70b6a 0x1b42ed89650222)) (q (w 0x24dc436824f05ca 0x5c47789971076 0x22141c6859f1136 0x1b61c285230592) (w 0xcd2092c2e91951 0x5c2086c10d021e 0xb2c476881d07aa 0x214c4758535059a))))) (q (q (q (q (w 0x173c590410f80da 0x55417083291652 0x894179831f0232 0x23b4036885311de) (w 0x1be44a987470b4e 0x22dc3bd87710ef2 0x5c475806d10a6 0x43e473810f110a)) (q (w 0xb1444d42e9870e 0x189c22c42f3821e 0x12c085810d08d6 0x1af400a82ab19c2) (w 0x321c2e485c700e2 0x4cc5e7816d09a2 0x142c6368c810c52 0x179429a81830442))) (q (q (w 0x1d441c489910dc6 0x1e3c3cd87950da6 0x23bc17988850b4e 0x23ac3e688ad05d2) (w 0x8b4473806d10a6 0x1a6200ac10f1136 0x13c476807f0bc6 0x239c036885304f6)) (q (w 0x23bc4cb82071076 0x17642cf889b002e 0x2a14642404b802a 0x28144768501043a) (w 0xf45e486c313c6 0x20ec3fe804b11ce 0x1b442988ef132e 0x542cf889b002e)))) (q (q (q (w 0x53405c8cce80e3 0x23bc16e881d059e 0x21b441d87fd002e 0x278c50288ed00e2) (w 0x12c01e8bc90d86 0x87447381830ffa 0x5c47789971076 0x214c00a859f1136)) (q (w 0x2b1c36a404b80da 0x168a038c1bd00db 0x23bc025810b8552 0x542cf889b002e) (w 0x24e417b40159166 0x134c1d885b48097 0x7cc49f8b24821f 0xa9428c413385ca))) (q (q (w 0x2cc608827082db 0x23ba0dec16d054a 0x242a116c1bd19f2 0xb54582890d000a) (w 0x6f411688ef1202 0xa941ae8946859f 0xb3e16788a7045a 0x1cbc07e825d04e1)) (q (w 0x144858a010bbe 0xb3c42f82db121a 0x8b448082a50a32 0x31ca07ec1bd11de) (w 0x229a0dec92d13c6 0x3f44048001060e 0x28ec632890c845b 0x20a4448822d0ca2)))))))) (q (q (q (q (q (q (q (w 0x445382d3058a 0x23e2116c0fd1012 0x1bbc49e87530dba 0x20a4172824f0e9e) (w 0x21e416682dd1122 0x8b447782d5114e 0xa9648680fd1012 0xb3e07e814f1011)) (q (w 0x20a4169815b114d 0xb3e07e8809059e 0xba6172824f1579 0x1bcc3388bb301d5) (w 0x23e406182a7059e 0x21e411688ef0dba 0x12a2179c0fd1012 0x3bc04d8031191e))) (q (q (w 0xc633886db01d6 0x1d0c30b890f03e1 0x98c23b80310f2a 0xcb4107822304da) (w 0x217c179808b0196 0xb2c12d82c91052 0x23e406182e91122 0x23143f282a70dba)) (q (w 0xa9411688ef10f2 0xc607e8809059e 0xb4442f8d351475 0xc445382d31052) (w 0x3f44048947054a 0x3f469a88088063 0xc451d830a8117 0x22c168885e8197)))) (q (q (q (w 0x243441488a70196 0x22e45382d3153a 0xdc05680e30051 0x3f4404800111de) (w 0x7a018c0310116 0x21e2045c5d304be 0x23e4065c0c31386 0x19c40e6809509f2)) (q (w 0xf41aa8a7d0de6 0x56c0188847043a 0x23e40658a7c81c7 0x38c41480b509f2) (w 0x211c10e803d02b6 0x101c48940cb8062 0xfc2050c0a106ae 0xaa41ae40e384be))) (q (q (w 0x1b4447780cb1012 0x131416d861f10be 0x32e327890b0f8e 0x211a07ec22b1989) (w 0x32e48680cb0062 0x4ba0f8c72b1311 0x226a097c4e1058a 0xfb403742238706)) (q (w 0x3e4020813880df 0x236a020c29b038e 0x239c40e88ed0a62 0xa6c14340f991d6) (w 0x6c0e7413984b2 0xa6c09c80d101f6 0x18c199894a81f7 0x177a07dc29b01f6))))) (q (q (q (q (w 0xd207dc0fb0536 0xd60688283147a 0x10400d832f069d 0xd200dc0fb0536) (w 0x4e400d81a301f6 0x18c197894a8037 0x20a200dc29b0036 0x32544144035871e)) (q (w 0x171415f4041903e 0x31240cb40638572 0x66c35f828a81a3 0x442f582fc81f7) (w 0xd74065885f0592 0x240446287e50526 0x253c4778937068a 0x2efc41340cb908e))) (q (q (w 0x66e5b685a68273 0x2132046c08d09f9 0x192c329885f002e 0x5c09d885e8347) (w 0x1934691885e838f 0x1442941cf8ca6 0x217411f8bb6845b 0x96e4d787ec847f)) (q (w 0x8b2141c9371091 0xaa43f6422d84b6 0x55454342938bb6 0x68c116885a8537) (w 0x22ca116c293047e 0x8b6116885704b6 0x215212dc9471055 0x8fc4248d310496)))) (q (q (q (w 0x182c06f816f10a6 0xb5442681c71056 0x9ac4e94293845a 0x5bc429885f0526) (w 0x182c11f801701be 0x9ae11682d5109a 0x9ec42d8bd3067d 0x5c2e7885f04d6)) (q (w 0x71c415860b047e 0x8fe16a884d045a 0x2b6a135c1ad040d 0x8fc42e853101fa) (w 0x20ac287822b02b6 0x2122149c22d038e 0x1be449b8b6b15de 0x71c415815b0ef6))) (q (q (w 0x18042c742a5845a 0x2b6c17585230bfe 0x215c152850f0456 0x8ac01e850f0526) (w 0x71c42f88531056 0xa9611680170002 0xa9615289671099 0x217c1358d310505)) (q (w 0x216c4b3884d002e 0x8b41258855054a 0x5ba12dc25b10a6 0x216c11680df0b3e) (w 0x300a12dc25b054a 0x8fc42e822d18c2 0x1d1c12d81a310b6 0x179423786110f32)))))) (q (q (q (q (q (w 0x217412d864d10be 0x15f45d44283847e 0x68c42d81cf020e 0x96c326885f0bca) (w 0x32ba0e7c23f10ba 0x134c41583470a1e 0x264438481cf0452 0x215c39f87430a46)) (q (w 0xf540cc8a8719da 0x8b44068477029e 0x68c42d823f10ba 0xb4c141885304b6) (w 0x91c23b880c839f 0x1d1c0ad8a868507 0x20ac152c0770dee 0x73c426822d038e))) (q (q (w 0xa0c12d81a310b6 0x37c0e7816f10a6 0x5be11f885d045a 0x68c32a8ac113ad) (w 0x73e11f885d04b6 0x96c0d1879110b5 0x53c11f885d08ee 0x195460181cf045a)) (q (w 0x73e11f825b0346 0x11dc141cd0f130d 0x216c0ad823f10ba 0x21340e3882b0346) (w 0x8b412d81cf0c9a 0x13542918ca6847f 0x143c165884b05ca 0x216c0b783371092)))) (q (q (q (w 0x21340e3882b0346 0x73c326823f101a 0x215a0b7c22d04b6 0x1934426816f0526) (w 0x96c0d1885b039e 0x68e0a6852c82df 0xa120e3c4e31071 0x16120e7c3910936)) (q (w 0x8b62648c370976 0x18fc0a0c1410949 0x99c2ea423f8c7a 0x99e0ae8d0a84b7) (w 0xa149c4770d8d 0x2c245a2400384be 0x5215fc5350573 0x36c2ed42cf9632))) (q (q (w 0x16402e42f39086 0x16606481110b6e 0x15c3b38493053d 0x13940ff8b470b02) (w 0x15e25d898316a2 0x291202ec451096d 0x17425c40c98922 0x9641bb89d480bb)) (q (w 0x30416141ff8522 0xd8c51f842f07ca 0xce412b83588523 0xc1e18f873684af) (w 0xcbe41080051039 0xcde3c289cf103d 0xbec4078259039d 0x26444a2833705c6))))) (q (q (q (q (w 0x73e2f5869f0f1e 0xcbc0e78c591051 0xc1c4138821055a 0x2fe05f8616839f) (w 0xbaa066c21d0199 0x85c02d40fd81fa 0x2f432e80c104a2 0x9440c9806c84a3)) (q (w 0x141c0be81850626 0x13041a0406d807a 0x874575816e82fb 0x6160ca85070382) (w 0x20c1a8806d0045 0x3bc61b8b7d179e 0x1e543368751039a 0x143429587bd0f36))) (q (q (w 0x2ed2036c15b007a 0x12e10b81930096 0x2b6a036c06d0585 0x25b414840ef8a62) (w 0x9161b1835f048a 0x2462128cd011651 0x13b4275856d17aa 0x286a175c93d128a)) (q (w 0x63618182c7031a 0x51a163c46f0c19 0xfa43c540e781ce 0x14740d94303888e) (w 0xcbe2378d08860f 0xcde12782fb1449 0x122a19cc47317f9 0x23da035c06b01ae)))) (q (q (q (w 0x56c174881f022a 0xcfe01e882c81af 0x20121a0c1e30fe5 0x2024308864b0f22) (w 0x1fa400b85eb02aa 0x210a1a2c341100e 0x21da1a7c8470c96 0x204a1acc80701ae)) (q (w 0x78c3f982d90332 0xdde16888a5003a 0xce168803309a9 0xcc240817f1025) (w 0x1fcc4528377113e 0xce168801d03c6 0x7a43f782e303fd 0x17ac4008531022a))) (q (q (w 0x13620bfc155100e 0x7a615385df082e 0x7a4402817f0fd1 0x192c09d82d9135e) (w 0x7a601982c90022 0x7a400c89af0fd5 0x1e43f541e98066 0x21c41728b3e80f3)) (q (w 0x8b40fe82ba83ff 0xa7c322876705c6 0x1724227845d08b6 0xed428a84c90916) (w 0x7f632b856d068e 0x35ac3f482a90ced 0xf44371875103fa 0xf6c428878f0f2a))))))) (q (q (q (q (q (q (w 0x1184298850b0d3e 0x7f62f5822b002e 0x2cc33b84111985 0x7f60fe88010552) (w 0x1464138825d00d5 0x7f440382a90166 0x112c1a2406b8022 0x45443a41fd88c2)) (q (w 0x2ffc41280b31386 0x5c0fe806b100a 0x2fa035c0110c96 0x235a05fc2e51252) (w 0x2abc20980610a42 0x201405f87ef1386 0x118403589af100e 0xb24008864b05a2))) (q (q (w 0x18616c81e90066 0x209a035c46118a5 0x56c230806b0506 0x7f6242856880d7) (w 0x21d44e1841916dd 0x1ac5ff8825022a 0x440f482d900c2 0xcc00b864b0592)) (q (w 0x270c04a8a688067 0x4543cd88790cda 0xc442385eb0c22 0x1c444024061802e) (w 0x26a4308826b0f36 0x1dc2035c5eb05ca 0x14c428580ef001e 0xc84259400f8456)))) (q (q (q (w 0x1d844b6874719b2 0xec29e852b042e 0x5140dc80710daa 0x92c28381950ffe) (w 0x1eac007880504d6 0x4f2007c7ef0fea 0xd8c17586ef06aa 0x92c28381950ffe)) (q (w 0x202430187ef04d6 0x185a09ec21d002e 0x46e29c811b1342 0x5bc16480bf0021) (w 0x11841ea850f0236 0x4f40998010817f 0x9ac20b8aeb02de 0x1fbc05f8805026e))) (q (q (w 0x2fe00b8809100e 0x440a2c2c902dd 0x3c03581830373 0x1fbc23080bf1002) (w 0x3e00b8809100e 0x3e00789470fd5 0x1ae0028cf91001 0x1ae0358b051009)) (q (w 0xd3449984711695 0x18941ef836911fe 0xf542138367092a 0xafa05fcb051212) (w 0x60c286822107aa 0x7045838d1683d3 0x85e4b2816e8383 0x3562116c0011001))))) (q (q (q (q (w 0xcc0b7428384d6 0xa7e28788248067 0xaee0ad80c314f9 0x177a0f7c2fb03dd) (w 0x5c44f42bf9aae 0x5c00e42eb9202 0x167c47543219216 0xdfc070837886ef)) (q (w 0x16bc0fc85a481c3 0x1bc44a982f883f3 0x1fc21bfc225064a 0xdfc0b782c9022a) (w 0x5c4048997100a 0xe0e15387ea86ff 0xcb437889530519 0xa363f981550456))) (q (q (w 0x1fcc1ea892902e1 0x12e41b98184870b 0x2a443a38059068e 0x1bcc37b852315c6) (w 0x8741aa8af30de2 0x180c325847702aa 0x45413a81150022 0x202432589370fde)) (q (w 0x1fcc1468805002e 0x265c40441858ffa 0x2a845714275802e 0xa6c1ea874102e2) (w 0x6143f58275100a 0x6163f984770ffa 0x320c2b681b509d9 0x185c10785230b6e)))) (q (q (q (w 0x1be44a98709065a 0x1d2c3a08743128a 0x6d628383630e7e 0x16fc146c55502dd) (w 0x1392107c20f043a 0x15b43ae84ed02fa 0x254c30b85230b6a 0x83c19686f10de6)) (q (w 0x12e44b48d05079a 0x1fac28381b50322 0xd9c103836304ea 0x192c09b84470ffe) (w 0x1fd40c28385100a 0x55400b88090f56 0xf6a09bc7f308ee 0x143411583d50a62))) (q (q (w 0xf54298817082fb 0x6d616d816e830b 0x1fca087c553021d 0x6aa107c809002e) (w 0x1224046820b02ea 0x1944107408d82ce 0x5ba0b3c9370c8e 0xb640b741ab85a2)) (q (w 0x9d616a8806841f 0xfdc53a88b311f9 0x18e214dc805013a 0x28ec14d871f0f2a) (w 0x20140008b651146 0xb4616a89088537 0x23d436d87a30f09 0xa0216cc2fb020a)))))) (q (q (q (q (q (w 0x67416882d90d12 0x176a0cec37700fa 0xc7c06d819d1686 0xdb40a781f0833b) (w 0x2e6c5b28a3b08ee 0x1f418f822906c6 0x6c402810511ea 0xddc0ce887500a6)) (q (w 0xa6c4a3405393ae 0x14c06f82d3104a 0x1f44f5880480fb 0x11241c088f4820b) (w 0x1f4402831f123e 0x14e168810500a6 0x5c0d78bff05e5 0x15a03ec0531146))) (q (q (w 0xde44ed80e9074a 0x24c43ca8349144e 0x1c7c39389450d16 0x13fc200871b0e42) (w 0xd8c1ef846f069a 0x15c67c88fc80af 0x265445e807d11ea 0x36c451813b100a)) (q (w 0x3202bc0530642 0x177c6ab81a102da 0x228c09d880500ae 0x3606d80530642) (w 0x36c00689ad11d5 0x228c190813b100a 0x54c136400d80a6 0x15fc1e9876d0972)))) (q (q (q (w 0xb0415581310a2e 0x26442fa8747066e 0x93c3c787990dc6 0x22cc56e405388e2) (w 0x440518a4f00af 0x21d408c82cb180e 0x15c579407d801a 0x44164816f0146)) (q (w 0x1f44128155022a 0x15e006887511d6 0x1f62f58c791a95 0x72c12d81750125) (w 0x4411d8603019e 0x20941fc88f500fa 0x440282a904b2 0x23ac48488a300ae))) (q (q (w 0x4402805713de 0x165448488eb1146 0x22f43ee82fc80af 0x23f42f2800d1086) (w 0x254621814680fb 0x11bc57287950e3e 0x14a03ec07d0256 0x210c45e87dd19a2)) (q (w 0x2b043c7893d001a 0x21d4169882513ae 0x15c485832100fa 0x5ba029c8eb1212) (w 0x156c0b74057847a 0x24e0f082e080fb 0x159a067c56102dd 0x7845e940db83c2))))) (q (q (q (q (w 0x4161c5816e81d3 0x822095c9b902dd 0x784119413183c2 0x54e0f08248828f) (w 0xc820b6c1e103a9 0x5be484862505aa 0x5bc484832b1215 0x231c62c88a282eb)) (q (w 0x242c0ba88050002 0xc8c44d416f82de 0x41608284d482eb 0x261a0cec22d113d) (w 0x21d4438869f12aa 0x23da0e5c7ef101e 0x14c45ec41d59a62 0x14c452741e18a46))) (q (q (w 0x4e460388210456 0x9020f8c20f101e 0x19c43a383e9012a 0x1bcc37b88f70312) (w 0x24240ad807705d2 0x192c0198877100e 0x1de1fb85d90c8e 0x201c47b815b05d1)) (q (w 0x111c0da88770413 0xcc4cc407780ee 0xaa4686844b036a 0x1dc42242298166) (w 0x6d4403813b0452 0xcc20f40778452 0x1de03b81b88453 0xb941748b3f11e9)))) (q (q (q (w 0xd1c0dc815b025a 0x81c01480ad0846 0x1bc07f844706ce 0x1be03b860b0032) (w 0xc0378d3d0531 0xc0598aae8007 0x31440ff400380de 0xa74412834702ae)) (q (w 0x44174881f03f6 0x1fa40ad8019028a 0x974107880f06de 0xe03b860b0006) (w 0xa740ab81150395 0x642f5811903f6 0x182c06b406f8c16 0x9340e5412d8232))) (q (q (w 0x182c00c85eb0232 0x192435c897882af 0x55a095c4d90256 0x1fba037c06f025a) (w 0x1be095806f022a 0xc03b825d06de 0x1dc03780028257 0xa43ba400386de)) (q (w 0x97c07f844b00df 0xe09580030ba6 0x6e207fc2a511f9 0x8ac08f40038006) (w 0x21d408a81b8823f 0x9ac23080ff023e 0x3434007801902b6 0x1dc30580030066))))))))) (q (q (q (q (q (q (q (q (w 0xcc1358c068257 0x4ac00180770c16 0x4430180fc825b 0x8ac141815b18a2) (w 0x34340078019025a 0x1dc30580030066 0x1762007c12b07c6 0xcc00784d9082e)) (q (w 0xe03b860b0006 0xa1467186371391 0x2b403781a7063a 0xa5412c836f1386) (w 0x1de31981b2801f 0x72a001c00f0005 0xd642f5801901ae 0x3c1c98804801f))) (q (q (w 0xd6400885eb0396 0xcec3f440198022 0x21dc0ea880681af 0x1fac172837e81fb) (w 0xd6400787e90fde 0x4ae0088d0d0032 0x7cc43b8cad157d 0x1bbc378893d12a6)) (q (w 0x9c1ba806c825b 0x21c419f850106c6 0x1ee4432886f0fde 0x5440928bb50bd6) (w 0x4b406b83590ad2 0x265c013c07901ae 0x1b60088d0d0256 0x4960da820f0915)))) (q (q (q (w 0x492095c60112f1 0x8fa092c12b0772 0x175403a83e90a3a 0x26004806e80eb) (w 0x1d603a85ff11ae 0x17720a8caa70f0d 0xe0a0abc26f081e 0x270c1388019001e)) (q (w 0x83c008815102ae 0xa740678003028a 0x1d403e8125076e 0x3e0da812b1a1a) (w 0x111c24583b50841 0x270c036401989f2 0x642ea86030006 0x660da812b041e))) (q (q (w 0x62013c0270021 0x17542ff858f154e 0x9c2007c00f0256 0x6614a89d3081e) (w 0x85c09b82a5046d 0x3f406b802708ee 0x83c013c079063e 0xfa44a381450032)) (q (w 0x6d40018d0d001e 0x6d40138002801f 0x111c0838a888033 0xc00c83e909f2) (w 0x5140da800f0066 0x9e60f88068033 0xf8c4058c511049 0xa540b0406d88ee))))) (q (q (q (q (w 0x554115857880eb 0x209c4038bff108a 0x47447a407d802e 0x1b407f811f01d6) (w 0x9c1a2406d82b6 0x202c0cc883e804f 0x1f4013806d069e 0x108c04a8065020a)) (q (w 0x2e40c58b6f00ea 0x175431b8287050a 0xcc3258003063e 0x6d400c8295001e) (w 0x5c09581450022 0x270c2078b6e8007 0x640e280190006 0x1fa409b817e8007))) (q (q (w 0xc09d800d100e 0x514008864b063e 0xdbc00781b5041e 0x112c0da82288007) (w 0x97c03780b31a1a 0xe00185d304ba 0x32c404847700c1 0x44414811510f2)) (q (w 0x6d44868145041e 0xe00b80030062 0x6646768929113d 0x229400e83411026) (w 0xc0da81ab041e 0x83c04288a48007 0x6644d800f836a 0x20a2013c3410006)))) (q (q (q (w 0x83c008890d022a 0xce00b8145036a 0x1fa40f882a9052d 0x423781151352) (w 0x44107803304e6 0x8ac2994061828a 0x201c154829700a6 0x4b42b440658002)) (q (w 0xb94030813900ca 0x5140da820f0022 0xcc13984c50006 0x29ac1ef807280cb) (w 0xd341a7805301a2 0x11bc3058017000a 0x14006406d8552 0xaa403680738b46))) (q (q (w 0x4403280330006 0xa9c0394075804e 0x403a80738fd6 0x19601380650066) (w 0xaa428c8b3d04e1 0x5140da8065100e 0x21da032c0270002 0x168c00689c3000a)) (q (w 0x19401380170062 0x211203ac2a9036a 0xc03a884700da 0x51400881b5002e) (w 0x270c3f7406d804e 0x194013800100da 0x1d64e18d6c80db 0x1ee40a28cad05f9)))))) (q (q (q (q (q (w 0x1d430589c310ca 0x2072032c06500da 0xf1c029820f030a 0x5447786470c96) (w 0x9c00b800300ca 0x19400180c680cb 0x1d600188b280db 0x11c40aa87911875)) (q (w 0x1d441088ff00fb 0x514008820f036a 0x14c2d18030810b 0x5c0018085069e) (w 0x176c042c2a9036a 0xaa4013806d00ca 0x201c09b87e8818f 0x83c063819d01a3))) (q (q (w 0x9c0368001036a 0x11dc0fe406d80ca 0x443688ed103a 0x67447340c781a2) (w 0x1844e1887081d7 0x23fc00188e700da 0x6d4013806500ea 0x83c05b40618356)) (q (w 0x19606f80610006 0x1b600e865300a5 0x1d600081ab001d 0x6d444d80c70021) (w 0x37c00181ab028a 0x14c23b811e816f 0x191c3258079078e 0x226c0ba80170276)))) (q (q (q (w 0x239c0d5814f01be 0x2a403a881d016e 0x19413980610006 0x1d60018d4680cb) (w 0x1d454389a714e9 0x254413847102aa 0x21203ac061015e 0x1e6c37c865f000a)) (q (w 0x14c03a82e5032e 0xcc32380030c96 0x1d603281ab0682 0x1d044a988b301f1) (w 0x11dc0aa8053150e 0x2bc03a881d11da 0x191c001864b00c2 0x1940d583410066))) (q (q (w 0x80408a87e880eb 0x191c03a87fd100e 0xc0d583410066 0xce0dc806500c2) (w 0x19600b80cb10f1 0x207441d847702f9 0x1840578003000a 0x23c437c837080eb)) (q (w 0x347c11581550f36 0x239c41f8821032e 0x51400885eb00ea 0xc03080af012a) (w 0xbc2f182b280eb 0x2163bf834301e2 0x1d600188b300e9 0x5146568d1f0d69))))) (q (q (q (q (w 0x192c029807510da 0xc0d5834100ca 0x18461480df012a 0x15bc08640758066) (w 0x13a409080a106a6 0x2514357892d13c6 0xd8419486ef0de2 0xbc25d82e30316)) (q (w 0x23dc19882870512 0x1f8446080df12b6 0xbe285822b02d2 0x3d41ab82b70ef9) (w 0x99c17182b50cf6 0x1d0c19481210dce 0x1c9438f86f90d62 0x25401783df0806))) (q (q (w 0x11c40b487e11182 0x14c6a3822b02aa 0xd0400880650c96 0x209c42281ab028a) (w 0x1d447688770eee 0x29c05780df0006 0xbe01980611852 0x194432380650681)) (q (w 0xbe06f8033005e 0x15c0cf80850eed 0x1f44074057861a 0x14c02b886d10ee) (w 0xd0400b80310c96 0x5140da81ab0022 0x2bc0538c29005e 0x18404a800301be)))) (q (q (q (w 0x43f7402f8066 0x2002019c86310da 0x1ff440380d100e6 0x4ec00c4057835e) (w 0x66001820f00ae 0x22d440e84770549 0xc00088ed1076 0x1fa403e81b880af)) (q (w 0x15c3fe88070402 0x192c0298019004e 0x184001864d0c8e 0x6ac1a04019805e) (w 0xbc00180190646 0x6ac0078174804f 0xbc00c8323004e 0x9bc03040038006))) (q (q (w 0x18413785db0006 0x2600580088007 0x23e2005c00d1085 0x23b2007c8f70bca) (w 0xca00cc8070002 0x1be459282e5126e 0x3ac29f89270f36 0x312c4a1402780f2)) (q (w 0x155c2508008805f 0x16403f844d0a8e 0x167c00e864b102e 0xba02bc5f70b2e) (w 0x54000807905ba 0x93c02b89970006 0x74325803305ca 0xc4a017c5970b3e))))))) (q (q (q (q (q (q (w 0x63c52d87b10a5a 0x9403886c905ce 0xf40c18bc9199e 0x21c4432886f0a0e) (w 0x35c0aa89d10fde 0x9ec16e8079043a 0x167c00e89970006 0xbc12580990b2e)) (q (w 0x192c49b86250c96 0x4f43f5402586d6 0x7432589970006 0x21ba017c5970b3e) (w 0x6540c9886512da 0x56c17b8d0512d2 0x1d1c3798a91043a 0x24f450e8a4d0dee))) (q (q (w 0x185c2a1852f0dde 0x11dc61186f112a6 0x1e406b80fd0006 0x74017813b04d6) (w 0x92c01285970b3e 0x232017c2cb0c96 0xc2c0268295026a 0x24a017c64b005e)) (q (w 0x942cf8003048e 0x29cc189404d805e 0x1bcc0bd81810e12 0x12c1b18a7d1526) (w 0xcfc283815b1846 0x4cc3f7886510de 0xc1358079043a 0x165c2cf801d132e)))) (q (q (q (w 0x134125802f0022 0x43c004402f8c96 0x13c0018c33004e 0x11344698997040e) (w 0x6432580110bb2 0x167c00e8025005e 0x1762013c1110b2e 0x180c03f8207009e)) (q (w 0xbd2013c64b004e 0x3aa025c02f0c96 0x136291828d19aa 0xc9430084a10795) (w 0x154c2a286f90012 0x185c10e80eb0f36 0x9c325804d19aa 0x94017801908de))) (q (q (w 0x7400087eb0096 0x148c4cb85970b3e 0x13626a80ea8097 0x12c3ca8751140a) (w 0x43f580270006 0x940178019132e 0x9e2cf8597003a 0x9c30b853f0099)) (q (w 0x6423780030096 0x165c00e8025005e 0x192c01780150b3e 0x279400e40258216) (w 0x9e012859705de 0xaec3388d3710f1 0xf4611821d0de6 0x56c00b8031108e))))) (q (q (q (q (w 0x202419189cf11f2 0xc0128027002e 0xbc520801c805f 0x20421f402f8b2e) (w 0x23e41f4844709f2 0x1d1c53e82bb0172 0x21e461186f7007a 0xa5405a8847043a)) (q (w 0xc8c01780310006 0x9c00b880902b6 0x165c2cf801d004a 0x6ec0bd82428097) (w 0x29f416b826105da 0x56c01e87b10346 0x1bbc49e86f7043a 0x28743798a910ce2))) (q (q (w 0x11dc61186f112a6 0xa5443c8003118a 0x30c667404d802e 0x92c17588f90306) (w 0x134486864f0132 0xc14a821d10f2 0x20240ad8323005e 0x5c0258829004e)) (q (w 0x942cb859f003a 0x167c00e801701aa 0x962cb8025005e 0x6ca013c0970609) (w 0x1e5c28186b31856 0x89429c861707b6 0xf542378003005f 0x2adc1b3881d104e)))) (q (q (q (w 0x1fa44e382b1135a 0x204c00b88290276 0x8c2025c025104a 0x1e042d6853903ee) (w 0x17942b985030086 0xd1c073404d87aa 0x1341b484d906c2 0x1d1c5438c630292)) (q (w 0x2644384871f0d66 0x1e5c3cc87e907aa 0x2b944e3878f0f2a 0x6bc3d7846f0082) (w 0x94412860b063e 0x12c1568c591052 0xac18384d48083 0x357c01a802b8bb6))) (q (q (w 0xab462c8025139e 0x10440e40358096 0x8e44134035806a 0x4ba01ac04b006a) (w 0xd40128825039e 0x144134041863e 0x1fa406c8ab7103a 0x204c00b88290276)) (q (w 0x208401288250082 0x5c4144035806a 0xab43f488130276 0x23a01ac0350562) (w 0xc0c4d2801f073e 0x204a00fc44707d2 0x10641480170546 0x111c1f4808b0ba9)))))) (q (q (q (q (q (w 0x202c2fb80d7020e 0x41c00f404b806a 0x204401a880b01ae 0x209c06683931042) (w 0x204c000881d0096 0x20940ca80030546 0x1fa401a880b004a 0x2b5a00fc80f0082)) (q (w 0x207437981430e12 0x204c00080031846 0x202c01288250c9a 0x7c02087e9006a) (w 0x1ae40bb807a8097 0x6a410681df09b2 0xd402588b3035a 0x22da00fc01f0082))) (q (q (w 0x204c5a28a910ee6 0xc15182210306 0x209400f88210fd2 0xa5401a880b004a) (w 0x1062ed801f8552 0x884109877115b5 0x209428580030a72 0x12e01a880b004a)) (q (w 0x41c23783d5005d 0x19344d78813103a 0x1360018025104a 0x20a44d780431039) (w 0x20940018539009a 0x328440e404d804a 0x125440f81070086 0x8842f2899f091a)))) (q (q (q (w 0xc29c80351016 0x2b6a027c025104a 0x15e61186f50d66 0x13c414864d1026) (w 0x14e4110804d0fd2 0xd440585050006 0x204a026c025104a 0x102027c829002e)) (q (w 0x357c1b44041809a 0xa7c56d404d804a 0xb1c02cc7970d66 0x20a42f2804d103a) (w 0x14e401a880b0442 0x7c01288250006 0x13602588210082 0x88423780590c2d))) (q (q (w 0x209429c80351016 0x252202cc003004a 0x26ec6af814300ee 0x176c0268059103a) (w 0x12c41080410bbe 0x13a01ac01f006a 0xd441386510c8e 0x2aba00fc01f0bb6)) (q (w 0xa605980ad0052 0x1e5a01ac16b0669 0x88429c82f91a22 0x211c012890b0083) (w 0x2432025c0030062 0x12e151804b152a 0x12c026c2d3003d 0x194469a890c8097))))) (q (q (q (q (w 0x94485800312ce 0x8d41aa404f809a 0x14a401340598442 0x29a4663805d08ea) (w 0x143c1ea82a515b6 0x19c454886b30e8e 0xd5437986f50dee 0xc11088c50fca)) (q (w 0xc442380251216 0x9e02788a702b6 0xb74486853900ad 0x9448582210a1e) (w 0x7c0018031108e 0x9e02788a7004e 0x441658d15003d 0x26bc0b288ef0266))) (q (q (w 0xc012890b0442 0xc442380650552 0x9c404804b03c6 0x343450b88ee809f) (w 0xaa4012890b06ba 0x9c404804b03c6 0xc02789010306 0x7a013c031108e)) (q (w 0xf5408d4031841e 0x88429c8baa8097 0x15e29b8d50809f 0x1763cb86b318b9) (w 0x182c01281bf0ca9 0x86464440619a32 0x594473802d0a12 0xf5415784951a52)))) (q (q (q (w 0x355c475889b02be 0x1794030844b0892 0xb60138017004a 0xb40138017059d) (w 0x18669488f6805b 0x78a016c9af0059 0x1960138017037e 0x10e47b85390085)) (q (w 0x3e0138d29001d 0x312038c2d500a5 0x14e4666407385aa 0xf5424a85e508de) (w 0x1e8203ac8f111fe 0x10c63f8539065e 0x5942b9800f00c2 0xc038807300ea))) (q (q (w 0x19422480c5055e 0xb41fb8025004e 0x1b4405f8844801f 0xc2b5842700c2) (w 0x10e06f80170682 0x139a02fc57300bd 0xc47b84490da2 0xb401380050086)) (q (w 0xb541a0400f801e 0x9c007801701be 0x10e305816e801f 0x3c01683f700a6) (w 0x11bc30b400f804a 0x9c19587ea805b 0xb5441880170002 0xbc15482be80cb)))))))) (q (q (q (q (q (q (w 0x11bc00180010fd6 0xbe012800b07aa 0x30d43f58c59001d 0x20c415182d3003e) (w 0x2c29c83d5005e 0x9403288450006 0x19659380dc805f 0x2954039cced0fd5)) (q (w 0x1de012800b004e 0x1dc312800f00e5 0xb4c00f802f1076 0x2c16a88450a72) (w 0x1e2039c003004a 0x20c400b80270552 0x1e4013407780e6 0x1cc03cc831002e))) (q (q (w 0x1dc017883b135a 0x1ce1518078805f 0x7a03bcc59004d 0x940054079816a) (w 0x1f602788a280f7 0x1fe10e80e91145 0x270203ec07d1149 0x644524081834a)) (q (w 0x2ec41789088033 0x22e28788a2810b 0x2f3c0b981b703d5 0x60c25f81d304aa) (w 0x23e165801e811b 0x7a04bc1d9004d 0x29243b8409985ba 0x28629a88b70a12)))) (q (q (q (w 0x254c2f58d7501f1 0x22dc1ea87710b3a 0x5b400a83c70c8e 0x239c001802511d6) (w 0x22cc00b8027063e 0x2740a78122814f 0x2d601288bc8153 0x136a05bc0251009)) (q (w 0x943ee40b9882a 0x316053889a8177 0x312006c0250019 0x29c58c40c786ee) (w 0x33612c83a08197 0x88a007c30f001d 0xa9c03940d1814e 0x216262808480e7))) (q (q (w 0x2a206ac50901dd 0x8840e140a988e2 0x366283821081af 0x9a06eccdb0521) (w 0x17fc01340e78c06 0x3be300802681d3 0x9a078c64d004d 0xc4401340f58c8e)) (q (w 0x3f631f802681f3 0x9a07fc63d004d 0x18942c940278c8a 0x2be057801e820b) (w 0x24a00fc0ab003d 0x24dc43140938232 0x42e17d819a8157 0x227c1a08d210039))))) (q (q (q (q (w 0x52c2e38326821b 0x1c7c3a8834d062e 0x22942f581470f2a 0x43439b812f011e) (w 0xc00e88930f82 0x43667c889f0682 0x6a2087c7c7128d 0xd9c69889bb164e)) (q (w 0x3140698447113a 0x43c418867f021a 0x502088c34104e6 0x25407f80fd1472) (w 0x30c2d480ed0ada 0x314223889d07aa 0xf433f87c7021a 0x2a443b986c914b6))) (q (q (w 0x1b0c4f184d1068e 0x9403f8341168a 0x20c400e850b0a6a 0x227c001810f0262) (w 0x2ac3e385d90222 0x7a400e40ab8f8e 0x20c4076c3410006 0x7a441840fd928e)) (q (w 0x3f607e889e81ff 0x314223891f01fd 0x7444f8003021a 0x3b444f40ff8682) (w 0x694048808081db 0x17b2040c02504b2 0x1cc040886318b6 0x22741b380ed1062)))) (q (q (q (w 0xd040f180ab01fe 0x2dbc693409181fa 0x41c694889d088e 0x434062801d0122) (w 0x218a048c1e30156 0x25240c5887b13fe 0x34a44dd81df1316 0x86c223889d06ce)) (q (w 0x741a0809101a6 0x246055810d018a 0x1c9c0a4873f1651 0xd2c122896d0586) (w 0x14c406a831703ae 0x20c2055c5030976 0x218c69884530d12 0x74281844b0fe6))) (q (q (w 0x4340628447113a 0x3844b6889481a7 0x1d541af80ab00ae 0x224c3b087990ef2) (w 0x244452844b0fe6 0x741b1850307aa 0x4340628447113a 0x2ae3e0826d0dfe)) (q (w 0x25b41a58087113d 0x140c44987c106be 0x111c44e8363003a 0x356069810d018a) (w 0x25b4298856f0b49 0x254c3b7833901c2 0x170c06a875b128a 0x1f3c216842f1062)))))) (q (q (q (w 0x2ac35b870b00d2 0x224c3e0826d0dfe 0x4241ea8091114a 0x140c223889d06c6) (w 0x31422587f3003a 0x125c12840ab821a 0xd1c65a40d58292 0x1c143b7806903f2)) (q (w 0x3540558575162e 0x244452844b0fe6 0xd8c00e850307aa 0x4340628447113a) (w 0x35654f81f88157 0x2b4c1af819104ad 0x1de439389450e8e 0x4c07280d50ede))) (q (q (w 0x1fcc0348cfb068e 0xf5404888a50896 0x22741b1801d0a06 0x227c08680c5088e) (w 0x13b40fa85ac81ab 0x1c1438489450ee6 0x80c06a40e18aea 0x244452857501c2)) (w 0xd8c00e850307aa 0x4340628447113a 0x1ab 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,44),(2,68727060865109),(4,1053962173263577153),(5,16107044904),(6,1384560),(7,139102516609177),(8,1523770),(10,17181605972),(11,1040449),(12,1135023667216056444),(13,106115154387097),(14,12885819456),(15,117107988783132),(16,180326886932487),(17,212945636025510547506212257796),(18,241),(19,1126030763626053758),(20,117108861214785),(21,1031433179272511590),(22,208915598770261),(23,1376296),(24,360476),(25,954868686333870134),(26,2150158270166174151944302099480580),(27,12282306708),(31,9740061028098951421956),(32,563012078848516125),(33,139104327958613),(34,9297978736455878959163),(35,69215172623544118340354056),(36,4612194975767178092569),(37,4612194982366059798569),(38,1581084),(39,1657393389932748841),(40,2292174755704602402217194485432326),(41,138554572963952),(42,106115086909494),(43,208915598811213),(44,4169419059957871222813),(45,3300651863962746514136990435403236947538280452),(46,1715941284600709223),(47,38387564223370526039122000),(48,9298122853297182089319),(49,1414164371814563866),(50,137453047947410),(51,139092583505975),(52,1477242807097417796),(53,7121204404360185552920),(54,1157563656927313984),(55,89070643593281),(56,131955623993456),(57,12416385064),(58,623990696467328175241599557677),(59,12953518206),(60,14295408668),(61,917544),(62,111230473644528501667504169),(63,1080969466973888553),(64,636365865029774260096071827558),(66,1067479020398936176),(67,125908377067689),(68,111225344837137533896089645),(69,1080969470732140585),(70,8377516670289532498559053301358627),(71,1531932),(72,16980115520),(73,1135012671696248861),(75,12953264254),(76,2072604),(79,4169256917176072478740),(80,4612194980714980417572),(81,1080956273908129837),(82,207993875130472236912331505668),(83,14227767361),(84,1279069025363763212),(85,977386679168401430),(87,10268876828),(88,108211478892378172973981734),(90,917571),(91,10201464856),(92,1062975420436734101),(93,917511),(95,623980116706199586649909420117),(98,14228652116),(99,14227996756),(100,210015244632155),(101,141301472264276),(102,104465886945382),(103,130307497500716),(104,14227767354),(105,977386684470321216),(106,8006751675747544719383),(107,1445717609571262505),(108,732891635532018139892459708439),(109,9298240007368015970349),(110,56826647010267201703327749334559301648),(113,16778977427),(115,16845856894),(116,16846250110),(117,1026937276159164516),(119,16846119038),(120,17248559230),(121,3837346149681722556424),(122,17249050750),(124,105015911309438),(125,2150158270166174219503245789028386),(128,10920936392636995239961),(129,1477237857079992337),(130,1080995317913337983),(133,38388006967746290386395181),(134,12885598272),(139,1711436585461579821),(141,37783101295542764218720297),(147,193520220758039),(151,4295442460),(153,3800322045599231090729),(159,3711931041003006993251202450587673),(169,9298240007368016109613),(175,977398777151930452),(177,37782769240614446960025608),(179,139100503080984),(183,131949717749845),(184,563009332418453533),(188,117110539100313),(196,9298149886439818182740),(198,421971237815191811144269818851914223239172),(208,108862993883238),(210,100616656707686),(212,891812793053102182),(213,1581100),(216,1031443625975152818),(217,15973531750),(218,2072620),(222,126034501659974905484714052),(224,34156213156210242564177928),(227,111225344832616341075992615),(228,1657386792527913008),(230,1261043632543309844),(232,90673421233555328924459044),(238,14295769241),(239,13288915046),(240,864759855516065856),(244,508962286250303513),(246,1585329196945899549),(247,38388006913694298764927021),(258,130855172620390),(260,76170222526800503138377783),(266,1657454963523985511),(268,13288464486),(269,16980599013),(279,108863933407334),(293,17181630677),(299,32040223973972566092587012),(305,1765436344710070278),(308,1914091970817957933),(314,106113073643544),(315,13134644785966536302633),(316,170157966302701140662156893949931152375814),(325,1837526928123854914),(329,1585335793680097305),(338,508957339790155801),(348,279807093712908618807726342169),(353,262470491963644309505084358662),(367,1053962173263904832),(376,188573828235296),(379,10920936388788704559129),(380,1711436585461194781),(383,14094726672420039811101),(384,1585313803447541785),(394,63473212944554978215854018124956434438),(396,2576175538829501483728480957046790),(397,1837526928325255234),(414,202864257794073),(416,12885426200),(431,13208377722364784074822),(434,85837127659278206108901395),(435,1753287),(445,4169419070954329710621),(446,108863933456486),(465,567042130077623050479567437926),(484,828762940978290711),(505,16779010195),(508,14429905049),(636,120960709206164),(665,4169347002364974202909),(723,1711436585461309485),(733,4612235519711313764393),(804,1053968221517553861),(812,14499438098204019703812),(822,3547417),(824,3449113),(826,3350793),(831,16980598910),(833,1042401130417969196137072238600),(844,37783433323410446352719897),(854,3350811),(856,3547421),(857,3481969),(866,125908645748885),(870,3350827),(872,508962288934690857),(873,3547437),(878,14430150825),(881,3383611),(885,3350847),(892,3547457),(900,3449161),(907,89464347790447414392070149),(915,3383639),(931,3514721),(936,3449189),(946,105563989098560),(949,1261030437330010129),(968,209464549146656),(984,15827522612765866991624),(999,1477242804882448409),(1113,1876180),(1115,1657386792057839661),(1119,32644834507279763107266628),(1162,15302287460),(1167,1769641),(1171,208915598770235),(1174,3416405),(1179,2097335),(1181,12282175636),(1182,3383607),(1186,3383655),(1187,2097321),(1191,14295687321),(1193,3416445),(1203,2097345),(1205,1396148323769171990),(1206,262472003526792244405626601478),(1212,137453652058290),(1219,11806425149668885504025),(1220,1585336893997506592),(1222,12752183446),(1224,3383679),(1239,1745049),(1245,125908645748947),(1249,1499284),(1251,14429790361),(1255,14430150840),(1256,31132238197548901095252000),(1259,1581114),(1265,3416421),(1273,105565130121280),(1275,1711437685778587693),(1279,4685864840329091661849),(1284,4686036004055584038967),(1285,37783433377477285340905520),(1286,1026937825378115732),(1287,1720444884831887422),(1291,4169419070954329710628),(1319,4612172442925231693872),(1320,4612194960923368546349),(1330,13134644792563942072356),(1332,1261030437598470164),(1340,7895891080517620916248),(1342,2398292919958219440136),(1352,3449129),(1353,31434469602905265302405128),(1361,8377170021392622178190477824417893),(1385,188022595969094),(1389,1657386792527921200),(1390,1080989263283986477),(1407,14093884491596093153335),(1423,12483289211),(1426,1441187619047579689),(1427,16778936483),(1428,193521630560288),(1430,1157542759495286848),(1440,90673421170501635002310673),(1443,314468810017930061360973086726),(1445,138551418126364),(1458,141295566585920),(1463,1769655),(1485,17181450423),(1487,34156139369251541724037128),(1505,153933775577095),(1522,10920940892388331905032),(1553,1441187617906696217),(1563,13134568228071808999492),(1581,572004985391734809),(1582,1657394489444892775),(1598,37783433377478385121165392),(1604,314473646385444452012183502928),(1606,1661896990164615260),(1639,30527148017367840857464854),(1643,279807698323500495343442329670),(1648,2576145827663652890332513010057222),(1649,137453383622834),(1654,563012083076276249),(1657,15975389300981395390489),(1661,12101573075742046683144),(1670,17181614233),(1675,1657386792661680169),(1680,508962288934559769),(1684,69826572509271),(1690,563012078848417817),(1693,11946762388),(1694,11946631316),(1711,14295818424),(1715,100617126486182),(1717,563009331411681309),(1719,26296534919090384597655577),(1724,229256698241053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x25b407282f101b9 0x140c1ea810319f6 0xd453240dd86c6 0x25144f18ad309d6) (w 0x37438287070e4e 0x335c1a583510ade 0xf5425d8531117e 0xd605e83630a06)) (q (w 0x9e07380f9004d 0x376383895300ad 0xaf412a85a703b5 0x9c43d85eb00c6) (w 0x3cc0898309091a 0x56435686cd0dd6 0x374161828b0072 0x9cc69488930f82))) (q (q (w 0x35405e80c101a6 0x2b4c38389530dc6 0x1c144a2835f0e4e 0x140c223889d06c6) (w 0x229438487430526 0xf5422587f30122 0x9e00e810d018a 0x130c29b805101f5)) (q (w 0x13942d284ed0b5a 0x2b4c1af80270ada 0x1c2439389450ee6 0x229444987c10e0a) (w 0x7428183d50122 0x304069827306c6 0x112c3f98447113a 0x9e06a810d018a)))) (q (q (q (w 0x9c3e780871061 0x2ac06a8035113e 0x112c3f988930f82 0xd8c00e8091114a) (w 0x4340628447113a 0x78400e402781a6 0x54a01ac091114a 0x9426984230a3a)) (q (w 0x1cc4f982708073 0x7e149801f00a3 0x77c3b280ad00a1 0x9404588310342) (w 0x314225844706ce 0x7a028c027021a 0x16943b287790e8e 0x1fcc0d781a1006a))) (q (q (w 0xf5404888a50896 0x6cc2b68051003a 0x111c1b3802703be 0x33a00fc10d018a) (w 0x192416f84d30072 0x175428f810501de 0x1c1f681a904ca 0x77c1058091004a)) (q (w 0x31422383670366 0xb7a003c027021a 0x14742ea8c5b01de 0x13544dd887b06b6) (w 0x5dc43183a309b2 0x112c3f9889d045e 0xd9c01381df0366 0xd608680c5088e))))) (q (q (q (q (w 0xd43b286c5000d 0x1e08680c5003e 0x1fc0c18cf30ef5 0x74012800300fa) (w 0x434062844b0fe6 0x7e0488007113e 0xd62d382f9025d 0x814097818b12d5)) (q (w 0x1d1c2d282930ada 0x1e5c3cc893d0d66 0x218c00180350f1e 0x14c400f883106fa) (w 0xd9c0288007113e 0x229422587f3088e 0x43406283d50122 0x1dca003c027003a))) (q (q (w 0xa5403e807f0d06 0x20c4287803d0006 0x1c061886306fa 0xd9c44e87f3004e) (w 0x7401284470896 0x1e048810d018a 0x22941a0803d02c5 0xc012807f0122)) (q (w 0xf41ea8046803f 0x229400e85390682 0xc012807f0122 0x94045801f113e) (w 0x20c4003891e803f 0x87c3d84007803e 0x4053401f8076 0xe6022888e804f)))) (q (q (q (w 0x37c12f825d00dd 0x2bc03c80ea8077 0x245418f8d3d008b 0x1140398270808f) (w 0x6bc18f8047122a 0x1bd4359804e808b 0x20fc02388011846 0x9447e8003008a)) (q (w 0x11404c88fe808b 0x270c07b8b6e808b 0x55419482e3131a 0x9447e8225008a) (w 0x7b405340478006 0x1d1c17c88ff001e 0x55437886f712a6 0x23f40228003008e))) (q (q (w 0x24da023c295004a 0x5c17c88ff01ea 0x114001802511fa 0x53419686f112a6) (w 0x89402280471002 0x11e001802511fa 0x23fc23b879105f1 0x1460aa802511fa)) (q (w 0x3c05380670a65 0x89402282a900a2 0x21c4001802511fa 0xbe447f400f808e) (w 0xcb4378895300a3 0x53401288fd044a 0x21c46b78011059a 0x8940078801008e)))))) (q (q (q (q (q (w 0x114001802511fa 0x23f407a8050808f 0x92c4784051804a 0x1bc44a98051008e) (w 0x2004075814d065a 0x5c022831f001e 0xc01288fd044a 0x3c16a889e801f)) (q (w 0x11e1ea82b8808b 0x94028cced11f9 0x271c03a809680c7 0x23f447380631002) (w 0x134012800315ba 0x11447f800f113e 0x9456e805080c7 0x13403181dd1002))) (q (q (w 0x11447f800f113e 0x10441f40518006 0x9447e800300a2 0x227c026804511fe) (w 0x3a4004400f801e 0x1b44029400981de 0x314012802f0006 0x9443a4041801e)) (q (w 0x14fc6b5808e808b 0x28443a4051843a 0x1440088a4f004a 0xc10e81830a7e) (w 0x102028c007001e 0x282028c051129e 0x14400180b70306 0x2c92028c007001e)))) (q (q (q (w 0x94484803901ae 0xe402c808e8073 0xc49d80251212 0x10400380b3001e) (w 0xe60178051100e 0x170437889e304ed 0x3c01886991846 0x35aa020c039000e)) (q (w 0x104001821d0a7e 0x11a020c00f000e 0x24242858535043a 0x3c01880250306) (w 0xc60208039114a 0x16401cc0251211 0x10445280310006 0x6d4018c02f001e))) (q (q (w 0x11e04c80308083 0x1040238059001d 0x940b74041800e 0xc4020860b018a) (w 0x10407a80b71a1a 0x338c47a40478062 0x940078ccf0186 0x60c10e815b0076)) (q (w 0x146007867f036a 0x94028813f10e9 0x6d40c1821d02b6 0x40628041001e) (w 0xbc0238031000e 0x57433a803e8063 0x6f41948c370636 0x1dec3b886f913c6))))) (q (q (q (q (w 0xd3445b83d5173e 0x61c00288c10a12 0x3c1128535142e 0x4417281af0002) (w 0x1c0018031011e 0x1e45064001818a 0x249c1348796807f 0x4154803e8083)) (q (w 0x445288208808f 0x402386dd011e 0x600380030062 0x314002803710ed) (w 0xa9c00780af007e 0x62000c0310002 0x10201bc0c5000a 0xec138403f8a6a))) (q (q (w 0x23c008803f100e 0xa9c000803700f2 0x1c0018031001e 0x604c8031001a) (w 0xc415380f50bb5 0x3140bc8092806f 0xcf445b403f86f6 0xfc6b58225100e)) (q (w 0xdc0068535044a 0x40018031001e 0x3c44b38001800e 0x77402940018002) (w 0xb5401c400d804a 0xde07889668063 0x400b804d0039 0x14c02180c6807f)))) (q (q (q (w 0x5c00e802503ba 0xc400e40418002 0x98a021c001002e 0x9e404d865903a2) (w 0x53c04682ff06ca 0x1e3c4c886e308ee 0x2d043ca87510d62 0x1e6c369853f0306)) (q (w 0x275c007800113ee 0x94005803f0086 0x2d405d8041016e 0x2e0008017003a) (w 0x200ec0cb0029 0x3c005853500be 0x201c690804c807f 0x194405f88f70892))) (q (q (w 0xf5401f89470bbe 0x5c00382a3001e 0x74000800b005e 0x10616a8060807f) (w 0x32240c5856d0409 0x4424a85f113fe 0x1944162880711ee 0x1b741b38041128e)) (q (w 0x5c00383d503ba 0x2a8c1628b1e8087 0x1043b783e9088e 0x2c007853518ba) (w 0x400b8007007e 0x357c0408876808f 0x251c2ef8651088e 0x7742848043008e))))))) (q (q (q (q (q (q (w 0x3c0058535007e 0x400b80070546 0x42c4eb403f805e 0xfc0008017000e) (w 0x7bc06840438016 0xfc002844902be 0xa8c2ef800f0016 0x11e0008017000e)) (q (w 0x31f424c822719c1 0x275c2f28a091416 0x1ff418c846508e6 0x1c29a8043008e) (w 0xf542848001002e 0xfc00287cd115a 0x31f2021c00f0016 0x179400785350ae6))) (q (q (w 0x359a023c00b0002 0x11c06681a50666 0x1400a804310da 0x2c007850907aa) (w 0xbc0008017000e 0x8642d24005807e 0xd9c28483d518ba 0x1acc01785350dba)) (q (w 0x5c00280350f2e 0x3c01f800b0002 0x3c368801c800b 0x3a00ac00b000a) (w 0x77413a800b03d2 0x1400b8007002a 0x17942dd40158002 0x2c28580150002)))) (q (q (q (w 0x160d5800f000a 0x632005c017000d 0x3e13e827f04a6 0x2a00ac0830149) (w 0x1314000c001000a 0x5e26a8000800b 0xd61f583f300c9 0x201fc4d70001)) (q (w 0x1364000404386b6 0x1462a58000808f 0x202cc6490001 0x86c000405f9166) (w 0x16002825680c7 0x2015c02b0001 0x21400040678362 0x605c800080df))) (q (q (w 0xae1518d5f0055 0xd9c1f480e300c9 0x36c28e80090366 0x9402380170086) (w 0xac00180070016 0xd402c4009935e 0x18c00b804700a2 0x3232004c05f0012)) (q (w 0x1ff200bc04f0a72 0xba015c8ed1a6a 0x14e4676806b002e 0x5e23880030bca) (w 0x24f4336876b001d 0x240ca878f0f36 0xd657f8008801f 0xb0c5a381291651))))) (q (q (q (q (w 0x14ec2948227062a 0x317401085ad0112 0x242b980c907aa 0x1c1c3a087710f42) (w 0x283a010c0090a06 0x2644058842f0792 0xd8c24a8727128a 0x18401c40438012)) (q (w 0x14e402e40478012 0x11dc03d81ab022e 0x1b0a028c009009a 0x3c30b40599af2) (w 0xbdc06c818103ca 0x2dc0ca80590202 0x6ac05a80bb008a 0x24026847700a2))) (q (q (w 0xf5408d8002801f 0x141c0268477001e 0x32007c00900a2 0x6ac025800f0c16) (w 0x144283804d08ee 0x3e018800d8012 0x132018c9910069 0x273c0f380cb0152)) (q (w 0x201c0238003128e 0x140c1ea85ad0542 0x340178c5d0ae6 0x1acc16a8009001e) (w 0xd43d487a50d62 0xd61628011001e 0xc01e82210381 0x242828195100e)))) (q (q (q (w 0xd4004857305aa 0x3402a800f001a 0x271c3288046806b 0x1dba022c02f128e) (w 0xb1468b80110062 0xc02282210ae6 0xd416a88770012 0x3601b800d001e)) (q (w 0x3e4c480430e7d 0xc7c03680170055 0x5e026860b0356 0x34d403d800f1659) (w 0x6ac2f2831f029e 0x13423b800d051e 0x3c53c80b6801f 0x341478017139e))) (q (q (w 0x3e0068b9b0012 0xd1c3598215007d 0x27418084090e8a 0x24b400e8b4b08e2) (w 0x11c1ea8021139e 0x19445b288071182 0x3414781ab063e 0x345cd8009001e)) (q (w 0x141c0258052801f 0x182c23b802503ba 0x3400d802f0356 0x5e004800f009a) (w 0x7741fc804100e1 0x340078017004a 0xa3c03b400f8012 0x2c006c00d001e)))))) (q (q (q (q (w 0x1e00680068017 0x49c02d80830045 0x1d1c00f8a6901b2 0x5ec0c086711522) (w 0x29f454986f30dee 0x8740ad84771846 0x2401e80070006 0xbdc0e387ce801f)) (q (w 0x1bd454887090d66 0x2f9400a40178de6 0x2d401e81cd14fa 0x1c5c0ad86711786) (w 0x1c61186f31522 0x1bd4359804f0006 0xc05183f71846 0xec69d802f0a0e))) (q (q (w 0x240128079000e 0x1c2467d8188802b 0xcb415286f308c2 0x241ea803d02b6) (w 0xbc05180150072 0xc03c80991a76 0x94003803b07ee 0xa9c03385de802b)) (q (w 0x2d4283800e8037 0x5400184770092 0x1c01d801b005e 0x270c43a400f8012) (w 0x2424166801113a2 0xbc0128003000e 0x261a008c0090036 0x540ad8011002e)))) (q (q (q (w 0xbc01280030146 0x3c003803b0036 0x1bc00040118012 0x24240318b2712f2) (w 0x254014809f004a 0x6c017800f0022 0x6003803b002a 0x1a41af80130009)) (q (w 0x13e43ff836319f6 0x15c30b846108ca 0x1e44a289530e12 0x5c43b787710ee6) (w 0x8941fb853915b6 0x140c1ea80070006 0x160048001016e 0xb3401781330fe1))) (q (q (w 0x59c4a387ef001f 0xc003800b01ea 0x1440340118012 0x722000c0010022) (w 0x14e401687970d66 0x9c05b8225018a 0x2400380030002 0x3c0194005801a)) (q (w 0xc07a8167128e 0x1c00080270016 0x62001c00d0012 0x340008003000a) (w 0x5f135e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h36 h44 h48 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3954,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1149 7),(R (R Z2138 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨Z387,Z4054,Z387,Z387⟩,(R Z1367 u59 59),Z2362,Z3385⟩,⟨⟨Z594,Z4157,Z594,Z594⟩,Z1571,Z2651,Z3645⟩,⟨Z876,(R (R u36 Z1844 36) u44 44),Z2830,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,(R Z2167 u122 122),(R u94 Z3204 94)⟩,⟨⟨Z458,Z4074,Z458,Z458⟩,(R u90 Z1431 90),Z2420,Z3436⟩,⟨(R Z675 u30 30),Z1614,(R Z2748 u113 113),Z3712⟩,⟨Z947,(R u37 Z1906 37),Z2871,Z3882⟩⟩,⟨⟨⟨Z184,Z3994,Z184,Z184⟩,Z1224,(R Z2220 u123 123),(R Z3260 u123 123)⟩,⟨⟨Z500,Z4099,Z500,Z500⟩,Z1473,(R u57 Z2499 57),Z3508⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),Z2772,Z3759⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1973 7) 37),(R u57 Z2923 57),Z3909⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1274 121),Z2329,Z3324⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,(R u94 Z1550 94),Z2606,Z3579⟩,⟨Z790,Z1765,Z2798,Z3791⟩,⟨Z1076,(R u57 Z2070 57),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1172 71),(R (R Z2143 u44 44) u58 58),Z3155⟩,⟨⟨Z410,Z4059,Z410,Z410⟩,(R Z1391 u123 123),(R Z2377 u112 112),Z3395⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,Z1578,(R u36 Z2659 36),Z3654⟩,⟨(R Z885 u26 26),(R u37 (R Z1888 u5 5) 37),Z2834,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3979,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1199,(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u90 Z472 90),Z4082,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u124 (R u90 Z1436 90) 124),(R u48 Z2437 48),Z3445⟩,⟨(R u7 Z713 7),(R (R Z1630 u30 30) u64 64),Z2757,Z3718⟩,⟨Z964,(R u37 Z1911 37),Z2882,Z3886⟩⟩,⟨⟨⟨Z264,Z4000,Z264,Z264⟩,Z1229,(R u124 Z2259 124),Z3292⟩,⟨⟨Z514,Z4114,Z514,Z514⟩,(R u94 (R u90 Z1531 90) 94),(R Z2562 u58 58),Z3514⟩,⟨(R u48 Z765 48),(R u36 Z1723 36),Z2783,Z3763⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57),Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4039,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R u90 Z1315 90) 94),Z2335,Z3331⟩,⟨⟨(R Z568 u44 44),Z4135,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1556,Z2617,Z3610⟩,⟨Z811,(R Z1814 u100 100),Z2804,Z3823⟩,⟨(R Z1097 u30 30),(R u121 Z2093 121),(R u57 Z3111 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3964,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1183,Z2148,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4064,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u90 Z1422 90),(R u48 Z2385 48),Z3415⟩,⟨(R Z620 u5 5),Z1592,(R u37 Z2703 37),Z3661⟩,⟨Z922,(R u101 Z1892 101),Z2855,Z3874⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,Z1203,Z2197,(R Z3237 u59 59)⟩,⟨⟨Z479,Z4087,Z479,Z479⟩,(R u124 Z1440 124),(R u48 (R Z2457 u44 44) 48),Z3458⟩,⟨(R u7 Z720 7),Z1637,Z2764,Z3724⟩,⟨Z971,(R u101 Z1932 101),Z2887,Z3898⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4007,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1250 57),(R u37 Z2278 37),(R u124 Z3303 124)⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R u94 (R u90 Z1537 90) 94),(R Z2567 u58 58),Z3531⟩,⟨Z772,(R u36 Z1728 36),Z2790,Z3778⟩,⟨Z1025,(R u48 Z2025 48),(R u121 Z2941 121),Z3923⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4044,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u48 Z2342 48),Z3339⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4141,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1560,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3615⟩,⟨(R u1 Z825 1),(R u36 Z1830 36),Z2808,Z3827⟩,⟨(R u94 Z1104 94),(R u121 Z2106 121),(R u57 Z3118 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3969,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,Z2156,Z3186⟩,⟨⟨Z444,Z4069,Z444,Z444⟩,(R u124 Z1427 124),(R u48 Z2392 48),Z3427⟩,⟨Z652,Z1598,(R u37 Z2719 37),Z3670⟩,⟨Z935,(R u101 Z1899 101),Z2862,Z3878⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3989,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1217,Z2203,Z3246⟩,⟨⟨Z493,Z4093,Z493,Z493⟩,(R Z1468 u30 30),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3495⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2768,Z3754⟩,⟨Z982,(R u101 Z1939 101),(R Z2908 u116 116),Z3905⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2299,Z3319⟩,⟨⟨Z540,Z4124,Z540,Z540⟩,(R u94 (R u90 Z1543 90) 94),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3574⟩,⟨(R u48 Z776 48),Z1737,Z2794,Z3784⟩,⟨Z1038,(R u36 Z2030 36),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z3929⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4049,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1363 u28 28) u59 59),Z2346,Z3373⟩,⟨⟨Z577,Z4146,Z577,Z577⟩,Z1565,(R (R Z2645 u116 116) u123 123),Z3619⟩,⟨(R (R Z859 u82 82) u113 113),(R (R u36 Z1839 36) u44 44),Z2817,Z3831⟩,⟨(R u7 Z1139 7),Z2122,(R u121 Z3136 121),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1163 71),(R (R Z2140 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u1 Z389 1),Z4055,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1384,Z2372,Z3386⟩,⟨⟨Z595,Z4158,Z595,Z595⟩,Z1572,(R u36 Z2653 36),Z3651⟩,⟨Z877,(R u37 Z1873 37),Z2831,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3975,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1196,(R Z2168 u122 122),(R Z3205 u122 122)⟩,⟨⟨(R Z461 u26 26),Z4075,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u124 (R u90 Z1433 90) 124),Z2427,Z3437⟩,⟨(R Z678 u30 30),(R (R Z1627 u28 28) u30 30),Z2753,Z3713⟩,⟨Z948,(R u37 Z1907 37),Z2875,Z3883⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3995,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1225,(R Z2221 u123 123),(R Z3262 u123 123)⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1499,(R u57 Z2503 57),Z3509⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),Z2773,Z3760⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3910⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4035,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1276 121),(R u48 Z2330 48),Z3325⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1553,Z2613,Z3589⟩,⟨Z796,(R u36 Z1773 36),Z2799,Z3792⟩,⟨Z1088,(R u57 Z2074 57),Z3105,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3960,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),Z2144,Z3158⟩,⟨⟨(R u65 Z415 65),Z4060,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1392 u123 123),(R Z2379 u112 112),Z3397⟩,⟨⟨Z602,Z4164,Z602,Z602⟩,Z1579,Z2660,Z3656⟩,⟨Z917,(R u101 Z1889 101),Z2837,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3980,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1200,(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,Z1437,(R u48 Z2439 48),Z3446⟩,⟨(R u7 Z714 7),(R (R Z1631 u28 28) u64 64),Z2758,Z3719⟩,⟨Z966,(R u37 Z1912 37),(R Z2883 u64 64),Z3895⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4001,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1232,(R u124 Z2265 124),(R u124 Z3295 124)⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,(R u94 (R u90 Z1532 90) 94),(R Z2563 u58 58),Z3515⟩,⟨(R u48 Z768 48),(R u36 Z1724 36),Z2784,Z3764⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57),Z3920⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4040,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1317 90),Z2339,Z3333⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4136,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1557,(R Z2618 u59 59),Z3612⟩,⟨(R u1 Z814 1),(R u36 Z1819 36),Z2805,Z3824⟩,⟨(R Z1098 u30 30),(R u121 Z2096 121),(R u57 Z3112 57),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3965,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1184,Z2150,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4065,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u90 Z1423 90),(R u48 Z2386 48),Z3417⟩,⟨(R Z621 u5 5),Z1594,(R u37 Z2710 37),Z3663⟩,⟨Z924,(R u101 Z1895 101),Z2856,Z3875⟩⟩,⟨⟨⟨Z155,Z3985,Z155,Z155⟩,Z1205,Z2198,Z3239⟩,⟨⟨(R u90 Z482 90),Z4088,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1447,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3467⟩,⟨(R u7 Z723 7),Z1641,Z2765,Z3733⟩,⟨Z973,(R u101 Z1934 101),Z2900,Z3899⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4008,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1251 57),(R u37 Z2285 37),(R u124 Z3308 124)⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R u94 (R u90 Z1538 90) 94),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3534⟩,⟨(R u48 Z773 48),Z1729,Z2791,Z3780⟩,⟨Z1028,(R u48 Z2026 48),(R u121 Z2944 121),Z3924⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4045,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1341,(R u48 Z2343 48),Z3353⟩,⟨⟨Z574,Z4142,Z574,Z574⟩,Z1562,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3616⟩,⟨Z833,(R u36 Z1831 36),Z2811,Z3828⟩,⟨(R u94 Z1117 94),(R u121 Z2109 121),(R u57 Z3123 57),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3970,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1191,Z2158,(R u94 Z3188 94)⟩,⟨⟨Z451,Z4070,Z451,Z451⟩,Z1428,Z2394,Z3432⟩,⟨Z653,Z1600,Z2722,Z3707⟩,⟨Z938,(R u101 Z1901 101),Z2863,Z3879⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3990,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1219,Z2205,Z3247⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,(R Z1469 u30 30),(R u57 Z2490 57),Z3501⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2769,Z3756⟩,⟨(R Z991 u28 28),Z1958,Z2909,Z3906⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4013,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2304 101),Z3321⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,(R u94 (R u90 Z1544 90) 94),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3575⟩,⟨(R u48 Z777 48),Z1755,Z2795,Z3786⟩,⟨(R Z1046 u5 5),(R u48 Z2031 48),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z3930⟩⟩,⟨⟨⟨Z360,Z4050,Z360,Z360⟩,(R (R Z1364 u28 28) u59 59),Z2348,Z3375⟩,⟨⟨Z581,Z4153,Z581,Z581⟩,Z1566,(R (R Z2646 u113 113) u123 123),Z3620⟩,⟨Z865,(R (R u36 Z1840 36) u44 44),Z2821,Z3832⟩,⟨(R u7 Z1141 7),Z2124,(R u121 Z3137 121),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1165 71),(R (R Z2141 u44 44) u58 58),(R u121 Z3149 121)⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1389 u123 123),Z2373,Z3388⟩,⟨⟨Z596,Z4160,Z596,Z596⟩,Z1574,Z2654,Z3652⟩,⟨Z880,(R u37 Z1879 37),Z2832,Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3976,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,(R Z2169 u122 122),Z3211⟩,⟨⟨(R Z465 u26 26),Z4077,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u90 Z1434 90),(R Z2430 u112 112),Z3439⟩,⟨Z705,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2754,Z3715⟩,⟨Z952,(R u37 Z1908 37),(R Z2880 u64 64),Z3884⟩⟩,⟨⟨⟨Z259,Z3997,Z259,Z259⟩,Z1226,(R Z2222 u123 123),(R Z3263 u123 123)⟩,⟨⟨Z509,Z4101,Z509,Z509⟩,(R u94 (R u90 Z1527 90) 94),Z2541,Z3510⟩,⟨Z761,(R u101 (R u65 Z1703 65) 101),Z2780,Z3761⟩,⟨Z1001,(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4036,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),(R u48 Z2332 48),Z3327⟩,⟨⟨Z551,Z4132,Z551,Z551⟩,Z1554,(R Z2615 u59 59),Z3591⟩,⟨Z801,Z1791,Z2801,Z3801⟩,⟨Z1089,(R u57 Z2076 57),(R u57 Z3106 57),Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3961,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u71 Z1175 71),Z2145,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4061,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1393 u123 123),Z2382,Z3401⟩,⟨⟨Z605,Z4167,Z605,Z605⟩,Z1584,(R u36 Z2663 36),Z3658⟩,⟨Z919,(R u101 Z1890 101),Z2841,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1201,(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u90 Z476 90),Z4085,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u124 Z1438 124),(R u48 Z2450 48),Z3449⟩,⟨(R u7 Z716 7),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2760,Z3721⟩,⟨Z969,(R u37 Z1913 37),(R Z2884 u64 64),Z3896⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4002,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1235,(R (R Z2271 u100 100) u112 112),(R u124 Z3297 124)⟩,⟨⟨Z519,Z4116,Z519,Z519⟩,(R u94 (R u90 Z1533 90) 94),(R Z2565 u58 58),Z3525⟩,⟨Z770,(R u36 Z1726 36),Z2786,Z3775⟩,⟨(R Z1021 u116 116),Z2011,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3921⟩⟩,⟨⟨⟨Z334,Z4041,Z334,Z334⟩,(R u94 (R u90 Z1320 90) 94),(R u48 Z2340 48),Z3335⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4138,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1558,(R Z2619 u59 59),Z3613⟩,⟨(R u1 Z817 1),(R u36 Z1822 36),Z2806,Z3825⟩,⟨(R Z1101 u30 30),(R u121 Z2100 121),(R u57 Z3116 57),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3966,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1186,Z2152,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,(R u124 (R u90 Z1424 90) 124),(R u48 Z2388 48),Z3424⟩,⟨(R Z623 u5 5),Z1595,(R u37 Z2712 37),Z3665⟩,⟨Z926,(R u101 Z1896 101),Z2858,Z3876⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3986,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1212,Z2200,Z3240⟩,⟨⟨(R u90 Z485 90),Z4091,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1459,(R (R u48 Z2459 48) u64 64),Z3469⟩,⟨(R u7 Z725 7),(R u94 Z1647 94),Z2766,Z3752⟩,⟨Z976,(R u101 Z1936 101),(R Z2906 u116 116),Z3900⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4009,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1253 57),(R u37 Z2291 37),(R Z3314 u112 112)⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,(R u94 (R u90 Z1539 90) 94),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3545⟩,⟨(R u48 Z774 48),Z1730,Z2792,Z3782⟩,⟨Z1030,(R u48 (R u36 Z2028 36) 48),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3927⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4046,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1352,(R u48 Z2344 48),Z3359⟩,⟨⟨Z575,Z4143,Z575,Z575⟩,Z1563,(R (R Z2643 u113 113) u116 116),Z3617⟩,⟨(R u65 Z849 65),(R u36 Z1834 36),Z2813,Z3829⟩,⟨(R u7 Z1135 7),Z2112,(R u57 Z3124 57),Z3946⟩⟩⟩,⟨⟨⟨⟨Z61,Z3971,Z61,Z61⟩,Z1193,(R Z2164 u122 122),Z3198⟩,⟨⟨Z453,Z4071,Z453,Z453⟩,(R u124 Z1429 124),Z2401,Z3433⟩,⟨Z659,Z1603,(R u101 Z2729 101),Z3708⟩,⟨Z940,(R u101 (R Z1904 u69 69) 101),Z2866,Z3880⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3991,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1220,(R Z2217 u123 123),(R Z3258 u123 123)⟩,⟨⟨Z497,Z4095,Z497,Z497⟩,(R Z1470 u30 30),(R u57 Z2493 57),Z3503⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),Z2770,Z3757⟩,⟨(R Z992 u28 28),(R u37 (R u7 Z1962 7) 37),(R Z2910 u116 116),Z3907⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4015,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2310 101),Z3322⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,(R u94 (R u90 Z1545 90) 94),Z2594,Z3577⟩,⟨(R u48 Z778 48),(R (R Z1760 u66 66) u100 100),Z2796,Z3787⟩,⟨Z1058,Z2064,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z3931⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1365 u28 28) u59 59),Z2349,Z3382⟩,⟨⟨Z587,Z4154,Z587,Z587⟩,Z1568,Z2648,Z3635⟩,⟨Z868,(R (R u36 Z1842 36) u44 44),Z2824,Z3833⟩,⟨(R u7 Z1145 7),Z2126,(R u121 Z3138 121),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1167 71),(R Z2142 u58 58),(R u121 Z3150 121)⟩,⟨⟨(R u1 Z405 1),Z4057,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1390 u123 123),Z2374,Z3390⟩,⟨⟨Z597,Z4161,Z597,Z597⟩,Z1577,(R u36 Z2657 36),Z3653⟩,⟨Z883,(R u37 Z1880 37),Z2833,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3978,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1198,Z2170,Z3231⟩,⟨⟨(R u90 Z469 90),Z4078,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u124 (R u90 Z1435 90) 124),(R Z2432 u112 112),Z3443⟩,⟨(R u7 Z710 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2755,Z3716⟩,⟨Z958,(R u37 Z1909 37),(R Z2881 u64 64),Z3885⟩⟩,⟨⟨⟨Z261,Z3998,Z261,Z261⟩,Z1228,(R u124 Z2252 124),(R u124 Z3291 124)⟩,⟨⟨Z512,Z4102,Z512,Z512⟩,(R u94 Z1528 94),Z2560,Z3512⟩,⟨Z764,Z1712,Z2781,Z3762⟩,⟨(R Z1017 u82 82),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z3914⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4037,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),(R u48 Z2333 48),Z3328⟩,⟨⟨Z557,Z4134,Z557,Z557⟩,Z1555,(R Z2616 u59 59),Z3596⟩,⟨(R Z808 u112 112),(R Z1813 u100 100),Z2803,Z3820⟩,⟨Z1092,(R u57 Z2080 57),(R u57 Z3110 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1182,Z2147,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),Z4063,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u90 Z1421 90),(R u48 Z2383 48),Z3413⟩,⟨Z609,Z1585,(R u36 Z2666 36),Z3660⟩,⟨Z921,(R u101 Z1891 101),Z2843,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1202,(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u90 Z478 90),Z4086,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u124 Z1439 124),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3452⟩,⟨(R u7 Z719 7),(R u94 Z1634 94),Z2762,Z3722⟩,⟨Z970,(R u37 Z1915 37),(R Z2885 u64 64),Z3897⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4004,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1248 57),Z2276,(R u124 Z3301 124)⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R u94 Z1534 94),(R Z2566 u58 58),Z3528⟩,⟨(R u48 Z771 48),(R u36 Z1727 36),Z2788,Z3776⟩,⟨(R (R Z1022 u82 82) u116 116),(R u48 (R u36 Z2022 36) 48),(R u121 Z2940 121),Z3922⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4042,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u94 (R u90 Z1326 90) 94),(R u48 Z2341 48),Z3338⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4139,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1559,(R Z2620 u59 59),Z3614⟩,⟨(R u1 Z823 1),(R u36 Z1825 36),Z2807,Z3826⟩,⟨(R Z1102 u30 30),(R u121 Z2102 121),(R u57 Z3117 57),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3967,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1187,Z2154,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z441,Z4068,Z441,Z441⟩,Z1425,(R u48 Z2389 48),Z3425⟩,⟨(R Z625 u5 5),Z1597,(R u37 Z2716 37),Z3666⟩,⟨Z932,(R u101 Z1898 101),Z2859,Z3877⟩⟩,⟨⟨⟨Z158,Z3988,Z158,Z158⟩,Z1213,Z2201,Z3241⟩,⟨⟨(R Z488 u66 66),Z4092,(R Z488 u66 66),(R Z488 u66 66)⟩,Z1463,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3477⟩,⟨Z728,Z1657,Z2767,Z3753⟩,⟨Z977,(R u101 Z1937 101),(R Z2907 u116 116),Z3902⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1254 57),(R u37 Z2294 37),Z3318⟩,⟨⟨Z538,Z4123,Z538,Z538⟩,(R u94 Z1542 94),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3572⟩,⟨Z775,Z1732,Z2793,Z3783⟩,⟨Z1032,(R u48 (R u36 Z2029 36) 48),(R u124 Z3097 124),Z3928⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4048,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1358,(R u48 Z2345 48),Z3372⟩,⟨⟨Z576,Z4145,Z576,Z576⟩,Z1564,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3618⟩,⟨(R u65 Z851 65),(R u36 Z1837 36),Z2815,Z3830⟩,⟨(R u7 Z1137 7),Z2117,(R u121 Z3132 121),Z3947⟩⟩⟩,⟨⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z1194,(R Z2166 u122 122),(R u94 Z3200 94)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u124 Z1430 124),Z2408,Z3434⟩,⟨Z670,Z1606,(R u101 Z2740 101),Z3710⟩,⟨Z945,Z1905,Z2869,Z3881⟩⟩,⟨⟨⟨Z162,Z3993,Z162,Z162⟩,Z1221,(R Z2219 u123 123),(R Z3259 u123 123)⟩,⟨⟨Z499,Z4096,Z499,Z499⟩,(R Z1471 u30 30),(R u57 Z2497 57),Z3506⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),Z2771,Z3758⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1971 7) 37),(R Z2911 u116 116),Z3908⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4016,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2320 101),Z3323⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,(R u94 Z1546 94),Z2601,Z3578⟩,⟨Z779,(R (R Z1761 u66 66) u100 100),Z2797,Z3789⟩,⟨(R Z1073 u69 69),(R u57 Z2067 57),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3932⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4052,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1366 u28 28) u59 59),Z2361,Z3384⟩,⟨⟨Z593,Z4156,Z593,Z593⟩,Z1569,(R u36 Z2650 36),Z3641⟩,⟨Z871,(R (R u36 Z1843 36) u44 44),Z2829,Z3835⟩,⟨(R u7 Z1148 7),Z2135,(R u121 Z3142 121),Z3952⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
