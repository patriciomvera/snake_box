import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (lf 286725) (lf 12148056197) (lf 5167947789) (lf 3277077)) (node (lf 918820095555379332) (lf 12819226791) (lf 9076798002144061571270) (lf 10469212167)) (node (lf 84023517438318590189256710) (lf 9076653869361651925158) (lf 17248821457) (lf 12885426216)) (node (lf 14966595743) (lf 141300197744825) (lf 16510501042) (lf 14362001475))) (node (node (lf 1409359877) (lf 216195324652584968) (lf 1827023) (lf 3309863)) (node (lf 1140957193) (lf 3288670225) (lf 549490837693284378) (lf 1105992)) (node (lf 13745439023113) (lf 12752142506) (lf 7449960547) (lf 11543314476)) (node (lf 53328528777241) (lf 811075) (lf 8523833435) (lf 14228774996))) (node (node (lf 73735) (lf 1053937981860438178) (lf 6107619411) (lf 3227975)) (node (lf 3422740499) (lf 12148170915) (lf 1745101) (lf 94568200896536)) (node (lf 1269787) (lf 69823350956087) (lf 15906480301) (lf 117659824472116)) (node (lf 106113677893785) (lf 12027628456416746422278) (lf 1153061708313116862) (lf 15033368672))) (node (node (lf 79790579942186610048679940) (lf 1062946280693907596) (lf 14295916741) (lf 3309923)) (node (lf 29138736029701) (lf 12349513906) (lf 140202833862875) (lf 98966515908636)) (node (lf 88521223397517) (lf 140200686117023) (lf 7382859856) (lf 13087801408)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 3350935) (lf 11476983971)))) (node (node (node (lf 1106053) (lf 30239321546787) (lf 1679557) (lf 3277079)) (node (lf 9961593105864873607174) (lf 35737416622125) (lf 9076798002144061472918) (lf 11543085063)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 1594332548849745954) (lf 647208)) (node (lf 12819095703) (lf 141300197695649) (lf 8121147447) (lf 983107))) (node (node (lf 4630618117) (lf 26391030824968) (lf 5436448841) (lf 3195197)) (node (lf 5435957257) (lf 106114751766673) (lf 14967070875) (lf 14227767303)) (node (lf 13745371906056) (lf 104465551409306) (lf 15906726059) (lf 117659287601196)) (node (lf 35736342700049) (lf 1613893) (lf 2089087) (lf 15034081376))) (node (node (lf 1122439) (lf 59927477723173) (lf 14295916691) (lf 3162443)) (node (lf 14161207443) (lf 12282388627) (lf 1008926177527169180) (lf 10201096216)) (node (lf 14698127515) (lf 69823216672799) (lf 7449960495) (lf 105565330604086)) (node (lf 106113677861009) (lf 40136939708425) (lf 141304358772929) (lf 106113677861009))) (node (node (lf 79174032212100) (lf 3288719399) (lf 531476438915366982) (lf 3244399)) (node (lf 46731190509573) (lf 1499191) (lf 8265145767599913156766) (lf 13087506460)) (node (lf 1302559) (lf 17114325167) (lf 1007735) (lf 116561118134336)) (node (lf 29139809902627) (lf 1925325) (lf 3326217) (lf 29139809902627)))) (node (node (node (lf 1204359) (lf 10846928735012546469894) (lf 15906480269) (lf 3178785)) (node (lf 1695889) (lf 4362477615) (lf 123709622509721) (lf 12214255623)) (node (lf 118209782161559) (lf 106115288703129) (lf 1958055) (lf 15033172008)) (node (lf 18144022470681) (lf 1153027620231119008) (lf 13798732086666477617206) (lf 647240))) (node (node (lf 2508919334607006007301) (lf 1342130966160039970) (lf 53331750363153) (lf 3326269)) (node (lf 9731940489) (lf 1466419) (lf 1794261) (lf 15033171975)) (node (lf 119309428007063) (lf 33538661785629) (lf 7315742765) (lf 100067638165556)) (node (lf 87045020344130017658339344) (lf 46734412128261) (lf 572024230805094462) (lf 17047347326))) (node (node (lf 1122313) (lf 3984766962290204639244) (lf 8043744303020015894674) (lf 3342667)) (node (lf 29138736029715) (lf 29140480991253) (lf 69825498701911) (lf 13892780056)) (node (lf 981871590655615122) (lf 12953575607) (lf 17114718443) (lf 12214460470)) (node (lf 1335331) (lf 40136872591368) (lf 3187075) (lf 1335331))) (node (node (lf 9887797121270329483268) (lf 4228243495) (lf 122610110882003) (lf 3211639)) (node (lf 83418980732527781374738436) (lf 279253416822489110) (lf 6510329936) (lf 116558702215196)) (node (lf 2080595991) (lf 35738356260913) (lf 1007699) (lf 139650862661696)) (node (lf 29139809902597) (lf 1925315) (lf 3162383) (lf 29139809902597)))) (node (node (node (lf 1597603) (lf 819750800901554310) (lf 778319) (lf 3326241)) (node (lf 1695903) (lf 4362477613) (lf 123159866671256) (lf 1597447)) (node (lf 7895918115861830975622) (lf 105565532881048) (lf 1925227) (lf 100067101294636)) (node (lf 53328528793625) (lf 1597507) (lf 2023639) (lf 15033172040))) (node (node (lf 11074117765) (lf 129204227498147) (lf 1728595) (lf 3178821)) (node (lf 7674638256168252833928) (lf 3691405347) (lf 15101239453) (lf 17046683655)) (node (lf 972878685320454294) (lf 11658630518499183001628) (lf 15906726061) (lf 12080185396)) (node (lf 106113677910173) (lf 13758931077) (lf 141304358887615) (lf 139652204838996))) (node (node (lf 22541666230281) (lf 95119232770189) (lf 46734747664404) (lf 3211615)) (node (lf 46732801122323) (lf 29140413874196) (lf 69825364418591) (lf 10201530392)) (node (lf 144131132739452940) (lf 106115691372719) (lf 1144045712696787118) (lf 123157516910646)) (node (lf 6644097059) (lf 745549) (lf 3260675) (lf 6644097059))) (node (node (lf 112710479126669) (lf 16040468655) (lf 135804250415255) (lf 3277179)) (node (lf 47832447000599) (lf 531458844581478422) (lf 6510215200) (lf 139648446742556)) (node (lf 6375858207) (lf 35738289143856) (lf 549504032302579762) (lf 1597519)) (node (lf 12148056227) (lf 5436448837) (lf 3293455) (lf 12148056227))))) (node (node (node (node (lf 286727) (lf 810742502000967812) (lf 7315496973) (lf 3162391)) (node (lf 918828891648401540) (lf 16040583343) (lf 8191327264458147414166) (lf 10470088732)) (node (lf 84023517546404981246148614) (lf 9076653869361651925142) (lf 17248821409) (lf 548904)) (node (lf 10671579287) (lf 141300197744817) (lf 2023543) (lf 14362894422))) (node (node (lf 2483101701) (lf 26391030841380) (lf 1958095) (lf 3244331)) (node (lf 5435957261) (lf 4362477585) (lf 1827035) (lf 1695751)) (node (lf 18143619768329) (lf 12752142490) (lf 8255299691) (lf 11543371820)) (node (lf 35736342732817) (lf 1614019) (lf 1702429936633856090) (lf 14362001487))) (node (node (lf 188423) (lf 1417261) (lf 5839151123) (lf 3260743)) (node (lf 3025491222364862709779) (lf 12148170899) (lf 14295867549) (lf 98966247473176)) (node (lf 1270064574955216914) (lf 69823350956079) (lf 15906480301) (lf 123157382692916)) (node (lf 123705863938201) (lf 12027664488512300269574) (lf 1148553160883421374) (lf 139653010145376))) (node (node (lf 79791760533807327459983364) (lf 1062944631225090188) (lf 14564368581) (lf 3178861)) (node (lf 46730922074117) (lf 101167217918116) (lf 140202833862871) (lf 100066027552796)) (node (lf 10805813403) (lf 12819292335) (lf 7382859824) (lf 12885491776)) (node (lf 801734203301724323) (lf 1695949) (lf 3178761) (lf 801734203301724323)))) (node (node (node (lf 1204357) (lf 30239724216359) (lf 13758931085) (lf 3326231)) (node (lf 1187975) (lf 3288719405) (lf 9076798001593970114710) (lf 11543830572)) (node (lf 118207768879251) (lf 106115288719541) (lf 1613989) (lf 1695784)) (node (lf 14966579351) (lf 141300197630113) (lf 8523800663) (lf 1597560))) (node (node (lf 2483200005) (lf 1400875) (lf 6510223437) (lf 3244349)) (node (lf 3288604689) (lf 105564995961004) (lf 14698569883) (lf 14228185172)) (node (lf 17593863946248) (lf 35738221977645) (lf 16040943787) (lf 123156845821996)) (node (lf 53328528744465) (lf 46734412161093) (lf 69827243663423) (lf 983119))) (node (node (lf 1237127) (lf 2213825486369090469900) (lf 14698602707) (lf 3195211)) (node (lf 12013756563) (lf 1466531) (lf 1826911) (lf 13087473688)) (node (lf 10671579283) (lf 11732417495893667069982) (lf 8523735087) (lf 12214362166)) (node (lf 123705863905425) (lf 44535120453641) (lf 17248821441) (lf 123705863905425))) (node (node (lf 24740957888517) (lf 4228259887) (lf 531476438915366934) (lf 3285391)) (node (lf 46732801187861) (lf 34638307680295) (lf 9371954918371161129118) (lf 10469572636)) (node (lf 2214846487) (lf 17114325151) (lf 974947) (lf 117660629778496)) (node (lf 29140078338083) (lf 1794255) (lf 3178765) (lf 29140078338083)))) (node (node (node (lf 1335431) (lf 10846928735012479320070) (lf 1695823) (lf 3211553)) (node (lf 1302663) (lf 35737416605737) (lf 123709622493337) (lf 12214919222)) (node (lf 118209782145171) (lf 105565532897460) (lf 1630375) (lf 983080)) (node (lf 35736342749213) (lf 1153027620231053472) (lf 2089207) (lf 1695816))) (node (node (lf 9463472261) (lf 96218878664867) (lf 6510223377) (lf 3244351)) (node (lf 10805715081) (lf 3691421747) (lf 14698586269) (lf 15033491552)) (node (lf 119309428072601) (lf 1423172670715232284) (lf 7315497005) (lf 105565196386356)) (node (lf 87046200935750735069642768) (lf 11953832472922519257092) (lf 572024230804963390) (lf 117661971955796))) (node (node (lf 22541666164741) (lf 97318390292645) (lf 1744981) (lf 3178833)) (node (lf 46730922074131) (lf 33538661720085) (lf 53332690001951) (lf 116558433779736)) (node (lf 1286173) (lf 12953575599) (lf 16040943791) (lf 13893025846)) (node (lf 2617548835) (lf 43985364631560) (lf 3195139) (lf 2617548835))) (node (node (lf 86321394720901) (lf 7449468967) (lf 119311441748167) (lf 3252619)) (node (lf 1237015) (lf 531458844581576742) (lf 6510329888) (lf 117658213859356)) (node (lf 6375596059) (lf 35738356260897) (lf 1007667) (lf 589891)) (node (lf 29140078338053) (lf 1925339) (lf 3211535) (lf 29140078338053)))) (node (node (node (lf 873787397950718084) (lf 26940786663461) (lf 909391) (lf 3211559)) (node (lf 1695919) (lf 3288702993) (lf 1794139) (lf 1105987)) (node (lf 7896026205551422750854) (lf 12819259547) (lf 7449976939) (lf 105564659515436)) (node (lf 53330676293663) (lf 565315) (lf 2023607) (lf 983112))) (node (node (lf 13221601413) (lf 15772000427) (lf 5839167571) (lf 3195205)) (node (lf 1204243) (lf 3691405331) (lf 1843405) (lf 17046757502)) (node (lf 972878684850667656) (lf 1564735) (lf 15906726061) (lf 12080242740)) (node (lf 106113677910169) (lf 14295801989) (lf 1153061708850118878) (lf 123159664394326))) (node (node (lf 40133852274697) (lf 130303739125925) (lf 46734747664404) (lf 3277151)) (node (lf 15944596496389) (lf 32988905898004) (lf 105784551419033653416149022) (lf 139648178307096)) (node (lf 270233571774644244) (lf 106115691372703) (lf 7449976913) (lf 12214796342)) (node (lf 3615787041520735256611) (lf 745539) (lf 3285391) (lf 3615787041520735256611))) (node (node (lf 95118293049477) (lf 11745452199) (lf 122609976631495) (lf 3342715)) (node (lf 47832446984211) (lf 105015777091751) (lf 17248821471) (lf 11543085096)) (node (lf 3468267126628559306774) (lf 35738289143840) (lf 2023635) (lf 1695939)) (node (lf 99517413499013) (lf 7315529805) (lf 3326223) (lf 99517413499013))))) (node (node (node (node (lf 286739) (lf 1368103) (lf 486432745389064204) (lf 3211543)) (node (lf 918828892453707908) (lf 1450033) (lf 9076798002144061571222) (lf 327687)) (node (lf 84023517546408279781031942) (lf 9076626847213796245654) (lf 9445746397715736690848) (lf 1597480)) (node (lf 12819095707) (lf 141300197744801) (lf 8523817079) (lf 15033172035))) (node (node (lf 4630585349) (lf 22542538801160) (lf 1712209) (lf 3309867)) (node (lf 2214731785) (lf 91880723694654925561987088) (lf 1794259) (lf 1105999)) (node (lf 18143619751945) (lf 12752076954) (lf 4501501009324950700074) (lf 13892943916)) (node (lf 53328528777233) (lf 1630403) (lf 2105581) (lf 14362992726))) (node (node (lf 319495) (lf 26941055082509) (lf 14430150867) (lf 3293511)) (node (lf 10403111059) (lf 1499315) (lf 1745053) (lf 100065759117336)) (node (lf 10671595675) (lf 69823350956063) (lf 1957999) (lf 12080578612)) (node (lf 106113677893777) (lf 963883583311200390) (lf 17249067233) (lf 17046683768))) (node (node (lf 79791760605864921497911300) (lf 1062946280693858444) (lf 118761551708356) (lf 3195245)) (node (lf 46732801155093) (lf 12148162724) (lf 140202699612375) (lf 105563585773596)) (node (lf 10537361549) (lf 12819292319) (lf 7382630448) (lf 12885549120)) (node (lf 1351717) (lf 1679555) (lf 3211529) (lf 1351717)))) (node (node (node (lf 1335429) (lf 30239724199971) (lf 1941709) (lf 3244315)) (node (lf 1302673) (lf 35737416622121) (lf 123709622509781) (lf 12080021511)) (node (lf 100615985504407) (lf 101717107974297) (lf 15839297700) (lf 14227767336)) (node (lf 14966841503) (lf 869299194036617376) (lf 8523800631) (lf 17046683715))) (node (node (lf 4630683653) (lf 58826892337187) (lf 53331750395921) (lf 3277117)) (node (lf 5436088337) (lf 97318457409680) (lf 1843419) (lf 14362001415)) (node (lf 17593863929864) (lf 35738221977629) (lf 130857723322538) (lf 11543707692)) (node (lf 53330676293657) (lf 42336097181701) (lf 69826975227967) (lf 1695864))) (node (node (lf 1368199) (lf 3984766962290204688420) (lf 14430134419) (lf 3244363)) (node (lf 14161240211) (lf 1466515) (lf 53332690034775) (lf 10201137176)) (node (lf 14698143899) (lf 11732696719620923834398) (lf 69826438324271) (lf 13087719478)) (node (lf 123708011454617) (lf 44535120437257) (lf 141304291655872) (lf 123708011454617))) (node (node (lf 42334217805837) (lf 7449485359) (lf 531472590289027094) (lf 3309935)) (node (lf 46732801122309) (lf 34638307680279) (lf 1843297) (lf 10469629980)) (node (lf 4228128799) (lf 9371810785588483047582) (lf 974931) (lf 123158187999296)) (node (lf 29140078370853) (lf 1925327) (lf 3195149) (lf 29140078370853)))) (node (node (node (lf 1335443) (lf 12282290339) (lf 663631) (lf 3244321)) (node (lf 1433735) (lf 3288703017) (lf 123159866687700) (lf 12885426183)) (node (lf 118209782210711) (lf 101717040857240) (lf 16040648871) (lf 17046683688)) (node (lf 53328528793629) (lf 9445602264933327044768) (lf 17114783959) (lf 14227767368))) (node (node (lf 11074084997) (lf 11745468587) (lf 101553310987325458780586000) (lf 3277119)) (node (lf 11879456905) (lf 3557187619) (lf 1794205) (lf 983047)) (node (lf 828750302635278472) (lf 1423172670715166748) (lf 1639370194860736556) (lf 12080144436)) (node (lf 87046201075363972919820304) (lf 11953868503918561476612) (lf 572024230268092478) (lf 123159530176596))) (node (node (lf 40133852209157) (lf 97318390292621) (lf 5704925252) (lf 3211601)) (node (lf 29139004465171) (lf 32988906012708) (lf 69825498701855) (lf 117657945423896)) (node (lf 18143888187405) (lf 12953575583) (lf 140203773485231) (lf 116560447045686)) (node (lf 6644080675) (lf 43985364615176) (lf 3227907) (lf 6644080675))) (node (node (lf 95117487743109) (lf 7449600047) (lf 119311441748119) (lf 3187075)) (node (lf 30238247673875) (lf 531458844581576726) (lf 53332622835744) (lf 123155772080156)) (node (lf 4228112407) (lf 35738356162593) (lf 811091) (lf 1597512)) (node (lf 99517413499043) (lf 1053962173398220994) (lf 3244303) (lf 99517413499043)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 1712335) (lf 3227943)) (node (lf 927837191354318982) (lf 35737416572945) (lf 8255168603) (lf 1597575)) (node (lf 1253401) (lf 12819194011) (lf 8255283307) (lf 11543273516)) (node (lf 18143888220177) (lf 581699) (lf 16577650871) (lf 17046683720))) (node (node (lf 882795696314450053) (lf 15772016811) (lf 6107603027) (lf 3342661)) (node (lf 1543675923) (lf 12282405043) (lf 15101173917) (lf 85772107743256)) (node (lf 7969822190145161576584) (lf 35738356211759) (lf 1941709) (lf 13893009460)) (node (lf 123705863954585) (lf 954875284410613892) (lf 1153061708850118846) (lf 14362280022))) (node (node (lf 40134926016521) (lf 130303739076749) (lf 5704810516) (lf 3318163)) (node (lf 29139004497941) (lf 101716973740197) (lf 105785658228184424664121374) (lf 10469310492)) (node (lf 270233571774644236) (lf 140200686117047) (lf 7449747505) (lf 139650191573046)) (node (lf 11208532131) (lf 876611) (lf 3293443) (lf 11208532131))) (node (node (lf 112710479093893) (lf 12819226795) (lf 122609976631447) (lf 10200743943)) (node (lf 47832447049751) (lf 105015777091735) (lf 17248821465) (lf 12080021544)) (node (lf 10805829787) (lf 35738289045536) (lf 2023603) (lf 14227767363)) (node (lf 12148121765) (lf 5436448781) (lf 3178773) (lf 12148121765))))) (node (node (node (node (lf 9518817198302440767492) (lf 25841275035683) (lf 1712333) (lf 3227927)) (node (lf 385041) (lf 26941189365801) (lf 9076770979996205891734) (lf 1105960)) (node (lf 87421443301523) (lf 9076653869361651826838) (lf 7181459491) (lf 589864)) (node (lf 14966579355) (lf 141300197695665) (lf 8121147479) (lf 15033983072))) (node (node (lf 1409392645) (lf 26391030841352) (lf 53331750395977) (lf 3178801)) (node (lf 3288473609) (lf 106114751783085) (lf 1794203) (lf 1695879)) (node (lf 17593863946260) (lf 11946770586) (lf 16040960235) (lf 116559775957036)) (node (lf 53330676293661) (lf 1728707) (lf 2097388) (lf 15033172047))) (node (node (lf 581639) (lf 59927477755949) (lf 14698586323) (lf 3342663)) (node (lf 12013723795) (lf 12282388643) (lf 1679517) (lf 105563317338136)) (node (lf 10537361555) (lf 69823216672815) (lf 8523735147) (lf 139650057355316)) (node (lf 123708011454621) (lf 44535120453701) (lf 17249067201) (lf 123708011454621))) (node (node (lf 84122371432581) (lf 1433647) (lf 1761367) (lf 3162479)) (node (lf 29139004465157) (lf 12349513892) (lf 140202699579551) (lf 10469531676)) (node (lf 87971467575436) (lf 17114325175) (lf 7248412720) (lf 13893107776)) (node (lf 24741763391523) (lf 1794253) (lf 3227913) (lf 24741763391523)))) (node (node (node (lf 1597573) (lf 10846892702916925472774) (lf 1679501) (lf 3277083)) (node (lf 1433745) (lf 3288719401) (lf 119311441764505) (lf 12080701492)) (node (lf 118208171548823) (lf 106115288719513) (lf 1958087) (lf 14362001448)) (node (lf 1318945) (lf 1153027620231119024) (lf 7986667575) (lf 17047249022))) (node (node (lf 4630814725) (lf 1342097980676988962) (lf 6510223433) (lf 3309885)) (node (lf 5436219409) (lf 105564995944592) (lf 15101288605) (lf 14362402902)) (node (lf 119307817394327) (lf 35738221912093) (lf 1941613) (lf 139649520484396)) (node (lf 53330676293649) (lf 46734143692805) (lf 572024230805094494) (lf 17046683727))) (node (node (lf 1630343) (lf 3984712917445207425036) (lf 14698569875) (lf 3260747)) (node (lf 945853788618670227) (lf 1482805) (lf 69825498701915) (lf 10201194520)) (node (lf 14698111123) (lf 11732696719070564040734) (lf 13503584176538449985582) (lf 12214403126)) (node (lf 8265006124671624773776) (lf 43985364631620) (lf 3162371) (lf 8265006124671624773776))) (node (node (lf 9887797112474236461060) (lf 4228243499) (lf 531476438915268630) (lf 3342703)) (node (lf 83417800140907063963435012) (lf 34638307581975) (lf 53332689952801) (lf 13892812828)) (node (lf 6375612447) (lf 1581121) (lf 974899) (lf 12885884992)) (node (lf 24741763391493) (lf 1794243) (lf 3244301) (lf 24741763391493)))) (node (node (node (lf 1597587) (lf 12282355879) (lf 647239) (lf 3277089)) (node (lf 1433759) (lf 35737416605713) (lf 123159866687640) (lf 12886007872)) (node (lf 6715326495144419672198) (lf 105565532897432) (lf 135255903748262) (lf 98967589650476)) (node (lf 35736342749209) (lf 1153027619828400288) (lf 17114783927) (lf 14362001480))) (node (node (lf 13221568645) (lf 11611234467) (lf 123159329751244) (lf 3350935)) (node (lf 11879587985) (lf 3557187603) (lf 1843413) (lf 1106040)) (node (lf 972865490711134344) (lf 1423171020843745308) (lf 1941739) (lf 13087703092)) (node (lf 88521357631641) (lf 14295867589) (lf 572022031244836926) (lf 14228062292))) (node (node (lf 40134925950981) (lf 130304007577771) (lf 5704925204) (lf 3162463)) (node (lf 46731190509587) (lf 32988906012692) (lf 69825364451415) (lf 123155503644696)) (node (lf 33537319477269) (lf 17114341567) (lf 17114718383) (lf 117659958689846)) (node (lf 2886000675) (lf 630851) (lf 3252619) (lf 2886000675))) (node (node (lf 95118293082253) (lf 12819243183) (lf 122610110881943) (lf 3219847)) (node (lf 30238650343447) (lf 531454995955236886) (lf 53332622835744) (lf 10469965852)) (node (lf 6375596055) (lf 35738221944865) (lf 679987) (lf 1695811)) (node (lf 11611185315) (lf 1679437) (lf 3260687) (lf 11611185315)))) (node (node (node (lf 872488965) (lf 26940786647049) (lf 1695943) (lf 3260711)) (node (lf 1187857) (lf 4362477609) (lf 6376087579) (lf 589831)) (node (lf 18143619768341) (lf 12013887643) (lf 7315742763) (lf 13087637548)) (node (lf 35736342732825) (lf 680003) (lf 8523833451) (lf 14227767375))) (node (node (lf 1105927) (lf 15771984035) (lf 5704933395) (lf 3211591)) (node (lf 5570207763) (lf 1482931) (lf 1843357) (lf 10200875032)) (node (lf 972878685320454280) (lf 35738356211743) (lf 1941677) (lf 116560312827956)) (node (lf 88521223381137) (lf 1630279) (lf 1153061708849987774) (lf 139652339056726))) (node (node (lf 40134926082057) (lf 1062946280693907620) (lf 14564368595) (lf 3342687)) (node (lf 46731190542357) (lf 101167217918116) (lf 105785658223678075989245982) (lf 94568469331996)) (node (lf 270231922305826828) (lf 140200686117039) (lf 7315529777) (lf 12885450816)) (node (lf 11476967587) (lf 876635) (lf 3326211) (lf 11476967587))) (node (node (lf 112711552966797) (lf 16040452267) (lf 118211661586583) (lf 10201653272)) (node (lf 84022336846697872777953286) (lf 7010591510958326464662) (lf 15101272225) (lf 12214255656)) (node (lf 12819112095) (lf 35738154827808) (lf 1728691) (lf 14228676692)) (node (lf 11611185285) (lf 7315497029) (lf 3227925) (lf 11611185285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e23e3c29906f1 0x15dc17a47c98856 0x134c19f87cb88d6 0xfc400d47cd81fa) (w 0x1f3e0ef824107e3 0x189a3e8c31d04c1 0x1932313c5f10cea 0x1c1f085d50ce6)) (q (w 0x12c426083f48fa7 0x1f5e15982d68fab 0x175600385d70ba9 0x2242e986770be5) (w 0x113c2c045d7800e 0x1f6e0d6837a8fb3 0x17ea3eec1ed05a9 0x191c2f0c0890bc2))) (q (q (w 0x1f7e03b82648bf7 0x1942f886750bc5 0x72c04e47e18112 0x1f8e22284808397) (w 0xa4c3f2c19f06fd 0x1fa626884f28fcf 0x14323f5c5990b01 0x69c27947ed8776)) (q (w 0x1fc616182e08fdf 0x1f523f9c445090d 0x192a3eac5a70a76 0xf842f987f58cee) (w 0x61c0a847f78112 0x180e33a86028ff3 0x1db230fc66b0c3d 0x112406747fb8b8a)))) (q (q (q (w 0x1aac3d0809c8ffb 0x1dfe3bf801a8fff 0x1212400c53f0b4d 0x10ec22c48038b2a) (w 0x201e0e68136900b 0x272404c2c105bd 0x203613b880b82fe 0x272183c57d060d)) (q (w 0x165c2de480f86aa 0xacc16c481186ba 0x20562e583969027 0x190a28ac5150b85) (w 0x7d416f46438cd6 0x20660fa82e4902f 0x206e16682cb0035 0x1f5240ec3510605))) (q (q (w 0x1bd437c86df0b8a 0x94428f82308fab 0xd9c181451f8496 0x1c6440e871a903f) (w 0x208e26885b29043 0x4da407c353101d 0x8dc19341c38386 0x138c2ca85be904b)) (q (w 0x272414c5c5104f 0xc821b5c36906d6 0x192c1f0482b86c6 0x20b62e385a68c97) (w 0xc8a415c2351055 0x274417c14506ca 0xacc37f48319056 0x20d621c84849067))))) (q (q (q (q (w 0x16ca40ac1cd1029 0x16d241bc56f0ae6 0x11622b4c5b70ad2 0xf3a2dac2d70aee) (w 0x11aa2dbc3d10152 0x12a427548398876 0x9fc190483b830e 0x20f629385590506)) (q (w 0x20fe19184a90b85 0x174a420c4330acd 0x19241f048438cee 0x9e404e45d18ba2) (w 0xd041bc4279816e 0x2116086809c8c93 0x3c42e786750bf9 0x19ac31a45fd800e))) (q (q (w 0x2241a786358bee 0x211e15f82de869f 0xfd2424c4a702a1 0xc8a425c40d0a52) (w 0xb6a426c2c506a2 0x60c0a8484f81ca 0x10c02282f690a3 0x2156088830490a7)) (q (w 0x72a42bc42f07a5 0x8ec13141bd837a 0x21661df85168397 0x216e2b283cf0a8a) (w 0x193a42ec05f0251 0x8a22edc3e10bb6 0xedc286464f83de 0x2186205850c90bf)))) (q (q (q (w 0x1432431c0e505b1 0x1162432c1e50752 0x17c096486781ca 0x21ae1d4845c90d3) (w 0x49a436c1a110d1 0x144114486f835a 0x193632683e090e3 0x13e2439c5890eb9)) (q (w 0x37c4364875885e 0x21e6149837e90ef 0x21ee06f819f10d1 0xb9243ec2930451) (w 0x10ec22b487f83fa 0x220e0d3837e9103 0x22432986750be1 0x221e14c8882910b))) (q (q (w 0xdfa2f9c5f30111 0x68427c48898532 0xa9431380889117 0xaa4153809c854b) (w 0x3e42c782f48c4f 0x223e1028226911b 0x115a448c4cb0915 0x225616c88938aee)) (q (w 0xf5244bc52f0a19 0x226e02f8899885e 0x227607b80f50bad 0x223a44fc57108ad) (w 0x394096488f80a2 0x228e2bf84649143 0xa0440548a585c6 0xf4a405c3050606)))))) (q (q (q (q (q (w 0xacc17b48a78862 0x22ae10283089153 0xf82456c2bf05c9 0x37409646518ca2) (w 0x224e44982d6915f 0x103c04048b181d6 0x122422584ea9167 0x129442548b5890e)) (q (w 0x1602425c3a70b4e 0x19cc2f348b78b26 0x19d42e780068bcf 0x110426684688b9f) (w 0x22ee29582409173 0x22f607984cb0909 0x159a45fc56f05ad 0x10ec23648c1885e))) (q (q (w 0xb5c0f688329187 0xacc3ee483385b6 0xd6c1ac809c918b 0x12942518480918f) (w 0x232e21d84549193 0x59a466c0e50d79 0x16243ab48cf80ee 0x129c19148d18b0e)) (q (w 0x59c03d881a91a7 0x21ca40dc4a711a6 0xa842b248738b0a 0x19ac2fb48d58866) (w 0x18d631a80888bef 0x9540b3434d869a 0x14409b4255864a 0x120c2bd848891af)))) (q (q (q (w 0x108420e85048907 0x14162a285648913 0x184246cc5510b79 0x6c446dc5f10cea) (w 0x151428b48dd8112 0x166428b48df8b32 0x1abc265848291c3 0x13c41e3846891c7)) (q (w 0x236e46d808891cb 0x239e2e185450ac1 0x2392474c4090a19 0x23ae21d88cb09a2) (w 0x215a476c4cb09e1 0x81447048ef877e 0x23ce2cc848491e3 0x14a42de857d0641))) (q (q (w 0x3ac3eb48f58a4e 0x23e6072889491ef 0x220247dc0e505ad 0x8ec19048fd81ca) (w 0x170a480c2c511ff 0x13417f49038aa2 0x120a482c2c50096 0x12409a49078222)) (q (w 0x165c18449098096 0x242e025804d0d76 0x2436206840f04c1 0xc0a487c4a30b7d) (w 0xc0a488c2c50b36 0x208208ac59d022a 0xc3c174859d0222 0x78a410c2c50e36))))) (q (q (q (q (w 0xea422a49138472 0x245e11b8320922b 0xc2248cc1470645 0xb1441845158a2a) (w 0x95e12b83209063 0xbca05bc0b71019 0x132c2e1480d8566 0x247611c825e9237)) (q (w 0x160248fc3a10af1 0x174c00349218b36 0xf843fa86588ba7 0x18d631a834a87c3) (w 0xadc15a81f10ba9 0x1fd62cb85c28cb3 0x210e00388430c09 0x11aa2fbc5f70111))) (q (q (w 0x20ea491c43b01f2 0x9fc45d483b8842 0xf161d283c484ff 0x1562274c42109d1) (w 0xe9c22845598846 0x13ae21084ea88a3 0x45a10cc04d0431 0x12c08d41178096)) (q (w 0x46602581188237 0x1a220ec41d086d 0xe8c1de40698092 0x10de1608816877b) (w 0x1fd213cc42304f1 0x10c080481786ce 0x40e02181028203 0x10d2082c0430209)))) (q (q (q (w 0x11c1e04435882a 0xf0e02383c28783 0x18a030c04100c1 0x10403240638082) (w 0xed61cd83b480cb 0x136a26ec41909b9 0x106426f44db8832 0x153e20d854e89bf)) (q (w 0x14221d9c39b0765 0x11410843a18742 0x83e022820e8423 0x84a07fc04301fd) (w 0xb0440c4213808a 0x2066162882a8a13 0x1f820e5c53b0395 0x108c41e47e18082))) (q (q (w 0x1f362c787cc9057 0x22723eac6e90fa9 0xfbc40d483d8086 0x177e2ef80069037) (w 0x1a2ecc5d9000d 0x17d404440078bba 0x17c62f880888bbb 0xe82044c5f90111)) (q (w 0x19c42c843a18cc2 0x17d633c85a28b23 0x195a2d1c67b0b45 0x19d433345f98cea) (w 0x17c633a85f08caf 0x18a22f6c6770bd9 0x19dc31d46298cee 0x198633b86648c77))))))) (q (q (q (q (q (q (w 0x192a2e9c6770ba5 0x19cc320464b8cee 0x17fe33985fe8c83 0x1872303c6730c0d) (w 0x19ac2ec461d8ce6 0x191632e86448bb3 0x222003c65d000d 0x18dc2f440898cba)) (q (w 0x182e31b860a8bd3 0x18c230cc6370c31 0x18dc2ef46318c6e 0xe8e1d1801a8bbf) (w 0x6a1f2c3e50035 0xe6400d43a7874e 0xe961d2801a8733 0x6a1f7c3ef0035))) (q (q (w 0x1de400d46378d32 0x19963bd801a8cbb 0x6a333c7750035 0x1c1400d466b8e3e) (w 0x19ce3c7801a8ce3 0x6a33ac6e90035 0x1cdc00d46778f06 0x19ee3b0801a8cf3)) (q (w 0x6a34cc74d0035 0x1b2c00d46e98f16 0x6e3c3801a8d97 0xfd200bc01707e9) (w 0x641fa400f801e 0xfd634e83f48033 0xf0a1e0c39d0781 0x105c1e043c3873a)))) (q (q (q (w 0xf0e20b83c28783 0xf12332c6a70cc9 0x1a6c1cc43c5883e 0xe9602783a48733) (w 0x197231bc03f0c6d 0x1a9c1fa465d8d4a 0x199e350866687eb 0x19c2335c68b0cd5)) (q (w 0x1aec33946718d0e 0x19d634186748ce7 0x1dfa33bc6af0ced 0x1a3c33c46838d56) (w 0x19ee34b867a8cf3 0x1ba234cc6930d31 0x19fc365469d8d6e 0x6e359801a8d57))) (q (q (w 0x1f52365c58f1245 0x5c33d46e98dde 0x3c3b382370476 0x202382c7670476) (w 0x199404e40818076 0x1a0a38fc235046e 0x8ec0078737802e 0xfba3a6c7a1046e)) (q (w 0xacc17a4761829e 0x1de616583268eeb 0x203c04e81450649 0x41c0a580ce8ef7) (w 0x1ff2083c2cd0892 0x15f4191477f859a 0xa9c154877a8f07 0xb141b383208ef7))))) (q (q (q (q (w 0x1e2e3b083228f0f 0x1e3e15a82b70ba9 0x1f5616682cb07dd 0x1ff618e838304c1) (w 0x5a44ec2cd1231 0x244245dc2cd11fe 0xc3c1c68627021a 0x19742eb491986a2)) (q (w 0x154429649238732 0x249e2f0865e924b 0x1e143d386b10bad 0x60c062811a9253) (w 0x24b62c682f29257 0x17ee20b85fb0785 0x24be10481e70449 0x20f41058287044d))) (q (q (w 0x24c6104883c850f 0x24ce00c80170d39 0x24c249ac4cb09e5 0x7bc01849318416) (w 0x3a403583af00ae 0x1cde00c87368063 0x20d249bc05f10ad 0x5c33a49398996)) (q (w 0x14bc2b3493b8032 0x5c00c866a927b 0x113400c83a6927f 0x120c242804f0896) (w 0x250e21587f69283 0xde24a2c53b0a59 0x3c33d4947853e 0x19e24a4c019002e)))) (q (q (q (w 0x252e00c8017001e 0x24fa4a6c43f08ad 0x3d4061493f801e 0x21dc3cd40c3887e) (w 0x254602f8228929f 0x254e02c81ab0259 0x255626784d50fed 0x14f4499c00f1265)) (q (w 0x177432083c092af 0x208e2c5882292b3 0x192a4adc3bf079d 0x109c4aa495d8a8e) (w 0x15142b1495f8862 0x258e06f845692c3 0xa7c4b2c1ad06f9 0x3c00b869892cf))) (q (q (w 0x1bd24b4c7530032 0x252a4b5c1ad033e 0x14f429b894b8e7a 0xd0c1a285dc92db) (w 0x10c020812892df 0x24ee007893a92e3 0xc224a4c7671291 0x25d6102897381e6)) (q (w 0xe5c1c8835b0c4d 0x1cde0078736872f 0xb7a4bbc58b0f79 0xaf4185897983fa) (w 0x25f614f837e92f7 0x25fe2b284ef0ad1 0x260618283810611 0x15a24c1c43d08ad)))))) (q (q (q (q (q (w 0x84a4c2c4f70aba 0x6b41bf49878c3a 0x19c24c5c29f1313 0x1c2c0078019002e) (w 0x263e1d4803c931b 0x16c24c8c4ed0931 0x10ac4ae49938a96 0x247a4aec5670ac6)) (q (w 0x10642d7491f873e 0x84c11349958836 0x6d646d81b4932f 0x26660b6816f0b65) (w 0x266e2f9894d0ba5 0x10fc421c8430209 0x133c250499d8876 0x13b42e6499f887a))) (q (q (w 0x49a4d1c5a91343 0xdf24d2c19702ee 0xdf24d3c29d0352 0xe6c22c49a9853e) (w 0x136a4d6c39f1357 0x220426d49af9306 0x26c64c185f70cb6 0x13da4d9c42b09e1)) (q (w 0x18ba4dac4150832 0xe9c2c0462f800e 0x26e60d689b4936f 0x88a4ddc0530259) (w 0xfe422e41d783ae 0x105420d8564937b 0x1fee3fd8770937f 0x27062e385cb0f85)))) (q (q (q (w 0xc5a4e1c1a90259 0x271617282e7057a 0x271e15e830b05c1 0x4aa337c66f0a9d) (w 0x17324e4c0430082 0x17c11249cb86de 0x88c0118226939b 0x27460d3837a939f)) (q (w 0x159c4ae84330be5 0x274e0d284f892bb 0x270a4eac53f0a19 0x7944a849c380b2) (w 0x27662ea896e93af 0x2762455c33b1155 0x276615a82b703e2 0xb7a4edc175024d))) (q (q (w 0x19324eec2bd0616 0xd1c2f949df8f1e 0xa7c38d49e18692 0x162439849e3852a) (w 0x279e142839293cb 0x4b24f4c5871071 0x1cda4f5c059033a 0x67c4d447378f42)) (q (w 0x2216442843493db 0x8a24bac975044d 0x9cc11349ef83ca 0x8a40e9822693e3) (w 0x27d603d803c93e7 0x92c4fbc40300dd 0x25d409549f9849a 0x27ee0d485dc92eb))))) (q (q (q (q (w 0x27f6179893105e9 0x27fe0f382090445 0x1754327c0530c9d 0x7e43384a0193fe) (w 0x25c44d687f69407 0x281e435850c940b 0x1152504c8530d21 0x1a62505c39f0736)) (q (w 0x4841124a0d8586 0x283e20c84f08243 0x4543134a11882a 0x82c1134a13871a) (w 0x14ac2e14a15851e 0x3dc0954a178996 0x6a41bf4a198332 0x15342d84a1b853a))) (q (q (w 0x287621e84548a9b 0xb9a50fc1e90ba5 0x10bc3664a218402 0xa341a183789447) (w 0x1a0437387f6944b 0x2243108212944f 0x21a2515c0451453 0xef2516c85d02d6)) (q (w 0x9b41114a2f8076 0x5dc2794a3184e6 0xaa43ef4a3382d6 0x113c1618580946b) (w 0x28de0d584f8889f 0x19aa51cc29f0fc9 0xb040fe8a3b8402 0x28f617082e70586)))) (q (q (q (w 0x11744c183ab0fed 0x162c26885ae947f 0x290e2aa85bc9483 0x291615c82bb0ba5) (w 0x291e16382c90745 0x292615e830d0609 0xc0418182171089 0x16c2422c30f118e)) (q (w 0x31c08d4a4b8ae6 0x49c45e84f2949b 0x293e320864c917b 0x90240ec2c51039) (w 0xb2c48b4a5183c2 0x294613d8a50922f 0xdea529c6090201 0x295e19f8a558336))) (q (q (w 0x56c52cc02700e1 0xe8a24fc49f02ba 0x229416182c10776 0x7fc1f848a585c6) (w 0xa7c4a84a5b83ee 0x297e0d0812694bb 0x298621781a709f1 0xcd2531c29512a1)) (q (w 0x7a40f8862f8c5e 0x299e2b88a4094cb 0x27f2534c42f0ac9 0x21b2535c5770ada) (w 0x15dc2354a6d81ba 0x29c607c888d14df 0x16ba4a1c4331285 0xdc09d4a738b42)))))))) (q (q (q (q (q (q (q (w 0x3cc2414a7588ca 0x29e62d087f694ef 0x29ee1a1829106f9 0x29e253ec43b08d1) (w 0x17ac0374a798b3e 0x63408a4a7f8be2 0x120c24388b50afe 0x16844a184f0831b)) (q (w 0x208c0cd854b0a8e 0x16c2540c37d0ad2 0x2a0e2ae89430b3e 0x13da542c4ef0ac9) (w 0x8541844a87885e 0x2a2e163859b1513 0x2a3611389f3130d 0x13ca547c0bd01fd))) (q (q (w 0x196416b4a918342 0x151c3fb465985b6 0x6042df4a938a96 0x1e3c06882d6952b) (w 0x2a5e2f985dd0ba6 0xb6c16a80e10f1d 0x134c26687f69533 0x2a760c5811a9537)) (q (w 0x2a7e14e81af06fd 0xde4179821b05a9 0x291417b421b8566 0x34c07185d29543) (w 0x2a962bb846c9547 0x4a2553ca450be5 0x8242eb4aa9843a 0xacc4464aab8416)))) (q (q (q (w 0x2abe0f58a96955b 0x2ac605480a509ed 0x9e21dac0250769 0x165c1c8838f152a) (w 0x6e404e427986ba 0x35416b4391838a 0x2bc0bc85dc952b 0x2ace13584f909e6)) (q (w 0x22c255ac0a7069d 0xd7c2de4ab7865a 0x166c4224ab98aae 0x2aee0ab84f8908b) (w 0x1fca55cc5931571 0x2af6088859d091e 0x13ca55fc42f09e1 0x18bc16b4ac1899e))) (q (q (w 0xbda317c577087e 0x3ac4404aa99552 0x2b1615982d49587 0x1c64563c1ed0dfd) (w 0x2b2e18882e09593 0x7e44044acd8586 0x104620888609013 0x78a430c53f1059)) (q (w 0x255a140c27d0502 0x8624abc7ad0a6e 0xc1c17f4acf8b36 0xc1e377893a85ff) (w 0x1b4a377c2bf0645 0x54249dc0eb01ba 0xfcc2958327018a 0x2b4e16383a495a3))))) (q (q (q (q (w 0x2b5616382150609 0x46256bc4e10b7d 0x6b443441838306 0x250c2ae852495b3) (w 0x108c21085ba8a4b 0x2b6e16186728abb 0x17cc56ec4d50b65 0x90256fc58d13c2)) (q (w 0x9f41204ae18a52 0x60e062818295c7 0xc12572c1eb0ba9 0x59a573c04b009a) (w 0x10bc4454ae980e6 0x2bb6228858095d7 0x122a577c3670b79 0x15c42344af19076))) (q (q (w 0x13e2579c4d11046 0x122a218c431035e 0xc0a57ac44d0226 0x2bde162884d0306) (w 0x2bda1e2c04f0789 0xea41e74af786a2 0x2bee29b85a695f3 0xc0257ec59d0305)) (q (w 0x2c061a88aff858a 0x1a72581c53f04c9 0x21241914b058592 0x1e2c57183269093) (w 0xb3400a800b07e6 0x77c120414f829e 0x2e40b181508f17 0x2c01a82530646)))) (q (q (q (w 0x11143de407580ea 0x157c2924ae38f6e 0x6400b86728a4b 0x2cc034455f8f62) (w 0x287a034c1390276 0x2c1e16b82d501ce 0x297a584c42f079d 0x14ec2d34b0b81f2)) (q (w 0x2c3e11d8326961b 0x2a9e02c8053154d 0x157e3d8800f0abd 0x20248ec1f71239) (w 0x1eb449940818816 0x24fe392893e9267 0x2bd23fdc9c10ff5 0x11c2fd4af58b3a))) (q (q (w 0x267e2d0899e8bf7 0x30a48ec5391239 0x2b9c40540c38576 0x289e3768a269017) (w 0x25524cec0431339 0x18dc49149558832 0x29c62c78a709247 0x2aaa535c39f14d5)) (q (w 0x163c3e54aab808a 0x2a6e20c8a9a8f97 0x2a4a4a1c4151285 0x162c5794a938836) (w 0x257e20c895e95e7 0x220a553c041154d 0x26d45594b11865a 0x26c620c89b09567)))))) (q (q (q (q (q (w 0x149251fc9ad147d 0x26b44cd4525882a 0x2a062688a809337 0xaae155808f055d) (w 0x30a0a7c011029d 0xe7c4ce40c381a6 0x267620a8a82855f 0xc0a46dc8db0365)) (q (w 0x17a43234a83861e 0x7c40f485d49627 0x2c5e2948320962b 0xc8258cc1490645) (w 0x4aa58dc353047a 0x2c7e0d58b1d80b2 0x2c862d982750b5d 0xb92506c2c11419))) (q (q (w 0x8fc3bc4b2383f2 0x2c9e21c8456964b 0x84a594c3530649 0x2cb62e98b2b8c36) (w 0x133c2d7855b09e1 0x34c4a6455b8b42 0x2cc615f88fe965f 0x2092599c0e508ad)) (q (w 0x1e3a3eac1490faa 0x13044b4482581ce 0xafc1704b358962 0x229e02e88a6966f) (w 0x6259cc40d0b4d 0x9742964b3b8a82 0x20c41b682810506 0x203c1b58779030a)))) (q (q (q (w 0xb2c03f80770032 0x8dc009800d0faa 0xa0629c8b3a84bb 0x217a141c29f0e21) (w 0x24aa3bcc1f70a82 0x2d409b813f05fa 0x61405b8277013a 0x217e14f86fc816f)) (q (w 0xa060fb828104c5 0x229a12ec25d122d 0x21c405c4b3b8786 0x8dc12e828090e3) (w 0x976009800d0faa 0xdf2140c98712dd 0x39436c47d592fe 0x282c06c85d292ff))) (q (q (w 0xbe42b782f0930f 0xb6c076878e85e3 0x158259ec2d505f3 0x8145804b3f885e) (w 0x131459987a09683 0xd5c2e385c09687 0x131c25a80188b83 0x15762c9855c968b)) (q (w 0x2d1e15d80f505ed 0x2d2614981ed0499 0x24b25a5c33b0b85 0x1f8a496c2b30682) (w 0x73424447e38b3a 0x2d360f687248913 0x19960fa81fb0cc9 0x107c21188f105e5))))) (q (q (q (q (w 0x8940158128969f 0xd2456f8aa7148a 0xbdc1788b1f068e 0x2a9e3bb86a30826) (w 0x33a56fc1af0bc1 0x2d460a3889d05fa 0x120c07988f105e1 0x107c21084230922)) (q (w 0x2d560fe88ac96a7 0x107c210848d0fc5 0xdb43c583208fc7 0xfb417082e5061a) (w 0x1e2e15f809b0132 0x2d5e12081df05c9 0xafc04d83ed0642 0xdcc59e896e96b3))) (q (q (w 0x2cf63bb86a30826 0x27425adc0e510dd 0x1e2c39e49d1865a 0x1e2e3b387250656) (w 0xaf45aec30d05c1 0x2d860f682da96bf 0x2d2e21084231695 0x2d8e15e830d05c5)) (q (w 0x1e925b2c1a1115d 0x8625b3cb4f111a 0x164c28b4b6983c2 0x108c1798b6b840a) (w 0x1eb42c48b6d883e 0x164c5a54b6f8566 0x1e925b7cb6f1697 0x1ec41a08b4f1502)))) (q (q (q (w 0x1ddc351841316de 0x1eb42c482b3053e 0x2dc625f830696df 0xfb41f18649065a) (w 0x15725b9c29f07d6 0x1ea45b987b10b8a 0x55c440455d96de 0x1cf415882e496df)) (q (w 0x2dac111455d8aba 0x107c211855d03ca 0x1eb42c48b6d053e 0x2d4c3d2455d9696) (w 0x55c0cf88810da2 0xfb41f184bf060e 0xa7c1be864907d6 0x12dc3d04b4b8682))) (q (q (w 0x69c4d44b4b9696 0xf8c262830716a7 0x2dae3d483eb07da 0x291422a83b112a9) (w 0x17cc5a78577106e 0x2a042a585470f4a 0x26a40d7819b0faa 0x1a8c2098b6b0f42)) (q (w 0x1eb42c4829f0eee 0x1ec45a587a90682 0x96c45643b18aba 0x49a12dc5a716b2) (w 0x3cc3d0855d81ca 0xcb41838911098a 0xc8412d873d0632 0xfb41f185cd058a))))))) (q (q (q (q (q (q (w 0x259419d836f07d6 0x1ea436881ad06fe 0x259419d87f5053e 0xa7c21084230da2) (w 0x108c3fa49658f52 0x14bc2d347f58842 0x1e844cf895d1697 0x104c1968307098a)) (q (w 0x1ea414f87770d46 0xd141a1836f0b9a 0x1ec416283230282 0xfac1f1833b0fea) (w 0x36416b4b6b87da 0x7c458a878f16db 0x25bc26287a1167a 0xdfc44181af060e))) (q (q (w 0x1ddc351841316d6 0x1fd43d887a9053e 0xfb41f583e30676 0x2cf412d873c967b) (w 0x1fd42e682c50642 0x200259ec36f0676 0x205c3c58b6b8b9a 0x25941b784210846)) (q (w 0x1e2e14f8b3d06f2 0x241e20f8421120d 0x12dc1838b6f0f41 0xf8c48387a5097e) (w 0xc1a483c3eb07da 0xf8c25f888102ae 0x1e843d283eb07da 0xde448384930922)))) (q (q (q (w 0x241e3c5829f1352 0x1b444d4819f16e1 0xfac1f683e3120e 0x241e1d887530f16) (w 0x2c1c412c82505b5 0x2444186873d162a 0x54c0a880bb018a 0x17dc2f986170366)) (q (w 0x1a8c209809912de 0xd141a1833b0eee 0x145a4b2c6d107d6 0x29411382050b36) (w 0x107c211837f12ca 0xc8c3c584ed053e 0xcec3fa87b1058a 0x1cf418689108feb))) (q (q (w 0xc1c0a8832d018a 0x2641f683e3097e 0x1fd4162832307d6 0x1fd619d878b0da2) (w 0x107c21181e10a2d 0x1e2c51c8b7092cb 0x1fd41f683eb07c6 0x3943d04b3d8ea6)) (q (w 0x3cc0c181270fc6 0xdbc16783191222 0x37c18347e3823a 0xfb41f184bf1102) (w 0x19941724b6f87d6 0x10845b787a515ea 0x1cf425b87a1083e 0xb1419183730fc6))))) (q (q (q (q (w 0x2d5c3c5833b0fea 0x2cf41b987e30e7a 0xb1419183210fea 0x1d4c3c589070676) (w 0xec604d83ed0762 0x12dc3d484d11521 0x1b4406e88810f42 0x1e944888307061e)) (q (w 0xf8c57a80c5028e 0xc8c20f83eb07da 0x271c39e82c506a2 0x108c21085c10f62) (w 0x18ba062c3b10ece 0x1e8447c80e503d2 0x1ddc35184c51686 0x18be0a982430762))) (q (q (w 0x1e943d084d11071 0x24440798111098a 0x1ea431786d1061e 0x54438f84bf003a) (w 0xfac04c8091018a 0xb1419083230d4e 0x16144e3873d06a2 0x108c21085c10f62)) (q (w 0x2663d683b10ece 0x3161808afd05fd 0x264120859b12c9 0xfb41a882c50642) (w 0x2661d887670136 0x1e92317c1a509ed 0xc1c24887a11586 0xf8c25f84890926)))) (q (q (q (w 0xec43b383eb07da 0x1c9419887dc8913 0xacc18385a70a7e 0x1d4c1f683eb07c6) (w 0x178c03146a78132 0x8a42e7842f0866 0x7b438fc9ff0ace 0x14bc29f8725052a)) (q (w 0x1d4c3bb86a30b4e 0x12243d4811d0132 0x13143d080d901da 0x14fc5a644898d4e) (w 0x1d4c24485a71026 0x200415644898132 0xc545b3833b071e 0x26c04884890da2))) (q (q (w 0x1d9c15982cf0b12 0x1eb404c87530762 0x134455f8792862b 0x88c10288e10f4a) (w 0x1ec420f829503da 0x1ea421184210b82 0xec43b383150b96 0xcec48b82188913)) (q (w 0x13443d28b4f11c2 0x26c3c9842f09e2 0x1ec41598589083e 0x1d4c21184210b82) (w 0x172c3d487ad0132 0x1c941d88767062a 0x199415643158912 0xc4456682df102a)))))) (q (q (q (q (q (w 0xe4a048c09b0122 0x95e15f8b5904ae 0x95c2bb833b169d 0x37c44084570f4a) (w 0x162415f80910da2 0xfac1f684bf060e 0x1eb404c875307c6 0x172c25b87a10b4e)) (q (w 0xc5439e83b10ece 0x49c53b87a484af 0x13fc36880df1102 0xafc12b8091031e) (w 0x108425f8307083e 0x1e841f183eb07da 0x1cf41d88767096e 0xafc5654091862a))) (q (q (w 0xa54400872484af 0x1354267854b12ba 0x2d9c2b988370b62 0x16243bb86a30826) (w 0x1eb404c87530f52 0x108c21085c10f62 0x95c36885a70a5e 0x1d9c18a873d0122)) (q (w 0x96c19043938762 0x1cf415f83930676 0xbb4553425b862a 0x1ea42c4857305d6) (w 0x1eb404c87530122 0x108c21085c10f62 0x2382175c3b10ece 0x1e941c9c41f0846)))) (q (q (q (w 0xb455543e381f2 0x10bc02f885d07aa 0x11ac23783c10886 0x17743d2864109a2) (w 0x104c1778b1f0726 0x1ea42c487770d46 0xd1c1a487ad0122 0x108c21085c10f62)) (q (w 0x2da43a983b10ece 0xafc19d809b0642 0xfae04c83150e7a 0xbac1f583e305ed) (w 0x2da43d687530b12 0x1cf415f833b0642 0xbae04d8099062a 0x1d9c1758acb0da1))) (q (q (w 0xc5439e82bf0762 0xc841c0884685d7 0xe4c10c8b6903ba 0x2d9c2b988230f4a) (w 0x96c17582570da2 0x1ea42e082bf0f62 0x162418a873d0122 0xec43b380990ea6)) (q (w 0x1eb404d84210846 0x26621c85808123 0x15e204dcaab05ed 0xe1c51e425b8742) (w 0xc560e985d685d7 0x191a048c0910e15 0x10cc4e943938bbe 0xec6151837e8743))))) (q (q (q (q (w 0x2a42b243e3835e 0xfb619587c687d7 0x2d42209c4c50ded 0x1304183441f889a) (w 0x1aa2210c4c50962 0x104c3db4423898a 0x122626286e28827 0xcb451c44ff8eaa)) (q (w 0x199616385808b83 0x1eda351c2c90b01 0x67c45746a7896e 0x3942b684568da3) (w 0x1c9626389328e17 0x1cf62c2870b0f6d 0xef23a9c1ed05b1 0x1602208c03b0822))) (q (q (w 0x1dde2c18767858a 0x114c571858d0eb6 0x1cf62c2858b0e7a 0x1e2e1c483850605) (w 0x1e4e25884c11265 0xcb43d0c4bf0ded 0x108411d86de8f4b 0xfd44db47a9898a)) (q (w 0x2444698017001e 0x1ec641d84848f5b 0x1f8e25a853b0abd 0x203a04ec0910139) (w 0x24441847f58122 0x6f604881bc901f 0x22d240ac0911095 0x24440548318122)))) (q (q (q (w 0xdae048836a9017 0x246241dc091118d 0x24400c484b8122 0x1dee048877a8033) (w 0x189a457c0911281 0x24445d46278122 0x5e0488016916b 0xe5a007c091001d)) (q (w 0x24450943978122 0x211604888449177 0x6321c8c0910721 0x24412e418d8122) (w 0x2de04880b684bb 0x2aba048c0911689 0xb3400d48c783e6 0x2466230850c920f))) (q (q (w 0x1c408286030bd5 0x250626089488c07 0x21f24b2c8010e4d 0xa644c4487d83da) (w 0x7760ee82189313 0x1cda10cc33b1235 0x12fc37c49d3896a 0x9e44084a138f86)) (q (w 0x6341df893684f3 0x1e7402f812b01e6 0x161c3df88730b06 0x1dc43e181ad0f8a) (w 0x131437c418d8e7a 0x126456c80dd14ef 0x4743e1818d0f3a 0x284a0c6c73d0ee2))))))))) (q (q (q (q (q (q (q (q (w 0x634276873d0b82 0xc6439e87710e2a 0x104a0c6c11d059e 0x1f04229898b065a) (w 0x21d43754aa78ede 0x2abe0d685c1098a 0x1d2456cc4450ecd 0x161c2c18aaf0ed6)) (q (w 0x1bd2553caa70b12 0x17c3688aaf898a 0x1b46553876d0f32 0x11142c487770dfd) (w 0x1dde38985870e1e 0x79428646d18da2 0x2bd61638b04954f 0x199a57ec5fb07a1))) (q (q (w 0x8ec4924b058032 0x12d429f8933167b 0xcac37b872d098e 0x15bc47d8b43865a) (w 0x1b440c6876f0f6e 0x12d43a68786968b 0x1d543788727098e 0xcb41958b33169b)) (q (w 0x6b44be85890ada 0x2d3e5a286d1031a 0x131c25a89011319 0xcac36e86fb06ce) (w 0x1bfc16b8b51865a 0x1c342b780e50b12 0x2d14368818d169e 0x2d3c5998768969f)))) (q (q (q (w 0x1eb25a7c6d10ada 0xb141b384c71202 0xcac37a872b04ba 0x15bc2c182d7065a) (w 0x1ed407285890eb2 0x1b445a28b4f0eda 0x23ec3db46d1831a 0x1dbc2b78b43096e)) (q (w 0x24ca5a2c6d1031a 0x1eca5a7c4bb095a 0x13143744b57896e 0x209c19d83ed12ca) (w 0x13b439e85c516ae 0x1b440c685c10b0e 0x9c451445c1968a 0x209a374c227008a))) (q (q (w 0x1c2c2e0496586ce 0x37425c86e48b83 0x200c079876310ba 0x1dac2718445091a) (w 0xb1440f448d8b0e 0x160c42e80f3103f 0x3943b185890e92 0xc642e0848d0ed2)) (q (w 0x1b440c6811d059e 0x17144b2448d968a 0x1c3c2c486ff0b83 0x1234368818d0b0e) (w 0x24642c0418d968a 0x20b42588956891b 0x13145b286f68da3 0x1edc4b2c79b00be))))) (q (q (q (q (w 0xcc437b4a298f82 0x20044ab872d096a 0x22fe45f85c7105a 0x28a62b68b331451) (w 0x21cc2c38ad90f7d 0x1ee439e8a290b06 0x29b43cb4b458e7a 0x15444084b578de6)) (q (w 0x2d9e18386e316b3 0x37443687670e9d 0x111426084b116ce 0x16242c3858316ae) (w 0x6a436c18d0b8e 0xb2416384e5001e 0x20442c085bf0aa2 0x1eec3ac844506ba))) (q (q (w 0x160c43685c70982 0x28a42c48587031a 0xe8a436cb45098a 0xedc1fa80170032) (w 0x139439b4b578776 0x20442df8b390aa2 0x1ecc2c1835d0b8e 0x6342c487550b0e)) (q (w 0x21b65a28a2910da 0x298a514c00f0405 0x1c2c4364b4583da 0x3c00c801a90db) (w 0x22fc3e24b67802e 0x12dc3db80e50e7a 0x7b414a822896df 0x1e7402f88010e5e)))) (q (q (q (w 0x19da39ec73d0b96 0x2dc600780170032 0xd744088ad70aa2 0x17242c3858311a2) (w 0x2dcc1ab882696e7 0x2dbc39e85c90976 0xf3a0c6c86d031a 0x6343bb45c98786)) (q (w 0x6360c6870b0e1a 0x1602385c2c915a5 0x12c42af473d889a 0x2bd42c047778982) (w 0xd9c1628308904f 0x2b4e2608b6690db 0x1c925b7c5370a19 0x131c4b44725896a))) (q (q (w 0x9e25bac4b516e7 0x154428b4b778b8e 0x2dee2e285ba96f3 0x29da272c4e50b7d) (w 0x1cba53bc771065a 0x2ce42d386f90fc6 0x1cb23f1c32d0656 0x251a5bec32b1002)) (q (w 0x1f043cd8a690b5a 0x1c4c5be829f0f8a 0xb522d6c76f0b9a 0x12ec3d64b7d8ade) (w 0xb145458b7f9202 0x7b439689470676 0x4442c187a516fa 0x63436c858b0f7a)))))) (q (q (q (q (q (w 0x1dbc38985ad0f8a 0xde445582208b5b 0x1f142c6875a8f4b 0xa7c53445ad8b5a) (w 0x2e06033813e9157 0xb5401580d9143d 0x2de250fc56f05ae 0x112449989b7042a)) (q (w 0xedc57a8581088e 0x1eda1dbc6b70776 0x14341d483b708aa 0x7940f6872d0a7e) (w 0x160c1e28b4316fa 0x16b43b787130ada 0x1c941b38900876f 0xcb437b832b0e5a))) (q (q (w 0x2b8c1dd882695eb 0x123c23248278f6e 0x119c3db8ae3104e 0x1ad43c48583143e) (w 0xba42d484670b22 0x16b40c686d915ea 0xede1db87130ede 0x2d9a2c8c5451155)) (q (w 0x19b2413c72b0a76 0x272003c54f000e 0xa441bc466d837e 0x5c3554ae3867a) (w 0x131444186f695eb 0x15b422a4b838ede 0x2e145c187b6970b 0x1cb429f850d0752)))) (q (q (q (w 0x2d0c5be81e503da 0x1c4c3b7829f0b5a 0x2e0e39286f69687 0x138c5bd8551169d) (w 0x163c3de8b430f82 0x160c2d683b70eb6 0x16b6088881c876f 0x6ee0e481bb0139)) (q (w 0x1ef42d6c30f0b59 0x1f142c6858b0eb6 0x63436c83b70b06 0xeec0ff850c9687) (w 0x2e1620483bc969f 0x2d0a5c3c3bb08c9 0xbfa5c4c3b70b8e 0x2bec3924b8b8a22))) (q (q (w 0x22fc0758b8d8dee 0x2e241db86d10f6e 0x1b412843b79686 0x139c04e406d8a66) (w 0x9461ca85bf016a 0x284a273c32d1425 0x1ee427382d701d6 0x15bc2e684ed096e)) (q (w 0x1b461db85850ee2 0x22fe3ee88010e5d 0x1e742178b4b0acd 0x1dc41db829f0b0a) (w 0x2d0e36883b70b0a 0x16142b784e7117d 0x1dc43688b43076e 0x161438a83b70b0a))))) (q (q (q (q (w 0xc3c40e44e7876e 0x21cc088858309ce 0x63436d85870f7e 0xf2273c3b70b0a) (w 0xc8c0a4800f0772 0x14403986c11202 0x27435581e503da 0x85c10a8223044e)) (q (w 0xc0408a8113040a 0xd9c162881f1216 0x160c14f8b110d7a 0x161c36a84e70b0a) (w 0xedc0c685890d8a 0x1b4a01ec18d0dae 0xb3c18c803d096e 0x200208ac18d0d8e))) (q (q (w 0x1b1c19586c10b8a 0x2b402e83d28773 0x18fc30983c30366 0x287c49d86d182da) (w 0x1b3416b897d128e 0x161c33e86c90ade 0xf4276818d076e 0xf408a83b908a6)) (q (w 0xb3c18c86c709ce 0x1314379403d831a 0x4521dcc32d022b 0xa7c2c387bb1106) (w 0xedc2c383b9076e 0x4561db85870f66 0xcb42c082c50911 0x1c2c2c043b9888a)))) (q (q (q (w 0x12262228b87157a 0x1b8c385c29f1105 0x160c2448759098a 0x160c1dc83b70b12) (w 0xee601e83b70b12 0x21ce196832b1699 0x9d402885fb10ad 0x6bc4a38a69026e)) (q (w 0xa7c1bf818f0336 0x1d5408885870f2a 0x1ed443983b70b12 0x139c2c481150772) (w 0x1da208ac03d076e 0x4543b587490912 0xedc2c485870b06 0x131c5b84115807a))) (q (q (w 0xd9c162890111a6 0xcb419586f30e52 0x22ac3cb43b98ed6 0x6bc4a3834f04ea) (w 0x16242c2897d0336 0xedc2c387a30d5a 0x23443b587bb0772 0xee61db84e70b0e)) (q (w 0xb4c111820510d9 0x160c45fc29f08ae 0x242e08884e70ada 0x19c49dc1bf026d) (w 0x45448583b89687 0x27cc374490b807a 0x4dc0288947137e 0x25f40c7819b035e))))))) (q (q (q (q (q (q (w 0x245428646e9853e 0xedc2c486e8922b 0x9c459546e98222 0x251c50f89f3044e) (w 0x25f40c7813700a2 0x1ac41db8589053e 0x44448586e90f0a 0x1ba608a83b9007a)) (q (w 0x1c6429f8b3d16e9 0x242e196832b0dc6 0x794564853f1229 0x16242b6856f05aa) (w 0x1624374890b076e 0x45608a83b709ce 0x14bc29f89e30acd 0x120c02888ee8dd3))) (q (q (w 0x13c40c784cb026e 0x1d24088842f10ea 0xedc01e87630b12 0x4561dc81150eda) (w 0x1bca477c4c7001d 0x1b8a48ac587097e 0x16ec2a885c116ea 0x160c196891509c6)) (q (w 0x139c2e283b70b12 0x7b440087289657 0x17141db858716fa 0x2cae08a8b2b09ce) (w 0x112c25d800f115d 0x25a2457c4e31006 0x22bc08884ad0976 0x2cac27185bb0aa2)))) (q (q (q (w 0xedc2c485830b8a 0x2cae08a803d09ce 0x120c2bf83670a29 0x138c08885159006) (w 0x2dec2a888ae9007 0x200c3a448af89c6 0xf408a8b2b0ed6 0x139c2c485870b06)) (q (w 0xcb448a4115876e 0x287c3684803876e 0x25f416b80eb128e 0x124c3d987971006) (w 0x1ab43c083b909da 0x6342b7876b0daa 0xee608a83b70b0e 0x242c4398111117d))) (q (q (w 0xedc2c484e70ada 0x45401e848f0b06 0x118c24c403d8772 0x794360853f0a1a) (w 0x6342b782d50fba 0xf3a368c03d022a 0x9d41d488038bf6 0x10bc45588738a1a)) (q (w 0x1c9c3ca83e30a7e 0x9c411348bf8f6a 0x174c2f185f300c6 0x242e34f87730b9e) (w 0x10bc45586e910e5 0xa7c4df83e31216 0x6cc1d485b690e7 0x18fc309850d0786))))) (q (q (q (q (w 0x1cac3cc8a1f0a7e 0x36443987850d62 0x251c0b688bf01d6 0xb5c2c3818d12fa) (w 0x7a40f881e50fba 0x123c1db856f05aa 0xf41dc81150da2 0x25242a88816807b)) (q (w 0x132c37284b5098e 0x115c43a84f102ae 0x16243a4856d085e 0xf0c57c850c8adb) (w 0x1c6c31f842f0a7e 0xb543ee8a1f03ca 0x139c2c3856f0ada 0x1da43b686950ebe))) (q (q (w 0x6343638763091e 0xedc01e83b9022a 0x12442e086c4807b 0x63408a83b9007a) (w 0xf61db84e70b12 0xd74187890504f1 0x161c0c688d10daa 0x139c01e85c7076e)) (q (w 0x3c00c8af4822b 0x2d642728b3904f3 0x6342c186c506ba 0xf42e383b70b12) (w 0x2dda1dcc11509ce 0x13961ae830f120a 0x1c645ba83310dc5 0x15b640085a70a6e)))) (q (q (q (w 0xedc2c483b909ca 0x16de273803d0b8e 0x4d22e0ca690d99 0xc3c48281bb04a2) (w 0x2ae42c1835d0222 0x946273803d0b8e 0x15bc16a88011591 0xf42e383b70b12)) (q (w 0x16dc1dc825109ce 0x4445c5403d822a 0x9462478488822b 0xf541e18b1300c1) (w 0x130413c43b9879e 0xf40c686be8913 0xedc2c3870e8b6f 0x132c47346d1807a))) (q (q (w 0xea428684f10a5e 0xf8c16a83b903ca 0x1c1c21782d701da 0x160c1288b510e1a) (w 0x139c2c3818d0ade 0x1c0438883b7007a 0xd9c2db86d1007a 0x29d41d2425189ce)) (q (w 0xee6088848f157a 0x204418781150e1d 0x16dc12885c706ba 0x139c01e83b70b0e) (w 0xf41db85890dfe 0x9460a380ce822b 0x44427184910a29 0x6342c186bf0e1e)))))) (q (q (q (q (q (w 0xf427383b70b0e 0x162401e86ff022a 0x25dc3e2403d876e 0x63641585a6822b) (w 0x113408987b1019d 0xa4c1bc43b78592 0xb6a28ac32b09cf 0x6fc405456f865a)) (q (w 0xc222dbc1330b07 0xd8e2cd821706c6 0x1b461b1882f0139 0x19c039898f08a9) (w 0x166c2c086d10872 0x117e22f85808f63 0x1dc408c14702cd 0x974407869d037e))) (q (q (w 0xcb443c482b8d6e 0xcb43854873834e 0x12d40a38aec917f 0x203c03b81bf02ce) (w 0x160a468c2c50b36 0x20444db412f825e 0xd9404e80670162 0xc0c09a8217042a)) (q (w 0x166c573812f060a 0x114c24a8111058a 0xb541d589de825f 0x1ec421c81e508aa) (w 0x26344cf85190b02 0x59c25a84c70282 0x2400e86d100e6 0x1c0c34287070ce2)))) (q (q (q (w 0xb142cd86fd0e12 0xc165c289d4842f 0x243d845838cd6 0x1f7416a81e50b06) (w 0x13ca2c1c2c508a6 0x25543fb87b18336 0x160421c84550756 0x504007899f0a32)) (q (w 0x1cc0b384b5098e 0x19e400486d1013e 0x1a3439a873b0e72 0x1152408c2c50b36) (w 0x2ac0cd8923075e 0xc2419d837906f6 0x15dc4db8667009a 0x84c020822491cf))) (q (q (w 0xeac326861d0f1e 0x66c0bd490b856a 0x17cc4b7810309aa 0x1a7c2e9878f0c0a) (w 0x267c16885191216 0x282c4498455001e 0x59c25a84c70282 0x74368809f00e6)) (q (w 0xadc4ca88e70012 0x160c2b98577056a 0x47410b8a251022 0x1ce162859b05d2) (w 0x169a081c2c5083d 0x107e29b82178b9a 0x160e25a84c7001e 0x19e41958b6b0cd5))))) (q (q (q (q (w 0x632039c58300e6 0x11cc0c6c8e10b9a 0x1cc10a85810b07 0x119c2cd82c50206) (w 0x4cc22984950222 0x166c56a4073825e 0x169c21786e88207 0x1c543ce812f8b9a)) (q (w 0x1644296407380e6 0x131c39b874d0a76 0x1ba63ca8727096a 0x1314386474d898a) (w 0x29fa3a6c74d1023 0x92c20180270846 0x2654190822b1692 0x15cc0cd81af0676))) (q (q (w 0x1f741bf837905b6 0x54c512829303da 0x20443a680278656 0x131439f4403858a) (w 0x1ee2201c0730806 0x1ce0398403098a 0xd3a201c4d1157d 0x88c0cd81af04e2)) (q (w 0x108e0f6887906f2 0xa023a6c37309e5 0xde411182b5035e 0x7b43ee8879144a) (w 0x2dac36f832b0526 0x2adc36e86810dda 0x29e41e589f08503 0xdcc4118af30ad2)))) (q (q (q (w 0x13cc21383770336 0x2046268843109e2 0x1a04376848f0de6 0x1bc437586dd0dce) (w 0x2dac39348e7865a 0x1c3437881a710f2 0xa0614088e708be 0xa0438a88bf0df1)) (q (w 0x25bc146837c8503 0x298439c48e78bba 0xa0448ac6e11217 0x1cc2cd82e9058a) (w 0xa060d3887880e7 0x115a412c82505a9 0x13cc21d819b151e 0x11a41e086470c16))) (q (q (w 0x1ca4268843b13d2 0xfe4527460b8656 0x13c42cf85a10782 0x13444118af31196) (w 0x11c46186ac92ef 0x2bcc3c0498f8086 0xbe43ee499f873a 0x1e8c39485dd03da)) (q (w 0x256620b895885f3 0x29f217cc78105f1 0x30416b49df89a2 0x2952060ca8f01fe) (w 0xb4c51849f1868a 0x136c2d089830b62 0x185c30885f70bf2 0x2400d4a1f8366)))))))) (q (q (q (q (q (q (q (w 0xb4c22b4a4f8022 0x15c42fb8a3114ab 0x6cc2b485b30c2e 0x25145b34617943e) (w 0x59c18e84b5098e 0x166c11182050612 0x97452786d100ee 0x15c42a28a55058a)) (q (w 0x185c0b789990ad2 0x1e9c08e837706e6 0x293c368809f0d62 0xb14195872b04ba) (w 0x2d9a30bc32d0dea 0x24040a48945898e 0xdf250fc2c50646 0x185c50f833b0506))) (q (q (w 0x125423381110b6e 0xb1422987110b36 0xcb437a832b0e56 0x251a2dbc7c30e86) (w 0x19143104617868a 0x89c1e982130786 0xa7402e80ad13e6 0x25f4512861711b6)) (q (w 0xba408e84670f32 0x54c38886b10f4e 0x1bd230bc453092a 0x1d0c2db86171162) (w 0xb1422f45b78f86 0xadc54a46178b36 0x191658a88248c43 0x287e0c981a30bb9)))) (q (q (q (w 0xdfc1bd829d12dd 0x185c3da4a4f943e 0x1d8a039c0730b6e 0x1cc380876d025e) (w 0x4be5b5871a80e7 0x181454745b78662 0x15c416b8b0708d6 0x19ea30bc6210ae6)) (q (w 0x69c36f4a558402 0x2a561bc837b0526 0x27a2039cb5f00e5 0x7ec00d4ab989a2) (w 0x29560fc8a54957b 0x1454564c32d0dbd 0x1c5c19786e095ab 0x24254aca9515aa))) (q (q (w 0x181c4b74ad5883e 0x13cc54781af15cf 0xd14268888113d2 0x9c3934aed9422) (w 0x51c467809c804f 0xa7c54048cf8022 0x1d0428a87289503 0x9e013873e95e7)) (q (w 0x2bd6190823f0121 0x11be021804708dd 0x157a140c32f0501 0x29446d4af9898e) (w 0x28941a28229160f 0xa4c28a81ed10f2 0x2ae43944b138656 0x23be25a88ee9573))))) (q (q (q (q (w 0x11a2595c1b702cd 0xe741cf878109a2 0x2d3611d852c9693 0x19b25a8c4b516cd) (w 0xcb437941b7836e 0xcac43c466d8e82 0xa4c0f6822096b3 0x2dde196837a8443)) (q (w 0x115a14ec29d0bb9 0x63c46b4835906a 0x7b45ac87a516f7 0x2dec11447a58526) (w 0x2dee14981ed16b2 0x21e25bec4210de1 0x28cc2354b85865e 0x185e26885710c2e))) (q (q (w 0x202a5c4c4d108d5 0x4ec059c1390166 0x19da405c59d0222 0x2e2e407825d00ce) (w 0x293a5c7c32b16c1 0x18843224a4f944a 0x293e1968a4f0c8b 0x19c49d82fd1201)) (q (w 0x12d4263801b16ce 0x206441781bf119e 0xbf616286b3101e 0x233c09f80670035) (w 0x2b541d24b91837e 0x2740df813700ce 0xedc4188363009e 0xb14417859d0222)))) (q (q (q (w 0x1b445c5893a9063 0x24ee162800b0012 0x4446781bf0da1 0xb14417893b0cee) (w 0x2342368c81904ba 0xbe2368c6d10096 0x2d641a28343035e 0x1b443948af30656)) (q (w 0x20c426286ad0f66 0x1b460a28b2a85f3 0x1d0217cc07305f1 0xbe603982f91062) (w 0x1e9249dc4450b01 0x2dac36f47a58656 0x166c08887a515ab 0x1cc17c86e10de6))) (q (q (w 0x204430542f9858a 0x119c5a484d108de 0x17da305c9df082e 0x28940608609153e) (w 0x20e420b860b13e2 0xba408e802713be 0xb1426284d108de 0x182e23388d08183)) (q (w 0x2bce09b818f09e5 0x182e268860b0092 0x182c07989e90dd1 0x131426880730486) (w 0x1cec40887388c17 0x1ba457683788dd3 0x9c06087170526 0xba408e84c50c16)))))) (q (q (q (q (q (w 0x2d24268846f058a 0x3cc537402788ce 0xbe2060c7a50fba 0xcac0604027804e) (w 0x9c370859b15aa 0xb1403982f909a2 0x1aa43be8a4e804f 0x166c56c40c18f3e)) (q (w 0x1ab43c08a4e85f3 0x2adc06082f90f46 0x9c0d387e91216 0xbe4386402796be) (w 0x1cc41886dd156e 0x232a060c0270dfa 0x1c1a305c43b11ca 0x304387870d11d6))) (q (q (w 0x1fbc36e46e9804e 0x1c3c26886e9098a 0x9e5af80270182 0x1ec19380b70fa1) (w 0x1cb4480823b0a76 0xb1435b832b0e4a 0x30635b88d0816f 0x6bc4b7878f0fb9)) (q (w 0x251c060872d16b2 0x2dc35a87890f56 0x8fc39240b7803a 0xcec44e83210d3a) (w 0x20ac396832b09ce 0x1cc1628831016e 0x2de01387130e8a 0xcb443c8b6b0e59)))) (q (q (q (w 0x1bda060c745034e 0x9c38980c1016e 0x1bdc45f8744816f 0x9c38980b7098a) (w 0x2de2558450804f 0x30618682bd1015 0x1d8a013cb5f004d 0x20c43b584d10c16)) (q (w 0x22c2228c02700e6 0x1ccc22886e50b6e 0x11460138769004e 0xd2c255c17508d5) (w 0x18cc2bb88371642 0xcc432287dd0c2e 0xbe43b5812f09a2 0x1a543af82e9023a))) (q (q (w 0x1ccc22884c50dca 0x2502013c0270e02 0x2d7c01342f98962 0x1ac43d38b12804f) (w 0x2e421a5c76d0e22 0x206412e880f05fa 0xb14417834b0e56 0x1e9c08e8a4f0dea)) (q (w 0x1c4435986b10f0a 0x9c03987430eda 0xcac49f402796be 0x169c25a853712da) (w 0x3c1de42fd9672 0x1146024813a8697 0x4ea273c93909e5 0x7fc4fa413b8212))))) (q (q (q (q (w 0x63c27384548b6f 0x139e2db81370752 0x139c30bc25d0ce5 0x139e088859b0e5e) (w 0x185c35d8067101d 0x1c545bd872f09ce 0x1f0c1db81110ee2 0x8e42ac43b78b36)) (q (w 0x7dc0f185170466 0x8ce2cd82c7042a 0x42409b818f10e9 0xea42db82330ce6) (w 0x108a273c72f1196 0xf1427382930656 0x1ebc35c82e90f3a 0x108e3df8ab70df2))) (q (q (w 0x19ca273c6bb101d 0x2340df8067119e 0x1cbc11984e7011e 0x21f43b88ab70df2) (w 0x108c0288771078a 0x1cc55b86f9076e 0x9c3b887c30e2a 0x1cc5af874680e7)) (q (w 0x1ce01387b9004e 0x1602119c4a309d5 0x131403943b788c2 0x108e45f87c280e7) (w 0x1dc421180730df1 0x9c3a380270e2a 0x1ce38586f8804f 0x1a62013cb5f004d)))) (q (q (q (w 0x108e10081f9113a 0x33a273c44d04a1 0x1a62067c44d15e2 0x2954172425184a2) (w 0x185e10086988b6f 0xdb2319c2011405 0x103c13e8083011a 0x51c0b38323064e)) (q (w 0x944226869884fb 0x1d5c172820103f2 0x11cc47042518262 0xbcc2a28581040a) (w 0x1ad62cc88370ad2 0xbcc2c082050b05 0xe9a2c1c5990ae6 0x33c24588e1009a))) (q (q (w 0x11cc2c040cf8b32 0x160c2d88545019e 0x4c435a84cb0b32 0x33c13e8676819f) (w 0x21fc172820103f2 0x9c1288133004e 0xc4c15f80270626 0x7e44db40cf804e)) (q (w 0xd0434982e50402 0xafc2738599057e 0x4c406783410eae 0x25da067c0270626) (w 0x119c4cf89df082e 0x7e413e86828267 0x94643f82e50402 0x33c239c4670929))))))) (q (q (q (q (q (q (w 0x160e4af83ce819f 0x4c415f84e70b6d 0x9c18980cf092a 0x1ad615f8580819f) (w 0x2d9a374c0ad11b5 0x1c2e26384b5083e 0x1454392cb6b0e31 0x2dac17e47818e62)) (q (w 0x1e2610d85cd05fb 0x173442f82fd06f1 0x9c3c082fd8f12 0x5fe0bf836c8f13) (w 0xf023d2ca330201 0x18143d243938726 0x36407685d30f4b 0x1a543af81ed1026))) (q (q (w 0x20341048775025e 0x1ccc24a84670ed2 0x9c08e87890e92 0x139e08584e6825f) (w 0x4be0678b37025d 0x9c1a0841f16e9 0x1eae59b87308f13 0x2522097c789025d)) (q (w 0x202e26384b5083e 0x202a273c2cd09cd 0x107c4c6412f825e 0x4bc407c4c7096a) (w 0x20465b5872a825f 0x9c3ac83410a2a 0x33c59b87430eda 0x6a067c12f0e22)))) (q (q (q (w 0x33a097c2c10402 0x7e430b40cf898a 0x2e1401387248c2f 0x1c9601386e3034e) (w 0x20ae1a08b6b1529 0x173459c47258e4a 0x1ad422588318992 0x1c96392844b8b32)) (q (w 0xbc243cc34116a5 0x125243ec043008a 0x2b7a392c0cf0e4a 0x2d5437d48cf8336) (w 0x1bf41bd832f11a3 0x1c3437f8341156e 0x9c39286dd034e 0x21d43b14725819e))) (q (q (w 0x159c2998a9291b7 0x1d7c38d89e314d2 0x2afc2678b6b0d2a 0x65455f84ef0ec6) (w 0x236e3b188db034a 0x10fc58a48eb8dca 0x24e6075889508ae 0x33c39288eb0e01)) (q (w 0xa4c19783788e4b 0x1d641a0881111d7 0x33c37a876d004e 0x2a02392c7250e22) (w 0x1bb437386f30682 0x250637186dd0d02 0x21e40d387e90ead 0x1c9424780cf1282))))) (q (q (q (q (w 0x13443f74977804e 0x25044bb870f13eb 0x1c9424780cf004e 0x1dac20187629283) (w 0x2506392848f1282 0x14fc0fe84630a19 0x85e29d821692ef 0x1caa501c4b115a5)) (q (w 0x1d0c1a088eb12ee 0x1e143d386b1149e 0x1d6438886f50eda 0x9c06787251282) (w 0x9c3c086fe819f 0x139c30b82e48e4b 0x1c940138757057e 0x1e0601386e30f12))) (q (q (w 0x2a02392c7890e49 0x1e263a8874b0d22 0xb943c4833b0845 0x1b8c3c08725057e) (w 0xbf2211c0270dfe 0xbf640784230682 0xe941d3804d0319 0x1ad417281f90402)) (q (w 0xbf42cc84e7057e 0x7e4100869c831b 0xfe446786508e4b 0x9cc27884f308aa) (w 0x15c42cf85a105e6 0xd042d988370ad2 0xd0443e85690836 0xdf40c7827c8f03)))) (q (q (q (w 0xb7439486770526 0x2cdc0fc81fd0402 0x267c3c084d1115a 0x4ca13ec0270682) (w 0x9f421141338c16 0x94213ec18d05fa 0x134415f84f3031e 0x63417e827d0f66)) (q (w 0x13440994251804e 0x634128870d0e1e 0x20aa099c4230682 0x4cc21186dd0896) (w 0x1bcc2688780831b 0x1bc43738423031a 0x234c41841338266 0x1cc45a9833b057e))) (q (q (w 0x9c0a98755156e 0xbca0c6c13310f2 0x9a413682519496 0x2b0427c84d5133a) (w 0x1bfc1a0837d0fde 0x69c0c687030d0a 0x1b92099c0270266 0x5620c6c1331016)) (q (w 0x6940a184f90146 0x115c30685dd087e 0x632051c0eb1272 0x4ce099870111b6) (w 0x7fc0c6c1cb001d 0x9f625a84c700f6 0xb340a38b0f002d 0x1fc25a801685fb)))))) (q (q (q (q (q (w 0x8ec11a817f02ce 0xb340a3889d064e 0x5fe16687d880ff 0x25320c2c18502a1) (w 0x10fc080442381b2 0x29e42d8444b8876 0x293c371460b9526 0x1836348874b0ea2)) (q (w 0xd0428a89d115a9 0x4cc01384c50c1a 0x1b741a089d08c1b 0x9c262860d0dfe) (w 0x27d436e460d8266 0x24ea3c0c70f098a 0x1b843c4c599057e 0xafc3f547b3898a))) (q (q (w 0x11140d3837d10be 0x2e1c50687ea8fb3 0x1eca405c4450e62 0x9c40583410fb2) (w 0x1ece09980cf0c1a 0x13fa3ecc1fb07e1 0x1cc45aa87190502 0x4cc22980270dfe)) (q (w 0x107c5be44ff8c1a 0xd045a984c508a6 0x4cc3c084ff0266 0xb2c2c044ff8f66) (w 0xc840c283268c1b 0x111c22487a9030b 0x131409947818afe 0xcc410b871a8f67)))) (q (q (q (w 0x1e943ba480b8dca 0x2b1401581e90ba6 0x202c159862105ae 0x1d7c25884c11292) (w 0x47423386e50d2a 0x29d23d2c0270e92 0x1c1433d832510a2 0xcc438d8917116a)) (q (w 0x22d433d47058dca 0x2b140f6871b122e 0x12c42608705170e 0xc4c3d2833b0e0b) (w 0x1c043a480cf059e 0x11143d9802709fe 0x13ac47947a58266 0x11142db81070216))) (q (q (w 0x1e9439984b1057e 0x1e9609984ff019e 0x11a44a1862f12b1 0x167c2d080fd0416) (w 0x1f2c40684030ae2 0x2052317c4d11046 0x1c142bf83210b9a 0xb3c189862f0676)) (q (w 0x1a543af8133019e 0x1b9401387010e92 0x13fc3d2876b0f66 0x1c164a184f08c5f) (w 0x167c2d082f30416 0x1f2c411883701fa 0x202e26886950ebe 0x54401a817d026d))))) (q (q (q (q (w 0x5f62238449074e 0x5f4285c50b08c9 0xb94190892b03be 0x202c19d82bf0dde) (w 0x1e943b5862f0e66 0x1a5c3a48133019e 0x1ecc01384ff0e02 0x23ac38586f4819f)) (q (w 0x1d641a088110eda 0x33c013876d0e22 0x1fc455e82e6819f 0x5f619587dc8267) (w 0x13fe20d84190ad1 0x6bc1be80af09f1 0x1c2e26a87b08c5f 0x1c2030c06107a9))) (q (q (w 0x57407383fd048a 0x183c2f5814302b6 0x2bc41285f70be2 0x19ca038c4f91566) (w 0x97403f80e784fa 0x1d74159817d0e5e 0x1ee43b88ab70df2 0x1fe01380cf0e2a)) (q (w 0xcf41bf86450539 0x1be40d3821b067e 0x1ebc3c686b9098a 0x1fc53b87150eba) (w 0x33c3b887c3004e 0x2ac134831480ff 0x2ae1bc837b101a 0x17cc0d7829706fd)))) (w 0xa1c1eb0ba6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2555858464787801225028059822866436),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(19,9371954901326381654134),(24,3136275280045185146885),(30,974901),(48,653656521952603979258330742788),(49,9740205143287027277828),(50,9740205152083120300036),(52,972878684850667652),(54,2841068829720212439069),(56,72592239132930856615031672152339654637918129433493510),(57,76772545497186833699143721),(58,36225682096807535594837934640947404933),(63,9371954901324368101429),(64,108312365498509),(68,14942214005766452543494),(72,15704809629),(76,16510238803),(77,160626238498417080042890779954383341879300),(78,95668115996806),(81,132044513904474659033111606572674298650630),(85,10779444394223497818306167185896813490774755819524),(89,609131788111892360949530804361),(91,963886882651070610),(96,972895729294418073),(97,382836206641291283),(98,57430765657770610398552216),(103,9371954901324368175222),(115,9371725201250966454398),(127,10256632915856673923090),(128,10256777031044749778962),(129,101167352012950),(130,10256777044239291965458),(131,117108659921043),(138,139652339007607),(139,819742003801809042),(140,963857191877664914),(141,963870386419851410),(144,1512804170622910521365),(151,8264956594971798028384),(153,8264970106870728769632),(157,7969822202789545271432),(161,8861223495226687697581677754725113817638258130948),(167,14698250387),(190,292763116193030185),(191,16510574739),(193,117658147291287),(194,981882586711425170),(198,8043699245580110889093),(218,1947304459941199242945950717706246),(219,783714856385847430),(221,869290396399902854),(222,1013405584475758726),(225,8302007697010741919880),(229,129204227440780),(235,216196424365539363),(238,100067236438181),(263,1324083581899038754),(264,1324087980348211239),(265,1324087980348203042),(267,1144043513002328237),(268,1148553160882380863),(272,2398315445104255746056),(281,139653010940062),(296,4686004479955556556838),(298,7010559980262168699034),(299,12953493657),(301,122106009318114567425245218),(302,11611168925),(316,1053962173263577112),(318,11611119749),(319,131403183644834),(320,436884901003075613),(321,123151745294385),(323,106179065725941981353646033718396168765444),(338,1582186420220897410657437207363590),(341,12886352044),(343,25692736069540179337207812),(373,1157531219254452268),(376,34088551759894),(380,128657156210752),(382,981896880563921043),(383,855785096552431766),(386,116559843721348),(387,1053962173263609884),(421,1053962173800874181),(422,311984466314865308045613858822),(423,311984466277931287501548421126),(433,100617260753046),(437,140200551514246),(456,869290396399935622),(457,21763284487978060213174276),(459,77378373727311667429376134),(460,89070240825411),(464,6509797393),(465,887298196832829572),(466,109412279795844),(467,950348591616016516),(472,35738154696721),(473,1459208065542299652),(474,1459212463857246217),(475,135254226018482),(476,532378599941069271115811201170),(478,116561924366468),(480,21878079559),(481,21878194247),(482,1753287),(496,12950091770787864870978),(497,53330676514833),(498,923326993851793540),(501,60476360892425),(502,35738289086509),(503,986377388634980484),(504,1058434982672908420),(506,128657491853447),(513,69825498636361),(520,116561454334093),(521,8053751836),(526,15034097868),(527,139653749145792),(528,15705219100),(529,5704687635),(536,53331213426705),(538,12396644407632368042000),(539,101167217877155),(549,10256772556582583205911),(551,135254628540563),(552,972878684850667655),(559,135254494585010),(567,64877494984711),(569,123159866671191),(577,999917878962077846),(580,1053962173867556888),(582,1108015265000865956),(591,5435921009891978467442280800428048),(597,4353854987594686259231),(621,12913153249393756520478),(622,12913288357932669026334),(623,12913288357382577635358),(626,140200686051481),(627,118208037331091),(628,1008928926708973726),(629,1144037465621479582),(639,8523472958),(642,16039673904),(644,12148121763),(645,118761551708325),(650,292768064196681769),(655,737830399072475484677902450700),(658,166074080067982920634036317751200314540038),(678,4686022498755132506159),(679,1648386740300103726),(684,139654017663150),(685,572022031177752667),(686,382835107532316694),(687,1144042962843959422),(692,69826371108926),(694,1153021564259057717),(695,292763115253374996),(705,21103644608692608862532420387251535878),(712,1076413642154975273),(721,1837537925454970970),(726,1108003718786637977),(730,382843355748802580),(731,864790646204022848),(736,684607623009796120),(740,1468220762892083268),(743,14351864145614343290884),(744,14352044320389790793794),(745,14499438098204019703812),(746,14647012050793696116740),(747,1582191371073917402547305542893572),(748,14794586003383372529668),(749,14794766178158820032578),(750,14610172612439680614406),(751,15089733908562725355524),(752,15089787958356128956422),(755,3252489),(756,3350793),(758,3219725),(760,14351918195407746891782),(761,14462598659850004201478),(762,1801509128436007002),(763,14794640053176776130566),(764,3187039),(765,387348603703902224),(766,1703885825068828578298268649308164),(767,3252501),(769,14290742551528546694413213609819742212),(771,3252503),(773,172883050334384572895324311351765923659782),(774,16510501027),(779,819754649057902646),(780,3350817),(782,3252519),(783,3285287),(784,32988905840659),(787,869292046472691846),(788,3219773),(791,53330676531217),(792,3350845),(793,99516876472360),(794,193137991266166129909121024006),(795,89070240825351),(797,3219781),(800,3252551),(801,3285319),(802,119988322837214792702468102),(804,571992890830938160),(805,14499618272979467206722),(806,14610298737421724516418),(807,216197523877076997),(808,15053020595190753755202),(811,3187055),(812,119988322837214792702394374),(814,89070240825423),(816,3219821),(818,135254024577187),(819,89070240825416),(821,774708206148550700),(822,7896017197248293642301),(823,1837537924649664558),(824,89070240825384),(825,1144003375592931454),(826,729668911339962396),(827,963859390498111574),(828,810737003167514676),(829,864780198695960640),(833,954852191243370580),(844,819744202422255670),(846,89070240825464),(849,135254024577171),(851,15100477524),(853,729666712316706840),(858,16510501045),(869,423386199433338905),(872,87421711753356),(884,1947311891812675323878802223988742),(887,12752167066),(898,262472608248019519146930978822),(901,69825498456095),(911,1204372281246265590376355069062748188170043396),(914,99516876472440),(923,1053962173800874068),(926,135254360080531),(934,436900845264035901),(937,238718271061565460),(944,986377389238960260),(947,16510501047),(954,531458844581601302),(955,139653681946750),(956,117111747092643),(957,7121240444705097097350),(959,117108324352147),(960,959382729575989276),(961,16577446042),(963,17114259626),(964,14430150837),(965,77682560577619534917410966),(967,14647012061241271173124),(969,15705219192),(976,15100477468),(980,117109464334364),(981,101167284011060),(982,9076852038740842266786),(984,53332622712863),(995,35738289143853),(996,6510190624),(997,423386197889835030),(998,436896996973273119),(999,52594619603403980974112900),(1000,8707723487088370475148),(1001,2150158270771006118228631549427716),(1002,4685968444011913396272),(1003,32989040254996),(1004,71031070402927602988892294),(1005,436884902144081945),(1006,270245118056177705),(1007,8707655931444088512657),(1008,193140408490553001469529890820),(1009,9445876949318237659189),(1010,292766964349378585),(1011,2398346970301647265817),(1012,69825498636320),(1013,14430126258),(1014,129756667609221),(1015,53332622712861),(1016,12349513875),(1017,9076770979996407218326),(1018,106115691053190),(1019,2150158270771006118235229424582662),(1020,1004422574141300882),(1021,141295700672576),(1022,77682191642742458437296268),(1023,954858789118541908),(1024,2097325),(1025,25994856929566480065085456),(1026,47834460618772),(1027,8302007716801951219848),(1028,12349513891),(1030,531458844581601318),(1032,1144037463540105260),(1033,30240126828564),(1034,17181597867),(1035,140203706269879),(1036,12282355885),(1037,8080529683332478509190),(1038,1107991623554752662),(1039,1148553157259223190),(1040,7932924204995184164908),(1041,572024229395619902),(1042,119988322837214792366923782),(1043,8744765617115316879404),(1044,140202833797310),(1046,17114693825),(1047,100617260621981),(1049,819688121087402004),(1050,74357129233564148364386324),(1051,69825297104947),(1052,531476438915391510),(1053,869299743725060230),(1054,1582191373794443236556237485244420),(1055,9408947493956786569394),(1056,59380137852945),(1057,1744450650320982405170890815881220),(1058,7121267469050499432582),(1059,12349513892),(1060,855781796339744914),(1061,7121267466302190198918),(1062,12953510042),(1063,382838957232390169),(1065,64874877435911),(1066,74356870835014338048475289),(1067,53331213467656),(1068,135255903486023),(1069,9076545725788607512624),(1070,328785314464317460),(1071,98960409002033),(1072,17114341549),(1073,382835108740366361),(1074,15838257189),(1075,382851052867067929),(1076,328785314934104084),(1077,13221142548),(1078,1148553157191975062),(1079,436884899660742676),(1080,515036254982392440543783493668),(1081,3578961113415510466589),(1082,6510157856),(1083,3579051196402905620505),(1085,3136275291040301424665),(1086,4161200135),(1087,12148162733),(1088,5839167508),(1089,436884902009765917),(1090,1947311891813782304172406491709446),(1091,436884902009741341),(1092,35738154803232),(1093,53331682893849),(1094,391847256133091353),(1095,91818415226921),(1096,9076766473646993752159),(1097,46733271146516),(1098,46732801245204),(1099,13154680941),(1100,53331213451272),(1101,436889300593090585),(1102,12751970451),(1103,8255086612),(1104,382835107532316680),(1105,118761551593651),(1106,7969952807730374017158),(1107,436889300727308305),(1108,531454996156563478),(1109,495449290224181289),(1110,1482916),(1111,9408947486809759867030),(1112,46733271146525),(1113,85771571798148),(1114,981896881704902803),(1115,17114480818),(1116,531478088451285062),(1117,4361195967071038955705380956799110),(1118,609131789255712046171119886356),(1119,436884901539946525),(1120,59380138057776),(1121,531472590490353686),(1122,270246217769132073),(1123,106179065827373837924096108857483312889862),(1124,1108005919353659590),(1125,5839167556),(1126,5756068744873541599253),(1127,123616244075262640916799494),(1128,12147064872),(1129,14698397874),(1130,60479649423377),(1131,972865490711134217),(1132,1153061708850094270),(1134,1582186419313723367543556622385158),(1135,118210788900975),(1136,130856313733286),(1137,7969885235041178214486),(1138,35666890770368059539005509),(1139,8032148663392491718352965956927494),(1140,15839371428),(1141,292768063659778077),(1142,14966071376),(1143,15704760453),(1144,130856313733159),(1145,999917878962176150),(1146,1153061708246114494),(1147,382838957366747165),(1148,46732801245209),(1149,382838957232504857),(1150,47834460495897),(1151,129205368406189),(1152,129205368447149),(1153,1148553160682094782),(1154,104465954168967),(1155,1008904733694394464),(1156,101165808427143),(1157,810701263603138589),(1158,112711754424490),(1159,1153061708849963198),(1160,104465954168982),(1161,8670771450496058425507),(1162,810733701343748148),(1163,12752101539),(1164,129756667994276),(1165,1148553160883159135),(1166,129204428841123),(1167,67078128689202),(1168,14094360754),(1169,3286111874179291240596150509764612),(1170,140203572158634),(1171,12949965645805820968966),(1172,554626153516774707917492453380),(1173,117659959255191),(1174,571992890495377446),(1175,247722721268752392),(1176,1582191373794258791633498526580740),(1177,128657491853432),(1178,14966071328),(1179,436889300727308313),(1181,135254360367282),(1182,15905456176),(1183,1053962173263740972),(1185,262472608100405034160608231430),(1186,1053965472738025568),(1187,35738289143849),(1188,1053962173263904832),(1189,1053962173263806516),(1190,5704417299),(1191,4427655473586143207449),(1192,328789163828871193),(1193,436871705521192977),(1194,2576128492272046993798200480104454),(1195,15906586744),(1196,2656650927478499573766),(1197,109406776270916),(1198,21103685173510305193048165337413173254),(1199,2576128492272047016320048250077190),(1200,16039903280),(1201,46734747344921),(1202,7858853460685424500761),(1203,436884902143926297),(1204,1053962173263822902),(1205,1008892082800304153),(1206,130306759098420),(1207,119688341966159519812812806),(1208,1677885447),(1209,9076653868811560468503),(1210,4989943235028162873250335076589576),(1212,101167217918125),(1213,106115154485421),(1214,35738154770464),(1215,684613119762669589),(1216,77682560577619534917451926),(1217,6107602964),(1218,4685909895567288705056),(1219,118780097962339320396300292),(1220,436884902009741337),(1221,436884902009708569),(1222,128657491853352),(1223,117655663714311),(1224,119311239938145),(1225,572024230804701231),(1226,69827176611919),(1227,88858040206233278605443080),(1228,572024230804463647),(1229,1724197948860421944642633392504836),(1232,141304291393633),(1233,141300130111585),(1234,427877700808679444),(1235,292768063391211537),(1236,35738288988192),(1237,46734747656212),(1238,5704802324),(1239,105784551419031454325391380),(1240,237713202667162534831030665222),(1241,6510329933),(1242,6510207008),(1243,9076599814069012185220),(1244,53331616079897),(1245,184665178586120197),(1246,46734680629268),(1247,647216),(1248,141300197212256),(1249,292756517445337105),(1250,105565264314520),(1251,12953510069),(1252,2147688455),(1253,141304291655745),(1254,328785315336847385),(1255,26391030841349),(1257,1053958874728734804),(1258,13154754724),(1259,743134073912107033),(1260,172876403707595627457809703618777637322758),(1261,283744370790965268),(1262,106115154485412),(1263,4686004472810408943686),(1264,118479416146543790589607942),(1265,105564659392553),(1266,819754096349077556),(1267,1153027620230922289),(1268,544987237797502998),(1269,184663529318678545),(1270,292768063391244313),(1271,90712930852872),(1272,572010483352567839),(1273,26391030816776),(1275,9887945731261939687428),(1276,5435834341092132150764012633718788),(1277,980472087565787576298069237766),(1278,19607695129203419520865495694713159684),(1279,247724370804678691),(1280,8052280037359399938320097612021766),(1281,128657894580320),(1282,17614096571487847502423012084151386128),(1283,129753378627604),(1284,100063477383175),(1285,696387),(1287,6510215247),(1288,794703),(1289,139646433230876),(1290,30239724216328),(1291,9408947492305572814943),(1292,436879402505281544),(1293,292766963879583761),(1294,6107603012),(1295,119686534126683053747314694),(1296,12349513861),(1297,83569393934360),(1298,571992890830872617),(1299,386269332112014665571836854288),(1300,70730204146705235658973346),(1301,23576045938032255156076560),(1302,328785314866995220),(1303,116561924366477),(1304,61026049794084),(1305,6509813783),(1306,8707732492637753811089),(1307,53331682861073),(1308,292766963879616537),(1309,6678496064539347533868),(1310,12349513772),(1311,2150145891370502493887248864509958),(1312,572024230268117079),(1313,9445881518899972260015),(1314,14499438109751106387972),(1315,887309743919513732),(1316,9076622342513851834518),(1317,572022031244574771),(1318,963870387829194903),(1319,314460346467232055938534055942),(1320,128654404575399),(1321,14757782585029880373266),(1323,436884902009823263),(1324,9887797121270665052173),(1325,1058441031262027910),(1326,328798509677707289),(1327,436865108451442708),(1328,53331213426717),(1329,328787514561429529),(1330,10967429190484894341787974659660201990),(1331,572017632325853267),(1332,60479649685552),(1333,205521622862499596563317391364),(1334,3578997142212260896793),(1336,423386197889835033),(1337,572022031244836955),(1341,69823350824992),(1342,531476438915391558),(1343,1582216129874555527191914881269764),(1345,74356059205296692592320662),(1346,495449291700437025),(1347,53332622778400),(1348,9076653868811560444054),(1349,104465886896278),(1350,14646958015296628400136),(1351,10256632915856673923093),(1352,53332622417945),(1353,314470320990737138909272211462),(1355,106179065827373837923690248959914928029700),(1356,119988322837214792366891014),(1357,2150175607069896720337866078683142),(1358,1004420376862843026),(1359,436884902009708561),(1360,973056536625205464232729034756),(1361,118780098020886115820675078),(1362,531472589483565078),(1363,15839297573),(1364,292170473846228521325665894420),(1365,1582191373794258791636246970105860),(1366,391847256133115929),(1367,123159597285404),(1368,53332622319625),(1369,14610258190179724689414),(1370,2555776747748813120732280580546566),(1371,46733606690845),(1372,529890325310404170320494034966),(1373,436893148413927445),(1375,6510329929),(1376,69825498669088),(1377,47834460495901),(1378,32989040255012),(1379,819684822552518693),(1380,6346382558636177530924),(1381,106115020243097),(1382,106115020038291),(1383,135801364340898),(1384,8818602111012737089687),(1387,9445881518899301408958),(1389,9371761239394169684094),(1390,4686022498754461417503),(1392,1067448780742549666),(1393,35738154885167),(1394,982944340424173133789904551940),(1395,84327261742431616452657158),(1396,720662262378012805),(1397,53331213131801),(1399,1153061708850118839),(1401,7969682573058013667422),(1402,104465551351965),(1403,9076761960700578291864),(1404,1144042962843574398),(1405,2097387),(1406,25994598652619354292748296),(1407,1107989974287311014),(1408,1107991623554752678),(1409,96768634421388),(1410,8634058123374821933128),(1411,1947304454500553425822304320954374),(1412,53331213467716),(1413,3579060193705750372372),(1414,17181794477),(1415,129204563058842),(1416,436884901540003869),(1417,21103441737545783171354252964738039814),(1418,119988322805682997972582406),(1419,130307900031154),(1420,120409275383965),(1421,129205569732783),(1422,184665178586136593),(1423,436871705521209361),(1424,572024230804963375),(1425,12148162723),(1426,15771918490),(1427,14160666644),(1428,106114617524378),(1430,163424407381511107640194809860),(1431,5704458259),(1432,129205368430765),(1433,46734747541529),(1434,128657156128822),(1435,1507509),(1436,2097357),(1437,12027714032506381869073),(1438,140203572158637),(1439,60480388079689),(1440,1107991623554752551),(1441,7969700589106730508421),(1442,328791912876417049),(1443,531454995149824019),(1444,963840147165290563),(1445,2097261),(1446,130857723322541),(1447,129756667682949),(1448,1053965471798501472),(1450,1482925),(1451,128657491927237),(1452,292763115857453088),(1453,3579051192005664382998),(1454,100617462104217),(1455,12282405017),(1456,270245117720600596),(1457,100617461989529),(1458,436878302859436040),(1459,1053965472738410592),(1460,100067236470951),(1461,139653010686125),(1462,382838957232504851),(1463,15772188836),(1464,1053962173935091798),(1465,1053962171787223094),(1467,292768064196575261),(1468,1148553160681898150),(1470,128653330120732),(1471,74357239796917410003787938),(1472,7969822190145161535621),(1473,15704457244),(1474,292758717542432797),(1475,118761551708293),(1476,4686004472810408919062),(1478,17180852252),(1479,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be210dc05d1555 0x1cbc2af832f096a 0x169c59c853f0a6e 0xa7606787710b9a) (w 0x12d4263841f0abd 0xfdc52c4315819e 0x504264815d02b6 0x17b415f86ef11a6)) (q (w 0xdec146833b0be6 0x1be40d38b8506fe 0xa7454f8a57062a 0x1fc3a387af0d72) (w 0x1dc4013875d0f86 0x22cc130415d819e 0x8ec1b6808f04ee 0x157c08388b50a76))) (q (q (w 0x7ec25884c10ce6 0xcbc39788ad0a12 0x9de3b884c50df2 0x57413b84c500e5) (w 0x1fc3a380270e2a 0x9e06787710f86 0x2024039ca210ce5 0x1dd405e80aa80ff)) (q (w 0x1c2c157402b8056 0x7c40f48b5b1666 0x2ae360872711f2 0x2ccc0f881e9055d) (w 0x1aac34188f916b6 0x9f426384b505fa 0x1d342d9415d84ba 0x19f213bc5a1099e)))) (q (q (q (w 0xa7602186a916b6 0xe6c3be88670d91 0x57405542af873e 0x2c5447c40ab8656) (w 0xabc3608727165e 0x18bc10585dd16d6 0xa740558341125a 0x2ae3858a110656)) (q (w 0x57647c8b1511cd 0x572055c0270155 0x1640d6870b165e 0x1bc437681ad1142) (w 0xabc14e80ab0d7a 0x1bea055c32d004e 0x1f7a0aecb6b0656 0x1cdc341854300ea))) (q (q (w 0x974480889d0642 0xb1441788190ffe 0x2ae055815c862b 0x177458a878f05a9) (w 0x1afc4f88a9f144a 0x224c21180e501da 0xabc14e8a110156 0x231c54c415d804e)) (q (w 0xc8c0a483150e4e 0x2bc2128755058a 0xd041a182851566 0x1f6c1bf84f90676) (w 0x27c40ae86d3035a 0xabc14e8a110156 0x2334449415d804e 0xd0c0384315956e))))) (q (q (q (q (w 0x1f6c310837f1582 0xc5436986f1035a 0xabc14e8a1102ba 0x1c601380ab13e2) (w 0x2ae0538023152d 0x394449832b1021 0x9c03886d70f6a 0x57615b8b6c80e3)) (q (w 0x39402c81e91335 0xbf4355429d8046 0x97413e84c7096a 0x131c25a8278862b) (w 0x182c26a898486db 0x25ca1cfca7b06fa 0x234c264442594a2 0x14ec11d825e8a87))) (q (q (w 0x72c03d83f08bdb 0x9743598b6705fa 0x150e59c85428c17 0x266c00287e90209) (w 0x1bb6558812a8c1f 0x9c3b488f90d8d 0x200438d474d80e2 0x1d342e6870103da)) (q (w 0x2a4c2b0407180e2 0x151c13b89428e9b 0x1f541bc856704e6 0x9de385829f0446) (w 0x7f454985330d81 0x9dc4e287d50ab6 0x1b2436186bf053e 0x9de317870b0cfa)))) (q (q (q (w 0x2ce42538b1704f1 0x1b1416286ef0b4e 0x173413b833b0682 0x9de01386d70d86) (w 0x9da2e6c05d0451 0x167457f427780e2 0xd041118731040a 0x1d0442f837d0676)) (q (w 0xc640d684f309a2 0x1c43a18277004e 0x1c2e43d87388c5f 0xc84181827b159d) (w 0x1cc416282ff15ea 0xe7a3b5c33b0682 0x1f821cfc37d0546 0x41409581270042))) (q (q (w 0x1344219896f0c0e 0x13cc27c8b2f10ea 0xd141a081ad14f6 0x1c431786fc8f4b) (w 0x13e4215839e8c5f 0x6b456084ff1416 0xe7e13b81ad1392 0xcdc0d6897d0f49)) (q (w 0xd0c1a285f70c5a 0x1812316c1ad136a 0xdfc08283370c52 0x18b405480af0256) (w 0x13e459783450682 0x2be0d684f309a2 0x4b408280a915cd 0x134405780df024e)))))) (q (q (q (q (q (w 0x2cbc4da84f309f2 0x1c41a28341035a 0x9dc0d689c9073e 0x15dc10881da815f) (w 0x1e96298824e8c5b 0x282c4aa806f045a 0x1f840eb824e80df 0x1bc21383fd07f6)) (q (w 0x4ac2f885eb09f2 0x21bc55180e301be 0xd044b78607020a 0x282c59784f309a2) (w 0x26d41a283430be6 0x141c316406f835a 0xf344af8455045a 0x2a8c03782930fc2))) (q (q (w 0x414437812b01c6 0x25bc2f986070c3a 0x282c1a183450682 0x134427c89b5165e) (w 0x842037c1ad09e6 0x11542bb81db0452 0x187c11685070766 0x182431d864b1546)) (q (w 0x4ac07181050c0a 0x10b414b80a9025a 0x13e4268806f0862 0x2cbc4da8ac109e6) (w 0xd0c1a283411416 0xdfa037c1ad1392 0x1bc1cf41d7865e 0x29fa037c0af04ee)))) (q (q (q (w 0xbf43ec401f803e 0x131c25a82e516ce 0x2be37a86b304ba 0x8a451881251361) (w 0x18bc15e80ae83b7 0x4ca057c06f0e56 0x1cac0578317086e 0x2be03780270c5e)) (q (w 0x16cc1148125113d 0x84611487108267 0x49444f81db0b61 0x6a40cb81330422) (w 0x1ac4388829306fa 0x76e10082e48267 0xaf457a82118036 0x1bd4116c6ef028e))) (q (q (w 0x2cda099c1330676 0x2bc099824f862e 0x1bc13b80270c5e 0x269449384da815f) (w 0x4ce1be85b3051a 0x25bc30383410209 0x49c4f58133068a 0x220421e8711033e)) (q (w 0x1e9c5978457113e 0x9dc05780df0d62 0x21fc360406f80de 0x166c18440af857e) (w 0x4ce303860e820b 0x9de22681130909 0x1ba146c0e31375 0x1be2d4836f08a6))))) (q (q (q (q (w 0x1bc1cfc1e51159 0x254c099896e87fb 0xd141a1834110de 0x6b44da81ad051a) (w 0x109e017845c8267 0x18a41bf81e7066d 0x25bc2f9821f0baa 0x34c0798b1f0256)) (q (w 0xd0c1a281330ed6 0x1cec39a868d00de 0x1c2c3708319051a 0xff401386c3035a) (w 0x16a41b7845300e2 0x79e42f837c8267 0xff436181ad0266 0x16a4013845300e2))) (q (q (w 0x114c03886fd06de 0x4ce1fe85a906de 0x1d0a10fcb550e85 0x114c0388133115a) (w 0x1bc0f285a906de 0x1c60f289c480df 0x1bec0fd81f50ce1 0x145c1df846c8267)) (q (w 0xff63f8813283eb 0x10b602c805f1109 0x286c47d89d9109d 0x141e017878e886f) (w 0x10409289bd0859 0x17ae4f98996885b 0x2e2307c19713f5 0xcbc49f461f80ce)))) (q (q (q (w 0x2ce429b84ad060e 0x12b413c462d8b4e 0x5c0078b048c5f 0x18b625f862c8d67) (w 0x2632385c53d127d 0x169c25d853b095a 0x2a5c30783b08ed7 0xacc47d47b38f1e)) (q (w 0x1f662ce88548fab 0x8a23efc041160d 0xa7416c480b8492 0x25bc14688a10f1e) (w 0xa3621b89c306e6 0x16c42d9854b1361 0x203e2cd8300886f 0x20460d482a306f9))) (q (q (w 0x1a623d9c2b50f65 0x37c093482b8216 0x227c2d9482f833e 0x20c62fb865b135e) (w 0x20bc53d80f901ee 0x1bc276819f01be 0x291417a48519022 0x213c01187b290ab)) (q (w 0xcb445087b385ae 0x1eca43cc0e5033e 0x394093812906e6 0x21ee0cf8b768f67) (w 0x10de2d989a5086d 0xb5a0afc40102bd 0xdfa200c8250a0e 0x1282283c2a30346))))))) (q (q (q (q (q (q (w 0x57c22e44a1887a 0x26bc2d784a11526 0x57e2fb865b113e 0x4140fd81130d55) (w 0x88c12582050d82 0x55417281e503be 0x1b2433e86d502be 0x88a089c22b0d9e)) (q (w 0xc24102807180e2 0x50408984670306 0xdfc0d1859b0d7e 0xd0c03784ed06de) (w 0xc84377829f068a 0x44e35f833b058a 0x2ba250c4bb0c5d 0x2be3618113065e))) (q (q (w 0x18a089c0d71299 0x232c46189f30792 0x3a406b8a8f0baa 0x17aa412c8810c5f) (w 0x1d04248811111ae 0x63c412c8250dfa 0x1a3439a806f06fe 0x181c2f38b5f0dfa)) (q (w 0x6f441248858c3a 0x221419787171032 0x25bc2f386070c3a 0xd141a1834100de) (w 0x1a3c39d868d0e6a 0x20960578b5f0dfa 0x53433c84bb001d 0x245c191809d0296)))) (q (q (q (w 0x2e1438b89011032 0x217c412809f0346 0x2bc5af86fd0d1e 0x2be19d806f058a) (w 0x53630385e70c5d 0x158c2b283fb0869 0x3ac4d58a4e886b 0x1c0c200845a8c5f)) (q (w 0xb5c2bb896f0c5e 0x89a317c32d01d6 0x1040228685053e 0x2094283862e904b) (w 0xcb416b8573132a 0x115a057c0af01d6 0x20aa0a6c43b029a 0x14438c813703f6))) (q (q (w 0x7940ef89f30496 0x35c0aa82e50baa 0x1d5c248815f01d2 0x13b41bf818f029a) (w 0x1b141a2834300de 0x8ac3778141053e 0x293c39882bf0642 0x25bc19d874b0dfe)) (q (w 0x35e1a087510d22 0x1a643b084bb002d 0xb9411d869303f6 0xafc19086ef122e) (w 0x2e140d180d681d3 0x1cc40748719065e 0xcec03786ff149e 0xd04348874b0ea2))))) (q (q (q (q (w 0x12fc35e40af815e 0x3a625f86e081af 0x55606b814d96be 0xb5a0fdc0af00de) (w 0xf5c29a462f856e 0x7c430d85d30cc2 0x89c11485470426 0x1f7c2b2856713e6)) (q (w 0x26fc1bf8b130dd2 0x12fc36e43d7853e 0x57427683d70cc3 0xd141a1834103f6) (w 0x7ee03780af104a 0x12b436f8901060d 0xcec19584bf0976 0x7ec037815500de))) (q (q (w 0x12fc3714155815e 0xd04057815503f7 0x13ec13b40af80de 0x8ec2d3818509fa) (w 0x167425684a10a76 0x1b040ab88810daa 0xa7c475837906fa 0x1afc0a982c500de)) (q (w 0xf5e392884682ab 0xff618683fd108d 0x217c07584010b69 0xa443818a1f07fa) (w 0xde41bd8825053e 0x1c5a1fec7c709fe 0x1006197832d16be 0x4dc05a80b104c1)))) (q (q (q (w 0x8ec4808365013a 0x12ec256894b0a76 0x22043a084910222 0x1a3c1be81bd02ae) (w 0x100440c8b5f10be 0x55403783fd065a 0x35c03740b5815e 0x55625f86de81af)) (q (w 0x2d406b814d07da 0x248206bc06f015e 0x8ec1938185019a 0xb1425d84ad060e) (w 0x2d403780d7097e 0x35e13d8b68816b 0x23620a6c59316f1 0x165c40f41bd8b26))) (q (q (w 0xff62cb886c86cb 0x280a1b1c2c506c5 0x167413b4401896e 0x128601e880c84ef) (w 0x1d9a3b0c03d0ee9 0xc3409d47758b2e 0x1f1e02389588277 0x277a406c30d0fe1)) (q (w 0x11141dc458b8b16 0x207e1638a888773 0x18b200fc0a1003d 0x1054374462d9002) (w 0x20ae48288ba8dd3 0x1d242fc491115d 0x10414e4075811a 0x7d62c381f4853b)))))) (q (q (q (q (q (w 0x16b20a1c32b0285 0x7dc4ea45ad8b3a 0x221615f897890db 0x217a00fc041003d) (w 0x3b44c3485f8b32 0x1d61f38074915f 0x50a015c2d30055 0x234437e414383e6)) (q (w 0xde41f3c299053e 0xa7c35f48bb815e 0x136c1cd83e0918f 0x167c2d083fb08b6) (w 0x16c42b185650ae2 0x20c21f0c4ff0ad2 0x220441283e10a96 0x2bc27f806f09da))) (q (q (w 0x2bc1be81570326 0xf9c1be81a31176 0x1f5c37f41a3815e 0x251c19680eb016a) (w 0x68e05781a3065a 0x5cc0b8883705e9 0x166439e872482e3 0x152c105825082e7)) (q (w 0x3ac19687d684a3 0x2d40fd806e87c3 0x202c2b340b58346 0xbd20fdc6e90fbe) (w 0xf9e0b589990ae6 0x12ec2568b4d060d 0x151429784bf02aa 0x1ba40fd85650ace)))) (q (q (q (w 0x13fc1bc837d07ce 0x2bc05a825110fa 0xa7c0d1806f09da 0x1ba057c1a30dba) (w 0x1b62057c0af097e 0x1d6c5af80af0b0a 0x1d1405785850b1a 0x2be057803d0b0a)) (q (w 0x2d60078019136d 0x160405bc0cd016d 0x1bbc2cd82bd08a6 0x5cc17241558676) (w 0x18743074173857a 0x68e17489750bd6 0x80411183a511e1 0x11344e281e503be))) (q (q (w 0x194c21a85450d6a 0x68c02f80590be2 0xc840aa8825137e 0x2bc14f811d06de) (w 0xcec03784ed057a 0x5562cd8343068a 0x1bc3d089ed015d 0xf1428b41a382aa)) (q (w 0x2cdc17d81f483f7 0x2204183811f0a56 0x1bbc19384bb095a 0x1bcc21d86b5016e) (w 0x67c03782bd08a6 0x68c2cd80af1352 0x10b454641a382aa 0x159c2b1854b0c1e))))) (q (q (q (q (w 0xbee0578197053e 0x68e03784bf0345 0xc1c11f81db0ce9 0x12ec2568277030a) (w 0x169c27e84fb097e 0xbec297819f057a 0x2bc4d484ff104a 0xba403784ed02aa)) (q (w 0x5cc08a41558346 0x5560aa85850b52 0x93a0b9c7f107ad 0x2bc08e836f02aa) (w 0x22320d1c71302ab 0x20d213bc58d1496 0x57a17dc4fb09fa 0x1bc27682a306e2))) (q (q (w 0x26b40cf89c914f6 0xd142c280af01be 0xf5e05b86b482bf 0x2dfc37d442d88a6) (w 0x119c0af837f065e 0x1bfc545859b085a 0x67c03781550e12 0x68c2c2882f01e6)) (q (w 0x50415f8341015e 0x22020afc33b0dde 0xbec387442d81be 0x1bfc37d859b0ed6) (w 0xdf44288299085a 0x2724079815f09fe 0x5540cf80df105e 0x68c2c280af00de)))) (q (q (q (w 0xbee263898c82bf 0x161403781550cc1 0x10da0aac15f0346 0x204403784ed113e) (w 0x2bc4b880af0b0a 0x1c4c5ac872c82bf 0x244439841a38e8a 0x21e221bc97d065a)) (q (w 0x3cc21b86fd0e12 0xc6409389c9135a 0xcec1a083450686 0x37c0cf811d06de) (w 0x79a21bc0af02aa 0x67c0aa843710f6 0xf43a24437815e 0x1bc21b87a088b7))) (q (q (w 0x3a222dc15508b6 0x5542c2806f086e 0xdd44df44db88b6 0xc0c07987b3024e) (w 0x31413d81e1159e 0xcec16283210646 0x25c408e8453055e 0xa3437f41e181ca)) (q (w 0xdbc18c81e10ea2 0xd0c1a2834102aa 0x25c408e8453055e 0x78605784db01ca) (w 0x7840af80e501d1 0x1bc0aa8437015e 0xb8a074c45b0b0a 0x2cc09d41558402)))))))) (q (q (q (q (q (q (q (w 0x124c17187250212 0x1b6415e80e90f6e 0x45424780c08167 0xdbc05980cf0f6e) (w 0x166c36c80e90b52 0x306224850a8167 0x124c35b88a50e4a 0x2cc3ad858d004e)) (q (w 0x3a43db85a906de 0x81442d40b38db2 0x45625b8026819f 0x16a41b7875b0b1a) (w 0x2cc3db86d9061a 0x15c10d40b381d2 0x57e07487b68277 0xf42d4836f0229))) (q (q (w 0x1b640af80b30e8a 0x456552888c8167 0x11e023804107a5 0xe9208ac0f90229) (w 0x7863068581059a 0x1a9a10dc2c51241 0x6b43f4427b81d2 0x2cc3de827b0f82)) (q (w 0x1fc439282de84f7 0xafc2c0859d062e 0x4741b7815f088a 0x68a13dc0b304f6) (w 0x12dc3e081ad0486 0x2ce059827b02be 0x2cc39682170f25 0x57c2d4836f096e)))) (q (q (q (w 0x57e01a82028167 0x1c6412e82fd0d31 0x85e2688a708347 0x9ee00880090d55) (w 0xb6a146c0eb0add 0x28ba0f9c0ed03e6 0x4cc45642e38816 0x15ac0ec82f68267)) (q (w 0x10de13a85628817 0x1fe222dc52b14a1 0x136e2cb8817107e 0x13ee4ba805f0dd5) (w 0xb8227fc8750f39 0x12a43fc450b862e 0x15be2c38a7c8ad7 0x1e9a0adc0df02b5))) (q (q (w 0x29f43d145eb9372 0x102c2bc460f882e 0x27a2205caa3148a 0xd92329c17502f2) (w 0x5b44ed43198632 0x183e20c860e86cb 0x2722330c4ad16e1 0x93a353c6b1035a)) (q (w 0x1ba61b7824f823a 0x1982392c33b1051 0x2ce42d383210a52 0x1c94330c2bf0b8a) (w 0x15d429247258676 0x1f8401284590ae2 0x26b426f84f7150e 0x17dc32d8983025a))))) (q (q (q (q (w 0x2274444813288b3 0x5040ad897d0dba 0x1c20adc33b0dde 0x1ac4388834f04e2) (w 0x6a40d683750f4e 0xdbc08e815b032e 0x1ba4174872501d2 0x2a1c000806480e3)) (q (w 0x260c22c84df045e 0x196c2ee85e7025a 0x604486250bee 0x1d0c0d6897d0df9) (w 0x1c43a0882900cb 0x5c05a40718676 0x2ce448784c8816b 0x1c1a0adc8290b2a))) (q (q (w 0x6a41d8422f90ea 0x2d61fa80b48763 0xf5c3774459898e 0x38c24e840a87af) (w 0x161c21d89b109ba 0x148c59f44dd81f2 0x38c20587e10a3a 0x21bc4be812b1536)) (q (w 0x197c26e81ad0f92 0x230c2f985e1073a 0xcf407c85eb0d96 0x263c329843b01d2) (w 0x102e2c383b108ce 0xf5a26ec5270169 0xcec2cb846708a6 0x13742d343d78dd2)))) (q (q (q (w 0x13762de890f1672 0x17142df84cb0d95 0x147420587448a3b 0x164c03883d70676) (w 0x944be87e08817 0x9ac09688050792 0x67c1d8856f0fca 0x161c21d80df0956)) (q (w 0x16fc26584bf0dc2 0x165c39d833b0b8a 0xf5c3a2840b0e62 0x1c41eb806500e2) (w 0x137c054892680cb 0x1c64c187ef09f2 0x4b21d8c92709bd 0x20a4330407180e2))) (q (q (w 0xf5e21984f88793 0x260c3f084df150d 0x24d42e1440b825a 0xecc50e44ab8a8a) (w 0x1594298842f0fee 0x14762f886390ac6 0x227419081df0421 0x285c05a4211857a)) (q (w 0xdcc11684c709e6 0x2c6419085970792 0xcec03286e9057a 0xf2602f8720845b) (w 0x13ea291c43912c5 0xdc419d86dd0b2e 0x160227dc06506e6 0x8b42cb84fb0a46)))))) (q (q (q (q (q (w 0x1e92116c2bf0dd2 0x102c00f8a050046 0x7e3e4812d1306 0x38c205c4ab0a39) (w 0x197c19b8a01003e 0x17cc2f085dd0c52 0xdcc1b887c907ae 0x165439a868d0e76)) (q (w 0xc84115833f067a 0xc8c0a080c302a6 0x3a43a088290e86 0x7e116833b00ca) (w 0x7c37080df00e1 0x1cec1b9833d067e 0x1d0441487430d1a 0x8b419d806501d2))) (q (q (w 0x13cc50b894a803f 0x10bc39c4071898e 0x165403840c38ace 0xc843a088290e86) (w 0xcec03283731632 0x151448d4071845a 0x12ae2b284f701c7 0x1f2401480a10c05)) (q (w 0x4b40ac845d165e 0xc8c0a0882f06ca 0x1c4370832f01be 0x1d0c0328373003e) (w 0x8b419d87411052 0x18a42058336803f 0x743e483d70be6 0x1cc433c833d067e)))) (q (q (q (w 0xdc4162889d0596 0x1cd4346873b06e6 0x1d0441487430b2a 0xcec032801f02a6) (w 0x10cc4934029845a 0x260c3f784f909be 0xb14398833d067e 0x7c01486e101be)) (q (w 0x1a343a088290e86 0xdcc19d822d0e76 0x1ad200fc0e900ca 0x114c37780b70b26) (w 0xa619d801f08ce 0x119c19180b7116d 0x1c619d801f08a6 0xf5c2178aab0fc1))) (q (q (w 0x49c09580d30956 0xcf407c82f7003a 0x227416587310cf2 0x1cd439d8371058a) (w 0x1d142c386530562 0x12fc3a1801f0afa 0xcec032837300e2 0x3e441740658052)) (q (w 0x1b8403882c50e62 0x7e00f802900ca 0x9ac1b28ab51141 0x16c1d8402986fe) (w 0x1f5400f405b950e 0x131c25a860a80cb 0x1cac40981e500e3 0x194196832b0dea))))) (q (q (q (q (w 0x20a400f80e50eb2 0x3a401440a18676 0x1ac400f802981ca 0xba419d88290f4e) (w 0x97413e801a81a7 0xcac37a872b113a 0x7c05080d3065a 0xa2050c33b1052)) (q (w 0x19400f89c9136a 0x10cc25540658142 0xcf419d805b0fc2 0x260c14e8023067e) (w 0xcfc2f588131142 0x20a42ca80e5067a 0x27241b8833b01d2 0x16e050801f00ca))) (q (q (w 0x2dca050c3190e31 0xc84050823b0632 0xcec167812701e6 0x131c0c640a1823a) (w 0x1a6438c81e500f6 0xac416282cb05b2 0xcec44e84b50142 0x28418c86e28143)) (q (w 0x49c07982cf023a 0x194196832b00b6 0x16e00f80e506de 0x1ab400f87d50051) (w 0x19da032c05b0f46 0xcec44e825d04fa 0x194195866d0e52 0x16e00f82cf00b6)))) (q (q (q (w 0xea40f28897086d 0xacc433834f109e 0x1ac43d382d70aee 0x6a40cb801f01ca) (w 0x16c1ba8373035a 0x12ec5b8406581d2 0x2b5c2de83210a56 0xb5c3ab82b10b2e)) (q (w 0x1942e288290faa 0x39419d805b06e6 0x23f400f405b803e 0x2c5c2af401f80b6) (w 0x2ce42d384ad00b7 0x37c16b4065857e 0x1943a3832d0566 0x1d7425f86f90676))) (q (q (w 0x169a050c01f01d2 0x150c0a48b3900b6 0x1d1a02dc2bf0dde 0xcec050805b0faa) (w 0x3a400f875d08a6 0x28402d87470fc6 0x3a400f833b08a6 0x3a419d80648143)) (q (w 0x114c19d805b003e 0x284a02dc0e9003e 0xa2032c0e9003e 0x1ebc35c8065033e) (w 0x16c3a380a105d2 0xa2032c01f01d2 0x1ebc35c8065035a 0x16c3a380a105d2))))))) (q (q (q (q (q (q (w 0x1eb2014c01f01d2 0x1cbc48b853b058a 0xa41958b390b4e 0x167419d805b0e8e) (w 0x7c07487bf0142 0x284c51c87148053 0x7c4d0801f01d2 0x1cba02dc02906de)) (q (w 0x12ec197855f1662 0x1963e18a13095a 0x227411f81db0ce5 0x28615e833b0642) (w 0x19427689cb0051 0x3a419d801f00b6 0x227448b80e68053 0xcb419586f90e5e))) (q (q (w 0xcec014874700b6 0x2942014c01f01d2 0x157a02dc321162e 0x1be458c84c70142) (w 0x3a4374833b057a 0x23f43a34065803e 0x7c074802900ca 0xdec00fc029085a)) (q (w 0x1964a387108053 0x12fc00f89470db9 0x34e2c781148143 0x7c3ed801f00c9) (w 0x67c01440658142 0x9a41bc402980ca 0x22741b3831680cb 0x39e21c88908143)))) (q (q (q (w 0x45625e84af07e9 0x56600f89a713f9 0xf40ac81f11025 0x79a0acc2b301ca) (w 0x8c2eb418d803e 0xabc07b80f503a6 0x1d8445084a11026 0x4742f5818d01ca)) (q (w 0x6364e4801f08a6 0x6340cbc5c50c59 0x220400041a98052 0x1d6451987511392) (w 0x1cc40728127097e 0x204414c82910352 0x7c074837d1352 0x65c01441a98dd2))) (q (q (w 0x1e9c0ac871083cf 0x79c3ac87430f0a 0xdbc0d481ad049e 0x6a614c837c82b3) (w 0x49c07b80f90001 0x26a407486a70bd6 0x8b61518291003e 0x93e197832b0dc1)) (q (w 0xa761278ac90e2d 0xa44408818d0dc5 0x1d0a0c6c01f06fa 0x37c1968731045a) (w 0x93c0f3837d031a 0x564014801f0dd2 0x6340cb896a831b 0x4ca0acc02902b2))))) (q (q (q (q (w 0xd9c44e89a90352 0x28cc14880008267 0x2204093837d1022 0x37c38887090d0a) (w 0x4cc4d481a90dba 0x165c26e85c5003e 0x3a40ac8367058a 0x25ac10889c48003)) (q (w 0x13742e28001035a 0xd9c2cb836f023a 0xc62000c159058a 0xb141b383230306) (w 0x3cc2ae86fc8267 0xdbc08e89a90632 0x6360008159003e 0x2b5c2df88b50ad5))) (q (q (w 0x11620cbc5c50976 0x1d0c195872b1202 0x47458c81331052 0xd9c2cb802906de) (w 0x6b40008159058a 0x65c14e4133831a 0x40c6813312d6 0x165c16283670646)) (q (w 0x1f0a000c02902b2 0x1c5400f84bf12ce 0x1c52014c0e90002 0x1be40cf801f1352) (w 0x607480010052 0x12d413e82fd0ce5 0x2244543401f84ba 0x1541d683d48053)))) (q (q (q (w 0x5660bb87608267 0x63610081f9074d 0x1f1a0cbc04b08a1 0x6a6235846901fa) (w 0x27a423480fb0725 0x37c58540fb8876 0x75e0d381d683cf 0x8461c882351651)) (q (w 0x8b611d877b04c1 0x203a151c4b10911 0x3a43694337858a 0xe4e0f6822286e3) (w 0x4021d6c2a1044d 0x5d617b82f302ea 0xec61ae81091505 0xeca205c0d10c5d))) (q (q (w 0x2ac0964437805a 0xd141a182b505b6 0x37443d82d706fe 0x9c43ef40ab833e) (w 0xde4111822902da 0xa1e49782868687 0x174426f83470a99 0xecc31c85f90be2)) (q (w 0x2a407b802507f2 0x227c279888b079a 0x4b4093845d1306 0x17ea012c58901be) (w 0x644093434584d2 0x82c550419181ee 0x11461e087c70c7e 0x11b42bb84430135)))))) (q (q (q (q (q (w 0x2174094805308a2 0x3e42c489eb0322 0x6760ce8b1c8137 0x193a128c34704a1) (w 0xea45b74443852a 0x8d40b0826088a3 0xc8a244c3910422 0xa3c53444af828a)) (q (w 0x13de13a8564897b 0x3b42da802f05b5 0x14762fd893689f7 0x10ce21982a10acd) (w 0x148e1a882c50641 0x6ea292c0a507a5 0xbfa2a1c84b1032 0x189c0868135111e))) (q (q (w 0x1536187838d050a 0x54165856b0645 0xc94166856a8abb 0x16fc2ae827f0642) (w 0x3a4341455d8b7a 0x4c00480110ad7 0x15de2cd86928aeb 0x124c52781c30ce9)) (q (w 0x29242ba868f0d0e 0x1a6c352803f004e 0x19ec05985850092 0x24162830906a2) (w 0xff435d80130022 0x1ffa0e1c04b009a 0x19ec13d8001098a 0x24c00980110012)))) (q (q (q (w 0xd440e1808b012a 0xb14025804d0612 0x67c4d486868b0f 0x70c13d85870cea) (w 0xc241a8867b0676 0x4c0088009058a 0x1a4c2bb804b009a 0x15de0a683f48387)) (q (w 0x13c02585990fe5 0x175e0e083128b0f 0x12c09b819705d2 0x19aa2f5c1c30092) (w 0x73c34387dd10c2 0x44049808b0bd6 0x1a3c15980130012 0x12402581370386))) (q (q (w 0x12c458683f48bd7 0x73c33584c10712 0x2400881530662 0xe26049808b0026) (w 0xe242fcc4c50ce9 0x440cb81370bd6 0x12400980090096 0x72c1fa43898d1e)) (q (w 0x22c00484c11166 0x79433585eb8962 0x4416b88130662 0x70c15980130012) (w 0x12c579460382a6 0xe2435d84d10092 0x4c00480110036 0x15da1c4c5870d5e))))) (q (q (q (q (w 0x73c2bbc4c30966 0x65c09b8311004e 0x134024804b0712 0x1624049808b009e) (w 0x58c37743898386 0x1a2c149837d0676 0x63c0e7868716aa 0x4433d80930116)) (q (w 0x12c09b80130012 0x238c27941cf8092 0x161e027804b1102 0x73e0e78311032d) (w 0x161c07585d70ce9 0x6c174818f032e 0xe2434181cf0d1e 0x70c00980110012))) (q (q (w 0x73e024804b026e 0x54406e86ef0d1d 0x4c00480110cea 0x14dc1fa43898126) (w 0x20b426384b50b0f 0x19d434b84d10ce6 0x6c0f380010d96 0x9ec0e180090022)) (q (w 0x21222ebc013039e 0x440a982bf06ae 0x15dc33a460b8126 0x44027804d0c16) (w 0x175c3ff80130012 0x15de04580950126 0x130c1fa85191285 0x11041918675094e)))) (q (q (q (w 0x11ac15f833b0342 0xd241a387e909e2 0x15dc35d84d1042e 0x4400d869b007e) (w 0x70c07c85890012 0x1ffc00981cf04f6 0x22c04a80930bae 0x29042a38942842f)) (q (w 0x13c423585710882 0x1a6c01f84d10692 0x3e415982f704e2 0x11060e18589155a) (w 0x12c427485c70b7d 0x70c556833b0b26 0x25404985d70ffe 0x110433984670116))) (q (q (w 0x73c13d82170d1e 0x4c00480110036 0x13141c442178d2e 0x17ca1c4c33b0962) (w 0xbc442a837d04d2 0x13e401080a90712 0x6b43e681270256 0x3e42eb87ff042e)) (q (w 0x22c34d86a5007e 0x4400d80950126 0x4c0e7827b0012 0x892054c1c30b12) (w 0xb409286871556 0xb9422a845703ca 0x1a0c2bf8439165e 0x8cc2ca87f3090e))))))))) (q (q (q (q (q (q (q (q (w 0x6ac049869b0d4a 0x120c26584f30332 0x9ec0e1804f0096 0x44009801b039e) (w 0x10e4599412b8012 0x1fcc2438683042f 0x4c004804b0022 0x16541194389809e)) (q (w 0x120c095868f0712 0x13c02580a90d5e 0x4c0e7827b0126 0x4ae0d586ec8153) (w 0x73e0548467092d 0x6640d5851d0d0d 0x2400880130036 0x16a41a643898d42))) (q (q (w 0xe221a6c6a5007e 0x162417a82f704e2 0x4c13d81cf0386 0x24c1a6823285ef) (w 0x9ac1138686869b 0xbbe0e182ef069a 0x1a6c35281f11261 0xbbc25086870386)) (q (w 0x6c0d681990356 0x204c09180090022 0x4c13d82f7023e 0x1664245411f8386) (w 0x12c222811f05df 0x12640e786af009e 0x9a41c4411f8152 0x22b40f28951044a)))) (q (q (q (w 0x9ec0e786870d42 0x48c08f868f0026 0x47e009827b05ee 0x17c4a883450449) (w 0x12c2cc80288247 0x24008801b009e 0x1a8408f84450026 0x2a424c81cf0d5e)) (q (w 0x2a422984988053 0x1ffc22282ee823f 0x13c02584cb023e 0x22c04a81cf0d5e) (w 0x154350411f8126 0x2bf435042ef8252 0x248c1778021005a 0x16cc1a482ed0256))) (q (q (w 0x4400d811f1642 0x1624009827b0012 0xaec15c8573039e 0x126208fc1c30052) (w 0x165415880a91276 0x47c33981cf0d5e 0xa400980090022 0xfd208fc2570053)) (q (w 0x19aa095c4b30986 0x19d40d38b8516aa 0x134343814d0256 0x19ec0148027009e) (w 0x4c00480110036 0x47e0e18589023e 0x4ae34587dd0d0d 0x180c0e7c42f1575))))) (q (q (q (q (w 0x4400d84c50cea 0x1a3c35080130012 0x17ac09542bb823e 0xaec16a81e502a6) (w 0x70c08f868f0566 0x4c00480110bf2 0x88c0538224823f 0x47c23980a8814f)) (q (w 0xaee18881348257 0x704024804b0d1e 0xa40e0890885db 0xa5446f8a6885df) (w 0x13c02683050d16 0x2408f801b0d0e 0xbde35080130022 0x15fc58683810641))) (q (q (w 0x238424585590a56 0x13c026804b0b32 0x21841198861012a 0x1abc17782f70406) (w 0x24c17682cf0256 0x4400986750052 0x12d41fa412b8012 0x13c02684c7029a)) (q (w 0xa40e18589004e 0x4c00480110cea 0x24d4245412b8256 0xb8409a857d031e) (w 0x3ac21c868f0622 0x232c357845d08aa 0xa402780490096 0x47c341801b0256)))) (q (q (q (w 0x8ce00980110012 0x165422a80e70fdd 0x19ec01388cb0d5e 0x1624027804b0466) (w 0x6c09580290386 0x44004811f0d06 0x15fc43f40e78026 0x13c02585950916)) (q (w 0x1a1c5c2866b092a 0x69c34787ef0996 0x162433d8027156e 0x4ac01480a90386) (w 0x2408f86830036 0xa2054c0130022 0x5d2119c0a91596 0x176c3e986090412))) (q (q (w 0x70c34d86a5007e 0x8ce15f8232807f 0x1464430855911c1 0x1a8434383ab007e) (w 0x1abc198802f0cd6 0x23dc21189831026 0x1a3c15980eb1586 0x254027804d0466)) (q (w 0xa408e81c30b12 0x2408f86830256 0x2a407380130022 0x12402582ba8053) (w 0x10b433f8029039a 0x4425f8674807f 0xa401f80130012 0x2ce42568586807f)))))) (q (q (q (q (q (w 0xa433985c50b4e 0x2bc00980110012 0x4401f867b0002 0x4f201fc0130012) (w 0x12c24881cd0622 0xebc55540a98092 0x1a94091822507a2 0x3d402f81c30d36)) (q (w 0x79434389eb10ba 0x37c350819105ca 0x4c054827b057e 0xa401f86af0386) (w 0x39e25f80288153 0x4400980a90cea 0x1aea054c6970012 0x124424184e30aea))) (q (q (w 0x1abc05480010cfe 0x13c0258453007e 0x12dc014403f8052 0x254049803f0ffe) (w 0x5ac1bd403f8116 0x19fc24988068153 0x12c07580dd0ffe 0x254049808b0092)) (q (w 0x12425c86748093 0x1a3c0e182b305ae 0x440098029007e 0xc12024c6970012) (w 0x1a1c3ee866b0012 0x4416a81e50092 0x1a3c15980130012 0x2002024c1c3007e)))) (q (q (q (w 0x19d4198866b0b96 0x4434b804901ce 0x1a3c01480130012 0xc4c0cb4049807e) (w 0x19fc24982e906de 0x24c47b87ff01ba 0xcb416b808b012a 0x2400880130cea)) (q (w 0xfc34782b30092 0x532004c0290386 0x15d2008c04f009a 0x12400886bb098a) (w 0xa400481150012 0x462c280b28013 0x4ca004c0090d6d 0x37421040138852))) (q (q (w 0x158a014c00907e2 0xfc4210403f852a 0x2433d80010d06 0x1dd43eb86988093) (w 0x12419680ab0ce6 0xe9c32e86370732 0x19ec00086830052 0x1002014c0090cf2)) (q (w 0x1674285404989da 0x1fa433b82bf0d6a 0xe9c1f88401035a 0x4341811d06de) (w 0x12e1b780290012 0xe9c15f87750a15 0x19cc004811d06de 0xa6025836f0052))))) (q (q (q (q (w 0x4401380490ad5 0x1aac1b783f10b52 0x297a008c0090052 0x2664279402781ba) (w 0x10c421404989aa 0xc7c03a809c8097 0x243413287d1046a 0x103403d81450c4e)) (q (w 0x4a2026c009080e 0x13e4f5805f050e 0x1f3a03ac33116c1 0x2404e408b8012) (w 0x25600487f48127 0xdaa04ec0091035 0x2441d40ab8012 0x45600483e481cf))) (q (q (w 0xe9a08fc0090ef5 0x241f8412b8012 0x4f600483ee8267 0x189a0a6c0090745) (w 0x241cb41978012 0x8ce00489b68387 0x296a13dc0091089 0x2452342878012)) (q (w 0xbb600483908577 0x6da0ddc0090375 0x2410841b78012 0x636004818c8423) (w 0x1222116c0090459 0x242a142ef8012 0x26004854c85ef 0x612182c4450fd5)))) (q (q (q (w 0x5600a823704ba 0x2d0a015c0a90055 0x209c59e40a988e2 0xb3400d84b5001e) (w 0x1f0c263872b04ba 0xd1601e824300de 0x1bd4075832d05ad 0x1eb21a2c2b1068a)) (q (w 0x143459e89170812 0xa344a381e50676 0x1bc3e18593065a 0xd3601e87110a7e) (w 0x1bd425a8b3d08b1 0x164c29f8345069a 0xd1601e806f0f86 0xcac1bf81ed0685))) (q (q (w 0x1e9c0a98711069b 0x1d4388436b8532 0x41b586f501d6 0xd163da83450e56) (w 0xbfa1b5c2cb120d 0xe4c395410d821a 0x63c1c6882b050a 0x2bdc18180f3024e)) (q (w 0x47406282050b36 0x316162884d06a2 0x1e621bdc2950725 0x1eb21c4c0e510ba) (w 0x79429f8265081e 0xd940bb85b28723 0xad415b80531252 0x29c112828f0ae6))))))) (q (q (q (q (q (q (w 0x14e01e822305b2 0xe2402989170721 0x3941bd872b1202 0x166c162876d06a2) (w 0x4a410e88f880a7 0x14c102810501e6 0xb143b6835101ca 0x1c443ac80c5070e)) (q (w 0x3941a2876d0ff6 0x27ac37a40538f6a 0x2aa4395883d00e2 0x7940f681e903e2) (w 0x14c15982511026 0xf43c287a701ca 0xd143fd87110f6a 0x1bd40758a0680a7))) (q (q (w 0x7b4395853f00e2 0x81419b407183ca 0xd4417b872b06f6 0x204c3ac80c5861e) (w 0x87632a8434820b 0x159a1c4c05d0f31 0x16843e985330852 0x1d840bb85b30b3e)) (q (w 0xe2455589e100c6 0x8a44ff85d30bca 0x1e143d3829506f6 0x27820bbc03d0d62) (w 0x175410482f3014e 0x5dc19a862b0c52 0x3143ac82b3158a 0xf435887850f4e)))) (q (q (q (w 0x3ac06c80ed0eda 0x1c4053c1050dae 0x1db43da80530dae 0x14e1a287fb0e22) (w 0x1b5c1b780a70f69 0x12d40de8b6680e3 0x204c07586f5098e 0x29e1ab84e50eb2)) (q (w 0x1f0a062c4c716a1 0x14c3da8071014e 0x200439540718dae 0x14c03880a783da) (w 0x25419140718e22 0x1c4402980a6820b 0x1c43da80e5112a 0x2c64295894480e3))) (q (q (w 0x165c1b3878715de 0xa343ac82b10dea 0x1f0c029881305b2 0xf4038876d00de) (w 0x1c602980a70f6a 0x3ac37a8afb0189 0x1c4402987b500e2 0x294010892880a7)) (q (w 0x9c40b682b5056e 0x5f41bd82db0452 0xcac0f683ed16b2 0x293c59e87c280e3) (w 0x14fc20084c50dea 0x1cac35887850f4e 0x14c388828300e2 0x1fb415488b280e3))))) (q (q (q (q (w 0x8ec26282630bda 0x9dc09a86d6814f 0x1eec058814b15a2 0xe041c280950ffa) (w 0x22d419383050676 0x29c0ff828706d6 0x148c29687590a8a 0xfa441687c30476)) (q (w 0x100458684c507e6 0x166c33240a78a7e 0x1db40538052818b 0xcc455740a780e2) (w 0x1c443ac82b30fba 0x14e053872b00a6 0xdec1028351066d 0x1cac3b6830f02ef))) (q (q (w 0x29c03880530e22 0x1b5c531879880a7 0x1cac029871103da 0xcf41be4053814e) (w 0xcbc44440718522 0xc3415e8154814f 0x14c5af874282ab 0xa0e3da80010dae)) (q (w 0x1134146c18d05c9 0x164c19bc6b5057e 0x35c2dc81fa868b 0x2dc1918327102a) (w 0x164c15f86b5068a 0x7ee14180530e86 0x2dbc5b3853d0a19 0x1d0c10083bb0962)))) (q (q (q (w 0x112445b428380a6 0x76c17281f90036 0x14c3a181fb057e 0xdbc20f840083f7) (w 0x1f0c2c2806f0f6a 0x14c10f406f83f6 0x14dc20041fb8e56 0x4bc173421f8b4e)) (q (w 0x1d0c1888acd1596 0x4be037876d00a6 0xb0c00dc2830035 0xa0e02987430582) (w 0x4941a484d902f5 0xa544ff82291252 0x8ec20042e781f2 0x67406d82e70e56))) (q (q (w 0x2ec44e86f50136 0xc8c0ef81410036 0x1eec07c82510642 0x1ac43c287a7060a) (w 0x1fec4e387590b12 0x79409786d70e22 0xa0c170838105ca 0x1db410f80530e86)) (q (w 0x1fec0ad401b80de 0x26e00d806f0f86 0x8c428f89f70499 0x8a410580590666) (w 0xe7c32789ff0446 0x17542f786230c56 0x1e144ff864f165e 0x14c3a1806f0d62)))))) (q (q (q (q (q (w 0x4bc36b801b0f6a 0x54c38881fb052a 0x131c25a8b670a32 0x36c4e3875881b7) (w 0x14c3a1806f0eda 0xcec4f0809a81b7 0x2cbc22b8a6b0ba6 0x1eec4f589ff0c9e)) (q (w 0x271c06f87591102 0x7ec14a80db0dea 0x1e143d3812f0dae 0x1c4402987430d62) (w 0x6c3da806f0eda 0x8f4049401b8f82 0x1be19d889c80a7 0x2b1416b802b05e9))) (q (q (w 0x47a015c2b3007a 0xd9456e409b84a6 0x2ac4590863481b7 0x36c02584d11046) (w 0x1f5c2b982b50046 0x68416b812d05b6 0x102c01e802701ba 0x12e29d8b3c8047)) (q (w 0x6a06dc05f07a5 0x106420a84b709e2 0x4b625b801a823f 0x3cc08887610ea1) (w 0x1ebc414833b10be 0x15842e58b4a825f 0x105409780e90eca 0x283c00d412f8836)))) (q (q (q (w 0x47c3cf860f025e 0x105420b80db0d9e 0x6a08fc709007a 0x71c00d412f8b96) (w 0x56e2e2801a8283 0x6a0cec4930035 0x12fc00d41c789fa 0x7ee25c801a83bf)) (q (w 0x6a118c4bb0035 0x138400d424d89c6 0xa0e280801a84a7 0x6a0e6c1cd0035) (w 0x12b400d42e18a06 0xb9e27684e88037 0x1072199c4ed09d5 0x13b424b434589da))) (q (q (w 0xdae27684c886cb 0x5c21bec4ed0929 0x163412841718b1a 0xe260b683e684a3) (w 0x6a21c8c36709b5 0x163c07d41a98b1e 0x960d0802481f7 0xe4e4df829f0e11)) (q (w 0x197456689510d9d 0x1c8c0f28201052a 0x1c244048885108e 0xe5e3c8811f0e76) (w 0xe5c18880db0d9d 0x1cec3848417082a 0xe4c3b28791023e 0x1b04000871a823f))))) (q (q (q (q (w 0xe5e03b80948727 0x421cfc0191451 0x252400b8019001e 0x216a1d1c53d0023) (w 0xa5406743a7885e 0x1742fd40cf86f6 0xf9621783cf07aa 0x1172059c0b30edd)) (q (w 0x25fc3db43e781d6 0xd3e08f834e87df 0x19321f8c11f0bb9 0x47c2f843f5823e) (w 0x22608f80888803 0x17da20ac11f0be5 0x47c2f04417823e 0x106e08f86508833))) (q (q (w 0x174220ec11f0c95 0x47c3fb441f823e 0x10d608f89e08853 0x266a220c11f12dd) (w 0x47c0da446b823e 0x11c608f895c836b 0x2aaa239c11f147d 0x47c1524489823e)) (q (w 0x124608f8a1e854b 0x2372051c11f0145 0x47c4674493823e 0x125e08f8a4e892b) (w 0x4ea0a1c11f0285 0x47c3e9413b823e 0x12b608f8a2a8933 0x13a012c11f0049)))) (q (q (q (w 0x47c1a1404f823e 0xd3608f834c8687 0x8a015c11f0055 0x4245244023823e) (w 0x12ce217895a823f 0x12de29b89a10b4d 0x2661d4809908a9 0x5440c2809715c1)) (q (w 0x1c6453186fe830b 0x1c6c53187008973 0x169c1c0889c8977 0x131c25a80170a6e) (w 0x19c443a81a10dba 0x794531820103f2 0x3e40168128897f 0xf5415081230912))) (q (q (w 0x254449b8a19044a 0x1c7437d80bb00be 0xc2c25c84bf0cd6 0x7e416e887f03ca) (w 0x21d2091c42f0402 0x48c25d8129835a 0x48e16e887f03ca 0x24820d6c6430cb5)) (q (w 0x37403a42dd857a 0x12a625483328913 0x4225cc01b0e6d 0x47a25dc01b0462) (w 0x1044286411f8b36 0x12fe10287d88823 0x130e00d82310e6d 0x1e52264c0950641)))))))) (q (q (q (q (q (q (w 0xa542d3852f1182 0x136e3868b550e4e 0x12e2270c2951181 0x136c11885a70a6e) (w 0xb1c16486728973 0x138e19e837889b7 0xbe017802d05b5 0x13a640089a10259)) (q (w 0x91e2b282470ac1 0xc740a4890d0abd 0xbb41aa819702ce 0x1dc404a807706a6) (w 0x8b629c822c85db 0xeb21a9c4b515f1 0xf4454405980b2 0x21fc2848ada86ab))) (q (q (w 0xeb60fe853f0fda 0x99403d889d0ce5 0x134339426584ba 0x59a026c25d028e) (w 0x157a04dc09b05de 0x26a026c149009a 0xbb4026832504b2 0x954132409b86de)) (q (w 0x84404d8a35012a 0xe5c0b3409b809a 0x26c206855f013a 0x8b2026c04d0422) (w 0xfcc17e867300f6 0x13612e804d07d2 0x97c28682a90101 0x20611d85390396)))) (q (q (q (w 0xb34082814b0125 0x20243f880728137 0x7c4070881280e7 0x386161873c813b) (w 0x167c17982730e09 0x15a441b80fd0b42 0x21f45a487cb1046 0x3f626884670b12)) (q (w 0x13ca0a5c3c709e1 0x1c12108c4f1015a 0x6a445c8a670a8e 0x119c5a484030f8e) (w 0x134410884d108de 0x162407e83470692 0x115447281a881fb 0x6120d4c2110876))) (q (q (w 0x232a0c2c0170032 0xfd20a5c56f0296 0x14841e0822d8c82 0x7e435542558af2) (w 0x7b4386426583b6 0x9562d5825485db 0x290431f859f0839 0x4b212ac2550782)) (q (w 0x2bec18342ef81fa 0xe5e09782310036 0x1bc405783c78dca 0x2be17780fd023a) (w 0x2a4c3e3801310a9 0x136426b8811082a 0x9dc17887cb04e6 0x1b9c2c4834101a6))))) (q (q (q (q (w 0x2bc35e80f90d02 0xfc2009c0fd078e 0x2a2057c2970512 0x112409540a988fa) (w 0xeec15d83b681a7 0x7340ce813e81f3 0x4361ad810c8257 0xa4c1118205023d)) (q (w 0x7f40fc872f0ce6 0x1c545b1815503ca 0x7f40fc866a823f 0x14dc00b415582aa) (w 0x127c279419d8a7a 0x29a407184f0839b 0x14dc38540e3885e 0xa262d384b504ef))) (q (q (w 0x7e410080c10cd5 0xd9423c85808183 0x51c3bf813103f6 0x7e4100866b0892) (w 0x30659b82bf0182 0x4c622e81e508a1 0x24fc0758297912a 0x9a177c2310036)) (q (w 0xdac36083e9084a 0x1ca446988210b3a 0x220416283510a46 0xdbc0a980eb05de) (w 0x4c447c40278e4e 0xcd416a413181ca 0xfd420d878f0c62 0x124a177c71d0d12)))) (q (q (q (w 0x2b0459082110092 0x1c82178c4cf0b42 0x57a177c2ef0756 0x4442c08135058e) (w 0x115439484390b3a 0x2dbc0f282ef1196 0x3b418781c10a32 0x139439782f1052e)) (q (w 0xf40ef81310d82 0x12d4263893f0d12 0x57e38b836f0dbe 0x160409a80370575) (w 0x1ca421c859d0222 0x57c1d488cb08aa 0x4c4360830f0382 0x1b7c25a84c7127e))) (q (q (w 0x1c5c39380270e2e 0xb7c3f88154804f 0x1c5c1c9830d057a 0x57e0fc8a3a82ab) (w 0x166c38b82bd0b01 0x63413b89188577 0x1c9c15d84470892 0x22b20aac71702aa)) (q (w 0x102c03140c18182 0x18e431e85cf0bd2 0x7a41ff83cd0766 0x9d411185630aca) (w 0x5b41a7802f04e2 0xbe4be80a5128e 0x1b7c0ae81fb0e4d 0x1c743448645162a)))))) (q (q (q (q (w 0x10e423687288577 0xbbe1628775060a 0xbbc39380eb0b69 0x18842e9860501fe) (w 0xf2c15d86150366 0x1c74017872f1156 0x7a413a8565139e 0x1a241a782710446)) (q (w 0x25f4052816d05d2 0x1c6c01e89e3128e 0xbe39081550df6 0x262c02f85d30439) (w 0x273c0f4802f0816 0xd3c13882750446 0x278c174871d0d12 0x25f4052894702da))) (q (q (w 0xbe37d81550e36 0x230428d85ab04b5 0x18c00280bf1156 0x4940d9878f01e2) (w 0x17fc32c86110042 0x110420080890bce 0xbc24b80e9144a 0x278c38e8689014a)) (q (w 0x1bec4a3897d02da 0xbe38d8155007a 0x1b7c25681af03f5 0x57416b872701aa) (w 0x25f40b682e9056e 0xbc113827113e6 0x55437d894713c6 0x1c743448b2d0e36)))) (q (q (q (w 0x89c13889f305d2 0xbc11481f1128e 0x55437d871b13c6 0x1c6c262829c805f) (w 0x38c3904089859e 0x3a4397859706ce 0x278c0ef80890e4e 0xb3c38d829d0df6)) (q (w 0x2ce2017c155005e 0x171c26e40898b8e 0x165c017835d058a 0x1c8402f86c0817f) (w 0x79401a82250256 0xeec5c4805b0a1a 0x85407986fb0cd6 0xf41808303040a))) (w 0x16042248439005e 0x6ac3050e52 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(3,2555858464787801225028059822866436),(4,58337681383407717612462121),(7,128657491853445),(8,1053962173263904895),(9,5755956174676348559388),(10,119858714222755),(11,128657491853459),(12,128657491853475),(13,1794144),(15,1144026467149258878),(17,2576106199981020984742564195409926),(18,2454411748404514850545819638243334),(19,7822288782598327337004),(20,729663412841750553),(21,19949674379627129561587718),(23,105565398597676),(24,3136275280045185146885),(30,974901),(31,60480387653673),(35,5369307143),(36,572024230804987935),(37,17114685613),(38,1144020419835306110),(39,1480779325776148022475750358810628),(41,129204093173904),(44,22542538711057),(45,1067457577238233255),(48,653656521952603979258330742788),(49,9740205143287027277828),(50,292768064666460199),(52,972878684850667652),(54,2841068829720212439069),(55,10537295935),(56,35737819275296),(57,139650326241406),(58,238715522013962260),(63,1144015472569761918),(64,1058452026915324060),(68,17114439873),(69,6420241650806150021252),(72,15704809629),(73,11678236816),(74,12953575568),(76,135253152120917),(77,106114550227088),(78,247727119315181573),(80,9408704270435689365651),(81,16118715076226189519397163910822076422),(83,35737148063773),(84,67405547493813114903863429),(85,17114325136),(87,14610114067294798987270),(89,12885942392),(90,1108014165824995506),(91,117661972979867),(95,140200014872620),(96,959366237976240172),(97,810707313064575024),(98,14094360739),(103,74351889714151647523217449),(105,117112149655684),(106,40878081494104573166049211549739294764),(107,12215214247),(109,360328107062009881),(112,135254360105107),(113,9408947467560319262768),(115,106115691372688),(116,8523522113),(124,135254226018487),(125,20106480198176855000641325959204618244),(126,572023679639806007),(127,10256632915856673923090),(128,10256777031044749778962),(129,101167352012950),(130,106114818719888),(131,117108659921043),(134,7121271975399778410649),(137,5704491027),(138,112710814679172),(139,819742003801809042),(140,963857191877664914),(141,963870386419851410),(143,9371770247692332023873),(144,1512804170622910521365),(145,6826110549521307607065),(148,53331213426713),(150,1744992),(151,17248559200),(152,129198320951321),(153,129203489095812),(157,180759195041015678651917811721),(158,120407396073604),(160,106113677893728),(161,16118228248874171040719107805424009222),(165,4464548966684452102217),(166,108312768168068),(167,14698250387),(172,427876053152079903),(173,17249067104),(174,46733271146515),(175,815246101628207148),(184,571991241227755547),(185,12349513848),(186,688330328327437770552456183826),(187,7121271975392194175017),(190,292763116193030185),(191,16510574739),(193,117658147291287),(194,586854308825416954438332154011),(198,116010624786578),(200,247715023881969684),(203,106114751766686),(206,15906586771),(209,65893984260320816221569068),(212,35666890770368059740184622),(214,2875719),(218,237703832053155936910962720774),(219,95668317429913),(221,106114550341785),(222,140754603040958),(225,9445602261634725028000),(227,17248755808),(229,129204227440780),(230,5435925961652135608963380396924944),(231,436889300123230229),(235,436884901204434973),(237,12148162693),(238,100067236438181),(239,1286240),(240,135254024708228),(243,3579060210200169652249),(249,382838957232463877),(250,74357719304142844427124758),(253,14295474272),(263,1324083581899038754),(264,6510329873),(265,1324087980348203042),(267,116004181418009),(268,1148553160882380863),(269,1720503),(271,17181614176),(272,2398315445104255746056),(278,1472735358306844738),(279,6509887520),(280,1679456),(281,1107983375740846212),(291,60478508736557),(294,140202699579488),(295,810733699196231725),(296,69822679736361),(297,140202699612256),(298,1416257949502596333625059051612359753384583218),(299,12953493657),(302,11611168925),(306,6678523086136440668184),(315,130306759032876),(316,1053962173263577112),(317,869295345343078544),(318,11611119749),(319,131403183644834),(320,436884901003075613),(321,17248690272),(323,129204227448978),(324,140749032366124),(326,116010624893074),(331,129198320951316),(337,128657155883032),(338,158471136067117589551607054342),(341,12886352044),(343,116558433640501),(366,14094360757),(368,17248297056),(369,14228693133),(371,1004422578033639521),(373,1157531219254452268),(374,954809304048050213),(376,314472436869243434437026447366),(379,106115154419865),(380,128657156210752),(381,128657491468328),(382,981896880563921043),(383,855785096552431766),(386,14430150834),(387,1053962173263609884),(394,95118293139480),(396,9408704269337721241750),(409,1144036915529629793),(411,16510542005),(417,1947272272291325826452564893466648),(418,14027423841),(421,1053962173800874181),(422,237704134542932819841810399256),(423,38083487850833777065590790),(425,139653681487998),(426,30240126844950),(433,12282355862),(434,119311374155873),(437,981901280690798689),(438,128653397786648),(440,954846692409614360),(445,29140078370854),(446,119311374647393),(452,572022027553349663),(456,77077802474868294448013458),(457,864785696656367660),(459,106113341849628),(460,89070240825411),(463,8634058123377103962277),(464,6509797393),(465,1067481769178562687),(466,109412279795844),(467,9076545735134456348720),(470,1144031415488585854),(472,77078097667812220329992339),(473,1459208065542299652),(474,1459212463857246217),(476,64987621946024666032447634),(478,116561924366468),(480,21878079559),(481,21878194247),(482,1753287),(484,774643327915204617),(491,6509821969),(496,382841706145816605),(497,53330676514833),(498,29319624294435594810236958),(499,46733808017437),(501,60476360892425),(502,35738289086509),(503,954846691939754005),(504,1783450743219552262),(506,1783483732595408962),(510,140200014823574),(512,1751925545827958790),(513,69825498636361),(520,129756600500365),(521,8053751836),(522,1765436344710070278),(523,1805968741356404742),(524,1841997538375368710),(525,1837526928123854914),(526,1769972933713297474),(527,1751958535203815490),(528,15705219100),(529,5704687635),(531,46731727372293),(532,262470491963644309505084358662),(534,47834460299289),(536,53331213426705),(537,59380137795601),(538,14462819345579271913478),(539,1459208065542299669),(545,24741763293189),(549,10256772556582583205911),(551,135254628540563),(552,15771926597),(556,1108014165824782493),(557,131403183644839),(559,135254494585010),(565,210463710579953930965620932612),(568,2576133444032019622832671102844934),(569,262468980695599245987047145478),(577,999917878962077846),(580,238715522013962265),(582,1108015265000865956),(584,14610114065644726231046),(585,158470228893074475671022075910),(586,15089873537195483340806),(587,38385830035745321546653702),(588,262470491963644302907209203716),(592,34088551882790),(596,1144036911503073377),(597,77078097654254135870357536),(599,104465551319197),(601,109407917121604),(603,139653748883553),(604,140751716917332),(605,128655746392160),(606,495449290224033833),(607,7932928714643803938855),(609,128657088315476),(612,106114818850960),(621,1144014922679615614),(622,1153061708849725618),(623,12913288357382577635358),(624,486442090969276457),(625,292766964819296303),(627,118208037331091),(628,139652272488621),(635,43984693362735),(637,46733271146501),(639,139646433239072),(642,16039673904),(643,35738154672145),(644,12148121763),(650,292768064196681769),(654,240186362219917310744141701136),(657,12953510058),(658,360328107061944337),(679,1648386740300103726),(684,139654017663150),(685,572022031177752667),(686,9445881518896952213660),(687,1144042962843959422),(692,69826371108926),(694,1153021564259057717),(705,21103644608692608862532420387251535878),(709,572010484829167686),(712,1076413642154975273),(721,1837537925454970970),(726,118210453495961),(731,864790646204022848),(736,684607623009796120),(740,1468220762892083268),(742,328789163828871185),(745,14499438098204019703812),(746,14647012050793696116740),(748,14794586003383372529668),(751,15089733908562725355524),(762,1801509128436007002),(764,959355790870741020),(765,387348603703902224),(766,1703885825068828578298268649308164),(771,3252503),(774,16510501027),(779,819754649057902646),(780,3350817),(782,3252519),(783,62870636594534725597626501),(793,99516876472360),(795,89070240825351),(797,3219781),(800,3252551),(802,119988322837214792702468102),(804,571992890830938160),(811,3187055),(819,89070240825416),(821,774708206148550700),(823,1837537924649664558),(824,89070240825384),(826,729668911339962396),(827,963859390498111574),(828,810737003167514676),(829,864780198695960640),(833,954852191243370580),(844,819744202422255670),(846,89070240825464),(849,135254024577171),(853,729666712316706840),(857,128657491853384),(858,16510501045),(872,87421711753356),(911,1204372281246265590376355069062748188170043396),(923,1053962173800874068),(934,2576133441916030548671486660575238),(937,238718271061565460),(944,34088551882774),(947,16510501047),(955,139653681946750),(956,117111747092643),(960,959382729575989276),(961,16577446042),(963,17114259626),(964,14430150837),(965,77682560577619534917410966),(967,14647012061241271173124),(969,15705219192),(980,117109464334364),(981,101167284011060),(982,9076852038740842266786),(984,53332622712863),(996,6510190624),(1002,382838957366747161),(1003,32989040254996),(1006,270245118056177705),(1011,2398346970301647265817),(1012,69825498636320),(1014,129756667609221),(1016,12349513875),(1021,141295700672576),(1024,2097325),(1025,25994856929566480065085456),(1030,100617461899411),(1033,30240126828564),(1035,140203706269879),(1038,1107991623554752662),(1039,1107989974220038294),(1042,532487),(1046,17114693825),(1049,819688121087402004),(1052,531476438915391510),(1055,9408947493956786569394),(1056,59380137852945),(1060,855781796339744914),(1062,12953510042),(1065,64874877435911),(1067,53331213467656),(1068,135255903486023),(1069,9076545725788607512624),(1072,17114341549),(1073,382835108740366361),(1074,15838257189),(1076,328785314934104084),(1077,13221142548),(1078,13154754723),(1080,515036254982392440543783493668),(1081,3578961113415510466589),(1082,6510157856),(1083,3579051196402905620505),(1087,12148162733),(1088,5839167508),(1089,436884902009765917),(1091,436884902009741341),(1092,35738154803232),(1093,53331682893849),(1097,46733271146516),(1098,46732801245204),(1100,53331213451272),(1101,436889300593090585),(1102,12751970451),(1103,8255086612),(1105,118761551593651),(1107,436889300727308305),(1109,495449290224181289),(1110,1482916),(1111,14499523677043374071814),(1112,46733271146525),(1114,981896881704902803),(1115,17114480818),(1118,609131789255712046171119886356),(1119,436884901539946525),(1120,59380138057776),(1122,270246217769132073),(1123,83567246188568),(1124,1108005919353659590),(1125,5839167556),(1129,14698397874),(1130,60479649423377),(1136,130856313733286),(1140,15839371428),(1141,292768063659778077),(1142,14966071376),(1143,15704760453),(1145,999917878962176150),(1146,1153061708246114494),(1147,382838957366747165),(1148,46732801245209),(1151,129205368406189),(1152,129205368447149),(1153,1148553160682094782),(1157,810701263603138589),(1161,8670771450496058425507),(1162,810733701343748148),(1163,12752101539),(1166,129204428841123),(1167,67078128689202),(1168,14094360754),(1170,140203572158634),(1173,117659959255191),(1177,128657491853432),(1179,436889300727308313),(1182,15905456176),(1183,1053962173263740972),(1185,262472608100405034160608231430),(1187,35738289143849),(1188,1053962173263904832),(1189,1053962173263806516),(1191,4427655473586143207449),(1192,328789163828871193),(1193,436871705521192977),(1194,2576128492272046993798200480104454),(1195,15906586744),(1200,16039903280),(1201,46734747344921),(1202,7858853460685424500761),(1204,1053962173263822902),(1206,130306759098420),(1208,1677885447),(1213,106115154485421),(1214,35738154770464),(1216,77682560577619534917451926),(1217,6107602964),(1220,436884902009741337),(1222,128657491853352),(1223,117655663714311),(1224,119311239938145),(1225,572024230804701231),(1232,141304291393633),(1233,141300130111585),(1238,5704802324),(1241,6510329933),(1248,141300197212256),(1251,12953510069),(1254,328785315336847385),(1257,1053958874728734804),(1259,743134073912107033),(1262,106115154485412),(1265,105564659392553),(1266,819754096349077556),(1267,1153027620230922289),(1268,544987237797502998),(1269,184663529318678545),(1271,90712930852872),(1276,5435834341092132150764012633718788),(1279,247724370804678691),(1284,100063477383175),(1285,696387),(1289,139646433230876),(1290,30239724216328),(1292,436879402505281544),(1296,12349513861),(1297,83569393934360),(1299,386269332112014665571836854288),(1302,328785314866995220),(1304,61026049794084),(1305,6509813783),(1306,8707732492637753811089),(1307,53331682861073),(1310,12349513772),(1312,572024230268117079),(1313,9445881518899972260015),(1314,14499438109751106387972),(1318,963870387829194903),(1321,14757782585029880373266),(1323,436884902009823263),(1326,328798509677707289),(1328,53331213426717),(1329,328787514561429529),(1330,10967429190484894341787974659660201990),(1332,60479649685552),(1334,3578997142212260896793),(1337,572022031244836955),(1346,495449291700437025),(1347,53332622778400),(1349,104465886896278),(1352,53332622417945),(1353,314470320990737138909272211462),(1357,2150175607069896720337866078683142),(1358,1004420376862843026),(1359,436884902009708561),(1363,15839297573),(1364,292170473846228521325665894420),(1371,46733606690845),(1372,529890325310404170320494034966),(1373,436893148413927445),(1375,6510329929),(1376,69825498669088),(1377,47834460495901),(1378,32989040255012),(1379,819684822552518693),(1382,106115020038291),(1393,35738154885167),(1394,982944340424173133789904551940),(1396,720662262378012805),(1397,53331213131801),(1405,2097387),(1408,1107991623554752678),(1409,96768634421388),(1412,53331213467716),(1413,3579060193705750372372),(1415,129204563058842),(1416,436884901540003869),(1418,119988322805682997972582406),(1420,120409275383965),(1421,129205569732783),(1423,436871705521209361),(1424,572024230804963375),(1425,12148162723),(1426,15771918490),(1427,14160666644),(1431,5704458259),(1434,128657156128822),(1435,1507509),(1436,2097357),(1437,12027714032506381869073),(1440,1107991623554752551),(1441,7969700589106730508421),(1442,328791912876417049),(1443,531454995149824019),(1444,963840147165290563),(1447,129756667682949),(1450,1482925),(1451,128657491927237),(1452,292763115857453088),(1454,100617462104217),(1455,12282405017),(1458,436878302859436040),(1463,15772188836),(1464,1053962173935091798),(1470,128653330120732),(1472,7969822190145161535621),(1473,15704457244),(1474,292758717542432797),(1475,118761551708293),(1478,17180852252),(1479,292763115857453076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14340f283c90449 0x85402d866b0776 0xca202dc449040a 0x7d404b85590a56) (w 0xc2407981830232 0xc3c37d86c100b6 0x10e4224872901aa 0xbc3968581060a)) (q (w 0x1c9c162859b0e5e 0xfec1ea405b817e 0xd44017409787fe 0x1fc40af405b80b6) (w 0x1c5c017830b13ba 0x2774017405b80b6 0x3cc0888ab8817f 0x9a06ac05b0e5a))) (q (q (w 0xbc02d80f188a6 0xba05fc0bf0233 0x1bea095c59b103a 0x2fc39081e5139a) (w 0xbc2cd8b01040a 0x55406a86c082ab 0xec40af40d58256 0x9c2cb802f057a)) (q (w 0x2fc017805b08a6 0x16a013c0d50e5e 0x1b0405f81e511f2 0x28f438b4027804e) (w 0x254437d4027804e 0x21a437d40d5850a 0x63c0a086df01be 0x16c3908027005e)))) (q (q (q (w 0x9c06a838c804f 0x1c8405f81e5005e 0x2fc406815e804f 0xd4401386c10232) (w 0xc2c0784027805e 0x9e017802700b6 0xbca017c15f1159 0x176415c820900de)) (q (w 0x232c01680ef0c02 0x57c05d84e70e52 0x1c7434482bf05ca 0x9c38c82cf0b12) (w 0x12a2016c6df0e5a 0x24f4286405b830e 0x28f205dc42f00df 0x35638b80bf8622))) (q (q (w 0x3be09a80f30ec1 0x402078c52b0a2d 0x13bc0d48457017a 0x21d439040bd8896) (w 0x131436f812d034e 0x13540bd41198e4e 0xaa07bc0f702e2 0x182015c37706ea)) (q (w 0x2dbc2f18b150752 0x2b8c0f2840107e2 0x1860008ac509f6 0x9cc095c4190cdd) (w 0x159403083730942 0x10bc07484230056 0x146443a819b0862 0xb459388b68057))))) (q (q (q (q (w 0xac38b82bf0df6 0x1b7c26384b5127e 0x1c842d3815b14c2 0x9c38c871d0d12) (w 0x1cbc1b783930002 0xf5a015c11901d2 0xcfc17a402d835e 0x109c40940619466)) (q (w 0x50621185d3115e 0x1b7a0aac01b04ed 0x9c38c83e1096a 0x46601582770232) (w 0x53c08c802f0e2d 0x1c5a015c02b04ee 0x2c94335402f8182 0x23cc087810b02a2))) (q (q (w 0x24fc36084cb091e 0x12c426080dd157e 0x1c8426287ed0dbe 0x1c6407e8729088a) (w 0x9da060c72d004e 0x79409680c10962 0xb5401387190fae 0x30601387190566)) (q (w 0x15442dd842f11d9 0xac38d85c70b26 0x12c4260893f025a 0x30639080c10e5e) (w 0x1c6a08cc18705cd 0x1b7a0a8c02b04ae 0x544360888b005e 0x4b421780c10e2e)))) (q (q (q (w 0x2fc360402f8e42 0x169a05fc02b0e36 0xac38d812f02aa 0x37c58580248183) (w 0x1a2414486df02ab 0x1c6439687270e3a 0xbc05f80c1004e 0x2640af8b6e830f)) (q (w 0x1c9c15f859901c2 0x9c38c80fd0e52 0x12d449f872d0182 0x1a2401286df098e) (w 0x171c39780fd0e3a 0x3040c3802b0e36 0x9c38c872d017e 0x3da04cc02f0e4e))) (q (q (w 0x1b7a05fc1990692 0x26438b828911ee 0xbc39380270e32 0x1cbc015871b0b8e) (w 0x124c1a3899281ef 0x21d421783d5014a 0x11542b880490e42 0x12d449f8b6f0752)) (q (w 0x79414484c7025e 0x23dc16a87d50dbe 0xac38d85890d12 0x1c5c159802f0e4e) (w 0x9c38c872d0132 0x79c36f402f81ee 0x3f439785c70512 0x1c6439687270182)))))) (q (q (q (q (q (w 0x266015871b004e 0x128c1ab87830b7d 0xac38d836b094e 0x1c8457580c0814b) (w 0x3f412885fa81ef 0x20b41d4872f079e 0x204c0f2827716de 0xac38d80270e32)) (q (w 0x1cb439086fb085e 0x55c0ca81a501aa 0x12c4260893f10ea 0xbc015871b025a) (w 0x3dc36040d58e42 0x1d3206ac6df01aa 0x11740ca81a50756 0x1cbc24d842f10ea))) (q (q (w 0x2ce4052852f04ee 0x30438e86890b4e 0x35439386df01d6 0x28c15240a58e42) (w 0x2a4c2d88565068e 0x6944c1889f0756 0x10bc43a845d032a 0x30405285c70e5e)) (q (w 0x162438e868901d6 0xac38d80270e32 0x354393872d0dbe 0x9406040a38e42) (w 0x1c5c0a886c10132 0x1a2406a87270146 0x9c38c872d0e3a 0x29626280a38dbe)))) (q (q (q (w 0x173206ac2890145 0xe2414b849305a6 0x12d437d8875127e 0x1a242b2854b098e) (w 0x1c5c0a9802f0b12 0x1314393842f02a2 0x171c39787210146 0x35409780270e32)) (q (w 0x1cb4015871b0d82 0x21d41c4849281ef 0x3dc37d82510542 0x3542e3812f0e5e) (w 0x9c38c85890d12 0x1c84015871b0e5a 0x24fa013c0a302a6 0x28c25a84c70262))) (q (q (w 0x131439340d5804e 0x36a06ac0a301aa 0x26421786fb0786 0xce43158641014a) (w 0x54c017802b01aa 0x30439080270146 0xae0f28a62804f 0xbe39880fd0e81)) (q (w 0x2662638afb13a5 0xfd44aa86411675 0x14cc2ad8403157e 0x29a42b385470a96) (w 0x1ee42178585052a 0x1edc04c85c7025e 0x1da43be86a90e1a 0x1e540138099898a))))) (q (q (q (q (w 0x29607e86d48147 0xa6c42040c18db6 0x28e26280a281ab 0xf1410a80f103c5) (w 0x14345ab83bb0266 0x11142248447031a 0x126206dc2bd0af6 0x3c622a843f087a)) (q (w 0x3de0cd81af0829 0x1e5a098c4cf14e5 0xda4190415190ea 0x57e0e1802682af) (w 0x61e59082110829 0x15cc2b8825508d1 0x134452081310ad2 0x2b605685248333))) (q (q (w 0x69611881df060d 0x43ea8a651025 0xc440b941a981ca 0x3c00b83a482e7) (w 0x7dc01341b38032 0x135445384188387 0x7d629385a683cf 0x28cc0b8838902f5)) (q (w 0x10720b8c4d50692 0x17ec31f805d012e 0xed41e7417b8786 0xec58141f787a6) (w 0x158210ec1ff0a1a 0x1af2113c56704da 0x95614c898903ae 0x15f43c184b10309)))) (q (q (q (w 0x171c044855d11ea 0xa8a044c82d06ae 0x1b6c1b8836f096e 0x96e57d82a2830b) (w 0xe8a0c2c5a90309 0x4b41b8426d8a6e 0x9a0c2c18504ef 0xdbc050428996aa)) (q (w 0x1af413281850db6 0xafc59b82e5057e 0x99643f80268143 0x9e20fec1fd004d) (w 0xa5e57d801b0462 0x1b1a14ec53f004d 0x56c09786db04ee 0x9c41a74277852e))) (q (q (w 0xd9c51184aa852f 0x1afc14f81850db6 0x28613b80a1034e 0x69c19688c706fd) (w 0xa8e05086c304ee 0x2dc40b847d0631 0x1e1c1b685810a56 0xa8c35e84c50646)) (q (w 0x1b6c1b380a106de 0x1b52050c2c5030a 0x9dc16283050806 0x1b1c12d85c70db6) (w 0x1a8a12dc6cd0142 0xc5435e42a381a6 0xaee0758894854b 0x1b1c4bd86c3054a))))))) (q (q (q (q (q (q (w 0x160423f88e0854b 0xc240c185c10a8a 0x8141a882c5109a 0x9c14a86c706f6) (w 0x96c3698277054a 0x1b0a0c1c6bf0142 0x2843638183138e 0x100c21785c88307)) (q (w 0x18fc28686cd0752 0x218436d84230ba6 0x7b40f480270a7e 0x7944ee86c303e2) (w 0x19f436486bf0306 0x96c36980a10d8e 0x61436340a184ee 0xa840bd85668307))) (q (q (w 0x170a0bdc42f114e 0x1ad208cc83f0232 0xcdc0604185894a 0x1b1429b882d0db2) (w 0x61413c82770142 0x7e410086aa830b 0x1b64060850d01c2 0x61429e8409105a)) (q (w 0x30613b80a10d8a 0x2c8a0c2c295004d 0x6142b141f18582 0x1cfa0c2c52f0a7e) (w 0xa841f5425b8972 0xa9657d84ba84f3 0xbbe20f86630a69 0x115455f863b086d)))) (q (q (q (w 0x161402481871306 0x10f426785a107b2 0x61e0a684648093 0x12820acc17902b1) (w 0x9a180c27304ea 0x20040134235846a 0xaa615480268607 0x9a0ffc1ff004d)) (q (w 0x1504013425f84be 0x98613080268613 0x22a131c263004d 0x90c120408b8486) (w 0xab612182ac8483 0x80a041c2430105 0x8dc01342038486 0x1ee03d8026846f))) (q (q (w 0x9a185c539004d 0x8ec01342398472 0x21612180848477 0x9a153c2a7004d) (w 0x1dc013425984b2 0xc56284802680ef 0x9a0e5c1cb004d 0x90c13f43199202)) (q (w 0x65e0cb802684ff 0x278a194c8b5004d 0x28d401343398486 0xa1e14380268683) (w 0x53a1a4c861004d 0x90c155414f8486 0xd6e3bc80268557 0x9a1b8c917004d))))) (q (q (q (q (w 0x9740134375923a 0xdde436802684bb 0x9a17ec2fd004d 0x90c22d427d84fa) (w 0xe4e5878026871b 0x9a00fc01f004d 0x90c2ae43a39226 0x260048026874b)) (q (w 0x9a17bc2f7004d 0x90c1cf43b191fe 0x5600a8026873f 0x9a025c04b004d) (w 0x13a401343ad875a 0xede5a78026876b 0x9a040c081004d 0x2c0c013404d809a))) (q (q (w 0x28e12180a28777 0x222013c21d004d 0xa435540898486 0x1b12014c017001e) (w 0x8763a487550002 0x7f4121c29d0a19 0x8e611c852c878f 0x1e52014c0190051)) (q (w 0x9921e4c6cd0002 0xa9c1c742658586 0xc3c0af81bb06b2 0x7a415a82d482bf) (w 0xa4454280708377 0x171c1ab83a480e3 0xacc0be86e50523 0x2ce4252830686b3)))) (q (q (q (w 0x113c146438f95f6 0x1b8415f86b5060e 0x2ac0f28870851b 0x13e4071850d031e) (w 0x10bc2078409080e 0xe3c0ad853d0dd6 0xdaa071c5930d6a 0x56c071828d07e6)) (q (w 0xa5414882ab071e 0x114c1ac86e10d6a 0x4aa071c5930dba 0x22ac46083010a36) (w 0x184375812b853e 0xb414486e10566 0xc0c1a4815b0dca 0x162434085a901c6))) (q (q (w 0x124a071c6dd0dee 0x29a20c7c5fb126e 0x63c150817b0a8e 0x1624024817110ea) (w 0xe5c146c25101d2 0x1b9c34080e90dca 0x1bdc37c80130dd6 0x1bca071c0e30dba)) (q (w 0x164c2cc86f90026 0x2d7c35e40138dee 0x1b8c4e386e50002 0x29a4375429181c6) (w 0xc8c06683910a8a 0xb142c084dd02b6 0x1be41b3829f0b36 0x38c37186dd01d2)))))) (q (q (q (q (q (w 0xc3c5a0837a860f 0x85c2c0434985ee 0x166c1a486bd042f 0x1b7414886e1058a) (w 0x38c37183070dca 0xa4600986e281c7 0x804069858105ba 0xafc17280e30de2)) (q (w 0x1e04306430783e2 0x17f21a4c0e30de2 0x8601082b7024a 0x70c5c7817d16b2) (w 0x1b9c34081e50452 0x74418386e101c6 0xd6637286dd053e 0x5f45ac80210451))) (q (q (w 0xd22010c1ed171e 0x78c10a86e30026 0xa7c1ac8021046e 0x1a040e886dd0596) (w 0xc1c37080e30dce 0x12c5be40138dca 0x5f607186f1076a 0x4b20e8c59b0521)) (q (w 0x742fe811d04aa 0x1b9c340858101a6 0xb6c0e880e30de2 0xb5415b82b50562) (w 0x1b720e8c6e1049e 0x4c0be81d103da 0x4e37283070dc2 0xcac14981bb0041)))) (q (q (q (w 0x5f62ca85808043 0x16020e8c4190cbd 0xaa412f41e38582 0x93e11b82cb0992) (w 0x160212ac3bf0159 0x1ea416685230522 0xedc1ba867501a6 0x38c37880130842)) (q (w 0xca433a425f853a 0xedc12f838306e2 0xc0c14e84b10982 0x97e00980e30de2) (w 0x289c543816d0ad1 0x1be42c2813112aa 0xa6c14585a70b8e 0x10bc2b085650a66))) (q (q (w 0x4b437b86e70d02 0x4c607186f10026 0x133c36e817b031d 0x152c43a8abf02de) (w 0x1a0404486f90806 0x4c096836f0dce 0x97c28c85370262 0x108437580e30de2)) (q (w 0x1282009c0e30de2 0xc042b1826904d6 0x38e54981988113 0x4c60ef84b706a5) (w 0x13fa0b7c899025d 0x4c00d817b8342 0x2ce457d83530abe 0x4c0cf80a684bf))))) (q (q (q (q (w 0x97c36d40a7898a 0x1ee405383ac84bf 0x9ae36d87710002 0x1ee4262817b0025) (w 0x97c36d826b025e 0x48c5b7835282f7 0x226400983a900e6 0x9ac097805f10ee)) (q (w 0x5ec12f87150db6 0x2b3403f40738f3a 0x4a03fc0730622 0x7bc125417b83be) (w 0xc842e9822b00d6 0x2b8c19d833f082a 0x44c19788eb0a0e 0xa7c3c686b91426))) (q (q (w 0xa7c15f828913fe 0x1dc408f875d0e2a 0x4c2035c07300fe 0x2684181407380fe) (w 0x1cc00981a7170a 0x1ac03f87710e2a 0x1ce09687b880d7 0x4c197888300d6)) (q (w 0x1ee41d684c50526 0x1c5403f877100d6 0xa540f6806c80d7 0x8e4069892080db) (w 0x136c21585650a8a 0x1efa03fc29d076e 0x160427a859d09a6 0xdd41f880d3032a)))) (q (q (q (w 0x1fc142828f0542 0x10ac3bb83b709b6 0x1e3435c8645025a 0x1ac3a3806d053a) (w 0x1fe45887b880db 0x1b6035874700da 0xb1446982310abd 0x1d1c45f89470676)) (q (w 0x1ddc03f411f80d6 0x1fe03587470a32 0x7340d082f70db5 0xc0c09785ef0742) (w 0x1ae4322807f07ea 0x1b43c6806b0e8e 0x434084884880db 0xd4436d830f05fe))) (q (q (w 0xdec06e82b1040a 0x54c03680750fba 0xc62036c06b0e8e 0xcec248827106f6) (w 0x1dc44a3897d023e 0x1e3435c864500da 0x1b63ae806b0e8e 0x4bc03aca6d0f39)) (q (w 0x1dc417b86db0606 0x1d1c036832d0662 0x1dda036c75d00d6 0x7b447c407f95f6) (w 0x1d1c26287b9021b 0x134036801300d6 0x1b400987710db6 0xd040738008823f)))))))) (q (q (q (q (q (q (q (w 0xdf2004c29d0382 0x4e40288225097e 0xa1c26d8109026a 0xd4c00481e503fe) (w 0x57c3fd81c1061e 0xc3c0bb8771098a 0x1ac3a38771023e 0x2603680130eba)) (q (w 0x2a7c111819b052d 0x1ae41bf8343128e 0x1d1c19581ed023a 0x1b4004829300d6) (w 0x7e263801e81cf 0x47e18189a103bd 0x1b4073801f0025 0x7ec094879c803f))) (q (q (w 0x1b6c00980010f72 0x260368009003e 0x1c5200fcafb06a5 0x28c00940098012) (w 0x2b8c0a1406d8662 0xacc19582d514ae 0x4a61b783b481cf 0xacc16a81e50101)) (q (w 0x1314004806b0e8e 0x231409487710eee 0x1c54004806b0e8e 0x1b6195806c8263) (w 0x25407780b104c1 0xcec1c283810706 0x20411d82870652 0x1ddc26084b10ee2)))) (q (q (q (w 0x1b4262829d0252 0x1ac3a3813100fe 0x2203fc4530012 0x1d1c38a81ed158a) (w 0x29a4031408180d6 0x19a42f2854f04f2 0x8a42ea85d30a32 0x12d4104820b0abe)) (q (w 0x204c07680d90446 0x243c686b90ff6 0xa5419581ed023a 0xcc400984c70e2a) (w 0x1fc3dc806b0e8e 0xcc4009801f0102 0x7e03587470102 0xf8450940818606))) (q (q (w 0x20403f87b90ff6 0x3be03587470012 0x19a41f8854f11a9 0x7c02680128253) (w 0x13607780811342 0x3ac1f3886505b1 0x1ee400f829d009a 0x1ac3a382b300fe)) (q (w 0x940d4401f8012 0x39447c888103da 0x1fe2628012809b 0x1ae402680750f72) (w 0x2403587470f1a 0xd52026c01f0db6 0x7a410488130242 0x3d455482d880eb))))) (q (q (q (q (w 0x134159803d01a2 0x1b6c004806b0e8e 0x1cc026c715003e 0xc0c1988a1280e7) (w 0x407282d70ff6 0x1ac3a382b300e6 0x13400f86db0012 0x62452640098f8a)) (q (w 0x7e4958327064a 0xf40ac8389150d 0x1ae07e870e809b 0x1a2039c29903ad) (w 0x164c00440698212 0x1d2407487548103 0x3be2a981b681a3 0x3bc084c5370a59))) (q (q (w 0x290a077c1b7047a 0xf44f241218156 0x4e6184800e8263 0x3a077c0ef11dd) (w 0xc7c131840d0616 0x1ec0778167094e 0x4842d2852c82bf 0x23c18f857d0aaa)) (q (w 0x57e0ff815e8243 0x2ac0bbc31b15d1 0x4d423b8a9c8313 0x77c55f87628353) (w 0x6a409f41cd8996 0x75e2bf8b868353 0x6f60c485c70379 0x59c01c803b16dd)))) (q (q (q (w 0x131c00781bd00b6 0x73607781cd096a 0x77a0bbc1770129 0x48404941cd839a) (w 0x59c36881df00b6 0x131c00780670066 0x6a2019c0ef096a 0xafc16280330626)) (q (w 0x7341b780ef059a 0x16e0c489028067 0x131c00780330afa 0xdbc25b80ef096a) (w 0x77c25a84c7001e 0x48617682d480cf 0x14120c4c5290a19 0x1694296842f052a))) (q (q (w 0x1c4c3cd831f15f6 0xe401d81888353 0x1dbc0bb8167064a 0x12d4263800f00ce) (w 0x131c00781a901de 0x5de0ef815f096a 0x2bec2be805b1341 0x12d4263800f0066)) (q (w 0x11c2019c1df01de 0x1ce202dc29504a2 0x1cc407e86fd051a 0xb140a987350d1a) (w 0x19c0518177057e 0x77c0de800902be 0x3bc25a84c7001e 0xeac54941898066)))))) (q (q (q (q (q (w 0x2afc42d805d09aa 0x6a62be842f14d2 0x5c424c853300b5 0x282c0d4874f13fe) (w 0x282428c801d05e2 0x8a410282950562 0xb6406c829506f6 0x2408e82b103da)) (q (w 0x124c12a88e080b7 0x152c296887501ae 0x13412385370a8a 0xb5438386ff085e) (w 0x1c3c1588a09023a 0x159a0d4c6ff01fa 0x14cc2158405048a 0x7ac5b783a901e2))) (q (q (w 0x16c38181a903ca 0x146400e82b11412 0xcc0de81890012 0x3c0bb813103be) (w 0x19c25a84c70146 0xb140a980ef02be 0x17e4341401d857e 0xb2c00e82cd02a6)) (q (w 0x16e14686668067 0x2407e86370732 0x2582033c69902a6 0xd5c2e385bd13ce) (w 0x3f402d406780ce 0x19c297882d0012 0xcc338857d02a6 0x18dc16286990382)))) (q (q (q (w 0xb2c00e82cd0732 0x10c4030812a8067 0x16e01e86370cce 0x19e0a681e50485) (w 0xb1434c85a900b5 0xafc33c80330cf6 0x7416686710562 0x44004405b8596)) (q (w 0x4cc09e803300b6 0xb34165801d022a 0xb34165801d0d3a 0x8c45b8401d83be) (w 0xf243b140338036 0x28e561894a80b7 0x3be38080010e19 0x69426180a30065))) (q (q (w 0x37439f40338036 0xdc45140a381be 0xc3c5c0813f04f6 0x7240eb827a822b) (w 0x111c16e4115822a 0x57e25a80128257 0xeda0bbc0d70a59 0x2c409a41898616)) (q (w 0x39404c80128163 0x934004409981ba 0x6a613883f0834b 0x6f614f86490ea9) (w 0x6f418687e704ed 0x77c009832f166e 0x12e41b785a91342 0x8408f41bd8512))))) (q (q (q (q (w 0x6f439f84970026 0x16a43be86a906de 0x6f611d852c8043 0xc62010c0210e19) (w 0x8d40ab41c986ce 0x79429e88e882af 0x195c2a741cd8446 0x7dc139851b0c72)) (q (w 0xefc21788ab1182 0x242c982050a2e 0xa7c0e681d78042 0x12c39b41cd87ee) (w 0x245888013096a 0xa2439f41ef8042 0x164414f81cd03de 0x86427841cd8f2a))) (q (q (w 0x75c111824906f2 0xa7c46081cd0a66 0x840048593085e 0x73638687950b22) (w 0x141c0c986450351 0x29741a685150446 0xa7c19581ed06fe 0x160405b83228327)) (q (w 0x96c0c98302816f 0x243be86a902b6 0x1e540e6870d0042 0x64e57280ae8043) (w 0x59c18e896d1249 0x1b0c25a80ab037e 0x6a647780210002 0x11543a0843902f9)))) (q (q (q (w 0x2a42c0417d9196 0x2d0a054c5950b86 0x24c054811b06fa 0x6a4190827f047a) (w 0x9f400e800d0016 0x8400086c30da2 0x2a4049411b91de 0xc8c13f823d0232)) (q (w 0x46c2cb83670f0e 0x9f4006801d11de 0x8400086c30da2 0x4660748008801b) (w 0x252a006c021001a 0x1f401c803b16de 0x62006c4b5001a 0x2dba01dc23f096a))) (q (q (w 0x232c1d4807d8406 0x19e412084e70e82 0x4361800d0076 0x594193403b8042) (w 0x24c03b80790076 0x8400086c3003a 0x12d417e86788077 0x1e6263808304ba)) (q (w 0x23403c4083811e 0xee00680830076 0x1e604980ab095d 0x252a041c31d02cd) (w 0x46e1908b19047a 0x23c08d80ab0231 0x131c00086c3003a 0xc8444e808a811f))))))) (q (q (q (q (q (q (w 0x20c2dc852c8117 0x5f41d4850d0116 0x25b42d3801d1342 0x131c0db84b51296) (w 0x72c17e82868107 0x12d44a580830117 0x3401d84c7011e 0x8400086c306de)) (q (w 0x9f40d1400d922a 0xbea01dc4b5098e 0x17d4041c519096a 0xf421d84cd0af2) (w 0x2b8c20b8a530b52 0x2adc009800107c6 0x7540f480050006 0xb540e9835502b2))) (q (q (w 0x7ac01d8021056a 0x8455b801305aa 0x7422c4005856a 0xcec48184b506da) (w 0x4c00085930942 0xec01084cb156e 0x2adc00980050656 0xb420b408f8042)) (q (w 0x46e001849d0bea 0x10ec26f802d03a1 0x20c08d417d887a 0x824106817d0af2) (w 0x23c0ec803b02b2 0x4c2d480050656 0xc010803d156e 0x28240734003856a)))) (q (q (q (w 0xd3a002c03d0566 0x282c002869109ee 0x5741f1817909de 0xcac1f688890532) (w 0xee01d8012800b 0x50420a830100e1 0x282c0108159005a 0x1401d82b31412)) (q (w 0x16a401e8ab70006 0xe010800d0232 0xb141b383190f59 0xc2cb84c704ba) (w 0x3455b80130232 0x9d454240058042 0xa641f18179069e 0x1419583ed1112))) (q (q (w 0xc17485a9104a 0xe010800d0232 0x2b140a1819309c5 0x27e2002c32b14ae) (w 0xde40d780f704de 0x174c2f780af06fe 0xcac16a82b50f1e 0xe340548232805b)) (q (w 0x1e41fe8787103e 0x1c3c2738111003a 0xcec07f826713d2 0xdfc1bc860501ee) (w 0x7ac0f681930ba6 0xba455b8013005a 0x408c85970142 0x282c195815d03e6))))) (q (q (q (q (w 0x114110868480e3 0x66c44440418082 0x84195804100e2 0x5c04880668083) (w 0x72425a84c711de 0x2adc00980410232 0x1c600680030042 0x100203cc1c91319)) (q (w 0x17942f185d3040e 0xa7c111822900c6 0x1e40008825085e 0x13c4211889501da) (w 0x282c26384b50422 0x4c02087b100e2 0x3408c8003156e 0x1ec401640418042))) (q (q (w 0x574562874b0d22 0xb655b832b03e6 0x8341f886070179 0x4040a580fa80c7) (w 0x1d8403181410c0a 0x13c403083730942 0xf400084f30422 0x8406c80ed0566)) (q (w 0x2b144098a091416 0x2adc016803b0566 0x840068003007a 0x282c010402d8082) (w 0x74c0a0860480c3 0x115c25087610896 0x18e00082d306e6 0x50407b833d00c9)))) (q (q (q (w 0x1960cd806303a6 0x52c46583f90765 0xfc431d860702ea 0x194250833d01ee) (w 0xacc504806309f6 0x108c27882110002 0xec01e84f30336 0x340018ab700c2)) (q (w 0xee01680410042 0x10c02283550d21 0x2dbc1d480f08087 0xcec58c89690a32) (w 0x7426389b307da 0x4c1b78005043a 0x7ac0f981e5156e 0x84021832b02ba))) (q (q (w 0x2b8c24a85a2800b 0x1d2c168891f1112 0x141ed83dd135a 0xb401d832b0086) (w 0xc08c85a90082 0xe010800d007a 0xc8c002c0ab023d 0x4c00e832b06de)) (q (w 0x131c008400d865a 0x51404981570012 0xcac1b7800d0292 0x361968013003a) (w 0x7400680050761 0xcb4009832b06de 0x360ad8008800b 0x77c26380031265)))))) (q (q (q (q (q (w 0xb3c1968013096a 0x22a008c32d0842 0x1dc25a801107d2 0xcb4009832b000a) (w 0x9dc00186d8800b 0x1314008c0210002 0xb3c1968013000a 0xdbc02589a0800b)) (q (w 0xa4185812d0b4e 0xa200ec4b10982 0x72014c3090616 0xb60008021023a) (w 0x1fa01dc2530011 0x2224016403d81ba 0x1fc010402d800a 0xb6000802d033e))) (q (q (w 0x8408e8029076d 0x25443cd40298002 0x11623383c48083 0x1da2019c12d0065) (w 0x3a4010404b8042 0x5616580148043 0xe22030c1c3049d 0xa7401340638b1a)) (q (w 0x1960058068804f 0x5c2011c02d0045 0x63c0da40698b1a 0x1de2cb800880e3) (w 0x2203cc5950011 0xd9c00440838b8e 0x23e2dc80088117 0x22048c35d0011)))) (q (q (q (w 0x155c00440a986ae 0x2be1af80088157 0x2205ec3610011 0x154400440e786d2) (w 0x3de2de800881e3 0x2207dc5bf0011 0x170c00440ff8b76 0x4062d483328013)) (q (w 0x4a08cc1470025 0x514009411b82c2 0x5060b28012823f 0x4a0a1c1630025) (w 0x131c00941458292 0x5260e08012828f 0x4a0a5c1c50025 0x6e4009407b80f6))) (q (q (w 0x4e0b3801282af 0xdaa042c1530109 0x57c4a4415382a6 0x46608c839282b7) (w 0x4020adc14702b5 0x3fa080c4870316 0x1fa07fc5450996 0x22c004415d95d6)) (q (w 0x540a283268013 0x123200ac2cb046e 0x224c0254145853a 0x7b416b82b1028a) (w 0x5162cd82db03ca 0x5160a287d70e91 0x28c429681ed0475 0xfc41478a690a8a))))) (q (q (q (q (w 0x1d8c43a83a1032a 0x1a5432282f90a6e 0x58603f812d0ebe 0xdec5348a310425) (w 0x22c3b183190672 0x51c4a48afb1346 0x3ac562874902be 0x3b40dd85d30c36)) (q (w 0x5140b0804b01b2 0x17220b1c75f0d2a 0x1d8c1d4842f1196 0x7940f6829d0a1a) (w 0x6ec2ef864702c6 0x364076875f0d2a 0x5ec0a281610096 0x5140b0804b01d6))) (q (q (w 0x5860248470828b 0x58e03b809101f5 0x6cc1e284a511e5 0x2f4057809282cb) (w 0x5160a28700815f 0xab20b3c5490979 0x2ae07b83950156 0x20407881770a2d)) (q (w 0xb34165867882e3 0x5dc258802882ef 0xdbc000804b005a 0xdbc000804b014e) (w 0x69407d4029857e 0xedc1518286814f 0x111c4a541798386 0x41408f809282fb)))) (q (q (q (w 0x62e1048498820b 0x10a424c80f5163d 0x6ac54d807081eb 0x10bc43a83ab09e2) (w 0xa5438f418f9136 0x65605480f68327 0x177c29885330835 0x67e04583188337)) (q (w 0x2aa0d1c00d043d 0x252a055c081015e 0x3c407b40af8076 0x1e405340f78102) (w 0x29e0cf815a80f3 0x282078c0f10379 0x77428b407780ee 0x23e040808f01ce))) (q (q (w 0x124c0b6816b05e9 0x1a72073c2b30112 0x3fc2b0407b80f6 0x3c20b5c42f150e) (w 0x134c41c40f18616 0x3c45c1416d9466 0x4cc1668118833f 0x10602086d88233)) (q (w 0x4a0d2c15f0e6d 0xa9c08f809b00f6 0xc9203dc2a9032e 0x83c5a3409b8236) (w 0x10541f885d30c3a 0x46c02a83d28237 0x161407e80bf0bf6 0x69202ac6bf008e))))))))) (q (q (q (q (q (q (q (q (w 0x404240411b828e 0x12820d2c8c90203 0xb620d4c4350416 0x5d206cc2b701b2) (w 0x181c2ea82090572 0x9820bac3350c56 0x25404982350136 0x26e0ab814b032e)) (q (w 0x10a407a820900b1 0x19408183b880b3 0x3d6187848f0222 0x1e5a081ca370bf5) (w 0x794020414b8f12 0x6be43a879a82af 0x30a0d9c4470ecd 0x18ca061c6fd052a))) (q (q (w 0xaf417241b58fe2 0x80406982dc836f 0x1d5a0dbc1f1036e 0xb43b741b98806) (w 0x17c38141bb8db2 0xe6c1ce877307a2 0x226c39c41bd8d92 0x5320dfc6fd0d86)) (q (w 0x22f20a6c265062a 0x3740d081510b32 0x706231846100fe 0x10bc12883a11005) (w 0x70403486bf0d9a 0x5340df80fd00fe 0x70614e83a9076e 0x1b1437f889b0e9d)))) (q (q (q (w 0xa7428683a90382 0x2d9403f41c1825a 0x259438941c580be 0x7263a286d9025a) (w 0xedc286814d0382 0xa8428e41c1853a 0x2fc4e6895104d2 0x1cc437e873901fa)) (q (w 0x74601e8812839b 0x74437f81c50e9d 0x73c40941c5839a 0x1b3415982d500fe) (w 0x7940e286c50d86 0x72409681c103fa 0x1b120e0c1c103fa 0xa5405d40a5814a))) (q (q (w 0x6fc39c86fd0752 0x1f5c04c87068177 0x1d3a04cc02d118a 0x2b1c0e2c6ff14c6) (w 0x114c05d806d0132 0x1e2438740998382 0xa541d4806e8393 0x724037c42f1136)) (q (w 0x1d3a0a5c0fd0296 0x52c37f81c980de 0x1f7204cc1c10132 0xac405d814b80da) (w 0x1b542cc83050182 0x1b140c186bf01fa 0x2660e084530132 0x1c1c39c841d0351))))) (q (q (q (q (w 0x2bac1d087c91286 0x2fc4298ac109f2 0x1fc1cf81a10a32 0x161415884c10962) (w 0x7360368ac48353 0x114c0d483050e82 0x1b0a0d4c0fd03ca 0x79422981a9039a)) (q (w 0x6a40e286c48353 0x6a604c81e50382 0x199c3cb82c30609 0x73e5318632839b) (w 0x7460f2859901c2 0x7340e88a630e1d 0x8040fc81e501fa 0x7160f281c1038a))) (q (q (w 0x60c05285990181 0x26604c81a9038a 0xb920c1c06d1189 0x26409641a98052) (w 0x7b414a80408133 0x2640e087450e26 0xa540ab88ac8083 0x2640e080410e26)) (q (w 0xedc0a683c68083 0xd942324099853a 0x40c1bb846701a6 0x24dc1d48a19142a) (w 0x1bf40df842f00be 0x2641db87310e72 0x20c181414d853a 0x55c0ae876282af)))) (q (q (q (w 0x2ea0a6c14d005a 0xae39c86fd0056 0x5ac35940bb829a 0x2ce4258852f0342) (w 0x20c2d3807f15f6 0x1c04037876282d7 0x1d8a0d4c1a902d6 0xa542c089510052)) (q (w 0x7e410081b501a6 0x5ac0d4831703ca 0xa60a680810176 0xa4036803d1065) (w 0x1fa014c453029a 0x1b1c35f803d8502 0x20436180c10132 0x7436340bb8052))) (q (q (w 0xacc35f814b02ae 0x114c01486c50176 0x1dca00ec0410346 0x741cd839d1612) (w 0x1a8c33c401d825a 0xedc04c859b01a6 0x5f40624029853a 0xb1c10a81c30746)) (q (w 0xa604c802906b6 0x1aca020c15d0e0d 0x3e4536850d02f2 0xa7425884c100fe) (w 0x4b4014859b0082 0xea45538a628053 0x271c37e8739037e 0xb72020c59b0142)))))) (q (q (q (q (q (w 0xf4399409981b6 0xa402080990dfa 0xf600e859b0142 0x2d204cc1b312d9) (w 0x14dc04c82bd0256 0x742cd803d0a7a 0x25c4011403d825a 0x1b4096807f01ba)) (q (w 0x284014803d08a6 0x8e0de801d0b36 0x8540e183a30031 0x111c069835b0053) (w 0x14f429b80b48133 0x132c548807e8177 0x166c048808301f6 0x24600e802300ee))) (q (q (w 0xbe407c817916dd 0x114c0a2806d053a 0x20c10f40c58b36 0x314048802d018a) (w 0x8c03b803d005a 0x854580401d803a 0xb621c821a8047 0x5fc3068b870279)) (q (w 0x4e41db403d888e 0x6cc2c080990312 0x40203bc081058a 0x74247859903c2) (w 0x98400f80b08123 0x2541c083850476 0x41c1948017032e 0x1a6407e8676812b)))) (q (q (q (w 0x1840698091012a 0xc0c0ab83b7003a 0x1304258829d025a 0x34c04880948133) (w 0xedc00e80610d3a 0xa74096830302ae 0x18604c84c10962 0x25618189a30259)) (q (w 0x4b403089a30605 0x69c43a86b28133 0x4b417c84b100fe 0x26403080f10982) (w 0x2dc420186b280c3 0x130407c850d02f2 0x55c07a812d0962 0xa74030859b003a))) (q (q (w 0x1860308077012a 0x111401e8b870121 0xf600e848f0b32 0x1d3a035c06b0dfd) (w 0x18403688c50372 0x742298257005e 0x1de096803d00d6 0x2cd44b681831319)) (q (w 0x6540fa84b11672 0x20c22982570b4e 0x7403080770102 0x12c413685a680ef) (w 0x24609680771346 0x17e433d806d110d 0x114c1658177059a 0x2e1c182807700c2))))) (q (q (q (q (w 0x25600e848f088a 0x25407081e3030d 0x742478445170e 0x5c204ac0910102) (w 0x1cc17c40998a6e 0x2541e2809900fe 0x4b4048807700c2 0x454011813280e7)) (q (w 0x130422f80b500ca 0x1cc18784b10b36 0x8e03982c5003a 0x31445f81a7045d) (w 0x196039802300fe 0x8c032890b0e65 0x234055402380fe 0x20c0b182e70302))) (q (q (w 0x18400e830f01ea 0x8c09640658962 0x1ef2011c073036e 0x1e6c01e80738806) (w 0x20c2d3403d8046 0x1dc439876e80ef 0x12c4389895700fe 0x1840118745007a)) (q (w 0xf1404c879280c3 0x740b980b30f12 0x184096401d8046 0x22fc209401d803a) (w 0x1c4c01e80650ede 0x740db84530e8a 0x1bf200ec12d0046 0x1cfc361873910ee)))) (q (q (q (w 0x1ce449b86fc8047 0xacc3a9403d8d86 0xcc4458406181ca 0x10540318a8680cb) (w 0x19041e188a703ce 0x14cc1fa841b083a 0x18e2b285670a8e 0x1c203bc10f0269)) (q (w 0x25c177407f8356 0x1c428c805d0866 0x74354877d0236 0xea45538812811b) (w 0x17ec32283cf1576 0x24621783a107e2 0x133c048814b0119 0x1c34128887509e2))) (q (q (w 0xdbc3ca842f009a 0xacc07e86a90efa 0x482046c01d0eaa 0xacc046829d00da) (w 0x1b600e87550e7e 0x1640a385191295 0x9441d783ab1192 0x6fc02480bf077e)) (q (w 0x1ce4011803d0dfa 0xf639a868d0d86 0xa1406b83a70d99 0x11741dd826301ca) (w 0x7428683a905c6 0x1604063848480b3 0x1aac55f844d0996 0x70c0ff88630d9a))))))) (q (q (q (q (q (q (w 0x1662cc805903ca 0x3940d284b30d99 0x23622a845d0872 0x3b41d5818b06f5) (w 0x146436686bf05e2 0x7941cf88631026 0x108c04683a90a1a 0x164032815f028e)) (q (w 0xf402182af0566 0x1b41b785991322 0x11aa01ec01d0b0a 0x1d407280bf12a6) (w 0x2944c7809d04a2 0x1b401e802f00d6 0x59c177403d8b0a 0x28b42fd83ab044e))) (q (q (w 0x10bc5a289371136 0x254c3a584670e9e 0x1d5a02cc6ff01ca 0x39402480591102) (w 0xf434886c50e62 0xb342c0403d80da 0x7fc33c8059889a 0xf941d4850d06ee)) (q (w 0x9442cc80fd00d2 0x1d414a806280eb 0x1bf4024842f04a2 0x3f439a868d0e72) (w 0xe2c03b819680c7 0xef41dd8037070e 0x7428682e30812 0x27c2fd40758b4e)))) (q (q (q (w 0x16bc04983470b06 0x14b42a285530b62 0x15c408f8581063e 0xb8c22a80130872) (w 0x1de28c801d0752 0x4c046c2590211 0x160424580cb0a1e 0x113408584cb012b)) (q (w 0x1c1c338898d157e 0x5d40ff81c30b32 0x3b40a4815f028e 0x108c562881301d6) (w 0xdbc03a81e51416 0x25e07e811d0b0a 0x2b203bca0b00ed 0x42424980d710b2))) (q (q (w 0x2b1412385450602 0x21d403b850d03ca 0x3f4383898d085e 0x1940a3815f0086) (w 0x66a03bc58500d2 0x204c104847101da 0x9440f6837b052a 0x108c03482f100ee)) (q (w 0x25c03281491416 0xdbc2cc80630086 0x18e08e858500da 0x17415089ef0a19) (w 0xf9404880710752 0x944034879702a2 0xbc035898f1692 0x1b41b780fd00c6))))) (q (q (q (q (w 0x33c03a402f8b0a 0x10bc2cc850d0752 0x1134085809480c7 0x2a4a03bc599050e) (w 0x159442d805d07fe 0xa5410282290ace 0x132c26a807706f6 0x57c0a38abf12d2)) (q (w 0x18c0f282bb0292 0x1242cc874f085e 0x38a02ec6910e96 0x26cc201816d0422) (w 0x12402e875709a2 0x1a443a586ff0e62 0x1614036803d005e 0xa7401586c2805f))) (q (q (w 0x10bc0f580548057 0xabc35f870710c6 0x64a01ec2b3003a 0x364431881301da) (w 0x354044803d03da 0xac02182af0566 0xa74297801d00da 0x1940af403d805e)) (q (w 0x1b401e873112d2 0xbc14e85370a7a 0xa7429780c2807b 0x824076849880ab) (w 0xdec2a380d91026 0x1c1c3b9818503da 0xe6c1e7405d853a 0x1342b085fb1526)))) (q (q (q (w 0x2b043e4805d085e 0xdbc06a808901ce 0x19407e852f0b0a 0x1b402a8043053a) (w 0x151c1164043823a 0x1bfa026c1990782 0x1d3c2178567052a 0x14bc14e803d0086)) (q (w 0x2bac03f402f805e 0x1c34354879510ea 0x1c3412880bf003a 0xf607e801d0da6) (w 0x7f420882eb0775 0x11c2021c5a7003a 0x14644ff84990a66 0x94414a84430092))) (q (q (w 0x2fc383869f0d66 0x1174092816e80ab 0x14340f281ce80bb 0x169c43a805d0752) (w 0x57c0a3805480bb 0x10c02e869f02aa 0x16640708a0b165e 0x94414a816080ab)) (q (w 0x176383869f0ee6 0xf4c43a812508e5 0x158411385470bf6 0x35402e842f008e) (w 0x2fc02a852f053a 0xf407e85990182 0x63c3cb404786de 0x57c0a38b710a32)))))) (q (q (q (q (q (w 0x2fc128898f004a 0x11c0528b4900d6 0xdbc2c280fd007a 0xf614e8042804b) (w 0x166407086170391 0x48c03740438dfe 0x162c3d589b3009a 0x124021875709a2)) (q (w 0x1d54348874b0d8a 0xb3c2c280250dfe 0x96017803d003a 0x92021c3111441) (w 0x11c2012c02f04ae 0xce4128849b00d2 0x1a54380852f04da 0x3a418185a70ebe))) (q (q (w 0x74012804b1346 0x9600e802501a2 0x29a4522827505e5 0x6c4105828f0c26) (w 0x215c453805700e2 0x4a404381b0805f 0xf0c32386410c32 0x28540814047805e)) (q (w 0x10bc02f89371432 0xf0c0d684de8093 0x124023802f07be 0x1e2988006805f) (w 0x10bc53480ff09e1 0x20437e82950e72 0x11e012808302ae 0xcc415980650241)))) (q (q (q (w 0x26342a2803e8093 0x169c0af852f032a 0x20c0ab8afb1672 0x2040238049007f) (w 0x11e0128157003a 0x1cc42b688b1007d 0x7404180470eaa 0x1aca01fc0250102)) (q (w 0x11e0af898d09c2 0x121c0d0842d02a1 0x45c060899102ca 0x3ec09e80bd0086) (w 0x113c25284a303c6 0x2ce4297804702a6 0x20c25c85a715f6 0x20400e803f02ae))) (q (q (w 0x114017403f804a 0x21d4278817102b2 0x1d7c3a4829d02b6 0x1d8c21787010d2a) (w 0x82c0768006805f 0x204c06c89ff0ace 0x7b419c837b048e 0x5143b1842f005e)) (q (w 0x1d24098804b0e02 0xc39986950ebe 0x219422e4007803a 0x3ac032829d1026) (w 0xc3998749000e 0x7401f804b004a 0x67404785a6800f 0x38422783c5016e))))) (q (q (q (q (w 0xafc0ed82e50466 0xbe0f88081003a 0x462003c025000e 0x5404d807b004e) (w 0x1c059829d1706 0x7fc02c869c802b 0xa742cc80750386 0x5443b86d900e6)) (q (w 0x1c4c3cd80b30f6e 0x1c4a00ac007003a 0x1d6c3db86d900c2 0x1c00a801d0e8a) (w 0x9e0af8956804b 0x8fc01fc5050211 0x1161de807c8087 0xe1c09f84750269))) (q (q (w 0x2c6c08285810c3e 0xfa023c5990292 0xfe0098047063e 0x10bc00e82e3006e) (w 0x51c1a285a70292 0xe401a803e806f 0x524217803716de 0x1cc0a383450b4e)) (q (w 0x2e0c0a38043008a 0xa54217801d004e 0x9e3cd80b30e26 0x7b401380eb05b1) (w 0x1d1415980250e26 0x1c3db80150eb6 0x166419b4015803a 0x1c00a879b00e6)))) (q (q (q (w 0x143ee819e802b 0xacc5c680830ede 0x1d143ad8713002a 0x1d4c0ab4005800e) (w 0x1407583e10ede 0x1edc3a282b30e26 0x54003875b003a 0x1400a802e800b)) (q (w 0x2a403c80b6800b 0x2704040801d057e 0x560978302800f 0x143425d82e30395) (w 0x1ccc075881303ca 0x5402580d101d2 0x9600e829d02f6 0x4bc2d3801b12d9))) (q (q (w 0x6c458896c804f 0x1cfc0c1870c805f 0x9c198802e806b 0x9e0bd812f0b4e) (w 0x9c3aa402f806a 0x14012801d005e 0x514198817a805f 0xbc02580e90e66)) (q (w 0x9600e8005004a 0x2a457d80790065 0x940068b39001a 0xec05a402f800a) (w 0x2ba019c0fb01ee 0x251c19d80fb01ee 0x20437e8733065e 0x1f5c5c786fe806b)))))))) (q (q (q (q (q (w 0xd419880eb028a 0x34118830302f6 0x94017801d0096 0x110c2354025800a) (w 0x9440c889eb13fe 0x5ec12b827701be 0x3c00b80190c6e 0x2bec4c6829512d2)) (q (w 0x6600d812f0462 0x1a017c0df009d 0x4bc01e84b90032 0x6c05d4007803a) (w 0x6c1a54019857e 0xf1c11884110396 0x6e00e829d03fa 0x12c074814f0b6d))) (q (q (w 0x7a01bc2bf003a 0x2e40b4810b00a6 0x4cc028813b026e 0x7940fc82230452) (w 0x76c1de80850a1a 0x44c018802f04ee 0x5ec17081c70506 0xdc13684bb0462)) (q (w 0xa9400d82ab052a 0x1c043af80d1057e 0x1c02580e90ec6 0x1e0028025003a) (w 0x20400680190b4d 0x160028025000e 0x1142003c0ef0d7d 0x1a0c39b889b03fe)))) (q (q (q (w 0x23e200cc7950e1a 0x117200dc67900ce 0x2dbc1d481bf01ca 0x6400d81ff001e) (w 0x4c288808c801f 0x32406689810f16 0x5c1de858116de 0x166c00e800b0592)) (q (w 0x2e0a3815f0606 0x2c00782c70051 0x28400e815f028e 0x1c32007c17b0b36) (w 0x4e39f8795168a 0x1bf400bc2c5042d 0xac02040198b36 0x2840098019021a))) (q (q (w 0x3c00e817b0b36 0x1224386400f800a 0x144c4c040138e7e 0x54447984830afe) (w 0x3cc27987e90996 0xc0c0d08991024e 0x166c0508157002a 0x8a00cc005003a)) (q (w 0x74009802700ca 0x7400780a30032 0x3e002859b0142 0x3c02580170e65) (w 0x142cd80110142 0xd4405b400f803a 0x166c00e82c50b5a 0x29a007c005001e))))) (q (q (q (q (w 0x5ec00185a71346 0xa7400e800f000a 0x3a400683028023 0x7402587330006) (w 0x3ac01684568027 0x44009801d0096 0x5ea008c00f000a 0x22009c7330006)) (q (w 0x169c1e2847b1346 0x16042a2852f0a2e 0x8141628a690ace 0x7b419c842f0446) (w 0x166c00187010ec6 0x1400e800f0022 0x74009817b0013 0x8c401a4013801e))) (q (q (w 0x1ccc0018021001a 0x22c0194003803a 0x3416b82310562 0x3ac00481450042) (w 0x4400980030662 0x166c00e800f0096 0x275c0374003800a 0x16c0bd82890672)) (q (w 0x166c5af80a1000e 0x282003c01d138e 0x1fc40c6400992c6 0x166c004401185be) (w 0xb7421c89c70096 0x14001801d000e 0x1c1868010800f 0x1400182bd05ba)))) (q (q (q (w 0xa1c4358b6e8007 0x743db80050016 0x1d141f780031706 0x1b644a7801d0006) (w 0xc389801d0f6e 0x67a003c00505ee 0x2600180070166 0x1dbc00481a7035d)) (q (w 0x169a003c003000e 0x1c00a80b3001a 0x187a003c003053a 0xd8c0498045068a) (w 0x5045c181471516 0xc8c088811f0286 0x74162808b016e 0xaac0dd80b30b36))) (q (q (w 0x1c00280030e8a 0x3c3b78873001e 0x1c00187450e26 0x3ec01d8932800f) (w 0x34118808b01ee 0x166c003800f0166 0x12003c0050006 0x1b62004c007138e)) (q (w 0x243b7800116ba 0xaf400e80030f6e 0x5000e 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h56 h58 h64 h74 h84 h93 h94 h100 h110 h116 h120 h122 h124 h125 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u114 Z910 114),(R u37 Z1912 37),Z3417⟩,⟨(R Z295 u69 69),(R u71 Z1172 71),Z2217,Z3897⟩,⟨Z515,Z1389,(R u110 Z2475 110),(R Z3984 u84 84)⟩,⟨(R u71 Z740 71),Z1639,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z4087⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z991 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),Z3505⟩,⟨(R u7 Z335 7),(R u56 Z1201 56),(R (R Z2299 u46 46) u173 173),(R Z3916 u100 100)⟩,⟨Z548,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u37 Z2712 37),(R Z4005 u100 100)⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),(R u57 Z3117 57),Z4115⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1072 u69 69),(R u57 Z2076 57),Z3645⟩,⟨(R u1 Z401 1),(R u121 Z1270 121),(R u126 (R u110 Z2372 110) 126),Z3941⟩,⟨Z599,Z1560,(R u114 Z2798 114),Z4026⟩,⟨Z796,(R Z1788 u51 51),(R Z3261 u125 125),(R Z4150 u124 124)⟩⟩,⟨⟨Z162,(R Z1126 u94 94),(R u110 Z2148 110),Z3773⟩,⟨Z454,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2411,Z3962⟩,⟨Z680,Z1589,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4066⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z3328,(R u65 Z849 65)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z919,(R u110 (R u101 Z1936 101) 110),Z3427⟩,⟨(R u7 (R Z317 u5 5) 7),Z1184,Z2221,Z3901⟩,⟨Z522,Z1393,(R (R Z2511 u50 50) u51 51),(R Z3988 u84 84)⟩,⟨(R u71 Z748 71),Z1651,(R u57 Z3003 57),(R Z4097 u124 124)⟩⟩,⟨⟨(R u1 Z42 1),(R (R (R Z996 u28 28) u52 52) u148 148),(R u56 Z2023 56),Z3599⟩,⟨(R u7 Z341 7),Z1222,(R u101 Z2317 101),Z3921⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R u93 Z1499 93) u125 125),(R u101 Z2736 101),Z4009⟩,⟨Z775,Z1712,Z3211,Z4119⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1094,(R u121 Z2100 121),Z3661⟩,⟨(R u65 Z428 65),(R u121 Z1277 121),(R u110 Z2377 110),Z3946⟩,⟨(R u93 Z635 93),Z1572,(R u56 Z2810 56),Z4035⟩,⟨Z801,Z1822,Z3300,Z801⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u7 Z1135 7),(R (R Z2191 u44 44) u171 171),Z3821⟩,⟨Z458,Z1341,Z2430,Z3967⟩,⟨Z705,(R u93 Z1594 93),(R u57 Z2919 57),Z4070⟩,⟨Z866,(R u101 Z1892 101),Z3359,Z866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z942 u51 51),(R u101 Z1941 101),Z3469⟩,⟨(R u71 Z322 71),(R u56 Z1191 56),Z2256,Z3905⟩,⟨Z529,Z1432,(R u116 (R u115 Z2627 115) 116),(R Z3992 u84 84)⟩,⟨Z759,(R Z1655 u94 94),(R Z3024 u51 51),(R Z4103 u100 100)⟩⟩,⟨⟨(R Z61 u130 130),(R (R Z1049 u5 5) u29 29),Z2029,Z3604⟩,⟨(R u71 Z361 71),Z1235,(R u126 (R u110 Z2361 110) 126),Z3925⟩,⟨Z582,Z1517,(R u56 Z2757 56),Z4017⟩,⟨Z779,Z1730,(R (R Z3233 u64 64) u191 191),Z4131⟩⟩,⟨⟨Z141,(R Z1102 u150 150),Z2112,Z3670⟩,⟨Z443,Z1296,Z2388,Z3950⟩,⟨(R Z647 u69 69),(R u93 Z1580 93),(R u115 Z2843 115),Z4039⟩,⟨Z811,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3318,Z811⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1146 7),Z2197,Z3852⟩,⟨Z462,(R (R Z1362 u28 28) u155 155),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3971⟩,⟨(R u7 Z716 7),Z1608,(R u57 Z2924 57),Z4078⟩,⟨Z878,(R u101 Z1899 101),Z3382,Z878⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z964 u84 84),(R u37 (R u7 Z1973 7) 37),Z3475⟩,⟨(R u71 Z331 71),(R u56 Z1197 56),(R (R Z2275 u100 100) u124 124),Z3912⟩,⟨Z541,(R (R Z1446 u84 84) u124 124),Z2700,Z4000⟩,⟨Z765,Z1659,(R u121 (R u115 Z3039 115) 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u65 Z67 65),Z1056,Z2064,Z3632⟩,⟨Z386,(R u57 Z1250 57),(R u110 Z2368 110),Z3937⟩,⟨(R Z595 u74 74),(R Z1526 u62 62),(R u114 Z2786 114),(R Z4022 u100 100)⟩,⟨Z787,(R u114 Z1757 114),Z3246,Z4139⟩⟩,⟨⟨Z158,Z1108,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3752⟩,⟨Z450,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2401,(R Z3957 u124 124)⟩,⟨(R (R Z674 u46 46) u142 142),Z1584,(R Z2856 u120 120),Z4043⟩,⟨(R u1 Z827 1),(R u37 Z1875 37),Z3323,(R u1 Z827 1)⟩⟩,⟨⟨Z288,(R u71 Z1165 71),Z2206,Z3870⟩,⟨Z503,(R (R Z1366 u28 28) u155 155),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3979⟩,⟨(R u7 Z725 7),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4083⟩,⟨(R u114 Z899 114),(R u37 Z1906 37),Z3388,(R u114 Z899 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z911 u84 84),(R u37 Z1915 37),Z3422⟩,⟨(R Z296 u69 69),(R u71 Z1175 71),Z2218,Z3898⟩,⟨Z517,Z1390,(R u110 Z2477 110),(R Z3985 u84 84)⟩,⟨(R u71 Z742 71),Z1641,Z2999,Z4088⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z3521⟩,⟨(R u7 Z338 7),(R u56 Z1202 56),(R u110 (R u101 Z2304 101) 110),Z3918⟩,⟨Z551,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u37 Z2714 37),Z4006⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),(R (R Z3129 u29 29) u62 62),Z4116⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1076,(R u57 Z2080 57),Z3647⟩,⟨(R Z410 u137 137),(R u121 Z1271 121),(R u110 Z2373 110),Z3942⟩,⟨(R (R Z625 u5 5) u29 29),Z1562,(R u126 Z2799 126),Z4027⟩,⟨Z797,(R Z1791 u51 51),(R Z3263 u125 125),Z4152⟩⟩,⟨⟨Z163,(R Z1127 u94 94),(R u110 Z2154 110),Z3810⟩,⟨Z455,(R (R Z1338 u74 74) u122 122),Z2414,Z3963⟩,⟨(R u110 Z682 110),(R u93 Z1590 93),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R Z4067 u100 100)⟩,⟨(R Z859 u113 113),(R u101 Z1889 101),Z3351,(R Z859 u113 113)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z922,(R u101 Z1938 101),Z3430⟩,⟨(R u71 Z319 71),(R u56 Z1186 56),Z2222,Z3902⟩,⟨Z523,Z1421,(R u116 (R u114 Z2583 114) 116),(R Z3989 u84 84)⟩,⟨(R u71 Z749 71),Z1652,(R u57 Z3011 57),(R Z4098 u124 124)⟩⟩,⟨⟨(R u1 Z43 1),Z1023,(R u56 Z2025 56),Z3601⟩,⟨(R u7 Z342 7),(R (R Z1230 u84 84) u120 120),(R u101 Z2320 101),Z3922⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1511,(R u101 Z2742 101),Z4010⟩,⟨Z776,Z1723,Z3226,(R Z4126 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1097 u150 150),(R u121 Z2102 121),Z3663⟩,⟨(R u65 Z430 65),(R u121 (R u93 Z1279 93) 121),Z2382,Z3947⟩,⟨(R u93 Z637 93),(R Z1574 u29 29),(R u56 Z2815 56),Z4036⟩,⟨Z802,Z1825,(R u126 Z3306 126),Z802⟩⟩,⟨⟨Z264,(R u7 Z1137 7),(R (R Z2193 u44 44) u171 171),Z3823⟩,⟨Z459,Z1352,Z2432,(R Z3968 u100 100)⟩,⟨(R u7 Z710 7),(R u93 Z1595 93),(R u57 Z2920 57),Z4071⟩,⟨Z869,(R u101 Z1895 101),Z3372,Z869⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z943 u51 51),Z1958,Z3470⟩,⟨(R u71 Z327 71),Z1193,Z2262,Z3906⟩,⟨Z535,(R (R Z1442 u84 84) u124 124),(R u116 (R u115 Z2630 115) 116),(R (R Z3996 u84 84) u124 124)⟩,⟨Z761,(R Z1656 u94 94),(R u121 (R u115 Z3036 115) 121),(R Z4104 u100 100)⟩⟩,⟨⟨(R u65 Z62 65),Z1050,(R u56 Z2031 56),Z3609⟩,⟨(R u71 Z365 71),(R u57 Z1239 57),(R u110 Z2362 110),Z3926⟩,⟨Z591,(R (R Z1523 u29 29) u62 62),(R u56 Z2769 56),Z4019⟩,⟨Z780,(R Z1735 u50 50),(R (R Z3234 u64 64) u191 191),Z4132⟩⟩,⟨⟨Z155,Z1103,Z2117,Z3689⟩,⟨Z444,Z1305,Z2389,Z3951⟩,⟨Z652,(R u93 Z1581 93),(R u115 Z2845 115),Z4040⟩,⟨(R u1 Z814 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3319,(R u1 Z814 1)⟩⟩,⟨⟨Z284,(R u7 Z1148 7),Z2198,Z3854⟩,⟨Z493,(R (R Z1363 u28 28) u155 155),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3972⟩,⟨(R u7 Z720 7),Z1609,(R u57 Z2925 57),(R Z4079 u100 100)⟩,⟨Z881,(R u101 Z1901 101),Z3384,Z881⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z971,(R u37 (R u7 Z1974 7) 37),Z3500⟩,⟨(R u71 Z332 71),(R u56 Z1198 56),Z2276,Z3913⟩,⟨Z545,(R u93 Z1485 93),(R u37 Z2703 37),Z4002⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R u121 (R u115 Z3040 115) 121),(R (R Z4111 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z68 65),(R u93 Z1058 93),(R u57 Z2067 57),Z3633⟩,⟨Z387,(R u57 Z1251 57),(R u126 (R u110 Z2369 110) 126),Z3938⟩,⟨(R Z596 u74 74),Z1553,(R u126 Z2788 126),Z4023⟩,⟨Z790,(R u114 Z1758 114),(R Z3258 u125 125),Z4140⟩⟩,⟨⟨Z159,Z1109,(R (R (R Z2142 u46 46) u58 58) u170 170),Z3754⟩,⟨Z451,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2404,Z3959⟩,⟨(R (R Z675 u46 46) u142 142),Z1585,(R u56 Z2862 56),(R Z4047 u124 124)⟩,⟨(R Z833 u145 145),(R u37 Z1882 37),Z3324,(R Z833 u145 145)⟩⟩,⟨⟨Z290,(R u71 Z1167 71),Z2207,Z3872⟩,⟨Z509,Z1372,(R u110 Z2464 110),(R Z3980 u84 84)⟩,⟨(R Z728 u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2937 121),Z4084⟩,⟨Z907,(R u37 Z1908 37),Z3390,Z907⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z917,(R (R Z1931 u46 46) u166 166),Z3424⟩,⟨(R Z298 u69 69),Z1182,Z2219,(R Z3899 u84 84)⟩,⟨Z519,Z1391,Z2486,(R Z3986 u84 84)⟩,⟨(R u71 Z745 71),Z1642,(R u57 Z3000 57),Z4089⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z994 u28 28) u52 52) u148 148),Z2011,Z3524⟩,⟨(R u7 Z339 7),Z1203,(R u110 (R u101 Z2307 101) 110),Z3919⟩,⟨Z557,(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z2722 u181 181),Z4007⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),(R u126 (R u110 Z3198 110) 126),Z4117⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1088,(R u121 Z2093 121),Z3649⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1274 93) 121),(R u126 (R u110 Z2374 110) 126),Z3943⟩,⟨(R u93 Z628 93),Z1563,Z2806,(R Z4031 u124 124)⟩,⟨Z798,(R Z1813 u100 100),(R u126 Z3293 126),(R Z4166 u124 124)⟩⟩,⟨⟨Z164,(R Z1128 u94 94),(R (R Z2167 u74 74) u122 122),Z3811⟩,⟨Z456,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2420,Z3965⟩,⟨(R u110 Z687 110),(R u93 Z1591 93),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4068⟩,⟨Z864,(R u101 Z1890 101),Z3352,Z864⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z928,(R u110 (R u101 Z1939 101) 110),Z3445⟩,⟨(R u71 Z320 71),Z1187,Z2250,Z3903⟩,⟨Z525,Z1423,(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3990 u84 84)⟩,⟨(R u71 Z751 71),(R Z1653 u94 94),(R u57 Z3012 57),Z4101⟩⟩,⟨⟨(R u1 Z44 1),Z1030,Z2026,Z3602⟩,⟨(R u7 Z343 7),(R (R Z1231 u84 84) u120 120),(R u126 (R u110 Z2358 110) 126),Z3923⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1512,(R (R Z2748 u113 113) u125 125),(R Z4014 u124 124)⟩,⟨Z777,Z1725,Z3229,(R Z4127 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1098 u150 150),(R u121 Z2106 121),Z3665⟩,⟨(R u65 Z431 65),(R u121 (R u93 Z1280 93) 121),Z2383,(R Z3948 u100 100)⟩,⟨(R u93 Z641 93),(R Z1577 u29 29),Z2821,Z4037⟩,⟨Z803,Z1831,(R (R Z3315 u120 120) u124 124),Z803⟩⟩,⟨⟨Z267,(R u7 Z1139 7),(R (R Z2194 u44 44) u171 171),Z3824⟩,⟨Z460,Z1353,Z2435,Z3969⟩,⟨(R u7 Z713 7),Z1604,(R u57 Z2921 57),Z4072⟩,⟨Z875,(R u101 Z1896 101),Z3373,Z875⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u115 Z958 115),(R u37 (R u7 Z1962 7) 37),Z3471⟩,⟨(R u71 Z328 71),(R u56 Z1195 56),(R (R Z2270 u100 100) u124 124),Z3909⟩,⟨Z538,(R (R Z1444 u84 84) u124 124),(R u115 Z2639 115),(R Z3998 u84 84)⟩,⟨Z762,Z1657,(R u121 Z3037 121),(R Z4105 u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R u93 Z1051 93),Z2033,Z3610⟩,⟨(R u71 Z366 71),(R u57 Z1244 57),(R u126 (R u110 Z2365 110) 126),(R Z3933 u124 124)⟩,⟨(R Z593 u74 74),(R (R Z1524 u29 29) u62 62),(R (R Z2778 u50 50) u62 62),Z4020⟩,⟨Z782,(R Z1737 u50 50),(R (R Z3235 u64 64) u191 191),Z4133⟩⟩,⟨⟨Z156,Z1105,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3690⟩,⟨Z446,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2392,Z3952⟩,⟨Z663,(R u93 Z1582 93),Z2847,Z4041⟩,⟨(R u1 Z821 1),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3321,(R u1 Z821 1)⟩⟩,⟨⟨Z285,(R u7 Z1149 7),Z2200,Z3866⟩,⟨Z496,(R (R Z1364 u28 28) u155 155),(R (R (R Z2459 u46 46) u64 64) u176 176),Z3973⟩,⟨(R u7 Z722 7),Z1614,(R u57 Z2926 57),(R Z4080 u100 100)⟩,⟨Z895,(R u101 (R Z1904 u69 69) 101),Z3385,Z895⟩⟩⟩,⟨⟨⟨Z35,Z973,(R u101 (R u71 Z1988 71) 101),Z3501⟩,⟨(R u71 (R Z333 u69 69) 71),Z1199,(R u37 Z2290 37),Z3914⟩,⟨Z546,(R u93 Z1487 93),(R u37 Z2708 37),Z4003⟩,⟨Z769,(R u37 (R u1 Z1672 1) 37),(R u121 Z3041 121),(R Z4113 u100 100)⟩⟩,⟨⟨(R Z87 u74 74),(R u93 Z1064 93),(R u57 Z2070 57),Z3641⟩,⟨(R u1 Z389 1),(R u121 Z1265 121),(R u110 Z2370 110),Z3939⟩,⟨Z597,Z1558,(R u126 (R u114 Z2796 114) 126),Z4024⟩,⟨Z791,(R Z1760 u100 100),(R Z3259 u125 125),(R Z4144 u124 124)⟩⟩,⟨⟨Z160,Z1121,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3756⟩,⟨Z452,Z1316,Z2406,(R Z3960 u84 84)⟩,⟨(R (R Z676 u46 46) u142 142),Z1586,(R u56 Z2869 56),Z4049⟩,⟨(R u65 Z840 65),(R u37 Z1883 37),Z3325,(R u65 Z840 65)⟩⟩,⟨⟨Z291,(R u71 Z1169 71),Z2209,Z3895⟩,⟨Z512,Z1373,(R u110 Z2473 110),(R Z3981 u84 84)⟩,⟨(R u71 Z733 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2938 121),Z4085⟩,⟨(R u114 Z908 114),(R u37 Z1909 37),Z3412,(R u114 Z908 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z918,(R u110 (R u101 Z1933 101) 110),Z3425⟩,⟨(R u7 Z305 7),Z1183,Z2220,(R Z3900 u84 84)⟩,⟨Z520,Z1392,(R u57 Z2506 57),(R (R Z3987 u84 84) u100 100)⟩,⟨(R u71 Z746 71),Z1650,(R u57 Z3002 57),Z4090⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R Z995 u28 28) u52 52) u148 148),Z2022,Z3545⟩,⟨(R u7 Z340 7),Z1210,(R u110 (R u101 Z2311 101) 110),Z3920⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u101 Z2729 101),Z4008⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),(R u126 (R (R (R Z3206 u94 94) u122 122) u125 125) 126),Z4118⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1091,(R u121 Z2096 121),Z3651⟩,⟨(R u65 Z427 65),(R u121 Z1276 121),(R u126 (R u110 Z2375 110) 126),Z3945⟩,⟨(R u93 Z631 93),Z1571,(R u56 Z2808 56),Z4033⟩,⟨Z800,Z1819,(R u126 Z3294 126),Z800⟩⟩,⟨⟨Z178,Z1129,Z2170,Z3818⟩,⟨Z457,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2427,Z3966⟩,⟨(R (R Z699 u74 74) u94 94),(R u93 Z1592 93),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4069⟩,⟨Z865,(R u101 Z1891 101),Z3353,Z865⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z940 u51 51),(R u110 (R u101 Z1940 101) 110),Z3446⟩,⟨(R u71 Z321 71),(R u56 Z1189 56),Z2253,Z3904⟩,⟨Z526,Z1426,(R u116 (R u115 Z2626 115) 116),(R Z3991 u84 84)⟩,⟨Z758,(R Z1654 u94 94),(R u57 Z3015 57),Z4102⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1044 u5 5) u29 29),(R u56 Z2028 56),Z3603⟩,⟨(R u7 Z344 7),(R (R Z1234 u84 84) u120 120),(R u110 Z2359 110),Z3924⟩,⟨Z579,Z1514,Z2753,Z4016⟩,⟨Z778,Z1727,(R (R Z3232 u64 64) u191 191),Z4130⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1099 u150 150),(R u121 Z2109 121),Z3666⟩,⟨(R Z436 u74 74),Z1288,Z2385,Z3949⟩,⟨(R u93 Z644 93),(R Z1579 u29 29),(R Z2832 u51 51),(R Z4038 u100 100)⟩,⟨Z808,(R (R (R Z1839 u44 44) u52 52) u164 164),Z3317,Z808⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1143 7),(R (R Z2195 u44 44) u171 171),Z3825⟩,⟨Z461,Z1358,Z2444,Z3970⟩,⟨(R u7 Z714 7),Z1606,(R u57 Z2922 57),(R Z4076 u124 124)⟩,⟨Z876,(R u101 Z1898 101),Z3375,Z876⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u115 Z961 115),(R u37 (R u7 Z1971 7) 37),Z3472⟩,⟨(R u71 Z330 71),Z1196,(R (R Z2274 u100 100) u124 124),Z3910⟩,⟨Z540,(R (R Z1445 u84 84) u124 124),(R u115 (R Z2646 u113 113) 115),Z3999⟩,⟨Z764,(R Z1658 u94 94),(R u121 Z3038 121),(R Z4106 u100 100)⟩⟩,⟨⟨(R u65 Z65 65),(R u93 Z1054 93),(R (R Z2058 u100 100) u120 120),Z3613⟩,⟨(R u71 Z368 71),(R u57 Z1245 57),(R u126 (R u110 Z2367 110) 126),(R Z3934 u124 124)⟩,⟨(R Z594 u74 74),(R (R Z1525 u29 29) u62 62),(R u126 (R u114 Z2784 114) 126),Z4021⟩,⟨Z785,(R u114 Z1755 114),(R (R Z3236 u64 64) u191 191),(R Z4137 u124 124)⟩⟩,⟨⟨Z157,Z1106,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3750⟩,⟨Z447,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2394,Z3953⟩,⟨Z664,(R u93 Z1583 93),(R u115 Z2850 115),Z4042⟩,⟨(R u1 Z823 1),(R u37 Z1874 37),Z3322,(R u1 Z823 1)⟩⟩,⟨⟨Z287,(R u71 Z1163 71),Z2203,Z3868⟩,⟨Z499,(R (R Z1365 u28 28) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3977 u124 124)⟩,⟨(R u7 Z723 7),Z1620,(R u57 Z2928 57),Z4082⟩,⟨(R u114 Z897 114),Z1905,Z3386,(R u114 Z897 114)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z982,(R u101 (R u71 Z1997 71) 101),Z3503⟩,⟨Z334,(R u56 Z1200 56),(R u37 Z2291 37),(R Z3915 u100 100)⟩,⟨Z547,(R u93 Z1490 93),(R u37 Z2710 37),Z4004⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),(R u57 Z3116 57),Z4114⟩⟩,⟨⟨Z88,(R u93 Z1067 93),(R u57 Z2074 57),Z3644⟩,⟨(R u1 Z396 1),(R u121 (R u93 Z1268 93) 121),(R u126 (R u110 Z2371 110) 126),(R Z3940 u84 84)⟩,⟨(R Z598 u74 74),Z1559,(R u126 (R u114 Z2797 114) 126),Z4025⟩,⟨Z795,Z1765,(R Z3260 u125 125),Z4146⟩⟩,⟨⟨Z161,(R Z1124 u94 94),(R u110 Z2144 110),Z3757⟩,⟨Z453,(R (R Z1336 u94 94) u122 122),Z2408,Z3961⟩,⟨(R (R Z677 u46 46) u142 142),Z1588,(R u56 Z2875 56),Z4065⟩,⟨(R u65 Z843 65),(R u37 Z1885 37),Z3327,(R u65 Z843 65)⟩⟩,⟨⟨Z293,(R u71 Z1171 71),Z2211,Z3896⟩,⟨Z514,Z1388,(R u110 Z2474 110),(R Z3982 u84 84)⟩,⟨(R u71 Z739 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2944 121),Z4086⟩,⟨(R u114 Z909 114),(R u37 Z1911 37),Z3415,(R u114 Z909 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
