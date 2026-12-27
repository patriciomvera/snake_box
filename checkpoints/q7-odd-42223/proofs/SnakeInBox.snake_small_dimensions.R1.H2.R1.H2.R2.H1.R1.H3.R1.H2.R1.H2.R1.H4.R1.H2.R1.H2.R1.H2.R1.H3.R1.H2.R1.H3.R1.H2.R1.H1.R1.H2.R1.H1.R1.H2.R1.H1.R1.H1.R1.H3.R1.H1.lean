import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 57727112241189) (lf 1761367) (lf 17248821441)) (node (lf 647199) (lf 1482931) (lf 53332622934048) (lf 3178833)) (node (lf 17593863946260) (lf 2089119) (lf 15638241481) (lf 10201194520)) (node (lf 106113677861009) (lf 745551) (lf 811091) (lf 126456051843126))) (node (node (lf 2483101701) (lf 1433771) (lf 123709622395033) (lf 3244303)) (node (lf 3288604689) (lf 101167217918116) (lf 15369789603) (lf 3285391)) (node (lf 155037179559963) (lf 1630403) (lf 1941739) (lf 1278031)) (node (lf 55528894275619) (lf 6241755205) (lf 1040503) (lf 13423370312))) (node (node (lf 1122439) (lf 7449468967) (lf 1567305453124927564) (lf 3211553)) (node (lf 10403111059) (lf 9076626847213796245654) (lf 1062975421309026468) (lf 12885426183)) (node (lf 6375596059) (lf 1026932878649893058) (lf 69826438324271) (lf 13892911144)) (node (lf 99517145063557) (lf 1695943) (lf 2056315) (lf 17046683715))) (node (node (lf 110511187370117) (lf 12953460905) (lf 69825364451415) (lf 3277117)) (node (lf 47832447000599) (lf 137450900242586) (lf 7047274597) (lf 15301640199)) (node (lf 53328528744465) (lf 44535120437257) (lf 17248936113) (lf 117659824472116)) (node (lf 56628540137507) (lf 6107603027) (lf 2089087) (lf 15034081376)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 216195324652584968) (lf 531472590289027094) (lf 3227907)) (node (lf 1302673) (lf 12282388643) (lf 9445746397716005126304) (lf 3244381)) (node (lf 119307817394327) (lf 4362567728) (lf 1049465172316979368) (lf 123155503644696)) (node (lf 8265006124671624773776) (lf 1679555) (lf 2056439) (lf 13087801408))) (node (node (lf 4630814725) (lf 15771984035) (lf 123159866572952) (lf 3178773)) (node (lf 10805715085) (lf 12349513892) (lf 8634112179769926238370) (lf 3187075)) (node (lf 14698111123) (lf 46734412161093) (lf 16980484325) (lf 15033663584)) (node (lf 55528894275589) (lf 14832771277) (lf 8523800679) (lf 688195))) (node (node (lf 1122313) (lf 1433771) (lf 139103322218701) (lf 3260709)) (node (lf 46730922074131) (lf 106115288719529) (lf 4353927054535982596166) (lf 1597575)) (node (lf 10805829783) (lf 56630687899719) (lf 17114718443) (lf 125355600674856)) (node (lf 15369412773) (lf 53331750395977) (lf 16980599019) (lf 13422461000))) (node (node (lf 110512261177481) (lf 1450129) (lf 140202833862875) (lf 3178821)) (node (lf 84023517438318590189256710) (lf 1581231) (lf 7047274537) (lf 2064391)) (node (lf 10625756950164884619280) (lf 468418346611146760) (lf 1153052362330144944) (lf 16912908340)) (node (lf 100616656707747) (lf 14698602707) (lf 69827176611934) (lf 2064463)))) (node (node (node (node (lf 1204359) (lf 16913301604) (lf 1204359) (lf 1204359)) (lf 468400752277356552) (lf 9076798002144061571270) (lf 3293443)) (node (lf 1433735) (lf 1482805) (lf 6913040483) (lf 3244383)) (node (lf 119309428072601) (lf 17248559289) (lf 4501501009324950700074) (lf 139648178307096)) (node (lf 6644080675) (lf 1925327) (lf 2056419) (lf 12885590080))) (node (node (lf 13221601413) (lf 129754184630436) (lf 14832853203) (lf 3326229)) (node (lf 14027071633) (lf 64874877435942) (lf 486445941139456068) (lf 1277959)) (node (lf 120957017759898) (lf 55530236715013) (lf 2072813) (lf 17046929534)) (node (lf 99517145063587) (lf 15906611405) (lf 7986798647) (lf 15033172035))) (node (node (lf 40134926016521) (lf 1450033) (lf 1135030266232520908) (lf 3309863)) (node (lf 46732801155093) (lf 101716973658265) (lf 4353927053985891008550) (lf 1105999)) (node (lf 14966579355) (lf 127008023060679) (lf 17114718383) (lf 100067638165556)) (node (lf 1368103) (lf 14027432137) (lf 2089211) (lf 126457259802696))) (node (node (lf 9731940485) (lf 12953460881) (lf 8265145767599913156766) (lf 3260743)) (node (lf 100615985504407) (lf 12953510047) (lf 57731139051561) (lf 10470227992)) (node (lf 106113677910169) (lf 128107668971721) (lf 1153051262549885104) (lf 13087719478)) (node (lf 127005875314855) (lf 51132995625029) (lf 17249067261) (lf 14362001492)))) (node (node (node (node (lf 1597603) (lf 17047715966) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 9076798002144061472918) (lf 3211529)) (node (lf 1187857) (lf 32988906012708) (lf 6913024035) (lf 3244397)) (node (lf 972878685320454294) (lf 581699) (lf 1941613) (lf 12886179904)) (node (lf 8338730055520019054755) (lf 1053962173398220994) (lf 1859763) (lf 126456722931776))) (node (node (lf 73735) (lf 129754184581260) (lf 9224371956933029675162) (lf 3326231)) (node (lf 1543675923) (lf 12416639127) (lf 486445941139210276) (lf 12080021511)) (node (lf 2214846491) (lf 125907840344261) (lf 15906676941) (lf 11274838056)) (node (lf 125906229436579) (lf 647239) (lf 17114783927) (lf 15435874371))) (node (node (lf 79791760605864921497911300) (lf 1369129474381430800) (lf 69825498701915) (lf 3326257)) (node (lf 1237015) (lf 833265998702641304) (lf 9076843046387410583718) (lf 14362001415)) (node (lf 35736342749209) (lf 1646665) (lf 17248936173) (lf 109963242962996)) (node (lf 30239724216359) (lf 14027399313) (lf 140754468946156) (lf 1695828))) (node (node (lf 253969) (lf 3557187603) (lf 53332690051105) (lf 3195211)) (node (lf 6715326495144419672198) (lf 1499311) (lf 128108608659625) (lf 105563317338136)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 974899) (lf 12214501430)) (node (lf 8486285992611741450374) (lf 50583239802948) (lf 17249067201) (lf 2064468))))) (node (node (node (node (node (lf 286725) (lf 16913186902) (lf 286725) (lf 286725)) (lf 26940786663433) (lf 52232641372183) (lf 3162371)) (node (lf 647215) (lf 12148170915) (lf 53332622835744) (lf 3211601)) (node (lf 13745371906056) (lf 1144019870683611294) (lf 15638241449) (lf 13892780056)) (node (lf 123705863905425) (lf 876623) (lf 811059) (lf 16912924726))) (node (node (lf 4630585349) (lf 1400995) (lf 123159866687688) (lf 3260687)) (node (lf 5436088337) (lf 12349513906) (lf 15772475619) (lf 3309935)) (node (lf 10671595675) (lf 1728707) (lf 139104127639781) (lf 1695900)) (node (lf 29139809902597) (lf 7315497029) (lf 974951) (lf 1695811))) (node (node (lf 1237127) (lf 11879702695) (lf 139103322218715) (lf 3244321)) (node (lf 14161207443) (lf 106115288719541) (lf 1062977070777794724) (lf 12886007872)) (node (lf 6375596055) (lf 918844288368394372) (lf 69826438291503) (lf 11274977320)) (node (lf 125906229469349) (lf 1827023) (lf 8523833451) (lf 17047249022))) (node (node (lf 110512261111941) (lf 11879653521) (lf 69825364418591) (lf 3309885)) (node (lf 47832446984211) (lf 21206925373) (lf 57731273498697) (lf 15301927012)) (node (lf 53330676293657) (lf 468418346611163204) (lf 17248919785) (lf 123157382692916)) (node (lf 56628540203047) (lf 5704933395) (lf 69827243663455) (lf 15301640271)))) (node (node (node (node (lf 1204357) (lf 16913268832) (lf 1204357) (lf 1204357)) (lf 468400752277372964) (lf 531476438915268630) (lf 3252619)) (node (lf 1433745) (lf 12282388627) (lf 9445746397715736690848) (lf 3277149)) (node (lf 101715094462601) (lf 4362567712) (lf 1925227) (lf 125354526933016)) (node (lf 8265006124671624741008) (lf 1794253) (lf 2023651) (lf 109964048269376))) (node (node (lf 11074084997) (lf 11879669901) (lf 1794139) (lf 3195157)) (node (lf 14026940557) (lf 1499191) (lf 1876069) (lf 3219847)) (node (lf 981871590655615122) (lf 55530505183301) (lf 15906676941) (lf 15302099044)) (node (lf 10773132748219717271556) (lf 14832738501) (lf 8523800663) (lf 1597524))) (node (node (lf 22541666164741) (lf 1433767) (lf 123709890863261) (lf 3309861)) (node (lf 46732801122323) (lf 101717107875993) (lf 4353927054535982596134) (lf 13422362631)) (node (lf 1319071) (lf 98530627489893313900199942) (lf 16040943791) (lf 126455112319016)) (node (lf 15369281669) (lf 53331750395921) (lf 16980599003) (lf 117661166649416))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 140202833862871) (lf 3195205)) (node (lf 84023517546408279781031942) (lf 1581215) (lf 57731273269289) (lf 2064519)) (node (lf 88521357631641) (lf 119310502125765) (lf 1071986469257216176) (lf 139650057355316)) (node (lf 127004935774371) (lf 14430134419) (lf 69827176546398) (lf 2064591)))) (node (node (node (node (lf 1335431) (lf 139653278580836) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 8191327264458147414166) (lf 3326211)) (node (lf 1695903) (lf 33538661834789) (lf 7181475939) (lf 3277151)) (node (lf 119309428007049) (lf 1153027619828400288) (lf 16040960235) (lf 11275567144)) (node (lf 11208532131) (lf 1794243) (lf 2056403) (lf 117660629778496))) (node (node (lf 13221798021) (lf 1062946280492531852) (lf 14832853147) (lf 3211543)) (node (lf 14027202705) (lf 64874877435926) (lf 486445941139456036) (lf 1278087)) (node (lf 990879889489084556) (lf 55531042086981) (lf 1941709) (lf 98967321215016)) (node (lf 125905424130211) (lf 14832738445) (lf 7986667575) (lf 15033983072))) (node (node (lf 40134926082057) (lf 35737416622121) (lf 1008927827197264028) (lf 3326247)) (node (lf 46732801122309) (lf 106115288604825) (lf 9076870068535266394310) (lf 1695879)) (node (lf 1302679) (lf 7896134315035445444742) (lf 140203773485287) (lf 105565196386356)) (node (lf 25841275035683) (lf 123709085556881) (lf 2056427) (lf 16913072200))) (node (node (lf 10537279629) (lf 1466419) (lf 9371954918371161129118) (lf 3293511)) (node (lf 118208171548823) (lf 17114341559) (lf 7047028777) (lf 92369177608216)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 1007735) (lf 109963377180726)) (node (lf 127005875298467) (lf 51132995624981) (lf 141304359002337) (lf 15033172052)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034123400) (lf 9076798001593970114710) (lf 3227913)) (node (lf 2214731785) (lf 32988906012692) (lf 7181459491) (lf 3211631)) (node (lf 972878684850667656) (lf 680003) (lf 200118431989836) (lf 1278019)) (node (lf 1351717) (lf 5436448837) (lf 1728691) (lf 16913006656))) (node (node (lf 188423) (lf 1433647) (lf 1810525) (lf 3277083)) (node (lf 1812127763) (lf 16577405111) (lf 1062977070778040516) (lf 12080701492)) (node (lf 2214846487) (lf 112713432342661) (lf 16980484301) (lf 13087604776)) (node (lf 12148088997) (lf 778319) (lf 16577781975) (lf 15436636262))) (node (node (lf 84122371432581) (lf 11879702697) (lf 69825498701911) (lf 3178813)) (node (lf 30238247673875) (lf 864792845495894168) (lf 9076870068535266164902) (lf 14362402902)) (node (lf 53328528793625) (lf 44535120453701) (lf 16040960209) (lf 12080242740)) (node (lf 56628003282983) (lf 15101206673) (lf 140754468946140) (lf 14362001487))) (node (node (lf 385041) (lf 3691405347) (lf 53332689952801) (lf 3244363)) (node (lf 1253401) (lf 1499295) (lf 15638257865) (lf 10201096216)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1007715) (lf 117659958689846)) (node (lf 8486322024707295297670) (lf 50583239802900) (lf 17249050849) (lf 17046683732))))) (node (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (lf 57727649128487) (lf 531476438915366982) (lf 3187075)) (node (lf 9961593105864873607174) (lf 12148170899) (lf 53332488618016) (lf 3342673)) (node (lf 17593863946248) (lf 1581121) (lf 128108474212521) (lf 10201235480)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 679987) (lf 139650191573046))) (node (node (lf 2483200005) (lf 1925291) (lf 123159866687640) (lf 3293455)) (node (lf 5436219409) (lf 101167217918116) (lf 15504007331) (lf 3342703)) (node (lf 10537361555) (lf 1859779) (lf 15906726117) (lf 1278036)) (node (lf 55528894308389) (lf 7315628109) (lf 974935) (lf 1597519))) (node (node (lf 1368199) (lf 1450159) (lf 123709890977949) (lf 3277089)) (node (lf 945853788618670227) (lf 101717107974313) (lf 1892455) (lf 1597447)) (node (lf 423355959239458838) (lf 1026932878448541828) (lf 13503516619794991923246) (lf 117659019165736)) (node (lf 125905424130181) (lf 1958095) (lf 8523833435) (lf 13422420040))) (node (node (lf 92919001391241) (lf 1450153) (lf 105784551419033653416149022) (lf 3326269)) (node (lf 47832447049751) (lf 21206900788) (lf 57731273498665) (lf 15435874311)) (node (lf 53330676293649) (lf 468414498119122952) (lf 17248886961) (lf 125356405981236)) (node (lf 88859811084653856798556166) (lf 6107619411) (lf 572024230805094494) (lf 15302516836)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (lf 468396903785332744) (lf 119311441748167) (lf 3260675)) (node (lf 1695889) (lf 1466531) (lf 9445746396616225063072) (lf 3162463)) (node (lf 119307280507017) (lf 4362469408) (lf 7449976939) (lf 126454038577176)) (node (lf 2617548835) (lf 1925325) (lf 2023635) (lf 12885549120))) (node (node (lf 13221568645) (lf 15906152589) (lf 6376104027) (lf 3227925)) (node (lf 10805715081) (lf 30239992635415) (lf 55531981545509) (lf 10200743943)) (node (lf 121506572230797) (lf 55531042054213) (lf 1941733) (lf 15436316774)) (node (lf 10773348921001831055364) (lf 15906480325) (lf 8523800631) (lf 14362001475))) (node (node (lf 40134925950981) (lf 16040452263) (lf 139103322218653) (lf 3326245)) (node (lf 29138736029701) (lf 106115288703145) (lf 4353900032388126785574) (lf 13422878792)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 17114718439) (lf 16912810024)) (node (lf 125906229436549) (lf 53331750363153) (lf 2072827) (lf 123158724870216))) (node (node (lf 7379454313395251101828) (lf 12953460905) (lf 140202833862815) (lf 3211591)) (node (lf 100615582834835) (lf 2089153) (lf 7047258185) (lf 17046683655)) (node (lf 106113677910173) (lf 110514274869385) (lf 1153052362329948336) (lf 105565330604086)) (node (lf 100617059377319) (lf 14698569875) (lf 69826908110942) (lf 17046683727)))) (node (node (node (node (lf 1335443) (lf 16913317990) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 9076798002144061571222) (lf 3350935)) (node (lf 1695919) (lf 33538661834773) (lf 6778806307) (lf 3318163)) (node (lf 828750302635278472) (lf 1597507) (lf 16040943787) (lf 12080873524)) (node (lf 11476967587) (lf 1925315) (lf 2056371) (lf 123158187999296))) (node (node (lf 882795696314450053) (lf 129754184630412) (lf 14967070931) (lf 3227927)) (node (lf 7674638256168252833928) (lf 531454995955236886) (lf 468429893160960036) (lf 11274616839)) (node (lf 120956816408716) (lf 55531042021381) (lf 139104127590605) (lf 100066832859176)) (node (lf 12148056227) (lf 1695823) (lf 17114783975) (lf 15301640259))) (node (node (lf 79790579942186610048679940) (lf 35737416572945) (lf 1826911) (lf 3178801)) (node (lf 10182836929063844724740) (lf 864792845495992488) (lf 9076870068535266394278) (lf 688135)) (node (lf 1826975) (lf 8486430125394151096454) (lf 140203773452463) (lf 12080144436)) (node (lf 30239321546787) (lf 14027432081) (lf 2056411) (lf 139651399532616))) (node (node (lf 10537246853) (lf 3691421747) (lf 1843297) (lf 3342663)) (node (lf 118209782161559) (lf 17114341551) (lf 15638257893) (lf 98966247473176)) (node (lf 123708011454623) (lf 7969930299079227113608) (lf 974947) (lf 12214460470)) (node (lf 127005875364007) (lf 46734814781461) (lf 141304359002305) (lf 15301640276)))) (node (node (node (lf 1089541) (lf 8560118009301034107016) (lf 123709622509769) (lf 3162383)) (node (lf 3288473609) (lf 29140413874196) (lf 15504023779) (lf 3244399)) (node (lf 7969822190145161576584) (lf 811075) (lf 15906726117) (lf 1597596)) (node (lf 29139809902627) (lf 6241787981) (lf 1126035161941164210) (lf 139650862661696))) (node (node (lf 319495) (lf 3288719399) (lf 53332555817045) (lf 3326235)) (node (lf 3422740499) (lf 12282290327) (lf 1062977070778040484) (lf 12214255623)) (node (lf 6375612447) (lf 125907571875973) (lf 1957999) (lf 109962437656616)) (node (lf 11342749829) (lf 909391) (lf 16577781943) (lf 2064451))) (node (node (lf 92918464454789) (lf 1450159) (lf 53332690001951) (lf 3195197)) (node (lf 30238650343447) (lf 1400987) (lf 9076870067985174806694) (lf 15033171975)) (node (lf 53330676293663) (lf 40136939708425) (lf 16040960177) (lf 13893009460)) (node (lf 56628540153895) (lf 1728595) (lf 139105000063196) (lf 14362992726))) (node (node (lf 647185) (lf 3691405331) (lf 53332555735073) (lf 3260747)) (node (lf 18143619768341) (lf 2089143) (lf 15638257833) (lf 13087473688)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 1007699) (lf 123157516910646)) (node (lf 1384489) (lf 46734747664404) (lf 17249050817) (lf 123159664394326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 531476438915366934) (lf 3195139)) (node (lf 1187975) (lf 1499315) (lf 9445746397716005191840) (lf 3178845)) (node (lf 17593863929864) (lf 35738221944865) (lf 15638012073) (lf 117657945423896)) (node (lf 123708011454609) (lf 1695949) (lf 549504032302579762) (lf 12885450816))) (node (node (lf 4630683653) (lf 15772016811) (lf 119311374549144) (lf 3326223)) (node (lf 9731940489) (lf 12148162724) (lf 15772442787) (lf 3252619)) (node (lf 14698127515) (lf 1613893) (lf 16980484331) (lf 14362574934)) (node (lf 55528088969221) (lf 14027432133) (lf 974903) (lf 1695939))) (node (node (lf 1630343) (lf 11745452199) (lf 139103053766813) (lf 3178789)) (node (lf 29138736029715) (lf 101717107974297) (lf 61029808136231) (lf 1105987)) (node (lf 10805829787) (lf 1630279) (lf 16040943847) (lf 123156577386536)) (node (lf 12148056197) (lf 1712209) (lf 17114833147) (lf 13893173320))) (node (node (lf 110511187435657) (lf 1581233) (lf 123710025195735) (lf 3350935)) (node (lf 84022336846697872777953286) (lf 1581239) (lf 7047274569) (lf 15436144742)) (node (lf 10625612834976808763408) (lf 468418346611163144) (lf 1153052362330144976) (lf 126455917625396)) (node (lf 88859811120685952352403462) (lf 5839151123) (lf 69827176611950) (lf 15435874383)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 468400752277372936) (lf 119311441649815) (lf 3285391)) (node (lf 1302663) (lf 1466515) (lf 1859683) (lf 3211615)) (node (lf 119309428007063) (lf 35738154827808) (lf 7449960547) (lf 16912678936)) (node (lf 3422855203) (lf 1794255) (lf 2023603) (lf 13893107776))) (node (node (lf 11074117765) (lf 96768433094796) (lf 14967087323) (lf 3277077)) (node (lf 11879587985) (lf 30239925518358) (lf 59930162274341) (lf 10201653272)) (node (lf 87971467575436) (lf 46734143692805) (lf 16980484301) (lf 2064540)) (node (lf 11342749859) (lf 13758931085) (lf 7986798679) (lf 14362894422))) (node (node (lf 22541666230281) (lf 1958063) (lf 139103053652125) (lf 3227943)) (node (lf 46730922074117) (lf 106115288703129) (lf 4353927054535982366758) (lf 1695751)) (node (lf 1302683) (lf 98531217821735768159698950) (lf 16040911023) (lf 139649252048936)) (node (lf 8412526037914533249156) (lf 12396576851988690042896) (lf 17114816747) (lf 125357748158536))) (node (node (lf 86321394720901) (lf 11879653521) (lf 140202699612375) (lf 3227975)) (node (lf 118207768879251) (lf 12953510063) (lf 7047258153) (lf 17046757502)) (node (lf 123705863954589) (lf 128107668906181) (lf 1153052362061512880) (lf 12214362166)) (node (lf 127005338443943) (lf 981902380672499858) (lf 9445881521099734106334) (lf 17047347326)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 9076770979996205891734) (lf 3178761)) (node (lf 927837191354318982) (lf 33538661720085) (lf 7181492323) (lf 3178861)) (node (lf 972865490711134344) (lf 565315) (lf 9224444023324234498218) (lf 12215091254)) (node (lf 11476983971) (lf 1925339) (lf 1859795) (lf 125357211287616))) (node (node (lf 1105927) (lf 129753781928076) (lf 14967070875) (lf 3277079)) (node (lf 1204243) (lf 64874877337622) (lf 486444291670442020) (lf 11275395112)) (node (lf 120957017759884) (lf 97926681079912863791333380) (lf 16980484325) (lf 105564391079976)) (node (lf 15369281699) (lf 663631) (lf 17114783959) (lf 15302418532))) (node (node (lf 79791760533807327459983364) (lf 1369121227842846736) (lf 53332690034775) (lf 3309873)) (node (lf 10182981044251920580612) (lf 864792845495992472) (lf 8781695141208057757862) (lf 1106004)) (node (lf 1318945) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 13087703092)) (node (lf 56627600613411) (lf 15101206729) (lf 1153060609606910172) (lf 688207))) (node (node (lf 13758603405) (lf 3557187619) (lf 53332690051153) (lf 3162443)) (node (lf 118209782145171) (lf 17114341535) (lf 128108608659657) (lf 100065759117336)) (node (lf 88521223381137) (lf 8560226109437932765320) (lf 974931) (lf 13893025846)) (node (lf 6715398561535624495238) (lf 51132995510293) (lf 17249067233) (lf 15435874388)))) (node (node (node (lf 1409359877) (lf 1400875) (lf 119311441666201) (lf 3211535)) (node (lf 5435957257) (lf 32988905898004) (lf 15772459235) (lf 3260783)) (node (lf 972878685320454280) (lf 1614019) (lf 16980484331) (lf 13423050824)) (node (lf 55528088969251) (lf 7315529805) (lf 2023543) (lf 13422362691))) (node (node (lf 581639) (lf 7449485359) (lf 53332555767885) (lf 3178785)) (node (lf 3025491222364862709779) (lf 135801968320663) (lf 1044961022799544484) (lf 12214919222)) (node (lf 2080595991) (lf 125907840311429) (lf 69826438324327) (lf 11274936360)) (node (lf 15369314469) (lf 1712335) (lf 16577650871) (lf 2064579))) (node (node (lf 92919001325701) (lf 12953460911) (lf 69825498701855) (lf 3244349)) (node (lf 47830836387863) (lf 12013887643) (lf 1908841) (lf 15033491552)) (node (lf 35736342700049) (lf 44535120453641) (lf 17248936169) (lf 12080283700)) (node (lf 30239724199971) (lf 5839167571) (lf 140754468831452) (lf 15033172047))) (node (node (lf 385055) (lf 12282405043) (lf 53332622934096) (lf 3342667)) (node (lf 18143619751945) (lf 2089135) (lf 128108608430249) (lf 109961363914776)) (node (lf 123705863938193) (lf 647245) (lf 1007667) (lf 125356540198966)) (node (lf 26940786663461) (lf 50583239688212) (lf 141304224555201) (lf 125358687682646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206e20385850565 0xe6240ec0e508ba 0xac240fc447089e 0x20860ee84cb0b06) (w 0x86a1cac3950035 0x25a411c4fd03e2 0x8d2412c17f02de 0x1aa432a482785ba)) (q (w 0x20a604282570c3a 0xc4a415c301012d 0x1854309482d85a6 0x1a9c33d4613800e) (w 0x20be00383850c12 0x9d414d48318666 0x20d61f4841a9067 0x1826003860b0c11))) (q (q (w 0x21430386ab0c3d 0x1cc11c460b800e 0x20e60b1830a906f 0x208241dc1a50531) (w 0x72425e48218b62 0x66c14c483d8a5a 0x21060ee82b0907f 0x2d2421c19703f5)) (q (w 0x1854313484580e6 0x211e33a8627810a 0x185a424c2dd025d 0x21402c861d0d52) (w 0x21360e482a69097 0x25a427c4e90fa1 0x2ac2b848518306 0x2ae29682690472)))) (q (q (q (w 0x1202429c1dd0995 0x30407c485588b6 0x13e426a40c1829a 0x17342ce40f9893a) (w 0x215e14282a2829b 0x19e242cc5c70bb1 0x2141c2861f0d56 0xb440e1821890b7)) (q (w 0x1f6404b485d8a0a 0xf5c1bd485f8dae 0x1eae3d5801a90c3 0x218e16882d30ea5) (w 0x84a432c5950bb9 0x85a433c2d304c2 0x1762434c1bf0a0a 0xb34109486b8a6e))) (q (q (w 0xff2436c2610376 0xe9c1a2486f87be 0x1762438c37b06f2 0x6c415048738a62) (w 0x21d60a580968543 0xbac04b4245848a 0x21de13a829c85d7 0x21e618f832106f1)) (q (w 0x138425a487b8036 0x16ec20b487d8922 0x1a84338487f86a2 0x872440c6370ce3) (w 0x15c2441c1bb04ca 0x12f2442c2650a62 0x6d415348878a52 0x222e24e84ba9113))))) (q (q (q (q (w 0x25a446c1b30431 0x6fc10e488f8492 0x64c10e489184ca 0xbdc04b48938436) (w 0x1084246489585ea 0x225e226817b07ae 0x172444cc5cb0731 0x227612d80969137)) (q (w 0x223e170814b111d 0xbaa44fc45b0bd1 0x185433f42eb85d2 0x206230ac639070a) (w 0x45a450c5cd0ba2 0x88c17048a382f6 0x20ae17f882a914b 0x1e62453c5070435))) (q (q (w 0x19e41c248a989fe 0x128625084bc9157 0x1bc2456c1bb054d 0x106a457c5db089a) (w 0x17d442c48b186a2 0x22ce29684c290b3 0x92c10d48b5837e 0xbe417d8096916f)) (q (w 0x22ee1ee84149173 0x228a45ec5fb10e5 0x96c10948a38842 0x23062fd87f2917f) (w 0x230e2bc857f0bd1 0x17ae2f685730bd5 0x17b614d858507f9 0x11ca462c3df080d)))) (q (q (q (w 0x12c20a8c151086e 0xc3221bc50d0a1e 0x1362463c09d0136 0x23261a8887f0b2e) (w 0x226628f852f1131 0xd4a465c5df0bb6 0x181a466c35709fe 0x78430548cf8d56)) (q (w 0xacc15880e303c6 0x234e24884b291a3 0x235607a8351082d 0x181630286770709) (w 0x25a33bc3d9012d 0x12ea12fc27104be 0xfa420848d7893e 0x147c2b348d988ce))) (q (q (w 0x237629485d691b7 0x35c30186a90c51 0x71410c40d7800e 0x237e068829e8c53) (w 0x232c2ec83ab1135 0xec01e82b49137 0x21062d888409197 0x16ec1a884f709b1)) (q (w 0x5cc42848e1893a 0xeb4016834290a3 0x71410c84bd097e 0x2396112823691c7) (w 0x239e29e834709b9 0x40a474c33d097d 0x17ec40648eb80a6 0x23be03b823891db)))))) (q (q (q (q (q (w 0x183e1c2860f0cf9 0x226233ec5070ae1 0x177c2e387c30fde 0x1fbc2e48731103e) (w 0xa7240fc5c70f86 0x3441fe489981a2 0x23ce27c84bc91e3 0x41a47ac5a3102d)) (q (w 0xcb41ff48f780a6 0x23ee196886e91f3 0x23f625a858107f9 0x105a47fc1630201) (w 0x1244258490181ea 0x24161ef83f89207 0x1e1233dc67b0709 0x3dc16049078b4e))) (q (q (w 0x242e27a84bc9213 0x243619c85010975 0x23ba487c3df07f5 0x3bc06249118a76) (w 0x245603b82369227 0x21248bc4910991 0x16cc159461f8c3e 0x16141fd491981c2)) (q (w 0xcb4481491b853a 0x24760d288769207 0x247e06e80db0c15 0x20ba490c57d07f5) (w 0x41a24cc4970932 0x92c43a492381a2 0xf341b348758582 0x249e13a82b4924b)))) (q (q (q (w 0xa9a494c5190bb9 0x19fc1c2492b8502 0x24b616682a88cff 0x105c20c83e908e5) (w 0x10c41d98450925f 0x1672218c131025e 0x134a498c5b5094a 0x186a499c5b50a9a)) (q (w 0xc9c1fc461b8d4e 0x24de035821a926b 0x180e3548603000d 0x24e60398177026d) (w 0xf961f284570809 0x66249dc4fb09a9 0x88c117493d8446 0x71425e493f835e))) (q (q (w 0x36422a84149283 0x25162a685ee9287 0x18a24a3c0d90829 0x9ac189406380c6) (w 0x25261ef84088c53 0x15ba4a5c57d07f1 0x2d24a6c3c5077e 0x9d414c494f80ca)) (q (w 0x1adc27986cc92a3 0x213e427873c92a7 0x255618f832106e5 0x213c27984e70e95) (w 0x255e2d38780909f 0xbbe17882ef012d 0x23d2178c0d9080d 0x144c1cc48f58b42))))) (q (q (q (q (w 0x25662b785710762 0x12d2421c2211085 0x8da1fac58107ea 0x130a4adc075037a) (w 0x69414e495d864e 0x25862d382b292bf 0x9d441d496384ea 0x22560c388949077)) (q (w 0x259627d854d0add 0x25621a2c31f0689 0x14cc2b6495592aa 0x259e039812e92b3) (w 0x21124b4c2750561 0x169c3bd484587b2 0x9d4420496b8b4a 0x25be1d8845092db))) (q (q (w 0x241a4aec95d07fd 0x66c48d49078b42 0x100c266497181a2 0x188e35086228807) (w 0x25ce06c8049022d 0x10624bac0d90231 0x10624bbc5bb06a2 0x15a2209c4130b1a)) (q (w 0x209c09744198a7a 0x1874354863e92f3 0x25f6042816712f7 0x13524bfc53d09b9) (w 0xd6c202498189ea 0x25ec042498388fe 0x127427a84ba92f7 0x261e1fa83f8930b)))) (q (q (q (w 0x118e231846110b5 0x4024c4c0d11235 0xecc11a498b81a2 0x1aac34d43b38762) (w 0xe161c285450cf2 0x211233cc4550bd1 0x97404b484580ce 0x160c14e425d84d2)) (q (w 0x12ca4c7c4b3131b 0x34414d49918b06 0x91605782449327 0xd8a4cac32d0971) (w 0x13d42694997865a 0x181e30380069333 0x233e00388cf0c65 0x18dc311c6230109))) (q (q (w 0xf7c07084069337 0x16ec1a884d2933b 0x30602180c0933f 0xd520a8c3c302a1) (w 0xf142ab43558642 0xd4e19083528aaf 0x11c21abc32106ad 0xc9425444718786)) (q (w 0xd0618f83408953 0x11ca1f7c32307dd 0x1140fd44738786 0x7de02281f683f7) (w 0x1b20fcc04503f1 0xc7c1a1406d8082 0x3a601d80e88687 0xd2a075c03b01d5))))))) (q (q (q (q (q (q (w 0xfc1a6434b807e 0xd3e01f834e869b 0x15a02ac03900a9 0xe402c40578072) (w 0x11961dd846480b3 0xcda2a2c3bd0a89 0xedc1e74337862e 0x79601e81e4879f)) (q (w 0x79a073c03b01cd 0x1ac42e41e7807a 0x2246281889090bb 0x2332444c2831111) (w 0x138446948cd8642 0x239629388e491a7 0x212a464c5bb1191 0x21e4438484b8072))) (q (q (w 0x21e618f889a90e3 0xe1224cc31d0931 0x16cc40e4385877a 0x226e00788e2903b) (w 0x2552471c03b123d 0x16bc468491f929a 0x183630680068b5f 0x212003c611000d)) (q (w 0x187404246118c42 0x21631280848c3b 0x1872310c6a90d19 0x1aac315461d8d52) (w 0x18ae355865c8c4b 0x181a32ec6ab0cd5 0x1aac45546078d56 0x19be353866e8cd7)))) (q (q (q (w 0x18d2316c6a70c59 0x1a9c32746358d4e 0x192635086488c9f 0x1832346c6a10d3d) (w 0x1a54339460d8d42 0x1e34a80068ce7 0x18c2042c6950109 0x199c31c46318cce)) (q (w 0x18f6333863c8c73 0x194a326c6670c99 0x199c32c46538cce 0x199633386648cb3) (w 0x6a192c3250035 0xe2400d431f863e 0xc8e191801a8713 0x6a18ac3150035))) (q (q (w 0xe4c00d43218642 0x199e362801a8727 0x6a34ac7a50035 0x1e8400d469f8f4e) (w 0x1a9e39d801a8d43 0x6a354c7c30035 0x1c7400d46ab8f6e 0x1c763dd801a8d8b)) (q (w 0x6a39dc7af0035 0x1e2400d47578eae 0x1dc63b8801a8f13 0x6a37ec6fd0035) (w 0x1ecc00d47a18f7e 0x5e00b83988037 0xe62007c00f0731 0x1b241cc40198032))))) (q (q (q (q (w 0xd2e18c834a8733 0xd3a1a6c3190699 0xee41a5434f8632 0xd361dc834c8697) (w 0x1a7a1a7c3b9069d 0xf041aa469f8da6 0xd4e1e0835286ab 0x210a1abc3c106ad)) (q (w 0x1b1c18a46c9808a 0xc860238320862b 0x1a52333c0370ccd 0x1b4c1cc46958da2) (w 0x1e961e088cc8733 0x1a9a350c6cd0d41 0x1bbc35446a78d6e 0x1aae37186aa8d53))) (q (q (w 0x1c72359c6b30d89 0x1b6c39d46c58dce 0x1b5e36b87aa8e3b 0x1e2239dc6bb0ead) (w 0x1afc3b847578d86 0x1abe35786fc8ee3 0x6a37ec6eb0f41 0x16cc4ce401b8dbe)) (q (w 0x1e8600b87568f13 0x14b400c800f039d 0x1e9e11a822f0a42 0x884111869f012d) (w 0x148400c86aa8f57 0x5c36b47af8a5a 0x88c112800f0f67 0x162c26d47b78fb2)))) (q (q (q (w 0x9d415944d789ae 0x1c4c0d2872a8f77 0x1f0e14682e08f7f 0x2d2421c4930b0d) (w 0x7cc35448ab80ba 0x1822466c5a111ea 0x2d2468c27704f2 0xe4a4a6c06707b2)) (q (w 0x10e24aac28f051a 0x4a62ea812908ce 0x84a4cec5d50871 0xbe404b806504c6) (w 0x6642c582c101e2 0xa1c11181af03d2 0xc5434a860a8b17 0x268e039822e9343))) (q (q (w 0x269640384ef0e8d 0x154e2da855309a5 0x12fc25e83ad0685 0x26a628c84b2934f) (w 0x211e1dc8847069d 0x26ae0ec81d511c5 0x22ea3d9c0190f65 0x5c35948bb88aa)) (q (w 0x5c35749ad8032 0x165c20849af8032 0x172c29d800e9363 0x26ce2ed85df0b92) (w 0x15124dac5270a2d 0x1e824dbc0850d46 0x149c3c789b30032 0x176c2e585df0a76)))))) (q (q (q (q (q (w 0x5c00787568f43 0x3c39d49b38032 0x172c4dcc019002e 0x177c2ed851f0a5e) (w 0xf8c1fd49bb8eba 0x26fe00b86aa937b 0x2fe1f180db017d 0x41a4e0c04b0419)) (q (w 0x216a4e1c04f02c2 0x177a4e2c45908be 0xcb447e49c78a62 0x13324e5c4f11393) (w 0xdac26c49cd8922 0x77427289cc939f 0x19bc1a645b18b62 0x16ac44f49cd8c22))) (q (q (w 0x10f421f867e913f 0x12d24e9c61313a3 0x34c41749d5865a 0x5c3b849d78196) (w 0x27663bb8019001e 0x1a024dcc75d1371 0x3aa4edc3cf0c0a 0x14f426949dd88be)) (q (w 0xe408149df868e 0x3c4d641038076 0x26ce3c789b2935b 0x1a123d9c00f0f65) (w 0x13dc25d46858c72 0x10f41fd49e18672 0x1a141e749e387c2 0x6400b86a68d0b)))) (q (q (q (w 0x7444bf49e5801e 0x27963a089e492ff 0x17924f3c36f0979 0x17a24f4c3bd0776) (w 0x233c07549eb827a 0x27b61ef83e3119f 0xfea4f7c45b01d5 0x4024f8c3e1085a)) (q (w 0xc324f9c1590286 0x11924fac25502be 0x1772347c6070d1e 0x27e640989f78a6e) (w 0x27ee2fe85f10f39 0xff24fec5fb0fbd 0x161a4ffc31b062e 0xe842204a0187c2))) (q (q (w 0x11941ef886f07f6 0x187431186870d26 0x1a2c220468793e2 0xe841fe468b8c1e) (w 0xeec241469387f6 0x1c3314a03876e 0xc8c192859c8cc7 0x281e0258106940b)) (q (w 0x28261ce839b07fd 0xb6a476c5f111d9 0x282e15382a904fe 0xb0e13f82c30545) (w 0x283601d80390209 0x179a507c43d0901 0x841074a11847e 0x1a4c3454a138416))))) (q (q (q (q (w 0x28564f883fb0d17 0x1c0c2e485cb135d 0x13c0af8106935f 0x28660cf84b2942f) (w 0x286e2e485cb1371 0x231250ec5290e55 0x3c4df4a1f8b4a 0x26fe3f2852f0032)) (q (w 0x26fa510c52f1365 0x172c4d949bf8a52 0x14bc2ef4a238b92 0x1c0c00789ae944b) (w 0x176c29785cb0b92 0x1f643d949af8bbe 0x1bf2513c5cb0f67 0x1fac00c800f002e))) (q (q (w 0x28ae120820e9453 0x28b6108818d041d 0x842517c0750069 0xd0a518c04b034e) (w 0x57c3084a338a02 0xac44d582b2946b 0x22c62dd88b0946f 0x216a51cc3e90b39)) (q (w 0x1b863f187b50dc2 0x28ee24e84f70979 0x1af250cc4951431 0xc5c1fc4a3d9196) (w 0xeec23f4a3f8636 0x15042f34a41876e 0x290e34183ce8a83 0x23f212cc65704b1)))) (q (q (q (w 0xc2232bc335034e 0xd1c20d4a4584a6 0x25162358944948f 0x292633d84950c11) (w 0xe12525c4930961 0x8fc1054a4d847e 0xf8c2c34a4f8482 0x4ec0a1848094a3)) (q (w 0x29561f183fc94a7 0x123252bc49d1079 0x1f5440283d7083a 0x29662d085a5101a) (w 0x296e07b83eb10fd 0xfe252ec1c90551 0x7da52fc4b10b02 0x99c189424d849a))) (q (q (w 0x16ac22d85e494c3 0x29962d685e894c7 0x256613483d512b1 0x299e13d827d0c0d) (w 0x29a6144828b063d 0xdf2535c57f0bcd 0x69425a437d87ae 0x29be337867a94db)) (q (w 0x26345364a718696 0x9bc44e498d834a 0x22760d4829c84df 0x221a536c15d0615) (w 0x127426c4a738a06 0x6dc0e5839494eb 0x21e42c884ba94ef 0x263253cc5290bb2)))))))) (q (q (q (q (q (q (q (w 0x34448e498d81a2 0x29f62e485d894f7 0xc32314c17d0c51 0xcc1a14a7f82c6) (w 0x10f421f89d69503 0x24642c2840693af 0x128c2ce40e181c2 0x12412882129233)) (q (w 0x2a0e2e2885a8427 0x1012542c8c30561 0x170c5414a8787be 0x2a0654084ba9507) (w 0x2a262098155125d 0x2a2e2ee85910979 0x1772546c19b054d 0x472547c5db0ac6))) (q (q (w 0x39a548c0d902ae 0xcb44c64a938172 0x2a5e4688586952b 0x181c46880c70535) (w 0xc3a54cc61f0c22 0xa6254dc25502ca 0x9d418482b103fe 0x2a762d6896883ff)) (q (w 0x2a7e19383dd07f1 0x2a860ec81d50c15 0x26e04f809b0905 0x15342da81550bdd) (w 0x2a960bc882c9547 0x19da20cc5070831 0x12f233bc9651546 0x2a9e24e852d037e)))) (q (q (q (w 0x1274470824d133d 0x5b60b680969553 0x1352555c26511dd 0x267a556c5470946) (w 0x5b2557c5470946 0x14bc2ee416d82fa 0x13d452b4ab1889e 0x2ace0d0860894af)) (q (w 0x2ad614c85830969 0x9ba442c5fb1109 0x86c08f811b0292 0x46a55bc2cb03e2) (w 0x208a55cc11f0292 0x3c408e4abb8596 0xbd433b4abd8596 0x19de2e38aa304be))) (q (q (w 0x1464551c43b0bbd 0x29262498a48957f 0x12c2560c5c30b0d 0xa72561c3fd0b02) (w 0x2b160d28279018e 0x2b1e124824b0331 0x2b262e685d51451 0xf742be86790871)) (q (w 0x13fc1a884da8873 0x1c8c4d644db8b76 0x6cc19084d88e47 0x24220d9c49d038a) (w 0x13c454a49098516 0x2a561448320935b 0x2b2e14481f30581 0x1302566c16311ed))))) (q (q (q (q (w 0x14a443c85d90b22 0x2b3e034821c90f3 0x17ba2abc5130aad 0x1d5a568c3c50786) (w 0x117c2f44ad3850a 0x2b5e2d6861f15ab 0x135a56cc6590cfd 0xeb41a24adb8a7a)) (q (w 0xa8614182a0875b 0x179a56ec1c50439 0x4ca2d4c5a90a86 0x6f410e4adf80e6) (w 0x176131805d15c3 0x2b8e10a802b0435 0x2b9602180450581 0x106a573c1510835))) (q (q (w 0x54c1604ae982aa 0x227c2be840495d7 0xcc44174aed88b6 0x49409a4aef8656) (w 0xf340b2848495e3 0xfac07b841a95e7 0x135c2b0821495eb 0x166c208456183e2)) (q (w 0x2be622785de95ef 0x23e21a9c04706a5 0x13e453a4afb8876 0x18a631482ee94eb) (w 0x177246bc50511ad 0x14140314afd8b82 0x116c22c8a7080c7 0x2b3e1358ace94e3)))) (q (q (q (w 0x10d60aa843508e5 0x1aa257fc5270bbd 0x2c063f78019002e 0xb82581c5270bb1) (w 0x138c4ea4b05844a 0x55c08c49d58922 0x5ec3984b0781b2 0x2c2e12483029613)) (q (w 0x2c02586c42106f9 0xd52580c7ef001e 0x11c1ab4355808e 0x1e9602387a486af) (w 0x154a564c5d31591 0x17f44e345538946 0x26162948984961f 0x2bd2557c4fb155d))) (q (q (w 0x16fc4844af58b7e 0x233646689069213 0x4a2489c3eb1225 0xfc423412987d6) (w 0x2436295890c908f 0xa9a4f0c49d13c1 0x12744854b11850a 0x24062df89009217)) (q (w 0x2fa271c4e31205 0x13dc55440bf84fa 0x2aa62998aaa9207 0x23520d9c4f90365) (w 0x18c44d48d5883e 0x21d6572887480c7 0x1eba2c5c2cb0b15 0xec4f647af8a66)))))) (q (q (q (q (q (w 0x19de2f886769137 0x18a24f6c4f5154d 0xeec53842c98592 0x27161dd89c48c53) (w 0x118a4d0c6671341 0x16cc07044638776 0x29c601e8aa081c3 0x2bb240dc5b31035)) (q (w 0x15dc21c4aa18b56 0x2a9e18b8aee8873 0x2852555c4fd156d 0xeec3434a158776) (w 0x2fe06480be8d0f 0x162a46ac5bf11a9 0xc6c44d458b8026 0x18a618c86289137))) (q (q (w 0x45250ac9ff1429 0x2bb61698ab780ca 0x145a4cec1271339 0x2bbe11285210a8e) (w 0x2c4e29985211451 0x2c2e17081551615 0x24f258ac5ad0f75 0x6be14684a5035e)) (q (w 0x1bf249ec8c31081 0x5a258bc1b5038e 0x674304497b92f6 0x18dc0754b198346) (w 0x147c4ec4b1b8c46 0x111c2ed4b1d888e 0x8ba590c5cb163f 0x10ec4c44b238442)))) (q (q (q (w 0xec458e4b258336 0x2c7453e89d8963b 0x2c762fe8447089e 0x28ca3e1c5d30f85) (w 0x28ce26084bd0756 0x293a58ecb1d0f05 0x71c4954b278336 0x2cae03a82389653)) (q (w 0x2b0a596c1270265 0x2762597c4ed065a 0x209c09385330a42 0x1ddc17580730266) (w 0x2c761338b1d0d7e 0x1322598c2810545 0x5f417546298c52 0x1dde35f8777163a))) (q (q (w 0x26f258ec44d138d 0x33c32b4b338192 0x2cde06883fa966b 0x49c2ea89551149) (w 0x14dc2e585dc914b 0x2400986a092ab 0x2cee02889249673 0x176a432c865054d)) (q (w 0x6259ec5d90762 0x14cc3d34b3f8a72 0x149c00c47a7846a 0x8b428b4b418a76) (w 0x22e41818ac7049e 0x129c3e185d3029e 0x1cc00c82eb1056 0x34452828d00ee))))) (q (q (q (q (w 0x1c3a3e1c2230026 0x149459f4ac782c6 0x2b1e563830c967f 0x2cfe0db8b3f046d) (w 0x8bc28c819b0965 0x7ac0d74b43846a 0x2d1605c8a70835f 0x9740918245025d)) (q (w 0x88c3e18235168f 0x2d045894b498026 0x4c00688a51692 0x28fc06586069683) (w 0x250e4a185e89693 0x2d2e2c185750561 0x2d363a184ef0fe9 0x3445287c30f4d))) (q (q (w 0x6640da81af0026 0xa3411184a503e6 0x66600982fb04ba 0x344528b470f4d) (w 0xa443e182230026 0x1ebc11b4b47835e 0x2cfc00a8765036a 0x3445282230f86)) (q (w 0xaba3d7cb470026 0x1c2a157c2b70af2 0x25a15bc7f501a2 0xa823e1caeb05f2) (w 0x9fc15148a5859a 0x171c2f88ad0967f 0x1f1e19687c695a3 0xa044564b4f86ee)))) (q (q (q (w 0x2d4e2988b1296a3 0x6941064b55871e 0x2d660cd892a96af 0x167c2d08ad10fdd) (w 0x2d762e685d896b7 0x2d7e2fe82670ad9 0x2d860da81c70d3d 0x1faa5b1c2cf1661)) (q (w 0x2d541df83c516be 0x6ec4964b5f8f1e 0x2cae0de8b2a96cb 0xa045b3c2c70545) (w 0x2dae0ee82ae96d3 0x1c0a5b6c1650c4d 0xae40624b6796ce 0x26c426e4b6f824a))) (q (q (w 0x2dc60e4892a9363 0x19ec5b9c50d0bcd 0x9fc0b18b6696eb 0x2bd45b0892a96cf) (w 0x2d9c240845b0fba 0xf0c2e685dd0876 0x1fac3f08b550782 0x2b462dc8ad096c3)) (q (w 0x1fac5688b610fdd 0x1eae03a87aa96c3 0x17625bbc1a51311 0x17345aa8b798aca) (w 0x8c43d5823896f7 0xe1c57a872316f6 0x24c04683910786 0x2d5436983c1071e))))))) (q (q (q (q (q (q (w 0xe74052885a811b 0xc342408483047e 0x1b3c1da816301be 0xccc30a40df8f46) (w 0xfe452987e51526 0x177421d8a3307f6 0x37c06287d90b2e 0x170c2e2840701b2)) (q (w 0x49444f85eb0afa 0x1e8c1da80750d3e 0x88c11c845b0b9a 0xe1c3918b550462) (w 0x1f745bc838f0722 0x17341558b55011a 0x1f8456887ef050e 0x260c342408d96b6))) (q (q (w 0x246c4828a930736 0x66c5ad84070fb2 0x15f42f440df88fe 0x5940ae80df076b) (w 0x1f7422d8b5b0902 0x10ec2ee40df8fc2 0x37a30ac5cd16aa 0x116c30a848102c6)) (q (w 0x2b443f782ab0fba 0x1a7a06fc08d0fc2 0x1f6230ac1cb036e 0xfe2342c43b1312) (w 0x104c1ee841f0f8e 0x1c0c07a87d90836 0x1f942ee843b0d0a 0x37c57a85bf0c2a)))) (q (q (q (w 0x1d742e6808d0336 0x2d541e083c316c2 0x17c4181408d8fd6 0x23418280950126) (w 0x2d542ec8b5f0fd6 0x2363f585cd0fd6 0x177a06fc5f10bb1 0xe1c39183c3889a)) (q (w 0x2d542fd838f0722 0x132a046c7eb011a 0x4b417046858af6 0xc9c5a7422b8456) (w 0x8441fa804907f2 0x185448d87e509de 0xb7409282370336 0x10ec3ec822b025e))) (q (q (w 0x173412883c1077e 0x55c5b3875d0bba 0x1c8c181830d050e 0xe441c382650e82) (w 0x9441c780950126 0x17c42fd87e10f1e 0xf142b585670bfa 0x2342e68b55077e)) (q (w 0x65c0fb408d8fd6 0x2562e685dc8127 0x24a20cbc45b1189 0x1d409a422b8876) (w 0xe3e0c6860a870f 0xe46003864b0355 0x19d21dfc1c10551 0x199417143c18c26))))) (q (q (q (q (w 0x182e19688f0878b 0x2dba30ac2870581 0x14c42ee469f87d6 0x120a369c5cd0d9f) (w 0x1ffa1cec481073a 0x128c57747038a6e 0x1d762e988150e83 0xdce27d83d706e5)) (q (w 0x2bba3c7c3e91339 0x2cda3d1c4a30ba6 0x34447f47ab8aee 0x1f661cc8a048f8f) (w 0x14e40e5833f0985 0x1f760a884148a73 0x1f8622385271601 0x25a3f2c08d1049))) (q (q (w 0x2341754097811a 0x1fae04688b885d7 0x21423f7c08d111d 0x23412f4825811a) (w 0x2146046892e84bf 0x97243ac08d10e9 0x23444a425d811a 0x20ae046882a911f)) (q (w 0xbba122c08d0489 0x23400c42ef811a 0x162e046858a8033 0x3a00bc08d002d) (w 0x234137400f811a 0x22560468a7884df 0x5b233bc08d0ced 0x234555416d811a)))) (q (q (q (w 0x24a60468a889173 0x21e2164c08d0591 0x2345a04879811a 0x1e9e04687a6925f) (w 0x2d1a0ccc08d0331 0x2343d74a79811a 0x23604687c28f5f 0x27923e1c54d09a9)) (q (w 0x1f4a544c4470a4e 0x111c3d94aab90e6 0x11343984ad18a4e 0x11343924b41901a) (w 0x26b43fd4b478fe6 0x1fea4d6c74f1026 0x1f523d5c5a10f56 0xd5420849ad935a))) (q (q (w 0x10c0238416969f 0x3644c587fa96ab 0x23d42cf83511252 0x20340b185a5100a) (w 0x1fea4c5c5a10f3a 0x262c3ea80531246 0x16843ce880d02c6 0x2c045348a389317)) (q (w 0x261424e890d067a 0x257a51ccaaf0dde 0x28e440945798af2 0x34440c85cd0af2) (w 0x23d4483859f0ff6 0x10a42d085a5100a 0x26322bcc0fb1316 0x28e4193881309de)))))) (q (q (q (q (q (w 0x241c2cf85cd06e6 0x201420e88f506a2 0x1fec40c85a10b4a 0x13d444a43738b42) (w 0x20642d088f511da 0x15e423a8373135a 0x23721b9c5a10e9e 0x147c51045798be2)) (q (w 0x26b600c86a09317 0x1e0a499c4fb1265 0x28e62d38a2185fa 0x10ec59b82fd0ef1) (w 0x171c2d385770d9e 0x28e41b94b5b86e6 0xc9c4c2437396b6 0x153427d85669473))) (q (q (w 0x3c3624b5b87ae 0x1c5a5afc0170032 0x2d862d3837305e6 0x2d9e27984ef0f9d) (w 0x27ec2ed843b0f55 0x16842e68373060a 0x1dda3d5c5a11032 0xdcc3d585a705e6)) (q (w 0x3c00c801a86e7 0x2d843d54b6f802e 0x6438e437386e6 0x122a3d5c00f002e) (w 0xa2c54a4b61883a 0x2de61f5859c952b 0x29cc4a08a690366 0x20642e68529130a)))) (q (q (q (w 0x1bbc2cf84f9093a 0xdcc47a890703e2 0x6ce2d085a5100a 0x17724a0c0d90f8d) (w 0x11cc3988b7b888e 0x15644a088b102aa 0xd4426c859709b6 0x241c0f885a5100a)) (q (w 0x20642e684fd0b3e 0xdcc3ce880d0ff6 0x1cc25bec5a111ea 0x22c40aa8473163e) (w 0x13642cb8b7d1282 0x241c0f8859f06a2 0x173427e85a5100a 0x1e7440687fb1032))) (q (q (w 0x25062d088f506e6 0x1fec4a0860b0fa9 0x16842bb81b31026 0x62a0d9c90705ce) (w 0x4c409a81490152 0x250617e896a8293 0x2a524b5c5f10bb5 0x16640f884d915c6)) (q (w 0x1dde3bb871695c7 0x276258fc5230981 0x6ca4ecc447089e 0x2bc43b84b7d85fa) (w 0xd442a9805d13b2 0x20ac03981af09fe 0x27645784b7f8d7e 0xa3c09282e1044a))))) (q (q (q (q (w 0x2e06039805d0ee2 0x2e0427c860b0efd 0x6bc4158b7f0ee6 0xb5c35f87790e2e) (w 0xa442bb894116fa 0x169c0d9837301f6 0x169c5be87828aef 0xbf43c045778aee)) (q (w 0x168c0d985d10aee 0xbcc3bb45778b4e 0x6ce2d381b30aee 0xbce00880090d89) (w 0x22ac47283d31601 0x49c09286a9037a 0x5fc13180730266 0x1cc45a081af0fd6))) (q (q (w 0x25020d7c4750dde 0x6bc2e885f3128a 0x6cc1b985a10b3e 0x6bc17e8818835f) (w 0x2c7438b41af8b42 0x6cc2f985a706e7 0x1e0a0d9c1af120e 0x6be0d781b30b4e)) (q (w 0x6bc0d9c2fd11e9 0xf4c2d1895687a7 0x1e9426a41af835e 0x17cc2f743d389ba) (w 0x264c3fb45778b8e 0x22ae0bb87ea8f4b 0x23d619684f10969 0x2cf42ec87e10e61)))) (q (q (q (w 0xd1c56d49418bb6 0x15d447a494583a2 0x23d602f811a8aeb 0xb0457182450229) (w 0x91602f82cb03e2 0x25a4abc177023d 0x19c4ab4adb80ce 0x22360f4888c95c7)) (q (w 0x12f25bec1f309b1 0x2cc2b44b7f8396 0x5dc42240b38ace 0x9bc411484584d2) (w 0x2a2654487129047 0x3c00b80190d55 0x2e0e0bb80969703 0x221a5c2c0170d5d))) (q (q (w 0x17c5174887837e 0x2e260d28574970f 0x5c60c08171012d 0x4da5c5c3ab08a1) (w 0x2e361a180770756 0xd9a4b2c3d912c9 0x168440c4b8f908e 0x2e265c488129723)) (q (w 0x2e4e4948a950581 0x242416082890d51 0x1aa45348b789213 0x26142e6890b0066) (w 0x2e5624e86ef0a52 0x14a45ca81b71215 0x2014483859f1722 0x1faa5cbc5a10b4a))))))))) (q (q (q (q (q (q (q (q (w 0x15d43ea8b99908a 0x1c4448387fb0e62 0x204c0d286ef035e 0x9145c94b9b8b42) (w 0xb2c0f88b9389fa 0x1bbc2cf8b9b0e9e 0x1694402890701ea 0x2e6e2d081af0e22)) (q (w 0x1124221800f1199 0x13ec52d8aaf1192 0x201448387d514b2 0x17ec23a85a10b4a) (w 0x241c07a87fb0aea 0x6bc38885a5100a 0x2e5c40981a51736 0x15d62d088190b42))) (q (q (w 0x7c427e82451211 0x91607a86ef0596 0x7cc2ce840d09b1 0x127427a8b950512) (w 0x2e442e68b890513 0x15d420f87fb0faa 0x241c2cf82450e9e 0x169440281af0e22)) (q (w 0xa2c5bc45758b42 0x13040db81cb0d52 0xa22466c5cd0a6e 0x2e5c5cd42898b9a) (w 0x6bc38885751612 0x167c14445758b42 0x169440285751722 0x1f545c489070b42)))) (q (q (q (w 0x20142ba841f0ff6 0x16840d787110b4a 0xa24122874e8513 0x167c4838711100a) (w 0x6be2d285a1035e 0x16c122c177022d 0x15d621d89348513 0x12022cfc44f001d)) (q (w 0x14c406f49098876 0x6bc52cc5d101bf 0x6be0d785a71442 0x288600780191709) (w 0x31252dc0651045 0x6cc3c04b09824a 0x6be2d181af0b4e 0x6ce015803306ed))) (q (q (w 0x24625bec4a516f9 0x1f740624b858b92 0x1f7614583eb01ee 0x3dc062815115e9) (w 0x5dc43a40f787d6 0xd025c8c1111713 0x2e5609b8035089e 0x2e5e0bb805b00de)) (q (w 0x10c25cdc125025d 0x3b409280c51722 0x2e140074b9d850e 0x113c09283ef140a) (w 0x173449c812f088e 0x1fac0398177125e 0x2e225c2c2870b7a 0x4344114b898212))))) (q (q (q (q (w 0x2e6c502482395d6 0x173404b805b014e 0x4540fa81f305f6 0x16f45728b890582) (w 0xd0c019890a973f 0x2e7a5d0c9850a52 0x2e7e21180f5050e 0x2e7404b805b0df9)) (q (w 0x4540fa81f305f6 0x16f45728b890582 0x2e7c143842301ea 0x2e8e0ae8480973f) (w 0x1a7a5d2c32f07f1 0x1d04007469f850e 0x1bc09b8447089e 0x2e9e2e680090fd6))) (q (q (w 0x2ea6196898711f1 0x272c249849513ad 0x69419684b51752 0x2e344c286ab13af) (w 0xc54333869512a6 0x1cec50286a10d4e 0x2e9c2e682870b7a 0x2eb627a8b7c9757)) (q (w 0x108c34f892f1755 0x2e825d5cb9f0222 0x2ebe29485dd089e 0x13625d8c5310469) (w 0x2ea44084bb389ea 0xeac01a819b0396 0x4bc21d843308a2 0x13cc3f580751272)))) (q (q (q (w 0x1d343e986eb0dfa 0x2eac49785bd173a 0x2e7e5cf81110226 0x1eca565c5bd1595) (w 0x24e4223844f0e82 0xbe45d5c5cd10be 0x1fe25dacb9f05f6 0x114a5cfcbb5173e)) (q (w 0xfa44c289f70756 0x275c395849d0b3a 0x1c6c358872109e6 0x2ed6211871f0e26) (w 0x17ac541835f1455 0xc1c0ae889f1542 0x2bcc23f84810792 0x10ec367435f88b6))) (q (q (w 0x17345da8724976f 0x26141d58ba0976b 0x1844129830c9773 0x2ef65dc89f69777) (w 0x16f41438bb50e29 0x2e7e5cf872f173e 0x278c34985c30cf5 0xf7c0ae8a93113e)) (q (w 0xd341cd8a6e976b 0x241423f85c30b8a 0x29be22d889f1542 0x1ffc24e89cf1309) (w 0x8440e884df09de 0x111c3d542098412 0x27dc55889cf95de 0x173427787ff093a)))))) (q (q (q (q (q (w 0x2d240e9861c95df 0x34c02b86190c2e 0xd6448d82090416 0xffc51c87fe83a7) (w 0x2bbc0e98297034a 0xc1c1ac84c514de 0x293a0e9c16502ba 0x101457787ff034a)) (q (w 0x2a0c335866d069a 0x17a42f5857d0b86 0x10fc21e847913ee 0xd6426281d30876) (w 0x74e0b2815d0b9a 0xec01f89490db1 0xc6455087ac8413 0xee455087da95df))) (q (q (w 0x74e1048aef03a6 0x1fac00880090e39 0x2f064978845177f 0xe742e185c51499) (w 0x2f0422d889f0bd6 0x16f40e98aef061a 0x74e07d84c5083e 0xbe45e1c84510bd)) (q (w 0x74e0e98bc585f6 0x10f433585c3113d 0x2ed45e3c481073a 0x19b433a866f0c72) (w 0xf7c50f8405069a 0x1d0c3a28bc988b6 0x3ec0e9873f0e72 0x107c1ac84c50556)))) (q (q (q (w 0x2f2e3778b9883a7 0x27320e9cb9f03a6 0x116c54349cd8772 0x5944e68bc1179b) (w 0x2914104835902ba 0x2f3e20f84c50616 0x2a4c07380bd0535 0x287c1a6888117a3)) (q (w 0x2f3c3a2845b179a 0xd6426282ab01f6 0x2f2c5e28a6d083e 0x24220e9cb9f03a6) (w 0x2e4431c8137176a 0x36433a866f00ea 0x2e7450f834d0dfa 0x1fa4401845b179a))) (q (q (w 0x1fe4143892f0f7a 0x131415580fb1032 0x107c1ac81d30b7a 0x143425941d3973e) (w 0x1efc53184ef0926 0x19ac4fb85c30e56 0x12041ce843b087a 0x19d43378639176a)) (q (w 0x2f3450f834d0cda 0x1c8439385cd08b6 0x1c9439887130e36 0x3ec0e988818e5e) (w 0x107c1ac84c50556 0x10f433541d3973e 0x1d7a484c481073a 0x1d6c3b587611792))))) (q (q (q (q (w 0xd6420f81d30eaa 0x131415580fb173e 0x179c14b8a4e83a7 0x188423285c513e2) (w 0x5a4322863f0c46 0x44004801a94c7 0x293c14b8692973b 0x170c2e286230c0a)) (q (w 0x17a4322863f0afa 0x191653181690bd6 0x113c5b784a31369 0x24e409782dd088e) (w 0x24bc5ce87eb00e6 0x4f42f5853d0b9a 0x1ec43ef80fb0c8a 0x2e743f580990dba))) (q (q (w 0x19164058729125e 0xc34128853112f1 0x2e443f580730c8a 0x108c279840101ea) (w 0x202c3a385bd0f9a 0x1ca44978b9d050e 0x1ca44978b9d1732 0x1a72322c80d0ec6)) (q (w 0xa642a280cb1632 0x17ac46185c30536 0x25e6522813d13d6 0x79c1a786730ca1) (w 0x25ec12a830883cf 0x1f7c26280fb12f2 0xc2c52286dd0f62 0x203432287630e8e)))) (q (q (q (w 0xb8a0e9c1d30fe6 0x19060b386410c56 0x14f42ce840d1331 0x117c4f585eb0b82) (w 0x108c2de82870c82 0x1e344eb8797093a 0x13cc3ce87870d82 0x83a320c7950f16)) (q (w 0x14459d8a2d03ce 0x13cc320807b0142 0xaac211878b0802 0xcda03dc795098a) (w 0x21bc00080bd12be 0x18e454980e70d26 0x4ec33686750cba 0xf7c5e68a1f069a))) (q (q (w 0xd6420f879308b6 0x131415580fb00f6 0x2ef203dc7950f3a 0x12745d940bd8b9a) (w 0x7cc5d3832283cf 0xfac20681e7008a 0x2e4424e85cd0b3a 0x10362de80f5050e)) (q (w 0x275c3cb84230f36 0x1d4c3c386c10f1a 0x1e5439b878b09e6 0x2f1c336464183a6) (w 0x1e4c22d8bcd069a 0x1ec3208359083e 0x1d4c3c3878d098a 0x74c3ca879d0e6e))))))) (q (q (q (q (q (q (w 0x74c38c81d30f22 0x108c206879680f7 0x1e341ac84f313ae 0x1d4c3cd86c10f0e) (w 0x10360e987950e6e 0x18e45e8813b178d 0x287c1a6866d0cea 0x107c3c9845b179a)) (q (w 0xaac07d840d0f16 0x1d4c3c3878d098a 0x1ec0e987950f3a 0x74c38c81d30f22) (w 0x1854572882280f7 0xb2c0f885bd050e 0xbc430a407b80f6 0x7c42de889f0afa))) (q (q (w 0x1ea0e9c79308b6 0x36450f407b96d2 0x200c0cb87f8881b 0x190622d8a1e832f) (w 0x6a322c7250e4e 0x7343ab4673838e 0x93c1e946758372 0x208e2af851687a7)) (q (w 0x257e29185d90976 0x3c293825d0469 0x4dc09382dd089e 0x25e6004802f025e) (w 0xe6424f822512bd 0x2e344fb8447089e 0x25e42e681cf140a 0x12f441185d89333)))) (q (q (q (w 0x106c00785970a46 0x54409382dd067e 0x2e5c037812f006a 0x17341aa8009012e) (w 0x113c24f839880df 0x27dc5c684c1088e 0x1a844eb86ab0a6e 0xc5434a86670dae)) (q (w 0x2664037873b140a 0x16fc2e682fb05f2 0xc561aa80f7109e 0xc5219fc4470261) (w 0x1ec20f81130222 0x1c7c4eb872a862b 0x1c6c35887210e4a 0x208e0e586678e2a))) (q (q (w 0x14dc4dac25d0471 0x14ec1d585dc945b 0x208c01a8a2d0682 0xbe4004809700e2) (w 0x4aa411c5cd05f6 0x1aca41ac151106a 0x44c42783151046 0x1ec20f835501ee)) (q (w 0xb82411c92f062b 0x16fc17d8223106a 0xc5441185cd106b 0x1ec20f835501ee) (w 0xbe44bc806e862b 0x1a9c037c5bf05f6 0xd5407b81130222 0xc5420f871300f6))))) (q (q (q (q (w 0xa1c18a8713125e 0x92c49781f8862b 0x16fc18a82c100f6 0x173400a88349047) (w 0xb0412581f91046 0x1ec20f83550b7e 0x12f218ac287062a 0xdda411c5290a02)) (q (w 0x8d419383c70aca 0x10ec096890508fe 0xdde2e685dd0bb2 0xddc29385370951) (w 0xb8409383ef0b3a 0x1f621bbc5cd06ae 0x4bc223844f00ea 0x173416e82250262))) (q (q (w 0xdde22d837687df 0x440928967012d 0xfbc1bb8bc28953 0xbe425482bb1782) (w 0x108c088811305f6 0x2b6a15dc07b062a 0x9544ed43778082 0xfbe186839d0906)) (q (w 0x170c2e283b902ae 0x116c44f8aa1022a 0x20d60ab81148fb3 0xddc57787d91781) (w 0x108c1ac82bb05f2 0x1a9a15dc2fb062a 0x21143f580110012 0xaee18a84230576)))) (q (q (q (w 0x188c34986371525 0x24bc15d47d99506 0x5740b287d88577 0x25e62c486ce92cf) (w 0xfbc12983490709 0x276e1dc830d073a 0x170c2e2854312ce 0xf7c22d889f0bd6)) (q (w 0xaac4b3c3b90632 0x1d9a531c45b143e 0x8245e68a631102 0xd6439282ab0e4e) (w 0xfc2054a638846 0xd2438f4adb8076 0x2e765508b978e5a 0xc5403d80fb14c5))) (q (q (w 0xa1c15d87130576 0x167454f88cc8577 0x111c2278b01093e 0x17342df89f90876) (w 0x1f544eb82871026 0x1f04376841f0ff6 0x1ec40b84e90fda 0xc5615d876b0e9e)) (q (w 0x108a466c44f1601 0x1cc415d83151796 0x1bc00d42bb8576 0x7e416081130d3e) (w 0x2e4420f82f9125e 0x108a037c2870b7e 0x1bc0fcc7eb108a 0x1ec15d87290dbe)))))) (q (q (q (q (q (w 0x3d402181f880df 0x111c2cf42bb80de 0xaec06c8644862b 0xaec398806f01ea) (w 0xaec0fc87288577 0x1be037804301ea 0x13044af82291331 0xfe44d983270a46)) (q (w 0x2bd42cb83dd07d2 0xd543c885bf0836 0x113c21d828705f6 0x11ca0fcc5cd0d9e) (w 0x2e4436781f9088e 0x16fc14385cd05f6 0x4ba0fcc41f01ea 0x7e43cb422982d6))) (q (q (w 0x107c3c8878b13ae 0x1b043c3878d0ea6 0x59a0fcc7950e6e 0x2a4c05186350c86) (w 0x243c240847f14a6 0x230c1fb829c82cf 0x27dc3cb81a510fa 0x10ec39b87990b9a)) (q (w 0x116c1558a1f02ce 0x1e4c3c887950f3a 0x1e6427480fb03f2 0x1bc39b875300f6) (w 0x2a0a037c06f0e32 0x17ac0ae83c90a86 0x2bcc240847f0bd2 0x76c541858682cf)))) (q (q (q (w 0x66c184820b052a 0x32c48a82510932 0xb74413832f0652 0xfec228896f025a) (w 0xf741f4843107f2 0x115422c845f0836 0x10ec51f8af302ce 0x3dc37e8075026e)) (q (w 0x16fc143892f1722 0x1f4c40a835501ea 0x107c42787e9083e 0x1bc374806f00f6) (w 0x1bc3fc806f1032 0x65c4b38bcc825b 0xaac07d88151006 0x10120b3c8190412))) (q (q (w 0xc6418d87ad08b6 0x4b40b387f883b7 0x1bc3a6807b00de 0x1bc397806f0ed2) (w 0xc2c12a897a825b 0x4b440541678612 0x28c4be412d80de 0x1bc096879a8147)) (q (w 0x4b629689b480df 0x2cf428f844716dd 0x2da403741f98bb6 0x8261a48bcc80df) (w 0x1941918ae9012d 0x7a4125811500be 0x2b941608b8901ee 0x92e07a85bf0596))))) (q (q (q (q (w 0xa562118355050e 0x71424b85430dc1 0xcb401a84cd099e 0xf741fc832706b6) (w 0x116422f83c90836 0x2edc240848508aa 0x1734396871f09ce 0x55c43a80990152)) (q (w 0xa54359805f022a 0x74403d835501ee 0x3d42df82c103d2 0xa1c03782cb0846) (w 0x15f433c841a83d3 0x2e2408a429587ba 0x150c56c82568577 0xc341ce85c30b8a))) (q (q (w 0x1c6c39085e90bd6 0x21d404c835b88b6 0x1c9c396811502ae 0x1ac16581fd0576) (w 0x1bc03d8287083e 0x10ec4bc42bb83d2 0x1c7424bc45b0902 0x25c00880090026)) (q (w 0x5dc0b584c185f2 0xaec0f4841f02ae 0xb2c0f4806b022a 0x5dc08a44cf80de) (w 0x190e052830c8b3f 0x20d424bc4970e4d 0x1ac20f82cb099e 0xaee15d806f03d2)))) (q (q (q (w 0x224c10e802f0e39 0x1ac283826f129a 0x25a322ca1f099f 0xb2c322867985f2) (w 0xbe426780968c8b 0x133e322845b0596 0x133a322c6411001 0x3c420f80d90212)) (q (w 0x7a415d804301da 0x2adc04b41e980de 0xa1c17c82fb15ca 0xaee07a85bf0596) (w 0xa1c15d8b910e5d 0x3da15dc0f50b7e 0x7a415d40f78516 0x2e0a15dc06f0846))) (q (q (w 0xbe408a84cf82d6 0x1bac035869f8596 0x200c22d840d00de 0x7a415d841f0e5e) (w 0xaee032859e83d3 0x217a1adc35b0e4d 0xb2c17c82fb0576 0x10360f4806f0e4a)) (q (w 0x167e22d83b5080d 0x103406c80f50fe2 0xd243e941e983d2 0x103640a88030816) (w 0x20d616582bb0fd5 0x120a48ac16b012d 0x4ec21f89091486 0x1f662e187d914a6)))))))) (q (q (q (q (q (q (q (w 0x7a4361883500dd 0xed61da84049213 0x24260f489090e31 0x3d43c88a1f0f25) (w 0x24260f4890901b2 0x106c2cd824b0e31 0x16fc07a841f06aa 0x242422a845b0f26)) (q (w 0x1ee037807b03d2 0x1b5a0f4c2cb167d 0x92e15481b10382 0x20d639486df1069) (w 0x172484c2bb1229 0x98c00d80b506e2 0xb2c2c587eb00e6 0x43421187290dbe))) (q (q (w 0x20d407a80ed0212 0x25a02ec07b00de 0xa1c17c82fb15ca 0x16fc07a82cb0576) (w 0x1bbc34f407b8e62 0x9bc15e821a821b 0x141c078806b0596 0x436035810d0dde)) (q (w 0xaf6283826f0435 0x1ec211810d0e61 0x102202ec05d00de 0x104a037c3e70172) (w 0x3d41aa8901086a 0x18142e28a0080f7 0x146c34c869711a2 0x14fc01e83170666)))) (q (q (q (w 0x1324266887d1406 0x19e2086c49111a6 0x5ac0bb8851008e 0xdc62df80f5022e) (w 0xbec1f3c2f906ed 0x13141b8c07b06e2 0x14c411c458b80ba 0x1a7e56487ee8cf3)) (q (w 0x544239842f0261 0x124427084cc88e7 0x4340e5872a906b 0x1cba086c01d0336) (w 0x43419081951762 0x13a4389410d868e 0x62405780a9021a 0x1f741f3811702ae))) (q (q (w 0x16fc02e885106aa 0xd52086c4c501ea 0x16fc02e885107ce 0x19e20cac4c501ea) (w 0x45c0c480af0152 0x3d402e872f032a 0x4362c582fb021a 0x1c520c4c459141d)) (q (w 0x436163810d0b16 0xbe4254892f0e39 0x1d403641958056 0x1c9c284812d014e) (w 0xb45c6406d8082 0x275c3ff87030986 0x6541f387cb00da 0x1f6c3a2805d022e))))) (q (q (q (q (w 0x1c9c3b087ad0db2 0x2efa036c2c71006 0x1b40cac177125e 0x13a415c872705f6) (w 0x1b6262810d0e8a 0x43631981d70c0d 0x116c50f8adb12cd 0x3ec15581d7979a)) (q (w 0x1f6432184828b17 0x17ac08b854302ae 0xbec17c8377113e 0xaac07d858b0e7a) (w 0x10040ed83df00ba 0xee422d8a1f15b6 0xbc40368bcd0692 0x1b6036845b07be))) (q (q (w 0xbe404b83770489 0x8243c942f185f6 0x174178807b0f16 0x1b438c86c3098a) (w 0x3d4320879280f7 0x1b6036807b01b2 0x1ee254805b0dad 0xbe442f8177022e)) (q (w 0x1b417d805d125e 0x82403687248413 0x294241406d8572 0x46405688748413) (w 0xbc62df80f50236 0x1fac497805b0e39 0x47c02180ed0b17 0x75c39381950232)))) (q (q (q (w 0xa1c17882ab01f6 0x1cf41f3811a832b 0x2f3450f834901b2 0x6543a282fb08b6) (w 0x25a0cac28705e2 0x46c08c82f9015a 0x1740368194815b 0x5dc03d811e832b)) (q (w 0xbec17c892f10be 0x17403681950e4a 0x6560308a9480f7 0x464020816b0159) (w 0xbec05643e78236 0x1e4c3618a1f01b2 0x116c3c8828705e2 0x1b414382f10f26))) (q (q (w 0xd52036c07b00ba 0x24a4178811b032a 0x91203dc5bf01ea 0x12a400d805b0572) (w 0x1fac17c82fb02ee 0x16c00d40ad8dbe 0xbec0bb84a9023e 0x24bc05687eb05f2)) (q (w 0x1d8a056c6df0e52 0x1b4056419596d2 0x24bc190406d80ba 0x25c0bb811700b6) (w 0x1f7442882f9008e 0xae617d85bf01ea 0x243f5858b0489 0x22ac254400b8016)))))) (q (q (q (q (q (w 0xbec005871d0022 0x2e12005c2f90332 0xae4400800b0086 0x8a609182288017) (w 0x1bf403a8289012e 0x66617c81990dd6 0x16fc07a87dd06e2 0x255a122c80300ba)) (q (w 0xa1c17887eb0b16 0x174005824485e3 0x2ef4333400b80da 0x25da122c71f09e6) (w 0x3d42c5c8d5086a 0x1c9c39785cd048a 0x1b402e800b0e5a 0xa2425486c48017))) (q (q (w 0xbe417987eb02ee 0x1fdc32280d9125e 0x2e12320c2fb00ba 0x170c52646438802) (w 0x624186889f0bd6 0x10408b8157073a 0xbec5d5845b0c86 0x287c5d5439d85f2)) (q (w 0x17417c839d01b2 0x190417d81db08b6 0x10c21cec06d0802 0x1bac09280c51156) (w 0x1fe20ccc2870332 0x116c0cc80d9143e 0x1b402e839d102a 0xd6444041998016)))) (q (q (q (w 0x173438a872d048a 0x66439784010556 0x2da403680fb0016 0x17415c87128017) (w 0x260c48241998016 0x116c5db839d87be 0x45c0ab8bc68863 0x1cf41a683770cda)) (q (w 0x36417d82f90862 0x1743a18bcd118a 0x116c39c873f00da 0x2c0cc87450b9a) (w 0x246a005c00b0e9a 0x10ec1ce406d8876 0x19c053878b026e 0x5dc50f80d9022e))) (q (q (w 0xae43c9845b0fd6 0x1c6400586c300ba 0x2e00587910016 0x2e005805d0159) (w 0xdea056c0f51251 0x2e5c5e6419987b2 0x3b450242b98e4a 0x224c10e811d038a)) (q (w 0x25c137806502ee 0xbe42e68ae505f6 0x2c28182cb050e 0x17c1a141c580ba) (w 0x140c4488aa91166 0xd241da4431837e 0x203c3e7845b076b 0xd5405681c50ffe))))) (q (q (q (q (w 0x3b408d41c580ba 0x10c02286148c83 0x199e165807a8c87 0xbe417d8ae3012d) (w 0x190c02e81c50e07 0x1c9a0e2c00b0596 0xd5405687d9973a 0x17403d488180ba)) (q (w 0x2c443a407b8596 0x21ec53480ed023a 0x22341bd8379067a 0x1cac03582cb0a0a) (w 0x714440807b06ae 0x2c165864300ba 0x25c03289568163 0x190c16582f905f6))) (q (q (w 0x1f6400582cb00ba 0x71602e8355015a 0x190c02e82cb0e05 0xd5e00581c50596) (w 0x2b41a388350e59 0x17430a81d10162 0x2c165835701ea 0x55c04c835a815b)) (q (w 0xa1c06c811d10ea 0x116c3968725143e 0x1ac1ab80ad0e4e 0x2c0fe82cb038a) (w 0xd243e440ad80ba 0x1302058ca1f0816 0x5dc0ab85bf05f6 0x2c165805d023a)))) (q (q (q (w 0x19402087ea838b 0x71402182f086af 0xb2c02e83570c82 0xd5c0e242f18016) (w 0xbc422d80b101b2 0x10408d40b18016 0x191406c83e685e3 0xb2c02e80b10fee)) (q (w 0xaf2058c5bf0016 0x71417d8043057e 0x2c4005806b0596 0xae439340b1815a) (w 0x125c5488a1e838b 0x1ac393845b00ba 0x2c400582cb038a 0x2c439280ad0b7e))) (q (q (w 0x2c6165811a815b 0x16f416580f51725 0x2bac52d41c583e2 0x16f41658287011a) (w 0xb2c2de864303e2 0xf4a046c00b015a 0x287c3c840ad894a 0x1e2c03580b101b2)) (q (w 0x1ec3c9845b076a 0xae6005805d0f32 0x1b0c15c81c503a5 0x2c165805d011a) (w 0x1ee03d800a811b 0x2c165805d0235 0x200c22d840c83a7 0x74c06c81968573))))))) (q (q (q (q (q (q (w 0x4620cbc08d00f6 0xbe404b81d382d6 0x19403582b901b2 0xb2c02e81970082) (w 0x1cbc046807b0016 0xa2c37e407b811a 0xb2c56582c111ea 0x167a0cbc1f10b7a)) (q (w 0x714401819701b2 0x17403d85bd0c86 0x1ee046800b0596 0x201a046c8bb0901) (w 0x1241b2832d0862 0xd2420480d90162 0xf7c16587cd09ce 0x174005807b0fe6))) (q (q (w 0x2c436f87028163 0x1ec3fe88090596 0x1ca402e800b0cce 0xa2c00d40b180f6) (w 0x65e2de8acb0582 0x3c400d80ad012d 0x17c032819701da 0x7c42de86df0596)) (q (w 0x2b436f88b8815b 0x1ec05886df038a 0x28ba005c00b00ba 0x2b619e807b8396) (w 0xd8a058c3710e61 0x1332078c90508ee 0x39e24c80e7021a 0x206421d85cd13f1)))) (q (q (q (w 0x39c06583fb021b 0x11740788329065e 0x275c1f284051292 0x1fb427487c10692) (w 0x1cc2073c3df0dda 0x39c3ea80f19796 0xaac3a78817100a 0x203402e80b101f6)) (q (w 0x2341fc40b18016 0x1ec08b832702ae 0x39e3d786a8811b 0x3d42de810d011a) (w 0x16c3f5408d9026 0x275c04680e70dde 0x1f0437687d509e6 0x1f742c5874f0fda))) (q (q (w 0x2362de880d01ea 0x2eca073c5bd1759 0x5ac0bb809703ea 0x39c35480ed022e) (w 0x434482832700f6 0x204c24e85bd0dde 0x1f541a984f313ae 0x1cc43f687c10dda)) (q (w 0x1faa03dc0f1100a 0x12a435440f18dde 0x22c044817700b6 0x204c39880e701e2) (w 0x1fb437684f313ae 0x39e3ea83530f82 0x39c033800b01e1 0x1cc4058808d00f6))))) (q (q (q (q (w 0x2c406874f00ba 0x1ee5b4876a80cf 0x3c2033c00b00ce 0x1cc4165811f02ee) (w 0x236005805d00ce 0x18dc484823b0c45 0xf341fd8a930232 0xd9c22e80d908ee)) (q (w 0x139c1a484051292 0x234024806b0faa 0x205c333880507be 0x1bb402e82ab01f6) (w 0x19c16586ef0fda 0x126005880d0e62 0x13f42eb819b0ac1 0x206429884b50b9a))) (q (q (w 0x10ec21f843d1492 0x23ec48280cb01a6 0x29d440984ed065a 0x23403587d506a6) (w 0x16f40f881c5100a 0x1f04376805d0092 0x2c40686ef0fda 0x2c03d80670596)) (q (w 0x2c22005c00b0ff6 0x2b9c062404987d6 0x2a3443e405d87d6 0x1de43bf8067865a) (w 0x188c12a8a1280f7 0x18cc31b8a67011b 0x150c18c845f01d2 0x9f4461803b077a)))) (q (q (q (w 0x2dac4108b4b099a 0x1ec058c1dd1082 0xa0400580fb09d6 0x10ec432874c80f7) (w 0x138c1fc819b0a32 0xcb42488295096a 0x1ec3a1874909ce 0x1ee1ac835516e2)) (q (w 0x1dfa073cb090ee1 0x13ac058877913aa 0x1d0c4ea874881e3 0xa9c0cd8b7101e2) (w 0x2c07d807b0b1e 0x3c633a82a680f7 0x12407880670f2d 0x19e03d87910502))) (q (q (w 0x1a9a03dc1cd0ee1 0x108a086c1cd0372 0xb54087835900ce 0x213c05840678016) (w 0x2c20cbc7730e7a 0x1dec3a281c589d2 0x65e07d8197083e 0x65c3c5841f0f25)) (q (w 0x1b12033c00b00ce 0xa9c0e681b90092 0x177428c899483e3 0x106c15385930336) (w 0x10ec098881502a2 0x546196829507f2 0x146421d85dd1029 0xa9c0cd89951752)))))) (q (q (q (q (q (w 0x7c440781510b12 0xd543e8884f0502 0x19c40087f7083e 0x2c16a810f0222) (w 0x101c4b3877880cf 0x2a84461857d1082 0x54622d8adb113e 0xac45e684c70bd5)) (q (w 0x5420f8ca650afe 0x7c43a141f581f6 0x7d411dc45b0e6a 0x1cda0fac00b00ce) (w 0x2c0fa876d127a 0xe120fac06708b6 0x17ac158828b83b2 0x15fc2e185c5087e))) (q (q (w 0x1e045328a6f052b 0x1ee43f3874b0fee 0x116c211835903ea 0x19e00580670802) (w 0x6e407383eb0ee1 0x12d2073c2a7039a 0x7d62f4857b151a 0xc3452782550c3d)) (q (w 0x10fc23c85e70cd6 0x12d45d4857b0926 0xae622f8459065a 0x1dbc35e81f5151a) (w 0x1dfc19684f30eea 0x1de420f877301ce 0x2d12073c10f0ef6 0xac4159815d02ca)))) (q (q (q (w 0xaf652088c30902 0xfea15fc1c7054d 0x299c1f182b30172 0x1512160ca3f0c0e) (w 0xca617286610d1a 0x29942f585c3149e 0xd5e02486aa865f 0xcb45c0435b9752)) (q (w 0x211c2e485cb06c6 0x1dc12a82530bba 0x11dc09b830d045a 0x13141ad843b08f2) (w 0xae2116c45f0336 0xcb425a831d0dd2 0xeec0cd822d06ae 0xd6e02486a086af))) (q (q (w 0xafc0da832f06ae 0x66c5b384c50522 0x12436b4357854e 0xa9c1ab82bf036a) (w 0xd42198b8a86af 0xdc603a8137025e 0x11dc18682071751 0xcb41b1836508f6)) (q (w 0x44420f8356876b 0x195a1abc0e7021e 0x184430d8057003e 0x8440ae816503b2) (w 0x7e277830d0416 0x299c1e6c3350969 0xf4e07482b30b06 0x184430f80b70c6a))))) (q (q (q (w 0x71c0da845f0e3a 0x7c12a8253065e 0x1b643ed82910336 0xd6415384ef0f5a) (w 0xd5c21187f10ffe 0xcbe07384c501f6 0x170c51e83bd136d 0xd5e53288c30bd6)) (q (w 0xd6c1da822d1021 0x2d9c15381c7036a 0x29b41ab84c5108e 0x2914262830b02ca) (w 0x80c53382b0836b 0xd5c23d8367009a 0x1ea43eb87c90c3e 0x59442381b50daa))) (w 0x2914185830914da 0x43c088841f16ce 0x1b5898a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(5,9371954901326381654134),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,1126319676208791454218206273033984425328836614),(36,968371786956849299),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(46,628947897159989207148361072787),(49,70126147164348933305843845),(51,2832507737213742042647953482610133569056456801),(54,995342250450124820),(55,531472589483319315),(61,69217718603022603664900150),(66,14942214005766452543494),(70,66629662852455980773400603277773553669),(73,819750801170038951),(74,16980476124),(75,95668115996806),(77,53332622319625),(81,200569862779104514964201865222),(85,1153049063324942481),(86,1031434826123640965),(88,21103888014941431969727832343294844952),(89,1153052362330144913),(94,139103724937416),(95,382836206641291283),(96,100065961246871),(107,207993875130454222513822023684),(111,17114833146),(112,51682885427225),(115,162395578556308483467539018457477290998942245994283049),(116,10256777031044749778962),(117,10256777044239291965458),(120,8449473576405178662976),(123,9371954913971772252307),(124,9076870067985375895718),(129,1677885447),(134,8449424029661579591720),(148,1013430877136019603),(150,1031414485225668742),(164,67707963330589116440182935),(166,1139545960823275698),(168,3691713020301694648555965906231320),(179,1947304460243947265236514482880518),(182,869290396399935622),(184,869290396399902854),(196,572010485097603104),(202,1008906932113375284),(203,2564881093168853763631183169701300192177356865),(204,8560262138234951311496),(215,974901),(217,8560226109437932511365),(218,778562264672108730061897051885727256231551910993283580999849631735849),(226,2576158204646452404358483781427224),(233,7969822189595674222742),(235,21103888012463738133488264775849025560),(237,963840147165290563),(242,10847144907794660253730),(243,1108012517295702182),(244,100617462030489),(248,314472437090631401415939629111),(250,448188096106284987171396632644),(251,819750800968704162),(252,77380587633867778218500192),(253,1035927981531652258),(255,4353724368360273518633),(260,436900844190040081),(265,6789163018732611969033),(276,87421711753356),(277,139104999022685),(285,450660953870306710598233808936),(290,626473226265424914368179216425),(293,828761848581079124),(294,1076460377775333538),(300,1819489437118480400),(302,11879563398),(303,106114751643782),(311,97318121750662),(324,7969700589106730508421),(325,2251609940124593074092594436579367),(330,172883881669848834839771056632859036409897),(336,101167217844387),(343,3691298838),(347,1026904284635504661),(348,95043462200156187280943105515116716344470223255273478),(349,6789163013784072274065),(350,172883050476401059037846428462457576136708),(351,12148162693),(352,973056537584571273401100976132),(353,12953510069),(356,9445602261084029558918),(373,12953190534),(375,106115154182278),(376,972878684850667655),(377,126454709936230),(394,1139539363417530501),(399,887298196832829572),(400,109412279795844),(401,950348591616016516),(402,1022406185653944452),(404,4095654622003208814638),(407,95039338992143394434555432345141397791430472750059135229835583529),(411,11953940561512800755716),(415,1139531112986681498),(416,125358017413317),(417,112163609419908),(418,125358017388676),(421,179226167279687),(422,179227241021511),(423,179227241136199),(425,14362935495),(426,15436677319),(427,3691713020301657741539426143813648),(431,1416238893690089325889103369448087500800466950),(440,76170591515744970241802373),(441,1153060607928746038),(443,905319193217540233),(446,8560302678878136598664),(450,33551602663466231138893870),(451,120956816408709),(452,923326993851793540),(455,12961311711839042777250506621497425924),(456,163423802697231364241838096388),(457,986377388634980484),(458,1058434982672908420),(460,128657491853447),(462,35666890770370808653717577),(470,130307430326404),(473,121509793628330),(474,2109620691987665760780911257329705),(479,101167217844357),(480,12064467880474358890500),(481,1153060608667295901),(482,27448049725),(486,3837377684775725465605),(487,1513254010118275088),(489,294102908364009126988670256555449114332805491629113350),(503,17614238570641620622615758229662408736),(506,3837377677628765667349),(513,292185285143130409415026720791),(521,999917878962077846),(524,9445795925764081000559),(536,8449509606850861179033),(538,139653010940115),(539,499958389490360388),(540,9224362949179656364115),(561,2576128491667288936085706539925510),(562,12913153249393756520478),(568,1008928926708973726),(569,9371954918367268421789),(592,1062977070777532579),(596,783714306697175187),(615,783714856385847430),(619,1071984270166769830),(621,8781690628810659405990),(625,486445391383535689),(668,127558718431365),(672,572024230805069871),(674,1648378493627318318),(681,1148547113166889158),(683,1144045712898310318),(698,121509256011858),(699,9408979023553500029150),(700,1148557009979482332),(724,69827176489007),(727,17115575208504904992873408160784760836),(728,463926291654434857),(757,8523726942),(758,382843355748802580),(769,14351864145614343290884),(770,14352044320389790793794),(771,14499438098204019703812),(772,14647012050793696116740),(773,3726625153942532038681),(774,14794586003383372529668),(775,14794766178158820032578),(776,14610172612439680614406),(777,15089733908562725355524),(781,3252489),(782,14351918195407746891782),(783,14462598659850004201478),(784,3187039),(785,14794640053176776130566),(786,3219733),(787,15089787958356128956422),(788,172883050740102098074403659647592524513352),(789,3219773),(790,3252501),(792,3350805),(794,3252503),(796,3350807),(798,3350811),(804,3285285),(806,3350821),(807,3252519),(809,3350823),(811,3837377677625946963973),(812,3350833),(814,3219781),(817,11695532999000167858180),(818,3350845),(821,14499618272979467206722),(823,3252551),(824,3285319),(825,8264956587275015307360),(827,9408979015304679530630),(828,139100033417356),(829,14610298737421724516418),(830,9445795929614049476777),(831,15053020595190753755202),(834,4538430527368699109414),(835,237713202667162534831030665222),(837,2150173130585465960775638837641236),(839,15952663001186538795149480332208685060),(841,46734747738132),(842,89070240825423),(847,7527073311328190988422),(848,900808995714924616),(851,756693807639068712),(852,1144003375592931454),(853,1026909785281298532),(855,729666712316706840),(857,89070912028804),(866,1035916984536039526),(868,126456052408487),(871,16980590812),(873,2072796),(875,89070240825428),(880,564532698138107373520033136656),(894,138549337931908),(910,963859390498111574),(913,128657491853468),(925,810737003167514676),(928,16779141351),(939,864780198695960640),(942,16913358950),(952,819744202422255670),(955,12953501750),(964,423386199433338905),(967,999920078253908125),(976,1153060607593283648),(977,1925351),(978,8485961674057291546649),(979,8043591160838724321420),(981,1053962173935091798),(985,128657491853396),(987,119860459036756),(989,64874877460502),(991,1026913084486623269),(993,9408947490659057287334),(995,3579051192005664382998),(1008,76776124665504871040131198),(1010,1013405584475791494),(1013,12282101894),(1015,9224173766109469737094),(1037,51682885427222),(1038,53332152868895),(1039,140754468954238),(1040,495453140528062505),(1041,1139536614974365860),(1042,1013405584475758726),(1043,129754184507532),(1044,23575861470592067547824134),(1045,17113940102),(1046,9445602257235738886297),(1047,2150158270771006118228631549427716),(1048,144296506903552030783294527340900364894212),(1049,32989040254996),(1051,1062946280089821329),(1052,53330676514841),(1053,454896551404675113),(1054,127558718603445),(1055,90713736257586),(1056,56628540227625),(1057,4501537037571811065906),(1058,110511455936657),(1059,3763523139640452431888),(1060,94018982879372),(1061,193140408490553001469529890820),(1062,15369412786),(1063,126457260343401),(1064,628947897159993720095179522198),(1065,35667370430758769427669033),(1066,572010485164728352),(1067,12349513875),(1068,140204713017537),(1069,2150158270771006118235229424582662),(1070,8449514108801221181593),(1071,95668115996756),(1072,8560302678878136615048),(1073,833258850064269364),(1074,1139540462862246052),(1075,7121204412059384750216),(1076,8449514106052442112136),(1077,140754468946149),(1078,869294245227577480),(1079,47834460618772),(1080,70126110225834137407783044),(1081,17181942010),(1083,30240126828564),(1084,140754468774052),(1085,574469467638996418572978274436),(1086,56631627382820),(1087,8523368657784919367830),(1089,1044936280767799432),(1090,1139538264174756009),(1091,1139538264443338921),(1092,1482915),(1093,1062977070912282820),(1094,70126146975197199200444552),(1095,1148541612990931078),(1097,8560118009301034098824),(1098,140754468798693),(1099,9445872500153563455641),(1100,382835108740366361),(1101,25692736069540179337207812),(1102,454892702778163205),(1103,69827176439895),(1104,2056318),(1105,8301940143016331362440),(1106,106115020169379),(1107,7416419876731041923208),(1108,8597088067438211022912),(1110,12148162729),(1111,9445872513899069374488),(1112,8523395679382683590806),(1113,127558718357668),(1114,127558718357673),(1115,8560118009301436801160),(1117,9076770979992178516051),(1118,16980590817),(1119,6789190041979778793608),(1120,141304223498324),(1121,8523595827),(1123,4362215433),(1124,70126220906306276448059542),(1125,64874877435911),(1126,76776124651994073097543806),(1127,1744450650320982405170890815881220),(1128,14647012061241271173124),(1129,59380540940324),(1130,8523364151435908800665),(1131,8707921674610912297129),(1132,9076811514592278274246),(1133,9445872507302671352016),(1134,1153060609606852828),(1135,382838957232390169),(1136,1040457422434017446),(1137,1582191373794443236556237485244420),(1138,139103992840332),(1139,9076838540034976899143),(1140,8560320698774203957381),(1141,328785314464317460),(1142,141304223744096),(1143,1062962223813787805),(1144,382851052867067929),(1145,8707903660214080315556),(1147,328785314934104084),(1148,454914145604149268),(1150,3837377677627759034388),(1151,436884899660742676),(1153,69823915659915026832359586),(1154,50583374045252),(1155,17047142519),(1156,455614528965897840307744194694),(1157,129757876101284),(1158,125909249663177),(1159,50583374045204),(1160,1139523417479086237),(1161,968371786755547283),(1163,4353927054535982620742),(1164,9224480051571229081778),(1165,414377898519330836),(1166,454893802491289620),(1167,633895425966095133300089233584),(1168,67626139820052),(1169,382835107532316680),(1170,3837359656632313847816),(1171,531454996156563478),(1173,1482916),(1174,106115020169380),(1175,1335453),(1176,9408965504506401276067),(1177,1148544913740734662),(1178,108308070047826),(1179,70125113957525223174881433),(1180,120956816400529),(1181,9076870067985174831270),(1182,572013783833567273),(1183,96768365977740),(1184,1153061159564165246),(1185,609131789255712062669834862615),(1186,1044962114592628775),(1187,9076798002144061571095),(1188,531472590490353686),(1189,67626139820100),(1190,7416383839136856023180),(1191,62870636635070971071570060),(1192,32989040255012),(1193,109962438172777),(1194,139103590645979),(1196,140753461944465),(1197,1062942981890482309),(1198,71335183677927803335647252),(1199,76473782521133971757629610),(1200,3691397142),(1201,3691421718),(1202,9445881510651353235601),(1204,64874877460518),(1205,140204713132252),(1206,56628540252201),(1208,743144521755697177),(1209,972865490710093833),(1210,972878685320454167),(1211,8523395679932774949014),(1212,16980566236),(1215,9076838540037124382759),(1216,9076870067985376362662),(1218,139103724937412),(1219,31435797966661147397750805),(1220,414377898519330841),(1221,1139541012483932224),(1222,31435797935126603150729241),(1223,3984965149811403948052),(1224,486445941139071012),(1225,382838957232504857),(1226,3984965149813551734820),(1227,3837377677628564643910),(1229,10293634499191645536262),(1230,999920078253867165),(1231,8781695141208057897161),(1232,3286111874179291240596150509764612),(1233,792727003912708241),(1234,1026943871617933408),(1235,8560320698774136848516),(1236,1067410293070250020),(1237,1582191373794258791633498526580740),(1238,70730204146716229030150216),(1239,1153060607592955928),(1240,609138438938069845619039060134),(1241,1053962173263904832),(1242,1062939682617262214),(1244,1053962173263806516),(1245,1153060607593185332),(1246,50583239294995),(1247,1139541013557887076),(1248,3837107435809445978117),(1249,436871705521192977),(1250,2576128492272046993798200480104454),(1251,17181941980),(1252,3837377677628094578708),(1253,3726625148992582090772),(1254,30830265051100522454581254),(1255,5132068669567320313875434778632278),(1256,123314344747336099095494722),(1257,17614238568164229386743440200291106820),(1258,463926292661215268),(1259,17282012708759935339513769215345893382),(1260,9335106465118087782454),(1261,151102985151467319398692978347661892853792),(1262,688333048816540436867087261714),(1263,9076843046387409870919),(1264,1062976521022054601),(1265,53332421550100),(1266,1053962173263708200),(1267,71335072983981706570145956),(1268,69827176611919),(1269,572024230804463647),(1270,15504023721),(1271,688333048816540419273290604562),(1272,52232909922324),(1273,427877700808679444),(1274,35736879570961),(1275,139105000005852),(1277,141304223744064),(1278,141304223498319),(1279,5704802324),(1281,6510207008),(1282,75566940325728392431321220),(1283,184665178586120197),(1284,46734680629268),(1285,864790645533081752),(1286,2147688455),(1288,572024230804594735),(1289,468400752277372933),(1290,3911142141423159754772),(1291,292756517445337105),(1292,486445941138989091),(1293,1139548708125704244),(1294,139104126992484),(1295,51682885672982),(1296,1053962173263577112),(1297,1139548708125802560),(1298,140754468700365),(1299,1139548710139166804),(1300,138554170360012),(1301,4095645585116200509448),(1302,9335083915782258786438),(1304,3837377657284981891077),(1305,8707894651365222547588),(1306,980472087565787576298069237766),(1307,2393517471826331020040672383205380),(1308,139103724937285),(1309,1062976521022021796),(1310,100063477383175),(1311,6174711875),(1312,6510313551),(1314,35738154819625),(1315,9076798001593969721415),(1316,2048768509300306193827614299308036),(1317,486447590608248900),(1319,499956736397221924),(1320,4501537032622934736915),(1321,53332488216599),(1322,46733807747091),(1323,15504023733),(1324,2089213),(1326,15369437365),(1327,3984965149814021595204),(1328,140750441873568),(1330,69827176415287),(1331,14499438109751106387972),(1332,887309743919513732),(1333,69826908110899),(1334,53330676514847),(1335,2576118588751622079841602439282754),(1336,1582191373794258791636246970105860),(1337,1139536614974103716),(1339,1058471817587605638),(1340,127004533039157),(1341,3726625139097782788121),(1342,140754468831467),(1343,53330676416537),(1344,71335183677961895713243301),(1345,2576170576490284032236265043787782),(1346,572022030170775590),(1347,531476438915391558),(1348,9335119975918446379048),(1349,9335115478367811109028),(1350,12148162597),(1351,139105000038620),(1355,8052418705686226400895598757724164),(1356,106179065827373837923690248959914928029700),(1357,436884902009708561),(1358,69822679785510),(1360,69825498636358),(1361,140754468831325),(1362,9445602257235738861721),(1363,2150185509078721673959301611405318),(1364,112711284588701),(1365,140754267209800),(1366,1108014716520554662),(1367,129208120172745),(1368,139104999809181),(1369,982954919004746136508650536964),(1370,3837377668281373466660),(1372,972878685253345416),(1373,8523220017553987543176),(1374,65288746528717261757423752),(1375,140754467790941),(1376,4686004478308705255474),(1377,3984965149813551693844),(1378,454892702174224403),(1379,1134990675491168304),(1382,3578997148809330630676),(1383,70125113998062017867710609),(1384,9335119975918446288980),(1385,7084364974254185283648),(1386,572024230804987935),(1387,7951019038277249810684646955024390),(1390,70126146975193350909526149),(1391,990879889489084561),(1392,8560118009301033877637),(1393,7969898764533234868369),(1398,7121204408760111644817),(1399,117656267792451),(1400,120956816351372),(1401,436899746289295377),(1403,9076798002144061472947),(1404,1153060608667132061),(1405,995351048690933780),(1406,139104060407931),(1407,140754468823260),(1408,1144042962843959422),(1409,140754468946155),(1410,137454725513370),(1411,972878684849709079),(1413,76776013921974089604808858),(1414,8560302670631463493768),(1415,16980345025),(1416,12148048019),(1417,16913375450),(1418,69822679785494),(1419,138550613155986),(1420,119988322805682997972582406),(1421,1744480360882367976155257424183302),(1422,140754468741277),(1423,9335110973118714773668),(1424,140754468692125),(1425,96768768639116),(1426,995386233062858777),(1427,743154968391180329),(1428,1482885),(1429,1062946280425365637),(1430,990912325283455116),(1431,486444290798067732),(1432,1507509),(1433,50583239335955),(1434,3837377677625947004933),(1435,414377900465627161),(1436,109960961777736),(1437,3837359656632314044433),(1438,140754468946125),(1439,12349530293),(1440,1144053408405110880),(1441,6494019602855209246818),(1443,139103052759124),(1444,973048679308345234545711300612),(1445,6644228134),(1446,125355600715860),(1447,74357424408491479600349384),(1448,1482921),(1449,1941722),(1450,1108004270019068039),(1451,3837377660033761067016),(1452,1482789),(1453,9445881513402145972425),(1454,17181941996),(1455,1053968771273293926),(1456,77379554490086765215948960),(1457,12953493657),(1458,12953493673),(1459,125357748199465),(1460,12282405017),(1461,56628540153878),(1462,1012664271464551554390421651462),(1463,1053965472738410592),(1464,1876149),(1465,572024230805086315),(1466,8032148676692631395262363811283010),(1467,3726656680787848798233),(1468,9224480046622352752787),(1469,1139548160517693597),(1470,9076843046385531412643),(1471,1062977070778040453),(1472,1053967671761666148),(1475,7231884875401660670085),(1479,2109623164542644871220977918410760),(1482,5132014190834128984113905482662021),(1484,905324140952756358),(1485,87971467518092),(1488,1139537714687344840),(1489,436900847075991583),(1490,414377900465790981),(1492,3837377681477190885412),(1495,9335178528212838318237),(1496,139100033466508),(1499,16980590685),(1500,1139537714687484104),(1501,980472087565765057750176497670),(1502,1139548160182231240),(1510,4686004472810408943686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d438e80b707a5 0x222430f819b038e 0x57452282a70c22 0x1ffc2778a9b0616) (w 0x1f6c36c87ad0fe2 0x39c07d832f036a 0x19c00582d5109a 0x6d603a8b9481cf)) (q (w 0x2c16a828101cd 0x19b421f866a81cf 0xd342e185c514de 0x2bbc5e6889f0772) (w 0x13ec26b422d8802 0x17ac0e883470a7a 0x15fc2be82b1080a 0x8b43bc845b14ca))) (q (q (w 0xfea197c359098a 0x38c53842bd857a 0xcba1adc2b10566 0x100421180670016) (w 0x213416a40e781ce 0x193c0f2432f8016 0x2d2c33d85e70482 0x10f42bd8493092a)) (q (w 0x12e45d484b5074a 0x13b45468367865a 0x1cfc39c87430e92 0x1cd4033832f098a) (w 0x107c39e800b05aa 0xb5414080e70e8a 0xd64211432f8016 0x1d0c1978401045a)))) (q (q (q (w 0x39e03384c501ce 0x12415f892f0ead 0x1512197c10f0502 0x17ac2e182b103b2) (w 0xf4e22d889f1186 0xf4a104c0a10411 0x2f341a6866f0d3a 0x108c3c9835907a7)) (q (w 0x1db439b8791065e 0xb5403384c501ce 0x14dc5ae40678016 0x18dc046860681cf) (w 0x50c2a180e90c66 0x2dac410827b04fa 0x2360ee8841127a 0x2ef20a6c2810299))) (q (q (w 0x6a197c84d0b2a 0x12449783e5857e 0x12d21f3c4230502 0x534153848f0336) (w 0x2d2c201440b8502 0x774274893d16d6 0x100c27d88088807 0x28e4482440d8e8e)) (q (w 0x173420dc6cf0876 0x134c0c9824c88bb 0x14645bd424d89b2 0x123c25184b316de) (w 0xa9c558819b049a 0x118a24bc2810b9a 0x94c2f3850d0666 0x15fc4c884b504aa))))) (q (q (q (q (w 0x118e1588b4b0416 0x2dbc19fc127067d 0x66c23181d1155a 0xa042e682a71562) (w 0x100c40486dd0f62 0x201c24b8347080a 0x100c40483df08ba 0x125e3be87470f2a)) (q (w 0x118e15884631185 0x12d407183351061 0x15fc2bd85c30566 0x12662f585e708c2) (w 0xccc48283a50971 0xab42c3850f070a 0x10144a484610bc6 0x126429e84d7068e))) (q (q (w 0x118c0e881d903aa 0xa9c0cd841b100e 0x1f7c24b858f0b12 0x20241ef86dd0f62) (w 0x10343a387950806 0x2c3be841f0ffa 0x24ac0cd8462855b 0xf9c156880a881b)) (q (w 0x1fcc16a8111021e 0x2692156c0670016 0x100c40482ad14ae 0xb541f3841f0ffa) (w 0x2c3be8747021e 0x157c5bf406780ce 0x8944af85170686 0x21ac55889d9093e)))) (q (q (q (w 0x1dfc2e685290d9e 0x1dcc427878313ae 0x1af43b787750ef2 0x4074410f8ea2) (w 0x187c30882c10c6a 0x10ec156caf314a6 0x17344fb81d903aa 0x1d9c3e887bb12d2)) (q (w 0xf9e05886e50fce 0x275c407446181f6 0x1ee43f387670fa2 0x2052231c0b10dca) (w 0x3ec23184610162 0x2c08784230802 0x2c43fb4461909e 0x1004087884f08c2))) (q (q (w 0x2c600580fb0846 0x75e3bd81d70f01 0x8b20cbc1971001 0xe6c1fc446182a2) (w 0x2a0c4e8847f092f 0x1fda260c1650c4e 0x107c0cb846102a2 0x2c07d80b106b2)) (q (w 0x1e0c05e877e8163 0x1dd43b984f313ae 0x65e3a886bd0ede 0x2ac429e85c10bcd) (w 0x74427a8ba109aa 0x2ac2287c49d12d2 0x2c45d0855f8b9a 0x275c3a08b808ac3)))))) (q (q (q (q (q (w 0x10ec2238a41147e 0x162e2e68a8f1562 0x290451f89d71701 0x14c42ee843b088e) (w 0x17342c58ab1155a 0x9d44b48a3d03a2 0x183431780d48b17 0x67c0d383e30b3f)) (q (w 0xcb45d488f907f2 0x29940cd82b88b7f 0x170450d88ef0baf 0x14c44dd8a8f0aca) (w 0x1d943ad87550d72 0x179c4ef83b48acb 0x1b3c2c885c114ca 0x1d942df843b0aca))) (q (q (w 0x15842c586b90eaa 0x65c21185bb01f6 0x29c22b2c00b0162 0x34c21d825514a6) (w 0x2474367801f0196 0x143c3e785cd034a 0x1e7c3e287bb12d2 0x3ec2b287590d96)) (q (w 0x2c40cb84230b76 0x52c18145658016 0x185614780488297 0x242c26c80330642) (w 0x127429684f51116 0x7444eb892f1022 0x28f43de87e901b2 0x9d43e987bb12d2)))) (q (q (q (w 0x108c2b287690b76 0x159600580b1032e 0x15ec18e89e91491 0x32c069843f087a) (w 0xcb448e8ba9096a 0x170c1f7462f834a 0x29c40c48ad708be 0x34c12a83070c0e)) (q (w 0x69448e801f0196 0x115452383b48c83 0xac415788c301b2 0x1d6428787d28c87) (w 0x65c2b28b6709e6 0x2c421185bb0016 0x2a0c23d85e88acb 0xd8c10183c9061a))) (q (q (w 0x2bcc529884706ca 0x80c23e830c88f7 0x1b5a1b2c36506c6 0x2e406b801d0c2a) (w 0x7542b087f5123a 0x1eec4b487f901b2 0x1d7c36a87a9125e 0x3ec21185650ef2)) (q (w 0x27844e745618016 0x173424e85370d9e 0x159432087fe8acb 0x7fc4b481d903aa) (w 0x1f6c36c87ad1006 0x3ec11687610ef6 0x15961ac84c50016 0x15921e0c3c10699))))) (q (q (q (q (w 0x5941ab4615883e 0x20741f781d90c83 0x29942e185c512d2 0x1ea43eb87f108b6) (w 0x107c30a87790ebe 0x2c4262856106b2 0x14f44c040b18016 0x7445de85c10bce)) (q (w 0x25b43cc849d12d2 0x1e2c27989d70f2e 0x1e1c3c686c10f22 0x108c2dd879b0ac3) (w 0x1e4a30ac96d0f32 0x18541ac841f07a6 0x1db43a9879112da 0x122058c00b0162))) (q (q (w 0x2cc4058404981de 0xa3c02440b180ce 0x1204051847e8093 0x10ec369879a8147) (w 0x1856598875287a7 0x1d2c0f081e30559 0x1b3c21d844f1742 0x1d0c39b86b50e7e)) (q (w 0x66c47246458e7a 0x113c2238ba913ca 0x8843d3464f8876 0x49c186809704a2) (w 0x4dc09a815702d6 0x2403a864f1272 0x13b439b80490d4e 0x1914327c749125e)))) (q (q (q (w 0x3ec211873d0802 0x1ccc3dd89690e86 0x199e2e6800b0e6a 0x107c3a2823b0459) (w 0x199c33ac74306b2 0xd9a333c00b0162 0x13b4196868d90fa 0xacc32287490d97)) (q (w 0x66c13985950562 0x3ec33382a90546 0x1cd439c873f00ce 0x108c200873d0e86) (w 0x1d3400580b10cea 0x124c4e940b18162 0x10b45244667892a 0x15ec5328987074a))) (q (q (w 0x265448e84b50196 0x2ef440381a5065a 0x24bc024801b003a 0x13cc04688090b9a) (w 0x1ec43ef84010f9a 0x2c3be86dd0fe6 0x108c216c0fb0f2a 0x95446382108ceb)) (q (w 0x69448e80d306b6 0x39420d89a5100e 0x173433a841f0ffa 0x9d44b687bb1012) (w 0x1f7c0338b310ec6 0x1df43a387f30f62 0x202c05887950016 0x5944ed40678162))))))) (q (q (q (q (q (q (w 0x1ea058c1d906ae 0x2c38b407b8372 0x25b4122872c8ceb 0x1c9c20f8715048b) (w 0x1c92381c6750b9a 0x1004211835908c2 0x2c07d87030e83 0x17042eb82a68e07)) (q (w 0x16fc21d86cf0b2a 0x1ac4148832f0e56 0x13cc392871b0e42 0x1c0c33a80fb0e3e) (w 0x13cc046872d083e 0x1ac4390871b0e3e 0xcbe20f867501f6 0xaba2ebca3f0f51))) (q (q (w 0x179a33ac03b007a 0xcbc39347039296 0x17141f7432f80ce 0xcba3d7ca650b86) (w 0x19c00580fb0e82 0x2db2197c0670e5e 0xcbc389474182ba 0xf24145432f80ce)) (q (w 0x11fc2e185c50562 0x17a449e88c30bd6 0x19c19787188517 0xfe41ee840a865f) (w 0x102e2e686cf0876 0x19e033832f0e51 0x2bbc20289db0bd5 0x29942be85c30b8a)))) (q (q (q (w 0x65c087432f88b6 0x1302087c7350ef2 0x17142a183ef02ba 0x17a42f5857d0b86) (w 0xc341288bb0832f 0x47c04b81570442 0x18403a8ab915c6 0x24bc08780490ee2)) (q (w 0x2c35f806705aa 0x13062c78af687df 0x1ec3bf832d03e9 0x1f661408049054e) (w 0xa04024807b054d 0xd1c26082a680f7 0x1dfc15c83b50336 0x13cc3ec845500f6))) (q (q (w 0x1dd43b786bd0ee6 0x1f66005877b0ef2 0x181434bc6970a35 0x17744ec850b0fbb) (w 0x234c43e85190666 0xa042e682a70336 0x208622c87750ede 0x234c43e83330fb9)) (q (w 0x1ec410877e906b 0x1dd43b786bd032e 0x208a03dc3590016 0x16ec27b849d049a) (w 0x293c1c2477586a2 0xa9c0fa819b0666 0x17ac2e185c50502 0x7d6277876f0bd2))))) (q (q (q (q (w 0xa9c2cb84fb0499 0x7d422a84c10822 0x16ec1a887750efe 0xfbc3ec807b0f02) (w 0x1dec3bc873500ce 0x1e0c00587170016 0x1594087407b8016 0x2c3bc873503ae)) (q (w 0x2ebc3bf410f81f6 0x5440fa83590f02 0x1e0c2e6845b08c2 0x1ec200810f0ef2) (w 0x2c07d87350e2e 0x13cc5d083e680f7 0x16ec287410f8802 0x43a0ebc7590fa2))) (q (q (w 0x10040e281d70abe 0x1b1403080ac821f 0x43c3ba892f0092 0x3ec20081c50016) (w 0x16ec3ba850e815b 0x71405687f70ebe 0x2b6200800b01f6 0x1d543b28bb70b7d)) (q (w 0x19d400580fb0b16 0x117c3d7410f96ce 0x34c12a830714e2 0x69448e801f0196) (w 0x1d643e781ff12d2 0x75e33a879f0f8a 0x179c1b281d111cd 0x170419685bf0c86)))) (q (q (q (w 0x1d543b285910b26 0x16ec0eb858b021e 0x3ec200800b08c6 0x1ec0568b670cea) (w 0x29e400e86d6821f 0x24740ea80b901ae 0x1fdc58a89690092 0x7143d4875f0fea)) (q (w 0x35e33a80fb0802 0x2b603d80ad021e 0x1b14087c0610235 0x2c54024892f01b2) (w 0x10d443f41f58ece 0x14f44d8436592ee 0x15fc46185e708aa 0x16ec15782b303a2))) (q (q (w 0x17ac4bf82b087cf 0x21fc22a85971186 0xd441f380d912ee 0x71405681f50b76) (w 0x2c16a806701f6 0x3a2056c07b0802 0x32c0698b490c66 0x127c411819b10ee)) (q (w 0x1d2c52989e503c2 0x238421d844f088e 0x1ad420086cf0c8a 0xfbe4b481d10e86) (w 0x1cf4497810f0d4d 0x12406c83ef0c9e 0x1d0c3998b150b9a 0xb5403380fb015a)))))) (q (q (q (q (q (w 0x4b2056c07b0016 0x46403a81cb02d6 0x36449780490dfa 0xb543b48b150dd6) (w 0x19d43178810821f 0xfbe5b381d70ed2 0xf9c06c81d310a1 0xfbc0fa85bb06a2)) (q (w 0x3ec20081c500ce 0xb54033810f01ae 0x1d34056807b0016 0x10fc1c240ad815a) (w 0x17ac2e185c501af 0x1f4422d889f06be 0x2bbc42788010fce 0x143c2c48bae821f))) (q (q (w 0x25b44b481d9021e 0xa2a087c67503fe 0x116c0e9c5cd176e 0x2bbc08787610eb2) (w 0x11840e28800821f 0x2c07d83590aca 0x2074320832e83eb 0x18bc0ec87ff08b6)) (q (w 0x7fe33a896d12d2 0x116c44f81510529 0x7fc3b087650b7e 0x7d40878b6703ae) (w 0x19d4577800b01f6 0x2c2087c07b015a 0x25a42f585c30b8a 0x2074550889f02a2)))) (q (q (q (w 0x2bbc3f8875f08b6 0x287c583832e8163 0x2c4087880308b6 0x2c16a806701f6) (w 0xc32058c0ad00f6 0x4641ad815704aa 0x9d458a80d901ca 0x17ac12080d6821f)) (q (w 0x170c2e28969073a 0x116c11d822d14ca 0x1ce43a187450e66 0x1ec00580ad0162) (w 0x2c62e08bb6815b 0xa9c0dc81cd0d89 0x104c26080ef0233 0xd543e881d308aa))) (q (q (w 0x3ec20081c50f72 0xc8c02281e683a7 0xa9c0dc81cd0642 0x16ec0248281029a) (w 0x16145d241d7893a 0xab430f82b314ce 0x2e3a0f3c67515e6 0x11dc18682550406)) (q (w 0x75c0e941f588f2 0x124140811883a7 0x71403381d30eea 0x46600580fb0802) (w 0x146425987b50709 0xab421d843f0bba 0xacc1de8a4f03aa 0x15ec2e185c50562))))) (q (q (q (q (w 0x71453288c30bd6 0x71c35541d38cea 0x2d9c33a82b91112 0x1ed20ffc3bb0336) (w 0x74c0ff8319076a 0x12414082a70336 0x2d9c20080fb0b9a 0x7540fa81e683a7)) (q (w 0x1a820f3c3bb03b2 0xa041538889038e 0x1b120e9c1d30092 0xf9a0ffc889038e) (w 0xd441b2820381b2 0x12414082a703fe 0x7fe07d8401038a 0x80e1a8820312ed))) (q (q (w 0x19c08c81ff03a5 0x79a08cc07b015a 0x74e0ec81f5147e 0x7431880b901a9) (w 0xcb437e89d107fa 0xd943e9892f0516 0x15f42e182b301b2 0x1ef43f488151022)) (q (w 0x10040e28a651186 0xa9c593862283cf 0x104c31b83471676 0x9f406c85e701d2) (w 0x74c15882af0afe 0xeec22a86750802 0x7145b387d308be 0x80c40a41d38802)))) (q (q (q (w 0xa040f3845503a6 0x10040e282910092 0xaca0e9cb7101f6 0x79e139859b128e) (w 0x1ec033811903a5 0x7143fb4119815a 0x177421d828a83a7 0x12cc1b285190f92)) (q (w 0x17a4159857b01b2 0x7fe2e687a91186 0x12d428683a31389 0x160c4c881d90bce) (w 0xa2e15982af0afe 0xcac4e28a831085 0xac40ec81f508f6 0x1434553429588be))) (q (q (w 0x9f44c885e7096a 0xab62bf858304f6 0x2bcc20a83dd0529 0xacc0ec81f501b2) (w 0x115420082ad0562 0x80c3e4845f08b2 0xa9c0cd81ff08aa 0x1f5c3d486d50502)) (q (w 0x2d343fa85bb098a 0x10040e9806703ae 0x1ec08c87f901f6 0x69c1e64119815a) (w 0x21c4019837883a7 0x104c1a384cc83eb 0x13940ee8b6b01b2 0x1d0433f41ff8922)))))))) (q (q (q (q (q (q (q (w 0x11fc24083f90736 0xac436782410876 0x17042be85c30b8a 0xa562f488c30bd6) (w 0xa9c0f3c58f03cd 0xa5422a8049021a 0x1ad439c873f00ce 0x1cf42768366821b)) (q (w 0x20d43a58365055b 0x36414082a70336 0x230c2e185c50566 0xabe39c873f0bd2) (w 0xcae2e185e30c51 0xcac2f3853f1069 0x116443e832d0666 0xab2195c49109c2))) (q (q (w 0x66c195874b0406 0xabc22a81e7054e 0x1cfc033810d0e92 0x4643a1874d0e72) (w 0xa52086c0ad00f6 0x46633a85eb077a 0x170c23080d70739 0xa562f585e90b8a)) (q (w 0x13bc0e980d70579 0xac40ec82950ffe 0x15ec2be85c30b8a 0x17a449e88c30bd6) (w 0x2dc38e40d795de 0x18dc44481c701d2 0x954129828b0c46 0x2bbc0cd82b9003e)))) (q (q (q (w 0x116c22f83bb0cea 0x116c3ff892b09de 0x2c07d8b7101ae 0x35e08680ad00f6) (w 0x12d452783a30709 0xa9c0a8819b0966 0x17145a687f50502 0x17ac5b8857b0b86)) (q (w 0x1ea43f8845b113e 0x43405680fb01ae 0x158c26b40ad8016 0x14f40e885db0bba) (w 0x17ac15883530876 0x15fc2e08359073a 0x1d34532874b045a 0x1d0c3a2845b0476))) (q (q (w 0x1ec005810d015a 0xd942308726815b 0x1cb406c824506b2 0x1c544b68b150b9a) (w 0x35e392800b01f6 0x1cb400587750179 0x1ec3898401038a 0xaf205ec0ad01f6)) (q (w 0x15ec2be81d3176e 0x13bc38d8a650b82 0x546196840a821b 0x43422a82030e3e) (w 0x16ec05e872b09de 0x3ec20081c50e5a 0x2b438980d70e4a 0x46205ec06700f6))))) (q (q (q (q (w 0x2f439380d788b6 0x2b4392871b00f6 0x20a203dc0ad0e5e 0x29ac15840ad814a) (w 0x43611e823f017b 0x1b3c21d8a530145 0x170415882b303b2 0x1e342f488c30f36)) (q (w 0x16ec2b041198d82 0x11544b687990406 0x1d4a0e2c45b0f26 0x1240f381c501e2) (w 0x1db422a845b0f26 0x3ec08c879b0016 0x3c638c800b0eda 0x15843c581510ea5))) (q (q (w 0x13bc3c985bb06ca 0xacc06c893d0f32 0x4663c8879b1186 0x39430989d10145) (w 0x7640ea811901c6 0x170c15882b303a6 0x1e342f488c30af6 0x13bc3c886c10f0e)) (q (w 0x1d4c205879a8233 0x16ec3c5862f065a 0x1e4c0ff87990406 0x13bc08c845508b6) (w 0x1b0407d80f10f2e 0x19c3c8800b0eda 0x3a03dc07b0e6e 0x113c03a81cb11ca)))) (q (q (q (w 0x3c62e689f7088e 0xa3c0928b05002d 0x1dc22380168233 0x8840a5812f0262) (w 0xa3c09282e1044a 0x25142f5414b8b9a 0x1b120a8c969179a 0x17620e2c92f01e2)) (q (w 0x79e2ed8b3d15a2 0xd2095c14f0255 0x32c4de414f80c2 0xf7c1f180e883ff) (w 0x9160e383948477 0xe1435283cb0c4d 0x904263828b8a8a 0x207420285eb0906))) (q (q (w 0x15f42e185c50562 0xa5622d8a650afe 0x1eea095c12b05c1 0x164c5de42ad9286) (w 0xc84061811a855f 0x93401981b706da 0xabc27b8a3b1116 0x16342cb80670a6e)) (q (w 0x25b4404829105aa 0x1ec005877d0e8e 0x1ff41b2842c8187 0x1ca458a810f01b2) (w 0x201c0d2887701a6 0x1ec43ef80670186 0x25b4404829105aa 0x1df43a387950fe6)))))) (q (q (q (q (q (w 0x232061c07b0016 0x1ca2046c4e90806 0x106c3fe411b83ae 0xf9208dc7f30236) (w 0x75e2cd83eb1112 0xcb429e893b0f99 0x7440ea89050932 0xa9c206843b0336)) (q (w 0x26940eb87fd0d9e 0x234404811b100e 0x1df43a387950fe6 0x1f7c3d886dd0016) (w 0x16342cd859701f6 0x1ec06187630b26 0x1dd421687288187 0x1d1c3ca808d1012))) (q (q (w 0x1ec436e800b0efa 0x46e03d80fb0fbe 0x202408d845d0ff9 0x1d1c3ca87f3011a) (w 0x1ec436e800b0efa 0x46e03d80fb0fbe 0x3643fe887f0859 0x34c3948b15021e)) (q (w 0x46c40381a510ee 0x2024033829105aa 0x1d1c3ca87f3011a 0x1ec436e800b0efa) (w 0x30c03d80fb0fbe 0x24ac0a5867280cf 0x1ec00587291112 0x202c03d80670ec6)))) (q (q (q (w 0x147c5b7406780f6 0x30e1688b3080f7 0x96c591410f8ea2 0x42408889090237) (w 0x5ac08d809683af 0x23944ec81371272 0x52c3b881bd00ea 0x1afc0338717125e)) (q (w 0x13b434642af8016 0x5442638798857b 0x54622d89690bd6 0x17ac0a884c71151) (w 0x2a2a197c45b12d2 0x2b424243538a06 0x77c3118165061a 0x3a431986371692))) (q (q (w 0xd4c21d8a4114a6 0x7f414e80d30196 0x2a7458a867504ea 0xa4160863286ab) (w 0x7fc52983ff01d2 0x19d414b83530876 0x6b432486368583 0x29b406980cb01d2)) (q (w 0xd540c682c10536 0x7f42558537037e 0xb0654e8b1504ea 0xd3c30888c71249) (w 0x181c33881df03c2 0x3a431986370c6a 0x95c32c89d0869f 0x294c532830d0b86))))) (q (q (q (q (w 0x1fc03c845f02ba 0x1ed20aec675069e 0x57418b831d096a 0x17c0de8216869f) (w 0x24bc0a586ab06ab 0x137c276872b04ca 0x7440fe80fb069e 0x44445f8908869f)) (q (w 0x1a8402f81bd036a 0x1c7c497814b1672 0xef41dd85ea86bf 0x32c1a7835e872b) (w 0x100413a829d01a6 0x74458a80d9083e 0x6b21a7c395153a 0x57400384ed0c96))) (q (q (w 0x5760c683950cea 0x1cac497814b0d55 0xd8a0d6c01d0352 0x13b414b830b08fa) (w 0xc5c3da8a3f13fe 0x2e1c355439d8632 0xc9c196872b125e 0x2dc06583e307fa)) (q (w 0x7f407d839d02ba 0xd7c0cd8a9d162a 0x744160834f035a 0x3ec58a8a9d01b2) (w 0x100415780670016 0x96c488415d883e 0x96e08889090682 0xcfa06bc0d70581)))) (q (q (q (w 0xcec10c87ab0222 0x1d401a88e506de 0x24bc0a5871d037a 0x16ba088c06b0e4e) (w 0xa54116881d02ca 0x232c06982198222 0xe54577835904ea 0x8621a7ca9d03a2)) (q (w 0x35c1a78877035a 0x2bbc54e839503a2 0x9d4465800b01f6 0x5742118359055e) (w 0x127c53940d780ce 0x111c22789b302bb 0x86629b81bf06a6 0xcb45d486670969))) (q (q (w 0x1c6410c879709da 0x1e3414e80d30196 0x1c621a7c6c10f0e 0x170c4e8435f8432) (w 0x1fc03c8a5315ae 0x1834303863701d2 0x32c52a436f8c26 0xe8e1328238873b)) (q (w 0x6a41ce836f0f75 0xd7c3cb832d0342 0x100420f878b069e 0x1e3413a806701f6) (w 0x2f321afc6c10f0e 0xd7c2118793065e 0x35e157806701ae 0xd4004825b0369))))))) (q (q (q (q (q (q (w 0x96e0de805f00ea 0x1ecc1afc157067d 0x107c088833b052a 0x3c401a88e504b6) (w 0x1b5c02f81bd00ea 0x744392892f0296 0x1f5c58a8a9d01b2 0x2c06b86d50f52)) (q (w 0x1c0a06bc2af00ce 0x188c06a8241004e 0x3a431986370c4a 0x188a088c3950172) (w 0x8ec2f386370482 0xe5408883fb0afa 0x116c0f8822c8223 0x113c0ae89b883e3))) (q (q (w 0x14dc0df8353088e 0x24bc0a5873a82bb 0x6d4084825a876b 0xaf40cd83b500be) (w 0x2c0ae8765065a 0xabc1ca806703fa 0x107c06b87590eaa 0x19c06180d70e2a)) (q (w 0x7c406187608213 0x19c084842306b2 0x1d5a084c2af01ae 0x1d4c1508857077e) (w 0x215c12541b590c6 0x1d7c12dc2d10497 0x35e03380d70212 0x21da084c0d31139)))) (q (q (q (w 0x12120d6c0d3035a 0xaf60b2830d014a 0xdbc31b81df0c46 0x28fc0ff8a5301d2) (w 0xe5454e8b150cea 0x164c2e082ac877f 0xefc21d89790d9e 0x2c07d82c1035a)) (q (w 0x100415780d700ce 0xc341048256855b 0xe544e886590e82 0xd5e12083568413) (w 0x2f342f581650692 0x116c14a81f1103a 0x24421e5c3950cea 0x49c186800f04a2))) (q (q (w 0x45c472813502ae 0x17c0de80750876 0xb040d6871d077e 0xf2c393892f0296) (w 0x2a7406c82ad15de 0x19c00580fb162a 0x266a0d6c2af01ae 0x77e1b780e903be)) (q (w 0x2b2156c4ff1191 0x8fc05642c1847a 0x2e8a056c30d090a 0xcd42cf43bf88be) (w 0x161413d83fb07f2 0xac408882b2879b 0x80e10187668223 0xf2e22d83cb1509))))) (q (q (q (q (w 0x12121f2c15d0e29 0x442160c30d0582 0xf32088c2bd077e 0xf943b2811104fa) (w 0x161a1f2c7550d72 0x170c2498a651176 0x1fc22f820887cf 0x17ac120820887df)) (q (w 0x115419582028413 0xff419687590412 0x1400080b90356 0x19341f780e90476) (w 0x3641f389d10c72 0x1d5435c82b10566 0xb92000c7610eb6 0xed4185801d0cc6))) (q (q (w 0x9ec13e88c308f2 0x1c540ae87650002 0xf2c1f2843b12f2 0x3ec0d686b90eaa) (w 0x35c03381fd0016 0xc5c4824001855e 0x1633a81110796 0x600080c300cd)) (q (w 0xd3c3cc82ad0f15 0x74413a818d03c2 0xb8c33289d08223 0xa6c25685870b86) (w 0xf8c0ff839d10ee 0x1e5c084836f0196 0x1e1c3c687190432 0x1e4c08882750d82)))) (q (q (q (w 0x3644b4806701f6 0x6340f241118f76 0x27443cb865306ce 0x137c3cc80a309f2) (w 0x131c2e182410f16 0x3942f5832f02a2 0x44422d8bcd113e 0x7f407d89690f76)) (q (w 0x1b043c3878d00ce 0x4462768ba88147 0xd020a8c4e1122d 0x6b603a80351552) (w 0x415780d70145 0x60338001036a 0xc3404b82511645 0x45c051c15702d6))) (q (q (w 0x17c0de80750512 0x12449786d70012 0x1d7c58a80d90e4a 0xd5a0dac25b0fe2) (w 0x2a7455085eb098e 0x1eec14a80e502ca 0x1ea436a800b0ebe 0x1e440da845b0fae)) (q (w 0x19c15780d70002 0x6000806704b6 0x35e0938447070d 0x1bf20b2c1bd06e1) (w 0x5940dac049125e 0x7c440141658e5e 0x5920f8c42306b2 0x17c03a81bd03ae)))))) (q (q (q (q (q (w 0x1cbc0f881b50012 0x75e061876882cb 0xe8a0b2c1650f05 0xdc20f8c075037a) (w 0x1d40de82890146 0x1bac0da80d900be 0x1e0c0eb872f162a 0x2bbc1e588028147)) (q (w 0x1e6c0b287830146 0x1fe400080670016 0x89411a40018002 0x59619f89b88147) (w 0xa920dac49f163d 0x3c40d641d7850a 0x24bc00d805f037a 0x403387290296))) (q (q (w 0x111c09a41ad8016 0xd419d8b6f024e 0x6c0de807511ca 0x19c035814b125e) (w 0x6b439480010016 0x6000880b0002 0x204c5de896d102d 0x107c3ea84f313ae)) (q (w 0x17343f687c10dda 0x20343fd800b0f0a 0x25b43c240678002 0xd6c12a801e835b) (w 0x204c0d2881d04ea 0x52c354801d01e2 0x1f0437680fb125e 0x1e7439887850fda)))) (q (q (q (w 0x20142118359003b 0x203400587fb00ce 0x3643dd401f8002 0x13bc4eb87d506ca) (w 0x12435480f11026 0x1fb43e086ed125e 0x204a033c80d0e62 0x1aa427989d701e2)) (q (w 0x2014497814b003a 0x6b440b801f00ce 0x1f0437687fb0e62 0x1d3c40687850fda) (w 0x2c0200ec00b0002 0x1d447280d71552 0x24bc0a586a9037a 0x28411e838e803f))) (q (q (w 0x19e184830b12d2 0x4005801f0e61 0x144538400b803a 0x71c08c86a8803b) (w 0x2224223844f1256 0x1734005876b0d9e 0x206400087310002 0x2e403340018002)) (q (w 0x226a005c0250f76 0x1f1c59b81a3033a 0x1abc36b801f9312 0x1b3c22784470232) (w 0x14649785cd01e2 0x7e385801f0fe9 0x292456280cb0e09 0x263c25c84b3004e))))) (q (q (q (q (w 0x2dca033c4ef034a 0x403387dd0b86 0x1c140b1848481af 0x676199839b0297) (w 0x16041cf83f90295 0x35c0ce84b50972 0x14400f81a509de 0x17a206bc001077e)) (q (w 0x1ab20a5c5c508b2 0x67601d86d50f8e 0x67452085d701ad 0x1bea06bc0010296) (w 0xc6c18b87a911e2 0x80e21d86d2835b 0x1de206bc2ab01ae 0x14400f86f716ee))) (q (q (w 0x2ef44b88a3a803f 0x4640e286d70d5e 0x1b3c29b844f088e 0x14649785cd01e2) (w 0x1fd45998b1910ed 0x7160d6870b056e 0x29c406680d30e09 0x1440e2891d0172)) (q (w 0x25b415e81d90c22 0x67400f8a9d162a 0x7e1df8a41035a 0x1464c48b191775) (w 0x406b8203003d 0xefc5998050803f 0x17340278bb702c6 0x1c9439081631246)))) (q (q (q (w 0x6b40ce801f0de2 0x3444ae401f8002 0x1a9c3578503037e 0x24bc07885370232) (w 0x1734367844f088e 0x149c112895a80a3 0x111c08c8a210d5e 0x1b3c49785cd089e)) (q (w 0x35e2e680010de6 0x684319865d066d 0x226c50480eb06c2 0x1214010890f07fe) (w 0x1f1c0688989166e 0x7fc06b81631246 0x149c11a40d7877e 0x113c22387b30f6e))) (q (q (w 0x8262988836838b 0x98c03981c50d9d 0x35c3a182f910be 0x35e2e6801f05f6) (w 0x8444d81a10efd 0x1f1c4c48b3700a2 0x1bdc3bc81631246 0x41df801f01ae)) (q (w 0x1c2c08481de81af 0xb020e2c2751482 0x7120efc3bf1482 0x1c140ff83cb00a2) (w 0x2c5415e81df02c6 0xefc06b82ab153a 0x7c00081ad033a 0x1e44f7809a80a3))))))))) (q (q (q (q (q (q (q (q (w 0x181c30c863300b2 0x9e430588f1066a 0x19aa03cc58504ee 0x12b430c85870b86) (w 0x35e30588f100b2 0x35c2be8ad51135 0x280c3e38923118e 0xa740d0810902c6)) (q (w 0x1f1c491807901a2 0x2f344ee40d782c6 0xcdc1b0835d0906 0x181c30186330cd2) (w 0x9dc13c88f10046 0x14dc1a941c58b0a 0x80c02841df837e 0x22c42d4872c80a3))) (q (q (w 0x1154393871f1096 0xf742be809f06c2 0x120448783ff0042 0xefc4c48b37090a) (w 0x3440b189230e42 0x86639287c701b2 0x8d60c6823d11c5 0x21dc18688c70212)) (q (w 0x1cac06b8275153a 0x86421d843f03be 0x248c3e380d10312 0x1c94389872102c6) (w 0x67400f80510de2 0x119200fc001035a 0x182434885e913e6 0x1cc51688070342)))) (q (q (q (w 0x438482fb0fd6 0x1ca436f86dd0f62 0x63434740518336 0x2a7458a80dd14ca) (w 0xf8401480510efa 0x2cdc48783ff0afa 0x1b743d88b331312 0x146000870901a2)) (q (w 0x63608382130619 0x1fcc2e68bb700a1 0x2b42f3401f803e 0x181c30c805880a3) (w 0x161413b82790c16 0x12c4688b7480b3 0x15fc0e2807900ce 0x21dc4c4829d087e))) (q (q (w 0x278c0b1810711fe 0x15f4028404b81a2 0x58c59b83bf00cf 0x1fac039812c80f3) (w 0x35c40886eb05f6 0x2b1c1038079087e 0x41c3f486e90f7a 0x66c06889e302c6)) (q (w 0x1ba43f4804b0f06 0x231c11a40798f7a 0x8403c82b1158e 0x23fc083804b0526) (w 0x1ef437487e902c6 0x1c3c39780d11016 0x1c3a025c01f0002 0x4025880b1072))))) (q (q (q (q (w 0x7e00f87f9003e 0x2cb2025c33307fd 0x8941184079888e 0x1a2422040d78a4e) (w 0x2ee446e419d8c12 0x77e2e681e6838b 0x84e3f58269106d 0x248c0808023119d)) (q (w 0x227c478845f08f2 0x161413b82791186 0x262414e88770afe 0x1e5406886c10f0e) (w 0x7c3c880010df2 0x113c22389b28433 0x8ee0d08830846b 0x1e3428581b50f2e))) (q (q (w 0xc9c0cd86c10f0e 0x197c171423d8052 0x1b3c11e82348513 0xffc59987190b9a) (w 0x1be43ca80d113c6 0x1e4410c83d30002 0x14d42ee4219803e 0x7c10c879a847b)) (q (w 0x9cc00286f6803f 0x1bd415482a7058a 0x1bcc0e182198de6 0x72450542938dea) (w 0xa6e00081fd052b 0x1bc20cbc32b032d 0xf442428a2106be 0x1aba152c1b3078e)))) (q (q (q (w 0x3de2dd8b7d01ee 0xb6c12685990545 0xd4415280f781ee 0x13ec3838aaf0b76) (w 0x1bfc0cb870d045a 0x1ab437d87011752 0x13bc0fe87091416 0xa96000829b0e16)) (q (w 0xae425a857b0bd1 0x51c0c542ad865a 0x6cc09a813707b2 0x16ec1a880f7005e) (w 0x1c3411684fb0e0e 0x1bc415686ff032e 0x1c2c27782a50876 0x1bec3808a0b0536))) (q (q (w 0x7f400087090d5a 0x3de000801f0dea 0xb1437b83cd0009 0x1abc05b82850546) (w 0x86438581b10382 0x1ab437d86f50526 0x70c1a940058de6 0x2bf42f441478a52)) (q (w 0x62e469832b0a32 0xd4402e80c10291 0x1b2c38386ff0b76 0x215c16286f70796) (w 0x1c2437d8701050a 0x1aba02ec0010de6 0x1bfa060c1b10382 0x7442ac870709b6)))))) (q (q (q (q (q (w 0xac42ed83cb0d96 0xb1413985950dee 0x30415482a710ca 0x1c2c0c5870d00ba) (w 0x1421d86f1028e 0x1c2437a86fb0e02 0x7c07b80010de6 0x188c33082e4800b)) (q (w 0x29fc15e825300bb 0xefc3ad86b90616 0x1d8c002820302c6 0x5743b240c1803e) (w 0x24d207bc2030222 0x26e42f388d70afa 0x15ac22784470a7a 0x51e28385290da6))) (q (q (w 0x26e20aec4470f1d 0x2abc2e6815d1562 0x51c3b2832b0ece 0x115422d83c70ec2) (w 0x1d6c3aa8481090a 0x1d8c18682510e66 0x58c07b87590406 0x1d8c00280c10e66)) (q (w 0x30600f8715003e 0x280c50683bf00b9 0xc3412a82531072 0x2c42f440f782c6) (w 0x2b341fb83688163 0x2c423b805309e6 0x51e00f800501ee 0xf3c341862b05c9)))) (q (q (q (w 0x295c5a7418b8906 0x20f20cbc4290f96 0x164c2c481970a02 0x1720cbc6cf0b22) (w 0x51c0c581b388be 0x94c12a80f7087e 0x283400f8839061a 0x3de00281631406)) (q (w 0x19ac30e85c30a81 0x51e1e786830d02 0x171417286650cfd 0x2b42f3818b8b86) (w 0x1cfc24283c9077e 0x412056c7390d6a 0x105441480d9118e 0x25e42f38593047e))) (q (q (w 0x1ad439f818b0d9e 0x116c3a2830d0e72 0x10fc058845508be 0xd6421480ad0876) (w 0x3dc185801f0002 0x15aa056c00502c6 0x14f43a485290a02 0x15f42c085e7096e)) (q (w 0x51c1cd839f07f2 0xefc24282bd078e 0x62439c86b50e7e 0x80e39e830d04a2) (w 0x8660c58a111051 0x8b639c86b50e7e 0x164c19588b10e95 0x414367874901b2))))) (q (q (q (q (w 0x1d1411688c7032e 0x2c422a845f08b6 0x1cf4101843b087e 0x1ce4185830d015a) (w 0x7c00080f70e7e 0x2b600281630182 0xc2c1868a3f0431 0x2bcc1df839503fa)) (q (w 0x2b400f84850792 0x2c60028163141a 0x51c1cd806707f1 0xefc0c48395147e) (w 0x7f415e8163090a 0x2b40588163141a 0x126c2c34005800a 0x182430780eb04f6))) (q (q (w 0x19e32f86610c6a 0x10ec36785951159 0x1606080ad000a 0x28fc2be84970315) (w 0x179c11f805c815b 0xc341ca830b015a 0x58c24283bf057a 0x2c65338a3680bb)) (q (w 0x2b5a075c3950431 0xe5451b80b10afe 0x2dbc08c824481ef 0x1b3c5588447054e) (w 0x1ca436f85cd125e 0x1406081478502 0x3063458920800b 0x1420c4c44f0479)))) (q (q (q (w 0x10fc0c54051877e 0x17a20cbc7bd00ba 0x28341ca81970366 0x29fc12a825302c6) (w 0x14387874d1072 0xb920d9c001003e 0x33c06483f300ce 0x3ac04e8107020a)) (q (w 0x227c2f4830d08be 0xc2c21f843d032e 0x7f43de87e900ba 0x14202ec163141a) (w 0x1c3a028c5e90776 0x7c00281b300ba 0x72c09640058002 0x19e0678a0680bb))) (q (q (w 0x4b612a825301ed 0x65e42685991079 0x120d9c03b1635 0x2d64002c5e1060a) (w 0xc601883428407 0x14210cc58507f1 0x117c075422d9242 0x8b421f818b0bd2)) (q (w 0x58c1868107118e 0x144056848481d7 0xe544ff80ea80a3 0x1faa056c1630616) (w 0x1d44298823900e6 0x1c54186812d04a2 0x1da4002819b00ce 0x58c3aa86bb0d72))))))) (q (q (q (q (q (q (w 0x400f82030dea 0x161a033c3050bc2 0xfcc0c781910316 0x33c0288391087e) (w 0x58c18580ad0192 0x1ae43aa875b00ce 0x400282030dea 0x162f08305003e)) (q (w 0x1dc2c983ed0231 0x4940a48af1018a 0x19e0dc84a080a3 0x7c3b181471015) (w 0x1618285e1000a 0x20a2056c15f0c3d 0x141c58640c5847e 0x141c43040eb80d6))) (q (q (w 0x4740f68824820f 0xc2c09e8166825b 0x4ec005413d948a 0x4642e980168017) (w 0x51e222844b0233 0x1cc3f785d50231 0x2bc4098814980ee 0x71c3628125028e)) (q (w 0x57e49782f31256 0x83a0c5c02911a1 0x51c098418f80a6 0x49439d4191824a) (w 0x24bc09b813100ea 0xc5c18e84b083db 0x8b60ac8a348407 0x57e140815f0e59)))) (q (q (q (w 0x2d211ec3ed1339 0x110c391423f80b6 0xa4e2e688ae848b 0x289214dcb1d0e29) (w 0x3c4d642a58892 0x17242e582a5002e 0x56405642ad9556 0xabe2988b5c815b)) (q (w 0x170c2e2857d0181 0x20cc00589508183 0xaca005cb150616 0x127444342b794ce) (w 0x24e12380928573 0x25a2123c5bd16f9 0x60457642bd835e 0xbce22389548583))) (q (q (w 0x25aa18bc5f716b5 0xfc4e6431b8b8e 0xcbe0d789268657 0x17219bc3b11511) (w 0xc74524405d8012 0xa4e2fd8292867f 0x100a156c5fb0559 0xef414543438b56)) (q (w 0xd3e27889d68517 0x225201cc03900b1 0x13b44ca40598bfa 0xae627c82b886a7) (w 0x50409f88c30565 0x27ac2bf82b2827f 0x6450241418276 0xf42664357801e))))) (q (q (q (q (w 0x13400e403f807e 0x18419e8b0c803b 0xcc18f404d8a02 0x242c25d824706b7) (w 0x45a123c49d09ea 0x5cc55e435d904a 0xd7e283888482e7 0x268a1b0c1af003d)) (q (w 0x289a1b2c0731092 0x2ec08043678b92 0x116c07040bb818e 0x78c0f088e2818f) (w 0x1c12070c2b10566 0x17841828001000a 0x17ec44b41e18b42 0xdbe2fd837283c7))) (q (q (w 0xdc600880090d5d 0x2d4c12e80a31451 0x4dc09381230896 0x64437e8075025e) (w 0x1bac397817b125e 0xdce38781e10147 0xa4e1b9829303c1 0x19540b4807f04ad)) (q (w 0x6840d486030c7e 0xc241858ab50142 0x5a6298856c80ff 0x176c12bc51f0489) (w 0x5921c3c5d9167a 0x11342ef8aff0a5e 0x17ec5b4871502f6 0xfd455183f882cb)))) (q (q (q (w 0xcb41a989cb0a32 0xd721c7c1a509de 0xddc095801101da 0x110c39182fb044a) (w 0xbe429882a50bbe 0x10840f185cd050e 0xd762fd838f055a 0x35c2ef83c30489)) (q (w 0x1ac403f40d7854a 0x17ec23a8b1d0e36 0xd4c14b8ac280ff 0xfd2122c32d09da) (w 0x10ec1ff83f9052e 0x1fc12285190bbe 0x17ec276832d073a 0x78c1af871280ff))) (q (q (w 0xd7403f82ad07ae 0xa4c1b981e102ca 0x17ec58e872a82cb 0x5960f0837302ca) (w 0x2914185814102cd 0x50633a83950b42 0x168404683190b61 0xc341288168811b)) (q (w 0x10841eb848b02ae 0x198a0b3c5fb055a 0x284c172819f04fa 0x7641298a4f0562) (w 0x10dc19441698cea 0xe5433a808d065a 0x1684277814102d2 0xa4c051836f02ce)))))) (q (q (q (q (q (w 0x115429e81e108ea 0x15120b3c5a10bd2 0x1c2c386a30926 0x293c0ea80cb07ea) (w 0x69454e891d0212 0x19d4046816704ea 0x78414980a306de 0x1e2d084ef072a)) (q (w 0x1c6c0b3c5fb1639 0x18ac0d282e482d3 0x1514199869b096a 0x171415881d9070a) (w 0x1c2bf857b0b86 0xe5433a808d0282 0x28c23a836f02d2 0x16840f084ef0526))) (q (q (w 0x18840718464800f 0x50c32f865b0c12 0x12d40658830811b 0x23417281a5123a) (w 0xacc15881d303aa 0x15fc2bd85c30b8a 0x5a400385e70bd6 0x28c1b786750282)) (q (w 0x78423a84ef072a 0x43a003c2930b42 0x1e0c0f1877300fe 0xa4c0f087350e2e) (w 0x220a046c165000e 0x28e035850705a2 0x1d449781910df9 0x275428c819b0472)))) (q (q (q (w 0x228a087c17b09c6 0x1ac3b4896301b2 0x1bf20a1c72f0146 0x24bc0e8819106aa) (w 0x13f40618769153a 0x50c3e9810f102a 0x1d34397817b04ca 0x594003829303c2)) (q (w 0x2c74389408d811a 0x2c2c4ce410f8bf6 0x5a62fd829a8287 0x6f4156834501d5) (w 0x99415280d700fe 0x17ec06181690a62 0x5941498007021e 0x2e02003c1e1011a))) (q (q (w 0x59c408407f8b92 0x1e0f080070e56 0x230445e82a506cd 0x1c3fc408d88ea) (w 0x1e00381e1011a 0x21ec10d80ed0259 0x5cc446804704de 0x1084026806b020e)) (q (w 0x2972026c2cb0a06 0x74454e408d85a2 0x28c43487830ed2 0x136132806b009a) (w 0x1e0c16584310e5d 0x1ba43de87e90016 0x2343b4400b8b42 0x1c0f0804d0016))))) (q (q (q (q (w 0x2da43b0400b8526 0x1da441f8212809b 0x4f43c188c316d2 0x78423a872f0282) (w 0x1d3437487e90526 0x1c29686eb0016 0x23628088948017 0x28e29485fb16b9)) (q (w 0x2e003800b03c2 0xc2075ca810979 0x8e44598031875e 0x140c29681bf04ca) (w 0x28c00240ed8e9a 0x5fc56f41078b42 0x10ec3c181250fd6 0x72c48d88770dfa))) (q (q (w 0x34449786eb0336 0x200c21d8128825b 0x21bc1ff86fd0232 0x22cc193833d0672) (w 0x1a1a094c92f0a02 0xc1c2f385e91456 0x13cc02988f702b2 0x30409681290fa6)) (q (w 0x1cbc3b480d1142e 0x11d43f487bd0dd2 0x41c5b885a1000a 0xfb41098142825b) (w 0xa3c09281470baa 0xcf419c873b0232 0x1aec29685011166 0x1cba09ec715125e)))) (q (q (q (w 0x6fc09e80d10252 0x2dc409680ed0e9a 0x142f08305020e 0x143450a40ed8b42) (w 0x263c2f385e907e2 0x6944c680c11236 0x20443b484ef01a2 0x1423a87e90f7a)) (q (w 0x1b2083c0ed0b42 0x17ec1e185df0f7e 0x41c0b480d10a62 0x7f407685a1000a) (w 0x1a4c19a819c80db 0xa742c2827711e2 0x3ec0d680d11236 0x89411e8a28820f))) (q (q (w 0x41c0cd82311552 0x2dc068845513e2 0x24bc1328b2b0dfa 0x2cac37e81470bd2) (w 0x1fa4060892f04ca 0x11d407d81ad01a2 0x124c54b8688820f 0x1a4c50a83350882)) (q (w 0x17a421c88f1166e 0x10ac07d81ad01a2 0x2d4c22281270baa 0x1fa440880c1020e) (w 0x34439781ad0206 0x11d407d874d0ed2 0x1b407685a1000a 0x16840b4800481db)))))))) (q (q (q (q (q (w 0x177c59280d6820f 0x35e2fd853104ca 0x140768107021e 0x26d2036c06d0b42) (w 0x3b60048075038e 0x4c403b80730d3d 0x3b437e4107826a 0x1bac0838123024a)) (q (w 0x642087c92f0502 0xa040088af10292 0x43e087806c8253 0x1bf41128075046d) (w 0x4b64978a29162e 0x43c222844b028e 0x43e2d0806d000a 0x28a42228127020d))) (q (q (w 0x14cc09ec2810dd6 0x1b4002810f0a42 0x174c582406d8b42 0x1b6036872e821f) (w 0xa9a062c9f30189 0x59c00241418362 0x1c8a0a1c06d0b42 0x17ec1c341498a3e)) (q (w 0x1403685cd0286 0x1a405a406d8b42 0x179c06285e88287 0x2c7412b40c58b42) (w 0x17342ec85db167a 0x1a1c2f441658bf6 0x120b4c5a10182 0x5a20b9c5a102ca)))) (q (q (q (w 0x12d20b4c39513fe 0x62c46f41b1867e 0xc3c04e89228317 0xa40c58a99045a) (w 0x237c4c985ed04ee 0x1ba43b487bd01a2 0x62e0b987e900da 0x6441cb85210259)) (q (w 0x1cbc0dd8aa9027a 0x16841858157000a 0x3b2096c17300da 0x13bc0cf84951352) (w 0x1e0c40886fd05f6 0x2c45b8892f0322 0x2b406480cf0c12 0x1d345228169045a))) (q (q (w 0x1ba439787bd025a 0x5cc3f4800508ea 0x5640ab83090142 0x2b603685a10616) (w 0x34412980c10189 0x1ba43b487bd0316 0xc2c0508159015a 0x1b400284750612)) (q (w 0x1b62d081730fd2 0x216a050c4550f11 0xa9a056c7ad0db2 0x169454340b1839a) (w 0x3160b18a028183 0x1f6a076c26f0285 0x2b2096c3b9150e 0xeec09640ad8fb6))))) (q (q (q (w 0x12e21f804a825b 0x202a09ecb170551 0xd5a0a1c72f0896 0xf841fd4159802e) (w 0x144c1cc815882d3 0x28920accb3d0bb2 0x17344a041738876 0x64629d8b008317)) (q (w 0x176c59e87e10bb1 0x51c094419f8b9a 0x11ac5b04129824a 0x26fa0a3c5f707ae) (w 0xf6433e41d38a3e 0xafc58886a88427 0x1cc414081bb125e 0x1cc44768b1c845b))) (w 0x23d901a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(2,1008876143438897217),(3,125352848924696),(5,69823350931480),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(14,1582208708279871308746537518120969),(15,9371954901322623270965),(24,13423386765),(28,16783227615024978621924743024086163460),(31,531481937547378695),(36,118208037331091),(37,454916894383251476),(38,963870935839588404),(40,67707963330600661513601171),(42,9740061028098951421956),(43,9740205143287027277828),(44,139103792046273),(46,125904685727877),(49,70126147164348933305843845),(51,1062977070777671843),(54,69824693149721),(55,531472589483319315),(60,1139531112986681484),(61,9335119977568653639776),(63,9335183030162460082276),(66,14942214005766452543494),(70,140754468774089),(73,100067035119783),(74,16980476124),(75,95668115996806),(77,53332622319625),(80,1004350551364132889),(81,16980418785),(85,1153049063324942481),(86,529870376669163829950157144080),(88,125906229543045),(89,1153052362330144913),(93,238708374248824851),(94,572022031244517414),(95,382836206641291283),(96,51682885673030),(97,12148088985),(98,53331616079897),(99,572010484828921881),(107,9335065904127628714009),(111,17114833146),(112,2393579372455478598790872412848132),(115,17181941989),(116,10256777031044749778962),(117,8707908163813707972808),(118,515043811100873989199422914694),(120,139103590129797),(123,172883050476331723212344637865909567930372),(124,9076870067985375895718),(129,1677885447),(131,990889785093734534),(132,454910295165779973),(134,572022027553480751),(135,15772041370),(136,454914145604149284),(140,119860458922131),(141,96218610172044),(148,123707206115475),(149,9224353919441487233170),(150,117655663714383),(158,138550814613650),(159,572022027553333275),(160,99517749076131),(161,138553297838176),(163,1148541614467653792),(164,1139541012484030620),(165,69826908004443),(166,1139545960823275701),(167,7416473913328426647685),(168,531485236082286662),(172,77380587633872727027957938),(174,1139532766214021277),(175,126458938171494),(178,2072801),(179,16980385949),(180,50583642480660),(182,869290396399935622),(184,869290396399902854),(185,140754468577373),(196,1139548160047816861),(197,140754536079486),(198,455613017697956317792244539412),(199,3837251556495415623705),(200,9372085530458010108030),(202,1008906932113375284),(203,15571132597),(204,8560262138234951311496),(206,1947341606001502585114695955431428),(207,1153061159563403390),(214,10201096245),(215,974901),(216,17282012691426659095524608977703845892),(217,212949262803023434589264822288),(218,1139539913710534820),(226,9445872513899472658632),(233,139104127500388),(235,101167217803411),(237,963840147165290563),(239,140754468184148),(240,123153825669144),(241,1139534414273028249),(242,10847144907794660253730),(243,1153060609606262868),(244,100617462030489),(246,990890884806713396),(248,129753714761861),(250,70126110225834137408020616),(251,819750800968704162),(252,77380587633867778218500192),(253,1035927981531652258),(255,50583239565331),(257,59380608049219),(260,1139507473755119761),(265,9445795925764081000593),(268,50583239688243),(276,87421711753356),(277,139104999022685),(278,139650124816510),(282,9335106465118758871104),(285,1182076984553898236176748768062234628299210756),(286,139654956302432),(287,62870636594534725597626501),(291,71335146784458353721622662),(293,101167217844308),(294,609136625549358428175966994597),(300,1819489437118480400),(301,99517144965204),(302,11879563398),(303,106114751643782),(324,26575634493),(325,18445188629502782599727253331441336326),(329,83571407069208),(330,1031429879932190872),(336,101167217844387),(343,2097405),(347,118781315506006525321723908),(348,139103724937385),(349,6789163013784072274065),(350,3691421734),(351,12148162693),(352,869287647083937937),(353,12953510069),(356,9445602261084029558918),(373,12953190534),(375,106115154182278),(376,972878684850667655),(377,139103590637725),(394,1139539363417530501),(395,1148547662855545033),(397,17114833116),(399,887298196832829572),(400,109412279795844),(401,950348591616016516),(402,1022406185653944452),(405,3763460089245669244944),(407,30240126844950),(411,1139541012685062184),(415,250093812170447533423001124868),(416,125358017413317),(417,572013783363805225),(421,179226167279687),(422,179227241021511),(423,2048763556028991764277431701413894),(425,486444290798067748),(429,887299847174111366),(432,1144037463540359221),(434,792723705109389457),(440,89070643503128),(446,8560302678878136598664),(450,33551602663466231138893870),(452,923326993851793540),(457,986377388634980484),(458,1040463),(460,128657491853447),(462,46733808017427),(470,130307430326404),(473,121509793628330),(479,572010485164548127),(480,252561531298705554139634515972),(482,27448049725),(487,1513254010118275088),(506,3837377677628765667349),(521,999917878962077846),(524,9445795925764081000559),(568,1008928926708973726),(569,9371954918367268421789),(596,783714306697175187),(615,783714856385847430),(619,1071984270166769830),(668,127558718431365),(674,1648378493627318318),(681,1148547113166889158),(683,1144045712898310318),(698,121509256011858),(699,9408979023553500029150),(700,1148557009979482332),(728,463926291654434857),(757,8523726942),(770,14352044320389790793794),(771,14499438098204019703812),(772,14647012050793696116740),(775,14794766178158820032578),(777,15089733908562725355524),(778,105565464821812),(781,3252489),(782,14351918195407746891782),(789,3219773),(790,3252501),(798,3350811),(811,3837377677625946963973),(823,3252551),(826,450567),(827,9408979015304679530630),(828,139100033417356),(829,14610298737421724516418),(831,15053020595190753755202),(834,4538430527368699109414),(841,46734747738132),(842,89070240825423),(843,213312571523148),(852,1144003375592931454),(853,1026909785281298532),(855,729666712316706840),(857,89070912028804),(866,1035916984536039526),(868,126456052408487),(871,16980590812),(873,2072796),(875,89070240825428),(880,564532698138107373520033136656),(894,138549337931908),(913,128657491853468),(925,810737003167514676),(939,864780198695960640),(942,16913358950),(954,76473081517829874771214504),(955,12953501750),(964,423386199433338905),(976,1153060607593283648),(977,1925351),(978,8485961674057291546649),(979,8043591160838724321420),(985,128657491853396),(993,9408947490659057287334),(1010,1013405584475791494),(1013,12282101894),(1015,9224173766109469737094),(1037,51682885427222),(1039,140754468954238),(1041,1139536614974365860),(1042,1013405584475758726),(1043,129754184507532),(1044,23575861470592067547824134),(1045,17113940102),(1046,9445602257235738886297),(1047,2150158270771006118228631549427716),(1053,454896551404675113),(1054,127558718603445),(1056,56628540227625),(1058,110511455936657),(1060,94018982879372),(1062,15369412786),(1064,628947897159993720095179522198),(1065,35667370430758769427669033),(1066,572010485164728352),(1067,12349513875),(1068,140204713017537),(1070,8449514108801221181593),(1071,95668115996756),(1075,7121204412059384750216),(1076,8449514106052442112136),(1077,140754468946149),(1078,869294245227577480),(1081,17181942010),(1083,30240126828564),(1084,140754468774052),(1085,574469467638996418572978274436),(1087,8523368657784919367830),(1092,1482915),(1093,1062977070912282820),(1095,1148541612990931078),(1097,8560118009301034098824),(1098,140754468798693),(1100,382835108740366361),(1103,69827176439895),(1104,2056318),(1106,106115020169379),(1107,7416419876731041923208),(1112,8523395679382683590806),(1113,127558718357668),(1114,127558718357673),(1115,8560118009301436801160),(1120,141304223498324),(1121,8523595827),(1123,4362215433),(1124,70126220906306276448059542),(1126,76776124651994073097543806),(1128,14647012061241271173124),(1129,59380540940324),(1130,8523364151435908800665),(1132,9076811514592278274246),(1133,9445872507302671352016),(1134,1153060609606852828),(1135,382838957232390169),(1136,1040457422434017446),(1138,139103992840332),(1140,8560320698774203957381),(1141,328785314464317460),(1142,141304223744096),(1144,382851052867067929),(1145,8707903660214080315556),(1147,328785314934104084),(1148,454914145604149268),(1150,3837377677627759034388),(1153,69823915659915026832359586),(1154,50583374045252),(1155,17047142519),(1157,129757876101284),(1158,125909249663177),(1159,50583374045204),(1161,968371786755547283),(1164,9224480051571229081778),(1165,414377898519330836),(1166,454893802491289620),(1167,633895425966095133300089233584),(1168,67626139820052),(1169,382835107532316680),(1174,106115020169380),(1175,1335453),(1176,9408965504506401276067),(1177,1148544913740734662),(1179,70125113957525223174881433),(1180,120956816400529),(1183,96768365977740),(1190,7416383839136856023180),(1191,62870636635070971071570060),(1193,109962438172777),(1196,140753461944465),(1200,3691397142),(1201,3691421718),(1202,9445881510651353235601),(1206,56628540252201),(1209,972865490710093833),(1210,972878685320454167),(1218,139103724937412),(1220,414377898519330841),(1221,1139541012483932224),(1223,3984965149811403948052),(1225,382838957232504857),(1227,3837377677628564643910),(1231,8781695141208057897161),(1232,3286111874179291240596150509764612),(1234,1026943871617933408),(1235,8560320698774136848516),(1237,1582191373794258791633498526580740),(1239,1153060607592955928),(1241,1053962173263904832),(1244,1053962173263806516),(1248,3837107435809445978117),(1249,436871705521192977),(1250,2576128492272046993798200480104454),(1251,17181941980),(1252,3837377677628094578708),(1256,123314344747336099095494722),(1258,463926292661215268),(1264,1062976521022054601),(1265,53332421550100),(1266,1053962173263708200),(1267,71335072983981706570145956),(1270,15504023721),(1274,35736879570961),(1275,139105000005852),(1277,141304223744064),(1278,141304223498319),(1281,6510207008),(1289,468400752277372933),(1292,486445941138989091),(1294,139104126992484),(1295,51682885672982),(1297,1139548708125802560),(1298,140754468700365),(1300,138554170360012),(1304,3837377657284981891077),(1305,8707894651365222547588),(1307,2393517471826331020040672383205380),(1309,1062976521022021796),(1311,6174711875),(1317,486447590608248900),(1319,499956736397221924),(1320,4501537032622934736915),(1323,15504023733),(1324,2089213),(1327,3984965149814021595204),(1328,140750441873568),(1331,14499438109751106387972),(1332,887309743919513732),(1336,1582191373794258791636246970105860),(1339,1058471817587605638),(1341,3726625139097782788121),(1342,140754468831467),(1343,53330676416537),(1345,2576170576490284032236265043787782),(1350,12148162597),(1358,69822679785510),(1361,140754468831325),(1362,9445602257235738861721),(1367,129208120172745),(1368,139104999809181),(1369,982954919004746136508650536964),(1372,972878685253345416),(1373,8523220017553987543176),(1375,140754467790941),(1376,4686004478308705255474),(1383,70125113998062017867710609),(1385,7084364974254185283648),(1387,7951019038277249810684646955024390),(1390,70126146975193350909526149),(1392,8560118009301033877637),(1404,1153060608667132061),(1405,995351048690933780),(1408,1144042962843959422),(1409,140754468946155),(1415,16980345025),(1417,16913375450),(1418,69822679785494),(1424,140754468692125),(1428,1482885),(1429,1062946280425365637),(1431,486444290798067732),(1432,1507509),(1433,50583239335955),(1434,3837377677625947004933),(1435,414377900465627161),(1438,140754468946125),(1439,12349530293),(1440,1144053408405110880),(1441,6494019602855209246818),(1443,139103052759124),(1445,6644228134),(1446,125355600715860),(1448,1482921),(1449,1941722),(1450,1108004270019068039),(1451,3837377660033761067016),(1452,1482789),(1455,1053968771273293926),(1457,12953493657),(1458,12953493673),(1459,125357748199465),(1460,12282405017),(1461,56628540153878),(1463,1053965472738410592),(1464,1876149),(1468,9224480046622352752787),(1472,1053967671761666148),(1484,905324140952756358),(1485,87971467518092),(1488,1139537714687344840),(1492,3837377681477190885412),(1499,16980590685)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a609a80a90261 0x2d4415182fd05b5 0x1da4140830501f6 0x1f941318364826b) (w 0xbfc43b819b012e 0x3443c186eb0602 0x632122c2fd026a 0xaf443b81d10336)) (q (w 0x3ec3c182d7031b 0xbf40688291060a 0x4d4122880b02c6 0x95e4fa8a36848b) (w 0x6bc12b81a310ed 0x1e0c12bc27501a2 0x9143a687bd0fd2 0x6c209ac2fd026a))) (q (q (w 0x6c621f843d07ee 0x4d652c81350e5d 0x4a402884470231 0x24bc55882bf0d52) (w 0xc1407d88191142 0x1cc4140813500da 0x2aca028c13500da 0x3440c641298352)) (q (w 0x1b409a87850ed6 0x14418280fb05ae 0x58c06b880c831b 0x1443b58819031a) (w 0x64206bc13500da 0x1aa40de8b2b11ca 0x5fc0998079024a 0x1cc497880d1682)))) (q (q (q (w 0x23c2099c2630e62 0x204c2c280390046 0x1f040cd81bf053a 0x248c104874f01a2) (w 0x35c3f582630132 0x20643a787310dde 0x1b409a80510ed6 0x35c3f5813302c6)) (q (w 0x4d440c86ef0e9e 0x8f440c402380da 0x41a01cc06d026a 0x81c4c488270876) (w 0x29fc49182510a62 0x1fac039803902c6 0x8c12b8785050e 0x1443b588190e62))) (q (q (w 0x4d43e086ef0fda 0x171c2bc402380da 0xd2427384cc8073 0x5c400040518b4a) (w 0x173c48c406d8306 0x7340dc832281af 0x4d62e385dc8267 0x2ea20c1c04305e1)) (q (w 0x23f406580d30362 0xcaa0c6c32d09da 0x646203840501ca 0x287c20280e30781) (w 0xd34204420787be 0x1f0a104c66f01c6 0x171c00f423d8b6a 0x15da00fc1af103e))))) (q (q (q (q (w 0xba40b6424588d2 0x95e2fe887882db 0x1e720a9c1530605 0x13ac0c7426f86c2) (w 0x340dc8a32831f 0xc4c0c082ea801b 0xfac0778416850f 0x2364237800081df)) (q (w 0xa5e0d783e90822 0x14214dc49d11e5 0x842028c1dd1696 0x5840278485014a) (w 0x84652785e6809f 0x502152c501032d 0x14ac00741418506 0x8c3fb42ad8a3a))) (q (q (w 0xb0c3cc8b690e1a 0x172c2e48b5e8567 0xbc628f8b5e85af 0x1cb20a3c88f028d) (w 0xb5e16b852f15f2 0x2cf4396844705e1 0xb5e16b85db0bb2 0xbc65988311102a)) (q (w 0x2c0a015c02b0169 0x111c5af83038b9a 0x1cb42f88815089e 0x1fdc0028817102a) (w 0x57c15987810b4e 0x205c18d82f10f32 0x1e042d387f7000a 0x1e640af88150566)))) (q (q (q (w 0x37c40b415f85e2 0x20542e687f7000a 0x11d40af8767035e 0x72c5cd86c481bf) (w 0x99c0b6892f0472 0x5b637387990a5a 0x1cb40b6807305d5 0x5b606f87990dce)) (q (w 0x203a159c05f15b9 0xb9c3cc416d82da 0x155c10942f181be 0xf6404585070ade) (w 0xc1e2fe88148427 0x1d9a184c0df0f32 0xa1a185c15f0f4a 0xc2c38682d30dce))) (q (q (w 0x9d406f879904da 0x1e040af87670612 0xb4c14342f185e2 0xe740948288850f) (w 0x1b943fb832d031a 0xbc40b687e70f72 0xbc60af876701be 0x1f44176821305d5)) (q (w 0x1e64184826d05e2 0xbaa109c6e701be 0x1e6439686e7108a 0xb9c16c42f181be) (w 0x57c138817d0626 0x84c37382f105d6 0xbc606f87990e5a 0x1f9c372818d0fed)))))) (q (q (q (q (q (w 0x57c3b3816d034a 0x84c3a582f10fa2 0x37e06f8799060e 0x8720afc1290cbd) (w 0xb5a0b6c06b05a6 0x37e06f88090bf6 0x13bc48d8abf131d 0x7fc0d4823a8427)) (q (w 0x5a648d83ff02d2 0x15442ad88250911 0x7fe2218469048a 0x217a06fc0df1029) (w 0x210ec3710046 0x1bbc17385a102ca 0xb9c3ab821d05fa 0x23c00980110012))) (q (q (w 0x87637580870122 0x1afa005c0230015 0x5e4359421d843a 0x91612b86e28477) (w 0x176c58184470731 0x147c1cc42d79562 0x296437542f1888e 0xc1e10e85a70002)) (q (w 0xc1c167823b0239 0x4400480410086 0xc6c000411d8026 0x10ec35986eb02f2) (w 0x4c00880090b4e 0x140c45a423b843a 0x1b3419686e3060f 0xb54482832706ea)))) (q (q (q (w 0x1acc20981790db6 0x12042428455078e 0x10c0ab81830476 0x6c15580470082) (w 0x4400486d7023a 0x10c08b821d0026 0x13bc122411d8082 0x21442fa85da8307)) (q (w 0x11c021858d0b26 0x17f42ed423b811e 0x8ec5aa8589048b 0x1b5c01186c30dd6) (w 0x10ec00980090022 0xc2658786ea8477 0x116c2ed85f50d51 0x8c3c486c30dd6))) (q (q (w 0x1b6c21d86d70617 0x4741b8821d0476 0x4c00480110036 0x8ec2e686ea8477) (w 0x44185821c8477 0xbc2185c0130012 0xc2c3758859089e 0x1acc361845b0d52)) (q (w 0x4400d80230f12 0x4741b8821d0012 0x23c043885f0026 0x254c10642f18122) (w 0x3fc35b837514e2 0xb340cd8327004e 0xa8c15383f907f6 0x1b5c2cd83dd1666))))) (q (q (q (q (w 0x1b4423985b7082e 0x55c04780410d8e 0x11fc1e3815b02c2 0x120435981630d86) (w 0x11c021841308aa 0x4741b8821d0476 0x2400880130036 0x1b5c1ee8b3681ff)) (q (w 0x240218011082e 0x11ca185c0470026 0x3fc35d830b0b6e 0x115424081570d66) (w 0x10c17886db0826 0x4400d808f008e 0x4c08e83710012 0x1e2442f40ff8476))) (q (q (w 0x244047808708b6 0x162420b86db043a 0x11e02385930086 0x3fc02385d10d51) (w 0x4400d811d06e2 0x1092023c0130012 0x1ada07fc0470802 0x476022804110da)) (q (w 0x26aa11dc9610439 0x87436386d10346 0xc2e136821685e3 0xc3e37188e10dcd) (w 0x11402085070615 0x10a415e82f10d6e 0x87402388770336 0x6c0b186c302c2)))) (q (q (q (w 0x8ec07e80090022 0x229a07ec01306e2 0x11402082cd04da 0x13bc274830e8477) (w 0x210410e42f1808a 0x1b8c59a8a368617 0xbc418586e711c2 0x1b4436b823b0d6e)) (q (w 0x1b6c2d380450d8e 0x58c361816101fe 0x87400480110036 0x3f435d801306e2) (w 0x114a07ec0470852 0x2cf42ed83e905ae 0x210408e41618b9a 0x58445880df043a))) (q (q (w 0x120422a85fd0086 0x10a407e80ff0db6 0x1b5c01186c3008e 0x24008801b06e2) (w 0x10ec122411d8026 0x8c36185cd023a 0x2400883710dae 0x1b8a08ec6eb0026)) (q (w 0xdc4fb82e302be 0x10ec37585cd0d8e 0x2c3a0afc0230902 0x8c36181618876) (w 0x38406f423b8dd6 0x2cdc04f83dd1162 0x1b1c3688043090a 0x57c11d8455043a))))))) (q (q (q (q (q (q (w 0x40443b80db0042 0x1aec06889931246 0x3f436b8429023a 0x11c00480110036) (w 0x8742d3801306e2 0xc22010c0ff0db6 0x8c36183fb0876 0x5740c48398813f)) (q (w 0x1bac28586e30b9a 0x1b4401b89d10362 0x8444d040e18d8e 0x1adc17880e1009e) (w 0xa8c309819b059a 0x1acc04f80cf054e 0xdc01184290d86 0x169c1b880470d8e))) (q (q (w 0x16142bf82730db6 0x9d435d827d04f6 0x6c22f821d0042 0x115400980090022) (w 0x21c048885f01fe 0x15fc2d385e9011e 0x1b0a010c21d0042 0xdc436b802305da)) (q (w 0x2400880210d52 0x148c4f340218026 0x6241cc81b5093e 0x219a043c2f30b9a) (w 0x15a022c0450082 0x754105820d013a 0x1b1c01b861b0c12 0x6940658289043a)))) (q (q (q (w 0x1adc0c1883b123a 0x21c3718109008a 0xc1436b802101f6 0x2400880130d66) (w 0x11c200842306b2 0x39a022c21d04ea 0xb4c0e780878bfa 0x10c1488045022a)) (q (w 0x4c35981790082 0x11601080090022 0x10c35d82cf0229 0x452047c1790082) (w 0x840bc80410086 0xd3c04386e28083 0x1b3402082d30d6e 0x23c02286db083e))) (q (q (w 0x6c36386d1006e 0x1acc36b8021008e 0x2600480110026 0x462d38a590001) (w 0x1bac0048021043a 0x240b286ea8013 0x4e28e85668013 0x37a00dc4f501bd)) (q (w 0x128c06f4021893a 0x1062a680de806f 0x37a021c4d301bd 0x135406f404589b2) (w 0x21e26b80de808f 0x7ea047c4dd01bd 0x13143644091898a 0x27e27d80de813b))))) (q (q (q (q (w 0x37a067c4f701bd 0x131428440e18b7a 0x3fe27f80de81fb 0x37a080c4f901bd) (w 0x16ec06f411d89fa 0x5962da80de82bf 0x37a0c1c4a501bd 0x155406f41b58a8e)) (q (w 0x7ee2a780de839f 0x37a106c35101bd 0x7ac06f41f383e6 0x7be0f780de83d7) (w 0x37a108c87f01bd 0x232406f421d91c2 0x91649880de8477 0x37a139c55301bd))) (q (q (w 0x278406f42d79476 0xc2633b80de85e3 0x37a185c98501bd 0x2abc06f430f9216) (w 0xcae48180de8653 0x37a19cc88b01bd 0x27b406f4345933e 0xd3e52b80de8693)) (q (w 0x37a1a8c8d501bd 0x24cc06f43558f46 0xc5e18b80de86af 0x37a1aec96501bd) (w 0x2e8406f40f981f2 0xd963ba80de86bf 0x37a126c24d01bd 0xae406f41c5838a)))) (q (q (q (w 0x91e12380de8573 0x37a1b3cabb01bd 0x35c06f423d847a 0x37e14d80de81af) (w 0x1a14dc0230dad 0x16842f080010146 0x28e182829b0d5e 0x1c5a1b7c7770ed9)) (q (w 0x2404b4371925e 0xbae00482ea812f 0x97a1b9c0090fdd 0x2412e425f8012) (w 0xdd6004882a84bb 0xe22177c00905dd 0x2419143778012 0xe1e004887a8647))) (q (q (w 0xc921c4c0090725 0x2418f43258012 0xe3e0048a76863f 0xc221c8c00914d1) (w 0x2416443098012 0x5c600481708593 0x91a1c9c0091731 0x2407642478012)) (q (w 0x41e004810681db 0x133a1adc00906b5 0x2409943998012 0x1b6004806c8267) (w 0xa1a0a3c009028d 0x240ff42878012 0x88c497812a8013 0x2bc04b4015802a)))))) (q (q (q (q (q (w 0xe74069833e815f 0x202c00288ec8257 0x1e52002c7f3035e 0x1640580050bfa) (w 0x66c0d28257100d 0x111c53e8b6e83ff 0x20ba12bcaf90bbe 0xccc24980cb0856)) (q (w 0x12cc4c78b6f004e 0x147c2978a190972 0x1f7c39482570a32 0x1fcc0ff86dd0f62) (w 0x7f407389a5100e 0x1ca2013c0051016 0x9c3a3826d154a 0x1442013c0050e12))) (q (q (w 0xcb425787cd0832 0xffc490821f0926 0x14c421d823102d2 0x66c43c8807161e) (w 0x1b743d887df10ee 0x1ca20b4c0d104da 0x202c0b4877d0592 0x5a601387f3000a)) (q (w 0x21da10fcaa31235 0x1d1c173877d03fe 0x202c01380d102d2 0x2cc1ba40278fe6) (w 0x27c0b4c0410167 0x1400f81f883ff 0x7e639480271016 0x2ca00fc01f0bb1)))) (q (q (q (w 0x7a059c041023a 0x9c405800503f2 0xdc0da8516800b 0x40419c401f8b92) (w 0xde02085ee804f 0xe20fcc529061d 0x140ca42578876 0x65610680ee800b)) (q (w 0xc1400280110ef9 0x8c3f940059016 0x2892002c0050e12 0x172c03d40118bfa) (w 0x17f400885db0bbe 0x4600287951016 0x111c5b7807b14f9 0x17f40088729089e))) (q (q (w 0x1640580050f2a 0x8f2008c0210b39 0x24da03dc01b0042 0x2d6410542c985a6) (w 0x8942928236861f 0x2a41b98130846f 0x1d4114805c8153 0x53e03a814e8673)) (q (w 0x9bc01183610ff5 0xcfc0f08710867f 0x7860d7800104de 0x1322137c0230ff1) (w 0x13a419fc3b9077a 0x8c3eb4361835e 0x1fa40f1872086e7 0xb2613682c883c7))))) (q (q (q (q (w 0xe76132806b10d1 0x3143c682ed0fd9 0xe76002839d0e02 0x8c09681470f19) (w 0xe740f187010fae 0x1e32096c1af0fda 0x51e380805906e6 0x51c0f182c90001)) (q (w 0x1f1409685e10fd2 0xcfc26884e703a2 0x140c1de83b9035e 0xcfa000c3610e7e) (w 0x6bc00087e309c2 0xef40d785e48003 0x4b6000857b0776 0x51e39081670fd1))) (q (q (w 0x143f4825708fd 0x1f8c09687ed028e 0xeec1db80010922 0x4b618587e88003) (w 0x4b43f141478002 0xd8c19387d7065a 0x41dc83b709e6 0x59e2768996825b)) (q (w 0xee41db81470fc6 0xedc1b141478fae 0x51e0a383270772 0x51c27683490fc5) (w 0x4b6096873f0002 0x1f143f680010611 0x3c1d64147825a 0xdf428f80090a5e)))) (q (q (q (w 0x1c04210806b062e 0x3fc0a3878d0046 0x1fb42f9800102ca 0x2609687c50fae) (w 0x51e0af820d0089 0x1fb2004c3950011 0x95e18481e3872a 0xa1e2fe826d050d)) (q (w 0x4b43e2800104ad 0x17c41ae837484af 0x95c00081e104ca 0x2609687c50012) (w 0x6400b800f0d29 0x415c800884af 0xb2629a82f08013 0x7862f885fb03c1))) (q (q (w 0x12178c1b511b5 0x17ec00243098bfe 0xd263008004862f 0x121aec44d0009) (w 0x5ec002417f82fe 0xd862fb800482f7 0x121b1c4490009 0x11a4002437388d6)) (q (w 0xe76236800486fb 0x121d1c3d70009 0x108400243ad87b6 0xed620e8004875f) (w 0x120c2c1850009 0x111400243c18886 0xf1e23380048787 0x120bac1750009)))))))) (q (q (q (q (q (q (q (w 0x61c002416f82de 0xf262468004830f 0x121e5c4870009 0x122c00243cd8912) (w 0xf4623a8470800b 0x108a1e9c47508a1 0x17f40f043d788ea 0x1b6045806c83c3)) (q (w 0x3b20cac41f0329 0x16b409f40ed8112 0x4b6096818c827f 0x81a0c6c5b30321) (w 0x6141e441918b66 0x7ec2b74207875e 0xc0a12fc09704be 0xf0412b43db8bfa))) (q (q (w 0xf962ed8b3d07bf 0x172c12b83631449 0xf6e2fe83db07ca 0x172c12b817308fd) (w 0x5ce1dd83b70b92 0x176c1f2c43b08fd 0xf6c1db85fd02e6 0xedc1f241738776)) (q (w 0xee406043db8776 0x8341ab40c18776 0x1f42cb80c1015a 0xe041bf80830102) (w 0xe9c00743578706 0x11bc1bdc37b06f2 0x654208810b064a 0x304056820d0422)))) (q (q (q (w 0x35c2ce82450546 0xdfc041808100fa 0x1c042e383830702 0xd5c0b9878d0046) (w 0x95a06bc7ed0fae 0x9cc1bc846f0676 0x304056820d0822 0xa14141869500c2)) (q (w 0x20403e835701ae 0xe0c1c0837f0106 0x1f5c01187010fda 0x1f6a06bc1730f1a) (w 0x1c0406b841f0182 0x5cc3c687d70046 0x6e40ca835a81af 0x84411830b015a))) (q (q (w 0x8c00380c10e02 0xdfc041808100fa 0x5cc3c683830702 0x78a06bc0d70fae) (w 0x27c06b410b82ca 0x7840ff40d78216 0x35c3ad87ed0a62 0xd940e982468217)) (q (w 0xa5c08580070956 0x57c106841f032a 0x8c0608701015a 0x35c3ad80090fae) (w 0x20403e81730f1a 0xe0c1c0837f0106 0xee41db81668013 0x1fb42e381c4815b))))) (q (q (q (q (w 0x1f5c05686e1072a 0xe0404080090f8a 0xe0c03e808306fe 0x261ca87ed0be2) (w 0xcfa056c3a30ae1 0x306004857b0ae6 0x1b8206bc4e90011 0x12443f6843b0072)) (q (w 0xedc19f85e508fe 0x20403e83bb077a 0xe0c1c0837f0106 0x242d180d70182) (w 0xbc34a40398e7e 0x215c09b82a10552 0x55c380872105a2 0x1d6c1ed8a03018a))) (q (q (w 0xbe01c80090002 0x1e3401c81c11259 0x24000875b005e 0x1f442b869480fb) (w 0xbc3c682cd114a 0x24000875b0072 0x41b183de8003 0x44fe89c68013)) (q (w 0xbc1818008805f 0x63f4800113fa 0x28a004c1c303ad 0x26cc00b8019001e) (w 0xe6000867a805f 0x21203ec0010c39 0x433f40818002 0x216000860e8107)))) (q (q (q (w 0x28da051c0010c09 0x453840c18002 0x35e0008ad6818b 0x6ca085c0011505) (w 0x441441678002 0x76000801c82e7 0x6c20d9c001105d 0x409541b18002)) (q (w 0x4ae5b8875e8003 0x4a01bc165006d 0x3842ce4013836a 0x27ec0c541c184fe) (w 0x5d412f418b8046 0xc820bac349030e 0x77c39241b98372 0x1fe409581e103af))) (q (q (w 0x77e0fe8b4d0257 0x7120f1c3c10f65 0xba0ffc5cd062e 0x2a2108c3c106c6) (w 0x1512054c5d5024e 0x61c17542458d3a 0x85a12bca61030f 0x141c056406980d2)) (q (w 0x217403189a6815b 0x18e01081c30202 0x17340f3c1e103cd 0x2cf428f81e284bf) (w 0x78e46085d90bb6 0x15b2139c5cd11b9 0xabc3fc428384ba 0xa8e1be80368543)))))) (q (q (q (q (q (w 0x47c55c8243015d 0xb416882b300c6 0x8408081c3097e 0x261688008805b) (w 0xf22057c4471199 0x1daa080c17b075e 0x47e0cf81e116b2 0x47c1a9822b0221)) (q (w 0x71c0a741118b9a 0x18b406a80b70d52 0x1c4428d88890d32 0x1bc0d940b78ed6) (w 0x21c0c8834708ae 0xccc19a80b680df 0x13bc1fa83f9064e 0x8c3b5822d0e9e))) (q (q (w 0x1a5a05bc50b0faa 0x2dc4f1804b0146 0xfea05bc50b0f82 0xcd4402809300de) (w 0x6d400f85810666 0x12e450c8329013e 0x142c05b88d30966 0x1bb42ee843b015e)) (q (w 0x241c3c285cd0f82 0xc5c011871116d2 0x1dac116874f09de 0x1f540cf89fb03c2) (w 0x824402406f8222 0x10ac1a280390366 0x16042498333066a 0x12e450c8b01091e)))) (q (q (q (w 0x158c2ac88d30966 0x1bb403785190a3e 0x1e142e68ab10f82 0x8c3888b69120e) (w 0x1dac116874f09de 0x1f540cf89fb03c2 0x7843b58b590222 0x1aa201cc7fb033e)) (q (w 0x201414080490162 0x6241ac835f00a2 0x1774057849f001a 0x8c3888b690f0a) (w 0x1fec4fd822d0e9e 0xe440985cd0a52 0x360cf81e10ed6 0x204c00682a50fa9))) (q (q (w 0x67c0f0876b0072 0x2d5c4b982b4801b 0x69c4e0403984ea 0x2be0ea82b080df) (w 0xac406d81d50c0d 0x21da058ca67056e 0x2de205bc1a3019a 0x78444a40cd850a)) (q (w 0x39e0f080e681ab 0xe12088c1e1055d 0x91208fc3690742 0x170c202834d0cde) (w 0x116c44f85eb0afa 0x53c04d811e829f 0x14f41a3808709be 0x131c145847f03a2))))) (q (q (q (q (w 0xac4120857d080a 0x170c40d80e51186 0x19d420081db0bd6 0x116c2d3889f0b8a) (w 0x15400181e48137 0x19441d08369003a 0x2040c6810b0c2e 0x137c23f809b00fa)) (q (w 0xd1c26380870516 0xac420281d10482 0x15f42e285c30a7a 0x17ac46180e501c6) (w 0x19d40ed881b113e 0x31c22d84010b4e 0x761d185668007 0x271a02ac309138d))) (q (q (w 0x444397409b83c2 0xd245308718818f 0xc1678185060a 0x1a071c0c70e2a) (w 0xb443898343069e 0x3ec07187191662 0x271a063c0c70e2a 0xc0118b47062e)) (q (w 0x522063c0c70de2 0x2cf42ec85db0782 0x173406387190612 0x2d9438940c78006) (w 0x31e063872e81c7 0x109a072c3ad05d5 0x47e1e683cb0746 0x53e0c181eb028d)))) (q (q (q (w 0xbfc18081770951 0x21ac003418d86ea 0x10bc1e841918046 0x68e02f8ae0833f) (w 0x1a036c06d0229 0x1e4c40280fb0956 0x39c40141a785ce 0x1d840d387ff0387)) (q (w 0x1c520d3c2fd03d2 0x7840c841db8576 0x1b20f2c5cd0323 0x19417e81db035e) (w 0x3d417d82f9012e 0x69c1658b3f0596 0x3b61ec80ec80db 0x176207ac155033d))) (q (q (w 0x3fc0a7415583c2 0x60c04f8146829f 0xd24056419f83e6 0x69e13e8a50815b) (w 0x6be2d384e910a5 0x2d208fc0a1023d 0x1a0c0c18104e2 0x117c0a241db8046)) (q (w 0x15a206ec0dd027e 0x19b209fc2650a0e 0x169c2d8834b0162 0x3760ad80dc8163) (w 0x18f405d81390241 0x2ee0d98083017e 0x177a09cc0d1165d 0x10f41fc414595f6))))))) (q (q (q (q (q (q (w 0x36006873082b7 0x1bd20f4c25d0f4d 0x17340e241f38046 0x8262d18684838b) (w 0x8ae514835d0e45 0x8ac0a1c3630285 0xddc1c483d28457 0x9064498090845b)) (q (w 0x90e38380230fe1 0x2014409821d0fa9 0x8340208086848b 0x137c03d87cf0ffe) (w 0x8c385407b89e6 0x1f4c10e880284e3 0x3c00b83208517 0xe8c07542a58032))) (q (q (w 0xace010838d0026 0x20f2103c3a3040d 0xade26f82b58042 0x111c50e42bb83ba) (w 0x17f42ed85d902b2 0x16442cc80871022 0x1ffc0af8147041a 0x13bc26f82bb16ce)) (q (w 0x2d320acc1d103ba 0x17f42ed843b1312 0x164401087651022 0x13bc26f81fd008a) (w 0x2d9c10687fe8577 0x164145430989de 0xa2c18482ba8517 0x77410084f309be)))) (q (q (q (w 0x1fc2145c15903a2 0x57c3b0887701a2 0x77410081590516 0x80601181de82b3) (w 0x8043c5428b8f26 0x806279828b043a 0x8043cb80231699 0x7440ac84ef03fa)) (q (w 0x66404b415983ba 0x7ec35580f300c2 0x21c077823b0306 0xc2420f815f028e) (w 0x137c5b3870b0ffe 0x3340dc406189de 0xcc0e281e10eb2 0x1f4c2e681f90616))) (q (q (w 0x840af821d008a 0x1b3c223872681df 0x54c08b40f38b9a 0xdac1b68157044e) (w 0x6d400f8087061a 0x17f40798793005e 0xc2c29482c9112a 0x3bc38387cb1006)) (q (w 0x1ec122815900c2 0x137c0ee81d10556 0x7e27784f3040a 0x7c18b80030019) (w 0x840e884df047a 0x20f43b4406183ba 0x2c5416a897480f7 0x1cbc0bd807b0522))))) (q (q (q (q (w 0x20640018349075e 0xaac0fe80610e1e 0x74426f823d003e 0x40203dc1dd0042) (w 0x2434514872f0786 0x206400183a30026 0x842043c0210e1e 0x14a400182b300b2)) (q (w 0x21c00680f384e6 0x137c11e801f00f6 0x1ee0ee802103a2 0x7c079818b0ff5) (w 0x840e884df047a 0x100408f408783ba 0x8aa079c7f901f6 0x3cc39781018786))) (q (q (w 0x4c011879b02ea 0x206400183a30ff2 0x137c11e801f010e 0x1ec0ee802103a2) (w 0x77c011879a8027 0x18440c80030692 0x74411e807b0026 0x774010801f09be)) (q (w 0x1f5400181fe8027 0x74400987d3047a 0x8400f84f309be 0x10bc2ed401383ba) (w 0x17c40b4803703a6 0x74411e85911022 0x4c27784df03ba 0x7f40ed8b4c80c3)))) (q (q (q (w 0x4c030881300f7 0x2845a6408789de 0xe8c10383cd0e16 0x2e02050c0030692) (w 0x20441b182f10782 0x1e5c1a481750142 0x204c00183a3010e 0x7c0098b6700c2)) (q (w 0x7740fe84df09de 0x14140df816c8027 0x1862d18150803f 0x21e28f852f005d) (w 0x2860e680cf11d1 0x1bc2067c09f0689 0x3ce18b89af06ba 0x1be208bc0d30cad))) (q (q (w 0x14f405e411f8526 0x57c022834503a2 0xa144264045841a 0x6bc2c18840817b) (w 0x206040825882a3 0x17720a9c1110ec9 0xaba0abc5cd03a6 0xc742664159862e)) (q (w 0x1b439b41698632 0xa405d406d8eda 0x15f42e183fd0d26 0x111c054402981a2) (w 0x5b613887968177 0x5c007829b0d5d 0x5b60b687f482eb 0x1db43bc80230ded)))))) (q (q (q (q (q (w 0x2d8c59487568307 0x640ba418b9112 0x1af417386c082eb 0x6be120821a8333) (w 0x6d637f80230f91 0xf4a0dcc26f0e1d 0x2be403f41cd87aa 0x1fe59081d30bb2)) (q (w 0x74e182827506dd 0x1ba0fdc5150461 0x1be27780b103ba 0x5c2058c2350e31) (w 0x17f4157417185d2 0x1cc2100c72f03ff 0x2da4378420585fa 0x2da438a42078046))) (q (q (w 0x1cc452c872e8423 0x2e10087190016 0x4ec02b805101d1 0x2dac011830d118e) (w 0x299c319861904fa 0x13a4509820f1082 0x35c18b405183ba 0xb9415787310c56)) (q (w 0x144129825514b2 0x1ac44b688410afe 0x1c4c005872f0e36 0x842005c2010e32) (w 0x2c38b86f10222 0x80438c872f0046 0x30c08887148017 0x1c6439780230de2)))) (q (q (q (w 0x522005c00b0402 0xc6c2ec8b3d085e 0x2c2e385f1006e 0x34416086f0806f) (w 0x85c053867880af 0x15c14e819b023a 0x258c13581d101b2 0x9d400582eb057a)) (q (w 0x1c4c38c80e30e2a 0x461f5801080af 0x1cc40f085310165 0x1c5400584ab03b6) (w 0x8c38986f10186 0xae4395405780ae 0x15e005871300ae 0x1c9c1b281e10389))) (q (q (w 0xaac0058731018e 0x1cac01b805703fa 0x33409981f880af 0x57c02b8715029a) (w 0xdc39880c70e4e 0x1734005872b0042 0x76c0ff87188017 0x2c25580370e62)) (q (w 0x2c10387168017 0xdc1618718806f 0x1c5201bc00b0e2e 0x1c5c102803703ca) (w 0xb9c38c40378016 0x1cbc0058717006e 0x53c0ca83868017 0x7a01bc0ff00d6))))) (q (q (q (q (w 0x2c392401f84c2 0x15e28181968017 0x2062053c34904ad 0x5ec005400d801a) (w 0xde0af80368167 0x26417540c3883e 0x288c4c585d8818f 0x3363d083630782)) (q (w 0x83401b829706f5 0x1ac283832902be 0xa8c0064037883e 0x1cdc011874281af) (w 0x38e2a5839881b3 0x166407185210a2d 0x38e1cc82270b2a 0x3a603a81bd0235))) (q (q (w 0x3fe07d80070019 0xdd2099c22103d1 0x17209dc0ff02ee 0x1e6c0b5813b00ea) (w 0x8d404d405d82f2 0xa040bc80e30ea6 0x111c367413b80ba 0x38c2ca8189001e)) (q (w 0xdd407f405d80ba 0x17609d817700ba 0x7a413281bd045d 0xb7c140822901c7) (w 0x17409b812f0866 0x44437e405d80ea 0x17414782810e76 0x24e41ba405d851a)))) (q (q (q (w 0x4ee1ae800a81ff 0x20b20a4caf90015 0x76c3fa414d830a 0x5bc005414f8f2e) (w 0x5e60bf800a82df 0x55a0bdc1b90f35 0xc2c1af838b0756 0x5fe00982b082af)) (q (w 0x1dec3bf83710655 0x13a427981fd0ee6 0xab4123418589de 0x6541a8832307d2) (w 0x1f4c070820d033e 0x13cc0ef80230e1e 0x13bc182814f09d2 0x53c0064195801a))) (q (q (w 0xd6c1c88010832f 0xc2c0fc81930066 0x6540cb85cd01de 0x13bc279830509be) (w 0x132008c4e901c2 0x137c121889503c2 0x200c27780110ffe 0x8640bf40118022)) (q (w 0x173436783270876 0x1ffc0ef88030616 0xce2d084ef09d2 0x11601085a10089) (w 0x11454e834f0eb1 0x13a400984f309be 0x3400881850066 0x342778305029e))))))))) (q (q (q (q (q (q (q (q (w 0xce03d800c8023 0x1f4a022c4e9069d 0x2a743b4404d82b2 0x4c001804502b2) (w 0x4e0198011001a 0xc9c0ef8bb71209 0x13a43c1830b0b9a 0x4600880330026)) (q (w 0x2a009c1010015 0xce01182930726 0x77c01981570fa5 0x4427784e909e6) (w 0xc14277814f001a 0x17f403f4011801a 0x443cb800b1022 0xf0c005403389de))) (q (q (w 0x13a415b8032808b 0x1e0c0e9817e80f7 0x1e0a03fc5a105ce 0x3be40180e18006) (w 0xcc26f805900fd 0x1643b4407f801a 0x1ec01984df00fe 0x1ee0ac876880b3)) (q (w 0x1e6a03fc1590f35 0x16415a875301aa 0xcc274801109be 0xed41e380048023) (w 0x16609b800a8067 0x3206ac2ed0019 0xd84006415786e6 0x2c12f87f882ff)))) (q (q (q (w 0xe7c25c41858ebe 0x2e40b341938736 0x2e602988f7020a 0x2e425a833101ed) (w 0x64c4e283cf0926 0x121403e8681151a 0x10ec2408855077e 0x230429881630bba)) (q (w 0x1ea436a825304aa 0x4ac00387f50b9a 0xa842f080110b42 0x460c282810ff2) (w 0x440958a7f000d 0x463fc85cd03c6 0x443a180570ebd 0x2a02bc7f901ce))) (q (q (w 0x2543f8808702ba 0x120c21d845508b6 0x1c0ac8163090a 0x15e3fc830500ae) (w 0xc34052810d02e5 0xb140b1877901ba 0x1b5412d824b0526 0x15c00887430b42)) (q (w 0x440f3875e8023 0x5643fc85cd0016 0x29643fc40118ff2 0x68a008c011001a) (w 0x2a02bc265023a 0x104006407d925e 0x21e2f8800c8083 0x8ca052c2fd0019))))) (q (q (q (q (w 0x73411f409d813a 0x4bc04b825d024e 0x2e61cc80750452 0x14c411281f103d1) (w 0xbfc1cc81ed062a 0x3c41148007001a 0x1bd402e80bb00ea 0x2ee3b480110046)) (q (w 0x145c09284a70649 0x1cc04b40f185c2 0xbcc08c873a81ef 0x32082c189125e) (w 0x414003812b86ea 0x8c2e6808b020b 0x224082408b8022 0x1da42e6808b01ee))) (q (q (w 0x22605d80110046 0x1c00681350ed1 0x113c29780110046 0x1524078408b8ed2) (w 0x440118007001a 0x22c4dc88490a3e 0xe6403c80bb0b9a 0x1da437a805d0112)) (q (w 0x3417f80110046 0x22e0088023000e 0x111c29480f11371 0x174124824f0da6) (w 0x17340c480230dea 0x239408c838e81e3 0x3c41cc80791372 0x2ec044808b0312)))) (q (q (q (w 0x1da42e680230dea 0x32044c00b0022 0x22e52c85cd0322 0xe6403a80b9026d) (w 0x340c682ff0dfa 0xe6425440b9925e 0x70c07082f905f6 0x76c19c86fd0092)) (q (w 0x1c3c005892f0172 0x224024c0110046 0x44044808b0173 0xf419786bc8113) (w 0x1d4071403b8076 0x43c08c81230dfa 0xa441c68397044a 0x2c0dc805d125e))) (q (q (w 0x1dc0998096807b 0x24e40838a290246 0x402045c05d0152 0x2c148808b0092) (w 0x28a2024c03d0372 0x4bc05a81270752 0x19449c817704c6 0x3a404b406580e6)) (q (w 0x24bc09281230dfa 0x41c04481008117 0xf402480650116 0x2c14881b900ba) (w 0x340738006807b 0x12601e80fb06ea 0xbe0068ab1005d 0xf202ec08902b1)))))) (q (q (q (q (q (w 0x2241ae40658636 0x2c01e80650117 0x1734182802f0522 0x5dc039803d00f2) (w 0x3fa017c00b0092 0xe3c003800d0116 0xbc1c688e50232 0x124039817700f2)) (q (w 0xf4005829101f6 0x8c04480f2800f 0xa44003802f8022 0x8c0084007807a) (w 0x1260088790807b 0x2b2008c1db0021 0x84050406584da 0x56146801480f3))) (q (q (w 0x56a031c2d100c5 0x16842f2408b87c2 0x2a62e3800c8143 0x32056c5b90019) (w 0x173c00640b58b6e 0x3860b2800c8177 0x32071c5f90019 0x73c00640e78a92)) (q (w 0x3c617a800c81d3 0x3207bc2f70019 0xbfc00640ff8602 0x4161ce800c8203) (w 0x2a006c5ef0019 0x49c0054107824a 0x1de03b800a8233 0x2a091c1770015)))) (q (q (q (w 0x1d4005412582fa 0x1ce039800a80eb 0x2a093c16b0015 0x4bc00541318262) (w 0x4be29082828017 0xa6406982770365 0x41c08740d3853e 0x5408c82e0821f)) (q (w 0x2940fb40158446 0x27c00e41338202 0x25c0398058803b 0x4de01081c0826b) (w 0x26ca056c0ad0019 0x5fc056415b82ea 0x3dc0788096815b 0xd24166825681e3))) (q (q (w 0x5c192808e81ef 0x3e00782a50032 0x5e0ab80b50019 0xbaa00cc04516a5) (w 0x1d402c408f80e6 0xea40158238816b 0x122015c0710762 0x21c15740718046)) (q (w 0xd4015834082af 0x41c35581c700b6 0x48c0058059129a 0x3fc12e809700e6) (w 0x22841408101002a 0xd6182814f02da 0x2a02dc0e7025d 0x7540d9414f820e))))) (q (q (q (q (w 0x14f40a8804082bb 0x436086808082c7 0x1e5a0b2c0c5041e 0xd6408803503fe) (w 0x520b3c0d1121d 0xd40a94015851a 0x54e1d6894e806b 0x8b201ac0351021)) (q (w 0xf4c1d9802b0446 0x1640058119020e 0x40409a402b80e6 0x2564007405981fe) (w 0xd5409581f701ae 0x4044508015014a 0x3e02080e102fe 0x3f41d682690add))) (q (q (w 0x58c0bf800f0256 0x28c32381aa814b 0x292c01284950002 0x13b459784b90962) (w 0x23b40664001865a 0x3a012c0070f36 0x3e0ac87d313aa 0xaa416380a50f05)) (q (w 0x56401a800f0336 0x4c082805a801f 0xebc1d183c9000a 0x5640bf8769001e) (w 0x1605980250092 0x1600281590e99 0x1e2c1d180ff0505 0x5c3c98905065a)))) (q (q (q (w 0x640ad80bb01ce 0x5fc21d80450286 0x5e40808096801f 0x3c012c05902de) (w 0x3e00280350092 0x94405680510305 0x74097856d020a 0x241419681b50746)) (q (w 0x2ec07380170486 0x1140a1801902ea 0x5fc35686fb0876 0x1c3a00bc0250046) (w 0x5c024401981e6 0x3e0028035001e 0x3c00280d90de5 0x3e0d28212800b))) (q (q (w 0x994059807302a5 0x12401180190256 0x1606a800500fe 0xaa00bc0b90f35) (w 0x16002812b04d2 0x4aa00ec0731299 0x16002817b0246 0x33a011c0710f35)) (q (w 0x55c00240258082 0x10407a800c800b 0xb6c53d8614801b 0x176a028c0fb0eda) (w 0x1e4a02cc5d9066e 0x2b4c1534037806e 0x16e11c80750282 0x1c60918127012d))))))) (q (q (q (q (q (q (w 0x25e4fd80a910e5 0x22c52f843f0001 0xa3c0874001865a 0xde01b878a8117) (w 0x3c2051c8b7035d 0x12052c313024a 0x2344144400581aa 0x38c13380a48153)) (q (w 0xccc0ae8038814b 0x1f4c0a583f9083e 0x45c06583f50362 0x168401a84ef025a) (w 0x1400188030f7a 0x9d405b80c08073 0x48405f40ad8b42 0x21604281b30c76))) (q (q (w 0xfc0ee816900dd 0xbaa01fc4e10922 0x5244f2402b8056 0xc0c02c85cb0a62) (w 0x7440fa821680b3 0x14f403084cb068e 0x1ac283841f027e 0x1e2c3c9853103c2)) (q (w 0x142d080110f36 0x18601a84e10922 0x28a037c2870fa5 0x994037806b0a0e) (w 0x99403082d30556 0x1f4a030c0050006 0x7fc02b88030186 0x44030803705a6)))) (q (q (q (w 0x7ea01bc0050006 0x15e2ef80b10336 0x4a2030c1110e1d 0xa432f8493034e) (w 0x278c0d082e3010a 0x264c06e88770096 0xdc0d6806101a2 0xaac01d80110b42)) (q (w 0x9d401a80050212 0x8c411280b08053 0x66c3cd81e10bbe 0xd4155803b025a) (w 0xdc0478238806f 0x13b41018000806f 0x146401b4001806a 0xa4096819b0002))) (q (q (w 0x99401a82ab0076 0x282014c0050022 0x14f427081d10412 0x116c09f83670436) (w 0x78403585070596 0x1e2c3b6806d0a62 0xde00280350f36 0xde01b82e70eed)) (q (w 0x34409f8057043d 0x1e2c08f853103c2 0xee13280050f36 0xec02bc2e706dd) (w 0x140088265006e 0x2a8c48240378052 0x15c3cd806d03c2 0xcb40cc80010a32))))) (q (q (q (q (w 0x3440a24001806a 0x1e6c08f853103c2 0x402b8005006a 0x140088029006e) (w 0x1cdc2fe80588003 0x4400080298e9a 0x6ec02d4001800a 0x9943cd87530a62)) (q (w 0x7fc5b28768806f 0x440008029006e 0x17f40eb4001800a 0x600087f90092) (w 0x14c47580db02c9 0x142d0810d1462 0x1fa014c03509de 0x2ba01bc0050022))) (q (q (w 0x15201dc60904f6 0x3dc3a640538276 0x2d4439b405580a6 0x15602a80050022) (w 0x6a41f083e30339 0xcb44e483fd0342 0xe9403287d309da 0x5643de86e90a32)) (q (w 0xf24019891e80af 0x1341da83a30a0e 0x5640b388f91006 0x1cc076403381a2) (w 0x15c09c82eb009a 0x53400c80d10066 0x56413383490e9a 0x61c02a803500f6)))) (q (q (q (w 0xce002801100fe 0xb3c00581070279 0x2a2026c769011e 0x34444c88df0206) (w 0xd40d284ef166a 0x2d0c16e800a80ab 0xdbc04c80c10b06 0x99c173808f05d6)) (q (w 0x6459a81590f7a 0x13bc00285a10022 0x2e0c380350066 0x27541e4875d0025) (w 0x25340c087d30226 0x23c17581a5075a 0x99c1a480a7009a 0xcc01a800b02b2))) (q (q (w 0x1fe2005c037030e 0x2e005804900a6 0x4e13c80cb0539 0xfd401c84931581) (w 0x13bc0d281d3123a 0x168401a800b0002 0x5c4002801106de 0xce3878171009a)) (q (w 0x13c062810d0415 0x13bc59a80110362 0x142d0803501ba 0x2d64064800b0002) (w 0x2c00080550ed2 0x69a01bc0050022 0x3140a3810b091e 0x27c18781d103b2)))))) (q (q (q (q (q (w 0xa4086803f0fa6 0x200c01b804b1386 0x3742778b350006 0x168401a80550ed2) (w 0x14008800b0002 0x14008836f0066 0xb8c01d865e8053 0x4408b883b0196)) (q (w 0x168401a800109de 0xa2019c0050016 0x7fc374402983fe 0x28fa014c2e70052) (w 0xa601487bd02c2 0x1b043c380331239 0x2c3b680350002 0xce00280110052))) (q (q (w 0x62c14081071225 0x47c3c980330ea6 0x7f43b680510006 0xa401a800b0002) (w 0x34a001c0050022 0x142c1998083078a 0xfd4058814b07f2 0x4c00785df0362)) (q (w 0x1d4c0d2811703c2 0x4277811f16d2 0x1e1c2d080350016 0xa43cd85310d82) (w 0x3e00180050022 0x54058810f0ead 0x9fc15f85cd012a 0xc00780550ea6)))) (q (q (q (w 0x14c43c3800b0002 0xa400280110f36 0x2c133802a8003 0xc09282ea8007) (w 0x6000804903fe 0x2dc40004003869e 0x2e14a8000800b 0x2007c5050001)) (q (w 0x140c00040118156 0x5629680008027 0x2014c4c30001 0x1404000402b867a) (w 0xd625f80008067 0x201bc8b30001 0xc2c0004039912a 0xfe29c80008077))) (q (q (w 0x2025c0670001 0xc1c000404d81d6 0x6e00d8000809f 0x2028c21d0001) (w 0x84000405585ae 0x15e06f80008043 0x202cc0f90001 0x8dc000405b811a)) (q (w 0x18e031800080c3 0x2004c0090001 0x1e4000402d805a 0x19e0db800080cb) (w 0x2013c0270001 0x7c000406b8392 0x1b60df8000803f 0x2037c1cb0001))))) (q (q (q (q (w 0x4dc0004073817a 0x60e2800080f3 0x7bc02c407f810e 0x60f0800080b3) (w 0x152041c06d00ad 0x8404f820d049a 0x6c026405582be 0xc44567404d8042)) (q (w 0xc403682eb0022 0x1b413080270472 0x99c1184011823a 0x834028824d0126) (w 0x8e2028c021013e 0xde01b80858062 0x44028838b0099 0x4600a80ef02be))) (q (q (w 0x9a028c08300a9 0x9e0368261010a 0x15606889c30159 0x1ef43c187690e9a) (w 0x14401387f90e1e 0xdda013c0111626 0xdc03b8067029e 0x6c133804d007e)) (q (w 0x3bc013805102e2 0x15a008c0111626 0x1400840278376 0x4400180168023) (w 0xe201fc1ff0023 0x1d4c01cc01b03c2 0xc01f80110112 0x16201fc0d50023)))) (q (q (q (w 0x5a026c0e101d2 0x940064051807e 0x38401089fb0136 0x404487530b9a) (w 0x4402880890ea6 0x103c0214001807e 0x8403881150aba 0xb402f81a307ae)) (q (w 0x240f5831f00ca 0xd401382d100c6 0x5ec08e80210376 0xfc00880e1009a) (w 0x222409940098002 0x10400d8046801b 0x4400680e10042 0x1fa000c0090002))) (q (q (w 0x4008808700b6 0x260f987528003 0xe8c13380150ae1 0x50c4dc400d8692) (w 0x1c3cd4011808a 0x3942b840218ed2 0x6c1a48267002a 0xda00dc0210002)) (q (w 0xc00d4025802a 0xb9c000c00102b2 0xac03780288037 0xc00d8020804f) (w 0xe402e87528007 0x1b3a00dc0030036 0xf742e6803b0aea 0xb0c02485cd00f2)))))))) (q (q (q (q (w 0x600080030036 0x46c048806905d5 0x3c130806d127e 0x15405240038002) (w 0x23c00182d90e9a 0x1ef438787690f06 0xc7a001c2e70ff2 0xcc0258029004e)) (q (w 0xc039806b002a 0x99c00e82ee8007 0x1e0a007c00302e2 0x763a6801b92da) (w 0xc00f800f0ed2 0xe0018b630002 0xe00180330019 0xe00185fd00b5))) (q (q (w 0x98403680130049 0x31c040400d8006 0x77406e8543031e 0x1d443ac86f502a2) (w 0xc18286b90e66 0x34000801d0002 0xc404e400f85ce 0x1b40278015042a)) (q (w 0xc169801304da 0x6c00040038002 0xb9c3b480030e9a 0xe06a81ff001e) (w 0xc029800d0e99 0x14c173801a801b 0xc006807b0002 0xe0118001800a)))) (q (q (q (w 0xa006c53102a9 0x47c02480090222 0x265a880038002 0x4004800b0005) (w 0xc04b817a8007 0xf400c40038002 0x14001802f0172 0x2600080168007)) (q (w 0x42005c0010f35 0x2cc03a80b500c2 0x2400580070e76 0x1c39d40098006) (w 0x4004806f0eae 0x22400687528013 0x22006c5cd02b2 0x26000800d00fa))) (q (w 0x22c05980110261 0x240018007020e 0x4006800b0112 0xa) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h62 h64 h74 h86 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4142,(R u1 Z5 1),(R u1 Z5 1)⟩,Z974,Z2170,(R u120 Z3310 120)⟩,⟨(R u7 Z315 7),(R u121 (R u93 Z1268 93) 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u95 (R u93 Z1595 93) 95),(R u120 Z2685 120),Z3949⟩,⟨Z801,(R u37 Z1879 37),(R u57 Z2926 57),Z4045⟩⟩,⟨⟨(R u1 Z38 1),(R u93 (R u86 Z1051 86) 93),Z2267,Z3385⟩,⟨(R u7 Z342 7),(R (R Z1336 u94 94) u122 122),(R u121 Z2523 121),Z3823⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u101 (R u65 Z1698 65) 101),(R u120 (R u86 Z2783 86) 120),(R Z3969 u14 14)⟩,⟨Z873,(R u37 Z1910 37),(R u60 (R u57 Z3000 57) 60),Z4080⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1148 7),(R (R Z2353 u14 14) u62 62),Z3470⟩,⟨(R u65 Z424 65),Z1391,(R Z2592 u122 122),Z3909⟩,⟨(R u7 Z720 7),(R Z1759 u106 106),Z2821,Z3989⟩,⟨Z904,(R u101 (R u71 Z1997 71) 101),Z3105,Z4101⟩⟩,⟨⟨Z182,(R u86 Z1219 86),Z2394,Z3602⟩,⟨Z503,(R (R u93 Z1498 93) u94 94),(R u60 Z2649 60),Z3927⟩,⟨Z776,Z1831,(R u120 Z2894 120),Z4026⟩,⟨Z932,(R u57 Z2070 57),Z3211,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z991 u28 28) u148 148),(R (R Z2194 u44 44) u171 171),Z3321⟩,⟨(R u71 Z320 71),(R u121 Z1276 121),Z2485,Z3745⟩,⟨Z579,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2697 u124 124),Z3953⟩,⟨Z808,(R u101 Z1890 101),(R u121 Z2935 121),Z4066⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1067 93),(R (R Z2275 u106 106) u124 124),Z3412⟩,⟨(R u71 Z362 71),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2537,Z3866⟩,⟨(R u93 Z644 93),Z1723,(R u120 Z2790 120),(R Z3973 u14 14)⟩,⟨Z884,(R u101 Z1933 101),(R u57 Z3010 57),(R Z4085 u106 106)⟩⟩,⟨⟨Z141,(R u95 (R u71 Z1169 71) 95),Z2369,Z3493⟩,⟨Z444,Z1425,(R Z2615 u179 179),Z3914⟩,⟨(R u71 Z736 71),Z1773,(R u120 Z2834 120),Z3993⟩,⟨(R u86 Z908 86),Z2022,(R u121 Z3136 121),(R Z4105 u106 106)⟩⟩,⟨⟨Z186,(R u120 (R u86 Z1224 86) 120),Z2411,Z3632⟩,⟨Z515,(R u95 (R u93 Z1581 93) 95),(R u60 Z2656 60),(R Z3935 u62 62)⟩,⟨(R Z780 u14 14),(R (R Z1844 u44 44) u164 164),(R u120 Z2907 120),(R Z4032 u62 62)⟩,⟨Z945,(R u121 Z2102 121),(R (R (R Z3234 u31 31) u64 64) u191 191),(R Z4128 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4156 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z996 u28 28) u148 148),Z2217,Z3325⟩,⟨(R u71 Z328 71),Z1288,(R u57 Z2490 57),Z3753⟩,⟨Z591,(R u95 Z1639 95),(R Z2722 u181 181),Z3959⟩,⟨(R u1 Z821 1),(R u101 Z1896 101),(R u121 Z2939 121),(R Z4070 u106 106)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u86 Z1124 86) u94 94),(R u101 Z2307 101),Z3420⟩,⟨(R u71 Z369 71),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R Z2562 u58 58) u178 178),(R Z3897 u14 14)⟩,⟨(R (R Z701 u74 74) u94 94),Z1728,(R u120 (R u86 Z2794 86) 120),(R Z3979 u14 14)⟩,⟨Z892,(R u101 Z1939 101),(R u57 Z3014 57),Z4089⟩⟩,⟨⟨Z160,Z1182,(R Z2376 u106 106),Z3505⟩,⟨Z456,Z1434,(R Z2620 u179 179),Z3919⟩,⟨(R u71 Z746 71),Z1799,(R u120 Z2841 120),Z4017⟩,⟨Z917,(R u120 Z2049 120),(R u121 (R u93 Z3144 93) 121),Z4109⟩⟩,⟨⟨(R u86 Z285 86),(R u120 Z1228 120),Z2430,Z3647⟩,⟨Z525,(R u95 Z1585 95),Z2663,(R Z3939 u14 14)⟩,⟨Z790,Z1861,(R u120 Z2911 120),Z4037⟩,⟨Z952,Z2122,(R u120 Z3292 120),(R Z4132 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4167 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1020,Z2221,Z3352⟩,⟨Z334,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u57 Z2503 57),Z3813⟩,⟨(R Z595 u74 74),(R u37 (R u1 Z1672 1) 37),Z2753,(R Z3965 u14 14)⟩,⟨Z859,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121),Z4074⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u86 Z1128 86) u94 94),Z2325,Z3430⟩,⟨(R u1 Z389 1),(R u95 Z1373 95),(R (R Z2567 u58 58) u178 178),Z3903⟩,⟨(R u7 Z707 7),Z1750,(R u86 Z2798 86),Z3985⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),(R u121 Z3038 121),Z4093⟩⟩,⟨⟨Z164,(R (R Z1206 u22 22) u56 56),Z2385,Z3551⟩,⟨Z493,(R Z1444 u124 124),Z2644,Z3923⟩,⟨Z764,Z1818,(R u120 Z2887 120),Z4022⟩,⟨Z922,(R u120 Z2056 120),(R (R Z3206 u94 94) u122 122),(R Z4115 u106 106)⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1245 57),Z2439,Z3663⟩,⟨Z540,(R u95 (R u93 Z1590 93) 95),Z2677,Z3945⟩,⟨Z796,Z1868,(R u57 Z2922 57),(R Z4041 u106 106)⟩,⟨Z966,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3299 120),(R (R Z4138 u62 62) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4145 u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,Z976,Z2188,Z3317⟩,⟨(R u7 Z316 7),(R u121 Z1270 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u95 Z1604 95),(R u120 Z2686 120),Z3950⟩,⟨Z802,(R u37 Z1880 37),(R u57 Z2927 57),(R Z4048 u62 62)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 (R u86 Z1054 86) 93),(R (R Z2270 u106 106) u124 124),Z3386⟩,⟨(R u7 Z343 7),(R (R (R Z1337 u74 74) u94 94) u122 122),(R u121 Z2525 121),Z3824⟩,⟨(R u93 Z628 93),(R u101 (R u65 Z1703 65) 101),Z2784,(R Z3970 u14 14)⟩,⟨Z878,(R u37 Z1911 37),(R u60 (R u57 Z3001 57) 60),Z4082⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),Z2358,Z3471⟩,⟨(R u65 Z428 65),Z1421,(R Z2593 u122 122),Z3910⟩,⟨(R u7 Z723 7),(R Z1760 u106 106),Z2824,(R Z3990 u106 106)⟩,⟨Z905,(R u101 (R u71 Z1999 71) 101),(R u57 Z3116 57),Z4102⟩⟩,⟨⟨Z183,(R u86 Z1220 86),Z2401,Z3603⟩,⟨Z509,(R (R (R (R Z1524 u14 14) u22 22) u29 29) u62 62),Z2650,Z3928⟩,⟨Z777,(R (R Z1839 u44 44) u164 164),(R u120 Z2896 120),Z4027⟩,⟨Z935,(R u57 Z2074 57),Z3225,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4151 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z992 u28 28) u148 148),(R (R Z2195 u44 44) u171 171),Z3322⟩,⟨(R u71 Z321 71),(R u121 Z1277 121),Z2486,Z3746⟩,⟨Z580,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2700,Z3954⟩,⟨Z809,(R u101 Z1891 101),(R u121 Z2936 121),Z4067⟩⟩,⟨⟨(R u65 Z64 65),(R u86 Z1105 86),Z2276,Z3413⟩,⟨(R u71 Z364 71),Z1341,Z2541,Z3868⟩,⟨(R Z647 u69 69),Z1724,(R u120 Z2791 120),(R Z3974 u14 14)⟩,⟨(R Z885 u22 22),(R u101 Z1936 101),(R u57 Z3011 57),(R Z4086 u106 106)⟩⟩,⟨⟨Z155,(R u95 (R u71 Z1172 71) 95),Z2370,Z3495⟩,⟨Z450,Z1428,(R Z2616 u179 179),Z3915⟩,⟨(R u95 (R u71 Z739 71) 95),Z1787,(R u120 Z2836 120),Z3994⟩,⟨(R u86 Z909 86),Z2026,(R u121 Z3137 121),Z4106⟩⟩,⟨⟨Z187,Z1225,Z2414,Z3633⟩,⟨Z519,(R u95 (R u93 Z1582 93) 95),Z2657,(R Z3936 u62 62)⟩,⟨Z785,Z1846,(R u120 Z2908 120),Z4033⟩,⟨Z947,(R u121 Z2106 121),(R (R (R Z3235 u31 31) u64 64) u191 191),(R Z4129 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4157,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,Z2218,Z3327⟩,⟨(R u71 Z331 71),Z1293,(R u57 Z2493 57),Z3754⟩,⟨Z592,(R Z1658 u94 94),(R u101 Z2729 101),(R Z3960 u14 14)⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),(R u121 Z2940 121),Z4071⟩⟩,⟨⟨(R u65 Z71 65),(R u86 Z1125 86),(R u101 Z2311 101),Z3424⟩,⟨(R u71 Z370 71),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R Z2563 u58 58) u178 178),(R Z3898 u14 14)⟩,⟨(R Z702 u94 94),Z1729,(R u120 (R u86 Z2795 86) 120),Z3981⟩,⟨Z894,(R u101 Z1940 101),(R u57 Z3015 57),Z4090⟩⟩,⟨⟨Z161,Z1187,(R Z2377 u106 106),Z3506⟩,⟨Z460,Z1437,Z2641,Z3920⟩,⟨(R u95 (R u71 Z748 71) 95),Z1813,Z2843,Z4019⟩,⟨Z918,Z2052,(R u121 (R u93 Z3149 93) 121),(R Z4112 u62 62)⟩⟩,⟨⟨(R u86 Z287 86),Z1235,Z2432,Z3649⟩,⟨Z526,(R u95 Z1586 95),(R u60 Z2667 60),Z3940⟩,⟨Z791,Z1865,(R u57 Z2919 57),Z4038⟩,⟨Z958,Z2124,Z3293,(R Z4133 u106 106)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1021,Z2222,Z3353⟩,⟨(R u7 Z339 7),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2506 57),Z3820⟩,⟨(R Z596 u74 74),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2777 u22 22) u56 56) u62 62),(R Z3966 u14 14)⟩,⟨Z864,(R u37 Z1906 37),(R u121 Z2944 121),(R Z4077 u62 62)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1129,Z2329,Z3446⟩,⟨(R u1 Z398 1),(R u95 Z1374 95),(R Z2588 u122 122),Z3904⟩,⟨(R u7 Z710 7),Z1751,(R u86 Z2799 86),Z3986⟩,⟨(R u86 Z901 86),(R u37 (R u7 Z1973 7) 37),(R u121 Z3039 121),Z4094⟩⟩,⟨⟨Z178,(R u86 Z1209 86),Z2388,Z3598⟩,⟨Z496,(R Z1445 u124 124),Z2645,Z3924⟩,⟨Z765,Z1819,(R u120 Z2888 120),Z4023⟩,⟨Z924,(R u120 Z2057 120),(R (R Z3207 u94 94) u122 122),Z4116⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1250 57),Z2444,Z3665⟩,⟨Z546,(R u95 (R u93 Z1591 93) 95),(R u120 Z2679 120),Z3946⟩,⟨Z797,Z1869,(R u57 Z2923 57),Z4042⟩,⟨Z969,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z3304 120),(R Z4139 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4146,(R u1 Z15 1),(R u1 Z15 1)⟩,Z977,(R (R Z2191 u44 44) u171 171),Z3318⟩,⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,Z2689,(R Z3951 u106 106)⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4049⟩⟩,⟨⟨(R u1 Z43 1),(R u93 (R u86 Z1058 86) 93),(R (R Z2272 u106 106) u124 124),Z3388⟩,⟨(R u7 Z344 7),(R (R Z1338 u74 74) u122 122),(R u121 Z2529 121),Z3825⟩,⟨(R u93 Z631 93),(R u101 (R u65 Z1704 65) 101),(R u86 Z2786 86),(R (R Z3971 u14 14) u106 106)⟩,⟨Z879,(R u37 Z1913 37),(R u60 (R u57 Z3002 57) 60),Z4083⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u95 (R u71 Z1163 71) 95),Z2359,Z3472⟩,⟨(R Z436 u74 74),Z1422,Z2594,Z3912⟩,⟨(R (R Z728 u31 31) u143 143),(R Z1763 u106 106),(R Z2829 u56 56),Z3991⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R u57 Z3117 57),Z4103⟩⟩,⟨⟨Z184,(R u120 (R u86 Z1221 86) 120),Z2404,Z3604⟩,⟨Z512,(R (R (R (R Z1525 u14 14) u22 22) u29 29) u62 62),Z2651,Z3929⟩,⟨Z778,(R (R Z1842 u44 44) u164 164),(R u120 Z2903 120),Z4028⟩,⟨Z940,(R u57 Z2076 57),(R (R Z3232 u64 64) u191 191),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4152,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z994 u28 28) u148 148),Z2198,Z3323⟩,⟨(R u71 Z322 71),(R u121 (R u93 Z1279 93) 121),Z2487,Z3750⟩,⟨Z581,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u37 Z2703 37),Z3955⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R u121 Z2937 121),Z4068⟩⟩,⟨⟨(R u65 Z65 65),(R u86 Z1121 86),(R u37 Z2278 37),Z3415⟩,⟨(R u71 Z365 71),Z1355,Z2551,Z3895⟩,⟨Z687,Z1726,(R u120 (R u86 Z2792 86) 120),(R Z3975 u14 14)⟩,⟨(R Z887 u22 22),(R u101 Z1937 101),(R u57 Z3012 57),Z4087⟩⟩,⟨⟨Z157,(R u71 Z1174 71),Z2371,Z3496⟩,⟨Z454,Z1431,(R Z2618 u179 179),Z3916⟩,⟨(R u71 Z742 71),Z1788,(R u120 Z2837 120),(R Z3997 u62 62)⟩,⟨Z910,Z2029,(R u121 (R u93 Z3138 93) 121),Z4107⟩⟩,⟨⟨Z190,(R u120 Z1226 120),Z2418,Z3644⟩,⟨Z522,(R u95 (R u93 Z1583 93) 95),(R u60 Z2661 60),Z3937⟩,⟨Z787,Z1848,(R u120 Z2909 120),Z4035⟩,⟨Z948,(R u121 Z2109 121),(R (R (R Z3236 u31 31) u64 64) u191 191),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,Z2219,Z3328⟩,⟨(R u71 Z332 71),Z1294,(R u57 Z2497 57),Z3756⟩,⟨(R Z593 u74 74),Z1659,(R u101 Z2742 101),(R Z3962 u14 14)⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),(R u121 Z2941 121),Z4072⟩⟩,⟨⟨(R Z87 u74 74),(R (R u86 Z1126 86) u94 94),(R u101 Z2313 101),Z3425⟩,⟨Z386,(R (R Z1365 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3899⟩,⟨(R (R Z703 u74 74) u94 94),Z1732,Z2796,Z3982⟩,⟨(R u86 Z895 86),Z1958,(R u121 Z3036 121),Z4091⟩⟩,⟨⟨Z162,Z1199,Z2382,Z3545⟩,⟨(R Z461 u14 14),(R Z1442 u124 124),Z2642,(R Z3921 u106 106)⟩,⟨(R u95 (R u71 Z751 71) 95),Z1814,Z2850,Z4020⟩,⟨Z919,(R u120 Z2053 120),(R u121 (R u93 Z3150 93) 121),Z4113⟩⟩,⟨⟨(R u86 Z290 86),(R u57 Z1239 57),Z2435,Z3651⟩,⟨Z529,(R u95 Z1588 95),(R u120 Z2674 120),Z3942⟩,⟨Z794,Z1866,(R u57 Z2920 57),Z4039⟩,⟨Z961,Z2126,Z3294,(R Z4134 u106 106)⟩⟩⟩,⟨⟨⟨Z35,Z1022,Z2254,Z3382⟩,⟨(R u7 Z340 7),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3821⟩,⟨Z597,(R u37 (R u1 Z1678 1) 37),(R u120 Z2780 120),(R Z3967 u14 14)⟩,⟨Z866,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1135 7),Z2330,Z3449⟩,⟨(R u1 Z401 1),(R u95 Z1384 95),(R Z2589 u122 122),Z3905⟩,⟨(R u7 Z714 7),Z1754,Z2806,Z3987⟩,⟨(R u86 Z902 86),(R u37 (R u7 Z1974 7) 37),(R u121 Z3040 121),(R Z4099 u62 62)⟩⟩,⟨⟨Z179,(R u120 (R u86 Z1212 86) 120),Z2389,Z3599⟩,⟨Z499,(R u95 (R u93 Z1487 93) 95),Z2646,Z3925⟩,⟨Z768,Z1822,(R u120 Z2889 120),Z4024⟩,⟨Z926,Z2064,(R (R Z3209 u94 94) u122 122),Z4117⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1251 57),Z2450,Z3666⟩,⟨Z547,(R u95 (R u93 Z1592 93) 95),(R u120 Z2680 120),Z3947⟩,⟨Z798,Z1870,(R u57 Z2924 57),Z4043⟩,⟨Z970,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3305 120),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4147,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z982,(R (R Z2193 u44 44) u171 171),Z3319⟩,⟨(R u71 Z319 71),(R u121 (R u93 Z1274 93) 121),Z2484,Z3742⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1620,(R u120 Z2692 120),Z3952⟩,⟨Z804,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4065⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1064 93),(R (R Z2273 u106 106) u124 124),Z3390⟩,⟨(R u71 Z361 71),(R (R (R Z1339 u74 74) u94 94) u122 122),(R u121 Z2532 121),Z3854⟩,⟨(R u93 Z635 93),Z1712,(R u86 Z2788 86),(R Z3972 u14 14)⟩,⟨Z880,(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60),Z4084⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1167 71),Z2365,Z3488⟩,⟨Z443,Z1423,Z2613,Z3913⟩,⟨(R u71 Z733 71),Z1765,(R u120 Z2833 120),Z3992⟩,⟨(R u86 Z907 86),Z2011,(R u121 Z3132 121),Z4104⟩⟩,⟨⟨Z185,(R u120 (R u86 Z1223 86) 120),Z2409,Z3613⟩,⟨Z514,(R u95 (R u93 Z1580 93) 95),(R u60 Z2655 60),Z3930⟩,⟨(R Z779 u14 14),(R (R Z1843 u44 44) u164 164),(R u120 Z2906 120),Z4029⟩,⟨Z943,(R u57 Z2080 57),(R (R (R Z3233 u31 31) u64 64) u191 191),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4153,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z995 u28 28) u148 148),Z2205,Z3324⟩,⟨(R u71 Z327 71),(R u121 (R u93 Z1280 93) 121),Z2488,Z3752⟩,⟨Z582,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 Z2712 37),(R Z3958 u62 62)⟩,⟨(R u1 Z819 1),(R u101 Z1895 101),(R u121 Z2938 121),Z4069⟩⟩,⟨⟨(R u65 Z67 65),(R (R u86 Z1123 86) u94 94),(R u101 Z2304 101),Z3417⟩,⟨(R u71 Z368 71),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2560,Z3896⟩,⟨(R (R Z699 u74 74) u94 94),Z1727,(R u120 Z2793 120),(R (R Z3978 u14 14) u62 62)⟩,⟨(R u86 Z891 86),(R u101 Z1938 101),(R u57 Z3013 57),Z4088⟩⟩,⟨⟨Z158,(R u95 (R u71 Z1175 71) 95),Z2375,Z3501⟩,⟨Z455,Z1432,(R Z2619 u179 179),Z3918⟩,⟨(R u95 (R u71 Z745 71) 95),Z1791,(R u120 Z2839 120),Z3998⟩,⟨Z914,(R Z2034 u56 56),(R u121 Z3142 121),Z4108⟩⟩,⟨⟨Z284,(R u120 Z1227 120),Z2420,Z3645⟩,⟨Z523,(R u95 Z1584 95),(R u60 Z2662 60),Z3938⟩,⟨Z788,Z1858,(R u120 Z2910 120),Z4036⟩,⟨Z950,(R Z2112 u106 106),Z3258,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,Z2220,Z3351⟩,⟨(R u71 (R Z333 u69 69) 71),Z1305,(R u57 Z2499 57),Z3810⟩,⟨(R Z594 u74 74),(R u37 (R u1 Z1666 1) 37),Z2748,(R Z3963 u14 14)⟩,⟨(R u65 Z849 65),(R u101 Z1901 101),(R u121 Z2942 121),Z4073⟩⟩,⟨⟨Z88,(R (R u86 Z1127 86) u94 94),(R u101 Z2317 101),Z3427⟩,⟨Z387,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R Z2566 u58 58) u178 178),Z3900⟩,⟨(R (R Z704 u74 74) u94 94),Z1735,(R u86 Z2797 86),Z3984⟩,⟨(R u86 Z897 86),(R u37 (R u7 Z1962 7) 37),(R u121 Z3037 121),Z4092⟩⟩,⟨⟨Z163,(R (R Z1205 u22 22) u56 56),Z2383,Z3550⟩,⟨(R Z462 u14 14),(R Z1443 u124 124),Z2643,(R Z3922 u106 106)⟩,⟨Z758,Z1817,Z2858,Z4021⟩,⟨Z921,(R u120 Z2054 120),(R Z3205 u122 122),(R Z4114 u106 106)⟩⟩,⟨⟨(R u86 Z293 86),(R u57 Z1244 57),Z2437,Z3661⟩,⟨Z535,(R u95 Z1589 95),Z2676,Z3943⟩,⟨Z795,Z1867,(R u57 Z2921 57),Z4040⟩,⟨Z964,Z2135,(R u120 Z3298 120),(R Z4135 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1023,Z2258,Z3384⟩,⟨(R u7 Z341 7),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2519 121),Z3822⟩,⟨(R Z598 u74 74),(R u101 (R u65 Z1692 65) 101),(R u120 Z2781 120),(R Z3968 u14 14)⟩,⟨Z868,(R u37 Z1908 37),Z2999,Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1139 7),Z2340,Z3469⟩,⟨(R Z410 u137 137),Z1387,(R Z2591 u122 122),Z3906⟩,⟨(R u7 Z716 7),Z1757,Z2817,Z3988⟩,⟨(R u86 Z903 86),(R u101 (R u71 Z1988 71) 101),(R u121 Z3041 121),(R Z4100 u62 62)⟩⟩,⟨⟨Z181,(R u120 Z1217 120),Z2392,Z3601⟩,⟨Z500,(R u93 Z1490 93),Z2647,Z3926⟩,⟨Z775,Z1825,(R u120 Z2890 120),(R Z4025 u106 106)⟩,⟨Z928,(R u57 Z2067 57),(R (R Z3210 u94 94) u122 122),Z4118⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1265 121),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨Z557,(R u95 (R u93 Z1594 93) 95),Z2683,Z3948⟩,⟨Z799,(R u37 Z1873 37),(R u57 Z2925 57),Z4044⟩,⟨Z971,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3306,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
