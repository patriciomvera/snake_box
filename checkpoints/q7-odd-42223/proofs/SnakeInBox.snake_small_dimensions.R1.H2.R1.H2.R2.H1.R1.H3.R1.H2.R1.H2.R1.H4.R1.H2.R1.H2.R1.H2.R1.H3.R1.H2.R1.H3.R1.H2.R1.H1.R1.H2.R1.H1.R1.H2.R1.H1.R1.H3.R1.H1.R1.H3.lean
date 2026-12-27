import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2309368 : Store4 := (node (node (node (node (node (lf 286725) (lf 1695823) (lf 16912539772) (lf 286725)) (node (lf 18143619768341) (lf 59380608049188) (lf 548918) (lf 18143619768341)) (node (lf 56628540203047) (lf 17248886961) (lf 56628540203047) (lf 56628540203047)) (node (lf 12886417560) (lf 3195157) (lf 12886417560) (lf 12886417560))) (node (node (lf 1237127) (lf 8265082710607389065360) (lf 1278004) (lf 1237127)) (node (lf 6375612447) (lf 7047274597) (lf 138551351017536) (lf 6375612447)) (node (lf 8560081976655523119240) (lf 2072701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12953575599) (lf 3227975) (lf 12953575599) (lf 12953575599))) (node (node (lf 112711552966797) (lf 6376104027) (lf 11274936360) (lf 112711552966797)) (node (lf 123705863954589) (lf 15638012073) (lf 15436734566) (lf 123705863954589)) (node (lf 4228243495) (lf 69827176546366) (lf 4228243495) (lf 4228243495)) (node (lf 1153027619828400288) (lf 3178861) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 5436219409) (lf 53332622934096) (lf 15302230116) (lf 5436219409)) (node (lf 1351717) (lf 16980484325) (lf 1351717) (lf 1351717)) (node (lf 11879686313) (lf 3162371) (lf 11879686313) (lf 11879686313)) (node (lf 57179973951558) (lf 425991) (lf 57179973951558) (lf 57179973951558)))) (node (node (node (lf 1097860) (lf 909391) (lf 11543969816) (lf 1097860)) (node (lf 828750302635278472) (lf 61029808365639) (lf 15033172022) (lf 828750302635278472)) (node (lf 95668787273862) (lf 1153052362329948336) (lf 95668787273862) (lf 95668787273862)) (node (lf 12752076954) (lf 3178789) (lf 12752076954) (lf 12752076954))) (node (node (lf 40134925950981) (lf 52232641470535) (lf 13423050824) (lf 40134925950981)) (node (lf 35736342749209) (lf 7047274537) (lf 16912449603) (lf 35736342749209)) (node (lf 15772000427) (lf 68727664902204) (lf 15772000427) (lf 15772000427)) (node (lf 140200686117023) (lf 3244363) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1695889) (lf 68725987057741) (lf 126455112319016) (lf 1695889)) (node (lf 106113677893785) (lf 7449960547) (lf 17047347326) (lf 106113677893785)) (node (lf 16040452267) (lf 140754603065534) (lf 16040452267) (lf 16040452267)) (node (lf 1876169) (lf 3309935) (lf 1876169) (lf 1876169))) (node (node (lf 5570224147) (lf 1153045214564843680) (lf 442420) (lf 5570224147)) (node (lf 55528894308389) (lf 15906480301) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953460905) (lf 3285391) (lf 12953460905) (lf 12953460905)) (node (lf 1908937) (lf 12885426183) (lf 1908937) (lf 1908937)))) (node (node (node (lf 2483200005) (lf 1958095) (lf 10201096216) (lf 2483200005)) (node (lf 87971467575436) (lf 468430992672604198) (lf 12885450816) (lf 87971467575436)) (node (lf 216195324652584968) (lf 1007699) (lf 216195324652584968) (lf 216195324652584968)) (node (lf 35738356211759) (lf 3178801) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 79790579942186610048679940) (lf 47834259308566) (lf 15033663584) (lf 79790579942186610048679940)) (node (lf 53328528744465) (lf 7047028777) (lf 138551887888456) (lf 53328528744465)) (node (lf 130303739125901) (lf 17181941996) (lf 130303739125901) (lf 130303739125901)) (node (lf 35738289143840) (lf 3195219) (lf 35738289143840) (lf 35738289143840))) (node (node (lf 1695919) (lf 53332690034775) (lf 1409078) (lf 1695919)) (node (lf 123708011454621) (lf 1941613) (lf 126458870415456) (lf 123708011454621)) (node (lf 35737416572945) (lf 141304359002337) (lf 35737416572945) (lf 35737416572945)) (node (lf 1876101) (lf 3219847) (lf 1876101) (lf 1876101))) (node (node (lf 30238247673875) (lf 7181492323) (lf 647220) (lf 30238247673875)) (node (lf 95119098552453) (lf 69826438291503) (lf 95119098552453) (lf 95119098552453)) (node (lf 4026966036) (lf 3211529) (lf 4026966036) (lf 4026966036)) (node (lf 1695949) (lf 1695751) (lf 1695949) (lf 1695949)))) (node (node (node (lf 188423) (lf 12396576851988690042896) (lf 138548666662936) (lf 188423)) (node (lf 10738704524) (lf 130857454854310) (lf 12885606464) (lf 10738704524)) (node (lf 468400752277356552) (lf 8389615723) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 69823350956063) (lf 3244351) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 110512261177481) (lf 1646745) (lf 17046929534) (lf 110512261177481)) (node (lf 10625756950164884619280) (lf 128108608430249) (lf 15033172047) (lf 10625756950164884619280)) (node (lf 1062946280693858444) (lf 2089087) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1153027620231119024) (lf 3277149) (lf 1153027620231119024) (lf 1153027620231119024))) (node (node (lf 3288473609) (lf 69825498701855) (lf 1409103) (lf 3288473609)) (node (lf 8265006124671624741008) (lf 15906726117) (lf 139653278580836) (lf 8265006124671624741008)) (node (lf 106114751783085) (lf 17249050849) (lf 106114751783085) (lf 106114751783085)) (node (lf 98531217821735768159698950) (lf 1278087) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 47832447049751) (lf 59380608049250) (lf 15435874356) (lf 47832447049751)) (node (lf 30239321546787) (lf 17114718383) (lf 30239321546787) (lf 30239321546787)) (node (lf 4161200150) (lf 3260687) (lf 4161200150) (lf 4161200150)) (node (lf 6241787981) (lf 15033171975) (lf 6241787981) (lf 6241787981))))) (node (node (node (node (lf 286739) (lf 663631) (lf 17046683655) (lf 286739)) (node (lf 17593863946260) (lf 129757943210148) (lf 647222) (lf 17593863946260)) (node (lf 88858040197222780681601030) (lf 1153052362330144976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12416516248) (lf 3326229) (lf 12416516248) (lf 12416516248))) (node (node (lf 1368199) (lf 6107619411) (lf 1278006) (lf 1368199)) (node (lf 4228112407) (lf 57731273498697) (lf 139650862661696) (lf 4228112407)) (node (lf 8560118009301034123400) (lf 68727732019293) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12953575583) (lf 3342663) (lf 12953575583) (lf 12953575583))) (node (node (lf 918828891648401540) (lf 6241869907) (lf 13892911144) (lf 918828891648401540)) (node (lf 106113677910169) (lf 1049465172316979368) (lf 16912449615) (lf 106113677910169)) (node (lf 7449468967) (lf 69827176415294) (lf 7449468967) (lf 7449468967)) (node (lf 581699) (lf 3211631) (lf 581699) (lf 581699))) (node (node (lf 11879587985) (lf 53332622934048) (lf 15436447846) (lf 11879587985)) (node (lf 29139809902627) (lf 15906676909) (lf 29139809902627) (lf 29139809902627)) (node (lf 106114751766673) (lf 3195139) (lf 106114751766673) (lf 106114751766673)) (node (lf 468418346611163144) (lf 1105972) (lf 468418346611163144) (lf 468418346611163144)))) (node (node (node (lf 1089541) (lf 1712335) (lf 10200973336) (lf 1089541)) (node (lf 10671595675) (lf 61029808136231) (lf 15435874358) (lf 10671595675)) (node (lf 126455515504774) (lf 1153052362061512880) (lf 126455515504774) (lf 126455515504774)) (node (lf 68723839311925) (lf 3211559) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 22541666230281) (lf 47834326425623) (lf 1278031) (lf 22541666230281)) (node (lf 53328528793625) (lf 57731273269289) (lf 17046683715) (lf 53328528793625)) (node (lf 128654538801323) (lf 68727664771132) (lf 128654538801323) (lf 128654538801323)) (node (lf 1581121) (lf 3260747) (lf 1581121) (lf 1581121))) (node (node (lf 1302663) (lf 1567305453124927564) (lf 138549740404776) (lf 1302663)) (node (lf 123705863938201) (lf 7449960491) (lf 15435874390) (lf 123705863938201)) (node (lf 8781505959783715651750) (lf 1153061708313116862) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1646725) (lf 3342703) (lf 1646725) (lf 1646725))) (node (node (lf 29138736029715) (lf 6913040483) (lf 12885426228) (lf 29138736029715)) (node (lf 55528088969221) (lf 9298226494919463764140) (lf 55528088969221) (lf 55528088969221)) (node (lf 12953460881) (lf 3326211) (lf 12953460881) (lf 12953460881)) (node (lf 876621) (lf 12886007872) (lf 876621) (lf 876621)))) (node (node (node (lf 1351813) (lf 53331750395977) (lf 10201194520) (lf 1351813)) (node (lf 10738704538) (lf 495453140528185382) (lf 109964048269376) (lf 10738704538)) (node (lf 468400752277372964) (lf 811091) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 35738356211743) (lf 3326257) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 79791760533807327459983364) (lf 51682885550102) (lf 15302099044) (lf 79791760533807327459983364)) (node (lf 53330676293657) (lf 15638257893) (lf 139651399532616) (lf 53330676293657)) (node (lf 792728653582860428) (lf 2097405) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 35738154827808) (lf 3277139) (lf 35738154827808) (lf 35738154827808))) (node (node (lf 927837191354318982) (lf 69825498701915) (lf 12886310976) (lf 927837191354318982)) (node (lf 106113677861009) (lf 68726792478821) (lf 138553498501216) (lf 106113677861009)) (node (lf 1369121227842846736) (lf 17249067233) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1630279) (lf 10200743943) (lf 1630279) (lf 1630279))) (node (node (lf 30238650343447) (lf 6913024035) (lf 1695796) (lf 30238650343447)) (node (lf 125905692598437) (lf 13503516619794991923246) (lf 125905692598437) (lf 125905692598437)) (node (lf 3557064724) (lf 3162383) (lf 3557064724) (lf 3557064724)) (node (lf 1794255) (lf 1105999) (lf 1794255) (lf 1794255)))) (node (node (node (lf 319495) (lf 15101206729) (lf 139648178307096) (lf 319495)) (node (lf 1302559) (lf 1071984270166769830) (lf 123158187999296) (lf 1302559)) (node (lf 128105521160357) (lf 8389615707) (lf 128105521160357) (lf 128105521160357)) (node (lf 69823216672815) (lf 3277119) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 110512261243017) (lf 15101141145) (lf 11544100904) (lf 110512261243017)) (node (lf 10625756967207516225552) (lf 15638241481) (lf 15034081376) (lf 10625756967207516225552)) (node (lf 3288719399) (lf 69827243663423) (lf 3288719399) (lf 3288719399)) (node (lf 1153027620231119008) (lf 3342685) (lf 1153027620231119008) (lf 1153027620231119008))) (node (node (lf 5435957257) (lf 105785658223678075989245982) (lf 1695916) (lf 5435957257)) (node (lf 2617548835) (lf 16980484331) (lf 138553901154406) (lf 2617548835)) (node (lf 11879702701) (lf 17249050817) (lf 11879702701) (lf 11879702701)) (node (lf 113263121064070) (lf 11275395112) (lf 113263121064070) (lf 113263121064070))) (node (node (lf 84023517546408279781031942) (lf 486445941139456036) (lf 16912449588) (lf 84023517546408279781031942)) (node (lf 30239724216359) (lf 140203773485287) (lf 30239724216359) (lf 30239724216359)) (node (lf 3691298838) (lf 3293455) (lf 3691298838) (lf 3691298838)) (node (lf 7315628109) (lf 15033491552) (lf 7315628109) (lf 7315628109))))) (node (node (node (node (lf 9518817198302440767492) (lf 647239) (lf 17046757502) (lf 9518817198302440767492)) (node (lf 13745371906056) (lf 1892455) (lf 1695798) (lf 13745371906056)) (node (lf 88859811084653856798556166) (lf 1153052362330144944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819194011) (lf 3211543) (lf 12819194011) (lf 12819194011))) (node (node (lf 1630343) (lf 5839151123) (lf 12886179904) (lf 1630343)) (node (lf 10805829787) (lf 57731273498665) (lf 1695811) (lf 10805829787)) (node (lf 8560118009301034107016) (lf 68726792364093) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17114341567) (lf 3162443) (lf 17114341567) (lf 17114341567))) (node (node (lf 9961593105864873607174) (lf 14899962010) (lf 123156577386536) (lf 9961593105864873607174)) (node (lf 123708011454623) (lf 7449976939) (lf 16913129596) (lf 123708011454623)) (node (lf 7449600047) (lf 69826371108926) (lf 7449600047) (lf 7449600047)) (node (lf 680003) (lf 3244399) (lf 680003) (lf 680003))) (node (node (lf 1543675923) (lf 53332622835744) (lf 16912842876) (lf 1543675923)) (node (lf 55528894275619) (lf 16980484301) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460909) (lf 3227907) (lf 12953460909) (lf 12953460909)) (node (lf 57179973951496) (lf 442375) (lf 57179973951496) (lf 57179973951496)))) (node (node (node (lf 1409359877) (lf 1695943) (lf 10200989720) (lf 1409359877)) (node (lf 14698127515) (lf 495453140528414790) (lf 16912449590) (lf 14698127515)) (node (lf 1384489) (lf 1153051262549885104) (lf 1384489) (lf 1384489)) (node (lf 173727132655668) (lf 3227943) (lf 173727132655668) (lf 173727132655668))) (node (node (lf 40134926016521) (lf 51682885648454) (lf 1695900) (lf 40134926016521)) (node (lf 53330676293663) (lf 7047258185) (lf 13422420040) (lf 53330676293663)) (node (lf 130304007577771) (lf 68726725247036) (lf 130304007577771) (lf 130304007577771)) (node (lf 35738356162593) (lf 3342667) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1433735) (lf 1567320846287716428) (lf 139649252048936) (lf 1433735)) (node (lf 106113677893777) (lf 15906726059) (lf 16912449622) (lf 106113677893777)) (node (lf 1450033) (lf 140203706269886) (lf 1450033) (lf 1450033)) (node (lf 1876173) (lf 3252619) (lf 1876173) (lf 1876173))) (node (node (lf 29138736029701) (lf 7181475939) (lf 548916) (lf 29138736029701)) (node (lf 55528894275589) (lf 1957999) (lf 55528894275589) (lf 55528894275589)) (node (lf 33538661720085) (lf 3350935) (lf 33538661720085) (lf 33538661720085)) (node (lf 876635) (lf 1105987) (lf 876635) (lf 876635)))) (node (node (node (lf 1105927) (lf 53331750395921) (lf 13892780056) (lf 1105927)) (node (lf 87971467575436) (lf 495452590436827174) (lf 12885549120) (lf 87971467575436)) (node (lf 468396903785332744) (lf 8188084306) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 69823350956087) (lf 3195197) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 79791760605864921497911300) (lf 1843401) (lf 15436316774) (lf 79791760605864921497911300)) (node (lf 53330676293649) (lf 15638257865) (lf 704591) (lf 53330676293649)) (node (lf 1062946280693907620) (lf 2072812) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 141300197695649) (lf 3342675) (lf 141300197695649) (lf 141300197695649))) (node (node (lf 1187857) (lf 69825498701911) (lf 1409091) (lf 1187857)) (node (lf 123708011454617) (lf 68726792429645) (lf 139653010145376) (lf 123708011454617)) (node (lf 1369129474381430800) (lf 17249067201) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 56630687899719) (lf 10201653272) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 47832447000599) (lf 1876069) (lf 704564) (lf 47832447000599)) (node (lf 125905692565637) (lf 13503584176538449985582) (lf 125905692565637) (lf 125905692565637)) (node (lf 34638307581975) (lf 3211535) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925327) (lf 1695879) (lf 1925327) (lf 1925327)))) (node (node (node (lf 581639) (lf 14027399313) (lf 11275567144) (lf 581639)) (node (lf 2214846487) (lf 130857387475110) (lf 125357211287616) (lf 2214846487)) (node (lf 6789194545579406164104) (lf 8523833451) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216672799) (lf 3350935) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 95118293082253) (lf 15034024088) (lf 11274715176) (lf 95118293082253)) (node (lf 88521357631641) (lf 15638241449) (lf 15301640271) (lf 88521357631641)) (node (lf 4228259887) (lf 69826438225983) (lf 4228259887) (lf 4228259887)) (node (lf 1153027620231053472) (lf 3211615) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 3288604689) (lf 1144036915530023070) (lf 1409110) (lf 3288604689)) (node (lf 6644080675) (lf 15906726061) (lf 139653412798566) (lf 6644080675)) (node (lf 12953460911) (lf 17248821441) (lf 12953460911) (lf 12953460911)) (node (lf 1646665) (lf 1409031) (lf 1646665) (lf 1646665))) (node (node (lf 10604437638) (lf 57181383442468) (lf 17046683700) (lf 10604437638)) (node (lf 56628540153895) (lf 16040960233) (lf 56628540153895) (lf 56628540153895)) (node (lf 34088551759894) (lf 3326223) (lf 34088551759894) (lf 34088551759894)) (node (lf 15906513101) (lf 15301927012) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 1106053) (lf 778319) (lf 10470227992) (lf 1106053)) (node (lf 17593863946248) (lf 61029942616135) (lf 704566) (lf 17593863946248)) (node (lf 127005338443943) (lf 1071986469257216176) (lf 127005338443943) (lf 127005338443943)) (node (lf 1400987) (lf 3178785) (lf 1400987) (lf 1400987))) (node (node (lf 1122313) (lf 12470404365078690807826) (lf 1278019) (lf 1122313)) (node (lf 1318945) (lf 7047274569) (lf 704579) (lf 1318945)) (node (lf 11745468587) (lf 68727664902236) (lf 11745468587) (lf 11745468587)) (node (lf 140200686117039) (lf 3195211) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 1187975) (lf 68725987057755) (lf 125355600674856) (lf 1187975)) (node (lf 88521223381137) (lf 7315742819) (lf 17046683727) (lf 88521223381137)) (node (lf 11745452199) (lf 140754603065566) (lf 11745452199) (lf 11745452199)) (node (lf 811075) (lf 3285391) (lf 811075) (lf 811075))) (node (node (lf 5570207763) (lf 53332488618016) (lf 17047060606) (lf 5570207763)) (node (lf 29139809902597) (lf 16980484269) (lf 29139809902597) (lf 29139809902597)) (node (lf 11879686289) (lf 3252619) (lf 11879686289) (lf 11879686289)) (node (lf 1646791) (lf 1105974) (lf 1646791) (lf 1646791)))) (node (node (node (lf 2483101701) (lf 1827023) (lf 105563317338136) (lf 2483101701)) (node (lf 88521223397517) (lf 495453140528414758) (lf 17046683702) (lf 88521223397517)) (node (lf 26940786663461) (lf 1007715) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564735) (lf 3309863) (lf 1564735) (lf 1564735))) (node (node (lf 40134926082057) (lf 51682885648406) (lf 1278038) (lf 40134926082057)) (node (lf 35736342700049) (lf 7047258153) (lf 13893173320) (lf 35736342700049)) (node (lf 130303739125925) (lf 17181941996) (lf 130303739125925) (lf 130303739125925)) (node (lf 35738289143856) (lf 3178833) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 1695903) (lf 1826911) (lf 1409076) (lf 1695903)) (node (lf 123705863938193) (lf 16040943787) (lf 125359358771296) (lf 123705863938193)) (node (lf 35737416622121) (lf 17249067261) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679493) (lf 3187075) (lf 1679493) (lf 1679493))) (node (node (lf 1243006692703223812) (lf 6778806307) (lf 13422362676) (lf 1243006692703223812)) (node (lf 10773348921001831055364) (lf 69826438324327) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4026966052) (lf 3178761) (lf 4026966052) (lf 4026966052)) (node (lf 12175328519692063703106) (lf 13422878792) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 73735) (lf 53331750363153) (lf 126454038577176) (lf 73735)) (node (lf 10537353356) (lf 130857454854342) (lf 13893107776) (lf 10537353356)) (node (lf 468400752277372936) (lf 8523849851) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 69823350956079) (lf 3277117) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 92919001325701) (lf 1843353) (lf 16912711804) (lf 92919001325701)) (node (lf 10625612834976808763408) (lf 15638257833) (lf 1695830) (lf 10625612834976808763408)) (node (lf 1062946280693907596) (lf 17181941996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 869299194036617376) (lf 3195229) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 2214731785) (lf 53332690001951) (lf 13423181896) (lf 2214731785)) (node (lf 123708011454609) (lf 1639370194860933196) (lf 126459138850916) (lf 123708011454609)) (node (lf 97318524526761) (lf 141304358772929) (lf 97318524526761) (lf 97318524526761)) (node (lf 98531217785703672605851654) (lf 1277959) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 47832446984211) (lf 59930162520101) (lf 15033172020) (lf 47832446984211)) (node (lf 1368103) (lf 17114718439) (lf 1368103) (lf 1368103)) (node (lf 4161200166) (lf 3244303) (lf 4161200166) (lf 4161200166)) (node (lf 128657491869900) (lf 1106006) (lf 128657491869900) (lf 128657491869900)))) (node (node (node (lf 1122439) (lf 15101206673) (lf 1409180) (lf 1122439)) (node (lf 4228128799) (lf 1908841) (lf 126456722931776) (lf 4228128799)) (node (lf 8560118009301034123428) (lf 8523833435) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11732696719620923834398) (lf 3211591) (lf 11732696719620923834398) (lf 11732696719620923834398))) (node (node (lf 95118293049477) (lf 1794139) (lf 105564391079976) (lf 95118293049477)) (node (lf 106113677910173) (lf 128108474212521) (lf 15302516836) (lf 106113677910173)) (node (lf 7449485359) (lf 69827176546398) (lf 7449485359) (lf 7449485359)) (node (lf 9445602264933327044768) (lf 3318163) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 5436088337) (lf 1843297) (lf 15033794656) (lf 5436088337)) (node (lf 441375855776923683) (lf 139104127639725) (lf 139654889193596) (lf 441375855776923683)) (node (lf 106114751766697) (lf 1157564759124213952) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535120453641) (lf 1409159) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 1253401) (lf 59380406698020) (lf 12885426230) (lf 1253401)) (node (lf 56628540137507) (lf 17248919785) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115288604825) (lf 3178773) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906480269) (lf 15436144742) (lf 15906480269) (lf 15906480269))))))
set_option maxRecDepth 65536 in
private def p2309368 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138603c819302f1 0x14a271c0fd02ed 0xe42060c0cf0182 0x1140a98373079e) (w 0x141b6836a819f 0xd941e683a886d7 0xd92272c00503de 0xdd21b2c00506ce)) (q (w 0x14022836307a2 0x139e05981b086cf 0x5ba274c0e902dd 0x5940de44eb81c2) (w 0x1141b6837c89db 0xdcc1e7836e86db 0xe9a1bec045006a 0x1140f7837507a2))) (q (q (w 0x3cc15f812089df 0x5840b48452857f 0x13ce173833089e3 0x9f227ac1a300a5) (w 0x119227bc26b0542 0x62c20c44f98316 0x69c0d4805289f7 0x13f612a83428353)) (q (w 0x6da27ac1a109e9 0xe9c0f744ff82d2 0xb1416482788a03 0x140e18b83288593) (w 0x14a282c26b04f5 0xd22283c16b02ba 0xb841974509834a 0xd841e7837e865f)))) (q (q (q (w 0xe6a1bfc00500de 0x5ea1cdc379078e 0x212285c0190036 0x10409c450d805e) (w 0x7bc1b483aa8a1f 0xc321d5c3b906d3 0x7fc04c45118582 0x7ba19bc0c9066e)) (q (w 0xacc14143a98752 0x1456135828c8a27 0x14a1bac3750089 0xa420acc16302b2) (w 0x1d40bc416383aa 0x146607481728a2f 0x146e039807106cd 0x7ba28ec21703c5))) (q (q (w 0x62c25143ad875a 0xa5e17b82968a3f 0x12091c03b0245 0xd0a290c3cf06c2) (w 0x9441164523862e 0xb3c09542518446 0x149618b832a859f 0xa0a293c1a50379)) (q (w 0x6941a542d985b2 0xad417b830a8a53 0x14b612a85228a57 0x8c2297c0e908c1) (w 0xf1c1bc453182ea 0x67c1cd804486f3 0xf1e17d83488737 0xe1e1b983cf070d))))) (q (q (q (q (w 0xa7205bc045016e 0xe1c022453385da 0xd5417b8304870f 0x62416783488a6b) (w 0x5741aa85070116 0xf0a167c527034a 0x7bc17983a707a2 0x59c0ad8052874f)) (q (w 0xf3c1e082d682b7 0xe220b3c1ef074a 0x140778361079e 0xb5e18b832683df) (w 0x121b0c35d0379 0x41c0a5400586c6 0xe9603a817a86c7 0x1121e0c3550a4d))) (q (q (w 0x9ac147437986f2 0x976107825c8a4f 0x422085c0230215 0x8403e41098046) (w 0x1f610582208043 0x75a03dc01900f5 0x740ec41d7803a 0xc600b803083b3)) (q (w 0xd2019c0170065 0x81c12d4035802e 0x96e10482f28443 0xbd210cc2030431) (w 0x71411342f38412 0x41600d8104844f 0x1412081c01b0205 0x5941e042f58542)))) (q (q (q (w 0xdf600b837c8783 0x146a1d3c209074d 0xf0416745058032 0xdde1bb8044859f) (w 0x1121b9c3730089 0xec4113404586f6 0xec61d9822686f7 0xdca113c3b5044d)) (q (w 0xf441c04373879e 0xe561e883948703 0x121d9c3d1076d 0xf44280400587a2) (w 0xdee1e8837a876b 0xe321d0c3cd0741 0xefc022438d879a 0xe0e1ce8382808b))) (q (q (w 0x75a1c9c39d0725 0x70c0ec41d78386 0x75e10281d683b3 0x220ecc20503b1) (w 0x8340ed439d87ea 0xede1f6800883b7 0x221dfc0150011 0xfd40fb43c187e6)) (q (w 0xf3e1ef8008879b 0x221e8c3db0011 0xff40044501880a 0xf661ec80088a37) (w 0x2229bc3ff0011 0xf8c004453987ee 0x14f61f580088a77 0x221eac3d50011)))))) (q (q (q (q (q (w 0xd5416743fb87f6 0x4dc16e81f6859f 0xea416a80ee8a7f 0x3be29083650712) (w 0xe26093839d00a5 0x148620e80e90865 0xc52010c0210111 0xda41d8836b04de)) (q (w 0x2261298255075a 0x6da129c16506c1 0xd9a137c15f02fe 0x96a1b0c3b70782) (w 0x7da1d8c0450792 0x75a1dbc45b05ca 0x7da1e0c3770742 0x110c0fb4541892e))) (q (q (w 0x7140e383148a87 0x824103833e838f 0x2ee1c380ba8a8b 0x28604f80a10685) (w 0x151e101820704c9 0x5e00c8017010d 0x44e089800f022d 0xdd22a4c0a30105)) (q (w 0x6ca2a5c19d0336 0xb84230454d8166 0xb96172854085c3 0x6c22a0c4c503ed) (w 0x142c1f2454f8152 0xeae1d5824a8aa3 0x1ce0558073010d 0x2ae0a880af0365)))) (q (q (q (w 0x154e20184ab09dd 0x2622aac155022d 0x65c0d74557807e 0xc4c1484559829e) (w 0x157609f83a68ab7 0xcfa129c18f04a5 0x6541a1455f84aa 0x13922b1c3170ac3)) (q (w 0x5e2272c223044a 0x3b40b94565832a 0x4ae0a3812a8acf 0x64c0a3c0ad0361) (w 0x15ae0ea828c8ad3 0xa322b6c1d30465 0xc7c277456f8626 0x3a41404571863a))) (q (q (w 0x15d603581708ae7 0x9e22bbc375000a 0x2d40d94579861e 0x2d4277457b82a2) (w 0x6bc0d985690322 0x5dc087816e8afb 0x7ec12383a88aff 0xcaa2c0c32b0652)) (q (w 0x6ba2c1c2470636 0x6540bb457f8afe 0x3ec07c83668b0b 0x1626072816e8b0f) (w 0x162e036806b0009 0x16360c88193019d 0x8b22c7c1d50459 0x15c13245918ab6))))) (q (q (q (q (w 0xacc14b459380b6 0xb8c07982828b2b 0x166605f80528b2f 0x1662287c1610a1d) (w 0x3941b24599819a 0x54e07481528b37 0x4fe09f813b051d 0x167618c82d30651)) (q (w 0x167e074806b02e5 0xd1a216c42d03ed 0xd0a1a3c211041e 0x9662a5837504b2) (w 0x69e0d382f90691 0xbc60cb82f10681 0x8b22d0c317067d 0x168e12a84fd0622))) (q (q (w 0x16022d2c21703c9 0x9ac0b145818b3a 0x940ed41638546 0x15be2b7823083b7) (w 0xa8e13582a304f5 0xe9213ec0ed04f9 0xfc28043a581fa 0xd6c27945a78132)) (q (w 0xb8617382e08b53 0x69a1dbc2e7076d 0xba428741a786aa 0x154e26385528a1f) (w 0x165a272c1c509c9 0xefc1b045978566 0xefe00d858686c3 0xa6a044c2070111)))) (q (q (q (w 0xa6a2c3c20d0422 0x2222d5c023004a 0x2341224089838e 0x16b60468096848b) (w 0x150617482dd0a81 0x7622d7c0fd02f5 0xe1c05c41d980ea 0x39c07183648173)) (q (w 0x16c60c5816e870f 0x16ce16a82490659 0x4ca198c2db0661 0xac04345b5824e) (w 0x51419f45b78162 0xfc09c43438686 0x16ee04580928b73 0xc122dec03f0011))) (q (q (w 0x6220fec30b03fa 0x162c1ba41a18342 0x8b22c5c5b7010a 0xa441498313067a) (w 0xaac07e81d509c6 0x1476016851c867b 0x14fe09b82e90a7d 0x11fa2dfc18b035d)) (q (w 0x3a423c45c18316 0x32421645c389ae 0x17160f981f503e2 0x6f40c280950859) (w 0x2560f981f503e2 0x21c0c2c075096d 0x171420a802f0b8f 0x11ca04ac095014e))))))) (q (q (q (q (q (q (w 0x25424b85c98316 0xad425783170652 0x132204ac4c10b0e 0x161c17f8095068e) (w 0xb44028810d0212 0x4b424284c1098a 0x7c413a82eb0262 0x83414b409583ea)) (q (w 0x105401385c685ff 0x29c0da85c5024a 0x65424b842d0132 0x7cc0fa81f102ee) (w 0xbfc264858701ee 0xadc108820b0616 0x4b409880950886 0x7c413a82eb025e))) (q (q (w 0x25624284c103ea 0xb8c159812b0b0d 0x25425f412583ea 0x14a204ac4c1024a) (w 0x9e2092c20f0422 0x9ac168812b8542 0x25417184bf025b 0x4be0c781ae812b)) (q (w 0x161a04ac09508b5 0xedc04a4131856e 0xd3204ac1f303ea 0x1940bd41b5831e) (w 0x3b41b5848505ff 0x5bc0b883ad01ca 0xcb42ce831b0492 0x125c25d818b0652)))) (q (q (q (w 0xfc4100835506a6 0x9bc20a4347894a 0xdac047807104df 0x38407280ed0266) (w 0x222038c4a507e2 0x19419f839d0016 0x1c417a8173074e 0x12941f88201075a)) (q (w 0x62c24b844302c2 0xc5c1938249048e 0x140c21680950312 0x150417184bf05a2) (w 0x7cc0fa845b05ce 0x1d4137400b83e2 0x1c40998227011e 0xc54034827f01c2))) (q (q (w 0x66c0c4800b04da 0x2540bb817b031e 0x7d4216844302c2 0xd7425d824703e2) (w 0xc9c281818b092e 0x12fc1a384c9062e 0x116c173854105c6 0x3dc24282d103e6)) (q (w 0x144085400b88e6 0x844105830b056e 0x116c221800b02c2 0x4c409684c08017) (w 0x116c00582e3097e 0xd54092400b8886 0x1c60c5850280d3 0x116a044c0e90229))))) (q (q (q (q (w 0x3a4239409585c6 0x4960b2845a8217 0x12fc08582f5097d 0x4340288108825b) (w 0x25409684c10b0e 0xa02028c00b05a2 0xb44005829f0216 0x2e04a84bf00a2)) (q (w 0xd74028c1250611 0x1461ad8050812b 0x162c1d181d90a39 0x1b4039836b077e) (w 0xfc4100802f0b3e 0x3ec07e80f9094a 0x9f41bf40738a32 0x5d41178313044a))) (q (q (w 0x1cc25b84fd04aa 0x12fc25784730a32 0x3f426082b3056a 0xc5c25283f101f2) (w 0x121414f80690992 0xe040374073892e 0xa4016806504b2 0x80428c808902f6)) (q (w 0x12fc257831707e2 0x1fc14f82b3056a 0x3e611582908113 0xaec25f826b062a) (w 0x224260833d095e 0x13f40cd847302f6 0x1a42648317053e 0x1a624284b7092e)))) (q (q (q (w 0x1a420a818502f5 0x1312034c48500e6 0x82c108806900a2 0x12ea028c4970016) (w 0x82c1088051012a 0xa8a028c4970016 0x3ba034c32502da 0x5bc18a80e500ce)) (q (w 0x9f4034859d0652 0x9ac25283f10402 0x3c42dc4069848e 0x116c216839d00e7) (w 0x110c0f981f503e2 0x125c028844302d2 0xb5425f40518016 0x53c26084ef0b2a))) (q (q (w 0x6c40d784e3016a 0x12941f8820d0402 0x2d41b640898ad2 0xd2c0a6812e812b) (w 0x83c10883530612 0x9a207dc00b0416 0x53418081b3014e 0x1302084c20b041e)) (q (w 0xaec15984af0ad6 0xb1c16282d3097e 0x1494264410b853e 0x19407740fb81f6) (w 0x5dc0bc808901b6 0x62c25283f10402 0x5bc24281b50022 0x149418d83190992)))))) (q (q (q (q (q (w 0x8440b8832d0656 0x62c07d84bb041e 0x3be27484be8113 0x42c25b40fb8566) (w 0x804161827502ce 0x3ba085c10d094a 0x91c07d810b0576 0x12ec04483290492)) (q (w 0x3be02884730316 0x1304257806902e1 0xaf415b82c1097e 0x2240c580ef0886) (w 0x14414f84730976 0x4e401f838880d3 0x15f40a680ef826a 0xc640b7848501c2))) (q (q (w 0x91c124842d00d2 0x1240fa81f10976 0xfc410081f3009e 0x62c00584a507ea) (w 0x1a602884730112 0x10b40b780e101dd 0x13c02481f503e2 0x42400583f503e6)) (q (w 0x16241b240498316 0x11cc0248068809f 0xcd2024c45b00a2 0x12426280518016) (w 0x83c10881b48093 0x125c1af84730b7e 0x144262814d02ca 0x82c10883070606)))) (q (q (q (w 0x8dc22d80490016 0x1442e484c480d3 0x124181835d092e 0x226005820b0422) (w 0xcfc11681d504b5 0x90c12084b7095e 0x97c125823503da 0x2841b683bb0796)) (q (w 0x156428180ab03f6 0x80404485250366 0x1a420a814d07e2 0x132418b835d092e) (w 0x144262830306a6 0x12418381610886 0x116c005820b0422 0x125c2e4854c8113))) (q (q (w 0x1054262814d02ca 0xc1c044845b0976 0x844105800b0092 0x25a005c06900a2) (w 0x36c0bd4049807e 0x1a606d836680a3 0x992044c05703c9 0x137a077c26303f2)) (q (w 0x62c21240fb8a3e 0x13e42294109886e 0x4962e0848c8217 0x4b626d818b093d) (w 0x14a060c00b0181 0x2c27a40538016 0x4c60058506825f 0xb3a0a7c00b02b5))))) (q (q (q (q (w 0x2c0d4415b8016 0x5660058158830b 0x16620c4c00b03ed 0x2c29f41a98016) (w 0x6d6297843a8017 0x21a0ecc2f70531 0xd3c19940a38146 0x7ce16d82e483e3)) (q (w 0xcca0fac18b02e1 0x13b423141f786a2 0x7341e6800883f3 0x2340c4420183a2) (w 0x83617d829c8417 0x1572107c4fb081d 0x93c1a54211858a 0x14a113c18f05da))) (q (q (w 0x30c02940c7818e 0x87429540c381a6 0xd0c1d3833e8457 0x96627c844e8497) (w 0xcd2136c2db076d 0xb14125426f85ce 0x9fe137841e8497 0xa660e185a3094d)) (q (w 0xf0214ec0070a71 0x6640a342a3840a 0xaee137845e828f 0x2340f942c389a6) (w 0x96a0f9c093066a 0xeec1e5824d03da 0xb6e0a78138859f 0xb9600c801d0465)))) (q (q (q (w 0x10d4173c1d50851 0x24605e809085f7 0x71425382550459 0x164c08c41c38386) (w 0x28402f80b6838b 0x2861a1826304c2 0x31a16dc2e305b5 0xbec11940bd817a)) (q (w 0x19411840c7885e 0x18413242fb844a 0x13bc05a81b30603 0xbc42d0814705de) (w 0x9542928249048e 0x22c04842f1862e 0xc0e2c981168123 0xc1e00880db06fd))) (q (q (w 0xc2618a833b051d 0xc742a882090761 0xc02192c561068a 0x234049430180ba) (w 0xcee0c5857e864f 0x117219ec26f08a1 0x9542b1434784de 0xd9e137845286a3)) (q (w 0x6600c801b02f9 0xca04ac0ad0129 0x149a019c1170226 0x8541b640ad81fa) (w 0x44e12d83a70796 0xd1413281430516 0xc7c0bb84e1045a 0x6542b08311063a)))))))) (q (q (q (q (q (q (q (w 0xd4423a417d84aa 0xc5c0e3421588f6 0x7542c841c78952 0x55c2da42ab8556) (w 0x824103834482af 0xdae030826686a3 0x1452192c1430649 0xa2c19243898542)) (q (w 0x13842d18345016a 0xa642c2835102fa 0x5f612a81950a16 0x1941834325868e) (w 0xa642c2856502de 0xa660ca850b02e2 0x140a183c3250679 0x924123855f0496))) (q (q (w 0xc5c292825505e2 0x120c2468125090e 0x1332092c3e50902 0x11a20bec18b02fa) (w 0x5f414c4215842a 0xc1c10a812500fe 0x5f60f98424824b 0x8cc11681750ab5)) (q (w 0x5f20f9c2a703aa 0x50c2b8417d824a 0x5e427e834500f2 0xb2210ac25502ee) (w 0x744004424b855a 0x157c12d824b093a 0x7cc1b685710796 0x85c10a819d0336)))) (q (q (q (w 0x5f405380ef04ca 0xfac1f48491092a 0x124c23f849904aa 0x14f20bec239024a) (w 0x224132421583a2 0x92c08984ef0113 0x125410a849d055a 0x6740f983e90922)) (q (w 0x16841a18249048e 0x124c12a80a10a5a 0x125403f82390932 0x5f4250831707d2) (w 0x2e2050c12508fe 0x6c409d805d013a 0x28415d40b9835e 0x5e405c8584824b))) (q (q (w 0x1fc23b81950316 0x122426983f90972 0x28605081250936 0x28405cc26f08cd) (w 0x17409d8068824b 0x1a60d781b102ee 0xdd2016c02d077d 0x15f40c881ad06d6)) (q (w 0x144c26e417d876a 0xd94032817b01fa 0x38c073837705a2 0x5bc0c8832d01c2) (w 0x5c42bd833b0ad2 0x135426384ab0806 0xc541638328835b 0x154c1bf831900ce))))) (q (q (q (q (w 0x5bc0c880e301ce 0x5c42bd833b0ad2 0x91c12484ab0806 0x13620f9c4d500fe) (w 0x6b60f981ad09d2 0x440bc806500d1 0x7ce0e8850080d3 0x1a418d82d502f9)) (q (w 0x5bc195832d0b3a 0x12ac20181710ad2 0x7cc26c84d5098e 0x48416084b282fb) (w 0x1404118803703aa 0x5ec11080f7020a 0xef403380650602 0x6440a6858d0716))) (q (q (w 0x1a42be83b506fe 0x167407080ed01ca 0x1fc0b8856902de 0x113426384ab0806) (w 0x13640be8249048e 0x3ec26a81ad03e6 0x128c247812509be 0xde050847d0142)) (q (w 0x28600283710069 0x21a07dc0e902cd 0x50414741258b26 0x6b6171830c82fb) (w 0xbd20f9c0af06e9 0x274034422185a2 0x26401f853a8497 0x2a605481f28533)))) (q (q (q (w 0x5ba0abc1570181 0x15940d881710496 0x92e00e82a283e7 0x44a056c2a50159) (w 0xd6c19741138412 0x1a60b680688547 0xa42152c2d504f1 0xb200dc01d0036)) (q (w 0x88c117401d8052 0x16c42ba8386805b 0x90410842bb8316 0x846281852503f6) (w 0xcca120c00707a9 0xc5c26142f186b2 0x167423042f58a8a 0xa6614c844e860f))) (q (q (w 0x151a060c29d0181 0xbdc1a6429d8166 0xcbe04f8548864b 0xaee1bb82bb019d) (w 0x13ca10ec21d0a21 0x3b42cd433b869e 0xcf616e818881db 0xfc039850f0b5a)) (q (w 0x1642c6434781e2 0x2bc04381b30362 0x6440c980db0aee 0x1b428b817b02de) (w 0x113c22e807502e2 0xf7422a845908a2 0x64c2a7434d84b2 0x27e04f80a286a3)))))) (q (q (q (q (q (w 0x28e0ea82a70521 0xa4629b82a10a35 0x11421a6c10d0699 0xee41b4831d0ac2) (w 0x93c13180ef049a 0xcd4136823f048a 0x2cc190845908aa 0x6b615e81ac847f)) (q (w 0x8bc11680790495 0xda6052809884db 0x682024c03f0092 0x7ca0d0c1a9024e) (w 0x9bc204436b832a 0x83e0d5820f06e3 0x7ca1c5c2550465 0x104c20883d3041e))) (q (q (w 0x8440d741f3832a 0x83e18b85230682 0x14f2087c10f02f5 0x89c1194211868e) (w 0x89e03a85170ade 0x84622984f10421 0x5b6008816d0aed 0xfac1f1818b0801)) (q (w 0x72e0e580088683 0xc5413e82a509c9 0x6e4069812e84fb 0xa40f140d38382) (w 0x13bc1ba8213000a 0x90c18a40058a3a 0x26401f853c8487 0x53c0098138854b)))) (q (q (q (w 0xa0401f83eb05a2 0x114c01f8097014a 0xfac00482af01d2 0x42a140c453054a) (w 0x85424e42a5854a 0x1dc00242158502 0x9c40bb817b028a 0x944149825704e6)) (q (w 0x3f40ea82ab0146 0x85423540058562 0xa9c0ea8226842b 0x160407685b0844f) (w 0x2040284271862e 0x5ba028c17102da 0x6ac23c85c3025a 0x155c29b40818642))) (q (q (w 0x118c21a80d102db 0x5740dc4281825a 0xaae06884348527 0xcf609c82e90679) (w 0xffc2d68091029e 0xd1e01f85368123 0x13ac048439d88c6 0x24623c8463073a)) (q (w 0x118c1ce85ad0679 0x15340b7814d01c2 0x10d423c8091082e 0xcf613784628123) (w 0x2440d58479025a 0x49c04781368123 0x14da047c1a90342 0xb8c0b2813901ea))))) (q (q (q (q (w 0x10d42318347093e 0x82a07ac4d70122 0x684096c2e905ba 0x5a41ff816d011e) (w 0x2442318435093e 0x34e0bf80d28273 0x6ec0e0816b025d 0x6a409782928383)) (q (w 0x15ca0e0c1c1019a 0x3d409c8449055e 0x23c0b640f588f2 0x10d40b280f505a2) (w 0xffc048849f08c6 0x3840ab816c8123 0x10d40b7839d08c6 0x244268828107fe))) (q (q (w 0x10d207ac33d08f2 0x20424f835d0382 0xcf426d844907fe 0x20604884d101ea) (w 0xe7416d8369012d 0x5bc1ff80e108c6 0xcf41408081086a 0x20623c809109a2)) (q (w 0x63c20b85170915 0xd740fc40f58996 0x3d607a809109a2 0x3d209cc1690379) (w 0x60404884d10556 0x32c0b640818102 0x10d404884d10102 0x145c1fb408188c6)))) (q (q (q (w 0x3d600383d88123 0x10a0abc065045d 0x10e0ff83cd05be 0x159a0b6c1d50101) (w 0x2cc1cd41c180da 0x16dc15c83da83f3 0xbb41ff824b0b56 0xc440bd855f0516)) (q (w 0xe2c117819b033a 0xf9c03a82550a2e 0x7a42d541ff83ba 0x82e1ff81e985ee) (w 0x282092c0b10249 0x54197809f001a 0x5cc1f1409f87da 0xf8a007c00d001e))) (q (q (w 0xd84007808500da 0x3f407f8125013e 0x7fc28081dd0416 0x504112800707f6) (w 0xf9c28b807502f6 0x50400a81f8813f 0xefc01a40a187e6 0x2840418087001a)) (q (w 0xfcc00a837306de 0xd60a083e707da 0xb2413c81fb09c9 0x542b781c907fa) (w 0xa420fcc31307e6 0x3fc0fc81fb8392 0x16c13381e90102 0x2c40418087001a))))))) (q (q (q (q (q (q (w 0x27c12b8229006a 0x1d4112851702f6 0xfec0ff850103ba 0x7ea01ac3e7000e) (w 0x8f204fc285000e 0xcd420041e98392 0x99c13c82d10646 0xdf418a80b100b6)) (q (w 0x9ac0ee83f30282 0xff42d7800f02f6 0x8bc12b809f03d2 0x90403a823d006a) (w 0x3e00383fb07ce 0x63c007832507fd 0x8bc12781ff0a02 0x90403a823d006a))) (q (q (w 0x145c00383fb07ce 0xf9a007c3e70482 0x2840bd405b8a2e 0x95c1f3807500b6) (w 0x8bc00780870162 0x8f40ff8075006a 0x1c1f383fb0482 0x1041ef400f87ee)) (q (w 0x264049808d079a 0x3c0f88036806b 0x78c15b816c80b7 0x48410b8059053e) (w 0xfcc00a814d0b1a 0x4341f38023003e 0x5ec0ea8104813f 0x1bc001806505f6)))) (q (q (q (w 0xdd41bb8381071a 0x64404f81b3016a 0x5bc03480e10022 0x43402d834102e2) (w 0x1fc1f683f3002a 0x14f4270823907de 0xf9c1f1800f07ee 0xff2001c00707f6)) (q (w 0x16e01284e90b2a 0xf3c02d833b0681 0xc1ed800507fe 0xfec1f683f3002a) (w 0xf8c1fb823907de 0x3c1f38037000e 0x91402083cc8007 0x954280820d0132))) (q (q (w 0x940118007049e 0x10404683cc80b7 0xcfa020c0990126 0x83420283170a66) (w 0x141ff805b0082 0x324010817f07b6 0xfcc00a83d9079e 0x94011801f07da)) (q (w 0xfbc00383fb0096 0xf9c00783f70472 0xc9c02140218006 0x1c0648099066a) (w 0x8420083d9008e 0xe00780070006 0x60a007c09d0361 0x860de81bb02be))))) (q (q (q (q (w 0x8dc12082530121 0xc00380d1079e 0x1c1ec83eb07ce 0x4741d283da800f) (w 0x7c11b82410302 0x6cc0a683e70046 0x38400381ab0006 0x142020c3e302de)) (q (w 0x145c1a880af0322 0x5bc02082370482 0xc1f683f3002a 0xd0400383e707c6) (w 0x1c0d5800303ee 0x94011820d0102 0xbc41a0402587ee 0x94202836b0083))) (q (q (w 0xc1f683f3002a 0x1c0d583e707c6 0x960d58040802b 0x47403a810f07b5) (w 0x9040c0814d0182 0x7c05380cb0366 0x3840d5804d0046 0xc07a802502de)) (q (w 0xd41f383e3000e 0x202001c0f5002a 0xbdc04040078566 0x7e14d8080802b) (w 0x202011c2b50101 0x41c0404025856e 0x10614b8080806b 0x202021c3630101)))) (q (q (q (w 0x165404040478a6a 0x13628980808097 0x202028c5970101 0x8ac040405b878e) (w 0x27e14280c68123 0x22040c1d90101 0xc02940098006 0x286001812e80a7)) (q (w 0x53a057c0030261 0xc0ad40b58006 0x31e00181848183 0x6a2065c00302b1) (w 0xc06140f58006 0x2f600180bc8187 0x16f2083c0030395 0xc0d0410f8006))) (q (q (w 0x23e001808e823b 0x1a2001c00301a5 0x33404c400f801e 0xf621880a1007a) (w 0x202034c0150691 0x5fc0914081800e 0x34e0a282f2819b 0x83a091c2fb06fd)) (q (w 0x16b40c4412f832a 0xfc0398133059a 0x58428783fb08be 0xfea039c43108be) (w 0x1ce22f807301e2 0x4c60bd806506fd 0x5bc0b8800f02f1 0x4ce0e883fa801f)))))) (q (q (q (q (q (w 0xaf409a81490609 0x4720a4c0f305c6 0x23e22f808f025a 0x24610e82210121) (w 0x2fc07a80cb0b69 0x4762ab83fa8197 0x4b622f8165011d 0x4b4276803d08bd)) (q (w 0x16c201ec43108be 0x133c039844501d2 0x11dc24d82c30266 0x1ca01ec03d00e7) (w 0x472039c03d06aa 0xd7c0b28431011e 0x1cc22f803d0642 0x1f40d6403d8586))) (q (q (w 0x15ec20e81c9039a 0x107c21982bb00aa 0x139c0cb857504e2 0x15341eb8147029a) (w 0x109c01e84070856 0xd7c01b84250872 0x10fa039c3210212 0x1f603982150422)) (q (w 0x1f40c58569091d 0x12406c408f807a 0xaec02a85a70012 0x139c09e807308ce) (w 0x5c2a3818b0366 0xf403e80b3006e 0xdec18a4049811e 0x954043807b070a)))) (q (q (q (w 0x59c1808059058e 0x9c412382490576 0x14940ca819900e2 0x139c09e8049062e) (w 0x5c0c585750366 0xf403e80b30a8e 0x5c0e184aa802f 0x7cc2064017807a)) (q (w 0xdc03e80170836 0xdc1b88418802f 0x9bc01e823f002e 0xb7409b40498172) (w 0x25c04580d900c6 0x624094803f0aae 0x2401f85ad039e 0x5c024803708ca))) (q (q (w 0x12613f8436806f 0x128201bc037002e 0x5e01b801706ce 0xde10282090519) (w 0x5a406640558552 0xec15f845880b3 0xec0b084588077 0x29c060842a8077)) (q (w 0xf4103820304ca 0x104c14e8495098e 0xee11a803d0076 0xbd41518235002d) (w 0x3dc256803b0672 0x81401b8295054e 0xee02a84410412 0xec25e82a1006d))))) (q (q (q (q (w 0x12b42c784b4806f 0x72401b8313040e 0xde01b826b097a 0x81410182b103c1) (w 0x81410181e08077 0x12f4028845880ab 0x110401b8055055a 0x16a422c403b8076)) (q (w 0x1560ed804080a3 0xe1ad81690005 0x5e1a78359002d 0x3d2028c0510666) (w 0xf2031c0c1034e 0x34401e4071846a 0x1ee1ab803c80e7 0xf203ec3590079))) (q (q (w 0xd7401e408b846e 0x2ce1a9803c811f 0xf205cc21b0079 0x8ec01e40c1843e) (w 0x34606a803c819b 0xf2062c0c50079 0x9a401e40d581ae 0x35e12f823c807b)) (q (w 0x5a06cc25f06bd 0xb0402c401786b6 0x146028847080b3 0x10205cc0b90619) (w 0x8242d084c703ce 0x8c02884c3040e 0x11c401b803b095a 0xdda01dc505006f)))) (q (q (q (w 0xdc1d44041806e 0x3d601b837280a3 0xde2022c0370089 0xdc1b6411d806e) (w 0x4b601b83ac8253 0xeaa099c0370769 0xdc2774137806e 0x51e01b854a827b)) (q (w 0xe6a05dc0370175 0xdc2c6414d806e 0x56601b857c829f 0x16020adc037077d) (w 0xdc05b415f806e 0x25601b8094816f 0x3ea0b3c0370ae1 0xdc06740fb806e))) (q (q (w 0x2a601b80a8819f 0x9f200ec0370039 0xdc002416d806e 0x3e01b800e800b) (w 0x6f201bc0570175 0x80202bc0d502d6 0xf1412d40bb85b2 0xc54033817081ab)) (q (w 0x4820b5c0ed04ee 0xb0405c40398072 0x304063805a8173 0x540fe830b05d6) (w 0x68c0de4047808e 0x754091405b817e 0x20c01b8084817f 0x42400b84f2806f))))))))) (q (q (q (q (q (q (q (w 0x6540074085883e 0x42612a8300818f 0xc4c27e81750145 0x7742c7809f0622) (w 0x30c0db409f84aa 0x5a4012801f006a 0xc0a01ac2ed02fe 0x1552091c2550212)) (q (w 0x3d4132839103be 0x10741588123016e 0x8b41178175006a 0x76c03f81ab0b1e) (w 0x9541a183d703ba 0x13f40ce818f0abe 0x37c1c3818c806b 0xca42aa802906ca))) (q (q (w 0xc4c16282cb059e 0x59c2af803504b6 0x3bc1cb83910792 0x114094804104c6) (w 0x48c05b811d01ea 0x1d403b8175080e 0x109c00282b104aa 0x10940cd819d07ae)) (q (w 0x3ac2194029832a 0xe440aa80070232 0x741eb80f502b6 0xbb400f85a5084e) (w 0x5ec2af80f7003a 0xa41178311044a 0x9540ca819d0336 0xf5c21380050562)))) (q (q (q (w 0x792014c1dd03b6 0x5dc0a1801d0226 0xc7c18e807900ee 0xa427e8179068a) (w 0xf5c21382b1000a 0xe8406a402984aa 0xc4418e822d03ae 0xd612a84fd068a)) (q (w 0xd2020c05f04c1 0x74c00f829f0112 0xa2c08980f705da 0x5dc0a18311045a) (w 0xd1418e817900f2 0x13f418f80190386 0x4082403584aa 0xe3c0f2801d0062))) (q (q (w 0x3d4022826d06de 0x7c089829f006a 0x3dc0a181d30516 0xc741768177045a) (w 0x1e403b8311063e 0x70c0bc84fd068a 0x628b82550032 0x10f4205800308d5)) (q (w 0xcca00cc001032a 0x6600c801d802e 0xc618782890abd 0x8b201ac0f90611) (w 0xc612a83130062 0xc401ac03502f5 0x6403cc0fd0552 0xa2c2af40198002))))) (q (q (q (q (w 0x8bc119817b0622 0x6612a801900ea 0x9ec0038025088d 0x36c14f825b058a) (w 0xf241c78313020a 0x6741728125008a 0x157c176801f0336 0x3dc00c822f0622)) (q (w 0x8cc0e9800102f6 0x462044c25500ea 0x56c286801102aa 0x7c14f8089005e) (w 0x3dc2af839105da 0x8940e9824b01ea 0x8cc092817b0622 0x1d40e182e5045e))) (q (q (w 0x66c0ce819504aa 0x98a017c0190002 0x35605b8089849a 0x37e12a81090389) (w 0x3ae0ef80b704c9 0x157c12d81eb01a9 0x3e6128831101ab 0xe2c0ba81550065)) (q (w 0xe441b781950496 0xce0ce819b01ea 0x954188822301a9 0x35602283c90766) (w 0x5d40aa80eb022d 0xcc06a822f045a 0x6540a380f50722 0x954172819b033a)))) (q (q (q (w 0x35612682608067 0x7ac06a805f0111 0x75c1d083c504b6 0x2262c983b30b4a) (w 0x2241cf85a503ad 0x8cc18882230abe 0x48c2c98175045e 0xc84000819b0066)) (q (w 0xce12a802f0032 0xabc24e85a908c1 0xabc14f82e10506 0x15b400f408981c2) (w 0x22206ac0f702ea 0xbb406a8111032a 0x4240008019053e 0x3ae01982550b26))) (q (q (w 0x8bc0ba80890221 0x164c075855f0622 0x40ca82550212 0xf2407c40898066) (w 0x114125826d0766 0xcc1588089028e 0x6740ca825505ca 0x6419080010336)) (q (w 0x17c05b4019805e 0x98a019c26304c2 0x16a420440418082 0xbc001805f881e) (w 0x6541b38001032a 0xcc42a140038002 0x107419b80c9064e 0x17c001843f06b6)))))) (q (q (q (q (q (w 0x40ca802f0032 0x6603c80008007 0x9941c58075016d 0xe8c177821903ae) (w 0x3d4094813d075e 0xa2c119402f84aa 0xc4150803502ea 0x4f202fc2550002)) (q (w 0x2dc1098075005a 0x98c0208261058a 0x6740ca825505ae 0xca2016c0010336) (w 0x4f41ca82c5031a 0x29c14c4041828e 0x85c02040798842 0x65412a807904ca))) (q (q (w 0x66c0168249048e 0xc5c2af8001033a 0x11b41f0810708de 0x1072016c00308f6) (w 0xa2c01a40298052 0x6741258031050e 0x49411980318336 0x35a01ac25500ea)) (q (w 0x157c01ac03503ba 0x106403a822f0622 0x106001800104aa 0x1042d080350001) (w 0x3bc017403584aa 0x95401880b704a2 0xbe0cd819d032a 0x4c2ab803f0195)))) (q (q (q (w 0x103c203840907aa 0x4e01a8001032a 0x112c018c17f09fd 0x48a01ac18f0032) (w 0x106018844b0562 0x59c0f6825b0abd 0xecc1e480ef049a 0xcc0a38045016e)) (q (w 0x9540ca819d0336 0x35414f81e4808b 0x8bc188855f05da 0x12c410b804102ea) (w 0x63c02285930472 0x1fc00184a1038e 0x95400081950aa2 0xd400940418026))) (q (q (w 0xc00081950942 0x32421b40358082 0x40ca84a10026 0x55a01ac0350006) (w 0x4b41c1806f00ce 0x5c42818011058a 0x1dc117404182de 0x1c05d4045844a)) (q (w 0xb421d81b50032 0x24c046810f01c2 0x63c00980310132 0x72421440078002) (w 0x1c01480678a42 0x63c01680130062 0x35408840078002 0x642c981090046))))) (q (q (q (q (w 0xa420e802f0852 0x154400181c70002 0x1684176801300fe 0x352011c255006a) (w 0x42406f8111053e 0x168417680010b26 0x6600c8255006a 0x1bc0aa800d0231)) (q (w 0xbc1c083910562 0x154400c814701ea 0x40ca819d0336 0x71c009807f0b42) (w 0x95402280350006 0xf4200cc02d02e6 0x8c00c843b0aae 0x4c0c78031000e))) (q (q (w 0xa9421240078002 0x9241238041000e 0x6740cd85510066 0xd42d08001032a) (w 0xc0e3801300fe 0x10a003c255005a 0x524093849d00be 0x42c05e843f02c2)) (q (w 0xce406c8425042a 0x168402082ed031e 0xcc1248247000e 0x4c03f803504aa) (w 0xb400181c70aa2 0x40ca819d0336 0x27c11c84288033 0x574176818f0086)))) (q (q (q (w 0x168420f80c3024e 0x1c00c80c904aa 0x601a80010026 0x401480670045) (w 0x4c00380190192 0x1e0458001805a 0x29c20f808f0041 0x5e42b2818f084a)) (q (w 0x4003840700ea 0x29c04781ba8033 0x56c0c1802b010e 0x63c0bd8427021a) (w 0x4e2010c40702f2 0x3c41ec4023811e 0x46c09a40298242 0x49c0a5802905fa))) (q (q (w 0x6e40628053083e 0x23c0b4802300ae 0x107400c8087004e 0xdc035806d0042) (w 0x63c0ce819b01ee 0x15940bc817b084a 0x1c20380750842 0x97200cc00107ae)) (q (w 0x284060803d064e 0x23c039805b037a 0x842dd80ae8043 0x619c800100e6) (w 0x7ba010c09d019d 0x8e051816304e6 0x2ba013c0b300d1 0x23c0dd81b9018a))))))) (q (q (q (q (q (q (w 0xae031810a8053 0x452016c06308cd 0x142006c00d0022 0x113a017c3190636) (w 0x28c22e402b8056 0x47c02381808063 0x1fc1a684f1004a 0x194040837f036a)) (q (w 0x5dc0bc80f701b6 0x1144190845507ba 0xce059801101c2 0xcc01ac18f00d1) (w 0x89c05f40338166 0x114422a83dd08ba 0x36c06e8030806f 0x1c422b8011006e))) (q (q (w 0x8a018c0b30066 0xbec011c37f01b6 0xf7411381d5000a 0xce008845108aa) (w 0xc841a6806308a5 0xcc22e40378876 0xce22b816f0062 0x7e01281db003d)) (q (w 0xf600a8081036a 0xf407b803502ed 0xce228816f0066 0x11541ee803706fd) (w 0x15201ac1710022 0x58c22e4025804a 0x9d40da81dd004a 0xc84015841e806f)))) (q (q (q (w 0x8c411280348057 0x3a4015845d03aa 0x5400f403581ca 0x9d40da81dd006a) (w 0x31c0198466803f 0xf74229810b03ea 0xce228846508aa 0x8a003c00708a1)) (q (w 0xc417d8011000a 0x12c0ea816f02e2 0x11541ee800708ce 0x7740ed845d00fe) (w 0x4233400588a2 0x6015810b083e 0x119422e8451000a 0x42284005889e))) (q (q (w 0x9dc0b6400188ca 0xab418b85030b3a 0x19400f400781ca 0xdc07b841f06fe) (w 0x44072800708ce 0x113c000817102de 0xf74232800508c2 0x1622e807f08aa)) (q (w 0x22a003c1f108cd 0x140f884670006 0x22001c45d08a2 0x4c03e400583a2) (w 0xccc22e800708a2 0x15e419440078006 0x1194230845d0002 0x9dc017816c8023))))) (q (q (q (q (w 0x15d40b7804f01ca 0xab422a83dd0002 0x119416a82d30382 0x1184156801108ba) (w 0x1c0018409000a 0xc22b4001889e 0xb2003c2390007 0x1c038845d0026)) (q (w 0x5c227401188a2 0x17401040138666 0x5e40d781b10276 0x113c12c84e902ee) (w 0x4c002846107ba 0x13a4227401788a2 0x64c23083dd019e 0x114400280170322))) (q (q (w 0xd340038408803f 0x4c00f81510876 0x10240668002800f 0xb5409981590152) (w 0xf74195832d0636 0x5c0c8846108aa 0x1c0d98005060e 0xe228801308ca)) (q (w 0x2cc0388033089d 0x5c0ca84670356 0x56200bc4510026 0xc00b8249048e) (w 0x11541ee8307000e 0x11440098465000a 0x107a001c01304b2 0xe00184530022)))) (q (q (q (w 0x6001800108ad 0x5f2001c1410205 0x2d40054007828a 0x460b280008017) (w 0xc3c18885310145 0x1ec0df401383aa 0x200bc17f01a2 0xb8c000401f81e6)) (q (w 0x24407080388043 0x3409840238582 0xae0e883d8801b 0xb62038075085d) (w 0x2018c1610001 0x2c0004033807e 0x6c009816c8003 0x10bc211826b0542))) (q (q (w 0xc147400b8852 0x1740a9400381a6 0x9ac0d781b1027e 0x16cc01740138542) (w 0x84141401b82be 0x5ba00fc2bd003e 0xcac196831901f6 0x6600c842e805f)) (q (w 0x132018c0310171 0x108408685210042 0x41417f402181c2 0x9c00d838d01da) (w 0x10cc0c7819101ca 0x4bc002800f0872 0x5c4010842707ae 0x10da002c421084a)))))) (q (q (q (q (w 0x108c2108005003a 0x10942d88421010a 0xea002c0490842 0x38c073800d0156) (w 0x3f400785af0322 0x108c154817102de 0xf5c2138425000a 0x1084042801f083a)) (q (w 0xc6c121832a801b 0x34219800504d6 0x2a007c4250316 0x4c05980e50062) (w 0xe4c21c84f7083a 0x4dc0968525005e 0x1421382d105aa 0x10cc212818b0b3a))) (q (q (w 0x1084024800f001a 0x1413582a104f2 0x4aa005c00d0866 0x34219800504d6) (w 0xc8c0b5816e801f 0x34219801b001e 0x10940c583d7084e 0x99c030814e801f)) (q (w 0x1c001809502b2 0x5bc07480e50026 0xe4c1e1800f0a4a 0x16cc1c6812d0266) (w 0x1674005801b0b06 0xf5c21080490316 0x9ac1508425084e 0xe0068433000a)))) (q (q (q (w 0x1621c80190845 0xa40de80d10305 0x4340018355034a 0xb9a003c0030022) (w 0x541c4842f00e2 0xac219834b05da 0x92005c00306aa 0xb4119807105ce)) (q (w 0x5c005824f085e 0x1c20e81690846 0x1e00181a50006 0x2e00183550a11) (w 0xe64041806b06c9 0x26c0a6819f0162 0x145c0e0802300a6 0x5a402c8407005a))) (q (q (w 0x2b408080ff083a 0xce40d5842707ae 0xbe4003800306aa 0xa3c07b838905ce) (w 0xa84176842f04d6 0xac219800b002a 0xe00284230842 0x23400140058132)) (w 0x2e0198002800f 0x2001c0970005 0xc0528007030e 0x4800b000a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2309368 : (runProg 5 (evenMask 217) (s2309368,get4 s2309368 0) p2309368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h56 h58 h59 h60 h64 h74 h89 h93 h94 h106 h107 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u124 := (R u60 Z3052 60)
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
  have u90 := (R u121 (R u93 (R u89 Z1268 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1279 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1280 89) 93) 121)
  have u108 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u110 110) u122 122)
  have u98 := (R (R (R u106 (R (R Z2168 u74 74) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2223 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s2309368 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1958,Z3936,(R u1 Z6 1)⟩,⟨Z547,(R (R (R Z2567 u34 34) u58 58) u178 178),(R Z4036 u91 91),Z547⟩,⟨Z935,(R u120 Z2903 120),Z935,Z935⟩,⟨(R (R (R Z1443 u90 90) u91 91) u124 124),Z3413,(R (R (R Z1443 u90 90) u91 91) u124 124),(R (R (R Z1443 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2059,(R (R Z3962 u14 14) u90 90),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z714 7),(R u60 Z2649 60),Z4077,(R u7 Z714 7)⟩,⟨Z1019,Z3158,Z1019,Z1019⟩,⟨(R u93 Z1581 93),Z3645,(R u93 Z1581 93),(R u93 Z1581 93)⟩⟩,⟨⟨Z293,(R u37 Z2278 37),Z3988,Z293⟩,⟨Z788,(R u120 Z2692 120),Z4123,Z788⟩,⟨(R u7 Z1146 7),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1658 u94 94),Z3810,(R Z1658 u94 94),(R Z1658 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z4011 u22 22),(R u7 Z344 7)⟩,⟨Z864,(R u120 Z2790 120),Z864,Z864⟩,⟨(R u120 Z1221 120),Z3317,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R (R Z1839 u34 34) u44 44) u164 164),(R Z3903 u90 90),(R (R (R Z1839 u34 34) u44 44) u164 164),(R (R (R Z1839 u34 34) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R u37 (R u7 Z1974 7) 37),(R Z3941 u22 22),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z593 u74 74),Z2606,(R Z4043 u91 91),(R Z593 u74 74)⟩,⟨(R (R Z964 u81 81) u91 91),(R u120 Z2909 120),(R (R Z964 u81 81) u91 91),(R (R Z964 u81 81) u91 91)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z3488,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩⟩,⟨⟨Z157,Z2181,(R Z3968 u14 14),Z157⟩,⟨Z764,(R u60 Z2656 60),Z4099,Z764⟩,⟨(R u93 Z1058 93),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1589,Z3665,Z1589,Z1589⟩⟩,⟨⟨(R u71 Z322 71),Z2343,Z3994,(R u71 Z322 71)⟩,⟨Z796,(R u37 Z2712 37),Z4131,Z796⟩,⟨(R u71 Z1171 71),(R (R Z3259 u123 123) u125 125),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 (R u98 Z1752 98) 106),Z3824,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩⟩,⟨⟨(R u1 Z402 1),(R Z2485 u110 110),(R (R Z4017 u90 90) u91 91),(R u1 Z402 1)⟩,⟨Z879,(R u120 Z2795 120),Z879,Z879⟩,⟨(R u120 Z1226 120),Z3324,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u108 (R u98 Z1858 98) 108),Z3909,(R u108 (R u98 Z1858 98) 108),(R u108 (R u98 Z1858 98) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u71 Z2000 71) 101),Z3946,(R u1 Z43 1)⟩,⟨(R (R Z699 u74 74) u94 94),(R (R Z2618 u59 59) u179 179),Z4065,(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z2924 57),(R (R Z991 u28 28) u148 148),(R (R Z991 u28 28) u148 148)⟩,⟨Z1558,Z3545,Z1558,Z1558⟩⟩,⟨⟨Z162,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3973 u14 14),Z162⟩,⟨Z776,(R u60 Z2667 60),Z4112,Z776⟩,⟨Z1112,(R (R (R Z3206 u94 94) u122 122) u125 125),Z1112,Z1112⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),Z3699,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z332 71),Z2383,(R (R Z4000 u22 22) u91 91),(R u71 Z332 71)⟩,⟨Z800,Z2753,Z4148,Z800⟩,⟨Z1199,Z3293,Z1199,Z1199⟩,⟨(R u106 (R u98 Z1758 98) 106),Z3868,(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩⟩,⟨⟨Z496,(R u57 Z2499 57),(R Z4023 u90 90),Z496⟩,⟨Z902,Z2824,Z902,Z902⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z3352,(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1889 101),Z3918,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2034 u56 56),Z3958,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R (R Z2642 u113 113) u123 123),(R Z4071 u107 107),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z996 u28 28) u148 148),(R u57 Z3110 57),(R (R Z996 u28 28) u148 148),(R (R Z996 u28 28) u148 148)⟩,⟨Z1563,Z3609,Z1563,Z1563⟩⟩,⟨⟨Z186,(R u108 (R u106 Z2264 106) 108),(R Z3979 u14 14),Z186⟩,⟨(R Z780 u14 14),Z2683,Z4118,(R Z780 u14 14)⟩,⟨(R Z1128 u94 94),Z3211,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z1654 u94 94),Z3746,(R Z1654 u94 94),(R Z1654 u94 94)⟩⟩,⟨⟨(R u7 Z340 7),Z2392,(R Z4006 u22 22),(R u7 Z340 7)⟩,⟨Z809,(R u120 Z2780 120),Z4157,Z809⟩,⟨Z1210,(R u120 Z3304 120),Z1210,Z1210⟩,⟨Z1791,(R Z3898 u14 14),Z1791,Z1791⟩⟩,⟨⟨Z512,(R (R (R Z2562 u34 34) u58 58) u178 178),(R Z4029 u90 90),Z512⟩,⟨Z919,(R u120 Z2841 120),Z919,Z919⟩,⟨(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z3386,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1907 37),Z3925,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u37 (R u7 Z1962 7) 37),Z3937,(R u1 Z15 1)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z2589 u113 113) u122 122),(R Z4039 u91 91),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨Z938,(R u120 Z2906 120),Z938,Z938⟩,⟨(R (R (R Z1444 u90 90) u91 91) u124 124),Z3420,(R (R (R Z1444 u90 90) u91 91) u124 124),(R (R (R Z1444 u90 90) u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2076 57),(R (R Z3963 u14 14) u91 91),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z722 7),Z2650,Z4078,(R u7 Z722 7)⟩,⟨Z1021,Z3166,Z1021,Z1021⟩,⟨(R u93 Z1582 93),Z3651,(R u93 Z1582 93),(R u93 Z1582 93)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z2281 37),Z3989,(R Z296 u69 69)⟩,⟨Z790,(R Z2697 u124 124),Z4128,Z790⟩,⟨(R u7 Z1148 7),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3820,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4012 u22 22),(R u71 Z368 71)⟩,⟨Z866,(R u120 Z2792 120),Z866,Z866⟩,⟨Z1222,Z3319,Z1222,Z1222⟩,⟨(R (R Z1843 u44 44) u164 164),(R Z3904 u90 90),(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u71 Z1988 71) 101),(R Z3942 u90 90),Z35⟩,⟨(R u93 Z628 93),Z2613,(R Z4045 u91 91),(R u93 Z628 93)⟩,⟨(R (R Z969 u81 81) u91 91),(R u120 Z2910 120),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z1513,Z3500,Z1513,Z1513⟩⟩,⟨⟨Z158,Z2185,(R Z3969 u14 14),Z158⟩,⟨Z765,Z2657,Z4101,Z765⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1606,Z3666,Z1606,Z1606⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2351 u14 14) u42 42),Z3997,(R u71 Z327 71)⟩,⟨Z797,(R u37 Z2716 37),(R Z4142 u107 107),Z797⟩,⟨Z1177,(R Z3262 u123 123),Z1177,Z1177⟩,⟨(R u106 (R u98 Z1753 98) 106),Z3825,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩⟩,⟨⟨Z443,(R u57 Z2490 57),(R Z4019 u90 90),Z443⟩,⟨Z880,Z2804,Z880,Z880⟩,⟨(R u120 Z1228 120),Z3327,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u37 Z1876 37),Z3910,(R u37 Z1876 37),(R u37 Z1876 37)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z2022,Z3949,(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R Z2619 u59 59) u179 179),Z4067,(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2926 57),(R (R Z992 u28 28) u148 148),(R (R Z992 u28 28) u148 148)⟩,⟨Z1559,Z3551,Z1559,Z1559⟩⟩,⟨⟨Z163,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3974 u14 14),Z163⟩,⟨Z777,(R u120 Z2674 120),Z4113,Z777⟩,⟨(R Z1123 u94 94),(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3703,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2385,(R Z4002 u22 22),(R u71 (R Z333 u69 69) 71)⟩,⟨Z801,Z2758,Z4151,Z801⟩,⟨(R (R Z1205 u22 22) u56 56),(R u120 Z3298 120),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z1765,Z3895,Z1765,Z1765⟩⟩,⟨⟨Z499,(R u57 Z2503 57),(R Z4024 u90 90),Z499⟩,⟨Z903,(R Z2829 u56 56),Z903,Z903⟩,⟨(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z3382,(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u101 Z1895 101),Z3919,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2054 120),Z3959,(R u7 (R u1 Z100 1) 7)⟩,⟨Z705,(R Z2643 u113 113),Z4072,Z705⟩,⟨Z1011,(R u57 Z3111 57),Z1011,Z1011⟩,⟨Z1571,Z3610,Z1571,Z1571⟩⟩,⟨⟨Z187,(R u108 Z2267 108),(R Z3980 u22 22),Z187⟩,⟨(R Z782 u14 14),(R u120 Z2685 120),Z4119,(R Z782 u14 14)⟩,⟨(R u7 Z1135 7),Z3226,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1655 u94 94),Z3749,(R Z1655 u94 94),(R Z1655 u94 94)⟩⟩,⟨⟨(R u7 Z341 7),Z2408,(R Z4007 u22 22),(R u7 Z341 7)⟩,⟨(R u1 Z814 1),(R u120 Z2781 120),Z4160,(R u1 Z814 1)⟩,⟨(R u120 Z1212 120),(R u120 Z3305 120),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z1813 u97 97) u107 107),Z3900,(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩⟩,⟨⟨Z519,(R (R Z2563 u58 58) u178 178),(R Z4032 u90 90),Z519⟩,⟨Z922,Z2843,Z922,Z922⟩,⟨(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z3388,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1913 37),Z3926,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u7 Z1971 7) 37),Z3938,(R (R u1 Z18 1) u5 5)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2594,(R Z4040 u91 91),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨Z940,(R u120 Z2907 120),Z940,Z940⟩,⟨(R u93 Z1487 93),Z3424,(R u93 Z1487 93),(R u93 Z1487 93)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2080 57),(R Z3965 u14 14),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z733 71),Z2651,Z4082,(R u71 Z733 71)⟩,⟨Z1022,Z3178,Z1022,Z1022⟩,⟨(R u93 Z1583 93),Z3661,(R u93 Z1583 93),(R u93 Z1583 93)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3992,(R u7 (R Z317 u5 5) 7)⟩,⟨Z794,(R u37 Z2703 37),Z4129,Z794⟩,⟨(R u7 Z1149 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3821,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4015 u22 22),(R u1 Z389 1)⟩,⟨Z873,(R u120 Z2793 120),Z873,Z873⟩,⟨(R u120 Z1223 120),Z3321,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u164 164),(R Z3905 u91 91),(R (R (R Z1844 u34 34) u44 44) u164 164),(R (R (R Z1844 u34 34) u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u71 Z1997 71) 101),(R Z3943 u91 91),(R u1 Z37 1)⟩,⟨(R u93 Z635 93),(R (R Z2615 u59 59) u179 179),(R Z4048 u91 91),(R u93 Z635 93)⟩,⟨Z970,(R u120 Z2911 120),Z970,Z970⟩,⟨(R (R (R Z1521 u14 14) u22 22) u29 29),Z3501,(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R (R Z1521 u14 14) u22 22) u29 29)⟩⟩,⟨⟨Z160,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3970 u14 14),Z160⟩,⟨Z768,(R u60 Z2661 60),Z4103,Z768⟩,⟨Z1106,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1106,Z1106⟩,⟨Z1614,Z3670,Z1614,Z1614⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2354 u14 14) u42 42),Z3998,(R u71 Z328 71)⟩,⟨Z798,(R u101 Z2736 101),(R Z4145 u107 107),Z798⟩,⟨Z1182,(R (R Z3263 u123 123) u125 125),Z1182,Z1182⟩,⟨(R u106 (R u98 Z1755 98) 106),Z3854,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩⟩,⟨⟨Z454,(R u57 Z2493 57),(R Z4020 u90 90),Z454⟩,⟨Z884,Z2806,Z884,Z884⟩,⟨Z1305,Z3328,Z1305,Z1305⟩,⟨(R u37 Z1885 37),Z3913,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩⟩,⟨⟨⟨Z88,Z2026,Z3950,Z88⟩,⟨(R (R Z702 u94 94) u110 110),(R (R Z2620 u59 59) u179 179),Z4068,(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),(R (R Z994 u28 28) u148 148),(R (R Z994 u28 28) u148 148)⟩,⟨Z1560,Z3599,Z1560,Z1560⟩⟩,⟨⟨Z164,(R u108 (R u106 Z2260 106) 108),(R Z3975 u14 14),Z164⟩,⟨Z778,(R u120 Z2679 120),(R Z4116 u107 107),Z778⟩,⟨(R Z1124 u94 94),(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1651,Z3706,Z1651,Z1651⟩⟩,⟨⟨Z334,Z2388,(R Z4003 u22 22),Z334⟩,⟨Z803,Z2770,Z4152,Z803⟩,⟨(R (R Z1206 u22 22) u56 56),(R u120 Z3299 120),(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨Z1773,Z3896,Z1773,Z1773⟩⟩,⟨⟨Z503,Z2541,(R (R Z4026 u90 90) u107 107),Z503⟩,⟨Z909,(R Z2830 u56 56),Z909,Z909⟩,⟨Z1358,Z3384,Z1358,Z1358⟩,⟨(R u101 Z1896 101),Z3920,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2056 120),(R Z3960 u14 14),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z710 7),(R (R Z2646 u113 113) u123 123),Z4073,(R u7 Z710 7)⟩,⟨Z1017,(R u57 Z3116 57),Z1017,Z1017⟩,⟨Z1572,Z3613,Z1572,Z1572⟩⟩,⟨⟨Z287,(R (R u108 (R Z2274 u107 107) 108) u124 124),(R Z3981 u90 90),Z287⟩,⟨Z785,(R u120 Z2686 120),Z4120,Z785⟩,⟨(R u7 Z1137 7),Z3231,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1656 u94 94),Z3752,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),(R Z2434 u107 107),(R (R Z4009 u22 22) u107 107),(R u7 Z342 7)⟩,⟨(R u1 Z821 1),(R u120 Z2783 120),Z4161,(R u1 Z821 1)⟩,⟨(R u120 Z1217 120),(R u120 Z3310 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1818,(R Z3901 u22 22),Z1818,Z1818⟩⟩,⟨⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R (R (R Z2565 u34 34) u58 58) u178 178),(R Z4033 u90 90),(R (R (R Z545 u73 73) u91 91) u107 107)⟩,⟨Z926,(R u120 Z2886 120),Z926,Z926⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z3390,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u101 Z1934 101),Z3928,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 (R u7 Z1973 7) 37),(R Z3939 u14 14),(R u65 Z19 65)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2600,(R (R Z4042 u91 91) u107 107),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨Z950,(R u120 Z2908 120),Z950,Z950⟩,⟨(R u93 (R u89 Z1490 89) 93),Z3469,(R u93 (R u89 Z1490 89) 93),(R u93 (R u89 Z1490 89) 93)⟩⟩,⟨⟨Z141,(R Z2086 u42 42),(R Z3966 u14 14),Z141⟩,⟨Z758,(R u60 Z2655 60),(R Z4087 u107 107),Z758⟩,⟨(R u93 Z1051 93),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1588,Z3663,Z1588,Z1588⟩⟩,⟨⟨(R u71 Z319 71),Z2332,Z3993,(R u71 Z319 71)⟩,⟨Z795,(R u37 Z2706 37),Z4130,Z795⟩,⟨(R u71 Z1167 71),(R (R Z3258 u123 123) u125 125),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3823,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4016 u22 22),(R u1 Z396 1)⟩,⟨Z878,(R u120 Z2794 120),Z878,Z878⟩,⟨(R u120 Z1224 120),Z3322,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R u98 Z1846 98) 108),(R Z3906 u91 91),(R u108 (R u98 Z1846 98) 108),(R u108 (R u98 Z1846 98) 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u71 Z1999 71) 101),Z3945,(R u1 Z38 1)⟩,⟨Z680,(R (R Z2616 u59 59) u179 179),(R Z4049 u91 91),Z680⟩,⟨Z971,(R u57 Z2923 57),Z971,Z971⟩,⟨Z1553,Z3505,Z1553,Z1553⟩⟩,⟨⟨Z161,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3972 u14 14) u107 107),Z161⟩,⟨Z775,(R u60 Z2662 60),Z4104,Z775⟩,⟨Z1109,(R (R (R Z3205 u110 110) u122 122) u125 125),Z1109,Z1109⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),Z3689,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R u71 Z331 71),Z2382,(R (R Z3999 u22 22) u90 90),(R u71 Z331 71)⟩,⟨Z799,(R u101 Z2742 101),Z4147,Z799⟩,⟨Z1187,(R u120 Z3292 120),Z1187,Z1187⟩,⟨(R u106 (R u98 Z1756 98) 106),Z3866,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R u57 Z2497 57),(R Z4022 u90 90),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z887 u22 22),Z2817,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z3351,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3916,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2029,Z3955,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z2641 u113 113) u123 123),Z4069,(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z3106 57),(R (R Z995 u28 28) u148 148),(R (R Z995 u28 28) u148 148)⟩,⟨Z1562,Z3602,Z1562,Z1562⟩⟩,⟨⟨Z181,(R u108 (R u106 Z2262 106) 108),(R Z3978 u14 14),Z181⟩,⟨(R Z779 u14 14),(R u120 Z2680 120),(R Z4117 u107 107),(R Z779 u14 14)⟩,⟨(R Z1126 u94 94),(R (R (R Z3210 u94 94) u110 110) u122 122),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1653 u94 94),Z3743,(R Z1653 u94 94),(R Z1653 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),Z2389,(R Z4005 u22 22),(R u7 Z339 7)⟩,⟨Z804,(R (R Z2776 u22 22) u56 56),Z4153,Z804⟩,⟨Z1209,Z3300,Z1209,Z1209⟩,⟨Z1788,(R Z3897 u14 14),Z1788,Z1788⟩⟩,⟨⟨Z509,Z2548,(R Z4027 u90 90),Z509⟩,⟨Z917,(R u120 Z2837 120),Z917,Z917⟩,⟨(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z3385,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3924 u107 107),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2057 120),(R (R Z3961 u14 14) u22 22),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z713 7),Z2647,Z4074,(R u7 Z713 7)⟩,⟨Z1018,(R u57 Z3117 57),Z1018,Z1018⟩,⟨(R Z1577 u29 29),Z3644,(R Z1577 u29 29),(R Z1577 u29 29)⟩⟩,⟨⟨Z290,Z2276,Z3984,Z290⟩,⟨Z787,Z2689,Z4121,Z787⟩,⟨(R u7 Z1139 7),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1657,Z3756,Z1657,Z1657⟩⟩,⟨⟨(R u7 Z343 7),Z2435,(R Z4010 u22 22),(R u7 Z343 7)⟩,⟨(R (R Z833 u25 25) u145 145),Z2788,Z4167,(R (R Z833 u25 25) u145 145)⟩,⟨Z1219,(R Z3313 u124 124),Z1219,Z1219⟩,⟨Z1825,(R Z3902 u22 22),Z1825,Z1825⟩⟩,⟨⟨Z546,(R (R (R Z2566 u34 34) u58 58) u178 178),(R Z4035 u91 91),Z546⟩,⟨Z932,(R u120 Z2896 120),Z932,Z932⟩,⟨Z1437,Z3412,Z1437,Z1437⟩,⟨(R u101 Z1941 101),Z3930,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2309368 ok2309368)
