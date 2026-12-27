import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1597596) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 1728595) (lf 141304358985951)) (node (node (lf 1187975) (lf 116560715481146) (lf 1187975) (lf 1187975)) (lf 3959840787) (lf 14698569883) (lf 3522841)) (node (node (lf 153933775577110) (lf 2080975) (lf 153933775577110) (lf 153933775577110)) (lf 140200686117039) (lf 15369789603) (lf 3178833)) (node (lf 106113677861009) (lf 1477224663142154248) (lf 7449960551) (lf 3506557))) (node (node (node (lf 4630814725) (lf 11274838056) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 1531274456545771588) (lf 141304224751841)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 1396149973036711974) (lf 123709890863261) (lf 3424553)) (node (node (lf 120409073868947) (lf 136354475212896) (lf 120409073868947) (lf 120409073868947)) (lf 1441187619047702560) (lf 61029808136231) (lf 3490139)) (node (lf 15235063971) (lf 876635) (lf 679987) (lf 12886007872))) (node (node (node (lf 1122313) (lf 109962706092076) (lf 1122313) (lf 1122313)) (lf 96768634421388) (lf 999917328870719638) (lf 3326211)) (node (node (lf 14161240211) (lf 15302418532) (lf 14161240211) (lf 14161240211)) (lf 94905178124558541550600218) (lf 140202833862815) (lf 3309885)) (node (lf 6375596059) (lf 1859779) (lf 136904835915945) (lf 3228003)) (node (lf 125905692565667) (lf 630853) (lf 140754200363224) (lf 15301927012))) (node (node (node (lf 1155085) (lf 12214460470) (lf 1155085) (lf 1155085)) (lf 16040583343) (lf 136904298930329) (lf 3260687)) (node (node (lf 47832447000599) (lf 17047289928) (lf 47832447000599) (lf 47832447000599)) (lf 35738356244535) (lf 9445746397716005191888) (lf 3211591)) (node (lf 53330676293663) (lf 8412670172895966150788) (lf 15772442795) (lf 3359091)) (node (lf 56628003282983) (lf 1827023) (lf 17114816731) (lf 109961363914776)))) (node (node (node (node (lf 1106053) (lf 14228357204) (lf 1106053) (lf 1106053)) (lf 128104447402149) (lf 6107619411) (lf 141304358756543)) (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 1466515) (lf 68725987057755) (lf 3178785)) (node (node (lf 10805780631) (lf 126458065109076) (lf 10805780631) (lf 10805780631)) (lf 140200551866551) (lf 1876069) (lf 3375445)) (node (lf 8265006124671624773784) (lf 128106595147913) (lf 140203773485287) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 102815948431523) (lf 14832804037) (lf 1157564759124410592)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 104465887019174) (lf 9298167940976811344076) (lf 3309867)) (node (node (lf 10537361549) (lf 136354743648356) (lf 10537361549) (lf 10537361549)) (lf 140750441922736) (lf 1612349146650951718) (lf 3211615)) (node (lf 15235113123) (lf 1794253) (lf 2056371) (lf 13422362631))) (node (node (node (lf 40134925950981) (lf 117659287601196) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 123709622509769) (lf 3482023)) (node (node (lf 1286297) (lf 16912449603) (lf 1286297) (lf 1286297)) (lf 1126004372998078634) (lf 9371954918371161129118) (lf 3277119)) (node (lf 10805829783) (lf 46734143692805) (lf 128108474212521) (lf 3359079)) (node (lf 11342749829) (lf 14027432077) (lf 140754200363224) (lf 16912449543))) (node (node (node (lf 112710479126669) (lf 123157516910646) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 9150562459341049888920) (lf 3358995)) (node (node (lf 84023517546408279781031942) (lf 14362992726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738356211743) (lf 9445746397715736690848) (lf 3375433)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 876589) (lf 3375481)) (node (lf 100616656707747) (lf 6510223437) (lf 9372081034554964132026) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 15436316774) (lf 1335431) (lf 1335431)) (lf 1044931881915957384) (lf 14698602707) (lf 1153061708313116862)) (node (node (lf 1695919) (lf 12885450816) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 68725987057741) (lf 3391779)) (node (node (lf 50031738707987) (lf 123159664394326) (lf 50031738707987) (lf 50031738707987)) (lf 140200551833759) (lf 1603336999258325028) (lf 3490133)) (node (lf 2885984291) (lf 7969930299079227113608) (lf 1144045712696787118) (lf 11275395112))) (node (node (node (lf 73735) (lf 136350717116456) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 1204243) (lf 1695939) (lf 1204243) (lf 1204243)) (lf 855784546461073558) (lf 53332690034775) (lf 3473719)) (node (node (lf 14832345229) (lf 138553901154406) (lf 14832345229) (lf 14832345229)) (lf 1597507) (lf 1071984270166999206) (lf 3342687)) (node (lf 55528088969251) (lf 1794243) (lf 137454121795762) (lf 1695879))) (node (node (node (lf 40134926082057) (lf 136350985551916) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 119311441666201) (lf 3178761)) (node (node (lf 14295474309) (lf 13422420040) (lf 14295474309) (lf 14295474309)) (lf 35738222026797) (lf 53332555735073) (lf 3408193)) (node (lf 12819095707) (lf 125907840344261) (lf 1925227) (lf 3309935)) (node (lf 15369347237) (lf 990906280989720716) (lf 8389615675) (lf 10470227992))) (node (node (node (lf 139271) (lf 138550679928886) (lf 139271) (lf 139271)) (lf 864788446912544912) (lf 6241869907) (lf 3227927)) (node (node (lf 118209782161559) (lf 15302516836) (lf 118209782161559) (lf 118209782161559)) (lf 11732417495893667069982) (lf 7181475939) (lf 3490121)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 827469) (lf 3473785)) (node (lf 100617059360931) (lf 6510223377) (lf 8389369917) (lf 138548666662936)))) (node (node (node (node (lf 873787397950718084) (lf 94569274638376) (lf 873787397950718084) (lf 873787397950718084)) (lf 32438613270563) (lf 1744981) (lf 141304359002305)) (node (node (lf 5435957257) (lf 13893107776) (lf 5435957257) (lf 5435957257)) (lf 34638307680295) (lf 123709890977949) (lf 3326245)) (node (node (lf 120407194837147) (lf 138552827412566) (lf 120407194837147) (lf 120407194837147)) (lf 1581121) (lf 125909249589412) (lf 3424599)) (node (lf 87650737709102135901454371) (lf 647245) (lf 1007699) (lf 12214919222))) (node (node (node (lf 1122439) (lf 102266124582956) (lf 1122439) (lf 1122439)) (lf 11068316684945203691532) (lf 999917878962176198) (lf 3227907)) (node (node (lf 1269907) (lf 14362894422) (lf 1269907) (lf 1269907)) (lf 67624193466427) (lf 12913153249393488019486) (lf 3391803)) (node (node (lf 2214846487) (lf 17047715964) (lf 2214846487) (lf 2214846487)) (lf 811075) (lf 136904835916005) (lf 3473761)) (node (lf 10773348923200854310916) (lf 1679437) (lf 3080313) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 105565330604086) (lf 110511187435657) (lf 110511187435657)) (lf 12819226795) (lf 136903762026697) (lf 3178765)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 1423172670715281452) (lf 1585320401457250336) (lf 3522881)) (node (lf 14966841503) (lf 125908377247941) (lf 7181459499) (lf 3441009)) (node (lf 25841275035683) (lf 778319) (lf 16980599019) (lf 102264782405656))) (node (node (node (lf 385055) (lf 13087752250) (lf 385055) (lf 385055)) (lf 3959873587) (lf 104576584825608357357961242) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 16644694136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117051) (lf 7181459491) (lf 3244363)) (node (lf 123705863938201) (lf 40136939708425) (lf 630829) (lf 3219847)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 140754468946140) (lf 12215091254))))) (node (node (node (node (node (lf 286725) (lf 13423050824) (lf 286725) (lf 286725)) (lf 162730472685604) (lf 5839167571) (lf 141304358985919)) (node (node (lf 1302673) (lf 117660227125306) (lf 1302673) (lf 1302673)) (lf 1499315) (lf 9224371956933029675162) (lf 3195163)) (node (node (lf 153933305790472) (lf 117661971955796) (lf 153933305790472) (lf 153933305790472)) (lf 140200686117023) (lf 15772475619) (lf 3211601)) (node (lf 123705863905425) (lf 1477224663142137864) (lf 7449960495) (lf 3539325))) (node (node (node (lf 1122437) (lf 13087604776) (lf 1122437) (lf 1122437)) (lf 10994736881380318609451) (lf 186923151433796) (lf 141304224751809)) (node (node (lf 11879456909) (lf 136352327729216) (lf 11879456909) (lf 11879456909)) (lf 1396149973036711958) (lf 139103322218653) (lf 3457321)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 175926223028256) (lf 1612349146651181126) (lf 3178845)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 1666398938913718322) (lf 1597447))) (node (node (node (lf 13745036271621) (lf 11543371820) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 123709622509781) (lf 3350935)) (node (node (lf 1253523) (lf 15436636262) (lf 1253523) (lf 1253523)) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3326269)) (node (lf 4228112407) (lf 1613893) (lf 128108608430249) (lf 3391845)) (node (lf 15369281699) (lf 761933) (lf 17181909224) (lf 15436144742))) (node (node (node (lf 1207006482650996740) (lf 13893025846) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 106114751783085) (lf 136903761928345) (lf 3293455)) (node (node (lf 47832446984211) (lf 14227767375) (lf 47832446984211) (lf 47832446984211)) (lf 35738356244527) (lf 8302034753247350751392) (lf 3227975)) (node (lf 35736342700049) (lf 1630279) (lf 1126030764498763946) (lf 3391859)) (node (lf 56628540153895) (lf 1958095) (lf 17114816699) (lf 10201194520)))) (node (node (node (node (lf 1335429) (lf 14362574934) (lf 1335429) (lf 1335429)) (lf 792726454291169416) (lf 6107586579) (lf 1153061709118554334)) (node (node (lf 1433735) (lf 136351925076026) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 68725718605909) (lf 3211553)) (node (node (lf 10805780617) (lf 136353669906516) (lf 10805780617) (lf 10805780617)) (lf 140200551866543) (lf 6778806341) (lf 3391829)) (node (lf 8265006124671490523280) (lf 119311039013061) (lf 140203773485231) (lf 1277959))) (node (node (node (lf 1351813) (lf 117659019165736) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 990910679573217476) (lf 1157564759124410560)) (node (node (lf 11879587985) (lf 13423370312) (lf 11879587985) (lf 11879587985)) (lf 104465887019158) (lf 8265136760400524181660) (lf 3391789)) (node (node (lf 14832345243) (lf 138553766936676) (lf 14832345243) (lf 14832345243)) (lf 140750441922720) (lf 131407277777095) (lf 3244383)) (node (lf 8338730055520019054755) (lf 1925325) (lf 1859795) (lf 13422878792))) (node (node (node (lf 22541666230281) (lf 123156845821996) (lf 22541666230281) (lf 22541666230281)) (lf 7449468967) (lf 136904298930391) (lf 3514795)) (node (node (lf 1253509) (lf 16913031292) (lf 1253509) (lf 1253509)) (lf 1126004372998078618) (lf 1843297) (lf 3309887)) (node (lf 12819112095) (lf 55531042086981) (lf 136904835670185) (lf 3457383)) (node (lf 15369314469) (lf 14832738501) (lf 2056315) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 125356540198966) (lf 95118293049477) (lf 95118293049477)) (lf 106114751733905) (lf 9150593986187708924056) (lf 3391763)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 34638576148527) (lf 9445746396616225063072) (lf 3408201)) (node (lf 10625612834976808763408) (lf 98531217821735768159698950) (lf 8389484645) (lf 3408249)) (node (lf 127004935774371) (lf 6510223433) (lf 2072701) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 16644276344) (lf 1335443) (lf 1335443)) (lf 1044931881915941000) (lf 14430134419) (lf 1148555359906676926)) (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550824083) (lf 68725718556749) (lf 3178789)) (node (node (lf 1270046982769172498) (lf 125358687682646) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 7084410014100092207262) (lf 127558718603460) (lf 3539285)) (node (lf 3422855203) (lf 8560226109437932765320) (lf 909393) (lf 11543085063))) (node (node (node (lf 188423) (lf 138549740404776) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 1812127763) (lf 14227767363) (lf 1812127763) (lf 1812127763)) (lf 1531963) (lf 53332690001951) (lf 3506487)) (node (node (lf 990879889489084556) (lf 17047535718) (lf 990879889489084556) (lf 990879889489084556)) (lf 565315) (lf 1044962122311188646) (lf 3375457)) (node (lf 24741763391493) (lf 1925315) (lf 2039929) (lf 14227767303))) (node (node (node (lf 79791760533807327459983364) (lf 138550008840236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819243183) (lf 136903762043033) (lf 3211529)) (node (node (lf 1745053) (lf 13893173320) (lf 1745053) (lf 1745053)) (lf 68723839311931) (lf 1585320401457348688) (lf 3440961)) (node (lf 14966579355) (lf 112713432342661) (lf 909419) (lf 3342703)) (node (lf 125905692565637) (lf 1695823) (lf 8255266875) (lf 92369177608216))) (node (node (node (lf 253969) (lf 17047142454) (lf 253969) (lf 253969)) (lf 864788446912512144) (lf 6241869851) (lf 3277079)) (node (node (lf 118209782145171) (lf 15435874383) (lf 118209782145171) (lf 118209782145171)) (lf 11732412989545260630046) (lf 6778806307) (lf 3539273)) (node (lf 123705863954589) (lf 8486466157489704943750) (lf 827437) (lf 3506553)) (node (lf 127005875298467) (lf 101553310987325458780586000) (lf 1711436586065559612) (lf 17046896664)))) (node (node (node (node (lf 1089541) (lf 100066832859176) (lf 1089541) (lf 1089541)) (lf 32438747488291) (lf 1531274456545771588) (lf 141304358969569)) (node (node (lf 5436088337) (lf 116561118134336) (lf 5436088337) (lf 5436088337)) (lf 34638307680279) (lf 139103053766813) (lf 3309863)) (node (node (lf 102814874558611) (lf 17047404630) (lf 102814874558611) (lf 102814874558611)) (lf 35738356260897) (lf 127558718357668) (lf 3473751)) (node (lf 11208532131) (lf 745549) (lf 1007667) (lf 12482723847))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 999917878962176150) (lf 3252619)) (node (node (lf 1728659) (lf 15033172035) (lf 1728659) (lf 1728659)) (lf 94902964506261946789871642) (lf 12913148743045081579550) (lf 3178813)) (node (lf 4228128799) (lf 1614019) (lf 128108608659657) (lf 3490145)) (node (lf 11342749859) (lf 6241787981) (lf 3080313) (lf 15033171975))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 136903762026649) (lf 3162383)) (node (node (lf 30238247673875) (lf 125357748158536) (lf 30238247673875) (lf 30238247673875)) (lf 1423205656064114732) (lf 1585320401323032608) (lf 3547567)) (node (lf 1318945) (lf 125908377182341) (lf 16040943843) (lf 3457393)) (node (lf 30239321546787) (lf 909391) (lf 16980599003) (lf 105563317338136))) (node (node (node (lf 647199) (lf 109963645616186) (lf 647199) (lf 647199)) (lf 3691405347) (lf 14832853147) (lf 3424537)) (node (node (lf 1253401) (lf 16912449615) (lf 1253401) (lf 1253401)) (lf 106115691372719) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 106113677893777) (lf 44535120453641) (lf 8389435469) (lf 3391869)) (node (lf 8486322024707362447494) (lf 123709085524113) (lf 16980590812) (lf 12483526714))))) (node (node (node (node (node (lf 286739) (lf 1278031) (lf 286739) (lf 286739)) (lf 162730472685576) (lf 6107603027) (lf 141304358887647)) (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 1532083) (lf 1810525) (lf 3277083)) (node (node (lf 1261025489527685128) (lf 123159530176596) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015911309487) (lf 15504007331) (lf 3244369)) (node (lf 123708011454617) (lf 114912455614661) (lf 7449927727) (lf 3383707))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 96218878664867) (lf 14295916741) (lf 141304224555201)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 1396146124410372118) (lf 139103053717661) (lf 3506473)) (node (node (lf 981886983952621714) (lf 17047486560) (lf 981886983952621714) (lf 981886983952621714)) (lf 175926223011872) (lf 1612349146651181094) (lf 3277149)) (node (lf 12013854883) (lf 1695949) (lf 2056419) (lf 1105987))) (node (node (node (lf 22541666164741) (lf 13892943916) (lf 22541666164741) (lf 22541666164741)) (lf 3154468903) (lf 119311441764553) (lf 3416479)) (node (node (lf 1286291) (lf 16643981379) (lf 1286291) (lf 1286291)) (lf 94905178124557991190806554) (lf 140202699579551) (lf 3211583)) (node (lf 6375596055) (lf 46734412161093) (lf 136904835899593) (lf 3457381)) (node (lf 11611218085) (lf 14027432133) (lf 17181909208) (lf 16643981319))) (node (node (node (lf 95117487743109) (lf 116560447045686) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 8265118743802991411352) (lf 3326223)) (node (node (lf 47832447049751) (lf 14228774996) (lf 47832447049751) (lf 47832447049751)) (lf 35738356244511) (lf 9445746397716005191840) (lf 3260743)) (node (lf 53328528744465) (lf 56630687899719) (lf 876645) (lf 3539315)) (node (lf 56628540203047) (lf 1712209) (lf 16846250171) (lf 13892780056)))) (node (node (node (node (lf 1597573) (lf 15033663584) (lf 1597573) (lf 1597573)) (lf 1044931881915957412) (lf 14430150867) (lf 1153061709118554302)) (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 53332555767885) (lf 3326241)) (node (node (lf 972865490711134344) (lf 138552693194836) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551866527) (lf 55531981545509) (lf 3424597)) (node (lf 1335331) (lf 128107668971721) (lf 140203773452463) (lf 1278087))) (node (node (node (lf 1613957) (lf 123156577386536) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 1761367) (lf 1157564758855778496)) (node (node (lf 14027202705) (lf 1695811) (lf 14027202705) (lf 14027202705)) (lf 100617260679318) (lf 9298154428528259072156) (lf 3359031)) (node (node (lf 10805813389) (lf 17047519332) (lf 10805813389) (lf 10805813389)) (lf 1153027620231053472) (lf 131407277777063) (lf 3277151)) (node (lf 1351717) (lf 1794255) (lf 1859763) (lf 1695751))) (node (node (node (lf 40133852274697) (lf 125355869110316) (lf 40133852274697) (lf 40133852274697)) (lf 7449600047) (lf 123709622509721) (lf 3547567)) (node (node (lf 1745049) (lf 2080835) (lf 1745049) (lf 1745049)) (lf 1126004372998013082) (lf 53332690051153) (lf 3350935)) (node (lf 14966595743) (lf 55531042021381) (lf 1049465172316979368) (lf 3244399)) (node (lf 125905424130181) (lf 13758931085) (lf 8389615723) (lf 2080775))) (node (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (lf 864788446912544936) (lf 1794139) (lf 3490067)) (node (node (lf 118207768879251) (lf 15034081376) (lf 118207768879251) (lf 118207768879251)) (lf 34638576148511) (lf 1859683) (lf 3424585)) (node (lf 10625756950164884619280) (lf 127008023060679) (lf 8389484589) (lf 3424633)) (node (lf 100617059377319) (lf 53331750363153) (lf 8389615709) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 16912711804) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 14698569875) (lf 141304359002361)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 1458340) (lf 12839492374438441861196) (lf 3227941)) (node (node (lf 1270064574955216914) (lf 126458199326806) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 9371810785588751483038) (lf 127558718603428) (lf 3359063)) (node (lf 6644080675) (lf 8560262138234951729288) (lf 24696963152) (lf 11543830572))) (node (node (node (lf 319495) (lf 17047027752) (lf 319495) (lf 319495)) (lf 1417261) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 10109185075051814371347) (lf 14228676692) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 34638710399027) (lf 105784551419033653416149022) (lf 3522871)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 581699) (lf 1071984270166769830) (lf 3408225)) (node (lf 55528357437477) (lf 1925339) (lf 3080313) (lf 14228185172))) (node (node (node (lf 79791760605864921497911300) (lf 17047060524) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040468655) (lf 123709622493385) (lf 3227913)) (node (node (lf 1745029) (lf 116561655005256) (lf 1745029) (lf 1745029)) (lf 68723570860077) (lf 1585320401457348640) (lf 3473729)) (node (lf 12819095703) (lf 125908377215173) (lf 876643) (lf 3375473)) (node (lf 15369281669) (lf 663631) (lf 8255135803) (lf 94568200896536))) (node (node (node (lf 385041) (lf 105565599039546) (lf 385041) (lf 385041)) (lf 864788446778294416) (lf 6376087635) (lf 3326231)) (node (node (lf 118209782210711) (lf 15436734566) (lf 118209782210711) (lf 118209782210711)) (lf 106115691405487) (lf 7181492323) (lf 3162443)) (node (lf 106113677910169) (lf 1646665) (lf 1024077) (lf 3539321)) (node (lf 127005875364007) (lf 123709085556937) (lf 140754468946140) (lf 11275567144)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 58827831894059) (lf 186923151433810) (lf 141304358969537)) (node (node (lf 10035389081661512712200) (lf 117660629778496) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 30239992635415) (lf 123709890928797) (lf 3375401)) (node (node (lf 120409073885339) (lf 125359358771296) (lf 120409073885339) (lf 120409073885339)) (lf 1441187619047702560) (lf 1892455) (lf 3490135)) (node (lf 11476967587) (lf 745551) (lf 811091) (lf 12483354682))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 96768634470564) (lf 972895731106496662) (lf 3285391)) (node (node (lf 10403111059) (lf 15033983072) (lf 10403111059) (lf 10403111059)) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3195197)) (node (lf 6375612447) (lf 1630403) (lf 128108608659625) (lf 3514795)) (node (lf 125905424130211) (lf 663629) (lf 3080313) (lf 15033491552))) (node (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 136904298930377) (lf 3211535)) (node (node (lf 47830433718291) (lf 136352864600136) (lf 47830433718291) (lf 47830433718291)) (lf 1423205656265465900) (lf 141302345490653) (lf 3178821)) (node (lf 35736342749209) (lf 7822338331541218279556) (lf 16846282987) (lf 3482023)) (node (lf 56627600613411) (lf 1712335) (lf 16980598971) (lf 10201096216))) (node (node (node (lf 647215) (lf 12482895930) (lf 647215) (lf 647215)) (lf 3691405331) (lf 14967070931) (lf 3473689)) (node (node (lf 18143619768329) (lf 16913129596) (lf 18143619768329) (lf 18143619768329)) (lf 106115691372703) (lf 15504023779) (lf 3293515)) (node (lf 123705863938193) (lf 1477224663142154308) (lf 8389435437) (lf 3416479)) (node (lf 8486322024707295297670) (lf 941365585509941392) (lf 17181941980) (lf 12886179904))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695900) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162730472669192) (lf 5704933395) (lf 141304358887615)) (node (node (lf 1695889) (lf 125356808634426) (lf 1695889) (lf 1695889)) (lf 1466531) (lf 53332555817045) (lf 3326235)) (node (node (lf 153933775577096) (lf 125358553464916) (lf 153933775577096) (lf 153933775577096)) (lf 105015911309471) (lf 15772442787) (lf 3342673)) (node (lf 123708011454609) (lf 128107668906183) (lf 13503516619794991923246) (lf 10200743943))) (node (node (node (lf 1155205) (lf 13892911144) (lf 1155205) (lf 1155205)) (lf 102816082665643) (lf 14832836821) (lf 141303956119745)) (node (node (lf 10805715081) (lf 17047224384) (lf 10805715081) (lf 10805715081)) (lf 1396149973036613654) (lf 139103053652125) (lf 3522857)) (node (node (lf 10805813403) (lf 126459138850916) (lf 10805813403) (lf 10805813403)) (lf 106115624206496) (lf 1612345298024710182) (lf 3162463)) (node (lf 15235080355) (lf 1679555) (lf 2056403) (lf 1597575))) (node (node (node (lf 40133852209157) (lf 116559775957036) (lf 40133852209157) (lf 40133852209157)) (lf 4228243499) (lf 136903762043093) (lf 3449251)) (node (node (lf 1745043) (lf 16644595832) (lf 1745043) (lf 1745043)) (lf 855786745484361882) (lf 8265145767599913156766) (lf 3244351)) (node (lf 6375858207) (lf 55531042054213) (lf 136904835899561) (lf 3506533)) (node (lf 95119098552453) (lf 14832771277) (lf 16712007896) (lf 16644104312))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766697) (lf 9150593986187843240088) (lf 3490065)) (node (node (lf 84023517438318590189256710) (lf 14362001487) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356211759) (lf 9445746397716005126304) (lf 3342663)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 1024107) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 53331750395977) (lf 16846119099) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 15302099044) (lf 1204359) (lf 1204359)) (lf 1044928033423917192) (lf 14295916691) (lf 1153061709118423230)) (node (node (lf 1695903) (lf 17047175226) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 68725987057749) (lf 3359011)) (node (node (lf 1269787) (lf 17047388244) (lf 1269787) (lf 1269787)) (lf 140200551833775) (lf 6778560549) (lf 3473749)) (node (lf 2617548835) (lf 128107668906121) (lf 1076488969238724782) (lf 11274616839))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 102816082649251) (lf 52232641372183) (lf 1157563659344150720)) (node (node (lf 7674638256168252833928) (lf 1597519) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465886920854) (lf 1826911) (lf 3408183)) (node (node (lf 14832378013) (lf 136354877866086) (lf 14832378013) (lf 14832378013)) (lf 140750441808032) (lf 1071984270166999238) (lf 3318163)) (node (lf 24741763391523) (lf 1925327) (lf 1728691) (lf 1105999))) (node (node (node (lf 40134926016521) (lf 126455380754476) (lf 40134926016521) (lf 40134926016521)) (lf 11879702699) (lf 136903762043081) (lf 3383707)) (node (node (lf 1286277) (lf 2080963) (lf 1286277) (lf 1286277)) (lf 1126002723126591642) (lf 53332690051105) (lf 3375425)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 1117020816129196200) (lf 3285391)) (node (lf 11611185285) (lf 14832738445) (lf 8389615707) (lf 2080903))) (node (node (node (lf 112711552966797) (lf 136351656640566) (lf 112711552966797) (lf 112711552966797)) (lf 797232803100295312) (lf 6376104027) (lf 3211543)) (node (node (lf 100615985504407) (lf 15301640271) (lf 100615985504407) (lf 100615985504407)) (lf 11732417495893935505438) (lf 6913040483) (lf 3457353)) (node (lf 10625756967207516225552) (lf 7896134315035445444742) (lf 1024101) (lf 3449251)) (node (lf 127005875314855) (lf 5436416017) (lf 8389615677) (lf 136349643374616)))) (node (node (node (node (lf 1597603) (lf 2080924) (lf 1597603) (lf 1597603)) (lf 25841543503907) (lf 8043744303020015894674) (lf 141304359002337)) (node (node (lf 2214731785) (lf 12885549120) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 139103322218715) (lf 3309861)) (node (node (lf 102815008792731) (lf 136353804124246) (lf 102815008792731) (lf 102815008792731)) (lf 9371806279240076607646) (lf 1044961022799544484) (lf 3408215)) (node (lf 3422904355) (lf 8560262142083443753096) (lf 1007715) (lf 12214255623))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (lf 4094009381) (lf 122610110881943) (lf 3219847)) (node (node (lf 1237139) (lf 14362001475) (lf 1237139) (lf 1237139)) (lf 34638710399019) (lf 12913153249393756454942) (lf 3359035)) (node (node (lf 2214846491) (lf 17047683192) (lf 2214846491) (lf 2214846491)) (lf 680003) (lf 1071983720075411622) (lf 3440993)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 3080313) (lf 14362001415))) (node (node (node (lf 110510650499205) (lf 102266795671606) (lf 110510650499205) (lf 110510650499205)) (lf 11745452199) (lf 136904298930389) (lf 3326217)) (node (node (lf 954848893111255172) (lf 117661166649416) (lf 954848893111255172) (lf 954848893111255172)) (lf 68723839311917) (lf 12986944728738600452128) (lf 3506497)) (node (lf 14966579351) (lf 125907571875973) (lf 876587) (lf 3408241)) (node (lf 1368103) (lf 647239) (lf 17114833147) (lf 100065759117336))) (node (node (node (lf 647185) (lf 12482797626) (lf 647185) (lf 647185)) (lf 1466419) (lf 6376087579) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 16643981391) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691405471) (lf 6913024035) (lf 3195211)) (node (lf 123708011454623) (lf 44535120453701) (lf 1024045) (lf 3187075)) (node (lf 6715398561535624495238) (lf 114912724066449) (lf 17181942010) (lf 11544002604)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 58827831861283) (lf 186922681647172) (lf 141304358772929)) (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (lf 34638307581975) (lf 139103322218701) (lf 3408169)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 175926223028284) (lf 61029808365607) (lf 3539287)) (node (lf 12013838499) (lf 876623) (lf 811059) (lf 12885426183))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 95119165653132) (lf 999917878962077846) (lf 3293443)) (node (node (lf 14161207443) (lf 15301640259) (lf 14161207443) (lf 14161207443)) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3277117)) (node (lf 2080595991) (lf 1728707) (lf 136904835915977) (lf 3539297)) (node (lf 11611185315) (lf 6241755205) (lf 141303956185305) (lf 15301640199))) (node (node (node (lf 7379454317793297612932) (lf 109963377180726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16040452263) (lf 123709622395033) (lf 3244303)) (node (node (lf 30238650343447) (lf 138551887888456) (lf 30238650343447) (lf 30238650343447)) (lf 1564735) (lf 141302345490593) (lf 3227973)) (node (lf 53328528793625) (lf 8412670170696942895236) (lf 16040943787) (lf 3539313)) (node (lf 30239724216359) (lf 1695943) (lf 17114816747) (lf 13087473688))) (node (node (node (lf 9961593105864873607174) (lf 13893058618) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959840803) (lf 14967070875) (lf 3490073)) (node (node (lf 1261025489527685128) (lf 2080847) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117047) (lf 15772459235) (lf 3342667)) (node (lf 123708011454621) (lf 1477220814650114056) (lf 1957999) (lf 3441021)) (node (lf 1384489) (lf 1008921229322190992) (lf 141304358985967) (lf 1278019))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233c40b80c5003206fc38b496b85be0caa38bc57310a908262eb820911c2233c48089f10f9e16941a885130a32151429d81ad132224dc499871712b7080c3a2c9e10d451c5e2d481d703c625c443942098e8a175c104892d12d624dc3118621114e24944ad81cb106a06b438b4743892e081a350c76f0d411c5e3e788cf0e861c5c3f9496b8bae082449685a912d6279441a49b78da61bea1e6c3cd0a3125ae2eb8209125a16f43b886490d461f3c46785a9052a1d0c0d687f30eaf014410347438b522702322c99d09b514863108924892f25ac3504209841206b44ad4209868e125c32287570dd61a7c2eb8743126e08244db88350b86175c3a1893704120d1c310892507d6080c2ca8a4106fa14844994a6187d6136a3a1c3470e85297e3228347092d27ce07982ac936f175c4c4c8cf0f9e16a44f9881684130d1c10489888df31be41d149898bae24dc3a1c74312b716a414a4743835a256c24bc70b0e86295a104c5dd0bae223c2d48497114e1d1431085bf052a24940d68209106a1c5c3f989518192205a38bc167129508261ba89010f9e233c2e585a90b4e25442a08209016e24cc1b882ad087a21cc48d82790e2d252e0288207020e1a8c3ae867c928f26243854761835a0a523a2c5d71202233c2ec85fd128e205a24bc3470bae233c48087cf0b52188c14a81ad0056125c2fe8925090a2954385870f0c8a192437587450a2213bc4998541106a0fac2b9838310aa01444f4894b0fe51c5e1b28403068e13bc4db87610ec6193c32286e90e121c5c1be841b099a10c252ec4630b8d133e267810094b701041034a5982ce040252bc5110b3a107a52ac3470845294e07882aa94a30b7c1544a4f88a61712526c3430845292e22e8a498a8a1702523c051020d29062eb89010bb21694520837d06c614cc297825f0b2129062d28343068e2902522c53d0a29290e11f810f042a0b0a520c513125928fe0f482a8947b06cc10346fb85a20c7a31ec3a30c7a1bea51dc06f048118de13c80db01be001c31a86370cba01fc0ef82eb054128de02885bd146e040a51cc5bd020228de3b9867f8e7a19fa51ac3570a2d28ce15682a901b20b7c080831d146325ac33d4a2f8b2a0df42bf83630a6d287e27e853d143d28b60e6851494570fac1c044978bfa17dc2ec8496945313f41b6853b0a65062e29f818a8deb078c1504659806600d41524425884a0d72031c3e907e20e8c03186f50eee196238ac7850e2911ee05c847b0245289e14282948327064c0dc4a2580fe0bcc364c6610e9e1b22511c14d0156024a510c0cd1011287e0de8514943b15742d84a1b8156095404946338c661bd41d14a1981e2277250bc7790c692856165847f0c25062e1b689dd0b5614ca0c4c1890106062a509c097064528460a9847f0991283e2018432941b13bc292470d8efe1dbc3864307822e0c1c1654305844e0c12505c40509161082504c6191341281e1b68440940b034c3e84a038a02145237bc6f707450c1618282c894030b4444649ff92460b5c42549fd86160c3404949fb8c2e27e625f860e93ef169c21d42f78bba178c49c42f585ea0bda4fac309055527ce14a80c512a127c62ec85db076d135e23b847309ad27be1808303012527b624784da93d713f428949e9837e0a52138c1c504e1191e323876d0b69279e18882aa8beb0f2c2fa49e583960a524f1c5d70be91b963a786e493c316dc4efc6490ee127761b6843c93b71b6419249d98ba217ca4ebc5990be527560f4828d0559274e17f860c85ef0bdc04949d184ca024a4e7c77d0e8527364dd85b8939706ec14a49c9850e0a524e3c4db138b191c39b49c38806107a4e0c295018626424bec5b712da0c8a36cc6d912fa16da341c7790d051aae3be86aa937f099c0e2820a937b107c4ddc9650ed526e60e2884c916b22d400c49b78806168a4dac7b511ca024a4d9c8790f3a00624d8c617113d26be482890f0c36242a4d6c5490396083a4d5c5390b8126a60a98122934f111c2e249a580fe0e8c32e87790ded268e15482ad02aa03e2252c4a50bf126862eb85f6933f14e42e1497992f20c924cec6d70e771cf439d499b881a10f235ac64d0d69266614182aa932f17742d849958e921da24c9c14f017a03da4c8c1c303aa00624c7c1e30a4926360b383229317103421c49898efa19e24c3c64f080219463b085a280ab01fc02a865b0eee19424c2c0e10201260e292859f0549260603382408ccb1b9c321c07f0c8619924bfc1a303f925f632687748e230d0c20f464b8c961c424bdc167064217cc4bcc6d10ef71df43bd445b88b617124bbc6ad0ed125d607081028e931e143a449738d9e1ab63c286ac92e302dc156496f8b760c844b6c76d12d71dbc369463b800e01fc31a87790cb918e6003863b0c7125a6208844092cf193436c49658efa1c2a24bc497093e0eda4b1c4030bf2121420e4961800e0e8c31c87670df1257e20185bb0ed61914385841c92bb0ed4256495b8c8a1dac2dc4641800e190c32049598b6e1dec3be876a92af1ab41514955838a0a524a9c5df0bc20eda0b9c17d02e6024a4a8c1bb039200621d9c3b30031253e0f18525129b167c150494b818600624a4c0e10869251e24d84a7076d25160f285850a49250e07284b305d2250621985a1054524fe1aa842a927b0b4449dc2e1063d) (q (ReplayFast.packedGroup 6 0x223a56ac167148d2b4e00a80170e412b4630a87f2919714fc4654acf841217ea566c6fb131a212a565c6b90da12b26359867f02052b1e45c82a092ff005c00a89b2919f005c00a874091970db40838101008203641ca89dd0686100420f48c793c217e2460c05114551e1600b87849173077c45c4253902a230412987fc915f0bac45748c3802e00543b248c18c461ff245ec04b008a09e435682a1115e22e60ed8a6a8ccb0f5c332836a916b1fdc16887fa9163185440b43178a7213f428a42538bf20cac19785d704a60c5c041826e915f09e4455c1df0541224e2c4852e90bb22ec47587bb0c7520fe2b389a49047190c39848018bce120a3efc4ff0b611e9e14583090f47178c164478d85220b3a090c12107611e1600a87788efb089c11486fd012518de019863680331ef400c476f8f961dba3b3c7890ecd1d963e387648ec71e643b1475d8f421d723bcc7b511691d6e3dc875a8e971f0c3a547418f1a1d0239ec7c10e791cbe3e7872e8e4f1e4439347218f2a1c8238ec7ab0e3910960168424876f1ec41db46f78f5e1bda366c02f0d990cf601f833c86631e941984777807a25fa1b9c3df06e50dbe1ef836e86e30f7c1b846fd8f621bf21b5c3d706d50da61eb836886cf0f5c1b3436b866a0daa1b4c33506d10d9e19a8366876f1e9c1db4017802e0eda006c00d076d005600a83b6803322f400c476f919600623b3c7df00311d9646380188ec7217400c475d912600623adc8b900311d2e46180188e83200400c473d91820062397c8cf00311c9e41180188e4320fc00c471d9156006237ec8b100311bde45780188d9b1e8c00c43b18762006219ec33d00310cc61988018867f0cfc00c43a7874e006219dc33b00310d061a080188d871b3436146998d9a1a62346c6cd0d191a1e36686868ceb1b3433a46578d9a195a1d1c72f074501fe397807e800f1cbc00344fb8ece13ea34ac7670d2919c63b386708dc71d9c37146f18ef21bda31ac7790c691af63bc86bc8cb71ddc32d46db8eee1c9a353c6db0d4d1bb63b786ec8cd31df433446678efa199a32fc77d0cbd1ae63be86b888f31cf423c46638e7a198a04ec73d01391bbe39e871c8d231cf4378468f8eba1d6a336c75d0e9519ae3ae86ee83331e140cc40b58f0a02d22d1c7650b4519a63b185a289f71d0427d44798e4211e21d1c6fd0745066634781988ccf1a440cc40b58cd202d2331c66d0169197e33580b4813b199c04e407f8cc601fa32dc65b00fd18fe32f807e800f18fc0034a6b806629aa031c3d500c528562f38a1480ab00c402a4ac585160aaa212c33b0849062e227818a860b0a2c18249ad80b626b20f3c03503cd13ee19c84fa869f0ccc1a7458787b6161a25dc3d9097512d61ec84b4896f0f6425b40538062014a1b5c03706d50da601b836886cf00dc1b343f387aa0fca25cc3d9097103a601980e881cf00cc0734ac386122a6a50dc3e31435288e1f08a2295830a1c4f4435d86760d7202ec03900b90ff61ee83fc87ff0f741ff40f9807603e207bc03b01ed25fe12b897e83f700f40fd41f9807a07e22c7c3e30b1d07de01e81f683fb00f40fe44c987c2132220bc33f082d0d7e19d835e8b230f8c2c844c787c2131a1b9c33d06e50dbe19e836e86e30cf41b8405f8072017a541c25b1505029e01c80a688f704ac23d4a1187c228424c9c03b13252a564f7861f0982184454a84e6957f29b42f94abd897e139255dc36d0a5d2ae620180e108652ade33986618cc201fa50bc007142e19ba31ac635000d2ad625786128d6f1e1435b4a43948604ca559c50103552ac607982aa8ca31e143284aaf822a0b0a556c22905912aae1a1841a95530fec2714aa781ea0aaa552c5a90c1d2a8e01d803d05611c3638685f2954303c421f4a9f8516179411682c8953b0be43084a97952e01fa54dc5e30c252a6603f816b152f196c3bb8688952b0f94549c57f0b292a461f083dd09d11d3e1b6843e8d930bbc364807e8cc31d3c33042cd87e21652163c2cd0b520b1a1b0c33b06c12a3e4f7809304c60cb24fbc4bf089227dc30749bb880626ec2dc4a8d81da10ea545c40308390bee17e82fb01252a262d3860a93a309ac4e8455d8c22183c1f185a90aba0aa40f7858e92bb0c3c18880928eff1c543b4476d87562572385c76d0ed61dbc3be877f0e162a1e2f9859908352a16201843492b313f4297495392b217ca43cc5e310f2254a541c55f0465102620484b1086118c63bb8631000d1b7e3b386de9503036c08146558ece19524ddc9bb083527161be84310e2a1ba238cc9c50e3129fe21e843f08221322085c2670651029e05380230216017253ec44b08751bfe37f83a294f7041453cca31064929de1f6838094eb16ac29b49c787d616f44e3876c94e7123c20e4a7185c209e418e8a6f92e62902536c599083929ae06f80db0c7529a61a1851894cf12bc220470d8e1a1072532c44b0b89298e2a389f083d307a44d14a4181c20a8a4f8c56f12591a061348263012519ee3b7867a8c9b1934340465d8cba01fa4f0c5d70412277e48780d3102d255e0a981248c9f193c0708956938314fc2e0499180de08fa351c9df0d45192632486a292ef25dc2dd49898ed216ea4b8c1ef055108262eb8209131220d2104c5a904120a5238bc1070202012c31b42098bae0824496802b0f9e) (ReplayFast.packedGroup 6 0x76433344d18ee21a3c3ba86a700a20fac10282dd8496165215dcb4b16420efc31986dd0dfe1b0c2dc87750d4e107c5af841d0ee21a3c32687690d6e0d3c285859509a2143c2b9810104060b74059824504920aea285cb4b16420efc31986dd083e16e43ba86a716be0d3c125850f04050646394866f0b721dd43268acd0ee61cec35387690d6e2d2c27d8403080e12ec2858b61008a2d2c59081910dfd142e32686a7020608140ef80e883231b0c3438b4b164219040ec8203022a064227dc7750c9a2b343b8868f0d4e1da45a58b21083e0efc2858b5f09f6194413f86390c621be436e85830b2a0fac2b2834e89f71dd435384fb03b214360ca82028a171da400280010502194427dc5550ee21a3c3ba86a70c661be436e84fb0b2a0fac285834e89f7161412584fb0a1a080a10fc5b90eea19345668b4b1642197410f85990ba60b0e1df86f0843f16e43ba864d159a1984339872d0cba01fc365865b0d761dac4e786a70ed22c841618b5d043e168413f841f0c6a2d7e0108045040d087e2dc87690eea193459086830ee61cec5a58b5f0b3a100c25d8b610de2087c022810301d204542ab87750d4e1da435b82c505e30a7c102421f8d061dd43268acd16962c8431a821f0ed21adc3b5811503220b1433381db05e12d861f4848d09a52d7e5a58b210ca20efc2aa86f096bb0014000828101b90efe20e83bf083d1c9631e8725092912d65aa865b0cc21c8c39684b50806270c20e83bf09292d6e05980e90cde1a0c08a4b21866e0ccc20f4b158a762c521a2c2e3063d03762dc876b12ca2d2c3b48b050eea193456687730d22197431f8b530c6a1b8c0288a3707d60e0c1c0840701ba0d141b58b210ca12d660b1832296af05740a2810096ab1014237841c85872d2c1a5409d82ca02720c8c27f035e064416e82c2942f100c2038a1701d12d4e32d865d0dba18d4203841d083e0efc1a74b41952e05ba590c4f50de12c1619b83390ca1027602583f101390d2e1a585a104fe0a0420f834d0c690d2e46385650696295a463c1b1036e18d420386510a1a107a1a5c34b0de1028e0518829106620c44638afc8de7206456086f3051228ce06787268de70a540e786f2918f185441a451b83a2146a379c0c50e4d028e05188c7126a21c444687f1121a2d042e28b53114a2ba459088df00a22ce437987130e3e28cc495899f12622c94491844b1232100c1b28b04964b059c5928324946728cc1a389230896270c48c4b2188ba2c825a9cb4112722d4617f832a969f07e400980f896831fc449c861d0c362c864918a33914a2ba40b383250da61a841418a3303ae2c8410148bd88ba22f2574c2d1163e214c40a81cf037e2ba2463c8c716812d3606c810096971014243841c96930d4429d851295db24a4576857310a12d1e0468b45810609ca5a1c5d90bf52d06567890a967f2b7440948c7918e2cfa3c2c00d0f092cfe2fe8615121d0bf6197832b05fa1a0259ec1d701b20ac257dc89915f52cee29b88f4919f00344674acd806600c40814a558cf2259452a48c7959a231a582c431160a0e0259cc6a70c9a2cde141820503ae0ab406c8102966b0aa41568155166702dc07c4b3182ce2032597c863002e003400a8762965b059c5928322959b1854566888e96371c5433b4b0f833607e2566c0a311962c3c58d8b2115992cae15582ad165309740fc4acd850618543108acd05be2664154892501b2075c10186a50cfe2962566c2830c2a188456686d30cf61a8410181d7055a036452c8924964f151422785c6964b1b4c33d8ad49647036452c4acd8c422b34191816715c720340678ae2964306b458fc28305292c760e88294963718544394b198a5e14cc12f8590962f13b41a18510962b0db427e8a29162714bc12f81f703361452588c487091a1bfa587cad115f92c1625783e509cd2c0622788bd8a7e171a051c8bd160224d458280a28db7038420186af0d66259433f86ef083a040c0808ab908de012c09e816f096e1b6c3444a4983c613bc2934253889e2922051c8a512721f2c47e8297065e0cac4f7830304d2028c1298133019e03143b78125050e17842408295034216c2582c935114a187449c497f801a25fa580c8bd16022c12586c209161718642fc4b05960a231a461c00d11852c2603f86610d521a14583c221022a0b12582c8a30c3224da581c04b02ca041a53aca7508812c0645e8af8816b101c06d80b495a700345694aff880e107257ec2090bf12bee00b8015001a1d7257cc5fd1197188c30a88a6917b232c44587ef126a2be442882e10df61b4c33d86cf11ee231446389370c2e24840b382e114b222f40834af991962bb64098ac115bb033c062876491972b744468aed10a61fc417082790df61b3c3568a4112321b4c33d88cb089e112c46f8ad51245232e3f882e104f21bec36786ad0dea24c446589ab15df15cc49548cb9196248c30d893891970b8437d86cf0d5a1b4c33d86d112ca059c577827914821bd4498891911962432573c43f087a18145734af78a7e2bd622785c095e70384578c05102052bbe52388de95db205406780c515821dba33ec66b0cf92bae4c6892295d303143b74ae78b5614ba56ecadd118d2b96062871c95c72b04062801895c32b0456fc0c50ef12b7630a8acf121d2b6e1f489a495b30d8c21f4ad78c2a))) (q (ReplayFast.packedGroup 6 0x1b7e2b788a08d2b16cc2f583190c5e132c03f446d89fa020e29d851480ff1b0c47187b511661ecc16983190ba216f42b78ab713b61da43ba876b0ee2241c404816312ce1a9c3bd868f063e0d142f982e10c7e19742bb85750ace219434a86f1108e0a0c236847100fe074404180c5019e13fc1d9818d045606e40d581d700391b0e16985d10b7a2adc4ed87750ed61dc40b189670c9a25943bd868f068a17cc2ba856709162b1c2c1cacd164226922bcc8430f2620f44d2452591de22fc3df89a481bb028c06e450f8b7225b418f439b882216c206ec0dd105104660cd82a881bb2b3c41940a38736028c3c2888d01ba046224ac4950c72142e0228a3c892b06bc0ed820285770a8445c82a2843f1a4c0dc41198fe2229449c81190b7a1da43568b7f16a228e4438813b04f20a8a08cc90d0fe224e42de87710d1e1dcc348876b12ca1dd432686a70ed2046449188a50fe2087c4958923114a1ab43f888fb11921f2448682bb10a62d4443882790a1612544b588aa8a171f2c47e809500962a544f7810301260cb40708255123212fc30844958c7e197436f8b410af2291c0838045069e15a420f84050de10aee3e588fd11f623243e48191012a09a419682df05fe21c413c8a410dea0a8c15089191262075c0ef88b9145219940228b5f06fe237a10fc6ad0f9623f447d88c90ae6214c0c8809504d20cb416f82ff10e209e415182a1092a22e20c8ca95151d04662de876b12ca2d2c15d8939114a23ec464850f043e24ac0c885510ad2214c0e8811889f313ec08240dd81461e1406e890c869712fc27342dd8a02146206ec7f10b7a223440a83190ed6259447d88c90f9224e406e892b0a4a28ec42940dd81ba16f43ba86a706960b7424ac045036e081a16ecab70b7a1dac4b287750d4e0b740288a370eae0d1c10281b1083e077c50b42dd8b7a1dd43268b6b156e1dc4347876b12ca1a9c4b38769092a159416e8202892b12542028b76869703742de87750c9a2dac55b87710d1e1dac4e789650d4e259c3b4864309f22e141a58405036e01fa27cc5990ba617541df86fe869716f43ba864d16d62adc32e863f01ba1dc4347876b139e259435389670ed22e142c1870481bb16f43ba864d16d62adc3b589cf12ca259c3b482bb02ce2dd43618b4b12fa041c28582b50c86197415c80450ca21bfc1a584f901b9231e067876e831f081c0c782048d87059c36141e783ce08122c1c76b12ca1da40d88b79118d0e6e05187850fe22434446839b10a6160c4528b8316792e1e13c863f0c6e077c1524b3d927216f43b589650af2232447d88a50c3e248c10f8b4b0ad206422c1c7f10a4b16f43ba896711f623243e486fb05c221c414185bd0eea0b444ed816312ce0d1455b865b0ad21dac3b8868f0ae61b7432186fb05be2dd44b286a70ed215e437f840500fe107c0d9834f00a228dc27dcb3d04090e6e05187850fe224341cd88a5111a2e0c5c3892b03a224e445285bd0ed6259447d88c90c3e248c5a5821f057604642a88190823324ac45285bd0ed625943b4874911f6232410f84d111be0aec0c885d30b06046427d8b690b3a0d4428c84fd1262078429241918de2064208cc5bd102a1784121876b12ca1f2c47e88fb0ba613ec20084031232130c24181190d022604049421f8eea1934581821e970f22945c38b839272187c5c18922970f229449c85bd0ed6259430f89231696143a5c2c34b0cb92e0e0af8b7f14712e0617682a296ff036406f8b7b10e115c62b285710de1087e3b58965043d143e2de87750d4e23ec46487c90a1e1594101820703ae012c2b886f10cba077c4388b7d85060bfc154450f8b7a1dac4b288fb11921f240db81b10a1d2dee1418b4585fe0aaa1cdc0a30f0a24342de876b12ca16cc18c862b102a0e6c4958a3b83a2033c062876f050e14045a2824b16d2177c51d4b458bc228ee2d884010e4729a420f42dd85ba1c16202807e8a1f15c42b2850f0dfe197e3208407083d0e6e3c280a30fe2223448685b3063218bc2658ab70b7a1dc4347876b12ca1dd435389670ed223ec46487c90e4610145bb807e849701bc51d89910266093c5a2812480ff17541d0839b0eae080c1038045009601fc2ca83f30e0a1c0432d82e303b20c8c31c80fd0502044432f407f849601fc31f87510b0e147c0ee865116f30a0431c4b778a1e107a391c4950aca1d5c101820700960b762b886f10e0619741f982dc892b15c42b2850f0c66108c391849496d323f400b800d002a1dba570c0cf018a27a43b74785959e2dda139c1cf15c1020e3c288e500de04cc06280cf024a1de4046808304e62da25bbcb77121d1e16472878496ef175c2fd4b7582ce276a5b9c0c516e3033c4d94b6f82be2db60a18a3896d7012c0b1810696d306fc51d801696cf2d5420e8725877e1c9200ec203003a08125b2c0c5019e1d9a582cb0504f2216a5b1c48709a92d86019803102092d7630c8625124926c64d888a6958f0f541ed8594956f0b940ae897c8a1716f43ba864d159a1da43568101020e25f402282e3156e142a323c6470e6d1b2e19f83410b611b0e17183228d770f541ec84d88a171684201840701d20b8456342bb891a086e1e08422832316e426887750c9a2b34353876b16962c840c8859b0b2e166420f83bf16be1bfc31986dd069e0aec320850f0436) (q (ReplayFast.packedGroup 6 0x238c3da88e511661ecc2f8834f120a0b1404a8191121d0b161a78a5704f20c642e8847508e211cc33482bf058a0bac5a0434f94ae12245818474858b041c080804501b62a5445c850c84970114081407f8006037403f889a82df033c56f407f85a62dd403f400381ba000c12540738502101c334407180e223ca001c5750aee15bc2b383190b7a1dac4b287750c9a1a9c3b487490d6e17445668b2100e6134420e84230b421014203834302de18cc00186dd170505be42188ef10f2074428c400388461bc41d186330d161aa436e8a8f02de01e452182c5069e000c11040738b7a1dac4b28b210aea15dc2b7856706321dc434787750c9a1a9c3b486b70d5a17442f8848f09162b1c1d1863d11561aa434b868500ea01cc025818f040e08840dc86c316be107a455cb21159a1bc44558ab70d16107c0b785a1027604de09b82be956f2c84378868b159a22ac55b804502de04e40814ab796422b34378863311561a2c36e816f14860d3a557c27900fa0bac15d4a5784f2037c5c04a43946e04e45234a3b8b3a149a479c04b031e18c6103821f8c62087a125c24b01b922ae0838101148e2e7243cc3db07ae13b427e852311e51c8e06280cf0ded1c5e37c84f30c711c163c587ff13491b0e2d08407155d092e2de876b0ef625942e886c30ade15dc450883b049617cc51d87fc84971b0c2bb883b0ade22840e885bd0ed625943b486b70ba217c43fe80c5019e1d7455b88a6800300043ec888101ba092c38285bd0ed61dec4b28717157d1c162de85f10ace15bc2ba84d10e091c5e2478705910a187c447424b800222042de876b12ca03742b7824b110d1b7e0b38324849721fc2d985eb0c5615dc41c81d10ff603145b982870a021c8c20085b110f21784125469990ea0b5c41c87fb0d2b07444558b728ceb0a5407ac289050e2dc2000c0dd00021f9c01080f50b7908964e78965069a06dc52b40f58ed61dec2e8822501ea17ca331c18d04420af2112c76b12ca0b543ea81ab8fa217c42b787ed03a21c142808b6481eb123c3f5861f0fe500862de87db05a617443b5877b0be61f4424583c30eea259c1a289650d4e1f943f187870fba1e242b385770ade1bfc3788325063e1f543f6869905be0b8417281d10fae19741418095012e2d94103818f040a14040dc81d700420ac40d589c3044a1fa407a8092881709e437a409d8f9a23344d2406182c60c92000c0dd0d2a000444d840b0ba216f43b5877b0aee211c2b7890703a2159c2ba85f30eea193435387690d6e1ab43b988e311661ecc4048b8f10ca09e452180610cea09e404e848908ea2e640af81068c53057c06f810488170b54423889b0ba217ac2b78907171e21942db87690eea1dcc353864d0aea159c2f886750e761ab413c81d111c622cc3d985b309962c0c314800502be11d4205863783b60a9407e818e8817057c581869111c622cc3d981118222040c0708637003a1ecc0f181df121219942368a2b11a9044613c804501fa2a5420581110cc511d613c8b99134a06560ef8204800b1ab413c88e311661ecc26a8107000a2e640ed8475040606543284675920a187c48740058b7a1dd43268107008a16f43ba864d0ed21ab447188b30f6628e438b80d916f62192000c5d10bd616f43b5877b0aea1b7c2b785f30aee159c247848b0b7a1dac4b287690d6e16cc51e8b51173e2ddc2de876b12ca2c8431986dd0dfe1a1c33a87750c9a1a9c3b486b7172e0014000804516be0074081841f138604e42d080e9022a0a7c15f40058d3216f43b5896516421dd43268acd000a19025cbc18d172d00162de876b12ca1dd43538005080e06e420f8757069d2e7e2de87750c9a2b343b589650ed21adc3568a471472041c5bb8b9d808a2c8437f86330cea1b741a7841f138616842038b9901d2050c5cdc13f057d2e66025804505760bb417589a4972f2e1c30f8b95902e2e4e0628b91819e1cba5c3c80d170b0314067801896a320ec31587fd03a20314067875d156f0a1c28087230802168452185b100de177c2f08afa947b28f44504a9584f20aec1768639170d13463b9873b16f21dac4b287750c9a2c0c54a815f09a11b7e2ba86df156e14245a88b850b7a1dac4b28b2116ee0b542b385f10846107420284070b7a1dd43268acd0d4e1bfc319868d0dba2e445c1c04b031e2cf45af8b82972316f43ba86a702de2cf409c8a36858b04ec09b82c4971f0a0c5c6c295171707540e881c317131c8406287f6970b14242de848f02be05942ba856709a31dcc39d8b790ed6259419987750c9a2b342118b4b09a12de61ea83d909a513463ba86a7134a18cc26886dd16792d4628485bd0ee61cec3b589650eea19342ba85670be22d445bc4b838eea1a9c318869303721d5a5bfc2890ec52de6199841d151e101436e863316ef23ac30f88fe96a317c42b385750c9a142435d8a9486670cdc199841a952b2c845a58a94956f16f43b58965156e15bc2ba85670be22b3c2de8a3d117e23bc31986dd0ed625943ba86a702be059429284d108462cf65af834e8cb319643cb4ab78b7a1dac4b287750c9a15bc2ba85670be22adc567c40508392ade45f88ef152b18cc36e8a8f948e041c2118045069d28f648e861f12591b7e16a85bd0ed6259441d87fd0dbe28ee0e880c5019e1d74455c5010f0b17c4382ca4d0a31) (ReplayFast.packedGroup 6 0x301c50e859093e70a3c4f94c078b5a140c15486070b2106f627e81cd037a0cf42994c05850a0b2a467c807119d300e2dc876b12ca29cc2cc878500fd30062ee85e716d10e6e2f0839a95130f7c1f083e3151211024b4c1c313911c5e1d8875b067a00ec4b444f189e21c5a5ffc3010c192ff656b85bd11152fee0bd817101252fe627e8a290d262aea5fbc2ff06560ca40a68a1a97eb026404b84d897e728ec2184bf1932a14a2053c2c50a9618745d1826700e2071414a8329050e029c18081fd0415288e22385c684d709ac132861d13de0cac511860f0c22177c5d1858e97df008c02e49d78ef6259424789d714e5172631385c88c77077c0ed863a81ef055c07b4bed868e19a25f5c0e106ca2fac21a85a10b3a0a944f6852697d71c7c38d86b50cda0a942cf852682ab12fc21c843f0b4e104c07b81550c1d2fa65a584ba97cf0db45734be5880625225f1c16717bd2f862068bb497bf123c26a45c188ba17025eec97b0cb92f6e2d0843497b303841b28a848b83186c2e042f18c9a1a9c178810497af12fc225843e81ff012c07f45538aa625825eac5410b8d2f4e18f832515be0b9c0b489a4962714e427e8b130a652f460b48324979f11845e6c61b0b8927161a389c48e331c642694bc9896612c44d2479d895e1e72552c9670d4e2f220a6c149029a2a925e5c5470b852f261028061064a0c7c124815d14492f1e011802b041d2b5e56b890911192f162a08534978711045e0c40108392efe0eb8528882b10541c14bbd889e2af25ddc44b0b8d1c6638c8430977318742e24aa5954a0aaa5dbc28d03e60ac256bcad717492ed621e843902ae2ece05b80f69763267426c4baf87d613625d6c40308612eae1be85230e921ba2086c2050082043216dc57305b51af632e86bd05b52ea606c843e95b70fc456d4ba78b420aea5d2c9e10bed2e8e2a085c29743182c30684af05be13644ce8322973f0fac2ca4b9d86ea11942e24b998a3a15325cbc57f0c152e0e0bd826b065d2e062ec85f695932b241524947883a251c080494b88ae17123b0c76112952c6e2198b1b02012dee4a28a6a83d30a1c0f449738dea25cc1914b718c2a1832594cb2913312d4630a85c48f3b1e743054497892e081259ec4fd0a651d0e3a1832495c7215c2e8887095bf0ba4566c161064119d61698674957b152c2e34ab78d1e1b524c5c4471315097e12e825f0c192abe30d8a64955b18d4370836694a3095c5284a9582361dbc547c2911559046e149811b0595134652084d1157129460d182328e1f0d1c277836513861c2438787490cd6148c2c9837c949707145134a4383ae2942517c25f0b1d27de0a480f693db19b4358498185060ab24bdc27b04fa18d24bcc0e112ee0a9a484c5770ade20e44438b1d03a216b414482870a3200b44d948f381c219a22c5c58b0c1922e602888ab83c608123dac67b0e6d19d616b88390ff619d40df8b728f3b15fc291427384e62c7a36ec1d1163d1a66299852f0d27097c0fb468788961702334c41f128e040a331cae31095197e15f80b3022b0af415f8557022a1a1c37f46378c36112c55e450d8a8a11742e344d18dde1aca010c811019e0082244c7f9019e1d8a23ac0f308262772238c61b14951056335870e869f0fc40b289ec8697187c1a541ab891e06aa175c40314e50b1630e85c28373123c4bd41ab8ba20b4c0b3819192f217ca09bc4e7071a1392088c415051216c204dc8d906da244203fc48f12a5008640880c50e95000e0e8846c8003000c00080dd00fe008408888810b7a1dac4b281370b32026a09bc8810b7a1dac3bd85f3091e22143fd887f0f3a1dc4347856f110e074409b8191111d04de1348980804303740108599000622042de876b12ca026e2f6841c8043000c44080dd0fb216f43b5877b00fe17cc249848b0eea259c43a806112ca1a9c43e88770f36008441c856d0afa276c18f850b0c661bfc0ae86dd134a0924102820300a206bc59e865e8043000c06e88810fb216f43b5877b00fe17cc3fd849309161dd44b3887500c21a9c43e88770f3608d42b386330d2615bc4ed831f02ba26945b98249031a0074010407f8006037403f809b022315dc41c409b91020c642de876b0aea08d44b2887d10ee0b6435f85f10ace2b3c31e407f8006037444085bd0ed625942b78699110d01c6195832f04d227ba010c1b90405000e06e8001000600843f3807f0fca1f8c3ee87890ba215d42b385770faa0bf43eb82790b6e1da43b587710d5a1adc3bd868f115e17cc3e8848f09161fac1d18b6500e21aa4331407f8fce0b543ea85b70ed625940d540718fca1e2416f832d0fe609a40c8402180421f9a002c2e5026e0c82001c00101ba000c03f88e50f6a15dc42382fd10ca15bc48381d10aea159c2de87710d1e1dcc34887750c9a1a9c3b486ad1166174416280050222012c0818107040a036c04d81d703c601c44848b5f09fa11b451788d48223241452b831911c622cc3d9811116822abc0ef801c822309e447188b3020e0404022805101b2038415d88d51206243c16f89f6800b16f43b486ad14ae1dcc3ba864d0d4e238c45987b3160611d40028b0314ae09e434888e311661ecc31b8110800b16f43b487750d4e19343b9873b000a243a162c577108e15d42b385bd0ee21a3c3ba864d0d4e1da435b86ad0ed6)))) (q (q (ReplayFast.packedGroup 6 0x1c44c8c651201001e47e808f000d021e2428a8a800f021c43183e107c631bc0034091890a257a003c8fd0122001c47c83ad075e0e944be815b119e128c06480d30145024600388f90b7a1dd44b3808f064631dc476408f85be24041f083e30bae184a043c901000e23e44bb827511fa0a5c00388f9010e23b409785d706321eb41ef83d30122023c1f083e30dea0a8c1508a7511ea075c0ef88e901ca25f42de85370c2605a43ba84fd062619844b388f105661afc16d831e825f001c47c88ad07be0f4c1f1859f04fa16dc3ba876b12ce1a9c4e7812f035a080c10381d703c60a6447a83231426058429b863b09fa007c28888f0825f09dc14a40878bae0eb41d783a50c2e31b2003c007010e23f42bb8844810f021c0974007825e001c47e80878c2a2402003c235029e22642d981ff115a1eb404884f310c631cc284895911ea07ec0f18087120209d418f86cf0da61ab435086f50406007413d827d0326001c34b408783a21ec41d6808f010e0ebc1d282d3119e222c0628285019e1bf43be8ab289e70eb41d783a518e22c7a1eec0c5119d053e097861d120104be1d683af074a233c2e280c90b8604bc2a2890111e226842b788fc825f04bc476814f01a611920bcc1ad0e85053e0a7889907c20f8c2e2844f08a6234c3f28b2d05be1844480412f87ba0f8453288e910fe05e43f284f311a6117409784e089e713cc0ad876090ff299447483dd07c22a44273845d08ae118446988e50fca13cc2428295035a1d5c62d8a8a89e707fc1ef809107c616b4141828710c607dc5f58b3a829f31a43f28c7d11a601442798863011e240454e814f10fe31d413c8ac911d22ecc5444ac981c22b2263ec901029e0b142eb854511fa31ce2b788f089e731cc2e285c303fe0eb41d783a501f6233c14183df07c6031458f80cf0dfa066c4b481a1134614dc227854c833313cc0cc4c7b834607da63cc15b01b92ade55b859492b314e44ac4c7198e2233a13ac3e1074a0f8c13a496d8b7225b44c64c7782ce31ca638c1bf039e31c20e3c1e3054d009e0e38027048131d62d283df07c6075c0f18b3a94eb0f7c1f083e30dea0a8415188f503ae036453a4c738fca31a61d683af074a31a2638c0c50df931be561890092b30f7c1f1895884eb0b7c17082750c2531b62fc84a3119d2a761f083e3153931ae13e80db054931a606488ce98cf129c24d801698cb18640a746218c42128c2fc4c6388ba112c1b74c61828604024f4c29113d1317e1538c5d81fa081262dc64b0d4931660f982a88b2324641b18be484ab09542c84a5b94b602ba62bc9290ade24d2231c45308c60dba62ac6151341314e428861b10a931361ed865d003a18d253bc04f14ed1a8e2de86a30ead1e8e17c87a28eff1dfc2da4c11818a30440678c4d106e12244b4857310d52bf62518afc9823304414a478d84621e32628c0c50911313e247842296ff0a1c5bf40ff82ca03fa3c6c5e50f19313606281bf0ec5312e2f3811d823a0b2a624c49b0bf12a362098a8c988f02640834c458cc219cc07445e98d960ecc1d885e8952f2a5c0b64c4383361dba620c0c51396231a61fcbed12552d9e16f82e10c1e178c4454b2184be0ac2400c11d100105f62d58512810b02140be4a1796422d9a361c4050d850cde19b8a1684eb178c2ef85e112fd09b6136808504e92d4e5908b52896b0f6425a417d807e05f25b3c3d916cd1b0e2cc86c297bb00c45ee4adb87aa2b6a5e4c3d9179118ee01a863a974f0cdc5d34c3d8c3a01c250bc033142d027647f809c8e0b201438240a383fe028a50cc451143106f629e81bc83d300440f4414d862205325fcc53b17f102d613e80b4969313f45a44ae985a62ba2332c0370cc905be069816e96cb03245b249b196ba26c2449c50311252b4e4228ad292ff21fc4bf48c391f2230a600c5e518010dce01f837286e300fc1b8488b95ae222a00ac31f064a0b8c0b4863e801b240400680149877068c0fc4bdd809601145ee4c39948230de35a85a28cfb19f40824c35946204025f5c1e317d500564808017002a1cba4a3c40301c2251a3b6c6d30645132606289cb172105f62c7837107f613a4270817d0ed905660ac847d09912fee1478764967b07bc59e438788820e1c21d4bef8a92144a59ec53d16792f66276859d0e22145a4d1cc2313450dbe01f836e815302a402e820e882b105420d4bc7894e17f2132c329065609945fd40238016008c5e3802d0426145c12884fd03f907a600981e8844302a45f7407980f208821f6c3ed07051bbe277834717b21bbc2884bef97de083a619c02d06b930c640780cf182930be06a8740985b272c06280cf0df930ae197832906022fea3a3c4170b61055e0ab8b328ddf1bbc3a344838932120a614c0c701aa1d9a613c60d0c1605642634c258376072419f4a8792ca1dec5434c23807600f41564a3f83da0c3c1544025841a00941084a3b851a28fa07cca3b086902f605e80f89843272c6074c1f944e19d260bc54b182d3076069874098370314067875b13970a1c4e54c19819e1d7260bc45d0b9109ce1398808982b1cf4062880e982717746024c11850e1222607cb650fa13036429861510a9302e3ae80c50ff930260628808829f0f8c1f0860a81f3053c07c4c07851a0cf2054c20d0152083a50ec28f0552098430382ad017e) (q (ReplayFast.packedGroup 6 0x2d542c14cb982c6276a392c0c914961fda2ccc5990e4932de27e87849113329c444495f8062257a4e9c9d30fe12a7654e87f68443151c0e58220938311744e0495592aa2122012c02517452af622e8abc992f057464b4cb5943a1fb22feca411015176e2fe85f70bb2176c46745fd893e17f2659ccb3063d26ae54b844b135523ce20188f2994f329c4274cb3966e1b4a658c0c513d232be067875a995b25342934481890216c20f3c18f03cd231e463881498eb31d44294b378cf61a8459b4c7f98fe2132600c05104090476600811d16d132ae0b1806100961b4c33d86a109f132a624584050e19249e49389690041329e4f48020994b0a1458e46fd94761bf2480c9010fdd318e2ee899702a2120624082ce97ab22f438e4bc5839e06fc3b24a1d8192203a4d1c3350672148a12ac403029d00960f7854117aa112c6318bc504aa287401289a29947122c2f94ca1932e289c05d802b067d327e5f885b4993b032c3b741c98fea07243a049958396265264dcc9b038a06ec0e48720993720640e781bf0e4d32661a3891c98d331a44164c9782c6197264ac12b0f19280e0e18a02992731944254131963e2664154802b016e066c00c40078262001c115823e992319ec52c4c8f8b721dd43268a58991b20dc645c7f9018a27a42444c8985ae0b4c6384c87835a289a642cc41102917a614a80c5005606fc2f44c438056310a622c0331889320616b8675052a28cc0158c80990702e46024c819496272c5c44c15909a27a460a4c7f93d230c2636c7d105ae31b433a4c7d882603cc21d4c7398e6214263bc81518eb27a4463c0c5118d31ce637881298e3204c428888b18df27a456e4c6d8faa27a45b24b8593962e1261acc35064531a64e58b868e4b1c945364c6782c612d2632c9e9170d316e06289a2842302e458f821100560674365476d82ce2c0c33d876c987b1ffc06280cf066128ce3fa881913d20314519464587e219141914c3b819e1b32616caff01d130ae4bd82ba980f0a141644bfb850625525fbc4ff051d26764ce832085b7126c16d4b29816e2ca44f947078cae1c1a57dc4a709362bea5f9c045020d1236203865087d312341f484da91cb129c24d88e4977f129c2fd46418c821cc25d9c0c301961cba5d8c6e106d12ea627f8518973714f428b4b7181861dba5adc0c90fed2cee4018bbd10152b260658ab781921d02559c0c30e812ac61b28bf282a30b240a882ce9557214c1698838954f09f431d415182a2048a54ec1bf0e812a5e1b78b12941b078c294898306c62ea2288c1e3141906de0db85109423070c0ea876493bb007402941598e9e277450885af02b12a4606180cb15821d02349c5330a5e066c3494997850a265a288c34d0a212a264268347108126560ea81c30e4d0e261c483708cd719ac3b84315932a16d2108c03b007a0224045868104220c5253fc4ff0ac529d62408416945b05a44ed415982b20b2a510c749177d28660dd81c90ef1283e4e5895893fb1dfc50749f581921ff24f7c0c91011279e0648a2093a7032440a49d18192202a4d0c2a904ae30ea4afc097152d016601c805883470ac40d182c892bb030c065875c92b3030c065874084e3135413884870de124fe0198037150a1eda480c0c9102523f62ee85f684ab14cc29a850304a9197e5cd865e91db272c476829490ff141443f476180261d8247cc0c701aa1b2a02bc45100ad23d6016851691cb04bc00b88e488eb177c2f0801683e71214555405781e20db450c84750a7628a43a78893082200f40fa81f3098a0cfc0498057025d23c607789e691db00ac3b248e98bc2130c30942998bc6046a0e9c1d30a3106060c08175012507ae2f084c30c1503b629e845106da016c5148be7072a07ac076829891cb0f743b348d385ce0c7a456c12f07ba005c39e46058b56181421c48998bae2dc243fc1f30a65218e04983af154d21162a88bc8904f15bc407480798460ebc15482ab03ea03bc049405980b2024a400c4c70c251f962a0854b06e11bf637e8ab10ec91a5e30c85d70d2d04fe09f8b5a851f126c25388c2804b16b40f78533004a0a3a3efc5df0fbd1ec6184828b05610a3e1478c0686b70f74097801700310d661ad8359076e0f7400b833a8f5b1864252477d851627d23b0c1f313451d0e2f1828b0b611bf61468bfa8d7f00ec01f843c810b0214049469797ee274a340c03b007a0aba290c9250946205a279c6270c3a2492237c46f0a4224e2237c6150c36248a1fbc0bd05950f8e0b38bb1064103de07b843887c3136c23784ba875b10341d64007800e319a1efc00713a10f4e0038c2a84cb001c13240a7800e029a135c00704d501c60038070879b001c61e42fd800e0bf21ddc0070d01005e003801685f7001c17d43af800e25721cbc00713f90d4e00389ee85eb001c53f41bd800e0bd2049c007012505ce003817280af015c1a983f7072d02a629e84fd037a28b405443ad888a24fa1d2c49905b71044400402980520f341ae429986ae0cea13ac5dd0bf509c626a83bb09b1084614582ac840f2adc19141fb842209c41074193811e136a0b0c0990b29001e4038c2d000e209a0a7c365086104be06788ce800f001c639812f074a0eb41d788cf019e25a437e412f875a0ebc1d283dc81cb18ec152408f890a17ea003c8fd000e175c480400791fa) (ReplayFast.packedGroup 6 0x73c0328240808f322c0e78aaa801b0a1416f8a79001a0b2c05c8046815f12bc093404785ae1fdc16f8a8f0e82073c60f400d85be011c6768a7905be0034265831b063202bc2d985b90ee61cec5ef84af042108b60678a8b0eb508462f581278c5e183a057c28505be29e4165829705d20b9c1648047044e08b4547811b1896003416b831b150e2a445ea80fb052e264c2478285187a033c63786cd0d960edc1dc80af024e251c3ad4127819e329460a81270e3a295456a41278316163a057c613095e2f8c39f87350c9a25945b58b4b107d011e14282df14f20b2416b8047106e02bc0ce8b1e815f046c6784047850a0b7c53c82cb022e046c08782c9001a0b5c18d82e705d2011c6788793002206340d48093012a197441e8793050a2f542d8840114e61c2438980b50c9a2fcc31a4047850a046c16482d7045e33c2006ca7905ae0b7c02385e3001a1f3c4928855102e05cc1138127058d011e53c82d705be33ac14282df14f20b2416582d706360c6407d8047015e1fdc3fc880d045a089c10885e7017a1df22f3c5b90eea1a9c3268285097e2b0c2c789710fea13e4028856f1006000c40740af82360a1416b80fb18a60a1416580af085a02f467940af850a02bc164404794f2011c16f828505ae1fdc40682c9045a089c2f3880b01c20c6c58d45e799ba12fc30988130b1e16e43b589650ade203c0e88cb6808f0a1416f82cb024e0b7c53c82e905ce0c6c02385e7151e2e1c16f8a7906360b9c174804701c20b5c58dca3901c2100c639861b16ce12bc58d45e781c210b416b84191472179a023c2850596045c08d8c4b01f60a5c4c9810f05920b5c2f58ca30b721da43ba876b016a19344b28047151e2e1c65784bf019e0cf4220840109c717c420e404796c227fc41e8849097e184c12d855f15062b4c008818d0942024c04a83f90c7e138c31c8449020e011c4204a7985be29e40ad81670aee0034675828505be29e40ad81670aee00341658b9102c6057415980fb171230ec5128243049a33bc21680bd19ea1df43fc44fb81fa13ea50acac3142a26a267ac285001a046c6298cf3823620dc0d18cf1819e1c82677c15b02ce003461d82850592058c1598cef16621ffc3fb87f9101616e411684bf0eea1dac3b88ac30ef61a3c2c7811f0ace15d44b886f10fea1c0c5528051077933be142800d059202bc0068ced850a046c629ca8f14a312245518ce4815f0a144258849106e12fc3098a510551017e27180af0892017a61dc7930f162a3c08d8c3a97132e4453c82e70b721dac3bd811f12ca1dd4326816302ba2e223dbc8b70f6e26925c8c2df14f2056c0b38577001a33ac20c82df14f215dc0ad8167001a328c21685e7151e2e1c53c815b02ce15dc00682df050a1064651842d0bce31cc16580c10b62186c30682850592089c116858f0ade13f463f45e7850a1fdc4258c5319cd084614282c905960a5c670821118e63374037c0bd133100362f185e50bce249442a8817001a27a4250806f026602e45c84ca3994633ae42a8817151e046c5c84ca399462a3c6398ceb1016046c6574ceb951e33745c34ce9963e00ac0cd872e99cf178c625811b0c1a0b2420b8a83035216c2672c0cf0d95338e264881694a3157c5284a798aee29e2108c21110e533860988868970b2e144164ca39096212462989f897ab2a1c5194a79850a0b7c53c824305ce0c9436886d30cf6276c5438a3318e6275c5238ca313322c7c1548131016e00ac0cd8bd503f1328e670883694f3328c0a18a7899c3322c0e88cdf8ade31fa53cca790201322e58f8c8a99bb186c4fc44798b9e122c23c4ca3950e28cc03083250da21b4c4b2877b0cf6047c5c4c5670aea160a543ca4b1463272c2e6cb89019e1fda030cb6b14620182199c77b023e25942f98a87066617341e0863c823f173c651406d98ee214a032c00900ca01b4049811f119d2aae05c80d694032aac16b8a0099b7056c5234c6d98da1fc266cc0c3139603240e4c7fb0392289a66bc00f00121d9a529c28314a5335641881e9167d334e5cd881298b70a0c62d4b2980262ca2587c36d176922f603089a484bb2c7c14188bd166a2c3c046c283166a023412e8cd196662662667c3eb07c5109e21385f8999b202c3fc8beb102113ee32686a709f6040a665c90b01a6204a664c52709ee18e25edc0e117b50c5e3ab81ad062d331e06987f697b71ab438a8bda998b014459b4bdb97b6290254ec2851901035606980c701aa2a72617c0c7185d330e06987f49983071465fc295050e05ba65ec9e902dd30de2778c370de932ee1e181149487290c1014c7b8a021d023a7c4490e9d1a06155829513961a040798c6380561b2a62cc5dd050a0b246098c59052a272c340802b01720eca62ccbfb14a20aba5cdc83114eb272c56e48ed9026031447640c1818229d23d6c12f002e1b2a322cb2d10bd11e620284788843108445a416982d21912278c5d70f590846141821084e31aec138428d850a318a0d1c28d0345073619c84f080470734011400183fe0002098c28302611d86146876096ff13f45cd430785160c1a562c28d18b12a4612b8c7a8f1f0a0c5bf442181922a42077ca69084100d606480ee806300c401a82050f1d0ef62ca83bd07e503be14585dd18260b240618681144e032c0ce83b1024603bc5624b5596ae))) (q (ReplayFast.packedGroup 6 0x25945a689fb07a2248414182b103ae15741da84c311d210445038a2e8abb20c41f488f7040a012c5df88c30aa22d2c2c1454d949a2ea226fc28311d91376104843790de0fde30a85f687a3185421b408380d20b840068919010621c2183c8150942248a041c283001a0b7c4cc82a901e6020a16dc99901b2062e36f8c910da5020e6218b1e80df130c16d4069801a0cd416f8069111a220c44589fb16ea2212034c00d05be03ec0418069123201bc609406980d2003419a82df0316304c1e88b31060e11ec13a43d1801a0cd40c585f70c2a0f444ed800d066a204c36f86d30cf60b7c14282991546040406c81a319c90f464ed89208317003416f82850592266458f80f3005606743b7408380d20034041891912222dd462a8916810701a4006833505be020c609818b16620ee609585fa8317020c16f800d066a0a142fb86150592304c51380b9033a00ac4ed8764810701a40068335001a248c0b3887105d20b9c46488fb0f920a1416f80fb05920b2c0878993010632145488833164a018446f86df0c7e062c36786d30dc624c43a480b50cf60d9c0f18bf31991020e4ed893480d3003419a82df077233744fc84bf00d2185c309893500db23ec3e48285052e0b242af825b0b1e25c441985bd0eea31dc0368aa5150615cc028819d0a0a24ac04188de8773246408ec6170bed01a616f800d066a27e430b84bf01f60a1416589930c260b242af825b0b1e1d3c46f857f19ba24d40348833052a06b43514069801a0cd416f8285059616e43b8868f0f96106440a8595022e04741f28093094201a41e888c7019e287c1af43358bae178c44641ed851603ec1fb82aa815f0f64057413182763182077c143028e27f204cc8e70f6d003600680990b5204c404c85cb0b52169400682df0bc2177c07781ed01de1c8c2f480ee83db07b416982e305ca0cd42dc841901f61dac3bd85f3090a0ee4000847582b6276a1dcc7750d4e00c441288210d290cd6169856f154607fc51d82ab147e03642de876b0ef6159c2ba811f0aee0cd407983b9193604bc456833b0a310cd63b4871512aa27f4542893f07b20cd434a43b990c603cc04a83a7019e1c120f6c00d121105562258154832328fc0d540ef801a222c17082df0f02064404c85a905be03bc551800d11160b9417182d309be13744cc861b01b20aa42e185c503ae11742ae8475077215343ff878b100a200c0f68c0088eb177c2f0812f08ea0f7438e86cd0dee0cc402882050aea07b22a6c0fb077215e436e80cf0a9a03143b083a68af3179c59c8a7b0f06058c08f85670aee15e22f3c0510aee21022aec7f50aee1bca26ec00d0132222c17182e503220b4c26e44df801a222c16982e305ca0264557819109bb20c42e586fc83db1a7c350877b0da6047c2b388bc832302642d482df01de003444582d314760aac06c8191170e275c33c8a5883230b7c07780990b520aac51d8191147e03ec59f81ab8c3615742608b3283230b7c0778a3b155e2cfa077c00d11160b8443781910132177c17085e1165e0ee43cb885b10c2172c30d862f10360b8c17282d30bcd026600680ef0132223c17182e50b72223c16988cd11fe1f3434a409981de20fc04c82e305ca0b4c14181ab02c615bc2dc876b0ef6047c2b385750a4a15dc58e857883570b4c4ed40af87ae2eb4473409981de16cc00685eb05be0c6404c8885015e2ff204cc83f05be03bc00685eb0356026403a824d049207b450087fb17fa0fce3b589650c9507b6265887710fa0a0c0f688830b721dac3bd811f0ace15d43788729096e27f4179c0d9055507b643b887d05062ff43ba876b0ee21a9c3bd868f023e159c2ba85950de21c0c1f98681180220720d5c0ef02762db204cc00d10fa1e6c41f828305be2a8c14b80ef01f62894179809502c61b1c33881ab17fa1dd43b587710c9a25943478099110617c40f686130afe311c2ca41ed883212bc26f84dd098227f4000809301b220740f682b08be3183c25784c113fa024c06c8b20813310b425f86130afe165404c85f1185a04120d5c87710fa1e6c0d540af8ee61cec0578be286ef0f942d9841901f6119c441840301c226ec4a4810506860ddc1b18041072221ea41fc0ef0bd21c8e16982e305ca0b84430885b0f2e06aa34ac7750ed6259c3bd811f0ace15d445e45e9801a1e6c43e887710ae0b9c17485b90ed625942f481ab0ff6192e2b78695110d06ae2dc876b0ef606aa2f4c5b90ed61dec43b887d0f3617ac50081ab823e159c2ba8cb9134903be006888b05c203bc439828302631f3c2f588170bd215dc42a40ef801a222c17082e505c60b7c077864b0e4606ac09847818356338221bc9990c1e10dc2e2472385be0b8c17282e10c9606462e882d310d2059c24781908c9703ec66e861b0c1e1304668861b0ba20b4c430885b0f2e18bc325881a8c5f2f2c2b7886a81df204c437888b0ba20b4c07d862f01de335437ec8f70f8a2314325c5750bcf159c0308ca9134903be14188f70f8a23142f585e718ae15d42b38b3f0a0216c42008cab134a122c08f87810c960744077462f8aee21422f3c831019e1bf2006c00d05be23fc2f1839f073a0e6403e807b00ee15dc2bc8805151e1c8a117c77f1759084623f89a8801b29e416b800d0bc6215440b812793d22e4a006ca7905ae0b7c0068cea80cb) (q (ReplayFast.packedGroup 6 0x258a077c069008603d410485b90ed6259404385fa80db018418d80430b721dcc39d83e90d7610b43b48715127e03bc0348403041201b415c82b505c62c1432881930cba1554138406d90ae010c03085b90ee21a3c3b9873b0eea19343b4871500d2137c216820906360b7c0c88ab900da13341bb41999826312c08b829881eb01a403084df05be08241fb80430636248447b87c501ea222c16882e305ca0b84428886f17f620c40cc873f0e6a1934353896509f2012c3218219051e17ea10cc8c511ee15445888a8a833308241f485fb02af121416d83f109b503d616f806904120fdc021842d0832304c060821880db165426c80558afe2ad2021c04300aa0a14141818a80ab010c40582df00c201a4021805500da00340ab864704120a5c18c80fb03120c6c20c868101ea0acc17182e501ba201440685b9090a1dac26d896507e22bfc6228a3881eb010c3fd805500d2010c03686470332018418d82df00d208243408419063203ec0c980f50fee2a7c182806585be304c2fd80b901ae11ec5a3806481eb0b7c10486810fea16e43ba86a70f161aec14b80f5049207c611b820283330b7c0ab880c80ab010c02a80b585c21fe202ac0430ff6010c3fc806100d20b7c0068157008601b4609831b041216f43ba864d0ee61cec02a87710d1e2b1c5b082e705d220340c986bc80ab16f43b8868f158e0c6c3ba864d16c21dcc39d876b12ca1a9c3b4810f04121fe43ff880d05ce0ba405a81930c7e12545b086430e62106407d80b900aa006c06b406d841217dc30a881280870b7c030806902ae0c6c02182b705a20ad417182e505c201b4143828905061222036c20905be0bcc551847d0332244406785bd0ee61cec0c985bd0ee61cec1f4876b12ca239c20c80c514722d2c36580d90f6e0ac45db855100da07c42c7861283330bcc10485bd0ed21dd43b587730ee2193435389650e761a3c0cc81930b7a1dc43478ac70eea19345b086430e621dcc39d876b12ca082404783d083332b1c5b082090d022a8c416884b17e613e45df804b00a2196c32187010ea60ef42bf88e901ca15442c385fb090a157457f891d10ba06c40ee819888fb17dc30a83b990a22b740df8335800e17ea179c837018a2b04244404385be0184034815704120c6c021829705060644441888b110a21f43cd8681103a16f43ba87730d4e1cec0c982f3144a092410181ad046e17ec41c800716e50bce5b7888a853312d440040f596de2892021c2df00c201a40ab831b0322220c42b888505ce0ba407a804280ab041c5a5805509762eba0c9c3f10325010e42b888b0b721dcc39d83e90ee21a3c3b589650eea19343cd887d10ee08245b98a39020e2d2c0c680db0086160c14c856507361404443404387e2010c2a98594853321f42c1855108f9064603482df04120ee460941578412185c4fd8afd1015046657088148107208c25d406980c20034034833515d20b844384069801a205416f806905062c7c08c88c680d30b7c43882e1111a0a64041885315de033c4b4876e80c301a40308157032206ac59889da8357082408e419183220b7c0ab8209085a137c2dc80ef0ed21dd43b587150c9a24fc65c82f313fa12bc30984b514b206ac44242f385060b7c1794271979209c20c8c157034e185c2dc877512ce130c65c842d0b721da438a893f0eea19343b580ef001a0b9c0708ab914b20642296c9850ff1130e36f8868896b0a141648c4b0abe11f65df80e4882f03844fe425f8abe096c2c7418b8ff20b843fd4157841210b416f80fb04be055c0d386171242059c36f86d30cf6062c08042db8f8a2314242828f108a13520c5c2df0316097e10482df034e185443782e111160a14164825f04622cfa12fc813051e09d210cc2850592265c0d48adc834f08242fb40e5876e130a036c013034e16c423e841680c301a416f806101ca16e43b580ef031627f45ba8cb9095e00343e482df03560cd4036861283570034171819192ca12d2036c06d1119062e14182f2820b069c009874681cb003443880e105d20b9c3e480e5099616e43ba876b13fa19344b28c6702010396006887101c2323c4914061801a01a4216893500c203942f185e10bbe2da408282df05b5041600682df085a0a0c15481d71332036420c80fb124611bc2e2845d11be2054250818b1066014410286a50cfe31e4082418b93320a0c0c840e5801a24d416f899901b203ec0c5828305522664491846f0c1e18342e1825f098214b40d58b4e80c3003443882e101c20cd410c846f102a059c00682e1111a0a1417482e7119223ec16f8c4110660b2c08786df14f60184367804517ba1ab405a80e484330034170888d050a0cd421682df083220546738083819e2a52034c06905c20b7c041821910ce202c07d820902ae245c26f8b751221137e30b8afc82af18544cc81570c1d0866041821900d10f465f484d484330b7c10489fb05c20b9417182b3001a106407d83d109be0a0c55189db02b6059c59888bb0f7616e44758c970ed21dd43b586810d6e1a9c4b2882d01ba121410c884b0aba247456785708abb0744062800719c9086657f86830a1618d410c86c30839137e10489fb16ea21a226ec5891575130e1ee87ac87a3082426e83d1102608241e889fb12421b7c369867b09be20c459288dd02ce1b5c39d86a10da2) (ReplayFast.packedGroup 6 0x1ac00680850086026c05a880d166204fa05ac09b001a186c2e2845d016a200a04dc5b3001a026c07a888b0ba206e42bb866281eb0a0c61185e306120b2408d8b1f033a339204dc00d155e186c2e2845d0136267c18f86d3166e15bc02888da8137171422e81ff01f6026c07986d30bce2cda079c00d063d02d60288cb281372c7c62d81bf011b02340fc4043808601ac006809b01e6003405a80ef15ae15dc649409b808602140ff806b001a186c04d831f0d9e1b4438a877b01ea15bc0f6886a81eb15d408f886110b6159c31e872d0996100c436856f10d611c442f836504aa10d40a284b68137186c265800d01de2b5c04d89c10a3a00340c488a911a21ea418f80f50d9e011402586ad17b630ac5d8418980a203d6070800d063e1b4c33d81028137038404d80f5038d026e2bb8ca68087021403580fb008620143fc880b031207fc30d815501d2209a021c08500d6064c021800d013603ce43480f3063d026e00681a9117623ac103831f0a3a1b3c36886d30d5a1dec35086ed0ace15d408f86f90dc60dac10a88d90136113c57b853f15ce036415381d70a66181429a421580a20c5c64c837e840f22ec47587bb123e0c7c0f186cf0da21b4c356877b0d421bd42b38575023e007413e827b12c1010e4738867008624420d4c00d00860f541ec83e2832702140ff806b001a186c0c98867063e1b3c35681a904f215bc37a8913122a07b623889aa83532b5c65885771091064e03580850b66106407d80830326222a0d1c6f513da29220c9c1ff01f6186c0aa80e90ba200fc25f844b001a0c7c36786d10daa1ab43bd868f0ace15d408f85f30ade2b1c242886b117e18dc27082790746056c0b983e50dea1d441218587040d062e33e837e81d3186c23889ab06e10216035800d010a1fd4074818b085a064c40681b90b96174456b830903d9064e30d8bcb104d062e006880b16762abc4068b31091e267453040e9810a01ac3fa85b3001a1fe407480b50aee1fdc525888b01df174407740e9810a1fe4402880b01d20626021880c810b01ac07d8189010a10b458f80c518b62654067819b0ade1cf2042c00d010a2abc0a08c68831301ac0c5818881df100c07082790546134461c86af07b20ce4077418b83162e1405a881b139631420c5c5b3001a186c0c9888b0ba2062c40d82790c9e068a0c5c4031746170c4e580cf0a8e062c062874b0ec61cf413b84ef1871064e30d8285031615dc519418b9746170c4e580cf0a8e152c06282950e961d8c39e871d035a1bba0c4c085001a03a45c2814182ce04fe19080f393ae1b42074caaf00d5021660d882a8107178c66e861b0d0e112c25f8155061a0c2c305803f0a560212035c0f300d201ac409800d063e1b444b2857718ae21440e88add138601e62808a6880d701ac40980831116315c56e800d063e1b443bd857710a207442808519068615d446288f7023e1b4c33d89650d9e1adc14b85d1001a01e420f81010b42101c0ae811480f317440068141050209fc18f86d10ef6047c2ba8567074618f409f85770d5219cc160807901d105062e8800d057e32a409f406b80d603ca087c5d30baa1662077c6b912ca0afc15e84770282156425b82c30e5101ae006850f00d6003443780ef04f2290407ac6ad032503be2bb8c70816b00340b381b90642166c537406b81e601a400680b50ba206e4077881310de245c4908279097e15dc428818903461adc15f82bd021e085403586030c0e062c4618a7f18ad01ae05a886f04f200342e881b903461adc15f810f102624842bb88510312245c25f80f50c26062c03588c2834700340c9c6cf063d01ae2bb885110261f1c2af855b18ae0744062823f0a3201ac4b4833a8313174462b81d11322085418f8acb057903be07780f380d224d2077c0b5001a17440dc80ef10d2248445d88eb01e503be07780f5801a143c2d4857710a22c7462b40ef816a003407a818901dd062e20884828313003428782b30632245c25f860b04c20c4c09a87c5118a23dc13c800d0312058c13c85d1063e1b3c36886ad0d6e1dec15e811f0be6155c24989a50cbe091415341898ba2003419086cf0da21b4c35b877b0cf6047c2f983c30cbe040207ac5d1001a27e447388b7122e219c079c5b904f21da43b586ad0d6e1dec151811f0be60f0c32f40b5816a0034287888a816b003405a850f1269010e006804281df143c43740b5801a143c041c57718e501a6006850e8087059c24781b90642166c2e786cf0da21b5c35683330e760a8c3968be301be12ea006c069085a003402188171272082416f8083127208243e782df083221cc170888f0236304c14280c10592265c0d480cf0681020e14b8283163e0aa4062819b14a101a6021891b05be01a41418999055203cc674406d8a4217ea034c043001a24e416f887305c2223c60982750256205a032cafd102d01862fa89ea809b2ebc02680828087010c14282830316010c141828500d2082426f806100da222c170843680c322141708868808701a4021820900c2003420c831901f60fdc07780f5099606244098065056602d445a8bfb01220372032c2df0636204c2dc87750c9a10b41048419063203ec3fd8c13059202f4060852d0f6231643a181a304ae1584032823281eb204c2dc876b12ca03d20c8c6170bb503d6104880d0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x259436786ad177e039413a848502d2135425780850f4e157c5614085906223dc4378ba70839020e021804700d308241fb404794ea204a021c025083203ec0218ae9163e222c3be802b016e03d406b4043808624d40068871008e222c13c8815190a20cc03489190806038452084d10d621acc35684af0cda19fc3678af111be2bac30d8471138224ac4988c370a22172c5cb4069906621c4006809b1246059c596832312e6237c3698931089e19ec57b853f16462f9a023c871119223ec00680fb0bc60a14023892302ce32144198b2d131a237c36786d30d5a1c543a4867b0d422fcc03280ff126204fc48c406583c625cc0e3894d040a09ec0258b7a808f021440a4043804a106407d82d705a6222c2f1828500860a5c07a83090fee011c165404380860094169888b050a049c16b8a33191a01a40068c6502ce123c0b4898d0d9e1b4436986d70d5a259433d873b17e61aec0324069804a0b5c00689ff1086059c2478169131a1b3c36886d30d5a259433d8bf300cb2e9c5394043804a0b4c4458c8900860b5c2388cde80870194034861b008501a60068155010601a43228868810706244064069804a0b5c079813680870094142812705a60b5c6468a3300d2202c401804308060384028808280d33234519806913d2033c0628cb10e3a100c0708beb00a2222454b808397da31fa034c849108201a420180e100a2222454b8a890cd1019601282d7001a106407d808302aa04dc632818900ca19120c4c00d165a200a032c9e9019e01920aaca9d004904de012800d13fe2cb4420412783fe3202079c9e9019e3194032c06515c901a6424884117d62062032c48f02ce00343b68a470cee19e433d86ad12ca1cdc53984230d760d245d3402580d20092020c12710a900960208025124a019441a8b2511c224dc3e780fb01e624e410481370282205c0a2c283018a2c7c62d819b18c505061418b27160224b42b9885515820a540e78b290e5d04de02080f312720824012892500ca20d459288e102ce003419086d30cf62fcc35086cf0e921c543568937119a23fc3e680fb10e604dc07f893312362c5429f836d089e24b42b98855102e046e58785ab0d260cd434c40f3808200340128141124901960208ce2804b0104265893700ca01040128835028a246c49b88cd11fe003407d831f0d9e1b44369877b0cf61a8408f85750ace1bc40798873198a097447040f38dc21ab400680e117b6046c0e38368804b01042658937004a019649c846f00c900960208937028a246c26580fb02aa21cc0128abd126623841b289f1008224dc07d82210396151c0eb80f30d9e1b443a4896517b2149a0aac041001a03bc2bb888f149621520a2c041126e112c265800d028a29942e3846f14c620d418f86d3198a238428689f0828b10b42658041126e233447f800d10e605142378155106a0c7c36786d10da61ab43a4877b0cf61a842ba8567023e1bc4370811b11c20d9c0c48b1513e10626439893303c632b208dc8ff0f9a014408d820482ab298c5dd41458082299449b411b83be325c523408f97da24b2043c401088101ae220838706e1018e2248aa880830104006806b00c62cc44b788130c2a021a031c069008201ac104800d011e069c30a892102ce0c8436886d30dae1aac4b2867b0e76018c4948573077103a60ec896080c71854031885103a217ec003c00715b9018e30a892107d22e6c5f987c5118a23dc14185fb090a0a3c26d84d50aa213fc2d8854d035a28440588413122e055c258806312c2085c11c408f808201ac00680870c2a248447b88c50f8a21bc0b383210d9e1b4c35687150e9219ec350808f10622c945f9813711ba03fc4978917162a2bb2047c00d00d6021c02086151242059c19086d70e761b4c33d86d112ca1b3c104886f01d224a404788dd0bf6059c1f487490d5a23dc0068485051e05a426a85510ae631cc44582791482245c08d892f0a06150c26e411b89de25145aa40e9801a0104104861502ce0c8436b873b0396023c46e85490bf62fdc28a408f82ce08240478a60810f069c020406b83560102021c7f501f611c407489ab100605546664041801a03ec0358043102a010414180f515c22234429811b010e248c0b3831d0da619ec083805111be05145808761118d05160068167063a1b4c33d810700a2237c0ff8573125615140a28167001a30d20a2c28301b22664156830f140607e2043c00d0c36171422e88df00a22cdc4db40418086205446488fb0f9201ac0068871010e248c0b3811b165a0c8446f86cf0da21b4c35687150e92273c33d86a117e604dc498853f01fe24642278af506da2b9c06c82a714f6075c1008041145214cc1ca8b17125503fe0708a4112860a9c07f8aa6827f14fc2278af506da2b9c06c8993054e0b2c0eb86070a6904de00681e30dea071c4a7813704fa09ec06f85850096313209bc4970639046e02180b5990a20ca043c871001a186c6208833010a223413c809b1232038453884d11482056c25786af0d66259433f8af111be17040438136813720cc30d887101f61a1c25f815506c603a449581a312622bdc29588df03d6182c02883470b4e177c53e8b6901b212840c5815b0c6d0216620861b083203ec0418919010a11c4495857318e9021643880e1080620cc46f8beb00a224c44d58c3e8087) (q (ReplayFast.packedGroup 6 0x19d43fc82e104f20c8436786ad0bf9019607d844714461f945f040639496007a026c007121a20a402f801f000e07145258c1f111601341398864809b001c1708279009a240c52086ad0d9e15bc190890702ce26bc5e5404d84f20b842e8800711661ecc471842d177a235403189af02ce0fac66783210d9e1b4c36b86b70cf61cec15f82bd020e2d5c26d84d7097612440268729043a1bc2031c007179615bc483405f800e332a021c6010c1228ec14188f880830fac5498ba0803f010400f800d801a001c40486150bae109c5a84041801a20542bb87f6803f204c006c007003e0032012c61b1295007e00380c5197e034c50c400d81a620a2003c00d0b66001c012801f111e0b4c49c82090bee0c643168007003e223c01282d312720824021400d800e009400f888f05a624e410485f7102e1f3c00680fb126e13242378835165a238402f8007004a007c44782d31272205c2648835041217dc2378167001a0c8c369867b17e61a8436787490e2a1ab459688e105a2215446688ff01f621cc07f8065123624cc227853f06da046a00fc007102e001c020800d003e25b4492401f800e007c49c82f70087132c036401f800e007c0124041800e1f3c00680fb126e010410484c90c4220d44928b2d11c2010c02fc1410289010e003892502ce20d400683230da619ec5f986a10d9e1d2438a86ad165a238446688ff01f621cc03280ff1266246c29f836d089e2c3c0ac85ab13261a643c68b188083001c0128939003f0b5c020400780be007c00381911662010a02fc063003e009426f805f02ce2214168866280d30a2c1658681017a3162031c01f0412018c02f811d1661018e00f805f02ce082426f8063093609d2031c5fb0f7a129c074835a803f009400f85a90bc6280408c801f0bc601a200fc025003e018c40a806f85a61fea031c01f102a018c01282d70fee0c246028305000e00942dc8775050a0c2416b87f714961fd4006897d09f628dc401882706122a7c14281d101722854236858e80c7001c01285b90eea259c16b87f7001a018c0378b310645018e3fc85b90eea1a9c4b387690d5a1dac40287ff001a1fd46528b59101e0894031827d0646057431d8c5e80df00943fc805f000e16e43b589650ed21ab4159800d00de0a8c2d084e280df009416b87f7038a132c00385b90ed625943b4874901b60384037816302ba16e43b988050f16325c33086830e5a044c25c84790ace15d4382406f904e1e1427684fd128a2042022c4fd1489007e0428007001a01bc00f8085111a009402282971402001c006841901f6021c419897d02b616f4051876b090a128424c896516d215445458007001a25f40b1815d046a246425f85bd0ed6259457f87750d4e1da43a486b70f9223ec20e842314da10042d0859d080a2d7c04d8a3711be112421c836306da24c429381e103ba2c2204dc0fd031e0cda043c025003e01145fd8a00810b0094169801f000e28041f985bc808b007c003800d00d20114037c96d1245011600f806900de20cc446887104f2001c46488fb083203ec2dc80630eea1dac022864d0d4e2594083815b014612145af842280df009400f8a01038a132c034888d10e209e400388c911f600342dc87690ed61dc435689650d1e295c52082a10546246406c84bf00be058c07e810f010a223413c85b90ed21ab415180d9018a033c2dc87730d221dac4b2806e810b12fc46f80850e9e1124498843b0a3e261a037c76f050e01ba042c4cb0f9223ec46f83bd0e9e1c0449881e50cb501be1ba808505ba24ac1a3837f083e0d8c04340698cea0092031c00d0b721da43ba86ad12ce2d6415d401f803e001c0318285019e27a406285b90d96006419e876f0ed61dcc01d8167091e259439d841d045a2f7c2008a6680c700944ff816700bf001c021c00d12f9007e142801f008627a406780c50dee1dbc3658007004a08d4519800d007600f43d8806f194a16e43e087690eea1dac356864d12ca08945b58ba709c5010e0128043050a03cc0128043050a106406780c50d96017c14a819d034201a4167405f804a010c0678285018a1b2c003831901f612fc058817300be0e5c031829512d206b40d085b1080200942dc87750ed61a9c4b2841f15120b5c46f87571065017e25f80b102e60e9416482cb0462045c094826d01ca024c1fc805e803f007c04d40f38942126407280e9850a033c062812b0f1a1b2a00fc4cb050a001c006823513d22fec0e280cf018a323436683310ede33942dc87690eea1dac356864d12ca03a4658822d01c2105c52089c30916040c5ab801e81d300ec06780c513d20cf411a84bf088210fc2d584010892107c3d58343068e146463f409b804a010c04d40b186160b2412d861281370a1406780c513961b2a042c41906860d7c20f8501010710042d8401f84fa09ec00f8641096d01be64682d710e101a606085b08087003c00480110f960b5c3904007808601a440980831062231447b87c500860824012800d09be24840b383230d9e1b4c36b86ad0e2a19ec350873b17e60fa4037891701fe21bc042888b05a221442fd8485000e0a3c0ab84d5035a2f142a884b1040602c4074408585060c240cc406f80860094104806f11160b441dc406f808601bc14284df1242059c04188310412003419186d30cf62fcc36b873b0da2) (ReplayFast.packedGroup 6 0x14742a74125933e008208bc02f0f8e0044004800f179a1cba05ec02f0f8e051414b803f03fe2fac58987c280770eac1d4802f0f8e022c0088009001e02f43c8803b022e1d74397813f0f1200f42a085470b1e1f0409285d716a2114c094403d8116020401e803903f504fe0088009001e00bc006872e826f00bc16287c6822f0044004800f005e1f1c3e7861d017a1e445e587c10e822f1c092403b822e00ec3e74117817a1e4401787c70022002400787b9022e04dc3ae872f0c36116c0068cd6826f00bc3e384570c4e171208bc02f0f8e0044004800f0ef2045c2308cd7000e1e8408cc627000e1e8401787c7007a00e45e589bf0f8215cc3ca41178022003c0048779005e1f1c08b87a1182e17243d585410a8e008438787c0822f004400780090ef200bc3e380070e5e2f3c3c440bd8022003c004813f02ba00bc3e387cf0c3a0eac1d4808b02321eac05e87c1169211c42a2835104a6163c28985a5184d02f608c87ab005e1f1c3e7808b0112020405e8117136902f608c87ab0f9e00bc3e380bd08ba2ee205ec3ab0f9e051408c87ab026e1ee420180e1005e1f1c30e83a901160044004800f0b8614fc010858f184e02f42e589b304f203a209bc02f0f8e113c5dc41198f9e04643e0856f14121f2a092c56f0f9504660a2802f0f8e1f3c30e81ff07560a5c045803f002200240078b130042163c08c89b304f2049437a82df113218343e585a90aee2c743904125828a078c35886491801046617c85e30c1900ee01787c7007e00ec5eb409189162b3a017c0810116022409b802f007e00ec04887b90232001c3c4844d087e12fc3e741198f42002400780110e8200bc0bf85b90ed6259404887b90112020401f803b0e5e12fc08c843f02821c5c224841d024a1214099815f06950246008800f001202440b1c75d000e2d943a0415f87920ff20aec0110012003c0abc74100222d92048c42d083200bc0a285b30022002400785b90ed21c543a0817f0192335c55c84af012205743e5872f0c3e13942738469071a0dd40ab415d8c4a2bf20abc1450e2a2ae425787ab00220024007872f0c3e1394273838b0022002400785770ade1c8428d87c0828300fc01d8401080611043dc402f8012003c008874101920224040808b005e0044004800f0032335c2dc876b12ca16840a080fd800e107453987a1090a03f43e5402f8022002400780190b721dac0958779005e05743dc87730e76259401f803b02ae1f2c2478bdf095e2f0a0abc0110012003c66b812b0ef2001c3d080110012003c39782090c3217da07ec0110012003c586872e805f00440ab8009001e16cc3a0802f01a611aa017c01119ae00bc07e814501b60024007801902ce1e840af816502ba1ee42dc876b0eea1a9c0ab803d0f4a1ebc222877902c61e440b487c314521f04112863b040905a6455814482c700e401e89bf0f2a05a410781cb02c505a62a481638ae61f02017c1450b721da435681570b660a8c152802f025611aa017c0110012003c00c8cd705be059c3d0815b02ba1ee40ab84450ef200bc3e58011001e00243978619065500be0b287af02be059c3d081450b721dac3bd89650eea193401e80390f4a0044004800f091e2bfc017812705aa1c844df8791049618ea017c15f0f5e0594017824902ce1b220aec01102ae002400785b3085a3074233415782ae05542dc876b12ca05743dc8145052e00fc00880090076003c4cd8bb517821de20aec0110012003c545815c82b31ebc01786c902ca04020abc01102aa335c2dc8009001e00640ac81570f71056624280110012003c00c81630ef2001c24787a10f96056435f4163807e00ec4cd41578eea19343b48715028a0044004800f02ae05760b7874082b3022401f803b0b4e2c2c17a41579572038426741558022003c0048ab6828b1e64004878f1845050660e89b4827f1d740088009001e1d0400880c919ae001c0b74137936a04ae06980110012003c3a041078172041a009c5e30c1a183c0098a8305920b1c14982108027004c1488211059504a630a8c26824f123c4ec411d865e0cac13481bc817b0a1417c80bc82370a143d1411985f2178c30f89f8822f11645dc4113852a16b428a410f889e1712084c59d0839008649385730042213a034c23b049e08ca01ac283006a17741648069134103ae141801301d62caa059c5d105a60b8413c87690eea1dac35686b712ce1dec15182bf000a17cc059847319750086560802081ff229407f857710750396072876a81ff034c44d88a50ade22840e880c51806140460c404d83c60d94558804d081214a4259859f09ee13d44a682a5049a038c07f410788fe255a07fca77134a19741f3863500920e0207ac109016e27da079c5df0b1503a627781e30b461ad415240e592ca1dec55f40bd8bc60b2412f860c8083059c020408d8506023459a40b193ea1f6a051c2310591026e48780070fe5021e170840a810b07540e1833e80db2804452883b05aa21d202fc19b033e0aa2026c3650a4d010e14182a8803f0b7c287400d80be003400f8cc3009900960708918803f017c026801f000e03ec012804303d233046174043888e10344d38a230d7e1f94021898a80c717444454025803e0094031406581c2202a031c00719822052012c05f009a007c0038063111601940128cc11662))) (q (ReplayFast.packedGroup 6 0x15c117c22f11cd015e1cf807700fa0e641ce807b047623dc1a5852507b60f5c07880570b6e1da4510898083a308ec47b834111c60c4c47d839f073a0e6403e807b00ee0cc4292824903a215dc421424984760cfc47b4245847623dc18988fb0682238c323825c848705a40e581a30a2908ee1a088e3062623ec1ed85b30492234411d8347091e2de439c868f173d08ee12488d10682238c18988fb07ae0f5412188250476123c5bc87330e6e1c5437680af0702293c02887e2847709244688243104a0e7c1ce839900fa01ec03b824506660924468839f073a0e6403e807b00ee171411d82710131091612488d1073e0e741cc807d00f601dc1228337013109261a088e3066a093c1248a5d0fc50cd62e1824f8a8a0cd40d042458682093c47142438682238c0fa8bcb048908ee1a088e3062623ec11d87e3048617121a5c3130ade23ea1a3c8f704ca23fa1a0c0d3100908e62778238867f0f5c1ea85b50ed21dcc3a4869110f229a41be433b87ae0f5412d433983861bda19bc2710b890cd647784ef04721d243aa8ac6849f0f641eb83d5049d0c4e19a831311ed0cd662a88fe86670494292431391fe175c2fb88ff0bae09dc2da8773062617ea198c3d707aa0d1c12b837c8643188c092431d855a2a8218bc3d907ae08ba189c73b090a2de2186cce7002500be30e802e8237187408d430583fe336217ec4cb08d50bee26584aa85ef132c25442f589961192179c4cb098d0476274811c85c7139c08e42db89ca0472167c4e102390b1e275811c8307060c08e4187830e04720bbc17702390b1624c811c830b061408e42c388860472160c44d02390afe224811c857b117c08e42bb87f2047215cc3fb02390ade260811c856b12f408e42ad897e0472151c4a102390a6624f811c85270fd408e428f893a0472145c4a302390a06230811c84ef185c08e42738c3e0472138c44b023909ae22b811c82ff05fc08e42658c360472130c4550239097e00b83dd025e1bda12ec48f16f1096e028838104af19ac2dd425388ba0472127c4031389092600388970c3a23fa121c3d907ae0f5422984610485091611f88ee8487239c08e848f08061c6211fc3db07ae0f542778347175508ee1ec83d707aa01441c086e90e2a1d24218859d0471053e3bf814e84730f5c1ed852284671254102804b0c7d08c62808116823b0474118891c8237289c17c811b0bc608ca11bc5b30b9617444458a2705f2046c119c3290c1a067411d8a82823b15bc08e400d83fe003208ec11d113e248c5048924846325a45c3422d937a16ea0a4c5b70eea259c3538a430df5047640680c90fd6001c069890481f31c543a480f881570cac1288149015600ea004c009023902160048084844b0024650422180121a5a076c00901d90606004818083f700241ef416380120f4a0acc00904c9055e0048c24814f00240534155801209aa038c00900e1051600483cc827f0024365413780120bf2090c009024104ae00483ba8233002419d411780120d0207ec009076103de00483b281d7002419f40bd80120e9a049c00905f5022e00483ae811300241cb408180120d4a01ec009143500ee0048092805f16fc0fd401980121e3c36540118e821d9c00380d30ef1003e07b843c8013003c0048011005e00640ff81550ece04fc3ae803b17721cba01dc011001e0024397803d0076177c2f083b6807b00bc01e85bf0022003c00480190a8e1cf42b785f70edd00f60088009001e00f409b872e807b00f400cc12b0116022404089b5003202f4008800f0012058a05ec02f0022002400780398c3a1cba00cc011001e00240ab80090022003c39380390eb600bc00c82530e3a0144092814503c602040458089136a001c3ae80bd04de0814352867f19b60cba05ec009005e094c01d835d03a22c7401fc5ad0a310066008800f001202040458089136a00ec39e8361007e1c74004800f002202f400c834700a20fac2b783830ede1bac52f81ad052a16a42fb403f805e113c08b40398022002400780eb0e3a00bc01c85450b8500e60088009001e03ac38e8081011602244da8727017a00ec01f80390e7a0d8407e83ff072503f6017800f0012004405e8019028a100c07080070342078c27780fd0e121c4c35687490c9a0a94153894504f204c40ac4117817a00ec040803f00720ffc1c840eb885a03ec05e8b9d005d02f601781450116022404080110012003c08b844b08ae1174230875b136a1c743b380e1080603ac39380bd00a22fb439e40eb805e00440078009022e11843b380810116022422b89b5000e04643ae402f805e1f1a01ac51d0069011628e80ea80430114010408d8a3a0232035c51d00d501860308020843b2cf4010421996fe008210bc51d07110856349802084232a5c010400380060082107c7610041081e403802081db03b4010405780ae0082100c87f004107f65628020815302a401041fb963200820fccbf9004107d65d1802083df1a6401041ed969200820f5c46d004107a6449802083c328a401041dd83ea00820ecc36d004106f62c680208373162401041ab8a0a00820d4c1ef0041069e29c8020834714f401041a18a7e00820cfc53b0041066628e8776832714740fe41918a6e00820c5c53100410626297802082e7140c010416989fa00820aec51d06e5050628e83708253) (q (ReplayFast.packedGroup 6 0x20e42f180fb015e0be414280070832003416c807704e60c32015c00d005620dc2db87730e761dd4353864d0ed21adc356883d04921a1412886a9000e1e4c13c85d114ae22bc12b834f00960a1c080818f01b60a7c58340819462206203ec07d0041017e00689cd0926086a015c081163e00ac157819b0b9900ae0408b1f00be00ac05b872081030dcc17f885480db02ac194404196061ed41a7400d801a214418e80fb198e211c057861d10a90036020884110a2003442685450101003600680411082043c428400d80822104428800d06e2211a006c84900da20640208841001a20ec42880810342046c074883682371fdc18e80fb163e17340cd8c5a81d3100c0fa8853063a21440708855046e046c0748279107102062e1885080db003441d87f702b22e0c04088548083003441d88510082206442a815502c61fda020c04106ea0d4454489690b99010618e8051024a0fac0fa885307061bac4b28c4f06a100360fa8125063a001c0068855108e2064107805104a62134138805102ce0c6402085a50bbe17842f1835900da05e428c4271863a003440c812502ce1d7c3ac8967166e2634178883684a707d42b78852841f0c744288007108e0dc442041f58bd60c145d2412590a20dcc27985c510a20dcc279831d04e2094c424884103ea0494107881917d62e3c41b420f90a20dcc2798bcb03eb2134107881910a209c4424826b108e094c420837309e61c3c0fa420f90a2094c420826b108e2a24138884906e613cc18e80fb03fe014447988370b862e6410785cc842307fc216837517d608421b9c31d01f602bc1a8ccc7108d01561f58b9f00aa134a18ecb5b0fa90c166068850801b003442a42c184ee17e214dc5bd0eea259c49d87fa81e3030c4e880f113aa2b22123c2c1063903e61b280f913110536161840d0299060e20780ea81170ab40c1808b0681060e0c182b9023908ce06781c30ecd03fe07f87fc844703341a842138b420a6c21941cd860a3082081cac1185d04060808233020506c64b48b92832f15ac2bd825104260ccc35481b1032e076c1118247054106c631c81cd036209ec0ed866686e311642e2434b8186032c560872e850f012c102413182620a1a186c341061907ee0fd8809019e03141a5436d8be612140004369850623c21b0c1d706c606421aec2530b8907ee483835d0ae6211a0c3c303010207ec0c3832e82ef0ca4195817703f50d7e1728acc86230c4415b860e805305a40f580290a3109660bb818702560204194414d855a10e20a5c2ff029a04ac19440a797f6029a050c241047a02840a5825886bb2b046048779039e32fc404435b82ee061c01d4353862a14421a8c0c301960d2e4b48778868f05fc196425984b200ea1a0c2ad0c1d0cfe0ee804286770a0c2d843398dca1cb219ac5d71615020e1a18083083508ce04b825e80af015c11940b380ae02ca026c05700990cce02b89608663015c4af41cd80ae073218bc0571531005602b80148627015c58842cf80ae18ea14ec05717a5045602b8114850f015c364425f80ae2d0212ec05716a5095e02b89a484a3015c1d1424f80ae18ca124c0570c79091602b86f0847f015c37f423b80ae190a11cc0570cc108be02b865c8427015c37c41e980ae18fa0e8c05714d5064e10e81a913e60dba0abc59f053a149a085c2b9072103b606280cf019202bc0728ac10eb9039606480af0192001c06780c515821d9a057c7d5000e20ea04cc3eb04ae0e0a03ec1cb137101ee60887f880ef123c02dc0e50b69015e122823b11ee0f5c1ec834111c608bc02b82ad11fd015e11d88f70132015c468814100b6209419d81d10fc621841608aa080b70e7c03b807d07320e7403d834111c6026411f85250396092202bc099073e0e741cc807d00f601dc1ed83d701da21841a5852500ae078c5f8815680af042c44b88ff01320d0447180070fc6209402d80ed015e0afc02b8313039615244d6821304a2064c06482870a020e6c28b8351070a12b4167410b81da218415f805702fa0744412810b010223fa0e8c23b11ee02641ed83d703c6327a085c057057e08ec47b831311f6042c42188ff0c1e172c2ef85e10bc6097c43e829305aa0b3c242895282fb0ae40c3811c81db0afc63e80ed163d055e11d85b711ed03b618988fb01da23bc2be8843037e073c37b40af857e026411d88f7015e055c4308c7d01da23bc18a823882af10fc06c809900ae23fc21c85a70826055c30780ed104a0b7c477823913da071a057c2bf08722c7c43082bf087e015c2d5840101ea0b6c242823b11ee02641a088e3073e0e741cc807d00f601dc1ed85b706961da43b585250d5a1d244b28a0d083620941a18bee813302641a588ee813308ec47b809911a2090c412834111c60cec12285bd11fe1f8c3b48715015e0b041568a8d067e03b60ea8338813323fc1cf807700fa01ec1cc839d047623dc076809903b20d04471819f062623ec0f485bd0ee61cec12e82bf055a10e40be841106a2097a076c34111c608ec18b88f680af09145bb8897047623dc18981d111a20914315805710c216e43b487490d5a0e7c03b807d00f60e641ce834111c60c5c04c82ad000e1f8c15e834b0a4a0f6c1eb80ed141a14a441281d7135903b60ec80ed033e05a410a851480af0d0447180070fc608ec47b83d907ae) (ReplayFast.packedGroup 6 0x9b209bc137001901c6038800c828b051400641878a360032095c12b0019019e033800c8303098c0064179845600320bbc22900190586133800c82af08d4137414d847a00320a3c241001904360df800c8213073c0064101838a0032071c2690019037e14182ff16fa01b45a2409d8dea071c06c8ad902ad025e0ee835a80cb078c63582a504f60194125863480af078c2dd87690d5a1dd435387490e2a00cc45c895b03c631ac0d981af0c6a1b8402b894d054e149c070836680af06bc0f18c6b036618d41268065054a037c02b4065849a1b1437080070b3e09e429383671572051c177403d844e003201bc5bd04f200cc0f182970ed21dd43b986ad0d4e1cec04388af0dea196416f82ed004a00dc07d809d00ca038c01e81010192025c40a410193ce00da071c109006d03762c08ada813b254401bc1e30ed2009413c86ad0dea0bb414b8659115e021c3ba86a7006600dc3ed8065013a05dc3f8409d8ee61cec50287e7012f123c2c984da80cb0c5c04b8204806f00940f182790ed21ab415280e10dea0bb414b8659115e1dcc39d87750d4e00cc14382390e5a164c62e8122804b09e43b486ad0dea0b7c0f182a5010e0acc019857f03fe027401b802505be1f6c07188a501c205342eb834111390096080814d0c220ab403280dd004a1fc206ec17f051613c406e41019272205c5ae89e10a4205fc25280dc806f027413c87690d5a1bd416f8087021a00dc0808938806f1da4356808704f21bd404e8037021b038c3fe88a5029a0a2c4f1403784f21da435686f505be00cc2bf808703c602740a68611055a0a9406c89e7095e1dd43538715030a00dc48c825511be0af408640378ed21ab413c80370de905364d882731149027604e89e7013a1da413c86ad03c60a943ba86a7006605343f9890f102e038448d81e3051e15bc49683ad180223820a6c76903c609e435682a50dea0b7c043857f0aee00340a681610fb505362bb800d01b203840b0889b113a103416182ad087502763b482790d5a1bd417682df03c60a9445780870ed61dd4019857f029a15d42bb800d013a05840bac0ed0ff90276019858112ca1a9c0f187f3050e024404e416184e6184415682b702560d1c032c0650fa105364a88109030a09cc0a1c0710aee0032084c7690d5a021c4fa40e385c2229a01bc2df020100ce3a281e3040a1d14019803701f6078c2db87690ee21d24347852902c216541bd80810e0e0ef2025c331040900ce0f187450b6e1da43b986ad0e921cec4c189a3131e14a44a78033028613dc02582e70212038c217801d040a18e45fa81e8821316dc3b4874903c614a43b8868f0e8a00dc07d810882470f8426c404b83c61d1402581f10b6e1da43a4898f09ee1ab40f18983006614a428889a30ee21a3c3a2803701f604240718203003a087a084cb9f0b2a0d9c1f886e70cae020203fc0c301962b04084404b809616dc3b48749131e165c3b58965006e01fc09188a513c217ec242895d03860b741a180cd0846226a091c5b70ed21d2402586ad129e0b7c01b80c312d2327401e89691765042608c851880ff01fc111404b8b6e1da43a48511143a00da01ec5d70c320cac194818102ea00f45ff4037809600dc0f180e1062a25dc4c14037809616dc3b487750d4e078c356874918d6268c4c7852909ee00dc08441218242048a084cc01003a2ab2025c04b0fb616f40f187690eea1ab435380870406321c3ec404b83c605dc3f883530fda16ec02587690e9214a41b1817902121f9c0c387e106ca1fa40a687f2830f13b41aa819a8213078c27a84f70b3a061c08487e0830f16ec0f187750d4e08b41bc8204821316ec3b486ad0b3e0a943ba86a70f0e1f741ba81090916124c12286e106ce038c00e8332821316ec3b58965021105e60bb87f10b76012c3b589650b3a281453987e682ef28243f940e584e605da041c48504e9005600a87ef15a22e9201ac309006901de5fd800c802b00543ed82210fe500563f985d700be1f442dc817905be00543ec807711ca17ea03bc07716c900563e880d30fce0c64072805f0fa21fcc06987e70b7205e417282b305be1dc434787730e761dac4b287750d4e259c61087d30506175c2f5878705a20c94516801502b6195406e848511ca015404081d7056215cc3f684ff0fbe020c05f82331751017e4f0805f0fe505de0c3817683431b6437d419b8aee064e5c5851880bf017c3e8418f83aa067c51a41798fa21dac0bc87d90632034c3f380e5031e1fc416b89d6831f2d943f985e30bf6325447241798eea259c3e88319140a1f9c37d80e482cf2b040064163858a04920acc0071201000e001800c82ab07040064153800e1fb207ec1ab022d02f605e80fd05ed04960928299060d04965b4828b119d046e0e9800c8153064c0d480a8821f0d9438a87490f3a0952055c8d301561b3a080c18516ba0caa02ec38f00b903a613585c48147282440b40778bca0a44051400d801a01dc41d80e90c322152074c7f701d2126c2538b8115a503a603b883b066a215206dc9790d5a1c5410982a4815f11fc0a982f2801b214c006835081571d24356894503ca0b9c4a6408193ba081203bc7f701a60c6442380c9015d017e14582c080970c544c7402b84fa1232006c31d001a159c01589cd012100ae0408855107a017c12886c10056)))) (q (q (ReplayFast.packedGroup 6 0xf3c1e583c709b6015428c815b011206b452d401f932e17744678111010a289a009c61905f2004a00dc00905661fd402580090ffa1fd42ee82b31396072406a8c828013002405187fc803305a44f08b1f067602ec04240098412002405088130536001400387d10142204c3fc80c30196006400f81fc8013001c21087d0800b00243fe80070fa2283c01580090ffa001440a80070fa2006c3fc8045006a205a022c4210ff9006e050881300121ff43fa85b90ee61a443ba86a712ce1da43a487150d5a1ffc3c5801b03c6007410286f512f61a2c337865304fa071c0038323142604e40b68053009a039a00dc0a1102600cc2bf80090ffa16e43b486ad010e1fec0158005102a08243ff878b05be0b9c174831b102e183413b80570142204c002881500121ff440b8209005616e43b486ad010e1fec019857f05be183413b831b0ee61cec00387d1090e011426a8a61101612bc40184510035015e3b9873b01ba020c26d404589622d8a015c0090ffa0284409802b0b721dd44b380450fea24ec02b40458142204c00487fd005616e43ba8967008a2b7c055878b17a207a432a823b0ee21a3c3b9873b0d4e205c00288150412001c3ff803303c6143c2c0808105be0c4c02a405780121ff4025c007039901160028815102e09dc10485f7102900ae00487fd102e001440a8209000e1f4405088130ff2011413b85b90ed21dac4b2802b10060504123880b0806053c08784f5142d011605088130ff2001440a80090ffa205c00387d1006a1fec3ff85b90ed62594025804500ee03c420183bf169615a4122404580121ff405088130ff2001440a8817000e1f4401a87fb0b721dd44b3835f05061fd40228a2d068a015c14a8167011d015e05088130b721dac4b280090ffa001c3e882830f1606840a482df036a06cc0d78a5305560aa440580d903ae03e412e404b8142204c2dc877512ce0d7c3c58a2d068a08ba015c0090ffa001440a8209102e09dc18880070fa20af4045880b02ba100c015804b0076016415c810b03e60b1a025c81504ee0c3c079860f056a04944678293058d00ae05084751025006e0508813006615fc2dc87690e921ab404e82df1536205a002c0090ffa001c3e8800505ae01bc39287f502a2028440987ff0f1616e43b4876b12ca00ac407801b00ae205a015cb8b0196030c63d87848037273c4b286ad0bde13bc0db802b0122065a002c0050142016c40940058aee028440985b90ed6259400284ed0b3a13bc40787110335001600487fd0142204c2dc876b12ca1dd44b387690bda012c3fd848b0926001c3e88073000a168413f805d083e006c1a1834d101e2e2c28c80c305ba045a02ec7d10916124c3ff878b066615ac4078b8b0196107c06180790e81001635b80090ffa001c3e887ff000a194408a840305be0b844058a530ff1012e00487fd102e001c3e8804b00af1fe418485e3180a030c0df80cb06d20482025c0a1102600243fe80070fa2012c39287f4809716e43ba86a712ce123c00381e3063e234c4ed82e90095002605188150aee00243e880a3102a15bc4078b8d171616b400640098146205400487f900ae2e3c41340578146009e2bb88148013028c40a857700ae1fd405188150142204c40b80090b721dac4b2829701f6123c0b0810113922a2c20e880b080205340a3802703321d04105820d016e085c04f805d0879015e05188150142204c3ff878b006e015c3fd80258382209a004c2730012037c3fc4009801203943fa40098142204c06b87d10b7209cc3ff878b004a015c3fd81d30011035e13980a3102a06140a140d585f2205a053c619102d02860508097174a2052050c0971162205204bc5770015023657d87fc80d7055416e40638fe2001c486403f8fc2001c46a4017802e03a201cc50702f2158a005c16700162d944ac8167181e002e0b38b95007e002c2e181670072069c6184039811a03ec06a800b007217140b385c300c600fc0a2814b012e0bd407a8b9917162e342d7806b098a04ac0508328812f1514618403f8072059c5ca8a09007d018e01c80a719c500e606a81fb01da1ff406a81fb000e03b43e8806300722052031cc55038900e606a800b03f6023424785b3000e1f4406580c3149e1d04405810d0806307c51380630e1900b642c8865000e1f5a005c02d0016059c5b28ab302ce303a016c00b019e032c3e8400b81ae001c04b8039019e1ff401680970072002c311803f8ade231a016c097007200b40058c30805b042414a802d021200fa06bc0d5012e00e40678808812f03540628809018a025c30e8816807303ec06a80d702ce05bc01c80ec825f2e2c080882e81ab035420c8cbf020503a61ee812f002103360668c28811f04243a0408d811a09942e2828101d2023c0fd80ed012e1f4204dc1531141025e00387fc811f023413281d3028902360ee835d03ba026c67188a7106a238407485c5066e243c140891b02ce1fcc0478283026e023404b8b34811f0144201887304220384047409b81d21714140809a81d716ac05d88f501d507764ef84f301da205a0a8c2d30ff901fe0bb8150801b01fc00641d384b200320a5c14b0019029e053800c839f32f40064103820600320e2c34b00190286050800c801300240064013846a004a0e0cca50019009e013800c837f2a3c00641ab846a) (q (ReplayFast.packedGroup 6 0x3ac00741799716003a0bbc19b001d0286050800e816702cc00740298052003a001c003001d05d6121800e82e70c8400741718346003a010c021001d05a60b4800e8227044c007406180c2003a0b7c1eb001d059e0cf800e82cb07e4007416383c2003a035c06b001d05860d3800e82bf0864007415d9422003a0adc995001d0556601800e82a725a400740238046003a0a8cbcb001d053e0c3800e829b1e14007414b971e003a0a4c9e5001d051628b800e8287075400741398386003a09bc515001d04ce28c800e82631404007412f8396003a091c355001d04362a4800e81f31514007409d801e05a446f809d00a223042bf83610409028e25780a281270dac33286e302ca1cac091407f8a12003a01dc07f01f2024c19f803a81f7031407d400f821a003a084c0cb02ce2dc2007c00f0212059c463410f82e603940c540c78192033c49a40b18176031a007c085001d018e026810e801f003c2b980b100c601b2058c00f0ae602c4006816700230134008412d801a016a085c1070215047643880e7095e03a4043812b123203842dd87690d5a1c544a082df012104362b7800e81db039c02140dd81820394076409781ce037404b40df8176301a01ec0e701ae00f41ad832d01be01ca084c573001d03f6043801f01ce0afc0be811d05b60444149807701e203ee06088c281bb039c06e812b022903d6005890080c7001c031405f80be1fc2008c04f002101b60ba806280af2784036805681c7030408440df81d204aa063c0d701d9015e02b85f8810b033c5d2400f801e24ac4f080851142033c2fb400f801e32d2048c01f065901ce05d80f0807b0a1401e4067850e076c318400f810a228400780e701c5003e007886b163e037c0398929117e1efc618818d037620bc2de87750ed6004c3538066801f01cc49488bf0f7e03d42dc87750ed61a9c618818d001e04340dd882f0026019e4838965091e313c0488aff078215b42858332801f003c5138886801f003c04288a1105e15dc0978161028e03f40338111064d003e039892901c60214450800f122616e43b5896501ce004c1758906801f01cc49480f50b721da435688af14ae1dc434787730e761a443b58965006e0a5c2ba8567085a03ec45f87bf00561b8c1b588c111b607640968907018e1034222800e825b0d3c048825681eb038c0428a3c81c715dc04288a101ea044407180f9065d03d604288a106520cac03f812a81bf0434618409786520cac0c0835a80e701cc04b892a80e70214450862301be01cc07a8b811159037e0428af8807b02ec06f803c824f021c078409980a20262092c0e5018201f40c8404381aa010a01ec03d059104862148c328237021c0794115803e0cba088c0dd01b600ea087c04f01ed01e603c89348217019c002406f80de060a045c08b0b6104260b980e501e60644043836e820b25140984103809e302a032c1e30d3a1a9435687150e9219fc1538065130501560058103174a0152081c8cb00a904061b181d917ca2272002c133000903fe151800480cf019c00240fd825a001207cc17b000903d62538004804b184c01240f38c160092078c60f004903b6306802481d30adc01240e784e60092072c1b90049037e185802481bb0c0c01240db8602009206cc1bd0049035e17c802481ab0bfc01240d38c0e0092068c5ff0049033e30c80248193187401240c58bc20092060c5df004902ee2f180248037006c12f40a9800e1b6a050c0a1015102de0d28104816705a40c740ab801631ca053c5d914fd0296052815e80d3067403440a381c2036a050c0f1043a027e216836e813b16541f5857711bd026e08f85750ace0a72047c2b5004901b613b802480870a0c021806d0555022648685770111022e06082ca8113073c0024087855a0092042c319000a0214064809a810b034c483408385a6049a040c169067501fe0b8800480fb2a442b1407985aa222a03bc2c5000901ce24d800480e3058c002406f81a20012031c01303f501761ab811a80b7018c4524059903e001c414403f807e225202bc28b000901562bb88a480a703fc451404f819e0012026c0c50009012e30a8024808b0d54035403598920012015c74d03d2161c1664027851e0012012c005036224b42b9800502ce2e4a00fc17f0009004e0698004801b0324002c005101200344078573020500364b48005185e2022004c075009e079a002c0130012205440b800d0ffa001c3e8801f0ff6178c4138285000a05a406580c30e8205dc240807e803f00343fe80070fa2028440985b90ed61dec3ba89670012205400287ff0f160b4c0598575023e159c3fc823f0506081c04a831f068a0b9411d400d8026007c3fd800d04e601c413981d2801b002440a80a1102616e43b5857500261dcc34889650ed21ab4002856f0ace203c0b48b8f171601f40f58519001a1fe43fa880306861f4452b88af00a2282c1f68704803f004c00480251029004e0138009801223f40098009000a029c3fe80070fa215cc06180cb156e03f40bb828c8027004c40b401b8cca230418b4013901e001400485dd002617ec0b48193132e000c1e58424802700140b4801b03fe002420c8013035623f413b802b003e0ed417d8b42805702844098009000a05a447e82770bba16e43b8868f0ee61cec3ba86a703da200c13a83eb090a) (ReplayFast.packedGroup 6 0x1e2bb80068027028c46b4009809a054c0ad8295009e16b408c8132800f000c009800911a9000e0428002800b00043ec82850fa61f5c01980bb01ae15fc16580af0049000e00180f90192170a001c00d0002001c1ba80130006242c3e288c5000a1fbc669807b03c603f448b80e100ca0a1c00d888b04f2005a00dc00101c2039c0f183190566035c03984af157202a438f871b054a071c326866d0b3e041200bc0a90549000e00c80ed0aee000a00ac0b10fb1000e00180130b6e1dac3bd8965001e01340bc801f007a07ec00d80ff00ee0054571814d06d900560008033006e15fc4bf80c10266017401c81188007005400b80031065005603f8b1e800715dc0bc8003001e00545198829103a17442dd876b12ca006c242814d12a5006e073801f009201f4171838d0716051200ac12304c2009c022806f0855001e0068007002a001449a8cd300f615dc3f780010156222c13c81e3118a2cfc020818d00361c2438986ad0d4e22bc152801d03a1006e627834300d5005600a801982a6231a00bc10d025e008c0a485ad028900562bb8008801f0134098804f022d000e0a58002801301340bc804f001e0552003c013121624342bb8001011222040a58865006e20a4001c10d0046053a000c0130002058400189e1001a002402a81fb000e012c00a815100c200a401a8016801300040b98003800205840b480190506171c2e180030196118c100818901a2034c040813f017e0aaa001c0130032000c00080090015000e00081610b86171c0b48b1f02a601340a18002803300040b0816902a6044c026812f028601d2004c57700b5000e07b833d005d00060018001000b00c458f4001800600640068003052e004c00d800103f6016c0028021005600fc016800718da1f74004402d8aee01b2015c01300060004015805a8043000c000801300b607ec0b48053091e001c63685b9008e1c2a000c0130076035458f804302a60c9c0a1804d00c6039c034815b017a037c000401b850606a40508163166900262de876b0ef61dd43538967063e276c2b3811f0aea04ec12782510d121a6c004816c800b01643e940038036015c0108013121600b400680210fde006c0ba80e70026019c001800501fe03ec46180e501c6037408d80b701b607da002c01b00be007c073801300a2021c23482c7014a041c002405182d2006c033801f01ce00841718051014a03ec00283c50172057409940038036008402f888b003e21bc07389350026242c07e8003122e01e44b580ee80cf007c07380c5011e01dc07882e3022202b408a40518036039c01080f301e20b8c07281110576230a010c01b00ae0082014c0e5021e2a4405340218036004c0418021025a274c0ba883310e216ec3ba86a70a1619343b486ad01ce23240b4801f0052237c0288a81040a075c02f888d14ae0b3c04a83ef0222096c196836302ae03640c8405f81ce004c0b480bb050a035c093808a8053004c48688710b761da438a816902ce05bc0be8591042900860098083025a020c438801b004220cc01e888d00262434084805f0b761da435688af14ae1dcc34887750d4e193408e80e7005223243e4801f00e2000c171807d11be0f94234805104b610b454083830cca0d24033402182f20082041c00d00360234008c1530022020a046c577012d020e0a9810280ff01340ad402982d20394060802880fb007c07382db0093007c07380e9021604ac0888090805301f4071401b8052006c009890b010a00b2014c01b0026242c014802d82b2228a014c01b126a00b42bb801b1062004c485886f118a1f1407a800311ba02ac014888a808f0d0c0bb402987d601440bc848f002605a42ba856702ee00a41a181470706105409586e90dda101409a86ad0e6e0914457834f045d00c609c8b3e805b011c00dc0130092006c006802c8037004c018812103f605a400d80070b721dd44b3893d001a1f640a9822480370124018817513c205a4448879f103e16e43b487750ee61dc435687150c9a1a9c348873b0d1e01fc44a83eb0bf6121404689c709a6049409e801a80ff00340b3801303f61f6c0a9810100fd00c604180310aee21c2041c04900a6004c0fd85bd0ed61dec0188871191a020c42b403182ea012402980130b7a1dd435380310ed61dec4b3800d03f6001c02d8c6d0fba026a00dc09f00350126042804880eb0cf410a404982be004c024886510e215dc0bf404980ea01242dc87750ee61dc435386910d1e15dc419809d13a5012604985b50eea1dcc32686a70d221cec0bf81091066237c3f88af30091024e009882911aa27bc2de87e70eea1dcc028864d0d4e1a4439d8975009101d60b48167016601d42dc87690e2a000c2bb816f027208540b2876f06c6246454280c301c21fc203ac013121a00ae2bb8002804705240a982890046046200dc0490056006c1d0836b067212ea024c3eb00a223043148195012500ae00d836b0dce1b8c346802b00ea05aa00dca2b14ee012400d816b03be1a2c5cf897b049a0a82090c00313c217ec0b4817b079604820afc1710292272c0978289004604640af417f82d205e40aa417d82d2059c0ec821502dd038e0718167021d01fe0b481ee80cf01fc033400f8462003a040c081001d017602e800e814f029c00740198032003a022c045001d05ee0c9800e81d7))) (q (ReplayFast.packedGroup 2 0x1dd435388df18021fc2003c085016a001603d8001001200cc2db81e3006e15fc3b487750d4e00140738007002a22e4000400781ce000c3f0887b01ae02ec039811b002500160008009000616cc0ff8129006e0504003857702f2005c3ec80d7017606fc06680eb05fa2ed4002401782f202641a1800f0289) (q (ReplayFast.packedGroup 1 0x10a001c001000a031c5d28018800300242bb800103fe000c0058179001e04a409b4005801a0014003808510e1001e0008005000e078c04280030b7a) (ReplayFast.packedGroup 0 0xd002200040018019019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h54 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3967 u14 14),(R u1 Z5 1),(R u1 Z5 1)⟩,Z973,Z2064,Z3240⟩,⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1254 57),(R u101 Z2320 101),Z3439⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4131 u63 63),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1588,(R u121 Z2523 121),Z3689⟩,⟨Z801,(R (R Z1843 u44 44) u52 52),(R u56 Z2807 56),Z3878⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R (R Z2142 u10 10) u58 58),Z3302⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1363 u28 28) u59 59),Z2370,Z3510⟩,⟨⟨Z644,Z4150,Z644,Z644⟩,(R (R Z1629 u28 28) u64 64),Z2613,Z3739⟩,⟨(R u65 Z847 65),(R u37 Z1885 37),(R u57 Z2928 57),Z3910⟩⟩,⟨⟨⟨Z141,Z4005,Z141,Z141⟩,(R (R Z1128 u94 94) u118 118),(R Z2222 u123 123),Z3327⟩,⟨⟨(R u65 Z431 65),Z4092,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1471,Z2418,Z3603⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1704 65) 101),Z2682,Z3769⟩,⟨Z897,(R u54 (R u37 Z1911 37) 54),(R (R Z3099 u122 122) u123 123),Z3928⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,(R u71 Z1175 71),Z2268,Z3386⟩,⟨⟨Z503,(R Z4113 u63 63),Z503,Z503⟩,Z1554,Z2482,Z3644⟩,⟨Z768,Z1763,(R u101 Z2745 101),Z3833⟩,⟨Z924,(R u101 (R u71 Z1999 71) 101),(R u121 Z3143 121),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3971 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1000,(R u57 Z2076 57),Z3247⟩,⟨⟨(R u71 Z327 71),Z4060,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2332,Z3469⟩,⟨⟨(R u74 Z573 74),Z4135,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1592,Z2541,Z3707⟩,⟨Z807,Z1854,Z2843,Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3990,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1054,(R u74 Z2161 74),(R Z3311 u120 120)⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1389 u92 92) u123 123),Z2376,Z3524⟩,⟨⟨(R u74 Z683 74),Z4155,(R u74 Z683 74),(R u74 Z683 74)⟩,(R (R Z1654 u92 92) u94 94),(R (R Z2619 u52 52) u59 59),Z3752⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),(R u121 Z2941 121),Z3915⟩⟩,⟨⟨⟨Z157,Z4009,Z157,Z157⟩,(R u7 Z1146 7),Z2254,Z3335⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4099,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R Z1495 u94 94),Z2432,Z3610⟩,⟨(R u71 Z736 71),Z1727,Z2689,Z3784⟩,⟨(R u90 Z904 90),(R u101 Z1935 101),(R (R Z3104 u92 92) u122 122),Z3935⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,Z1222,Z2273,Z3401⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1559,Z2486,Z3652⟩,⟨Z778,Z1788,(R u56 (R u54 Z2757 54) 56),Z3858⟩,⟨Z945,(R u56 Z2025 56),Z3155,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1021 u92 92),(R u121 Z2102 121),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1279 121),Z2343,Z3479⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,Z1598,(R (R Z2565 u52 52) u58 58),Z3713⟩,⟨(R u1 Z817 1),Z1866,(R Z2856 u120 120),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3996,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1067,(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨Z387,Z4084,Z387,Z387⟩,(R Z1393 u123 123),Z2383,Z3577⟩,⟨⟨(R u74 Z696 74),Z4160,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1659,(R Z2642 u123 123),Z3757⟩,⟨Z868,(R u101 Z1898 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3920⟩⟩,⟨⟨⟨Z161,Z4014,Z161,Z161⟩,(R u71 Z1161 71),Z2258,Z3351⟩,⟨⟨(R u74 Z484 74),Z4103,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1502,Z2450,Z3615⟩,⟨(R u71 Z745 71),Z1750,Z2700,Z3824⟩,⟨(R u90 Z908 90),(R Z1957 u118 118),(R u57 Z3112 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4048,(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1232 u120 120),(R u37 Z2281 37),Z3425⟩,⟨⟨Z529,Z4121,Z529,Z529⟩,(R Z1578 u63 63),(R u57 Z2493 57),Z3658⟩,⟨Z787,Z1814,(R u56 (R u54 Z2765 54) 56),Z3862⟩,⟨Z954,(R u56 Z2031 56),(R u54 Z3178 54),Z3958⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1028,Z2117,Z3294⟩,⟨⟨(R u7 Z341 7),Z4069,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1352,Z2359,Z3496⟩,⟨⟨Z629,Z4145,Z629,Z629⟩,Z1606,(R (R Z2592 u118 118) u122 122),Z3719⟩,⟨Z833,(R u37 Z1873 37),(R u57 Z2924 57),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4001,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1097 u24 24),(R Z2217 u123 123),Z3321⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4088,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1451,(R Z2407 u63 63),Z3591⟩,⟨⟨(R u7 Z710 7),(R Z4167 u63 63),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2675,Z3761⟩,⟨(R Z889 u26 26),Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3924⟩⟩,⟨⟨⟨Z185,Z4035,Z185,Z185⟩,(R u71 Z1169 71),Z2263,Z3372⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,(R (R Z1521 u14 14) u26 26),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R u71 Z751 71),Z1755,(R u37 Z2719 37),Z3828⟩,⟨Z918,(R u37 (R u7 Z1973 7) 37),(R u121 Z3136 121),Z3944⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4052,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1248 57),Z2299,Z3433⟩,⟨⟨Z541,Z4127,Z541,Z541⟩,Z1583,(R u57 Z2506 57),Z3665⟩,⟨Z797,Z1822,(R u56 (R u54 Z2769 54) 56),Z3868⟩,⟨Z966,Z2052,(R (R Z3207 u94 94) u122 122),(R Z3963 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3968 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),(R u57 Z2067 57),Z3241⟩,⟨⟨(R u71 Z320 71),Z4057,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2325,Z3443⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4132,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1589,(R u121 Z2525 121),Z3690⟩,⟨Z802,(R (R Z1844 u44 44) u52 52),(R u56 Z2810 56),Z3879⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3986,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1047 u5 5),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3303⟩,⟨⟨(R u71 Z363 71),Z4076,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1364 u28 28) u59 59),Z2371,Z3512⟩,⟨⟨(R Z647 u69 69),Z4151,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3742⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3912⟩⟩,⟨⟨⟨Z152,Z4006,Z152,Z152⟩,Z1129,Z2250,Z3328⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4094,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1472,Z2420,Z3604⟩,⟨(R u7 Z722 7),Z1712,Z2683,Z3776⟩,⟨(R u90 Z899 90),(R u54 (R u37 Z1913 37) 54),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3930⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4040,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1210,Z2269,Z3388⟩,⟨⟨Z509,Z4114,Z509,Z509⟩,Z1555,Z2483,Z3645⟩,⟨Z775,Z1765,(R Z2748 u118 118),Z3835⟩,⟨Z926,(R u101 (R u71 Z2000 71) 101),(R u121 Z3144 121),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3972 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1017 u92 92),(R u57 Z2083 57),(R Z3258 u123 123)⟩,⟨⟨(R u71 Z328 71),Z4062,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1274 121),Z2335,Z3470⟩,⟨⟨(R u74 Z583 74),Z4137,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1594,(R u54 Z2547 54),Z3708⟩,⟨Z810,Z1855,Z2847,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3991,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1056,(R Z2164 u122 122),(R Z3312 u120 120)⟩,⟨⟨(R u71 Z368 71),Z4080,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1390 u92 92) u123 123),Z2377,Z3528⟩,⟨⟨(R u74 Z685 74),Z4156,(R u74 Z685 74),(R u74 Z685 74)⟩,(R (R Z1655 u92 92) u94 94),Z2626,Z3753⟩,⟨Z859,(R u101 Z1892 101),(R u121 Z2942 121),Z3916⟩⟩,⟨⟨⟨Z158,Z4010,Z158,Z158⟩,(R u7 Z1148 7),Z2255,Z3337⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4100,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R Z1496 u94 94),Z2435,Z3611⟩,⟨(R u71 Z739 71),Z1729,Z2693,Z3789⟩,⟨(R u90 Z905 90),(R u101 Z1936 101),Z3105,Z3936⟩⟩,⟨⟨⟨Z290,Z4044,Z290,Z290⟩,Z1225,Z2275,Z3403⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1564,Z2487,Z3653⟩,⟨(R Z779 u14 14),Z1791,(R u54 Z2758 54),Z3859⟩,⟨Z947,(R u56 Z2028 56),Z3158,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1022 u92 92),(R u121 Z2106 121),(R Z3263 u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1280 121),Z2346,Z3488⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4141,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1600,(R (R Z2588 u118 118) u122 122),Z3715⟩,⟨(R u1 Z819 1),Z1867,(R u56 (R u54 Z2862 54) 56),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3997,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1072 u69 69),(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨(R u1 Z398 1),Z4085,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1447,Z2389,Z3578⟩,⟨⟨(R Z702 u94 94),(R Z4161 u63 63),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3758⟩,⟨Z876,(R u101 Z1899 101),Z3052,Z3921⟩⟩,⟨⟨⟨Z163,Z4015,Z163,Z163⟩,(R u71 Z1163 71),Z2259,Z3352⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4104,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1504,(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R u71 Z746 71),Z1751,(R u54 (R u37 Z2703 37) 54),Z3825⟩,⟨Z909,Z1958,(R u57 Z3123 57),Z3940⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4049 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1233 u120 120),(R u37 Z2285 37),Z3427⟩,⟨⟨Z535,Z4122,Z535,Z535⟩,(R Z1579 u63 63),(R u57 Z2497 57),Z3660⟩,⟨Z788,Z1817,(R u56 (R u54 Z2766 54) 56),Z3863⟩,⟨Z958,Z2033,(R (R Z3181 u58 58) u64 64),(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z1034,(R (R Z2138 u44 44) u58 58),Z3296⟩,⟨⟨(R u7 Z343 7),Z4070,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1353,Z2365,Z3505⟩,⟨⟨Z631,(R Z4146 u63 63),Z631,Z631⟩,Z1609,(R (R Z2593 u118 118) u122 122),Z3721⟩,⟨(R u65 Z840 65),(R u37 Z1875 37),(R u57 Z2925 57),Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,(R Z2219 u123 123),Z3322⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4089,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1468,(R Z2408 u63 63),Z3598⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1692 65) 101),Z2676,Z3762⟩,⟨(R u90 Z892 90),(R u37 Z1907 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3925⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R u71 Z1171 71),Z2265,Z3382⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,(R (R Z1525 u14 14) u26 26),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨Z758,Z1758,(R u101 Z2738 101),Z3829⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),(R u121 Z3137 121),Z3945⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4053,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1250 57),(R u101 Z2311 101),Z3434⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,Z1584,Z2511,Z3666⟩,⟨Z798,Z1825,(R u54 Z2770 54),Z3874⟩,⟨Z968,Z2055,(R (R (R Z3209 u94 94) u118 118) u122 122),(R Z3964 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3969 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z995 u24 24) u28 28) u52 52),(R u57 Z2070 57),Z3245⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 (R u90 Z1268 90) 121),Z2329,Z3446⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4133,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1590,(R u121 Z2529 121),Z3691⟩,⟨Z803,Z1845,(R u56 Z2813 56),Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1050,(R u74 Z2152 74),Z3306⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1365 u28 28) u59 59),Z2374,Z3514⟩,⟨⟨(R Z651 u69 69),(R Z4152 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),(R (R Z2616 u52 52) u59 59),Z3746⟩,⟨(R u65 Z851 65),(R u101 Z1889 101),(R u121 Z2939 121),Z3913⟩⟩,⟨⟨⟨Z155,Z4007,Z155,Z155⟩,(R u7 Z1141 7),Z2251,Z3331⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4097,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1473,Z2427,Z3608⟩,⟨(R u7 Z723 7),Z1723,Z2687,Z3780⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3933⟩⟩,⟨⟨⟨Z285,Z4041,Z285,Z285⟩,Z1213,Z2271,Z3390⟩,⟨⟨Z512,Z4115,Z512,Z512⟩,Z1556,Z2484,Z3647⟩,⟨Z776,Z1773,(R u56 (R u54 Z2754 54) 56),Z3841⟩,⟨Z935,Z2011,(R u121 Z3149 121),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3973 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1018 u92 92),(R u121 Z2093 121),(R Z3259 u123 123)⟩,⟨⟨(R u71 Z330 71),Z4063,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),Z2340,Z3475⟩,⟨⟨(R Z597 u92 92),Z4138,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1595,Z2551,Z3710⟩,⟨Z811,Z1861,Z2850,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3992,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1058,Z2170,(R Z3315 u120 120)⟩,⟨⟨(R u71 Z370 71),Z4082,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1391 u92 92) u123 123),Z2380,Z3572⟩,⟨⟨(R u74 Z689 74),(R Z4157 u63 63),(R u74 Z689 74),(R u74 Z689 74)⟩,(R Z1656 u94 94),Z2627,Z3754⟩,⟨Z864,(R u101 Z1895 101),(R u121 Z2943 121),Z3918⟩⟩,⟨⟨⟨Z159,Z4011,Z159,Z159⟩,(R u7 Z1149 7),Z2256,Z3339⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z4101 u63 63),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R Z1497 u94 94),Z2437,Z3613⟩,⟨(R u71 Z740 71),Z1732,(R Z2696 u120 120),Z3821⟩,⟨Z906,(R u101 Z1938 101),(R u57 Z3110 57),(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z292,Z4045,Z292,Z292⟩,(R Z1230 u120 120),Z2276,Z3408⟩,⟨⟨Z523,Z4119,Z523,Z523⟩,Z1565,Z2488,Z3654⟩,⟨(R Z780 u14 14),Z1799,(R u54 Z2762 54),Z3860⟩,⟨Z948,Z2029,(R u54 Z3166 54),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u121 Z2109 121),Z3291⟩,⟨⟨Z334,Z4067,Z334,Z334⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z2353 u14 14),Z3491⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4142,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1603,(R (R Z2589 u118 118) u122 122),Z3716⟩,⟨(R u1 Z821 1),Z1868,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3998 u63 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1076,(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨(R Z410 u10 10),Z4086,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1448,Z2404,Z3579⟩,⟨⟨Z705,Z4165,Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3759⟩,⟨Z877,(R u101 Z1901 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3922⟩⟩,⟨⟨⟨Z164,(R Z4016 u63 63),Z164,Z164⟩,(R u71 Z1165 71),Z2260,Z3353⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4105,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1509,(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨(R u71 Z748 71),Z1752,(R u54 (R u37 Z2706 37) 54),Z3826⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z3124 57),Z3941⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4050,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1234 u120 120),(R u37 Z2287 37),Z3430⟩,⟨⟨Z538,Z4123,Z538,Z538⟩,Z1581,(R u57 Z2499 57),Z3661⟩,⟨Z790,Z1818,(R u56 (R u54 Z2767 54) 56),Z3864⟩,⟨Z961,Z2048,(R (R Z3205 u118 118) u122 122),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3297⟩,⟨⟨(R Z360 u24 24),Z4071,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1355,Z2368,Z3508⟩,⟨⟨Z635,Z4147,Z635,Z635⟩,(R (R Z1627 u24 24) u28 28),Z2594,Z3722⟩,⟨(R u65 Z843 65),(R u37 Z1879 37),(R u57 Z2926 57),Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1124 u94 94) u118 118),(R Z2220 u123 123),Z3324⟩,⟨⟨(R u65 Z424 65),Z4090,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1469,Z2411,Z3599⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1698 65) 101),Z2677,Z3763⟩,⟨Z894,(R u54 (R u37 Z1908 37) 54),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3926⟩⟩,⟨⟨⟨Z189,Z4037,Z189,Z189⟩,(R u71 Z1172 71),Z2266,Z3384⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,(R (R Z1526 u14 14) u26 26),Z2464,Z3632⟩,⟨Z764,Z1760,(R u101 Z2740 101),Z3830⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),(R u121 Z3138 121),Z3946⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4054,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1251 57),(R u101 Z2313 101),Z3436⟩,⟨⟨Z551,Z4129,Z551,Z551⟩,Z1585,(R u121 Z2516 121),Z3668⟩,⟨Z799,(R (R Z1839 u44 44) u52 52),(R u54 Z2771 54),Z3875⟩,⟨Z969,(R Z2060 u120 120),(R (R (R Z3210 u94 94) u118 118) u122 122),(R Z3965 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3970 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z996 u24 24) u28 28) u52 52),(R u57 Z2074 57),Z3246⟩,⟨⟨(R u71 Z322 71),Z4059,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2330,Z3449⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4134,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1591,(R u121 Z2532 121),Z3696⟩,⟨Z804,Z1852,(R Z2832 u63 63),Z3895⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3989,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1051,(R u74 Z2156 74),Z3309⟩,⟨⟨(R u71 Z365 71),(R Z4078 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1366 u28 28) u59 59),Z2375,Z3515⟩,⟨⟨(R u74 Z679 74),Z4153,(R u74 Z679 74),(R u74 Z679 74)⟩,(R (R Z1653 u92 92) u94 94),(R (R Z2618 u52 52) u59 59),Z3750⟩,⟨(R u65 Z853 65),(R u101 Z1890 101),(R u121 Z2940 121),Z3914⟩⟩,⟨⟨⟨Z156,Z4008,Z156,Z156⟩,(R u7 Z1143 7),Z2252,Z3333⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4098,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R Z1494 u94 94),Z2430,Z3609⟩,⟨(R u7 Z725 7),Z1726,Z2688,Z3782⟩,⟨Z902,(R u101 Z1933 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3934⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,Z1219,Z2272,Z3397⟩,⟨⟨Z515,Z4116,Z515,Z515⟩,Z1558,Z2485,Z3651⟩,⟨Z777,Z1787,(R u56 (R u54 Z2755 54) 56),Z3854⟩,⟨Z943,Z2022,(R u121 Z3150 121),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1020 u92 92),(R u121 Z2100 121),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z331 71),(R Z4064 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),Z2341,Z3477⟩,⟨⟨Z599,(R Z4139 u63 63),Z599,Z599⟩,Z1597,(R u54 Z2560 54),Z3712⟩,⟨(R u1 Z814 1),Z1864,(R Z2855 u120 120),Z3899⟩⟩,⟨⟨⟨Z88,Z3993,Z88,Z88⟩,Z1060,Z2188,(R Z3316 u120 120)⟩,⟨⟨Z386,Z4083,Z386,Z386⟩,(R (R Z1392 u92 92) u123 123),Z2382,Z3574⟩,⟨⟨(R u74 Z691 74),Z4159,(R u74 Z691 74),(R u74 Z691 74)⟩,(R (R Z1658 u92 92) u94 94),(R Z2641 u123 123),Z3756⟩,⟨Z865,(R u101 Z1896 101),(R u121 Z2944 121),Z3919⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,(R u71 Z1158 71),Z2257,Z3341⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4102 u63 63),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R Z1498 u94 94),Z2439,Z3614⟩,⟨(R u71 Z742 71),Z1735,(R Z2698 u120 120),Z3823⟩,⟨(R u90 Z907 90),(R u101 Z1940 101),(R u57 Z3111 57),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z293,Z4047,Z293,Z293⟩,(R Z1231 u120 120),(R u37 Z2278 37),Z3424⟩,⟨⟨Z525,Z4120,Z525,Z525⟩,(R Z1577 u63 63),(R u57 Z2490 57),Z3656⟩,⟨(R Z782 u14 14),Z1813,(R u56 (R u54 Z2764 54) 56),Z3861⟩,⟨Z952,(R u56 Z2030 56),(R u54 Z3167 54),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3979 u14 14) u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1024,Z2112,Z3293⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2358,Z3495⟩,⟨⟨Z628,Z4144,Z628,Z628⟩,Z1605,(R Z2591 u122 122),Z3718⟩,⟨(R u1 Z828 1),Z1870,(R u57 Z2923 57),Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u54 Z1094 54),Z2203,Z3320⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4087,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1449,(R Z2406 u63 63),Z3589⟩,⟨⟨(R u7 Z707 7),(R Z4166 u63 63),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3760⟩,⟨Z880,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3923⟩⟩,⟨⟨⟨Z180,Z4034,Z180,Z180⟩,(R u71 Z1167 71),Z2261,Z3359⟩,⟨⟨(R u74 Z488 74),Z4106,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1515,(R Z2459 u64 64),Z3618⟩,⟨(R u71 Z749 71),Z1754,(R u54 (R u37 Z2710 37) 54),Z3827⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),(R u121 Z3132 121),Z3943⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4051,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1235,(R u37 Z2291 37),Z3432⟩,⟨⟨Z540,Z4126,Z540,Z540⟩,Z1582,(R u57 Z2503 57),Z3663⟩,⟨Z794,Z1819,(R u56 (R u54 Z2768 54) 56),Z3866⟩,⟨Z964,Z2050,(R (R (R Z3206 u94 94) u118 118) u122 122),(R Z3961 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,(R (R (R Z2141 u10 10) u44 44) u58 58),Z3300⟩,⟨⟨(R u71 Z361 71),Z4072,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1358,Z2369,Z3509⟩,⟨⟨Z641,Z4148,Z641,Z641⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),Z2607,Z3724⟩,⟨(R u65 Z845 65),(R u37 Z1880 37),(R u57 Z2927 57),Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1127 u94 94) u118 118),(R Z2221 u123 123),Z3325⟩,⟨⟨(R u65 Z428 65),Z4091,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1470,Z2414,Z3602⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1703 65) 101),Z2681,Z3764⟩,⟨(R u90 Z895 90),(R u37 Z1910 37),Z3095,Z3927⟩⟩,⟨⟨⟨Z191,Z4038,Z191,Z191⟩,(R u71 Z1174 71),Z2267,Z3385⟩,⟨⟨Z499,Z4112,Z499,Z499⟩,Z1553,Z2471,Z3635⟩,⟨Z765,Z1762,(R u101 Z2742 101),Z3832⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),(R u121 Z3142 121),Z3947⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4055,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1253 57),(R u101 Z2317 101),Z3437⟩,⟨⟨(R (R Z567 u10 10) u28 28),(R Z4130 u63 63),(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1586,(R u121 Z2519 121),Z3670⟩,⟨Z800,(R (R Z1842 u44 44) u52 52),Z2806,Z3876⟩,⟨Z970,(R Z2061 u120 120),Z3239,(R Z3966 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
