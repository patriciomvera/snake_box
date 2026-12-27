import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2443103 : Store4 := (node (node (node (node (node (lf 155653) (lf 1507506) (lf 9298154428528259072156) (lf 3211591)) (node (lf 14026940553) (lf 581699) (lf 135255904018630) (lf 10201137176)) (node (lf 3394471143134332092428) (lf 778319) (lf 62129789796400) (lf 15302418532)) (node (lf 101166882300040) (lf 123709622509781) (lf 139105000063196) (lf 101166882300040))) (node (node (lf 73735) (lf 12416524441) (lf 140202699612375) (lf 3211615)) (node (lf 15944596496389) (lf 125908377247941) (lf 7449960547) (lf 123155772080156)) (node (lf 10671579287) (lf 101553901283135817486237712) (lf 67076786634802) (lf 16912449608)) (node (lf 33538124849165) (lf 8255168603) (lf 1148553160883421374) (lf 33538124849165))) (node (node (lf 42334217805837) (lf 33539064438813) (lf 123710025179297) (lf 1376263)) (node (lf 5838675991) (lf 468418346611146760) (lf 132507057823949) (lf 16107503728)) (node (lf 10805829785) (lf 14698602707) (lf 136905708208312) (lf 17046683727)) (node (lf 12819226791) (lf 68725718605909) (lf 3162383) (lf 12819226791))) (node (node (lf 1695903) (lf 17114325179) (lf 468429893160960036) (lf 15033491552)) (node (lf 32437539397651) (lf 1053962173398220994) (lf 69826572574767) (lf 125356808634426)) (node (lf 55528357404677) (lf 972894631594852500) (lf 16980598971) (lf 139654889193596)) (node (lf 11879653521) (lf 139103322218715) (lf 3227941) (lf 11879653521)))) (node (node (node (lf 1335431) (lf 1507476) (lf 69825498701911) (lf 3195211)) (node (lf 1543675923) (lf 1630403) (lf 1108016365720617126) (lf 117657945423896)) (node (lf 990879889489084556) (lf 1827023) (lf 132507057660081) (lf 16643981379)) (node (lf 32438613270563) (lf 123709622509721) (lf 69827243663423) (lf 32438613270563))) (node (node (lf 1122439) (lf 16711622825) (lf 9371954918371161129118) (lf 3318163)) (node (lf 10268876947) (lf 56630687899719) (lf 16846266603) (lf 11544100908)) (node (lf 14966579351) (lf 1008921229322190992) (lf 2056403) (lf 14362001487)) (node (lf 129754184654988) (lf 14967087323) (lf 3195139) (lf 129754184654988))) (node (node (lf 112161729937549) (lf 1423171021246398492) (lf 1013431976714764496) (lf 12483354682)) (node (lf 1253401) (lf 745551) (lf 132507057627309) (lf 13087637548)) (node (lf 15100813469) (lf 1744981) (lf 8523849851) (lf 131955623329876)) (node (lf 62125695672337) (lf 68725987057749) (lf 3293455) (lf 62125695672337))) (node (node (lf 2214731789) (lf 140200551866527) (lf 15839568068) (lf 16107233392)) (node (lf 10404369013426501156891) (lf 6241755205) (lf 110620845065368920025317422) (lf 138550948364346)) (node (lf 6912598055) (lf 47834326425623) (lf 16846250171) (lf 6912598055)) (node (lf 8855234388183685070992) (lf 123709890928845) (lf 3309863) (lf 8855234388183685070992)))) (node (node (node (lf 106663500726406) (lf 4161159206) (lf 69825364418591) (lf 3178833)) (node (lf 10134659219) (lf 55530505183301) (lf 66528037642343) (lf 138548666662936)) (node (lf 2080595991) (lf 62127843418185) (lf 132507124760752) (lf 17046683715)) (node (lf 129205167038635) (lf 136903762026649) (lf 69827176415294) (lf 129205167038635))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 53332622934096) (lf 3285391)) (node (lf 14295441557) (lf 963883583311200390) (lf 1126030764565946538) (lf 1376328)) (node (lf 53328528793625) (lf 6107603027) (lf 17114800375) (lf 15302516836)) (node (lf 7449468967) (lf 14967070875) (lf 3285391) (lf 7449468967))) (node (node (lf 647215) (lf 8523341883) (lf 1013430876934635680) (lf 589831)) (node (lf 17593863929864) (lf 1695949) (lf 8855504637150434525356) (lf 136350985551916)) (node (lf 8264866511433774596240) (lf 46734747664404) (lf 8523833451) (lf 125358687682646)) (node (lf 11879702697) (lf 68725987057693) (lf 3162395) (lf 11879702697))) (node (node (lf 5435957257) (lf 104465954111648) (lf 61029942616135) (lf 16912539772)) (node (lf 837756402579759250) (lf 14027432077) (lf 140203907735783) (lf 1597519)) (node (lf 127005338427555) (lf 51682885550102) (lf 8389607484) (lf 127005338427555)) (node (lf 417811) (lf 123709890863261) (lf 3244349) (lf 417811)))) (node (node (node (lf 4630683653) (lf 34088216215574) (lf 140202833862875) (lf 3277139)) (node (lf 1220629) (lf 55531042086981) (lf 62129454227529) (lf 13087506460)) (node (lf 3468267126628559306774) (lf 53331750363153) (lf 1007667) (lf 14362001480)) (node (lf 1053944579064422562) (lf 1117015867454554264) (lf 1148555360443678942) (lf 1053944579064422562))) (node (node (lf 9740205138888510980100) (lf 1126004372998078634) (lf 53332488618016) (lf 3219847)) (node (lf 1677910035) (lf 44535120437257) (lf 139104127639781) (lf 14362673238)) (node (lf 53328528744465) (lf 102157552558725185994768402) (lf 16577781975) (lf 16643981391)) (node (lf 16040468655) (lf 1810525) (lf 3178761) (lf 16040468655))) (node (node (lf 1433745) (lf 8523341855) (lf 7181492323) (lf 14227767303)) (node (lf 7969822186296669536392) (lf 1794255) (lf 62129856929895) (lf 12482895930)) (node (lf 2886000675) (lf 117112149942421) (lf 8255135803) (lf 139653278580836)) (node (lf 132503030833321) (lf 68725718491165) (lf 3178785) (lf 132503030833321))) (node (node (lf 2951695242168969035784) (lf 104465954111648) (lf 495453140528414790) (lf 11275534360)) (node (lf 18143888236565) (lf 15906611405) (lf 8855513644349823500462) (lf 14362001475)) (node (lf 828759099802173576) (lf 9076798002144061571222) (lf 139105067180253) (lf 828759099802173576)) (node (lf 1466531) (lf 139103053652125) (lf 3350935) (lf 1466531))))) (node (node (node (node (lf 286739) (lf 12349489300) (lf 1826911) (lf 3227975)) (node (lf 11879587985) (lf 680003) (lf 135255904018598) (lf 10201194520)) (node (lf 121506572230805) (lf 909391) (lf 62129386946608) (lf 15435874371)) (node (lf 1400875) (lf 136903762043093) (lf 16980476124) (lf 1400875))) (node (node (lf 188423) (lf 16711622825) (lf 140202699579551) (lf 3244383)) (node (lf 46731190542357) (lf 116561924366530) (lf 7449960491) (lf 136349911810076)) (node (lf 12819095707) (lf 132506252353741) (lf 2056439) (lf 17046683720)) (node (lf 216197523944275980) (lf 6376087579) (lf 9408965512754617893054) (lf 216197523944275980))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 123710025113761) (lf 1376391)) (node (lf 5838659603) (lf 647245) (lf 132507057823917) (lf 16644374648)) (node (lf 15100813471) (lf 14430134419) (lf 136905708208312) (lf 17047347326)) (node (lf 16040583343) (lf 51133398294557) (lf 3211535) (lf 16040583343))) (node (node (lf 1695919) (lf 17114325167) (lf 57181383196708) (lf 15301640199)) (node (lf 50031738724379) (lf 1679437) (lf 69826438324327) (lf 126456320278586)) (node (lf 1315075282931302404) (lf 990909030104334484) (lf 17114816747) (lf 1315075282931302404)) (node (lf 16174686377) (lf 123709890977949) (lf 3309861) (lf 16174686377)))) (node (node (node (lf 1335443) (lf 4228276247) (lf 53332690001951) (lf 3244363)) (node (lf 1812111379) (lf 1728707) (lf 62129454243941) (lf 125354526933016)) (node (lf 990879889489035404) (lf 1958095) (lf 132507124990160) (lf 16644595832)) (node (lf 58827831877675) (lf 136903762043033) (lf 69826438225983) (lf 58827831877675))) (node (node (lf 1237127) (lf 16711622809) (lf 9371950412022486253726) (lf 3342687)) (node (lf 10537312403) (lf 98530627489893313900199942) (lf 15906726059) (lf 12483625018)) (node (lf 14966841503) (lf 1080978823360118928) (lf 2056371) (lf 14362992726)) (node (lf 7449485359) (lf 14832853203) (lf 3227907) (lf 7449485359))) (node (node (lf 647185) (lf 1564735) (lf 1013431976714764448) (lf 1597447)) (node (lf 17593863946260) (lf 876623) (lf 139104127590605) (lf 11543314476)) (node (lf 10805780625) (lf 51132995625029) (lf 8389615723) (lf 136353669906516)) (node (lf 1369121227842879504) (lf 53332555767837) (lf 3326223) (lf 1369121227842879504))) (node (node (lf 5435957261) (lf 1144019321196232862) (lf 1876164) (lf 16643981319)) (node (lf 102815008792731) (lf 414375151351136268) (lf 110621361578709332567638062) (lf 139650460008506)) (node (lf 10847144907794593103878) (lf 51682885648454) (lf 16846119099) (lf 10847144907794593103878)) (node (lf 1466419) (lf 139103322218709) (lf 3326247) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 4161159190) (lf 105784551419033653416149022) (lf 3211601)) (node (lf 10403094675) (lf 55531042054213) (lf 62129454243913) (lf 139648178307096)) (node (lf 6375596059) (lf 62128917192781) (lf 132506990543024) (lf 17047249022)) (node (lf 102816082649251) (lf 1117015867454570708) (lf 69826371108926) (lf 102816082649251))) (node (node (lf 40133852209157) (lf 4501275802401721630746) (lf 436900847076114464) (lf 3342703)) (node (lf 14295474325) (lf 1035941177349128326) (lf 132507057873125) (lf 1376335)) (node (lf 18143888220177) (lf 5704933395) (lf 16712130791) (lf 15436734566)) (node (lf 7449600047) (lf 14698569883) (lf 3293443) (lf 7449600047))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 6913040483) (lf 1105992)) (node (lf 88520954912905) (lf 1679555) (lf 9298240007368015970476) (lf 12482797626)) (node (lf 1335331) (lf 414377900465750036) (lf 8523833435) (lf 138552827412566)) (node (lf 132503030849705) (lf 68725718556749) (lf 3195163) (lf 132503030849705))) (node (node (lf 3288604689) (lf 12752191664) (lf 61029942616103) (lf 17046683655)) (node (lf 981871590655615122) (lf 14832738501) (lf 132507192058031) (lf 1695939)) (node (lf 783718705347707014) (lf 122610110881991) (lf 68727664771132) (lf 783718705347707014)) (node (lf 3959840803) (lf 139103322218653) (lf 3277117) (lf 3959840803)))) (node (node (node (lf 4630814725) (lf 1515689) (lf 140202833862871) (lf 3342675)) (node (lf 15944596496403) (lf 55531042021381) (lf 66527500738633) (lf 10469629980)) (node (lf 10805829787) (lf 62127843385361) (lf 811091) (lf 15301640264)) (node (lf 1417261) (lf 1794139) (lf 1148555360443678910) (lf 1417261))) (node (node (lf 83572548509830) (lf 1126004372998078618) (lf 123710025212121) (lf 10200743943)) (node (lf 47830433718291) (lf 468418346611163204) (lf 130307900350637) (lf 15033761888)) (node (lf 10625473221738958618640) (lf 14430150867) (lf 1144050661371723990) (lf 16644694136)) (node (lf 11745452199) (lf 53332555817045) (lf 3211529) (lf 11745452199))) (node (node (lf 1302663) (lf 11732696719070832476190) (lf 1876069) (lf 14228185172)) (node (lf 7969822190145161576584) (lf 1794243) (lf 69826572574827) (lf 13893058618)) (node (lf 11476983971) (lf 119311307415701) (lf 17114833147) (lf 136355548954736)) (node (lf 11879686289) (lf 105181121531399715726917660) (lf 3277089) (lf 11879686289))) (node (node (lf 10805715085) (lf 12349472928) (lf 495453140528414758) (lf 102264782405656)) (node (lf 51131384602653) (lf 14832738445) (lf 9372026984762365821102) (lf 14362894422)) (node (lf 101166882300070) (lf 9076770979996205891734) (lf 139105000063196) (lf 101166882300070)) (node (lf 1466515) (lf 9298167940976811344076) (lf 3178821) (lf 1466515))))) (node (node (node (node (lf 9518817198302440767492) (lf 12349489300) (lf 53332690034775) (lf 3342663)) (node (lf 14027071633) (lf 811075) (lf 130857387475110) (lf 13892780056)) (node (lf 720662262378037388) (lf 1712335) (lf 132507192107185) (lf 15436636262)) (node (lf 32438747504683) (lf 119311441764505) (lf 2089087) (lf 32438747504683))) (node (node (lf 319495) (lf 16711622809) (lf 9371954918371161194702) (lf 3277151)) (node (lf 46730922074117) (lf 125358017388738) (lf 549499634860179498) (lf 138548935098396)) (node (lf 14966579355) (lf 132505178579089) (lf 2023635) (lf 14227767375)) (node (lf 96768634470540) (lf 6107586587) (lf 3162371) (lf 96768634470540))) (node (node (lf 112711552966797) (lf 68723570860061) (lf 123709890961617) (lf 11543830572)) (node (lf 5838725143) (lf 745549) (lf 139104396091597) (lf 16912810108)) (node (lf 10805813401) (lf 14698569875) (lf 16711876792) (lf 117661971955796)) (node (lf 1450033) (lf 68725718605853) (lf 3244303) (lf 1450033))) (node (node (lf 927837191354318982) (lf 17114325151) (lf 15839568068) (lf 15301927012)) (node (lf 10404224882845128286226) (lf 5436448837) (lf 61030076833839) (lf 131953878499386)) (node (lf 1368103) (lf 990910679573102740) (lf 17114816731) (lf 1368103)) (node (lf 132503030800529) (lf 139103053766869) (lf 3211559) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 3422871575) (lf 69825498701855) (lf 3260747)) (node (lf 1812127763) (lf 1613893) (lf 66527500755045) (lf 131951596797976)) (node (lf 4228128799) (lf 1712209) (lf 132507124990128) (lf 16912449603)) (node (lf 102816082665643) (lf 136904298930389) (lf 69827176546398) (lf 102816082665643))) (node (node (lf 1368199) (lf 1531963) (lf 1843297) (lf 3211631)) (node (lf 14295408787) (lf 98531217785703672605851654) (lf 16040943787) (lf 1376323)) (node (lf 1318945) (lf 1728595) (lf 1728691) (lf 15034081376)) (node (lf 7449468971) (lf 16846135515) (lf 3252619) (lf 7449468971))) (node (node (lf 385055) (lf 4228341807) (lf 1013431976714698912) (lf 1105987)) (node (lf 13745371906056) (lf 876635) (lf 130307497500845) (lf 116559775957036)) (node (lf 15100813465) (lf 50583239802948) (lf 8389615707) (lf 138552693194836)) (node (lf 11879702701) (lf 68725987057741) (lf 3178773) (lf 11879702701))) (node (node (lf 2214731785) (lf 12819308721) (lf 15839568068) (lf 16644104312)) (node (lf 102814874558611) (lf 14832771277) (lf 132507192090855) (lf 589891)) (node (lf 127004935774371) (lf 51682885648406) (lf 2072701) (lf 127004935774371)) (node (lf 483379) (lf 123709890928797) (lf 3178801) (lf 483379)))) (node (node (node (lf 4630585349) (lf 3355754518) (lf 105785658228184424664121374) (lf 3342673)) (node (lf 10403111059) (lf 46734143692805) (lf 66527500755017) (lf 11275567132)) (node (lf 6375596055) (lf 53331750395921) (lf 1007715) (lf 647240)) (node (lf 129205167055019) (lf 1117012018962530456) (lf 140204310388927) (lf 129205167055019))) (node (node (lf 40133852274697) (lf 4501284809600976371738) (lf 53332622934048) (lf 3252619)) (node (lf 954848893111279762) (lf 44535120453701) (lf 139104396091627) (lf 1695912)) (node (lf 53328528777241) (lf 6107619411) (lf 17114783975) (lf 16107044943)) (node (lf 11879702695) (lf 16846119067) (lf 3326211) (lf 11879702695))) (node (node (lf 1187975) (lf 69823216705567) (lf 7181475939) (lf 1105999)) (node (lf 6789122479188201341064) (lf 1794253) (lf 9298226494919463764140) (lf 13087752250)) (node (lf 2617548835) (lf 50583239688212) (lf 8523833403) (lf 131956697071716)) (node (lf 16174686383) (lf 51132995575837) (lf 3244315) (lf 16174686383))) (node (node (lf 5436088337) (lf 12752191648) (lf 61029808365639) (lf 17046757502)) (node (lf 981886983952621714) (lf 15906480325) (lf 140203907735727) (lf 14227767363)) (node (lf 1035923583015338118) (lf 9076798002144061571270) (lf 68727664771132) (lf 1035923583015338118)) (node (lf 3959840787) (lf 139103053717709) (lf 3277119) (lf 3959840787)))) (node (node (node (lf 2508919334607006007301) (lf 1515673) (lf 123710025162911) (lf 3277149)) (node (lf 46730922074131) (lf 97926090784102505085681668) (lf 66528037642313) (lf 13892812828)) (node (lf 12819112095) (lf 62128917192721) (lf 811059) (lf 16107044936)) (node (lf 24741897609229) (lf 6376104027) (lf 1148555360443547838) (lf 24741897609229))) (node (node (lf 24740957921293) (lf 1126004372998013082) (lf 123710025212113) (lf 10201653272)) (node (lf 2080579607) (lf 360328107062231048) (lf 139104127639725) (lf 15302197348)) (node (lf 10625756950164884652048) (lf 14698586323) (lf 2039929) (lf 16912449615)) (node (lf 12819226795) (lf 68725987057755) (lf 3227913) (lf 12819226795))) (node (node (lf 1433735) (lf 12819325103) (lf 57181383442500) (lf 14362001415)) (node (lf 7969822190145161560200) (lf 1925315) (lf 69826572574823) (lf 116560715481146)) (node (lf 12013854883) (lf 990910679573217476) (lf 16980599019) (lf 138554572243056)) (node (lf 16174686381) (lf 105181121517887267174711324) (lf 3326241) (lf 16174686381))) (node (node (lf 10805715081) (lf 1597507) (lf 468430992672604198) (lf 10201096216)) (node (lf 51131384569877) (lf 663631) (lf 1974385) (lf 15033983072)) (node (lf 101166412513416) (lf 9076798002144061472918) (lf 16980590828) (lf 101166412513416)) (node (lf 12550824099) (lf 8265136760400524181660) (lf 3195205) (lf 12550824099))))) (node (node (node (node (lf 1204359) (lf 1458324) (lf 69825498701915) (lf 3162443)) (node (lf 14027202705) (lf 1614019) (lf 135255433986214) (lf 116558433779736)) (node (lf 990879889489084564) (lf 1695943) (lf 132507191877809) (lf 16107724912)) (node (lf 58827026571307) (lf 136904298930391) (lf 69827243663455) (lf 58827026571307))) (node (node (lf 581639) (lf 12416524441) (lf 8265145767599913156766) (lf 3293535)) (node (lf 10182981046450943836164) (lf 1630279) (lf 16040960235) (lf 139648446742556)) (node (lf 12819095703) (lf 132506252353681) (lf 2023603) (lf 14228774996)) (node (lf 129754184655018) (lf 4501428942933745877018) (lf 3187075) (lf 129754184655018))) (node (node (lf 112160656195725) (lf 68723570745373) (lf 123709890896033) (lf 12482723847)) (node (lf 711652314142883974) (lf 876621) (lf 139104396091565) (lf 17047027838)) (node (lf 10805813393) (lf 8043744303020015894674) (lf 2056315) (lf 125358553464916)) (node (lf 62125695688749) (lf 53332555767885) (lf 3260687) (lf 62125695688749))) (node (node (lf 1187857) (lf 140200551866543) (lf 1933541) (lf 15436144742)) (node (lf 10404368998033204142098) (lf 6241787981) (lf 69826438324271) (lf 136351925076026)) (node (lf 6912532515) (lf 1761367) (lf 17114816699) (lf 6912532515)) (node (lf 16174686353) (lf 139103053766813) (lf 3227943) (lf 16174686353)))) (node (node (node (lf 1597603) (lf 4228177943) (lf 69825364451415) (lf 3342667)) (node (lf 3025491222364862709779) (lf 46734412161093) (lf 57731273498697) (lf 136349643374616)) (node (lf 6375612447) (lf 53331750395977) (lf 1085498367919390896) (lf 16913031292)) (node (lf 102815948431523) (lf 123709622493337) (lf 69827176546366) (lf 102815948431523))) (node (node (lf 1630343) (lf 4501284810151336230954) (lf 53332690051105) (lf 3244399)) (node (lf 10537345173) (lf 98531217821735768159698950) (lf 16846250155) (lf 1597608)) (node (lf 18144022470681) (lf 5839167571) (lf 137455463973042) (lf 15301640271)) (node (lf 4228243495) (lf 14832853147) (lf 3260675) (lf 4228243495))) (node (node (lf 647199) (lf 4228341791) (lf 1013431976446263456) (lf 1597575)) (node (lf 17593863946248) (lf 12175328519692063703106) (lf 139104127393965) (lf 125355869110316)) (node (lf 15100813457) (lf 50583239802900) (lf 8389615675) (lf 139652204838996)) (node (lf 132503030849709) (lf 53332555702301) (lf 3277077) (lf 132503030849709))) (node (node (lf 3288473609) (lf 12819308705) (lf 1892455) (lf 16912449543)) (node (lf 120409073885339) (lf 15906513101) (lf 140203907735787) (lf 1597512)) (node (lf 127005338443943) (lf 47834259308566) (lf 8389607516) (lf 127005338443943)) (node (lf 417827) (lf 139103322218701) (lf 3195197) (lf 417827)))) (node (node (node (lf 2483200005) (lf 4161060886) (lf 105785658223678075989245982) (lf 3227987)) (node (lf 14161240211) (lf 55530236715013) (lf 66528037642341) (lf 102265050841116)) (node (lf 6375858207) (lf 62128917192777) (lf 1007699) (lf 14227767368)) (node (lf 1053937981860438178) (lf 1117015867454570648) (lf 140203773386943) (lf 1053937981860438178))) (node (node (lf 9739988966106397196292) (lf 855786745484361882) (lf 53332622835744) (lf 3187075)) (node (lf 1237015) (lf 40136939708425) (lf 132507057873069) (lf 14228455508)) (node (lf 53328528777233) (lf 5839151123) (lf 17114783959) (lf 16107823216)) (node (lf 12819243183) (lf 9224371956933029675162) (lf 3350935) (lf 12819243183))) (node (node (lf 1302673) (lf 8523341871) (lf 6778806307) (lf 1695879)) (node (lf 7969822190145161576596) (lf 1925325) (lf 1957999) (lf 12482838586)) (node (lf 2885984291) (lf 121510330785941) (lf 8255266875) (lf 138553766936676)) (node (lf 11879686313) (lf 68725718556701) (lf 3277083) (lf 11879686313))) (node (node (lf 5436219409) (lf 12752126112) (lf 61029808136231) (lf 85772107743256)) (node (lf 1286173) (lf 13758931085) (lf 140203773485287) (lf 14228676692)) (node (lf 101716705222823) (lf 8191327264458147414166) (lf 8389361724) (lf 101716705222823)) (node (lf 1532083) (lf 139103053717661) (lf 3326271) (lf 1532083)))) (node (node (node (lf 1105927) (lf 2039993) (lf 140202833862815) (lf 3162463)) (node (lf 46731190509587) (lf 97926681079912863791333380) (lf 1925227) (lf 116558702215196)) (node (lf 14966595743) (lf 101553310987325458780586000) (lf 679987) (lf 16643981384)) (node (lf 33538393350181) (lf 6241869851) (lf 1148555359906676926) (lf 33538393350181))) (node (node (lf 24740957888517) (lf 1126002723126591642) (lf 123710025212065) (lf 10470088732)) (node (lf 47830836387863) (lf 468418346611163144) (lf 139104396091621) (lf 15436415078)) (node (lf 10805829789) (lf 14295916691) (lf 16712122552) (lf 16913129596)) (node (lf 16040452267) (lf 53332555816989) (lf 3326217) (lf 16040452267))) (node (node (lf 1433759) (lf 12819325087) (lf 57181383442468) (lf 14362402902)) (node (lf 32437673631771) (lf 1925339) (lf 62129856897071) (lf 117660227125306)) (node (lf 55528357404707) (lf 990910679573217428) (lf 16980599003) (lf 138555109113976)) (node (lf 132503030833297) (lf 123709890978005) (lf 3178789) (lf 132503030833297))) (node (node (lf 11879456905) (lf 565315) (lf 495453140528185382) (lf 13087473688)) (node (lf 3394471143134332141588) (lf 647239) (lf 62129789796432) (lf 15301640259)) (node (lf 828759099802173576) (lf 9076798001593970114710) (lf 16980590812) (lf 828759099802173576)) (node (lf 12550824083) (lf 9298167940976811278492) (lf 3227973) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10e23b1c5270401 0x84a3b2c313079e 0x11ea3b3c36d0a3e 0x17b226fc16909be) (w 0x16d22f6c5c10c6e 0x15c22dac0050b6e 0x52c13d47698a9e 0x16ac31a860a8ed7)) (q (w 0x81a3b6c005059e 0x12fc233476f8132 0x1dce17984648ee3 0x16aa3bac34106fd) (w 0x16b600285ab8b5a 0x14c2d486390b85 0x88c29f4777800a 0x1dee03e81808ef3))) (q (q (w 0x8123bec21b04e5 0x130c233477f8162 0x1e0e10f853e8f03 0x5d23c2c1dd04ed) (w 0x16dc2e5478782b6 0x172e30285b780a6 0x15da3c4c2210411 0x2cc103478b8772)) (q (w 0x170431b85b88f1b 0xd3a2dcc0530072 0x15ca3c7c32f07ae 0xcec1ba479187ae) (w 0x1e560fc80108f27 0x2560908095018d 0x14ba090c0ad040d 0x2b410147978ac2)))) (q (q (q (w 0x1e54100479983f6 0x1e6e19d837a8f2b 0xe4611283910a85 0x15f22a1c5330a7d) (w 0xfb41af479d8ab6 0x12ee25d84668f3f 0x1e8610285270a7d 0xb3c2e186390c11)) (q (w 0x9442c847a380a6 0x1e9e0fc82008f4b 0x1e5632986ef0f29 0x81a3d4c12501e5) (w 0xbcc2c147ab83f2 0x1512236c4cb08da 0x14dc2cc47ad8446 0x1ec60f1850c8f5f))) (q (q (w 0x423d9c52b0401 0x19236ac6d50c92 0x423dac65b0e4e 0x7dc10046f78dee) (w 0x75c10d81788f6f 0x1eee05482028f73 0x18e42e947bd83f6 0x1efe1e583548ba7)) (q (w 0x1ba23e0c33d06bd 0x1923e1c2470482 0x47403247c583a2 0x97c03241b7836e) (w 0x1f260eb81808f8f 0x15ca3e5c5230475 0x15242b847cd8a9e 0xbd4179857a8f9f))))) (q (q (q (q (w 0x76426385128fa3 0x5fe0e9817e83b3 0x1f4e131826500c9 0x16423eac0b30409) (w 0x9743e347d78812 0x8fe0c7823e8f8f 0x1f6620d85370b39 0x13fa3edc609059d)) (q (w 0x86c3e447dd89ba 0x1f7e12882128f93 0x8ba3f0c5190b21 0xcbc1b647e38aaa) (w 0x4941d884288fcb 0x1fa6250845c8fcf 0x117a3f5c31d0a05 0x181c16747ed88a6))) (q (q (w 0x6e403245a78b4e 0x75403241b98106 0x74c032460783ce 0x1fbe276848083a7) (w 0x1923f8c2a106b9 0x17d208fc11f0106 0x1eda2fac5c70c62 0x89c13c47f3843a)) (q (w 0x24c1d780f284f3 0xd661ac82a28127 0x1fd601180250429 0x6623fbc51508bd) (w 0x18320adc1bb02b6 0x1c8a0ccc2cf0b62 0x78c28945b18526 0x1c8e14983548c1b)))) (q (q (q (w 0x1c8a3fcc4030865 0x126423147238796 0x10bc06547fb8526 0x1ffe17d81a88ffb) (w 0xb3a400c45308b9 0x86c3d9460b8c16 0x10e2401c55b0d8e 0xc5c1604805862e)) (q (w 0x202610d8200900f 0x160a405c32f069d 0x14fa406c2ef05da 0x304109480f8a46) (w 0x204e22984789023 0x14a40ac21f0401 0xd6c23545c38b86 0x206609a8438902f))) (q (q (w 0x72e0e585ed00a5 0x17b60ed81cd00c9 0x200240dc2a908f9 0x2e43bb48018526) (w 0x145c1a7481d817a 0x20861e4834e903f 0xd82411c29306a1 0x81a1b0c2050a5a)) (q (w 0xc6415f48258a5a 0x20a60fb8206904f 0x822307c60f059d 0xf442b9482b8436) (w 0xea417c54f105b 0x9ca069c07d01a6 0x13c4240483183ae 0x18d42de48338a6a)))))) (q (q (q (q (q (w 0x17fe31a85fe8b7b 0x169631b85a50009 0xdaa41ac5490b21 0x65a202c335080a) (w 0x19240324837895a 0x20e62a485728c93 0xd3241dc32f06dd 0xc14288483d8a2e)) (q (w 0x148c2cf483f8616 0x7843e2459f8b42 0x1f1629485988b43 0x9ea420c32f0699) (w 0x3dc2004843844e 0x211613082768803 0x1baa423c24b04ed 0x92c41a86750f8e))) (q (q (w 0x212e264850e9093 0x21361d683af0475 0x8de11e852b046d 0x14a11ec6310b8d) (w 0x8422e3c25b0bea 0x14941be45f582ca 0xc14227437786ee 0x13dc2cd437d8612)) (q (w 0x170431b85d8909f 0x214e029813b10a3 0x122242ac49b0d61 0x100c1bb48578a72) (w 0xad41b548598cbe 0x2144029485b8862 0x7f441b859a90a3 0x3ac11b823b0a4e)))) (q (q (q (w 0x159c13081d50c0e 0x104420787a290bb 0x217e130859e881f 0x14ba430c0f30475) (w 0x2174422415d82ba 0xbb417c850e90bb 0x218e2a4856e85db 0x21962b481910471)) (q (w 0x18b2324c6db0c91 0xb3c27486090c72 0x142d585d4859f 0x15a411c45ab81ce) (w 0x18260c782388bab 0x73e0ef81cf00c9 0x6da316c4030b21 0xf242b740838106))) (q (q (w 0x16a62d48004836f 0xdb211ec23d00a5 0x21a619788678182 0x1b5a435c81f0ae5) (w 0x252371c6e3092a 0xc243f340958056 0x24e08180928fcf 0x20da069c02901a5)) (q (w 0xa241594103837e 0xac614482b08567 0x109a212c3090849 0xc2421544278612) (w 0x13ee18584fa8857 0xd1a152c2870549 0xc2421443478516 0x5d601681748853))))) (q (q (q (q (w 0x13e20b9c02d02e5 0x6ec3c344f98616 0x31e01580c68377 0xcaa194c3050651) (w 0xa401d432b860a 0xa8e14382a28077 0x6e208fc309023d 0xbf418f41b98616)) (q (w 0xaae01382aa863f 0xaba156c0270559 0x8401b42af804e 0xe60108038806f) (w 0x105214ec27f0539 0xc0420944158602 0x105e18084168827 0xa7a274c30309d1))) (q (q (w 0xbf4190429f84fe 0x13ae18184ea8643 0x5aa19cc2830671 0x7b43ef416b804a) (w 0x1f7e24687ec8f0f 0x21121acc28706b1 0x842dc47ed83ba 0xb3e18182ce8b73)) (q (w 0x217240ec0231039 0x16bc00247ed8fda 0x162d980048b5f 0x14a2d9c5c500a5) (w 0x172402945c18b82 0x171630c833880a7 0xce22e4c61b0671 0x18dc30f43398c2e)))) (q (q (q (w 0x174631b85d08c2f 0x17ba2e0c6370b81 0x18e42fe45ef8c72 0x16a631c85a88bfb) (w 0x180a30cc6390fb5 0x18d42f046038c6a 0x179e31a85e68bc3 0x16ba19cc6350671)) (q (w 0x18a431345af8c62 0x1631480048c37 0x16fa029c62900a5 0x17e42ee45bf8bf2) (w 0x17ae2fc85ea8bbb 0x422fbc5f90bed 0xb4c0084287850e 0xa2e145801085a7))) (q (q (w 0x4216ec2dd0021 0xa24008427d84fa 0xb6e16d80108513 0x422fcc64b0021) (w 0x1bcc008461f8de2 0x18a637780108c4f 0x42318c6c90021 0x1c4c00846358d5e)) (q (w 0x18e638080108c6f 0x42325c6990021 0x1bec00846998e0a 0x1b2638580108d5f) (w 0x4233fc67f0021 0x1bf400846ef8e1e 0x4638380108de3 0xb82006c00d05c1))))))) (q (q (q (q (q (q (w 0x193c170400f801e 0xaae14082aa85c3 0xaba156c2810559 0xbfc15542af8502) (w 0xab617f82ac8557 0x189a157c2ff055d 0xc1c15946278cae 0xac618382b08567)) (q (w 0x9f20ddc02d0375 0xbc144427d8c9a 0x17e600f85f88513 0xb8230fc6550c3d) (w 0x194c31442e18cae 0x18c632286308c53 0x18da31ac6430c69 0x199431c46378cea))) (q (q (w 0x18fe31f864a8c73 0x1aba322c6670d31 0x196c37b464b8cbe 0x195e33686c88c9f) (w 0x1bba32dc63d0cfd 0x1984378467f8ce2 0x4633480108cc3 0x193a34cc28706c5)) (q (w 0x3ac11b46af801a 0x1482364c7c700ca 0x149c3e546ef88ae 0x7340ed86c88de3) (w 0x1b262b38238839b 0x1bce17c82f506c5 0xb6a37bc2f706c5 0xaca37dc1ff03fa)))) (q (q (q (w 0x1bf61bb83790a72 0x1c060ff88650019 0x1c160c785d5001d 0xd7a13cc1d704f1) (w 0x15c0f447078a52 0x87c407857e83d3 0x1c3e17a82a28e17 0xaba389c46b08ce)) (q (w 0x15fa2e5c2ff0b96 0xa541aa47cb8a46 0x2dc31686fc852b 0x1dde0c287768fb7) (w 0x203e007800d0cad 0x1aba41bc8030afd 0x3436a46af801e 0x3432d4845801e))) (q (q (w 0x7ec100485d801e 0x21b63d386d510cb 0x203a437c21f0a89 0x160c2ae855f099e) (w 0x7e429748718afe 0x21d626b848290e7 0x1e1a43bc3130f45 0x2ac1014879816e)) (q (w 0x7e433f487b83f6 0x21fe055865690fb 0x81a440c0990411 0x2642bf88838a56) (w 0x221e199834e910b 0x23a444c00d0c71 0x14ba047c3330172 0x10343d1488b8682))))) (q (q (q (q (w 0x21c4368488d880e 0x131c2c148718e76 0x22462af857e911f 0x160c25a84c5101e) (w 0x180c15648938e76 0x13742c748958b66 0x226615382ba912f 0x223244dc4db0c31)) (q (w 0x225a44ec319061e 0x15543eb489f8aaa 0x28c1e5834e9143 0x229625384f89147) (w 0x229e01180210199 0x22a6006800f0021 0x342119c0e10465 0x9542c840318062))) (q (q (w 0x22ae26d850084ab 0x22b619883bb069d 0x1632457c45508bd 0x3431a48b189ba) (w 0x7ec31a48b3801e 0x22de0fd8206916b 0x22ca45cc7ab0c6a 0xa6430c48b38d6a)) (q (w 0x163a45dc8af08c6 0x155412988bd89c2 0x1404189889a917f 0x103412a489b8a06) (w 0xa1429042558aaa 0xc042c648c18506 0x2342d548c38606 0x16ae428813c811b)))) (q (q (q (w 0x436086810f0b21 0xe9a046c3a30119 0x43e19883bb080e 0x2146198839d069d) (w 0x2316141827f06a1 0xe9a463c8510825 0xcc407183c310a2 0x232e2d485e49193)) (q (w 0xf6e0cc861d07b5 0x23361a782e906a1 0x233e0f986ef053d 0xd52468c28b0a5d) (w 0x33a469c2e705ca 0x230246ac0230042 0x2ac32d48c183da 0xf6e46683da91af))) (q (q (w 0x140c44d831d0b85 0x233609b84389137 0x1a142ae855f10b9 0x236605586d490bb) (w 0x236e12c82570b85 0x222246ec16508f5 0x1d5439884c5001e 0x132c39b88a88e63)) (q (w 0xc8c2264889897e 0x1cc644487309153 0x1aba46fc4bf0af5 0x3433f46af8e4e) (w 0x84a470c73f001e 0x238e05e81ed049e 0x113243ec1fb10f9 0x136423c48e58836)))))) (q (q (q (q (q (w 0x23a6128858e91cf 0x131425a855f1165 0x1e8a475c5830afe 0x23b639786ff0cc6) (w 0x23be17e830309fd 0xd32478c2510421 0x10c2479c28304fe 0x15ba47ac2fd0602)) (q (w 0x2ac33048f787a6 0x136c2c746a18d42 0x139e273858e91f3 0xd3247dc1ed0a41) (w 0x7e400848fd8662 0x94411a401183f6 0x24060fc865a91ff 0x240e0fd81f90da9))) (q (q (w 0x241608680bd0195 0x186446d88bd0f45 0x182c22b85ac917b 0x13bc2b18598920f) (w 0x242e22a845c9213 0xbf417f82bb0e29 0x153c1228790921b 0x7d41998520921f)) (q (w 0x1bbe0f986ee9223 0x15ca489c0ab0c9d 0x15c22b9c54f0792 0x7ec29749158486) (w 0x12cc4224345868a 0x9342d949178982 0x944450424d849e 0x7ec0fc8656849f)))) (q (q (q (w 0x246605582069143 0x246e22e851b0699 0x163248ec1dd04f5 0x87c436491f8812) (w 0x248e05888289243 0x77e0ef83251095 0x212e14e85fd0b75 0x24960f781f10b51)) (q (w 0x1502493c5190b1d 0x7940e94929843e 0x7fc076823a83a7 0x7960fe860881db) (w 0xa1a304c3f51089 0x8141b081fb03f2 0x12e426588449257 0x88c3d0492d8db6))) (q (q (w 0x24be09a80ca8f43 0x182636d83e50c11 0x1822498c4df1039 0x24ce2be85830aba) (w 0x200249ac0ad0da9 0x78413d4801891e 0x211249cc147126f 0x12d426286091122)) (q (w 0x15fa304c6db1266 0x11e2499c55f07ca 0xcbc1b5493b8552 0xdb249fc2a9127b) (w 0x250606088110a3e 0x11e243bc31d10ed 0xa4415d49438a36 0x251e2a987a2928b))))) (q (q (q (q (w 0x225c2c985511119 0xcec1ae494989ba 0x251e2a889469297 0x4a4048c091018d) (w 0x10da4a6c37b06ea 0x2c41b0494f862e 0x254628a856e86c3 0x122e24584dd1025)) (q (w 0x204e24982a9057d 0x254e18b84930fb9 0x1e8a410c32f1041 0x23724aac4e109b6) (w 0x254422e48dd89ae 0x256618b843092af 0x9c21c5c38b0a89 0x20aa2a2c24b025a))) (q (q (w 0x2942d4495b8132 0x1e7a4aec0cd013a 0xaa441d479f8166 0x147c1b7483b8182) (w 0xdbc28f821492bf 0x31a4b0c0c10552 0x188420a49638252 0x259e154837092cb)) (q (w 0x245a4b4c5330ef1 0x1b421b49178db6 0x1c4281496b80e2 0x86c436406f80de) (w 0x25b617b82a290db 0x5ea4b7c13f00c9 0x25ba4b8c1e30436 0x13142c0496f828e)))) (q (q (q (w 0x17ec14e497387f2 0x101c21849758b4a 0xee42c14977877e 0x241e22a890692f3) (w 0xefe1df84070869 0x11724bdc51d08bd 0xd461a8897d8a36 0x1dd24bfc81f0add)) (q (w 0x192c144802b0a6e 0x904118477585b6 0x7ec10e87ba9303 0x14dc3e2837e8f77) (w 0x1f1618383090616 0x222e2b285371115 0x260e2b0856b11c1 0xcb428b862d076d))) (q (q (w 0x26161e4897e8c5b 0x1cec26284b5101d 0x12e4265880e930f 0x129c23349898e76) (w 0x26360fb823a9317 0x1fe0bd807f02f9 0x263e20c85650b39 0x8660f682510431)) (q (w 0x264618583090b31 0x236c2e1840d0b21 0x98c27a859a91b7 0xd7405682869327) (w 0x94444f499586be 0x26362b0898c932f 0x10e24ccc549112d 0x12924cdc13507a2)))))))) (q (q (q (q (q (q (q (w 0x15242c6499d8316 0x2060408180933f 0x1db24d0c03b02f9 0x206a4d1c291052e) (w 0x268240dc48f08a6 0x28c391407f80fe 0x119c1ad870e9343 0xd6e3d687a108d6)) (q (w 0x15f2158c02f0561 0x71c280470f8972 0x250e4a1836e8f43 0x18da4d2c4930552) (w 0x26a643d89a78f4e 0x1d0c007800d0c6d 0x1d8c11186c69357 0x124c15d45318a62))) (q (q (w 0x3044974493862e 0x26b625e857c925f 0x239a4d7c4b308cd 0x16d4302860f0556) (w 0x1b9a473c3310666 0xbc15946e79242 0x240e0fb89028567 0x1b9a4c1c5691305)) (q (w 0x1cec40746e38dc6 0x211636d8844901f 0x235a444c4b91111 0x2cc48948d7815e) (w 0x26c625f84649227 0x43a2e5c0270b95 0x7ec48c410f8aa6 0x23e0f8808e9233)))) (q (q (q (w 0x20ba436c24310d9 0x7f4382482f848a 0x25d613f89748e0b 0x2322446c3011119) (w 0xc0420748c98ab2 0x21de17e8876881f 0x22724aac30312a9 0x9fc4d1489d8602)) (q (w 0x22f646188bc9347 0x26ce016802f0909 0x209a047c09d011d 0x13b42584827806a) (w 0x23820c8c191096e 0x21d2258c4c9096e 0x12cc470487582ca 0x7dc3c649b58982))) (q (q (w 0x26e60fc8202936f 0x218a4ddc4b50af9 0x12ac2ea49bd8772 0x9740ca82388bab) (w 0x6cc2c6425d8ad2 0xa4c1a849bf8b22 0x14324e1c49b1383 0x264a177c51105de)) (q (w 0xcb41a749938ace 0x1b2613086c8938b 0x8fa443c09d110d 0x3be077856b0df6) (w 0x15fa11fc1f70405 0x3a37dc57d05f2 0x1f1a4e3c4cf097a 0x11438280090086))))) (q (q (q (q (w 0x692021c00901de 0x240c78043039a 0x11605782088087 0x1132077c21b0f4d) (w 0x23c20e6c14907e6 0x2e410a470583da 0xc2c42f48f183e2 0x8ac1c549c98612)) (q (w 0xe2e4b887368457 0x5d24e5c7630a7d 0x18c18581f90902 0x27363b18201060e) (w 0xe2c4e68177107d 0x1eda0bbc6b50e6e 0x2c4415438b8436 0x20fe10f89ca8e6f))) (q (q (w 0x24521bec14d06f9 0xa4c23149158a9e 0x1f5c2a284349397 0xe143c949cd8812) (w 0x27461b4847c939f 0x86c3cc87a70c4d 0x8ec049820693a7 0x20e2049c1f700c2)) (q (w 0x1edc37349d5848e 0x7e40fd862693af 0x7dc3ea49d9902a 0x27762b0858093b7) (w 0x15fa4efc5171161 0x9c2049c5610126 0x8743bf49e1828a 0x279610e820093c7)))) (q (q (q (w 0x92c128859f0e85 0x215a4f3c3090616 0x8224f4c3070616 0x27b605789eb843a) (w 0xdaa4f7c3d90aed 0x1b416049f18552 0x21ee43d862693e7 0x58a2fac1ed0be9)) (q (w 0x1b6a002c0050bc6 0x274c35a45e38f6e 0x9142f149d38e4e 0xf5c35a821b1072) (w 0x21ea2f1c9d30d3a 0x86c2f1887b8f4e 0x86c43d45e38d6a 0x21ee487869d0d6a))) (q (q (w 0x1d0c43d89c90db5 0x2dc3e2487b8bc6 0x92c40882130e56 0x7b4184830b0b3e) (w 0x178c3a189c90db6 0x1a141c7837c8bc7 0xdf643d87270bc6 0x1c9c35a80b31055)) (q (w 0xe2c36d45e390f6 0x1cb435a869d105e 0xe621bec5e306fa 0xd0c19d80f3039a) (w 0xc2404a837706fe 0xc1c16c8061060a 0xdfa04ac37d0e7e 0x14b40ff81cd818e)))))) (q (q (q (q (q (w 0xc2416889830476 0xb461be830700c2 0xb660f689e70421 0x202204ac09505a1) (w 0x1cac060821503d6 0x1a1416c86db012a 0x2560b2853d0d6a 0xb4607787bb0c4d)) (q (w 0x1ad204ac6b5012a 0x227c3a142d185a2 0x27a429487330b46 0x84c39580b706fe) (w 0x279c16886851022 0xc1c184830b03da 0x1b6a04ac09502ee 0x2541be873f0126))) (q (q (w 0x25640486b48127 0x1a12049c0930a4e 0x7dc04a417785a2 0x24c2c2806304d6) (w 0xc74466406180c2 0x1cac408817680c7 0x264436d853703da 0x1843a1855b10be)) (q (w 0xc2418580930496 0x23a2030c37d0e7e 0x276439d40938aaa 0xb9c21b406180c2) (w 0x15a40c84095886a 0xf941fa880e82ef 0x19603080648323 0x181a168c0610f8d)))) (q (q (q (w 0x1840e742d980c2 0xb9e0308848839f 0x1f4a182c0610fd9 0x184041430780c2) (w 0x3e030800e8107 0x1c02184c0610bd9 0x184006430b80c2 0x74e03081d2801b)) (q (w 0x271a18ec06112dd 0x1842d0437d80c2 0x10e03080428b43 0x22ca030c96306e9) (w 0x1aba2d1c3e7097a 0x178e2bf84bd07ce 0x17b6015802f06f5 0x203a303c00f0c51))) (q (q (w 0x189e2bf86fb07ca 0x133615084cd08d1 0xb84006800f050d 0x3c32546858542) (w 0xd0c297469d801a 0x1ad6342846a8687 0x1b6e24e84970e35 0x1b6c3aa849b0e39)) (q (w 0x1c062b1852e8db7 0x1c9e1f383f9101d 0x167a395c4f70911 0x1cb612584d70806) (w 0x1432399c2b11065 0x1cee2858087810e 0x168e34a85a30d51 0x1cfe006800f0c71))))) (q (q (q (q (w 0x1a8a3a1c00d0cb5 0x50403247278e4e 0x159c07647c58296 0x1f1e2b1884e81db) (w 0xfd43a1c00f0e85 0x1fb605688d08fa7 0x195a424c5610af9 0xa8c4d8484f8152)) (q (w 0x16962d285cc90bf 0x217a17bc2f70549 0xbfc44a45cd85e6 0x21ee204893c90bf) (w 0x2256011802706e1 0xa0c37c840906d5 0x1e9c32748cd8502 0x1a66145869891d3))) (q (q (w 0x258e19b808906dd 0x10da4b7c30d0871 0x216c420498380ee 0xecc1a34991865e) (w 0x36601480d8868f 0x22c21d9c9df06d9 0x81a4e3c47b0a2a 0x149c10349c99142)) (q (w 0x14842c4847a93a7 0x277e1b3839293b3 0x8424a2c5cb1289 0x59424249e7924a) (w 0x1cc4c149e989ae 0x12f4006862880e7 0x152447b89549307 0x27de3d3863e93eb)))) (q (q (q (w 0x27e60118025042d 0x1aaa4fdc099047d 0x89410449fd9052 0x27fe26e8592844b) (w 0x2552500c4b50d5d 0x280e2c985910aa6 0x28164aa89470b1d 0x1264503c2930575)) (q (w 0x271e26e89c69413 0x18e2505c3e50d09 0x18d231cc1fb03f2 0x21e41bc4a0d83f2) (w 0x18cc18a85b690f3 0xc5643b84e9059e 0x892274c1fd0f2d 0xbd426842258162))) (q (q (w 0x15543ed87868c67 0xc0c18085928f2f 0x1e2605787888fb7 0x213e3d3884f0411) (w 0x283e3d387bd0c9d 0x1e2431f4a118442 0x1e2611087bd0f4e 0x82405480af13ed)) (q (w 0x284e110884e8153 0x252a50ac7bd0cfd 0x2c410442a5854a 0x17262da85c8942f) (w 0x19824f9c9f3086d 0x1ef431b4a198f7a 0x1baa50dc2210f4e 0x101c2c846eb8f6e))))))) (q (q (q (q (q (q (w 0x133c2c04a1d8aa6 0x1154252458187f2 0x287e4a387a312aa 0xf9c510c4b50e85) (w 0x25ce4b9857f0afa 0x26c2511c29906a9 0x33a2e6c8df0b9a 0x15842bf496b92d6)) (q (w 0xe42df8614944b 0x1c446982b90642 0x16fe1aa843901a2 0x13fa30ac1af08f5) (w 0x1e9c46b48d392aa 0x34400a85be91af 0x12541574a278f7e 0x8e215ec2bd0582))) (q (q (w 0x7ec3184a2983ee 0x10c05586349457 0x207a021c6950d52 0x2ac33f43db87b6) (w 0x1b3e38986ce945b 0x2d2351c87f0d45 0x21fe10081fb0692 0x163a517c4a1059d)) (q (w 0x19ea43ac70510ea 0x15a44304a318f6e 0x123438d486185be 0x1e563de87949467) (w 0x721a9c97d06a5 0x7601f81610066 0x20a24beca0d0401 0x18ac2094a0d8086)))) (q (q (q (w 0x28de0f88212946b 0x28e613f828508b9 0x566117815902d5 0x2892516ca2d0d49) (w 0xdf44c14a3b87e6 0x2d410349838d96 0x181e0068606947b 0x176251fc1ed1021)) (q (w 0x1de22e8c0e70ba2 0x35a111c2230ec6 0x145c1ed45d9815e 0x84a1edc5510aa6) (w 0x1ef44fb4779924a 0x235e46b823e924b 0x26d24fbc1f90f19 0x131c25849b5897e))) (q (q (w 0x1cae29a872a8963 0x15fa3e3c5350f8d 0x9c42f4a418ab6 0x168e17c85a290bf) (w 0xc52142c285120d 0xa5c00e43158606 0xf6e2a483da803b 0x272a3edc7db1409)) (q (w 0x28400e49078936 0x28619788e6803b 0x239e3618a130d1d 0xe9a1a9c29906a5) (w 0x1f8410943a78662 0x1c12089c1130222 0x5660f6855502b2 0xd1a468c00f11a1))))) (q (q (q (q (w 0x249c4084347812e 0x188c2de8038924f 0x1b4c2aa88c08b7b 0x9c012847c9183) (w 0x281624a8a329397 0x822509c0ad0cb5 0x131442e4a338166 0x29162b5800e9487)) (q (w 0x30449389e9042d 0x8040fc8912924f 0xcd41b549e98412 0x1e6431f4335873a) (w 0x257e4af8810948f 0xd9233fc7990cfd 0x8415f4a4985ee 0x3044af4021804e))) (q (q (w 0x257e22c8478804f 0x812525c4c108c9 0x15a42974817902e 0x195e0568656949b) (w 0x25023cfc3810f3d 0x3043c34a4f8812 0x5a40b3881c94a3 0x196a529c2110426)) (q (w 0x290c2c14a55800e 0xf0447e4a438afe 0x295e3db869691fb 0x296e1108a59808a) (w 0x1a5a52ec7b70db9 0x6243f148d991b2 0x152439e41f383e6 0xf041d34a5f9186)))) (q (q (q (w 0x19743d143a78a9a 0xec43d4465d8df2 0x1ea6051878e8df3 0x1972530c76f0195) (w 0xf1c511465d8e52 0x234600688d09447 0x2342531c32f1145 0x6fc27c48d185c2)) (q (w 0x129c46841bf895a 0x1192256c6fb0afa 0x22a2232c7d10996 0x166427788d107e2) (w 0x22a61ca844a8fa3 0x222439884b50ea9 0x1d5c40087208e63 0x1b2c26789828eab))) (q (q (w 0x234649787529113 0xfc61f883e305c1 0x1c0a4c1c76f12fd 0xa0413f86ed0926) (w 0x124e4dd86268503 0x292a313c3eb0afd 0x14c429f47038d0a 0x16042f1857c8a7f)) (q (w 0x178e26085128b03 0x1172525c9b70dd1 0xcec3cf42e985d2 0xaa424a847c8f3f) (w 0x2c41c780dc94cb 0x36601580d881bb 0x217a533c09b01a1 0x3161b6836b018a)))))) (q (q (q (q (q (w 0x29a616a82df09a9 0x29ae16a82df09a1 0x94c11781ad0b1d 0x94e1288796835b) (w 0x257a3cbc2d10ba9 0x26dc33b44d989b2 0x1f4e1f287d292bf 0x15fa536c0b30215)) (q (w 0x10241b847d38fa6 0x29c62a5856e94df 0xdc2539c2470aed 0x30401389430e5a) (w 0xa5605282948e5b 0x14821b9c3730561 0x3cc11b4a758a9e 0x37c070877694ef))) (q (q (w 0x1dde2aa82310fc6 0x9ec139814b05a1 0x124c2ae819094f3 0xf4453941919126) (w 0x25464a8845e8927 0x1cb2380c5350e01 0x1172396c4950552 0x7ec3224a7b8932)) (q (w 0x208604c88208c8b 0x9ca40cc3cb1031 0x14dc2cd4a7d83aa 0x2a0612387ce94ff) (w 0x169c20b825709cd 0xa7c2fd86170b82 0x1c405e801505ca 0x207c21a88190572)))) (q (q (q (w 0x34406587bf115a 0x1e8214fc3cb0146 0x191410042b992aa 0x159c3ec44e78f4e) (w 0x4bc06545fb84c2 0x86c35f412f817a 0x7dc36444e789ce 0x19161e888628c2f)) (q (w 0x15ba35fc5550f49 0xd7a3d2c54d077a 0xb423ecc33b070a 0x206613a827b03ce) (w 0x51c18e82d114f9 0x76c1684a7d9032 0x8ea541c27b04ea 0x7f600581fd0df2))) (q (q (w 0x8e411b81ff0df1 0x166c2ce81fd0206 0x27fc33a41fd8ace 0x7fe29c853709ce) (w 0x3624ffc9b30ccd 0x10d2542c0b1043a 0xbc015880b10b2 0x51404c863f0796)) (q (w 0x87406d80d9025a 0x193c33080290056 0x3660048007150a 0x216605e81310195) (w 0x1ff643480c10ff9 0xd7a542c5290afd 0x10bc1b6832d1226 0x1ff4065863f0f6a))))) (q (q (q (q (w 0x2400380c1125e 0xee402e805b00aa 0x2a1e12586f08ffb 0x1afc32485230c5a) (w 0x18b602d805500ba 0x11cc25f845d0cc9 0x19a4108851513ba 0x1f842c885930ce2)) (q (w 0x1924543883503fe 0x139c33a87e70d7e 0x252c29c8537051a 0x17402d80550f36) (w 0xbc01583770806 0x2a143e585ec83ff 0x7fc32783c90ce2 0xee400480070cc2))) (q (q (w 0x11ce2ce863683ff 0xd7c196836d0812 0x2400383c90f6a 0xee402e805b00aa) (w 0x277651286708f97 0x2400386610f96 0x109c125865f0772 0x1e1c23947cb80b6)) (q (w 0x26406087cb0daa 0x1c330865f0ffa 0x7fc02d84270496 0x11ce00480d914aa) (w 0x193c1e4857f0ce1 0xee423987c10f97 0x7fc32f87fd0132 0x1c33080d914aa)))) (q (q (q (w 0x102440144738012 0x193c1e488690ce2 0xee400480070e0e 0x19841e489dc8e0f) (w 0x27761dc8009000e 0x3cc33882611319 0x29c3e080f707a2 0x16bc2e789dd0f6a)) (q (w 0x18dc32480cf0026 0x7bc0f881ed085e 0x7c4088941149e 0x17402d80550c9a) (w 0x197c04c80c10772 0x4e00480070cc2 0x11cc292835f0f95 0x1ff404c87070026))) (q (q (w 0x19841dc81ff0cbe 0x2406c8a55000e 0x7fe10d86428027 0x1674217c5270406) (w 0x20ac32144738496 0x202c489863e8a4b 0x2640048007125e 0x25344e2864e8b9f)) (q (w 0x2401580070f36 0x18b2327c099005e 0x1f9c214834f0752 0x18fc29b89130cea) (w 0x100c21a81350c9e 0x2642e7865f06ee 0x198402d802f0056 0x2406c8a55000e))))))))) (q (q (q (q (q (q (q (q (w 0x1172009c5250026 0x25aa06cc7df0036 0xb403f44298272 0x802292c6430436) (w 0x14dc1bf45cf83fe 0x166429684ac8c5b 0x200c29b877506fe 0x2401580070c6e)) (q (w 0x27aa327c65f005e 0x1e6e29287078162 0xac057821d01a9 0x18fc057c1450052) (w 0x149600480070a4a 0xcb4197862d0cbd 0xdfa316c02f0056 0x277a3e0c537104a))) (q (q (w 0x4e3cd80130a7a 0x1e7421082f907f9 0x100c35f8637106e 0x1c017802b06fe) (w 0x4c32f47cb8012 0x240c41786710f96 0x3dc2e785270a5a 0x1c3cd86610a4a)) (q (w 0x1e1c36a40138012 0xee441b8a250a4b 0x28c3d4834f0ce2 0xcbc00480070182) (w 0x289413582748b9f 0xee433888370b0a 0x17402d834f0f1e 0x87406a8099065e)))) (q (q (q (w 0x4c0a680290056 0x121206ac5cf0c7a 0xa4c33386651316 0x194c017802d1076) (w 0x4c1dc83f11082 0x35431f80af14aa 0x22a21f8c009000e 0xd9c1a480130a7a)) (q (w 0x2452a88690806 0x18fc05783f10292 0x4c003800901aa 0x356178832a815f) (w 0x16b430c83d50529 0x231c25186230c42 0x1afc3f181f30172 0x7c12887870126))) (q (q (w 0x238c0f6864d0caa 0xbc612080a31192 0x1c31b841b0c9d 0x190a195c65f0012) (w 0xbc431883f18f72 0x240038a550ca6 0xcac216802d0052 0x4c057890f0ce2)) (q (w 0xbc41c4837685e3 0x19c419586bf0806 0x4c017802b121e 0x36a178c0af0cbe) (w 0xac1c4814d043a 0x3dc51e40db8052 0xbc44818349000e 0x4c057865f01b6))))) (q (q (q (q (w 0x5240ff827485e3 0x4c00380090c7e 0x78c321432b85e2 0xa3c15e45cf84ee) (w 0x128c068861900ea 0x39c3298235006a 0x189430185d3047a 0x21440d886230c42)) (q (w 0x94404988c70172 0x238c3c387050d7e 0x19341ed801f03da 0x18f6009842d0caa) (w 0xa3c30c84e313fd 0xd40688075057a 0x135c428864d0caa 0x188c30186210ca6))) (q (q (w 0x6c401989e6857b 0xaf409e823d01a2 0x1884312862b0bba 0xf6c2c7801f118e) (w 0x194c21686550c9a 0x19c441a89050026 0x19241958a3b0496 0x193432a83db0c7a)) (q (w 0x10b402e805b00aa 0x2bc32f80db14aa 0x24178863f0026 0x354472401f800e) (w 0x14a41dc81090fa2 0xdfc1a780f50a5a 0x14dc2fd862d0eea 0xac00f86370836)))) (q (q (q (w 0x197c02d8055005e 0x18fc0098149015e 0x7e003800905e2 0x1c31b841b0f81) (w 0x197c01780090056 0xbc016885681ab 0x227c2e7866881b7 0x24c26b80db09ce)) (q (w 0x1c36a826b04a2 0x161402e805b0012 0x7c04c80d51052 0x1c178863f0292) (w 0x4c057865f0012 0x192417386f0803f 0x19d431386710d7e 0x148c29b84030df2))) (q (q (w 0xcec1c085ed06ee 0xbc01580070f3e 0x16c00f87b50026 0x143a015c05500ba) (w 0x19a419184c903ba 0xb840cb84e71162 0x8ec257856b0912 0xb400482370de2)) (q (w 0x29b2057c05d005e 0xfb40a489130dee 0xed42b480f305c2 0x1ed400480070a52) (w 0x35602a805d00b6 0xcf429789b30a75 0x2bc06a89b701e6 0x240c173858d09ae)))))) (q (q (q (q (q (w 0x19d435f85490c92 0x1ed4009853d000e 0x15402e805b003e 0xfc40cb40af8056) (w 0x240c130861710c2 0x15401680290c92 0x1c004805d00b6 0x2954396865281ab)) (q (w 0xac32f8009029a 0x92c40840db8026 0x7fc06e827514aa 0x1ed4014800901b6) (w 0x15402e805b003e 0x36e009802b0cbe 0x3760a6821d01b9 0x4262a782450ae1))) (q (q (w 0x2bc003863f01aa 0x1cac34240d58012 0x10bc33382f7131e 0x244c53680db06c6) (w 0xb406a83ed0292 0x92c19680af005e 0x3041b6851f0ece 0x7c3da80dd14aa)) (q (w 0x4c02a805d00b6 0xac32f80090052 0xa401683f0805f 0x18fc2b882470c62) (w 0x18aa057c0070012 0x6bc20a825b0bee 0xe844088215022e 0x42405785190a92)))) (q (q (q (w 0x30421680070c7e 0x7c3da80dd14aa 0x4c02a805d00b6 0xac32f80090052) (w 0x26dc32440af805e 0x16c00f87b5015e 0x11ca06ac05500ba 0x3d440886370aca)) (q (w 0x35411681ed0f0e 0xfb40a48913020e 0x1c0178403015e 0x1ed406e8a550182) (w 0x15402e805b003e 0x197c00480290026 0x1494401402f8056 0x19c41f58627144a))) (q (q (w 0x37452a80c1005e 0x4c0148009000e 0x17402d801f0f6a 0x4e015865f00aa) (w 0x4c336822902f9 0x14ea009c02d0052 0x150c273401f88de 0xae23782b28053)) (q (w 0x139a016c4f109cd 0x121c273402f8902 0x16e24184e680ab 0x139a02ec48509cd) (w 0x11bc0ba40af8912 0x36e23784f881ab 0x139a06ec46f0375 0x14e427340f58a66))))) (q (q (q (q (w 0x5f629a84e682eb 0x139a0cbc4ed09cd 0x13cc27341af89ee 0x5b60b684e68377) (w 0x139a0b7c16f09cd 0x20cc273417182e2 0x8a623786e283ff 0x139a11bc96909cd)) (q (w 0x1ccc273417782ee 0xace3e384e684b7 0x139a15ec92709cd 0x21d427342e18fde) (w 0xa06237828085cf 0x139a178c46f1149 0x11bc0df432b8e02 0xdde26b805c837f))) (q (q (w 0x18d2014c21f0051 0x1e00980070012 0xdea004c21b04f5 0x43421a401380c2) (w 0x9043bb4061881a 0xe860fb898286f7 0xed60fb88090d81 0x5ca1f8c1bf02f9)) (q (w 0x1c03241b5836a 0xb4600382d080cb 0xb6208fc007023d 0x1c0dc42d9800e) (w 0x73e00381ce8373 0xc1a182c0070609 0x1c0414307800e 0x105600386fc8107)))) (q (q (q (w 0xa2a169c00705a5 0x1c16e428b800e 0xb6e00382da85bb 0xc22143c007050d) (w 0x1c4954309800e 0x74e00381d2885f 0x265218ec0070639 0x1c2d0446f800e)) (q (w 0x120600387ec88e7 0x1a62241c0070f89 0x1c53c4485800e 0x94e0038252890f) (w 0x2062244c0070f2d 0x1c53e44af800e 0x1e0038a8289cf 0x13b619d81750a5d))) (q (q (w 0x2ba278c0b10fb1 0xb4411d44f382ca 0x5ac05c88ca89ef 0x198227cc7050f0e) (w 0x1a8407b80b50f32 0x86c077882b1432 0x17228cc21b10ca 0xb42cc452588ee)) (q (w 0x146628c86ba8a67 0x1a120a0c14105b1 0x225a195c88b0656 0xc74182453584a2) (w 0xc7612187ce860b 0x1f5229cc1ed14e9 0x86c102453b8436 0x25c22b4c1f90a87))))))) (q (q (q (q (q (q (w 0xc140fe45a182da 0x75c3be41fd9326 0x173e1eb8862860b 0x11e2173c25105cd) (w 0x146c2eec2ff0606 0x114c24785dc8bdb 0x17de24e88ee8bbb 0x17ee007800d0c3d)) (q (w 0x151c2ad858d0e81 0x1462311c3010606 0xe3428c41498292 0xe1e1c38518871b) (w 0x14621f5c3eb0a31 0x10ec28c438f871e 0xfce1f985188877 0x14621f6c3ed0a31))) (q (q (w 0xfa428c43ef87de 0xc8e191851887d3 0x146220dc41b0a31 0x107c28c44198832) (w 0x107620e8518883f 0x146221ec43d0a31 0x110c28c443f887e 0xc9e19385188887)) (q (w 0x1462222c4450a31 0xe2428c4447888e 0xe061c085188713 0x1462220c4410a31) (w 0xf7c28c414d829a 0xf861f0851887bf 0x14621f1c3e30a31 0x53c28c41438286)))) (q (q (q (w 0x11462288518829f 0x1462224c4490a31 0x113428c444b8896 0x113e2278518889b) (w 0x109a212c42d0849 0x10b41944427885a 0xe5e21683968653 0xff21fdc42d07f5)) (q (w 0x10b41ff43fd885a 0x546216815087ff 0xe4a1ccc42d0731 0x9840fe4393885a) (w 0xb5616a870283fb 0x5620d6c5550359 0x4d414f415984a2 0x1b641c586b2853f))) (q (q (w 0xc04181858d0aaa 0x14661dc88f4885b 0x17ea313c3eb0afd 0x18b62bf86fb07c2) (w 0x1e9c10081fb0c3d 0x18f639c8637843e 0x1dc42fbc5f70e69 0x13c476863d0e2a)) (q (w 0x12c02882c30592 0xa439c463f8596 0xcec27484808c87 0xa4c32e872502ea) (w 0xbfc17e82bb06d6 0x144027804b0602 0x126c16582c90586 0x1b6431f87150c86))))) (q (q (q (q (w 0x81c46185170aaa 0x7dc04986d88903 0x188c24044e98606 0x17342fb448189d2) (w 0xbf424d8a0689d3 0x156c274463f85fe 0x18fc47684810e82 0xb2402787150e4a)) (q (w 0xb2c02580510586 0x17ec25a85f689d3 0x1bec2be857f07ca 0x1d042ad871509d2) (w 0x8dc35944818902 0x13a4240873889d3 0xc042f689f08903 0x17b639484e9892a))) (q (q (w 0x120631e87150902 0x146631185190afd 0x106c31684a70f5d 0x12043a088030f3a) (w 0xfbc2c144818a32 0x120621684808a33 0x17de22580850891 0x188e38a849d0c85)) (q (w 0x1ce4359838d0f59 0x23bc31184910c5b 0x297c3a046238e6a 0x7fe274848103fe) (w 0x1ce439487150562 0x13a6311838d0702 0x112619183e90891 0x1b2231ec86f0e71)))) (q (q (q (w 0x46c07880650326 0xedc00581f90166 0x112c237835f0bee 0x3c62b2833d07be) (w 0x24240be85370bd9 0x10b43a080f10bf6 0x188c274863d0892 0x125423f40f18e2a)) (q (w 0x1fc30f816502da 0xbfc21780b1015a 0x7fc394407f8606 0x1fa08dc38106e6) (w 0x1acc078811b0436 0x1fe31187150c5a 0x1c52078c0c106e1 0xcec195411b8936))) (q (q (w 0x7ec0fc861e8327 0x1cd40c9825a83ff 0xaec38a849d092a 0x1c54216874103fe) (w 0x64e17f82fd051a 0xcb419d836b0e51 0xf4434d80b306c6 0xbfc17e84310772)) (q (w 0x120439e807f0602 0x64e0c9846a80ff 0x46c03f828d1219 0x24a203fc1930e5e) (w 0x46e03f87390706 0x64e03f83910e71 0x1a0c18082ff01e1 0x3c608d81930e52)))))) (q (q (q (q (q (w 0x1774476835b0d65 0x12c38a80f101ea 0xb241618051009e 0x12e03f87390596) (w 0x18fc392404f8e26 0x1cbc31b87390096 0x167a025c715009e 0x78c0e8811f05e2)) (q (w 0x86c3ce827304ea 0x146440897e809f 0x1fe28e820d14c9 0x34007828708d5) (w 0x3c6236855f0aba 0x114207ac05f03d1 0x12c2dc411b8646 0x64e025881c823f))) (q (q (w 0x182a0e8c04b0b65 0x12c2e041e98096 0x14e025805283ff 0x8f2106c04b0b85) (w 0x12c2db423d8096 0xb0e025860e84b7 0x662164c04b0c31 0x12c2d341998096)) (q (w 0xbc602588ba8597 0x16aa17ec04b0f45 0x12c12642ff8096 0xc06025889a849b) (w 0x171a181c04b1261 0x12c4a4432b8096 0xdce02588da86b7 0x72a1c1c04b1345)))) (q (q (q (w 0x12c05041cb8096 0xe4602588528143 0x251a142c04b0509 0x12c50f43b78096) (w 0xf6e02583da885b 0x1db2224c04b14a5 0x12c1bd444b8096 0x12e025829e86f7)) (q (w 0x742036c06d05fd 0xcc19b840b0b5a 0xc5c409836f06e2 0x212c01c429f8552) (w 0xa742ff81e885ff 0x102e0be8532853b 0x11460a781e704ed 0x3fa236c90f0dd5))) (q (q (w 0x1ad223fc0e10136 0x35a240c3df135e 0x1aba06bc0b1043a 0x53c16844e987c2) (w 0x1442003c00704e6 0x6f403241d383a6 0x14ce12287cc837b 0x283a2d3c14904ed)) (q (w 0x12d427445ab843a 0x1d242be857f0df6 0x16ce2628a0089d3 0x1922dbc0f111bd) (w 0x143a2dcc143029e 0xfc42cf41cf839e 0xfc62b3859d0472 0x1edc2e0c21b0d6d))))) (q (q (q (q (w 0x171e069827a8b87 0x17762e187690db9 0x91434f85c113d1 0x17762e186dd0bba) (w 0x1adc3e4895b0061 0xf842d58687026a 0x157c2c0869f0afe 0x1d3426784bd0d5e)) (q (w 0x7140d440318bba 0x95445f83bf0602 0x7743ff4581826a 0x16ac34385810e92) (w 0x170c36e86590dea 0xfbc1fc869f05f6 0x160c2ae855f0d5e 0xbee018857d1006))) (q (q (w 0x1adc24b81d90e91 0x1d1c357880d05f6 0x15f4078855d0abe 0x4740de41d98062) (w 0x6a403d81a7037b 0x9cc13d803105f7 0x69c0de827a8b03 0x86c18281d71272)) (q (w 0x15c4122869f0d6e 0x170c36e854f0062 0x16020dec1d90e9a 0x6f60de874b043e) (w 0x6f60de81d70d6d 0xbf20ecc2b1005d 0xc040e4842d0316 0x1d9412a88bf077e)))) (q (q (q (w 0x134416f83fc885b 0x200c520879d0df6 0x24543a6842d0e9e 0x6f436686590dea) (w 0x3dc3a48747092e 0x22216c687026a 0x160613286b708e6 0x29fc02780f5084d)) (q (w 0x160415982770b3e 0x1bec1f384d1094e 0x1d3c4018a410f3a 0x1bba027c12d037a) (w 0x101c05c816b0672 0x93c3c388970422 0x17a40f682510d7e 0x155445f805303a2))) (q (q (w 0x19640988139009e 0x1a7c34389150e9a 0x1b343a48747085a 0x1bbc0b5404f837a) (w 0x8f402985c50bd2 0x101c05c83010392 0x93c3c388970422 0x15540f682510d7e)) (q (w 0x1bd424b88bf04aa 0x14e0de86cd0cb2 0x167c18381470b01 0x134421a84a70806) (w 0x29043ce86fb0772 0x13c029874f1006 0x10b434f89150e9a 0x1d1c0de86cd0d0e)))))))) (q (q (q (q (q (q (q (w 0x11ca027c5ab0e92 0x86c13982750286 0x112a07ac6b700a7 0x104a070c0e101c6) (w 0x8c42f483a30c36 0x16440f6855502b2 0x204447181ad113e 0x1a1c4f4869f0482)) (q (w 0x1b343a785551422 0x7b410d824b037a 0x5663a480f50d6e 0xc1c239814f04f5) (w 0x86c0ac824f84ca 0x13e02780f50d6e 0x13c07ac5c30db9 0x5665088686809f))) (q (q (w 0x13c159c83f0e95 0x30e061836e809f 0xc1e0b0829708c1 0x11221d1c3ef0af5) (w 0x5440f6842d80ce 0x1edc08e801d0dba 0x27a4139869f0496 0x6f436686f50012)) (q (w 0x13c35b821b03c6 0x1b72230c6870e8e 0x1464357457b922a 0x13a42ae855f0b66) (w 0x11842ee874d09d3 0x1adc508804f09fa 0x4740a844618e2e 0x86c00489e904e6)))) (q (q (q (w 0x13a627e84e88a33 0x1edc288802d04d5 0x9cc02c8057010a 0x86c0f185190012) (w 0x32435b804f08c2 0x15e3a6804f09d2 0x15e02b85ab0d0d 0x90c34f84e70db9)) (q (w 0x7f42bd4085848e 0x13c0de86cd02fa 0x2120fec05708c2 0x1b3402780570b82) (w 0x7f43a787cf037a 0x15e389804f80ae 0x102a042c0f10b99 0xc9c28841bd8832))) (q (q (w 0x102e168823883fb 0x1ef2230c4951275 0xf5416142218442 0x27c1a685b50786) (w 0x242c28d8457002e 0xa4c22e89c108c6 0x5bc0bf42c38936 0xf0e10d89a882ff)) (q (w 0xee41eb88370ec1 0x1a9a273c0a306aa 0x286c34984e70786 0x13a624b835089cf) (w 0x14662a782430ae9 0xf82273c5b109cd 0xee44d5880b0096 0x15f42bf86fb0972))))) (q (q (q (q (w 0x1d64388867301e2 0x11b43b0457b8146 0xf0c353821b0af6 0xf0e2738a1b0d26) (w 0x1d3c10d8799134d 0x7ec00943c38786 0x257410640138a5a 0x7ec1a1446d8326)) (q (w 0x139e1548a088687 0x3321e1c3c30d8d 0x291a036c0cb00da 0x2b4169452d8f4e) (w 0x160620480728af7 0xdde48f816506ed 0x10da2d8c0750861 0x1492034c06900d6))) (q (q (w 0x8441b58165054e 0x164c3f0851709ae 0x1ada035c4090fae 0x3bc33c4525942e) (w 0x16ce05885938cb6 0x296c33b88d70cf5 0x1b043b886bc8b6b 0x8a63db82288b83)) (q (w 0x170e1c587f30cf1 0x1aac36e87370cf5 0x16cc10345c58b86 0x26342978097068e) (w 0x171204bc56103ee 0x271a1a3c06b04a2 0x102424883b3041e 0x11d448f43b380d6)))) (q (q (q (w 0x1dc437044758a2a 0x276424680970dca 0x21ec105820f08ea 0x94412584090fca) (w 0x14f41b3801f00d6 0xd1c1d9832f0b0a 0x25e4e889d8803f 0x102428d847506d5)) (q (w 0x25e04b8214868f 0x82e28f820b06d9 0x85428b8477123d 0x304105836d06e2) (w 0x7e0358409003e 0x85428b82a706ed 0x304105836d06e2 0x7e00f806b0812))) (q (q (w 0x10c421b813707b9 0x10c41e78390826f 0x136c4aa8877012a 0xa9e2d88434812b) (w 0x3bc10d87bd0da9 0x19e21bbc6ab0cf6 0xdda1c8c21d0436 0x1ac12883778b86)) (q (w 0x216c062401f803e 0x316153832f069a 0x92c13b81c50a05 0x4b418b849d00d6) (w 0xed41d9c409129e 0x1ac12883b30dca 0xed610e89e08767 0xb641da88670d21)))))) (q (q (q (q (q (w 0x1a940fb823b01d6 0x267c2a385170dd2 0x7c1258409123e 0x1ada1dac06b04a2) (w 0xf76355869513b6 0x148228fc1e304e1 0xd7c19689f1145e 0x218c1dc83bd079a)) (q (w 0xd9c466858904ae 0x292c204806b0416 0x13f400f82510166 0x8741cb83b3076a) (w 0x16c6035853d06ce 0x24fc34883c90189 0x1a542d886b710d2 0x95c204821d0436))) (q (q (w 0x1ada2d8c01f00d6 0x17622e1c8630792 0x1f9434880b7028a 0x10242e1874d10d2) (w 0x14f41c985b1003e 0xf2434840b786ce 0x5144e689e910d2 0x102405b851f03c6)) (q (w 0xed42c4801f0496 0x28cc2d8806b0766 0x9442d88a570b62 0x24d410440b780d6) (w 0x9443d3820103ee 0x19143a6439380d6 0xe4e05b801f0726 0x19141d9c21b0d89)))) (q (q (q (w 0x26421dac0b7003e 0x2dc20483930796 0xe2c37440b7876a 0xb941db85208727) (w 0xd34153843108ea 0xcbc1e5893d018a 0xd9c466825704b2 0x1024035820b112a)) (q (w 0x11c423b8096818b 0x95c12c885f068e 0x8a204bc4090416 0x218c23e8691043a) (w 0x25419082c7062a 0xdac202820f0a36 0x7c128809714de 0x10c41b388cd016e))) (q (q (w 0x7fc3088435026a 0x102444a8257054e 0x1d320ffc06b04b2 0x267c37486911246) (w 0x102421a813503fe 0x31400f806b04a2 0x2c4497869083ff 0xecc10142298132)) (q (w 0x1ba43a681f70452 0x94406281ff07a2 0x1b12062c01f00d6 0x1a943a681f70a76) (w 0x25c1b841ff8dd2 0x8a620480c10852 0x9240d1815502d5 0xb242f584a30ae2))))) (q (q (q (q (w 0xab430086050bde 0x7a20d1c21508ee 0x128415682c78c06 0x68c1b4852108ea) (w 0x1a42c083cd077a 0x95c1288097054e 0x23342a480c5016e 0x267c035820b06ce)) (q (w 0x257c34340698812 0x267c114821d0cf6 0x7c05b80c503fe 0x25e204806b04a2) (w 0x1a1c33d89db0ced 0x1a7c0fb877e816f 0x29ba022c0450d2e 0x11405b80c100d2))) (q (q (w 0x1ac12881ff012e 0x1a42022c0c5003e 0x1a4035c6a513da 0x21a4062801f127a) (w 0xa2a022c409008a 0x129c02d4069867e 0x2de1d48426812f 0xbf2062c1f306f5)) (q (w 0x259206fc0e301be 0x195c41540e38592 0x1b0c0d1c21b0f4e 0xf40f680c483ff) (w 0x2fc4b240c5807e 0xcd41b789f10592 0xe3438940bf8552 0x1b4411186a88417)))) (q (q (q (w 0x1e9c3cc86308453 0xc561c0894a855b 0x122c22e82b509fd 0x72a190c45309ba) (w 0xe040ec433580ee 0x9cc0a182d8868f 0x3c42bf436784ea 0xdae16c827686d3)) (q (w 0x16342c782590825 0xece16c884686f7 0xd2411489c30d9d 0xcd427f42298d96) (w 0x15340f443358a02 0x7e451543b58a96 0x8a61148099040e 0x14a42ae863306b9))) (q (q (w 0x32a1dbc6270b06 0x29ea202c0fd01f6 0x179c0e843838706 0x1aa410d82ac8813) (w 0x13fc0d581ca855b 0x44c20681188853 0xe041af4113817a 0x49421341198676)) (q (w 0xe3c21741258762 0x15742bf43b18162 0x4d4402443187d6 0x11d6295857e88e3) (w 0x44e09882590225 0x109a114c2290d99 0x109e2cc859b04ca 0xb9a114c2ad0451))))))) (q (q (q (q (q (q (w 0x100c22642ad8aaa 0x11f62ae870e85cf 0xc4c12d825906b5 0x18143ee850100ee) (w 0x1a2203bc4dd0556 0x1faa155c693008a 0x7ec16e435b8392 0x21e04383288943)) (q (w 0x15544c081f301c1 0xe04129451f8482 0x6ce0d9861484a7 0x10da29dc3bb0699) (w 0xc1a2c0c439073a 0xe043c943078936 0xafc03a80ce8b13 0xcec1294075806a))) (q (q (w 0xa4c14c80a084a7 0x15240db40a188a6 0x55e0ab81628b63 0xa7a2e1c1dd0451) (w 0x2584060816702d2 0x166a14fc2a9104e 0xa122e2c56704c2 0x246a2e6c09d07a6)) (q (w 0x27414245d98526 0xa9c106409d814a 0x10442c845dd937e 0x7b412887e28823) (w 0xbbc04083288bd3 0x1e0411445eb8a22 0x17be10e884e8bdb 0x17de007800d0511)))) (q (q (q (w 0x17ee1f083ef101d 0x2122ffc55d1375 0x16de4d885b71416 0x129204bc175012d) (w 0x13fa0c3c4e5030e 0x8a20d5c5030356 0x20f447b44c38986 0x156c1a144e58532)) (q (w 0x77e0ef82288ab7 0x180e1f083ef0e85 0xfbc301885d1375 0x11f430146059486) (w 0xee41a6460b86d2 0xa4c1c38689065e 0x21bc1c686870d02 0x182c345434d8e16))) (q (q (w 0xe44104434d869a 0x14ac1c88200870f 0x2602307c57f071b 0x3842aa825103da) (w 0x8a40b0815f06ee 0x217433b849f135a 0xfbc1f9860306a6 0xe1c04c860f0772)) (q (w 0x1a3424b863b0cfa 0x1a3c305868b0c0a 0x1fec340434d869a 0x1a34305868b069a) (w 0x2b42d9434d8c0a 0x1a1c313852b040e 0x93c029434d869a 0xd3434986790722))))) (q (q (q (q (w 0x253c4bb813a849f 0x8f444682fd0bb6 0x26b43e9413b862e 0x7743ff888e869b) (w 0x72418041dd899e 0x22fc12a8a1d0fb6 0x284c4154301892e 0xe1e33c835381de)) (q (w 0x21e429e8399049d 0x290c37d83fd0752 0x93c2c282ab071a 0x17a40ce84628b67) (w 0xf1c14c831305d6 0x67612884970602 0x1bec2d9834107f9 0xaac1c689731486))) (q (q (w 0x118a1a0c24f0b0a 0xa6418982eb0342 0x125c180819d078e 0xd04346419d84a2) (w 0x19f41c38687033a 0x19e20cec24f0c76 0x1a0441180991056 0x22641ba41a1865a)) (q (w 0x1a1c34083990526 0x100c26d88770342 0x22fc12a858f143a 0xd0434684970d7e) (w 0x14f431d867d0d0e 0x155412785850556 0x674114834d04a2 0xd4c343419d871a)))) (q (q (q (w 0x172a0d0c6790526 0x68415d82c100de 0x16442c7840d09c2 0x93c18b8497003e) (w 0x4dc01b82be8343 0x18042dd861d055e 0xa4c14b82c90332 0x161c22e80378522)) (q (w 0x68428a855109fe 0x7c2b6867d143a 0x4de1278317092e 0x162c01b89f30129) (w 0xde18b84ff09b6 0x101c09d80730a05 0x95c01b82c5059a 0x18ec33e813704b2))) (q (q (w 0xc5c24b801f0ada 0x1a044a98681049e 0x137c03b401f849e 0x240201bc4530916) (w 0x1ce1d5852f068a 0x1a4c213855b0b25 0x15f4253824f033a 0x19ec1c686fb0e86)) (q (w 0x1e0c34740778d16 0x7c347407780ee 0x1a4c34687b7043e 0x12b43a185c5096a) (w 0x7dc1c686fb0afa 0x1ca00fc68b00ee 0x1ce1c6857f071a 0x1cc00f847d0e85)))))) (q (q (q (q (q (w 0x1dc265877280ef 0x7e039860f003e 0x8a2039c9151089 0x53410e8077923a) (w 0x10741d98590812b 0x154447c41378806 0x16b446780e48277 0x174c00c80f90116)) (q (w 0xa9c21a81d10bfa 0x1774456853b12b2 0x1634270810f00c2 0xcc42038553058a) (w 0x3e60d282288117 0x8a2087c18d0451 0x28c405418d834e 0x6960e180da8343))) (q (q (w 0x15da008c0111011 0x1dbc49741a787ae 0xa5e10d823e84ab 0x1b02153c0a312fd) (w 0x158411c40118022 0x76e0ed82288557 0x8a2160c4c70451 0x12dc11442c58992)) (q (w 0x6a60d48228859b 0x122180c4cf0451 0x75c11440498336 0x63e0c7822883af) (w 0x13521a0c19b09a1 0x12f4114434d8336 0xece0cd84d286a7 0x40a203c7b90451)))) (q (q (q (w 0xc2411441038336 0x9e613c82288613 0x8a2185c30b0451 0x20c4114440d8f0a) (w 0x109e2668228883b 0x8a20f2c1e50451 0x12c4114437d86fa 0x12b625d82288917)) (q (w 0x8a2258c19b14d1 0x26b4114417782ee 0xc161828228896f 0x8a217dc2fb0451) (w 0x1c11440318062 0x73e0e78228800f 0xeda25dc19b14d5 0x774114419b8336))) (q (q (w 0xbd417c835c83bb 0xbd62ae84b68453 0x284a1dbc0ad116d 0x1a429744b78162) (w 0x12f63d9857e80d3 0xd3a050c29b0141 0x121a04fc333013e 0x22ca199c2750282)) (q (w 0x79c16842c5858a 0x12ba199c333090e 0x178a1a7c2d1029e 0x26c06544878646) (w 0x45420b409b8176 0x77440488b28177 0x15f42ae855f0a56 0x126435841dd8582))))) (q (q (q (q (w 0x82c3d642c188be 0x126610d86948417 0x1264492887f0411 0x38e08a80e2895f) (w 0x20d208ac24b0555 0x2702155c32705ce 0x142173c4971102 0x14ac53044c78792)) (q (w 0x38e071836e8993 0x11740b0815f12e9 0x126429644cd88be 0xd9a24cc4af0d3e) (w 0x16e4206434f869e 0x16e41848276895f 0x9841f8810f083e 0x14fa1f8c1f70c2e))) (q (q (w 0x27b424c44cf843e 0x134e0a4849889a3 0x3421f6c3ed0931 0x14b609c84d580de) (w 0xcd2066c11f0199 0x9ea0d9c1b3022e 0x5c402a455383ae 0x6f60de83c280ab)) (q (w 0x22ca2adc873050d 0x57c2d6456187d2 0x163641786aa8b0f 0x164e10f879912f9) (w 0x87c3d388b51029 0x2cc48a89fc8b67 0x90c2b945c58d8a 0x15cc1d086aa8ae7)))) (q (q (q (w 0x12642e286b70792 0x18d21d0c6c50926 0x185c0c7826101da 0xf26051898481db) (w 0x12641e480690d6d 0x185c2b3818f01da 0x18d2034c67903ee 0x20bc24c89f7076e)) (q (w 0x18d2076c0690d56 0xf2648c818f8f56 0x153c07681b70d6d 0x1ada034c0690d56) (w 0xf2404c80b3130a 0xe8403440ed8932 0x208435b40698d8a 0xe8635c878d040e))) (q (q (w 0x1ae41d082550931 0x1b1403485270a6e 0x191407640698cf2 0x9563c6849881db) (w 0x1b1403480ed0785 0x39c25188fe80d3 0x104c31085d30592 0x29c40f440e783da)) (q (w 0x11bc29083b90672 0x54c00181ef08ae 0x17940b582168007 0x147406c40ed8592) (w 0x1234320844b0426 0xe0419d800301da 0x152435b84110d72 0x1b0c356804d017a)))))))))) (q (q (q (q (q (q (w 0x2f451b82590b66 0x2154485400384b2 0x29c41dc8315051a 0x2ce059849881db) (w 0x15bc1dc83d90232 0x104435c80ed0006 0x16cc361867904b2 0x1b0a001c6b70a92)) (q (w 0x164c36140ed907e 0x84e26a88bc83d3 0x26c35c4217915e 0xa3400d8315000a) (w 0x84a002c6410d5a 0x54c10b80051216 0x19e405686350006 0xfc44f182070786))) (q (q (w 0xf641e286ab03ee 0xf4407e824701f6 0xd2432086ad0212 0x7a40088571092e) (w 0x16a001c56f0772 0x160dd852702de 0x26e1f083ef0d39 0x112207dc83f0729)) (q (w 0x78c45940fd8066 0x534262821d04f6 0x52431380b482df 0x80441580090a56) (w 0x5bc459821b03c6 0x15f20a4c4c5001a 0x5be0a482010a56 0x8bc4c0818501bd)))) (q (q (q (w 0x15f405a888281bf 0xfbc1f5800d043a 0x28c464418587e6 0x5bc0c2858283d3) (w 0x53442141498292 0x5262ff814882df 0x22420c2c48d0d79 0x5260a4821387c2)) (q (w 0x6260c4818b0895 0x117c00e83370b0d 0x50c53b42178a42 0x12bc18585a7032a) (w 0x9d20cac5c3081a 0x75c13842c9843a 0xc56056864a8617 0x3e219cc3e90fe1))) (q (q (w 0x56e20381d702b6 0x1d721d0c3e70931 0x1b9a1e2c731136a 0x70402e43c98486) (w 0x1760ea82730376 0x12620ddc21d0665 0x2284100410b8216 0x21e043850a83ab)) (q (w 0x16b40c581f50465 0x3e20fac1d105fa 0x78c0b740f983ae 0x4dc4de844c82df) (w 0x4de2a48327029e 0xf0a045c3bb0115 0x10240b542338836 0xb5616b82d48667))))) (q (q (q (q (w 0xeee05181350201 0x3fc080803f01c1 0x40620c83c281ff 0x17ba1ecc57b0de5) (w 0x20fc4c343e7907e 0xf1622d83c487e3 0xbea0c8c83f0321 0x20fc44940838106)) (q (w 0x101e2a4858e85f7 0xbfa009c5270025 0xcc429d4015802a 0x61e22c818685ff) (w 0x201a13fc27f0539 0x155c4ce429d893a 0xeee1e583ba8663 0x1de2204c3d309c9))) (q (q (w 0xda40cd441193f2 0x65616b81948337 0x31206cc45301b1 0x229c03640c58482) (w 0x37e12080de80db 0xf0a1b4c5670785 0x158c1e144138a6e 0x106e2b283c28833)) (q (w 0xf0a0bec17d0785 0x16541e144598b2e 0xb601683c2893b 0xf0a26ac4ef0785) (w 0x9841e144e589ea 0x108e21183c284c3 0xf0a210c4210785 0x9941e1426384c6)))) (q (q (q (w 0x9a613483c284cb 0xf0a133c2670785 0x107c1e141af835e 0x13be2cf83c2883f) (w 0xf0a27ac59b0785 0x16641e1450b8b3a 0x10ae2c2842a8787 0x109227dc58509f5)) (q (w 0x161413544258b0a 0x3ae075849884d7 0x12621fcc3f90931 0xfdc24c40ab8156) (w 0x5160a2849887ef 0x12620a3c1470931 0xf8c24c413f827e 0xfce1f9849887c7))) (q (q (w 0x1262083c1070931 0x3dc0794105820a 0x11e07b804681e7 0xffa05ac0f70169) (w 0x3dc1fe43ff81ee 0x3de07b815087fb 0x135c016845308c1 0x126616681ce82a3)) (q (w 0x2fe15484d9017d 0x6961e181a50a15 0xa9226cc4d709dd 0x1642114c33b0452) (w 0x2362aa8235011a 0x8d60d887e9059d 0x1b5a1fcc3f90b05 0x148c2628849055a)))))) (q (q (q (q (w 0x14ac4f242ad8df6 0xa542df45218df6 0x148400f80a3026a 0x13141fc897909fa) (w 0x15c0a486fb0a46 0x20ac45942ad855a 0xa4c24d83510132 0xab439f880f0c0e)) (q (w 0xab6042883f00ae 0xb5c0cb84b5010d 0x9aa156c149055a 0x9cc0028351823a) (w 0x86c14b80090406 0x5fc135400583c6 0x9cc069811d0f6e 0x78c10d8009000a))) (q (q (w 0x15fa290c6b102ff 0xb0c2e045378742 0x23cc27e80050c82 0x20fc1e580a311ce) (w 0x157c29b80990292 0x1602b8521055a 0xe84391817f0d79 0xab42af80850afe)) (q (w 0x52400280570a42 0x11940cb8086800b 0x52407885b7097e 0x10414882ea810b) (w 0x25bc3064041879e 0x1cfc0ce81351166 0xee41fa83f713c6 0x14ac291855d0c12)))) (q (q (q (w 0x2142be88490b06 0x21600281490322 0x62c44e8041059d 0x1afc2f481ad143a) (w 0x240c12082510126 0x11432584ed03d6 0x9f42fc83f70af2 0x241a88272810f)) (q (w 0x22cc0f1821b00ba 0x340078087144a 0x1cc425a86070bee 0x64427e8085098a) (w 0x24cc00281dd0292 0xc942874005800a 0x17dc017405d898a 0x15f41d484b5010b))) (q (q (w 0xb64032805d0afe 0x13d41e1826504c6 0x140be8803005a 0x5741ab820680bb) (w 0xf243af408783f2 0xbc21182b082ff 0x5f416c826509de 0x10640424191805a)) (q (w 0xfea0d6c17d0836 0xea421e8173010e 0x6b427a83c304c6 0xb40c882ed0a22) (w 0x43c05d02fa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,72543408246526615814447133),(2,139104395190374),(3,842274297199984684),(4,11812544672),(6,128657491853459),(7,128657491853475),(8,1966192),(9,972895730301034648),(10,3099395317541934071817),(14,3726571090403085459461),(15,139104730939416),(16,57179973951495),(19,47833453936665),(20,2039910),(21,1630311),(22,132507191197798),(23,135255903748198),(24,130306355658796),(27,21103786602893413858999216338629050374),(28,1188989885118226436),(29,10201727113),(32,30528955973949992600969245),(33,842265499294597148),(34,69827109331031),(35,112159850864669),(36,112159850864685),(37,247617327481424532669510918150),(39,15302557780),(40,101163459117141),(41,12752068704),(42,1107994371729678438),(43,1736788),(45,135255903486054),(46,16980516966),(48,572024229395660831),(49,508960090381066257),(50,11678236816),(52,138549740634209),(53,138546786828312),(54,29015916906329265133502484),(55,62129386430473),(57,8634058123377506230317),(58,3837251568588969656337),(59,132503500488748),(63,4464575984432985825303),(64,941353489002733713),(65,129755191189548),(66,9076870069633905426534),(67,8892326031415837704294),(69,38387564173824331994382342),(70,1416187164954275450548284808926752039459930116),(71,46730989215763),(72,86871620378773),(73,8523726907),(74,132501419589676),(75,1067482318732836966),(77,9335106465120234766422),(78,250093812170479058620862603270),(79,50583239368723),(80,18777455066106893084544300493750681606),(84,12349284380),(85,10000424988),(87,1108016363505762406),(89,14295408668),(90,954846693886672925),(91,1004424227301081185),(93,12913288357382577635351),(95,1405100772419330793207916444504422974826758169),(97,47834259308563),(98,314456719542172233464717352966),(99,86871620378770),(102,178277269410937574330210582532),(105,10805747849),(106,95668720124007),(107,972894628239057046),(108,544992736429514757),(109,1080995317913337959),(110,11476983911),(111,166075408869988677008682551318701645365254),(112,2150123604822501335320604474130436),(113,20937491106743614927114551351960977474),(115,11602029742872475857151246355402682211214114914322),(117,102815008776220),(118,1376376),(119,1384611),(120,16980599013),(121,981871590588432413),(122,14227767354),(123,5940563244048148340765),(124,93469830905900),(125,119311374647448),(126,255037713424245772007684309001),(127,1182064732062154679417127423585101025311358982),(128,122610244370528),(129,131403116462125),(130,720660612707876892),(131,990879889287708700),(132,8389091357),(133,990879888884989980),(134,69827175915551),(135,102816082649132),(137,69825498177561),(138,1139513522008703039),(140,990910129816895584),(141,8892321554207039815776),(143,2656538328690782707716),(144,14295646355),(146,122609909063777),(151,17044376592404),(155,8892298997171005399136),(157,69826572542014),(159,10805829660),(160,132503030735001),(161,10805829728),(162,10805780508),(163,10805714972),(164,16980516960),(166,10805780576),(167,10805715040),(168,72846598742968721222590537),(171,1315075283333980164),(172,116559574630424),(173,8633913988944889970732),(174,1126035160867070115),(181,1324114368627269666),(182,92919941062758),(183,132502493798496),(184,96218475946086),(185,95668787273890),(186,16577650790),(187,1085496715362746412),(190,16576921702),(191,9298276008119836844077),(194,1026913082138239079),(195,549497985323884589),(196,1825605051164074658084740332044292),(198,129754184630316),(199,11275501714),(201,19948973277232295430979588),(202,72846451583385236186857516),(203,132507192090726),(204,1806001730732261442),(205,76473413518691355457224749),(206,626472014424690940880812990488),(208,414379000178384921),(209,136353737416824),(210,75566940604991156847100007),(211,68725181480989),(212,129754184384556),(213,62129386946607),(214,1130534362044940390),(215,131407411134566),(217,2292184663457153322231054425489414),(218,97318054715554),(219,68727664812117),(220,131403519107230),(221,16174768281),(222,9224457524769951891552),(223,131957435752551),(229,1807988108997664309254),(230,609133602644441523648675905682),(231,8892402629995650072620),(232,1783450743219552262),(233,1085498366040023198),(234,16644505720),(235,11879653420),(236,135255903879270),(237,11879456812),(238,16980516908),(239,1085498365838499884),(242,1126004372997955628),(244,409874299294556185),(249,4685752250888431706147),(250,91299460068465668271027416708255336461710112946438148),(254,1085498363892342880),(255,16644743288),(261,136904566972512),(262,1765436344710070278),(265,16980336736),(267,36264869863304387156389313744277412335113805701126),(268,69822948098070),(272,11342651539),(273,2039977),(274,16711852185),(276,8744783632614144270549),(277,16711868569),(281,122609975935072),(282,18611443545977187062477295853588987943),(283,16711491686),(286,1805968741356404742),(287,12550865044),(294,1783460091014545414),(295,139098422247448),(297,968391026396627003),(298,14295646236),(301,1841997538375368710),(302,129205167079599),(304,12819325054),(305,12819226750),(306,12819095678),(307,105015911243902),(308,105015911112830),(309,860289795087384703),(316,855776848671612972),(318,10872832067),(319,32039855012065095822385156),(320,62129319977027),(322,30529029805961730265759748),(323,13221773458),(324,13355991186),(325,14161297554),(330,414377899861417989),(331,12550742164),(334,4464621025926817808392),(335,2292169807874229032283523499892742),(337,14228750533),(338,8412706208291262996684),(339,563000536660680729),(341,596753595759243292466389712958),(343,179227241136199),(344,1753287),(345,14228062292),(348,172882219850870652334969913979668179058694),(350,7305482666422590488601),(352,756666866584010788),(353,36573732668491526794616838),(354,8892398125297182244908),(355,1472735358306844738),(356,12751995033),(357,1751958535203815490),(358,132507057872940),(360,12819325072),(361,13758644370),(362,132506520821965),(364,16174686366),(365,14698168466),(366,15771910290),(368,1108018015256494182),(371,6788946816809212485705),(372,468429893161164877),(375,132507124736176),(376,118780799154817694094082084),(378,16980467756),(379,15302434957),(381,139104395952248),(382,262470491963644309505084358662),(383,53332421550148),(384,139104127393836),(385,18777455066105985688982614147023896580),(386,12752068652),(387,4464566983281044987909),(388,11879563308),(389,855785095612858412),(394,963887429118500950),(398,69827377455149),(399,12396644407632368042000),(400,4685981958661636661321),(401,132505178579040),(403,132505178087520),(404,114912656490593),(405,38083487868848175575072774),(408,495454789459992621),(409,30829305676286904412274694),(410,34156213156209143253811206),(412,8449581680390569566304),(416,8855504637150434525229),(417,137455464013971),(418,137455464046739),(419,9076870060287720210528),(422,9298226494919463764013),(423,132503702012000),(425,139104127639596),(428,116012168552597),(429,508963939007438865),(432,972894630655230105),(435,132503903338592),(436,16845856894),(437,132503903142046),(441,118479416344720865287602182),(443,475160),(445,105785695238774409134817366),(446,1139541012483694636),(448,119311441764448),(449,2292174759029960170996252662710278),(451,14295433240),(452,119311441272928),(453,1532073),(454,2056216),(455,119311307055200),(456,1515544),(457,138549807513658),(459,1117012018962038881),(460,1117012018827821153),(464,139103053766684),(465,1139548160517578848),(467,563001636575420442),(472,117110337642592),(473,9298240007368015970349),(474,1783494180170465346),(475,1745043),(477,3579051189255274700812),(479,572010485097168925),(481,1126035162746568830),(482,1067479020398936176),(492,1067470223769706658),(493,38387933104198906747781140),(494,828754696050524188),(495,121510733455456),(496,139103053766752),(497,121510732496924),(499,1253496),(500,121510330736736),(501,139103053717600),(502,121510329843740),(503,139103053652064),(504,1139543212782469240),(505,139103052759068),(507,139103053717532),(508,139104060284956),(509,9298154428528259072097),(510,8154442781860312129565),(511,9298154428527721324573),(512,9298154428528259072029),(514,418868302396465174),(515,69827377872958),(516,68726255427661),(517,1126002723126591632),(518,132503903141932),(519,2576128491667288936085706539925510),(520,1769950941601251332),(521,16577650814),(522,999917878962176150),(523,12913288357382577635358),(524,16846250110),(525,16846119038),(526,104465954054188),(527,122606217838688),(528,122610245099646),(529,122609976205438),(530,1004422578033385569),(531,125908377247788),(532,279805883901505674852283056134),(533,1004422578033639551),(534,43827361287581155373293572),(535,118761551495316),(536,139103993241696),(541,122610379333728),(542,122610379268192),(543,122610378874976),(544,122610110439520),(545,122609573568608),(546,121510599204960),(547,121510061940832),(548,31132275104545097275015172),(549,262470491963644302907209203716),(550,999920077515260000),(551,999917878492004448),(552,132503903019104),(556,131406606360702),(560,4464607518428148457545),(566,14124386208149332750489883382655270916),(567,990910679573217442),(568,4169401060404647665689),(569,11879653534),(570,16980345011),(574,16980467941),(575,27807507726155288311701523),(576,1085493419110473824),(577,11678261401),(578,990909026882715794),(579,1085493418036428896),(580,1067482316853887120),(581,1085497816954929196),(585,68725986664477),(588,8892402629445894258732),(590,135805726613630),(592,15772049570),(598,15772459052),(599,1085471975478657068),(600,1135037413527871533),(603,117108861214744),(605,1080994217999425581),(606,16980345016),(609,132507057823788),(611,101163459158101),(612,137990856974358),(614,2109620692289491346781998860615686),(615,2039934),(616,1253404),(617,10805313564),(618,132507192090750),(620,122058542399599),(623,508963939410526255),(626,132507191599230),(627,34155954888303855178219593),(628,4464621028126646370324),(629,13503584177088541573166),(630,1126018118638256230),(631,130856783429758),(632,120960709206169),(633,1108016363505238055),(634,1126035162746306686),(635,1126002723126460560),(636,2576118579381229308043735678894084),(637,1080995317913337983),(645,1126035161672564862),(652,68725651234861),(655,172881056208407446277950043467337009512452),(658,101166345298004),(662,4169432588347597029393),(664,16712130686),(665,68725651234845),(666,572024230469492795),(668,68726054076475),(671,16711614590),(673,11946762388),(674,101166881431585),(681,101166412464172),(685,1126035160867315858),(688,8634071641874782027872),(692,11342733460),(697,563003285439995949),(701,117111747002517),(704,53332421509152),(708,9076798001594171441248),(710,837761898057048093),(720,132502493880422),(721,9335119975916029444124),(722,10219793473103403728900),(724,14499438098204019703812),(725,14228332628),(726,14647012050793696116740),(727,14794586003383372529668),(728,69827377766485),(730,828755244061261848),(732,11678261344),(734,1580803052699459588),(737,16174686252),(739,101166882136201),(740,1825629815405912092242252031639556),(741,3763523139640452431888),(742,20771236202649517957442891528949252100),(743,69827377668125),(744,10662623415065137864722),(746,1067482317055287474),(748,468429892758446153),(752,3252517),(755,3252519),(756,69823015378986),(757,8892402601406200356961),(758,16175112236),(762,11207688251),(763,128657491853511),(764,10872832007),(765,9335169522662313492576),(767,16980517099),(771,128657491853384),(787,139104999874656),(788,10872832072),(794,11275616402),(796,15302287460),(805,117658617004118),(831,1135024216435081340),(834,1053968221517553861),(846,1053962173935091798),(849,1116981778029936668),(855,1053962173800874068),(863,8523595835),(874,102265454215226),(877,131956697145449),(883,12483231802),(887,549494685379813411),(893,16980590797),(898,8523309094),(899,1745049),(905,1876180),(913,3726679198787327729684),(915,9335169522662313492508),(925,132507124990097),(927,1053967671761666148),(938,1135032458745274453),(945,2023608),(946,508960089374457885),(948,8389099579),(949,101166882168977),(952,16980517093),(957,828759099802132625),(963,8523309078),(964,11342651420),(965,14832083004),(968,563017029335351325),(970,12349284424),(972,14295695507),(976,508967238012100653),(978,8389402715),(979,1507491),(984,132507124990121),(987,1532088),(989,1253523),(990,12349284499),(991,436895897662758932),(993,1135009364772757533),(998,68725651243067),(999,8523849788),(1007,66527366520868),(1018,409607),(1019,67626945257508),(1020,1004356049392238624),(1024,56631627522121),(1025,16980598910),(1026,508960090381426720),(1028,1458345),(1029,50583374045204),(1032,47832916967449),(1035,1031443625975152818),(1037,463926292795432998),(1039,67626139820052),(1041,454910297112125460),(1042,1728660),(1044,1532052),(1045,1384596),(1046,563017030140657693),(1047,68725986779165),(1050,69827377741886),(1052,69827377725500),(1055,249),(1056,50583374045252),(1058,1053962173263855674),(1062,995415926924337330),(1068,53328394526740),(1073,8523849820),(1074,1507475),(1076,51682885672985),(1077,563000536660934676),(1078,837762447812567085),(1080,1139547059931512876),(1081,137455463973027),(1086,16912900220),(1088,1507349),(1089,2056340),(1090,16980344853),(1091,50583239335955),(1092,1139541012482949164),(1094,2576128492272046993798200480104454),(1099,572024230469492798),(1103,572019281995743291),(1105,436895898602283033),(1107,1677885447),(1109,572019282264522800),(1110,53332421550100),(1111,58830852235300),(1112,572024230469492830),(1113,128657491853480),(1116,1376404),(1118,21103969166863673719611631572235714566),(1119,69826572148783),(1120,12483289155),(1122,5704802324),(1128,76170222400684867748831252),(1129,21103786602889484075227631107900047366),(1130,2147688455),(1132,837758601132458012),(1134,1076452127142633570),(1136,1135035763589218428),(1137,3959676953),(1139,16643981336),(1140,116560581771348),(1141,139104395952296),(1144,2550341651),(1145,6174711875),(1149,67076786634811),(1150,68725584339012),(1153,1466426),(1155,544991085953884196),(1157,58830852235332),(1160,549493036313698323),(1162,8389091373),(1163,8892398122548403322938),(1165,468429892758446148),(1168,16711630906),(1174,9335119980317432561722),(1177,16980336853),(1178,959368986084155450),(1179,101166412464273),(1183,463922444504834121),(1185,4058752127208035762198),(1186,17282033001073361610727133560252383248),(1189,990910679707459780),(1191,508960090515644448),(1192,563007134804705316),(1193,572019281996030025),(1194,2576145827663652890332513010057222),(1195,563007134804705348),(1200,463918595274227737),(1201,47833453600787),(1203,463922444504735766),(1206,14228693133),(1208,16174620838),(1213,57181383057444),(1216,36874525160251198638628890),(1220,9335169524312118607992),(1227,69826572509243),(1228,572025879736934462),(1229,563003285104205849),(1232,3726679198787327729689),(1234,4169459613248057319446),(1242,1085497817693896828),(1244,12349366420),(1246,14832099453),(1249,544991085953884180),(1252,16644210808),(1253,57181517660167),(1255,9076798001594171441305),(1257,2023572),(1258,572025878327173149),(1259,12349014074),(1265,14295646361),(1271,68724644610077),(1272,463922444504809545),(1274,21104030014093995831937954097104289798),(1276,507911),(1277,12550864917),(1281,2576145822525201603098079853150214),(1282,125352446599271),(1286,102815611846684),(1288,116559575195732),(1290,1135008272040009852),(1291,14295695513),(1296,76473450488741795449733144),(1297,454916894383251476),(1299,277327888645634569459906846740),(1300,137451705688234),(1302,1134996176539451420),(1304,101165270777880),(1306,15052975561944064507934),(1308,6980149315),(1311,47832917041177),(1314,1130532163022184611),(1316,8412706208291128246413),(1318,1108014715043799218),(1320,69824827318297),(1324,101165337886748),(1326,116560581263418),(1329,436896998315237401),(1331,144131132672335880),(1336,8389484636),(1337,68725651120157),(1344,69827377340445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443103,get4 s2443103 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443103 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f41fd84ed0849 0x9541fd419183f2 0xc74370420787fe 0xc7436b42ad8eae) (w 0x26415688230e42 0x48c20a8105065a 0x100413b8489024e 0x19402484ed00ae)) (q (w 0x111c19384450562 0x12cc1668191040e 0x5c40fc800f005e 0x1444286808700ba) (w 0x9dc19484468093 0x5cc02c81c10a22 0x16419440498092 0xeac288815d02e6))) (q (q (w 0xde40ec41058092 0xb440e0826b024e 0x111c193844504ee 0x1241d483ab020a) (w 0x2382024c511010e 0xe54227408790c6 0x13dc1378105864e 0xeb41d783df109a)) (q (w 0x52441f80870752 0xee41a781bb03ee 0x87407d412385f2 0x1ba4528875281f7) (w 0xee40a488630d22 0x3ec2274171843a 0x16e412f83270856 0xb7c12e85d50912)))) (q (q (q (w 0x3ee0b881f70246 0x1dc091c7130961 0x5c61b38149023a 0xea409480d70801) (w 0x100206bc14d089e 0x142406b838f02e2 0x524054827b05b2 0x1cfa06bc14d05f2)) (q (w 0xea094c41b0832 0xee2888181064e 0x6b40de817d0109 0x5c62dc8076810b) (w 0x13d421e812b03a5 0x192095c17d0786 0x9ea0b9c26504c6 0x16e4082419189a6))) (q (q (w 0xf0c13181730826 0xea082c83f09de 0xec415141c183c6 0x1c4a0e9c34d08d6) (w 0x70c1b341d98762 0x5240e9817182e2 0xd320e9c2f9094e 0x52417c81710902)) (q (w 0x10040c84171894e 0x2d44dc82da840f 0x141410383e310ca 0x52417c81d302e2) (w 0x74e0a486c482e3 0x21aa103c1710436 0x9dc13086ab048a 0x13942dc88630146))))) (q (q (q (q (w 0x14141dc839110c6 0xf8c10381710436 0x129c17c88b300ae 0x22ca103c1710436) (w 0x5c410d820707be 0x2120b8c2f9094e 0x5c41dc8149010e 0xb84043c2f907be)) (q (w 0x1260da8048840f 0xac419d815d05b9 0x12a40b8820700b6 0x275436241b5810e) (w 0xb341f683b90292 0x6d4103c17d010e 0x6d42d082dc836b 0x81c29741b5810e))) (q (q (w 0x12a40da81fb067e 0x7ec0568543010e 0x76401d4087836a 0x111c16f8077069a) (w 0x78c0c885110802 0x5c417c81490436 0x48c200403b810e 0x1424223819100ee)) (q (w 0x48e04382f90292 0x6d60b988630d89 0x48c28881e706ce 0xec0b883b90292) (w 0x7664de86c48247 0x13d2103c1490076 0xd34254820702fa 0xbe40a485c304da)))) (q (q (q (w 0x9da103c12302e2 0x14442238327036a 0x5c41dc8149040e 0x57402441b58076) (w 0x16c2fb83ad0756 0x21407d8175005e 0xbe409181b50966 0xee01d808702e2)) (q (w 0x1d5c39080a31385 0x76410d81c08093 0x35a02dc1710292 0x1c4a02dc05b043a) (w 0x52417c834d07be 0x254082408785be 0xeb41d4849d010e 0x5c427783c307be))) (q (q (w 0x16c043c3ad0752 0x6440ff840081af 0x524361821b03c6 0x35e41f80d705f2) (w 0x3ee0fb82610ba9 0x41611984130b11 0x18bc2d683370185 0x5540d884eb02c2)) (q (w 0x206c15484610fbe 0xac22981050ea6 0x1c3439086c50256 0x35c0a484fd0cde) (w 0xa4407189f08187 0x91c3c540e38552 0x127c25484a70186 0xfb40a482f9069a)))))) (q (q (q (q (q (w 0x48e13084ee8187 0xee40618a730ead 0xd3a061c3ed0292 0x55612288450436) (w 0x1174071802d0255 0x145428b854b0a9a 0x126c0aa85750a8e 0x22cc082827d0c96)) (q (w 0x17dc007800d0c0e 0x30c166848b0e7e 0xf7c06b82f90772 0x29cc1f640c387da) (w 0x104c1e140e38772 0x126c2ec41558466 0x57639087570e9a 0x6c61dc891b00ad))) (q (q (w 0x30c0d8829300ad 0x106c20c86068363 0x14e441486d6836b 0x57430381bd08a6) (w 0xee44058099065e 0x5c40aa87190e2e 0x30c0d882f9036a 0xf0a0dec0d70292)) (q (w 0x90c07241c193a6 0xe9c2eb85750222 0x22422585af0a9a 0x57c0e0840306da) (w 0x1c6419786510dda 0xa6400c809902aa 0x2243ef803a8113 0x1c5c420880b02ba)))) (q (q (q (w 0x5c40aa87190772 0x127c06b81b1036a 0x6f416f8401059a 0x2260a480c305f2) (w 0xb40d6812b0d61 0xbe40448a050936 0xed42b7408981ae 0x1fc10881670b5a)) (q (w 0xdbc4b184ef0496 0xec49f82a90806 0xcbc4208019051e 0xee40aa87511016) (w 0x57406b86ff0cc6 0x1c6c0a483b901ae 0x22409480c30e8e 0x15a00cc17105f2))) (q (q (w 0x38c357403b87be 0x6425984c30076 0xf7c3a6403b85f2 0x52427e803b078a) (w 0x48c48b403b8032 0x1e2c4f882430806 0xec0b884c3065e 0x21c303814911c2)) (q (w 0xee00c84b305f2 0xe242778127018d 0x8cc209837506fe 0x21203fc00d0bee) (w 0xa2c03f869d0076 0x5c4043800f001a 0x3e17c80190966 0x26f4007401980b6))))) (q (q (q (q (w 0xee12880de801f 0x65c00c87b10d89 0x5241f483df11c2 0x116c1dc815c80b7) (w 0x52402d883f0ebe 0x6600c851280b7 0x20a203fc0b31049 0xbdc08540858166)) (q (w 0x1fe059807f06c6 0x67c231408787da 0x30e172827e8113 0x42a063c3810451) (w 0xfb41c084d31492 0x37e3d3867e81af 0x13d2071c10f0471 0x55415840e5805a))) (q (q (w 0xecc0d78419005e 0x142a085c17d08ce 0x15644c041118466 0x102070c44b01c2) (w 0x6b40724041861e 0x3960be802d02e6 0x15ba091c1350869 0x38a093c40f05d2)) (q (w 0x1502071c36904ce 0x4a629883c30876 0x15f437d84bb07f9 0x7840b9412b8afe) (w 0x59e059820882bb 0x13620b8c14f126d 0x92c1b889430806 0xbbc19380e4832f)))) (q (q (q (w 0x5ea0cfc02d0a22 0x2cc11f416d82da 0x12e531804a835f 0x6c624884dd0a01) (w 0x96c4fa862b06f5 0x43406541bd8a92 0x104c092410d80da 0x4961b484ef09ea)) (q (w 0x5f2071c1f701c5 0x13bc11c850b037e 0x134c1b541bf86d2 0x3c28740eb81d6) (w 0x99416c400f889a 0x8740a2827504f6 0x1af431c88088383 0x81e16c876a83b3))) (q (q (w 0x13d211fc2610a15 0x107c184425d84c2 0x41e04c810684bf 0x99e13a82650611) (w 0x9a4032426d84f6 0x177c0b140658386 0x242c00b84570596 0x126c4e1846308ba)) (q (w 0x93c34840178526 0x1461eb805082c7 0x5a134c3531165 0x126c48d88fd07a6) (w 0x27422e428f8526 0x142a04ec49709d2 0x104c1b4815500ca 0x5842e640658466))))))) (q (q (q (q (q (q (w 0x241c4e1891b08ba 0xab6149849b11fa 0xd7a0d3c247034d 0x21a165c3ed0166) (w 0x3ac11d408789a6 0xb361b4826103ee 0xb2211fc369047d 0x97c0df42c984c2)) (q (w 0x38c2dc84af04ee 0x9da12fc26103ee 0x133c36142cf8b72 0xba61b48a2885c3) (w 0xc24280841f09b1 0x99c0c842ed838a 0x9b2133c4d30722 0x19ea136c14d043a))) (q (q (w 0x99c12f826d0212 0x99c136816284cf 0x91c3b486aa84cf 0x19e40a684d10592) (w 0x9da0a6c6c504ce 0x64226426789a6 0x42412f86aa8033 0x1ac2133c26704db)) (q (w 0x9140438057051e 0x984355854f0ae2 0x99a147c1d90d5a 0x764147849705da) (w 0x77c24c88b284cf 0x107c0b98459064e 0x126416241df8202 0x16e422184e5039e)))) (q (q (q (w 0x77c13b8101083e 0x73e13380110b86 0x5cc0a783270031 0x13bc27282ce8033) (w 0x442e181cf0032 0x9520e7c2e104ce 0x7dc1b685170006 0x245443486ab0d6e)) (q (w 0x7f20efc0c109fa 0x107c16c817308b2 0x8ec09080f283fb 0x21a435b82cd03ee) (w 0x440fe8101083e 0x100c11986b903be 0x12340cf410186d2 0x9dc220835c8243))) (q (q (w 0x146c1dc845d051a 0xdb42ba86b7065a 0x1aac121854f10d2 0xb640fe81210202) (w 0x1ae406081df0022 0x406201841f0466 0x1aac13081f7037d 0xb6400c4121922a)) (q (w 0x152c13f401984ca 0x5440d082e30a9a 0x91c35c88b30aea 0xb340fb8065109a) (w 0x11341dc845109aa 0x141c22e87df02c2 0x114c27285b904ee 0x40409084ef005a))))) (q (q (q (q (w 0x19428c86aa80cb 0x9dc283844d0772 0x139401685b9030a 0x404090801909de) (w 0x53417081cf03b2 0x86c0b840198d8a 0x6e2032c01902e6 0x40613a82730286)) (q (w 0x5ca088c4130221 0x194029412182e2 0xa2c0e640198032 0x26c00684130466) (w 0x3617a837d0bee 0xd0425381550d71 0xfcc051880b001a 0x15fc02b86fb0772))) (q (q (w 0x87412782130afa 0x52440182650c4e 0x2c081400d8032 0x129c1a0400b81e6) (w 0x1abc0d0809a80cb 0xfcc1f083ef05ea 0x93c313857f0772 0x200c0068111043a)) (q (w 0x1942be409b8032 0x13d40a4857f07de 0x26c00c8803001a 0x1b0c16186b0801b) (w 0x15c04dc6ad0c82 0x14c42bf862707e6 0x6440181d9001a 0x15f437d8064801b)))) (q (q (q (w 0x3610d800c80cb 0x200c2bf80650251 0x3ce00680190292 0x404277843f0afd) (w 0x26a080c80304ea 0x9ec1f981db01e6 0x5cc0a7857f00ae 0x200c0ec86270202)) (q (w 0x40204dc00d0032 0x26c079c17102e6 0x255a006c019001a 0x1e9421c8a710186) (w 0x15f42d1857e8033 0x30e18082688137 0x4e409884290a05 0x6c13f80190626))) (q (q (w 0x125c4ab895114e2 0x3044b340198f4a 0x4a614c891a8203 0xbfc48d83c7002d) (w 0x216406640178526 0x47e08f846c819b 0xe420b80710865 0x228a01cc5bb0c42)) (q (w 0x5453340718142 0x1d941ad8071099a 0x4d43ef815f08ba 0xd0200ac453092e) (w 0x1c6095879905ba 0x5ca050c3f70afd 0x9d2098c265040e 0x4c609882730282)))))) (q (q (q (q (q (w 0x342688a170255 0x4c610e81311006 0x91c1e887cd0dcd 0x20fc0e081bb0ebe) (w 0x15c2b989208283 0x1c7c39082250716 0x9d40ae827a829b 0x1d4a0a2c21d028a)) (q (w 0x894115805709ce 0x51424983170ebe 0x4c40a08011029a 0x50607681d9001a) (w 0xffa0a2c4930e41 0x273c210836105e6 0x34209838509e2 0x124c50a414d843a))) (q (q (w 0xb0c02b80b10ad2 0x514249866f0e1a 0x4c410e800d0382 0x124c268414583b2) (w 0x340988721029f 0x1d340a6875282a3 0x59440d84d10926 0x200428181c502f6)) (q (w 0x5140088151062e 0x4c410e802b001a 0x5060a081d9091a 0x5040a2c14f0d89) (w 0xfc2098c131001a 0x5062be82fb0742 0xee41fb888700ad 0x238c10685a90afe)))) (q (q (q (w 0x36422984df1006 0x61c0fa414d891a 0x7a407f881f007a 0xf2c1dd80a30532) (w 0xe201ec241026a 0x2ac16e40398b52 0x3fc250820281ff 0xd0407fc21b01de)) (q (w 0x53e37d857d0282 0x24139877b02e5 0x53c038821b03c6 0x34076821b01de) (w 0x1c640186fb0afa 0x9cc0a3c14702e5 0x22cc10d81e30012 0x12d437d857f0742))) (q (q (w 0x1d8a0a7c8030afa 0x5e20a8c01f0722 0x5cc131807d01aa 0x3bc0f1800904e6) (w 0x221c01c415d8436 0x298c4d0812f01a2 0x15c0af81610146 0x22cc1cd83e50fbe)) (q (w 0x4d40ae86ad0c82 0xee437d814f02a2 0x200c2be84b50afe 0x57c1ad814c8073) (w 0x190433c86ab0fbe 0x3ec24680ff0d5a 0xe400888030afa 0x28e4402801481f7))))) (q (q (q (q (w 0x4ac1c381351396 0xee4229801101f6 0xe41a0848d0afe 0x764006813100e2) (w 0x5640186fb0afa 0xe6139814704f5 0x38415b820f019d 0x114c198847b08f2)) (q (w 0x1122038c48f03da 0x13ba067c1ed049a 0x16b406740e18ff2 0x5cc09f827481f7) (w 0x86c01c81e108e6 0x1d7a097c0ed0073 0x4bc29f813f8926 0x3400a80ed0436))) (q (q (w 0x53601c8068828f 0x53e0a684930d21 0xfc3ef815f0079 0xf2c05183bb06aa) (w 0x38201ec8e30482 0x33c033831902e6 0x11fc03885ad09ae 0x17aa01fc241026a)) (q (w 0x78c10d897111ba 0x252c04c88d080e3 0xd407d40cf86ca 0x26406580d10172) (w 0x33c1cb833b06c6 0x1c84020803f0772 0x11740af8161051a 0x4d429e84530fbe)))) (q (q (q (w 0x1234249870d0cde 0x1c34337803d00ae 0xe4c0a6814f0926 0xf60a684930d8a) (w 0x1a1c01fc0b31055 0x4c400a803c8083 0x56006814703b2 0x25a01ec36904b9)) (q (w 0x25e07f86ab0bea 0x4ac27681f905b9 0x99405b8343012e 0x13d401e83c30496) (w 0x17417c80650682 0x34401857d0afe 0x39204bc01502fa 0x78c17785110102))) (q (q (w 0x20610d8015005a 0x540068237027d 0x5609780ed012e 0x1c3433782c30e41) (w 0x2c443e8204816f 0x124c10d80b71422 0x76400a8097001a 0x85c20b40cf8072)) (q (w 0xbf431284550aae 0x7b4471823d03a2 0x16040d587b70dd2 0xd6c3908317129e) (w 0x1c3434881350eca 0x33c249821b0cde 0x5436d8039001a 0x76404b80810022)))))))) (q (q (q (q (q (q (q (w 0x5404b8144802b 0x25c00a8069001a 0x20fc3af4015801a 0x92c21681728103) (w 0x10740a58172812f 0x692067c2270aa6 0x14b40c940e18752 0x64c06640fb8196)) (q (w 0x752066c0fb0272 0x3ee41f80ed0436 0x25ec22f87f50509 0x804293801e81ff) (w 0x4be3dd86348257 0xe443d3812b019e 0x200c01c809a819f 0xa6c2de80ba8257))) (q (q (w 0x246c45680cb01a2 0x2ee09a80a314c6 0x2ec01889330c0d 0x1bec0918063100a) (w 0x200c2bf83b90afa 0x4d417a81dd0022 0x3ec36d80cf0256 0x540ee800d03b2)) (q (w 0x1e2439187208063 0x37c3a6809903b2 0x34018821b1056 0x200406c80cc8177) (w 0x1c340b6845309be 0x1d340a9809903ae 0x1b1410d882b01be 0x28b2065c83f0ebe)))) (q (q (q (w 0x1b14415821b0f4e 0x12ac0ad40cf8062 0x20c03d807d01f2 0xc1413d826102e6) (w 0x1c8203dc1d70436 0x2ec34880cf1342 0x1b1410d80df0e9a 0xc6018800d03b2)) (q (w 0x1adc36e826104f1 0x2014153801880fb 0x19e200cc13507a2 0x131c020c4d10082) (w 0x20e00680310722 0x1f436e80e30905 0x131c299890313c6 0x914518407d87a2))) (q (q (w 0x541c8807d0aee 0xc4006808307a2 0x5403d80ec80fb 0x2ee10d80688107) (w 0x20ac067c0ab11d1 0x2ec26381670d6e 0xc42b6807d0192 0x9842c640e3801a)) (q (w 0x2ec2e1807b04e6 0x6207cc56d0192 0x3e400880510cb2 0x662b680c90176) (w 0x8243db81091269 0x2ec07180190f4e 0x15b400681d90106 0x1f406480150062))))) (q (q (q (q (w 0x106c210850a801b 0x6dc02b40158826 0xc61e381288033 0x147a028c4e30949) (w 0x1574393407d8946 0x20e17d883f0282 0x474135805901ed 0x78c00482730f6e)) (q (w 0x20c07680598436 0x20e1f3800d0102 0x20a071c6a31391 0x1d2a07bc00d0b62) (w 0x1f3c0bf883f010a 0x20c2b6883f01ee 0x340418a81001a 0xe8451040838022))) (q (q (w 0xe342bf86fb0afa 0x232042c4d10d22 0x94448887870312 0x23a046c55503da) (w 0x66422585d701d2 0x60c08a86aa811f 0x138c028821b0b1e 0x240c04782010aa2)) (q (w 0x57c0b08113011a 0x26446288ad0fbe 0x114c04289cb0062 0x20c0ec848d001a) (w 0x14441588b880a3 0x2ec10440518eaa 0x28b42d086c4811b 0x3a60068051000a)))) (q (q (q (w 0x3406480050119 0x160748051010a 0x15c05988830141 0x236059808c80a3) (w 0x32400280510e9a 0x342d88005810a 0x33a042c04100a3 0x20ac10d80510166)) (q (w 0x15b404280c900d2 0xf2c5134005800a 0x181a028c0a3026a 0xb7416d82d30586) (w 0x3bc3de85f904fa 0x17a2034c1d9043a 0xc435582410312 0x123404f84531396))) (q (q (w 0xa6c0ec83cb001a 0x230404c87bf115a 0x6ec10481d9001a 0x1a405b821d00ba) (w 0x1a6002808303b2 0x1a4041c1510d21 0x341e5883880d3 0x1a60028069048e)) (q (w 0x14603480510009 0x9442f4807d0125 0x12dc415406983da 0x1440ac807d81de) (w 0x27e10e8524810b 0x21602880850cf2 0x1a2050c55511f5 0x86c06f40698482)))))) (q (q (q (q (q (w 0x162067c74d016f 0x214002800d0192 0x23ac1fa88b280b3 0x1b1447583e50bfe) (w 0x14402c8057010b 0x1600880050926 0x2040a4883f0eb5 0x5bc3624051800a)) (q (w 0x166002814902c6 0x64402c804900a1 0x1410d814903c6 0xe9405c85c88093) (w 0x2843c381f31302 0x15540f682511022 0x19bc0ec8453003a 0x6443e186e90e1a))) (q (q (w 0x16410d834f03c6 0x52400680490e42 0xcec237401d800a 0x16c40887530702) (w 0x1ba402c81ed04a2 0x12402b821b069e 0x742d081d90292 0x5243628005001a)) (q (w 0x2a0400ec011000a 0x78c0c88049801a 0x2a2028c0050436 0x14433c821d0092) (w 0x86c0f181908093 0x3ac083806c80a3 0x134c125825704b2 0x1402880ec80b3)))) (q (q (q (w 0x16c123879080b7 0x16e006801d0a92 0x20fc02d81a30e95 0xb64289405b81da) (w 0xa9408d83230286 0xab2036c3810452 0x1440ec86b10c82 0x12402d801d000a)) (q (w 0x12403f80568093 0x1426988630772 0x34540801d001a 0x38a002c011003a) (w 0x76076821b0f4e 0x126002889f0019 0x1940e1855d09f5 0x16e00284fd001a))) (q (q (w 0x12600682510091 0x76400e89a111cd 0xbaa032c74b0e3e 0x1e203fc3d50622) (w 0x4cc0e480350636 0x8bc0c5807f0076 0x15540f68241018a 0x14c168824b0dce)) (q (w 0x7410d88e702e2 0x1c2400686c300ca 0x1d2c14980050cd6 0xee0ff81d90e3e) (w 0x87c11b804913ad 0x18a201dc0ed0076 0x822024c0ef0f32 0x1341b94065862a))))) (q (q (q (q (w 0x1fdc45782f1117a 0x28e4045835b0062 0x1427e86db001a 0x1042026c03b03b2) (w 0xc0c08f861304b2 0x57c0e482e5063e 0x137c28084ff08ba 0x137422987df01b2)) (q (w 0x340ec84fd0db6 0x10da03cc03b000a 0x1fe4468a030a8a 0x2063dd80ef0c51) (w 0x5841bb803100d1 0x1904268809f009a 0x76406480810d5a 0xec00284fd0db6))) (q (q (w 0xae40664069801a 0x82400f80990226 0x22c0af816102ea 0x1a4022804d006e) (w 0x341ad8a390062 0x76427e803b0db6 0x27ec4534031800a 0x9431d82190c8e)) (q (w 0xc438c404d8046 0x3401d8045009a 0xcca018c21b00d2 0x1edc36b8705117e) (w 0x44c22f835b08ae 0x1b6c0ec8175003e 0x14006803b09fa 0xec0ec87df0436)))) (q (q (q (w 0x28627087a0809b 0x149c00f88c1019a 0x1edc10482010132 0x764026815f02c2) (w 0x3401d84fd0db6 0x7e328821b000a 0xc400f80650e89 0xec02280ef0436)) (q (w 0x1c843588069001a 0x2bc4328288803f 0x1c1438c816502ea 0x27e403c86d7147e) (w 0x16c04081631182 0x5c402982d10496 0x7c00680ef0436 0x86c024401f8d62))) (q (q (w 0x15c024c6b10063 0x76200fc721003e 0xec27e86db0642 0x23c2026c005001a) (w 0x7442d485e702d6 0x1b6c050405b841a 0x14006803b09fa 0x32403e8a1080cb)) (q (w 0x7c10e82e7013e 0x1a60ec80050076 0x1fa03cc2c309a1 0x1340228113128a) (w 0x136c032835b1472 0x3428181c509fe 0xc5c27e803b0db6 0x56403fc1d9000a))))))) (q (q (q (q (q (q (w 0x1400f821b05ce 0x1f2040c03b03b2 0x7c10d808100fe 0x115c0af82c080fb) (w 0x16c01982be80ff 0x8402281130b96 0x8403e807f0cf2 0x13451c835b00ca)) (q (w 0x13f436d81d9062e 0x7c002800d0076 0xf641a0405b80d2 0xfac31385830a52) (w 0x3bc17380570862 0x76400284fd0436 0x2212034c01f0076 0x28e416189c307e6))) (q (q (w 0xac402a84fa80fb 0x148c06383d9068e 0x22cc2c1819b0a52 0x1adc21883eb0c4e) (w 0x134034864100fa 0x1b6c0ec805b0426 0x14006803b09fa 0xb9c067404d803e)) (q (w 0x76402686c50436 0x7e00f80050076 0x7a00cc5490031 0x1342026c00d0f9e) (w 0x13600f804d048e 0x7240af88ab011d 0x2f405c81bd01fe 0x19414d810d0182)))) (q (q (q (w 0xf4c121809d1102 0x69c43185710782 0x152432886ed0d02 0xec36d801f0032) (w 0x3400284fd03b2 0x13435887170436 0x6bc3d386d48033 0x15c412382430f32)) (q (w 0x3400f85490436 0x234a00cc6b10032 0xf341ad83170226 0x7c41c1404d877a) (w 0x20441ce851d03de 0x140ec813b0b22 0x156006801f0a92 0x140427f82b50111))) (q (q (w 0x15c41b7836d0b16 0x13f436d801f0a92 0x3401d81d9000a 0x29c0af85a480b7) (w 0x146c19b830708be 0x304086805500b6 0x1942a48571048e 0x7c00c8863009a)) (q (w 0x76427e803b0db6 0x2972026c00d000a 0xec0ec891505ce 0x86c00c801f000a) (w 0x1e9c059848480ab 0x15c41dc82470f32 0x152410d805510c6 0x19e202ac00d003e))))) (q (q (q (q (w 0x1e41e083d3013a 0x16e32086ad0526 0x2ec06b804d0d71 0xf7405989e30722) (w 0x91c0fb805b0d6e 0x245443185710d56 0x6402a86ad0c82 0x15b4002803b03b2)) (q (w 0x16006801f0a92 0x157c06183f91165 0x5a00cc2f50136 0x76424d80051472) (w 0x7e00281dc802f 0x3ec00b80110e42 0x16c4006401780ae 0x136431800c8077))) (q (q (w 0x5243628149016d 0x11c0ad40558022 0x2b42bd80d305ba 0x14403b81710f4e) (w 0x14415821b069e 0xb440ca40478022 0xf7c1f486ab1166 0x14036813704a6)) (q (w 0x1540238011001a 0x5a4271812680b7 0x206c230807506e2 0x126c2a484530552) (w 0x19606081d9001a 0x4b408784c90815 0x170c13b84af08a2 0xb42034c1f7000a)))) (q (q (q (w 0x1a4125826f0556 0x142e18007001a 0x1c1ef8560800f 0x2944355806502ee) (w 0x1402d86b90182 0x3402a86410d5a 0x3b400886790d62 0x1404a4007808e)) (q (w 0x22c2003c0070022 0x114c26e89990366 0x3424b8549000a 0x91449a404783b2) (w 0x86c05987b70f4e 0x1562a485711056 0xfac25e405b801a 0x16e02d80b70436))) (q (q (w 0xfac49980c30b05 0x1524001808680cb 0x1403286c503b2 0x16c00384fd001a) (w 0x1e168840c8007 0x114c26e84df0669 0x16e002800d03b2 0x1e52032c2c303b1)) (q (w 0x4410e81d905ce 0x30a034c005012a 0x84c2c184751012 0x1de1eb804c80db) (w 0x1c8410988890b05 0xfbc17a860680f3 0x270c39080790426 0x58c05181d9000a)))))) (q (q (q (q (q (w 0x1a600685cf00d2 0x1a6034800300ad 0x92c1ed889702d9 0x86c1388099145a) (w 0x1c3436281d71056 0x3403484d3000a 0x1b61f9806c80f3 0x1b1402880790021)) (q (w 0x1b6002806900da 0x152445f86ef09f1 0x76424b800d1472 0x11c14d834b0dae) (w 0x220417388a709d2 0x764173868103b2 0x129400d8156808f 0x1154457890b09b6))) (q (q (w 0x17c42f985e10332 0x76451c8005001a 0x92411680468037 0x125c1e083d30036) (w 0x15240ec8571000a 0x2e40734047801a 0x238c3c386bf0126 0x28e4023839114a2)) (q (w 0xf041e9801b0492 0x14034849710c6 0x1b42a481d90ae2 0x6e03484d1001a) (w 0xaec38284770469 0x126c14986ab11fa 0xc3419386b1000e 0x20d426b8403001e)))) (q (q (q (w 0x1ab41258409080e 0x442e1805104ee 0x764269806d0036 0x15c0348005001a) (w 0x17ec43840078006 0x1441f875f05ea 0x22007c077000e 0x134c00286c303ae)) (q (w 0xacc41f8007001e 0xec001c0070006 0x1a22004c06b000f 0x87452c400f82ea) (w 0x19e410d85b48037 0x1e9c097401b8036 0x1344007819c8077 0x6c2aa8251112e))) (q (q (w 0xc022800903b2 0x18a2004c00d01f6 0x8743d387bb00ca 0xc00483cb11e6) (w 0x8641bb400981f6 0x340048023004a 0x22f2004c0070106 0x4ec51183cb103e)) (q (w 0x92c04c8a2d0a5a 0x44c182882b0196 0x2400380050d8a 0x76424b800d0116) (w 0x2832007c00301f6 0xe2c021401b852e 0x3bc46c401b8036 0x1400d86ab1056))))) (q (q (q (q (w 0x11e00280188087 0xa2426b84dd09e5 0x2ac04987050a4e 0x86c41580ef0402) (w 0x3c0068043008e 0x95c0e588aa801f 0x25542c78005117a 0x3ec0ec84970116)) (q (w 0x1d940308003001a 0x4d40518063103e 0x34001800f0796 0x228c00d400f8012) (w 0xc00282831182 0x6a021c009001a 0x86432388a70146 0x10c0078023004a))) (q (q (w 0x26004800d000a 0x240018007002d 0x2602080078692 0xa741578291058d) (w 0xc18b81d9057e 0x5e0038056801f 0x5c064808d0005 0x20ac00c40098012)) (q (w 0x13c00480050166 0x1bc0074005800e 0xc1e8804c8013 0x2dc362400f800a) (w 0x1c007874d002f 0x255426d8008801f 0xdc008400989fe 0x340018045003e)))) (q (q (q (w 0x2200cc1d9091a 0x443b28049062e 0x4d41df805d0db6 0x340018045000a) (w 0x94401a80fc8013 0x2640f5893501a2 0x20ac3d382010f6e 0x1409a800d0436)) (q (w 0x16c008401f8006 0x123400c801f010a 0x4d446a81130012 0xc00681d9000a) (w 0x15c1c3800f0ada 0x163838003800e 0x1400180070b55 0xc1c586ac8007))) (q (q (w 0xe001800d1182 0xacc001883f03fd 0x116c001c003000e 0x1e2f68002800b) (w 0xb2a004c0c90119 0x1aaa006c3810676 0x30415e800f80b2 0xac402886b914a2)) (q (w 0x4400483ed001a 0x12cc21080728013 0xbc39d83c30562 0xb4072803d035a) (w 0x1c16a800902fa 0x1a004c0030022 0x3600880079502 0x67c288830d1335))))))))) (q (q (q (q (q (q (w 0x3401680e503ce 0xc00882d50012 0xfc059818e8013 0x20bc49a400d876e) (w 0x6610487b70f4e 0x291200fc0c90176 0x7dc31a84ed149a 0x94c0ba83390d56)) (q (w 0x8e00183810676 0x30443184050f9d 0x1541db80230d72 0x1ec1364023803e) (w 0x11ac150810a804b 0x8c00f80250006 0x2600484fd001a 0x156a006c4670005))) (q (q (w 0x5a00fc33d068a 0x1c1c1c340098012 0x130c00140098012 0x8e2348002802f) (w 0xa012c4cb0005 0x11ac001402d8982 0xd625c8002805f 0xa01bc92d0005)) (q (w 0x2624001403f8ee2 0x10e21380028083 0xa023c9b50005 0x1c4c00140498d0a) (w 0x13e2568002809b 0xa02ac0f10005 0x205c001405988fa 0x176243800280b7)))) (q (q (q (w 0x12a001c20b0005 0x1e641434005800a 0x12e017821b01de 0xcec1a188730c69) (w 0x11402a86b902ea 0x189a025c04b0012 0x7fc004804b00aa 0xd400f80488097)) (q (w 0x5f402a800d005e 0x134014804b0012 0x15401283a28013 0x961518022803f) (w 0x80a014c5d10279 0x21ca01ac1fb0156 0x265c00440498836 0x54211800a8097))) (q (q (w 0x8fc01e82e90476 0x104c0fb826106d2 0x8ec08181248017 0x7dc1b482610472) (w 0x173c02580f4802b 0xe41d088b2807b 0x16402a86fb0afe 0x2416f80e080c3)) (q (w 0x1964a9800880c7 0x45c1ce825b1469 0x22c443181c70392 0x242a481b1112e) (w 0x1ae08286de80d3 0x1d4a036c1d30021 0x1be0048721134a 0x86c3d380350c51))))) (q (q (q (q (w 0x2cc02640738d62 0x25c431a40778412 0x8040c681fb01ba 0x2400b85c30f4e) (w 0x7ec00c80b480f3 0x2ec03b82010412 0x7e402d40198ada 0x13414380b1085e)) (q (w 0x87401d8221005e 0x8a02dc0190077 0x3c013402392da 0x1ae41548a510182) (w 0x1441f680b30232 0x19e4026800900e6 0x3e02d801100a2 0x944355821b0615))) (q (q (w 0x152400d88970496 0x3044d2401b8012 0x1374320867900d2 0x240c40440518012) (w 0x134c00d891500a2 0xc076401b80e6 0x6c0074003803a 0xe268805b0006)) (q (w 0xa007c1650e09 0xf2003c011000e 0x20ac3d38535126a 0x2410d838b0a92) (w 0x15ac0f286348037 0x13c02186ab1166 0x225c1db824b04a2 0x1ac42e780510d6e)))) (q (q (q (w 0x16c00485490036 0x1b9a001c0070006 0xc076838b0096 0x1ba2001c03b000e) (w 0x1b141c58971001e 0x1c72003c011007e 0x1a007c721007e 0xe6400940078006)) (q (w 0x1c6440480310027 0x6e004802b0d62 0x1b141c5804b0dd1 0x114032801a803b) (w 0x1b5a00dc0070a7a 0xda01ec6b10716 0x15f402c88b30716 0x7402a801f0426))) (q (q (w 0x1c001801b0096 0x1b9c02580068007 0xe00180ed0716 0x24064899706ed) (w 0xf2001c003000e 0x20b2003c073105e 0xe443680710a2a 0x6e00480030716)) (q (w 0x1aac00ec82f00ed 0x125400d87a7002a 0x15b405d8079000e 0x5600480030022) (w 0x6e10d85c71055 0x92c06081110e31 0x5940da8211042a 0x25c40f1805d03da)))))) (q (q (q (q (q (w 0x443588681007a 0x86c00d8180803f 0x45c195401b83c6 0x9c1b8807502d2) (w 0x1ae415480c112c2 0x1aac12f82cd0016 0x8a005c0090c82 0x8e004802b020a)) (q (w 0xaa451f80c1032d 0x6a2013c009092a 0x5e00b85c30046 0xa541cf802901a1) (w 0x19c0008033014a 0x92c0b980970462 0x240f684d304ee 0xf5c051886a8003))) (q (q (w 0x141400640238486 0xb64132823309de 0x5c12180230002 0x41402b88e30a9e) (w 0x9c35c80090056 0x6c35686790016 0x4400a801f092a 0x1b52000c0090006)) (q (w 0x2e01a87a70f6e 0x2ec005899b1461 0x1c18b801d0ada 0x1ea003c56d0176) (w 0x2e358803d122a 0x44420181010d71 0xe2c1308369037e 0x1aa00ac00903ee)))) (q (q (q (w 0xf5c28b8057017e 0x21b4539857113de 0x1aac369803900f6 0x124427e802b002a) (w 0x28c200ac0090016 0x5600380150722 0x9c35c81050099 0x5448a807b0cf2)) (q (w 0x2401580070016 0x122000c0030002 0x15a4023802d06b2 0x354209800d005e) (w 0x17ac4b084e50ea6 0x2ec4b881e302ca 0x4401f86910d8a 0x240008003001e))) (q (q (w 0xc40028716800f 0x1944358868100e6 0x4c10040058dda 0x1d4c004802b016e) (w 0xa0414f86c50176 0x400283170042 0x24003853d0922 0xee423880608017)) (q (w 0xc00580550afe 0x40418007000a 0x4400d806c800b 0x1ac410d80f2800f) (w 0x484029400b8e42 0x100c1b8400d8436 0x135c037400f89de 0x30451f824b001e))))) (q (q (q (w 0xe2c37487530552 0x2441bf400f8012 0x14ac2948265040a 0x8cc015815509de) (w 0x4600480030826 0xdfc06d805f0121 0x14ac2948419040a 0x2400184130056)) (q (w 0xb5c25380248027 0x104c0088013034a 0x86c00781050466 0x13f40b1802b0d8a) (w 0x4002800b000e 0x22ca000c0090006 0x16437d8213001a 0xc002800100aa))) (q (w 0x149c03140018076 0x15f42bf88090082 0x88c3af8055007e 0x407680010006) (w 0x3b4001800d0032 0x3b0002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h54 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443103 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2380,Z3644⟩,⟨(R u71 Z367 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2641 u113 113) u116 116),(R Z3948 u100 100)⟩,⟨(R Z678 u142 142),(R u37 (R u7 Z1973 7) 37),(R (R (R Z2881 u54 54) u64 64) u184 184),Z4092⟩,⟨(R (R Z1022 u82 82) u116 116),Z2250,(R (R Z3209 u94 94) u122 122),(R (R Z1022 u82 82) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1434 90),Z2420,Z3752⟩,⟨Z451,Z1755,(R u37 Z2712 37),Z3973⟩,⟨(R u71 Z742 71),Z2034,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4112 u100 100)⟩,⟨Z1093,(R u37 Z2290 37),(R Z3262 u128 128),Z1093⟩⟩,⟨⟨Z267,Z1508,Z2468,(R Z3899 u20 20)⟩,⟨(R u27 Z503 27),(R (R Z1844 u44 44) u164 164),Z2791,(R Z3995 u20 20)⟩,⟨(R u96 Z790 96),(R u121 Z2102 121),(R (R Z3101 u122 122) u128 128),Z4130⟩,⟨(R u71 Z1172 71),Z2335,Z3382,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z331 71),(R u96 Z1583 96),(R (R Z2565 u58 58) u178 178),Z3926⟩,⟨Z605,(R u101 (R Z1904 u69 69) 101),Z2815,Z4059⟩,⟨Z883,(R Z2167 u122 122),(R u121 Z3138 121),Z4167⟩,⟨(R u96 Z1225 96),Z2358,Z3491,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2388,Z3663⟩,⟨(R u1 Z389 1),(R u101 (R u65 Z1698 65) 101),(R Z2646 u113 113),Z3952⟩,⟨(R Z702 u94 94),(R u101 (R u71 Z1999 71) 101),Z2901,Z4097⟩,⟨Z1028,Z2256,Z3226,Z1028⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1438 96),Z2432,Z3756⟩,⟨(R u90 Z469 90),Z1773,(R u101 Z2734 101),(R Z3980 u20 20)⟩,⟨(R u71 Z749 71),(R Z2059 u100 100),(R u121 Z2940 121),Z4116⟩,⟨(R (R Z1128 u82 82) u94 94),(R u101 Z2304 101),Z3319,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z1521 u26 26) u32 32),(R Z2482 u128 128),Z3908⟩,⟨Z546,(R u37 Z1879 37),Z2795,Z4004⟩,⟨(R u96 Z800 96),Z2117,(R u57 Z3106 57),Z4136⟩,⟨Z1198,Z2341,Z3388,Z1198⟩⟩,⟨⟨(R u7 Z336 7),Z1595,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3932⟩,⟨(R Z623 u5 5),(R u37 Z1910 37),Z2829,Z4063⟩,⟨(R u27 Z935 27),Z2185,(R u121 Z3149 121),(R u27 Z935 27)⟩,⟨Z1231,Z2366,Z3505,Z1231⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2401,Z3689⟩,⟨(R u65 Z415 65),Z1724,Z2652,Z3958⟩,⟨(R u7 Z716 7),Z2023,(R (R Z2910 u116 116) u128 128),Z4101⟩,⟨Z1058,Z2265,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1058⟩⟩,⟨⟨Z141,(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u90 Z482 90),(R Z1813 u100 100),(R Z2748 u113 113),(R (R Z3987 u20 20) u100 100)⟩,⟨Z765,(R u57 Z2070 57),(R u121 Z3026 121),Z4121⟩,⟨(R u7 Z1148 7),(R u101 Z2317 101),Z3324,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u27 Z1566 27),(R Z2487 u128 128),(R Z3915 u100 100)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1889 101),Z2802,Z4014⟩,⟨Z806,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3116 57),Z4141⟩,⟨(R u96 Z1213 96),Z2345,Z3441,(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 Z341 7),(R u96 (R Z1653 u94 94) 96),Z2600,Z3936⟩,⟨(R Z646 u69 69),(R u101 Z1935 101),Z2837,Z4083⟩,⟨Z956,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190),Z956⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2370,Z3601,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2411,Z3703⟩,⟨Z440,Z1729,Z2659,Z3967⟩,⟨(R Z728 u143 143),Z2029,(R u57 Z2925 57),(R Z4106 u100 100)⟩,⟨(R Z1075 u69 69),(R Z2275 u100 100),(R Z3258 u128 128),(R Z1075 u69 69)⟩⟩,⟨⟨(R Z164 u20 20),(R Z1495 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨(R u27 Z496 27),Z1831,Z2784,(R Z3991 u20 20)⟩,⟨Z776,Z2086,(R u121 Z3039 121),Z4126⟩,⟨(R u71 Z1165 71),Z2329,Z3351,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1572 27),(R u57 Z2499 57),Z3921⟩,⟨Z596,(R u101 Z1895 101),Z2807,Z4054⟩,⟨(R u1 Z823 1),Z2152,(R u57 Z3124 57),Z4157⟩,⟨Z1221,Z2349,Z3469,Z1221⟩⟩,⟨⟨(R Z360 u136 136),(R (R u96 Z1657 96) u128 128),(R (R Z2615 u59 59) u179 179),(R Z3940 u20 20)⟩,⟨Z653,(R u101 Z1939 101),Z2855,Z4087⟩,⟨(R Z1017 u82 82),Z2219,Z3192,(R Z1017 u82 82)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2375,Z3613,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u90 Z1337 90) u94 94) u122 122),Z2382,Z3645⟩,⟨(R u71 Z368 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2642 u113 113) u116 116),Z3949⟩,⟨Z685,(R u37 (R u7 Z1974 7) 37),(R (R (R Z2885 u54 54) u64 64) u184 184),Z4093⟩,⟨Z1023,Z2252,(R (R (R Z3210 u94 94) u122 122) u128 128),Z1023⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1435 90),Z2427,Z3753⟩,⟨Z453,(R (R Z1760 u66 66) u100 100),(R u37 Z2716 37),Z3977⟩,⟨(R u71 Z745 71),Z2051,(R u121 Z2935 121),(R Z4113 u100 100)⟩,⟨(R (R Z1099 u54 54) u150 150),(R u37 Z2291 37),Z3263,(R (R Z1099 u54 54) u150 150)⟩⟩,⟨⟨Z287,Z1509,Z2470,(R Z3900 u20 20)⟩,⟨(R u27 Z509 27),(R u37 Z1873 37),Z2792,(R Z3996 u20 20)⟩,⟨(R u96 Z794 96),(R u121 Z2106 121),(R (R Z3102 u116 116) u122 122),Z4131⟩,⟨(R u71 Z1175 71),Z2336,Z3384,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z332 71),(R u96 Z1588 96),(R (R (R Z2567 u54 54) u58 58) u178 178),Z3927⟩,⟨Z609,Z1905,Z2817,Z4060⟩,⟨(R (R Z885 u20 20) u26 26),(R Z2168 u122 122),(R u121 Z3142 121),(R (R Z885 u20 20) u26 26)⟩,⟨(R u96 Z1226 96),Z2359,Z3495,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1353 27),Z2389,Z3665⟩,⟨(R u1 Z392 1),(R u101 (R u65 Z1703 65) 101),Z2648,Z3954⟩,⟨(R Z704 u94 94),(R u101 (R u71 Z2000 71) 101),(R (R Z2906 u116 116) u128 128),Z4098⟩,⟨Z1032,Z2259,Z3231,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1439 96),Z2434,Z3757⟩,⟨(R u90 Z472 90),Z1787,(R u101 Z2736 101),(R Z3983 u20 20)⟩,⟨(R u71 Z751 71),(R Z2060 u100 100),(R u121 Z2941 121),Z4117⟩,⟨(R u7 Z1139 7),(R u101 Z2307 101),Z3321,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z306 7),Z1553,(R Z2484 u128 128),Z3912⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1880 37),Z2796,(R Z4005 u100 100)⟩,⟨(R u96 Z801 96),Z2122,(R u57 Z3110 57),Z4137⟩,⟨(R (R Z1203 u20 20) u32 32),Z2342,Z3390,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u7 Z338 7),(R Z1605 u91 91),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3933⟩,⟨Z628,(R (R Z1931 u54 54) u166 166),Z2830,Z4064⟩,⟨(R Z940 u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121),(R Z940 u20 20)⟩,⟨Z1235,Z2367,Z3506,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2404,Z3690⟩,⟨(R u65 Z418 65),Z1726,Z2653,Z3959⟩,⟨(R u7 Z720 7),Z2025,(R (R Z2911 u116 116) u128 128),Z4102⟩,⟨Z1060,(R Z2270 u100 100),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1060⟩⟩,⟨⟨Z156,(R Z1472 u157 157),(R (R Z2457 u44 44) u176 176),Z3825⟩,⟨(R u90 Z485 90),(R Z1814 u100 100),Z2780,(R Z3988 u20 20)⟩,⟨Z769,(R u57 Z2074 57),(R u121 Z3027 121),Z4123⟩,⟨(R u7 Z1149 7),(R u101 Z2320 101),Z3325,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1568,(R u57 Z2490 57),(R Z3916 u100 100)⟩,⟨Z583,(R u101 Z1890 101),Z2803,Z4051⟩,⟨Z811,(R (R Z2142 u58 58) u170 170),(R u57 Z3117 57),Z4145⟩,⟨Z1215,Z2346,Z3443,Z1215⟩⟩,⟨⟨(R u7 Z342 7),(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2601,Z3937⟩,⟨(R Z647 u69 69),(R u101 Z1936 101),Z2839,Z4084⟩,⟨(R Z964 u91 91),Z2201,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z964 u91 91)⟩,⟨(R u57 Z1253 57),Z2371,Z3602,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u90 Z1431 90) 96),Z2414,Z3706⟩,⟨Z441,Z1732,Z2661,Z3969⟩,⟨(R u71 Z733 71),Z2030,(R u57 Z2926 57),(R Z4108 u100 100)⟩,⟨Z1076,Z2276,(R Z3259 u128 128),Z1076⟩⟩,⟨⟨(R (R Z189 u66 66) u100 100),(R Z1496 u94 94),Z2462,Z3895⟩,⟨Z497,(R (R Z1839 u44 44) u164 164),Z2786,(R Z3992 u20 20)⟩,⟨(R Z779 u32 32),(R u121 Z2093 121),(R Z3050 u91 91),Z4127⟩,⟨(R u71 Z1167 71),Z2330,Z3352,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1577 u32 32),Z2541,Z3922⟩,⟨Z597,(R u101 Z1898 101),Z2808,Z4055⟩,⟨(R u65 Z849 65),Z2158,(R u121 Z3132 121),Z4162⟩,⟨(R u96 Z1222 96),Z2353,Z3472,(R u96 Z1222 96)⟩⟩,⟨⟨(R u71 Z362 71),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z2616 u59 59) u179 179),Z3944⟩,⟨Z668,(R u101 Z1940 101),Z2856,Z4088⟩,⟨(R (R Z1018 u82 82) u116 116),Z2220,(R (R Z3205 u122 122) u128 128),(R (R Z1018 u82 82) u116 116)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2376,Z3632,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2383,Z3651⟩,⟨(R u71 Z369 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2643 u113 113) u116 116),Z3950⟩,⟨(R Z699 u94 94),(R u101 (R u71 Z1988 71) 101),Z2889,Z4094⟩,⟨Z1025,Z2253,Z3211,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1436 90),Z2429,Z3754⟩,⟨Z455,(R (R Z1761 u66 66) u100 100),(R (R Z2722 u54 54) u181 181),Z3978⟩,⟨(R u71 Z746 71),Z2053,(R u121 Z2937 121),Z4114⟩,⟨(R (R Z1123 u82 82) u94 94),(R u37 Z2294 37),Z3317,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨Z293,Z1510,Z2472,Z3902⟩,⟨(R u27 Z512 27),(R u37 Z1875 37),Z2793,(R Z3997 u20 20)⟩,⟨(R u96 Z796 96),(R u121 Z2109 121),(R (R (R Z3104 u116 116) u122 122) u128 128),Z4132⟩,⟨Z1182,Z2339,Z3385,Z1182⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1589 96),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3928⟩,⟨(R Z620 u5 5),(R u37 Z1906 37),Z2819,Z4061⟩,⟨Z917,(R Z2169 u122 122),(R u121 Z3143 121),Z917⟩,⟨Z1227,Z2361,Z3500,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1355 27),Z2392,Z3666⟩,⟨(R u1 Z398 1),Z1712,Z2649,Z3956⟩,⟨(R u7 Z713 7),Z2011,(R (R Z2907 u116 116) u128 128),Z4099⟩,⟨Z1051,Z2261,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1051⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1447,Z2435,Z3820⟩,⟨(R u90 Z476 90),Z1788,(R u101 Z2742 101),(R Z3985 u20 20)⟩,⟨Z758,Z2064,(R u121 Z2944 121),Z4119⟩,⟨(R u7 Z1145 7),(R u101 Z2310 101),Z3322,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z314 7),(R u27 Z1564 27),(R Z2485 u128 128),Z3913⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 Z1885 37),Z2798,Z4008⟩,⟨(R u96 Z803 96),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57),Z4138⟩,⟨(R u96 Z1210 96),Z2343,Z3412,(R u96 Z1210 96)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1637 96),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3934⟩,⟨Z631,(R u101 Z1933 101),Z2833,(R Z4079 u100 100)⟩,⟨Z947,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158,Z947⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2368,Z3545,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2406,Z3696⟩,⟨(R u65 Z424 65),Z1727,Z2655,(R Z3960 u20 20)⟩,⟨(R u7 Z723 7),Z2026,(R u57 Z2923 57),(R Z4103 u100 100)⟩,⟨Z1064,(R Z2273 u100 100),Z3255,Z1064⟩⟩,⟨⟨Z159,(R Z1473 u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨(R Z488 u66 66),Z1819,Z2781,(R Z3989 u20 20)⟩,⟨Z771,(R u57 Z2076 57),(R u121 Z3036 121),Z4124⟩,⟨(R u71 Z1161 71),(R u101 Z2322 101),Z3327,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z319 71),Z1569,(R u57 Z2493 57),Z3919⟩,⟨Z593,(R u101 Z1891 101),Z2804,Z4052⟩,⟨(R u1 Z814 1),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4154⟩,⟨(R u96 Z1217 96),Z2347,Z3445,(R u96 Z1217 96)⟩⟩,⟨⟨(R u7 Z343 7),(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2606,Z3938⟩,⟨(R Z651 u69 69),(R u101 Z1937 101),Z2841,Z4085⟩,⟨(R Z969 u91 91),Z2217,(R (R (R Z3183 u54 54) u58 58) u190 190),(R Z969 u91 91)⟩,⟨(R u57 Z1254 57),Z2372,Z3610,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u96 (R u90 Z1432 90) 96),Z2415,Z3746⟩,⟨Z444,Z1734,Z2664,Z3970⟩,⟨(R u71 Z739 71),Z2031,(R u57 Z2927 57),(R Z4110 u100 100)⟩,⟨Z1082,(R u37 Z2278 37),(R Z3260 u128 128),Z1082⟩⟩,⟨⟨Z261,(R Z1497 u94 94),Z2463,Z3896⟩,⟨(R u27 Z499 27),(R (R Z1840 u44 44) u164 164),Z2788,(R Z3993 u20 20)⟩,⟨(R Z782 u32 32),(R u121 Z2096 121),Z3052,Z4128⟩,⟨(R u71 Z1169 71),Z2332,Z3353,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u96 Z1581 96),(R (R (R Z2562 u54 54) u58 58) u178 178),Z3923⟩,⟨Z598,(R u101 Z1899 101),Z2811,Z4056⟩,⟨(R u65 Z851 65),(R Z2164 u122 122),(R u121 Z3136 121),Z4163⟩,⟨(R u96 Z1223 96),Z2354,Z3475,(R u96 Z1223 96)⟩⟩,⟨⟨(R u71 Z365 71),Z1659,(R (R Z2618 u59 59) u179 179),Z3946⟩,⟨Z671,(R u37 (R u7 Z1962 7) 37),Z2859,Z4090⟩,⟨(R (R Z1020 u82 82) u116 116),Z2221,(R (R (R Z3206 u94 94) u122 122) u128 128),(R (R Z1020 u82 82) u116 116)⟩,⟨(R u121 Z1279 121),Z2377,Z3633,(R u121 Z1279 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2385,Z3661⟩,⟨(R u71 Z370 71),(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u113 113) u116 116),Z3951⟩,⟨(R Z701 u94 94),(R u101 (R u71 Z1997 71) 101),Z2895,Z4096⟩,⟨Z1027,Z2255,Z3225,Z1027⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1437 96),Z2430,Z3755⟩,⟨(R Z465 u26 26),Z1765,(R u101 Z2729 101),Z3979⟩,⟨(R u71 Z748 71),Z2057,(R u121 Z2938 121),Z4115⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z2299 u173 173),Z3318,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1520,Z2476,Z3907⟩,⟨(R Z540 u91 91),(R u37 Z1876 37),Z2794,(R Z3998 u20 20)⟩,⟨(R u96 Z798 96),Z2112,Z3105,Z4134⟩,⟨Z1186,Z2340,Z3386,Z1186⟩⟩,⟨⟨Z334,Z1594,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3930⟩,⟨(R Z621 u5 5),(R u37 Z1907 37),Z2821,Z4062⟩,⟨(R u27 Z932 27),Z2170,(R u121 Z3144 121),(R u27 Z932 27)⟩,⟨(R u96 Z1228 96),Z2365,Z3501,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u27 Z1358 27),Z2394,Z3670⟩,⟨(R Z410 u137 137),Z1723,Z2650,Z3957⟩,⟨(R u7 Z714 7),Z2022,(R Z2909 u128 128),Z4100⟩,⟨Z1054,Z2262,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1469 u157 157),Z2439,Z3821⟩,⟨(R u90 Z478 90),Z1791,(R u101 Z2746 101),(R Z3986 u20 20)⟩,⟨Z759,(R u57 Z2067 57),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4120⟩,⟨(R u7 Z1146 7),(R u101 Z2311 101),Z3323,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1565 27),(R Z2486 u128 128),Z3914⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z2799,Z4011⟩,⟨(R u96 Z804 96),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57),Z4139⟩,⟨Z1212,Z2344,Z3417,Z1212⟩⟩,⟨⟨(R u7 Z340 7),(R u96 Z1638 96),Z2594,Z3935⟩,⟨Z635,(R u101 Z1934 101),Z2834,(R Z4080 u100 100)⟩,⟨Z950,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190),Z950⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2369,Z3599,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2408,Z3701⟩,⟨(R u65 Z431 65),Z1728,Z2658,Z3964⟩,⟨(R u7 Z725 7),Z2028,(R u57 Z2924 57),(R Z4105 u100 100)⟩,⟨(R Z1072 u69 69),(R Z2274 u100 100),Z3257,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1494 u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z493,Z1822,Z2783,(R Z3990 u20 20)⟩,⟨Z773,(R u57 Z2080 57),(R u121 Z3037 121),Z4125⟩,⟨(R u71 Z1163 71),Z2325,Z3328,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1571 27),(R u57 Z2497 57),Z3920⟩,⟨Z595,(R u101 Z1892 101),Z2806,(R Z4053 u100 100)⟩,⟨(R u1 Z817 1),Z2150,(R u57 Z3123 57),Z4156⟩,⟨(R u96 Z1219 96),Z2348,Z3446,(R u96 Z1219 96)⟩⟩,⟨⟨(R u7 Z344 7),(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2613,Z3939⟩,⟨Z652,(R u101 Z1938 101),Z2843,Z4086⟩,⟨Z1001,Z2218,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),Z1001⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2374,Z3612,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u90 Z1433 90) 96),Z2418,Z3750⟩,⟨Z447,Z1735,Z2700,Z3971⟩,⟨(R u71 Z740 71),Z2033,(R u57 Z2928 57),(R Z4111 u100 100)⟩,⟨Z1087,(R u37 Z2285 37),(R Z3261 u128 128),Z1087⟩⟩,⟨⟨Z264,(R Z1498 u94 94),Z2465,Z3898⟩,⟨Z500,(R (R Z1843 u44 44) u164 164),Z2790,(R Z3994 u20 20)⟩,⟨(R u96 Z787 96),(R u121 Z2100 121),(R (R (R Z3100 u116 116) u122 122) u128 128),Z4129⟩,⟨(R u71 Z1171 71),Z2333,Z3359,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1582 96),(R (R (R Z2563 u54 54) u58 58) u178 178),Z3924⟩,⟨Z602,(R u101 Z1901 101),Z2813,Z4057⟩,⟨Z871,(R Z2166 u122 122),(R u121 Z3137 121),Z4165⟩,⟨Z1224,Z2356,Z3488,Z1224⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2619 u59 59) u179 179),Z3947⟩,⟨(R Z675 u142 142),(R u37 (R u7 Z1971 7) 37),(R (R (R Z2880 u54 54) u64 64) u184 184),Z4091⟩,⟨(R Z1021 u116 116),Z2222,(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z1021 u116 116)⟩,⟨(R u121 Z1280 121),Z2379,Z3635,(R u121 Z1280 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
