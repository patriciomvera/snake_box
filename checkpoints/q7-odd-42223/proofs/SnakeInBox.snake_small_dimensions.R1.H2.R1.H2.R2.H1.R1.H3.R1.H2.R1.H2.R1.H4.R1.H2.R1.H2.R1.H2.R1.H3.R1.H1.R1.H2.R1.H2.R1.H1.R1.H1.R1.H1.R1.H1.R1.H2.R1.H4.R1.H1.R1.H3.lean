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
private def s2441887 : Store4 := (node (node (node (node (node (lf 155653) (lf 8523341855) (lf 66528037642341) (lf 117658213859356)) (node (lf 5436088337) (lf 5436448837) (lf 1974385) (lf 15301640264)) (node (lf 14966841503) (lf 122060220711062) (lf 3211543) (lf 14966841503)) (node (lf 96768634470540) (lf 140202833862871) (lf 3244399) (lf 96768634470540))) (node (node (lf 73735) (lf 811075) (lf 1941739) (lf 123156845821996)) (node (lf 1237015) (lf 778319) (lf 679987) (lf 16107044943)) (node (lf 15100813457) (lf 68725987057755) (lf 3309867) (lf 15100813457)) (node (lf 7583703087) (lf 123709890961617) (lf 1105987) (lf 7583703087))) (node (node (lf 1122438) (lf 116561924366530) (lf 130307497500845) (lf 126456320278586)) (node (lf 32437539397651) (lf 101553901283135817486237712) (lf 16980476124) (lf 126458199326806)) (node (lf 385063) (lf 105181121517887267174711324) (lf 3227973) (lf 385063)) (node (lf 417811) (lf 57181383442500) (lf 16107233392) (lf 417811))) (node (node (lf 1187975) (lf 468418346611163144) (lf 69826438324271) (lf 15301640259)) (node (lf 10805813389) (lf 6174711876) (lf 3252619) (lf 131956831289446)) (node (lf 10994520702001000833058) (lf 139103053652125) (lf 3342673) (lf 10994520702001000833058)) (node (lf 12550758555) (lf 468430992672604198) (lf 14362001432) (lf 12550758555)))) (node (node (node (lf 1335431) (lf 17114325179) (lf 8121032805) (lf 131951865233436)) (node (lf 14027071633) (lf 14832771277) (lf 508967238012370992) (lf 16912449608)) (node (lf 53328528793629) (lf 15034163412) (lf 3244315) (lf 53328528793629)) (node (lf 1433647) (lf 9371950412022486253726) (lf 3342703) (lf 1433647))) (node (node (lf 1122439) (lf 46734412161093) (lf 132507057873069) (lf 11543707692)) (node (lf 2080579607) (lf 1827023) (lf 2072795) (lf 16912449615)) (node (lf 6644080675) (lf 68725718605853) (lf 3309873) (lf 6644080675)) (node (lf 7583703057) (lf 1013431976714698912) (lf 1105999) (lf 7583703057))) (node (node (lf 42334217674757) (lf 98530627489893313900199942) (lf 8855504637150434525356) (lf 139650460008506)) (node (lf 10404369013426501148690) (lf 1008921229322190992) (lf 8523726910) (lf 139652339056726)) (node (lf 2617548809) (lf 139103053766869) (lf 3227975) (lf 2617548809)) (node (lf 4228276247) (lf 57181383196708) (lf 16912539772) (lf 4228276247))) (node (node (lf 1302663) (lf 876623) (lf 110621361578709332299202606) (lf 16107044931)) (node (lf 2214846487) (lf 120960776315076) (lf 3326211) (lf 16107110512)) (node (lf 102815948431523) (lf 69825498701911) (lf 3195229) (lf 102815948431523)) (node (lf 68723570860061) (lf 130857387475110) (lf 16107044888) (lf 68723570860061)))) (node (node (node (lf 106663500726406) (lf 1564849) (lf 7584161865) (lf 102266124582956)) (node (lf 5570224147) (lf 15906480325) (lf 132507057660081) (lf 14362001487)) (node (lf 53328528777233) (lf 6376087635) (lf 3211553) (lf 53328528777233)) (node (lf 7449468971) (lf 53332555735073) (lf 196615) (lf 7449468971))) (node (node (lf 1677795333) (lf 55530236715013) (lf 139104396091621) (lf 13087752250)) (node (lf 84023517438318590189256710) (lf 62127843418185) (lf 2089147) (lf 123159530176596)) (node (lf 3020202019) (lf 68725987057741) (lf 3277117) (lf 3020202019)) (node (lf 16174686383) (lf 7181475939) (lf 14362402902) (lf 16174686383))) (node (node (lf 112711552966797) (lf 1035941177349128326) (lf 1957999) (lf 1597519)) (node (lf 981871590655615122) (lf 6107619411) (lf 17114587327) (lf 15033368672)) (node (lf 57177155076104) (lf 139103322218709) (lf 3244363) (lf 57177155076104)) (node (lf 4161159190) (lf 1876164) (lf 11543085080) (lf 4161159190))) (node (node (lf 927837191354318982) (lf 1695949) (lf 140203907735783) (lf 16912449603)) (node (lf 6375596059) (lf 51682885648454) (lf 3195149) (lf 17046683768)) (node (lf 1053944579064422562) (lf 69825364451359) (lf 3162463) (lf 1053944579064422562)) (node (lf 1423205656064000028) (lf 66527500755045) (lf 94568469331996) (lf 1423205656064000028)))) (node (node (node (lf 2483134469) (lf 1597507) (lf 7449960491) (lf 11543371820)) (node (lf 1286291) (lf 15906480269) (lf 132507124760752) (lf 15301640271)) (node (lf 10805829789) (lf 14967070875) (lf 3178789) (lf 10805829789)) (node (lf 4058562945784431853606) (lf 53332488618016) (lf 11543085063) (lf 4058562945784431853606))) (node (node (lf 40133852274697) (lf 97926090784102505085681668) (lf 139104396091565) (lf 116560715481146)) (node (lf 1677901832) (lf 53331750363153) (lf 1024092) (lf 14228062292)) (node (lf 6778298373) (lf 68725718556701) (lf 3277119) (lf 6778298373)) (node (lf 16174686353) (lf 7181459491) (lf 15301927012) (lf 16174686353))) (node (node (lf 647185) (lf 44535120437257) (lf 69826572574823) (lf 14362001475)) (node (lf 270233571774644236) (lf 51132995625029) (lf 3187075) (lf 131956697071716)) (node (lf 32438747504683) (lf 139103322218653) (lf 3178833) (lf 32438747504683)) (node (lf 279256166205636650) (lf 61029808365639) (lf 589848) (lf 279256166205636650))) (node (node (lf 2214731785) (lf 1925327) (lf 140203773452463) (lf 647240)) (node (lf 10805829783) (lf 122060287959238) (lf 3244303) (lf 10805829783)) (node (lf 33538393350181) (lf 105785658223678075989245982) (lf 3318163) (lf 33538393350181)) (node (lf 8523341883) (lf 62129454243913) (lf 10469572636) (lf 8523341883))))) (node (node (node (node (lf 286739) (lf 11732696719070832476190) (lf 62129454227529) (lf 123155772080156)) (node (lf 5436219409) (lf 6241787981) (lf 62129856716849) (lf 15435874376)) (node (lf 8191210140627843104918) (lf 123709622509781) (lf 3326231) (lf 8191210140627843104918)) (node (lf 129754184655018) (lf 123710025162911) (lf 3260783) (lf 129754184655018))) (node (node (lf 188423) (lf 1614019) (lf 15906726059) (lf 125355869110316)) (node (lf 17044108140563) (lf 909391) (lf 6577340466) (lf 16107823216)) (node (lf 1335331) (lf 53332555816989) (lf 3326251) (lf 1335331)) (node (lf 3288702993) (lf 123709890896033) (lf 1597575) (lf 3288702993))) (node (node (lf 1155085) (lf 125358017388738) (lf 139104127393965) (lf 131953878499386)) (node (lf 50031738724379) (lf 132506252353741) (lf 2089087) (lf 131955757547606)) (node (lf 843815) (lf 123709890978005) (lf 3293509) (lf 843815)) (node (lf 3959840803) (lf 57181383442468) (lf 983047) (lf 3959840803))) (node (node (lf 1302673) (lf 468418346611146760) (lf 69826438291503) (lf 15302418532)) (node (lf 990879889489084556) (lf 14832836821) (lf 3260675) (lf 15436021862)) (node (lf 10994736874783114616866) (lf 1826911) (lf 3227987) (lf 10994736874783114616866)) (node (lf 104466155389082) (lf 495453140528185382) (lf 15033171992) (lf 104466155389082)))) (node (node (node (lf 1335443) (lf 17114325167) (lf 7047258185) (lf 10469965852)) (node (lf 14027202705) (lf 15906513101) (lf 62129386946608) (lf 17046683720)) (node (lf 53328528793625) (lf 1794139) (lf 3277083) (lf 53328528793625)) (node (lf 3288719399) (lf 1843297) (lf 3252619) (lf 3288719399))) (node (node (lf 1237127) (lf 55530505183301) (lf 139104127639781) (lf 138550008840236)) (node (lf 5838675991) (lf 1958095) (lf 2072763) (lf 16913129596)) (node (lf 3615787041520735256611) (lf 53332555767885) (lf 3178813) (lf 3615787041520735256611)) (node (lf 11216124826914795126800) (lf 1013431976446263456) (lf 1695879) (lf 11216124826914795126800))) (node (node (lf 9887797112474236461060) (lf 98531217785703672605851654) (lf 9298240007368015970476) (lf 589891)) (node (lf 102815008792731) (lf 5839167571) (lf 8523595838) (lf 125359358771296)) (node (lf 3288653833) (lf 121510733455517) (lf 3342663) (lf 3288653833)) (node (lf 3422871575) (lf 15839568068) (lf 17046683655) (lf 3422871575))) (node (node (lf 1433735) (lf 876611) (lf 110621361574202983892762670) (lf 16107724912)) (node (lf 4228128799) (lf 1761367) (lf 3350935) (lf 138554572243056)) (node (lf 129204227498147) (lf 53332690001951) (lf 3244381) (lf 129204227498147)) (node (lf 68723570745373) (lf 15503769766) (lf 983064) (lf 68723570745373)))) (node (node (node (lf 872488965) (lf 1564833) (lf 8121032777) (lf 11543273516)) (node (lf 369322658980085779) (lf 13758931085) (lf 132507124990160) (lf 14362992726)) (node (lf 53328528744465) (lf 423388948615282714) (lf 3277089) (lf 53328528744465)) (node (lf 4228243495) (lf 53332622934096) (lf 1105944) (lf 4228243495))) (node (node (lf 40133852209157) (lf 55531042086981) (lf 132507057823949) (lf 12482838586)) (node (lf 86871553228934) (lf 62128917192781) (lf 1925307) (lf 125358553464916)) (node (lf 6778298403) (lf 53332555702301) (lf 3309885) (lf 6778298403)) (node (lf 11879686289) (lf 6778806307) (lf 15033171975) (lf 11879686289))) (node (node (lf 112160656195725) (lf 44535120453701) (lf 62129856929895) (lf 1695939)) (node (lf 981886983952621714) (lf 5839151123) (lf 140203773386943) (lf 138553498501216)) (node (lf 57177826181128) (lf 123709890928797) (lf 3260747) (lf 57177826181128)) (node (lf 3355754518) (lf 15839568068) (lf 12482723864) (lf 3355754518))) (node (node (lf 1187857) (lf 1794253) (lf 132507192058031) (lf 16913031292)) (node (lf 4228112407) (lf 51682885648406) (lf 3326221) (lf 139654889193596)) (node (lf 1417261) (lf 69825364418591) (lf 3211615) (lf 1417261)) (node (lf 1564735) (lf 57731273498697) (lf 102265050841116) (lf 1564735)))) (node (node (node (lf 4630814725) (lf 565315) (lf 7181459499) (lf 13892943916)) (node (lf 1745043) (lf 1695823) (lf 132506990543024) (lf 15302516836)) (node (lf 15100813471) (lf 1794203) (lf 3309861) (lf 15100813471)) (node (lf 11745452199) (lf 123710025212065) (lf 11543830572) (lf 11745452199))) (node (node (lf 4899086345) (lf 97926681079912863791333380) (lf 132507057627309) (lf 117660227125306)) (node (lf 17593863946248) (lf 62127843385361) (lf 1024060) (lf 138552693194836)) (node (lf 10773348923200854310916) (lf 68725718491165) (lf 3350935) (lf 10773348923200854310916)) (node (lf 1080961229026328720) (lf 106993846205060452603936802) (lf 15435874311) (lf 1080961229026328720))) (node (node (lf 385055) (lf 468418346611163204) (lf 62129856897071) (lf 14362894422)) (node (lf 414364153013288972) (lf 50583239802948) (lf 3195139) (lf 15301804132)) (node (lf 32438613270563) (lf 139103053717709) (lf 3211601) (lf 32438613270563)) (node (lf 279256166205636634) (lf 61029808136231) (lf 647192) (lf 279256166205636634))) (node (node (lf 3288473609) (lf 1925339) (lf 8855513644349823500462) (lf 14227767368)) (node (lf 14966595743) (lf 999917878962077846) (lf 3260687) (lf 14966595743)) (node (lf 216197523944275980) (lf 123710025195735) (lf 3342687) (lf 216197523944275980)) (node (lf 69823216705583) (lf 66527500755017) (lf 10469629980) (lf 69823216705583))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819325103) (lf 7584161893) (lf 125354795368476)) (node (lf 10805715085) (lf 6241755205) (lf 62129789796432) (lf 16107044936)) (node (lf 1318945) (lf 14564376788) (lf 3162395) (lf 1318945)) (node (lf 129753983303820) (lf 140202833862815) (lf 3285391) (lf 129753983303820))) (node (node (lf 319495) (lf 1630403) (lf 132507057873125) (lf 126455380754476)) (node (lf 1677910035) (lf 1712335) (lf 2089213) (lf 983119)) (node (lf 2617548835) (lf 68725718605909) (lf 3178801) (lf 2617548835)) (node (lf 7583703085) (lf 1013431976714764496) (lf 589831) (lf 7583703085))) (node (node (lf 24740957921293) (lf 1630279) (lf 9298240007368016167116) (lf 12483231802)) (node (lf 10404368998033204142098) (lf 132505178579089) (lf 69826438225983) (lf 14362280022)) (node (lf 127005338427555) (lf 139103322218715) (lf 3342661) (lf 127005338427555)) (node (lf 3959840787) (lf 468429893160960036) (lf 1106040) (lf 3959840787))) (node (node (lf 1433745) (lf 745549) (lf 110620845065368920025317422) (lf 15435874371)) (node (lf 1302559) (lf 14564368581) (lf 3285391) (lf 138553901154406)) (node (lf 96218878664867) (lf 53332690034775) (lf 3342675) (lf 96218878664867)) (node (lf 33539064438813) (lf 15973802182) (lf 15301640216) (lf 33539064438813)))) (node (node (node (lf 1597587) (lf 17114325151) (lf 66528037642313) (lf 138548935098396)) (node (lf 7674638256168252833928) (lf 14027432077) (lf 132507192107217) (lf 14227767375)) (node (lf 18143888220177) (lf 6376104027) (lf 3326235) (lf 18143888220177)) (node (lf 4228259887) (lf 53332690051153) (lf 3187075) (lf 4228259887))) (node (node (lf 1368199) (lf 55531042054213) (lf 130307900350637) (lf 139649520484396)) (node (lf 5838659603) (lf 1712209) (lf 2089195) (lf 17046683727)) (node (lf 11476983971) (lf 68725987057749) (lf 3195197) (lf 11476983971)) (node (lf 11879702701) (lf 1013430876934635680) (lf 14227767303) (lf 11879702701))) (node (node (lf 9887797121270329483268) (lf 98531217821735768159698950) (lf 9298226494919463764140) (lf 1597512)) (node (lf 120407194837147) (lf 6107603027) (lf 69826371108926) (lf 126458870415456)) (node (lf 3288637449) (lf 139103053766813) (lf 3162443) (lf 3288637449)) (node (lf 4228177943) (lf 1933541) (lf 17046757502) (lf 4228177943))) (node (node (lf 1433759) (lf 876635) (lf 132507192090855) (lf 983107)) (node (lf 6375612447) (lf 47834326425623) (lf 3178761) (lf 139654083887216)) (node (lf 129205167038635) (lf 69825498701855) (lf 3277149) (lf 129205167038635)) (node (lf 1423171021246398492) (lf 130857387475110) (lf 16912449560) (lf 1423171021246398492)))) (node (node (node (lf 2483101701) (lf 1450145) (lf 1925227) (lf 13087637548)) (node (lf 1237139) (lf 15906611405) (lf 132507124990128) (lf 15033172047)) (node (lf 10625473221738958618640) (lf 14967087323) (lf 3293473) (lf 10625473221738958618640)) (node (lf 7449468967) (lf 53332622934048) (lf 10469212167) (lf 7449468967))) (node (node (lf 4899020805) (lf 46734412128261) (lf 132507057823917) (lf 12482895930)) (node (lf 18143619768329) (lf 53331750395921) (lf 1794235) (lf 126458065109076)) (node (lf 3020201989) (lf 68725987057693) (lf 3326269) (lf 3020201989)) (node (lf 16174686381) (lf 7181492323) (lf 15033491552) (lf 16174686381))) (node (node (lf 253969) (lf 40136939708425) (lf 69826572574827) (lf 14227767363)) (node (lf 1286173) (lf 102157552558725185994768402) (lf 140203706269886) (lf 139653010145376)) (node (lf 57177826164744) (lf 139103322218701) (lf 3293515) (lf 57177826164744)) (node (lf 4161060886) (lf 1892455) (lf 548888) (lf 4161060886))) (node (node (lf 2214731789) (lf 1925325) (lf 140203907735727) (lf 17046683715)) (node (lf 6375596055) (lf 47834259308566) (lf 3162383) (lf 6375596055)) (node (lf 33538393350187) (lf 105784551419033653416149022) (lf 3244383) (lf 33538393350187)) (node (lf 4228341807) (lf 7047274597) (lf 10469531676) (lf 4228341807)))) (node (node (node (lf 306264566675865605) (lf 581699) (lf 60480320978986) (lf 116559775957036)) (node (lf 1745053) (lf 663631) (lf 811091) (lf 15435874383)) (node (lf 10805813393) (lf 1810525) (lf 3195179) (lf 10805813393)) (node (lf 1450033) (lf 123710025179297) (lf 12482723847) (lf 1450033))) (node (node (lf 4899151881) (lf 97926681115943859833552900) (lf 139104127590605) (lf 123157785346106)) (node (lf 2147688456) (lf 62128917192721) (lf 8389361724) (lf 139652204838996)) (node (lf 1368103) (lf 105180088500219139439820828) (lf 3178821) (lf 1368103)) (node (lf 483379) (lf 1876069) (lf 15436144742) (lf 483379))) (node (node (lf 647215) (lf 360328107062231048) (lf 69826572574767) (lf 15033172035)) (node (lf 10805813403) (lf 6174711890) (lf 3219847) (lf 138553766936676)) (node (lf 58827831877675) (lf 121510330736797) (lf 3244369) (lf 58827831877675)) (node (lf 270248416591036442) (lf 495453140528414790) (lf 1695768) (lf 270248416591036442))) (node (node (lf 5435957257) (lf 1053962173398220994) (lf 9372026984762365821102) (lf 14362001480)) (node (lf 14966579355) (lf 122060287959190) (lf 3293455) (lf 14966579355)) (node (lf 270240719472721932) (lf 140202833862875) (lf 3195235) (lf 270240719472721932)) (node (lf 69823216705567) (lf 8121032807) (lf 13892812828) (lf 69823216705567))))) (node (node (node (node (lf 1204359) (lf 12819325087) (lf 66527500738633) (lf 126454307012636)) (node (lf 14026940557) (lf 414375151351136268) (lf 62129789796400) (lf 983112)) (node (lf 18144022470681) (lf 15034163414) (lf 3195163) (lf 18144022470681)) (node (lf 129754184654988) (lf 140202699579551) (lf 3309935) (lf 129754184654988))) (node (node (lf 581639) (lf 1613893) (lf 139104396091627) (lf 131952938975276)) (node (lf 47830433718291) (lf 1695943) (lf 2072811) (lf 1695864)) (node (lf 2885984291) (lf 51133398294557) (lf 3211569) (lf 2885984291)) (node (lf 62125695672337) (lf 1013431976714764448) (lf 1105992) (lf 62125695672337))) (node (node (lf 24740957888517) (lf 56630687899719) (lf 9298240007368016167084) (lf 138550948364346)) (node (lf 10404369013426501156891) (lf 132506252353681) (lf 8523726942) (lf 138552827412566)) (node (lf 95668720124038) (lf 123709890977949) (lf 3211591) (lf 95668720124038)) (node (lf 4228276263) (lf 55531914428452) (lf 16912449543) (lf 4228276263))) (node (node (lf 1695889) (lf 876621) (lf 110621361578709332567638062) (lf 15436636262)) (node (lf 2214846491) (lf 14832804037) (lf 3293443) (lf 139653412798566)) (node (lf 102816082665643) (lf 69825498701915) (lf 3178845) (lf 102816082665643)) (node (lf 68723570860077) (lf 15973802150) (lf 15435874328) (lf 68723570860077)))) (node (node (node (lf 1597603) (lf 1144019321196232862) (lf 8121098345) (lf 139648446742556)) (node (lf 1812127763) (lf 14832738501) (lf 132507191877809) (lf 14228774996)) (node (lf 53328528777241) (lf 6241869907) (lf 3178785) (lf 53328528777241)) (node (lf 7449485359) (lf 53332690051105) (lf 3219847) (lf 7449485359))) (node (node (lf 1630343) (lf 46734143692805) (lf 139104127639725) (lf 12482797626)) (node (lf 5838725143) (lf 53331750395977) (lf 2089179) (lf 17047347326)) (node (lf 11409866915) (lf 53332555767837) (lf 3244349) (lf 11409866915)) (node (lf 132503030849709) (lf 6913040483) (lf 14228185172) (lf 132503030849709))) (node (node (lf 95118293082253) (lf 963883583311200390) (lf 9298240007367613317292) (lf 1695811)) (node (lf 102814874558611) (lf 5704933395) (lf 17114718431) (lf 131956428636256)) (node (lf 57177826181156) (lf 123709890928845) (lf 3195211) (lf 57177826181156)) (node (lf 4161159206) (lf 15839568068) (lf 10469212184) (lf 4161159206))) (node (node (lf 1695903) (lf 12175328519692063703106) (lf 140203907735787) (lf 1597560)) (node (lf 2080595991) (lf 52232641372183) (lf 3326217) (lf 16912449656)) (node (lf 1053944579064430763) (lf 69825364451415) (lf 3342685) (lf 1053944579064430763)) (node (lf 1423205656064114732) (lf 62129454243941) (lf 17046683672) (lf 1423205656064114732)))) (node (node (node (lf 4630585349) (lf 12752126112) (lf 7449960547) (lf 11543314476)) (node (lf 1269907) (lf 14832738445) (lf 1085498367919390896) (lf 15034081376)) (node (lf 10625756950164884652048) (lf 1810651) (lf 3326241) (lf 10625756950164884652048)) (node (lf 7449600047) (lf 53332622835744) (lf 10470088732) (lf 7449600047))) (node (node (lf 1677860873) (lf 55531042021381) (lf 139104396091597) (lf 13893058618)) (node (lf 2147688470) (lf 62128917192777) (lf 2072701) (lf 131955623329876)) (node (lf 6778363941) (lf 68725718556749) (lf 3211583) (lf 6778363941)) (node (lf 132503030833297) (lf 6913024035) (lf 15301640199) (lf 132503030833297))) (node (node (lf 385041) (lf 44535120453641) (lf 62129856929839) (lf 14228676692)) (node (lf 51131384602653) (lf 1744981) (lf 3162371) (lf 126459138850916)) (node (lf 1400875) (lf 123709890863261) (lf 3342667) (lf 1400875)) (node (lf 1531963) (lf 61029942616135) (lf 1597464) (lf 1531963))) (node (node (lf 5435957261) (lf 1794255) (lf 140203773485287) (lf 17047249022)) (node (lf 6375858207) (lf 51682885550102) (lf 3211535) (lf 6375858207)) (node (lf 33538124898341) (lf 105785658228184424664121374) (lf 3277151) (lf 33538124898341)) (node (lf 4228341791) (lf 66528037642343) (lf 13087506460) (lf 4228341791)))) (node (node (node (lf 1105927) (lf 680003) (lf 16040960235) (lf 117659287601196)) (node (lf 14228357266) (lf 647239) (lf 811059) (lf 15436734566)) (node (lf 15100813469) (lf 53332555817045) (lf 3260715) (lf 15100813469)) (node (lf 3288719405) (lf 123710025113761) (lf 12483354682) (lf 3288719405))) (node (node (lf 79791760533807327459983364) (lf 125908377247941) (lf 139104127590573) (lf 125356808634426)) (node (lf 32437673631771) (lf 101553310987325458780586000) (lf 8389361724) (lf 125358687682646)) (node (lf 319523) (lf 105181121531399715726917660) (lf 3195205) (lf 319523)) (node (lf 417827) (lf 55531981545509) (lf 16107044871) (lf 417827))) (node (node (lf 9961593105864873607174) (lf 468414498119122952) (lf 69826438324327) (lf 15033983072)) (node (lf 10537361549) (lf 5704925252) (lf 3227907) (lf 139653278580836)) (node (lf 58827831861283) (lf 139103053717661) (lf 3260753) (lf 58827831861283)) (node (lf 279255615845777434) (lf 495453140528414758) (lf 14227767320) (lf 279255615845777434))) (node (node (lf 3288604689) (lf 1679437) (lf 9372022478413690945710) (lf 15033172040)) (node (lf 14966579351) (lf 118761685827734) (lf 3326223) (lf 14966579351)) (node (lf 270242368941490188) (lf 123710025195679) (lf 3211631) (lf 270242368941490188)) (node (lf 8523341871) (lf 7047274569) (lf 116558702215196) (lf 8523341871))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd620083f10dc1 0x1bd436b83f70db1 0xacc19983988deb 0xbcc25081d08def) (w 0x1bee24f81ce8df3 0x85a37ec14307be 0x12bc13e46ff823e 0x13ac2744701895a)) (q (w 0x162c2a844e9800a 0x1c0e002826f09be 0x9f2382c4310799 0x137a383c34906b6) (w 0x138600284df89c2 0x17c26d858f09ed 0x4dc1e14709800a 0x2e2386c3af0e17))) (q (q (w 0xb1c1d4470f8156 0x1c4e21a83cc8e23 0xe5238ac1b5042d 0x13ac27f4717866a) (w 0x13fe2a584eb80be 0x74a38cc04f030d 0xb7238dc3df093e 0x12f238ec2cb0672)) (q (w 0x50c1ef471f8672 0x1c8e1b184c68e43 0x153a392c42d0799 0x17c13784f70b1e) (w 0x116e22d84530e4f 0x342394c1f90995 0xa3c260472b81fa 0x147a147c43d07a6)))) (q (q (q (w 0x167c008451f8b0a 0x1a3c03846318c62 0x195c008472d8b5e 0x14762c7851c8caf) (w 0xb82283c58f0a0d 0xb2c16f472f865e 0x130425387068e63 0x81e10380708e67)) (q (w 0x60a21fc43f0799 0x834038473582d2 0x12a413e47378416 0x132a39dc4a70e73) (w 0x814103473d86d2 0x1cfe20d81de840f 0x12123a0c54f04dd 0x7e40e8474388b2))) (q (q (w 0x1d1e16582f28e8b 0x1ce23a4c4170781 0x1ce62608427086e 0xf0a3a5c2bd0915) (w 0x1534137474d875e 0x6c403844d989b2 0xe1426a454d8372 0x11c424c854d041a)) (q (w 0x1d4611f82e88e9f 0x14e627d85850a71 0x1d4e0a183ff02a1 0x1d561fa8143029d) (w 0x1d5e011802503a5 0x9823acc143039d 0x1a2a3adc411056e 0xf405c475d807a))))) (q (q (q (q (w 0x1d763ae80bc8ebf 0x1d860a081f5039d 0x136c26e84f700be 0x6f405280a9000a) (w 0x9bc272855289bb 0x5522a9c56d09cb 0xf405e4763826a 0xb823b3c10f0ecb)) (q (w 0x8b43984769845a 0xf1424e82de8ed7 0x1db61978768878b 0xf223b7c13d029d) (w 0x2da3b8c22d0806 0xa5c0c3438f871e 0x1dd61d783c08ee7 0xb822a8c55104dd))) (q (q (w 0x1dde22184c1063a 0x1ddc31681370791 0x8b433b86af0e76 0xadc1cc4777894a) (w 0x1dee11683c48ef3 0x1dda3bec2b704c5 0xa3c39d47778816 0x1ddc36f86770d5e)) (q (w 0xb2c16e4777894a 0xa2c14484c08eff 0x2dc01b84dc8f03 0x1ddc3454783817a) (w 0x163427a4777894a 0x7423c2c05f0ab2 0x3f406947878156 0x4040dd82168f13)))) (q (q (q (w 0xea41c4806300da 0x1abc08786d50606 0x274307406d820a 0x110c14882e900da) (w 0x12a439987810e72 0x1ddc35e87070e76 0x129435784a70cee 0x1e0a036c4a50bde)) (q (w 0x172c35680bd0062 0x26c00881230cea 0x1af425586490b9a 0x17bc03686770eee) (w 0x17a080c4a500db 0x114424b438989ee 0x1c1e087839889ef 0x1cce0d981ad00e1))) (q (q (w 0x1c2239cc22d0ee9 0x98239dc0a9014a 0x155c13747758572 0x1e2e19a84bc8aaf) (w 0xf923c6c29700a5 0x29405c478f88e2 0x15062c585408f23 0x135e2c684d70009)) (q (w 0xd96168836505e1 0x4f4366847107cd 0x122a3c9c1cf0eb2 0xb2c17a4795856e) (w 0x1e6620985a68f2f 0x1e6e20983fd0d05 0xa9c3a782c30e01 0xf9c3c7802d044a)))))) (q (q (q (q (q (w 0xc5417c470188e2 0x1d3e16582da862b 0x1cdc03881ad042d 0x11bc21484968f3b) (w 0x1e8608282168f3f 0x85a3d1c209042d 0x10ec24b47a583e6 0xbbe17783e08f4f)) (q (w 0x17a27dc58509f5 0x122229cc2030a72 0x83a3d4c2ad08a2 0x143a3d5c06500c6) (w 0x454287c4f50b1a 0x94c17847ad80be 0x143c02f47af8726 0xdcc1b787268a1f))) (q (q (w 0x153c2c7857e86df 0x14222a7c26f08ca 0x137e062800509be 0x6be0db81af00e1) (w 0xe141d4848f09a9 0x14261b184ca891f 0x60a3d8c32d0971 0x6a4393416b82d6)) (q (w 0x1ece242848b08aa 0x1ed6204840f0db1 0x5421bfc37f0205 0x8b412f47b78286) (w 0x136e26d80048f73 0x5423ddc0ab03a5 0x13ec02f47bd8036 0xb2c05582f289f7)))) (q (q (q (w 0x1f061d783de8f7f 0x105c2a747c388b2 0x1d640e784c90282 0x1bfe24086ff03e6) (w 0xe1426a87a90751 0xa402047a98e6e 0x10611282508053 0x93a128c2ab08fd)) (q (w 0xaac23e424f844a 0x90e111824288fb 0x11ea0a3c02d028d 0xac059447b8556) (w 0xb2615282c88167 0x2c2120c2230481 0xa7415f40b18046 0x9260138248857f))) (q (q (w 0x932125c0270495 0x8401f424d804e 0x8e610d8238807f 0xdda11ec21b0479) (w 0xa841ba43778542 0xde6150837886eb 0x1192235c2a308d5 0x86c11d44658546)) (q (w 0xb0614e82c08477 0xeea233c2a308cd 0x87c16a43bb8442 0x11a6151846885ab) (w 0x1d3223fc1bd0e89 0xfd438643f187e2 0x153e151854e8e1b 0x1239dc0230e75))))) (q (q (q (q (w 0x139c00244e389c6 0x139e27c805e800b 0x17a27ac4f500bd 0x1554137405f89fa) (w 0x13e62b282d484df 0xeea16ac56305a9 0x16342b843bb8afa 0x14162c6850489fb)) (q (w 0x13c227ac58d09e9 0x163c29644f18b1e 0x14fe2c7853e8a5b 0x136a2aac58f0ad1) (w 0x163c3a044db8b1e 0xeee2c783ba8ac7 0xb522a4c58b0a91 0x16142af42d58b16))) (q (q (w 0x15962c285828abf 0x1452271c58509c5 0x15e42a145158af2 0x162bc80048a87) (w 0x9ba02fc57900bd 0x14ec277426f8af2 0x13ce29d84f289df 0x1432281c53b0a05)) (q (w 0x14ec28b450d8a76 0x148e29d85228a2f 0x4229ac53b0a69 0x86400842238446) (w 0x89611280108433 0x4229dc6510021 0x193400845698ca6 0x15e630a80108ae3)))) (q (q (q (w 0x422bec6770021 0x17dc00845838cc6 0x162e33380108b0b 0x422c6c65b0021) (w 0x175c008458f8cde 0x17de33980108baf 0x4230ac65f0021 0x3413e40118cd6)) (q (w 0x3e007827c801b 0x92213ec5a304f9 0x8741254249843a 0x93610e824c8497) (w 0x92a124c29f0491 0xa7c126424b853e 0x15a62d58568849b 0x93a020c2a70081))) (q (q (w 0x168410c424f854e 0x89601782248433 0x9f229dc5a90a75 0x169c2b8427d8b56) (w 0x15e62cd85788ae3 0x160a2bec5cd0af9 0x165c2c245838b72 0x162e2de858a8b0b)) (q (w 0x195a2c6c5b10b19 0x17142c745978b5e 0x166e2c985d68b1f 0x18522d1c5c90bed) (w 0x170400845b58b6a 0x137601184dc8023 0x59c0b4856900e1 0x173600685968b83))))))) (q (q (q (q (q (q (w 0x81c03880cb03c5 0x17de1d984a28baf 0x18560d681b30bad 0x1c22326c4b3001d) (w 0x194632e86950b66 0x73a329c4090d95 0x196e0de86578282 0x90232fc13702a9)) (q (w 0x198e1e883cd0522 0xd8c1c084cb0de1 0xa7c27f824c8ccf 0x4fc098815089ff) (w 0x5040cf81528cd7 0x694245466f8e76 0x19de0fc87588ce7 0xbf23a0c22f05c1))) (q (q (w 0x1cea284c0a10a12 0x5643844745827e 0x3c006858e8e9b 0x196e0fa865a8f8b) (w 0xea23e3c57706e9 0x199e18283090cce 0x17323a2c1410e89 0x12a422185cd801e)) (q (w 0x1d6a3e4c4c1094e 0x1d140e747cb807a 0x3c00685848f9b 0x3c00686308f9f) (w 0x129c25484430fa3 0x342cd47d38982 0x12a422187d5801e 0x11fa3ebc4c1094e)))) (q (q (q (w 0x1f360fc81bd0f9a 0x129c25484430f89 0x11441f347d98982 0x3400785788fb7) (w 0x38c04c80d28af3 0x1429081628fbb 0x1ee620587b8800b 0x98a3efc2b30e4d)) (q (w 0x161c23247e1845e 0x77c0c8841900be 0x18dc3e947e38992 0x1f963df863a8fa7) (w 0xe223f3c0990b1d 0x42c08981f10a5a 0xc405e47e9821e 0x1fb616782dc8fd7))) (q (q (w 0x15e23f7c00d0b05 0x1fc630d8627086e 0x1fce0d1804502fd 0x1fd616780a50125) (w 0x1cea3fbc03102a1 0x1fe605e80b7006e 0x5523fdc7670d0d 0xa1a3fec03d0822)) (q (w 0xacc1958049046a 0x2a43e684eb0aae 0x44c05e404988fe 0x11540248235806e) (w 0x19b426584c906ce 0x6f432b86a50b86 0xd9c1b687268093 0x1ffe06281de850f))))) (q (q (q (q (w 0x13ec290850b02c6 0x1f64314480180be 0x12602487d98d4e 0x1f1414586670759) (w 0x1a9c26084a70952 0x1ae42f580490da2 0x199e21c84c08093 0x109c21b84a90f89)) (q (w 0x1ba4401c6a70982 0x1dda024c1010092 0x191435c804903f2 0x2016055875e8093) (w 0xf82403c40b0ef5 0x20260a183f5075e 0x202e27385490495 0x1322024c0490ddd))) (q (q (w 0x11542b1480d88b2 0x204615683a8901f 0xb72409c1a50f29 0x8b41314815865e) (w 0x206626c8558902f 0x206e01180210171 0x2076006800f0021 0x10bc22186a30952)) (q (w 0xfb434f481f8872 0x208e0fe84ca9043 0xb72412c455090d 0xf0a413c2cd063e) (w 0x8cc2b148298762 0xb7a415c8290792 0xb3c1dfc4a3077e 0x20b6099813909b6)))) (q (q (q (w 0x8dc26d482f9056 0x12840e181c505be 0x1174264482f905e 0x203a419c1fb1063) (w 0x203e24584870566 0xdb44114835834a 0x87c11084a2906f 0xa8c15084c69073)) (q (w 0x20f61da85629077 0x132a287c50f022d 0x8ea41fc0eb01da 0xb3c16e82df050a) (w 0x13d41c4853d09b6 0x208e07a88229083 0x4c409381f103b9 0x209c41741278386))) (q (q (w 0xb3418682dc905f 0x20fc41180b69087 0x211e2b98374908b 0x8a4126883d0945) (w 0x98c13082cf014e 0x152401e875f056e 0xe24273884109b6 0x103c41388391036)) (q (w 0xe4410d87b2907b 0x20ec16e82df0656 0x7e40ed4849904e 0xb3c41a80c503e2) (w 0x43c42484a1043e 0x141c27a852b081e 0x211441d88330712 0x1f3241ac8271036)))))) (q (q (q (q (q (w 0xb7a424c0bd0062 0x2122425c21f0436 0x210c1ba4835906a 0x7e43c384cb1093) (w 0xc9c4218312909b 0x1f8a189c2cd0186 0x213e41d81f90eb2 0x128c11983b10ac5)) (q (w 0xc167884105be 0x2132428c3891096 0x103c24548538ae6 0x2f442ac08100fe) (w 0x15b419f4857806e 0xa1416f433f89ca 0x71441e485985ba 0x7c2001c0030002))) (q (q (w 0x106c0ee8487034a 0x21640628563082e 0x209c42588150946 0xcac1c9441b8a0e) (w 0x4fc09548158566 0x49e0628127107b 0x49c3b3823b0e5d 0x209c42584db02be)) (q (w 0x54a093c5071036 0x77c0f881cd034a 0x1ef4170485b83ba 0x12140ed8391039a) (w 0x216c0ae841903e2 0x2e405e810f018a 0x20542b181270062 0x106c24e82cb06f2)))) (q (q (q (w 0x103c4178507104e 0xc0de881b1096 0x14ac207884b105e 0x15dc1c484f50a7a) (w 0x158a001c81b09f6 0x4a40a7412790b2 0xc400d815482bb 0x14ae0a081528837)) (q (w 0xadc0a981950911 0x8ea3dec1a1007a 0x13a429e81c30bee 0x128a2fbc55709b2) (w 0xa04170473f8e7e 0xa8c24448158506 0x8405d482f853a 0xedc1f0485b8046))) (q (q (w 0x20e60de883890bb 0x77a42fc03d02a1 0x115c2a848618832 0x218e26d84e10712) (w 0x54a432c0990b35 0xcfa433c14f002a 0xcfe42182dd10b2 0x122c40782bd0711)) (q (w 0x129c25487d4901f 0x3cc05b47d58bba 0x21ae09983c290d3 0x21b610081ff0711) (w 0x20ec42b884b1069 0x158c189850e90df 0x205415f84550eca 0xe24425848b090e))))) (q (q (q (q (w 0x205640d84eb0ac2 0xdd422a82cb024d 0x20ec26584c91086 0x67410b41279096) (w 0x49c0f9881510e3 0x13ac2bd838910de 0x211440d883310ae 0x20563bb840f1076)) (q (w 0x67c0ac804b02f5 0x158c2ab838909e6 0x12e40d831f046a 0xb74025833f0e51) (w 0x8cc11b849d0762 0x20ec09b83c50786 0x1fba025c84b108a 0x1b6434d8437001e))) (q (q (w 0xc7e351881c82b3 0x1fc219fc431087a 0xcfc0ac881f0096 0x12e26084a70952) (w 0x13ce21c8443063d 0xe2406081fb0fc5 0x12741d885630bee 0x1fcc1198237093e)) (q (w 0x201c1e283f10786 0x13cc3f8813703ca 0xcfc0ac804b0626 0x20ec26084a70952) (w 0x12e425881b108a 0x67c2648195029d 0x43405e47e383f6 0xb0c1d447ef806e)))) (q (q (q (w 0x207e0d18154903b 0x12a40acc33f02b1 0x1024437c4c1094e 0x12e40a87770096) (w 0x69409b87fd0c65 0x10f430886430c7e 0x1f4426087d3086e 0x12c31b84a70952)) (q (w 0xea42f1404b8092 0x1f42658363050e 0x122c0aa81f90f02 0x175424081a50892) (w 0x129c26085db0b22 0x17743eb85d10fc6 0x17940d28137104a 0x9fc21b843d0bd2))) (q (q (w 0x17743eb85d10faa 0x1f5e2e987770982 0x12c3eb84130bb1 0x4e43e6404b8092) (w 0x173634785cc8faf 0x1f5e34686550fad 0x1f5a3f1c54109cd 0xdc3e647d7846a)) (q (w 0x1a3432a81550062 0x6a41438728902b 0x16b43eb88151052 0x1f5e419868d0caa) (w 0x1f8a40ac4130cf5 0xc401b823903fa 0x5543fe83c90996 0x1ac41d483631066)))))))) (q (q (q (q (q (q (q (w 0x10f435981370fae 0x17340d2827f0f02 0x1f2425384a90c3a 0x1304346868f0b5a) (w 0x17320fec5df0202 0x10dc21387c98952 0x205426081fd0d6e 0x12e024804b0c72)) (q (w 0x1aac007800d0b45 0x1e163c282be83fb 0x1f5e243848b032a 0x7423f1c0a3016d) (w 0x205605481bd03ee 0x1a22439c2350005 0x1ef635488730f7a 0x121a093c1f9024d))) (q (q (w 0x5040e9487388ae 0x13760de84e709ba 0x21d605d803d0d11 0x21de0aa812502a5) (w 0x55243cc4130d11 0x1f7243dc0310272 0xe141be8071009e 0x1e763d4879c8fbb)) (q (w 0xea41d683810609 0x1bac369848b055a 0x17b437586f30f7a 0xab43f047a98d76) (w 0x1d141c083a90d12 0x1e1c0e8814b0d8e 0x1b4c0f981bd039e 0x1aa43388003042e)))) (q (q (q (w 0x6a40d0819d0de6 0x1bac2f686bb0f52 0x1ea60de81d08007 0xe2f688150005) (w 0x1aa442b86711069 0x13ec2bb8389024e 0x1aa42e3883310ae 0x1ef628c813a824f)) (q (w 0x49c411883f10e9 0x17b435d86eb0006 0x73c3a281d08007 0x4fc42884e0824f) (w 0xe24416814f100e 0x21ec09381f509ce 0x4fc0a747e1837a 0x1d7c420482d8262))) (q (q (w 0x6d4315882d0e76 0x49c0f981f5042e 0x209c11a87e1037a 0x1f862e386710d52) (w 0x1fa428380c503b5 0x1cbc0e681350712 0x2f405c81550a56 0x4018841b10ce)) (q (w 0x171c41382350fc2 0x15323f0c1bd0d52 0x1b1a247c217091e 0x1cdc3c387110702) (w 0x1724355848f03e6 0x76c0ba81de8fd3 0x149408781ab018a 0xe2427a80bd0a0e))))) (q (q (q (q (w 0x7440c5814b014a 0x67410b81f3039e 0x1b4c41382350fc2 0x1aa42e381bd0fd2) (w 0xc43b141758902 0x1f8641684e10ec7 0x17b440a81750de5 0x314087884c82eb)) (q (w 0xc42838577017a 0x213c39d838909f6 0x132c421847f014a 0x7e40e78141027e) (w 0x98c34447e9837a 0x1fc04084db0836 0xdc11a80bd10a6 0x73c052813f0fd2))) (q (q (w 0x171c0de81f908fe 0x211424086a90ce2 0x1aec323800302ea 0x21e4024804b0bda) (w 0x1322001c0490096 0x16dc393404983f2 0x1c9a025c6990cc2 0x5d630c85990c26)) (q (w 0x166640d884b0e4d 0x158c051845709e9 0x15742ad855909c2 0x28e2458487057e) (w 0x127439387e30bed 0x5341e188290792 0xc401b80a30342 0x18663b280b7017a)))) (q (q (q (w 0x143c28884570ac5 0xb3c0494835822e 0xc42ae84e1038a 0x39c3af80b9057e) (w 0x121c040883501d2 0xecc435484f8916 0x216c425861890a3 0xa8c242461990a2)) (q (w 0xcdc30c8853853a 0x186625c832d064a 0x211401b87850f65 0x20cc42d8765017a) (w 0x21ae0fc81ce90af 0x127c24e80930bed 0x5341e188290792 0x39c3af80b90062))) (q (q (w 0x6840d4850f01d2 0x214440d884b109e 0x21d620d823a8127 0xb7c24284a110c1) (w 0x14f42ac823b057e 0x1f8c07980ef09ae 0x216c05181a11082 0xdc01880b70eca)) (q (w 0x3bc0ef40a3817a 0x52c09540ef81e6 0x156415f848b029a 0x107422b80ef09ea) (w 0x28c0e183b902be 0xdc05b876510b6 0xf8423540a3817a 0x6840a5849d0492)))))) (q (q (q (q (q (w 0x121424582df0e62 0x156c29e82bf0476 0x158c26c85870a8e 0x1d9442b80a304de) (w 0x28e05e80370062 0x115e10f821b05b5 0x3a405c814b03a9 0x3ac07381de90af)) (q (w 0x213c41a84190386 0x39e429881b090e 0x20d60d480810915 0x1372427c3370971) (w 0x6f409381f709c2 0x213c30c80a289bb 0x12e419288531096 0x180c04c85b48147))) (q (q (w 0x7dc0fa87268c33 0x218601b8031024e 0x1a3432a85ad0f05 0x122a3c1c0bd0062) (w 0xe4439388798342 0x154c19e487d8216 0x7d427584f88aa7 0xc41dc81270946)) (q (w 0x1e0c05280ab0152 0x19542d680b7017a 0x13e613681bd0d1a 0x21fe05c814b03a5) (w 0x2f2440c4550991 0xcc4190886110fa 0x218625c81bd046a 0x97a295c1a10a55)))) (q (q (q (w 0x2a405d487d807a 0x118426448838216 0x1fa642287e8910b 0xb64443c1bd0945) (w 0x17da444c3b10782 0xdd41658731014e 0x2dc05e84cb0062 0x166408b81fb0eca)) (q (w 0x15cc2ab8517108a 0xb3416d40a78ac6 0x17de03f80bc83f7 0x1ffe20c85070ffd) (w 0x77a422c5290355 0xf433d488b83f2 0x20d4051488d817a 0xc94196884f014e))) (q (q (w 0x48c432488f8972 0x8dc09c83c49123 0x6840b0841c9127 0x5861d8882508aa) (w 0x225641f80a9016d 0x158c43688310e4d 0x22660e68152912f 0x226e2ca85f50e4d)) (q (w 0xece2a883b309c1 0x85c28781f310ad 0x20d4073819d0342 0x12ec0f4881b0146) (w 0x12e419b8325065a 0x21ca073c26b10a6 0x7dc09348578342 0x1ef626b87bc90e7))))) (q (q (q (q (w 0xb7c44ec49d07c1 0x122c11d846b0296 0x92415f8031090a 0x3a43a3875f0172) (w 0x14f408b805b01da 0x151c288855b0afe 0x158c26c8093106a 0x206c42580a3111e)) (q (w 0xc9419684bb03d2 0x39c42984b9066e 0xf84234841c8127 0x4fc1dc815f0492) (w 0xc411d88410e62 0x1d942a585450b12 0x9a428784eb017a 0x21ca051c81b04d6))) (q (q (w 0x39e1358269037a 0x3a63af80e90ec9 0x1cda0afc1f5024d 0x196c05143b98e22) (w 0x9ac13487e9102a 0x29426b40a39036 0x9a6135813b0a32 0x1a0a135c7930d9d)) (q (w 0x1a2c13586850e02 0x98c25081cd0286 0x21dc134841b05be 0x1322134c15302aa) (w 0x73405285730ffe 0x54c13481bd109a 0x2e405e808100fe 0x22240518055006e)))) (q (q (q (w 0xec41e040a39036 0x6f402e815e84d3 0x1cdc3ee871080bb 0x1ab40afc7150416) (w 0x16a434a86a10bf6 0x1742cc81750536 0x29a02ec84b102a 0x212c40d805d1076)) (q (w 0xefc0aa405d9126 0x138403f81c5059e 0x16401b8551017a 0x206c428889300ba) (w 0x1c4c350405d9096 0x1d842cc804b02ea 0x77a025c815037a 0x31416f84a1039a))) (q (q (w 0x58c09d80010836 0x1fc43b815502a6 0x2f4290851b0a16 0xdc13784e50172) (w 0x12c02c805700aa 0x24c051884b00ba 0x7a41968325066e 0x12e25d84b903ce)) (q (w 0x53a02ac1e90e3d 0x128a02bc195031e 0xa02cc1c5059e 0x2642cb404b8096) (w 0x21fc054850e80bb 0xe4427c40938342 0x1cfa051c2350916 0xb5428580a7818a))))))) (q (q (q (q (q (q (w 0x7cc0bac4e709f6 0x85c05480a50156 0x215c051819d10fe 0x16b4190823510c2) (w 0x7a425c868d0caa 0x2e2051c4bb037a 0x13ec07380a90062 0xdc41a80bc81cf)) (q (w 0xcf4073856c84d7 0x9ac136826710ae 0x7cc018812681cf 0x6740498217017a) (w 0x13743a2815c8127 0x2f405b8031014a 0x20cc3ee86bc82bb 0x128c0ae850f0312))) (q (q (w 0xa0c1d48553061e 0x39c049848b055a 0x16b405186b104d6 0x17fc25c868d0caa) (w 0x187440a81bd03d2 0x1a3c2d784bb03ce 0xcc40ba87268127 0x29a051c321046a)) (q (w 0x15ac2b382d50a0a 0x29e1368267067a 0xdd423285650aed 0x1af426584c9061a) (w 0x1e0c28780730e6e 0x19542d680a3014e 0x7cc34685af0d1e 0x1d64052813f0282)))) (q (q (q (w 0x7cc3c381d1039e 0x6d40de8815042e 0x12e40f381e90c3a 0x12c04986b70976) (w 0x6cc3ce404b8006 0x7e410b85ef033a 0x24e2ee859303e6 0x77c051c08f0189)) (q (w 0x142c432812f02ae 0x173c2ed859109f6 0x12141c08810814f 0x2bc20c85ef0bc2) (w 0x39e0de80ef1046 0x121c3ce84550bdd 0x39c05380730352 0x17742c98093037a))) (q (q (w 0x77c07780a2814f 0x155c286852302c6 0x7440e7813d014e 0x1ec419285e30126) (w 0x176c2ea84b91122 0x196c0de81e90b9e 0x24e0f385d1109e 0x2c41ba85030af5)) (q (w 0x208c25180590596 0x57c2f784cb0dfe 0x1ec419283370bc6 0x7442ed85d50972) (w 0x6f40da821703e6 0x24c2f485dd0b26 0x79c0f485d10b9e 0xc02584bb0bbe))))) (q (q (q (q (w 0xd8c1c087e48097 0x24e06387f480b3 0x122c0a580eb03a9 0x2a415f80b9016e) (w 0x215c13584fb01d2 0x167425c832504de 0x1ec442786350c5e 0x7b429885330abe)) (q (w 0x12e2051c17301aa 0x28c2f980a78672 0xbac12682608147 0x18cc1568305007a) (w 0xd8c22f83a9074e 0x57c32484cb0992 0xc9419b863d09ca 0x18d431784b90f62))) (q (q (w 0x18dc2cf85d30c72 0x15240da821703e6 0x3540f6852f0a62 0x174c051864302e6) (w 0x8bc31940e78c72 0xb7417084a1024e 0x39c2f983390fde 0x190c0da821703e6)) (q (w 0x18e431a862f0146 0x9ac43640a38ba6 0x192422a84cb0ac6 0x18f41d4836300b2) (w 0x121c1968325055a 0x213c0d284b90916 0x39e31a862f0b3a 0x123a074c3b10e15)))) (q (q (q (w 0x18dc2cf80590772 0xb7c3af887480b3 0x15043f082cf014a 0xd8c1c187e481df) (w 0x284066837e8297 0x18cc161875f0fa2 0x85c2a6814b0752 0x982066c6370b3e)) (q (w 0xab41f2803d048a 0x117c1d486410c66 0x132c264836308a2 0x7cc066414b8ba6) (w 0x18f402c86490296 0x39c32184150f62 0x13a2066c6390ba6 0x127c11b88950126))) (q (q (w 0x214409b83c30792 0x68c0cf85988127 0x24c2a8889501de 0x155c02c850b0c92) (w 0xc9419b863d09ca 0x18bc2ce84b90f62 0x33407386430c6a 0x28c30881eb0be6)) (q (w 0x12c00185d30c72 0x1660d987188097 0x12e001804b0975 0x162a049c22707a1) (w 0x1a02051c6070132 0xcb425e40cd8e26 0x3be0f384ba81cf 0x102434280cd0c2e)))))) (q (q (q (q (q (w 0xc025840f0826 0x102420986808007 0x104c0018632819b 0x7d427340038096) (w 0x6f433b404b83ee 0xaf4159845a8297 0x128a0aec48b090e 0x127416d415f882e)) (q (w 0x68c39d41758782 0x19ac0e98153026a 0xf41ff81430ea6 0x9be1b484c684d7) (w 0x6de0db82c50f4d 0x136a162c0ab03a9 0x1d52167c1bf0382 0xba2187c137034a))) (q (q (w 0x3e4059433d8486 0x136c2a3824881f3 0xee61ad87d086ff 0xee21dfc10f016d) (w 0x129c1dcc6370692 0x10bc1dc44158982 0x18c21dcc4150fa6 0xfcc39c441d8136)) (q (w 0x116e16b866287e7 0x1f42234c1430f75 0x105421384370952 0x1f4c30844158c6e) (w 0x137616582f089af 0x128417944f9848e 0x1f7a281c0ab0f0e 0x28417d4505857a)))) (q (q (q (w 0x1446115825a8a1b 0xbe407f80950165 0xadc1cb451b85fe 0xfbe1f787c28a47) (w 0x5c22adc10f0e2d 0x1d0a0b8c1810846 0x1c9a1fcc2b707f2 0xe4a2b2c45d08aa)) (q (w 0xc342a74567856e 0x15b616781d28ad7 0x1e5a2cbc8990175 0xbd22cfc0ab048e) (w 0x50c0ea45af8942 0x18d616783888bb7 0x74a33bc32d0729 0x2ac12382f50942))) (q (q (w 0x2ce07f80b28dff 0x1c2207fc1490171 0x1262380c141027e 0x11d424a4709855a) (w 0x1c6644e82f08e2f 0x1cc603e8079072d 0x122a39fc0170479 0x9023a1c07b00fa)) (q (w 0x104c31947558526 0x46403847618c8a 0x62c1ef4119823a 0xee4308411d831e) (w 0xc8c1b383928773 0x1e4e19484bc8f07 0xe521d9c3b10765 0xf0a191c32306ce))))) (q (q (q (q (w 0x12741e04797893e 0x3fc0e9479d85be 0x5ae214816a81ff 0x7f23d3c1e503b5) (w 0x1f123e1c4ab096a 0x1f4e3538437084e 0x1f3a3eec41f0799 0xdb426545fd8bfa)) (q (w 0x1f7e43683890f9f 0x1f96174809b0445 0x1fa62c180990c09 0xbd23ffc2910935) (w 0xcd41cc4811913a 0x218615b884d821e 0x8ae11582310e05 0xe5a432c2b904c5))) (q (q (w 0xd8426048738572 0x93e017824e90eb 0x1abc007800d0af9 0x22260a186fe90ff) (w 0xf321dfc0ab077d 0x224643f888f884a 0x18d601b80310c69 0x14a020c02f0081)) (q (w 0x12cc3e1489d8526 0x1f1635387c48f87 0x15e23e8c6370fa1 0x10ac19f45798c36) (w 0x10ae21784f2867f 0x1fc2279c09d00b9 0x9c27f47f18856 0x1fd60e087f489ff)))) (q (q (q (w 0x226a44fc1e90f15 0xa84143489b8bf6 0xdbe150836e850f 0x1412380c0250e01) (w 0xa8c2b24505853a 0x8ae10d822a8acb 0x204a31ac0210c69 0xa8c43148138822)) (q (w 0x576417815c90c7 0x1eca3ebc82f0fad 0x20ec44b47b390a6 0x21064258840905f) (w 0x111e2238275089d 0x113e15382ab07d1 0x225e016802f07d1 0x12c425684af0fa1))) (q (q (w 0x1f5e01287d69143 0x228e21d842903f9 0x197a3edc13d0fb5 0x10940fe465f8816) (w 0xf405d48a58866 0x22a618e84b8914f 0x2ea455c05f0b0d 0x22be08988ad806e)) (q (w 0x22c62658197098d 0x1e72237c46f09a9 0x2323cec407045a 0x10418040298052) (w 0x12641458494811b 0x22d60b281809167 0x3a3bac03b0ee9 0x10bc00748b78882))))))))) (q (q (q (q (q (q (q (q (w 0x10b445b48b98886 0x12d4028864c916f 0x14430a818080a3 0x11f2028c00902d2) (w 0x1ae230ac4b30962 0x54a326c6b30812 0x8dc1e448bb807a 0x21ae0de886a917b)) (q (w 0x22fe0e080a503a5 0xcb42fe809d0d1d 0x9c425d84b903d6 0x230634b827704f2) (w 0x230e2fe811f0751 0x12ec25c81eb063a 0x9e415282a904e2 0x1aac30d88c104ee))) (q (q (w 0x1a8c13b8435067e 0x113e3b7844e9183 0x113a3b7c3f10d35 0x1a6c30d81370812) (w 0x113c3b7869e889f 0x6740da861b026e 0x1a6c15282ab0932 0x113e35386a31182)) (q (w 0x1ec419c88c30d2d 0x9e415282a904e2 0xfb234bc31d04ee 0x1d640e7869f027a) (w 0xf821f6c2a70556 0x50c410469b85da 0x1a7e15382ab027a 0x1a8c15282ab0925)))) (q (q (q (w 0x7ac25e42a5889e 0x51a351c335089f 0x50c1f7412d825a 0x7e426a86ae828f) (w 0xfb415482ab03e6 0x12ac3e842ab837a 0x9e413b82710556 0xfbe05383ed8d56)) (q (w 0x9dc037809701a1 0x6940c0861a81a3 0x2062355c2a5033a 0x122c19282bf08aa) (w 0xa6c25c87b1090e 0xa94207884f0c9e 0xf401b83ed0d4e 0x4bc09e86ab02a6))) (q (q (w 0x27434780df0ad2 0x78435780d1019e 0xa9420782711142 0x33e0eb86a70bba) (w 0x34a068c70103a5 0x9dc03780cf012e 0x33e19d84be812f 0x26434783ef0bf9)) (q (w 0x9dc13c82710136 0x786155863681bf 0xa6e04e86970d1d 0x177418080ab0d25) (w 0x7cc34f81d50142 0x25c15382a903c6 0x1bc03385c103c2 0x19e0f080df0b56))))) (q (q (q (q (w 0x7ac2fe829b0971 0x19c30d83ed0976 0x19e138827704f2 0x17f2037c24705e1) (w 0x25e1af834906b6 0x18341ae834b03f9 0xa0c1cb40df8d76 0x19c03841e1872a)) (q (w 0x81e033820680e3 0x6ba138c0670a99 0x19c39b41af80ce 0x3e033800e84ef) (w 0x1cca13cc0670bad 0x19c006429b80ce 0xa96033848e801b 0x22da08cc0670231))) (q (q (w 0x19c45c42a780ce 0x14603380508553 0x19e1cc830d06f1 0x2ea059c0b305f1) (w 0xd642ff42ab81e6 0xbc17f434b8d62 0x103c342435d8056 0x13fc12f43ed8826)) (q (w 0x123e007857087df 0x12fe11f8441079d 0x1536006800f0b15 0x88a2b4c7150c49) (w 0x8fc13e800d001e 0x3400785b4847f 0x34007858c8b17 0x170600680108b57)))) (q (q (q (w 0x37a2ebc23f07a1 0x1f1204bc2d7012e 0x125206fc34d06c2 0x3c2c1408b8116) (w 0x37c305434d801a 0x10cc21287c481bf 0x10ec21487c48bbb 0xab4131461b8c52)) (q (w 0x193e21683d28c6f 0x1a3e25684af001d 0x1a4e458854f098d 0x1382149c2930485) (w 0xa7c40546978266 0xd0413684648d3f 0x21ca2b7c56f0b12 0x9c17b46a78222))) (q (q (w 0xda417846ab8046 0x1abe10e821f0cb2 0xe5a399c73102a9 0x1cc40a947378106) (w 0x202e0ab812e8edf 0x1cda40cc2cf039d 0x342b8473780fe 0x1bec1774821885e)) (q (w 0x50c1fe84cb0bb6 0x1b8c1ff868685df 0x213c2b248738f36 0x8c01281d4916f) (w 0x54c433803e9173 0x230e0c784c89183 0x14323e0c1430f81 0xff41f1871b048a)))))) (q (q (q (q (q (w 0x109c2e6450d8286 0x231e2b284c8918b 0x13aa464c22d04b5 0x11942a78589056a) (w 0xa4422442b58a0a 0x1426284847e9197 0x1c622b3c3690acd 0x1c0238cc3ff048e)) (q (w 0xa141e448cd8076 0x23461b384ca919f 0xb82469c4e90af5 0x1cc405d48d58466) (w 0x218e159886291af 0x1302277c4ef0ac1 0xf1c3304561886e 0x135a1e3c2210436))) (q (q (w 0xfec12644d78956 0x49a12ec25d04c6 0x26400848d9859e 0x180c028861891b7) (w 0xf4209815491bb 0x1f9e02887e691bf 0x1fa2470c6630c45 0x238e302862300a2)) (q (w 0x1f9e31487e70c15 0x1f6e43587db0991 0xf72472c40b0d0d 0x28a473c21d0442) (w 0xf43c240a380a2 0x8841e04785806e 0x127c09348e98436 0x4fc099815091d7)))) (q (q (q (w 0x181c051862491db 0xdbe1b782f28147 0x23be1aa84430981 0x23c625384a90bf9) (w 0xaa630b82a91041 0xafa247c00d091d 0x1e1a277c03f09de 0x28c3204821837a)) (q (w 0x23ce16781d08147 0x4b247ac40f02a5 0x10c4452412d8336 0x228e21c88a2914b) (w 0x1f0234fc0270d3d 0x8841d947c187ea 0x195e0ff86568767 0xad23c2c0210f09))) (q (q (w 0x101c3bd42b58546 0x1e1614e878491ef 0x18ba0bac23302e9 0x26c2cd48f99072) (w 0x23f621b87d491f7 0x3a466c0351199 0x8fc17448ff896a 0x153a480c4b3096a)) (q (w 0x14427949038676 0x241e118825e920b 0x42484c03d0ea5 0x16bc3c340118136) (w 0x12d411f45af8156 0x243604d85b49217 0x163a1e5c4330795 0xc2c11f458f8136))))) (q (q (q (q (w 0x244604e860a921f 0x11fa489c3690a05 0x23c05b49158156 0x158c4238692811f) (w 0x1c2cd48479076 0x23f647e84c08b37 0xf020fdc32503f5 0x7620fdc1fb0766)) (q (w 0x1caa0adc1c302b6 0xe0404641c38632 0x12bc34785c0811b 0x3ac43445c1895a) (w 0x21a619588d48e57 0x23562028137029d 0x1a22166c2cd05b9 0xa441e848139026))) (q (q (w 0x24663b38688922f 0xe9a40ec3571039 0x6fc381491b860a 0x1014475870a923b) (w 0x56421386d891d7 0xfcc344433f867e 0x110c154491f8dba 0x109c31342a98c2e)) (q (w 0xdda215c42b0fe2 0xd1c13e462791a6 0xa9c1e9427d86ae 0x234e04c857c8fe3) (w 0xbd417b831106ed 0x248616982f486ef 0x1a1a1e5c23f0795 0x2ac363492390c2)))) (q (q (q (w 0x249e18682f2924b 0x119e15188ab08cd 0xf82075c0eb0555 0x237a155c24707f6) (w 0x102c38548ab826e 0x23560d288d49253 0xbcc17880af0d3d 0x14260fc85089257)) (q (w 0x173a496c4010791 0x4f4405492f813a 0x202e0de81cf03b2 0x18c1c2846f0375) (w 0x24c61b482f688df 0x1c9a499c5410ab9 0x242a49ac1a90342 0x65c31a490b8966))) (q (q (w 0x50c2ed87c103a6 0x22ee1ff88ba926f 0x24e60de881501a1 0x3dc34f80370171) (w 0x74c3c381430282 0x2ac16582f50f7e 0x24f60d481529277 0x25407c493f8076)) (q (w 0x73c07980b0812b 0x3043a640b183a6 0x2fe0ed81d9017e 0xabc26d803504c1) (w 0x3e63ba87270712 0x3e2157c3190f11 0x1bec0e98197015a 0xdac24f83b7076a))))))) (q (q (q (q (q (q (w 0x1c64155836507c6 0x3e62098143048e 0xe4a18cc14309fd 0x19ac33742b98572) (w 0x12d4259854c86d7 0x15fc0d484648cdf 0x148428e887b00be 0x29420c8163000a)) (q (w 0x11fc40a81df0992 0x6f4204886b027e 0x5c402c400583f2 0x16614d8071009e) (w 0x1fe20b1c32f0e0d 0x10241e2823710a2 0x7ac25d4171826e 0xde40ff8884846f))) (q (q (w 0x14f427e84f509b2 0x2a400b82810476 0xe540b1825900fa 0x2f405b872f104e) (w 0x1e042a64163865e 0x8ee1d484a9094e 0x5c250807d024d 0x2f417082dd0732)) (q (w 0x43c197869d0cca 0x12a4253854c85c3 0x1b3427ec8ef06f3 0x1d8c47542e185c2) (w 0x62c27f451d834a 0x14860f484bc8317 0x130429ec35506f1 0x7a425d44318862)))) (q (q (q (w 0x2a408380b68e0f 0x215c3c280bc820f 0x159425d848501ae 0xca43f78107105e) (w 0x179c33285bb0676 0x1b9c371840f0716 0x12e438386410962 0x151c0a0856c8677)) (q (w 0x34238cc24b0d3e 0x1c6417a84a105a6 0x41c3af80b90062 0x22b2068c0ab0fde) (w 0x3b437c4719821a 0x1cbe05480b70e56 0x1fac1b884551239 0x132c26481d10fc6))) (q (q (w 0x213c3738201107e 0x190404e84b10d6a 0x19942dd88150152 0xcec30385e70d3a) (w 0x1d3641a850e86e3 0x7540a086350176 0x1a7433285bb03a2 0x1fc28747858716)) (q (w 0x7fc31a81530176 0x6f432084b10dce 0x1a7433285bb038e 0x1d3405b41c78716) (w 0x1e140e381d30326 0xe2c2f3869d0b76 0xdc419d86e3081e 0x71e42a86e28327))))) (q (q (q (q (w 0x2d40e3852b0a1d 0x1b8c207869d0b76 0x12c437341c78bce 0xe2432088310a57) (w 0x16ec09388d9037a 0xa3a6c69d0cca 0xdc05e47859152 0xdc40e387eb0e9a)) (q (w 0xcec2f381930716 0x165c03e873a8e9b 0x28c0d2882d0916 0x23437381f903fe) (w 0x1b040e387eb0e9a 0xdc40c980a10156 0xe2c2f3869d0cca 0x1f619d86e3081e))) (q (q (w 0x1e4c25e84191205 0x21ac0a081d90992 0x1e12051c1e9037a 0x28c303811f013a) (w 0x190403e86e30cca 0x744050808c8147 0x19040de80a30dce 0x1a0c050875e8147)) (q (w 0x28c0fc86e7011a 0x15a2046c5e70c82 0x1d7c34140a3820a 0x41405e41938bce) (w 0x7340a9819d042e 0x1a0c3cd803d0326 0x64e0f986e30bce 0x12f405e81eb0145)))) (q (q (q (w 0x32c30340a38672 0x28439d8103021a 0x54c0a0875f017a 0x1a0c3b1882d007a) (w 0x85c312819d04e2 0x1a7433285bd0e2a 0x132c1b1879b0bce 0x23425886e70326)) (q (w 0x40e371807d0dc2 0x28435a830305f5 0x1a0c01e80bb0146 0x41408f86070082) (w 0x1f437085e70206 0x1b9c0c984cb06c6 0x1c42051c08d0962 0x28c10982071152))) (q (q (w 0x1b9c0c984cb06c6 0x1b842de808d0962 0x1d7c34f408d80fa 0x81c373807306e6) (w 0x6f40a086410412 0x16bc3c381d50df2 0x28e0f980ab0b7a 0xd1c1ab846f0a99)) (q (w 0x85c15281b104e2 0x1b0405185bd023e 0x179c03e86e1011a 0x1a7c2bb83768207) (w 0x1c54081419389f6 0x1c6405d8607020a 0x1b0405180ab006e 0x179c03e86e1011a)))))) (q (q (q (q (q (w 0x28c3af81928147 0x16ec41081f503ee 0x1b04055838b0d3a 0x28e37385e7011a) (w 0x28e051852b0c81 0xd8c04e87470d69 0x1b8408f866f103a 0x2ac23f864100fa)) (q (w 0x28c2f3808d0d82 0x1f4068860680fb 0x19942dd808d0d82 0xde203ec5e70d3a) (w 0x1f437283510ac2 0xc4c0748598811b 0x8cc40a865b0fde 0x1ad425583c50c82))) (q (q (w 0x1b5c2048137011a 0x1b8c2f3869d0862 0x1f437284fd0c4a 0x1f425586e4811b) (w 0x130421e83788147 0x40e03e86e50a7a 0x4dc0fc87f30a39 0x190408081e5081e)) (q (w 0x199404686e10146 0x1b5c37185e70d3a 0x1b9427e86250206 0x264157408d80fa) (w 0x13041bc829901c6 0x47c25583590476 0x1f4372808d0c0e 0x122c15e851c80fb)))) (q (q (q (w 0x189437086f5034a 0x10f422184370dae 0x5c2046c69d0cca 0x58c17086250cb6) (w 0xd6c30386b5021e 0x244c04684c110ea 0x4041bc864103f2 0x1a7433285bb0956)) (q (w 0x1f436686e30bce 0x23425c86e4811b 0x1ad404e86068147 0x1b34051832d066a) (w 0x1f604686e500fa 0x942021c04302f5 0x12e2046c497040a 0x84404640a3866a))) (q (q (w 0xd9c11a8564811b 0x20540fc84cb0992 0x85c38b81188207 0x5c619884b882c7) (w 0x44c27541038206 0xad42a783310732 0x11942c4836706da 0x71e0ff88308327)) (q (w 0x12e20ecc1a50ec5 0x6d40b141f58642 0x8162b284c682c7 0xccc1cb86a70212) (w 0xadc3c1856706d2 0x196c27f87ca8213 0x122a119c815046a 0x94615e823b8352))))) (q (q (q (q (w 0x16f2152c07904c1 0x42c05b42e1912e 0x2ac1c742fb8152 0x13cc2c243138f7e) (w 0x1c1df83130677 0x16d41ae85b10012 0xc4e004859b000e 0x1c1df877f0675)) (q (w 0xd742d8433b8012 0x166c00385b50676 0x235a189c3130012 0x274184433b8226) (w 0x1c2da810f0b0a 0x1d94004859b0626 0xc4e004859b0b4e 0x237c3a9818b02a1))) (q (q (w 0xf43db418b807a 0x53c03d815086e3 0x12ac23f863080f7 0x2ac38e85c90eee) (w 0xdce2c98009000e 0x16f42dc87dd07d1 0xbc016859f045a 0xc7413e874f0b4e)) (q (w 0xdcc2c2859b0626 0x7b2016c009000e 0x246c189427d8a62 0x1efc1b182eb05ae) (w 0xb408f80090b36 0x1c00483730b0a 0x35404f402d8626 0x1d7a1b9c2d7000e)))) (q (q (q (w 0x6743cc803d1132 0x161408f859b042e 0xc4c26580070012 0xc041b185a706e6) (w 0xb42d8802f0056 0x158c22f82e086ef 0x2f4040825d0452 0x210c2d085a90072)) (q (w 0x15242b985a708a2 0xcc40c40398aea 0x45c27d80bd032a 0x15dc2bd85170072) (w 0x132400f88490ae6 0x169c1c585a90b42 0x7cc26588950626 0xdcc016859b06ee))) (q (q (w 0xe0418040338012 0xbc01580330afa 0x24189802d0b62 0xc0c1ae402b800e) (w 0x1a4015872d0626 0x166a016c06100d6 0xf7a017c00908d2 0x176c24f8635032e)) (q (w 0x1cbc017814307fa 0x16a400f80d10172 0x242cd80ab0b42 0x242c2802d0b62) (w 0x2401584f3000e 0x2619282cc800f 0x102003c0070b89 0x11c403e401f87aa)))))))) (q (q (q (q (q (q (q (w 0xb61f2807c8057 0x1f2017c3eb00f9 0xfa403e403387ce 0x1061ea847a8073) (w 0x1f2030c46d00f9 0x11e403e406988ee 0x346239807c80d7 0x1f20a2c14500f9)) (q (w 0xf5443942298f1e 0x1f63ed807c859b 0xe2046c3d50119 0x82c26a42e188a2) (w 0xd8c266431388ea 0xe42c6830108a2 0x1d643c3813d0142 0x6f4112886b08fe))) (q (q (w 0x2cc17f435d83f2 0xdb441f83948167 0xdde1af886e86e7 0x1fbc01e836b0171) (w 0xde6124885c86d7 0x74c49d85490e76 0x5440cf863509ce 0xe3e1fe8143029e)) (q (w 0x2fa1e2c13711ed 0x245c22340bf83ca 0x1c03843d58896 0x81e003820680e3) (w 0x6ba138c00704e1 0x1c13b41af800e 0x9e6003827884ef 0xa6a111c0070445)))) (q (q (q (w 0x1c08c429b800e 0xf9600387e48233 0x58a02cc00700b1 0x12c43214007800e) (w 0xf9e255864282c7 0x1b3a1f4c4b5054d 0x12e40e183350752 0x604108821503c6)) (q (w 0x111414a82990516 0x18241ea816907d2 0x2c37584b3013a 0x2e32183e70022) (w 0x5e60a8817902a5 0x13fa0e1c16700e1 0x43439d428b8576 0xe2086c0bd0172))) (q (q (w 0x7e403e43d5848a 0x1b541f3c14b00fb 0x1b4c255863d094a 0xfae01e865e87d3) (w 0x9ae0de865b04d5 0x162a218c4bb07d1 0xf342128433095e 0x1d640de863c8867)) (q (w 0x1d7a21ec1f30412 0x4d434a865d0e76 0xf40a981950ffa 0x19cc15d81a5090e) (w 0x1884368840d0bc6 0xaee367867f0246 0x1862223c3c50cfd 0x243435844698576))))) (q (q (q (q (w 0x11a415d844f0672 0xafa15dc62107d2 0x11a614082391266 0x18841f481eb0861) (w 0x10c404e86028863 0x10cc22386ca8863 0x10c435882bb0c42 0xf1449d44338da2)) (q (w 0x12c436a44478f2e 0x2a431e85db0402 0x139a236c5e3102a 0x11be3f08153006e) (w 0x1944098826b071d 0x68c10b81050fd6 0x74c052846f033a 0x12c431e81bd0cb6))) (q (q (w 0x1a5432e85b3087a 0x1ac41fe81430c42 0x11b436885e30862 0x11c60f5871e887b) (w 0x7fc23181770331 0xf4420838f033e 0x12ec0bc80370062 0x50c236843d0daa)) (q (w 0x16cc23886190246 0xff438686950cba 0x1b442f184310d62 0x1f8a0bbc62107d2) (w 0x1a4c381884701da 0x224c42880e9088e 0x1b2c3298137109e 0x188434a865d0b66)))) (q (q (q (w 0x1b5400482bb0902 0x10c435881770866 0x198c1f486d10bc6 0x10b40c240ed8862) (w 0x38445a417782da 0xa3416441998232 0x29c358428d810e 0x8540cc42bb87d2)) (q (w 0x180c0eb86190f0a 0xfa436886b100aa 0xaec46e419981da 0x66607681990c7a) (w 0x26c0cc42bb813a 0x35c3f587f8871f 0x1b540e384bb0972 0x16d409184b10bc6))) (q (q (w 0x180c1f486950cba 0x180a15dc38f0576 0x18f40cc809d0e0e 0x43215dc3e90576) (w 0x50c09c88bb023a 0x178c091803d06e2 0x197404e890d0c06 0xebc1fa81990d2a)) (q (w 0x3b208ec67f0d96 0x47415d86cf0e26 0xdc6156849a823b 0x3b4214843b0b15) (w 0x3b21c7c2bb0d9e 0xfd615d86cf036a 0xfd424b828d030d 0x1b3c015868f0876)))))) (q (q (q (q (q (w 0x3b4486811d0576 0x7e4405411d8332 0x180c0f4890d051b 0xfa61f48199013a) (w 0x4761f4811d0da9 0x243439a84b5071d 0x1b3c0cc80ed036a 0x3b608e863d0576)) (q (w 0xf7208ec72b0f9d 0x66624e829f0546 0xf413042bb85e2 0x3429d438f8826) (w 0x131c35643dd801e 0xa8e15082a3094a 0x3b208fc11f01d9 0xd64076435186a2))) (q (q (w 0xd4e1a980ec86b3 0x3b21aac35501d9 0xd3c076435786ae 0xb0e16180ec869f) (w 0x3b21c0c38101d9 0xe14076437d86fa 0xe0e1c180ec870b 0x3b21cdc39b01d9)) (q (w 0xb1c076439f873e 0xe861d080ec858f 0x3b21d1c3a301d9 0xe7407643038606) (w 0xd0e1a180ec873b 0x3b21a2c34501d9 0xdec0764347868e 0x46e08d80ec86f7)))) (q (q (q (w 0x3b2090c12101d9 0xe9407643ad875a 0xe9e1d380ec874b 0x3b21d4c3a901d9) (w 0xe2c16440ed8756 0xc1e1c583068593 0xd2a184c38b0611 0x104449f434b86a2)) (q (w 0xeae13983ca8717 0x1c413880d10931 0xeb407d812101a3 0x103c42940fb874a) (w 0xa7420388c88797 0x66403743e9853e 0xaea0ccc3fb0542 0x130214fc2a1053e))) (q (q (w 0xf2c35242bb86aa 0xe9c04483a48797 0xf2e1e586a08113 0x664114883b0d59) (w 0x1a943488679049e 0xe920ccc3cb0606 0xf721d2c2c3069e 0x20ec35684af095a)) (q (w 0x6661e58199074a 0x1a44127829f0451 0x104c41d86ad0702 0xf2c33c86a50332) (w 0xcd404e85fa8333 0x664150829d0726 0x198c0ccc2a30d52 0x6641f4868c8453))))) (q (q (q (q (w 0x19e411486990d4a 0x127c0e583e08333 0x3c11183d08453 0xa3c25484a7001a) (w 0xa3e0d287fc8447 0x1cea14ec2c30759 0x664400429f8332 0xa8e0cc87cc8543)) (q (w 0x139a1d2c1990ff1 0x6642a843cb8332 0xfa60cc874487bb 0x17a1fac19909e9) (w 0x6641c4405f8332 0x10460cc84fa8713 0x155a218c19909d5 0x6642b144338332))) (q (q (w 0x111e0cc84e4887b 0x1662236c19909b1 0x66441544718332 0x11de0cc855288e7) (w 0x21b223cc1990e4d 0x664420447b8332 0x49e0cc8126897b 0x12a266c1990a1d)) (q (w 0x664407404b8332 0x13960cc853889b3 0x1f7a273c1990e01 0x66411544eb8332) (w 0x13d60cc86348457 0xeca27dc1990f59 0x66446643b38332 0x143e0cc870289fb)))) (q (q (q (w 0x2fa0fdc19903f5 0x66449c40bf8332 0x14760cc89368a2f 0x3e2295c1991269) (w 0x66400240f98332 0xdae0cc836a800b 0x4320c9c1990325 0x664135410d8332)) (q (w 0x6660cc846e84d7 0x8e203cc0790999 0x15041ee446f8a7e 0x4840dc82168a73) (w 0xd3c1a1887e8a77 0x150644785d68a7b 0x346090811b01a1 0x14ec0c1811b0385))) (q (q (w 0x17320e1c2090f46 0xe7c3cf84970876 0x1c423a831306fa 0x17321cfc1b50236) (w 0x85a23ac43b0852 0xe7e0da8277073e 0xa7a2a6c11f042d 0x19ac09a819f0346)) (q (w 0x50c01e89091176 0x227c00385fe8aa3 0x7cc10b8085073e 0x52c0de86bd0eb2) (w 0x81c163808c810b 0x1d9c08281c3042e 0x24140b685ff0eca 0x61c0c180850c72))))))) (q (q (q (q (q (q (w 0x187438284350d76 0x177c45d8551033a 0x1ae40a183fd0caa 0x1d7c2ef40858cf6) (w 0x3b2042c67b010a 0x2440e9408d858e 0x117c11581c10946 0xf0418584af0d7a)) (q (w 0x6d424a847510a2 0x1f0438584510c3a 0x19ec0a183fd0b5a 0x21435983af0d72) (w 0x70e21b88c4810b 0x1c2115c4ab0d75 0x125a1cfc11b0242 0x2ac38d41af835e))) (q (q (w 0x22321d7c14307fa 0x17fc25d84b901ae 0x8ae11585df120a 0x137a2a9c4af08e9) (w 0xf0c445801b0122 0xec420c87490946 0x47c0014557837a 0xc742ab854f0662)) (q (w 0x11fc02484b91046 0x7a40a0813f0bfe 0x1af40a584bb10d6 0x195435c84090aa6) (w 0x1acc11586390b5a 0xc2e23a830b0902 0x11d6139827b0889 0xc740018103023d)))) (q (q (q (w 0x7a42ff85df0972 0x16b432a86bd0976 0xc2c35b822b0c72 0x155e03580328aa7) (w 0x1f040ae84530a55 0x66c14c818082bb 0x5742568557088a 0x47c10a81f50662)) (q (w 0x16b432a80030232 0x154c3598401096e 0x1adc11584b9063a 0x8ac31c88150616) (w 0x57438385fe82bb 0x1ae42ef822b0c72 0x10bc3e4415d8cc6 0x5760ae86bb0886))) (q (q (w 0xc8c26c819d030d 0x66e08788371066 0x66c35b81b50ee5 0x18e42d686550bbe) (w 0xd842ff82970456 0x129c25485cd06aa 0x19340ae81010982 0x464001419b8446)) (q (w 0x59402e4297835a 0x17fc08c85ff0306 0xc740ae82970006 0x12ec0f485ff0972) (w 0x8ac31c819b0d76 0xe0417c405d8d72 0x5760f487928233 0x11a20b2c24f0059))))) (q (q (q (q (w 0x122c3a1801704b2 0x4dc0d281550792 0x30c287419b8802 0x14fc27540c18182) (w 0xacc15e80170472 0x122c0aa83c9056e 0x4dc200819b038e 0x150c2c3422b834a)) (q (w 0xacc00b846b0472 0x15c07483c9056e 0x66c245848702aa 0xc3c0d281370802) (w 0x16b4115c22b04b3 0x1acc35b805d0c3a 0x4f41ea42978d72 0xe9c14480ec8617))) (q (q (w 0xf560778638861f 0x153a042c085052d 0x132432d80e90186 0x7940fc81bd03b6) (w 0x9fc43a85ff0c9a 0x12a431c85cd0386 0x19542558101094e 0xa5c240805d0c3a)) (q (w 0x30e35d80850d66 0x17430e84b107a9 0x10c07141db8186 0xc7413c80cb02ae) (w 0x12e42ff8639042a 0x4dc25d81eb03ce 0x67413881b10372 0x5042b540438d66)))) (q (q (q (w 0x55e0e784c90996 0x15340fa823508f1 0x55c0f9820103fe 0x3a425c849f119e) (w 0x17fc32681370e16 0x12042d6865503d6 0x1af402185df0d66 0xa5c04280c303b6)) (q (w 0x30c25d805d0c3a 0xa7c05c40438cc6 0x6840d4813f00bb 0x24f2042c15502a2) (w 0x68402e40c3806e 0x224c04281530266 0x14aa02ec4050186 0x20a4413886905f6))) (q (q (w 0x17602e8405029a 0x209c2458863090d 0x53c09988bf0186 0x176202889300ba) (w 0x234a042c1390fed 0x6cc44e41b180a2 0x10b40bb818307a6 0x6fc41e417782da)) (q (w 0x6ce27083b30266 0x73c052813f09b5 0xde20edc2cf11e6 0x2a41e5829f0a92) (w 0x6c1f742798156 0xc443381510342 0x14f41744297881e 0x1af431683030c9e)))))) (q (q (q (q (q (w 0x89c20d822f034a 0x50418c825f0eb6 0x103c01880a9052e 0x98a14bc0ab0d92) (w 0xf7c24180938126 0xf420781330dbe 0x68414f8909076e 0xc6634581430cea)) (q (w 0xf44331890f0865 0xac424183df076a 0x152c36f825d0e4a 0xc6421881390036) (w 0x69431680b90152 0x242445d80c30342 0x19d42e581431112 0x976345803d081e))) (q (q (w 0x103c14b80850dbd 0x128a14bc25d0d16 0xac425c823d05b2 0x40412f82610de6) (w 0xb3c0a881290266 0xe2414b8545053e 0x6840d484ff0862 0xf420786750b96)) (q (w 0x2ac054825d0d16 0x9762238576847b 0x3d607a84470f8d 0x132c26481d108aa) (w 0x2dc03c80b8852f 0xc660eb800280f3 0x1cda1bcc09b0b09 0xda43b783d586d2)))) (q (q (q (w 0x54c0bc81aa87bf 0x106e05585ce87df 0xb86137813d05c1 0x106c17984a103a6) (w 0x16542fa80f906d2 0xe4a20dc2eb049e 0x1dc1cb44698102 0xf64137407580ea)) (q (w 0xf6634d84a280ef 0xda424e807705e1 0xf661ec81d288d7 0x72625081c905e5) (w 0x50c1fe846b07b2 0xb822a1c73d06d2 0x72417b81d3048a 0x150c39e83690156))) (q (q (w 0x13ec1a0839485c3 0xe4c06b83968a8b 0x5f400e82530a9f 0x14940d58545008e) (w 0x11ec1fa84e70aaa 0xda427e815507aa 0x7639e81ff0402 0x94e1b483d50e65)) (q (w 0x119413384190039 0xb4c168826f0d3e 0x7343a382f305ee 0x1abc1708543096e) (w 0x94c02f858705d6 0x7fc10083690d56 0x57c263401d8e7a 0x13ec3c18333087a))))) (q (w 0xbb412b8393072e 0xda435582eb0d5e 0x4ac20c846484af 0x95c178849d04de) (w 0xbac357803509b6 0xda4355805f0b0e 0x6b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,990908478737612921),(2,172883549038328849701830947347127215529990),(3,9408924974857191792797),(4,8389353557),(5,1080994216991916090),(6,128657491853459),(7,128657491853475),(8,131955690848368),(14,5131764103067989686291215826608164),(15,1630311),(20,936845490254913676),(21,140203907735654),(22,15973531750),(23,13288915046),(25,15973269606),(26,161677200978805983140131815072348176192794098217422287372801933321),(28,130855172620390),(31,9740205143287027277828),(32,1080995317913337959),(33,1736788),(36,8523726907),(37,1783460091014545414),(40,102815948365981),(42,68725181472797),(43,61029875048484),(44,6862972516873744400541),(46,2292162378420161774127325269663750),(47,1823983139865886726),(48,132507192090726),(51,866596112242180292797012377630),(52,140203773485158),(53,140203772993638),(54,17047724158),(55,463922444504809545),(56,11678236816),(58,53332622319629),(59,4685936919916181119047),(60,29015916906329265133502470),(61,57177155076113),(62,8523661371),(66,468429889134075909),(68,999920078052008032),(69,1085498367919399057),(70,8892330561403274535008),(71,17593998188563),(73,1031381494641795080),(74,1319063),(75,1053963823134769180),(81,8389402653),(83,8389304349),(88,10256777042040805589010),(89,118761685827730),(95,10967388620713020223802853244855697412),(96,2150123604822501335320604474130436),(97,508963935047852049),(102,15301812329),(103,68724644610077),(104,1085481870210941024),(111,1139539363417227292),(115,68725986992188),(116,58830852235309),(117,34636696854536),(118,999917878492004448),(119,8389091373),(122,262472306053458114634186244119),(124,36573806509518714212728838),(125,8892321554207240667232),(127,27490273927190),(128,2072702),(129,314474553079750593096144068614),(131,2080612377),(132,314470925711950906702401085446),(134,19948973277234494588387332),(140,1148536666665304160),(141,10805829728),(142,69825498177561),(143,10805813344),(144,10805715040),(147,2435249468396026331140),(150,1400999),(162,96218475946086),(163,69826572509285),(165,8523669563),(171,2576143350272859843478139412398130),(172,9335119983066211024996),(173,279256166205595683),(174,68725584125981),(175,61030076661810),(176,6044472532814278748701043766689826),(177,140203839586362),(178,15973662822),(181,1085496714625130659),(184,8389402701),(186,468429892758446157),(187,1058471819064221852),(188,468407899371388936),(197,2454429079564622146519452040241168),(201,1416267479901598589648196869684263702346539014),(204,17281302703093895436697666842106413062),(205,4464621028127384698925),(215,8892402629995650195614),(216,1144017121300422782),(217,8052366703741283948811615025020932),(219,1085498365838729361),(225,9335137999113988767828),(227,8523751471),(228,51682885492787),(236,508963935517614085),(237,14499438113597652254724),(240,53332622811168),(250,8389402715),(253,2535558722513143396163458997207044),(254,1135035763589218428),(258,2576145822525718156970339017555974),(259,12819325072),(268,10872832067),(273,2072805),(274,13355991186),(276,468430990793400343),(277,4464621028126579073030),(281,34155917976800758688342041),(282,6509764625),(283,8388976669),(284,11953868503918762827780),(285,62129386946577),(286,628911625584912040003947929623),(287,1053968221517553861),(288,14228750533),(289,15302492357),(292,179226167279687),(293,179227241021511),(294,179227241136199),(295,1753287),(296,62129387085841),(297,4685941422415625355281),(300,4649124504258904490029),(302,1580821749363736642),(308,58830852235332),(309,3800358078244809187353),(311,69826371133527),(312,16174686366),(315,17114325136),(316,141574579910053045044782404648479039209476),(318,1801473389945520156),(323,2576128492272046993798200480104454),(325,279805279660100927555956490270),(326,89618720981051),(327,508946893087473689),(329,15302434957),(331,2576145823130181111819149853048882),(333,11879686302),(334,8892321554207039815776),(335,19948973277232295430979588),(336,9683451965250996778236817783183518065606053199878),(337,4685770264734903435268),(338,3837283095438648680465),(339,1067479020399337635),(340,1139541012482949164),(341,4464575990481239482406),(343,122608030015634),(346,18445188629502782599727253331441336326),(348,436900847076057105),(349,139104060285024),(351,12396644407632368042000),(352,12396716465226405969936),(353,132505178579040),(354,47832916869145),(355,132505178087520),(356,114912656490593),(358,860263),(359,1769950940862922756),(362,14647120165776485146642),(368,572023679639805977),(375,572023680042459198),(381,6509813785),(385,119311441764448),(387,14564376673),(388,14564360289),(389,130848729391143),(391,999917878290677856),(393,140203907596463),(394,995415928669397190),(396,990908476992462907),(399,1080992568060772464),(401,572010485097168925),(413,436900842579345425),(414,1026941675816788172),(415,1139541012483276900),(417,121510733455456),(418,139103053766752),(419,121510732996704),(421,1139532208202743836),(422,1053967671761666148),(423,121510330736736),(424,139103053717600),(425,121510330343520),(426,139103053652064),(427,121509793472608),(428,139103053258848),(430,729663412506157081),(434,53332421566534),(437,31434764831877436501336068),(439,21103644583929879178573505290618142726),(440,132506990280785),(441,69825498677279),(442,12913153249393756520478),(443,1139527814250102884),(444,117108861272092),(445,122610245099616),(446,140202699612256),(447,212947450041573385342862540804),(448,140202699579488),(449,122609976205408),(450,140202699120736),(452,1765436344710070278),(453,62127306227729),(455,544979540276461593),(461,122610378874976),(462,122610110439520),(463,11678261344),(464,121510599204960),(465,121510061940832),(466,2435177402006365216772),(467,999920078052130912),(468,999920077515260000),(469,1085496168426414285),(470,990910679237263456),(471,544996034964283417),(473,30529029805961730265759748),(476,1139527816195817516),(477,14499618279578013556770),(479,53332152655897),(482,544991085953884205),(483,15301369892),(485,1783450743219552262),(490,572010484828872721),(492,3837386691975114539046),(494,1783483732595408962),(495,4685941422415625371665),(498,120960776315042),(499,1040443),(500,2435145871860567244804),(501,454903697760428057),(502,16107118697),(503,752701397645657928955733344264),(504,66527366520868),(505,56631627522121),(506,1751925545827958790),(508,572019281996030025),(520,1805968741356404742),(522,1139543211171594298),(525,47152792982954147104497692),(526,117110471934010),(533,1139541012483276844),(536,1841997538375368710),(537,1837526928123854914),(542,1769972933713297474),(543,16980418733),(547,1806001730732261442),(551,68725651120157),(555,6174711875),(557,1876053),(562,13503521126143666995246),(563,311994743918519630106273644550),(564,436900847075729425),(565,572013784169455703),(566,1751958535203815490),(567,14499519186090680950788),(568,262470492295730738828130066448),(569,118780799154817694094082084),(570,1135039063399366875),(571,262472305979671137239836409884),(572,262470491963644309505084358662),(573,1765480877145587718),(574,1144046262788374702),(575,8523309078),(583,128657491853384),(606,2028451431934207563698445481984004),(607,125908377247917),(614,29015916919841163728519174),(619,139102985338924),(620,21103786602891600064301792292342317062),(621,14499438098204019703812),(622,51682885673030),(623,1825580282690812405835944039596036),(624,14647012050793696116740),(625,14794586003383372529668),(626,38083487868848175575072774),(627,2435145874609010769924),(628,15089733908562725355524),(629,14462819364270365605894),(631,237708971094869580593655521284),(632,3219725),(633,10872922196),(634,2435199926601437618185),(635,1085497266528452719),(636,463922444504834121),(637,13903864545800483934175238),(638,2693521893779491143689),(639,3763523139640452431888),(641,51682885484569),(642,2292174757820739162940200003551238),(643,3219739),(644,118761685246011),(646,8191327264452174004327),(647,262470491963644302907209203716),(648,3837377674879584247878),(650,3318049),(651,19949452852044165630001156),(653,14497276102),(654,31133566394633660336881673),(655,3285291),(656,68725651234845),(657,508960090515644448),(661,279806488733471972926903533574),(662,3219773),(666,3350845),(668,1463728159052103746),(669,132503903019104),(670,9371999953267587006560),(671,3219781),(672,132506520862933),(673,572023680042541143),(674,31789043390194625989464378137946117589969125113862),(676,3252551),(678,104465417085024),(679,436900846270652445),(680,31435871668058602411859991),(682,3219805),(685,563003286043729945),(687,3285329),(688,139104395952333),(690,2576145827663652890332513010057222),(694,14499438100403311394820),(695,67793143081153682580200889057141964828),(696,10872832072),(700,1053962173263740972),(705,125355198398564),(710,117658617004118),(711,14295515256),(715,3837206520498537832456),(721,138549337931900),(725,1053962173935091798),(736,140203840340080),(749,6912720918),(750,1085497817693896824),(763,26939712741384),(766,1053962173263609884),(778,131957435883694),(781,1085497816954896428),(787,20937288280170186288882598133677211652),(795,941309501624582152),(811,8523235375),(813,483375),(815,454903697760428040),(817,1876180),(819,139104395952301),(821,57177624829960),(825,62129386946605),(827,563003286044188704),(839,17114431651),(841,314470623812604961912772984898),(843,119989614136312752498589700),(847,3763460089245669244944),(849,68725986664477),(851,436900845800628241),(853,6308945927),(855,117656267792451),(891,508960089374457885),(892,51682885484566),(893,6644285478),(894,60480119693374),(895,463918595274227737),(898,16980517093),(899,8389091357),(900,132507124498513),(901,57181383442477),(902,6913040429),(903,5838675976),(905,16175112365),(906,132503903248544),(908,15944596504593),(909,495453140527923222),(911,68725181480989),(912,60480119693410),(913,14966317166),(916,8523595835),(917,4228112409),(919,5838725145),(920,53332622319625),(922,1062952328209211555),(923,53332622581777),(924,468430992874053705),(926,69825498636350),(927,11953940565911115702281),(928,50583239729157),(929,62129386430473),(931,51682885672982),(932,499958389490360388),(933,508963939007463441),(936,1031445275444158669),(937,56629748072456),(938,14228693133),(939,409607),(940,6912720946),(942,139646432706585),(943,4899151894),(944,12483108922),(945,468400752545701893),(946,4899209241),(947,53331213131801),(948,55531511914569),(949,55531176370249),(950,454916894383218717),(952,508962288934920228),(953,1062971021853065389),(954,468427692459999249),(955,16979574869),(956,508960090381426720),(957,468429892288585764),(958,4169432588350818648072),(960,16980254925),(961,572010485097562141),(962,954865386322370681),(963,47832916967449),(965,68725986787357),(966,121506505031821),(968,1677877256),(970,508963939007668272),(971,57181383057444),(974,66527232172105),(976,12752125985),(977,140200283340960),(978,11812470847),(979,2287662005008810090522),(980,4161232918),(981,139650796044433),(983,29319919527919614859747397),(984,8389402709),(985,21103786602889484075227631108973903878),(986,131956697145449),(988,454910296508121096),(989,47832111562777),(990,247607956756579826726766428164),(991,51682885672985),(992,7382818917),(993,13691740284),(994,128657491853432),(997,508960089106333721),(999,69825498431519),(1000,1053962173263855674),(1001,1139543212782469240),(1002,16980213784),(1003,2292169805757834017139086525186064),(1004,139102985846828),(1008,982955825699088333880911085574),(1009,17594266624019),(1011,102812390621212),(1012,125355198021660),(1013,2147688453),(1014,6174711827),(1015,1946361873),(1016,1031444174590025891),(1018,46730989215763),(1021,65977207463961),(1022,508946893288800281),(1023,1085481873164509360),(1025,139104395952248),(1026,5839069209),(1027,55531042054180),(1028,6913040454),(1030,69826572509246),(1032,3837386685926659637270),(1033,1134975283402383405),(1034,3959676953),(1035,3837377677628564643848),(1037,204807),(1039,468399102674214920),(1040,47832917041177),(1042,572019282264522800),(1043,6510305365),(1044,58830852235300),(1046,57177826238499),(1047,2576145826152495615814226541674502),(1051,69825498406943),(1052,548923),(1055,8523096095),(1058,14905473641656705450000),(1060,12913153249393488076830),(1061,696387),(1062,563003285104205849),(1063,8389304397),(1064,6980149283),(1067,62129588469807),(1068,5704925261),(1069,2147688455),(1071,468414495971377177),(1072,4612194978516493901849),(1074,3837359656632179630088),(1075,57177826181125),(1077,8523309094),(1080,12751994929),(1083,57177826156552),(1084,62129386946607),(1085,468429889805164549),(1086,468414498119122969),(1088,69826572542014),(1089,53328394526728),(1091,6577340475),(1092,56630687899673),(1095,16175161573),(1096,9372031482863361294462),(1097,57181383335941),(1101,386269332112014665571836854288),(1103,68725986779165),(1104,17114431546),(1105,1085497816955330684),(1106,1085497817693896828),(1107,40134322102294),(1108,1810557),(1109,4464566969535471919129),(1111,53327991848977),(1112,8523595823),(1113,132507124736176),(1115,21104030014093995831937954097104289798),(1116,507911),(1117,463910897015111705),(1118,468429892288282629),(1119,2550341651),(1120,79792941341618421117419536),(1121,69823149514799),(1123,2576145821316275783483450678444038),(1125,8855504637150434468012),(1127,468429892825489444),(1128,69825498669118),(1129,139648849649790),(1130,62129185333286),(1133,131952268255344),(1135,544975690307764249),(1136,116559776088108),(1137,1026923526088917020),(1138,8053923941),(1139,60480119693379),(1140,6980149315),(1142,57181382926344),(1144,139101912399900),(1146,544997680540336136),(1147,544991085953884196),(1148,1523779),(1149,14295515160),(1150,139104395952152),(1151,128656552190115),(1152,1031445275444158651),(1155,3837377671030823256069),(1156,56629748072473),(1157,125908377182395),(1160,14295171100),(1162,69824827318297),(1164,1134975282328084505),(1167,1135032458745274453),(1168,47833453608979),(1169,4612226512511589130265),(1170,1135024762163240983),(1171,418884798963662870),(1172,55531914469421),(1173,30831076779917153740898320),(1174,544997684097351716),(1175,14294417432),(1176,572010484829044758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441887,get4 s2441887 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441887 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1514160854f02f9 0x9bc23282670832 0xfc26e83650026 0x2b40d580350d3e) (w 0x740e98151029e 0x13b429285590b0e 0x11ec1fa805f0aaa 0x12dc0ff820104a6)) (q (w 0x72435582e10a86 0x136a009c3690e7a 0x5340d581350cd6 0xb4c0e688c1003b) (w 0xda434f892b1262 0xfd429284ed08f6 0x36201ac20103fe 0x96c01fc0db0722))) (q (q (w 0x20b439f81ef009a 0x74c26d81b305da 0x14fc27884fd002a 0xb4406482cb0a5a) (w 0xfa00ac2d30a0e 0x4d400c826303de 0x540a984e70036 0x119413384190a8a)) (q (w 0xb44137801d0192 0xf2c1b482cb05a6 0x14942aa852d0a0e 0x5602f858707ea) (w 0x219c26d81290945 0xbcc05681cd003a 0xfd42928035002a 0x7fc10081f908f6)))) (q (q (q (w 0x72435582eb0d5e 0x4441a0401586d2 0xd0201ac393072e 0xd4040839501b2) (w 0x15242c0846504ce 0x640f788650496 0x136c064801b026a 0x1cc4283852d0aaa)) (q (w 0x15bc00d84e88033 0x1a9c15c886504ce 0x151c2bf824b08ca 0xb4c168826f0032) (w 0x4fc3a382f305ee 0x541ef8731039a 0x1cf40ff820103f2 0x1abc1708543096e))) (q (q (w 0x4c1b486ab05d6 0x42427d85228027 0xda435582eb0d5e 0xe4c19984fa802b) (w 0x11542b2850503c2 0x5434f836504de 0xda435582eb0d5e 0x7fc100801304a2)) (q (w 0x4e17085430e7a 0x1cf40fc84ab0ec1 0x11a41ca40138026 0xb6c3d7892a802b) (w 0x177a00cc0150596 0xcb400c4035900a 0xd43df84f90bda 0x7fc1b4841b013a))))) (q (q (q (q (w 0x229a00cc0130e7a 0x28c2f680ab021e 0xf6200cc0190026 0x1a7c23583d707b6) (w 0xda40e481ff0402 0x4c25c85ec806b 0xfe1b48395021e 0xfc19a83bf0bd9)) (q (w 0xd417b403f8026 0x1361b480ab0676 0x5ec092813509b5 0x10f420c84bb03da) (w 0xf6c12585470a5a 0x1aac17981d305a6 0x92c2a483dc8193 0xbb42518077082e))) (q (q (w 0xf5419883210192 0x7e401a801500ea 0xbac357803f0032 0xda4263873d0392) (w 0xd649785de802b 0x6401f84c7009a 0x17b200cc3690e7a 0x1efc00984dd002a)) (q (w 0xbca00ac3690032 0x17ca00cc2d3015a 0x173c055847f0956 0x1cbc01b8116807f) (w 0x145405580b9016e 0x5cc25d81ed0a66 0x11fc01f860d002a 0x2ea01fc5cf0156)))) (q (q (q (w 0xf40cf81a3099a 0x7fc0ea404d91be 0x2e407f84f50292 0x1de06883a880eb) (w 0x20fc026c0750099 0x17c42fc803d0176 0x16542fa8015007e 0xe9a01fc5cf0156)) (q (w 0xc0c08c4075860a 0x2fe0ad80be8193 0x2fa068c24f0071 0x1160238045037a) (w 0x11e04880ab05a9 0xba2048c35b0af1 0x9c424b40bf8606 0xea206cc4cf070a))) (q (q (w 0x59206dc313073e 0x104c42f41098606 0x132410083748223 0xff43904119898e) (w 0x4a60ce8152824b 0x2382095c2710f49 0x185c16b86290f3a 0xd3c1a1857882cb)) (q (w 0x1be1b1806e82f7 0x13020bec4a50c59 0x232c17441b38856 0x1f20f7c4c1094e) (w 0xd8c30f8301003e 0x11fc39487870142 0x94e2e881bd03f2 0x18b4129890b0c21)))))) (q (q (q (q (q (w 0x94e1e8823f095e 0x5f6055847f02f9 0x95e04e87670be1 0x129431685090606) (w 0x135c2e8817d0c3e 0x96e06b80b682fb 0x5f4137c4bb0c55 0x12e412d84768573)) (q (w 0x249c25c425b8156 0x201430f42cb85a2 0x101c1e08227017e 0x18a42e882530c46) (w 0xa140a4826285a3 0x74c12d8283119e 0x52620380ab0596 0x89c28d824510f9))) (q (q (w 0x52430f8303017e 0xb4424f83b10972 0x101c16b86130572 0x18a42e882530c46) (w 0x17420a4c17d0c56 0x2f20a4c14904ae 0xe9211cc239002e 0x1ec13c42538fd6)) (q (w 0xb3c0cb813303a6 0x9242a381db09b6 0x50c3e08809117e 0x7240e942578812) (w 0x5ec0a441c9858a 0x5ec253826e82f7 0x129c048417b8c2e 0x522048c42b0982)))) (q (q (q (w 0x246048827b0692 0x1de20a4c2b90c2d 0x17c42e8825b821e 0x2440a4831d06be) (w 0x185c0bd84bb0c56 0xe6408982a08293 0x9be0b2861c82f7 0x139c0e941498292)) (q (w 0x1d9406b84b88507 0x5260a486170ba2 0xc741a8825b0121 0x174430b817d0c2e) (w 0x9bc2f881490c56 0x2460b2861d013a 0x52625582230c7d 0x1d2a0b2c3630751))) (q (q (w 0x22c164417d834e 0x1e9c0ad80c08117 0xc0c28440c183ca 0x69e186839682b7) (w 0xe6212dc367098d 0x57c21e41a7834e 0x177c18185e084df 0xa8618182f8850b)) (q (w 0x2be27080af0795 0x1acc36e83770c09 0xb162a483ca8573 0x100c3dc828b04c5) (w 0x6d4048428b807a 0x1c6c1db829e8597 0xea2168c1430e42 0x102c40b42d5855a))))) (q (q (q (q (w 0x4dc04842db807a 0x11ec273856c85c3 0x97442442ed8402 0x1cac03c425d8012) (w 0x20415242f18672 0xbe62068794854b 0x242180c7670d15 0x34112430d8e26)) (q (w 0xd543e24313801e 0x239436d4333868a 0x11941dd857e8677 0x72c26484a302be) (w 0x12ac36e415f839a 0xd0621a80908397 0x2421a2c6670121 0xd543ea41b7836e))) (q (q (w 0xb821afc8fd0693 0x179426087d50886 0x1762170c3490446 0x88c2f282e10ee2) (w 0x242170c35f0bd2 0x1f5426084430336 0x17a417085df06a2 0x88c2f285eb06be)) (q (w 0x10c4288843285c3 0x1e0c08a434989fe 0xa1c23c85130a46 0x174a08ac2b70822) (w 0x12942f784ab07ce 0x6d43b98666850f 0xc2c1c541b58886 0x96c08a84510eea)))) (q (q (q (w 0x8ea08ac26504da 0x96e15b8349056e 0x45412d82670f65 0x20fc1cb4115856e) (w 0x17540e3811506da 0xadc20080130b22 0x17641fc82e10bb2 0x74c05082fe8027)) (q (w 0x91408ac125093e 0x96e1fe814307c6 0xc2425c8335125d 0x96e14385ed04b6) (w 0x96c2f080f90bb1 0x11e207cc5910baa 0x54c09d818d0346 0x416f82550ea6))) (q (q (w 0x11b428085190162 0x3cc1928337087a 0xff43ac814303a6 0x17542ec82dd048e) (w 0xed41db849d0b22 0x1c8c2f74001893e 0x178414280c90a1a 0x42ef85d9048e)) (q (w 0x4941f1824501f2 0xff414385ed0f82 0x219c1bf40018286 0x41412940b19176) (w 0x6340ce81f3042e 0x1c6c05583e30162 0x198409283b70b6e 0xff437e8143117e))))))) (q (q (q (q (q (q (w 0x10c2064c0010f82 0x18fa07cc54b046a 0x88c064413b8396 0x216419384708397) (w 0x183212ac7ef05ba 0x6740c682550a9a 0xf8c0f980a90162 0xed445f86fd0e36)) (q (w 0x1aec092849d076e 0x40e586710b8e 0x4520e5c3fd0286 0x1b1c00f83030286) (w 0x32606482230396 0xb1208ac43f0121 0x2c412480a90342 0xf8c38d83b7004e))) (q (q (w 0x30c45f88e7024a 0x12e20e5c3fd0286 0x98c15884790652 0x68426682d10036) (w 0xf445d8909017a 0x72c01180a9076a 0x1c6c47381250186 0x21120e5c14307fa)) (q (w 0x1fc3b2425580be 0xff42a8825500ff 0x96e0c680a90046 0x136c21880310bed) (w 0x96c12485470a96 0x8c058818d0152 0xedc12dc3fd0286 0x239c09283e30dfa)))) (q (q (q (w 0x50c1fe88bf0e36 0x32600080c90396 0x1fc3be801b05a1 0x924484803d04b6) (w 0x1bf4058818d01f2 0x8c0548125076e 0xebc06483e3117e 0xff438d800111ce)) (q (w 0x19c1cb40018286 0x19e3f880908047 0x1fe2168441063d 0x3262e780ab0c01) (w 0xe041c2829b0a9a 0x3bc048412589aa 0x7cc2288707024a 0x50c0de81d30eb2))) (q (q (w 0x1c542a880908397 0x1a2a12dc11f0d16 0x96c376823d1176 0x183a11ec14307fa) (w 0x72c2f7823d0e0e 0x50c0e9886b0002 0x20e40de875903e6 0x8f608086f28397)) (q (w 0xe0425289250bd9 0x11440e5823d09aa 0x50c0e9886b0002 0x96e0de875903e6) (w 0x9e423c82b7034d 0x50c22980c30dee 0x21ac11e4265821e 0x8f612d889f0286))))) (q (q (q (q (w 0x9c43844267894a 0x13541b18387072e 0x1b1c3f582650dd6 0x17b433880ab021e) (w 0x4228823d04ce 0x1d5c0a181d30cb6 0x6f43ac81f703e6 0x8f61fe825b113e)) (q (w 0x148c241886704f1 0x9960a180c3072e 0x18340fa83311135 0xc74001809d04cf) (w 0xac622984830726 0x14a415886690039 0x17c1c4815302a2 0xff40828113016a))) (q (q (w 0x165a158c0010286 0xf82162c0370e6e 0x772168c21d0442 0xb04062803d07de) (w 0x1564283826d0832 0xfd41c484670a52 0x784162826500be 0xb440fb81bd072e)) (q (w 0x129415840c58286 0x544294801d0902 0x2d402f838902a6 0x13541b180c50226) (w 0x75c0008451117e 0x1d5c0e9886b0cb6 0x6f43ac81f703e6 0xff40a182d104b6)))) (q (q (q (w 0x1ec42ef401d847a 0xa1c2f6405f925e 0x96c00e805f03bb 0x21ac080401d847a) (w 0x21c40a941e18286 0x50c1fe8105016a 0xcb4023826e816b 0x69c2ba85730662)) (q (w 0x8e05580230732 0x314011838d0971 0x22fc0f086f3016a 0x411e801d0bde) (w 0x1d5c0e9886b0cb6 0x6f43ac81f703e6 0xff40a182d104b6 0x8e3d8860c803b))) (q (q (w 0xd8c1c1812b0995 0x2d622c8000808f 0x242062c1810121 0xe041d3412b82ce) (w 0x60c04841678606 0x14602888da8303 0x2420c1c36305f9 0x29c35b41a78e6a)) (q (w 0x7de3d886b683c3 0x4a20b1c1bd02c5 0x7cc075821709ce 0x8b40fd4129824e) (w 0x237c43b81730f7a 0x17040ce81bb04fe 0x9dc26a821700d6 0x19a42df812900e6)))))) (q (q (q (q (q (w 0x4a61c08163007a 0x1d04131831d05a9 0x47c1c08129045e 0xf43c883ed03ee) (w 0x1adc0f086090d0a 0x4a438786c28253 0x1b62094c685007a 0x7340264163878a)) (q (w 0x57c3af404d8402 0xe4122825f05b2 0x50402684c908a2 0x57e01e866b027a) (w 0x5e601e81790975 0xfb40b183bd02be 0xc02880910d0a 0x7dc08f84b9063a))) (q (q (w 0x78430481290dda 0x14635b86690b7e 0x67c27080eb0795 0x19ac09a85db0346) (w 0xf448485511176 0x3dc10141298286 0xf8412487bf098a 0x14dc2a3849f037a)) (q (w 0x68c0cc415f832e 0x57c0e980a9053e 0x22fc09a84db032e 0x9220b1c1310286) (w 0x1bec0ea83e10156 0x4c426d854702c6 0x4c60a188bf026a 0x176c0e982cf02bd)))) (q (q (q (w 0x1ec02b803104f2 0x4094813102a2 0x4c60a183fd117e 0x24e01e80830125) (w 0x95405480eb0bb5 0x63c39c86d90126 0x4c4342803d1176 0x1441fe81430002)) (q (w 0x14635b86690b7e 0xa92049c037103d 0xf43878765049a 0x14411186ea81d7) (w 0x9343dc868482bf 0xdc0ed87870a8e 0x190c0de82a303f2 0x1ed444984ab0eee))) (q (q (w 0x19a42df815f0db2 0x57e02886eb0d6e 0x12ac3bb814b0c85 0x1adc0af80510dd6) (w 0x127438540518bd2 0x58e02886e882bf 0x2420ccc4390121 0x10a404841bb8876)) (q (w 0x61e0c3809083b7 0x2420f0c4430121 0x61404841f78882 0x5be0b9816e830b) (w 0x11220b4c1690121 0x5cc226420382e6 0x8f62178090845f 0x242126c1730895))))) (q (q (q (q (w 0x6b4048416d82da 0x13e0278090835b 0x24212dc29b0121 0x5ac04842658e2a) (w 0x9b625f809082d7 0x242137c2a70121 0x1c048429b9146 0x16602c8090800f)) (q (w 0x2420bbc1770121 0x6c404841af835e 0x5ce0b981ee8363 0x2420dac1b50121) (w 0x494048407f80fe 0x49616b81628123 0x7be148829505d1 0x602145c22d0515))) (q (q (w 0x6c432442918256 0x183c04e86bc854f 0x50c04242b18f62 0x14f212bc40904ae) (w 0xd1c44842c1911e 0xc32167c60f06ae 0x104c3a0867506d6 0x1af434582cf0de2)) (q (w 0xc12160c31d0582 0xb3e1d683a906f6 0x2fc1d682270c6d 0x1c3c36442d58606) (w 0xf420982d585aa 0x1a2c160875d020a 0xb06378845b0d7a 0xcdc449879103f5)))) (q (q (q (w 0x1a2c1168769007a 0x10242e5809d0d7a 0x40437982c10dbe 0x1da434541fb8de2) (w 0xb0436f833905b3 0xb5216ec1010de6 0xb7435e868b007a 0x102408281fb0c1e)) (q (w 0x1bc43ae82c10dbe 0x5b43d5878c83f7 0xd4c29e81870302 0x113c16581db042e) (w 0x41429e83530c1e 0xc743ae81010de6 0xb6435e416d83f6 0x1b7c0fd831d02da))) (q (q (w 0x43c158416d8582 0x404379816d0eba 0x9e42b6852682db 0x53c01080310356) (w 0xb4402b815100f6 0x147203dc3fd0286 0x2ac17985db01ee 0xc40a687bd0162)) (q (w 0x6fc25088bf05a2 0x2c60a1849f07c2 0x95412480ab115d 0x220c0a9818f01f2) (w 0x50c24f83e10162 0x4141b182c48163 0x65c10b84d509ca 0x1d640e981f301e6)))))))) (q (q (q (q (q (q (q (w 0x2c622881430162 0x9e01388090b6d 0xb2c0b684810161 0x9c00e83fd0002) (w 0x22cc03982c88163 0x220c0c782550932 0x50c240803d1176 0x2c403d40f388a2)) (q (w 0x1204000802701e6 0x414132407b8596 0x123a058c1f30b2e 0x12bc25680070376) (w 0x49c039827701e7 0x12c431981bd0c96 0x3dc0f980f281ef 0x18cc09c889f0bf2))) (q (q (w 0x952079c4b10d02 0x1cdc0c6810510b6 0x220c24080b104ca 0x7cc26a836303e6) (w 0x4143b240b18056 0x16207bc0f304ca 0xac0db84b10d1e 0x17d40de812680b3)) (q (w 0x227c45040f98be6 0x181409c80f88303 0x1cc0db80590302 0x3dc10682770416) (w 0x12c4079803d0162 0x952058c0cd0056 0x165446f88150cb6 0x6dc0c085f90be6)))) (q (q (q (w 0x3ce015848100e6 0x205432d873704a9 0x17e42f9859511be 0x9dc26a83630ab6) (w 0xac258848101e6 0x19dc34784f281e7 0x1c1b181050376 0x1e01584d504ca)) (q (w 0x83413b820b00b1 0x1ec05880f3000e 0xd72003c30d02da 0xd6c02cc00f001a) (w 0x1f4203dc415050e 0x12a408081b500b2 0x17f202cc287094e 0x1e4409440b18376))) (q (q (w 0xfcc2fc40f3807a 0x17ca07bc2230c0a 0x183c00e81298962 0x14d421941818c16) (w 0x12ec19b832503da 0x4c40a5845f0972 0x18340c085cf0002 0x182c2fa859501ee)) (q (w 0x6061e285f881ef 0x129430780f700f9 0x17e20c6c4ab0be6 0xcb43b441ab8ed2) (w 0x6d62fc818d0c1a 0x85c08287650b9d 0x60416541b78bf2 0x132a0c0c60b036e))))) (q (q (q (q (w 0x183c0b2c2c702ca 0xb5c00187a3040e 0x6de305821103e6 0x4142e787650bf1) (w 0x6ac18e8181036e 0x18120c0c609036a 0x8a0c0c18108b6 0xbc414b4023831a)) (q (w 0xf743f081c1014a 0x115422e8325109e 0x8c2fa8595090e 0x18342e781810972) (w 0x694305803f031a 0x103c30541ab8302 0x6ae0d581b58302 0x17cc0d584b10c1d))) (q (q (w 0x6ae0c6860d01de 0x84c0358091016d 0xb5c0018105073e 0x12c4011860b01ee) (w 0x12e418e85cf0356 0x246307818d0c1a 0x8b42428083057d 0x111c1348455104a)) (q (w 0x7b419285310abe 0x213c25d87b10972 0x98c00d87bc8107 0x6a404087fd10ee) (w 0x1d943c8883f099a 0x173c0e385f9007a 0x75c0da80830046 0x24430685f50b2a)))) (q (q (q (w 0x2060d5818d0302 0x6f40fc8009052d 0x182c42785f5007e 0x2042f980230c1a) (w 0x8e0c681810122 0x20601183790bfd 0x8c2ff84b50a81 0x17e2041c1e70be6)) (q (w 0x20c30481a505f2 0xf4a041c60b0976 0xc1c17440919216 0x1df427f822705d6) (w 0x20543e581a9003a 0xbe443c85cf007a 0x182418e82b7081a 0x17cc1e683410972))) (q (q (w 0x20c30580230bfe 0x12d42fe40f78bf2 0x20c07b817703ee 0x3dc01185ff0122) (w 0x8fc03380808107 0x12ec0f384af095a 0x8c2ff84b10be6 0xbfc12282a481ef)) (q (w 0x20fc0508303099a 0x71c05e875f0c02 0x16541868609007e 0xf420980f70c1e) (w 0x17fc2fc860b0b9e 0x60a0bbc0830046 0x13406484cb0606 0x17d42ca875f0142)))))) (q (q (q (q (q (w 0x182c01185ff0b9e 0x104c0bb81790bf2 0x20c30585f90b9e 0x183a026c0f70c1e) (w 0x20e0f982090996 0x183207bc2b70bf1 0x85a026c04d0446 0x36426881ef073a)) (q (w 0x17f4161834f01b6 0x8c2ff84af095a 0xe1401584d481b3 0x6e4138870d04ee) (w 0x13430280d90596 0x8243d485f281b3 0x3bc00340db83e6 0x12c430685f30b9e))) (q (q (w 0x182c06c84c3094a 0x17e4118874881b3 0x2941b3819309be 0x102432d813f000a) (w 0x12423f886b0296 0x12040f385cf0e52 0x16542fa804d0c0a 0x364307860b106e)) (q (w 0x56c30040058976 0x8c2ff8005007e 0x1630580d90c1e 0x129c47880970ac1) (w 0x25e30680230bfe 0x99c05f4005800a 0x55c30081ff0402 0x12dc24085f5007e)))) (q (q (q (w 0x233c38680e9063a 0x24c385849f0972 0x4dc1e482270b9e 0x25c06c860f0812) (w 0x13430280230bfe 0x5a41bc41578c16 0xc6c058417783c6 0x12cc1658081034e)) (q (w 0x5dc0ab80050be6 0x17fc0ab80050be6 0x4cc28740818046 0x1184198887b117e) (w 0x12e40c7819500ae 0x2c629688d109d6 0x12ea046c3030119 0x16542e780b103da))) (q (q (w 0x10240ab80050bea 0x25c264804d0c0a 0x23430580d90c1e 0x84c041807306c6) (w 0x180404081f3040e 0x17cc01185ff007e 0x364307860b000a 0x23c40f084c0800b)) (q (w 0x19ca040c0230696 0x8c200819b01ee 0x181400286090c16 0xe341024083809a) (w 0xcc426c87b30352 0x2360e381f5023a 0x146c122887d0bf1 0x23405f8303044e))))) (q (q (q (q (w 0x17d42ca84b9063a 0x1430485cf0802 0xfc300804d0c0a 0x23601185ff0c16) (w 0x1f2c15b823b09fd 0x1834040811d0bf2 0x51c01f81c7011a 0x182420080830b9e)) (q (w 0x182c0268605000a 0xfc252860e807f 0x75c02580f88103 0x138429784bb03da) (w 0x17d445f80850186 0x8ac2e7840110a2 0x1824040860d0046 0x134302860b000a))) (q (q (w 0x3fc414404b8b2a 0x6f440a84b904ce 0x12c1f481410802 0x1824040860d0b9e) (w 0x134302860b000a 0xfc30781290bea 0x233c441852a8097 0x21ec01888290972)) (q (w 0x12a041c4010272 0x16542e7808304a2 0x18240fa84010bea 0x1814040860d000a) (w 0x1e2025c60b009a 0x173c40a83810192 0x165425885f30cb6 0x20e01f860f0096)))) (q (q (q (w 0x1ac243839f10e1 0x322042c4d508a2 0x21406d821302ce 0x7425c831d0106) (w 0x183402584b10be6 0x100401f860f0102 0x13430280050c12 0x1630580230bfe)) (q (w 0x17b436388210c8d 0xfe25580588047 0x154025c11f0009 0x1bc435e86490006) (w 0x16614f875e809b 0x2743b280d70009 0x17bc040c4b90976 0x17ba041c6f30d16))) (q (q (w 0x1b437982b10602 0x72c09882a6810b 0x1bcc04286750b96 0x45a046c6f100da) (w 0x138c2a5851301d6 0x7640d8409789d2 0x25c3a0831d009a 0x1d7c3b287910152)) (q (w 0x48c046868b007a 0x172c04e88d30d7a 0x1bcc00280850cea 0x5b4376840f00da) (w 0x9ba026c6f10bde 0x20a042c091096a 0x29c35e408380da 0x13403686f30106))))))) (q (q (q (q (q (q (w 0x1b61a98004809b 0x39a041c1e10575 0x274002408d83ce 0x2c60e384d8812f) (w 0x16aa064c3c5091d 0xf94181848f100a 0x123a06cc00f06a2 0x4dc06c81c311ee)) (q (w 0x10dc24081590332 0x3404f40d985c2 0x13041ac835506a2 0xaec3e2400d81b2) (w 0x12a4253800d0fa6 0x18fc48a86be801b 0x3661a78750813f 0xfb406dc00d0d11))) (q (q (w 0x229437540e78826 0x5141cf40eb867e 0x12341f283a70066 0x1203bc0770606) (w 0x17aa07bc09d0f16 0x3e63628687100a 0x124a07fc1e70c89 0x22a41d4408b8116)) (q (w 0xb1c0908047022f 0xd8c39481488253 0x1341ac811f0752 0x13ac413843c823f) (w 0x115408f82bd0566 0x19842458487055a 0x47e02686b30b6e 0x114060813502fd)))) (q (q (q (w 0x132422a81f9037a 0x9fc15d81e1034a 0x12a40a4834d03f2 0x16dc3308101094e) (w 0x47a022c00d0db2 0x130c00281a5013a 0xd3204ec40f038e 0x2740f0823d0952)) (q (w 0x1b642608101008a 0xe040264045801a 0x30614083c8813b 0xeaa08fc14d0179) (w 0xb0c3ff414584ea 0x3e41bd8076828f 0x90c17383cd0bba 0xdf40264077828e))) (q (q (w 0x51e05581c881f3 0x1fa0a6c0cd0675 0xef4075407f8682 0x55e202867281d7) (w 0x5ca0acc1ff1185 0xffc2a841678446 0x5ce209818a82db 0x97203cc81b00f1)) (q (w 0x12c402641779096 0x606256804c82ff 0x1320c1c4af0099 0xac026418b89a6) (w 0x636104804c8057 0x132035c06b0099 0x834026418f8416 0x1a6034804c8327))))) (q (q (q (q (w 0x1320cac3850099 0x130c23e404d89aa 0x6ae261820e8333 0x12065c0cb0009) (w 0x26400241b186c2 0x38607080048133 0x1206ec0dd0009 0xd1c002404f809e)) (q (w 0x6de1ab8004836b 0x120dcc3590009 0x354029400581c6 0x3560e3825280a7) (w 0xcf2071c4510099 0x113c03641bf83de 0x108c0c3406d863a 0x20fc3f184e08387))) (q (q (w 0x30415f87d70aba 0x69446a815710a2 0x102404988930ee2 0x13c00241c9826e) (w 0xc0c04e82fc8397 0x6c60d884c083c3 0x79e255807d0c65 0x10dc0d88767050d)) (q (w 0x1f120d8c1e7001a 0x10c0d8834d0192 0x22a064c223007e 0x32413a8061084e) (w 0x1ea030c4a9001a 0x18425584c1094e 0x25c3b388fa80f7 0x10dc213848f001e)))) (q (q (q (w 0x12a4030800d00f6 0x1ee189802c80c3 0x1bba045c0610201 0x60403d40c981fe) (w 0xb6c2f5407b8306 0x7f207fc6db0d0e 0xc7400683170972 0x6ac29d41b1852a)) (q (w 0x1b1a031c06500c6 0x12e42f68647122a 0x6c2032c31d001a 0xd32032c0650966) (w 0x1c20d5c1830302 0xd02038c193031e 0x1e743a086dd06d6 0x6d4021868901ce))) (q (q (w 0x1bbc33881fd0686 0xa5418e800d0bda 0x52c322418f883e 0x63e454818e8363) (w 0x8ba0f3c3030165 0x3416581ed8842 0x340f641ef852a 0x91418a41ed852a)) (q (w 0x1bbc344838f03fa 0x1c403284b90bda 0xe840f681db042e 0x126415683a3058e) (w 0xa5418e800d03de 0xc5c1894065831e 0xa540328425005a 0x12e448f402d831e)))))) (q (q (q (q (q (w 0x196016831d001a 0x1a220c7c2cd0059 0x17b42e3867101e6 0xd040c7831d0972) (w 0x196016800d00ca 0x3ac36e870d0535 0x10c1a184810972 0x3418e802d00ca)) (q (w 0x1960a58646805b 0x123a075c09d0541 0x1252079c1830302 0xb9c120418f805a) (w 0x70e0e180c483b7 0xdc05288ed09c5 0x139a0f6c411115e 0x2ac0a88173120e))) (q (q (w 0x54601e80a50152 0x54c08f810f012d 0xf40a8813907d2 0x1a020b9c6710d12) (w 0x218434041ef8eca 0xea4157800483ef 0x18fa002c04b0132 0x5fc31f41fb81de)) (q (w 0x27e0ad809e83ff 0x4620bbc88102ed 0x46621888b70af6 0x30c0e681770995) (w 0x71c05480090232 0x20fc05b4009909e 0x13d4141407980f2 0x71c03c4037806e)))) (q (q (q (w 0x2a405580088153 0x19842db8009814e 0x7ac04b40a98db2 0x2a435980c38976) (w 0xd34259863e8233 0xc741a1834f0a42 0x31414c844482ef 0x7360d381690966)) (q (w 0x160c0e687070c7d 0x1ec435941cd8136 0x227c102c0970403 0x5fc08e80b08413) (w 0x4640bf40b183ea 0x18fc05880ef0c7e 0x19842db81a501de 0x66401940b18db2))) (q (q (w 0x78c259812b025a 0x7e411a88c68067 0x7d40b880330c7e 0x19842db811d016a) (w 0xce36d80b10db2 0xcc095c20903fd 0x96c06e82168067 0x4ac081863f0196)) (q (w 0x1b6433085b70066 0x1a41a640338162 0x13400e81b5036e 0x5fc0ca863f0006) (w 0x96c04b86b30012 0x2c4019804b042e 0x1b6c36c86610b6e 0xea41a781aa8013))))) (q (q (q (q (w 0x1342288489055a 0x3f41d34033832a 0x5a430a81e30212 0x5dc31f809b0b06) (w 0x1acc01980b50e0e 0x6740d6825b014e 0x2436d86d9042e 0x32e25b81cc8067)) (q (w 0x85406580a70d65 0x1b640fb80090066 0xd32004c0b10012 0xea416184b50966) (w 0x2ac03c40338096 0xd8c02388b10d7e 0x7ac102804b0066 0x2425c84bb063a))) (q (q (w 0x1144000802a8067 0xce019817e808f 0x1e60d181f508f1 0x11e428780a5115d) (w 0x1e603c8763105a 0x67c0a088bf0fc1 0x13203cc3dd00f2 0xcc0fd40b1813a)) (q (w 0x85c08281ee8067 0x2600480330596 0x54c019c15904a9 0x20434040cb89ce) (w 0x13343f540818402 0x2840f086b300aa 0x205432d81d1024e 0x1cc04086610b6e)))) (q (q (q (w 0x6f43c386bf00e2 0x240f9818d0c7e 0x376163811680ab 0x84c09482070f09) (w 0x1b6c02a80090102 0x3f4454807481fb 0x132c1b180810426 0x1d602a800903e6)) (q (w 0xb1c103809f0c7d 0x2041098075022e 0x240f984cb06c6 0x4b4062407580aa) (w 0xf413082450072 0x45c15680870d02 0x25c383863f040e 0x464054880d0d66))) (q (q (w 0x11441b180750db2 0x20402a84c90996 0x240f982110426 0x262f286db019a) (w 0x1562f2810f03dd 0x1d600481010db9 0x1792040c0090275 0x22c33085b70262)) (q (w 0x1b6c00486dd007e 0x15400484810572 0x16602c84bc813f 0x18fa040c65b0101) (w 0x1d447181f1051a 0xe2402c852d03b2 0x48c17d82350102 0x25c3f485e50d66))))))))) (q (q (q (q (q (q (q (q (w 0x1b6400486610b6e 0x1b6c04f80550f6a 0x764416805880ab 0x1acc0e381070fde) (w 0x19842db83510372 0x1d40d285e50f6a 0x1b7402a800d0db2 0x1202cc6db0012)) (q (w 0x80c0f287810532 0x12ac26084a70292 0x3436d8059008a 0x1600486dd00aa) (w 0x12a425380830699 0x1400486dd00aa 0x260388216800b 0x4dc343814d0ef5))) (q (q (w 0x15617085ec808b 0x15c09383e905e1 0x1e5c4498093029e 0x102409b84870972) (w 0x166455868880af 0x189a029c2c300a5 0xbd417b831105a6 0x1b143b5868680eb)) (q (w 0xb6a041c0050103 0xa204fc0ed055a 0x11d40c340298742 0xa40e5809901a6) (w 0x64c038825b009e 0xa6240817f0096 0x54c07281410515 0x96c0d681810082)))) (q (q (q (w 0xa410b804d033a 0x12c343803d013e 0x10c041809d05d6 0x1420284810bd6) (w 0x1060c087c48053 0xb2c10b80dd00e1 0x20c04e80290dd2 0x25c02580430dde)) (q (w 0x11602280048053 0xa604b80290086 0x7a4041c71f0d71 0x27e1cf82168133) (w 0x1912054c37101fd 0xa4377817f0132 0x78404a83a68053 0xd0c0204095813a))) (q (q (w 0x2661818095069e 0x26436288050d0d 0x2ac0f086c4818b 0x31401440cd8142) (w 0x65407140298bd6 0x3160ce825b090e 0x25c0bf804b0f09 0x2742f040d38052)) (q (w 0x4034831e81c7 0xe9c228834f0686 0x1c1c2e94069809a 0x7f2069c0d302fe) (w 0x15207ec1830302 0x12c10b40d381a6 0x63404b87848207 0x18ea084c0710242))))) (q (q (q (q (w 0x4661b1809d0a06 0x21c1a181c30fa1 0x48407683a70512 0x18ec4028632810f) (w 0x29c02180870606 0x7cc08487070232 0x64c12d8071031a 0x40a043c02901a6)) (q (w 0x3160028409018a 0x51c082814104a5 0x27412d863b042e 0x3b60bf8363032a) (w 0x1f040ce806b013d 0x3b40268451090e 0x102447488510e0e 0xa40698087018a))) (q (q (w 0x20e40934087800a 0x205432d825510f6 0x102445c8119037a 0x19a4093409f83e6) (w 0x205432d825510f6 0x22e406e8643037a 0x6340f98409013e 0x14038812100e6)) (q (w 0x115c4288252813f 0x31620480430672 0xf2c091865909c1 0x41c1f280ab014a) (w 0x1fac06287ef016e 0x414081809d10b6 0xe7c0c4839d0736 0x3160ca825b042e)))) (q (q (q (w 0x3b6228800100d5 0x1b0c017813d0f75 0x1440348303049e 0x1a60bf8643037a) (w 0xe7c10b82cb0002 0x314026845101da 0xa40438005013e 0x15c12c408781a6)) (q (w 0x3bc0bf862f0b3a 0x4f437d4057834a 0x1c34385824f0072 0x2740c581f30812) (w 0xc0c0368088813f 0x1e5c3c386c300a2 0x27c06e81370812 0x15c0f980710242))) (q (q (w 0x2ac0af82f28113 0x31620486c3013f 0x4f408887bb0cf9 0x1c343cb824f0072) (w 0x31409b8409008e 0x1402b8363013a 0xe7c38680688073 0x22401c804d01da)) (q (w 0xaa02bc00500ae 0xe402680570e1a 0x34c01480050112 0x1fac28b4039810e) (w 0x5fc38c81050c8e 0x640f98103042e 0x96c36380ab0df2 0x19c41b18195013a)))))) (q (q (q (q (q (w 0x2840f086ba8033 0x49c0e88139117a 0x1cc0de87870d8e 0x7cc0c680710c8e) (w 0x1aea02bc4090ce2 0x1b1c18186890516 0x1d4122802e80d3 0x2ac3dd813d027e)) (q (w 0x19c42e386eb00d2 0x11c002803901a6 0x39432d887b061e 0x7f40ce825b037a) (w 0x5fc0c182170c8e 0x40c0806b073e 0x6402b804d08a2 0xa401c80050812))) (q (q (w 0x102404f401981a6 0x141b1809d0d8e 0x6406980290072 0x1bac0d28058805f) (w 0xbc02b804d008e 0xa406980390032 0xd3c04a4019800a 0x40400c40298606)) (q (w 0xec429c82388033 0x12e41e483c30662 0x54405d402f83ea 0xfc201cc409007a) (w 0x1c340024047826e 0x12e41c8802e80af 0x12e4196825880b3 0x1c608086ee80d3)))) (q (q (q (w 0x1ce0bf808d0c89 0x1cc03ac0970d71 0x3243c580710032 0x1c425b801902fe) (w 0x21e403868880e7 0x15c0458005026e 0xe40f987a08113 0x6740d1817303a2)) (q (w 0x102409b81bd1156 0x22435d86890ce2 0x22c0bf86470bda 0x22600280570032) (w 0x1cc04481010dd5 0x1e408580388113 0x174c2ce86330126 0x3a407781f50662))) (q (q (w 0x102409b84b911d2 0x1cc044800502fe 0x25c02140898032 0x2563d88042811b) (w 0x1c604b801900e2 0x6404481011025 0x14044807300d2 0x1d5c1d940698032)) (q (w 0x17b2039c7970786 0xa7c28b40898202 0xf4099879110ca 0x224c32d822d100e) (w 0x23420486710d12 0x27e377817f0c8e 0x102411a8173016d 0x22448c809e8177))))) (q (q (q (q (w 0x22600c80050202 0x20a4089887908f1 0x10040fa802f00b2 0xe242378268805f) (w 0xe4443c805988f2 0x23c0ef409f8226 0x143c0c88197038a 0x1640d08857090e)) (q (w 0x1ec40178139013e 0x5c412881f510a2 0x222017c4010972 0x174a02fc01900be) (w 0xcd4290808f82fe 0x17e044801900be 0x61c02780e10011 0x60c30d40098596))) (q (q (w 0xab407f40098012 0x1a400486e8809f 0x17c3fd80188013 0x60c02040098012) (w 0x22449180088083 0x2600c805f00e2 0x1c038c09700a1 0x64004808900d2)) (q (w 0x1c3c119406980be 0x18e400e802f007a 0xbec40d87b102fe 0x1a420488e9012e) (w 0x6400480050112 0x6404480a300be 0x6619581748013 0xbe40184a701bd)))) (q (q (q (w 0x17e0a584ab0c89 0x1a6377808b0012 0x1a411b80750f62 0x31c3fa40698dd2) (w 0x111c287850b0113 0x1a40238004813f 0x1840438004808f 0x1409b80470012)) (q (w 0xd43d88047811a 0x1e5c3ab8078810f 0x4741e3840901d2 0x4dc25c83210662) (w 0x1a40028047010e 0xe434440478012 0x18404980050ce2 0x43c09b80570812))) (q (q (w 0x24034800503ba 0x11e02386a3008e 0x17a433480390d09 0x24c038810f000a) (w 0x1409b87b50bd2 0x1ba201cc069008e 0x11e01c86ef001a 0x2e202bc03900a9)) (q (w 0xf409b867102a2 0x1420488ab0346 0xe400680570d12 0x20143614057808e) (w 0x59c18182870d0a 0x15c02886eb06a2 0xd2023c039008e 0x4dc20485d90ef6))))))) (q (q (q (q (q (q (w 0x11c11b80050bd6 0x1a6022807480af 0xb0c08d82710935 0xc0c0df833d053a) (w 0x1ae4023806d00e3 0xdba01cc039008a 0x24c24e83b1033e 0xf405589290cbe)) (q (w 0x240f58137019e 0x1a401c86c5000a 0x53402b866d0b86 0x27a01cc687008e) (w 0x169434987f501e2 0x224c1e380e900e6 0x4dc20483c510a2 0x3bc3868325066e))) (q (q (w 0x2402380050972 0x8dc04680570072 0x25c0b14039808e 0xe602382370072) (w 0x69434383eb0bd5 0x13aa022c039000a 0x20a4239882f00b6 0x23a4413817d0032)) (q (w 0xe424087b50012 0x1141158045000a 0x6600281370072 0x3043a1801709dd) (w 0x7240ab81550792 0x11424087b50456 0x69400281370012 0x9447a40178072)))) (q (q (q (w 0x69402280190042 0x940e440198072 0x66c0a788e90043 0x6409b81a500aa) (w 0x11424087b5000a 0x8a012c0390012 0x8e32381f902b6 0x2544748591002d)) (q (w 0x1402287b5004a 0x53a00bc0390902 0x69409b819b0042 0x12043da800911d2) (w 0x860028039008a 0x842ef877b002d 0x11424087b5012a 0x1409b80250072))) (q (q (w 0xb5c00c819a802f 0x1401c8045002e 0x85c08280b6802f 0x81a00cc0170596) (w 0x640f9821302ca 0xd443ec40198012 0x9606d86848043 0x2941e581390d2d)) (q (w 0x1fbc3af810702a2 0x1a240e384091036 0x1400484ab0ce2 0x8c1f383b88073) (w 0x15400480170072 0x69c2d14039812e 0x1b1c038809b005a 0xb2c255803d0e1e))))) (q (q (q (q (w 0x9425586eb002e 0x940118008804b 0x6ca012c0550072 0xe401283510952) (w 0x2b40574025802e 0x7540e082ec8073 0xa4c0c2404583a6 0x11e00b82e9037e)) (q (w 0x24b201cc0390089 0xa1401c81390462 0x4bc09e838b008e 0x17640e388fb02d2) (w 0x23a406a85910ba6 0x7a418e80d710a2 0xb5c00b84bb0972 0x9400280090812))) (q (q (w 0x5a40234039812e 0x32a022c01707ca 0x21ec01e875f014a 0x102400480170066) (w 0xa8c3194047800a 0x21ec02288f9008e 0x1fbc40d81070066 0x142048009002e)) (q (w 0x86402385708067 0x23e4023863280af 0x41c02b800f0966 0x148404d87ef1036) (w 0xcc18e8343069e 0x1a12019c0250072 0x11a02bc669008e 0x18ca02dc67d0cb2)))) (q (q (q (w 0x2454055875f0032 0x206c083805700b6 0xc0c00480390fde 0x6601982e30066) (w 0x23fa019c1e90519 0xcc2e981a70376 0x5c165816b0012 0x9401c85e911f6)) (q (w 0x1bba00cc0970032 0x8600c80170042 0xf4181870f0d89 0x12cc00740258d0e) (w 0x1142c78343069e 0x1912012c5eb004a 0x8404b80250e0e 0x81c13240198032))) (q (q (w 0x20940d4847a8043 0x2428784db1102 0x206c002840910a2 0x12a415484c0804b) (w 0x129c24740398d12 0x1a2401c84a906aa 0xe600280170f3a 0x640214045814e)) (q (w 0x12ac47c4045808a 0x58422340578ce2 0x5c00480050a3e 0xc9418c801704fa) (w 0x12e44748851063a 0x11402580190976 0xe40028409109e 0x1324228818e80b7)))))) (q (q (q (q (q (w 0x144165810303e6 0x12c00b80190006 0xe02d8009008a 0xb1c2658363022d) (w 0xb2c10b802103e6 0x24022804b002e 0x16c01c801900a2 0xe00c80430006)) (q (w 0x1bbc25383330fb1 0xe60538003002e 0x20417588150515 0x1400185eb0d0e) (w 0x6f400486570296 0x2a2022c01902c6 0x16e00180170596 0xe4025804f059d))) (q (q (w 0x16c30d802d0032 0xc3228045002e 0xc01c80170fce 0xe00180190d72) (w 0xad40bd40198f62 0x2204468813f014a 0x5c435847f0092 0x1f3c0de86570296)) (q (w 0xe6004800303f2 0x191401c831d0fb1 0x1bbc2e1866d0fce 0xe62f580170032) (w 0x1bbc01c802f0dd1 0x1db4343402f8032 0xbe001802f000a 0x1201cc0190bd9)))) (q (q (q (w 0x17b400180090026 0x139a009c02f0032 0x224022c00304a2 0x71c0f6805d0a16) (w 0x209c0098893023a 0xbc00284010012 0x29402240498006 0x4c449886b08fe)) (q (w 0x140018401106e 0x92022c009005e 0xcbc3f6810f0dee 0x224c41380450092) (w 0x1400184010026 0x4c40d884b005e 0x8d402386888027 0xc009802f023a))) (q (q (w 0x9601c80190012 0x4c00b803f0249 0x9c0304025804a 0x4c01285c70b7e) (w 0xd12012c0090032 0x19c43348457063a 0x640098017004a 0x5e04b80430027)) (q (w 0x6600b80a30005 0x1aec2f6810f0175 0x1400b80130032 0x94402c40258006) (w 0x47434281c70dee 0x216c3f584090026 0x1400b810f0646 0x22c3b380030012))))) (q (q (q (q (w 0x95a009c003002e 0xc0048005002a 0x22ec08f8110802b 0x4c0a18015004f) (w 0x9400b810f10b6 0x9425b81dd0006 0x14203887c8007 0x192c001821b043a)) (q (w 0xe00185d50006 0x12ac322807d0011 0xc00c86ef0006 0x6402f86ee800b) (w 0xe0048003000a 0x1600183031201 0xc0a2802b00f5 0x190c00580908013))) (q (q (w 0xc18680110066 0x4e1e680028023 0x2e2008c2370021 0x201436181e10142) (w 0x440048685007a 0x21f431940118146 0x1605f8005044e 0x141a181db00cd)) (q (w 0x79c27f80d9044a 0x1600182eb0606 0x97c09e801b0221 0xf4091812f021a) (w 0x19f42c684ff02d2 0x5608387ef0c76 0x92c0188921006d 0x5e055875f0172)))) (q (q (q (w 0x41c3f780050029 0x57406788c6800b 0x5c00281e903f2 0x1fbc08383cb0a92) (w 0x8dc04d81c71036 0x560518011081e 0x3bc0ec836b0c65 0x60c0c0800e802f)) (q (w 0x1c1c001841d04da 0x540bf840f002e 0x3da007c0970022 0x1de4374830d03d6) (w 0xc08783350d0e 0x5604280028023 0x163c00a80330c89 0x1dc24880fa802b))) (q (q (w 0xf341e8834305ca 0x5e00186e90a82 0x9cc13d824d0799 0xc4a00cc0030902) (w 0xc0c0f380d90966 0x6604d80190006 0x1b1400c828d0c89 0x540f58017100a)) (q (w 0x244400886870b1e 0xc13680408023 0x4bc035816e802b 0x4f40c0801781a2) (w 0x6f400a858f03a6 0x3340bf80990c8a 0x4400486e91246 0x12007c00f1222)))))))) (q (q (q (q (q (q (w 0x1d9c01181d70e1e 0x103c04d81c7012e 0x1a2401e830d0dd6 0x9b407e40058006) (w 0x191a002c003000a 0x460a2807d0f86 0x1f2c228830b02a5 0x6943448487007a)) (q (w 0x5400886ea802b 0x4600186890826 0x89c172863701f5 0xf41e683d1005a) (w 0x4d41b540198006 0x25c00c86eb051e 0x46008868901ce 0x5a00ac40f0029))) (q (q (w 0x1b1c05581d3027a 0x168c0c081fd0052 0x191c0de81830136 0x24375801502fe) (w 0x3c37780050022 0xc04288fa800b 0x30c04b87070ba6 0x1600285ed000a)) (q (w 0xa004c3410005 0xf44001400f879e 0x5638280028023 0xa00bc1150005) (w 0x242c00140198cc6 0x8e11180028037 0xa012c07f0005 0x12dc002400381b2)))) (q (q (q (w 0x18bc00d80108053 0xa410f8221110e 0xa6209887c8037 0x15a002c0230009) (w 0x192a002c0050036 0x6e10d821d0052 0x62014c755030d 0x89c0084005800a)) (q (w 0xb4427a87588023 0x40a184c508c6 0xdcc05e800507fa 0xae2ad810f066a) (w 0xb61cf82150521 0x1752017c3f90009 0x13dc264401b8036 0x99401081f3058e))) (q (q (w 0xec0a940218596 0x140a1847b0346 0x1274037804c8063 0x8a40e782ab03e6) (w 0x141fd82471022 0xcc0c085aa8067 0xde0d782c301e6 0xdc34280330d85)) (q (w 0x3e404e8195004a 0x50c0008451009a 0x343614025800a 0xa4007400d8d8e) (w 0x25c3d8867a8053 0xdc0158686806f 0x1d54007402b8bb2 0x241658028806f))))) (q (q (q (q (w 0xe604b80510053 0xe437489110051 0xcb40bc80348053 0x50c01583ff0972) (w 0xac01780050052 0xb4010402b8146 0x4c42ec40218012 0x3d2016c0050b4a)) (q (w 0xc42ed84cb05de 0x10f401681790b22 0x12e40218325109e 0x117c0a1801b07fa) (w 0xa404b80050002 0x2c009402d8056 0x84009c1630017 0x125c0298186805f))) (q (q (w 0x190c03180090596 0x114400e802b005e 0xb411b80050002 0x1ba401081b0805b) (w 0x25c00c402f800a 0x7c04d81e68063 0x20c0158035800a 0xc40f588890d8a)) (q (w 0xb42f5802f0d0e 0x1405a80050056 0x1b1401a8018805b 0x50c01585eb0dfe) (w 0xae002802d0d0e 0xb6344803f0d09 0x142f6810f004d 0xa40168023004f)))) (q (q (q (w 0x1a12014c0050286 0x192016c689002a 0xa400b86eb0042 0x23200bc0050056) (w 0x171c2f680270262 0x860028143002a 0xb44010800b00a1 0x50c01683fb003a)) (q (w 0xc3e1400b800a 0x19400240038606 0x19c409880430006 0xac02a80150b8e) (w 0x8c3754003800a 0x154444800d0006 0xac01680170016 0x543744003800a))) (q (q (w 0x2d401580030dde 0x8c3774003800a 0xe001802b0017 0x1400f80eb006d) (w 0x3600482cb030e 0x1a00ac17f0c65 0x140a183fd02f2 0x7400a8013011e)) (q (w 0x19f2003c0050006 0x1d643dd81f30162 0x17640bf8633037a 0x1400084510286) (w 0x6343d0811e802f 0x4c40064021833a 0x167431d80eb0086 0x7c48488bb0042)))))) (q (q (q (w 0x4c04780050286 0x5b4071400d8006 0x74c0f98025009a 0xcc00681bd0eb2) (w 0x114400d8007002e 0x1400180010286 0x360758018800f 0x22ec241801104c5)) (q (w 0x23c0028143007a 0xfdc000801d002a 0x60028003000e 0x74011817f0c8d) (w 0x600280010006 0x26c05982e5001d 0x1e002801f0012 0x1c0bf826b0c89))) (q (q (w 0x222433680030d8a 0x1400085eb0d0e 0x1a1a003c0010dd2 0x21342f540098002) (w 0x2415b80970002 0x146c3624007800e 0x7c2f588890612 0x1400480070002)) (q (w 0x1c000800a800f 0x222400686c4800f 0xc00f85eb0d0e 0x280070002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h20 h27 h28 h44 h54 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h125 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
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
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u76 := (R u96 (R u92 (R u90 Z1432 90) 92) 96)
  have u124 := (R u96 (R u92 (R u90 Z1433 90) 92) 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s2441887 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u27 Z1572 27),Z2658,Z3972⟩,⟨(R u7 Z343 7),(R u37 Z1906 37),Z2859,(R Z4108 u100 100)⟩,⟨(R u71 Z751 71),(R (R Z2222 u105 105) u123 123),Z3424,(R u71 Z751 71)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2414,Z3821,(R (R Z1123 u82 82) u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1678 1) 37),(R u125 (R u101 Z2734 101) 125),Z4010⟩,⟨Z493,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),Z4124⟩,⟨(R u96 Z804 96),Z2332,Z3524,(R u96 Z804 96)⟩,⟨(R u20 Z1189 20),Z2472,Z3913,(R u20 Z1189 20)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u76 76) u84 84) u100 100),(R (R Z1760 u66 66) u100 100),Z2798,Z4060⟩,⟨Z605,Z2034,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4142⟩,⟨(R u27 (R u20 Z922 20) 27),Z2354,Z3635,(R u27 (R u20 Z922 20) 27)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R (R Z2562 u54 54) u58 58) u178 178),Z3932,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1843 u44 44) u164 164),Z2821,Z4091⟩,⟨(R u74 Z689 74),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3322,Z4158⟩,⟨(R Z1044 u5 5),Z2375,Z3696,(R Z1044 u5 5)⟩,⟨(R u125 Z1493 125),(R (R Z2618 u59 59) u179 179),(R Z3952 u76 76),(R u125 Z1493 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1583 96),(R u20 Z2662 20),Z3976⟩,⟨(R u71 Z369 71),(R u101 Z1933 101),(R (R Z2884 u64 64) u184 184),(R Z4112 u100 100)⟩,⟨Z762,(R (R (R Z2275 u76 76) u100 100) u124 124),Z3445,Z762⟩,⟨Z1129,Z2434,Z3825,Z1129⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1723,Z2783,(R Z4014 u124 124)⟩,⟨(R u27 Z499 27),(R u101 (R u71 Z1999 71) 101),(R u125 (R u121 Z3137 121) 125),Z4128⟩,⟨(R u1 Z821 1),Z2339,Z3550,(R u1 Z821 1)⟩,⟨(R u20 Z1201 20),(R Z2485 u128 128),Z3919,(R u20 Z1201 20)⟩⟩,⟨⟨Z266,Z1787,Z2802,Z4064⟩,⟨(R Z625 u5 5),(R Z2059 u100 100),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4146⟩,⟨(R u20 Z973 20),Z2361,Z3645,(R u20 Z973 20)⟩,⟨(R u27 Z1353 27),(R (R (R Z2567 u54 54) u58 58) u178 178),Z3936,(R u27 Z1353 27)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 Z1880 37),Z2831,Z4095⟩,⟨(R u7 Z710 7),(R (R Z2164 u105 105) u122 122),Z3327,(R Z4162 u124 124)⟩,⟨Z1054,Z2388,Z3743,Z1054⟩,⟨Z1510,(R (R Z2643 u113 113) u116 116),(R Z3956 u76 76),Z1510⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u96 (R u92 Z1637 92) 96),(R u20 Z2666 20),Z4001⟩,⟨(R u1 Z402 1),(R u101 Z1937 101),Z2901,Z4116⟩,⟨Z773,(R u37 Z2287 37),Z3470,Z773⟩,⟨(R u7 Z1145 7),Z2450,(R Z3895 u76 76),(R u7 Z1145 7)⟩⟩,⟨⟨(R u20 Z155 20),Z1728,Z2790,Z4052⟩,⟨Z515,Z2023,(R u125 (R u121 Z3144 121) 125),Z4133⟩,⟨(R u20 Z865 20),Z2343,Z3602,(R u20 Z865 20)⟩,⟨(R u96 Z1217 96),(R u57 Z2493 57),Z3924,(R u96 Z1217 96)⟩⟩,⟨⟨Z293,(R Z1814 u100 100),Z2806,Z4083⟩,⟨(R Z647 u69 69),(R u57 Z2076 57),(R u125 Z3253 125),(R Z4150 u124 124)⟩,⟨(R (R (R u20 Z994 20) u28 28) u148 148),Z2367,Z3665,(R (R (R u20 Z994 20) u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),(R Z3941 u76 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1889 101),Z2837,Z4099⟩,⟨(R u7 Z720 7),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3373,(R Z4166 u124 124)⟩,⟨(R Z1075 u69 69),Z2398,Z3750,(R Z1075 u69 69)⟩,⟨(R (R Z1526 u26 26) u32 32),Z2649,Z3961,(R (R Z1526 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1659,(R u37 Z2716 37),Z4006⟩,⟨(R u90 (R u74 Z472 74) 90),(R u101 Z1941 101),(R (R Z2910 u116 116) u128 128),Z4120⟩,⟨(R u96 Z787 96),(R u101 Z2317 101),Z3488,(R u96 Z787 96)⟩,⟨(R Z1151 u151 151),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901,(R Z1151 u151 151)⟩⟩,⟨⟨Z159,Z1734,Z2794,Z4056⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z2029,(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R Z4137 u124 124)⟩,⟨(R u20 Z880 20),Z2348,Z3610,(R u20 Z880 20)⟩,⟨(R u96 Z1228 96),(R u57 Z2506 57),Z3928,(R u96 Z1228 96)⟩⟩,⟨⟨(R u7 Z306 7),Z1831,Z2811,Z4087⟩,⟨(R (R Z673 u10 10) u142 142),Z2122,Z3318,Z4154⟩,⟨Z1025,Z2371,Z3689,Z1025⟩,⟨(R (R Z1469 u61 61) u157 157),Z2606,(R (R Z3948 u76 76) u100 100),(R (R Z1469 u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z339 7),(R u101 Z1896 101),Z2850,(R Z4103 u100 100)⟩,⟨(R u71 Z736 71),(R (R Z2217 u105 105) u123 123),Z3385,(R u71 Z736 71)⟩,⟨Z1087,Z2408,Z3756,Z1087⟩,⟨(R u27 Z1566 27),Z2653,(R Z3968 u100 100),(R u27 Z1566 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1577 u32 32),Z2659,Z3973⟩,⟨(R u7 Z344 7),(R u37 Z1907 37),Z2869,(R Z4109 u100 100)⟩,⟨Z754,Z2250,Z3430,Z754⟩,⟨(R (R Z1124 u82 82) u94 94),Z2415,Z3822,(R (R Z1124 u82 82) u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z4011⟩,⟨Z494,(R u37 (R u7 Z1974 7) 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4125⟩,⟨Z811,Z2333,Z3525,Z811⟩,⟨(R u20 Z1194 20),Z2476,Z3914,(R u20 Z1194 20)⟩⟩,⟨⟨Z247,(R (R Z1761 u66 66) u100 100),Z2799,Z4061⟩,⟨Z609,Z2051,Z3211,Z4143⟩,⟨(R u27 (R u20 Z926 20) 27),Z2356,Z3639,(R u27 (R u20 Z926 20) 27)⟩,⟨(R u57 Z1253 57),(R (R (R Z2563 u54 54) u58 58) u178 178),(R Z3933 u124 124),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1844 u44 44) u164 164),Z2824,Z4092⟩,⟨(R Z702 u94 94),(R u74 Z2156 74),Z3323,(R Z4159 u124 124)⟩,⟨(R Z1046 u5 5),Z2382,Z3701,(R Z1046 u5 5)⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z2619 u59 59) u179 179),(R Z3953 u76 76),(R (R Z1494 u89 89) u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1588 96),(R u20 Z2663 20),(R Z3977 u124 124)⟩,⟨(R u71 Z370 71),(R u101 Z1934 101),(R (R (R Z2885 u54 54) u64 64) u184 184),(R Z4113 u100 100)⟩,⟨Z765,Z2276,Z3446,Z765⟩,⟨(R u7 Z1135 7),Z2435,Z3854,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1724,Z2784,Z4015⟩,⟨(R u27 Z503 27),(R u101 (R u71 Z2000 71) 101),(R u125 (R u121 Z3138 121) 125),Z4129⟩,⟨(R Z833 u145 145),Z2340,Z3598,(R Z833 u145 145)⟩,⟨(R Z1206 u32 32),(R Z2486 u128 128),Z3920,(R Z1206 u32 32)⟩⟩,⟨⟨(R Z269 u5 5),Z1788,Z2803,(R Z4079 u100 100)⟩,⟨Z628,(R u57 Z2067 57),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4147⟩,⟨(R u20 Z976 20),Z2362,Z3651,(R u20 Z976 20)⟩,⟨(R u27 Z1355 27),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3937,(R u27 Z1355 27)⟩⟩,⟨⟨(R u71 Z328 71),(R u37 Z1883 37),Z2832,Z4096⟩,⟨(R u7 Z713 7),Z2170,Z3328,Z4163⟩,⟨Z1056,Z2389,Z3745,Z1056⟩,⟨Z1520,(R (R (R Z2644 u113 113) u116 116) u123 123),(R (R Z3957 u76 76) u124 124),Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 (R u92 Z1638 92) 96),(R u20 Z2667 20),Z4003⟩,⟨(R (R Z410 u10 10) u137 137),(R u101 Z1938 101),(R (R Z2906 u116 116) u128 128),Z4117⟩,⟨Z776,(R (R Z2299 u61 61) u173 173),Z3472,Z776⟩,⟨(R u7 Z1146 7),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3896 u76 76),(R u7 Z1146 7)⟩⟩,⟨⟨Z156,Z1729,Z2791,(R Z4053 u100 100)⟩,⟨(R (R Z540 u76 76) u91 91),Z2025,(R u125 (R u121 Z3149 121) 125),Z4134⟩,⟨(R u20 Z868 20),Z2344,Z3603,(R u20 Z868 20)⟩,⟨(R u96 Z1222 96),(R u57 Z2497 57),Z3925,(R u96 Z1222 96)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1819,Z2807,Z4084⟩,⟨(R Z651 u69 69),(R u57 Z2080 57),Z3257,Z4151⟩,⟨(R (R (R u20 Z995 20) u28 28) u148 148),Z2368,Z3666,(R (R (R u20 Z995 20) u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R Z2592 u82 82) u113 113) u122 122),(R Z3944 u76 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z334,(R u101 Z1891 101),Z2839,Z4100⟩,⟨(R u7 Z722 7),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3380,Z4167⟩,⟨Z1076,Z2401,Z3752,Z1076⟩,⟨Z1553,Z2650,Z3964,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1666 1) 37),(R u37 Z2719 37),Z4007⟩,⟨(R u90 (R u74 Z476 74) 90),Z1958,(R (R Z2911 u116 116) u128 128),Z4121⟩,⟨(R u96 Z794 96),(R u125 (R u101 Z2322 101) 125),Z3495,(R u96 Z794 96)⟩,⟨(R u71 Z1167 71),Z2465,Z3902,(R u71 Z1167 71)⟩⟩,⟨⟨(R u20 Z160 20),Z1735,Z2795,Z4057⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2030,(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),Z4138⟩,⟨(R Z889 u26 26),Z2349,Z3613,(R Z889 u26 26)⟩,⟨(R Z1231 u84 84),Z2511,Z3929,(R Z1231 u84 84)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1839 u44 44) u164 164),Z2813,Z4088⟩,⟨(R (R Z677 u10 10) u142 142),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319,(R Z4155 u124 124)⟩,⟨Z1028,Z2372,Z3690,Z1028⟩,⟨(R (R Z1470 u61 61) u157 157),Z2613,(R Z3949 u76 76),(R (R Z1470 u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1901 101),Z2855,(R Z4105 u100 100)⟩,⟨(R u71 Z740 71),(R Z2218 u105 105),Z3386,(R u71 Z740 71)⟩,⟨(R (R Z1099 u54 54) u150 150),Z2409,Z3757,(R (R Z1099 u54 54) u150 150)⟩,⟨Z1568,Z2655,Z3969,Z1568⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1581 96),(R u20 Z2660 20),Z3974⟩,⟨(R u71 Z362 71),(R u37 Z1910 37),(R (R (R Z2880 u54 54) u64 64) u184 184),(R Z4110 u100 100)⟩,⟨Z758,(R (R (R Z2273 u76 76) u100 100) u124 124),Z3441,Z758⟩,⟨(R (R Z1127 u82 82) u94 94),Z2418,Z3823,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1698 65) 101),Z2780,Z4012⟩,⟨(R u27 Z496 27),(R u101 (R u71 Z1988 71) 101),(R u125 (R u121 Z3132 121) 125),(R Z4126 u124 124)⟩,⟨(R u1 Z814 1),Z2335,Z3545,(R u1 Z814 1)⟩,⟨(R u20 Z1195 20),(R Z2482 u128 128),(R Z3915 u100 100),(R u20 Z1195 20)⟩⟩,⟨⟨Z261,Z1765,Z2800,(R Z4062 u124 124)⟩,⟨(R Z621 u5 5),Z2053,Z3231,(R Z4144 u124 124)⟩,⟨Z956,Z2358,Z3641,Z956⟩,⟨(R u57 Z1254 57),(R (R Z2565 u58 58) u178 178),(R Z3934 u124 124),(R u57 Z1254 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 Z1875 37),Z2829,Z4093⟩,⟨Z705,(R u74 Z2158 74),Z3324,Z4160⟩,⟨Z1050,Z2383,Z3706,Z1050⟩,⟨Z1508,(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3954 u76 76),Z1508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1589 96),Z2664,Z3978⟩,⟨Z386,(R u101 Z1935 101),Z2888,Z4114⟩,⟨Z769,(R u37 Z2278 37),Z3449,Z769⟩,⟨(R u7 Z1137 7),Z2437,Z3866,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1726,Z2786,Z4016⟩,⟨(R u27 Z509 27),Z2011,(R u125 (R u121 Z3142 121) 125),Z4130⟩,⟨(R u65 Z849 65),Z2341,Z3599,(R u65 Z849 65)⟩,⟨(R u96 Z1210 96),(R Z2487 u128 128),Z3921,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z270 u5 5),Z1791,Z2804,(R Z4080 u100 100)⟩,⟨Z629,(R u57 Z2070 57),(R (R (R Z3237 u59 59) u61 61) u191 191),Z4148⟩,⟨(R u20 Z982 20),Z2365,Z3661,(R u20 Z982 20)⟩,⟨(R u27 Z1358 27),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3938,(R u27 Z1358 27)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 Z1885 37),Z2833,(R Z4097 u124 124)⟩,⟨(R u7 Z714 7),Z2185,Z3351,Z4164⟩,⟨Z1058,Z2392,Z3746,Z1058⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z2646 u113 113) u123 123),(R Z3958 u76 76),(R (R Z1521 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R u92 Z1649 92) 96),Z2700,Z4004⟩,⟨(R u74 (R u65 Z415 65) 74),(R u101 Z1939 101),(R (R Z2907 u116 116) u128 128),Z4118⟩,⟨(R Z779 u32 32),(R u101 Z2304 101),Z3473,(R Z779 u32 32)⟩,⟨(R u7 Z1148 7),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3897,(R u7 Z1148 7)⟩⟩,⟨⟨(R u20 Z157 20),Z1730,Z2792,Z4054⟩,⟨Z551,Z2026,(R u125 (R u121 Z3150 121) 125),Z4135⟩,⟨(R u20 Z876 20),Z2345,Z3604,(R u20 Z876 20)⟩,⟨(R u96 Z1223 96),(R u57 Z2499 57),Z3926,(R u96 Z1223 96)⟩⟩,⟨⟨(R u7 Z304 7),Z1822,Z2808,Z4085⟩,⟨Z652,Z2086,(R (R Z3262 u123 123) u128 128),Z4152⟩,⟨(R (R (R u20 Z996 20) u28 28) u148 148),Z2369,Z3668,(R (R (R u20 Z996 20) u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2594,(R Z3946 u76 76),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u7 Z336 7),(R u101 Z1892 101),Z2841,Z4101⟩,⟨(R u7 Z723 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3382,(R u7 Z723 7)⟩,⟨Z1078,Z2404,Z3753,Z1078⟩,⟨(R u27 Z1564 27),(R u20 Z2651 20),Z3966,(R u27 Z1564 27)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2722 u54 54) u61 61) u181 181),Z4008⟩,⟨(R u90 (R u74 Z485 74) 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),Z4122⟩,⟨(R u96 Z798 96),Z2329,Z3519,(R u96 Z798 96)⟩,⟨Z1182,Z2468,Z3907,Z1182⟩⟩,⟨⟨(R u20 Z161 20),Z1737,Z2796,Z4058⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z2031,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4139⟩,⟨Z917,Z2351,Z3632,Z917⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2541,Z3930,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1840 u44 44) u164 164),Z2815,Z4089⟩,⟨(R u74 Z679 74),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3320,Z4156⟩,⟨Z1032,Z2373,Z3691,Z1032⟩,⟨(R (R Z1472 u61 61) u157 157),(R (R Z2615 u59 59) u179 179),(R Z3950 u76 76),(R (R Z1472 u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R Z1904 u69 69) 101),Z2856,(R Z4106 u100 100)⟩,⟨(R u71 Z746 71),(R (R Z2219 u105 105) u123 123),Z3388,(R u71 Z746 71)⟩,⟨(R (R Z1101 u54 54) u150 150),Z2411,Z3767,(R (R Z1101 u54 54) u150 150)⟩,⟨Z1569,(R u20 Z2656 20),Z3970,Z1569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1582 96),Z2661,Z3975⟩,⟨(R u71 Z364 71),(R (R Z1931 u54 54) u166 166),(R (R (R Z2881 u54 54) u64 64) u184 184),(R (R Z4111 u100 100) u124 124)⟩,⟨Z759,(R (R (R Z2274 u76 76) u100 100) u124 124),Z3443,Z759⟩,⟨(R (R Z1128 u82 82) u94 94),Z2427,Z3824,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1712,Z2781,Z4013⟩,⟨Z497,(R u101 (R u71 Z1997 71) 101),(R u125 (R u121 Z3136 121) 125),(R Z4127 u124 124)⟩,⟨(R u1 Z817 1),Z2336,Z3546,(R u1 Z817 1)⟩,⟨Z1198,(R Z2484 u128 128),(R Z3916 u100 100),Z1198⟩⟩,⟨⟨Z264,Z1773,Z2801,Z4063⟩,⟨(R Z623 u5 5),Z2057,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4145⟩,⟨(R (R Z964 u84 84) u91 91),Z2359,Z3644,(R (R Z964 u84 84) u91 91)⟩,⟨(R u27 Z1352 27),(R (R (R Z2566 u54 54) u58 58) u178 178),Z3935,(R u27 Z1352 27)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 Z1876 37),Z2830,Z4094⟩,⟨(R u7 Z707 7),(R u74 Z2161 74),Z3325,Z4161⟩,⟨Z1051,Z2385,Z3742,Z1051⟩,⟨Z1509,(R (R (R Z2642 u113 113) u116 116) u123 123),(R Z3955 u76 76),Z1509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1605 u91 91),(R u20 Z2665 20),Z3979⟩,⟨(R u1 Z398 1),(R u101 Z1936 101),Z2895,Z4115⟩,⟨Z771,(R u37 Z2281 37),Z3469,Z771⟩,⟨(R u7 Z1139 7),Z2439,Z3868,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1727,Z2788,Z4051⟩,⟨(R u27 Z512 27),Z2022,(R u125 (R u121 Z3143 121) 125),Z4131⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2342,Z3601,(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨Z1212,(R u57 Z2490 57),Z3922,Z1212⟩⟩,⟨⟨Z287,(R Z1813 u100 100),Z2805,Z4082⟩,⟨Z631,(R u57 Z2074 57),(R u125 Z3251 125),Z4149⟩,⟨(R (R (R u20 Z992 20) u28 28) u148 148),Z2366,Z3663,(R (R (R u20 Z992 20) u28 28) u148 148)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2590 u82 82) u113 113) u116 116),(R Z3939 u76 76),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z331 71),(R u37 (R Z1888 u5 5) 37),Z2834,(R Z4098 u124 124)⟩,⟨(R u7 Z716 7),Z2188,Z3359,(R Z4165 u124 124)⟩,⟨(R Z1073 u69 69),Z2394,Z3749,(R Z1073 u69 69)⟩,⟨(R (R Z1522 u26 26) u32 32),Z2648,(R Z3959 u76 76),(R (R Z1522 u26 26) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u37 Z2712 37),(R Z4005 u100 100)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u101 Z1940 101),(R Z2909 u128 128),Z4119⟩,⟨(R Z782 u32 32),(R u125 (R u101 Z2310 101) 125),Z3475,(R Z782 u32 32)⟩,⟨(R u7 Z1149 7),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3898,(R u7 Z1149 7)⟩⟩,⟨⟨(R u20 Z158 20),Z1732,Z2793,Z4055⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z2028,Z3158,Z4136⟩,⟨(R u20 Z877 20),Z2346,Z3608,(R u20 Z877 20)⟩,⟨Z1224,(R u57 Z2503 57),Z3927,Z1224⟩⟩,⟨⟨(R u7 Z305 7),Z1825,Z2810,Z4086⟩,⟨Z668,Z2117,Z3317,Z4153⟩,⟨Z1023,Z2370,Z3670,Z1023⟩,⟨Z1447,Z2600,(R Z3947 u76 76),Z1447⟩⟩,⟨⟨(R u7 Z338 7),(R u101 Z1895 101),Z2843,Z4102⟩,⟨(R u7 Z725 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3384,(R u7 Z725 7)⟩,⟨Z1081,Z2406,Z3754,Z1081⟩,⟨(R u27 Z1565 27),Z2652,Z3967,(R u27 Z1565 27)⟩⟩⟩,⟨⟨⟨Z88,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z4009⟩,⟨(R (R u74 (R Z488 u66 66) 74) u76 76),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),Z4123⟩,⟨(R u96 Z800 96),Z2330,Z3522,(R u96 Z800 96)⟩,⟨(R u20 Z1183 20),Z2470,Z3908,(R u20 Z1183 20)⟩⟩,⟨⟨Z163,Z1755,Z2797,Z4059⟩,⟨Z602,Z2033,(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190),Z4141⟩,⟨(R u27 (R u20 Z919 20) 27),Z2353,Z3633,(R u27 (R u20 Z919 20) 27)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2551,Z3931,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1842 u44 44) u164 164),Z2817,Z4090⟩,⟨(R u74 Z683 74),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3321,Z4157⟩,⟨Z1041,Z2374,Z3692,Z1041⟩,⟨(R (R Z1473 u61 61) u157 157),(R (R Z2616 u59 59) u179 179),(R Z3951 u76 76),(R (R Z1473 u61 61) u157 157)⟩⟩,⟨⟨(R u7 Z342 7),Z1905,Z2858,(R Z4107 u100 100)⟩,⟨(R u71 Z749 71),(R (R Z2220 u105 105) u123 123),Z3390,(R u71 Z749 71)⟩,⟨(R (R Z1102 u54 54) u150 150),Z2412,Z3820,(R (R Z1102 u54 54) u150 150)⟩,⟨(R u27 Z1571 27),(R u20 Z2657 20),Z3971,(R u27 Z1571 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
