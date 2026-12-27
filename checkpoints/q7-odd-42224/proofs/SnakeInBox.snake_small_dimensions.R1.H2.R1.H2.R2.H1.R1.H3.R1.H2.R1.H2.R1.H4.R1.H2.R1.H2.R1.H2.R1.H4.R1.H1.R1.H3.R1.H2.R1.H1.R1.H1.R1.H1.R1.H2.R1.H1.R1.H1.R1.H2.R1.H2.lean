import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1409180) (lf 286739) (lf 286739)) (lf 62125695688745) (lf 122610110881991) (lf 69826975096895)) (node (node (lf 14027071633) (lf 12482895930) (lf 14027071633) (lf 14027071633)) (lf 104466155389082) (lf 121510330736797) (lf 3424553)) (node (node (lf 8117414157133615939724) (lf 123159664394326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 5704818693) (lf 1612353544697462822) (lf 3424599)) (node (lf 99517413499043) (lf 1695823) (lf 140203907735787) (lf 3441021))) (node (node (node (lf 1368199) (lf 11544100904) (lf 1368199) (lf 1368199)) (lf 132504104607917) (lf 123709622493385) (lf 3227907)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 139100905906333) (lf 105785658228184424664121374) (lf 3506485)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 44535120453701) (lf 132506789159081) (lf 3375457)) (node (lf 26940786663433) (lf 62128917192721) (lf 1657386792662171696) (lf 1409159))) (node (node (node (lf 756688309946753158) (lf 12081004596) (lf 756688309946753158) (lf 756688309946753158)) (lf 103366241058964) (lf 6241869907) (lf 3326221)) (node (node (lf 963857191877664902) (lf 13422420040) (lf 963857191877664902) (lf 963857191877664902)) (lf 106115691405471) (lf 1585320401457348688) (lf 3522881)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 1941613) (lf 3457383)) (node (lf 129205167038635) (lf 5704933395) (lf 1007667) (lf 14362402902))) (node (node (node (lf 1433759) (lf 105565196386356) (lf 1433759) (lf 1433759)) (lf 12953395353) (lf 68725718556749) (lf 3490073)) (node (node (lf 1270046982769172498) (lf 15436734566) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 175926223028272) (lf 1925351) (lf 3260747)) (node (lf 10699336765825203077155) (lf 1679437) (lf 1135039063399415980) (lf 3482023)) (node (lf 4228259887) (lf 990910679573102740) (lf 8255266875) (lf 98966247473176)))) (node (node (node (node (lf 1409359877) (lf 1278019) (lf 1409359877) (lf 1409359877)) (lf 62125695639569) (lf 118761685827734) (lf 14093884496544902398014)) (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 103916399665325) (lf 9298154428528259072156) (lf 3195179)) (node (node (lf 2214846487) (lf 138552827412566) (lf 2214846487) (lf 2214846487)) (lf 14228717765) (lf 15638257863) (lf 3359067)) (node (lf 56628003282983) (lf 909391) (lf 140203773485287) (lf 3359103))) (node (node (node (lf 22541666164741) (lf 11274838056) (lf 22541666164741) (lf 22541666164741)) (lf 3959857203) (lf 119311307448473) (lf 3293443)) (node (node (lf 117110136348821) (lf 138551351017536) (lf 117110136348821) (lf 117110136348821)) (lf 1564735) (lf 140202833862871) (lf 3440955)) (node (node (lf 35736342749209) (lf 139654889193596) (lf 35736342749209) (lf 35736342749209)) (lf 12101424440460528091144) (lf 1117024664621220008) (lf 3490145)) (node (lf 1333088032240467976) (lf 123709085556937) (lf 132507192107241) (lf 12483354682))) (node (node (node (lf 112710479126669) (lf 13423181896) (lf 112710479126669) (lf 112710479126669)) (lf 1581237) (lf 104576584825608357357961242) (lf 3260687)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 17114341567) (lf 1585320401457250336) (lf 3162439)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 8389533805) (lf 3391851)) (node (lf 1053944579064422562) (lf 102157552558725185994768402) (lf 8523800663) (lf 15436144742))) (node (node (node (lf 2214731785) (lf 13893009460) (lf 2214731785) (lf 2214731785)) (lf 1116998272785121432) (lf 139103322218715) (lf 3277083)) (node (node (lf 102265185861787) (lf 2031823) (lf 102265185861787) (lf 102265185861787)) (lf 175926222913568) (lf 7315431461) (lf 3211601)) (node (lf 11476983971) (lf 6241755205) (lf 1957999) (lf 3391859)) (node (lf 4228243495) (lf 990910679573102740) (lf 208915598884972) (lf 109961363914776)))) (node (node (node (node (lf 4630814725) (lf 14228357204) (lf 4630814725) (lf 4630814725)) (lf 97318524526761) (lf 136903762043093) (lf 17114710238)) (node (node (lf 5570256915) (lf 138550948364346) (lf 5570256915) (lf 5570256915)) (lf 139100906021037) (lf 53332690034719) (lf 3178801)) (node (node (lf 6375596059) (lf 16644833376) (lf 6375596059) (lf 6375596059)) (lf 98530627489893313900199942) (lf 136905372803303) (lf 3277149)) (node (lf 11745435815) (lf 1958095) (lf 8855513644349823500462) (lf 3506559))) (node (node (node (lf 40133852274697) (lf 116559507521576) (lf 40133852274697) (lf 40133852274697)) (lf 3959840787) (lf 136904298930329) (lf 3449251)) (node (node (lf 1237015) (lf 14227767363) (lf 1237015) (lf 1237015)) (lf 69823350956079) (lf 140202699612319) (lf 3309887)) (node (lf 53328528744465) (lf 110514274869385) (lf 7449960491) (lf 3391845)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 8892402629997261095088) (lf 13422362631))) (node (node (node (lf 647215) (lf 14362706006) (lf 647215) (lf 647215)) (lf 1581225) (lf 122060556427418) (lf 3490067)) (node (node (lf 1261025489527685128) (lf 138551887888456) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200551866543) (lf 123710025179297) (lf 3408201)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 13429788193594314408012) (lf 3244399)) (node (lf 6936768500368374268044) (lf 51132995510293) (lf 16712007896) (lf 2031751))) (node (node (node (lf 5436088337) (lf 126455917625396) (lf 5436088337) (lf 5436088337)) (lf 11585104751532957843482) (lf 139103053766813) (lf 3457315)) (node (node (lf 103914654638235) (lf 17047347326) (lf 103914654638235) (lf 103914654638235)) (lf 680003) (lf 23891312676) (lf 3375445)) (node (lf 29139809902627) (lf 14832771277) (lf 69826572574767) (lf 3252619)) (node (lf 11745452199) (lf 52232641372183) (lf 16980476124) (lf 117657945423896)))) (node (node (node (node (lf 319495) (lf 16107405424) (lf 319495) (lf 319495)) (lf 132504104607919) (lf 123709622509721) (lf 140203706269886)) (node (node (lf 46730922074131) (lf 12885549120) (lf 46730922074131) (lf 46730922074131)) (lf 139101174472861) (lf 69825364451415) (lf 3375413)) (node (node (lf 12819112095) (lf 16644882534) (lf 12819112095) (lf 12819112095)) (lf 963883583378350214) (lf 136904835915945) (lf 3277151)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 62129856946225) (lf 1277959))) (node (node (node (lf 79791760533807327459983364) (lf 131952670539816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387137825643986964) (lf 9150562459341049888920) (lf 3178761)) (node (node (lf 10256777031044682629126) (lf 16107044931) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11732417495893935505438) (lf 9371954918370892693662) (lf 3408193)) (node (lf 88521357631641) (lf 119310502125705) (lf 15906726059) (lf 3539301)) (node (lf 1342130966160039970) (lf 132506252353681) (lf 1007735) (lf 1695879))) (node (node (node (lf 1433745) (lf 2031788) (lf 1433745) (lf 1433745)) (lf 2039977) (lf 68725718605909) (lf 3375385)) (node (node (lf 10805780617) (lf 14362001487) (lf 10805780617) (lf 10805780617)) (lf 9371810785588751483038) (lf 1013431976714764448) (lf 3539273)) (node (lf 2617548835) (lf 1794255) (lf 139104396091597) (lf 3375473)) (node (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 8389615675) (lf 17046757502))) (node (node (node (lf 11879456909) (lf 139650057355316) (lf 11879456909) (lf 11879456909)) (lf 104466222637226) (lf 139103322218701) (lf 3309863)) (node (node (lf 103914654638229) (lf 131955623329876) (lf 103914654638229) (lf 103914654638229)) (lf 5704851525) (lf 65427854647335) (lf 3490133)) (node (lf 3557105701) (lf 13758931085) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 16040583343) (lf 12617996332616565440534) (lf 139104060407996) (lf 16644243480))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080873524) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446959) (lf 122060287959238) (lf 69826438225983)) (node (node (lf 14027202705) (lf 13893058618) (lf 14027202705) (lf 14027202705)) (lf 106115557187757) (lf 139103053717661) (lf 3457321)) (node (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 97926090784102505085681668) (lf 13208400242012120989734) (lf 3473751)) (node (lf 98967322140834) (lf 663631) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 1630343) (lf 98967321215016) (lf 1630343) (lf 1630343)) (lf 132503030833297) (lf 136904298930389) (lf 3252619)) (node (node (lf 46732801122309) (lf 126456722931776) (lf 46732801122309) (lf 46732801122309)) (lf 7084401006900703232156) (lf 105785658228184424395685918) (lf 3522869)) (node (node (lf 14966579351) (lf 139654083887216) (lf 14966579351) (lf 14966579351)) (lf 40136939708425) (lf 136904835670185) (lf 3408225)) (node (lf 26940786647049) (lf 101553310987325458780586000) (lf 13577312605488510795824) (lf 12080021511))) (node (node (node (lf 900812294652502150) (lf 12483657786) (lf 900812294652502150) (lf 900812294652502150)) (lf 1564839) (lf 6241869851) (lf 3162383)) (node (node (lf 1253401) (lf 13893173320) (lf 1253401) (lf 1253401)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3547567)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 7584194667) (lf 3506535)) (node (lf 102816082649251) (lf 6107619411) (lf 679987) (lf 15033171975))) (node (node (node (lf 1695903) (lf 12080144436) (lf 1695903) (lf 1695903)) (lf 16711688361) (lf 12839366271999406669900) (lf 3522841)) (node (node (lf 1270064574955216914) (lf 16107044943) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 175926223028256) (lf 1892515) (lf 3293515)) (node (lf 11208532131) (lf 5436448837) (lf 1080994218401956012) (lf 3506545)) (node (lf 7449485359) (lf 120960776315028) (lf 8255135803) (lf 102264782405656)))) (node (node (node (node (lf 2483101701) (lf 13423050824) (lf 2483101701) (lf 2483101701)) (lf 62126769446929) (lf 122060220711062) (lf 14093884496544365527102)) (node (node (lf 3422724115) (lf 126456320278586) (lf 3422724115) (lf 3422724115)) (lf 103916399665309) (lf 1826911) (lf 3244331)) (node (node (lf 4228128799) (lf 139652339056726) (lf 4228128799) (lf 4228128799)) (lf 14228750533) (lf 131407277777095) (lf 3490139)) (node (lf 10846892702916925472774) (lf 1712335) (lf 140203773485231) (lf 3383707))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 3557187619) (lf 136903762026649) (lf 3326211)) (node (node (lf 98966516727957) (lf 139650862661696) (lf 98966516727957) (lf 98966516727957)) (lf 35738356244527) (lf 123710025162911) (lf 3522875)) (node (lf 53328528793625) (lf 1477220814650114056) (lf 1925227) (lf 3514795)) (node (lf 1333091880732508168) (lf 132505178579145) (lf 132507192074449) (lf 12885426183))) (node (node (node (lf 112711552868493) (lf 1409103) (lf 112711552868493) (lf 112711552868493)) (lf 1482921) (lf 14967087323) (lf 3293455)) (node (node (lf 10330320810210796666888) (lf 126457259802696) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325103) (lf 1585320401323032608) (lf 3227975)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 7584194637) (lf 3539307)) (node (lf 103915728511147) (lf 1744981) (lf 7986798679) (lf 16107044871))) (node (node (node (lf 3288473609) (lf 116560312827956) (lf 3288473609) (lf 3288473609)) (lf 1531963) (lf 123709890977949) (lf 3326235)) (node (node (lf 119857371906203) (lf 16912449615) (lf 119857371906203) (lf 119857371906203)) (lf 869299194305052832) (lf 23891640388) (lf 3342673)) (node (lf 1368227) (lf 7315497029) (lf 62129856929895) (lf 3424627)) (node (lf 7449468967) (lf 1761367) (lf 208915598884956) (lf 10201194520)))) (node (node (node (node (lf 1105927) (lf 14362574934) (lf 1105927) (lf 1105927)) (lf 106114751783085) (lf 119311441764505) (lf 17114710206)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 139100906021021) (lf 69825498701911) (lf 3244337)) (node (node (lf 4228112407) (lf 138553498501216) (lf 4228112407) (lf 4228112407)) (lf 98531217785703672605851654) (lf 132506789404873) (lf 3342685)) (node (lf 15503532199) (lf 1712209) (lf 9372022478413690945710) (lf 3539327))) (node (node (node (lf 40134926016521) (lf 117659019165736) (lf 40134926016521) (lf 40134926016521)) (lf 1482805) (lf 136903761928345) (lf 3482023)) (node (node (lf 17044108140563) (lf 14362001475) (lf 17044108140563) (lf 17044108140563)) (lf 69823350956063) (lf 140202699579551) (lf 3326271)) (node (lf 53330676293657) (lf 119311039013063) (lf 13355992209000642732074) (lf 3424613)) (node (lf 1400875) (lf 132506252353737) (lf 1085498367919390896) (lf 13422878792))) (node (node (node (lf 9961593105864873607174) (lf 15033794656) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1581209) (lf 1810525) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 139651399532616) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 140200551866527) (lf 123709622460577) (lf 3424585)) (node (lf 7084274890716363292816) (lf 1695949) (lf 139104396091627) (lf 3285391)) (node (lf 8707655931444491223180) (lf 1531274456545771588) (lf 8523849851) (lf 16912449543))) (node (node (node (lf 5436219409) (lf 131953475846196) (lf 5436219409) (lf 5436219409)) (lf 11585104749883086422042) (lf 123709890928845) (lf 3162407)) (node (node (lf 86322065875085) (lf 117661971955796) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 195720318058532) (lf 3391829)) (node (lf 2751766563) (lf 15906513101) (lf 69826438324327) (lf 3342711)) (node (lf 16040452267) (lf 65427317907479) (lf 16980476092) (lf 123155503644696)))) (node (node (node (node (lf 581639) (lf 2031772) (lf 581639) (lf 581639)) (lf 97318390276241) (lf 136903762043081) (lf 3162371)) (node (node (lf 46732801122323) (lf 13893107776) (lf 46732801122323) (lf 46732801122323)) (lf 103915996946589) (lf 52232909938719) (lf 3391797)) (node (node (lf 14966595743) (lf 138553901154406) (lf 14966595743) (lf 14966595743)) (lf 1035941177416278150) (lf 128108608430249) (lf 3293535)) (node (lf 1384489) (lf 62128917192777) (lf 62129856716849) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 16644374568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1387137825643986964) (lf 9150593986187708924056) (lf 3227913)) (node (node (lf 10671562903) (lf 2031683) (lf 10671562903) (lf 10671562903)) (lf 11732696719070832476190) (lf 9371950412022486253726) (lf 3440961)) (node (lf 106113677910173) (lf 128106595147913) (lf 1958123) (lf 3359079)) (node (lf 96218878664867) (lf 8855378520966094717072) (lf 974931) (lf 14227767303))) (node (node (node (lf 1695889) (lf 16912842876) (lf 1695889) (lf 1695889)) (lf 2039961) (lf 53332555767885) (lf 3408153)) (node (node (lf 7969714099905612644488) (lf 14362992726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581121) (lf 1013431976714698912) (lf 3162443)) (node (lf 2885984291) (lf 1925327) (lf 139104396091565) (lf 3408241)) (node (lf 1433647) (lf 1531274456545656852) (lf 8523833451) (lf 10470227992))) (node (node (node (lf 10805715081) (lf 105565599039546) (lf 10805715081) (lf 10805715081)) (lf 104466222637210) (lf 123709890863261) (lf 3326247)) (node (node (lf 6936696433977169445004) (lf 16644735060) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 46734143692805) (lf 1612353545167495238) (lf 3539285)) (node (lf 2751766533) (lf 15906611405) (lf 110621361578709332567638062) (lf 3375485)) (node (lf 8781505959783715651750) (lf 12618104422856248672278) (lf 139104060407996) (lf 138548666662936))))) (node (node (node (node (node (lf 1335431) (lf 12483526714) (lf 1335431) (lf 1335431)) (lf 35737416572945) (lf 999917878962077846) (lf 14093884496544902529118)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115557187741) (lf 139103053652125) (lf 3506473)) (node (node (lf 1302559) (lf 131955757547606) (lf 1302559) (lf 1302559)) (lf 117111747322053) (lf 13208400242012120989734) (lf 3490135)) (node (lf 1368103) (lf 647239) (lf 132507192058031) (lf 3506557))) (node (node (node (lf 1122313) (lf 102265856147496) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 123709622493337) (lf 3260675)) (node (node (lf 99516339658901) (lf 131954281152576) (lf 99516339658901) (lf 99516339658901)) (lf 9298023808194401697948) (lf 123710025195735) (lf 3359035)) (node (node (lf 14966841503) (lf 16913465468) (lf 14966841503) (lf 14966841503)) (lf 44535120437257) (lf 1080992019110232232) (lf 3440993)) (node (lf 10920688686960707141640) (lf 101553901283135817486237712) (lf 1657386792661942320) (lf 12080701492))) (node (node (node (lf 147339658502148) (lf 12886310976) (lf 147339658502148) (lf 147339658502148)) (lf 1564823) (lf 6376087579) (lf 3211535)) (node (node (lf 18143619768341) (lf 116561655005256) (lf 18143619768341) (lf 18143619768341)) (lf 12953575599) (lf 1585320401457348640) (lf 3178821)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 68727060930667) (lf 3539303)) (node (lf 129205167022243) (lf 5839151123) (lf 1666398940255895602) (lf 15033491552))) (node (node (node (lf 927837191354318982) (lf 109963242962996) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711688345) (lf 12839492374438441861196) (lf 3195163)) (node (node (lf 102815008792731) (lf 16107823216) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047604256) (lf 1925283) (lf 3342667)) (node (lf 11476967587) (lf 6241787981) (lf 1135037413930401964) (lf 3539313)) (node (lf 4228243499) (lf 118761551593620) (lf 2072701) (lf 105563317338136)))) (node (node (node (node (lf 4630585349) (lf 1278031) (lf 4630585349) (lf 4630585349)) (lf 11216124826914795094032) (lf 123709622509781) (lf 14093884494345342271550)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 139100906021045) (lf 53332690034775) (lf 3309867)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (lf 1630279) (lf 16040911015) (lf 3195229)) (node (lf 10847144907794593103878) (lf 1695943) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 40134925950981) (lf 11274936360) (lf 40134925950981) (lf 40134925950981)) (lf 3557187603) (lf 136904298930377) (lf 3350935)) (node (node (lf 116558702772373) (lf 13422362691) (lf 116558702772373) (lf 116558702772373)) (lf 35738356244511) (lf 140202833862815) (lf 3244351)) (node (lf 53330676293663) (lf 1477224663142154248) (lf 7449976939) (lf 3539297)) (node (lf 1333091880732491784) (lf 132506252353741) (lf 1085498367919587536) (lf 12886007872))) (node (node (node (lf 112711552966797) (lf 1695916) (lf 112711552966797) (lf 112711552966797)) (lf 1482905) (lf 14832853147) (lf 3326223)) (node (node (lf 1261025489527685140) (lf 131954818023496) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819325087) (lf 123710025212113) (lf 3342663)) (node (lf 123705863905425) (lf 876611) (lf 68727060930637) (lf 3309933)) (node (lf 130303739125925) (lf 51132995625029) (lf 1684415537855905878) (lf 16107233392))) (node (node (node (lf 5435957257) (lf 117659824472116) (lf 5435957257) (lf 5435957257)) (lf 11585104751532957909034) (lf 139103053766869) (lf 3178785)) (node (node (lf 119859250970779) (lf 16913129596) (lf 119859250970779) (lf 119859250970779)) (lf 565315) (lf 23891640356) (lf 3227987)) (node (lf 1400995) (lf 7315628109) (lf 69826572574827) (lf 3539315)) (node (lf 7449600047) (lf 52232641470487) (lf 1711436586065690716) (lf 13892780056)))) (node (node (node (node (lf 73735) (lf 15033663584) (lf 73735) (lf 73735)) (lf 132503030849709) (lf 123709622509769) (lf 17114579134)) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (lf 106115557073053) (lf 53332690001951) (lf 3309873)) (node (node (lf 6375596055) (lf 139653010145376) (lf 6375596055) (lf 6375596055)) (lf 98531217821735768159698950) (lf 132506789404841) (lf 3211615)) (node (lf 11745419427) (lf 53331750395977) (lf 1974385) (lf 10200743943))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 169328347856932) (lf 9150593986187843240136) (lf 3514795)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 69823216705583) (lf 8265145767599913156766) (lf 3350935)) (node (lf 53330676293649) (lf 128107132035271) (lf 16040960235) (lf 3457381)) (node (lf 58827831861283) (lf 123709085524113) (lf 1085498367650955440) (lf 1695751))) (node (node (node (lf 1187975) (lf 15436447846) (lf 1187975) (lf 1187975)) (lf 2040001) (lf 53332555817045) (lf 3227927)) (node (node (lf 10268893333) (lf 14227767375) (lf 10268893333) (lf 10268893333)) (lf 17114325167) (lf 1013431976714764496) (lf 3457353)) (node (lf 8265006124671624741008) (lf 1794253) (lf 132507057873069) (lf 3309935)) (node (lf 8707709976289488486540) (lf 1531274456545771540) (lf 8389615723) (lf 16912539772))) (node (node (node (lf 82209907429036952849055752) (lf 16644472884) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 105015911211163) (lf 139103322218709) (lf 3211559)) (node (node (lf 121506572230805) (lf 123159530176596) (lf 121506572230805) (lf 121506572230805)) (lf 46734412161093) (lf 1892455) (lf 3424597)) (node (lf 3557072931) (lf 14832738501) (lf 69826438324271) (lf 3449251)) (node (lf 12819226791) (lf 65426780905495) (lf 16980345020) (lf 126454038577176)))) (node (node (node (node (lf 1122439) (lf 16912711804) (lf 1122439) (lf 1122439)) (lf 132503030833321) (lf 119311441666201) (lf 3187075)) (node (node (lf 29138736029701) (lf 116561118134336) (lf 29138736029701) (lf 29138736029701)) (lf 139100905971885) (lf 69825364418591) (lf 3424565)) (node (node (lf 10671579287) (lf 139653412798566) (lf 10671579287) (lf 10671579287)) (lf 1035945575865442438) (lf 136905372803273) (lf 3318163)) (node (lf 26940786663461) (lf 53331750363153) (lf 62129722499121) (lf 11275395112))) (node (node (node (lf 110511187435657) (lf 138549740404776) (lf 110511187435657) (lf 110511187435657)) (lf 169328347742228) (lf 1794139) (lf 3326217)) (node (node (lf 14429659287) (lf 16912449603) (lf 14429659287) (lf 14429659287)) (lf 12953575611) (lf 1843297) (lf 3473729)) (node (lf 123705863954589) (lf 128107132035269) (lf 16040943787) (lf 3408231)) (node (lf 102816082665643) (lf 5839167571) (lf 974899) (lf 14228185172))) (node (node (node (lf 1302663) (lf 17047060606) (lf 1302663) (lf 1302663)) (lf 16711590057) (lf 68725987057749) (lf 3424537)) (node (node (lf 1269787) (lf 15033172047) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 1013431976446263456) (lf 3195211)) (node (lf 2886000675) (lf 1925339) (lf 132507057627309) (lf 3441009)) (node (lf 3288719403) (lf 121510330671253) (lf 8523833435) (lf 92369177608216))) (node (node (node (lf 11879456905) (lf 12482797626) (lf 11879456905) (lf 11879456905)) (lf 855787295844155546) (lf 139103322218653) (lf 3375401)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4899512325) (lf 1612353545167495206) (lf 3359063)) (node (lf 3557072901) (lf 14832738445) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 1450033) (lf 12618104419007622332438) (lf 2089087) (lf 139648178307096))))) (node (node (node (node (node (lf 1327238) (lf 12886179904) (lf 1327238) (lf 1327238)) (lf 62126769446953) (lf 122060287959190) (lf 14093884496544902529086)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 139101174472891) (lf 8265136760400524181660) (lf 3522857)) (node (node (lf 2214846491) (lf 16644751446) (lf 2214846491) (lf 2214846491)) (lf 13691846853) (lf 16040927463) (lf 3539287)) (node (lf 56627600613411) (lf 778319) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 13745036271621) (lf 105564391079976) (lf 13745036271621) (lf 13745036271621)) (lf 132504104607889) (lf 136903762026697) (lf 3285391)) (node (node (lf 117108525703317) (lf 16644571200) (lf 117108525703317) (lf 117108525703317)) (lf 9298023808193998979228) (lf 140202833862875) (lf 3391803)) (node (node (lf 1318945) (lf 17047683198) (lf 1318945) (lf 1318945)) (lf 1477224663142154308) (lf 1117020816129196200) (lf 3473761)) (node (lf 1333091880732508196) (lf 101553901350691461298487312) (lf 1657386792527724592) (lf 12482723847))) (node (node (node (lf 95118293082253) (lf 1409091) (lf 95118293082253) (lf 95118293082253)) (lf 12752044182) (lf 6107586587) (lf 3244303)) (node (node (lf 18143619768329) (lf 117661166649416) (lf 18143619768329) (lf 18143619768329)) (lf 12953575583) (lf 12986944728738600452128) (lf 3227973)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 8389501035) (lf 3359083)) (node (lf 1053937981860438178) (lf 6107586579) (lf 8523800679) (lf 15435874311))) (node (node (node (lf 1187857) (lf 12080242740) (lf 1187857) (lf 1187857)) (lf 16711491737) (lf 123709890978005) (lf 3244315)) (node (node (lf 120409073885339) (lf 2031695) (lf 120409073885339) (lf 120409073885339)) (lf 1441187619047604256) (lf 15705358498) (lf 3178833)) (node (lf 1351843) (lf 7315529805) (lf 1135039063399170220) (lf 3359091)) (node (lf 7449468971) (lf 120960574849172) (lf 1711436586065690716) (lf 10201096216)))) (node (node (node (node (lf 4630683653) (lf 1695900) (lf 4630683653) (lf 4630683653)) (lf 11216124835161333678096) (lf 119311441764553) (lf 140203773386943)) (node (node (lf 3422740499) (lf 16644522042) (lf 3422740499) (lf 3422740499)) (lf 103916399599773) (lf 69825498701915) (lf 3326251)) (node (node (lf 2080595991) (lf 131956428636256) (lf 2080595991) (lf 2080595991)) (lf 56630687899719) (lf 1071984270166769830) (lf 3244381)) (node (lf 96218610196643) (lf 1827023) (lf 9372026984762366017742) (lf 3441023))) (node (node (node (lf 22541666230281) (lf 13892911144) (lf 22541666230281) (lf 22541666230281)) (lf 3959840803) (lf 123709622395033) (lf 3416479)) (node (node (lf 116560313385109) (lf 1695811) (lf 116560313385109) (lf 116560313385109)) (lf 69823350956091) (lf 140202699612375) (lf 3277119)) (node (lf 35736342700049) (lf 1477224663142137864) (lf 7315742763) (lf 3375461)) (node (lf 15637749927) (lf 123709085556881) (lf 1085498367919587504) (lf 1105987))) (node (node (node (lf 253969) (lf 14228488276) (lf 253969) (lf 253969)) (lf 2039989) (lf 14967070875) (lf 3457297)) (node (node (lf 1261021641035644936) (lf 16644636744) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 17114325179) (lf 123710025179345) (lf 3375433)) (node (lf 123708011454617) (lf 876635) (lf 8389501005) (lf 3211631)) (node (lf 130304812884109) (lf 46734814781461) (lf 16712016089) (lf 2031623))) (node (node (node (lf 3288604689) (lf 123157382692916) (lf 3288604689) (lf 3288604689)) (lf 11585104751532957909018) (lf 121510733455517) (lf 3424547)) (node (node (lf 88521223397517) (lf 17046683727) (lf 88521223397517) (lf 88521223397517)) (lf 581699) (lf 195720318058532) (lf 3277139)) (node (lf 1351717) (lf 14027432133) (lf 69826572574823) (lf 3228023)) (node (lf 12819243183) (lf 65427317907527) (lf 208915598770268) (lf 116558433779736)))) (node (node (node (node (lf 188423) (lf 15436316774) (lf 188423) (lf 188423)) (lf 132503030849705) (lf 136904298930391) (lf 140203706269886)) (node (node (lf 29138736029715) (lf 109964048269376) (lf 29138736029715) (lf 29138736029715)) (lf 139101174472877) (lf 69825498701855) (lf 3326257)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 127008023060679) (lf 136904835915977) (lf 3244383)) (node (lf 15503515811) (lf 62127843418185) (lf 62129856946257) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 126455112319016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 169328347856916) (lf 8265118743802991411352) (lf 3547567)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 69823216705567) (lf 9371954918371161129118) (lf 3375425)) (node (lf 10625756950164884619280) (lf 114912455614601) (lf 1941739) (lf 3506533)) (node (lf 1342104577880973346) (lf 132505178546321) (lf 1085497268139327664) (lf 1105999))) (node (node (node (lf 1302673) (lf 16107536496) (lf 1302673) (lf 1302673)) (lf 1384601) (lf 68725987057755) (lf 3277079)) (node (node (lf 10268876937) (lf 14228774996) (lf 10268876937) (lf 10268876937)) (lf 17114325151) (lf 8302034753247350751392) (lf 3490121)) (node (lf 1335331) (lf 1925325) (lf 139104127639725) (lf 3342703)) (node (lf 8707709974640019669132) (lf 1531270608053633044) (lf 8389615707) (lf 17046683655))) (node (node (node (lf 9731940489) (lf 138550545711156) (lf 9731940489) (lf 9731940489)) (lf 855787295844155546) (lf 123709890928797) (lf 3227943)) (node (node (lf 121508719730843) (lf 126458065109076) (lf 121508719730843) (lf 121508719730843)) (lf 5167980613) (lf 65428391780391) (lf 3473749)) (node (lf 29139809902597) (lf 15906480325) (lf 69826438291503) (lf 3187075)) (node (lf 16040452263) (lf 12618104422856248672326) (lf 139104060407996) (lf 131951596797976)))) (node (node (node (node (lf 1237127) (lf 17046929534) (lf 1237127) (lf 1237127)) (lf 106114751766673) (lf 136903762043033) (lf 3195139)) (node (node (lf 46730922074117) (lf 117660629778496) (lf 46730922074117) (lf 46730922074117)) (lf 139100905971869) (lf 105784551419033653416149022) (lf 3473717)) (node (node (lf 12819095707) (lf 16644964464) (lf 12819095707) (lf 12819095707)) (lf 1646665) (lf 136905372803241) (lf 3342687)) (node (lf 22542605918217) (lf 62127843385361) (lf 1657386792662171728) (lf 1409031))) (node (node (node (lf 110512261177481) (lf 139649252048936) (lf 110512261177481) (lf 110512261177481)) (lf 12685058197) (lf 6376104027) (lf 3244301)) (node (node (lf 14429708439) (lf 17046683715) (lf 14429708439) (lf 14429708439)) (lf 106115691405487) (lf 53332690051153) (lf 3506497)) (node (lf 123705863954585) (lf 128107668906181) (lf 1925291) (lf 3424615)) (node (lf 102815948431523) (lf 6107603027) (lf 1007699) (lf 14362001415))) (node (node (node (lf 1433735) (lf 102266661453876) (lf 1433735) (lf 1433735)) (lf 16711590041) (lf 68725987057741) (lf 3473689)) (node (node (lf 50029859659795) (lf 15435874383) (lf 50029859659795) (lf 50029859659795)) (lf 1441187619047604256) (lf 1013430876934635680) (lf 3244363)) (node (lf 3422871587) (lf 128657491869900) (lf 139104127393965) (lf 3457393)) (node (lf 3288719399) (lf 120960776315076) (lf 8523833403) (lf 11543969816))) (node (node (node (lf 11879587985) (lf 109963645616186) (lf 11879587985) (lf 11879587985)) (lf 103366643761306) (lf 139103053717709) (lf 3408169)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5704884293) (lf 1612349146650951718) (lf 3408215)) (node (lf 95119098552483) (lf 8707854109071898083468) (lf 132507192090855) (lf 3416479)) (node (lf 35737416622121) (lf 12618104422856248573974) (lf 69826975227967) (lf 11275567144))))))
set_option maxRecDepth 524288 in
private def p2287717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c0034b098f0217aa583c5bd0b762bba582c7a900c92c0e34e8a510bd52c06167861495ff02c457ec48b080d2bee29e81c682ff05fc0df81d095f30f0c24683f695ef174c304461b8eee186c00146c78ee21b1a31dc7710c752bd620b840695e7254c3bd4af192a619f2577c23715db25fc1ea46e58dca0d42575c0a10cc12ba628e8ae7885a1742572c185048d2b8e0688a7b05d12b8654b84ec8d031aec3ba868115bf05e40d6466181a6198439586a1046d1146236845095bb11dc21083e095b70e741964ad986620f9256bc4070672102a56ac2a9048d2b4e2e08ad18bda2b3e39a84ec93db27b42754acd8ad624fa565c45d07a92b262df83d48de71bcc195877f0da12b1e17c84ea958b08e4561c5c307a92b06245840a93cf29cc341c9e70d052afe51d83d4957b061c2804abb8bd226742d3427781ca09da55cc30f0a012ade10f821300c92ad62f48ab38e6a13aa4f9c5e70e6b27cc39a46638a9217a232ec7750cb918de31b86628c8b19140294ab1930a034a557c30f09f52ab6179832a955704840764aa98a2e1742553c04d03ad18be31786b88c6718cc341473180a61b9c3bb86428c5f18bc3984aa592a206b2551c7750d012a864d184ca953f06b4173895192a21a0254ec39b02660cbc1738a9b92a21b4a54cc39b09951b7e36f8350887710ec204498393061bca54bc9e30cfd2a5605e840895270be42794a91804a06b2547c13301992a3610382e895170be44f04a8985f20f6a543c03501a52a1605083d6950714842db46e18e22189e1a886270dc12a06395866094ff033453ec2df14f7254432e4a798c661cd42764a7787360cb2398c73109d926ee2e085bd137529d6099895d0bd10fa623a842307d129ce050823c8dfb1e2c37e461d80e2069c0d681e900a6190c30e866d0dce04dc01a83a294e3014c15d8a6f8c921d4c3574a6d823601fc0324a6b8b02154c2d64a69894a100a533c4a70c211e263c4878b0d31085e10b8064844f0b244fe4219844e08640324a658aa62982531c3b700c929862ac835e94bf02f420346db8c3a1b6c1a84a5d817a27ea52dc56f0926182a52cc7790c3d295e10583a10b4d29562e985e894a7259c2f44a518eea1e02527c52d09d52936090844f096d292e1de83fa94930cac03683268c1b028411b85c307ad182e30685b90c15291e2ef826c948b16f42e0860894871704520c4f1147f252411a4a3d82f221d251dc7810deb1dd437a495792ae090251cc1bf04f128de2e085ea946328c403280e5059a09ea518c1bd14610f661df845907b128d62a085f894671b741a84a31859609e2517c5410be128b616882d300c928ae25486149453039413f42c1837e09fa0e1c1c304f10afe15f82c0944f124c304421184220192512c48314470a4c2fa473385a209e2318c6310e6613c2510c51d0ba1287e23e85f4943b11f450dc29f0be9286615482e4942f0ea426f4a158906284e14c85f49423265c3bd4a0f92fe0f5a506c29304f5282e24183e2941313941af423b92fe08ea503c4f1140b1cd43198a038d3e08f24edc55b13b5280614b85f48bf7156c2fd49ff86ee0dd42f849fd8b06184a4cfc23d0d37267c34d49fb862e10220c7c18f000d267e317899e93f317642f549f78b7e17aa4fac723099127ce3b08782831f05fc108818f036127c6351823893df0b2430942c1858201924f6c7350ec21bda4f5c021000d27a63958784823307bc08c806493cf18cc34f49e58eb6278e3bf873093c30ef41eb49df8ab617ca4eec4a9080d276e14b85f293b3194c4ebc7790cc927563e6800693a71f4400349d188a60f8a4e7c9cb047127363d2800693971a7c319873509e1272649a86b88f431e8400349c78ef21a22214c433085223ea4e2c7bd11ae01924e1c7ad000d27063ba8732937f18c437a83da937b10cc20e89069377266417049b9932e1c824dbc12101d526d61ba83069367014c1a886450ef21b724d8c6c105d126be17983e4935b11dc1f149ab884626924d4c4830be9269e2458614934b11d41f1495d92ba0ba24d1c6bf0e531cac39449a1898a1df63be877f0e45267e35c82e8933b256c3ad499b932e1d624ccc607131326243c4473f8eea1cfa4cbc78b0f11265639f87750f1d264e0b680069323039c228498f8ade16824c6c78f0e031dd4380498b8a8217ca4c4c78b0d6d1a8e31b86a2930f033c4c2c69b13071dfc32d49818b8a17ac3b3878b0ef525fe31a86a092fb1d9c2e2497b804a03424bcc0530076190c3bb863892ef02a412041d9808e0762326c6cd0c5b014c316864c92eb011c0424973845225c60bc823492df0ef42e2496d883e231a4b5c13305c525a611485ed046e259e49d87808c6b18d437c4965845208da0e4c1d903aa05940e4496392ba0b8a4b0c13305c6257e2f5895d8d72256e3bf877c92b30ee426d49578302001a4aac72f12a71e2c39d49518eea1aea4a7c00300a6187c3bc86448c47000c310c6230c41253611a894b89da252634f89478ec21cd24a2c22904691b0631b86c092871dfc3794941812a090249fc00306a218843b886de927b11d42f8448986ba122249dc6310d3924e62ec85e8926f0ee411285b48c57000c316862a926b1dfc34d469180a6083432187770d2124ce184837e9263052409e8064925f161c309492d90fe2214495c2f907a5) (ReplayFast.packedGroup 6 0x2f7e4f186d097bb172c3a284fa97b717d45e98bcc97b3177c1578a2697af0a844204bd590d20d7a5e9c5f517a30a7414f8800979f02c40674bcd90820a844014bcb89ea14925e4c13310292de6103813316f20b9a5e3c3bd151e0fec5bbc6fd0cb11d8e1cd85a50eca1d743b1863716ed27964f285a0978b28d42764bc3817e12dc2014bc1806a225a5dfc6d1177b278c2784bbb8bbe2e8a5bcc6bf0e521aec369865d16f12ee60128347176f0bcc2784b738fc62dcc5a28945176b1a7c4a38bb3945e13b24c6c605131a0fda5d8c45508b61b925d7c5df055e2eb6170898917452d4e09a817102ee2d4a5d5cb4512892dce5b987e097530e545c84b7396e61f7a550caa105c92e9e2b6870a974b0bcc1868326944f17245134ba38b8e15bc3034ba18c521b2c1894b9f8a3a2e025cec6d30eb92e6e0bc8b9985f213c25cbc2970bf52e5650088589727197c38485a69723123c24b89b2971f00bc09880d2971b00d40d64a61909a298442b4b8b87820f525c4c511170f105c2e84b85814208da5c1c5171703106c2e84a9d806a081c54e4afd95fa18225bfc6d50cbd2df6001868d03712dde369872916ed2dee076810096f304cc5bbc03507362a1c19783d1099525060b7894096eb2bfc2624b73853a17d253bc03514ed2dc6154861496df11143334b6d870a193418a4b6b8a2e205a5b4c54109d92c7653d80d2946714442e849e9905a20a44a747bd8772137a3cbc2030a8a26ca3c5c3b90b6d076614781d88eff0b3c1404779807a0edc042477781ce27a23bac22b045a188a3b9c37b06ee0f9a3b8c2cf04f1084e1418213043e09da3b7c549107109de15f827700c91db60bc87fe8ed706fc3a446b5837a06fc35a80648ed3188c2a786de8ec307542aa835e8c3b042c30e475f8f8a001a3a9c7d5000d1d2e3cb80068e931ef400347478fb2001a3a0c79d000d1cae3dc835e8e3b1edc003471b8046001a18ec38d06390c661c6831886370e3418d46b58f72001a18ac38506290c4e1c2831286230e14188431585de0c52189c2ef06250c4617783108d671ad435946978d6a1a5a347c6b50d1d19ee35a867a8cd71ad433546418d6a190231ec6b50c790d4638e835080a71c7402940038e3a000a386c71d0e3518963a986248b9b1dc42e643c98ee20f2233bc7710ced19563b886548d971dc4365470b8ef228ca30fc7790c3d1b263bc870c8c871ddc32146738eee19ca361c7770d911a1e36186868dc71dd437141618eea0582369c7750da519c63bf86708ca31dfc328464f8e56193a049c72b01251c1639587048daf1cac36b46478ec2191a03ac76100e91c263b0875e8ddf1d843a046d58ec21b52299c78b0a6511263c584488b9b1dbc2e646ed8ee617322e2c76d0b891b8e3b585c48ce31da42e245338e8e14ca337c74b0a6519463a4853288931c24224464f8e1611221e4c6ed0791192e37783c886a31b8c1a841618cde0582323c67102c1024e328809280eb193c03a40538c96014a321c64300a518a63238052800718a400146258c4a000a30ec3830c392c465888b1c8dbb0e2436e4979802a25e24f4c2bd13d1063600c818c831700640c543c985e20f222bdc3890af50e961c183a48af30e242bc457d871215f224fc387093d12861c384a086070bb4181403b802a00ea01cc015007100de00a8036862b006c18a431380360c4a188c01b06210e8e1c183a2874f0e0c1d344a3870e128a05cc01701711866167861894db0e3c5364041803a01021ddc38b0775030600f80c0833300840cc45918722164225bc38f096d163e1c8858e89770e3c25d44b5871e12d225cc38f0971164e1c88592808700740214afb83e62bea526c38f14992d9e1da806494b312a426c46498c92014a329c00314b2194a5b2c78116c711742f54a6f845a08ac0bb86228573181c2d082010c0a168408b820914de0ae25b0c0a112c9187e30f80028d4f1a9c3bf878c8d571b0c35546a58f161a9208cc07f02312d7e253861493bb10644ee4b5d89520ecc20a84d496b7088c10a806496b3038c1394b5792ca2d5634c897d8f1625f25a9c09b129d25d601e897496a3028c333c0e30c43000c3108666969f0ed426b46dd86a215e436e87790e9d1a2624584028ccb1de4332868901c600040dc4b4d88961852561cac3046d0df61bd837d03a92d2e2f5896704792d2600f8021048d2c162548618957f2afc2f5473b8f161cec27d4a5191062c1234eca510d392d1e2c08612968b05e43ee4a31851e28c25a1c49d093226ca5a0c541158d2cfe30b8b2e8cdb19b4029432189820c841fb466d8c861ddc3364b3d8b12184a59dc5690b492ce61c7838b09b92cde2b784fc966b174c2f546db8db61b12537ca6f00a519263a986489667088414a82ea94a329444fc4b31889a09ea597c8891126124c4434975876e25d24b7c55d0b651d9e3c5876712dd2cb628985830b692cae2c085550b652ca61478b27838209e2592c94b04712c8e11c8683034d0f3e1e784f096430ef41ea4b1f8f92001a581c5d316052c762da85b706f614d41af4b1b8896100a1b8c0b107f50b1e1ba837106810b1616382c500c92c661798340962f0084011850e962b12a42014b1385aa0b5c032448986ae1222588c391071616d24f4c28504f51be637c89e90bdd2c3e2f585bf07a52c361de83fc9617)) (q (ReplayFast.packedGroup 6 0x85a69ac5d10a22147418d4d33882e2c52698c9351286183266bc17719ad048e09180c09a5f283c11c4d2d8d961b7a695c173193130360bc8c0c8c9b13f427d81890c992dd6540872916e9193632683109a530c1c1ef4d2788e60eb426f4b6789b2137c2568b669a4b119c25384d89a470f0c1e2893e9a430ff41ff83c50c46126e36f849b0c51347e05b80b5129d25be11183b112dd25764ae85ee80f301e45bd4d1d8df61a8c5c24d1b8b16184a68cc9470f0617ba68bca55133b26742d04cdd8a9205e4539869f126a24ec38486b90f02337268ac56909f5344e4a387830bd134462e484930c0931162f4899d0b3d2a262a481790bd2259c11a43cf88ba17ac3c089c10dea1dec17c8a89158e342c1e9854f0a8e170c2dd83c1079e1b94622817b0c55260e1eb8983019d343e1d9842d09bd3436137808d0cd709b4137852f01c619ac3724d0b877e116467c85ea9a13105c52c4d07933616924dfc45d137e179a379c2ef05e20bb443186f31509341636a86f699ff117467f4d038da61e02680c8650a2e21c255ac2f91569258622e896099ff1764099820712ba17aa67ec20714e933ee2b485ac937f26fc3c04cf98f021bd41e94cf78766105426f4cf591920c5c4804ce3998e338a679c48b15ed041e156810705c533c61c984de999f077c6674cef83d6078c0d34ced845e19c2083c10704dd33ae0f186dc99d306340d44ce78b021842672c1790479338e67089b302520acc1714ce183fe0ac41704cdf938e191266ec2070b42331c2f485ef05d20b842ea85d708c204a40f689b299b7278c66cc30102f613c266ac2290d821a8c6268c51198e259411a8645012e027466a4cd78c8a33560b8861e841f1914029861f0d2a083c6524cd38172034264bcc9704d933462a385e8999f014c34a820e999b0d443a64ccb8aea181a664c7cb117226ca663c205198b04bc1744cc390320a6c42b4cc192b6198a65fc035065532f62b686068dc31b842314cbb821e09ba65cc035065932de230854d0bcd32d61c18387098132ce17882ed07a5314e5fc8c53136532c61648a2a995f04bc3144cad98f20b9a655c4a912b22c4c30b4ca9805205ec0d64ca78b7e17842f183690dc932960d681590355328e29881b8994304cc1744c9f805e32760c681aa993701341bf4c09981206aa64cc54b0a8613a4372862b078202641eb4c978462188a398c731074532562728752992723b41af4c119822213a648c99709b2122c3044c8f855e323610382e099171b1c31448d791ae0d7a644c2a10fb5321e5a28234990b05e45394c83980a15644524c81875a136a63fc55b0abe31f6472835e98f70ecc26d4c798552184a63bc48b0c2131d6103884498e71dd436f4c7182e613b2637c22b045a05dc6374ae585522b92637c62317c931b6017812f01a531ae0ac818c974f169c5d383a10c8931a611883c10ce1319e36082e088cb0da42324c6588aa1312631c017002a0342630c3830712169262fc36506c60f6a62ec20103d207b40d384e90b41316e10085a50b4e07ac27481a698b31b94315822f12f9315e1c1838709911c46352827286d30f541b483d688cb189c388846498ab19d40c64c5385e20bb41eb4c5182520ab41714c4d83fe0aac1704c238bbe313461180cc989f04a408a80cc8ca7194c05c4c238bbe04546114c4d821604343044c4b87120e1c3024c4985e225f2623c5df092e308a622c173079e25f25d3c5a70b420e645d34c438bbe0ad42b886068c8f30ac32384f098830f044be464785fe1c2a27bc4f70c8e20f261fc82f06bd30f60508bec98770abc5dd4b7382fa13c2323c7ff0bea0a8441044f796e623f43fd8891124a13dc3238c39849e21da61bcbd9186b262417146478142095445489650d3e251c3238b9b11a1191e490851d0ba202844b286a10c6a2a0434f822911d622f43e9841b085a242448983bd0266309c5478b8f07aa2fbc06980b7016a116c0ff80290342068c322861f0e1606d432344f7849e13da591c85b0536207227bc8910ff623ac3e988fd10ee028411482551152081c4b28bef0d321a7c49a8133025204bc37e8633128e1c2435c82e1055e0aac31686eb0eae13da2bec1ab1812033a27bc929122602840bc8adf171a30ac59180c711a213c421682ff09b20e8c24584a90b4a24242be84f7149530ce33b818c98630a8442c4c2f852e2162616c4c90b36182a615c54309d930a605880cc984f0efc22a83d4984b15b42a185a098470adc3044c2185e60dfa60fc29d10b130762e489069837266c2d04c1389c6274a5b9cb73182530664e482349827304c4274c178b42305615485690c25304e2fa8c1185422042607c20702660ba45edc6b9126a25ca36dc6db06052dce5b98bda981b13c439c87370d4618d411c85c3150903b607680fc98031a7c4a38b9896e730045b94c0b926a08f2604c1850162091a603c2551089301644d835e9807223428e887e980305e45da8a72930b29cc4c28a8697db25941578bec97ff0a842ad881897fb17c45fdc54117ed2fe600b8015019d2fde0bc84ec97eb05e44cf4bf38d0606b25f8c2a10be92fbe34d896497db27241714bc3978610225bacb7501992fae35b89970c152fa6150880497cf1b2c3ba8311047213ec377869e97cb0ac4159862897c706741744be1977a19fa5dfcbbf0655) (ReplayFast.packedGroup 6 0x61c1028d1e95632ac411e4daf925a221412d87e3111a377443f803504aa21ec3d3887d110217442088423110e22246cf81331bb60aa40ff820505c636bc0bc86b9016e24d46f086289b3f24b4442888d1bba21fc12a887b026617f43d480351bb607fc1028de30a22222c18d81791b3e221c2088409080602c424580d10cb6197449a8725047a13144e8c09513a1367e09987a71102197c18785cb016e29c431682e30eae1adc35c895313c613ec6cf84ec9bc7095443d892d110a377443f80351bb608140ff81330bfa1e9c43e88810ba21044443817913fa222c32f80b714e218a417186b9126a378611e82351bbf02743ba4ddd884e28826edc25510f604cc12a887b1bb305e45524dd79106108c6938d25168e0d7a6eac25510f62cfc448825904b620943f18a19840e286443f803515c1374632286290c3e373e3ba8097046d2b862a4817915c22b7a50cc92d110a373c4448259104a095443d8b3f1122358450c888a9b9f095443d8259104a081c12d87e3167e224409982e91afb1ae44f18c038a922fda4f6c45d15d924b6601888d1b9e2cfc4488549125a21fc20d8433085a221c3f188891b66117437c492d967e2244601888d0a92373c17c89ed083e105c3f18889014224b42df89be93db300c4468b3f1122373c44383bd125a222421887e31ada357a496c2f9063e15241e5845d13da24b2601cd7d1b9e2cfc4488c0315db028457687870f021a8c37a8ac295db028451b85eb170a16fc5764c039806028459f88910f4e21f4440845908c2374443f82f91baa1bec37a86a30f0208f411b817d0b821dd42f485470dbd375659f889113c20f6c443845d082e22226e9c77512f9300e28f8c029b9f373c2e84dd1967e224422e8ae71111373e12d87e304b2300e4128b3f112205e4539869f128e13b45cd8549180537360bc84f31486344a6e5c179034d283e507823c9b8f1c2c6e386bb05c6372615882b31365371e2e487010e7e0ffc05b85050aee19126e2c2f307cd370e59f8547112136d62e987210e5a1c8c4cb86c112b636d46884dc1861e172c2804dbd8a8a36f26dfc2030f2e26cc6dec5d50bd136ee2b8856d136536e611e8a6f046d36de2e986590cb619744cb895b0d7618146daca550a5a338a6d9c3bd01422b2a4d0c9a10bd536c635182349b5f04cc6a1c2e314f603425d4cb3f1122224c2e98d430efb1df42f54329911204cc44985d31b5e221401a88830f4e21f4440809507c60f94402845306ea11bc17985eb17860d7c3c387810f0a0c3429586c10da61ca41948ce1198e2ea42624daf88ba02842f58b750f093416682832e9b5b152455d4dab81422c1a4f3c9e71a992bce5798a549b53179c3be84c09433152450c4da786aa112c6944a8d82662a326d2cbe505c5368e1f184530bd536862f485eb0c5a115c1b685470dc9346668c84ec9b3f14b42bd465f806a0c3c2e587a710fa220409980d10cb2196c32f86fd12a6256c36a8af907fa0ffc19685bf092a12fc1ca839d111e13ec4d98b3f0a5a179c4484d9d830e06241ce830f0f4e21f44408d9f026600d468f8d9d06561b6431b80d3013a35dc4474d9f8fc6096c4474d9d830e06241ce87a710fa220417e8d1e9af3152452a4a19885a081c50c89c11af1286635d87810eba16842d385690ade0e4c44985ef08a6137c30981271431065e0cb82469aaf355c1ff4d9b873613226ccc55f0bf135ee6bd896a9347268c2644d97863a106c18d4d95911210ac20887e3165e04cc2644d9384160ba26c8c2e71a7e168a683c2b10ae2080c683860a9b13176c6c44d8f877a0fda4d8c9b10e59363617e87749b1704d41744d898bba26ca4f8c6d9012a27c26c3c49317222db417b832698cf319c3c94d8588da0f8a5f4c73b0e5d26160508984967f2cfc44688430ab62fa42f94d5d8a3a35726c1c6110c26122c15484c91b03268c1734b3f967e357a6bfc39b0b4935ee4e482369ac3109c5544d5d886617426a5c37b0be92cfe6ae898b04aa21ec1038d61111235ec12785d110be096c3f181331a9621fc5c08427110e22141de80a110862fa42fa845307aa1bec37b86f50d821c243928d750b421314154856909162cfa6bdcd7b1afb096c3f14d7b84aa21ec1038d61111204cc6a5887f0a2e222c6a485a10ad215bc4498613055235d435c89e31af313b40bc8d77849e217a6a5c133040e0e6c6a54d7582660b9a377c4530be9067e37f870313c61b5437784f10656067c2804d7389f61d0c39f87050f1e0fdc2df8d109ae30fdc4a186fe9adf108c2e84d6d85f230326b5c9c9170935a649a8b849ac335746b085f49acf0bcc1ef4d658aae0d7a6b1c7390d0e2e32606c0a11819358623e88049abb35744024d5f84b220926aec2a11085356e69f85a09ab30fec5bb80cc9aaf1c143a14d558d760b7a6a9c4750be9354629d86129a9f1b543934d4d840e2e326a5c5a71a9334fc17449b5936a0f8a6a3c9ff060d35161aa83069a2b34543084aa5954a0ba26a1c88908222cbc2624d41825a0b8a4bfcacb12fe08da575c13315d50b9617285a71a7f1c2435e4b1d85c627245b041f78822100a0fac1f503ee184a005c09d133e0ba40058b1c838f07c40e34d3d813a34bc069865b126a250c11c8d3b80222a1269cc17d047134be005800d1a5d34de51c8752838f05a40e34217844a))) (q (q (ReplayFast.packedGroup 6 0x16dc1a581fd1521387e5108e1f0811250637d873907ae25042784e1f94660c6a688c55d0aaa324a5c9c46d0be12dfe2ad885c891301642444567805e2e4a1b1c03116fd0c8622e85d30bd61dec4cb8d110dfa0ef42e4849307ee1e0437a83d30f0a1ca41908a2703da292c0898389002e131426080710c521b2c18983630c861b9c2b783a48ac315841ab856698b30bb462c42b998960ae26dfc20b1b7d1226011848897270e845c94de598ae379270ec2ed1c3d36ee2e48e1c9a5f0e246dd448d870e123268fc0171a3d2d9e0518d2e89370e1c24d4b43870e2d0a59ccb3916cd26362e4898c97230e1c5c8461b85da186a69bc28f1a6d348e1788d229993238c6644e41833613da13bc28504ed27a63cd89e8808314740204d35804634d2685c5d71a152db600d8b6c94c3298463fc55718fd38fe426835e9c7b23a41af4d978046365a18ec02306390c6e011831a9c770b8417482ab026a18a271cc207034d38de34182349c6b25f43974b7f873a04c41968b7f01a126be04a89ae9c67155c2f94b7385fa2dca718c8f106bd38be2a48dcc8913164418d83b509ba13540a4848896230ee426e84d500fe2c426d4cc131231361e13c81bf13a535166a2883d08da11fc2708c3e9a8b0e6c2e985490bce36a43c087830f0a125c36987090e52167c265856d0ae204c46c34ba5863e10446a28ba507bd35162088bc31a8a0f7a716c01f0046102218cc023063138ae14985f89a0b34141e94e298926366a713c4850bed369e0fb8da7178538962b78d729c470e7409a84ca9c4333444404e1f85ee0bf449f4e1d8926289c2df83f69c37174c3024e19859e184a268c2a11089133e26884cf01090b96099839b05c931de37e895309f60ffc2b48c769c2f10043084b0f9286256c5874e1582de344a496c3e507c60bcc229892c936b26d41f24e13823a1dfa689c5491a26380a708c53b0b21383e18783269c1b06d42994e0b8b8e254c2e989b30c52151c2b985330cee14140ae818a8aef171c15885770c0d2bce2e98af29c13152468b4e078a921cd47014e058a9e1b921b8c48b06e1380e2a484ec9c03125c3044dff8b3614ca4a7c13505ba09b40ad81dd129d37f60998a86823b0474060402b813a00ac06949a5881a26926fdc9c109d937e667a87f311ea35b441a480f901e0d7a6fbc5d30b92152460d856d0ae217a46d6877b072e0e7c4cb8b430c1137d639f878f0e861c142e483f70b7e18126b9c30f0b92124c6b94d29881a11d46944a6591d229926f9c72b000d25de14d89769be305e41168097047133462ea8cd09bdf150449e4ded976e0f7a6f5c9af09e1186e30d86c5060537a627884ed06d60c0a6f3c475140f0f8c1ef809505e6281a6f2c1e10996131403981170c51378e33b862895ab0b8c0588ad49bb705e41064dd782ea188a6eac17909e5371e24285590bf1370e0a3813b00c936de20784029b6b0ecc2da488f8652223a531cb2d1b3e298a6d7c06b00da169a6cfc5830c2204943094a119422181a6cec6a31ba1365620883e28e6b1cd452a49f792b6250c22e89f71595362e57b898912d535de351817504691e5e105854d0f2d357e22b845f0e152e4e0988209172603424e8c23713a217aa443c8870d711a263448af680f704cc22e84c4808310b41d98349008201ec03e8d0f09ba112c58849b98c1226e42624d278a8e05cc49f4c1b9836181a68ac0cf17bf026404f861e975311644d94b9d8b4e2e741974b3f8a922b1a597c0a913592be65d1856f18352bce5d1856f0a92306a559c95b0cfd290e2758bdf064d1ea62eb8af90f5217aa50cc2f908ba24b655985ee910f256c6bc48838a9a17ba440c5eb0bd20db443fc4570dbd0f3e0bc82f914860f3a43ec2051b151ea64ad86fe891b125424689b28f4f122c68a43299aee357c59f889104aa21ec12d87e306522864446465f85663742194cb3f1122095443d87a91126174c496888504b61f8c3d3887d11020ca428885d10822108c443888902662ea422b845f1b6a36541c9865f0a8216dc2d681fd0ad20ba44c48d108cbf174c53a8a5503fa1dec2da89970ad23442194c92d110a096c3f18ddd10fe00d459f889104aa21ec3d488930f4e21f4440888b0b8e220c4448133065210445d48887165e115c22f830f1b6a36dc6ca80d11b3a0e746e38dc315e61402194c92d110a377443f825b0fc6220c444825510f604cc4458035167e22443d487a710fa22046ec81ff040a05e4558809d0652221c187865f1bb6347c1158234910724b44428ddd10fe096c3f18423110600d40bc880508462ac404a89ac9107049c693880508ee34a23d4c92d110a096c3f187a904b220944418887082217446ea888d1bba144418d8d9e91070964412825510f6096c3f18b3f11222864441812704b22094496888504b61f8c12a887b111a36bc6ee85110b9e21fc6f1888a9107375412c8825125a221412d87e30f5222346ee8daf0a22173c18d8883110e367e2048403048a12a46cf8888910722346d78511111624b4442825b0fc6377443f825510f6220c3d488051bc604cc4448dd708ee1ef45894de3806a05e42e5830f0bfa1e9c43e88811562025404e8ddb046a1dd43a88de30e861a1439b84fb09da14b4677857a9bc71b5c4d7832a9bb7172c34c86a10d3e254c540863309f6140406881ad19de) (ReplayFast.packedGroup 6 0x21342e3899911da2ebc170888f0d72278c1a9406386fa00242b78207055e223c03188ed06b216842a085f3052221321acc2af111e018c476875b13c621341a9c29117f617ca031c37d001215bc1038e0880b7174c3ac875b132e256c302843f0bd5003669f85a480130df410388af0f6a0e0402d85d31c5e15245708a8915760024006877500da2f9202dc35906b60d4c476800905520abc447880f06fa16543dc806300b60d6c1a9829304f217cc35a8562801305e41be8207115e1ed417086b90d7624d45518235047a2b7c6e5822b045a26ec004861f0ae231521bec8e906fa096c3f6437d91d20df447288af0f6a0e041c583910b5a16cc28f85110a3a07f441788e1118600d41c688db0b960c3c127886902f206b433e867f0d0a1bf44a9893513c61b5c28084fb1be22fdc2788b73065a06240c386230a5a0d9c6918e1d0ea20fdc24c857a871b23a42e7838c9453114c503438f94de29ca1c6c38d071e100a504c47d1c55257e2068402929319b4440437d91d20df4426462f82d606621bec37d11ca0d6463f8d110a8218bc478c24f10d118be0fd82768b1f0abc171437d905e096447442e582f22fdc4a48944858305e451f8bf684ef0e441c7861111e1084e21684170631075e27180d683a3044c06640d7851e00140df8e65058228a40b18e7f01ad05fe47c88730fee27b4487416396b615740ea40d7851e39940df8a2902fe1dc4160836106ae059c17280050b1e035c0b1818103a2075c12781fd0a82247c49385d315f224620b1c28f0426058c2a081d503fa09dc45188ab15e6229213bc54911c61f2c45c88f910e6257c2a384590dbe0b8435c8935046a08f4051877484270a3c0b78e7b03a207f45048d7d1cd9058e2f28e6102c618bc491887303f71cd45fb40d7857a035a0b1c8a31c06229206bc1bf051e3994002821303a206040b182c103aa0dcc1be82e503f609dc6e180850206035c0574a0983fa2d6c73a42c185822822736c28f02de0744109817910c135f67358d7d15e621e2735c17910e113ce0bd830109e5399e34381aa9333174c4cc8c8c9acb028422e85e70f0e1e0435186f51589263e2e4886c82cf39940df82c1051e263c7378166931f0a3c0df8e65131e39b24f2c9e517ed263e14782c1037e39947358d65124a150473381fd12420a3c61c81bf02f213b44e0875d09c6246c3b8898f125139fe1548a389cfb35b44694e779966026c30f4e7181421fe2737cd651a2139ae0df8e65051e059a619cc3317c9399e41e8a2902fd257e49185d312be0b82172c4e3051e0b9451c42118ade38220bfc00502fe086c10842e59cd6399c1728e631cde39f473b4e6b9cca0a3c002817f043607bc7358e709cfb28f441d4e7b907205e44394e79923e15244924e7785520b3c73b462f8c5e3232701ce03115635f443c4e77924e246448f89251c07174c5d1878d13c6380a730c83d1072381c41f42e585ca109c7304e75907220fc5798836954f0d2c1a1851706390b961728423154d35f66be8c8c85cb0b942158aa69ce721cc10388229cdf06fc147827904fe047c732800505822d6c3b042e5851e0b9451c4e69906a081c48742e5851e39940df82e502cf059c0eb42e59cde0014738811f16b607bc032821b037e084c0fe82a91ce6399c160828f0a821dc427182e51cd239d427280950ee60d7a73ace7505c21ae435d895b0cba39dc52a883d11a237f43fd4e7791a620fc6fe87fc9ceb1f0c45a88dd11922454489890f1bee2402739c4111cc139c60df828f04fd0b9648087f1120a231c172889e9cdf39940df828f1cdb059c0e84e6585823992735c11f00c939a645088a5112e22ac71288a29ccf0b0414784830bf235962af8d649ccb0134504476183aa15743b04e63830225da730c2c1154e396c5044e5f90e62e8c43840f587be03d41f24aa7837e0a3c4da8aa707be03d413f4aa7837e0a3c183837702ce2a9a279c54909e5397611e899f127604b409a81330d761e043f387950fd61ff43ee8ce11bbd396e182848107bd352e6a585f295b716e42f4403380662b6a51bc93512b628dc11b42c1851e039c1604e5981420f525c5c0991715165e2ee848f0c0a165c26049e58ade279272bc5b506e616ba72ac93b0f022952729c5810c2d394630481ed0c09393e098802f01a1393602987549c97250c5624e4981ce09ea723c53904f1387e32486570171264e20481f7003e29344c982808ed71dac2ec88851c3e213a722c54f08be17ba70fc2a91c3d1dae0bc82a9116223543dd8a030d72328466381ff109e391449d878119a217a42f5854f08ae20444d982ad0ed62212722c179055225144428e1f90221dae147876b04f1377e2e98cd114aa17ac2a78a9388ae26ca501c93512b608f411a8ddf1c4119b60bb81710c4504de33681368e4f2a5c54944cd98721744288851f107a147418d88d11c3e05e405e87fb1ada23f420182551c8a091445485ab0e4e251c27882f307be1334225861317851c9e1c9848b0e4e280c04a83e308a6133448981330985391612d85d10a3e20f4288851d0636234470f82450ff635b447e8403006a05e41198e45140618cc4a381ad17ee13c40fe854105e616cc1f283df0a76112c649848101553916201809507ca0f8c40e8375089611dc6498d511785390e0bc8633128e2fdc278854105e6)) (q (ReplayFast.packedGroup 6 0x17242dd85bd1066104420d8cf710611a6e34d8b8484ef09dc56545198b8e14642bf8de299ef33dc41545198b9215fc6678b830a320964418882b0b7616f467bcd1d115d14662bf85c71bc615fc28c8259146620e228cc5c70afe378c28c857f04b233dc23b87fe99ef09642e3857f0b92333c69f851908a615fc2e3882d10521e6c6a288348a33171c2bf8de31c56171c2bf85c9199e365469f831f012a33dc2de85d10a3220f42a48e55046d38ae2e3857f1bc6171c2e4857f199e0f7c2fe8d3f063e0c1c1aa8bc30a12174269fcd3f1bc7096441b4d3f84b2230c4154d298a32145c4154ccf84b220ca107ce4f01a204ac1074b09903627c64ec888e8aff15fc6884109806a16f411c86a10d3e2a043198b8f019e034c0d681a90212333a4e7c5bd07be273c1f1457f961215fc4f882550b92227c0bc8a6f08a6338e2de8b03960608d2537c4110b7a36541ef89cf812a0bcc4e749f1961215fc2e485c719ea27c412a889f14de22924f8c57f161227c42e485c719ea338c18f8255113e22a4450841108ea33de69483de93e309542fe85c90afe2c242e38cf519c60e6c25e889f115205e44f88ba58906201a4f8c5bd174a27c46ca4cf584aa228a671cd611833095444b4bfb92b627425dcc5bd1b612c962de81790a922c92584cbb904aa2c225dccb090afe17242e388a3113e22746b68b83112d2ed60bc85bb0b7a02846b6823911a22324350863515952c6e60c88cc961321641198a3d0afe229c47d8b09124a0a5c47d85bb0b7a028411c86a10c6a3964229869f128e2c245e2892493b300240eb89d2811b023407189d901712c262dd80a10b7a2e1435086351596244449d87810bca1724483857f114e295459a881b08a6052c73c8d6d19ee233a2bfc57f0186066c16d88e9846609a2341c2351276281c3c083588aff23a42bf84230d0624ec4b846838afe1a0c3c08b3515f3114c571c179140d23a62bf868311d217242dc85bd1202104454bc179046a281c548c93b08a62c222bfca9111d215fc6b688f48aff2a5c54880350d0616f40bc88f11ada08d44a588d50f7622c447c8b0b127615042a3854f0a2207f435d8ce30b5e16dc21e857f075a235a54bca910b8e35b447b4a918d0623a42e38a91121a232c57488f1122d2a4634188e90b9217f42de817911e208d449d86bb0f022954668854f152224043e188b511ba232467a8ce3083610f45e14a91966a172454888b30f7e236448288c719c6377422c88f295232e2446d4a09862e010246dc4e313a91a0e47485c90b8e16f45718a09124a242448d8b1b099a2484103817911b608e4341869f11a218cc4a383170a2e2ee456f48db812a028446d4a0995c634442e385c914122a442de8179176a08e2548c09501422be2504c8e90336172406185bd152e34fc51983df141223d473480a11bf205e46b6823911921a7c28b83470c662a42504ca970b9223a469f8de307be28cc5c18a088d0716f411c86831a9928262e385bd02f2380c5fd88c5014208e4405869f1276251c35d84ed191e1504504888e9c0705e401a8d6d11f2081c5854de39466172448282070ba2145c0bc88c7006a2c2a69fcd3f1bc52a5e4748a971c0634fe20b8d3e9c0717246f1c901084610b46d5c8f31ada231a54bc2f30b9228cc6d589050ba2145c0bc84f1118e2a5c6a64dab85e616f46d580a102f2273a6d5ca3305e623a46be8b831a5223e44628207006a05e45f08ade9a5327fc6944d7d89c61d7a688c5c71b5130d65728c8c95c723a42e485bb0b7a114c5718b1b1a22244423a8c3511f5344647485c91a22240469fc411083623d46b688c89a23114c2dd85bd0846105c4798c3581422bba58dc9251226105c4844ae38b8e2b8c58d891b103a11ec23584e1192530a626689209637114c23c846908ea11f42e38b1b12322dae2708e3c9637174458d8b6b10152fee2e88bfb11962ba448b4bfb9466145c4664b1b806a2fec5198b1b040e30666b688f897f736ac47b4b1b9616066c3b64b0b8b7a38dc0d64ae391d2066c2e485c70bfa030c48689011222244c5198e69161600d45718815090624046fc8bc295c7112c2388407179202c45714b0b91d2172448085c7121a17f467a8b1b1785264e38d899292e316f44b848e982f223a257cc9031b2a23da579c5b9134217ac300896291d304cc4748a3a94df10445194a3f909e31fc2f94a3b8b7a306417448f18b7216f454448e991e223a24d8c8fb1036120c49248f1826616f411a86a112761ca435d896b0c0223b62628365099123a6102820703fe04cc2e485bd046a1a8449d8a810e521aec6318c5712d60acc3008be50c86132432a86e7074a2a1c01a809719a5239647e881d090211bc64948e1890611b423f880e91b724246ca88fc9187138c2078b0b13f522be17c8a8480130024474489b826630d452d400d801a0b9a004c259001121a614885f8909b0a442f9482f8cee2f923f6c1751ba11ee61058cc48f6b04d46c9475998521012004c009105d1d4618783f68d6b110c3cb4685840637421c8c54915b50e360dc827287170d944d9418d9bc606321c0c66d0eea026c11b4009801223a21bec133040e26c46cd435b84522a221acc453166907360e682408013002447842779476179a031c881012e19b2004c00904aa226a004c2770012018c1be82070ade) (ReplayFast.packedGroup 6 0x30442de8b850d3e251c3508a81014217442ca852507de075c2dd8aef08a6305c3ac8bb700c6244a5dbc93b0d761a7c3848207176d1d662548d0909aa049c19a875880c7165425e8062982f05e427685410be238ba608c5bd11fa0b042a08c110be52ede2f88541182d2a4e1f785b90b7a144428b8b1b15120fd2537c54112e317c427fc4531cb10fd670185bb0b7a231446880a1170a05e434f8aef128e114c5d943ef84b213fc0eb85bd07de173c2088427063230641fa8af9006a05e411a869f0c66251c0d484ed030a143c2c189710a922a5a4b8c1d709fe0fbc2088af90b9e109c18c8c1907ea00d40bc85bd046a1a7c31981a9030a143c2c18b0b04aa2a4c45243ef89fe0fd427f83ef15f2075c2de8a6f152e377418d8c19080612a412a897111321eac0bc8109046a025434f83e5128e2eda5fdc245081129be2de8a6f0a920b02537c3ef09fe2be412a88a902f22e945374b6988fe301257cc255113e172c45143ef8ba213fc28883ef152f095445243ef8ba2145c27a84ff0b7216f460c83f5151205e41f785bd046a1a7c4a38a9695b70a5c4c54a9784aa25c45b488a8952722a4403867318e925c612a88a087eb095441343ef873616f401a8971026204ac0bc823516161a841008a810dae1ca453b832f16da0bcc1fa83ef019e130404a845307c125c601a85bd02f208d458586a10412080454086d70e52034453b8d9b07ea04545b644ff84b22a5c21384230822173c56d84ff03ae16e42de89711d063a447408035026605e411a8a3b0d421a7c49d894b040a07fc5408729128e1aec3c0854f0a8e318c0688c5709e20b8c2f582ed02262a4a4b8c233063216e474688e311721f2c41c890f120a233409980351cf625c45018a3b1276252c32d820503fe1e042a7854701a217ac05b845719912a5e12c8adb09fe075c57c8e7f1bba0c6c54b8e830812100c5fd80b1091612a432d8723106a04cc06684c51cfb025473e4a97952e13fa548c5b90b7a05e45484a978b7216f454b4e919196172c4634e7f846616e42de8e7b1d0e2a4611a8a9114dd2be62e88adb09fe08cc2dc85bd0a2220e473d823512761e0457c85ea95b7096473f8427084613fc2ca81d70b7223c4415876f106a2b6c099839b0f0e3114360856918f20b8a73fc4ff0b2a16f4478876f1cfd2fee2dc85bd17f5305634f893b0e121aec2d28c1505c12fee49a8bfa9d1f11b467b4e87922e172c4824af5848a2bd2741c8370b9620ca740c90d0b9624026a2c47519ed13fe12c84fe991704cc4d182e289ff13fc0eb8e8f1d02322c2e784110846109c18c890f1202172c746890c9917075c11985bd1916030c34f893b128e1aec7488ddd1466351418d86130552091417184091d06156c7434e91921e39ec5b4cb6912793a3e4908ddd1d16173c20889090632172c48d8e8d93fa160c121850e9d17174426685111c5f38bc4844e81826613fc0eb85bd191608cc350869f12761ca44a386bb05c60aa430a848b098a114c2f885411d023a262ad859d09d93a1e42885cb10a93a0673d84ec9917322c11a4d458ba237742d485f10906351227fc2590b7a13fc11a8c8b02f220f2717c5cb1235322e2ce86730ed913fe27f85950796075c34f893b0c66251c38486bb1d021f4c475883d1c5e081c6638c8d02f232a46e581291a9a37a40f48c8a9d033a047418541182e081c4108e858ce61ffa60bcc1705c13a0e2f8893d09062f22740c59505d20b8c7348207055224f44108b5f0aae157c61f46c382f2353227fc1330b2a16f427f823504b21db42ce86731c5e20f2339c2a1135116760bc882089ff04cc1e581d70d321a8434f893b12a61ca44a387090d760ba4171820704060aa474085d104b220f430986150ad2122c2ce859f09d613b41cc839b002205d46948303106e1b142e586c30ce60c440c584fe8b3b15042ce85f108a6131a740c42704b220ac4d38d9a8d3724ec34d4e7f95b61e1c3518237012a24b273ec4531b291a6e3c0866280c7018c41e89ed1061018e06182330b7216f4099869b02fe27b410388d50f7622c453a8ca11476151435c893512b6018c11b469b924223f4103869a9ceb223c737c0090e8139b666889b29c5f38bc49041d78a32075c42e4e5584b220fa0ebc25903ad393e15084830bf20f7c2af830683af095428c883f1c9e24a440f8519115623bc45f87d703ae395448e85cb121639b447f8cdd1ada248c57488d29cdb11dc0bc8a6e9cab146472a8423085a39f447f4e558ba2144472a41d78a32075a6d0cdbd18a5075e3ec89151cca368444740098012075a06bc00901ad058e00481628ec300243b041678012059a531c00914c5370e0048dc2842f002410b4cab801232aa55bc009156d0d7e004835e858b0024162411980120462589c009162528b60048a2c96b700245ad421980120862518c00914610afe00482be80cb00240324931801224c2732c00903ae001a6d0c1330a3223bc45f87d70b7216f40bc8945140628ec34c893b0d7207fc10286a50f02041c6d04e5591e2248a727c519107e393c150881e9c9f16f471bc5f30a820b02717c20702f228ea715c00903ae270a3a9c00903ae1d4a592c0a11649351e0508a8e9a8b02ac4da4d3f8522216228cc5191a21347604a8a0b103533de6a383de8a33096428c457f8c6a22ba28cc5190afe)))) (q (q (q (ReplayFast.packedGroup 6 0x29dc0d884f507d604cc03187cf1176239c08485190b7216f40c985cd0dda0fe404e80971c4218ac19ccd770f0d06c609980630f9e22ec47383cb021216f448385cb1232064c1f985150b06143c18c831f07f2025404e8097092a08d40b78859043a06c419c8ad8892b16e434f893b128e1e0471086c70c4605d46f443f98b7a08dc350893b15021aec56a80cc87e7018c48381330f9e22ec47385b90b7a247c28d88cf07360fcc1fc809d012e08d40ba8dad0722188c101820b0f0a18a439484951b35146e031891f0212172c48c81930bca04cc45d88e70b7216f428d8e79072229d43c381fd0406082c3518637046e08d404e816f02ea06c468f897a94ef018c5da8924934b018c609497f93620f8a474c40f1cb50426084806310750426474894905920424474897f00c608cc51e89a493df28ac48349a580c6206c0a5806317721ce4601891f166621624bfc10911d22524031892512fe32c4483497f80c6172c48c82c913de2d7c2c48e3d08f22e524a4c0630a32249a2cfc475081a273a294cdbd129113e61d284c0844f12041af420f82ae001a084c0631222042447480a100c616ec2de820f12fe2492107cb0708a62e52084c06312221f3c47388e905b608cc47d8227134a233c01a84f9147a042404e80970a32018c49387cf1176239c16d85bd046a2c2c350869f150218cc0d4818503be083c05882c9048d13e603188e9122223ec11389a515b608cc467839b0b2a00d451e8e790a5213b439c873713821a1c36b875d035229dc2cf8185061a13e42b4850f12312b6e0318adb185f26a440d4adb80c630ba4d2c8e90a32018c49382c911f6103c71689a51906247c2de89ef15f218542c083b7058212bc71e8541060a2164025837f0902206a4d2c40f00c608cc2de8d1d147a08e434f894709da2b6c42c422780c623a448389a500c6146449389070b9624646418227123d320e03188f11249269628c8063124e23a42e5891913de162461785f51a9611b471e40f98952103423a89a50bea136407c80aa98eb2cac71e4c1987260cb260bc8fb12320c6c2e58c11920e257e254895e97fb138c7168006976f22942a98c82976b206c33988589767120c40b4b259c9238f2474c0c300c623a213bc45d04ed2be658986150c2612cc54bc58700c92a4e53c88d087eb0fd44694a799ada23f2537c8d30a4620fa1fac3f5107d28be47a847d102125e648a847d103d25c6171875994061ae22bfc9df1091159623885258aae30fa27fc69f0a8229e21f9c5bd046e1a845408729019a0fcc6cd448d9c5621121fcc39b02661a8449d87290d761e042658d9b19421ed46de845f040612321facd6d11fd018e12c806287df2044199c84f0542352c2f985f50aae075e238835e80c7018c2e783ef0b7616f40eb833310623a0c5c28b810d4215fc415433383ae095403185cf07de0ccc44e8af9170235b460c433383ae018c2e783330bca0fd44f684ff14de2e1c5da43f587de16f44b88179170e08d43ac88f48667075c03185250666105c2168a6e866716ec29285bd170a1a7c4a380a115de114c1998bb5145e0b02199c41b182d075e12a80630b9e0fbc0eb85bb0b7a0fd4413882d10622e14350893b0c6a1aec457882b085a20d4099848910723a342c189fd06660aa42da81fd05bd0fd612a80630b7616f44bc80a1170a2bbc350869f08a618d44a383f51ada05e444b842d11422b2c5d988a887eb25e403185bb014216f45c2893b0d761a7c31986990dfa2bbc2e783ef03ae030c1fa85e508ba2c945498e8d0b060c3401182131bf20fac0bc8bb5066616b42da81fd195a184424583f90162031c0d2818509c2091c16b84b516b60d542b24a93818608cc0bf842d16350fd603185cf07de075c5498213085a3a341fa4a938b7616f44bc80a100c62bbc2298b850d3e251c49d86bb1526173c0eb8a971226243c2f8855b10a52a5e05085bd170a16ec49d86bb0d3e251c5778453046604cc54b8e8d0b062edc1998e1706312ede2c185b503fa32b254bc9211cf62eca549c06307de16541038ca1152610b41fa4a9397fa244a4bcc25500c6173c1f781d70b7a22740bc823512761aec4bc88f111f23a3410988f502661dac17149798b7a0fbc0bc823512761aec12a889d00c6173c0eb80c312f223e4746858313fa008c109861105520b5447a8401026610dc16f81fd14c525e62de83ef02f208d449d86bb04aa22740318595040e0fd4650842d11e925c647b85cb11e513fe20d842d1d01018e2e883ef0b7616f412a8063113a209c5c286a10d3e18d44a38d6d02f2225c276851d0a822a5c47889711151018e2e883ef03ae16ec2dc85bd00c620b44188b850d4224ec31a8781115e34a44158e830a3a20e4244883509522c5419a84d508a613fc2f5883c89ff11f43ff44898b7a2e1449d86bb0d422a0405085bb02662bac5478d3d05c61ed4174811303c225e2031c5d107de075c06182331526018c2f288f109fe122418d8a6f162a2ed2537cd6d1d2112262f2851d02fe3a1c58a8023095228ac3088489162513fe2de88f90a3a05e418d823509fe1d6649d81330ed61aec17144ff91ee23d42e58b1511e5018e2dd85bd00c614945c286a10d3e18d44a387591d1613fc2f885411d111d662de8b850d4218d42dd892114de0b02292c3ef1821018e2e88a9307de) (ReplayFast.packedGroup 6 0x195e2398e3c898f00e460984c6891301a40d5403984b200e216fc55706bd00e6087803905be1222285c4171a6a2c5216fc50b082e12a403185bd170e096c51587dd0fca2c541548d3506360cd43fb84dd040e2d14093823513920b7a285c41709522e1c308850b162912260318657021e00e412d87ed11e212223f6c25b00c62d143f648f18a222ba418c8e8c8fdb018c2de82350d3e251c28b87e9173213b46f787ee8a2f145c573403980721fb4478825b00c616e42de87dd0fe61fec5a28235152224ec5b287ee91e3018c2de825b0fba0b042a085f300c632243ef47ed80c6195e12d87f10b961fd201cc0630dda043c01c85110a2e23c201cc03900c616f45c085d104b610445a286570fd100e63f680390a2e144408788f184b6018c2de87dd0fe61fdc5a287e9046a081c1cd8c14807300e43f6c0630ddb096c3f246b3825a253a34bc03d00c900e601c810e8c7326742f4448980c61f7424487fa8073018c12d80390fee160c4fe8e8d1b3e2c5c16a831900ca298c11187de8073018c12d87f30fba17442de820700721fa41cd8c15190d00e603187dd040e1e543f585bb0b7a0c7c21387ef168a08d451d8b0b0d3e24ec096813516ce18cc35d80391b96323431c81e90c8518962dd892a821f018c08782590b3f095c3fc410f80c608cc2de810f124e1fe441d85c70b92246448386250832167c4928a3d19c608d4229869f128e1a5c4e788fa8d2f018c3fc84191732297446741a585c22b940d2459f80c61fe449385c9120e106405e85c7123208cc2de8a3d046a1a7c4a3859f11f62e644fd88ce8b3f249c2e4859f120d189608789270b92241c453883b00c61fe43e788bb11ce244431289250d66104c47d845d0d2d1ace03187f9046628f4671845d0d2a23ea34bcce3166a2c1c5798787013604b409a86c10cda3384314469588a60f8c347c0a71035189608789270b92241c2e389191076018c3fc82330b7a28f411a869f128e18944de8413119e2e6447d4625920e297446784f105e60be447d83df08da11fc5b5416786362a52087c16700c616f412d87dd0ffa043c3fd85c90fe22e0c3f48b45046a2a44312416782ce018c2de825b0ffa043c2e487f117061fa45a2859f0caf08d4312cc010fdd122647887f682cf018c2de825b0ffa043c2e487f117061fa40b38a3308221fbc5a2848882cf018c08787fd0b921fc45c187e90fca1fcc3ee85bd0fee081c5a282350d3e24ec38486bb02cd17b667c8b348a333344675448985f229020b3cd7f0bfe3232087c7fd0b8e1fd2084c1670e9503e62af8e2680c7043c28c8063134a249c26384a9021216ec2dc85bd01f2249424488fb170a1a8449d86350f0222bc1c888cf123e105429083b309aa114c2f685410b6e087442c4489891203e403189a50fa2043c28c8927098e12a408483cb081a305c2038625017e161c29083b300ca2c4423384d48913018c07c8925134a1f440878519124e131c25481090b7616f432b88fb170a1a8449d86350f0222bc1c888cf123e1484244465781f2018c4d287d1021e146449384c7095204241e5840d182e101c05f8625042e14846da462580c6249408785bd123e39e41c887870f021a8c4e0823709d602541798add103503e603189a50fa2043c28c8927098e12a406182330b7616f407c8a2b11f60b545898b850d4218d445788cf082a0ed426e89311035125629589b28913185c49b8b128877155c71e42259afa24320d8c7ed0469043e0848063021e0944453410f80c6269426383eb129206c447d80a1122216e42de8b85160e1a6435084550d4a2a046a3822505520b3c447826f011b043c046422580c624440d888fb0b7a25244d28b850d422a046a380b1098e030c112831b08750896031810913da24943e888e703360c7c244891f15f208941db85210c2a12542db45cd82ce274a242c471090a38f228dca15102d131e48385cb123106c60d88251021112562578a64881f115c3b4422788de089a1f9c2cf048d0e361a0820d860a0d7a0d8c9490212066c03185b90b7a239c45d87cf114e24440998a7703620fac1f98595071a233c207809d012e125411a81750006189431186950cae38843c386c10c6e328417181e10419125603188e711761f3c488894903620fac467840f012e04cc084819b0b721a8449d8a810d761e0465082e30bd217ac0f0836d08ae388466886550dca1a5c106c20d009e00c4669440f826614642dc85bd046e198434c86a1127600c43528a810d761e040668ca105c617a42f5811303c20db422b8a71136602342978272871b165403181b107d604cc3e788bb11ce04240cd85b90b7a0e3404a809d012e206c24a893b046a05d400186230d2a38843c387850d821ca465082e3055207841068073081e23a41f1845308de131c71e848b1ca5125620785b90f02368a1c6c1330212066c28c85b90b7a08dc34c86a112761a9454086bb0f02328417185e90bd6388466881e106da115c32a86e50d1e1a5c359820d009e01ac15d80cb01720234000838c87e7018c1f989191292229c4888a770bca04cc3e788bb11ce16e448f8495012a027404b851b119e0e6c2e6845f08ae39e46898175159a31122e6c5b90efa2a6228dc063036217942078e791259125603185e50b7216f411b893b0f020fe673c85e887e7252403188a71222)) (q (ReplayFast.packedGroup 6 0x59c483879315f907c627a8acb103500f601e88a682cf08a436086a30d56298c171403d849a13d40b38493077a00f4058824507f61c043c7832117b2249441d88751036223c61882751292233a01ec81b02ce09341e584f507fe239c45d87cf107629dc43a8077111e00f419081f1124909d647388bb0f9e01dc4478321124a28340738e25123e371c71e80fb9652216203bcbd90f261b04351858f19c22e545888944807b0f2c53b87d1059a0b2c032814301b600f403b807d119e03ec71280e704ea247c3b0885882cf241c126816710e9073e2478c6482cf206c1ff833b152a059a0cac6e30d51059e1ff8167017a2bcc27a80bd00c218bc123416787fe13d40b3834b01b202f41268409003a2b3419b871b032a091c15481ef03f22b5c2ce848b149a12dc22580fd01fe073c2d88e7b0ade13ec4ca860a86970ffc27a8167017a0f2c06d81270272050c204802300ca001c0ca82470596101c24584b706aa0c2c1a5839309921cb4360858f111d2bce0928406959b02f41ff8409003a0cdc38d8195048e07bc0fc82cb1076223c56c85b5123d2a561868a9486770ffc27a8167159a0cec54a4acd87fe02f412680db024e04e40a184090046019438d8195048e0b2c41d888f147a2b0e4e4858e87ff095c1ff4a158c3e19d40c5488583be14121ffc24d15e60ffc43088a71156209c45088a3083e10cc215889f112e32c444e43ff87fe096c488442996aa251220ec2a113bd0ffe57983ff10ea21e44388823083e10cc215886d10ca21ac24983bd061e0fdc209c86b05f2067a1ffcaf3083a0ffc4938929083e10ac48588ff077a117440f8413111e17641148980882730d442e43ff95860ffc20f842b142a20c4408884f1476223c5ec87930d821a8c3558884825b174c2498b3513421ea43c2812d026a1ca44d9839509810ffe21488e711761f3c48c883b11f6249446784130ba6241c6b98493061e15cc40d8acb111e2f643c9878d0f221a8c4ad8705128a25944408bb507fd2b2e42c80d713a52b0e12d88e711761f3c48c883b124a174c190845d137a2cd4467877b0f0e1e043c289970d821bd43948577172a388c04586450c5205c40bb866d1cee0f04565441d883a262e12d8926883b2bcc20e883b106e107c219842b106620ac4188493077a0c3c1fb86ff0e02278c3c782f9158e2f642788541111e21342ce441d95e610744c58ac2931326242c74ac3903610ac408498b9036107c219880b1316204a560cbed111d262e1e58817061e2dac5de86fe8e9324d44a18ac2886b277c40c441d95e610744c58a150e92223c2ef82af04522f643c986c10d461aac2c7826f024e037421a842b166510d621485e5086a26c461880a701fd1d26214874905262c5250ac907085623ca4c5c41d0796285421989bd11ce22ec3e78a771316223c2ef82af04522b324c5caf30866252642c89190fa228c44a4891f040e262a50ac3cb04b610d220ecaf31976223c15785df083e1074467841311f60c6c05e8a151582182250aca150f1932ee20f8859083e27623a4c42b109e035c3a4498b93162792658c30f16d6285437f4cad80ce28c2643c2ef05e222cc24983f69907177c114897c986b035c3a34c1d80d204da34bc5df0452163c6268107026e0abc03782e083e31a5c0f8416982d207c260bc01700360ffa34bc29302d1007600e8696982b15645ea4169848e05a413c4bbd9006204450a880a83e3091c13c81f103312ee666f81b8976b021c3364ba1840a2f925cdc85300121d7a5cac2b31a812dae2498d8e96cf0e145d04b658fb2224c732885c96c7265c37e82ef1b7622ca5a9c01700362c343df4b33910a20c258bc84f147700243a4488591aa22c43dd88850452177c157858f128a259413782e102ee28ea58ac9a90869298e4a2896505c205dc5314b1196a62592585c12d09892c1e14d885895e7096c6094a0f82f20be45074ae785422172572c28f10b52b7672886dd0c092b6e5de878c95b3323c4e4c9c912892b564828acf97b6323a566cbd90f261b0435186ab0b1e0b844b289450136028c35947538ea6216a548c4e1038d29de47d832118622492045c5d308ba17ac3c386a30ef6265c11a823d011608ac051861f0c4619145f2849715ed298e04d86b28ec732ec6864601826616e422e89610c0226822ffc1330072208c4398e7316f217fc3b14a5d91fe17244794a41983a249a4c7c039131e21e201bc32b149200da51dc0890d6528564f18b9a93e713841af418d803206324cec3b71659018e04a8abe8073018c4ce87f904a600e24e7c9cf10b1277656785e8939f276440d49a589ba0cd418d499d84aa00e24bdc9230b9224124bac54913e6300a4a7c9150b92240239acc030a921cd249bc9290b922422495c8590aba155471e48f1895e18423f6c485103515963ff85651041131e16f8852821f16e45b1403980c600e43fc82570072229c03187f9021e131c05e88f11256249441d8233147a018c3fc85b90b7a08d449d87810fda17aa495c83b00c61fe405e87d1046616f451e82c1046a24ac2a0869f123e251c57c89371732206c03187f9119e24ac48f88591293088c0a18974926f018c3fc87d111f6104c5c989cf08fe001c2728e3c925716f411a869f127618cc35d8c351c71020e2d680830b5d23c64ee89108fdb117447d84130d29) (ReplayFast.packedGroup 6 0x22641ea8b8b0b8616fc3048607092e201c599887b04de291c07181e713ae1912599c2931c6d28ee1498bc48ed7181c6698608811700f465d8a3b01161fbc47a88fd1666303c3b588fc99f308b44be463f8ba604cc6f0823d0c7e2f9404e8cc7040a00bc35b86b90d7a29d44cb895b166a220422f852d008a181425f8074977b081c0bb8ca114ea1ae42a2893512b622046e7866c973724ec5de4b338ba6235445887bb12d6362c35b86b9091e265c49a895b0c0e295459a852d06da1b7c6f086df02ea05f41c0c7690eea025c6bd408b947632ec1c0808b1666244c67c8815055e2e6c1944cf999f230c26afc5d30d6e1ae44cb8a370c0e11842b9817d18e533e63e188b511ba2df464241d99462088c0ec4b7d8ba61a6449d89970d761e0430382e319c2331c52a8b35025219141b6852d08b21c2a599ccbb14760e04045803d19f227b440e89ed10b627b41548133187a34dc19440298052034a045c03d0fe61fec59982b30562096422e8b350f0e1b043ca87e70fd61f7443e808a9667117459a87850e521e1c360877b132e174c3ca87eb15ee181c24b8b3303360b8403981e30d212cce22e8b350ef6265c57b84970f0a1ca43c386c10f2a1f9c3f587dd19c201cc0454381947632ec59982b305622df41c0891304b21f0c45a88dd0b2a20d47348d579a3a05c40bb8d2914aa1e1c36086a3198e3742694c0a10a9a151463986b9198e37444d9893b08b21e0459a4c73926a28dc11b845918e534762e980a114e6267c49d812f0f022cd465b8dbd17512df665d8a3b16660acc1588381014227b445e87d311d62df4686c25910792df609982071942267c00586b90d7605c449a865d171e37421c0c03d0fd61f9c3ca87f30ff6117459a87870d8209643ee87b50117022c0bb8380966728ec65d803d166633e401e8b3312262df4618c25910692df63e188b511ba3372599c7f30ff6117459a87870d82323466b4a3b997600f408487ef11ea04cc51d88f916660ca42ef82af0452163c35b86b90d4a265c49a8a470c0e079c29888b10f7625944a2817502fa025c5be4b339666277c4274b338522213a51dc10914762042579cafd15e528ee084803d0fde32ec51d83291666303e12c88309667303c47a4a3b9666042451d46db8bba13c4276854b0db52cce4278109997600f408487f31666214c14882a111120abc6184b3382122ccc48789df10a52cce0848cbb16660aa4157832910a6344c40a4b33807a04243f980a10f8622d446e8cbb18622e6c4448b61163a177c11486990d4204bc09486a5132e18d41378c430c1211143168b330e3e127c17f89e098632f2417186b9126a29cc12c81791069042665d8109026630f41948c3119630a4414988009863343415981090266028401e86ef0e921ae432d872305d230c46584435886a2002689c0f900122ca450680e71be53436084803d19f304cc05082e31af61adc35c86bb0b82170c115822d132e24d44a1865d144e18245428a73186a30c454784970022194a675c2ff07b5338e22d83990995337e6978b33162a080c25f8d9099a7125c697410999a600f46448cd3197600f408487e319be277c3fb4cdf99be09645a24cdf95b2335e12c87dc821300f43ed803d0212334e01e87de8ca336244d98d2f0ca1333649a8e4a997723ec65d803d12221fe44f68924997700f43fc891111f604cc61e888f1976114c511881a9623196432e89970d761c945884cbb807a1fe448888fb014204cc3e787490d72196c3918b9512d60ba4658ca8f098a37942498655017232561168134989f313c24f4c658cda1dd411a41098bca0422522c497148930d617882ed11622a143f34c31802e1eec6a3879496cb2d9440f46a78d4e291a616cb9b10292c2e64a88e4880b10144794995892e2c2a09ac09b132901ce09a82e700e6132a5f5c0a31a712f664a2878917b12f5e1c483870c152ef63c08dde823f09e408f827e976f0ddc2b14bb59cc6274a5b4c2930bea17cc2388bb6966734bc6c48606962b182c30485dd1a5d2c4661682e68bf70a842fd411f823e03aa57ec56f040e124c24b82e7001a1adc1cd83a112a61932579c2070ade2fac1734ad794ee2104566c9df10e52b2e42b800913a92a564388a3310e529de14f8bd694c700244e64a4d9b8e17d42f984710aa62f521c0c5d308ba17ac3c386c119c21a8c3148381011526561e08aee92ff059c447494985fe33342a84761840e36046cd471b9cde208234bc5d3196e34ba06ac071026d01be03780d4830306044e946958a622e4206dcd5f0c89003e11e823509e213b4115822d001e036a347c5d9085100f612d803d124d140e6268cd6807b095c01e44b7928a1a6449d86a50d761a5a214c2290851101e2e0894c87ff2bc4281434b95720c3c6ab433b85222102198c2e30d6e1ae44cb8935148a08d201ec25b00790b361038bae85971a8c1f28095047909d62368b68807b00f46d441f190aa035e06b8b1e807b00f4488416793b2216201ec03d114d02f64b2887a807b00f447d81f10d1e223c47d84f507fe09d449280bd120e059c5ec427591f617944bf41678f1a256c34a8b3481b70dac30d40bd817a102418d840707c60f942258331096e046c06d40d580e6132203bc8e1102100f6453803d01aa09341ff88e711761f3c41d887503e2223c2ef82af00ee))) (q (q (ReplayFast.packedGroup 6 0x641ff81aa80c7174c55082b30562081c2b78d171596081c2b78d170ba62a8415882b315e60aa45b48b29051e15342a287a500c61ae44ad85eb08b232b46e440638ade081c68b85d315420ac41598b6915e615342a2812b05d2331c0938dc9087a11641df8bd508f60134031810296d3081c42088470f3e212c5654765840e15bc68b854d0a8a174c55087e10f2a1f9c3f5805b0d721af44ad87090bd6169422c8dc90dbe01c40368b691549016e1038d170a9a151409584bd05d22b1403880690b4a1d943ad805b0d0e1b7c0d68b6982ee19b404d8b1896672bb423080a11a620bec58c465f904620dc41c856f107a174c41688290f3617f43b78e611a2e29540be81750416080c3bd8787132e1a8c32f8ba29633256c6de8c7295fb21cc05085d31172238c3e58e7b047a24ec4a58b7d0d761e042a3854f05620acc66385eb08b23322579c20710061e6440688091332345c15882b3159734740bb81711a512b161038ce1191a0ba41598136905f20bc0c54aa1840e2eb253fc4790be129962fa85f308d2299253ec2ef09f51d461de8750949b11642f54a39830221621ccc12f0c8904ae0958911025617f416d83cb01160c96127886e825717f416d83cb01160c9443a85fd05b60f2c04583250256068e12c882282570b6c2fe83cb01160c940d18877100629dc19285fd05b60f2c04581a310ee00f43f0812b1472200c0cd813310ce218c3d18a4d10e639cc6ba86b70d761af41cc89970cba1c24229845508b600a42fc854102e6309452b8bb119be18ac51dc099016629fa51cc2af10be0cec15482af10be210451c89cc864b093c34a824f0346249460f812b1542093c53e816f0346249412080950dde28ec192896a95430abc44781a30552093c4928859051a361a190c72918ad068e19085fd05b60f2c04585d3007a1f844b082db0bfa0f2c045832110ea0c842fe82db0796022c15982b110ce00f43f0812b04b2068c41143218ba629f44b08a7d02560acc158824f11ce092c41d81a3826611741908b350f0e1e0436086370dea331c6508b8b034626e40684a7d8bfa0b6c01e8a63849e1fe23a9c753103926e600b8e1e88cb0abc732888e825717f416d83cb0255083e56588188053027c014412b8256022c232824f041d1df6004874a841f26e401e87e104b221dc22e85d30efa208c43b845d166a1e1c3c086370dea2e2c10786c1198d083e03d849305620acc43388630f461e945f286450caa02e4547820f17bd26e601e88770ba625843f0488594c6200a232c08b10ea092c2b384648ed71c6c412456790b20abc5844465807a04ac3fc883b08ca04cc3e7896b0d6e1ae435d86bf132e250c4ad8aa30e522f5c0e788bb124a247c2e9845d0c0e179c5c584cb0ad214b42a0839306ce16cc1a886e503fa1d546548cef034e15e40c3862a88cb20ec09987cf040e22ec4928d750ba6117435b86b9137222144cb895b091e32dc3b543db88ca2b22095c12b17a2159a192c6bf0e5204cc1ed8324947704cc5c7820514f9159e095824f0acd1c6e38d87fe910b082c1d08aa087b7125c4ca89b90e46250c56443258996073c35b86b90d76265c4a1865d18c62f5c06983db1592317c17683248d2b092c41d43a582ae274a192c3250ed60e922b3c567103519460f188848acf2164242c5f51c6612121d2c3a50dd21b9c38586430bb6332a095c08b0256208c12c808b10e904ae0458bcd011604ac401439981160e64437412b8d2a04ac0cd808b10de219c43187a3149a39cc4398a3b08a6116c22a8ac505520abc15982b10652344c2fc85411c8e09e40d981c7048e02c42b38ba70ca21d6a562c873033639cc09988670f4635d45bc86b70d76219437e899715462bcc4388d01158a069c0c2850f0ad2003425f860a958b0c3418b8b6b10d928ee045886f02561a54526839905520abc19486eb9a2621021ccc873033639cc099886710c61e8c6ba8b790d6e1ae435f8865132e250c39481cf099613141c983990742124c57e876b10da21c468085bf08360c5c58c83d28d2b00f427cc19b04d104ae045812b007a093c3f0412b807a1fe2045c08b113a04ac27c45978a462e0227cc03d11421f944f688a887ab18b45c886eb09f104ae095808b166504ae045812b056f209c12c88a6826b288c403412b811604ac45283d50bca00f4450889d0fca02843d58899100e165c43d8229056a0adc11c86a1150218d43948b8f114e18b431486eb0caa04d4229845b0fca2e3c4528e41024e2a1c44b83a5173e1324249889e826b028409a8b210172227c0678b9f1781165e095808b16d104ae04588a70d2a00f404587e5113a2284539869f128e1a84540812b100e115422983d501421eac44a8899171e28ec43d82b5056e191c322412b81160f5444e88a70d2a00f43f288a10142333432d8b8f0f1a1d6c391867f0f56225444c8d6d181a225c18082ff18ba04ac37d86f70d46251c11c8c2b0eea13b42cb86de8257229c05087ab112a22646138ac516421a8434f889f128e106c3238b75025619121eac08b07aa2cce599808b114d18f631e86ea966705e434a43d5811600f43f288a1113a229c53986990d421a944cb83d50d2b096441343d5950202843d58895171e0f54229845b100e288c43d85df0452291c304860703ce1a521eac0a115022e3c31a8c270f56) (ReplayFast.packedGroup 6 0xbe44f0830f0ea21bc4524849d1c150d26550823180b608c4574812a81b334d41d9842d0a3a0d041a480d906160b1c687423180c608c46b688c1115a1ec434bc17914e624ec5be86bb0f020ac4159899b198e33442308ba88d131dec3c389970d822bdc6638ce1093a18a20d2c035014229cc4c286a10d3e24ec16e8a810c661aec0d2423180c61a2412d82308d17174c318c5eb0c621e02118c5d3168a0be427887390d4608d42e182308d13096c3f44519870a0e241c3898c84631fac3f38795168a0be45078dcd1a16028c2a785470dbe13c43ba8e3480c7018c127882280c704ac02d8ae900b61694031851102562e1c127886d077a0c643d1886710ca200c01a88630a2213d42e9812b0b2a0f2c17c8d0b10821a24070885f07161a944cb8af70c0e12742b4850f030a1464118822f0cce05ec66d867f0351199e31186670d1609c40f38ca287e31b643c9832b07e22bda28cc5d30ce2260437186b90f1a11843c082e10a32181a344c2a9055e0ca41478b291c922f542ae83ad08f6180e026893280c71694061812b00b6018c209c42d1a6a01020b1c2a9055e0ca41478e4902c50ffe36086370d0e331c65286451a3e34520afc1f1102d018e18d85a500b6018c127886510e2210440188670f46218c095815f10da105c20983ff0651104e17c8d0b08260e2e01a86b70d9e1dec6638c5119c20cbc59a8cd10715104e4cb868887ff29a45fd816282bf0be401a886710c6174c1e583bd061e104c1958b0d0d9e1b643688953132e25f43608cdb157215dc0af8cc71a3d018e18d812b05520abc194824f10e2219401a884100c621b420b8a691006058e3d28b29051e2f541d6847b009a135426f84ab126206f40b1406385f20f2c187841306561d4436786030e75016e02d883d1242018c34b83ff0c411d960948cae87ff1a5c031805b107a0ffc4904647994a32721ffc8eb117a1f4c0bc82b305620aa4050820714e60ffc3b286990d3e1ce45f286450c66191c65485dd077e374a398cbe11a991a5e02d8c3880c7016c12d87fa80b7018c02d88da87ff1b044cc406990e622e447187cb107239ec539893b0d761e046638e6c80b7016c034824f10460ffc41688290f36174c3b78a550ef61e1c4cb86c10d46181c1718b8514e615c4094812f045619ee0be8dd087ff0acc158876f14aa1e1c36086a3170a29cc115822d02fa1ee44f440698ba6081c1ff80688c43323435c8935190901a6310806889e71e1c3c087830d0e1bd438481ab0892169a0c6cc1b05ce15c4094812f031a1a5c22c85e6872f081c35e87090b4e1ae44f18c7109e61aec55185d3183615c40c685e708b232dc2b6812b097a0e5c372870b0cf61ba464f83a2831b081c09584bd0f0e1e043c186c10d0e1bd44e0870905ce31c42d38129025e11240c681aa8e4f0bb427543978ba6081c60d85710ada00d417c8727173a05cc1cb839f0e62179c22c86df1366188c0948a3a8e631dec3c38781132e1b043698af705ce0cac5a1812916d91c9e3938d4c8c43016c031812b097a13d4244c549040e174c2f487870d820ba4663878113821bd434382b3056231c455d8449035600646194449802a032462f873080b7174c02d882d040e0ffa02dc05b154104de2e9877b0f0e265c360860715ee0b841718571021a082c09b405b80b601a2070c885108101a6103888705c1016e02d825b0f29016e15982b1040e018c09584bd0b4a016c230854d12ba04dc0348ae080b7096c3f384f514fa028c04d805b08b2122449a895b1b7a319436f405b825612f44dd82b3055e081c2e985eb0ef61e1c4ad86c10d0e122402d82e9077e180c0348449194a18840704a7d8fce174c27a8a7d08b2122449a8b1902ee08f2244c12b097a26ec15882070d7219fc244805b05d215b4034870b194a315253ec5eb0f0e1a8c5a2823c89131ae433f848905d126ee2e98ac50d72256c2f58dbd08b237222d2c24f036f096c3f0406380c620f43e988bd11d6248448d824f04b621dc0db87fa871f00d40d541b78ade081c0db82e1137635aa0dbc0a10ade081c15482b105661d945f2838f0d3e1c242d085a506ce36240db438f871e2e123b2c12f198e00bc35d865d1546302406541b7825612f4103856f01420ac415981b702e205dc53e8be4836f08f449a876480c7174c031879b105220b441c88370ade093c4118aa101422bcc5d187930f1a1b04351895b146e0b841718b61196e11641018129036d2bce2b785d3055e0ac41598af304162f941ec8b69036f1e5c1058645138e36fc385877b0f0e14cc35181b704562e121ecc0a108b20f645a54af395e62da62308aec95e70284579812f15fb0ba435c800b16312bce15982b11a3a15bc2e98be507b237242a28d1687b3028422c85eb0f0e1e0435186f5170a0f64565c0110ee92a8612d87dc80c7018c127825b15fa1fda53ec66d0eea37441e08b54834b2f3c0d2499b8142174c2f58a370f0e1ae44ccc6a3198e2e146378a7280c7174c127825b00c61f1c46f88b710e21fd4050899b16fa26646468a730ada1ae40bb895b196e31ca4cdc20705620acc6ab4063849e096c1038baf00c60ca2398c02f006a1cc23b2c67f0eb62e340d685a5005e1cc2031c5d3040e0ffc031876487ff312c4cd8c6080c7081c2b783ff00c60bb44318a7d1a621cf21ffc01b002a)) (q (ReplayFast.packedGroup 6 0x1dec3c387850a56153c4cb86c10e5201cc4ca857707a915b6157856c8b4b066c5a285fd063e169418d86648ceb00e402d87ef0cea1bae0cd8b45140d19d623b87da8ccb1fc42018bc30896281a2ffcab314a914c63f0803900b61fbc21184110b4a1fc2096c2b1061e35cc298857308be04b22d2c7f30fb6066c5a28bd90fbe15b63be87e28a630c3c6b987a90ae637240198a9b10f90656127819489132ed440d434f86da19aa145c01b00321402144c289051620021a3c5a510ea065612687f8821b181c3048579069e14c424f8a47077a065206ac0d50072016c3758675021a223c3e788e716c230f42ef82290d3204a43528997148e09bc62186070c1211140ac856d0cc90356244887504b2122443a805b0b8e21c42fe898f0f46219c43186eb021a1654739882301aa21bc09985ff1aea340443286b90d761af41a386be81ab122443a87b901a91bae33a82af111d064e0c982468ceb122433a803910ea096408686750072122406a880310ea0a4c50f886f0b8e21c42fe898f0b2a17fc432841b13f6091414986ea8ceb016c4e7464f84f2191e29f816d09cd122612784890d290d1e20d83171286278c32e8aa30e121ca40148ce3039e30943858675068e13ac69584f0868f0bcc1a38341004a0e4c62d8646891312241278c128913093c103891907222ebc44743db824e39021c8c24f139d0d0e08e819713d6091a06ac59501aa00e41a188750346165406a8343007221dc10383db111e0abc1c843db8686165406a803901c10e4617086b912b60e421a1c59501aa171c1278da8821b043401c834307b6096c43a43db849a0d0e086803914c61f820bbc01d068505c61df864e821b0f6c12b848907b604ac25e810d00b6223c41d87cf1176239c2ef824d10ea323c25b82290d6e1ae40b881770d4a265c49a826f0c120e640888b6e89131654244468f80721a3a096c5c902590f5665a83d4932700e45f349498822264a3d4c4570f5110a601c8428926728fc47e434b8b960d2a242c2a1090920be1498d128acb0dec2b240f9854203e23a8c5cb0ea1173600d8b668427084c69a453986f20c1a244c0d500b6179440d85cd10b10f6e02d87f88733026c1a9c22d046d04de00f80bf00c90436157805b139e223a06ac05b124a016c48f805b01aa0d4c09b839900b6174c3bd8787132e1b0457b860705c604342b880d8826f016c06a812b097a0e6447387cf026d035615982b106a6035402d82570ff203641ccce7914a9036647387cf117603643c34397825e082c173435381aa016c12fc24b10e906362df83da81ab016c492805b123e035402d883a8077027c01d80d081ab035412f82070ba6016c09584bd11761f3c4738e7906a60e5c0c6435391ce122206ac05b01aa20ea1a4c0151839035602d812b097a39e447387cf040e174c7048a55157615c43c386c105c20ba415980d485bf331c5d48b3484bf097c02d892484bf016c056891e842311842a785e6815b15bc704820701590736133825d0fc1062e3d28931095612940328bd5077211ec26f40d98d821a8c06c415982520e6206cca73170a05f40ba87751ba21d946c9405b84b2016a056c56f0a92174c52a8e07042231143bd820b04060e0c4a98997166e181c00c8159105d018e33b818a80b7018c095805b01b2073441180c30bca0f2c0568329187a049c51187fe815b02b441041cd8256016c0318a1d0ffd03660318aa0815b0a4442688870aae17d42348c3e80c704ac1a4805b01b2030c20985e500c602b419485df055e08a45b086990d3e05e43528c49128e2b6452388e3058214bc21484f1077e2522056c12b00b6018c06c8233069210b455480c3082602b473d8a730d3e251c1a940ad825608c440b812b0462081c4f28541109a2002031c05b02560d2406c80c308260f2c0318329025610b418f824f1475018e118833b0bea17cc6a5846900c614e408f80ad039903660958349085a0f2c12f80d90825097e02d812b069210b455482df0652097c0bc8ad91265097e194842d15520c7c12f8a3a85bf08c416f88011032205c42682070a8227921a9c35310ad24ce12d87f684bf097c166893284bf097c3fa4a3b90e60b342bf493384be1fda16fc231067617d42f98d4b08d20b7c29cc5630a72047a19dc28d067515fe68085d0869328ec095805b12660d240bc8a7312761aec53e88cd10162124150857e94fb323c1948231101528ee1a48d6d1265288e23e84f693cf0f2c58d89e70b3a1db423e8bf093970b3440b49bb95ae200a4cdc2311005266612788649267016c3dc812a910f11e46cc47b9849e1cee401860d88fa180e53b85f48693096c2d287e90256016c5a282f91396251419482310fb5018e4208063109908c623e8a2280c7157c2ab85f508d22f5202dc12b00b6096c209823100c6096c3fd883d07962a4a118cc3900c704ac02d806304620d24574882b15da116423080a1105a20a43cd85d30b2a04ac25e82f91a62196c3c6860309ea1cec545860d12761e04668862715ba1c64627473b8df61bd43518781170a29cc52a8cd1045608b40be87688c0720ac17c8d310f1a1b4437f86b915da116423084530ffe028441688290f36174c2ca812b079620dc18d857710421cec419841714d2180c17182e1025204bc348460385520abc1948b29187e15741d686028e77) (ReplayFast.packedGroup 6 0x166c24e8dd1003600541964999855e2656447868384b21e744108e650ed90e7e105839f1b5912ae21184ab111e08a4341498d84b220a24a4c389070e37d427d470f8c0a02fc6f1460584b220e22ffc2b10566174c01c8be500a637843aa86991276265c3c08a5519a2153c2bc8b430c09172612c879a8957096438d434d904239943ff434b807226520cfc0ad0ba601cc01c81cf02f20d2c0cf88c1115a1ec446388c91406124c35c8d8b198e33845ca85fe833f05e42e98073007200d40cf834d026625ac6c58d430d6e1ae41c3801716c6280a1a6c073079635f42e442f18cea223a0cfc073006a05e43128e070ba600e41e582a9055e0acc158888f033e13d40c18133154a081437584931342115c25587010316014c17782f1069a1d542bc898c8e03318c5bb8c1689570e0c1c281ba831705e401c870f1b91060e0bc8e07033608cc3e28853102a243c594828f001239241af81830315067e01a81790ba600e42e48133154a081437584931342115c0cf87010956237a0cfc2ef05da067c45b470182f200d40998aa5040a0ac4159862500721c043e389b30e1f18fc2a3894a8e03124c00c89ea8dd70ac415981790072236445987bf0bff2e6c31f45c98f8622d446e89010e0224321a5c0ad02f2073c211834b097514c60bc84bb864a202a1a5c1cf084602b40bc8e07069602fc25bc531140d0d2e0398179084612f41e584b702f2108c1a544b7864a1e64404880d0e02205a1a5c813064b11dc50341d9806a19743698dfd135e0caa056c0ad187106ee2648d4f0659068e12c882a815b02b412781a2815b02b44cc412d8266362c57f8d42815b02b40e7812d0822093c5fe887082c700244a4412d815a073c096824f10c504b603984bb0b9200d412787a5100621c4096816f02e621040b184e1017e21bc2498d8b05520abc447828f1c922f540c5c55d03b1058e43387a30336174c4398e730a9237dc55d8a55073e1e1c25b8e66825b219c3d185c9006a174c2ff8873017e21bc0998493154a362c4d081ff040a0acc22f84571bbe37243c085471bf502fe2118a32815b01cc0e7816302de02b4432884912ee202a056c073039e058c0b784f50636171c05685fd025a104420481f7142a38b405f824f108221cc5ad880308ee0f7c4e683070dd60d5c0dd818a825b01cc0e781630b8e1c3c25584bb064a0c3c2498d8b00320d2c096470f806a174c1e584bd0846093c431886710da0c3c401847713f617a42f584e90a9e0cac38786ce93f70c3c3c089fb0da6049c678832c93f71dec3c389530d822f8c6e0416389ea0c6c2fe8163142a27ec4cc4a158822369a4fdc0350ba6171c25584bb061e0c9409984931ae61ea45528d8b134215cc22f8019040a37241a5c2ed033f067c6434019802e00641a549eb8b8e04b44cac4931b1512ee127886c89570e2446c8d7311b9058e27a831b0b8e02b4211824f10ca210443984ab03ee122c401847702c60f7c57b82f315b512ae01a886710c612f41e585fd10da0c3c4018477095619e438786cf0ef60cb466883930dc2137c26a843d027a12ea387c5c70dfa254c2cf84fb0ae61b8233cc2f70a9e0d94521459f887e0f0c1fb44ab8ba6359c31841cf839e00e402d88fd181e00e402d81791c0e23e44628073006a22c43dd84ab11ee144433c807309c200e42fe82db011612f446a88b102f2189437d8e0711f2174c427870f1b9a2b6c2a085470dc210f421f88d70b3e1812387c81108a622c43dd84bd05e60bf44bf870f087a235a387c46312f61c3a4bfc3ad0aba326a33cc17916061a2c59a822b045a0bf43c380030d821a1c33c8ce119d112ae01c805b0f76235445888c50f1e114c0fd85470c4a17f416d808b02f2381c47c80350ba612f437d87011b56105c370843f095637844bd869f128e2dca255c8d50f7600e42fe82db011625fc093876509be13640ed83b9095627124bfcaa517420cc24bdc0391bc21dd45aa478f82f2174c581868b166a08ac11682fd0ef61e1c30f8623132e1b042bb8cc702b23692380c1790c4a1bec0fd854700720c3c4bd86e1087e0fdc38387010d821a8c3c78cc71bc22f9457b497b82f21a2c01c8b03166a08ac116877b1c3a1bf424c83f68df7170c4a68b030a8e1104370462585ee153c6e641cf84b225fc039897b0b76093c43587a310c6219c43b8865104621bc01a82f908ba04cc3128d050df61bdc37a83950c6e251c3928dfd00522e6427581cf0132349a4bfc97f0bfa25ec2e3824f131e2e24438497b80b625ea4bfc97b01aa093c439497b849e21aa2ffc5490bfe35323bec5fd14ba03544bd465788ce195a375c539060e0ddc0e9459f875a33ea25bc2b1186501ce039859f00e612dc41d46758bbe10a225bc19500e621d40bc80390bfa0b6c3fc803d097a239c3e7881b096e25fa292cd8507d227fc292893c8ccb1a640938c908b4b08145dc456d845200e43bd87810d4a254c4cb897d138209b46e08577078a2dcc0ae8a1480e7096c039453188ee2062039c19500e50f5628f85d080e7335c3f0853100e61fec01c805b0fde0f5424187da87ab00e402d86eb0fdd01ce29887e100e61f6c0cd803900b61fbc5a28a07090211bc4f940738cea00e402d87ef0fea1e543f387f30fb6174c0cd8039168a02b43ef85a50ada281c229848108de2c0c2f5835f15a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30da1ddc47508461adc35d89970cba1824069848b012a13541f483ad060d0b9e23a842305ce1adc35d89970cba1824069848b012a136426a83e906de02041dd4325929e016c47a42f18efa016c47c402b85e200ac65885f30bea154c470402b85e2093c1928a25101620642fe898f087e0fc44168829104620cc41a849302660e6c5888d9b1a0e00ac390872d0e461bf44cb86c113c6289c30582e7072e16fc2cc84ed07f605d468f43f18bfa263c103803507e2120c2fc8541095612ec094812f026624043e188b502f22b7c33e867f1546265c4f1875d1baa30ac2d082f70ae22d0c58a44bb806a081c0bc8a9e895721b4437849302661d821f8c20717920b9c35f872907e221b4714886e887f0a4c19d83f10ffd0bc62fe824f05e10e0600c8073055e223c12c8381086b093c17685fd08510e7e71684831c9e0a4c00385f9073e0f7a214c4111a8a174450a850906350fc61038035179237621cfc4e5176d0bb62fe82db073e00e4045805b05d90e7e43580d510820cec566438b864a20d21c0c2a9018617f4127898f00b60e2c462838110150e2e061838b07020e7c40984930ffe0df46588434870320bc1c0439f864a20521c5c5fd05e3263c178438189060a4c50685f904f2047472381c7048d0c962118d4485e3016c2fe82db10d6022c176c2311021097e5d185770d2102665438029013218aa047c6370d0e15f2046c459077e2afa00cc08d0336006449288e70f9e22ec03982f104be223a046c019119e01cc41d8035011a244409989250ba6239c45d82f1111e0abc047896b1a860fac35b86b90d761a944cb895b0cba388452a8b351bfa19542a78457010e1d8c52280b8811b006403988bb0f9e239c49282f1111e02340cd825f84be0abc2e9803903b208a42c78c5105c204bc0f185491c0e080c52a817d02ea36743c341e38d22078c0ee86a70c0d04561de85d30d6e1ae43528997128633b457b860713c2127404c809f0ccd0236178888f097a006449288cf1076023403985d311ce22ec43a8a3d1ada189437d8428811b006442c808d091223ea047c8e70f9e01cc2fe8907148200d415785d305c6350c35b86b9132e256c57b8cd1166a10fc1f68ced05d9023600c82f1111e0abc492807310b2233c01a84bd0ba6239c3e788bb05f2206c685829b07161a944cb811507020fac0478127025204bc19285bd0b7609bc2f680dd011a114c07f809513050c962e98af70c0e127c38b87190d96192418a8575064a189a047c2e31a861ae4046895b19b609bc1088cd1011e08bc49f438180e60064467892511ce0be43e788bb1a160e2c4cb83cb006a0abc2e980c30bfa241c5208439077a2bdc30385ed0916127422984610702049c26b8393065e1b6436886c113c6256c6708a4f05bd0e0615782e31a861b041f8411585f2342c01a85d30b8e2ad42bb8af70a9e151c385871502b20b8c6a186c107e2045424f434f851e2ca4592432585ee153c1958d030bd10bc600c89ce85db00d41718d430d8202d470e83f08597190c37383a683b308a401c85d30d6e312411482af0072174c35b86b90d4a265c49a895b04de2bdc4b28a5513f204442228097069d073e01c808a83071b043518cc702c72f9405fcde10cda025c6dc40ad90d6263c02d401980323434056801900e6073c0bc80bf122604cc561812d8ea6223a05fc81d08ee108c5714019839e02b400c8411025a073c056801902c602fc20885d30072060c304848b03ee2ff418d41838ba61e4c3c686a312b62744114899482c702fc157888f08221a0c096ca0708a61a2c59a82f305961e1a05fc5d300e605e40b180bf025a230445687b10a322322096c5fd02c602fc50a831b00e6104401a8d7d007204b205fc179082212ec0bc84110ba600e405f8c4b101a2b6c23b8d66817f01cc0bc81a30c4a12f41e580bf0df60bc20b1c179082238b42e98073007217f415782b30562223c1768a15061a058c46088ad0f62232450186b90c7e331c5cd416380720c8415882b3055210440bc81a3006a17f40c1813303b22a943c082051bbe1e7c0b1879885db0abc44780730a6205e40d180bf1096399440641a385da28a434540bf82f2381c10780bf064a1e6440b8a290f1d067e2ae85b68033067c056839f034601cc01c801902fa05d419084ab0b3605d40be85d3007222cc3df890112d6362c35c848f12b629547108cd1070112ae03980390642333c4c684aa8643174c62588dd0f2204cc19044ab85620acc2e98039186204cc24987011342117c22b84ab19a2151c3c3878514ea1a8c394806f1ba112ae36f8dc90eea188c01880970cc100660398019095622cc1a588b48957174c255856d0b370d2c618456d8ba61efc480851994061ae44b5401980e6174c255898d003112ae01c8c4b11b214643c985c31b6100667038039199e0064618813309261c042ff812f0ba6280c249839d13e9006666784ab0f86124c00c44ab999e30c418785d3007204cc50184931ae61ea439188ed099215cc1ce8dc8873f067c05681cf0346333c01c8073095605f40ba8999073e1c3c187894900e605f40ba839f0e1e0c3c4c685c9097a174c01c83cb0d06223c114856d14aa17ac668854f1a461b8433886ff0b3d0e7e2e980390a920e7c52a877b0f0e1e044cb86c10d461b4c4e08bd70c0e182417087270ae2) (ReplayFast.packedGroup 6 0x1e6c41488330ede181452a877b0f0e1ffc4cb86c10d460ac457b860705c60e5c24e85710eca37840ba867a85631e74232882080a7174c03987350f96238c107888f055e07644b98cc719c2314434c893b00a6265c3c087550c0e33442bc4289801a01cc0618289051b104c216824f0776197c39a8e7b096d0a26127838b085201cc00680c308260cec17840ad801a02b42cb800d056202b412782db0512106c01583db1bba0a340398cb1111e0abc2ef84ab12d61adc35c8997126a30ec16680390c12122c201831712e620da166c8c310e10a3600680ad0836093c14640ad84b202b2159c019111d02b600680ad084e174400680ad084e093c14682b100e6147415988330032223c1488820856701cc658888f003210fa146c28910de1744144883502f20ac4006851d121e2b64658888e815b0a24146808b8bfa0b6c4c7808b0bfa02b2146c289056601cc158828d053e223c00c8812856717f419242b184b20ac20c1c0390ba61dec4cb8c4b0f0e1a8c41a89010f8622d40c184ba85630a2416682b1122620f4039813302f22b0c24742b1851201cc24b82cd0796148c158882d086a25ac0ec82b2886b0abc159c435111d0ac6006842700e604cc2e981791586223c28c82b3056225ac35c86bb1406197463142b390960a3c40642b185620acc2e981790a320d64147879f1406060c35c8787198e377a1acc1790f32060c503878706b1148e41a88b511ba05e40fd854f10a6205437d828f0d1e223a28cc809051e211a284c6b910f90b360068289059a093c4378873173e21b40398019073e223a24bc2890bfa0b6c0e7828900e6093c223c86b10de21dc300805a885317f447e893700b50b3612c82890b2a003403984971ac210a4223883d12360b342474429851216540068073092e3584213831f073e223c2848519053610a228cca3b1045142616d824f0549125e06a88fd11ea20c42e9854919f90a26006842d0a321424006842d092e0a2401c805b00e608cc06184131cf6379c47c4509801a10b428485198a461742284c00d085a125c5548cb1111e10a415089cb0ffd125e12c8496890b08a42e980390a92198c3bd86a5132e12144a644bb817e1a2224bc00d00e6030c20982890466125c49088b90f96238c41c8e7b0ba6083c44782af045207644b98b03198e33846288699127618b4352878104de295466884431c09125e00680730186104c1448447107a05e456c848f911e2b9440e444780e600e42e98447111e0abc1148735105a1e6c3b781d90cc6314417083970ef6080c32286a5132e25344e38485948e181c0ba8ca2888f1cd421ac7ff051e208219dc5d30072016c45888d50f76198c3c38c0f0d82060c6464289801a093c1448ae910e50a260068289049e10b412c8595001a0c7c4118a3b0676223a214c855059a2082144c2890777003403980c3077621cc12c8412877721dc12c85d30cc61e1c36085950f4a39cc170880308ca2102144c073018600341dd8289198508fe11f83e287e30c0c27881730372325a144c289111e2c8c12e85df055e0fc4103841d87d20b821f8c7ff053620821c5c00d00e6030c2fe838a87d3330435c43bb84ba104a1cfc28910060a3c420438b90d6035402d88730b8e263c43882591411006615783e8801b0064006881b090a2162183cd1f1a410bb61f38773060d0b9e60f8a6482bb02544d5400d84b20032015c0d50776016a006c02b003217f416d800d02ba093c411803901161044176802b00e60064006815d0bfa0b6c12788230072022c208883502661ffc505839f012a2b020aec417049e208c01c805b1a8a20c2006c02b0bfa00340ae82e708220bb6519831b14290b9e127815d001a165400c807305b60b9c1c0813305da223c1c583db90d600e425d438b987a26ea1c0c8f51ada21ba0aec019001a16540158417042629a412783bb00b63514039838100320b9c01a838b111e177c43587bb11aa05e44b9822905ca19d434c869f0d4a18cc4a38a4704de06a4278852f0122111c0ae8e1c877700e42e38a94871717944cd803900b6213c148893285cf2194462803900b50036039802b070200641dd85fd049e10a4173838b006a035410387bb116223d46ba813307362a7435e8a9f0ec2003417b84e90e12125c2478a571a5d0eee015801900e6105c21a888f049e351425e83db05ce279c3dc438b963621ca173c8c501aa2332015c381003201cc2fe802b111e093c4c7805b05ce20ac43288c7118a05e45ec88c90846379a173c5fd049e263c02d82e7106620c41f884bd07150b9e173824f07761654284813317921074429450993762f6c2c744bb8bfa022c43543fb82f22fcc4b943bb897a00d417385950bfa093c4c7805b0bbe00ac1ed842308ea0eec09384d9091618243c986a312e626ea1ddc5df07760b8a1edc5e5018621ac0bc8a2f07b62b0a173c24f05ce12ac1fd8833106a0e6c2498c8a895721cc4878e7b02662b0a1fdc0350956081c3408c8e85cf17f4127898f00b6177c17388231062108c23a83fb024e136424586090f261a8c4b28821012a14921fdc42317da2b0c04a85250b390b9e2fe824f131e00d41fd84750846177c17388731cf62b0c332894485cf11d421185df040e0b9c09384d90916319c304443f95aa21b21fdc5fd131e016c4358acf05e10fc641a83e98266)) (q (ReplayFast.packedGroup 6 0x179400c881b13622fc442c407389ca274a015c01911f6035448f800d0bfa0b6c01588750072042440d847d0bf62162015c01911f600ac00c800d11f60354173891e80a7156c1488b27110e17dc5988e3c80573444095400d80e60064006891102662494473805310ea216401582e303b22c22029c01910b21224029400d803201cc3e788e7124a022c43a88590072174c015800d1036276444781d904520b8c1708c51025e078c039801911ce076417082e30f9e080c0ac89c7090900360158019124a022c43a8859007200340298421147a1cd448f881b076611dc4ec888f12e62b0c34c8127132e33cc26b408b8032014c0068421165e206a02dca7300222782029c01911f624940298911025618040394053803223ec492805310ea006445d88e70f9e01cc01c86970142035448f800d0766174c609891900b6206c05682e305c2022c094812f111e097c3c48964815b01cc05080390032239c3e788bb0d72357c605408b8032059a02dc0191176239c3e7807300721a5c41d80d5123e216410e800d0a4217f415482af111e206c02d828f165201342ae81d50b6206f42c9405b80320aa4157834f111d014e00c88fb124a016c01583eb003223ec60989190d2a171c25e80190ba6239c3e788bb001a0c7c4e7888f00a61adc35c895313c6256c6348cd904222cd466884590dbe1b2c31183111579014e0398cc719c20b84628808b0ef63344029408b801a0c7c00c87cf11ce18b436683110e3e171c2e986a512a6265c326850115ee15cc0c3849f0b4a1114138405b8032249400c86950056006425e89cf111e17f400c8a4100e6241c06a85d30f9e22ec02d808b0d6e1ae435d899712b62a8c57b8607042229546688499022a1b742748cee811717f400c8a41120e03542e988e70f9e22ec006831f00e6331c67082e318a218b431485cd0e3e1d5c045821119a20b7a045c77b0f021bf44cb86f5161a043405a80c5045e188c18089e080b700642fe8a4100e6206c42c829b120e0ef42e988e70f9e22ec02d8cc719c2314431686450116116423086e519a215cc508408b957e26041178bde80b70ef42e986b70d721b044cb895b19b631a44a08af70422334424c8c5880a7174c00c88e70f9e22ec039821105bd00ae2b3801984b200ac02d800d00322e7c2138053015a01cc46180f5106a20dc41c8133049e003403980c3011604b44478989177503d60398053001a006402d8b9f0056109c05680c30116093c07a812d111e177c25582071aea1adc35c8997126a25cc72f412d9c5a04b424188e90bf2001c29b80090ac504b609684e702da02ac6c2811e825b0d7429f811e81170aa4157864f111d016e02d8053106a20cc38d82b300e5016e096800d00563774039824f030604cc0b1812d001a060c03982071aea1adc4cb8bd70d7e1ca435e87090dfa04cc04584f5063e30940c584931b76289c5b188ed00b60c4a0c5c183001a0064015812d00e6081c6ba86b913c6093c213886d102605e42418dec8307022c0298d7c825b01cc04580c305520abc44780ad068609ea045c053001a00640158ddd00e6093c056808b025a20d44198837113620e2096c073079603d4099812d02c724144398e7b09260cc2096c5fd131e003418f8073040e35d435b86b90d761af437e899713c62a8c3848bd7025a296c5138c871cd6176c65486da825b2f5c459890310da2e8c0bc8ca9184a1b6a07ac90f1cd2243443789e502f2214c2a08ad9111e20542418868811701cc06182a9055e223c13d811d02d1016e2ee8d2c8057014c00682db00b6106c127802b07b5016e029824f0115014e00c80ad001a12f42168d53049e00ac51785f48033014c0068019049e21dc01c805b11fa20f43ea841b02f2281c0c188e480a7003400c8053049e04b44618073049e003400c8053025a02b40b188e901ea20b441a8823031625ac0ec8e751041062e15482af111e20845938e49187d03d600688e9083638b41e580ad00e6062c07a896b0d6e1ae43528997126a278c4ad8b3508a636541ef8007012a0bcc59a845708be2f5c2e9800d063e334467287a310c621c442086df06a215dc00486c70d1a13c4447817b07e103d61e585d3116a2374437817903f6153c4298a070df6114c23786750c620d7c44782f3038203d413f418b801a106c4748e2d015a0aa4157888f1c920d7c0c1c4e5000d058e3ff807300a62f24127800d003204b42e9841b10062054404880d0f321db41ac8970825b01cc16d83db00b600e42234053801a00645c1800d00e6030c146824f00320e2c01c805b1062003420d803900b622c43dd88d5001a01cc39a81fb11f215041d9851d1c8616dc35e869f03fa331c0b182e08033014c00c824f10ee17f4006808b084e263c02d883d02f22c2c503401980a601cc096879d106a20cc00c834d111d04b6127800d00a6022c21385fd131e04b403981790316060c1a588d9116615b20c1c179030601ca0c5c1790ba601cc06185fd05120ac4099849306421c044d0845308be115c1f180951cba08140d1818a856305e40c1c18314522cd2144c1790ba6236445987bf1202280c28486ea825b01cc43687a510de0064420888f1cca200a029c053107a003403980c308262484127887702f22b640964053851213d42e9800d00e6030c20985fd049e263c1dd8053105a) (ReplayFast.packedGroup 6 0x23446784151826246406c835d0b1614f407b8063020a0ab444782790efe03c407540f78fa20aa4155888f04f21dfc40d80f181e2039407b8b4f00c9018e014806304be2d8208ac08b0349018e01484bd001a223c53882bb0efe04bc10586ad0d62037417486cb0e1a1afc18884a3022a018a06cc4a90086023446784151826036448c819b0ad21f4447387cf0b2a00a404785e505520b6c0618e3d0b2210f453481db00b201840f9830d00c60ab444782790efe039c2268153054e135c19a8337031d018e01c800d034a24ec39f8b8516c208ac15d850500c61ab20d2c6bb0f0208ba06cc0430b2a0aa41aa8357075216440ed805900c207cc06c82ad111e09e43bf80eb01ee03c426b40d9808600a440d83610fa2239c3e780a108f6135c09380d904162fbc4478a3110b10366050800d0c5229c42ec8b6117de0f6449d809f8f0236fa046c4a911ce1f3c01480a116662bb416686b90cb61d6c229881b021a069404f85891c7a264444785d905560364046409f90361f3c473831f0b2a0aa418d809f03b60aac2c880fb111d027e0508b330cb60434576846108b20b3401c800d009229c404f89b2834b00a4050810d15da11642b485950bca0d541ab81a503c239e42d041a5856603646de410d8216074204fc5d500310126576846108b202842e1840b170a02c4350893b019a18d43c081291b41010e01480a1007212f404782a90086247c51586150c26241424583bd05be2bb4229845908c2096441c810d0092233421680691cf6076c0f0899f024e2d2459c4049920a236c01a88e311721f2c48b80490ea214ac38386df0d4602fa024c8e30f96245c2c8830f0ea2076c0ec40438052028404782a901862d7c51586130b06160418e8043077a2bb4229802b04b201041af80490ffe283c40540498552023c0148aed08a600ac51586130b060c740618259008202841e583ad013e20ac3d9827100920c241bf8ce502f213fa04fc2a9011e00a45768453005628ac3098583063a030c12c80410c2a122c1e5830912fe167453986990dfa1d440d288368057184c2c085870c2a12b45158b5f07960b6c06187d11c7a206c1388931075a01243de802b0871010e4f782591456184c2c1831d0796030c020828c805700ac1344029811e1e8c43382a9001a030c0218029025204bc04f85d9111e29c40ed8288813f00a4047804310e60aa443a86130ad228ac43680c3013e076c155888f051318542568613145621041cf8b270b2203040b0c50d07e5027e0978129011e218c3d18867001a29c404f808b1b7a02b44d9409f85ba023c43187a310ce12f43c1870904b2208c2d0854d013d00a6047804310e60aa443a8a2b10da185424588630f46219c00682890b8216e42ea85d70bb2223c19082e90d6e1ae435d86fd12b6197452580ad0162044c05a862707e61abc0c282590576208c0f28029127e05cc0b04321811e062a144c08f008621d4439818b07d20ba20c5c2591ce5010e04782a910ea28ac43686150916184c5af83cb0b02160c5ea88710086049c401847b1a1e21943a886ff0e06278c36a8b410c26160c4388a2b10da0c3c3d2827116be16045ea8803009211ec1dc80c305120dfc41182f3197d010e04782a910ea28ac43686130b0621c42e5831d16be16045ea87a504e20ee4033861509161e8c433800d0186010c2ec8321022629c412c81e100820ba4432818b0d6d0c862458a4b10061c1c0a4847b00921b0431b84df05d203440fe8025099d010e43a86130b0621c45af858117aa1e9413883b9145621b430a848b0796030c401814908f6012468784df10ca1d4438386ff0d82256c17485e903fa1504267828900850c4e43a89ed12210c0605087870f021a8c37a8b85010a2782178c5330ef50b9e576846101422bf216fc10b02263562166caed08c20284097820b15f9097e49d82118d761e0412f408d9b7a0284576808d08c20842159c8bb0f9e239c71e836113650ac610b82af8a3e16da146c86d1b5620ca144c6130b0218542568b5f04e2085c144878b0a3e38f2144c615095a09c410b82890f16147c40d4289875a184c2c38615095a28ac138821712621e2c02487bd0056147c21c41a380ce09c2064c1fd0b66157442c409f85561d9433b82dd055a1e1c14481a3013e03241ff42898f0e1a1c2a28639157613cc2b58c6b0c3909fe1c28d8f11b109c630a8613095a2a5a12fc08b045f36f40568211936636fc662408f811e07ee00681e3849e249a0ecc7030596071e36a832c811f0e4444782ad05560aa4127808e8383269c4d0418b8dfa1d42047c81b11ce1f3c45d888f0bb2023c488813308ba17ac3c387810d8218dc37a8b8b049620ec43e80290c520e94311408f91ce1f3c45d888f0bb212f442c829b1456241c0c586950382081c2f487870d820ba43c086f515761124047809f07fd07062ca85e51cf1068e086808d1365062e48f81838c2a184c5af84ad030500ae10b802a83071f442c385811262019471e847b00922dea0b8c61502cf113c4db41638c2604b629e81c6825724445828906821322d408488be822b175c22c8170821b31b453d8cc6821328ac45940f592b6022c4a185eb0bde2c3c65985d506d6189a06ac85314562142056c4611105022e2eb8a4c810b2b2c539402b807e021200cc22916ad0036006802b0796))) (q (q (ReplayFast.packedGroup 6 0x157c2f840d98c2628ac30a84af03260354150881480a714d42c585f100ca114c0338c951371013e15480191962067a005c053026604bc04780a1001600e41de80d901ee006411982a905b6239c45d89110c2a184c256804f111e0aac5b082290c5a1a64350863501c1013e1f580c30182013a078c247035e09a2027c3eb018603c41f982690322013c1498291025a059c3bf404f8ee2013c29e859080a722ec047800b014200e41de80d901ee0034029865b0cba24d44a186bb170a2d844f082e9010a078435682ba80a722ec473808f0142002c01c83bd01b203dc0698053111e0aac5b0822917de1a64350806b0c6a18b4070cca712f9014e005808f0142033405883eb003208cc1548d3f05b6030c13483f3032203c43b8804f02c62c9c2c88612809f09ec3b886150c26113c090812d00a612d2005c2a913de002c09989108017241c070808f0f9e003400c80a111ce22ec00586590cb6197449a89430e921aec392839914e62e145b08c2708b60ba42e085c30456223c40d81e1150a0a4c00880850ee224fc34986ad03660aec02781170992376c2a18dfe801722ec473808f00721f3c050800d021a0334069800b03c201ac31689b914e20e6411683c1192a1a645d881158bc225f2005c00b05d21ae449a839904462e12013c0a101a603340868039004e2d841148bef0d321a8403586350c5a26e46538c40804f003453882bb0f6a009c35681a10d7103861548a2b12210146286818e8033000c04780a100320384028800d05ba096441e8039077a03643e988eb025e045453881e903b21a7c3198dca83b3000c04780a10032069612c8ce51079045600c82a90006014409986150916244c40e80e1077a1f5404780a100720f2c061826b16c208a434c8aef0dfa114c52580b10349014604780a101c20aa4001801900720ef406c88bd11d61f4c08a892103b2014411781ed03c207944cf800b05d21ae4360893512860e645c28c2706d21704115893f193219ba117c003117a23ac3e9800d14e20aec3da820b0d5a1ae400581a18eea35a2028c08f00320aa400180a1001a03841de81151242076401c80d911d61f4c4898615091612b46ac80b100a209640f08bf51079045601c86150c26122c2c18d59016209640c740e18552000c00c80e10266242404781151242076444881a11039088e115865283b302840018bef040e34320d0c003055234dc42d41158faa133457c86150c2612bc2c08c930b9e04ac42d410f821e17d2047c08f034221d404781a11006023c0d081d904b2208c4378133055218542458ad7040e045417441d9811e068439d41d18a2e21920e0cd4b0be614d45ea418f831e091a0d2c24704b207d449884f683430aa45e8819f8c2617d45a681939a9617cc29a835e831f07d431741618ab229fa08ac6bf0e52131453b86ee821f28ac6a58b4d090d042640e847b1225023e001808f10ed03864848a2b1225023e127892480332494001c00d011e000c3eb88ef10f222fc01c89ed0142245408485d905560ab45b0893b0422249c49180e112160ef400c4109801a000c5b240e1882e028400683cb04b220fc1fa8ce507661474721869e807706d45ac400380760ef407080390142018c001810901c3000c04782a910de04cc22e80e10bb2070201dc003011e0aa401d89ed11ba22d43e1810f05560ab45b0893b0f02045418989ed12021f141e580c302fe184c2c0861515f20964257883506be044c06a812b8762088c0cf41138a3a0e04464410f800600ec084c9ed01f730b444740eb95da114c05089351286256c5c285c10b8617a41eb8541184100ee047800310de1174099886d0f46219c1e580c301d603ec0bf80e10bb20aac1568cff0bd61e1c3c087850d8218dc37a872919421ed45c58de5153226e431d803b151d0386447808f01c103ee047800310de117409987a5055218543098af9091612bc259858117aa03ec2ec89a081f70ec404782a90c26160c43880670ad21854245800310de01ec391895b0e5a18dc360872112a61174099808f0f46219c3d2800d1942043c2f781e10a8229c41588113104603440d084fc81d7023c43a40638bb20062028c2a9111e29c41f98067169207d403240438f02022c3e788e7034900a61c3827e800700a4050803905520f2c061804300c60ef4576845301d61854309848b01ee0234001805103b6078415582e7111e049c5a480fb021210b459c410984b2030c1e583bd011a00e405080f702123374415410981860f2c1de808d0072028407b8b330dfe292c058816081f71654708408d80720bbc6b88c34800700e405080f7077a03641f5800d011a09fc38386ff0d46250c1cc8a73170a2d844f0822b0576004400186b081ef0fac5a98b7717f102365768459059a0232075c0290072028403183bd01b22bb422c83eb0086023c15482db018622ec3e788e710360b3404682ab111e03ac078811d04f60a3c42c40f1832609a2075c0290072010c03183bd15da116405080d90f9e22ec47382cd011a0aac44780eb03b616542c88c7881d7206c15480fa81b3045c16f408d801a29c40d2893b16c1018e02184bd0552003408480631456096441988d90f7e33740144063801a0aa425e8109008600a43e788e700c6337441d4063855212f40958569120e12a43e888e70f9e003408480430336) (ReplayFast.packedGroup 6 0x1bfc368875107fa122c0638c1909b5010e0018873008621c412c8823191a1ae44f18b3f03a1010e43988630f46219c25e80430d721aec35e89e312b619745518709011602b46de870b0dca1ba412c88231ce602642a485ef09d6169c1e88c6d0745026601a8ca5035602640c481588087000c0c582e080330044109802b1a66096457480190072010c1de80cd0d6e1ae437e893516c20ca4167861506e2063a066caed08c2116401c80a101ee165400182e305c204a4097805b115a230441581ff0eca26cc1808cd080b700e4064805b07060e14014882d0e0600d40e3405b877a016c4a188ae819320a401a86f280b7196c00182e3025e04a41708aed08c2116401c80a101ee0ef402d803503fe033c3b289b3016a36e42ea866d0d4218d4542808f85f625ea02dc73d0072028407b88370d220c3c3284043802209641098d3315d20f2c1464019904621b400c8870805714447464019877a2ba4432803510ce12f40068019061e172c35b86b90d761bf44a1895b0cba1b4c3a883fd011601b419580b7150e12841e880f50e3100665748865006a1e8c4338595097a000c00682e305c2331c09481ff0c5a1c7c285886d061e006436786d10dfa256c3a8808b09410066195832d05ea0b2a008c019002221d42c1802b0796030c3e8881b15da114c02181490189010e3e88cab08720322008c011003321d405088e711761f3c40d891f00862bb423080190d7224d44a1805b1631006645d800305c600641704043897a010c35c893516c2223c16789d901a9010e45d800305c60b84094820310b2010c49d8b6113e10046008802b10e901260a48b128057028402486b9126a28dc5b08453111e0b3c015404995da114c00182e3024e31ec25383b309be0b840fe881b10b22cac71e897f0aba0cfc2db4011811e21d445d804901421ae451b8461126a29cc35d865d1a622fe400888e71632247a024c8bb0636000c17182e1119e012400cc039014203dc09488e7123e080c00c80b986021d92024c00305c604bc09482e111ce1f3c483891f003212a459982030f0e1e0432d80490eca1a8c37a8a85010a2e12047c0cd10ea02e435b86fd011e2464467848b0ea1033643a83cb018602e41f5843900062bb41718453024e03263de87d1018b2c4c13840b9920e000c25488cf1176023c17181290171023e35c89350fa2206c5b0808f111d02e6254800305c62bb4093845312b2031405c87b715f103160098af88173000c171812f024e0b84254859506362bb4229895909b60e4c05c81db026e102a05ccaed08c2116405080390c521a444d98655006a02fc2ea86990d422a0436b80cf065e02e41e68cf880f328cc28885831c2e143a005c24f001501b609383bd0b960c3c3a883fd065a122c06283931642114c26d400b80162c1c40d402592c617a2005c92510361a5400180c3001603341f580d9111e1764036888f0bb21f440c182d705aa2c4c49880250772129c30780c90d72256c2f485eb0a82114c03c85b281930b840fe80c918ea2162036c00300d9036634a819b0ee20b3c4ec827b023a091c54881688017000c488813312c20b8c2ec86b90d7e223c00587290ee2025403d8241091606040b28afb0c31033600189070952206c34a87d1160227bc44782d516261764012806d923e081c03682e0804b1f44012408f8c2a0b44516802592622564235802480db1ae44ad83f8809f0dec26d40258c2216041af847b19010066056808b1b7d002e49289f71221000e005800d103e013c00c83bd000624a4154802510f2028457385f51a96114c2388aef1c6208a47238892804b0a7c50d8d4b0049013e00c83bd001a000c00589290be617c414f829308a621e444980a1004f08a4577402588e238c42ab885c8033002c006890b000624a41e5801910f20284012804f00a6248c01389350e922d8422988930bea0a4c40f40278266003400588bf11de1f5c35c865b19420784013405384b22e7c1fa404f801a002c0018929003221e40128259009e17d42f8885d0a820034005883f000624a414882e51125013e005800d000625e44944025801600344934019801a078c005c2a90796030c04780390142006400586130c2a15a4245804f07d60ef407b82df011a00940998bc700a2096444782ab16c208a434c86a112762bbc69e86610dfa18d435d845308b6115413f85f50be21504029802f0f6a2ffc41040538c5a347c4d98ca71c19009602783bd07d6002c154808f0142000c1e580c3004a049c028888f04522bbc22980cc80a318540918050804b023c027800b0552006430a848b077a028401c83eb1ab202c4028888f16c208a434c86a10d3e2bbc33086fd0c6a251c229802507ee27842f882f306461504029825917ee20d2029c6130a6a2d7c02980e106bd014e71f884906e610b455340518c260fcc12c8050809f002c154801900060f2c061804f00a6049c099806d1202204c23e80cd84b213da036c1330c26185451584af1792064c15080d480a7023c027888f16c21a843948635150208a415682ab0552006430a848b0796030c0298aeb1a8e30d403684530bea17c40668bff10a20aa43098535095e2982066c0a117f2315c013406d992a130c1c1806d1371014e4478b610d422a04309861501b224045af84ad0f82236405080cd00a60d7c42880e188f2)) (q (ReplayFast.packedGroup 6 0x14e40d8925000623ec154891f049621d445d88e70fa21f3c16d80c30c26185451584af096624444ec888f0bb20aac1568053012a027404b809f01b314f429a858b00ca011c10d8e1503a5027e44782290bb2247c45d88e70f9e38f4240804d013e019c322861f0672198a064c5d91b7a15140da82f0813f0554076405392ca031c5f7893b08be115c04f4019924a02e441d824b10ea000c47d88bb11ce1f3c16d80c310362764447801900a6244409980c90111014e23b821d0fa2014c062814907722564595860f094e25bc71e40898452176417186b70d721a9449a895b04da09bc4b2894513f217a40ad852f0112110c04e876880a72d7c3e886130c2a03142c084ad1c7a0304029406b855a0aac114806a819302e441d881b13b2223c15682ab0552092c43a82290bb2165400188fb1176239c3e887cf0c2618542c085870916032404a809701b224444d0845308ae117c070806500ce1a4432489b3194229d4334852f0d6e038c38840e18962048408d8e3d009a03f206cc6130b0e1854062847712622d7c256804701d9032615682ab0452165447387cf00d72fbc348806b0cc1006605c883b049621d44ec888f0452176445d88e70f9e000c00c89110266032417186b70d721a9449a895b04da09bc4b2894513f217a40ad852f0112027420740c9817220ec4ec888f055a0aac12588750452000c00c89110266165445d88e70fa21f3c57c80670d2232845f786b9013a24d40d840c793f2259c4b2401987d623ec06380c900320c6a06ac39b1676360a066c8f50822240200cc5830fa212a44788ce7003238f2064c4a916ba339c32b40c7982223ea05cc85904b22082056c88f0bb2294c4a240998dbe175c440408f92ba0ba435c86bd12b61c242f48dbd0b46175c1b286e0811b05f46eb405381e204aa013c5ab09a9002e63f8a610aa6215a001c00b001a009c491800300a621e40468621107d0236005800d011709644934053801607ea013c00b001a249c045891500a6242c1de824f10f202844f6892910ba156c42685f1004e224a029c00d0016249c1e5824f00a621e2045c00b001a093c43c83cb04b22ba41fa407b8f7a031203ccca50356062468f406980ca28b4497402788a6009a027c02b146601e42c184010486185a014c4a915ea28aa011c065162616343094019875a160c28a8e570c2e16b408c804e8017006400583cb0186008c0148bc9103601a416780511962043a014c0230032002c001807b00520ca45b0893b0d7625ac042c853054203e42f985f508e2131a014c00300522d8449d86bb12d6244203dc29300930b3c0cf4029911204cc03440238032028400580c3005201242ca881b0046114c23c8469101e01ec4098051077a009c402407b8032000c51584a9059e184412c88050b121ffc5b0808b040e24ec0938d548047028411982db018617d42f880231026014440282a316c2157c2ab86a1101e18d454584a716be202c30882d50a2e1642028c2cf00a1008e6998a2b0952105c68480231626020426a40498052006440c881b04b22ba43ff8d6d101500a625e8019014200e400585e50796030c50f82310542210c5b082290d321a8437e863510b2012442883bd186a00a403d404988fa34cc5158d090046012203dc97d0bc2178c0c6406d88b633aa034c003163a223a00cc0191006002c001806910de04cc17186bf0e5201b42298471098a122c3088a77038101b600c88030c06002a034c0191006183400540198032093c40d401980160a7c50d85f31a9611c4008c53706bd002e001800b002221dc0508019122604cc49282e30d7224d40d2401990ee0064490892504b220f4001862080871a6435086fd0dae18d40364019924a2ba446883cb04b229e441e401180160f2c0618011003227b405088b511ba1f0c021817f00d21ae449a894312b629cc5c280ad0b8634ec58c406993da1f0c46e88b500060b8c1708129040608443b2893b0dea2e142e180851509010e00c89ed01420c4c12c883500861ae449a8ce480870c4c1e5801913da096441a81130b2a27b43e287c311ba22d4050800315da331c17182e108b2118409481fd03fe1d944d982cb1b7214ac2ea86990d4224ec4a986d70f0217a42a0852d0b6e16bc2c18587121a010c46483b707562c4c032805b86be12c430a4043807200d427e832f033a0f3404740198626000c437813312c20b8c2ec86bf06521ca416789a700f5004600580110032010c02d825900d21ae449a8b6106520b3c30a8b5f16922cf430984ad06be163403283af126a29cc2ce876d009a03aa034c0110032010c00182e30252049c1708259014200e4576845308b2118468480c701ee01a46468203105a20a404c406984b201a202dc00b0022006402180c300b61ae449a8b6106520b3c51586130a7609642c8818f03e6384a02dc00b002200640218259014200e400183cb01860b8c1708127025204bc02d808b018e0ef407b8aed08a6116423080b9085a285c26c848b094e02340348c8d040620b424a8c3e80d320e40ff806881732334646882a8117105c5c384a9134a34ca02dc00305c20b8c0218259014200e418f80c906362bb4699845308b2118405c80c701ee016c646882d1666022a063c905191a20ca05cc129116e237c3e389171206080c04cc0b91b7d022e18783bd024e) (ReplayFast.packedGroup 6 0x3c441340f784b61f9412c8827017a229407b85d10a221474451889702f235b401a889d090236541f0889f05e60c3c5df410f95d2109c07640f7914a173c3d680f71089042e208841701d903e62c18e1881ef04ac51840f1817a22942e8851d112e35b44da889c811f370457881a880a301446b6804280a3229444b851d0ba2023c20d8935018612f41e5824f00a22182047c03311461bfc1e584bd114a093c43080ed0b06386443d8b610d4218d445283cb049e21840768583014200e406185d10f5a367c30880230916013c44f8437077a0fdc4f0899d076e0c34179807d068900ce0198043849e2182019c1790ba203c444b80f5006610c421187e5113a0284021403384b6228407888970ba203d43d58899112a1f94019808f01ee22a2019c035061e00e434c86a10d3e1bf44a986d7128e140427d8033065a13b45b98187031214b41ca8306811f08d411e8229011e04d443d40f78fca228444b87ab1132225407b8235045221ec246880681ef0c3c01c86990d421a7c4a586fd12a61b5c4a385470a9e14040198b73030e062418340f5913e104420f889d1ada1f92078c5d1084e10cc216841b113a1f94050889f1142229453986a10c6a36cc59088a908a6201c2fd884481bb09ec0e58280819f00e45f48bf6817b229406788970a3a17440678897084e10cc12780ae80a303b43f2889d00a202f2067c0cf049e096c05740cf863e0254452825b04b21f944138035019e1044519824f0636218420481790162261c11e40cf84b61f9412c8827006a03c445080951132225444f80f510c205e406e823d02621a8434f8a810c66251c0678adf0352270c0ef815716e6347a07ac0a9100d03c612d824f015e108c127825910c2209c0bc8a0708ee02aa038c30f006a05e401c8ab1047a1a64350869f12a62a0436b863309f6033c195832d016e0bdc0388cef0595010e01a823d0086261206ec8a504b23774413889702f20372076c1cf115503ae2ea85470bcd035609980d481c7042c1a440e180621fe206ec035156102f605080bc81b3071413c40b9801a23fc00187fc811f02845d2889c81130ad413681e70c0d01d6208831880d710441ef4063849e28e44bb885880a7093c4e94049871239342bd404582da059c1404031800602e400a80d91d0a20c200cc2910091005606c87ff01b220f407b8823002a20cc076888f0bb21e6c414882d01ba006403188350266023c0448095013a025c15482ab055a0384213882b00d6014c1cd85eb0bd236f422b845f0f2e1b944d982e90c8200c435e804500e901ae00a801901ba036441e80ed111e20cc07b882300c620d4416879b105204cc0478095013a025c04482a905560ab40708427063220ac11480390bb220e40158837061e01ac1ce803106c606ec19683ed12fa1b3a070c133045217643cd8829105a038441c80531b4503863cd8829105a28cc6ee883701c620aa031c0dd08ee018c06c801901ba108c076888f01ee208c114883d002a20cc2ec879b105220b40448127025204bc26f839301c220e43b780f101d6253455d809d012e09b40ba81dd13d103863ce807a80c703b444780d9003203742118477107a03d4076888f055a0aac154801901ba108c25e80d9107a03dc4118039002a20cc3cd8829105a000c41c870f1bba20ac503830f02fa05d407c80c7011e018c33c812f078a038207cc79d012e068c4f440f7849e006200ac0d9107a03b4447801901ba104400a88390ffe03d62ec86630f0e1b0462886a30f3620a4416824f104608a44b28235012a027404b8175135a188c41a8e3b0f6a1a1200ac0d9107a037400c80ed111e17645cf804f049e0c6c411895f03ee20d42458133002a39f44d040ed81b21c6a035c1330c521a4431182e902ea1d6200ac1330bb208a401c8bef12ca031c33086990d4224ec22f8457002a312439486bb0f02315c62882e31b7e01aa071c30f026600e430a8613091615a44d084fb08be1cf44ad8a030ce233440ba8d2281bb000c41880d984b20062047c089011e01aa04fc55f0875014e11480390ef61e1c35286c10d460ba411a820b0c8a37444eb815b12fa09cc1e180e28033000c47d80b9003219cc40d4019800623ec41d88bb11ce1f443e780b9124a092c43a8019123e014c0768127025204cc40d891108ee276404f888f120e176411480f1012a03ac13780dd01fa011c58980d881d708a42ec80390d521a9435b877b05c217a43cb83c30dc5036644785d9123e1f445af86130c2a12b406c80ea81e308a42ec8965018e1a6449d86a50d761e0413782e10d6a17a2076c0b9107600640298925049621d445d88e70f9e0224584405380a6206c4ec888f124a176415482dd123e184c2b48e790c7103ae71e804d01d903262ec869b12c9027e2068a5880a7014c40d408f855a027a029c2a90c2a122c309856900a6241c492891f049621d401c80031176239c3e789d9111e176411482ab055a027c04e8097011e24444d0845f08ae03243da83a11345032632289b30192187a047c925111e176430a8613123e1f4425680d916be12f44478613124a17642b4891f1176239c3e78e79011e17a4105877b0c8a187c064897d07860aca070c2290bb200e431686450e26187c23183c308861a3c2e2815b0d5609ca04fc5d9007225945f7893b0f0217a43cb83c300c5)))) (q (q (q (ReplayFast.packedGroup 6 0x24420d0c1a104a222820d0c1a104ae1fca0d0c00d122a067e0cd803080bf017c308419d80be03f4041c6130106062a08fc16704f502164898085102901a64468069033900260df8009023d06764ea881900121582034c5370bea11fc2368c7c800b00140344023800a008a0ccc0050561065e0028e648327001457c4191800a085a0c7c005156d063600282c48233001408c418b800a2c4a0c1c005145906060028b5a82ff001410c416d800a29b20b4c0051461059e00282be80cb00140324017802e194a003c005000d03e627a864680f703e403d416593e601ea011c02300f5013e027807a82c72cf403d41619d1a01ea0afc4f51b2d05760cb807a82b7358403d415993fa01ea0aaca3300f504de596807a826b0c5c03d412f8b0a01ea090c58d00f50476271807a81fb145403d40c989ea149a062c51300f5029627a8198813b13d42c8405f8b0601ea02ec50700f5015627a84e680a7138403d402789ea0c72010c4f50635007e288807a802b0ddc1bd83de8027027469c40058fa20954052826b00be0174010801f000a17f408e40118d4625ca002c013000a1d1c4e180a500be017402a87d100a61e9412d82590e961e7400189c500221d7c099897312761aec17182e90552081c3d086130f9a156c2c085f1172611fc395401180aa017c02e8003138a00143a380111ade00543d987cd006a081c1fd401588ea17c42118161004e154c3954013802603143d640138fa20014006874700aa017c02e80c90e96000c4e287d5014a176412780150f4a08a409087c5084604bc3c380130d7224d44e84013814a1764002874b025e1e1c2f485eb06da0484001822900721ebc3db801318a2331c62686290c8a02fc364869901fa118a097c7af0f6e004c66a4121814a04841548b48824308a42ec87af0f6e004c4b586b70d721a9449a895b04da02fc2f4852f1101047616c82468193096c3e840c584aa1f42052c05f00ba01540108005003e29441f987d9048e0af400689c280f7048403d402788ce299c253802680f7246403d88370fea047413188a280f709543fa80c9121a228c00188f700f611dc40b407b902e228c006891d019224343fa800311ee108c0cd80a512361f2409b80c5029201ea052c7f50192243412a88a30006047400688f7123a00442118475119604bc0ae87f5006a032448680a510e21f2411e8ab10d3e049c319807b1a9a245a097c0a51cd5045e2a48ad081932464064825b0fe9042e39b84ec81af18d456440c9902e032448d891901ae045c131813681af045c48b80a510e2237c45b87c71146047409788550d72042c06b40c99232095406440d9852e38ca064c0c91146000c5d988f68193246406c88a30192098c41b40c982aa246c064888b0bb202944388229022e2a2448b410b8bb224d44ad810b0a52251206cc1551236032444585d9014a21c409087f5022e245c46f88b70f8e04740978bbd1391032609087f5022e055448d80c9114604740cd81368193205c15e828501922c7c09a8e4906f203641af40c981920a143e48103028e370c15f81c3163d04d609087f502aa246c052887113da04d209bc9170a9204da0aac1210fea056c47b8155023a146c4514155923205540ad88f7084e232c09087f5022e245c0ac88a3001a04bc103891d0d7a1c2406a415b82421fd400181591145055648c81210fea055447b800319e90566509881682af11744fc415581920f8a09bc0a510e220dc735803281b70ab415580db13f104d647b83e701932464064825b014a02ba064c15f1116025408b8917014a21c409a80c9123504d640b80a510e2057c4458229012a029c3fa823712761aec0978a13114504be08b8917151a0472096c2870be9045e48c811719e904a61148272822f045c40b412390fa140a08bc11711ee000c09087f4822f215405288711232003448e8117106e377446581f1111608a446f88b70f8e19cc48d81210fea00d401d8e6b046900ee11481330cc2025c04e85d90d321a8449d86a515021aec3c080d110fa041c62689f90c8a26e468f845f08ae275c01d870a8243096c48c41178336045a089cb4706bd029612488a30226029440b4113902e215414d8112814b02a405288f700061fd208ec00d0062247208bc26700621fd2089c7c912ad035e06b888a821f02346f0410b812e0d4a07ec44112f903de01588a681eb113c55540f18072320a074cdc112aa13b205ec54900a305e401940438ede24b2008c42108ea0f8c0218475127a10841ef83050021010e23a842106ba0d54021893d0bea15042b1829d052219cc02884a71a4a1144055813f01d1014643c8893124e0c7c6b782e514dd010e49e81610aa60d7c210893d0ab611d41d984d5094e2172019c40713b900ae0218259104e229412d87e5005622746b68051112e2ba4450402b84b2209c0bc80f110f608a411a869f128e18cc34c899704b61f9401c80bd114a377444b80350352061407b88a101fa173c07a841100660c64451802b09c2143c4558569092613c470d82f3115209d41f340fd84b2209c0bc80f110f608a411a869f128e02f46f540f7817a03da078c0f1100d03de2118dea81e3096441380bd114a096c3f280f701e2173c01988a301f2043c2708c0501ce225c0858d6d113a108c23783e7132214e425c811b01f903c612d87e504b2) (ReplayFast.packedGroup 6 0xdac1b3832e816307140fd403b861a00ec06181a1046d00ee427803b0616210201dc251104200ec42c823f1bba215a01dc03b1092214442c823f10ae02c403883088163216412a80ed061a00d40bc829910b60c3c5df82f705fa211c3cf884502662ac404b82f08077216411f88570532216c076830d108e1e7c5cf84110ba221240aa851f0042208420481a1049e00d40588845108204cc312859d01a200ec32d423f90b2301c18683071042216411f82998616210418681a1018608dc42788011352120c14c85f080e3007c03881608617093c42c425184b221620d0c25510b103b642c8255061a030c42c8845046e0034183884f10ba208408685d10342215c076801f0a3a00d401082dd10a20c3c12788410b3a2efc40082f303520f7a0d0c1a110b221141868307104208fe127830b10b5068642c8845061a030c11b884f021a0c1c41081a104360b7c128823f10810c363ef825b10b10c2e05e8840861321740068c068533094441087df060e211414c8800860f00340cf885c84a3150465882e51085088e41d8251114e088c3fc800d0062249a182c5d90c71088e12b883a83bf26f44b688ce829b077c111413f829a04fc032430183ba0544040818a85f7062c30a41c7829a071c03542f5834a17d201dc0330a8e24d44f1895b046a13c46c6803a85e305e4019854700720c3c04787a9030e0a9a177c2071a910b8608682e08477011c08f410b88ba02846b285c104762b2206bc45d014205e42a4810b01ae3592173cb7f15ce17ca170c1a119ed0b7e0d085f085bb06d408e840285b3184c0e5818a85a3160467381c305650b360a48064859725441c7416b8382017a052c16b01490b1e0d382c595e23702156c2ad1a810afe10e8a828577334414442b7849e23ea15ac207191a15246ad42b3830216ca111c1b5080507663518bdc82ff17644b44151836a18520a0c1c30c1e06442da41358082047418c40c5838a03140ec81350282088c0f982c7061505060a8814102fd08be09a8db7018a08ba158c3030d8e09a2155c10d0ba10266311825e807700ec04c40db8076036a091c03b0245038e01d80e280f300ec03c42a7807624fa151c03b1c750a7e01d8a02853b00ec710429380761aca148c03b0cd50a3601d8d1e851300ec4d942878076314a13fc03b06a109e601d862684eb00ec385427180761b92136c03b0c5909ae01d864284d300ec36f425f807618a2125ce7111f5090e0d981f2846f1f7c0018844807700ec473416d82da07ea111c13503b20d0201dc03b044508c60d881f2845f071406581f1026a014c1c6422b836606c40fd4227826a36da040c20b010207ea112c1b519cd088e1278866843706842fa417f80ca05fc09785b4805300a41e7410b8a92042a044c5df011108660d08a2e842f12f421b4213897a12d2035c4dd00d5084626d806a8417136403541fb89aa01aa0f9c4df00d505360a6806a82a30544035413d827a01aa09fc13f00d505060a0806a83e3129403541ed88d601aa0f3c46900d50796233806a829f053c03541df881a01aa0eec41900d5076620a806a83a710bc03541d189a601aa0e7c3af00d5072e1dc806a838f0ed403541c5876601aa0e1c4ad00d50706253806a836b12a403541b3875a01aa0d8c47300d506be23c806a835311dc0354145828a01aa0a4c14900d5069623e806a8347109403541a188ea01aa0a5c43100d5047620b806a821b108c03540fb829601aa065c42100d500a6014811d0e3900ee014803b105a096c3f582551132000c46a815b118200d407d86d90d0e043400f80ca821b00a412d87eb04aa226400188d502b6230400688ef007620b41c380711ade0584035837d11c503ee1c283830659032e36188e2808310b4035403b84ce1fac0cd82631132003401888ee805300a412d88e6805303ec47387eb005201ac08688990076000c099803111aa032c4608041084e1742065c387070a0e0c01a81ba8083239c1c483850a3a238c2a480ce8053239c12a87eb01f6239c01c8899001a23bc018819f0052009c02080cb1181010602080bd11c503ee07d88d511ce043444c800304b61faa086c25511cd032e1c28383006a0cb406586ce81f723ac40686731095032e4a980ca81db216442b884f1bba2122065c385071213ea045cc571bca117c43f4075912225cc41e407182b601d42e8403b8196003401d803d811620fa01dc0cb001a01ac01c803d01721ff407688d3117e1f5c4778179006a207c038892910ba00ec0cb888e807700ec4a24071801a01c2076c00d124e0c7c6ee842712461744537881f019b01c405e89288197032c453802b115202f415b40cb81da201c26889a8810b0434700407189062fc442e406b844a244403581af1192068441a825b0fe600d407d81a1106a093c43781790072068c04283cb11ba1f0c2ec8229128a0b0434c869f0a9e151c4be8633128e06a45b984f1030e0bcc69180cd07c901ae03581b110dd01ae04a81af004223240d08835034a068c1e588dd0f8605e411e86a10d3e2a044a384f105e6244412d87f304aa00d403888a11202033450a806b081202c412280cb1aa2089c5e441af835e24420d8c1a3015220520d7c1a5121e37740d141a5985a222404281a1106a20540d2886f035717641ad41a580c6068e488825b11ea1fcc00188a104aa)) (q (ReplayFast.packedGroup 6 0x2964b9869f128e1a644a982e50a8205e4010803900aa2e6415085690c1e2abc202405f849e088400a825b003e0114167888f002e165401585cf021a047405b805f00221d1202fc05500720b9455785410ad2020a00fc01f02aa04d40b040558fd2000c462404584b6005430a86130b0e070c0a8819b018202941234037808a015200ac595044200ac01880151056099c3f4401580be1654110802b006200dc0748267029620c42e88015168e184c30a81410b0e070409f8231187d005607e8141002a18440358587027d00560e0860f187e06c400a81f3023216ca0a0c5ab036618440e08c3e81fb13943a040e98fde1f7408683d480bf1654110802b006205540a5805f0fb900de2ca8221005600c4010803702b2099c16e8832806f1654110802b049e005c07e803102fa0be4187817b009605041b686cf149200dc193408f8f2a099c3cd402d861e05e401c8dc1058e03a404787450e8608140ff854f0a8e00b43518705046a170c3ba849b07ed01060208a2081fb03f45cc42218b2a03de16d80f6824b0d7409240f784aa03da075c0eb107101262e58048822f117408b417b877a0be4110403b82f600ea090c12100750a86159803a839b073401d429b857e00ea004c0090075037606e803a813f027c01d429593be00ea0c0c18100750a3e593803a82d305a401d4047808e00ea10ac215007506fe0df803a8393072401d41d583aa00ea026c04d00750a362aa803a8517157401d421d843a00ea10fc21f00750a0e14a803a84eb0a3c01d423b853600ea105c1dd041503ae12c891e80930c3c1de845d05f20f4c37886f70dea1bf44a986d5128e1e043a88a49064e2b1c0758367009108861e9804b0de1079e04d8b50837b06f401d41df8bb632f20e7c2b710d506ee150803a836f19cc01d401980761fe412a87e5001a1ff40d787dd049e1f8400c87e305ca150464485f2835f09643fc419d8bf600ea0b2c03b02ca32242fa4165834a1f6a0acc2dd0fe1050656380fd80961cba02fc15900be03f40a081c1033a0dcc0b24197972e00ea0c9c1b50c2d02760e2809c831f06d4180417b84420a0c17540ab83da02aa0b9c1970075058e3b3890682430a0c07d81ed01ce08ec08041098d3a251206ac0390bb2312406d40d1863e077c21380b78fe2000c47940b580621f72055c0ab035e0422055cc93034a203a04ec13f00d5021e0c38b3680f3005c43c800d0569018622e85e6802f005c0db404b8b960c3c37e89530f4e1d42011c18f0075005e12a801710c2000c0cf886b0046043421380d510c9008e0308861033e005c06a801700c20c7c430819f000617445e588731ce6079c0558163104621ac04e82df0c26070c5ea8121004606c40e781f30532200a00bc25b0fc20a2c12d817300961f844118255007601e422f801680f321840338885111d019e09985d9134217ac24587870c2a1b04154896a802f02d4030825b0fc200d40b9804b02aa0954430813300ce00ec22984571006065c42f88630f4602dc03c801680cf019c0dd8193061e21b200bc017051101e60ff81890596313200bc133006a151c66887870f0218dc4e08dfd01a213ac2768c71010e0bf403c8016816f000c4358133006a314435d865d1bfa034404a80b71b2a21b20b9c25b04ea1f8205ac1b704aa2184160886d000621ac086842710ca2184018800310d601c44318035061e04cc3d181bb016a01e40478bbf030e062417e828c80f300d40b9817b051a01e40c482c4816b172c0688c770cb101e605a862300f106ee033839d0316269c0dd4079816e097c0ff80788583104420f886b00061f82025c7e100960434166404b8fc2012c411803104c62182025c7e10582012a0fac2210075012e0308035063e21ac2e8815500420b74436830f0b9600ec16882d905be2f540d881b3045607d40e186130ad2161c27d80650e86012c36b8aad06fd0b7e0e081e50103020417d42d98b020b640e642d18b5218440e0855d0aaa2f5213ac87704ea0b04435810d1bba0b7c7478553182909d613a886500c2109c166c86b0583000c15ac25510c109d643b827510d6000c43089db00750a2e131819f10c109d6038831f004221dc13a828b17260a5e2ad803a85172f542c081250c2610445fd40d5904604cc4398e7305de035213ac47f0be2157c01d41e790ee0c7c0f3886104b61f8400182e110d5079e43b827503ce06bc5ea80d981b200ea13ac877140200ea0fcc091079107d60fd81cd0386183c0e08bd50aba0aca0e6c55505a101862bf825510ca21840068879144221cc0e68e7300c221dc05585490c2615a4401803b032e0c1442f40ab90c2003443c82a9059e217c2ec841c813b184430a856905520ad2030c06104b61f8404e85f10aae00ea04ec25510c2000c43584831005018612a8861001a096c3f0800310d6219443c8a210156027403081f503f21854145820d04ea2f52145c4af0182091a055c25510c2003412d87e1000621ac43c861105162f542258d850bea29dc055428b93fe09d623f83de839b067c0e6412b825600ea0f7c5870b6a07bc30941eb852e00ea01bc3a70c7a00da024c28b0a0213ec0f58b910af601243a7849104e904962c0812519cd0a6609e82cc84a30b04415423f835207ca092c613024a084a11bc5d50bae09a20d0c1cb0421003e4f1800e81db) (ReplayFast.packedGroup 6 0xf2c02586990d9e029404a824b002e05140f680a7120e02dc1088393039602a403e80111c1e05aa054c0a9111e039c142811e815308cc00280a9128902de0f681c1089e004407f828300f9029e0f8820a814b1bc434c8005119e2594545888f120e02943fc8003114e048400b40a583e2077452f404b800a233c02581ed002d012e00280a50ff21bf4053888f0096053c00280b7091607c448387511b5102de10881cb02ce00ea025c00500fa00440b5818f0096241a053c005014a1fe401c808f124a176411480a700fa00440c78162814f08a400280a50ff208cc0538235015328f4130883a814f00141198c01147a088a052c0051ada088a051c0050b6e16cc064812e813700146d44097836605b4121408f802e06940ce408b834a005a041c07910e901f600688a680f720ec03bc00501d501d6127883a80e311742f7406785ea005a031c145002d017e0eb801680b702f44134057814e005a02ac283002d00f60988daf01a50046008803c80a30964111404f836e005a024c1a9002d0046024898b0ffa0044491800311fe005c0f180cd10f101264938255115501160548016807f03ec00b403780c6005a012c1b9025100762a8827f0e99005e40d825b0fb6095440380031022093c00e810d00f209643b680170432281a00ec7db100e01e412c87ff000a20643cc800f82f204cc0018207151a2a9435c8035126a003a00bc2590ffe001440c80bd103900464938005800a1654110802b001a207c00e8595044200ac002800d05ce096c72a800d0ffa00940088929117e1f5c00b4025801a24a43fe86b90e4625ac663800d0fae22fc127807902f200dc09980330a8e022c6f0893b0f02036c0124017926a37c400b4037826632844cf86b9012e005e49a895b021e005a012c1730651007612a824f00f2007412d80050b2a00ac00680b9107e04340bc8a070352207a00ec25b000a165428f826300560aac05c4017853a391411b401582ae259c4b94011849e01e2002c25b0b2a08840158015007e00440208017039e0014418801d00aa00dc02288110f7622c40128b17065100960128944808b004400b81cf000a05e441840178b2a0884015803f0022010400280030fba1f9c3ca801d002a01541278029002d00160028b0104ba005c0088595044200ac0cf87ef007e007402a80150082117464a87e70f2a223c2ec822902ae031c3bd87870f0a028c35286c10d461ca41568945043a0114157839309960a4c04682a2800b1654110802b033e012401f8011008200543f7845d091612cc0028191111e055c3c2872909820e4c02882ae809300443f787e7006e1654110802b002a00fc020801d00aa012405b4005809e160402884af09660d7c00283b10331014601f8595044200ac0cf80110fde0054020801d008a0152027c595044200ac01f8011008200540cf87ef003a015428f8083008b150450c40378022007400a8155009e085a008c24f04b201c401b888f0b2a0884015803f0796007400a8017016a00443ca87e90fce1fec5d580258bb208a401c869912761a944a986bb0f020ab4626887d13f224e412f826d08be115c138852d0a5e2abc4be81f904e5004600a8595044200ac12c8017016a00dc447801d00e2008401f8011091607dc3088569008a009434c8972804b04cc0288229006a198404b85d9091600e43528c4916e21764099896b004a09bc35d844502221b4c0768290802300fc00b80150b2a08840158259016a00dc4478071003a015c0088569002a1654110802b006e223c12c80b518f22f6c4b54057826608a42088c290bb2014401a89a11cfa1982008c017111e0f2c022801100a3176409982290f6222b4128817912e6151c14f893b0d721e0466380db05c500460998017045200d4033866108be115c04b8011116605e4019868f0a8e0f241344011861e00445ee404591a2242403a830f03b100de167807b168e18540b98036807f1654110802b003200fc00183ee807f00fc00e8071004210442048e8f19ee091423f8112807f005409288e1052e17c200ec01d076e0eac0c58b470c2618541af85870962019200ec01d008a0a34145803f0306016c002403f9aba223c12780170452088401f804505160a342a08ddd0072007428e8595005601041af85d9087a24e40f7877b0f0e01943528c490d460414258894512ca25cc30a81750062023c15487ef03ce09ba022c51d0b6e060414d8ddd007e007400a85950442357408281fd049e005c0158041016a062c02287950fce1fbc028832901ba05a40b8405188ba055c063878701361b043518123128901160018ca10d7224d4408816912e6223a01fc51d0b2a08840158a6b0ba210cc14b82950be206ec00c800300ed007628e8057003a060414b85b6803b37745108433044200742ca802b0836034402b851d002a01041278181002e04dc2db815f0a820d1402882f3006200fa020c7fb000623f201fc7fb0fde11741de86f907a50076510851d00fa04dc2da85b70a82106c02b80150b2a0884015803f0426183c227801d049e005c172832901f20a0201fc595044200ac00e824f002e0b945808328803f1504172888e803b015c02c801d007e02d200ac0410b2a0884015824f002e005412d801f008a091416b82cf111e062c0e5805f014a0b942a081cd0542183c16f822b06bd))) (q (q (ReplayFast.packedGroup 6 0x13c05680c101c209ec02680b71c79007e05e801e802b00840148015104e1f74126883d0022020c11180050ede01dc03887870d461b0402580c11049005606f8029002200b40108195010600d400a80c1111d00a606f80210052088c008883d08ba0014127807900ee1dbc2f787870d821a8c3b5804b87321ed43cd8829045225141568beb02ea02344f48203009500a61a380df00420044014802d805a011e12d8924805302f405280b10052003c0bc845d0212223c027807f003e247c04e80450302011c3bc401f800a083a00bc0f5002d004600f8011003e0164040802300e5014e029808680e700fc02a82ea80b70954492401f81be007c0cd805b035e001c041824f0445018e0cd822280b7095c00f4045815a032201ac07f0105007e00f882700c61f7400380751045007e03180df011601cc04a8021003e0124041804501a60f8c02d80cb03a2033401a82ed0145022e045816517a6001c041409581be0254041800700fe1fea04ac0730042012406f804501a6093c1f1824107ce1fe448f8e79019605bc179820709de358c467407f800e02f405a407381be0f2c001802d0ff202d412780bd0105018e059806301ba20f2031c0b3049a020c00f80df01ca0934041817900c601cc06180e280e705e44a28073015a223a039c179047a251404a888f015601fc03280470136038403940e3840e1a7c49d86330d7606b40d38c8d05d207a407140e59242037604580dc819302ac03f8064816702cc12680828167007c12d80b31075030606080c900ca02b405540e1809e0a3a05cc0c5018e02ac032405b808a016c02483e701960382026c0b9009a026a051c0650302028a03fc07f013b02b404e827a810f0164043405b808a016a070c5390135004602c801081b704b406d4017808e005a06fc02b114d016e02483e2805700ac06d88a9049e218412c805a81bb03442fa40db81a2036c01080bb0be9036e37680dd0056152406d88a881bb093c12c8861104e05e4276824f04b2209c43081790142281206dc54101a217ca00bc101002d035607f801681a708ec00b40d18376005a066c13d002d032609c8016818f04ec00b4047808e005a062c147002d03060a180168177120c00b404d809a005a05cc481002d02de0738016815303cc00b409d81ca005a049c0ef002d004630a8010810f184c00840818386004203fc2d300210176161801080b30b2400840538b0e0042027c2cf0021012e15682a2808308bc06240318b8e021a013c00512550086054889c800f013c003400f801e233a003c017000e0202007c0051199001e0038133001e00340088031017a029404e4007801e010400680110062066c00180a90186012c049810d0ba202dc013820d06be2f2c1ba836f03e607ec08d81b500a6001c14c82d50041014e061800301520034008800f012604342e882db046600c40cd804b008202dc013820d17960d7c1ba836f03f607cc08d805306ee14e40a9805900fe0a940e4405380ba3862013c00d0022024c018819b000602a408685d1016e012c02080271796014a059c0bd123d02963e780050f95010604780410126029409980050f960034008809d0061029604980030152043402483de8127010448f804b81860b6c0254041801a004405e8030801f00340088031000602a449287d3117a00144908207001e05e40868041014a025411e86a10d3e18cc4a38dcb1a9a06b46548c2b11a200bc0ad84ed0312061c278854b0606186c15886c5045a0f1c13580b301be024a052c00307ca02a2020c925001a001449087d3002200c40078003015204340bc82f301720294013873111a1009e0068011000602a408685d1041a0cf402080170532009a05cc925001a001449087d3002200c40078003015204340bc83dd140d013e001804f015102de08682de816b1fe400287f6816322ec00288b8815702ac00840ad84ea005a055c1bd0e6502a647d80a904b61fba053c0a711f6001447c824f00f202f460740a9801a004406188fb000a067c127807911f202d405e80a7802e0ccc47e409d92e624ec3c086bb0d3208a4668887d01aa0b8a004c00913a5026e0818016812f020c51e80170eee02b2047c017010305cc447407d88e2005a039c0ab002d01ae237801680830b5468d402d808222a2013c10d047d0086060815c803f001403e80110042012c00f822503ba06d471e81b300d607ec09f837b0b0e16cc08c8192803f026c002807d0022088c0cd802100e638f40d989070096023c49288a70f9e22ec01388cf019200b40c280810ad2386400f85ac81030c3c06785410b6e04ac0c0818b0176091a013c027004200140398e3d0366012c03e801103a602042c3813f013a090c0e1837502ed0206002807d0022088c0bc802100e638f40d98907011e249470c888f05ca1a3c2a083bd0b6623ec10a81b1012d01ce0028072809708cc00288a700fa004427c80e0806b052400b4021800a01f400888a70382008401a87f9000623ec0f280cb016100d6002807d002207040e981c705f50086002807d0022070402588fb03ca00840d180808043001403e801102d6233c02588fb0042053405381e50382229c3fc80e1006a05e4558812703420bea053c907061e01f400881e5114e025405281a30ff2038401a81791b8a2efa052c1e507c5012e00288cf05f2) (ReplayFast.packedGroup 5 0x1fb45fb852b0039006600b8015079600440038003001a037c12480c30106092c51e89cf111e08a411c86a115022e3c01c8699132e308c31a8c0d00320bfc1e6845308aa390406380c500ca076c08a8286803300541e58011000e005c0618003007205e41258c0d199a0bfc32d878d171e273c44782291846310c11c86a10d3e18d44a38c2718560a1a00bc0170ff10046001800d002a004400c802b049e01e401a80d701ed00d60088019049e01e40bc80150006174c01a8117016900d6001800d0032094c015401980060034453803d002a00644f687f88033000c0068253114d00461e58011002b00640538015002f000c006825301bd0056001800d01be09540208003001a037c01f8223002a0af400b8391147a00d401d891e802f000c00c800d01be005401f805508a600241c880ae802b088c3fc8041111e005c0218083014225940bf8d6d0d321a8434f85410a92151c2a78635128e2c8400a4017911e088c3fc80410006003406f803f00aa114c0218083014225946b6893b119e1e046bc891f03ea07141758211002e0632021c003001a092406f400981aa02dc00440418006003406f805500ce016a00ac00f0006003406f80a5016205e448f890703ea01040e285b319b203c42b483bf00290066001802d003200f612480828033012402a803f0032095448f81f505d60af40c681cb002e084200dc56f0e5e270406789970eba006c15c4019807a02f412a8018807b000c0288037001a209a016c00d01bd006600c89248023000c00880070ba6014403d807510521e6c41887dd0a92020c03080a100721dec3c38783021626fc13b89970c6e1c240be817505fe0efc1e08085007a0a9c4f481df03c23092003c051000e20f2008c003001a004406f401983d6086a001c0190492000a00cc019010500a6049827c8033010c00c8003008a06ac447802d0051011600182550006015448f805903ea0bac06380c500a60192021c003006f095411140358a923462016c055017100a602e805505d6087c022402180aa03646a585f500fa235a00cc00300b6000c02a80d91a96017c2fa4015932609a2008c26104ca20ea001c00304b2018a003c0d10be615942fa4003802a004406f8007000600840418bd1049e30ba00ac011003203442f985f500fa096c04f400b81a217cc2fa807d0015004600880df0006008400380370105004600a801110761f742158057107a001402140118022011c3fd4011802a00dc008401f920e0014482401181be005401a8011010605e405e80b1014a007c44782290bb225cc08486991276117c22b86a50d761e04083887d189a0aea00fc01f00ae)) (q (ReplayFast.packedGroup 4 0x27943978739040208244a989970d4600c462380131be20262003c2551b51001605d82db111e036c4e7400180b6000c2e98037000e0924000808302f204244ba888f000e015400b854100d200140044007800e029a000c037001e000c2e385d305b6092404180010a92300c0d5801a800300dc124808302f2000401940098492247c04b80270011000605282490106005422f8457006e003c00185c70ba600442a085470002223c00bc2550011000613480bf0d3e18cc35087290d32265c352827f0d1a09e40bc8007002a000c6238229011203c414480010c9600bc249806f0359002602a82bd051e0022007c00f006e092404181790212023a004c01700aa247c00481f513a606fc13e80a903a9003e1248083006e02f401b8249010605e40088033014a005422f84570006151c00e8269017e124c25f80190d961a8400783150dae32e200ec039002a117c22b80030ba6151c1348add0f1202fa00cc007014e0054001848b0926089c00f4009801201340358e3c802f015406380c50046059c03281bd00520752008c2530021000600080910049004612a87f8801b0084003c003000e003412a80de800f005400b80c300060f2c00680df0022249445d80070492020c51e824b139e223c11482390d421a7c31a8947003201b4613891f032e) (ReplayFast.packedGroup 1 0x3005a000412a88ba8003015400a800300220004006800b017609240028083045200e412a87cf044628f40038a3509da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287717 : (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) p2287717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h91 h92 h113 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3961 u14 14) u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1189,Z2201,Z3230⟩,⟨⟨(R u71 Z369 71),Z4054,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1499 u89 89) u125 125),Z2373,Z3510⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,(R u50 Z1732 50),(R (R Z2618 u49 49) u52 52),Z3719⟩,⟨Z895,Z1958,Z2834,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3980 u22 22),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1223,Z2260,Z3321⟩,⟨⟨Z456,Z4072,Z456,Z456⟩,Z1546,Z2406,Z3569⟩,⟨⟨(R u71 Z746 71),Z4163,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1819,Z2692,Z3758⟩,⟨Z976,Z2031,(R (R Z2881 u52 52) u64 64),(R Z3902 u22 22)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3999 u22 22),(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1339 u89 89) u122 122),(R u37 Z2281 37),Z3380⟩,⟨⟨(R Z541 u73 73),Z4103,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1582,(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z794,Z1865,Z2753,Z3789⟩,⟨Z1058,(R u57 Z2074 57),(R u57 Z2925 57),Z3924⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4019,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 Z1437 92),Z2346,Z3437⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4123,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 (R u113 Z2525 113) 121),Z3666⟩,⟨(R Z833 u49 49),Z1905,(R Z2801 u114 114),Z3830⟩,⟨(R u7 Z1137 7),(R Z2165 u105 105),(R u57 Z3123 57),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3966 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1201,(R (R Z2220 u105 105) u123 123),(R Z3234 u64 64)⟩,⟨⟨(R u1 Z392 1),Z4058,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1531,Z2380,Z3519⟩,⟨⟨(R u7 Z710 7),Z4145,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u113 Z2623 113),Z3733⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),Z2843,Z3880⟩⟩,⟨⟨⟨Z155,Z3985,Z155,Z155⟩,(R u57 Z1242 57),Z2264,Z3325⟩,⟨⟨Z485,Z4077,Z485,Z485⟩,Z1553,Z2414,Z3593⟩,⟨⟨Z764,Z4167,Z764,Z764⟩,(R Z1840 u44 44),(R Z2699 u114 114),Z3762⟩,⟨(R (R Z994 u28 28) u52 52),Z2048,Z2886,Z3908⟩⟩,⟨⟨⟨Z288,(R Z4005 u22 22),Z288,Z288⟩,(R u92 (R u91 Z1421 91) 92),Z2299,Z3386⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u91 Z1586 91),(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨Z799,Z1869,(R u50 Z2764 50),Z3803⟩,⟨(R Z1075 u69 69),Z2086,(R u57 Z3011 57),Z3930⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4024,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1446 92),Z2358,Z3446⟩,⟨⟨(R (R Z646 u69 69) u73 73),(R Z4127 u60 60),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2560 50),Z3690⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2806,Z3835⟩,⟨(R u7 Z1146 7),(R Z2169 u122 122),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3971 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1209,Z2252,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z405 1),Z4063,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1535,Z2386,Z3545⟩,⟨⟨(R u7 Z720 7),(R Z4150 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1787,Z2678,Z3746⟩,⟨(R u91 Z948 91),(R u101 (R u71 Z2000 71) 101),Z2855,Z3885⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,(R u57 Z1254 57),Z2268,Z3333⟩,⟨⟨Z493,Z4085,Z493,Z493⟩,Z1562,Z2424,Z3611⟩,⟨Z776,Z1848,(R u37 Z2716 37),Z3776⟩,⟨Z1019,Z2053,Z2908,Z3915⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4009 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 (R u91 Z1425 91) 92),(R (R Z2325 u105 105) u125 125),Z3408⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4112,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1594,Z2468,Z3653⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R Z2777 u22 22),Z3821⟩,⟨Z1123,Z2135,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4029,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1471 u30 30),Z2365,Z3483⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3707⟩,⟨Z866,(R u101 Z1933 101),Z2815,Z3854⟩,⟨(R u71 Z1167 71),Z2188,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1217,Z2256,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z444,Z4068,Z444,Z444⟩,Z1542,Z2394,Z3563⟩,⟨⟨(R u71 Z739 71),(R Z4159 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1813 u97 97),Z2682,Z3754⟩,⟨Z966,Z2025,Z2863,(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z163,Z3995,Z163,Z163⟩,(R (R Z1312 u28 28) u58 58),Z2273,Z3351⟩,⟨⟨(R Z519 u27 27),Z4095,(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1574 u27 27),Z2433,Z3615⟩,⟨Z785,Z1853,(R u101 Z2736 101),Z3783⟩,⟨(R (R Z1046 u5 5) u22 22),Z2057,(R u57 Z2919 57),Z3920⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4014 u22 22) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u91 Z1429 91) 92),Z2335,Z3432⟩,⟨⟨(R u92 Z589 92),Z4116,(R u92 Z589 92),(R u92 Z589 92)⟩,Z1603,(R Z2484 u128 128),Z3660⟩,⟨(R u1 Z814 1),(R u101 Z1895 101),Z2793,Z3826⟩,⟨Z1128,(R Z2142 u58 58),(R u57 Z3112 57),Z3938⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4033,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1495 u89 89) u125 125),Z2369,Z3505⟩,⟨⟨Z690,Z4136,Z690,Z690⟩,(R u50 Z1726 50),Z2614,Z3713⟩,⟨(R u50 Z879 50),(R u101 Z1938 101),Z2829,Z3868⟩,⟨(R u71 Z1175 71),(R Z2192 u44 44),(R (R Z3209 u122 122) u125 125),(R Z3957 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3962 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1191,(R (R Z2217 u105 105) u123 123),Z3231⟩,⟨⟨(R u71 Z370 71),Z4055,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1528,Z2374,Z3512⟩,⟨⟨Z704,Z4142,Z704,Z704⟩,Z1734,(R Z2619 u52 52),Z3721⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 (R u7 Z1962 7) 37),Z2837,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3981,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1224,Z2261,Z3322⟩,⟨⟨Z460,Z4074,Z460,Z460⟩,Z1547,Z2407,Z3570⟩,⟨⟨(R u71 Z749 71),Z4164,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1822,Z2693,Z3759⟩,⟨Z982,Z2033,(R Z2883 u64 64),Z3903⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4001 u22 22),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u92 (R u91 Z1372 91) 92),(R u37 Z2285 37),Z3382⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,Z1583,(R Z2457 u44 44),Z3620⟩,⟨Z795,Z1866,(R u50 Z2754 50),Z3791⟩,⟨Z1060,(R u57 Z2076 57),(R u57 Z2928 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4020,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 Z1438 92),(R Z2351 u14 14),Z3439⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4124,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 (R u113 Z2529 113) 121),Z3668⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R Z2802 u114 114),Z3831⟩,⟨(R u7 Z1139 7),(R (R Z2166 u105 105) u122 122),(R u57 Z3124 57),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3968 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1202,(R (R Z2222 u105 105) u123 123),(R Z3235 u64 64)⟩,⟨⟨(R u1 Z395 1),Z4060,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1532,Z2382,Z3521⟩,⟨⟨(R u7 Z713 7),Z4146,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2626,Z3739⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1988 71) 101),Z2847,Z3881⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,(R u57 Z1244 57),Z2265,Z3327⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4078,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1555,Z2415,Z3596⟩,⟨Z765,(R (R Z1842 u44 44) u52 52),Z2700,Z3763⟩,⟨(R (R Z995 u28 28) u52 52),Z2049,Z2891,Z3909⟩⟩,⟨⟨⟨Z289,(R Z4006 u22 22),Z289,Z289⟩,(R u92 (R u91 Z1422 91) 92),(R u101 Z2304 101),Z3388⟩,⟨⟨(R Z567 u28 28),Z4109,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u91 Z1590 91),(R (R Z2461 u44 44) u64 64),Z3645⟩,⟨Z800,Z1870,(R u50 Z2765 50),Z3809⟩,⟨Z1104,Z2117,(R u57 Z3013 57),Z3931⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4025,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1447,Z2359,Z3449⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4128,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1656 u128 128),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3696⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1911 37),Z2807,Z3837⟩,⟨(R u7 Z1148 7),Z2170,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3972 u14 14),Z88,Z88⟩,Z1210,Z2253,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,Z1536,Z2388,Z3547⟩,⟨⟨(R u7 Z722 7),Z4151,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1788,Z2679,Z3749⟩,⟨(R u91 Z952 91),Z2011,Z2858,Z3886⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,Z1288,Z2269,Z3335⟩,⟨⟨Z494,Z4087,Z494,Z494⟩,Z1563,Z2427,Z3612⟩,⟨Z777,Z1849,(R Z2722 u49 49),Z3778⟩,⟨Z1023,Z2054,(R Z2909 u128 128),Z3916⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4010 u22 22),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R u91 Z1426 91) 92),Z2329,Z3424⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4113,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1595,Z2479,Z3654⟩,⟨Z805,(R u101 Z1889 101),Z2781,Z3823⟩,⟨Z1125,(R (R Z2138 u44 44) u58 58),(R u57 Z3106 57),Z3935⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4030,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1472 u30 30),Z2366,Z3498⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,Z1712,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3708⟩,⟨(R u50 Z868 50),(R u101 Z1934 101),Z2817,Z3857⟩,⟨(R u71 Z1171 71),Z2189,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3977 u14 14) u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1220,Z2257,Z3317⟩,⟨⟨Z450,Z4069,Z450,Z450⟩,Z1543,Z2395,Z3564⟩,⟨⟨(R u71 Z740 71),Z4160,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1814 u97 97),Z2683,Z3755⟩,⟨Z970,Z2028,Z2869,Z3899⟩⟩,⟨⟨⟨Z164,(R Z3996 u60 60),Z164,Z164⟩,(R (R Z1313 u30 30) u58 58),Z2275,Z3353⟩,⟨⟨(R u91 Z525 91),(R Z4097 u60 60),(R u91 Z525 91),(R u91 Z525 91)⟩,(R Z1579 u27 27),Z2434,Z3616⟩,⟨Z787,Z1854,(R u113 (R u101 Z2738 101) 113),Z3784⟩,⟨Z1050,Z2060,(R u57 Z2921 57),Z3921⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4015 u22 22),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R u91 Z1430 91) 92),Z2340,Z3433⟩,⟨⟨Z594,Z4117,Z594,Z594⟩,Z1606,(R Z2485 u128 128),Z3661⟩,⟨(R u1 Z817 1),(R u101 Z1896 101),Z2794,Z3827⟩,⟨Z1129,(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57),(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4050,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1496 u89 89) u125 125),Z2370,Z3506⟩,⟨⟨Z699,(R Z4137 u60 60),Z699,Z699⟩,Z1727,(R (R Z2615 u49 49) u52 52),Z3715⟩,⟨(R u50 Z880 50),(R u101 Z1939 101),Z2830,Z3873⟩,⟨Z1177,(R Z2193 u44 44),(R (R Z3210 u122 122) u128 128),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3964 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1199,(R Z2218 u105 105),(R Z3232 u64 64)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,Z1529,Z2375,Z3514⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1749,(R Z2620 u49 49),Z3722⟩,⟨Z917,(R u37 (R u7 Z1971 7) 37),Z2839,Z3878⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,Z1227,Z2262,Z3323⟩,⟨⟨Z478,Z4075,Z478,Z478⟩,Z1549,Z2409,Z3589⟩,⟨⟨(R u71 Z751 71),(R Z4165 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1831,(R Z2696 u114 114),Z3760⟩,⟨(R Z991 u28 28),Z2034,(R (R Z2884 u52 52) u64 64),Z3904⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z4002 u22 22),(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R u92 (R u91 Z1373 91) 92),(R u37 Z2291 37),Z3384⟩,⟨⟨Z547,Z4105,Z547,Z547⟩,(R u91 Z1584 91),(R (R Z2458 u44 44) u64 64),Z3632⟩,⟨Z797,Z1867,Z2755,Z3792⟩,⟨Z1067,(R u57 Z2080 57),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3926⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4022,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1439 92),(R Z2353 u14 14),Z3443⟩,⟨⟨Z628,Z4125,Z628,Z628⟩,(R (R Z1630 u30 30) u64 64),(R u121 (R u113 Z2532 113) 121),Z3670⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),(R Z2804 u114 114),Z3832⟩,⟨(R u7 Z1143 7),(R (R Z2167 u105 105) u122 122),Z3158,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3969 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u22 22),Z2250,(R Z3236 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1533,Z2383,Z3524⟩,⟨⟨(R u7 Z714 7),Z4148,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1765,(R u113 Z2633 113),Z3743⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),Z2850,Z3882⟩⟩,⟨⟨⟨Z157,Z3988,Z157,Z157⟩,(R u57 Z1245 57),Z2266,Z3328⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4079,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1556,Z2418,Z3609⟩,⟨Z768,(R (R Z1843 u44 44) u52 52),(R u37 Z2703 37),Z3764⟩,⟨(R (R Z996 u28 28) u52 52),Z2051,(R Z2906 u128 128),Z3910⟩⟩,⟨⟨⟨Z293,(R Z4007 u22 22),Z293,Z293⟩,(R u92 (R u91 Z1423 91) 92),(R u101 Z2311 101),Z3390⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4110,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u91 Z1591 91),Z2463,Z3651⟩,⟨Z802,(R u37 Z1883 37),Z2767,Z3816⟩,⟨Z1109,Z2122,(R (R Z3024 u27 27) u60 60),Z3932⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4026,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1469 u30 30),Z2361,Z3469⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4129,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3701⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1913 37),Z2808,Z3841⟩,⟨(R u7 Z1149 7),Z2183,(R (R Z3183 u30 30) u58 58),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3973 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,Z2254,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z440,Z4065,Z440,Z440⟩,Z1540,Z2389,Z3550⟩,⟨⟨(R u7 Z723 7),Z4152,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1791,Z2680,Z3752⟩,⟨(R u91 Z954 91),Z2022,Z2859,Z3895⟩⟩,⟨⟨⟨Z161,Z3992,Z161,Z161⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2270,Z3337⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,Z1568,Z2430,Z3613⟩,⟨Z778,Z1850,(R u101 Z2729 101),Z3780⟩,⟨Z1041,Z2055,(R Z2910 u128 128),Z3918⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4012 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R u91 Z1427 91) 92),Z2330,Z3425⟩,⟨⟨(R u92 Z575 92),Z4114,(R u92 Z575 92),(R u92 Z575 92)⟩,(R u91 Z1597 91),(R Z2482 u128 128),Z3656⟩,⟨Z809,(R u101 Z1891 101),Z2783,Z3824⟩,⟨Z1126,(R (R Z2140 u44 44) u58 58),(R u57 Z3110 57),Z3936⟩⟩,⟨⟨⟨Z360,(R Z4031 u60 60),Z360,Z360⟩,Z1487,Z2367,Z3500⟩,⟨⟨Z685,Z4133,Z685,Z685⟩,Z1723,Z2594,Z3710⟩,⟨(R u50 Z873 50),(R u101 Z1936 101),Z2821,Z3861⟩,⟨(R u71 Z1172 71),Z2190,(R (R (R Z3207 u122 122) u125 125) u128 128),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3978 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1221,Z2258,Z3318⟩,⟨⟨Z454,Z4070,Z454,Z454⟩,Z1544,Z2401,Z3566⟩,⟨⟨(R u71 Z742 71),Z4161,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1817 u97 97),Z2690,Z3756⟩,⟨Z971,Z2029,Z2875,Z3900⟩⟩,⟨⟨⟨Z185,Z3997,Z185,Z185⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2276,Z3359⟩,⟨⟨(R u91 Z529 91),Z4099,(R u91 Z529 91),(R u91 Z529 91)⟩,(R u91 Z1580 91),Z2435,Z3617⟩,⟨Z788,Z1856,(R u101 Z2742 101),Z3786⟩,⟨Z1051,(R u57 Z2067 57),(R u57 Z2922 57),Z3922⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4016 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1435 92),Z2341,Z3434⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,Z1614,(R Z2486 u128 128),Z3663⟩,⟨(R u1 Z823 1),(R u101 Z1901 101),Z2795,Z3828⟩,⟨(R u7 Z1132 7),Z2161,(R u57 Z3117 57),Z3940⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4051,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1497 u125 125),Z2371,Z3508⟩,⟨⟨Z700,Z4138,Z700,Z700⟩,(R u50 Z1728 50),(R (R Z2616 u49 49) u52 52),Z3716⟩,⟨(R u50 Z884 50),(R u101 Z1940 101),Z2832,Z3874⟩,⟨Z1182,(R Z2194 u44 44),Z3211,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z3965 u14 14),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1200,(R (R Z2219 u105 105) u123 123),(R Z3233 u64 64)⟩,⟨⟨(R u1 Z389 1),Z4057,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1530,Z2377,Z3515⟩,⟨⟨(R u7 Z707 7),(R Z4144 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 Z2621 113),Z3724⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),Z2841,Z3879⟩⟩,⟨⟨⟨Z152,Z3984,Z152,Z152⟩,Z1228,Z2263,Z3324⟩,⟨⟨Z479,(R Z4076 u60 60),Z479,Z479⟩,Z1552,Z2411,Z3591⟩,⟨⟨Z758,(R Z4166 u60 60),Z758,Z758⟩,(R (R Z1839 u44 44) u52 52),(R Z2697 u114 114),Z3761⟩,⟨(R (R Z992 u28 28) u52 52),Z2035,(R (R Z2885 u52 52) u64 64),Z3907⟩⟩,⟨⟨⟨Z287,(R Z4003 u22 22),Z287,Z287⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2294 37),Z3385⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,(R u91 Z1585 91),(R Z2459 u64 64),Z3635⟩,⟨Z798,Z1868,(R u50 Z2758 50),Z3801⟩,⟨(R Z1072 u69 69),(R u57 Z2083 57),(R u57 Z3010 57),Z3929⟩⟩,⟨⟨⟨Z334,Z4023,Z334,Z334⟩,(R u92 Z1440 92),Z2356,Z3445⟩,⟨⟨Z635,(R Z4126 u60 60),Z635,Z635⟩,(R (R Z1631 u28 28) u64 64),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3689⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1908 37),(R Z2805 u114 114),Z3833⟩,⟨(R u7 Z1145 7),(R (R Z2168 u105 105) u122 122),(R (R Z3179 u58 58) u64 64),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3970 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1206 u22 22),Z2251,Z3257⟩,⟨⟨(R u1 Z401 1),(R Z4062 u60 60),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1534,Z2385,Z3525⟩,⟨⟨(R u7 Z716 7),Z4149,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1773,(R Z2645 u123 123),Z3745⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),Z2853,Z3883⟩⟩,⟨⟨⟨Z158,Z3989,Z158,Z158⟩,(R u57 Z1253 57),Z2267,Z3331⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4082,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1557,Z2420,Z3610⟩,⟨Z775,(R (R Z1844 u44 44) u52 52),(R u37 Z2710 37),Z3775⟩,⟨(R u92 Z1005 92),Z2052,(R Z2907 u128 128),Z3913⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4008 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 (R u91 Z1424 91) 92),(R u101 Z2317 101),Z3395⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4111 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u91 Z1592 91),Z2466,Z3652⟩,⟨Z803,(R u37 Z1885 37),(R u50 Z2770 50),Z3820⟩,⟨Z1122,Z2126,(R u92 Z3098 92),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4027,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1470 u30 30),Z2362,Z3481⟩,⟨⟨Z680,Z4130,Z680,Z680⟩,(R u37 (R u1 Z1672 1) 37),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3703⟩,⟨Z864,(R u101 Z1932 101),Z2811,Z3853⟩,⟨(R u71 Z1163 71),Z2187,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3975 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1215,Z2255,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z443,Z4067,Z443,Z443⟩,Z1541,Z2392,Z3551⟩,⟨⟨(R u7 Z725 7),Z4158,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1799,Z2681,Z3753⟩,⟨(R u91 Z958 91),Z2023,Z2862,Z3896⟩⟩,⟨⟨⟨Z162,Z3994,Z162,Z162⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2271,Z3339⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,Z1569,Z2432,Z3614⟩,⟨(R Z780 u14 14),Z1851,(R u113 (R u101 Z2732 101) 113),Z3782⟩,⟨(R (R Z1044 u5 5) u22 22),Z2056,(R Z2911 u128 128),Z3919⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4013 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u91 Z1428 91) 92),Z2332,Z3427⟩,⟨⟨(R u92 Z586 92),Z4115,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u91 Z1598 91),Z2483,Z3658⟩,⟨Z811,(R u101 Z1892 101),Z2788,Z3825⟩,⟨Z1127,(R (R Z2141 u44 44) u58 58),(R u57 Z3111 57),Z3937⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4032,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1494 u89 89),Z2368,Z3501⟩,⟨⟨Z688,Z4135,Z688,Z688⟩,(R u50 Z1724 50),Z2612,Z3712⟩,⟨Z878,(R u101 Z1937 101),Z2824,Z3866⟩,⟨(R u71 Z1174 71),(R Z2191 u44 44),(R (R Z3208 u125 125) u128 128),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3979 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1222,Z2259,Z3319⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1545,Z2404,Z3568⟩,⟨⟨(R u71 Z745 71),(R Z4162 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1818,Z2691,Z3757⟩,⟨Z973,Z2030,(R (R Z2880 u52 52) u64 64),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z186,Z3998,Z186,Z186⟩,(R u92 Z1326 92),(R u37 Z2278 37),Z3375⟩,⟨⟨(R u91 Z538 91),Z4101,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1581,Z2437,Z3618⟩,⟨Z791,Z1858,(R u113 (R u101 Z2745 101) 113),Z3787⟩,⟨Z1054,(R u57 Z2070 57),(R u57 Z2924 57),Z3923⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4018,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1436 92),Z2343,Z3436⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,(R (R Z1627 u28 28) u30 30),(R Z2487 u128 128),Z3665⟩,⟨(R u1 Z825 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2799,Z3829⟩,⟨(R u7 Z1135 7),(R (R Z2164 u105 105) u122 122),(R u57 Z3118 57),(R Z3941 u22 22)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4053,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1498 u89 89) u125 125),Z2372,Z3509⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,(R u50 Z1729 50),(R (R Z2617 u49 49) u52 52),Z3718⟩,⟨Z891,Z1957,Z2833,Z3875⟩,⟨Z1187,(R Z2195 u44 44),Z3229,(R Z3960 u14 14)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287717 ok2287717)
