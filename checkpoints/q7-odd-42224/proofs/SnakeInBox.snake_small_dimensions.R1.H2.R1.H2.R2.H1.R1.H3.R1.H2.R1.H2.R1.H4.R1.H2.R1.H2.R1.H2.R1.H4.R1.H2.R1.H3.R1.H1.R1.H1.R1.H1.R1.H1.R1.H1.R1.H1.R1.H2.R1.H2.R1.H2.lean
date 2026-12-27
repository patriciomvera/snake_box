import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2449254 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482797626) (lf 155653) (lf 155653)) (lf 4228243499) (lf 123709085524113) (lf 16577781943)) (node (node (lf 5436088337) (lf 17047347326) (lf 5436088337) (lf 5436088337)) (lf 9076653869361651925158) (lf 16980386013) (lf 3350935)) (node (lf 12819095707) (lf 140200551833775) (lf 1062977070778040516) (lf 3293515)) (node (lf 56628540203047) (lf 128107132035271) (lf 15906726061) (lf 17046757502))) (node (node (node (lf 1237127) (lf 13893107776) (lf 1237127) (lf 1237127)) (lf 1450033) (lf 5704925252) (lf 16980598971)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 4501284810151336165402) (lf 123710025162911) (lf 3244315)) (node (lf 10625756967207516225552) (lf 35738154827808) (lf 8781695141208057757862) (lf 3293535)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 69826438324271) (lf 16912449560))) (node (node (node (lf 79791760605864921497911300) (lf 15033172035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686289) (lf 15034163414) (lf 16980590828)) (node (lf 1269787) (lf 35738356244527) (lf 123710025212113) (lf 3162411)) (node (lf 3615787041520735256611) (lf 1859779) (lf 128108608659657) (lf 196615)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 16040927441) (lf 138549740404776))) (node (node (node (lf 9961593105864873607174) (lf 126457259802696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 1810525) (lf 140203773386943)) (node (lf 120957017735308) (lf 96114251527134608588390430) (lf 106993846205060452603936802) (lf 3162431)) (node (lf 11342749859) (lf 98531217785703672605851654) (lf 7449960491) (lf 1695751)) (node (lf 1053944579064422562) (lf 909391) (lf 67076786634802) (lf 17047060606)))) (node (node (node (node (lf 1335431) (lf 13893058618) (lf 1335431) (lf 1335431)) (lf 7449600047) (lf 1728595) (lf 8523849851)) (node (node (lf 10805715081) (lf 15435874388) (lf 10805715081) (lf 10805715081)) (lf 9076653868811560468630) (lf 53332690034775) (lf 3162383)) (node (lf 14966841503) (lf 9371810785588751548574) (lf 1062977070777794724) (lf 3244369)) (node (lf 100616656707747) (lf 119311039013001) (lf 16980484325) (lf 12482723864))) (node (node (node (lf 13745036271621) (lf 125357211287616) (lf 13745036271621) (lf 13745036271621)) (lf 1369129474381430800) (lf 47834326425623) (lf 16846250171)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 138001528610987) (lf 140202699612319) (lf 3211553)) (node (lf 12953329809) (lf 106115624272048) (lf 1908841) (lf 3178861)) (node (lf 468400752277372964) (lf 1925325) (lf 13503584176538181550126) (lf 102265856147496))) (node (node (node (lf 109962438189190) (lf 15435874371) (lf 109962438189190) (lf 109962438189190)) (lf 12953460881) (lf 6376104027) (lf 2089087)) (node (lf 14698143899) (lf 35738356211743) (lf 8302034753247350751392) (lf 3326251)) (node (lf 15235063971) (lf 46734143692805) (lf 128108608430249) (lf 1409031)) (node (lf 1342104577880973346) (lf 14027432077) (lf 130857723298000) (lf 12886310976))) (node (node (node (lf 1695889) (lf 1695828) (lf 1695889) (lf 1695889)) (lf 12349489316) (lf 53332555767885) (lf 1148555359906676926)) (node (lf 6375612447) (lf 106115691405471) (lf 15772475619) (lf 3195205)) (node (lf 11611218085) (lf 8486430125394151096454) (lf 15906726115) (lf 1106004)) (node (lf 97318390243469) (lf 1958095) (lf 2023603) (lf 13087719478)))) (node (node (node (node (lf 4630585349) (lf 125356808634426) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 6107619411) (lf 8523833451)) (node (node (lf 3422740499) (lf 125358687682646) (lf 3422740499) (lf 3422740499)) (lf 12953526441) (lf 69825364418591) (lf 3293455)) (node (lf 53328528793625) (lf 1581121) (lf 61029808365607) (lf 3195229)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 16980484269) (lf 13422362648))) (node (node (node (lf 40133852209157) (lf 13423370312) (lf 40133852209157) (lf 40133852209157)) (lf 106114751783081) (lf 51682885550102) (lf 68727732019261)) (node (lf 117658348609670) (lf 1126004372998013082) (lf 1843297) (lf 3195173)) (node (lf 1008911880453079184) (lf 1597507) (lf 7047274569) (lf 3244399)) (node (lf 128104447402149) (lf 1925315) (lf 16040911023) (lf 109962437656616))) (node (node (node (lf 112161729937549) (lf 17046683715) (lf 112161729937549) (lf 112161729937549)) (lf 3691405331) (lf 14967087323) (lf 69827176546398)) (node (lf 10805797005) (lf 34638576148527) (lf 1013430876934635680) (lf 3195187)) (node (lf 15235113123) (lf 97926681079912863791333380) (lf 15638012073) (lf 12482723847)) (node (lf 102816082665643) (lf 15906611405) (lf 130857454665904) (lf 1409103))) (node (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 12839366271999406669900) (lf 3187075)) (node (lf 6375596055) (lf 140200686117047) (lf 1876069) (lf 3211591)) (node (lf 25841275035683) (lf 44535120453641) (lf 9224444023324234498218) (lf 15033491552)) (node (lf 1062946280693907596) (lf 53331750363153) (lf 1859795) (lf 12214501430)))) (node (node (node (node (lf 188423) (lf 12885450816) (lf 188423) (lf 188423)) (lf 12819226791) (lf 119861130453186) (lf 8255135803)) (node (node (lf 17044108140563) (lf 125359358771296) (lf 17044108140563) (lf 17044108140563)) (lf 67624193466427) (lf 123710025195735) (lf 3277079)) (node (lf 53330676293657) (lf 35738221944865) (lf 468430992672604198) (lf 3162463)) (node (lf 6715398561535624495238) (lf 745551) (lf 139104127393965) (lf 14362001432))) (node (node (node (lf 40134926016521) (lf 688195) (lf 40134926016521) (lf 40134926016521)) (lf 97318390276241) (lf 9076770979996205891734) (lf 68727664902204)) (node (lf 2147688470) (lf 173731159187514) (lf 53332622934096) (lf 3211559)) (node (lf 3422855203) (lf 811075) (lf 7047258153) (lf 3342703)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 140203773452463) (lf 117659019165736))) (node (node (node (lf 647185) (lf 13422461000) (lf 647185) (lf 647185)) (lf 1499315) (lf 14967070931) (lf 572024230268092478)) (node (lf 14832328845) (lf 69823216705567) (lf 6778806307) (lf 3244349)) (node (lf 55528088969221) (lf 125358017388738) (lf 7315742819) (lf 1597447)) (node (lf 102816082649251) (lf 1695823) (lf 1007667) (lf 15033794656))) (node (node (node (lf 2214731785) (lf 15436734566) (lf 2214731785) (lf 2214731785)) (lf 34088551759894) (lf 15101305051) (lf 3252619)) (node (lf 10805829783) (lf 105015911309471) (lf 486445941139456068) (lf 3162443)) (node (lf 56628003282983) (lf 468414498119122952) (lf 1639370194860933196) (lf 15436144742)) (node (lf 3288719399) (lf 14027432137) (lf 17114783975) (lf 126456051843126))))) (node (node (node (node (node (lf 286725) (lf 13087752250) (lf 286725) (lf 286725)) (lf 7449468971) (lf 14027399313) (lf 16577650871)) (node (node (lf 5436219409) (lf 14362001492) (lf 5436219409) (lf 5436219409)) (lf 9076653869361651925142) (lf 16980353229) (lf 3178761)) (node (lf 14966579355) (lf 140200551833759) (lf 1062977070778040484) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 128107668906183) (lf 139104127639781) (lf 11274616856))) (node (node (node (lf 1368199) (lf 12885590080) (lf 1368199) (lf 1368199)) (lf 35737416622121) (lf 50583239802948) (lf 17114816747)) (node (node (lf 47832447000599) (lf 138553766936676) (lf 47832447000599) (lf 47832447000599)) (lf 4501275802401721630746) (lf 140202833862815) (lf 3277083)) (node (lf 12953329823) (lf 106115691389105) (lf 9076843046387410583718) (lf 3318163)) (node (lf 26940786647049) (lf 1695949) (lf 69826438291503) (lf 17046683672))) (node (node (node (lf 110512261177481) (lf 15033983072) (lf 110512261177481) (lf 110512261177481)) (lf 106114751733905) (lf 14564376776) (lf 16980590812)) (node (lf 1270064574955216914) (lf 35738356244511) (lf 123710025212065) (lf 3195179)) (node (lf 11208532131) (lf 1613893) (lf 128108608659625) (lf 1105944)) (node (lf 1400875) (lf 7315628109) (lf 16040927409) (lf 139649252048936))) (node (node (node (lf 1187975) (lf 138551887888456) (lf 1187975) (lf 1187975)) (lf 12550824099) (lf 53332555817045) (lf 1148555360443678942)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 15504023779) (lf 3277119)) (node (lf 11611185315) (lf 98531217821735768159698950) (lf 7181459499) (lf 1105999)) (node (lf 97318390292645) (lf 1712335) (lf 2056439) (lf 102266795671606)))) (node (node (node (node (lf 1597603) (lf 12482936890) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 5839167571) (lf 8389615723)) (node (node (lf 11879587985) (lf 16912449620) (lf 11879587985) (lf 11879587985)) (lf 12953526455) (lf 69825498701915) (lf 3211535)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 1892455) (lf 3342673)) (node (lf 127004935774371) (lf 128107668906121) (lf 15906676941) (lf 12885426200))) (node (node (node (lf 22541129293829) (lf 126456722931776) (lf 22541129293829) (lf 22541129293829)) (lf 97318524526761) (lf 51682885648454) (lf 16846119099)) (node (node (lf 84023517546408279781031942) (lf 139654889193596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855786745484361882) (lf 140202699579551) (lf 3293473)) (node (lf 15100813457) (lf 106115624272032) (lf 7047274597) (lf 3260781)) (node (lf 468396903785332744) (lf 1794255) (lf 16040943847) (lf 105564391079976))) (node (node (node (lf 11611021453) (lf 15436636262) (lf 11611021453) (lf 11611021453)) (lf 7084346957107568115856) (lf 6241869907) (lf 69827243663455)) (node (lf 14698373275) (lf 69823350956087) (lf 1013431976714764448) (lf 3178801)) (node (lf 11476983971) (lf 55530236715013) (lf 15638241481) (lf 1409159)) (node (lf 1342130966160039970) (lf 14832738501) (lf 130857723297968) (lf 1409091))) (node (node (node (lf 1302663) (lf 14362001487) (lf 1302663) (lf 1302663)) (lf 1499191) (lf 68725987057749) (lf 1148553160883421374)) (node (lf 2080595991) (lf 140200686117051) (lf 15504007331) (lf 3227973)) (node (lf 15369314469) (lf 1646665) (lf 15906726059) (lf 14362001415)) (node (lf 130303739076749) (lf 1712209) (lf 2056419) (lf 109963377180726)))) (node (node (node (node (lf 4630814725) (lf 126456320278586) (lf 4630814725) (lf 4630814725)) (lf 11745452199) (lf 5839151123) (lf 8523833435)) (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 105565532897448) (lf 105784551419033653416149022) (lf 3326223)) (node (lf 53330676293663) (lf 35738356260913) (lf 61029808136231) (lf 3244381)) (node (lf 100617059360931) (lf 8560262138234951729288) (lf 15906480301) (lf 647192))) (node (node (node (lf 40134925950981) (lf 1695811) (lf 40134925950981) (lf 40134925950981)) (lf 11879702697) (lf 9076798002144061571270) (lf 68727731888189)) (node (lf 117659959222406) (lf 1126002723126591642) (lf 53332690051153) (lf 3309861)) (node (lf 1335331) (lf 565315) (lf 7047274537) (lf 3260783)) (node (lf 101716705222823) (lf 1925339) (lf 17114718383) (lf 11274936360))) (node (node (node (lf 139271) (lf 17047249022) (lf 139271) (lf 139271)) (lf 3959840803) (lf 14832853203) (lf 69827176546366)) (node (lf 14832378011) (lf 34638576148511) (lf 1859683) (lf 3309875)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 1049465172316979368) (lf 12483354682)) (node (lf 102815948431523) (lf 14832738445) (lf 129757943038128) (lf 1695916))) (node (node (node (lf 1695919) (lf 15301640271) (lf 1695919) (lf 1695919)) (lf 34088551858214) (lf 12839492374438441861196) (lf 3195139)) (node (lf 6375858207) (lf 140200686117039) (lf 59930162520133) (lf 3227975)) (node (lf 30239321546787) (lf 44535120437257) (lf 1941613) (lf 15301640199)) (node (lf 1062944631225090188) (lf 12396576851988690042896) (lf 1859763) (lf 117659958689846)))) (node (node (node (node (lf 319495) (lf 13087801408) (lf 319495) (lf 319495)) (lf 16040452263) (lf 51132995625029) (lf 17114833147)) (node (node (lf 30238247673875) (lf 126458870415456) (lf 30238247673875) (lf 30238247673875)) (lf 33539064487979) (lf 140202833862875) (lf 3326231)) (node (lf 53330676293649) (lf 35738289143856) (lf 495453140528185382) (lf 3211615)) (node (lf 8486285992611741450374) (lf 876623) (lf 9298226494919463764140) (lf 15033171992))) (node (node (node (lf 40134926082057) (lf 1597524) (lf 40134926082057) (lf 40134926082057)) (lf 11879686313) (lf 9076798002144061472918) (lf 68727664771132)) (node (lf 1677901832) (lf 173731159212093) (lf 53332622934048) (lf 3227943)) (node (lf 6644080675) (lf 1614019) (lf 57731139051561) (lf 3252619)) (node (lf 8560118009301034123428) (lf 6241787981) (lf 9372022478413690945710) (lf 123156577386536))) (node (node (node (lf 385031) (lf 117661166649416) (lf 385031) (lf 385031)) (lf 1532083) (lf 14967070875) (lf 140204578824415)) (node (lf 1319053) (lf 69823216672815) (lf 7181492323) (lf 3277117)) (node (lf 1315073083908046852) (lf 1630279) (lf 7315742763) (lf 1105987)) (node (lf 129205167022243) (lf 663631) (lf 811091) (lf 15302230116))) (node (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 105015777091751) (lf 16980353243) (lf 3285391)) (node (lf 12819112095) (lf 140200551866551) (lf 486445941139456036) (lf 3195211)) (node (lf 56628540153895) (lf 468418346611163144) (lf 1639378441399517260) (lf 16912449543)) (node (lf 4228259887) (lf 15101206733) (lf 17114783959) (lf 138550679928886))))) (node (node (node (node (node (lf 286739) (lf 109963645616186) (lf 286739) (lf 286739)) (lf 4228243495) (lf 15101206673) (lf 1144050110474928310)) (node (node (lf 10805715085) (lf 15033172052) (lf 10805715085) (lf 10805715085)) (lf 9076626847213796245654) (lf 1135030266232520908) (lf 3227913)) (node (lf 12819095703) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 3178833)) (node (lf 88859811120685952352403462) (lf 128107668906181) (lf 130307900350637) (lf 1409048))) (node (node (node (lf 1630343) (lf 117660629778496) (lf 1630343) (lf 1630343)) (lf 35737416572945) (lf 6174711876) (lf 17114816731)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 4501284809600976371738) (lf 140202699612375) (lf 3326235)) (node (lf 15100813471) (lf 106115691389089) (lf 9076870068535266164902) (lf 3342687)) (node (lf 57727649128457) (lf 1679555) (lf 13503516619794991923246) (lf 11544100904))) (node (node (node (lf 92368641532038) (lf 15301640259) (lf 92368641532038) (lf 92368641532038)) (lf 12953460905) (lf 15034163400) (lf 139105000063196)) (node (lf 1270064576834289691) (lf 69823350956091) (lf 123710025113761) (lf 3260715)) (node (lf 11476967587) (lf 46734412161093) (lf 15638257865) (lf 11274616839)) (node (lf 32438747488291) (lf 14832771277) (lf 16040730801) (lf 12215222326))) (node (node (node (lf 1302673) (lf 139651399532616) (lf 1302673) (lf 1302673)) (lf 1515699) (lf 68725987057755) (lf 1148555360443678910)) (node (lf 2214846487) (lf 106115691405495) (lf 15772459235) (lf 3350935)) (node (lf 125905692565667) (lf 127008023060679) (lf 4501501009324950700074) (lf 1695879)) (node (lf 95119232770189) (lf 1695943) (lf 2023651) (lf 105565330604086)))) (node (node (node (node (lf 13020446854) (lf 117660227125306) (lf 13020446854) (lf 13020446854)) (lf 11879702695) (lf 6107603027) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 17046683732) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416639145) (lf 69825498701911) (lf 3244303)) (node (lf 1318945) (lf 9371810785588483047582) (lf 61029942616135) (lf 3227987)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 15906676909) (lf 548888))) (node (node (node (lf 40133315338245) (lf 138551351017536) (lf 40133315338245) (lf 40133315338245)) (lf 106114751783085) (lf 51682885648406) (lf 2072701)) (node (lf 118209782210711) (lf 1126004372998078634) (lf 8265145767599913156766) (lf 3326241)) (node (lf 15101075617) (lf 106115624206496) (lf 57731273498697) (lf 3309933)) (node (lf 468400752277372936) (lf 1925327) (lf 17114718443) (lf 11274838056))) (node (node (node (lf 13758505101) (lf 16912449603) (lf 13758505101) (lf 13758505101)) (lf 3959873587) (lf 6241869851) (lf 69827243663423)) (node (lf 119859250970779) (lf 69823350956079) (lf 1013431976714698912) (lf 3211569)) (node (lf 15235080355) (lf 55531042086981) (lf 15638241449) (lf 12214255623)) (node (lf 1342130966965370923) (lf 15906480325) (lf 1071986469257216176) (lf 1597612))) (node (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 34638307680279) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 6375596059) (lf 106115691372719) (lf 15772442787) (lf 3293509)) (node (lf 15369347237) (lf 44535120453701) (lf 16040943787) (lf 14362402902)) (node (lf 792728653582860428) (lf 53331750395977) (lf 2056403) (lf 12214460470)))) (node (node (node (node (lf 1105927) (lf 138550948364346) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 102157552558725185994768402) (lf 8523833403)) (node (node (lf 369322658980085779) (lf 138552827412566) (lf 369322658980085779) (lf 369322658980085779)) (lf 1531963) (lf 105785658228184424664121374) (lf 3211543)) (node (lf 35736342700049) (lf 35738356260897) (lf 495453140528414790) (lf 3277149)) (node (lf 127005875298467) (lf 647245) (lf 139104127590605) (lf 1695768))) (node (node (node (lf 22541666230281) (lf 1597519) (lf 22541666230281) (lf 22541666230281)) (lf 12953460911) (lf 8191327264458147414166) (lf 68726792364093)) (node (lf 18143619768329) (lf 68723839311931) (lf 53332690051105) (lf 3326245)) (node (lf 2617548835) (lf 581699) (lf 57731273269289) (lf 3285391)) (node (lf 128105521160359) (lf 1053962173398220994) (lf 140203773485287) (lf 13892911144))) (node (node (node (lf 253969) (lf 13422420040) (lf 253969) (lf 253969)) (lf 3959840787) (lf 16846135515) (lf 69827176415294)) (node (lf 1269901) (lf 69823216705591) (lf 6913040483) (lf 3178813)) (node (lf 1351717) (lf 112163609419970) (lf 1925227) (lf 12885426183)) (node (lf 129204227498147) (lf 15906480269) (lf 1007715) (lf 1409108))) (node (node (node (lf 927837191354318982) (lf 15302516836) (lf 927837191354318982) (lf 927837191354318982)) (lf 34088551858198) (lf 12839492372788973043788) (lf 3219847)) (node (lf 3468267126628559306774) (lf 140200686117023) (lf 55531981545509) (lf 3260743)) (node (lf 56627600613411) (lf 468418346611163204) (lf 68726792478821) (lf 15301927012)) (node (lf 1062946280693858444) (lf 12396644407632502292496) (lf 1728691) (lf 123157516910646)))) (node (node (node (node (lf 581639) (lf 109964048269376) (lf 581639) (lf 581639)) (lf 16040583343) (lf 50583239802948) (lf 16980599019)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 4501284810151336230954) (lf 123710025195679) (lf 3162395)) (node (lf 10625612834976808763408) (lf 35738289143840) (lf 9076870068535266394310) (lf 3244383)) (node (lf 8486322024707295297670) (lf 876611) (lf 1957999) (lf 15301640216))) (node (node (node (lf 79790579942186610048679940) (lf 14362001475) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751766673) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 17593863946248) (lf 1564735) (lf 53332622835744) (lf 3260711)) (node (lf 2886000675) (lf 1630403) (lf 7047028777) (lf 3187075)) (node (lf 8560081976655523119240) (lf 7315529805) (lf 16040960233) (lf 125355600674856))) (node (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (lf 1466531) (lf 14698569883) (lf 140204578824383)) (node (lf 1810593) (lf 69823216672799) (lf 6913024035) (lf 3309885)) (node (lf 1315106069256880132) (lf 56630687899719) (lf 7449960547) (lf 1597575)) (node (lf 1053937981860438178) (lf 647239) (lf 811059) (lf 15436447846))) (node (node (node (lf 5435957257) (lf 16913129596) (lf 5435957257) (lf 5435957257)) (lf 101717107859607) (lf 139103322218701) (lf 3293443)) (node (lf 14966595743) (lf 140200551866543) (lf 468429893160960036) (lf 3244363)) (node (lf 30239724199971) (lf 468418346611146760) (lf 15906726117) (lf 16912539772)) (node (lf 7449485359) (lf 14027432081) (lf 17114783927) (lf 139650191573046))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482895930) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 8265082710607389065360) (lf 2056315)) (node (node (lf 14026940557) (lf 15301640276) (lf 14026940557) (lf 14026940557)) (lf 9076653869361651826838) (lf 1826911) (lf 3326217)) (node (lf 14966579351) (lf 9371810785588751548590) (lf 1062975421309026468) (lf 3211601)) (node (lf 96218610196643) (lf 128107668971721) (lf 139104127639725) (lf 12214255640))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (lf 1369121227842846736) (lf 1761367) (lf 17114816699)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 105015911211163) (lf 122610245099679) (lf 3178785)) (node (lf 123708011454623) (lf 869299194036617376) (lf 9076870067985174806694) (lf 3195235)) (node (lf 216195324652584968) (lf 1794253) (lf 13503584176538449985582) (lf 100066832859176))) (node (node (node (lf 109960827576454) (lf 15302418532) (lf 109960827576454) (lf 109960827576454)) (lf 11879653521) (lf 1794139) (lf 16980476124)) (node (lf 12550660251) (lf 35738356211759) (lf 1013431976714764496) (lf 3309867)) (node (lf 12013838499) (lf 55531042054213) (lf 15638257833) (lf 11275395112)) (node (lf 58827831861283) (lf 15906513101) (lf 15638077617) (lf 12483657786))) (node (node (node (lf 1433745) (lf 688207) (lf 1433745) (lf 1433745)) (lf 1515685) (lf 68725718605909) (lf 1148555360443547838)) (node (lf 4228128799) (lf 106115691405487) (lf 15369789603) (lf 3178821)) (node (lf 15369281699) (lf 7896134315035445444742) (lf 16040960235) (lf 688135)) (node (lf 130303739125901) (lf 1827023) (lf 2023635) (lf 12214362166)))) (node (node (node (node (lf 2483101701) (lf 123157785346106) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 5704933395) (lf 8389615675)) (node (node (lf 1812127763) (lf 123159664394326) (lf 1812127763) (lf 1812127763)) (lf 106115288719529) (lf 69825498701855) (lf 3260687)) (node (lf 35736342749209) (lf 9371806279240076607646) (lf 61029808365639) (lf 3178845)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 16980484301) (lf 1597464))) (node (node (node (lf 22541666164741) (lf 139650862661696) (lf 22541666164741) (lf 22541666164741)) (lf 11879702701) (lf 47834259308566) (lf 68727732019293)) (node (lf 100066162565254) (lf 1126004372998078618) (lf 9371954918371161129118) (lf 3178789)) (node (lf 123708011454609) (lf 106115221553312) (lf 57731273498665) (lf 3211631)) (node (lf 468400752277356552) (lf 1794243) (lf 17114718439) (lf 13087604776))) (node (node (node (lf 13758734477) (lf 16913031292) (lf 13758734477) (lf 13758734477)) (lf 3691405347) (lf 6376087579) (lf 69826438225983)) (node (lf 1319067) (lf 69823350956063) (lf 1013431976446263456) (lf 3309873)) (node (lf 12013887651) (lf 55531042021381) (lf 128108474212521) (lf 12214919222)) (node (lf 96218878664867) (lf 13758931085) (lf 130857723101360) (lf 13423181896))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 30239992635415) (lf 68725718556749) (lf 3162371)) (node (lf 4228112407) (lf 106115691372703) (lf 8634112179769926238370) (lf 3342661)) (node (lf 1368103) (lf 40136939708425) (lf 15772442795) (lf 15033171975)) (node (lf 1062946280693907620) (lf 53331750395921) (lf 2056371) (lf 13893025846)))) (node (node (node (node (lf 73735) (lf 139650460008506) (lf 73735) (lf 73735)) (lf 16040452267) (lf 14698602707) (lf 8255266875)) (node (node (lf 1237015) (lf 139652339056726) (lf 1237015) (lf 1237015)) (lf 34638710399027) (lf 105785658223678075989245982) (lf 3227927)) (node (lf 53328528744465) (lf 35738356162593) (lf 495453140528414758) (lf 3342685)) (node (lf 127005875364007) (lf 876621) (lf 130307497500845) (lf 688152))) (node (node (node (lf 40133852274697) (lf 1695939) (lf 40133852274697) (lf 40133852274697)) (lf 106114751766697) (lf 9076798002144061571222) (lf 68727664902236)) (node (lf 17593863946248) (lf 173727132655674) (lf 53332689952801) (lf 3162407)) (node (lf 2885984291) (lf 680003) (lf 7047258185) (lf 3309935)) (node (lf 128105521225897) (lf 1679437) (lf 140203773485231) (lf 11274977320))) (node (node (node (lf 385041) (lf 13893173320) (lf 385041) (lf 385041)) (lf 11289668611578869858322) (lf 14832853147) (lf 69826371108926)) (node (lf 1810587) (lf 69823216705583) (lf 7181475939) (lf 3195197)) (node (lf 55528088969251) (lf 125357748953282) (lf 7449976939) (lf 12886007872)) (node (lf 129205167038635) (lf 8707854109071898083468) (lf 1007699) (lf 14362706006))) (node (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 30239925518358) (lf 139103322218715) (lf 3227907)) (node (lf 10805829787) (lf 105015911309487) (lf 59930162274341) (lf 3342663)) (node (lf 30239724216359) (lf 360328107062231048) (lf 68726792429645) (lf 15435874311)) (node (lf 1433647) (lf 123709085556937) (lf 1126035161941164210) (lf 125356540198966)))) (node (node (node (node (lf 1122439) (lf 12885549120) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 6174711890) (lf 16980599003)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 4501284810151336230938) (lf 140202833862871) (lf 3195163)) (node (lf 10625756950164884619280) (lf 35738289045536) (lf 9076870068535266394278) (lf 3277151)) (node (lf 1384489) (lf 876635) (lf 69826438324327) (lf 15435874328))) (node (node (node (lf 79791760533807327459983364) (lf 14362894422) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12953460909) (lf 123709622509769) (lf 139105000063196)) (node (lf 2147688456) (lf 35738356244535) (lf 53332488618016) (lf 3309863)) (node (lf 3422871587) (lf 1728707) (lf 15638257893) (lf 3219847)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 16040960177) (lf 126455112319016))) (node (node (node (lf 647215) (lf 125357748158536) (lf 647215) (lf 647215)) (lf 12550856883) (lf 9224371956933029675162) (lf 140204578693311)) (node (lf 1810573) (lf 96114251527134608856825886) (lf 7181459491) (lf 3326269)) (node (lf 95119098552483) (lf 98530627489893313900199942) (lf 8255299691) (lf 13422878792)) (node (lf 1053944579064430763) (lf 778319) (lf 679987) (lf 16912842876))) (node (node (node (lf 3288604689) (lf 17046683727) (lf 3288604689) (lf 3288604689)) (lf 7010591510958326464662) (lf 15101305037) (lf 3326211)) (node (lf 10671579287) (lf 140200551866527) (lf 486444291670442020) (lf 3260747)) (node (lf 56628540137507) (lf 114912455614661) (lf 16980484331) (lf 17046683655)) (node (lf 3154468903) (lf 15101206729) (lf 16577781975) (lf 105565599039546))))))
set_option maxRecDepth 524288 in
private def p2449254 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac639a868e85570ac42f782aa943f115422b82ae943b203c40b848d1019286e2c985ce94330af44f2878105d2205a1acc33b06b1285e15e832c91ef0bac1964803900623da50ac5450b5e1742509c10d065928462d685810b9d130e261812f11ca253c2d9866892bf17ec24f843f12be199a507c40b083928362a685089417025c2164a0987960f141c649038b3a240a503c2ef05da01d2502c3e907ce1fbc3da88790cd2280e15e899086cf16bc2fc853f09c6147c4f08023067a0f944c283fb06cd28062f6866291eb23d429e85310f7d27fe1ff898491eb23d43d8492b848624aa335c301060601d2334c66b0bc619a24fec3e907c617424fdc63b13f3175c20e49f7881610ba242c3b3090927d62a58500920309cc4c8816f113617e42d7853f120127ce304863a93e3138c4f049ef8ea601d245ec627100622f24f6c4e309ca16ea4f5c56d03b927a61238043037d279e2a2851e89131044244842a93cb182432a466f8e7a19bc00346eb8e761baa4f1c09b01751a1639d868493c317e42d7851c93bf163c31f40898112011a381c703074127760b7828893b717a413449d989b6137446649d788d6107a4eac5d7083d274e04f809b11a526d61a389b493a3121c21e49cf831224324e6c0a304e908b611e822d00e9272e2ce85ce8d171a2c030495189aa1452457c61b10a6220430e88af12a1272608180cc938f013c0f949c58b32266a4e1c191050119d605f80b9006a19d24e0c3c7078a191a4dfc16b052209a24dec53f0a0526ee01d81ae93730d1c4d546fd8dfa0e824dbc4610c8d26d626a84f8936712d405c49b182de06a24d7c027035d26b608c80b8935713f44d4c5db0841269e1a38922934b0d1c21249a3868610924d0c03b017d267e0f980c103860a8a4cec5510ba51bfe0c482808cf70e8433d86fe9337013c0fa4675849a026c04f80070ce619d43458061133305dc1688272932f084c0a581e0932b00ec05d499389c617fc1b285410a4526460bd8272931f006400d8276931b05ec29a81aa92a7254432083cb12a5262e12d82689313018417189878d1e1cd437143678b5e17e445e851d0cc6127c1b349858b5e17e42e886f905ea128c3354983821a0c72119c23300e926062c4864092ff186c49e46f9849208d403a42118116084403a46718ce21be41d0497d89aa13ea4bdc73f0ce525e6304863892a3191c321857f0b1e254249dc365127617c4291497780f601e418f49758aae157427c49738206116c257496d881610b24b5c37900fa0dd24b0c5df0841256e26a851692ab176432a493585aa09d248fc5d90c7500ae0158075005b031c17c82ae805707444b54029805600a43c18029005a1e2c1488954920f0a4449a4423881a119c21148b78c060a0a2a4c365087900b601487950e861e3c03b896d005a1e8415a87850f1205a42a4800d03a6256a2a4c169120e09a400681d312c100b6014800f005a1e4400888b70a9e15243ce48b78052009c3c2878f0e86241c45b891f001925c62738502923f05a448f81b3029616440f7496f8df60e824b6c07900f60c824b5c2f70559158e2b182a492d30bf417f807492cf127c4b2c5fb0ccd258e16a882e92c30acc2f586290c56054c1da81b3009e07b24adc0c701aa256c03a495f8bda10da4aec1d30565256e11581ec85d30b9c1744959891a19524abc0f712970abc15980fb129525563a1878f120e22de45b826892a718744a8c61f0769253e17982f500e925360e981ee9297085403a494989c614024a3c16304d12516230863e928705ac13449418b6601d249fc61b0c7d24f62d786648deb1cd437a493b86ca17fc21c49398bae18ea49bc5e3055d24d611b8169038124ce0c48261050924c626a852b09f924be17885fd0cc90ba61748074925b24b417682878bd20a1a107c20f01f601d2496c2ed04fd24ae118807492530584134492784ba09a2492c5910c81248e20584209243163411f83ff0ba5247e0b4823b03791526294854909fa13543cf469f8e7e1a7a48ec23702d20a440dc491b847609143e446c38e7e1b0a48cc1690fb520ee41d800c922f1da44348074922b200c3a9800c8d8b1a8c39a86c4922709142e846bd8e6a1af2488c2d50ca9243e03083a10d161cfc37d490d85020a1408280b09217186c32049098c4217da483c25d0019241607f80ae9207121c328490189c6147a47fc45f02020c1247ec17b0a2d23ee08c831e91f3163412081f5010e174a47bc47f08f20ed247ac53310c123ce03080410d121cf434148f1814602e2477c5170bba09da476c4610c6d23ae02581f48d271bdc340c0610d021a4a474c14b0339239e11f832c91cb049c097807491c70d0c21048e18b1a05b428148df817e009c04648dd83ea07c40a281e091b7046418e48d9880a133246bc2910651235605180ba91a7001c03086730e7e1a2a33cc0070cef19e433b48d1882e10f2467c06500ce0c12466c007074219dc39d86fc9197102c20f48c98ae618e2463c60f0c71231620282470ba119fe00386810cfd230e30788c1856a18e2113c061044e1a2439e86ca917f05a413442a7854e07c245ec6230c4a0ed245dc12b024a01d245cc12d065922de0b0800c916b2014408880b068e10721d8c3b1001922ce0bd85170bba09ca458c0a3085d22be23d8483076922b621685df04e9) (q (ReplayFast.packedGroup 6 0x103c4bdc97b01550b6630a80f105b12b16344868b0dce19cc207841f08420efc1a84ac381ce03a432a4ac18876048255fc3e107be194255ec3370672178255dc615091e0b6255cc15702b219cc20784f58bc213d42104ab78f82191c321861d0c3e163c55ac7b500161caa559c2ef0df12ac61f984bc955f0af43294aad82c61eba4fac40d08c6107a16cc2d90ca90d4e1a989f48b0718742c1864495570cbc19582ef04592aa60b78097051129ce4108a72954f006400b80ba954b0b34167867c95470fcc3388704954318541628958953f09640d6816f050a025c05d4a9d868e0df254dc7ef00161d6254cc61512b12a5e12c8268952b05b41344a9388c611a43814a918cfa1bcc1b04a8f82f614bc26a8518951b14ec4dc4a8b8c3e190a544c5910c8d2a1e03082b10d8e1a8c0e58a8581860a92541c48b091e243a540c035022e02fa53fc0bf017200d44e94a7d805e06aa53dc40f0136025253cc7d30b1e29a253bc40f083d29d6457864294e7002c39f42bb8222045c15d86d30d1529c6527880c8d8b030c36281ca94df113c06184930d4a1c92101c6150ca60a94101856100c21cdc2d24a638f2a298a523c53b148d29b61ad8434819b03340704a6b82322682534c00b0e4d299e16a824d126a299652d827294c7190c323861d0c3e1664530c00b0f1d297e005891494bb002c3e64a5b82ee296a4abc2d112ad296e0b989d294b30d242124a5787ba1a4c1b14a218a0a140c1e6835492df05cc1394957849a05dc1394937913214e43dd48e9880a1342429c60913ca0c7418d863b01d21124249807f109f1a0439245b58b6a13a42b8484b86621c64469484783a619dc00548438c56117a41fc263075d20ee06382f9055520de12f82fb0c4e0ab241ac5e9126d20c626c85e088af115c31583af0a4b098c15945218a421794292481b83a2074c39080748fd301ac4ab400d8ee200323d7c77d0f5d1e3e3a1878e8eb31d3c3ac473f8eae1cfa3e6c76910751cf63b6873c8e771de439d47358eea1cd2399c7810e651cae3a3872a8e4f1d2c39347238ebe1c8a1dac76507691c663b187188dcb0054372433d804a0cf2198c75b06611d7601188e886d30f941b447218eca1c821b1c3dd06c50d861ee836086bf0f741af4363866a0d8a1b0c33506c10d7e19a835e876b1d741da400b80160ed2006c84300191ebe427800c8f1f1e3c00647598fd2003239fc81b00191cf641f800c8e77212c0064735908e0032399c85300191cae3d7800c8e4f1f34006472390620032390c83700191c6641a800c8dcb1d6400643af875e003219ec33d00190cc6198800c867f0cfc00643a5874a003219dc33b00190d061a0800c8dbf1b9436f46c98dca1b2235ac6e50d691ab637286ac8d4b1b94352469b8dca1a6a343c6e50d0d0e8639183a080c31c8c03040078e46001a376c7230dd91aae39186aa8e231c8c390470d8e6a1cca380c7350e55105639d84148d771cec35d46978e761a5a379c73b0de51a3639f868c89c31cfc27046e98e7e25ba339c73f0ce51b8639f87108daf1cfc37446d38e7e1b5a344c73d0d111b4639e86e08d831cf436046b78e7a1ada34ec73d0d391a4639e871889c31c9c27044158e1a10521d0c7010741095e36982568d1b1b4412b40618d220182344c68900c119f63468060800f19f400348f791ee28824e9c01913a500ae12f802a8df70f8437d49d9867227624a9c33b12a5255e038895691e7005c479493b8bfe24ea47bc23f11ed27a62a889e890072024401497d8a5625f249ac24d126924862a589208b530f842d44185803606120c1c01b0305105619b841489c30ce427045a787c2169a1f9c3db07e50d4619983508b4b0f842d2449787be125a249c3df092512561ef84948083005c020403f802e00fa01ec01700790d8e00e836286c300741b0435f803a0d7a1fac3db07e902ae00c80aa8153006405449ed87d227b2525c2fb149508461f4821094ab09744a3435586760d52022c01f0089011e00f8046880f0f8c20340b1804202c2057c021015d23a610988e88337008c0cd4199804606620cec023033912be1f384ae88330cfc20c435786760d5a277c34109dd12b61f384ac8b770fa42dd4369867a0da2059c0210165012600f804893d7085c4f54089803e02224b9c3e712e524160108904917322e415e899104e6194c0bb855d0df5294e4098531100929462ff83650a39293e2058a4d814610b2158c2b100c125ee003897b0d29292e2fe86270cd9292605182768ce719cc0034a47868e0de224ec49d021529160ea81ee948711ac31b420f8116083a4cfc99f01c129062438654947f127c1ff843f098d28f625184cd0b8a19a251dc241045e01d251cc0c305451a860e982ac8cef18a415643098186001c33b86a0860f0c2403783068df70e842d286fb0e7e1cba51bc603015a0a0a51ac5ef0ccd28ce22a84510ccd28c61e883d303e128be01080230f0217f414449ef901227ba516c25f145718a40eb82ac9453182431b43c5878a0f442e74a278b1a1422512c249080a173a510ca2111ed288e17586689443189c17582350df2031c15582af0bd2098c4f58664930f16bc2e5443b88760182353c061023a10ee344873d0d4d0c3e0338065061d10d621a85e708751ac639f86b08d1f05bc0bd89930fb90b7e16f898700c1) (ReplayFast.packedGroup 6 0x207c15d8035017e01fc0408b41035a06bc0aa829b1052163439f84e716a6140c20d854b06fa207214dc4d7168e13e420d85e1049a095414d86730aca1ae42cf818485772b3c55c8ab305752ae616b86d78b42194a15dcac10d1619f44d080b9017e1b5c34b802f15722b141a8800505752ae626b8ab909f52dbe3bf8851121d2db63b78841121d2dae112811506412da6162865296cf044404f80bc946f1da443482bd05aa1fc41458259064e28dc116467590ce20e43b380b9017e025c01780350cea1a2c3f886c30ce60a2c12c81cb04aa023c04e82a511060af445b4b6581d60a7a5b1c03501752d86145825904d22d7e0b681670e4d263e1ed83df09710cce19b833308391d364c7874c96bb103420f4b5b934202fc212802f06a12c8626c8b2096b315cc31a89a30a0d150627185410a052d5e5538ad7121d2d563e887490f96243a5a9c8e30a0d2d4643988450ee6243a55bc137156d2d0e21f84ca962b105c2fb45498bfe1522588c97716292b7612984df0bc10aee49180aa826f2cb409b85290a7214cc45188a709c62d0a09bcb2d0f42222c40a8137057620b4567877d10fa2b7454f87fa95bb185443d884d0ef6093416a893513221954139809b090e05cc0bb8ab3006a2a0405f889d15c201fc04084cd0ce62bb41ff837d10c52ace12682d504e605dc30a8655159224d404d8add15be1a2a54fc28b065e2acc19542bb905a1e844558b11115620b443d877b15ea1fec1268a9f113a2a0415d8221065a0af41398b4b83f21a243658228953f1df443e8a3d057a253c4e688d9093e225251ec32d147a1be215dc82d15ea1fec126887b0ef627d45408b4b000200bc5768b0f017e02ec54f842104e21a2c2eb82bb0d3e030c14f4b4b909a21ec540824d167a0af4196823f0fbd2cf61398a5b04e92cee357815c96232cf457a80b90ff6039c126827495eb0bc457a4a9f835a05e40bb88a70ff617e41458a9e95eb0a2c1954aa9822a19f2550caa9017904de596888b0f4220543be8b17026e2b2c0878b3b159e268405c80bf044222ac3ef88630142068c0d08aa11146152c571c8e109ce0d02550c895134226ac1a68aa1097a22745a8849f09992a8643183eb07e6285438488a70de61354532c35f0a3104de596888b0f42205443d884d0ef604dc30a82c50caa194c2438a650446081c57a81ad113a00ec26683ff10c5299630a82c50caa2b243298b1705622b9434c8119135a2a8458880bf15c602aa09bcb2d11161e8440a877d10fa21ec3bd88ab14ca22745a588a3026e07dc3ef858d02da2d3426683ff07f61ebc543c3551377139c283413791161e84451887b109a1dec4dd813704421f7c2c6816d0f5e266c27388e10a0e11ce2a58354826f00bc05f800100062c5c3408b450d121c3c5768421124610942ef840d08e604dc1cb8a869377222c3d08b17114626ec11087df0b1a228c0b6887b109a1dec445899b0f5e04cc2738ac50a0e0dac1aa49bb8f422c5c43d877b0d121abc3d0884d0f5e04cc562815d13752d2e3bd887b102a299444e88ab162e1df443e8b51099a127c44a8923069e2d2c0fb8b4d0fbd2d461f583ff10c62d3e01d8a9c969b128c24d8075009603325a5c87b109a1dec340867d0d161bdc5a28ab9151a218c1ff84cd090e127c44a840b085625b404e83610cf2135412985e094cb2c5c08c89ad134202fc0178a6504462bd25a4c49f11b219ac3344b47805e05640d74b458bae185c30c8ae90e052d0e47087de968306bc09a81ac96770b0c087831e95eb046457a4ab982ae2cec55c43d7809e0f5a554caa903592cfe1698274967b025c050809f112a1fec2fd8b3c8133026405c4b3d84b20a2c17882829677095433c4b3990fa002c3d74b37857a0b54193828b0fe129764348a5c966b191c321858f14c12cce2c786468c7f162431f4b318c3a187c5394b2f87f61332596c6470c86187430f8a798b2229e2595c3ff09992ca62c487da964f08841964b2582320c82591c2dd05b61a2a590c15709f52c7e133899a963b096414582689637044458cc0ef01712c5e01a8b15822a02fa530c7950c3a187c5304b1382c6266c0054b1184aa103c2f0841f15d2157425a86e9063e0894111868a95cf2ba45734b0f8352003c0d64b0d82661e3a585c7d902da2262584c1fd0ca52af601d81aa8fcf2af412687e6960f118c25d4b0589ba1462581c019002e02f2580c3bb15ff0ee42124137954e0afc16083150d160ac434f8699018602ac15180bb005e19cc09b813d03512bf619f83410bed2bee1298617038e0a922b1c5630bc12be638186710cfe1b9c57bc25310620d4257ac2c1063d2bce1ed83df0979299608c89f515ae1a2434582b10cfa1b9c382871f0d3229945748af30c2e1ba2532c5df0816103c05582bf14c92bce4fa8ad708422ba437483f306a212f426b84970bc20274578c2530cf12bbe1e0842495db00bc00981ae95d71ba4574c41f077e1082573c67b0e2a11ca572cac90d120ac4387871f0926102c491841f077e11ca571c02f14cd2b8635c871b15b6061256fc69f01852b7630a8abf05aa26441014adb8c2a0b544e6865515b32b242494ad7866e0ccc2104ad5821e0b0c18e4ad384460b0418d4ad18e36124a567c61515860b6405c4acd844a045418f4acb821e03c405c4ac9881a112420f4ac78816))) (q (ReplayFast.packedGroup 6 0x1bd656b8aa70aca1bd4126899916ae2d445aa8baf02da16345d646f596e21fb45dc81f7121d13d656b8aa716422e2435e8059006a1bf405f867900fe095420784f5035d1af65c48ad7154e0c4435e86ed957e2aca35ecad70aca19bc35e8b5716aa0f643b1886f10fe1b4647382f3129e2d3446c46bd849a017c56e46b796ae2d54437887f10aa21dc11f83ff142919be56b8aa717162ea2170c1f715722cfc5dc429b89ae13e20e3caa70536071c02b805500ee00d405d80bf010201fc0d682bb030a093456d827101361c6c5428652830b06b40d78b41073a0b841be841b15da057435786b70cde061412a84db0bc10b861ce82e100022bb421089230bb602ac34c86f50d7a0d7c0c2859f0a290b860ae8ac70d6610843768350857706b40d78b41012e0c4415d8aed0842248c1be85df175209c40bd82e10e961f4c3ec87e1129e28f2170c2e1114a227c490886485c30b84480892106ce2182170c89910ea1dd442f8891129e257a15dc39d02ba1abc368866f04aa103c04d808f05c2158a0e3caa7073a0e6c18882bb0aca071c0fb895717732dc43fe87c50fea1d3c3f78b4d11ce2ede46c894e967f0e741cd824d15bb0b4459e45658aca2ea42d4c24d013e2cfa2b2c99501ca268226fc39d0736093456e41c7954e0e741cd831115821a0405f89a10dee1bbc39c802f06a22ea4562892302e6137c0e3835f0a3216a42b2429b954e0e741cd83111642135c27c841b068e2edc15d8ab9006a02fc03f829b03592ede2f0824d17532dc43e287fd0fea1d3c3f787eb11ce0bcc5a68b2a96e30a2c57a832f047e1f8259dc66f16752b761698b3c8d830e743458add0ce51ad655b860f0d6a1b0431d82b50f922dc441485750aee2d745d44bb58b5a188c3314ba98eaa207c19986fd038a2ea45d9c035084a02fc27b807f035d2ea6199881f0f921d54487881f06662b3c4178b731752209a0b8c25302ae13640b841c58666107c2128b890bbe176c20784f70cf205c60b881c502812eb61ee83db17592ebe1f083dd09a6138c28a8876975b141c28183430a960dd442a46c1956e11bc233846b0d6a183c3608bad103e20643aa88270f9220bc57085730aae15d43288829090e05b426683ff07f62a1c39f4b698aae2da25d6c60f175e18d45b58ad315aa2ed45d64baf87c22da443f4bad95aa2b4c5b5846f08ce2d5a360cab708d61ad4360882717521f225d5c6fd09b219e2360c63516d62b4c56a86c108de119c31a860f0fa21f2c5d98b548d8318d45b58ad315aa2ebc23784670c1e2ed42b98b5717562d442bc816d0e521a7436087190266139c0e58bac975715cc5c48bb7083626ac0aa8baa976f1d8c1ef83d907c20f742108bb709e6093428a842b0fda21dc43585af16912ede21084f30bc12eae3b183d915ae2a9c38c813304ba09a4149826b171621541ff84cd1756126c5a6822f16252ed623386350c1e0e6c1ce8bb38ab2156c553867d05621a8c51c84210bc2094c12a8679018600bc57682a117630c5c05f4baf88de119c23586350ae6183c3b7886f05622db4351855b0aea2264585800d09ce2eb65a98a398bbe103c51c46b5956e183c31c8637056a11ac233846f103e20643aa87c9104e1ad45d4c75710422ea42c08bab07d60ffc40e803b06fa0d0c1a3882902da13942834bab899a28441178b4c97532ea426684cb07d60ffc1fd8443103a29cc2fd803b132a0dec20b809706b610f25d4c49b094629cc02780cc9687127c5a14ba788d627ca5d2c27103592e8e561809f01712e7e408880710021f1c0b68b5913ea134c2f984e316f609a4409855705162e7a5d0c80710020adc36d89f50cf52e7e28b817b0fc52e764ea863697372e64487810f059e0c725ccc223059a0c6a5cbc80710021d4420f8b89081a103c381867f026624525bbc7c702da2ddc48a4b958ca60b2c5c48acb167a0944339867f0d16168438141c9964209ac40388010ea22c5c5c48b8b100a072438186e90cfe2454100868b059a194c2ce85a31729080608780988393201c3a884d7122a2e5c2b286510ca6080456581c90d861a2a5cbc59d0b3e2e564098b938a8a2e4630084eb032a147a319c5d70c66107a5c7c269171b097448a4b8b868e26544d0842101ca2b1a5c4c34f02b226aa586c7930e821e34212841f0782103c5bd8703069e2c3433f4b878c1e155c2ba86530f3a0b545b087869707139c3c74b378d16018433986cf04522d0251bcabb0c1e1f5411f8a37166e195454087d5047e2cdc2ab857310ce20e43b38b8300c21cdc2d28a830aee221c5b087f1170b09344c84b8390ce1da44348839040e07f458781a914ce05543f881f50516012c5c14a378ca2194c2468a3711052e0e503832697030b543294b7f85aa0a925bec6cf04512dee2bc8b7987421cb25bbc4e716b12a162b0869f15092b861d0872d0dfa1ba45678ab300ae00d405f807f168206b4570857896eb01fc05f4b7393ea232c54089a50dd21c1c38d83f3097e12e4088849696e305b45ac86b989ce1cfa35ac82f159e1ae438186e90dfa1a6c35a871b1566015c01a80bf017601fc5a081ad035e2b840ae800115da108449185df15b602aa570cb470cf2095420785e109aa2b82559c6e90e361c0c3568acf16ae048416b89a1017202fc32a802f0926102c491809d15f11ae655c87551032) (q (ReplayFast.packedGroup 6 0x202c06282018c5e107a062c055156e038c30488170c1a182c02b880b100e200431e846b08de203c38180c50f8d038e02a87c700aa2adc405878900ae18ec235880f08de119c31c87ff100e20043a880e30e06064c062881683272dac5cd40e38aea038c408405780aa202c55b80570c66064c3e341c980760d6c1bd41c590121d4c0e28bb7147907162438af5093e29c43f1419390160c444048753047e0cb415e880710020adc36c86db0de61c040c98635038a2bbc2bc867b039213c4206880f116a1b445958255102d07261888ba0838b08fc19682bd10121d4c1cb85570aea194c5cf88170da2203a0c9c23f065a0af440487530f12202c40388010c6e290c233846f101e19ec368881713ca194c243859f16561334265880507d6110c01d842706c60dea02bc05510162adc3198055156e1f1c4058057101e038c40881930aea15dc31a8b968327015455b878910161f1c07188110ffe201c40087510c6e119c23781930e06031440b8b2103921f8c1658acd172a2792071c1c51229031635280550ffe1e2440588010ea2038c3f18915018a04cc0e2867f17122042062c2510402031453d40e381c624520c9c05510162adc3c4863708de119c3e387ff122a064c40b81c510220a6c0e483470fc620141658b2b04ab121c4f241c582c6202c2c684e711c2141c5a9854b06aa102c1d383fb009e203426684a10199064e48a816304ba038c149826881e3121c24f8a7081c720243a985fd01c62364266866b07f622f433340e38bfa09744048753093e128c5a680b10602064c14440578ffe1e2408c846b097e18dc1de8b77102215d45cb4055956e015402b87950f261e343cb87430c1e038c31d863908d6119c237879b153e1e1c12680f10e061a940e2829f04ea023c07580c2838b1e543a182bd05aa28f43d140f18c1e156c14e82550f09038e3ca87930e821e5c3a1860f0f0a07143c3824d12ae08fc19682bd04ea26443cf80e30ae618d415080f10f361b443d186550ca60b64243859d0b4a2cac26585cb0e621ce43c884430a7e1bcc34084270f3a0d8c1a3896a81e327d458640e581ca03c425d42a18f0a1e543a18575170e1e743d1816d0a7e23e44a740e38f2a1d0c0e28787049a08fc19682bd04ea1e4c3c6860f0c6e290c233846f0f361b443d1865511720b642f086bd081602a4249869b0e49015e3cb878b056a183c31d846f08ce11ac31c805715a61e4c3c687030d920b8416181c7063a094c0e580e305410b863c9878d0dd21c6c3cd8ad30e82243c03b822506420c6c03c82bd058a06b43d1849502de0b8415f878685c31e543a182590bfa0a2404b896d0f322d240568940838f0b0c27a831c80af15cc3c582b50f2e183c2ba879d0f0a05b45c185030a0e2d4c2a585df06aa013c4cf4055956e015402b81c705c222142b9831110ce1da443487670c1e2a7c3f8824d0b52255c3ea823f11ce0af413a82731322026c0b9888906ce19d4560807f016a01dc0d7894f02aa22340f786550ca6070c2d282a50e5e113c56f43678aae15d43298887111a24841b342e1838e15cc3b48869146e1f54446823f065a0cbc4a7804b0577099c0fa4255857a239a0e3c76910d2183c31b8a9f0faa1fc411f824d0b520cb415e89cd04ea09cc4c8809b02e605dc15e831110ce1da443488390ece183c12a81c70cea2b0403b894f111a1954329844909261694386871e838f0e7c1cb84710e261c3c20a869d038d09563078465150211b412a890e854700bc05d42558cfa0ac420a86a3038f030c2b141c585162aaa02bc055156e208c15a8ad516d62b4c30786390c76015c443882315aa1d9c4338b6b15a60184396857307861f542bc816d073e155c2ac876710ce2dac56a8ad305621c542388119064202fc0d0803b10b2150428b888880af1d9c43380610d8e19f41e182b51072183c2ba890f0896113402b818584a620c202bc1cb05420a8c12a8679005e2ec45a34055956e1ad40e281c70ae60c443078aa715ae061431d841f084a10342078343078226645bd85570aca0b8426f805700aa01dc01a8a81017602fc040807f035a0aec138865289bf2a9c26f802f15da004c05d81ab013e2d2a2b2c28b16e22abc19544df89be2cfc59b868100761bbc1a842e18fee1f140b68b5909ce1d620c2c1c5038e183c31a846b08ce11bc0c2805907362afc37a41858aca2b5c5538b7b0aae15642ad86bd05c2015c03b8035017602fc040807f05762e040c242e1954e0c44170802f017e048456086a903ee2ae434f8bb90186093415142e185c21b04345869f1471159656785648d7b095435bc40f0bc119be10381fd035107160e385770aea183c337841f084a2ecc2ed840d068e07141ee83e100ba017c4c78abf0a2a1ada0e2c41f081a2ecc56b8aa70dfa07145ab8acf16e61592337c1c70aee15d4307846b08ce19bc1ec80590ec61f4454f86bd11ce1fb412982bd12dd19be5c48ad7154e0c4457086fd142a1af43378679006a278a50acad7000a055c4d58a8d08362be24ccc7d110e62ebc480c16d0a0d13d6071829e838f183c31c863708d6119c23781c709e91bb60fe86fa89eb2b5c27a86ed00b2015c02a80350dd20e8433d80bb017e1a5436386b30d4601fc5a081af035a072c0ae800115da030c21089230bbe02ac13882a48ddb2b5c55383110dda) (ReplayFast.packedGroup 6 0x194a5cac98b0c652e2e0b087329253097449442878c420a1a5c3c4610c852e0e1e6835896ef0bcc2d9866496e72c8c345848f0ca92dc61f483e70cc52db61d183e307ca0d641c641c18086070207fc0ff01610e0e28f83830a4d2da624d86250ccd2d4e27485ab0a4d2d3e130833c850f096c157427f850e09fa5a6c1990c02066a5a5c46b13ae2e742eb8b590541290620485d71482117a5a4c6210c562ce258ac2150432054a56fc6250bf62c52500c3e507ce0fa42fd8a010879249e0b38926950b0ebc39e833d004217ec4684a53876a002c19f833d0e7a127c2fd80af087928762c08a4493bf182c2ba863892ff177427d496f829606e249dc4d7175516e62fc85b905e61992483c5f912fd239629f8948818b14fc06248bd8906277a0e2c12903891c362d584e914a1063e122818e81c7038c40a88090e1a163c2bf8a5f15160fe6404847b12dd0e2611d899a84ab264c40641c5824601d20c7c2910375038e29480e30f5214cc29c825481c7038c3ff87c7038a14a411d8633051a1f8c3c4818f102214ac4098169122a062c0de8027017602fc04b80a302322034407843f1275063e54287c681c7071429480e3102214ac29c88130f521f1c12288090ea623945a5880f12260fac1fc8403117a205c50e880d0bfe0d9452885210be213a40c78a5f00ea129c2198389120d22f62fc88bd129e199250ec609091a287408684bc943b256415e8327051e1e2456f87e291cb09142ce85b10b5e205c30486510ca60af450e881710121d4c2e9832d0ae62394514880f08d6202a50ec4870b5e16c42d588090ea60fe41ff8403065a297c50e807501f217fc1b288d081c714a407188130a662d243d440e39692038c5294b4b87fe1742529c7a909c614144058343084a11842358055025a203a0e2c529100a294c29b81c510212d261488b3f82d62e3a4b7c48314bd084617885fd06560ca44b7821093e314fc4f84b37893e198a586c07d00f212f257cc5cf0cd21014251807495eb043405f4adf81462b7a570c67b0e3e125a56fc42d086218bc2ef835b0b3a09dc0b785130a42204a56ecb8f02c2245249cc46b1272275a56dc12d065d234e0bb817311a52b3e465880c9583046455cc46b09752ace34d868a955f177c2174a858ac62452538c57502ae233251cc0a306ba27da51bcba5017928d611085ce94371a6c13b40b7806a02da50ac2bd021a0c9a4ffc31b06421b44163811b121d273e112811b064125be07c80fd12dd254e0948123140e254a4d4c1ed0ad607824cfc43d1333102420f498588c218ea4b7ca35050525ae1308601032a0a224a9c22d0651250621c8433020e02ba481c61112052486205842a9207184c48748f9804e08840dc48c7814627342ef842c9173068c05f48b586b610c2418c8af0c811da62ef8b3c8e2b0d7428a470d9012191c320847b09061c32121c12904860cba387c61d0c811c3630e8a5e8e03097414689ce8deb162432089530bd61402377c7e30c1e1fea368c2c902260c72319c2b50c651b2610c821b0cc91b0633986f106bd091e10982468d6b1ebc350c2630d41091e0a581dc8467091c11946a982d2262a349c35f0de61bf20bcc5170a2a05e4349835e8d4b1764329469d81420274469469b849e0944339468f814609e21fec24107fa286a2dbc5b70cc919d616586548c671f1c5c78163122918be24686508af308fc1974565843606622b1c4e711c1150614f808f09eb0a7414f855b01861a9438144df8aba1782238c40b13ad0dfe4d484f885a313341c384ca80af0b4c168867c80ab015429485390a66015c12ac8111026071627188e10f8d038e0b3891480af015429985390a52015c443888909c623843ea4057956e015429985390a52015c071860f0a6614f429c852908e209541bf81c50a521d2c3e987cf0fba27fc3ec437f90ea1dd442f8937153e0ffc59587f709a2121c21f8a4f1121095630782550fb6290c2b987cf0fba138c2d7850113c20dfc2e444718a5208fc19689fd057a13d43ba885f114211c449b83ff165626142e8848709be229227ac16d11c216340f784e709ca08540f044719142290c2b985cb0b3a16bc32988a484ab1f6c0e2c7cf0fc22d843e2824d05aa2734139868f0fad015e02a85330a7214a402b80e38f3a1e7c27188e10f09015e55b80550a7214f429980570c1e038c31d85390a7a14cc02b846b08ce11bc12a85730c1e14f429481c508e22074417882707fe2cac48185c889bf167432844718c1e2dac5698ad516aa2da43f041c58ae614cc29e85390a5207143ec87dd0bf2138c2d7851f0b92172c202820d0495112e4378b6c86cf227c432889707fe10fc26842e18c1e0a86235863a84ab14e429e853300ae231a071c5390a7a14cc02b860f0a5218ec31c846b08ce11bc2b980e304aa21cc42281c516f62da4452425591c2080627184e70e750716294885f114224dc1ff85af0b91038e414882b018b138c4704057856a20a440e882b0f9216340b6854080ab01543c48ab700ae03143e3880b01c607142eb8200838b202c0718807100218ec235846708de203c12a8b7b038a239c40b82bd0caa121c59584cd100a0fac5a7429b847a23aa12ac80b08d6203c2b98575122a20440b184e7047e24844cd83550a0d038e4bc863d102e11ac0e2880e818b2adc07185d700aa)))) (q (q (ReplayFast.packedGroup 6 0x67c0a78573075616442d589e110f21764168888093c314a42a28a0110ad26d61d583ad14f215cc0ce827b10fa27843f783e507ce0fa44da8a051102288c33485f910120af45b8824d04e617ac0b78526940b15cc304863710d211841f183e71486301c43849b58a5221d459087ef033e21e426a817b12fa145c0ac8a051102182452589b4940b1fbc5118a05049a2022525c3e307ce18242d1863708c229fc26649e1836226d40d88c08936b1a3c438427b84f60f8c1f485d110db08fc3e9427b833a20840cf814f0ae60f941d5807307ce0fa43e985910b5621b444085d910f227845c685f90bd613ac336819904f606c452586330c711766410807300e20f9c1f485d90bd217bc12c825b060a19b22ecc3ab075a0e8c4da85d90c0e183c0d88a5f0fde280c15649b587560eb41f183e7074618e431b868f056a11844388a5f179a0acc06784cc90db0eac0ce89fd0fa616442d5882110ea14e42b9883307ca0f641f1860916422e4426a897d173613e40ac83430d1e21c443489b510ae2db421f839110da009c3ca80bb162e1a725c8c57307561f4c2c885ab0c12208431b846107c60f9c1f488790ba208843478871099a043418f82cb0fde2e4439049fd8b1a1f4a0d9ca6b0f2906763da87d3033a163443a8c0d10f215cc11d83e907c630142e841b187560eb41f383a307d2183c3048a5f149622020cec7d30f6a08ec1f483e30ba2151c0d881b300e62a5c494819c836b0a3435441b3836a06cc4fe4c138a9a05ac0c74c118cd22202607c61b16e1053e1d583ad14f2053a606c5471719053e0a787d298170af418d4c0987c60f9c31b8461180f04b42664a2387ce0fa45114a7f821a29fc3ca4bff84a2026c13b4a7f90660f6453f42d18f6a182429488750a1620cc1ec83e307ce154c5cd897d164218dc347815908c221c416884c7087e04344368795162e2ffa602c55110ae26d4434414f829e074c3904a01976e21a2347ca4310d1077e2f8843c829f21f41f28073075a0fa440481e103be053c0a2814b02a23014410868f10f2149c30085ff0bf21fbc4368881049a0b544e687948d1f301c3da807104d20a2c3ca80af0fde05ec4ae88810f6a1fbc0bd83e707d219a450082bd0d1e21b24aec24d12b9301e0c78291123a15440448578980b20243078573118120fe241847b0015165e148892884c720fc0e982630b26165a601c487149d20fe0e982630b2e002441f8581001526c60a98221136126be3db8539110d211e04b80b88b2f058c0f94585935e0232131c009107e013c13188468ae307c40f6857302aa13ea292c5850b2d098e0e98009107e098c027804b00160ba44b484ed0a4a18a4080802b061a2c5410e81eb0ae130062cc85870015165e2cb800a97ff1a7405c495d85aa09ca242c3a9090920fe065862b107e25722a7c54f06a9025604e809497fb11ac5ce42e785ce0aaa5fac48114e92fc61a789aa854f1d3c3f782a7038a2fd410a8bf097f7013c0f84bf98d2614525facbf504ce0a9c3a787ef038a048c37c87c501b61d645fbc1cf03d92fd615387ef0e9e048c37c832897e30a9c3a787ef02461be43e28be701b607b21e3c5d1078e172a22bc36908790a9e3e282a711cd0aee06a82ba854f2fc43e2823f08ae1d3c3f782e90096038415380cb0b26160454d4bf18f8a2fac5f38bf104d1076e0ed852497e714dc5db4bf188ae0a4402a87a697df11ac2124bed8b5a19a25f5c25d0eb12fa632a82090ca102de08b80b697cb018439b44738a0e140c1e5847288af115c3e245258c5214925f1c57d0a05115e22b8be30b221bbc5f24be782c61d625f2c3d10b022a6c23c87f50fe216443fd857314852f8e11f80df03e207d40a2875888af08fc06f845717c607c222bc74f07a2160454d845717c7074c3ac4be18c562f7e06582ae8cef15ac33b4bdd88f6190a5edc57f0c812f6603e80be8d330ac434c80aa97af18244ef89790c7615dc232890e97ab00ec05e430b975e0a040a9821506152f4e2fc85210a3a17ac275892f0b72066221dc58b0afa2ce208fc43b023d2f4649487ae8d931b2414445ab8b26160459c41d783ae16042d58570979f032c4214693866a1a4a380c0090e012b1e19b8ac6979b189c311862514bd2e7e01180250a412e361f283e90a412b1656b8ac495cb0f7c5724ab3802e2aca469c01b11a51da619b87688d3b006434e484b8dca212a541c3df15051a4e1ef869284630a3c1184ac780322b1a5b7c87f16dd211e13188468713164c1c44a7b84a229ea0b2c58502c926d629689b4966f17f45cf49bd8bf62cda271c4e313790d4e2c5835294af007452b47e980ca1fa2386c5450e1923962c488e49653164459445b58c4616d2534c7d314d1297e4048a5e969318a45a44a4584b62e321b4c02506d105960b28a449797052c0cd4ab3806a00bc5594bc98b0e19025e3c6810e4a12525e2c88100161cca5e1c9290e652f0617382b3028a07722f2c5e50a052efe1a38420977b0b9412f82809777180c07f4693891a122c34942318462090c503490d974224325dcc4830c8d08c6194832b046207125dbc34706fd2ece1f8811b097d2ec61f8837c975f0a140828280975b18243284bab865e0ca417981c4975310642fb4ba588f2117a5d0c02100460a125cfc18d06020a0237fc2610dfd2e6e1668b978b46) (q (ReplayFast.packedGroup 6 0xc7c04184be98370f841ef86569833295400647398b4a1bec39c83ef0d01305e3ef82b50f8d3056205840f015129e62bf8a78982305ec4ad4bf982f625725bcc1f903fa1a963528272929b020c113493182c62532325c4d50a56122c4988347069a192c329859f16f1192e308864b17f130160ac8c04807f06b4587803e96f325f4498834d16f215ea607c019003609e2606c1670eb1302e1f4836098130ee420e45658a4614740a185649213096c4844bab80fe2eaa603c69b04e530161a784fc98031f6c1a387ce97af17843268516928b251425d4bd382ce1caa5e5c2cb058a1f8a039c53106ba1234039491f857a1952039c073123d0bde17b80749793070c0a94bc1961a06b222ec45d08312eee246842c9757020c25e4b0786a629ca38bc25f0e2d08e61f584be8457122c583415f82be06e4115823900e92e362468b8c923f10ac2eb85db0caa247c28c4ba78ca62e6c2cf8a82971b2e9c2358b8c9723084c5e5411f86360c74112811e971b279418a84ba97032c340d74337866a0cdc41e848d08551c5e0a5871696e3006400e843096db178c321414b8512052c156471785120ab4109819a85c30ad4170439f8e2e1ce423a839f0b492d9625d83bb08c61ba25a7c48d12412a461ee8a909627006400e89f70ed52be60ab867895570f2c5554113822612ea555c35511c92a7e5f486fb0ca115065b2854086170a340c8825909d605841854a7f80161e3a529c6230c4a002a525c2490ba519b631284a50cd928f600587348e43190c45e86410e421f8251dc47b09062a6a51ac5f303222d3c2914a238196281250cc2fb04be0a2222fc41708bd285621f84ce940f002c39e4a0580160032500c53d0a72217a4ffc3f3097127f6005873a93e30d942d7854517a527862d789bc921b0654486496f8c4e25ba4dac00b0e4525be12f85f692d30084012843892a719ac33386650956253e2d98074925f0da42194211842224ba4a5c7610995251e010802304fd250e240889e9257190c2c3847b14b9247e0b782bd04fd23de2d7851e907f12fc224849680d301a441f426380d2098a479c069125522ee0348c008a4b01a4292488180d22eaa43ec06914a508c6034823090f301a44a9487580d22be20e2c06903891bd603486f4846701a4119487180d22c4a436c069147921a60348a9e90af01a4555422d80d208b2005c069001520ce0348a06841f01a4107466b80d219aa404c06912d11fbe034894e898701a426147d380d223da3dac06914311e560348a3a8df301a437c476580d2252a015c06900550ba603482e880eb01a403a476180d222ea390c47b0b0e2f12274ca1f076a2bf20ebc4e90c52075a38ac479082e2f3a368c61d17911ace594858d0fbd0eee25d83bb09791a163108b290c8902c6058828289b318545c044b7802223ca1f4c67f0ded056e00386b302b50f9e146894287cb011c0dc43e3840a06a21ecc8d304ed0eb65e082ae87570a045dd827e85a312344b6427b88c2232a0d8c4d90281064e0a58198829f043455b4073812e10c2034c069029e0f8c1f485c880d3064c43e8069029e01c6240864680d3064c13d87d300d21fbc0d88871029e0f8c1f48795023228d418f406990fa01c4034888080e317f4607406984b221f44388311029e01cc0388069075a0eac40482c505a209a41468795026223ec55b822101be23721d5c14f0747188432041b3946a0c820c9c1930fa506c61f383e9057a0b2c608419384f6064c3f7831110660f6443487950362202430782bf056a09342d486390c7609d41e184670a8106c6390825d02c6053c3b2807100d206c440d8293047607ba0c9c1b310e209ec0a78765075601c403483ad07c60f9c1d1825903260ad43e98a5f0362099c40d81f301be036c26641b1928e1c820c9c14f03261ed42a8828d03621f4c0b48069008e1c844b781ee836308ec3e94193836218e431d886908ce1f4c43881b10c76118425b83e511020f0c0a788330ec20f64368868503251b465cc81b10c760f0c419876107b20eac1d683a310a60b1452f86d110ea15d40c9c1930f291b463b2807100d205b44da46858a5215642ab857510ea152c29f88570e2a21e225bc3e307ce0884190810d09990f960a783e307ce0fa42e786690442302a0d9c27b029e06cc440868513c20f940d884b687cb053c13d81b311021a1443689e10f6a20cc3b083d90fde1b44434846b054227ec31e891f0c1a182c1e083e513fe1c0c16382250d010f9636888330ec20f941ec831d0636264408d822310f2243c4f8857710e927861d583ad07460ad43e98a5f05a21d940388069136b206c0f7486d8a9a154443a886d10ad1a3e235834713f51a1611083e707d219a415e88fb0f2906ce13d814f07c60fa40d985ce896b05ec13c41b38a5212d443a854d0a961ed40d98856896f0a8443444b584421f4c11d87b5136a12d45408794896b088430488330ec212d418f82cd0d1e21a42bb857515062ae225ac60910661d841ec8315023227944ac8653091612d425b8a290aee15d454186fd173619bc10386f30d0a0d8c0ac84f7035a0dd401f49b590661d841ec83211732046c0898bd690db21a4410c46b13491766214851884f709ec41042d182c61c8213dc3e3029e0fa443685ce833b12344ac8a150975053e4fe87d3033a26d4410887504f6) (ReplayFast.packedGroup 6 0x1e843c38621055a2e1c34346d982aa1b6454b8bca8e1711ac304809114620464581870b022623ae08c88eb017d1c2e3858a3105960b144f68a6b0f520a345e54a6b95ba0a344ee49ed859e0b34165846b0c122e3454089ad14ee2afc34c49dd8f8a098c3ac470b8122055438548eb834623ea385c46b172a27ca36cc15513151ace55682688d33006434c46a98c662b7435486a392521c9a27fc7db04c61cd208dc16d023511c60b6841b81b607d208dc58d11c217340f781d113d90246014809102360b141e981191606106c2358609157e2e3408c84bf17b213fa20dc2c50fbe2054101c2630f5d046e0cf8c2102322c0c08d860908d6044e32a83df0225046e08c8b03033e213443d811b063a11a461a8655063e123c36c892e812300a4101809104710ae601d853d035d0246162809101572b743d4409182322c0c048846b0c1204645218abf08e229dc25f83bd15020b3416782cb154a1a0434b870b01562f541f9409182322c0c16682cf058a0b2c426887b0efa1f7c35187fb102a11a42318259186e0ae44e78aa5121e1a0434b870b13ba29ac25e8863091a1acc29c84d709fa106c4d685e1012202aa359c7df0efa228c359816d0a9623ac47049dd88d226841f942b9857a0c4c15c86db056201dc01a80b70056069c04b85e313b930de36b89cf120508e616283d2840700a461081191606080c3e087b30c1211ac089420391b623ec1108225044604645818c1b186a194c2ce823902322c0c60d8c350caa123c15886db109a046c15c8469040508e62358a430ae608e42e74c358c12213408d84690dad30863d08a3185c20f4e3c4878504c61e3a089c1131841085e51883d3078a085c46e4c29851a24a40064c098caa2b9e2eb86110c261b4657389d4805300a44ff876f0c5a1f6436887f505962e9e57f880f0c2a16a44ae86530caa081c5d38bb3822a2b925d3c76f017e25dc57246d180521f6457f880f058a00a43ec8aff101e25343dd89ff0c5a2c2418f810d026e11ec24186d114092c2630a86550fb225343dd876f0c5a08941118acb15c92bfe131800c925f306c4974add8f4a098c3954aab817e004421246858ade091a1cec1fd044d06961468adc80530e7416289ff02322c0c16682cf0c5a2bcc0d2868500521b6603d80be86ef0ddc1be853106c500a631689ff02320e7416282cf059a2c0c57f846115e60694342846905960c8415c8c350db21b7c375869715ae02e405f8a93006e2c34014848d0156024420785e10842135c1a846858562089c36d858385720c820d2c39d058a2bfc23089ff034a089401a89cf035e038c29c8684834b27fc08c8aff0c5a0e741628b03059e0b3457982b10db60ae41908c37154a1a5c375846308d20b2c05c80bf16ae26842c181a5005e12f4555848d09ae26ac055841b160302442f04aff93fe0464581839d0c5a1a8a4a6c2590e530a3445f46a3823212ec24684bf14ee0b3c16282cb0d4601f404180bd064202ac15c86d30d291a8e08c84bb091a2bcc27fca77059e0b2c552869709fd160e340870b044e00ec1f9411b823212fc089811b0456306c18e86a30ca625344d085828d470ccc2eb8c090dad13fe05589ac873b27fc1ce84ff033e046418f8c1b08c22c0c61a86550ca6123c0fe82270c9725dc05f44ff93fe13fc08c8b030236046425f81130456160e60d833316021a8a27fc9ff02322c0c1ce84bf07da2ecc0898c1b033e18b418e831f066624ba1cec9ff023218b41ce87b30f5a0c7418f87290f6213fc23084691872121c247848d0f722bfc4bb8583017a190c3de80970bda192c2a487be95ff1eb43a287b30c5a24be36b885b9612089a27fc7b1063e088411587ad0e8a1ecc08984bf02360fac35183b9077a10742eb85db0ca613fc2ce87bd0b12152c2e6472993fe04641ce831d06d61114394846108d230e4243848f091a1ee418f87ad0e8a1ecc31686d70c862db432985ed03fa10dc113809712ee02f2394c7ad0e8a1ecc31684bf07da044c4a686530daf1854308861305721b7c38146a387e61c1c38286e90d12184436b439d93fe04645798b030c5a236c18f8223044a2bfc2308469187630f4243848f091a0ac436d8c370572160c08c8b030c5a194c08c8af3091e018439b86890e520e74101c65302322bcc24782b10d4619f434b848d04562a0c5d3855d0d7a030c101824d1851160e32185830bd617b42f1861f10b6152c1a988e114d1216e22287cf10b603144974c3d95e618b425e83f30e0e1c14369868915760ae261dca6b13fd30e632a8c3788c230d6303864295ff046418f822504462bcc5818113097e1a243828a6b15fe0fca1cec39d108a16942bd897c985302ac05c49ff98522984484c48316651a1e20f840908161e64301890902a21e3a1b9c68115061c2c4ff4041884a12fc05f807d16020dcc1f980410d0e1c2a619c48308f629ca618cb0d0179112e1e1855708ce112a475c5eb005609044754aab958a0014055848d12460eec1a848e5805e02fa31fc63f15562392617c40d081e030a616c34d084930ae241847b14fd30a645e86430c8211ec2bf8a7e984f120c2cc8644984b167c0c14c238c42190a610c94d0ca523e605f88f9063d307e309848b0ca93076112822316dd00e601c88d292a314ac4a84113891e044a4a6c31f097e07f44a6411b8236))) (q (ReplayFast.packedGroup 6 0xd240cf826304b60d041c5802b07a607a43ca826910760a4a015c04b04c60d0419e81d1103607943b0827d00560a4c0cc89db0a4d09f612d85e3055209a4293810b04fa0a4a1e9c33d056607bc2f181550a3a2a342a2872287170384095812510361e540f840498c12194c2ce8263001e032c39d81d700920d261da8b9f189215141ab4049818e1824329859d13ca121c0cf8795019e03540f8881b080a02342e684c90716012218cc42312ea24ec37e8af909f908be304865313ca2e6c2cf811b8c122afc00784b1162e2b2c1588c210e3e11bc4658ad880e301c4117811b042615341e94213982e158c3d782b51229046e007864904260c640b68add0a9a08ec513811b07fe27b218cc6a90c121e9414689dd0a9a05ac33a84e5090e1c9c273870b16b214142c58637068629a4230842108122f3a109c00f0f820f9c2a6816b0ff60b2c3d784e70e162884282821306320d0c23c80cb1482108218cc5eb06a62d22117c22f08e6096c03887df0c120c642a583490ae6162c2be863714d21184065862b17c20acc15e82150caa077424384e702ce2f3c28284170686248c3eb43498632152c117870b0e4d0c6611780710fbe1824239825b001e1f3c5b286550632121c2b9858b0afa18dc5348461019618ac5f08bcf0566085420b81dd088600244a5431996be08bc03887df0c12195432987d10f961d2423984e3152a2c5c5658ac90e4e2e6c2cf84e7121e2d642378b9c845f11cc0cf800f0c920c442c680c502da0704149831907fe152c08d85e5144e140c120822f068617ac2f88923174e10fc61b896918a61c5a18cc473154e01c40628a950a6613c413187af0e321c8c304803b13422e6c18a83190226194c15c81ad16821ac4289815d06920de2239c071182e01c42c680c502da2c5c568891509ce158c239854b00aa1a344024ad1954e003c25882c50c2a0ad432a88a715962e6c572407180e2003a346c10d134101c62c4807087a71f0415a87a886ab0f3c1aa411f823e1e5a11cc3ff0aa2173208fc239023d0e7631a8424823f2b4408f868d0f421d043c983d30739315e0b48388823f2b4434687930e822b4425887a10c120f4c08f468d8d1a1e12515cbcb05960af423c847f0f8a28ac54d4ad1801e1e5a54fcabf0dd22b4454f4c558a2609e2463c48d118d314e17c879483bf121c04b81de8ad715ac159445588aa18742418a5c98a309344e643e784be0f9a1fac6890e0a0fd2627c4db0a292abe0518aae989b158c3e64a9797c22a5c21d899a955f2abc4e64c4b882210b2624c3fb0b260f5a623c80b17c7098c3e644e589ca2f8a17bc2f905ed31162c88070807300cc01c44f5878613d2621c01d003614621e9c2b507a531062bb84f8987f03ac0478698834b0b140d28bca987b02e405d837f176e30ee08a84b68adf0a343018929128e2bf2277c56f02a213ba45bc28d116d30e64fb80bd007600d45484c1180162bf25b2c31513410956409881104aa2012076c0ed01d6255413a490d8c0224321b9c98f06e52b9e3048ae68e730f8439c426195e62d920a5c261029524ee19c893a8617180418549538bfa254a02ac19f00a914be2978c1082bf00240af490d84c2243251ac5e914692a4600e8a90805b097c0164a198c36190a4b7c5fd12dd19b62fd866c8b5717f450c443b8b2216aa109c5890875064e109819297d709645f54c37804202b403a4c358d3609d2429c02701750e763048653001e12c41ce831b03fa214a1cec60913ca194c18d831d09220e72610cacb15922d5a604c28d0d512cfe408828d167d1b462eb86d091732b9460446ed97be18dc23386ed09ae22e427d411f823e195260cca9510252f7e23785770c6d2f662c883a28227043c089414f8902053a5eac7cf11761c8a5ccc47d0b32191a346c591124a191c23e8a60827f1204611413996d62e64345868d027204fc0d54bd3840e1bea5d3c7d70ac61cf254aca950fb92e56131873c9553043c5544b8d83a22c263b080e095ff00ec0d64a9796922f7c59c411f97320c74074811e91432284493873a952b098c39d41c184b62a520c6c551046607040c681ba8383154411981c100e927b61fd8354938705843d74977866a0ce428a497188ce18ea497c16b17a523ae30089c2805300a4343c16902c21c9a014c7a502c61caa007c00f00521eec3cd876f0fb223ac343894d174e1fd2343c00f00521eec3ec879b11d61dbc43786090ca61a1c40782b515aa0c6c18e839d80fe0e72475c2c50596203c0da87f488971bfc0064113822a1a2a014c311001e1e6c089819f0fb2112c44e802902aa2bfc60c880f0526003458486d9063e043402a444b801e1e6c08986090ca62bfc40782b513e62b545cc8b6b089618e2385c16712e11a1e00780908227003c162880f01232bfc3ec400f8e16003c343809102322c0c08c831d18362b5c08946d781be07d2089c119063e02fc4bb811308d21b5c32a848f125d044e4ea81128123024400788eb0d0d1b6606f847b00d222ec0ea81f28d0f1c2c2c1c9ff0f41003e3858091058a1b64007878917961d4414685830f51003e048870b0db20b2c15e868713da28c43108119012202fc0078b8702320102518c7fb051a1f024f6c0910e160af4165868702322c0c2c1c11915e6046416782cd058a2a0405f868b03461b4c2c1468784b6) (q (ReplayFast.packedGroup 6 0x1f0404a816303ce058c23c847f0876002c0ea80df03e502563d780718056305c038800f056a2044071811b01b205a411d80950012075c06881b883af05a41c4823b143a002c06480d503ea07b42b981cf176e27bc4028405031b010c04640d982360ad40158c17001e1ea404a800902c6036402a812501a2075a06cc02b056a038c0388811171218245ef88010ea22afc0078461100629dc31b855501b2034a08dc02b056a038c03888110c122afc60b800f012a00240b1818d04762874401811b01b606e65fb87608237305c0b18389047628740058447033e00243048071056a20445ef880101c6003c258864906220384025804717961f8c18389e50ca6121c565859d023606e404b810b00ea073c0c3821e837327945658609157e09d461e85df0c6a107a023c28d031206e40dd8551008d063612e816300121ea40c681e780aa049406d81d78ec21e545fb418d900613b45c48bdf10021d44230880314ee18dc0ea8a1d01a613dc4d84095856a2454015c02b00a304fc007402b805601443ef80c7018201c4007860901ae033c0f5872707fe002404a87a5005208cc2a880cb0f8a0b2c33a8653090e16742648239170607a2065c28d03190256007807103d60ffc1b586090fb62f7c3e5874909622c5c04a89e50ca608bc2438acb159216743ee84c9172610fc3e287d702362a4455740958c122afc18a80cb0172103c53b84670129054e5888ae48237194c2d182070b4209e40518a9e80a3014401587de80a300ac12d807100a215cc5148461020e166c1ea80e1001e04ac12d87270012079c3b0876503b208642f5815303ae00a2083c6290ad5014601581070f4a182412d8071001e01440f587270012076c0f382bd0ca6167411c820f01c211e423f8a6880a300ac08387a50c1201c400786490622036c06f87270012076c08d82bd13ca194c243859d00a20fec1e784c903d608e42a881e904660be43e241e9887e1f5c0f4802711a907ae3ed8c010f9e109429b8635176d07a621f83910fae0d6c557405180a2002c033806510860c342f384170e01046e0ed800900521e9412d800f17c20aac00581d907f6013403a826914d60a341658675090e13240858097016609d421f85df0235041e3a4825b001e1c9c00481db03ae041c0f382bd045e1f742758b150ec2038423c847f0015079e0ed800917c20aac00581d908fe2c220ebc0710fb614e43a4860904b605540a48143028a26ac15982ab1802178c15e8653045e16744f387dc820f037c06d872703b6002458b80710fb614e45c487490c122afc12d800f0c920c4408382bd13ca194c11784870b3a1f742758b1503ae0194202804d061a13245348b931086105c22141d7857a067c028807504960fec17c85cd0f8a15143b4811b98021082083c0db0e4e076c004819f0e92182412d831117c220d415582af0016091c0a881d9009a09a403a82930512025c61b810701721f5c18a89f70ca608bc1ad859d04fa1f7204ac539171218245ef800f09620b3c06580951601036627b80cb13ca046c32940d3884624ec27e8a7109f1032e58b853917120b2c16782cd062a02e40248698805701c40078263005615cc2c085930406036406980cb018e28f41da8ab50f2a00a406a81ed03a2206c3b08405011a010c5f9872281a715cc51484610c122afc131825b001e034c37282bd13ca194c0eb80e1021a0c7c05f8acb03fa079603d822683af003c12d85731452118406982bd13ca121c304865304c60cc40388735067a1b943958abf03ce012c15985eb0bda178c31586a914d60a340eb8105087a281c49189cd01460d3c34d80b904f2081c08941d7876a167415e833d00ea02bc10c843d0a4e281c39d8aaf0146315206cc19f0b2616042b9826300e2003c25886091452119c23780d90182032c0638a3d076a0cc4372833d0a722e241a0879503ae2794329859d01aa08bc5658bb70e76025439185450ae2148428e81d11699075e06385810b26032c1da879504c61b941988071147a030400784b1059e0c5406a80950ae2074440d8761080a237a04acabf0bba176c26b84d51276025454f40d98ae628a42308609033e098c12d8071001e0c443728735066214e406982bd0ca60364070810d063e08bc37640d984b607ac0f3804b056618ac13483b505ee0a4a069cbe105560ed40f38b8c805700ac10180d30052098c395823b0dad034e2308a770666098c12d80710c1228a455f81d701a6036406386e50e6a14e45c48bdf0aea0794007847f08f20af41898a2b145a0ed43ca81f103ea206c0aa84050b09075e3048abf08c228a453b8333001e11fc131807106b21b9439a853917122f7c2ba81d703cb2794329831909ee046e337811a83af01c439a853917120cf42308a7704b6003c15e82cf059a0c4c18a8a2b106a2a84013803b006a1c8c42583ff0722055c2a281a902ea1cea015c071040600ac3048263001e075c329859d0e561cd411d82390e4614dc1a3839d176d075e13182cb15ba30243ac402b80560b2c16782cd062a23943048abf04c601c40078b17017202fc4d08027067a1cd439183ff00921cf434c843f081e238c1c740498a722b5c465869d0c6a2c82015c60904c601c4007831113ca194c243859d154e08bc024802b179e17c42f3833f152a0cf401185268057098c39a873b03ae) (ReplayFast.packedGroup 6 0x21fc3bf832104321f0c11288e5183a19f42ac85e10d7a2bc210cc19f01b1080e40b860f056a18ec23082190642043402a82030f85086640b860f056a18e42b9863b08c2214443f877f0442080c3e1822500aa053c23888a48407180c14686ff0e6502f603882bd017a080c16082c3043208e630782b50bfa18ec31c846108d615cc1238321021a015411c87ba848f1f643b7884110de088411c87bb044a01540a78b0b083508e6146844a8433183c15a85fd04b2003c51781a112ce199c3328b69090e16b4589863b08c208bc10c8321021a01544748443021a101412c800f145e08e44b680970506248c14683430f4a312455a423980ca281c3dc804d031908be1ee821f924221aa10cc12b00ee01541134203817a17f403882bd0406203c08d8ac0812b046459281fb012a03cc55c409588d6003c17180950dc5080e05e85fd04b20af40078a2f00e218b410c820303ee07ec10f8c17034219945b4804b048216b446e859314bd087e2fe8259001e28bc0d089670cce19945b48065080a203424385af0b5a2484409880314be0c841ae804d021a201402a818d0f51086603882bd01de03cc4b689671019080e03888070ea202f42fe8259057a003c517826b131201dc0d041eb8bfa199c24384a312da01d404b86c88343199c33284a3129d02f60d080bd03b30afc17087f4817b068403882bd0fc6203c08c846b097e2b04243896507d61104406840b0146283c45880bd06860db41ad8027071e20120d0c071057a0c440ec81eb056a183c15f86390ae61f140d085e901660a4c5f3826881671d3c0b4823b071209a40f781f505761d6405981d5039e036c025800b093a01d20d0c6670cca2da425181a083d7076403882bd0fc607a64068a4f090e199c33485f90b6616b44098803147220145958125025627ba0ecc2bd12cd06863a785b30b5a1e5403a8a9b0096164c46e418d84660632066c47f009a0332038c071057a06840e6c86f02322bca0d0c00f10fe0f741ef892100a221aa038c00f03ca0af400780710399046e243866680e3046c15e81a10d4201c423583151572121c33385fb0373232c39e41a1857a046c18a81a10f8a17f4393814b908e052a0d0c25b057a046c15780c7018201c418a82c70592068439387cb0e9211ac004813300ea01dc3458a7b155619ca0d0c25b055a07643934071801e079415e800f039a0af40d0825b001e07a412d82af00e2109c07f820283430af408d831511e2003c0d0411b857a003c0f281cd04b60af4007811b03ca0abc0dc81eb084e03fc12d81e503d2080e3e285fd02961c9a0f5c119001e01c40f2825b03d31a843ac8a2f0bfa2bf20dcc11b0232045408782bd001e0b1c02381b9084e293c5898bc68373003c08c81e903ca06e20f4c00f00e1079e41e876b121d079631381d78fc2098c39941a1834207363f086a10e6506860d081b98d421cf43508967001906d63138be10cca0ab420c89eb02a217da0d2c1b113a506863ec89670fad046e08d818783f60c820a9c9490e161cea0a7c04713be243c23785770c79046e58c8295001e046c58b8b03131224e408d819f052a0af4007831104d60c841498225160602e405f88e515ae018413880a304da068c4e986c700e204cc0e0873513be07340d8411b86422c0c06cc1e5017d0256023863b0c7a27ec199860b078219ea038c7e10fb21f5c028c62712cd011e30689708057007c01181bc801f03640158071063a043c18d807f00a2011c00784b10ef6205430a865303fa025206cc02b01b201c60238051058a205401589f308de119c23088010ea22f2c16682cf027201c4086811500aa243c3d489df167d0146023811b0056014406cc31d021e0c6c03f8047027218244f989790ca6119c23781fd0aae2d5a028c04701b20b3416782cb0056014408a811b13e625e4233846f0ae6053c11d8931036a1d620a7c7c516aa0f9c4ef87da82732afc304887a81b3011c08d8609157e003c023829500a2046c01589f308de119c4bc860901b20b3416784b1154e2d5c158806113be15642ab871f0ca22b6420589230bc22b741668aa715521bac09c8995017600441a84139859a2aa437582cf059602d404e813904ae14f400183508237080c3ef40d996d62b72028c02b0642088416582bd008e014403880c98c122afa038c02b13e611bc4bc8321017e01ec56b8b03059a0b3c00784b115ce089c55288e51342068c0d086eb12e22d5c4ef85590ab62b141a889610281014612d87fb0fbe28b45568a96808f00ac0288047034a0c6c007819f063a01fc0878070812b306c56b88b880e3306c62287c70e92185442d40478056003c02880470c5a01c43e340478c5a011c038c2c5029e0c72023c9251732187430f8a5e8057003c0158481165900ae0158c1700e22ab402380cf008e00ac60b8095071201c411d800f102a0b1430a86550f5e287459c80c908f2121c3be80d503da073c46c8074808f00ac03888150c2a0b14329859d0caa1df460b800f09620c4404a81690476011c086876101b21ebc0c388f881b3067c40a86150c9228c4146824d12ba24d42d48307139a05bc04d821f038629bc15240478056305c04a8169071208ec03888150c2a0b1432a86530ef6003c25887af143a2ce423c80e100962b2c02387fb12ba081c0a94095805601c43be8c17001e))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac2fe82590236205460b8299052e1acc2f08a3109a617dc3338459005904c60388315057a036412c804c823709642fe82ad055e1ad407f845d05121a144b740d980e223c43fd40ad80e2019c18a82bd0622225406c85ef0c4e189431180e7182e2ce415f87fb0d660a3411c80ad0235040e29485390426228a056c07101ce0afc3138c170bde1acc51886230c4a0af43fd8c171672013c2fd877d0b6610ec2d788dd114e170c3ca8533042602b4451828902de040a08dc89d0cd2121c25584bb08c22adc1fe813081b3019c18a8313057a01c444a85fb0cca167433384ab094a121c4b3889d109a21ec3be85af0b6616b44538075167201dc1db84bb097a118c06c82590ade1f042998aa100760fcc38487070de61ba41af8c4e81b301c4426887b0ef60af43fd82bf058e0b2440a868b04b60ab435a82af13d6036406081330bee29ec3398409017e004421040d982a21eba033c0d900ce066c2fe800f115e102c21382bd0cce199424389070b66282c12c828305120a3408d42a9917a0aa432042f98cca0bde32188bd0c8211ec154c5670319066e00788af084e0af40cd824b0bd2053415f80698c8619042c880690afe0fe2034c64308f6190414382ad0cee031c03484ad13d619a20a6c00f115e1fd408c8b870976121c0a686688497003c45782bd0cce19942438a4f001e22bc0a6419b801e2fd2016c487095a12ec07e802d08c204da0c6c3b51821053632186410ace28ea08dc19b029a17dc22c841880cf019c06c41038b3a16bc4ad88a680cf046c03881030bfa0af40c3889d02320c8403380b8830f188c3128b390c4e17f43be8257090e128c0c3809712d9061e12c877d0512265c12587de823701c408182590bfa0af4026889d02320c84033811b12d9019e0fd811904b209ac038884d10f60af404b82831462273c472869d02661eba026c5fd0efa109c0d0806700ca04ac20286670cca2da424385ad0b5e2ce423f804d11d2110c0c6896d012e0a240cd814d1751040e03887fb01460b24163877b020612c44b68bb30171040e03887fb014626b444e40d981b20afc15e8103030e1fcc12c800f145e17f445782a8830f040c06c82bd057e061c12c800f145e22bc12c82e38bf60aa645e8a190cca28cc2d68c10830f003c45789670bf61fd408c8667170e121c25d410381b201c444a810300e20a5415f87fb0c4a188c59c82bd030e0aa40868119156e0b8623f889c855301c43128623064208843ef843b10e21eba11cc62503cf188c13e8b38830f17ec14686ff0f5d040e06c82c105860afc081811900e21fec44a82bd030e0c8403882bf0ff6225415e82210fbe2ab412c87af108e17ec144896b172205340f78adf0875061e12c887b0ef6067c45b828d166e30dc03b82270641040e15e8071112a259c44e40d9857a01c408180d90bfa01c415e81a5030e076607388150cce199425285ad117a297a0c3c25f0bfa01c407382bd03b2079c08c82bd001e097c1358071030e1f0442388b6830f21ec3bd8119162e2c6c0c3898881b30af403881a5020608140e680d883cf199432188bd03cd08163b78119160506960738895101a096c50c88bd0c82287c2bf8a0681b30af4038810301ce17ec06c880f102a04643338665090e12942d68a5f0b1e251206cc071057a069456b80d8834b17ec3fd8665143216b451d40d9862203641498071057a07640d2828701ae190a0d2c11904b60b1c03882bd0f820c844e787df055a07044d680bf11ca070c451827104da068c0d240d9833e0b241638071057a03640ec420388d230b206cc11901b20c820f3c5ad00d213a20ecc5fb113a199c33288bd094a16b4502410381ce259c44a88bd0c8228642bf8477140d039e30d86271029038e081845b095902f60738b18812b21ac0f34071857a003c0388203055201c415e81d9012a0b041618238812b0aa40ec826b017a178c2f785eb00e20af40078751100e20045e6880f012a0edc08c846b0626038c319828d0f522a844728a77157212fc01a803b01e60fcc4c488050e1208141a986790352055c40841d9817a01c40ec86070c5a0c445e6880f0542305c31982cd98ae0a4a154c2a9017a17bc15e800f145e188c31286070bd601c416682b505820b0c170824705c62ad4529833b0dca1c641988b6b0c72053c2b98a3d120229a2171c2cd056a0b840d9c3fb059a0ad412385ef001e28bc31186070bc611fc12b84870946196c1718289012e25b43dc8055021a18e42b981b285c711fc1fd899704961e9402a8761041a23242e742478bde003c5178607051a2cdc31d863908c215cc171824707fe110c4a542e38946196c119887485c317bc0078a2f059f127c33485b30b5e086461b84050c0e261412342cd8bde003c51786230bc62f34166880d04ae121c251896d012e0a244cb824b0f8d0b3613e8bcc855302f431186250c0e01c415e82a9056a0afc54d874f07f618e412b85730946196c3e287950b9d0aa63f18bcd04fa203452784870ea6095a13ec49f0cd2095c2d780210431095e1fd847f048d092e2c9879517f5091e33484cd0b661d82112c76108fe236210cc49f0bc617b44af8456817b01c415e800f017a080e40b82c105860afc3fe8259001e205c30782b5008e18ec31c846108de1f8410188970816086408680550e521f0a10cc00f10a2) (q (ReplayFast.packedGroup 6 0x4f2038c4090bed00ae12d8071031a046c22185510166098c0b4823b00562bf2059c07104b606d4089880901661984098418d88fe11e40c68bb50b5a128c26081bd0b9e08cc11d8112837b15a4083814f88ba17da08dc07104b6046c131894d02d22e5411d89dd15fa293c00f8023090e06f433185c1098d046e0da82fd02261d844748808822700243934071833e127c38a80b3176a00241da802907121c9a034c80905fa127c1128070808f003c02380691156046c5fa889e80d3003c02380690f86053c08988a4829f003c023885110fe1dfc016831d06362dac0878223029d044e0898047001e1e042a58ae30fc1044e023800f005a01a43e1885110fe1dfc18e831b16d6043c11082230fc2053c452858d02da266c543873280d3011c0078069008e003c3fe811303ae205a0d9c4cd0996100422141a186c227da0c3c5fd0cd60682023c187008e003c457864308f6003c45788bd0c8200b446d819b8afe28120c3c00f17ea011a0a6c9d90a2e15840a0404380860e42081c4a90ccd04061bc837b068a0fd2066c3ff093e2852038c49f084e189c38a8967137a0bfc03840b38c4e096c33186670b6620243b08102809b127c2fd89bd0b660c143b0810103b20362023c02d0166011c0a6825904d602c40668895005a0132081c0d908f22362026c26b04b202c43be831d0636043411087df009a0c0c17d866b01ff08e402a840508f2284459c404d84b2061c02640cd805a053424f877d0bfa066c18082fb0cd61d8402a822508f2040c59c40b194621f044e18268808f02cc12c85fd005a046c107831d06360434087811501621dc412b82230fb2011c131862715f902c6016831d022a043c086831b084e09642fe80b1033e088c023862705f60abc07f871705f6189c2fe893c808f011c2138b1300aa1184507863b0c7a0ccc1e0860b0c1e201c48740b18bfa092c016831b04420c74086842704b202c418182fb051219ac11c849b0cbe1984202818d0b9e15a45d440b18bfa092c016831d021a109c5b481e70162188c0d98247156902c621385fd0496079c5b4825903d6199403280cd0b5a02c455a420f8236083c44782570ee21dbc4378841005a0c7418d8b6b021e088411187d9029e2264585858d03ea266c006804b14a6254a12bcc290f75092e12c825684730e9c066420f84b217f4016820f060208e4125876d0cd61d8411288d908f203643118a06849717f4125802100120094542843d0bda260c06c428984b217f4125825797420a343a3424b860217f4335876111b2118423c80d90c0e18ea11cc2fb060217f424f876d101a1d843078239043a1ee211cc7010e79083e12c85fd001e28bc5b4820f0cd2095c33385ad059e281a10ec98500a9083e2fe8b6904b2003c517849f0946079c1078665034216b409580cd140d083e31181b3140d02c612c828d0161079e12c85fd0c4e20dc0da81d315f9040e31180d88167040c059877b03ce1fea0ffc6170c321b420f3c0a3005a25b413c831d063607e4087811502322b92098c551118902ce0818427005a003c589831d0636011c086810f022a046411081310fda1d3c3fa87c513ba1bbc31c863b0ae6118402a87a7044e05a40fb81f517d6012c0598075021204f65958443099504c62138b1301462abc527827907ba12540fc884e8227183c016824d0fce303c13a82730b520a7c14e8113008e026c0ff813d07361b12081c10302621dec43d884d02261fea0d2c19b093e17ec3be8663043a16b41828761020202b40ec8b38833717ec4b38b6903cd044e126802d04ea09cc2d4831d0636026c0fc811502261a0434f8b45053e030c617844d083d04c6081802d0c1e236c0cd87f5108221bc098419b8206183c0cd86250c4608e432e865f034a1d3c54d86390ae602b41fd820f0b9d08e60cd86230c4a08e43f9874f1536127c12b4239834a040a0cdc1030c1e0a54188819b034a1fcc3a785fb093e198c10e83050ec2041431d8461168627842d680ad06d2234454d41d9882e2e920d2c24d0c1e00b42d4827504e60a7c14e831b008e18e404d81f9027a156c362419b8c1e00b44b3886b107a1fcc098c24d04ea011c31c863b07861502081c02d0206189c5e688db101a203c24f831d021a02b2081c1030261053646d889c826300b4188880d0236203c18e810d137a04c44b3821d0202233c4f741318bf6127c33185ad015a200c22f8a5e823700b446d4103805a0c7408c809102062e543eb4103805a0c74086825b0bf6127c38a80d98cc616b40c680ad88fe2cba038c5ad10f901a612c828d171609a2033c0b915021a62016c00f005a01c445580670b221f82033c00f005a01c441888aa805b01a412c85e9005a092c0334069805a019c0078bf5057a01a415f80ad0bfa0532056c00f115e0af417c4069801e2fd421388af057a01a2033c02d00ce0afc5f5800f115e0af406c80ac81cf125c5748ab081b317f417c40ad801e22bc3f9874f05c5019e15e807100ce17ec0d24067857a01c403381d91019019e00782bd005a22bc12d82f8805b019c03880ad005a17ac2f785e30c0e189c312862301ce2ce418a8071057e305c3598a3111ca102c14b85e10ff60b0c160884d10f60c4c15e8103154200ec01a886306a6228c0c284d50d3a30e2016c0ad00ce01c42058131113a109c18a82bd01b2) (ReplayFast.packedGroup 6 0x776307860910260bac45441db86561de41948235038907662fd8664839b08fc3ee41c783c6082c0ee41bd865e0cac17788f2837303fc46641b58e7606941458a550fb906ce30782b5057e093413a829f038e18e431d808f089a13d20d2c79f1056003c444418d845a01d402589a90535061e16a824d0c1225740b982a50ca615840e586c30e5e16920c0c6250c4627f209bc62b0c5227f2087c3f109710276216842b013a302a072c0e5105a2ff441140e58f9220b4411846b0eaa207c40c81370a7a0394414868f171218c453b818081cb208c416810f08d6067c3c582930076296413580bb13ae1cfc0728133158d04de40e81870ae620b409b8575034a15dc0c641a58a722e2441141378eae20a4087816d0a9604dc2f2870b04ca2bf20c6c81d030e19242b98823105a1d5440f88190f160634414854b0e161cfa0c6c46b0a7229dc06984f7031206344fa8aa2831b12fc08884b913ea232c5704187905a208c2358755103e206441786090f1629dc0c388290a722e245ef80ff0302034c27b8189031a19bc32981fb07c5063623583731506044455c4189822e00d425f8083035d061e0b686b9169506065ef834701a5057e52b817b0d31052e22d89c88293151c51a88ea815309dc13980ef0151051e31185b6828b183c2f041378bd6188c3128b068263028c205842f149e09dc4e6817b02ee03cc5b18a90823709342d483d8822b14d457f411382f612d4297827704122aca087c9270e7d03fe30585750c6d03c620185d081cf123421840d589462fb2067c24d04e60a740b78bc8816707140e882e68163151c050c5f911ed026632386430c3e22ea046c42d0856029c5484071857e2e12034c143028e0a02033c25905160a02024c3e117ca169a023cc2712561902008c0a31129003e0078011008e012440b82b500cb22ac026c8af0e410126008800f03ad00b646e804b00e900460078011115e286423d802b94f21902008c047005a00442f786270c4a188c60b8049167200ac13580b1009a043408c82e1026d01362f786b30c4a188c0268b38805700ac3594049808e00443138c17056a2f34024894d0f520194086811900aa11fc4074065808e0ad40088627182e2f34319802d009b0c7c1108593163d0126023863300570c441664027836e1c2a008c027005620543bd884d10f600441358049113a046402687c1023200b418f822311ca2b344d080b900ca102c49180a10d3a2ba434486810dce2d1457b4065823202e44d0802d063e088c4728acd001e30fc032809901ca2b2c23484bd07e61c24383867915f60982032c9f51342019c1588689081e1c7c38280e6809b17f414687af108e24ca024c0270056011c0088c1700921f043be818700ca04ac12080fe8093011c0138011129a305a015c047004e00442fe826b182e0ad403487a90056203c02382b5005a23ec111846b14ee2b0408c8acd100e26b40248acb0d3100ae02382b5004e305c00885fd00d21ea4015810d00aa11840268ace80d309641468915031224cc5d7809710a6057a015c047004e0ad40088c1700561ea4026880d0093011c15a802d063e088c4728acd100e268405c8805009220442a58212809b17f424f89bd12ce2ed42d98303100627bc0958054805700b40b4828d122a062447c4011808e009c60b802d002221ec42688150ff60934026889d02320c7c03480710f8223940154071902a093413981f90ef621ec2d4819f044d01a608c802d0c9501360238027182e0c4400888150ff6093401689cd034a2252008c0470622004414986328023011c15a819f009a0044407404d833e011c15a87e3100e00b4034804d0bf617e44068c1900e2028c4918a39021e045413c80bb030212da026c047056a1f8c03483110166043452287e301e205a448a8009009a023406c8453027902ce02382b50fc601c4034408d87122ed43318a5f100616cc47f4071808e0ad452287e30622245400480b9014601344064069808e0ad403485fb03d101a602382b501e2199a015c02d159a2cf2008c11908d6109405f80110081009e015802704c601a42fd800d0f5e11ac0dc4069804e096c1318afd001a0cf43d78021023211ac20f81b9157210244e840278fb2009c2fd85fd0fae1f1405189ac804f009c3ec811904b60c44393808d05f60a4c1348069029201c2046c72704b60c44156814504d2052c14940278fb20464089825b005a003c3938929051a1f1410281cd063e26b405f89f5044201ec04f802700d210242ef85f704e605440fc82ad05661a0440480d5019e1c9404683eb097a028c24b40698fb2275c3ef402b84b600b4015806904c62b7419887190f5e02cc1d78afd074a0ec42fd85fd0bf2281c54d8a95014612d2059c04715ba096c01683110042008c2d5829313ba0704134877502aa14e45c48b170ed22cf420f863512fd01a612d8311022601a42fd85fd0fae0a4c4ee8269149e1c9c24381450566035c05940698226096c1888afd00d2046c17d829304d205140a4814f0565046e1568be102a22ea2034c11312ce0bec034402b805617ec2fe85f913ba04c408d847f08f2035c39381db001504c60cf802d04c62e5454a87190146293c13c8a39017202ec5658923030230ea08dc5fd13ba17ec3eb8113149e121c059c5fb01660bf44048761036502ce2fd8835019e))) (q (ReplayFast.packedGroup 6 0x1e3c5278487084e04f400f4023835201ec0d5401f80d6018c036891700120034035806300da04dc00f824d13de177c20f89d708c2308c3be401f801200343e681b5088a03040ee876d004a0084011877d08d62ae425f8487003e1ccc2fd899e803f0fac243846b004a007c010841f0812152402880d713460e4206bc1370aa2152c3a387751322193c2974023801200343c781370f9a06d422280c103ba1db401180d7122a052c2308a7512ba185426c80cd0b3a121c0df85f10812179c1c185e10a2201420dfc02500422db421e414b801e1d5c3b68137004212ec25f848707d606fc4ae84d90b3a26642a4814b00a106fe3b680250012008439988af0bf62a1421e86630bea0aa20a5c17b0e8e154448940d78c422e1c004800d0f1e1f340078757036a111406081dd0eda12ec243862104b6008432183a3117a06fc2a480510296188409b8023003e0af44c88747123a0a4406b41bf80120782060c1b5088a00243c780c1016a04dc04d800d02321d5c088811703ba1db4011875b0ec60dac3e689f5037e1d1c0f481eb03f21de44c987751712055c4698b3d13a607ec0d641f9826e1d6c3b18015132205ec0d681fb0d021a2c37b835f0a32176c26d8aea83d3008c29c853303d107ae09b80230eb61d8c0d5817b14b61de45c489930ee906fe011801f052209142a881be83d31dd44c98778818304dc13a8277001200343c7811702220af408c8757021a07743b6813700da01ac03187cd03d21df40f589ef050e030453d80bb0ec604dc3ad81f9005e234a0fcc023003e1d1c48e874a83d7002409b89350e6622bc0ec832d0b7e242a0f4c1170ec6044408c8757026e008c00f875b001211ac53b8727123a1d1c15188d283bb06d4213844083b7045c61841b5836a00240358025004207743b68435090e07a42fd87cd0f0225cc257841f08a2076a0f4c13704d60094004894103c326643e641dd8012232c3e641cd822e12fa0dac0090f1e00340da81cd0ed906d62308009001a1f34235877d036a2db44b441db80d6018c0368137019a27bc2f18a41057a20d20e6c137001206943e641b58bda190a0d2ca4f014626ca0c0c53f173d04de036806b026e002439f8063030104de3a781a5036a17f43c086150042008c09b827f057a180c3b689590ee22b6c11f874a834b1d3c036806b00c600245f58ba10f1e0a2c0d2418183021e3a0dac74f00d6018c03689ef001206d4172873f001206e63c7800f0f9906d63a7894705161d0c036806b00c600240d2c73f0303003c48b414b943e19dc1da413785161d3a083c00b03c103460e280b303a203440f840e9847e0602028c0510349035630684650c6d033630a891080a32a5406688a71026183c0da87f901d203540838051113604dc45482d5126a2a644f28653012e224c243859d03720c8c18785cb0296173a0dcc1cd065a172c2e781290297101c1c08387086904de0838051113603543bc81370766052c0e68181865a07142d981018b96173c080866882971de419182f505e600b43ee4137820e06d43fc82910f7e1e7c40989570b52093407480d510ee21243bc89fd0b5a04dc15e83230fde273413a82730b96173c03b81730a520fac2018a5713a62184017837a826f03a44fe85ad030206d43fc879f17da07642438137112504062438100826f293c444410187d6171c50984bc81d31f741d483a701aa08fc438873a81ab0334453857301aa2e7444440d580a2226c2358888819b03343218641117a11ec2bf89fc819b24240dc405180a2229c096813f0902076c321864703720f54056c14b01c1014608380d5036a1fe43cf80511126028c49a881304b60a440668779025a0cb437c80c7055e04dc056848712da222206ac8a9036a1fe408382910f3e014444980cd0ef204b4196886d0df211e423f80d513f903363df82bd01461de455789cd04f222b4126817710260bac17488a900ee12444ca8a9080a3041c3bc81dd019a014445480e913ca194c243859d02020c9417488d902be2892080c12d0201057e2308573145104060838291019a014445480e913ca121c3df879f0ef20cb408086f910c2265404b80c7021503a615e877901d204b4080c43f07fe0cb426784a10df103a615e8107036a1fe414887bf0f3e218447a803b01d209c40d6822115ea0cb2074c1070f3e0a443df899510c103360da87f91026033415e82d51152259c13e8180819b06d43fc8813049a109c08384b105221efc3cf88770ef21ddc0f488a9019a218447a803b111216a44ab827504e6025c04d80e90fde01dc0af810083d3204c0ee8427020e12c40da87f905221efc3cf85a912ae2794329812d111201542308a290aae169439b871115b103a62fd849f0432199a05ec09f017202f407488ac80a30bac02841dd8c0e18240ee89671151033606684c3147d041e08388a08373187c30e89fc820f041c0dc88a70c86191c30f861d0b1e27f2083c1b9114e041c30f861d090627f2083c1b9114e19042bf810683cf176c20f41078372229c45e847b13f9035e12d898b01ae041c1d641db8c86133430f861d138227f20dcc889037211ac44d812d0af21f720dcc1b50ff2076c53b81dd057a21243bc841f084a177c206834d069e09cc0dc87bf03c622a412187ee83c7194c07f8bd283730af42ef827310ee21243bb81730371) (q (ReplayFast.packedGroup 6 0x21fa1cec37910f6061c43340918a561354048438f87ba0f6c0a3438b82ce1c621bdc37b10cd08461458210870b2c7440f8383801e1e4a1c0c3dd07b602ce29b80b286f70f7c1ee892086f30f7c1bc83db06f6190c23084b886f70f7c1ed861d0c3e078c25c846116650de61bb83790c3e078c1738b3286f3190c45e833b03c50dde30e8bda829b01d414481d90ba10016002814c83ff183c0ff436d853a1ed2004c28f00110da6258844086cb12c4203400d899e00321a9c4cd00190d46265800c8693131c006434589a20032097c12f00190496092800c824f049c00643418932003219fc47900190cee23b800c866310fc006431f880a003218cc4c500190c56200800c86270ffc006430f89420032186c4a300190c2e24d800c860b127c00642f987f60032177c47f00190b9e23e800c85330fdc006412b82560032096c4810019038e096800c80430a6409681c50472189c5bb85e902520b9c2d9802101c5078e0058718833706040ee806c830f11ac4c741478a7a00ec1bd40bf87ba0f6c29680b3868e0dd2048c3dd07c21452016c68d00a90036048880f001a22143cd800f104e0be43dd802d021a0714059889f11ca0be43dd886f108202fc05c8035012e299c3fa8197051624b2059c7d9001e209c11f81b505e6082c0a38625140a0c142c9899b0a520484018815510ba26e444c402d910a0244407800d0fb21e6c0078827047e0be43dd886f108200b444f832d057a0bc414e87f500ee09340628899126e2e2459e402d83360244407860f001a0be43dd87d9108200b402a87f508c20b540628a2913ca25744ab88990aee078c2278186801b0be43dd80b3113e22143cd800f0122203c5fc87f5104e00b429987d9047e2d8444c84d516c222640e280db0fb215c40e7800c805b22143cd800f033602443ec8827047e0be43dd862d00aa11842428a290ae60a2c19382ed05de00b2059c8850f360be43dd87d9001e209c11f819b10de1dbc166830f0fea0c2c0bd80b311ce1774186810d04ee11bc23388e501362762187c00f0516209a059c8850f36003c41382f90f7614cc3ec823f03360c2c0bd88e70a32145c0e280b306b6167411c880f090e183c1268a4f0bc209dc4478409012e17ec3368439028e0c145028445070e0e142c983c507ad0c363ec84d30bb6135420e8899068605b42c68506846f107c2ed8015084a03fc1a382690dd205d43788a64820708dc46b40d18c4a040a059c7d901a202cc2c98581144505860b0818b0296063a058c1bf031602c206bc59d01ad0516126814486170af41758991049a203a028c191051e27a414f8050860b051c2d983c714090c0e018820101410c060da80630cc9066e44e8301090611ec502819b0e1d0c0644e8b330c86191c30f819a85f7018c33142f985f2209c3cd800f11090be62cb800c82070a74081807485d302bc08280f906590b9e13e82ae85c70cac106c32f04920a7a0dec0a31269022e195820d01f2022c03a4009801206f2068c00901a103a600480e8831b00240c640b3801202ca016c0090059032e00480ca8423002410842cf801223ca166c009110108c600482308593002443c41c580120712163c00910d10b0e0048856845b002411642c180120cea159c00906810ac600483b08553002419f42a380120e9214fc00910650a7600487ee853300243e9429780121e52144c0090df109f600482e880eb002403a427b86be2c12134cb89002a29dc4664265803225ea130c2a70fc9095e2478ac30975092e2f185ef03721cfc58e82690eb20a4439582410f1d010e2a884030085091e0a58137032201b2121c291065d0906004861505aa093419f8341067a257449a8991139a05bc04b80d70e7a10f42ce84870cb108e62d982f30cd1052628584ee80a3052402840b181620142050c0a100a108d631f805084671594028422786160142112c90d00a1088e4f880508433142c5c842138a920142107cb5300a1082e2dc8050818b0314028420594a201420fcc70d00a107ae4c3805083d316d402841e1932601420cbc19700a1062e0c58050832b065402841dd86ca01420ecc5b100a106fe27580508323064402841b58bf201420c0c5ff00a1052e2a38050827f150c028413d8a16154a09bc60100a104862a2805081b3142c3ae40d78a4e0142061c52100a101ee28f805080db148c028406b8a3a0142031c5af00a100de28585ba806314fc02840258a161812010c2eb0c4e076200fc2bd170900562338b5c8013018c036806b122e0024007874280131d5c004801f025a01ec3b6802500420054399849f0bf62a1421e85f50bda036200ac757001204dc00f807b0f1e12c4036806b00c61d6c3b18ae7018627bc06b813f057a1df44f28ba3003e1db40128021090e10d421f875f09621d8c3ad8ae7026e194c00a8ad90e361c7c39286ad006e048415880bf040e00c460340378e3a1bcc38d801f0eda00940108487086a10fc3af859d15921d6c3b18037017e02041bb8345068e1ba43ba859f03021de2061c01f09621d8c3ad8ae7026e1db40128015004209342d4893512ba033416a84d915b2026c2438ac9040e1c7438d871f086a1bcc34f82b1087e030c3af82a5006e158405f86e901020d141bb40d7803e04b4473874a80f7002403d873f0183003c3c7407b803e09ec09681370012) (ReplayFast.packedGroup 6 0x24d426c895d018a1bec0b98887135e08da042c1f503de021407d40db847e05a414881f501b615e207dc0fb0429082e02380898c82115432340478112222c2cc8587008e2972044c58d01121fc4137844717c6202c307820b111a189410882c39182208a105cbe31016024441182b5058a0b0a048c28b012102261378447110e2f8c405860f0ece20e404487b70a7206cc411820b111a2fe44ae817702e624d426c863705b2118411b86fb08da038c02a4237849a135c2b089750bc213ec5bf801301260c22105c83917c6202c0d98823049a09bc30786250f2e18dc2308055038a2ddc10585fb02f6292444140898112223411d8be31016183c31c823705220b32044c23b02d22f8c405895d12f205bc11b818f123a0a442a88089065d011e30f8046852f0a5c2e742c9824e04bc03a42c38c12208c4bc863b078618243b38839063a0c6c03f86531586155c0fe81b88577038c1964299863e173a137c5930b022972134c23f024e01d42d9823906160c6450885cf0b26297210ac21500e909762fd83050ccd08de41182b5188d08d62ab81b6812b025411a416d81c60b1a09fc31302420cc40ee814d027e0d145048358829b04bc093814c82cf02544c040cf825e092419640c1836a0bea04ac0cf02ce030404a80cf02da1f22060c0cf02da03043ea405980b208da0d9c0590365044e02c81128237016408d424b80b22a8a002c0590009034e02c80d2845f0164466403980b200e2113c0591205088e02c893a843f0164353421d80b22a4a0ffc05916e507ce02c88d283db016416f41e380b21a720bcc05902f1015e02c805683ab016459e41cf80b22c8a0dcc059121d06de02c8b7a834b01641d0418b80b219c20c3c0590cf5059602c86e882c70164381415b80b21a0209cc0590d15018602c806082570164344412580b21bf2085c0590cf9041e02c8a6681cb01644e94095819e24bc06781670c42245408380e5012a00ec2c48124812b22bc08585290b120254092cbb914c102560678155035605bc606828b012a0b1a085cbf90061041e07280cf02ce152c39140e5819e059c2c485eb0582140206ec16f00cd033e06785eb0b2a141c1e58646819f22bc30f861d0c42002c1258a5e817f29cc00581b8817b177413785188177016423085390f961d24210837f081e15cc1e1864701a61f7a05cc059014602f408980ba8133016429c846b13aa03fc5ef8268812b04340e280b9012e24b2048c2c90585009e02f8091004e0264067873f02c6042c3d580e5012a164c2c08a72812b1cfc131816301920a5c04a80be8193058c50e8870817f01bc13181f303aa041c05f80c8819f02643d5873f02c6036c06e80e51176033c0f940dd81b61cfc0b180dc81331cfc0b1813901b6026406ec125025601d40e7829703d9026606e809902a303943d541398f561cfc0b1813901ca042e13186d9021504e63d5873f04c60cfc02a410b8c5a2ada067c263039e07540838871052e02fc064809901c903260928054817f120c07282ee812b037c02a40278122017c04a8573004e02fc39f828d0fca098c3ff825d02c6246c50e8871057607d40f780db0096073c0a8807515be129c41783070216025c49a40bf92521cfa013c0910e7e209449480950ae602443c5805f0e7e098c3ff8819051a1f94013882901630164126840b1196108427985e1034a07fa013c163004e1c2c4dd83a70a9d0256048878b00be1cfc04a80b0804f249c29280270e1606dc0b24027924e149401388708163098c3ff882d0c1e067c0b181331032246c50e838914e6111c0678829016220bc06482270fca290c05f40c9826620643aa80c88163033c41482630ffe183c0cf813310321d5405880c9819213544be837f0d7a004c0ad40cf8a9a158a064c5290a56158c41440bf80b2093416a8a2908de16a44ae89cd09b203341038ad90e3a1c6c35d8c250dd10256048805f0e7e058c36c891b138a164459886448123017c007878f02c602443d086d914c502460488573001e1e3c13188c30f110246048823b001e1e3c08f87a3017e02543d040bf82c61b6449f4095801e1e0c04882210f1e098c3c482b50c1e0c84086821c8123003c3c782630f12058c08f87a303de07d44cd815101b6037c52986450f42024402a87828123183c15a825d02c6003c4a68787057e033a02fc785001e1f2202ec16b123101661ce83dd07be219c10f837900b20c141d1405981222154064881f03160e6c02c805f072a0e6402e8867012a02fc5a8853107c20f74609816f0a350246048881f01930e0c433409186620de40598091053a0e8a048c13910fe17ec0488331027221fc33385ed0c46189421b81e3015e0a64093800c81670c54097800c8123219c1c28095071602444394095812a21cc43383dd07b60324059885481930324433837910f6061c18940c9819208bc1118854845f0254439838110cd032604a80c902420d5a064c09506b20de443d83cd0b92018c064887e84470e74189812110ce0f7c117813f83ba0cc41c64095812a215409f818b8f660e3c3c9413f812a080409f816b1441025611187b307360e641ca805f00ba01641bd8095030207740f0818b073a0cc409c887f060a0aa4219413986f204e2111c37907460e6c02c805f00ba0e541cc879306f602540cf8867001e088c40f43a38272)))) (q (q (ReplayFast.packedGroup 6 0xd8401fc6f3024900f613b851306c21bc436981650aae071a01cc48d02920b6c16e8a91014e1434289803c805b004c246802d1116293c3d0402d891a2dc421383370072000c16a802d08d6202c5f187d48073004c246862f175a175c52687a0805b000c16d82dd0596123451484bb004a12e42ab821f07da028c62581b88027000c16a82cb057a04d4009878b0f1200b43c140338f160a443c1402583d612ea009c135004a18b400182db05ba0b2c2468b71002614f401981cf00c22a4404686e10e6e059a019c0130a7a109c19b8025000612340b48b0d007218bc2eb86130c2210b4215827106c2069c37881550066059201cc48d161a05a4009853d0a7214a40018149026a00942ce864d021e069c01f8411007100fe21585e106c204ec2ae84e10de100e62468b0d02d2000c01285290b3a043c0d38155007200ce1f784b908c200ca01cc48d161a05a400180250a52167408781a70072020425d8461007d043e0b78271116a030a01fc155006714e42948b29006614e454487da8073102c2468b0d02d214f429c8529004a18b4001803f0e261bcc1b080e704e2069c0aa8b290f3a00ce1008502802700cc2468b71084e0cdc09a80250c5a000c16d803903222c34138817312da10b421885d70826104431781410de21cbc1b085a5021e2ec41cb839f002619fa0a0cb0d0dc219cc0098bb106c21bcc39885a5072e00fc040814a807f11d425c4039891a2dc416d82dd0596073c09586cb007200fc216842b04e208a40c181ac807f018439b86e1091a175c2058411028100e616e82db02561b2c34182cb1522039c1388229007d00ce246800302922dc409a80250c5a0b6c16e82cb02d6073c03086e10e6e00e413b81ab014a00cc548808d02cf248424485d7028318bc2d2839702cd00ce2468b7100c21cdc2138337006619cc0d7842b0bae176c31781410ac216920d7c48d16e2060e1b8821f097900e600182db05ba12345b8816b00c21cdc2138337026a0094316827112da10b421885d7082610443178a910b4a0e5c01c416b891a05a45c0403980060b6c16e82cb091a00e40d78169039e1b840b3c21f029711d425d4135804a000c16d82dd091a028c21881db1522265424680a308620d6c001814904ee05bc012842d0bae18bc2ce80c305b60b745b881db00c21cdc35f85db030604d429485a50aae13ec018814b0f790096001848d004a028c0a4842d086209dc2eb85130c5d0096001848d004a05ec29980a7007a05262ef826d085900f601e8276814f12342ed814f085500f62ec8bd6804b029c205864904d6109c012800305aa0b2c15e848d12da2d3c1368271029e2f5c294852b007a1bd4408403d84b600f40a489bf0f15053e2ea850f0c5d029e00182cb05aa19241358427004a0af405384f10f120526310825b050e0ab40a4814e814f1e243c180a705221e2a053c98b02d6221a01ec1670f79000e463848d084e303c19b88ad12b2195c4aa80a7014a175c30986110b3a09cc215816f040e0d6c28980c30e7214a425c81cb0256018404682270d061afc1df837d007200f40018182839712344ac8613181e109c19b86570c2222b4053895504e6081c2eb842b0a261ce425c816f0b3a0d6c061852903d22c340e541eb810212e20f4c48d12b2195c2eb861108560d8437987310b49072e1be83bf0df5071e15b8638838b08a40d64191891a2f040b4c48d17550026147824500120ca2085c0a3013e042c07286f304f5040e493873282031a6c61a8273013605cc33940fb82b229f207bc0db0f8503ae007888c81b722343d1800f105e0a445e140d5853a19a2064c2010062099c5104007800e1f52044c127061e0032023c29f065100b6148825b06520cac16787e901ee18a4155898b1252071a004c29f025e0022003c0470ae6001c044888a800f001c048802d1045023e0b4828d0322052c11d81ba805b00b404787b6805b03245f1880b056a183c31d846110b200b43cb40c997c6202c04787b7008e0ad4307863b078611842b980d5110e15d43e6880b15a61d9c41c879700aa2b545b5810d03720c842238221019103562a58c4c811f2534003408584762672003c7f117c6202c41c80070366208a003c007057a0212003c007008e15cc5f1880b02061edc0478bf91119021611f80d5000e2f8c405824d008e15cc0428579052226443db40d5800e2f8c405824d008e15cc41c81690f6e06cc5fc8823111a280c047c0e901a9001e023857317c6202c41c81b31046001c15e82d5111a08fc031810101a9001e5f1880b049a20e402381b3104609cc3078573018a08fc44380fb0aee15d40a587b712ae05cc00382a50386072c0f886c70d86013c0d2872f088e169452e865303d22232003cbe31016093441c8767008e06cc41180db04e615cc307823f01f6052c3db817312ae048442c80c5110e15d413a80eb011e00e400387370b4a194c44680630b9e1e5c1f589cd028e0df41b1834b07d1001e030800702b20d2c0d7808306f903ee2e581eb0b3a194c44640db808e15cc06280db135d011e5f1880b0416222c30780470585035611f832d019e09a2023c04701b61edc105888b17c6202c30780d511da015206ac04701b6082c4458be31016183c04881c501c61fc40fb87970b5218dc06a846d01f6223417980e881f71edc3b3883917f2) (q (ReplayFast.packedGroup 6 0x5740ad80e311cd05762ce815d0cd20c3411682ba82bb16740b48669104a121c20589210a1e17820adc2bf12c5029e2bc8008813f20c4039c5910011006641f84bc8003000400c817b0a66028c4774019800205ec2998bff11de25dc039851b11661374299817b003202940fd809f014e0d7c37886f70ce6056c0178b74814f07ec04f801902ba029c08f415d80fe268208fc06116f902a637b8a8102b5029608a8b0f0d810006000878b014a047c3d040a5833e09ac00082930f161e340d987890a5e1e740e08008800305ec29989ff0f4214bc039851b03061e5c29985dd132205ec15e84db09ba176c3c68001014a1e42000c41f06ba05ec233846f02ca062c34a86af01520004210836f02ba2632052c5dd04ee1d043c6836b03ce119c23781650de2038c1af80a5045e2c9c587418393fe1e8403985db13ae1e5a036c1dd030201b4102816f0b3a1a920a6c599047e085c54440d792ba194c0b780d6823f047c3d1861b029905f608f878a82e72cd4173817314c22f6a0b9c33b05ce29fa0b5c3fd001105a6182866882cf0484102414f869a27e45ef414d94322f6c61540c394aa0022050c58d001100ae0bd819f0a5214e4015814f1402028445280030626030c414814d02ce118446589ae82cf000c18983530f3a300c4d740c38a72053c05088a5033e01644d740a1829e067c4d7816f0a5205ec03180c306b602842f5802b1242121c060414f82f60316062800882970cfc0a041498a7228040ee8890805705bc0bd85390a52053c50088910302066c0ee85eb0be6030c01582f7114500ae0b7852902f6053c500853911220774061859d033617cc2f885eb030214f40a5814904d6182426c86530ca2095415e848700560aba0a7c52902f608040a7415580160cf20a9c00f0f39053e4708008829714f4294830310be22440ee80630185052644b88a503c221920a1c1bf056505060a082e705c105060968b3882772fa4012813881eb14ec1a38b8901e904d601d853b153900c65c4803081eb00c420e40ed8c4e0bac33240e7847e002206ac02517d20dca068c189049502ee03d8164817312fc22484bc8167118c20e402b920a10f2004c02b0011017e08882dd00bd00ae596847b090629a430e802a813314e40bd852f151e2ffc1af86f1020219cc34d820902ae09dc011810a811b246c2a885ca80131f7c00487d480f7157c26f405f813e03b424780f480b3003c08f404181fe18dc2bb81628063176c2078c4101a500260208bfd00be0024010c0e3048a090a009c289142d002602080090f8a1e945ce846b08de118400a87cb0f0a017c00780e300aa0a5401087e10c1225e400987d700b20adc3ed86db0daa061c348808d0b3a167c0188181040201ec102816f0f9e28840aa813a80e714cc47e405d84a21ada020c78500ba0054020405d8aaa182c2ab805d068602643f08bef00be248c21287d708c201ca04cc05f00121f1426c8651084210945f787c7090e102423080e3179e0d4c17c8a688083017c00780990f4a246c02080b1852201a6071832e808301a43e581b7013200243e280b10c12069436e8165001e1d245f789d708d60a841a7840f008208bc08b82b703fe05f44ae40998e921f2c00487c5016201a409286f302ca06dc04c8059134e028c05c81a0813314e45c480991502093c0e781d480b31f5c29c8b8909e2017c02c846101c602ec600831306620d1202cc05f0fae14e427887cb0e92109402c813f180102c600487c5016601a43e581b700be1f840d287370e9203443e385a912ae02c42d381b90fae14bc03b8a81060a018c06a40d18042017a059c05f0f4a0a44351408d8ca2194c16e849280bb15d43ed85570ab200243e28573011a01743d288fd0062054a02ec05d141902363ed85290a12054c02e85330f4901ce2fd830501ce08e418f82f901a229a2004c08d05160022034c46f15dd0026034808d001201cc04680b30f9e1e1403482ed059204d40aa82b904420cba039c069024e0232034c135011a01cc3f082f10bfa01a209dc53d157901ce039809701661f3c09d87a5132a1e1209dc687026901ce12c8073026a0504142407381661f3c09b860300e61f5a059c13b026a02cc13f814182861c9a059c09702821f5c05981490faa102c2fe8bbb0fc1052609d80690269050609d8141026904ee046829f0252083404640b3811a052414f813b066202cc243808d05e21f8417287c70c2a247a0a4c13502760506301806980d21c9a09dc7d70faa02344658461024e023417682e505920154004c0090f49049e19581270651022e045832881f303e403a4127824e0a2209acb1d0119043e1e083bd06f9039e11c82c906a5029e18b89a0812706540df81210335023602f87d48103024c0518414807b097c5de83ab106900e6007811f115d00b61a983510626110a009c00301c60c44009831306a6121c0038a4f005a102c304800312420d6c32a8651057a05242ce82bb0bc20a24269850f018e048441a806a8027000c0718311084e001c2218351090e293c0098295005b01543c280330af1004e001800701c6109c2218351068a121c18f8a4f06da239c3c24003891a00b452780131242000c3d0402d8026222c3cb80a301ce000e2468bad0006052421383370c1200b416a82cb007200942368465007a10a42f0814f0aba) (ReplayFast.packedGroup 6 0xe44db89a48283081c4ba86fa81e304840784097890e025c109413b809e020209bc07f036d00de3248036803f198c00f41338cca007a095c669003d0466186801e822b0bf400f411385fe007a088c2f5003d0436179801e82170bac00f410385e2007a080c5b3003d018e031801e81f7198400f40f9836a007a07bc625003d03d6311801e81e717ec00f40ef8bfa007a076c257027502765b8809c81d7310c0bc40e9981e040206ec2db16f1036e237814e810f04dc04340b3881a02ca01ec2e50079035e304865281a714cc0a440d186762a2a02cc059000d033e185801e8117185433782d70ca5019e145825900ce022c14140c9860a007a060c3110299004e304831f025e033c00982bd06a6194c230859d145215cc06040bb8806292a02bc16d00ae0a9a036c7f7000622444ae88110302182452180bb00da09e40ef86548177096c0fc82bd17c228f405d81bf0e6902ee2b98181033608cc0c980ba818b179c2f8861501ad030618f82490b9d02a64088891037a1fda024c049014b187c5ee408785020a0c0cb80f880f714ac29987bc80930ddc03986470c5a050200ac7c115ba1ea400a87bd02a601ec3db40158c1e1d143d687b70e5611ac5ef8015084a04cc53b80ff009101ee5a584e70e55007e00f87a280cb1e8444a8c51102901862b98082807315cc1bf402380ee008c14f80dc801306cc004400589aa30140c28b2104a605d40ab840d13560f04002857b034a1cb2004c9ff00ca01cc32080070072187430f88af0bc62cb4619800914be002c1208061153501960398641000e00e430e861f0bde2cb403287ab017e01ec0dc406580122ad4026c291030500be026801f01ce00bc166808705ea0a74179826700c9021e03183010cd2062c0748487021a01f455c8a530f990196031816b036a03b4094812b031a01fc529800b00aa1144060402f81ce0c44000801d010e00bc03240878b3a05ec0cf836b0076045409e8b6703fa047c2e883c700ee0d92017c01d002214cc00080e7005e007a00ec01d151e1dca017c59d02f60c44017899104ee0af40778209065a19a40f6810d090e056a017c17b0bba14640178b67035a07f4054811f06be028c05b402f82f6177428c824f0bbe2ffc0ae802f03462cec05280a3085a12d4079811280cb14cc0bd815d0cde06ac01181a9002e00bc114810b14361b32026c26b033e03145af800100221674026829313162e3a026cb5f0142039c2e785cb01020f24043854b06c9007e032801f023220bc02688a501b61f0c081828b0ffa03140eb8011102d013607b804d1156007c0328111022e03ec29c88510efe075c40b860f111a11ac5c48a7717be03fc020867f02e22dba00fc04d1156007c06d87c301d620bc452853910a21dfc0b687fd111a071c1a380f5007611bc5c489e301a5007e446800f105e03441b5800f105e019408680db02da1f0c08187fd003e0322068c0db0f8605b40e387fc80cb01940e880d1039611b425f83bd077218dc2eb841d1119074644681cb01b61f0c007804d105e22ac235860b01fe18dc452855716be03140008b1d0ff903460e580db0f8621443bf81d1024a1bac446804d11ca22ac23584bf14ee08bc5ad846b0a7203d40ab80d083a3013445580fb802a223204cc539013205ec07d41cb81b61f0c446800f105e05b43fe89a1038f003c41780e3003e21443bf886500ae0d9c44b82ef067e07e45e2401f801e20bc0eb818b003e205a0bfc17f02ea1e9a0e0c7e50fe2003c3c3414d829a221a0a9cb5f0d0e1ef20a6c153105100260a680088373085c00441b7852e0022042c085001106ce5ec8008811f023c00441af84c600220c6c18d001103a60748008834f10ec00441a18ae200220cac6a10011060e45f800882570a6c00440bd945a002205dc9c70011012e02580088173161c00440b583a60022027c04f001102462cc8008810707bc004408183ea002203fc581001101f62c9800880f708ec0044079847a0022038c991096a025c53680bc80c302440044057814604c44fb824f04a20d8437888d5005e19ca024c34f045d00660e880088027121c18780130ca90046299817b02ba0044126899105a609ac3a6827712ba255c038800100ae1e8c03c88ab0c1e01840958019096618dc2ab8049006a020c51b40198146006425f80b90e3a1c6c236846b010202ea030c17b0a66018203cc17b12ba013402bc53302f60044126899105a609ac3a6895700e2000405a807900ae160c126826b0e9a25744ab860f0f2e11ac52184bf0aae01f402440578a6605ec4ab824d04d61d344c882d3016a004415e827712ba00042ce81ad00fe015c34b8797182a01ec024407f8cd2121c5d54079843e01e403f81ac816b14cc0bd8011049a264416982bd04d61d3413b895700e200042ce8669090e04ac030c117016a01845be81ac825705ec16984bd0776056c030812b0d9e1c141f9803b0389057619a83390a31056e01a8bab146d00461268991057a05ec13b895d00e20a54000859d033e057400882bd0f16056c41680a30c3609744124011830619a4182819500221e820cac0e3025a2ada0c1c8ab1286038c55b415d82ba09344c882bd0002060c0ad819181c6062e4738008830709344c882bd00e216744118669061a05a614482ba82bb09344c880710002183c15e824d0012))) (q (ReplayFast.packedGroup 6 0x39c235800104d600643438291145215cc00f81610e450066073846b0002004c2a880191452036c2b98575066629dc5f7834f09ee1a1c0c78083154e27d44eb816f038608bc2ef81b08033154413580e70d0e063c00c80010c1203640308a42805700b42358001002601643d589a50d0e000402c891b02fa1d5440c881d00ae1f9404780cb005601bc2b9808d010615b401b405788d600040098a2900ae036c2b98575022e01d40b2808d039e167406b405788d6000451484bf0ae60fac042402d8002016401680090f8100b6016800900d500b648d882d00e61a1c040802d1662037c3224039825a308a019c52b09aa310c0bd815d013100be0ee801480331e0c0b0878e802b0b540668935018a025a008c2d512ae136460f86fa800300fc036801100020054031802f007d0056000803f00c618b403480148023004c019800100c600fc00c806d0f12004401c87911042001a019c03f062200cc073805680c700fc0008013013e018c03d807f00ce1fea03fc26b003220543fd8007049a14e4426877b00fa218c0988099007101f65c48957068e2a3401d815713c62ec4072811a80f7027c3d04063813e1f04035803e8073018c073803880f31f04035c29117a1015e1948057065d01a6148824504860ca402bc12900d5012e26a8c4280572ff4003401f8102020c02580d907c9003e0488056801b0a4c061873e800300ac000800d024e00fa000c03f05220002006c001007e044416780b0800300fc033801f001a1f04009803f0ff6003c0348001025501a629c884d057a042c035881500ee09340ea815917e2222a007c7fb090e04640648289112a028c45682bd0575003600f803f001e039c03482bb007e0af4085810300d61ea43d3812f063e09341a9800d00e2011403185d3027a273419887b880d300fc07382bb019e046403580fb063e05ac09b8ab4801f00fc033803f001e01a409581010592062a034c11902d1003e01f810b022201ac01f831100960984000831f036e003c056401f803e00fc0338786803f011c01f831101c601e4019801f00d101e6071818b01c60444035828900020c7c0b5813700e2033c53f406d80ce0a9a00cc10b0031015e05c8ab4808f05cc3d0403f804e001a01cc12101e20f1c01c401f803e0caa016c091027500ae457812d0c85004e00980091145007e088828880271e740608829008e0a2c14887f70f7a007c01780c11052011c14587f7003e0a44009807b0f7a00ac50085290006034c0368886803f030441480470522004c03d87bd0a7a28044228773027e224402b8886802703044148047051601fc304807d057a195424380d70b3a00fc1928323002602a4016827d003e0a62009c07f018220a4023828b0fee01f415e80d70b3a00fc192832305221ef4009827d102201545fc895d003e0cfc1778079030205bc2e78a3d10be0fac0e4820e80ff00fc02380c1105201f41928323057a0a443de828b0fee042c0358811049a273444880c900020c7c038c353003e173a01fc0c11052011c14587f705221ef401780c11052011c14587f70c1201f415e8655090e035c2ce800311220c8c14887bd110e11ac52185730aae173c2e583eb007e0e1c0388120807f1ef4422885f027a00ec087803e80fb0304414804705221ef414587f700fa00bc03f87730182011c414828b0fee01f414887bd005e017c05f808915da2fbc44340bf818220a4023807d05222a043de40a783e602240d6407f908a13fc540807e8113037408f407f820e204203ec0c1032220a203cc0c110520a443de828b0fee0c4c1988079003e01fc03e8349068228f203ac60908ca122c05740018b3a0004031401984b6006405f828900ea04a4196407986260cc409f808900020a244e54047818220a402380a700d601e4094832e814f030441483290656048c1444047818220a405387f705c6048c0948289008d029e05380d509fe204206ac84505aa136460f888717fa2fbc1e08234814f030441480a70182038c41440ad81c602b41a940bf83ca044c05f401983ca045400c40bf818e0aba057c25701a900fe0a384b906c6122c01f403981f2018c0358039015d02ee2f78642815f018c099406781de040c033401980320ab2052c04b04fa06543d740958b96011600f833f034d007e0af800f801e0f4404a801f0bda03dc07a8044812b0cfc1e8809500fe281a04ac4611196001a022c155019203cc21e812b020a02fc08180ae803f0324079801e80871fec5fc8814801f0114007804305220a2c2b3859d07a20cfc54d8ab5000215cc23080ba808b159c1e88049067e2ce2007c00f02da010e2b383d10085003e2df85670b7a0f4400780a504360114021400f814216742b984610092025402280070382053400787ab105a000405dca2900c5003e2ce800f00b21e0c2978062812b167402481d9020228a404a40a58d0e06ea04ac7c100021fea035c111021a01d2022c2c9014d010e19f80be807303e42f580f701ea0554035400b814a00e41bb8909001500e601c812105520ac40a1833d05820a8c04a818102ce066c0ec80450332010c122807505d210f408480fd065901160ec8121048e01cc05d829f008a01d41c881230b8a0cb204ac0390242012450380031536091c1b4838d0726100c0224039814a0ddc04a8007121228f44da83470a6e) (q (ReplayFast.packedGroup 5 0x14e45c4826b0032218c5468995177e055c56340198516009c3d740178022039c009802d0a72067c1728019007a0c9c094808709aa08640d0400380020044016805904c2000c3bd801d0015000e004800f002200b4000805904c2000c0098539112a005c00d8815008601f40178862803700440008059001e00b4009805f0a722e240738003112a006410189f51502007c01988630242006c5ff82230069006e0b7817703e6066c11384d300b9005e00887a0802b167c0754011802a067c316800100b2003c0a8800f08d6004c0008015066614e451485770aea01640088021002e006c029805b0356071427b86cd01660592010c015001e11ac0098001066614e451485770aea182431d80591042008403a80af0312010454186df01160ada008c001001e11ac009801506661d043048539145215dc2ba8821015e12343cc80110c062fbc27b8257004a18ec02c82b70116008c1b9401180220052013c0930449005600a800e8023003c00080130c1211ac12b83330c7628a42bb857500b2098401282b717f20042012c00f08d6000402c86db0dba061c355848b0456009408e400f801e001a010c53909ee00c4210400f804e003c010800101c6039c1968029057a0c7c06b89e50b3a121c038400f804200043048013001e2f7c071819f00b2015423080450c6e03fc07382bb057a035c2ce80950b9e0fac189831f027a0a7c19982610056255c37d840d084613cc0a2402b8f1204d4402402181c6004c0078539000201640238b890092213401580e70042006415d802904c20af403b81d50bba00d60d080b50f5d00ae009800f0a72011c0008b8901c60164426881501ce0aec16382bd04c2010c03280e9020e314409f86f1006a0d8c523802a8043038c17280bd02960a2c01c832700320a2406380e08033013c00c400f804e0004009805901c6003c073816d00420cb413087ad057a036c06b89e50b3a121c03883eb06260c7c3d880290a6e0d1c3d4842306ea25742898140801f01e4096800e8057218c01580d105ce0ddc4da402b90c603445ea8646801f034432380bb009a003a014c27d0315007e0098539000202245a3803b132a026c05340199692029200ac02d0056006400a87a700522c7200ac013000220843d887450f5a000c00f87b903ba0054055401f84d611ac0008609002613542958a4317de15d42bb80af069e1a4c03a805d0a3205fc1174019805a11ac00989a500020164016802b0032007c11887ea803f039c2a8801f006e0144130403788d60004304801309aa14ac52185730aea15dc6218333015e1a4c4a8859d0b46173454183eb0399007e11887868033) (ReplayFast.packedGroup 4 0xfc0028001000e000c073800f0011001600282b2800f0004001800b001a0b04003400f86aa0202000cb5f0001003638580008017152c00040098a0e0002003c50900010016273800080070284000c0070006004400080590eaa2064009800f005a14e4004826b00162e2400687ff0c2a2aec00a84d5000a1af4339801704ca02dc09c82d7172d005e000805900062064009800f002200b400687ff0c2a14e43aa8015000a2e2426a86bd0ce619fc246862f003603b200ac0010026003c008802d0006016440c800b001a1ffc55d86150a72005400b881d068e00ec0598a4717620df41b18a5707da1bcc16b812512ea194a00bc00100b2000c00a88250012024c39f40158002000c02c80111032003c016800b002600343ff86150a722e24205848d05a206145f4809d03c60d1c01d8bb0801b06bc39f400b8002000c0be40098022000402c8003005a067c00640038022000c426833308c22cb2001c00100260044016853900061dec025800a80070024001826b0002004c0078011005a14e407387a1171209641458017102a185455d801909aa001435e867f003a099410189f51502265400a8162803b0004007862f033a006e2cf821c80330004009800f002200b400187a104b20a2c00b88151576))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449254 : (runProg 6 (evenMask 217) (s2449254,get4 s2449254 0) p2449254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h59 h60 h64 h74 h78 h90 h94 h120 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u78 (R u74 Z472 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z478 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z483 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z485 74) 78) 90)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449254 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4051,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1143 7),Z2055,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z343 7),Z4131,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1389,(R u78 Z2371 78),Z3328⟩,⟨(R u71 Z745 71),Z1597,(R Z2588 u122 122),Z3668⟩,⟨Z935,Z1850,(R u120 Z2783 120),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1182,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,(R Z1471 u157 157),Z2415,Z3445⟩,⟨(R Z782 u14 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2643,Z3755⟩,⟨Z976,(R u37 (R Z1888 u5 5) 37),Z2821,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z164,Z4089,Z164,Z164⟩,(R u120 Z1224 120),(R (R (R Z2272 u76 76) u106 106) u124 124),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨Z599,Z1555,Z2463,Z3517⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1704 65) 101),Z2676,(R Z3895 u76 76)⟩,⟨Z1022,(R u37 Z1911 37),(R u120 Z2891 120),Z3997⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4109,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u121 Z1276 121),Z2329,Z3257⟩,⟨(R (R u78 Z702 78) u94 94),Z1578,Z2511,Z3606⟩,⟨(R u90 Z892 90),Z1788,(R u37 Z2716 37),Z3918⟩,⟨(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1149 7),Z2064,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z365 71),(R Z4135 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1393,Z2383,Z3382⟩,⟨(R u71 Z751 71),Z1602,(R Z2593 u122 122),Z3691⟩,⟨Z945,Z1862,(R u120 Z2790 120),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z152,Z4073,Z152,Z152⟩,(R (R Z1206 u22 22) u56 56),Z2185,(R u121 Z3149 121)⟩,⟨⟨Z515,Z4161,Z515,Z515⟩,Z1488,Z2424,Z3470⟩,⟨(R u78 Z798 78),(R (R Z1654 u94 94) u128 128),Z2647,Z3810⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z1892 101),(R Z2831 u56 56),Z3983⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4093,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u120 Z1228 120),(R u37 Z2278 37),Z3211⟩,⟨(R u78 Z629 78),Z1559,Z2483,Z3525⟩,⟨(R u65 Z847 65),Z1727,Z2683,(R Z3901 u22 22)⟩,⟨(R (R Z1044 u5 5) u22 22),(R u101 Z1935 101),(R (R u120 Z2906 120) u128 128),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4115 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2340,(R Z3261 u128 128)⟩,⟨(R u7 Z714 7),Z1582,(R u121 Z2525 121),Z3633⟩,⟨(R u90 Z901 90),Z1814,(R u101 Z2732 101),(R Z3922 u106 106)⟩,⟨Z1114,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R u57 Z2076 57),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z401 1),Z4141,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u90 Z1431 90),Z2401,Z3388⟩,⟨Z765,Z1606,Z2607,Z3743⟩,⟨Z952,Z1867,(R u120 Z2794 120),(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z156,Z4080,Z156,Z156⟩,Z1213,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3167⟩,⟨(R (R Z541 u73 73) u76 76),(R Z1497 u94 94),Z2435,Z3489⟩,⟨(R Z809 u76 76),Z1659,(R u60 Z2655 60),Z3821⟩,⟨Z1000,(R u101 Z1899 101),(R u120 Z2839 120),Z3987⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4101,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z680 78),Z1564,(R Z2487 u128 128),Z3555⟩,⟨(R u65 Z856 65),Z1735,(R u120 Z2692 120),Z3907⟩,⟨Z1051,(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128),(R Z4006 u22 22)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1358,(R Z2351 u14 14),Z3318⟩,⟨(R u7 Z723 7),Z1586,Z2541,Z3644⟩,⟨Z918,Z1825,Z2748,Z3926⟩,⟨(R Z1126 u94 94),Z2029,(R u121 Z2942 121),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1172 71),(R (R Z2112 u73 73) u106 106),(R u57 Z3124 57)⟩,⟨⟨Z494,Z4147,Z494,Z494⟩,Z1451,Z2409,Z3427⟩,⟨Z777,Z1620,(R (R Z2618 u59 59) u179 179),Z3750⟩,⟨Z964,(R u37 Z1879 37),Z2799,(R Z3952 u76 76)⟩⟩,⟨⟨⟨Z160,(R Z4085 u106 106),Z160,Z160⟩,Z1220,Z2220,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u1 Z819 1),(R u37 (R u1 Z1678 1) 37),(R u60 Z2662 60),Z3825⟩,⟨Z1017,(R u37 Z1906 37),Z2850,Z3991⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4105 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2313 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u78 Z687 78),Z1569,(R u57 Z2497 57),Z3601⟩,⟨Z880,(R (R Z1763 u66 66) u106 106),(R u37 Z2706 37),Z3912⟩,⟨Z1060,Z1958,(R u57 Z2925 57),(R Z4010 u22 22)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4123,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3322⟩,⟨(R u71 Z736 71),Z1591,(R (R Z2562 u58 58) u178 178),Z3661⟩,⟨Z924,(R (R Z1842 u44 44) u164 164),(R (R Z2776 u22 22) u56 56),Z3930⟩,⟨(R u7 Z1135 7),(R u120 Z2049 120),(R u121 Z3036 121),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4052,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1145 7),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z344 7),(R Z4132 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1390,(R u78 Z2375 78),Z3351⟩,⟨(R u71 Z746 71),Z1598,(R Z2589 u122 122),Z3670⟩,⟨Z940,Z1852,Z2784,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4070 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1187,(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨⟨Z503,Z4156,Z503,Z503⟩,(R Z1472 u157 157),Z2418,Z3446⟩,⟨(R u78 Z787 78),Z1637,Z2644,Z3756⟩,⟨Z982,(R u101 Z1889 101),Z2824,(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,Z1225,(R (R (R Z2273 u76 76) u106 106) u124 124),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨(R (R Z621 u5 5) u14 14),Z1556,Z2465,Z3519⟩,⟨(R u65 Z840 65),Z1712,Z2677,(R Z3896 u76 76)⟩,⟨Z1023,(R u37 Z1913 37),(R u120 Z2892 120),Z3998⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4112,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1279 121),Z2330,(R Z3258 u128 128)⟩,⟨(R u7 Z707 7),Z1579,(R u121 Z2516 121),Z3610⟩,⟨(R u90 Z895 90),Z1791,(R u37 Z2719 37),Z3919⟩,⟨Z1103,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4056 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1158 71),(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z368 71),(R Z4138 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u90 Z1421 90),Z2385,Z3384⟩,⟨Z754,Z1603,Z2594,Z3696⟩,⟨Z947,Z1864,(R u120 Z2791 120),(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z153,Z4074,Z153,Z153⟩,Z1209,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨⟨Z519,Z4167,Z519,Z519⟩,(R Z1494 u94 94),Z2427,Z3473⟩,⟨(R u78 Z799 78),(R (R Z1655 u94 94) u128 128),(R u60 Z2649 60),Z3814⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z1895 101),(R u120 Z2833 120),Z3984⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4094,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1229,(R u37 Z2281 37),Z3225⟩,⟨(R u78 Z635 78),Z1560,(R Z2484 u128 128),Z3545⟩,⟨(R u65 Z849 65),Z1728,(R u120 Z2685 120),(R Z3902 u22 22)⟩,⟨(R (R Z1046 u5 5) u22 22),(R u101 Z1936 101),(R (R u120 Z2907 120) u128 128),(R Z4003 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1341,Z2341,(R Z3262 u128 128)⟩,⟨(R u7 Z716 7),Z1583,(R u121 Z2529 121),Z3635⟩,⟨(R u90 Z905 90),Z1818,(R u101 Z2736 101),Z3923⟩,⟨Z1121,Z2011,(R u121 Z2939 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1167 71),(R u57 Z2080 57),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z402 1),Z4142,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1445 u76 76) u124 124),Z2404,Z3390⟩,⟨Z768,Z1608,Z2613,Z3745⟩,⟨Z954,Z1868,(R u120 Z2795 120),(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z157,Z4082,Z157,Z157⟩,(R u120 Z1215 120),Z2217,Z3168⟩,⟨(R (R Z543 u73 73) u76 76),(R Z1498 u94 94),Z2437,Z3495⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),(R u60 Z2656 60),Z3822⟩,⟨Z1001,(R u101 Z1901 101),(R u120 Z2841 120),Z3988⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4102,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u57 Z1253 57),(R u101 Z2307 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z682 78),Z1565,Z2488,Z3560⟩,⟨Z859,Z1750,(R Z2697 u124 124),Z3908⟩,⟨Z1054,(R u101 Z1940 101),(R (R u120 Z2911 120) u128 128),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4120,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3319⟩,⟨(R u7 Z725 7),Z1588,Z2547,Z3645⟩,⟨Z919,Z1831,Z2753,Z3927⟩,⟨(R Z1127 u94 94),(R Z2034 u56 56),(R u121 Z2943 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1174 71),Z2122,(R u121 Z3132 121)⟩,⟨⟨Z496,Z4148,Z496,Z496⟩,Z1452,Z2411,Z3430⟩,⟨Z778,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3752⟩,⟨Z966,(R u37 Z1880 37),Z2804,(R Z3953 u76 76)⟩⟩,⟨⟨⟨Z161,(R Z4086 u106 106),Z161,Z161⟩,(R u120 Z1221 120),Z2221,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u1 Z821 1),(R u101 (R u65 Z1692 65) 101),Z2663,Z3854⟩,⟨Z1018,(R u37 Z1907 37),Z2858,Z3992⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4106,(R u7 Z312 7),(R u7 Z312 7)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2317 101),Z3251⟩,⟨(R u78 (R u74 Z689 74) 78),Z1571,(R u57 Z2499 57),Z3602⟩,⟨(R (R Z885 u22 22) u26 26),Z1765,(R u37 Z2710 37),Z3913⟩,⟨Z1067,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1372,(R u78 Z2365 78),Z3324⟩,⟨(R u71 Z739 71),Z1592,(R (R Z2563 u58 58) u178 178),Z3663⟩,⟨Z926,(R (R Z1843 u44 44) u164 164),(R (R Z2777 u22 22) u56 56),Z3935⟩,⟨(R u7 Z1137 7),(R u120 Z2051 120),(R u121 Z3037 121),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4053,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1146 7),(R u120 Z2057 120),(R Z3050 u124 124)⟩,⟨⟨(R u71 Z362 71),(R Z4133 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1391,(R Z2376 u106 106),Z3353⟩,⟨(R u71 Z748 71),Z1600,(R Z2591 u122 122),Z3689⟩,⟨Z943,Z1858,Z2786,(R (R Z3941 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4071,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1199,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨⟨Z509,Z4157,Z509,Z509⟩,(R Z1473 u157 157),Z2420,Z3449⟩,⟨(R u78 Z788 78),Z1638,Z2645,Z3757⟩,⟨Z989,(R u101 Z1890 101),(R Z2829 u56 56),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4091,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u120 Z1226 120),(R (R (R Z2275 u76 76) u106 106) u124 124),(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R Z623 u5 5) u14 14),Z1557,Z2470,Z3522⟩,⟨(R u65 Z843 65),Z1723,(R u120 Z2679 120),Z3899⟩,⟨Z1034,(R u101 Z1933 101),(R u120 Z2895 120),(R Z4000 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4113,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u90 (R u74 Z1317 74) 90),Z2332,(R Z3259 u128 128)⟩,⟨(R u7 Z710 7),Z1580,(R u121 Z2519 121),Z3613⟩,⟨Z897,Z1799,(R Z2722 u181 181),Z3920⟩,⟨Z1108,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z4057,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u71 Z1161 71),(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z386,(R Z4139 u106 106),Z386,Z386⟩,(R u90 Z1422 90),Z2388,Z3385⟩,⟨Z758,Z1604,Z2600,Z3701⟩,⟨Z948,Z1865,(R u120 Z2792 120),(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z154,Z4077,Z154,Z154⟩,Z1210,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3158⟩,⟨Z538,(R Z1495 u94 94),Z2430,Z3475⟩,⟨(R u78 Z800 78),(R (R Z1656 u94 94) u128 128),Z2650,Z3816⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z1896 101),(R u120 Z2834 120),Z3985⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4099,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1248 57),(R u37 Z2285 37),Z3226⟩,⟨(R (R Z651 u69 69) u73 73),Z1562,(R Z2485 u128 128),Z3546⟩,⟨(R u65 Z853 65),Z1729,(R u120 Z2686 120),Z3905⟩,⟨(R (R Z1047 u5 5) u22 22),(R u101 Z1937 101),(R u120 Z2908 120),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1353,Z2343,Z3263⟩,⟨(R u7 Z720 7),Z1584,(R u121 Z2532 121),Z3639⟩,⟨(R u90 Z908 90),Z1819,(R u101 Z2742 101),Z3924⟩,⟨(R Z1123 u94 94),Z2022,(R u121 Z2940 121),Z4039⟩⟩⟩,⟨⟨⟨⟨Z88,Z4063,Z88,Z88⟩,(R u71 Z1169 71),Z2086,(R u57 Z3118 57)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4145,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1447,Z2406,Z3424⟩,⟨Z775,Z1609,(R (R Z2615 u59 59) u179 179),Z3746⟩,⟨Z958,(R u37 Z1873 37),Z2796,(R Z3950 u76 76)⟩⟩,⟨⟨⟨Z158,Z4083,Z158,Z158⟩,(R u120 Z1217 120),Z2218,Z3178⟩,⟨Z551,Z1504,Z2439,Z3496⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2657,Z3823⟩,⟨Z1005,(R u101 (R Z1904 u69 69) 101),Z2843,Z3989⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4103,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1254 57),(R u101 Z2310 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u74 Z683 74) 78),Z1566,(R u57 Z2490 57),Z3598⟩,⟨Z864,(R (R Z1760 u66 66) u106 106),Z2700,Z3909⟩,⟨Z1056,(R u101 Z1941 101),(R u57 Z2923 57),(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4121,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2354 u14 14),Z3320⟩,⟨(R Z728 u143 143),Z1589,Z2551,Z3647⟩,⟨Z921,(R (R Z1839 u44 44) u164 164),Z2758,Z3928⟩,⟨(R Z1128 u94 94),(R Z2035 u56 56),(R u121 Z2944 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1175 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3136 121)⟩,⟨⟨Z497,Z4151,Z497,Z497⟩,(R Z1469 u157 157),Z2412,Z3441⟩,⟨(R Z779 u14 14),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2641,Z3753⟩,⟨Z969,(R u37 Z1883 37),Z2806,(R Z3954 u76 76)⟩⟩,⟨⟨⟨Z162,Z4087,Z162,Z162⟩,Z1222,Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1698 65) 101),(R u60 Z2667 60),Z3866⟩,⟨Z1019,(R u37 Z1908 37),(R u120 Z2886 120),Z3993⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2320 101),Z3252⟩,⟨(R u78 (R u74 Z691 74) 78),Z1572,(R u57 Z2503 57),Z3603⟩,⟨(R (R Z889 u22 22) u26 26),Z1773,(R u37 Z2712 37),Z3914⟩,⟨(R Z1072 u69 69),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4129,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1375,Z2369,Z3325⟩,⟨(R u71 Z740 71),Z1594,(R (R Z2565 u58 58) u178 178),Z3665⟩,⟨Z928,(R (R Z1844 u44 44) u164 164),(R u120 Z2780 120),Z3936⟩,⟨(R u7 Z1139 7),(R u120 Z2053 120),(R u121 Z3038 121),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4054,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1148 7),Z2059,Z3105⟩,⟨⟨(R u71 Z364 71),(R Z4134 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1392,Z2382,Z3359⟩,⟨(R u71 Z749 71),Z1601,(R Z2592 u122 122),Z3690⟩,⟨Z944,Z1861,Z2788,(R Z3943 u76 76)⟩⟩,⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R (R Z1205 u22 22) u56 56),Z2170,(R u121 Z3144 121)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1487,Z2421,Z3469⟩,⟨Z794,(R Z1653 u94 94),Z2646,Z3767⟩,⟨(R (R Z991 u28 28) u148 148),(R u101 Z1891 101),(R Z2830 u56 56),Z3982⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4092,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u120 Z1227 120),Z2276,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨(R u78 Z628 78),Z1558,(R Z2482 u128 128),Z3524⟩,⟨(R u65 Z845 65),Z1726,(R u120 Z2680 120),Z3900⟩,⟨Z1041,(R u101 Z1934 101),(R u120 Z2904 120),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4114 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 (R u74 Z1328 74) 90),Z2335,(R Z3260 u128 128)⟩,⟨(R u7 Z713 7),Z1581,(R u121 Z2523 121),Z3632⟩,⟨(R u90 Z899 90),Z1813,(R u101 Z2729 101),(R Z3921 u106 106)⟩,⟨Z1112,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨(R u1 Z398 1),Z4140,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1425,Z2392,Z3386⟩,⟨Z764,Z1605,Z2606,Z3742⟩,⟨Z950,Z1866,(R u120 Z2793 120),(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z155,Z4078,Z155,Z155⟩,(R u120 Z1212 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3166⟩,⟨(R (R Z540 u73 73) u76 76),(R Z1496 u94 94),Z2432,Z3488⟩,⟨Z804,(R (R Z1658 u94 94) u128 128),Z2651,Z3820⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z1898 101),(R u120 Z2837 120),Z3986⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4100,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3231⟩,⟨(R u78 (R u74 Z679 74) 78),Z1563,(R Z2486 u128 128),Z3550⟩,⟨(R u65 Z854 65),Z1732,Z2689,Z3906⟩,⟨Z1050,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1355,Z2346,Z3317⟩,⟨(R u7 Z722 7),Z1585,Z2537,Z3641⟩,⟨Z917,Z1822,(R u101 Z2745 101),Z3925⟩,⟨(R Z1124 u94 94),Z2026,(R u121 Z2941 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1171 71),(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨⟨Z493,Z4146,Z493,Z493⟩,Z1448,Z2408,Z3425⟩,⟨Z776,Z1614,(R (R Z2616 u59 59) u179 179),Z3749⟩,⟨Z961,(R u37 Z1876 37),Z2798,(R (R Z3951 u76 76) u106 106)⟩⟩,⟨⟨⟨Z159,Z4084,Z159,Z159⟩,Z1219,Z2219,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z1521 u14 14) u22 22) u26 26),Z2444,Z3498⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),(R u60 Z2661 60),Z3824⟩,⟨Z1014,Z1905,Z2847,(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4104,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1256 u26 26),(R u101 Z2311 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u74 Z685 74) 78),Z1568,(R u57 Z2493 57),Z3599⟩,⟨Z868,(R (R Z1762 u66 66) u106 106),(R u37 Z2703 37),Z3910⟩,⟨Z1058,Z1957,(R u57 Z2924 57),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z334,Z4122,Z334,Z334⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2358,Z3321⟩,⟨(R u71 Z733 71),Z1590,Z2560,Z3651⟩,⟨Z922,(R (R Z1840 u44 44) u164 164),Z2770,Z3929⟩,⟨Z1129,Z2048,(R (R u121 Z2945 121) u122 122),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4068,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1177,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,(R Z1470 u157 157),Z2414,Z3443⟩,⟨(R Z780 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2642,Z3754⟩,⟨Z970,(R u37 Z1885 37),Z2817,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z163,Z4088,Z163,Z163⟩,(R u120 Z1223 120),Z2254,(R (R Z3205 u122 122) u128 128)⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1554,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨(R u1 Z825 1),(R u101 (R u65 Z1703 65) 101),(R u120 Z2674 120),Z3868⟩,⟨Z1021,(R u37 Z1910 37),(R u120 Z2889 120),Z3994⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4108,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1274 121),Z2325,Z3253⟩,⟨(R u78 (R u74 Z696 74) 78),Z1577,(R u57 Z2506 57),Z3604⟩,⟨Z891,Z1787,(R u37 Z2714 37),Z3916⟩,⟨(R Z1073 u69 69),(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57),(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4130,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1388,(R u78 Z2370 78),Z3327⟩,⟨(R u71 Z742 71),Z1595,(R (R Z2566 u58 58) u178 178),Z3666⟩,⟨Z932,Z1845,(R u120 Z2781 120),Z3937⟩,⟨(R u7 Z1141 7),(R u120 Z2054 120),(R u121 Z3039 121),Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449254 ok2449254)
