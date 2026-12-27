import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2287683 : Store4 := (node (node (node (node (node (lf 141841429446662) (lf 1135012671898730652) (lf 1135039063399416012) (lf 1695751)) (node (lf 102815008792731) (lf 6241755205) (lf 8523833403) (lf 105565599039546)) (node (lf 56627600613411) (lf 1008925627905638600) (lf 3457321) (lf 16107864176)) (node (lf 35737416622125) (lf 123710025179345) (lf 3539297) (lf 35737416622125))) (node (node (lf 4899282953) (lf 175926222913568) (lf 132507192090855) (lf 16912539772)) (node (lf 10551960966121102983190) (lf 1695943) (lf 69827243663455) (lf 13893107776)) (node (lf 1333091880732491784) (lf 1567305453124927564) (lf 3506487) (lf 136354877866086)) (node (lf 91882494582086001678942224) (lf 1892455) (lf 3342703) (lf 91882494582086001678942224))) (node (node (lf 1433745) (lf 117111747322053) (lf 1657386792661942320) (lf 16644276344)) (node (lf 6510092321) (lf 132506252353681) (lf 3285391) (lf 16643981379)) (node (lf 96218878664867) (lf 139103053717661) (lf 3227973) (lf 96218878664867)) (node (lf 8855301943827497287824) (lf 136904835670185) (lf 3449251) (lf 8855301943827497287824))) (node (node (lf 14026940553) (lf 128106595147973) (lf 3080313) (lf 138549740404776)) (node (lf 1351843) (lf 1540282755446259734) (lf 3375385) (lf 14362992726)) (node (lf 8707709976289488437388) (lf 140202833862815) (lf 3408215) (lf 8707709976289488437388)) (node (lf 104466222637226) (lf 8389533805) (lf 3441023) (lf 104466222637226)))) (node (node (node (lf 73735) (lf 140200686117051) (lf 1135039063399170220) (lf 1736839)) (node (lf 119859250970779) (lf 14832771277) (lf 1711436586065690716) (lf 13893058618)) (node (lf 6912532515) (lf 6376104027) (lf 3309867) (lf 123159664394326)) (node (lf 62126769446959) (lf 1013431976714698912) (lf 3457381) (lf 62126769446959))) (node (node (lf 109960827576454) (lf 106115691389089) (lf 140203907735727) (lf 11544002604)) (node (lf 10671579287) (lf 53331750395977) (lf 210015244632158) (lf 126456722931776)) (node (lf 128105521160357) (lf 123709890977949) (lf 3440955) (lf 138554572243056)) (node (lf 106114751783081) (lf 1612349146650951718) (lf 3457393) (lf 106114751783081))) (node (node (lf 1695903) (lf 56630687899719) (lf 132506789224625) (lf 102265856147496)) (node (lf 123708011454623) (lf 6107619411) (lf 3416479) (lf 13893173320)) (node (lf 129205167038635) (lf 53332690034775) (lf 3408201) (lf 129205167038635)) (node (lf 20804059158) (lf 8255299691) (lf 3187075) (lf 20804059158))) (node (node (lf 7674638256168252833928) (lf 8560262138234951729288) (lf 16712007896) (lf 11543273516)) (node (lf 2751766563) (lf 118761685827734) (lf 3490073) (lf 15436734566)) (node (lf 7449485359) (lf 9371954918371161129118) (lf 3277149) (lf 7449485359)) (node (lf 106115557187757) (lf 68727060930605) (lf 1277959) (lf 106115557187757)))) (node (node (node (lf 1122439) (lf 140200551866527) (lf 69826572574823) (lf 15033491552)) (node (lf 990895282853224602) (lf 13758931085) (lf 208915598770268) (lf 126456320278586)) (node (lf 127005338443943) (lf 6107586587) (lf 3424565) (lf 138552827412566)) (node (lf 35737416605713) (lf 1892515) (lf 3408231) (lf 35737416605713))) (node (node (lf 112711552966797) (lf 869299194036617376) (lf 140203773452463) (lf 13423050824)) (node (lf 14966579351) (lf 62128917192721) (lf 17114710206) (lf 139650862661696)) (node (lf 8560081976655523119240) (lf 123709890928845) (lf 3408193) (lf 139654889193596)) (node (lf 132503030833321) (lf 132506789404873) (lf 3391859) (lf 132503030833321))) (node (node (lf 3288473609) (lf 963883583378350214) (lf 1085498367919390896) (lf 11274936360)) (node (lf 123708011454609) (lf 14765719765) (lf 3211529) (lf 126457259802696)) (node (lf 1053944579064422562) (lf 69825498701855) (lf 3539273) (lf 1053944579064422562)) (node (lf 16644571321) (lf 15906726059) (lf 3416479) (lf 16644571321))) (node (node (lf 712727) (lf 1794253) (lf 136904768684216) (lf 14228488236)) (node (lf 3020234789) (lf 136903762043093) (lf 3326235) (lf 16644694136)) (node (lf 16040468655) (lf 53332690051105) (lf 3277151) (lf 16040468655)) (node (lf 139100906021037) (lf 68726792233005) (lf 11543085063) (lf 139100906021037)))) (node (node (node (lf 1122313) (lf 1581121) (lf 69826438324271) (lf 16107233392)) (node (lf 2214846487) (lf 647239) (lf 139104060407996) (lf 139650460008506)) (node (lf 26940786663461) (lf 122060556427418) (lf 3359031) (lf 136354475212896)) (node (lf 62126769446953) (lf 23891640356) (lf 3539303) (lf 62126769446953))) (node (node (lf 385031) (lf 680003) (lf 1974385) (lf 14362574934)) (node (lf 6509830175) (lf 132505178579089) (lf 3187075) (lf 14362001475)) (node (lf 1400875) (lf 123709890863261) (lf 3522881) (lf 1400875)) (node (lf 106114751733905) (lf 128108608430249) (lf 3252619) (lf 106114751733905))) (node (node (lf 82209907429036952849055752) (lf 40136939708425) (lf 24831279186) (lf 123156577386536)) (node (lf 2885984291) (lf 47834326425623) (lf 3260687) (lf 139651399532616)) (node (lf 8707709976289488486564) (lf 105785658223678075989245982) (lf 3260747) (lf 8707709976289488486564)) (node (lf 172631513325610) (lf 68727060930667) (lf 3539325) (lf 172631513325610))) (node (node (lf 188425) (lf 1925339) (lf 8389615707) (lf 131952938975276)) (node (lf 95119098552483) (lf 123709622493385) (lf 3326247) (lf 17047347326)) (node (lf 16040452263) (lf 1585320401457250336) (lf 3440993) (lf 16040452263)) (node (lf 139101174472861) (lf 139104396091597) (lf 12886007872) (lf 139101174472861))))) (node (node (node (node (lf 1335431) (lf 1135011022429847708) (lf 1135039063399415980) (lf 1105999)) (node (lf 120407194837147) (lf 7315497029) (lf 8255135803) (lf 12482797626)) (node (lf 3154452519) (lf 1117012018962530504) (lf 3506473) (lf 16644735096)) (node (lf 62125695688749) (lf 123710025179297) (lf 3375461) (lf 62125695688749))) (node (node (lf 9740205152083120300038) (lf 175926222913568) (lf 140203907735787) (lf 17046683655)) (node (lf 10805829787) (lf 1827023) (lf 1720444884832075870) (lf 14228652096)) (node (lf 101716168335525) (lf 1567320846287716428) (lf 3522871) (lf 138553901154406)) (node (lf 97318524526761) (lf 196819964190790) (lf 3375473) (lf 97318524526761))) (node (node (lf 1302663) (lf 13691846853) (lf 1657386792527724592) (lf 16912711804)) (node (lf 53330676293649) (lf 8265082710607389065360) (lf 3293443) (lf 16912449603)) (node (lf 102816082665643) (lf 139103053652125) (lf 3227975) (lf 102816082665643)) (node (lf 2523172) (lf 1117020816129196200) (lf 3473785) (lf 2523172))) (node (node (lf 11879587985) (lf 8560262142083443769540) (lf 3080313) (lf 139649252048936)) (node (lf 1400995) (lf 122610110881991) (lf 3408153) (lf 15033172047)) (node (lf 1433647) (lf 140202699612375) (lf 3424599) (lf 1433647)) (node (lf 104466222637210) (lf 7584194637) (lf 3473791) (lf 104466222637210)))) (node (node (node (lf 188423) (lf 140200686117039) (lf 1957999) (lf 14362001415)) (node (lf 88521223397517) (lf 15906513101) (lf 208915598884972) (lf 14228602938)) (node (lf 6912598055) (lf 6241869907) (lf 3178801) (lf 126458199326806)) (node (lf 35737416605737) (lf 1013431976446263456) (lf 3506533) (lf 35737416605737))) (node (node (lf 109962438189190) (lf 869299194305118384) (lf 140203773485287) (lf 12483526714)) (node (lf 12819095707) (lf 62128917192781) (lf 1720444884832075870) (lf 131954281152576)) (node (lf 128105521225897) (lf 139103053766869) (lf 3522875) (lf 139654083887216)) (node (lf 132503030849705) (lf 16040911047) (lf 3482023) (lf 132503030849705))) (node (node (lf 1695919) (lf 98530627489893313900199942) (lf 1085498367919587536) (lf 105564391079976)) (node (lf 106113677893777) (lf 1522266157846519874) (lf 3449251) (lf 14228717640)) (node (lf 102816082649251) (lf 69825498701915) (lf 3424585) (lf 102816082649251)) (node (lf 20804059158) (lf 7449960491) (lf 3219847) (lf 20804059158))) (node (node (lf 1237015) (lf 8560262142083443769480) (lf 16712007864) (lf 109962706092076)) (node (lf 2751766563) (lf 122060220711062) (lf 3522841) (lf 16107044943)) (node (lf 7449468971) (lf 9371954918370892693662) (lf 3342685) (lf 7449468971)) (node (lf 106115557187741) (lf 8389501005) (lf 1278087) (lf 106115557187741)))) (node (node (node (lf 1237127) (lf 864796144299262110) (lf 62129856897071) (lf 15435874311)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 16980476124) (lf 131953878499386)) (node (lf 783718705347707014) (lf 14967087323) (lf 3473717) (lf 139652339056726)) (node (lf 62126769446957) (lf 1925283) (lf 3424615) (lf 62126769446957))) (node (node (lf 139271) (lf 869298094524989600) (lf 8855513644349823500462) (lf 1278031)) (node (lf 14966841503) (lf 132505178579145) (lf 17114579134) (lf 13422362691)) (node (lf 8560118005452542083208) (lf 139103322218709) (lf 3440961) (lf 8560118005452542083208)) (node (lf 106114751766673) (lf 132506789404841) (lf 3424627) (lf 106114751766673))) (node (node (lf 5435957257) (lf 1035941177416278150) (lf 1085498367650955440) (lf 13892911144)) (node (lf 1008894837821505680) (lf 14497259716) (lf 3162383) (lf 131954818023496)) (node (lf 1417261) (lf 69825364451415) (lf 3162443) (lf 1417261)) (node (lf 16644513960) (lf 1958123) (lf 3441021) (lf 16644513960))) (node (node (lf 5838725143) (lf 1925325) (lf 136904768684216) (lf 117659287601196)) (node (lf 3020234789) (lf 123709622509769) (lf 3522847) (lf 16912449615)) (node (lf 12819226795) (lf 1585320401457348688) (lf 3318163) (lf 12819226795)) (node (lf 139100906021021) (lf 139104396091627) (lf 11543830572) (lf 139100906021021)))) (node (node (node (lf 2751602697) (lf 175926222913568) (lf 69826438291503) (lf 16643981319)) (node (lf 2080595991) (lf 778319) (lf 139104060407996) (lf 12885450816)) (node (lf 1333091880732508196) (lf 1810525) (lf 3408183) (lf 138553498501216)) (node (lf 62125695639569) (lf 195720318058532) (lf 3211631) (lf 62125695639569))) (node (node (lf 9961593105864873607174) (lf 1613893) (lf 62129856946225) (lf 15033663584)) (node (lf 53330676293663) (lf 132506252353737) (lf 3195139) (lf 15033172035)) (node (lf 32438613270563) (lf 139103322218653) (lf 3547567) (lf 32438613270563)) (node (lf 132504104607913) (lf 136905372803273) (lf 3375481) (lf 132504104607913))) (node (node (lf 10805715085) (lf 1477224663142154308) (lf 2039929) (lf 126455112319016)) (node (lf 2886000675) (lf 1540282755446358086) (lf 3293455) (lf 1736783)) (node (lf 8707655931444491223180) (lf 123710025195735) (lf 3342667) (lf 8707655931444491223180)) (node (lf 172631513325594) (lf 8389501035) (lf 3359103) (lf 172631513325594))) (node (node (lf 153933775552520) (lf 128657491869900) (lf 8389615675) (lf 136350985551916)) (node (lf 11544076450) (lf 136904298930389) (lf 3375401) (lf 14363033686)) (node (lf 16040583343) (lf 1585320401323032608) (lf 3473761) (lf 16040583343)) (node (lf 139100905906333) (lf 139104396091565) (lf 1105987) (lf 139100905906333))))) (node (node (node (node (lf 1327238) (lf 106115691405487) (lf 1080994218401956012) (lf 1695879)) (node (lf 120409073885339) (lf 7315628109) (lf 2072701) (lf 109963645616186)) (node (lf 6912548903) (lf 1117015867454570696) (lf 3522857) (lf 16913170556)) (node (lf 35737416622121) (lf 1013431976714764496) (lf 3391845) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 106115691421881) (lf 140203907735783) (lf 17046757502)) (node (lf 12819112095) (lf 1958095) (lf 210015244730478) (lf 117660629778496)) (node (lf 101716705222823) (lf 123709890978005) (lf 3359035) (lf 139653412798566)) (node (lf 106114751783085) (lf 196819964190758) (lf 3408241) (lf 106114751783085))) (node (node (lf 1433735) (lf 14228750533) (lf 132507192107241) (lf 17046929534)) (node (lf 106113677910173) (lf 8855378520966094717072) (lf 3326211) (lf 17046683715)) (node (lf 129204361732267) (lf 8265136760400524181660) (lf 3342663) (lf 129204361732267)) (node (lf 2539558) (lf 7449976939) (lf 3506553) (lf 2539558))) (node (node (lf 14027071633) (lf 7969930299079227113608) (lf 3080313) (lf 102266124582956)) (node (lf 1351717) (lf 122060287959238) (lf 3424537) (lf 15034081376)) (node (lf 3288719403) (lf 140202699579551) (lf 3490135) (lf 3288719403)) (node (lf 855787295844155546) (lf 7584194605) (lf 3506559) (lf 855787295844155546)))) (node (node (node (lf 319495) (lf 140200686117023) (lf 62129856929895) (lf 14362402902)) (node (lf 121506840682651) (lf 14832738501) (lf 208915598884956) (lf 117660227125306)) (node (lf 88859811084653856798556166) (lf 6241869851) (lf 3375413) (lf 131955757547606)) (node (lf 26941055115281) (lf 1013430876934635680) (lf 3539301) (lf 26941055115281))) (node (node (lf 1155085) (lf 869299194305118368) (lf 131407411994799) (lf 12886179904)) (node (lf 14966579355) (lf 62128917192777) (lf 140203773386943) (lf 136352327729216)) (node (lf 6789194545579406164104) (lf 121510733455517) (lf 3350935) (lf 138555109113976)) (node (lf 132504104607919) (lf 1071984270166769830) (lf 3539313) (lf 132504104607919))) (node (node (lf 927837191354318982) (lf 98531217821735768159698950) (lf 1085498367919587504) (lf 11274838056)) (node (lf 123705863938193) (lf 120960776315076) (lf 3482023) (lf 117661166649416)) (node (lf 129205167055019) (lf 69825498701911) (lf 3457353) (lf 129205167055019)) (node (lf 136902151184553) (lf 16040960235) (lf 3375485) (lf 136902151184553))) (node (node (lf 253975) (lf 12175328519692063703106) (lf 16711876792) (lf 11543371820)) (node (lf 3020202019) (lf 123709622509781) (lf 3244315) (lf 16107823216)) (node (lf 7449468967) (lf 9371950412022486253726) (lf 3211615) (lf 7449468967)) (node (lf 139101174472891) (lf 8389500973) (lf 11274616839) (lf 139101174472891)))) (node (node (node (lf 1368199) (lf 1144019871287591070) (lf 69826572574767) (lf 15436144742)) (node (lf 990895282651873420) (lf 1695823) (lf 16980476092) (lf 136351925076026)) (node (lf 1035923583015338118) (lf 14832853147) (lf 3506485) (lf 126458870415456)) (node (lf 62125695672337) (lf 7315431461) (lf 3457383) (lf 62125695672337))) (node (node (lf 253969) (lf 565315) (lf 9372026984762365821102) (lf 1695900)) (node (lf 1318945) (lf 132506252353741) (lf 140203706269886) (lf 1695811)) (node (lf 8560118009301034123400) (lf 123709890928797) (lf 3473729) (lf 8560118009301034123400)) (node (lf 132504104607917) (lf 136904835915977) (lf 3506547) (lf 132504104607917))) (node (node (lf 3288604689) (lf 1035945575865442438) (lf 1085497268139327664) (lf 14228455464)) (node (lf 1335331) (lf 14765695172) (lf 3211535) (lf 136352864600136)) (node (lf 59926672416811) (lf 69825364418591) (lf 3195211) (lf 59926672416811)) (node (lf 1531963) (lf 1941613) (lf 3473789) (lf 1531963))) (node (node (lf 10604437638) (lf 1794255) (lf 8523849851) (lf 123156845821996)) (node (lf 335909) (lf 136904298930391) (lf 3211559) (lf 16913129596)) (node (lf 16040452267) (lf 1585320401457348640) (lf 3375457) (lf 16040452267)) (node (lf 106115557073053) (lf 132507057873069) (lf 12483354682) (lf 106115557073053)))) (node (node (node (lf 4899086345) (lf 21475369008) (lf 110620845065368920025317422) (lf 16644104312)) (node (lf 6375596059) (lf 909391) (lf 139104060407996) (lf 109964048269376)) (node (lf 1333088032240467976) (lf 68725987057755) (lf 3424567) (lf 139653010145376)) (node (lf 62126769446929) (lf 23891312676) (lf 3285391) (lf 62126769446929))) (node (node (lf 1187975) (lf 5167980613) (lf 1657386792662171728) (lf 15436316774)) (node (lf 4362346513) (lf 123709085524113) (lf 3227907) (lf 15435874371)) (node (lf 58827831877675) (lf 139103053717709) (lf 3178821) (lf 58827831877675)) (node (lf 132503030800529) (lf 136905372803241) (lf 3408249) (lf 132503030800529))) (node (node (lf 10805715081) (lf 1477224663142154248) (lf 3080313) (lf 131952670539816)) (node (lf 11208532131) (lf 1540282755446358038) (lf 3326223) (lf 1736911)) (node (lf 8707709976289488486540) (lf 140202833862875) (lf 3227987) (lf 8707709976289488486540)) (node (lf 1414197357163397146) (lf 7315742765) (lf 3383707) (lf 1414197357163397146))) (node (node (lf 1269787) (lf 1679437) (lf 8523833451) (lf 138550008840236)) (node (lf 1368103) (lf 136903762026697) (lf 3408169) (lf 15034122336)) (node (lf 8781505959783715651750) (lf 123710025212121) (lf 3490145) (lf 8781505959783715651750)) (node (lf 864795044787617948) (lf 132507057627309) (lf 13422362631) (lf 864795044787617948))))) (node (node (node (node (lf 1105927) (lf 106115691405471) (lf 1135037413930401964) (lf 1736711)) (node (lf 119857371906203) (lf 14027432133) (lf 68727732019293) (lf 12482895930)) (node (lf 3154436131) (lf 1794139) (lf 3195179) (lf 17047388286)) (node (lf 62125695688745) (lf 1013431976714764448) (lf 3424613) (lf 62125695688745))) (node (node (lf 92368641532038) (lf 106115691421873) (lf 132507192058031) (lf 11275567144)) (node (lf 14966595743) (lf 1712209) (lf 210015244730462) (lf 123158187999296)) (node (lf 101716168319113) (lf 139103322218715) (lf 3391803) (lf 136355548954736)) (node (lf 132503030849709) (lf 196819494158374) (lf 3441009) (lf 132503030849709))) (node (node (lf 1433759) (lf 1630279) (lf 132507192107217) (lf 94569274638376)) (node (lf 123705863954589) (lf 8855446076609906966672) (lf 3350935) (lf 13422420040)) (node (lf 102815948431523) (lf 1826911) (lf 3375433) (lf 102815948431523)) (node (lf 2539542) (lf 7315742763) (lf 3539321) (lf 2539542))) (node (node (lf 14027202705) (lf 8560226109437932765320) (lf 136904835801273) (lf 105564659515436)) (node (lf 24741763391523) (lf 122060287959190) (lf 3473689) (lf 15435874383)) (node (lf 3288719399) (lf 8265145767599913156766) (lf 3539287) (lf 3288719399)) (node (lf 103366643761306) (lf 68727060930637) (lf 3539327) (lf 103366643761306)))) (node (node (node (lf 581639) (lf 140200551866543) (lf 69826572574827) (lf 15033171975)) (node (lf 846764701413228684) (lf 15906480325) (lf 1711436586065690716) (lf 123157785346106)) (node (lf 127004935774371) (lf 6376087579) (lf 3391797) (lf 136353804124246)) (node (lf 62125695672361) (lf 1925351) (lf 3359079) (lf 62125695672361))) (node (node (lf 95118293082253) (lf 869299194305052832) (lf 140203773485231) (lf 1278019)) (node (lf 12819095703) (lf 53331750363153) (lf 17114710238) (lf 138551351017536)) (node (lf 8560118009301034123428) (lf 139103053766813) (lf 3375425) (lf 139654620758136)) (node (lf 106114751766697) (lf 136905372803303) (lf 3359091) (lf 106114751766697))) (node (node (lf 1187857) (lf 127008023060679) (lf 8892402629997261095088) (lf 109962437656616)) (node (lf 123708011454621) (lf 120960776315076) (lf 3547567) (lf 123158724870216)) (node (lf 129205167022243) (lf 53332690001951) (lf 3490121) (lf 129205167022243)) (node (lf 12886417576) (lf 1941739) (lf 3391869) (lf 12886417576))) (node (node (lf 5838725143) (lf 1695949) (lf 136904768684216) (lf 13892943916)) (node (lf 303139) (lf 119311441764553) (lf 3277083) (lf 16643981391)) (node (lf 12819243183) (lf 1843297) (lf 3244383) (lf 12819243183)) (node (lf 103916399599773) (lf 7315497005) (lf 11275395112) (lf 103916399599773)))) (node (node (node (lf 1630343) (lf 1144019321196232862) (lf 69826438324327) (lf 16107044871)) (node (lf 990895282853224588) (lf 663631) (lf 16980345020) (lf 138550948364346)) (node (lf 1384489) (lf 14967070875) (lf 3522869) (lf 131956428636256)) (node (lf 35737416572945) (lf 23891640388) (lf 3506535) (lf 35737416572945))) (node (node (lf 253959) (lf 581699) (lf 9372022478413690945710) (lf 1736860)) (node (lf 4362346527) (lf 123709085556881) (lf 3162371) (lf 1736771)) (node (lf 8560118009301034107016) (lf 139103322218701) (lf 3506497) (lf 8560118009301034107016)) (node (lf 132503030833297) (lf 136904835915945) (lf 3539315) (lf 132503030833297))) (node (node (lf 5436219409) (lf 1646665) (lf 1007699) (lf 117659019165736)) (node (lf 2617548835) (lf 120960776315076) (lf 3244303) (lf 138551887888456)) (node (lf 6936768500368374268044) (lf 105785658228184424664121374) (lf 3244363) (lf 6936768500368374268044)) (node (lf 172627285327898) (lf 7584194667) (lf 3506557) (lf 172627285327898))) (node (node (lf 270359) (lf 1925327) (lf 8389615723) (lf 126455380754476)) (node (lf 368677) (lf 136903762043081) (lf 3260711) (lf 17046683727)) (node (lf 12819226791) (lf 12986944728738600452128) (lf 3408225) (lf 12819226791)) (node (lf 139101174472877) (lf 139104127639725) (lf 12885426183) (lf 139101174472877)))) (node (node (node (lf 40134926016521) (lf 21475368992) (lf 110621361574202983892762670) (lf 16912449543)) (node (lf 6375596055) (lf 1712335) (lf 2089087) (lf 12885549120)) (node (lf 1333091880732508168) (lf 68725987057741) (lf 3473719) (lf 131956831289446)) (node (lf 91880723694654925561987088) (lf 195720318058532) (lf 3309935) (lf 91880723694654925561987088))) (node (node (lf 1302673) (lf 1459208065542299714) (lf 1657386792662171696) (lf 16107405424)) (node (lf 6509830161) (lf 132505178546321) (lf 3252619) (lf 16107044931)) (node (lf 10994736874783114616866) (lf 121510330736797) (lf 3195205) (lf 10994736874783114616866)) (node (lf 132504104607889) (lf 132506789159081) (lf 3424633) (lf 132504104607889))) (node (node (lf 11879456905) (lf 1477224663142137864) (lf 3080313) (lf 136350717116456)) (node (lf 11476967587) (lf 1540278906820018198) (lf 3490065) (lf 14362001487)) (node (lf 8707709974640019669132) (lf 140202833862871) (lf 3359063) (lf 8707709974640019669132)) (node (lf 105015911211163) (lf 68726792478765) (lf 3408255) (lf 105015911211163))) (node (node (lf 155037179559963) (lf 6241787981) (lf 8523833435) (lf 139649520484396)) (node (lf 2751782947) (lf 136904298930377) (lf 3424553) (lf 15436775526)) (node (lf 1450033) (lf 123710025212113) (lf 3514795) (lf 1450033)) (node (lf 1135012671898730668) (lf 139104127393965) (lf 13422878792) (lf 1135012671898730668))))))
set_option maxRecDepth 524288 in
private def p2287683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15542dd48d186be0aec1798384834f06dc0d3804c8b5f14342aac5dd0b5d12f603f8001097a13b2136c26d083a15542e5859a919f1e842dd48cd862612ca2c7c5dd0b1e0e8a465c47b10a5232621184b0918f0a241498450918b082425a48c383a608ca460c35506a61ed245fc24705d11e4610481eb0f2122f6212844c885710ac258473b8bba1cea45dc40b088122e6151829f071522de23a848c8b3b03f40e244b9897214f226cc59d09b11e463c88846916b0ec42128452916702d411748b181ea143a457c6150009144623a8510915b114c22a8293079a09ea455c20903d6078c1178081108d22a61af82e48fe306e43f848a781ee143a452c2a5053e114a451c0f70731228600980048f0f1e1c3c6483988ea1d063a0848c8a23144441c848c913f01ac1a382e686930b241a482da8b9311d425344b78b9212dc00045418b7215022b1c167087d132e2658562913b0fe4249489b835e08aa44cc76b0b9911ce1de84728ab7156c136489789a622563b3821e90cf219c03d489390b621d643a839889ff14cc2e084ff112303d4090488f839a11ca446c2ef05a116fe157825c8af311942bc85be91171d9c269488980da1d7a3fac34705d514063fa8500910f0bd42364885877a0f84395488389161e9422144d380e2071a0d2c1b3034a01320cfc19f09a600ea3fec3970b131ff42c444eb87c2122a272c5c109c9133e26784ea8f0b064c3c244d589aa00ea440c249074521fe056808890fb14cc28e886290f70ed423444c9899214c2266c4cd0a0121e61ff886a8b0b16ec23144c98992161239ec45d0e7a0e6243bc5c109fd1d8609082210ec213fa2abc55704d921d63f684fc90e70664111487183ee1262437c031012d15662b484c184da13042ac486d80d6200a435c03102c121a608181c489d315fc274486784361d842724865855a0972431c1050389218602081b3042e08c242fc77304392176005800d039116162c2839890b7041408d4859820a047242bc0c10f56122a287c4650a1e070a42ac32b05a90b5e19982fb05ad157e2ee855e90a70f843a1485180c60132427c42307e6112a1adc35b05c9213607281c28f271e4c29245db8bb61774286484b8a3217320d5c1ab009921261c88004908f06fc0d6804c908b082c258484387e621061fc827a8aa7018c0b8804c897312e42a9826c907f10441a684a8907b06741588442907711d424548398b82174a0bac3cd086a05ec0ba81e0906f12040ec47558eaa0e7241ac4290356114a419c14703c120c6208843c905f0734416c3c108d520ae2aa826c90530f542494827841e0844026482586be12ca411c14703cd052e0a581e0840f08141034821869a129a40fc341103b07cc24b481b841e078240cc3bb08d1205e19d8496902b0d04409c1f9092d0dde187830d06ed2046105820d0099037609a80dd026d1ede3db858e901f0d04168480d872609ea3f1c3fb0fc5202e0fb8496851b0a34122449d87f61272404c28f051a124a403c2ff08d1201621284b09007093c174480188ea0fb424547ff88f612323fcc7f90fd11ff62d585d48ff70bf423747f984d609a412082c6840f081c02647f782de029402647f5899a144a3f9c29f054209aa39ec73d0b091fc60d4804c8fdf16943f6c5d10b091fae10484b28fd309ac1348287048915e61bd84cb899615e23f3c3fb09291f961af82e68f0b088429cc7850a711f8e0fb84948fc3186400247df8c3a00123eec31b05a11f6e3ed81af03621aaa3edc667037619e23c7c78f0b091f6618d82cc8faf142c29847d58be60012283c5cb0a0d1f4e17e87d1878211ca3e7c6090dba01323e6c4610e051f2e2fc80048b0f17042c347c98bea00123e3c1bb08991f160dd81348f870d7c25744f78b3a13da3e0c1c90f7f146427d47bd815a021a3ddc28d04851ee6178846c8f6f17742d147b5807609b426a85cb0aa91ece17d87b1866a0b423d7c341092d1eb619982d08f571dcc11147a986ea1e9e29b857d8afe15f22e7c5cf0ba215da3d2c7710b491e8e3d085a28f2b1e542ed45938b82164a291c4cf0a451e862ee85da8f3f17042df479d8ed616ea054c0a900e91e6e04283188f330d0424d47978bc214762e0851c8f2b17742974517899e145a3c9c5dd0b9916be2d784588f2302040f144dd8a8a131e01d84c709b91e3e26485bd08bd1e3607881c28f1703dc0e147898192034402647878a2e1e1623184cf0b8d1e0e0ec848b02aa08723c0c64f0eff07343b2477d820a0e942ca84cd0a3e07123bdc0f503851de6060821e82a31d1c2e940df82c2057406f81508eef0c94198827a8eeb087c3b9c5310ee317442e7476f85820e223b6c0f3020a0e641d285830ed717742c74769838a1d9e29785198bba14623b2c3bd08d51d8e231821f0b7e1d862e085328ebf000401d84bb0b96135225fc001097b12fc25e475d8732144c3adc5ab0b111d6607b875787321d562c484cd0a26070a3a9c4cf0a711d46195833d04f51d3e175806b038d1d3601f804104251d2e000826d097a16e42ab47498666124a3a3c4cb0a211d1623d848a898b000426384c48e87122c3a0c45f0e7f173c39ec5d10b791cee28c81c68a1f16f4285c5d10a1d068601d81a109a7134c2e4850a8e730334063804c8e6f10a42584735820a0e92209c10b08260e92399c1930439) (ReplayFast.packedGroup 6 0x1e2a233c467139627441e089d3051e090a4e9c3330599274619989cb08ce0f5432489cf81ea070c289875b073e08ec16649cd87ee09ea4e5c7490d15272607a89c7833223f40e149c5814e0db24e1c0f50ea916be2d781c2938303d408281c50c12070a43ec19910fa08724dfc2fb08d91d4624a849707ee1d424dec51910c526ee24a83f3092e1d463448750937309242cc49b78aca165a4dac333092d26ce038807a93630f4c258457b89e615ea4d6c9ad04451eee3dd82d0935f202412140bb8176087a4d6c55d0a691da63b4821e837b0bc4172417982ee05e425841ab837a06aa4d5c469075e0eec12948a985ea22a24d4c10510c60ea44d3c54d0a3d269612182cc91c70e1c1c6836111c50f761ee88ea93470b243a549a180de1d7a29dc0f3031e0f9444944d1804614ec2684599820a0e9c2cc852310c51eae3d584908f471e8c21e442f885e12c24cfc3e1092123760da88dc933b26541f6899b8eb617542454999869a128a3d2c48b0f4a10f24cbc3e101ea122c0a8c151038526561f688ea93270aec17f838c89e307640ed83c700fe13c42ad44418f4611024c8c929131f1e5c26948cf919e129a4c6c30b09ad262e165855493131dc43ff426d82d209b24c3c423095d0bce1af82f2930b0f6c24549838ee213aa4c0c0b900da01ea2acc40f09490c862ac832092ff026c0ed497d852e0a7421e42f385e60e1a4bdc1930c8d25e620683a28a8702f4261424b8a86092c1d3481390261c1209fc3cb027d25de06082228b3701b40e343598b360d624bac6f504f5204e409849708ca171c28b878d0ce207ec31b49738f420e1c1a384a692e3066410e496f8dba09ea4b6c3fb07fe25ae376827a92d30d1c257496781d60e6206ac0d50f9125963a9821c872b061c220844302da0e5408d4963852e0a6c1bc4961816e087a4afc185043925760cb80bd0441016605f805892b70a7414d84a292b308e42aa40598036066c158805892af12041a884a692ab120420a84a49027204c32a49538ca609ea27bc5e30a9a0e8a131c26300c2009a277c481043e14bc28c85250f42071c0e2883703b6249c25384a500da05b406d830f00fe043427b84ee92a30f8c2ab494f8a621de24a6c9290f2a087a4a5c2ff124525261eb8398928f103c1eb843e81e303c41f287568faf1f5c0e149458332030411189438a622506285877a897312e4011493f8d4209ea49ec0f5073124ee2808120927307ec24d49378a9a144a49ac7ed0a9124ce1e684329263030431d492f85ba157c270492d8fde10fa495c7ed073924a62408820924f1204490426984d208ec1ce4925890208743ca892092470ed4237492188221292409c8130e09247e286891d8a32134a48dc3bb120524662a585a6922f07dc24e491589ce1574221491386960d443da48f580420482409c8f510261a8a470c2f511c1204e4098636908319bc4208678922314142a8490f820610540e28797094923d647a8702921b127439348f591ea1c12484c2f508d123f62858531043923d647e88f50f1a19c247ac50d0a16146429884d310c623d410f821d0ce619dc06081990cea242433c490b8a161e3247ec8fd0c6d242617a88e6920f076c03e8090920b0ed4481c2f708d1240639183910b81167e01d859f083923fe27984e691fb07ec24b48fb879600060008509027d23e61d7846a91ef073c23648f583160872479c7a1094923be47781c691e3008443248ef838a21a407f886091db10441f2876c91d703cc1cc40e781fe039c08e44dd8532137412648e987aa0e62473c3af08d123961f28442915b03cc090482b81de1aec371860f0ebd18460c483d90f691826285851a8c0b0f8432e45eb81ea189a2e8c4bf07d6155a2e5c6110009170631080048b73182400245b78c1a00122dac5eb000916ce31280048b6317bc00245ab8bfe00122d4c60504f5165630180048aff005c00245738bf6001212ac2a104a90946150825084a70a84129452d8c0a0012126c2990499092e14c824a849b08dc126424b846e092a27cc52d09f113c629684f0807715cc01d40018ae60002165c5b90595150e2dc85428a7f172c41544bb8b9612ea29dc5cb0a7d028629d80a08a0b14ec28244db8b82136a2a5c5c10a95135e2e884d68a4f174429340598afe01622b2c57f0ac9153e2bf854e8abb16ac2d4454d8b561652279c5ab0a9911662da845889bf16dc22c44db8b66116226bc5b108b10b2e2ae82ca814313cc050405989be016201dc4db0075130e26b803a8003130c0004889914a22b2430c00b1111107e01f886084db0a741364175854a05d2086c00d02190b2e11c82ca883b0a7420e4359853a107a1abc29b06b108fe14d8356804708d411f40098012008a126c00f0499092e007824a8aa70a942a940278022009a014c01100510b1614f82c485870a7c16142c7853e0b1a03ac01300e910ce1528432822700540894115802a04521b4c2a306d110d6152843486db0a8c1b6436785460d9a1b5c2a306d510de15284368057004401540a9802602a2471c2bd009923861af838689b3136401d48df80e2072246ec1f5045d236e088817c91b301c434644bb8976000246bc06b05d11fde21e8443081e066c3da452b8ffe01f42ec81db0a7614aa2eec27104f21002292c5dd0a49018e03187f691ab0d7425948d388c2)) (q (ReplayFast.packedGroup 6 0x2146467845e8147028c42848438de2210a520c9b90ce528c615282a3095d261623b8984945f0fb4507c0f70e790dce15683729147280c166453d87ca228a25bc4b70a7a008a506c3e10e7f117c39f883a908b10c442249e587f61d224efc0ef097d21ae07a839e8f9310943e145f5819617d2342c1b110d517d6062804c8acf0fcc24a405380a2014c2214549862623344f284ae83fb109425780b3096103563e4864901aa07f40e6868100f2071c52a85190a5e1de2237c2f108dd13960d8844c83fb1f2432484e503fa1a5c23a85490f421294517846a8a931524340852f0ef229522a4c54909cb1a642b384e50d021f2432481cd0d161ee43e9846b0eca11b4346868514621a4c17d868f055a110c48e85a28acf05fc34c84e50d021f2432481cd01aa00642b381c301ca1a2c09b812d0f721f4c1db80fd0d1a1a1452586908acf1a6427286810a1a24744ef868c89cb1f2432481fd0d2e17d4272868f0d160bec23384690d1a0edc51883c100e21a4434282491416122c22b82df0ace148c0e34a0b923a1732272c0c1112a139248cc0ed0ebd236617882d089cb139406a461188ee0f7c24544e580f2071a233c2f5115211a41db83c104a5035652986110d02035434780c1044614cc27288d90c221a0434780c10f92192434582f108ce0edc1de8a0f0d2518463e48649039a18444df868a8c231f2432481cd01aa1a3c4ef868d08d61f2432483b7077a28c41e086910d261a1412482ad04ba246422145498c221a3c2a488870d191526308868f0f9219240e6854908e20bec34549df8f92277a46cc8d900f518463e48649039a17d41b78a410d1a184434545898b1220ea06ac68b01aa29522a4c7c90c920ef41e08693141a1a121b8c47509a6146c28e87710bc220ec24685c9094a0c2414283c5064103562fa87c90c92035430887d30d1a01c43e4864903fa1a5c342876508d626b43498a310d220ab41248a0b0a8e15442a4855f099e1dc4170807b06e21242308c2f114ad03563e48649039a1a0406080d505e21a34038807b123a138206ac7c90c92184406a86930f2b0ef423446878b921e543bc40d58f9219240e68681033a0624341868701aa2182308c7c90c92073434080c105a20c6c30884e300f518463e4864903fa1a5c3b88491146211a21f3c19d07ce184252bc7d308de0edc1298a36925f02e41a7892f00f529563478a538c561ecc3454a5186120c8248ac0bf0336245403d48d7820603fc3af47c991ae1f22527c55f05c129363ee848c91af07f434b88d70d2627c650e89bd0b05235e46b83bb13e1276e28c876b03920e9c45fc06b117d235e08283a10bea1a14129802114961a344ed80f510b213ec28c88d70391276e082868513b6292e03882490392269c1d34a49875e28ea523c3e10f5529161f0839694870bfc15d826b004e017402f899307160c4c4444a4183fa1a5c23a868f131e208251fc0c1104201ec51ec4cf0bcd28ee2128805075a0e440bb8112947304140e44a3785e202c23cbc4a50f2e072a3e4c7c90d2128d617d88f682331d4c28b852302320872519c0f50eba1dea49ac31d0921096e1cb893504b5158623c83490ac212323fec7fd092128c60fe8697077a0f843494a2f876e0ef434884110d2528b618e8479091928ae18f83e7092128a6246848b050a259618e85568233071408c81c28b5b110c4b285ac84b3041442c8259074d030e0cb80c28ac31dc42b04a0994120dca513c2fd1031289607a876094470cd41c34a218a62287e3f68a1d87c224f250dc2230a6a15741f08442943303d408d4a0d83fa1a5c1db8a0c942f0f6423b848a942b105420787b49427145c0e14a11876e0eb2441c3e111051f4617b87d0941f07f434b85f507821a1412983e10d160b941a389ff0aee1fb43b8839709221f6611d87d8941b1a4444cc3e1140e226441d4a0b849209722e7c4890b9e0dca504c4cb05b5281e208888090e7030443943c987921552502c3e110751dd63ba883a940708ec1cb47c987221f22500c9b705c127fe156837881630ba405882e493fb0ffc24d40b1816201d24fdc41107451d46290851d0aca17843a847a78f4e0de24fcc19d0445110620a8189088212a24a8c18904410f5e1eb89508187030c11149ef88222484254847d122513761a6891309ba08f412d49d792ca179a4e9c17f025926ee19582d088cf275c23441fd88ce1a4c4e989ef0d1626ec0fe834109260fe416882d505fa090a4fbc58f0b0505c622a844b02e210da4fac7790a5e157c3d0875185ba115c41044678d16274c340846703261d4433249ef8d161d463a881fb0c5526b61db846a88cf119c34789ef0d0a0ab44e986810182088c29b857d06f60c6c41484670d1e274c34089ef0d0a0ab4060844313a626b434047678ece071a4f9c4af068e0de43d3822093df27bc32483c113e3276434549ef93a6272434048fd91fa1dea4f6c32b092d27ae17e887a93d310144f3c293092d21d6010887502411ede3db83a293cb082c21949e38746165c2c985650bc20b6c4f0c4571331277e32481cd0f721a2a4eec0cb037306e4119480f85e2203a4edc68d13af0bc434549d38d16275c4e949d985fa11a24ebc3410c5527560e6846a91bf041446f49d3892e07e4315446788ce1a2c4e8c2fb08d1119e34589bf08ce1a2a4e5c58d0a2e) (q (ReplayFast.packedGroup 6 0x19041a0872c84eb0dd413f8378842f1c14321833f065a25d20dec34106560cf431a41838e5a243433d410f8e22236438240e387220bbc450880280eb1c841de871e80931bc446281830dea0a7c15180490dca1b7417d880c8093194c15082a50092043c374404b869a1d42024c04b00921a8454e865304fa0a8414f8a730d920f0406086dd05fa09ac00c807100f628f441f404b80ea1b82024c049037a1b82024c0e303061bd432981cd153a127c13e804b0092085c44d84d30cde146c3f6853c837b0a8415181bc81c714b40c186f50ca607b413e82750092023404380e28e9f07c424d473b81821e1237cc0ef0ebd1bc630086e10b7614643a74601923a16ea14ac73b0b75060e13e8a990de2232c30086f9052a060c350460184fa180454cc653052a1a840e68a99135a1ba254cc2a3054a2a6c13e8a3187c21bb623a883b0b9a1e84490410f821e2842329c6ed0ca51ad635a848c92cb092416d46b583b6087418683e68c032834378429594621be423a827d09d611d413e85cd0bb214643d087530a2e0714252821d038605b40ce86b50c020a5410f81c7038a026413bc0d70ebd09be25f8964830709dc13a826f03061a22496c0d90001231623286f08ddb1bb446248b9911625da376c2a1054606f437686e50dc21ad414a88b90d92008426980710a3e148426684e90ee6260454988d691731b8437686e5153a09f4269851d0dba17844f5883f0dd11bb637086ed0d4209d413b829f054609bc26980710a4213a445c86c905fe0e2c06786349173008403d80b511720bec36e46ed939209f649682a1054609f437081bd837a1b7213ec6ed125a0a9414f827d08960eec1de86530d920ebc4dc86e893bb0bb4172492d8de224b422f85c70ea609f4376829f054a11440bf821c925b09f4376829f054a1a84462865303761142462c8b10de1229628b877a80eb0a8402482a300ea0baa3a7c2a105461d3a419c0e91451205e0f68494901b0ccc1c2427d84fa1e3e1ea8a328ee703d408e427d8dda194c13e81b10ee61bc41de88a48ee71bb413e827512da25f41ea874308ea2a72087c10f0a5909f6102866e842b03043b1420587aa1d620cac21d0ee620ea0c1c2a3054a23120a3c78f0a79023621c839113ba07cc10a818304de09dc35081cd092a125c2028147035e079c046823283072aac00182050d5210440f988170d4e1a6c34f85f700c6199c1c98aad04fa14f44968583032a060c3d089ee840b0734102421593ba2a640f9880d09360d0c558849f043201240258215139620cc337480d901a07cc025804904ee09bc24f821908720854419840495630e4c5564aaf832624b2556c1f304f60214071c0e303cd2a6654e806315312aae54e880d83e6279c24b832f10192a7615282a3153712bc37c4a9993ba07cc21c89e7092a0e4c202492d87ca24b24eec6f500c619f44e5c9cb0a7924b6496853c840b07ac4ee820714e9038622f872080c7000c54c81ef1536081454e806303de051c070815f0526025a54ec14715390816102880c955314643d08aa7838e227c25347bf8f7e218a552c0f50cb92a8e39383e10e59132626489709543270438f4a21944225c254fc47510412a7607081569537081454d49cd87fe273254dc03110192a660f7883293cf279c24a4823803e16fa102c1ef010a208a0f2c20503c92a5e229828b089900ae015806890031d1c2e98800952b0fcc24c4a93817e006c03d4a91839a2a42537c2f1146e289c5374a91837608ca547c12908992a360a18156951702140f14a8990321c02543c3eb063e1242542c475130a20ec24683eb063a1ed2541c50b03851fee1dd87fa81d303a425f4113875a0e44422811295030cd417c838c94ff11a41d78723077a19841dd86d714fe01ac12cc0f5020a072428d851f0fda13342a6825907391636291858c94ff206453f4937926e0e9a53fc2e914df239c129497d87fa0fd44ba49158656124a204c01b12290abe00e82ae8807100c13984088fef25f43fb4915856224524fac34d13e9285611a8a6e8a9309e42a449a1853a285246bc00d11ad244e00589a091830a6c46048e39172238a3fcc29b12251fce3f987f8896f08d425b49a38472268a409c11710251a161fe868494870eec52149ab802e26aa420c84112db0fdc4b646898d1209ea47fc6f104f5095600b825484a7005c129469581aa1a5226fc4d30a46137a157c2af017e097447f807a94fb0fdc24a4a7b87c21d723d1c6f904f5173e0fd83f70931152e3d184a889bb0ab423a83e10912173c2e985d50bae0d442a5855d0afa10f41bd840f082a02fc26e4a798026005c1744251802e094253bc3430931226e0fb889a94eb08ac11681a90be929ce20888ce8997132c1704a71930a28a2537c23d0e9529b61a6882108ae0b6a535c4750945116616f856508b129a6119822b041617d2533c0f703f6199a532c24310a925a61d182e1081625a2500c24900e228041d14a638c7207d43394a6185c612ba3dbc7b708791ff616982d104760c6c3fe47bb8f760b4a52fc3e11336295252ec3e91075223e1e082ff111d1fbe3f7839894b71a8c0c9867094b30f842c48a5494af0fac2ad473784161cda52ac3e1073127861a68411074a165c2c985650bc2278416e4a5385da1eb24f1c12f00be04ca31ac63504f5233e124834d13c5) (ReplayFast.packedGroup 6 0x13e62f385df0ea61dc44af80bb150913c614284f0801b003c00683a6883b146429287a1038a20dc252816d07962d0420e84f90b412d3e1f58396969b1a0c24089589337266c1cb4b4b964e19ea5a0c4811681026e28c809b038d07c60f981f10c51132607a84c88ac30c742b0492f80de24ba58ac81f162929de0fd8a769487223c521497d87f625f20a4c2910485021e0a480868133117c2dd85c70a321d4c28b809894bb068c02649f9817a27e242fc19310be29724d7c9af0c4d2d2607b8672900f0f0440341cb8a321e840e584a501fa102c50848bf917e27ea49cc2ff10f523f6580863c8b3f0cdc4fe4197867624e2081c77b0a1a14640e2810311fa129c2528197013e167a53fc33b10390a8e22d836f054629fc3884b478ea622221aac5cd0bb21e843a985c912ba257c1aa84c2962f0a6c58b49ab93821c2a136c3eb07b609b24c9c2ff1356290a444c21f111202d4194899291130aec1dd821d043e05fc05a88891325150e05b8542968b134c3884b43939219825a0c1c503b2036c0864b0b846a0e5a0e0cb0b01a9057e0b0815f0286070259fc6610e5221f439140998386071c10f809900a92cf640686429677114c22a83f3086d26de24b8495064e210a1d4c9b707512ce629785190a4a2cde4bf81c6966b0f6c1cc49638afa258a3cbc2f708d9059e0b381690f2d2c4e589863e8ae719a431780490ae52cce59088ee8343059c0d04b0b9616189a131c18b115909163f4824504c520ce00086a289830f0448144b987fe24fa000c0010dfa12e438243d9833225dc42b853107b21dc441944b988ea1b6c35b86070ef21a1c297853106961e842858771094a20ec1e281c301de1742098c0190261000626086fd018212e43808b3101aa120410f852f0a6214943d0850b106e12940b583cb0d6e181c0e180ef01ee0002598c637162b07cc58a44b98c6e1bf406084c10972035427789450df92cbe038804a89732b7c59744198a6e15f429787a104ea10641ba447f88fe0e741cc83e309712cbe33886fd164a2aaa596c3470f3515a6299877889831c0c10a86fc8833293c1918569098211f425384a506a2106426c4a4f88fe0d2c253439f85020e7a13bc4610b76171c28c87530a2e02ec02a81c280c7018c33f4073817601cc1a78a4f0a5d015610e821f038a01540b3827696570fb43ba4b298b060e5a593c733164b14c4591c50b0f152006400878a96072c0c31c4929939618a22edc1c30bb624a2590c29d053612a2546c1a315192c7e07681c2963b06641f08194925724ac28d4373869a0dca58dc31b1552173424641e78d8611d44ac408783c2021c0f34b0f8bd6070a44fc5190f42071c44f85c889431284587404b8096071a58cc4a9094e11fc4d0449d83f61272043c0ab010d12862508862962f04642f385c8962b125c4f38495065e0fcc4b744a18a3a178428f854d020a12844904b138cf22c4602487e0961f218c208851d0bc212a2553c481154d21b643681c6950b08740cb8a84961b0f5439e4b0b935e191a574cae911f90e7e142839e961312042d74b078a1a1dea57bc05515ed2c1623089bd0b752abe2088aae8f3b1e7422e4b038c7a18fc5398630960306644924a9d86562a7257fc67715fb01244574afb8a5a19ea57cc34112712bde02b837895eb06f431b4af383f60562578c7d7043d163e208858e95df1cac29e867e894312841d2415582aa0e62576c1fb0fcd2bae4a6869485b708dc11c86b9069a0b6a3d1c3430f452ba60c58674803f065c00f889095cf1a3c572c0490b952b8e3128699101a19fa570cadf0ce129b63d0855f046e29b435c4add86562b7256fc0490b711bc6378867c92ff25fc2784add867a2b6e1c7827a95b30c6c1ba48b5857e22d256bc67b0a5a19024cdc3e11335162650e83e10b1113961d984e495ab19ec1fe83f511fd2b4e1b184ae88972b4c33a40678896019c2264ad387ee09ea568c3b70782094a567c3c504d92b3635483910f9529de1ff8a76854b0a9438a4acb86c609ea564c13902ad085e0de82168483090413d4ac787ee0e5c13d823b10a92b161a789fe9587285c4194ac188ca287c2de4abf884609ea55ec49713ce0cac47f47c98f92094a4eec35f13b92aee558868091c71ce447149958f1a26542894ab98db20f043314ab78dfa0cec31b4ab5892e0fdc197896e95670fdc4a94ab18ea2199a556c32f04f520a64148a329557064c4bb4a9d867a24fa54dc0c100f52a6619586dc94f70ccc36e47a781821e9c10f4a7583f61eba534c0f701ea191a51ec31b11b127361bd830906ad26be02485b0932b1d6c4ca490d8e56231607a8a7b0ef5018e2d980498092018a3f8c0490fe122ae02489cc91430124534477780921dda051c0490145226e0248a748beb01242fa41ab809206aa0d2c049034909ee024827a904f01244134811809220423c8c0490f21211e02488aa834f01240d3483f8092211a3c4c0490f11081e0248206809b0124026473980921ce2406c04900c600123a8c04900c61f2a37ac18904391bc602480630b811ba61fb87a28dcb0fac19046e186560cf447f46dd935e0b32364c3e10f491a860308067026919be320852d0d29144628881c28ca70eec238452d8092018c3ef42a58722172a151c72d0e360bd438842a184f20cac10b429f8e16236437f427d8e06)))) (q (q (ReplayFast.packedGroup 6 0xc3c3b4841d0bfb042425e45758e122bb4269867508332c8c28d41cb84a2045c20c86870396030427741cb8902045c384807109de17f40e580b7017a143429781c30dea20aa0bac175162a152e31c8b2f0c7505d6128854b0d0e15d41c881750e92172a0bac49f0d72182c38480c10c720d040f9849b07aa05d41568a1101fa071428d851f0a4214643f6855d0afa14bc1cb843d107a27fc4a8823d081e1fe22a5c6870a9615d2343c6cd165e1b3a2a5c54b00e22cbc2fec715038e173e4d38a068a971c2438582ad1396104433981f10c7229dc1a0849b07aa0fdc2a58b2d04f50fc61ad83f102cd167e15687a686b7036c0b382190bfa20cc1b782f512120ef456883b70e020d6c37f8aaf0ce218dc55b81fb0b3e173c4b745fd81b6059c10c88330df618dc53f86950bfa1c04269851b0a16149c0e1883701ca03dc09c867103620fec57945fd8d6e1b6c3038117123a13bc286852f016e02f40e186f50df1088637f887d0e01036e11081670432036c2fe8acf106517f617a8a7b0ca9036e1108219159e036c00045db85e2239c59544418fce19c206dc16704420bd453d81670d96008434386950902181c36d80f50ef628cc584850d0a261494266875b106e076c08e839d078e0c4406d8a1488331c342c087168443059c20c86950442193c36686cb01ea176c36782fb0f59088611086570caa17f41b7898e8443088422084ff018224c45768ae889ff250c10f44a981ea24ec3bd444186de0884240844105f60ccc25480b5070e0d1c25388a50bcd12a624084a9043d11062428ab71025088611086b309fe11023a4c2ad069a1e9a359c717154a296227fc021033213fc4b842218902088432a865d05f60ccc35980b5070e0d1c25385e70ea61ccc3a486468d670bec578874914d10886359833305f612041108aa512e5088619982fb0902066411080b5070e0d1c4eb84a68d67272438045fd8cb21606060894c8aef18e44dc863c89530ccc17d852f0f42129c1a3838505ae0ad4121422186660bec110852f0f42129c1a38387070a0b5c14380650589106620c8b150c62227c1f88419162a24c431384a9092a125c1f981bc8953008410f853310ee098c0f84419913e0fc424284a90c9e1b1c35985fd0d9a1b4c367819901ea0d3406089770ec2006c20c44a9895215d63868b2f0e2d12a659c88c10883194432686570cb20d3406082ad13fe11042ba85810aee157c3d087530fda2084254822113f2115c21d839905ba03bc48948c183320084559834109360f5451280b7017a0304384860f0d7603d444884fb09fa21dc3d087ed0b4e21ac4a4843f047a10544608b18944b00840cc8a24967307cc55986269657094c51b4acf839e1ee2559c199004224c4512498f87e2196244fc21910661a1e53f863687e30bec53d43df907622dc1428309159d06561f883df0ab5059e0ca872d0dde1b040b3871901822cac56b8695113e0d2c34346e588ea146c28e85270ee217840ed8985107622dc2e4830f0dc9227e23a8775043e0fac59c416786de065439684750dde186c36083710e1e1c0c176889f0a1a14bc0e1821f043a03bc03b80b7017a059c3af415181ee0542451c5871145258e0798b588bcb052416a44f185e2210a04ec4750a5e256404e426d8c5e18cc1b88638813b11d429785310a4a1e843b881db0b9220ec3ff809d061e13c2074c0e903850656559819504da1c6c5978b570e2109b60ca826d0cc22acc15180ef0bca1a543308643066a28fc39484ef111702dc05e861f0d861bcc3af810f11161bd22f2c195156609b433082a301ee19f426fc62116790a8e17d82a30d2a12040e1850d0a32134c55487108547188432181c30a1a146426982a30e520234002426d832a2acc10c811704da23dc38d82f113ea1c42136c7b30c8506565598b5704da2acc0ca839f88ea17941cf84df16bd0e7e4b18b16832b11d40ca84df073e263c4ad44df8472137a1cfc36f06e106561cf80ef0cae1b7c35c860b147e1c3425f8194947f0bec3ca4a1387fa11521cfc36f08ea0e7c509837103862564286439f86de11d436f86b90386144428685130aaa1d6c1cf8a3e92c703bc35c860b0e121de4343853106961dc441d89850ba1179623a895b0dc617940608962962f1c2452cca83129d284e4ad89ab9426179a404c647101a189a136cab3162e11d407a8a5916ba00844d5880904da2d7e5a9837084db008442c826c96bb2c5c2fe8102935703d452c89ab16ba08d43aa4b5d86de2c5c1b849ab93562d543864aa78f4214645534b5b82920b3a5acc18b0ec115ee1bc857b04b927d603889f496af0bc43dd48098d72202435d426d8dbe182c136870896ab0bec473485980421efc42c4b53869a1a1a559c21910660dbc36d86b70e0a2acc32a8b550dfe0edc5a9419587c206543ba81890a852d5632a86b70db60864419836f14621c041de8b5386e22d4648486fa95671b6c30381039382040a51fc7570a220f6c185832089f308f44e1426d818211d427c86870eea1d84252834b04d920260388a3e82b70524121828f02b5065e1fd81968e9326ec16b880915661d224b9c1c315e2143405a8972820711d43bd8b1d023214342ec85e70a32261408181c696832b7c31b4b1b876e11a2542ca3715a211a246ccad10161210e23a8b1b11b116864dd88430e91) (ReplayFast.packedGroup 6 0xce43b7402583560092074c3170f79036e35c860b0f6900960128068813b2c7c25f4087800200ee35b86070db60262016c3bf08a50006000803b005a121413e4059838a071c085810910c100b6000802d010e027402c8001007600b404382f9136e126c3938b270cf60fdc1ff89bb11fd0166000803b090a09f4000802d010e016404ec71913ea2234387405980021904043802d05f200ec00081fb0cf62c9c2d087268077000401d871901821cb437788010cf6087c04e866e80770dbc000872d0dde186c36088010cf6040c01d86410a5a1a5404e86e5043e08744b081c5017a0682016c703000300b404384c1000100ee23a83e109d6072c3ba85cd0bb202dc28c81e70ea61d5c42e8054805b00ec016404b837a125a01dc08705fa04fc000402d8df601c4016804b0df900b604388070003021c06d80e9027a246c51b8247049e000432c80c10cba196c32685ed0ca227ec2c785930a5e168c2f089f912a227bc15583e310610006043813d01b603a451b824f048e000448d82fd0076086408781cf08de0984166834100b200b447e8694805b030401640598b321c7a016c219033225dc29785350a6e14643d0858f0aba1af4599804f0036016441e89630ec200b41ea867701ca057a087c10f0e2d04f604380e905fa08640e78923010e03a417e8219039e194c06d813d02ea03040f88aa515e107c60438257033225dc29785310a6a157c3d087ed0aba2c840f8882105b603d423e847e83e32c8435c870b124203d44a3847e82eb272438b413d82ea1962087c87d0e2903a606d808701d2246c17b865504421bf4544819912ee14bc28c886c81d3000432a80db00761bf437d88b90332062c220870081b7000401d808705fe264c43d89b504421952000c219010e00040e787968003036c000871b0cc2038e07a8a588003036c00085ef0cb2195c2c0869510022022000c08701b6000417e80f501c62d4c58b40e381d21f7445b40db810e08644c981cf12962cfc06d865b1462197206dc36f01b62c7434a870d0d7e1bac37284d281b711d458e899d162500ee04381f10982021c06d81f1043200ec17b8833144e043c071869509021acc3bc852f0a621e842858927094e0d1c172824f0ef6196a071c08701c604f2087c08703e20bdc08741f181b600ec0f889f50c7229640fd8b4883e31c2403881f103e718240e341f1838603dc33a81fb0c7505d64fa8656827b07cc09e863e821f11a401d865901ea021c1dd89c70e2d036e01d808701b61c6c38280c105fa27d43bc87110a5e14dc28c857d038e01ac173810f068e2b6206dc0db09e200ec1cf40e988ea17343d0895b0bb2145c32c87090c1e1aec074416780321fb413440db800200ee04382ff027e036c04382ff0076264c3d6870081b7021c17f80db027f0f0423440db810e0bfc01d887b027e1a5406d81fb11fa189a06dc0db164e19da09fc1f3027b07c4557863c8077021c09e803b027e289c394413f807604f40b382a301ee19f407781170432137c34a820109de0cd4445403b810e04f410c8475007604fc34a820102ea256c3758b470bcd05d604382ff06de027444486bf06e2210c386413f807611d4043813f12b61bac2f38753111218ca09fc087027a0bfc1b7880102e900ee23a8087027a0bfc1b78219039609b434a81ff013a25840a9821d13f20624275813f0b9a142428c885d007504fe23a83e109d6173429287a1027e1d5a136c1cb10be05d20e5c47512b6260c2ef417582ea07bc421826c82eb19a41b888430ce503a6074835482cf021c4c981670e521afc30b86eb0cba2a9423a81750d2a02743bd851112ba257c4b0850d0e8e131c29285d303b620ec4c2830d14ad05d64008b1282cf021c4c98b43043211d40b3869503fe054c2c486510bda181404e84eb12c208744fc85cd0312135429287a10eae141c09fc837094a03bc09f41678b12189c0f788010c8d04f6382813d0c6e07bc0aac8010ce104f6382813b0e021b6c04382190d2a080404e8888827711d427583e10b9a14640e380770ee9036e580897b1249021e06d86c10c36021c34a848102761c643bc852f0a6214943d0850b03b620dc4ab84a7069612f406c81c28277059c09e8a530275021e06d816702aa04f40ba80870cf505d606d817502cd060e07b8a5882ab072c0aa869482eb04f409d80f702ea296438c417585da29ea09ec0db0e05021e24b832b0dc20d04043413b81b61c3c09d871901822bac06d870f02761c641a680c10daa059c2428175027a0d4c13e818286a703dc578413d8b3e1c6209dc0db0e1e1b54377861b0d82059c1ad8695090204ec4db8727164e04f429785310a4a1e8428581d912aa12940e1840f125904f64fc8961043a062426386f90902070c28685130f421d6c25284a7129210ec1a9855b047a0e6a09dc16701b60d6c34a870309020fc439389e50e1e1a54377861b0cf603dc0e1850d0a4a076409e813b01ee070c289875b073216bc1f789a282ab120406d81670c8207ec33d80f70386143428987470a4a1d6c29981d902aa08721f8c0db02ce19040fd8b4a86b7036c3878167039626dc39384d30c821464297873315f5072e0b380db02eb07cc32040db86b62d5c1ad80db022e059c1f881750d2a072c21c84810a9615d406087790a5e146429287a114da21740ed8957094e)) (q (ReplayFast.packedGroup 6 0x86e38d81f10e2104c604180190312077c1378a2704a21e540d883bd0432052434a821b0c421c6c38886d70182134c28d850b03860394098872302f320143a68178843711ec03a80b7017a030411184d30a36146428585270a5e070c0ec821d02ca20aa0efc1490d2a09bc00c818906de0bec3d88643043618e423d850680eb0dc400580710dbe1ae403a41498292062400c81df05f609bc13441df829209bc00c818903be09a6498826883bf086412787ba8293020c00c8189029209bc0ef80c10106012444b85b683bf0bec57241498312020c00c87950292077c18680490afe0014008803d0fe50c363dd818883bf00640c483c10f7505263ca81ef043226fc19a8469049e2c6c094812b059e05245468161012a055c49981df096109be00c82f30311067646c846e83131c1435b86070db6020c0c486fb00e218dc56f869508f6134c28d85210a16149c2b281c303b2076c06c8075016e067425e41898e0a1adc30386db0032020c5a0869500ea02d406080770dfa071c470851b0636262209bc47b0a52149429785cd043a122c1f382c909b501d623d821f0a5e14c4292850b0ee207640ed81c30ffe122c06c83c7061a174200cc08300321c0c53a86408033062438780190e5a1c9c03886c10dde186c0418371016e190429684d30d2a146c28c847b0a4e1dc429786b5091500660c4872d0432074432f808303621c3c03a801901ca01fe48f81c280330efc03887030c3a04bc09b80fd0032072429084e90c8201fc54d871880ff0efc15d82f9066a0fba03ac1b10e1e01c4360861b0daa134c28d85210a16149c27485650386039407784bf09da01d400c807b016e1904296869508f6076c03f819d86220c3c16e4075887204dc09683b300ea03f4525413180e2247452584e101fa04c403d41898e5a1c0c32f861d010608640e8835b0e3209bc3938aa303121b54177819d01820dc43b4877900d603f429882e70a160d9442689e314ba04ba0cec0c10cbe1b0437783b90eae1c8407783710ed21de4085853510c2157441e41898e4e030436086ef055a1d5c2d680ef03120674430837084df197c1ad87190182020c0d885090e8e070c072841904dd14261ad85690e3110661df841884df0d6c38c81b101821b04377861b04de106609780fd0ed109be21c83b300ea094c06083710ed2087c03581090a6214dc17587710afa0d1c4c2837504ea09ba1adc70306b60bb41af8371016a288c32041938fea27fa041c0830326189a1cfc2ad117627ca1a5ca0310a90bce1788a8485b7147c290854d0aca25a216bc5671579064e04189290106064c10d80c1010618dc31f83bd08d20bc4134c8970c71086e31f83bd0435088e37e82f10e11086e31b89d10c75064e041864082f3109440283ad104e05e413441838aae11e4514412587d2064c55588570a6211e428587710445020e0c18083024a19c4323834109260f540c8867309a6146c28c87ed0a5e086c3bc86748437280c16b4125830604941a082050925064617884c10db904960c180830db61adc16d80c10f1614343a385190a66134c555821b0df61c040c8812500b21bfa16dc219156e1bf4249881d05b609f613f86fa8107060c33d878b05e61c64242827d043214343a385190a662aac393808309a61c3a179c703090a09f410c881f05e61c3c13fc41909a5088e3088491063e02742ab418384fe088c06081830ce219f410f83710a6201ac03887710ce60bc41cf82e7149a121c1a5447f88f20c7c3a5439f8ee228f424841838306088a13fc2230182186c37786c10cf61cb413f8191030222540e3821f00da14c428584ee84ff03044bb85310a161dc40e1861101da12fc2628a2908f206543a5831f0f55088e10c8223073e09fc23f450789a6212c275427f8a0e1c1433e827f0e35141e05e80b7016a08641f886710cea17c4334866d066a0bec12788e1163619ac339867714960424085875e89e301dc1cd44ef9232070a220c47b0a36146429387710a5e1e0a1cfc72d07e219ea1cdc7670e6509fe4e883bd13961ca2111c219073e110423f839b09de1c6c35d86e30c1e19d41f481930f56088c29885350a161dc42ae81c3142e122c07684790e9609fc22144ef93a20bec56880b1164e225c33944df881628021cdc2190ce2296c1cd4441873e0864220847f8caa119e51a8658888311043388679147e19d2220c44108ce1bf423482f1112e1c22233c9d106e201c45a84441877a107639483f187da1d621f7c83511c50e7e38c835b06e10e6e592822286e31d9c10f435b8e0601ac038870f05da1f921aac96d10820fcc33c4353952e09ea151c40b0e69080656882e8824b0ebc151842511f208040928ad3152e2b6a1a5c3470f52087a18cc9c10c9d0bce16d8492836f005c4544083903a124c0db83f304f62b4c1b18319085212cc041821285b720941af82db014a12bc0bd821285b720941af82f30e9a12bc1c4844705160b12155c3cf04f50a8e47383af084a29841d6426d910e119c0e7426983fa084a127c2ff08d211b41e081ce84430eec235420191ce0ebc2128a61147507fe300846083e3030444b41038e721dbc1948103157d072e1fc8634836f0fe41a18492834312c424b88cd13ce05d624a83cd04f5057e1ea8966827b0ae40db8a1281b71b7c06d410f83560ef422a41038e72) (q (ReplayFast.packedGroup 6 0xfa437f82fd0da2046438f84f90d52000425b81990e4a14d42ae837089f31bfc27bc8150c790fa616886fe82a319dc1f48151092113be519865a895712ac278872309de1bfa255c45d0b7a1fb41cc84f10e461bfc22e85bd0fda18f407280f701ea19dc32d81fb095606bc43c8ac70f3113c608c871f08ba16f43b8863d145e19dc275847b087513be31e81190e3e0f541f28af90ced0d6649a8a171076124418f853f06b113b616a86fe89b7277c2ab44d9846608b40d98206896f046438f887308cd11fe1ea8a0e84ef07b424b41198232196c13b88b10e4109de37f8277144e1b4213bc1190cb603d40e180210a2a13a428685190232196c37386bd14de1c2c0388448835b07ac13b80cb0bea081c0d64277845a08cc0df8206823309dc39081190efe1aa213bc2770e46046435484610b8e145c31e86ff0f160d0448b867684ef1b9c35e86130c7a143c23080ef0b7a171425f87710afa29c44c2847f04ed057653889df0a1d022e2fa81e10286022c0ae448d83f21252224c9811526235c0e44181813a060213bc1190d52185441c848d0ffe124439284b70d220f540f587910891046631e86ff04ee1c84000872509ae196c08c86770316289c1a486d0823329d439184d90d2211ec13b872100021c9426b865b144e1b4437386bd01ea04643bd84f90eba176428687ff0a32149418e8b3689b309dc39080010e4a1bfc40f872309ae196c07a81c30eba0fb457f44d7822e1102264c0f70ced129e24084a6889308bc2fa8429089a114425a8347054e1124459837889730bf423644b788f611d434882090e4906b60d6822a89571aa413bc6e70d7a184c13b40558b8e1d4c2dd8519017601521efc4750b920f7c25244a983b61e4c24540e981d20b9a233c00100321c92220c45b003110ee57e86908833277c0e143e781e205e21e9c5bd0ee216ec23d87ff130a122c142832106170c2c2aa43cb82f21ab21cfc31710fd044e1d7842502250b4e3f684d704d30b244d18a15169d098627b84aa849f09a441b84a5079624b2120c269038a20dc25280d711f50526462864a80eb045c00c402d80ea289c01683350c8100b630e82bb05f20b3c1c2823b06ba0d844e182410cbe108c0d5802c80eb01d446a89b105f209041694075873e0524130824f022e01d435642618292098449c814905f20f4c33089c10e450f4e1e986050ff90f4e1e98a2115410f4e4e086a884c31ab43938aa30992197a0a4c2f90292223c49c84690f620f4c454826105a50f4e31389c10ef6247c3854149841618744088789029219021cfc2f90f590e6e4e5872685c70b8c333428380321c1c389872f05e6198a08dc18b06921e2c289875b099a14343b580f714660e74006811b0506040425b4349804212a208fc19b023d09be34e86b10d4e05e4354825314e60e7a0f9c481094905e60bc81cf073505e635583bd08d205e41e9869c82f307cc35783e70d4a01c412b82510d560ef423485f90bee1a6c351862d05f61a9c13786b107e22ac4340847b09a6146c290850b0a4e15940e180ef03b605e4354824905c20d241a784bc87df007405f807a84df1aac1de84690d460bec353862d13221a044008ab083e70f9c35280710d5609bc316849d0cce07cc3c543e78d560ef41f7846887371aac3b283e70d3a0e6c354864b083226e435243e787361aa432586ab07760f9a20cc7b90d450b8e1fb84b885670b8c1284171856605c21f3c0f508d20f9c34e83c70d4a0fbe17886a287cf11a41e9c2fd0d450f1e1248105126e070a1dcc9f712790eae41986b0873f28dc352439b91f21aaa1b8c0c1073d0d6e15f8452862326e437d430f8c220796248831f0aad07860f785f5028607920a7c14f03c10c36000870684df1a8c1a0862c84db0f843ab426983b205ac252423f8e6a10ec42d423785e2094210dc27104f210120efc2f1059906261388279080d06063088a28815f045c0574149857a2a0204fc09f038d040e50182d4816f0a041cb40af815e02dc00c84610b8e1d4c0a485170b7614643bc885d043e1aec371809d0a8502de33a8215003102be0818019015e19f405b813183fe1c4205bc35f05da04c4173872900d60e6a057c103003202bc05b81ff0ce502de1b7849f0ec602dc05e81df00e211842dd85c70b7a14642af87530ee206240a4885d0301077e30586df0d7211842e387530a2e0524277418183020a6414d82e0831308dc11c82de83031364263857103021234245819505920c2416e418188ae11e411f82dc8293060410e40af82620864176835f05ce29e44ee8149104a12bc3a680af02f601320a4c35f104a12bc10783d3075610ca098c35f13ba261c3bb88d10f91040e00c8705042a1bf408181ff0df5040e33881030e0213c43c2410382061a2c2208539038e01dc10f410386be20943e1820f04221f3c01e81030c6d006604181310032195453a8626803300640988083029229d4179821904d20bec1278a7a829318dc09bc1fb14ee2ad424a413180ea04c432b81890032086426985190a5e1de423341318312006403a866102621a5423d85ef043229bc32e84eb0bb21d4c10f80c104da1962098c075135e020a03ac08302a609bc0a4869503be04c410d847b00ea02dc06080770d761b8c30787090e2e071c09b851b0a32076428587710a5e070c50b86f51259) (ReplayFast.packedGroup 6 0x57405a8a470b810e8600180070f9600042d981930b6e0a244dc84208513001c30e426f8512186208cc3a10231044e1d0826e81c3044c07044f9874215da27bcb1b01c113c61d08b3a89df2d5407044ed90f60382275c3a11605139656e80e08993212407044b791f20382255c8b501c1121e27280e0885710ac0704467908a0382224c3a10a9110de51d80e0886727ac0704431900a0382216c9ad01c107f60fe80e0884f29240704425917a0382210c8e701c10fa648280e08787236c07043b790060382088c11101c10ed621380e0876710c407043b1884203821d7c42d01c10e461c880e0875b0ecc0704395876e03821c7c3a107850d661da80e085ef0ec4070411587420452147c3ad01c109ce21280e084ab0e3c0704253874209520efc3a104a506de1d780e081f7077c003861d000606dc00185b901f6099e14782930599093e243847283bf03ec145828f04e609c4003861d008a010c00b80110006172c0ef85ff04ca099c17b83c107760ed430683670bde1864070843300e204144f0846683bf000c2e580fb051e0a4c1398271000e18740228043007a1f3c0ef860d06ce10dc30c839506b20ffc12785ef039a26b427884ec849f17cc30c80710042063c45684fb0a061464274824e872b000c3e581330332008422443598006172c21b86190c420ab4003861d007a011402187cf01f60a4c14781df0c1a01c41ea85fb0c06100c21d8615095617bc01083e909c6139c3b884cd09e6157412f839506b210f2255c0070c3a07344d6443b855a001c30e89b90bde07342774437800e187401e804500861f3c07d8293051e077c30680030b96005c14485ef086e18545248b2f0c4903ee001843b01f605c63e581338006001c25540fb887617bc003861d02e217fc1e08015802a0044003861d039a04d40d78133000603ea0b8c4b704e2010c26483670c1a10ec2f780070c3a073400185cb02e209cc02284ed09d613c621984ae89df0f8400a8011123a160c2d18a5501ca274c22144ed8c32001c30e8045002e0054312843514e6284430a44eb800e26b430e44c9800e187421d85ef039a000c3dc85b8896f10ec2f78007000611cc24387cb0957000400c85b2890f001c30e82fb039a11b2239c0030b71119e25785b2889301c40608866887705c430c843b118a188221dc00309260d0c2da43e984e6000c03d80b50b6a01540fa886e87b308242584289800e000c1f483d90f9600043124171800e18740228043007a10ec3e7828902e217fc0038625000217e41f485ef086e0382144c0070c3a00f402280430f9e10ec31280010bf20fa42f789eb075e17fc010844908aa0a2414382d488930fa42f7817f036a22442f98b2309f905c613983bb02e110ee003861d000610ec2ff8a270b7110ee00b80070c3a0f6452480e10bde000c2dc8437800e187400b8a37137218321ecc0070006045c1ec83e9800e18741de8015002207343e243d980321f2a135c0070c3a005c00883bb04d50dce0e6847286e3000c0dbc2fb0b71064e00381b70c3906061f9849282bb0c9c19b85a882a308bc11681af03a5001e00185b902a211842dd8519000e0bb4269860c80ab0cb419f85a8800f000c2dc829503fe183400184610b7a1dc42e385170b9617ec301800702ba070c2da81930c420dc41ec848703021f540fa8054832717ec3018007000607e402ac0550f9505760ff860d02a20bbc2ff8295000611842e2857d0b9605741b981930c320fcc1fc8a650b510dce0ff860d000611842e2857d0b96005c00983730935057614a800303fe183423085bd0ee2172c310850f07b205741b8c4610b8a15f400b801306e1057623085bd0ee217ec3018007090e05721ecc5fb0c06001c49a848b092211dc18f84da8327005c009819286eb179404b437386360dc63fa8374852b01dc148c29508c1093e2fd8603004211220a8c46114f21804306411982f610da070c0e10d22054439084610b8e145c31e878b15fd038607087230232054439086e70d7a065e1e9846081c31bfc12780e10b8e145c0cb40e182a203820cbc1190e2a070c31e81970991093e0a887210e3e117c2de87ed0a7a19dc53a863c82a31bfc08c87150f6618f20a7c4810481052e240824e824b0ac40cd8442823318f40a58723029e054422d8125023207341f4412582321c7c37386bd0c261aa40928467096e19dc2988291087505462788720829705440a5429f83ee29f20a7c63d029e1c8c0a583410dfd054637f83410c79053e31e81190e3e1bfc27887210f721c2c0a5831b02a2052c505831b0ffe10ea0a5c4ab0e421bfc0a786a907b2196c0e6814b0fa61b420a5c3710e46046438f814b0d2211ec27583e1029e1aa4255872107b2196c0e6829f0d7a185430982ad110618f43ab817f06e603dc392867703ea22821ecc3710e46052c348847b0232265c38f429188f6142c3b88ac30385053e1b8872302961a4423d84ab02321c7c37386bd0c26119c25b83d90fad052e255811906e21c8c0a586a908ce045c1f4414b8c7a0a440f5814b029e22ba148c4ab0e420a7c1048b2f0e49053e2768a8b0522053c13d414b83d6185404b80cb0bea081c0a588ae86e711d42e687a11332175c2be834d06e627fc18f831d017e02e44d043e98e3e0f84277437189561bfc1b8846709ee1aa21b8c4ab0e42))))) (q (q (q (ReplayFast.packedGroup 6 0x194409486ef02ee065e09486ef053a0a641dd86eb07c20ee20bbc651020a05dc48186de82ef0a6c14e829900e20ea4170417382521bbc4ea829d05320a5c1de86eb07c21eda0aec15d02521bbc17d86da82bb04a4377815d053a0a6423681cd135219420aec1290dde1a7c00086db0dee26fc0acc075039d05160a286da8273008412e81390a8d05163798145027214320a2c6330f1629d433641298f3a04a209cc76b025104b633d86790ce2289c335412985320a741d14113886608dc23440e3872a06dc4868662811b26140f2408395f229dc374406785520c7c1bd400580ce00140008029010607c41414083800a038c0144005800a019c35681790d5e231403386ad0d6200a41d5864b011a13dc1788082811b192c01486b102261304041cb2f0d49001601486b100ce1ab41d580050d2a18b440789910d49001624280670d5a05e43168751000a199c04683e70c95019e041845f0b8e145c03386af0c5a070c533808300ce1abc1d587af0c59048e378869681070854014406780520854358869f00521a6c22f85bd0ee217dc2e38517107220ec18e82850386261426d4029854a00a432c80670d9e077c041871901ea096403583c70e12088c174406780ce020c38c406780ce1c5c51386fc815703d447a819b11dd019e0148659118a019a041c029160a1962014c63b0726020c03381970d4e0e4c0fa802902ba073438c80ab11961c5a055c1970d4e0e4c0fa802902ba073438c858501561c740cb86a7072607d40d78029045e04cc003806702ba031423d86bb0c1e1464292859b024604e40a281dd02521c241b38071060e07242fe846682530e4c1b1827b06a604a434241238ed614641c981970d4e06bc0fa8029045e04cc055871d0852001c0ae806708f60f0c0be80fd024615541d381c90d0a056416c83f515961c22055c067032e1a9c1c981f5005205740e6871902a61b8c35d860f0e7e16141f583db0f420eda014c39304de019c05581970d4e0e4c0fa81af02b2055c1ea802f008a1c74014873f0e3100a60e68233026605dc097812d078200a2055c1970d4e0e4c0d78173026602aa1dbc24114a2129a055c06708f60e4c0fa81530d76183c1db802f008a1c74120831b012201f405584a903b6004c1ea852902e61d1c4268158848311ec3ff85110b9a146429287a104810ede23d8097011e0c6c29543a187c20dc64ef8756832f0dc431d80670e321b8c35d83a1032e1a3a1d0cae5072719d41f8806686a710bc214835286e3116c00080750e390dae13984ae86930eb414742cf85de0eda163c47f09250b1620a82138ac60712041cae70c75019e04187190dfa1c6c03382130cea03dc16281bd161a124a162c3930b9509be07c85ca842718ec1fd8af880cf1bf4041871b00ce1c64109867515f218ea109c1470e2d019e38c871708be16f43f6826f07aa1c6422f85bd0fda054c1ff834b0895013625884af089a019c059804d02de084a144c8e9091909be29e867481071bf438d808308b6000413786a68237073421640838e36046c041418b83ee012e14f804a823729d431d40838e3a1c6c22d867504de1a9c041818b023610ca0c5c18b06921b3a137c8150c7509ae4e0843284c31ee4100c11708b60734355800100321caa0b8c2190cf21f6c0fa817083c30734035820103c1093e240841b04c1007600e85be84030bc4100846e840f19743bd850d137a19720d6c693035a1f8431f8049080506b61e781ad092d0786038870c835b0cf4195896a8007000c26c41ab800606b2045c0030115069e00181e0821f000c0874025800600920d2c0031019066600184c88327000c3f8417180062282051c00301450576001889a8267000c2fa40fb800606aa02ac003034901360018826808b000c40840438006211a01ec003034d00b60018552802f000c41f40158006081a009c003009900461f08700800b000c00240078852082c25a4003802a0a240018007022e04cc3e5802d0b960f042d5826f002211cc00985b70876170440a85b4802b001c00a8007022e000c0b84011800e045c0018289072a00540b8400788e60a2400180070b560bf400985b70b6200b407d803d002e00440388433144e04141638265047603d449581c8800f000c23980130b6e16c401685cb01f6001c0218045093e0dac4dc899104aa1a542d485b500aa1e6a022c003008a1f8423980130b6e16c414480170b6626e4213404588e6000c2d88257002616dc07d800702ba170402287cb032616cc4dc824304aa16a40cc82090d2a091623d89968333233416a4193800600b42e5847300262cbc2db415d8006095c23980130b6e16c407d89b90486095442a85a880270a2400b801305e20ba2022c003005a172c15685b10332286c001802d0182172a016c28906e2000c016811702e2093c016c289008a010c01e8017000600b42db8a370f9d00b6001815d002e0a2401687e1148616ac2d889b909de11ca016c003005a03ec0228043007a090c3e782cf066a16d2016c289000616c407d8017005a16cc250835908660912016c007008a010c01e802d0f9d057600185b10512005c008815d0b5609ac3f0819306b210cc3f4426b857609aa0c9c0030f9621f42d8415d80061f2c1d087e10332095c07d803d058a001c00085b3032616dc4dc82550b520d741c2838b0636) (ReplayFast.packedGroup 6 0x19c41988481076d04b60ae812d08da19ea0aec49d0cf504b633d849d0cf604b40e6864702ba0b94253866b13e20d62253c12d04ae19c431480cf03ca11c616689a5050e0bd2172c4690cf5057633d867905ca19cc0ae84690cf606dc1dd81df0ce619ec51b867085cb19e433d812d05ca191c0e683bd08e212760a2867085cb19e433d82e507a619c2172c67b036e0eec4dc866a825b19ec333800108fe19c433f8647028a11a424e8679025a06dc1dd81df05ca290224ec49d0cce11fc32384a1918a19f224ec6670ce211fc323848d8f1e0eda0d3c49713ce069c24a432b86560b32240c78f0c8e11fc33381f90c5111fe00080750cfd11ce09484ec859701c416542bf85de077a012c2bf0049115615d82e8879f0f6c1f583ce8233114c22a83cd0231075e240878b11e614320b2c16503ad11be1f0847b1335119e0a581c2889713ac322444788be1d0c2de83db0ee22a0c4ef8392821f0aec08744458c2e1afc04c442f82720a7417a424b80e201b41258368832326041c8411f8036047a03fc07f06821c1a03fc181087612740c8807f0cc5064621d882880ff19fc07b843b0e0e10bc397819100fe1c4a21dc32f0f4510be21783410c8910be24983d5085e283c33f442f94ea1912216c2bb05a110ae3f68a44876f05cc24942e5850a057417240d98b76171c29287530a2e076410e821f0386059406c84bf076d10961a382a705f1101e14b836a86bb10941398a9708a6101c154804508550c9e0b7842e864b013c02c431587f2088c249431185660daa0dfc3c1025211c20d3c40504f20c9a01ec03d08a1063606480d10025043e14282e4811706fc0e6865501160414087850d0a26146426681c900e21bec48d86cb00421dca0aac12902ba0c42087c1bf039a1dec32a408b837e073432a808b036e2c1c28c84d30df60574234408b821e1c1c04581bf039a19540c6870502aa120430386b702a6090418e831f0ef614343a385190a4a174c0e3838b0e8906360c687e30ce106360df81cd0caa063436583e90df6134c485851a831b06fc0e686550d6e00843c5850d0a26146426688ad031a0d9a045c68b01162cc4382408b821e1c1c34588010ce218dc0da81f5062a237404581a7010a0c9218ac68b037e043c38388010ce2095431b81f5036e0054114802f027a0d744b78315011d107e28d84d285a71fb459a82d288371f043b941bf896e06fc3bf8654837f088411386ca821f1dfc32a810f0313102c3be8272821f107c02281bf0312114c15f86cb152e1dfc087846b08d2106c18080e115a60acc4c3896e883f1dfc32a84310962102c3be441b839a1954113c021020a1efc3b94189877a19544e081b6821f1cdc0878227052e0c94338841f0311089e39b810f095e089c223841b0c6d043e21684b306d6011410681bf01a20aa422a8029021e0eec0ae83110ca910b614c8285002e004c37d82a908a211540878273077619544dc86ca83131cdc0a983d50312089c14c8017002603441548453081609cc2568231039a1db432a42278966261c257804512de111c068829305fd0626113818886230c443654227844e1f8c1fc83f30ce225bc20f82d9052e11ac24b82250965107e20f8705044e11141fc83f3095e0a5c4b7441f877a265432a4227892a124c11182d912de108c4c384b10536089c228441b819e0bb417f432587fa0fd44b7400383d2000c11580d1002901960d781cd08a62a5c1618065083e07a45484317862e0c9220ac18f055a23d443b85a711c9100e0f282d087cf23d448888f08047008c2a0836e8013134400443d7852e09ea1e9c14508d10236124856505c20d3c1c64005800a02320c1c00503050f3e00284da815700140554099800a0262134c00504d10c3e002830e878f00141eb42d3800a0b4a1e1c00507a506560028194877300143a54059800a01621dbc0050a85067e002819e8757001453843a9800a28521d3c00509b90e4e0028a288723001446b438d800a1d7a1c5c00512fd0e2600289a2870f00144894385800a1ed2190c00506410e0e002853e870300142ad437f800a131a1bec00509a90dbe002855686d300142614367800a23ba1b0c0050ba10d7e002886086bb025c46e802f00290d4e137825905f10d16154804486770bec03282f886730a144c3433784460cca19ac15d08d90cce16c827a866305cc24b432985f20bd405380d10026005c1da8452807f11ec2544025807e0092069c36f01a50c9e1b78344860b0dbc182430186de0c02161c36f05850c961b78368860f0dbc1b34029871600a217fc38900510bee1c3802885f30e1401442f5871a00a2068c0d10051031e06380288193032401442ed865200a216cc32700510b061928028857b0e0c01442bb85da00a215bc38100510ad615b802885530b0401442a5857a00a214ec2bb00510a6e1bf802885330d84014429786ba00a2142c35f005109be15a802884b30cc40144237867200a2111c3370051079619a8028819b03340144197867600a20bbc37d005105ce199802882bb0bd4014414585f600a2067c0cf005104e617c80288087010c39b8132800b00141c8859482530bfc0144005828a04a4377815d005204e434f80050182006436d81730d8e065c4ec417385360a6414b80210af504e60a28299052e05cc328817702721b1a0bbc14502e6)) (q (ReplayFast.packedGroup 6 0x7843554201888a1aaa0f0c171088a1c9a0b8c1710d56116c03a835082e318fc1aa826103c205c40e3851d0bc2080440a872884031c3454f831082e308043958815083a05c208fc50d0a32047c0e241438286010a0b6c16d0389055e0ab8042861711f42ac42cb80e20dc41bd81fd0ade15b418f82cb06150e2e038863886e327341bc435d857602c2023c041008e034a1acc337092508161fd820500850c5618a827a86570a141b54305872e08ec1954277860a09dc40b84850c62085c1f9863f0896046c19e862682d3110c0b4843c86ab022c38041a5834a010a1a8c72b000205e21a5c1c304820c740c3c7470ba61434292851908ea1ffc3a281c7063e0e2a08fc105033103ae03886b9020a26f427d811f030e0d7c07580790239061e4de84fb020a061c50c40e784ae176c388834d01cd03ce36b82fd0e221984038843304a6041407988ed0e520eec46f81678836059c28d433d81e61052073c0210d86187c03880e708360646549819086230514201421b881604562298a9700c30b0c350804100c2037606e811480cb0ef424f8801119e010c2058064833b0bc40ce40e781e6138427184e70abe1fb426682dd01ce0b241ee83a9073907a626589fe811b09242a7801d149601c4084810b011906d60da804283b30cf444e41a79016010a0c6c1e9008505be23a85d30b4e1784244843d09460c6c212409b8dea026c297413d827a010a02dc42908a605bc258404b862219040e6843900b6190c08d81d90c8a080c02587b903ee125424b89e7034e0fdc2248634809719040e68203087218dc0fb8495092e012c10d8af5079a06320fbc1f71396010a18bc1f70085080e0a7863683b3016c32181d9023607341018317066a18e218bca070b221fb429e8043031618da101c11b093e095c0e6843908961ee431b41d9839a20b4318405b83aa121402d820302a6046c02d847b07c207342f4874514be17342e980ef0ed615542c386370f721f4c5318631049225e4134414f828a11b202dc3e10e8a176428b85cd0f42149428c847b0c5e17a41f881c30086039402d814f0c89016e0d781cd062e08ac02281d900b62b22188c3111196190a188c4650b8e145c18881f70f16010a18bc22d046608340c9431188ca171c28b878b0086012c31b430f87aa0d2a170c24912ca0b84164806f07090c2e1e4838283fb0dec18483788167108c0598986809b07f4139844d002e0132172c2bb154d027604e830e83db0b9402181ed0d5a07e416b839a83db0b94021881503d90b96351804305ca1c0404588a70e050b96021853d0fda16f418587cc85130b9402186a306161c0c22e85bd0fda03dc144430b8d46022c183c9cb0e010b9602187af03f20b560f688a70d5907b64e58178831b12bc258820d060d04b612a89e90929040e55485848087010c338406d817201b2033c5190391010e1728667008619f440a8628808704b423085bd0ee2010c33c899f025a11842de8771008619e450b85c70a2e070c33485f110a60284077847905020ee2021c12d08c2171c28b81c30b7a1dc403381030cfe0b9433386690be2261431489df008606340f68392825f11e418e874080cf04bc33e812d08c616f43b8806705aa0c6c4cf42d5825e19f40968067014208ec16a4067825e19f4081867f0cf20c2c033862886170c6c1728667020619fc33c812d08c616f43b8812f0cfa1ffc33280430c51040e185867d02060c2c33e83410c510c2e09686690be2068623a845f0e7e171c2de83db07d6145c3b881c3116e277c4c6836e8143068422f409b8ed6104a036c06d01360d4405042e5825a19a42f88098815b02b418b41d186160c82097c12d0c5219a42f88099102a199a081c12d09260f5423185bd0fda040a059c4b101660c1a057c3550931019e09684610b76171c28b81c30a3219c4033859d04e629a41d6828f06220b42033c66b025a11842dd85c70a2e070c09785190cd217c40e88067020a191c09684850cd217c40578667088e010c0f6406788c217142be85bd0ee216ec3b58519039212fc03b8067043a060c3a183c50749074606b81c4825f1464338812f031a077c0e3806b08aa2474339418d94d212140c680af0ccd04be0728439025a121422d81c501fa29a405787db075a04bc1ae81d0843f053c0e1421d88ee11e41b741ed88f619920d0c42b0b79015e21f80570879063606781e5085d015e02b819e82cb07b40d04007800e063417f40d9867a124a05ec4610b8e1d4c4b085bb0a4a0364241821f043a02f41c684bd02c9092e14e82f882bb23c42a8850500420f9c08e819b072104b6338824b0c8e04b433d815d144e19e2125c67b02ba19e423f877f0ccd04b6125866b025a19cc33d815d0cf2045c4dc8113165e19fa125c67b02ba29bc33c415d82ba19f433d85f106b2199c172866b06e20734323849d0ce60fa45348105143a0f8444985830ce2061c0cd876b0496120224ec0710ce212061ac86670cf60dc40e6864705ca19ac0ae867d0866041450e858d03910dc6172866b0cf612e433842e5825a057433e83e10cf60b9432383590cce19c408d82ad039a1ee4339824904b608f43db840d0cd217c42b0837106dd10de1f087ed0ee2259c4358949126a0ea21acc47f0c8e0b96250815d8ce218a43d783410902124a089c1b7022610da096c12d0cfa) (q (ReplayFast.packedGroup 6 0x21ac3ec848880ff11d448783e100420ab421b83a709c6169418e831f13021fda03ac8c50c85019e22d8067039a01d4316406780ce18b422d8075800201d43224003835e000a033c203105a18c4020863f0c6e012c31580670c8a1fac08d82f307b20d1c26f863880cf18dc597819d0c710136020872f052a0132032c3b10f8d0136020872f009a044c39884610b7a1b143118064809b1c1c020872f08ba16ec292804d0d62229c1d487310c8a079406781ad00c61a6423d8906809b01043b1872e808f0aec16089a48083013422d8439008205e40008645008e10e40208179009a116c000807f0e621b14311894f00cb142c3b8806188320382020c04d00c2022c53780410e26247c3bd4041814a022c020806506820dc2032c06500c2029404580f5008206b4537871100e2019c12886d7031600840db82550836085c07e828f076a04cc1ba40658162011c0528041011629bc030860b0d7203d41a5806481630294020804713220192020c801014a116c045821903da01045378061039a011c07380f2814b022c0208a6f00c20734023804d08b619142f485eb0c720e2c03383f50c6209440db84210042106c07e80ff051e102c0528643075209dc0eb8694814b0d3423a82d30bbe29aa033c08b00c20eec17e8433020a28e4129816680c3062402081cd009a198c023808b0bb6195c0308661100226440e0406180820734030808a80cb069406a40478252011a02ec1df0161011e21c806506aa011c2ed8145009a017403381e50c4d019e09a82cc80bb01742ed806703ca0fd2033c14505a10196026845b087205e4000830d028a0b440f2864480bb051421040478082013422d8439077a07340bc83d3061901060238119023e019c25b8439018605e404587b9022a010422d8801031a1a5402e82570c720194313405d81ea28cc0e183db07d618e42f4862f0a1a14541a682490abe153c12781528083045421c80c302f2011c08f806701161ee402080f50c7226ac54f4041822a189c21c80c302f212dc023811f00ce20040da8233022a08ac05280d300ba01041de80dc822b10e40618179096e0464023811f00ce20040da808b0f72095c22d81ab035a1a54119822b132204cc0bd89c10cae0ef408a415390460b8209ac24304e209bc1a989c505e9047e21c80c302f2047c3dc8354823f013421c80c302f2046438984b70efe26e433141198442013436c80670872030c0bc845b0c6206ac34a808b0f72264436640678872030c0bc814f0115011e2368439018605e4023814506a9011e033811f0872030c0bc808b008e018640a8626808f10e40618179096e01341de837303760bf440a81d900c2046402384f0823f10e40618179011612dc3dc8067023e198438883bd037620bc1a686d704362802033c0670f7210e4061835502f1019e11084b700ce03d442c84b6823f0134398811380fe1912070c3ab150e0872061c04d08b6000406187650cc5036603883ee8187013422d8001061a1fec36c815308d502ee08f877a809b10e40708179026a013406c870502aa195406081590d9600840618963022618dc30386b701762b8406a40bb8176070a089c0d902aa03d432a40c3887203840bc845b00ea0dac0db8159084e0acc23440bb88f614343a3876b0a66174c05d895f01861ffc3a2836906fe0c7c18e8381078a22044c540d994de10e4070817908b601d4089843901c205e40ac845b0032089c033c6cd00e20414033877a8167245406c827a809b04d40268a6f016606f41028492809b013421c80e102f2116c4e08018809b056409a81b7084201341b5830107e60fe4565423187aa1d5a0acc43901c205e41dd845b02b211aa0aac43901c2135c0bc4135826a03840aa8117039d055621c80e1088205e209ac46d029e10e4070817908b612dc0aa8018825304a440c40e181c204d43c08189944e022a09ac189096208340228017026a08c41548453077a06dc0708318846312c4022820d002e04d407082310c9e07341de8115096d08c62588045041a005c08b89c107fe08c209ac3bb06b5038612b83ff04a20b6c08b822701c1037606e813485b71dfc12b825101c2195c124807105b6134a1ffca6f011508c607084ab04a102ce13c80b28233046411843fd81da19721fdc28907390fde1888a9c87eb13e4318418b8e2226e436b4153836e29bc4dc87128087062c021412d82a604b2144c153051107b60a981ec87d3054c577403d807a010a1f3c9fd0085000e00180428107020c021429f853e010a1eec487008505460a88042879321e402143a98fc6010a09bc1370085056e0ad8042874b1d3c021439d94ea010a024c04900850e6e4be804286f722ac021405580aa010a1b8c91700850d464388042805f00bc02141418282010a0d1c1a300850c461fb804284c3054c20241fb83f6010a0d7c1af0085037e06f8042806300c402141f587fe010a0b0c161008507be1fa804283c30ff402141d587f6010a07cc0f9008506c60d88042836706cc02141ad83ea010a0cac1ef0085019e033850c825f0c9400a40ed8c7e1c0413086170d7e05c439381e103d607540d687990e522c440218311013b117c287812f0b8e16f407685170ee213140ca809c84c3078440a86930e5205c43938261062307940ff842d0e19098623d81710e4e1afc30b844683c3) (ReplayFast.packedGroup 6 0x2a602082d10e05028e1248254804f0104381809b00960a7409c842f05f20a14053802700b7033400240278082045c04d804b0026009c05182f700b5028e07a825304ca08ec3aa405f8082026c025829700be1c0c16081390495017e020809b0096101c36a870303be043c38786ad13720062003c04101461c0c02f82d9000e229c1b840a3800e2054002400780be028c1db81d500820b64003804b058e026a051c0410145017e02f831500820fcc1db80a280bf0c54002819703f22a52003c05f01560fe41eb80ad0152001c1a284b2815b02ac1fc805f066502ae02f83588153017c02082050166028a02fc42300be12ba051c70300761a8a02fc3f3076e108c19c80410532028c4278451064e03ec009805f030205dc12a8253071e0a3413240a387e60a6c249409d93b613ea04dc0010d59025632f807f80820ff2039c4310095019e5568004803b0a7c00e8333092d013655d800480970134397870700ce012c17e82f10e260944039807f0e62020e00281f107f501fe038891f009a1cbc02080e30e561b1431181c300fe072428d8771142e28ac4ef818280ff013439780410d8a188c07e80d7051e12ec12a84f5086a03d40b1810c80e71c1c026872f00960bc4389807100ce010439582fd0db20ab436286230492023452582af0a42165c2eb858b0212042c4bc80730e62158425f838d07720e4c04f831f08ae2822039c04d0e5e01041f480a30009012e026872f00960864039811711ed01ce33180670096013439780410e561b143118469050613dc55c80710492292c039809b055e04241c6404b8e0e1ac4026872f08da0734331807f00961cc203fc3fb0009019e383807f009a1cbc0a280410e56188c23480830cc62ae4442839505e61c4c1f8875701de019c00b869881071c1c025807f809a1cbc0a284690e620edc020872b00fe198c1e08a9913960dea03fc48d0e61018e0d6800480970134025872e80070734001404d88be171c28b81c301ea198c383804d013a018c0028095027226ec041404d809a1cac031807e813b01340a3872a80c7013439586c50c4600140548731013a018c465869881530014026872b01521cec14440a98e0e001422f85bd0fda07ec3cc830f010501260248004814707ec24b8495062210ea04ac0f703f605cc07280a900620f2404b80950346028a054ca65010501fe39886c508be09b400283c301ee2b8a036c1e50009019e12483e10e8a11ec23785cd047a1dac2aa89790711012e020890c808b033c002401d84460f9a00bc1a5000b019c32084650b8e145c58780170c7e01fc025862b0162063403386410c6e001410480450c8a07fc31c82bb020611d41988642800b02c4002801c808b019c32080170c7e02c403f804b0c56045c23285c30aba16ec3d085190b8e086431b862f0bd2082400a8645009e07fc036830b149e04bc0e281c70c7201ac1678631055a01141f18385020e0ee200ec07f002e18fc025862b031a078a002c0a9000a019c320863703fe18e415d80e8800b005c31f807f009618ac033864108ca16f43b8862f0bd2007432281650c860f8449a83a1000901d60b68212803b02a400b863f00fe012c315811700ce190423285c30aba17142a785bb0ed614642e382190c6e17a424f81ff00da02b431c82eb05ce091c17789fb0c620ab40a3801d008a0f541f0864309ca0e92022c2c5033e110a00bc0670c8211942e3851700fe01142f4862f00ce190400b81a10c89005e033864108ca16ec00b891d0c71011631b8643008a085c03a404580fe019c32084650b8e145c3c5829e802f019c32084650b761464061862710c609cc56980dd00fe034c061862700ce190423285bb0a320824315886304e62b4c1068017008a16f43b882b9118e114405583d50e8a190a069c0670c82030c31384650b761dac21882a30961030e061806705221902061c63700d6030c06984b505ce0bac15f827281a701fc03580c3119206ec1b1863501a609cc1d68a9681a7019c320806b01860d9423285bb0a3218bc2588429064a004a061c07f037618dc022804f01860d8c25680d901c2077c06982e881c301fc0dd83ad152e037612a863481b30efc1ad40d380ce190423285bb0a32071407e86370c5e0bbc15980590691030e17382eb05de077c1b540b180ce229c32040ab89260fcc0e540a5872e124414083208117277c070407f8c5a019c320862f0bd2026203ac78b06e1019e03a846d00ce18c417e863680cf019c2f580670c4e010431f80750c5e17a40108637029e1ee427c838b0116106a03ac07500fe18da045c02101fe13142a2808b09ce26040ae839101b20932045c0ff098a15141568021099a13cc3ad889110ca097c4a4819b049a08f41c88389125d01fe0338627086618c401080410c7e18bc3bd850d0a261464266889103360d9a03ac07f00ce189c020863f039e01d40458643092e279c22486350a760a7a045c0670c4e0104462863e80eb019c0e780670c4e010431f81f700e901fe322807f008218fc20880670efa189a03fc63708b61914000862d00ce189c020863f086618c401085eb00fe190c045833d0085022e0338627008218fc0a281731532022c0c7878d0a0222b2045c351062207d431a407f80ce189c020863f0c5e17a423a83e100fe0514045851b09fa02aa045c7ed0ee2)))) (q (q (ReplayFast.packedGroup 6 0x59c39483e5031e14ec21988750dad059e036814507da273a0b2c70502bf0fc409bc137007a0114031815f03a605440b4823282bf00f4022806300da051417d82f5020601540b38164826f00f4031804502be04dc382415f808206d446141378e020f845198654809b134c28d89410ca900f6005803c807303841d68452806f00e401b403d85aa00f43578137014900f6052806d00de0134355803d08ba16ec28c815f09a61a920bdc0e107b9013603783e108be16f43b88745009905264e583fc818f0c444a9405b81c6052201ec06d085e0a7409c80c700b60be400980b301ca050c01e81e1127d05e6005806e828f051c1fe4137826a0cc207fc9cb00fd01be03786ac806f00dc07f80128203040409b411d823a01ca0bbc1cd037d044e089819282e307340a7416d856202fc0ee8377097905ae06580c5006e004a0b4c0fd00a9059e03682b5054a26920b2c141045d00a601482f481d3004c074810c80630464018809682bf0aec054835313490576065801282b703440dc414b809605dc23640ff81fe00e404081e28227040c0874073828201ca07cc0f902ad01464c28a8707060e142b68af700a226cc1ab40b188be171c28b81c301ee117c2dd86c30c3e044c058413f80da0aec0228b5b012d044e3d085250295026600081130c3e1b0c04c408d85760232089c033000208640898201114e075409a8494822700040a380aa81bb10440cc4029825200a4228831302260372094c129027d0526054804a828303f407d8012827f0a4c155412b80821c0a08ec2f706b5042e35580070d5d024e15d80a905cd020e017809280df2b3408e806f027e020a07cc3d102c1020e325817901062314357406f82f2020c357814902f2029434e81df146e1a94525810b00e2020c357811d0d3617dc3e589cb01f22264234846d025601bc036815d04860a1c0ad82f905ea0504081805b0025057608e82cd014901be12483e1055a0abc03785610f6e096c1bf840d047a0e0208ec0a505e21a940388179014a051417e869d055a020c35782f10d4a17dc0ae83e1023a0fc4269851f0a421574274857d08860fbc0cf80b91589047605282fd0d3a00840bc80830d5e0f840a2869b0bee03d4204843709c613f403d811d01720e420aec1c702ba05e4052814505fa1a74156851f0aba05a20aec0830d5e0f840bc406f80de02e41a781e882b310440f985e70bc6148c2a688bf038d023613389a48107020c325817901e204d40ac4083814a0bcc352808d01060512046c0a505e61a940ae869d02f21a6c2fb8a9909ee134c48e85210b06023429e82e3076d057617e813e82b3029424b83f7092905562e685d90a2e00ea0a9c40b0095050e0f7803c826f0394086408f81ca004a002c08f0009024e049800481230244002413583f60012063c0c7000904ce0cb8004825f08dc002412985da0012062c0c5000900be01780048197032c002412386820012090c1eb0009047e0fc8004806300c40024119867e001208ac343000902160428004810302040024113893e0db2025c4af0095043e259804a821b12c40254107896a012a081c29900950406107804a81ff084402540fd841a012a07dc20b009503ce1b1804a81d30ecc02540e78412012a072c4290095038e211804a81c309cc02540dd895a012a011c2350045036e23a84a481b303b410340d790a20002069c1a70149033e02082d6819b010456a40c186aa0292056c04102e1029601986a2803f1e74503401982d623ea005c00b0002012c00c801f0a261dea00fc00b0002012c00c80a5003e00cc1db83d5015a1d6c47540bd8daa0104369401f803e0296060800b0002012c27f8018803f02f400580010096006408b80330432029400f800b0002012c00c88c50e4d007e005801e8187186c0208616803f086400f40bd80161cb400080410e52012c00c89450432002c000804b0032045c052803281670a5c025400b914e002c0568005024602b400586c30c3e11842e38517038603bc05e40b182460012056c03301570e7400240a5839e053a043c6c100821afa01dc7a10a4a119a01bc037009500e60ca8004806700cc01d870300820c1a01bc143103500ce043804b00761c0c02087010032231438281370009003e23d89588017085400584610b8e145c3c585bb12b211ec2b98682801711842de8771130a171c28b87ed0b761dac2af8219038602ac22b847508f2012c05280ef07d60f841b082010016003c01980370072003419582df01b502ae4c2874109160fac0e840a9850a012a04bc0970009028e00281ad0121017e00281a50d2900ae1978004804f0cb4002401f80821c0c03680410d5a026c02580190e06017c0158027003e1dea013c04106720aec1a988fe803f0104356809b0096006402f80270daa008428a854f00561c3c00280a305fe031c00f40a380820a9c137825d014623fa00fc0410d5a026c0258019004e1b5428984cd003e00ac36082ff016a02b2015c0410d5a026c0258019004e1b54010811701ea0a6400280a9056e0af405580130ef6144c266812104c605fc017802a815b008407a8513099a04840c2811d0a2a13a403d8387015a040413940ab80821ab404d804b003210a405540ad8042145428984e9099a1d6c03d801f04c60e1c0af803c8157008407a81c30a26133413182310079) (ReplayFast.packedGroup 6 0x160c597898a803b0ab41f0800508ea007201cc703006601bc0e686cb0fa2001459786fa80571c14019806f00120a7c0698115005500de1f086ed000900d628c84d305ca1a9200ec4110f49006e0d48111029a0ebc0be40099396002200cc04500da10ba004c8a70011003e0608702801302ec00483f1014d00260028001079601a41fe40058096022401e801d000a11842e38517001e1dec230807300120ff2007c01d00960014044803d001e2b0400e804b000a00f4044800f08c200262dd851910ba086423085bd07c21fb458585c30aba17142be85c7099e16ec28c80750e7a03bc00c8035013e02e44c0827513fe002405040198a32015c00c80bf0562014c165807a80330d7c0e3400f88b6003c08b81d2801f11842e2857d0b7a1dc42e385170b7614641fe885d001e006405a80c5019608a400980e5020e0d1c1bc82a70196031400980e5036a11440f081430452041c047868901e6059a00cc1b500c608bc07381410c921a0c027802f038e016401c82a70099003e0078060800b00140258089007a0064122801a804f0f8407a87ee80371a5403580368033030c043800501ea012c00e81c30a1a145428987470a3213a42be84cd0ba628b44c28a870706166c434837d017e006c0288890800b022401e806300960064002869501ce01ac116400580e60ff41f08063000a08b40628055045500160318141007e00bc065807d0009006601380190d2a022402485b10112012401e81cd0fbd006602583e10e8a173428c885d009600741f087450bb2145c0e180ef0b9a003c25d85d70afa17542ae85250a3211ec01e80890432166c03a805706fa00640b64027811200f4031807f07fa025402d81b500c60504114802f0e0601dc013811911fe03340718a8f02c101de017809680e7018c0da809280d7018c0b5403781ce018c11781b3006d012e04e88b1007a022406380d10cc206bc04e801d00c6024c059804b0e5201ac06280cb045203a2035c45f0b761464031845b02a205045a281c7005e01ac16786d7055a013603b804d012d012e33081af00c6028c070803902f6023c12b828b073601cc16182a10152012a059c06308b61b0c30f84630b7614640648151016a0314065801302c6166c05987290a1e118c2e2857d0b7a1fb407784c5097e0e342b582b103fa15e41e380b7064502ce031846308b616ec28c86c3019d027606380d1007a1cb400e80890166029c361807908661b5c010809d0e2201c420d81911282138a04ec0c701a21cb4053803d011202cc03c843316ad01e607a810501b228e403c80eb0ee60bc404e40d98a36147c3f684cd0a9a08fc1cc40d18112010c01e40cf8192016e0a880c50196016a064c325028100ae015896e818f1c14044803d00cf018c14f89e700ce125a059c0630cc21cb40d781cd012502b6114810303b5029e39680410e51028e07086610dae06ec08e4073819601ca044c0890331024e115823301960502044c8a71382022407f8164811f039c0908101045e043c053815c811300f40a480698256047c067405b811e043201ec03d114e05e201ec03d01560292026c31b0af100f6005801d00de117c2de87710b8e145c357869b0bee0182016c1f5018d009604288fe803b00f4012801d009a047c0ad814100590136012803d00b6013418b8007028e1e1c18b404d807a009402d8317000e01a400e814f066a013437d405b807a007402d802d805a043202dc03d004a0504068801d046606cc02d800700d200f445381b280d3197c078872680b700740128007092e052c02d8494803b0074034810e80b7279c02d40698166009400e810d00d200f408f802480d3125c111817480b70f34130401d803a00f40128007044a04b400389cb01b1007601e8025044a0072014c1af026d009601e802501ee00a40ff871108c616ec28c8093038d00a639681710e09009601280f7007a044c1f88136804b0fc4056803d0282034407b80fd032603ec07380a300c600bc01280290552016c17f812901bd00a601e80f7014603f40a080ad00c6056c068819301da0f8422f85c30aba00a41538153087900a601782ff00d204bc093816102ae0f442004025832600bc068845b01120aa4012802905fe01b41814089805e018c0c980ed07c2117c2de87710192122418d8083011209e42ee80de819311ec0ff868c815b00f40a080f7015a056c1f88062815b00f407b82250166050406880fd0326039c1f8802f01520a6c0978069024e03e413d40a9873e020a016c22d0456032401640a38152028c08740a981ee00f405180a9028202b4387815f02b609fc031415f81ce1a5423d814101a20894269851b0a4e1c0c0ed806d020701f404840ad81521c0c15d806d067502a608781cd0282056c19a817104fa018a051c3f1007a03dc0518103032604da051c03d014603dc13f80a902bd028e01e814101a2039c34a80a9068e03dc0af80ad0d82186c26980710a3614842b282dd0592142c05183cf038502b607386950282034405683e10146107a0afc70f02e21bea051c47b0a4e1dc40ed848f00fa0c6c05140f781ee057c330803d02d2043c3618141009e118c2dd851906cd024e03580930e0905a6054813082cf134c3464137808a018c11740f7826e03dc0b2c3f10e5903de0b28137008203dc0b386610c0a1d5a0b3c04101ee)) (q (ReplayFast.packedGroup 5 0x1c0c019806f00820044006865500061a2c3a285cd0bb2145c011400d800e002c38188c50181002e002800700161c1435b86070341002e00380090266034a003c005000e002c0004007800e002c0068019002609ac393400d800e002c00980bd0042021c07a8005001a070c42c850d0a261d1c3d084cd0ba60f7c44840158012005a009c007118a0036004800b002601040068007002a01e423940158012002c00f8012801b1ca418b817313da02ba005c8b1000f0014003800d0016006c325400b800e003400480150cc20f8400280250272002c32f8473082205bc03688a2804b0034005865f003f0514036804508e1005618b817313da00b424c400d800a00540068001800201ba006c00d000e007c00283e10272117c3cf80dd02dd007e0068015000a026435781730272002422f85bd0fda04d424d83d5060a0b8a00ac00d000e0024002817700161b0430d801307c2005c34a81550e89004e009872c8017001c0058014801b001c002800d003704ec04c400d800e0024006801b00de004c002872d0dae073408d87b90e22173c5a2401b801a0054357800508ba16ec01281730d3a00140038009074a0234352801f0331005600280090162004e18b8330801b00340378009000e001450285cd0bb21dac28b80230006063436a806d008a025c018813f012200bc3878085010200540098a07003623fa011c51910ba1e84292800500121a545a6821e801b001c005ca0d0009001e0038095007217b4326803c800f00e4002807f000e026c00483fd0362002c12b829d077e00340118198801b00345664023800a117c2de87710fda16ec3d0847501ae036c2058417089e0f54244839706120a04011400d8d36001422f85bb0ed600340d0400b800a001c03f809b0056117c2dd800b005100ae0158198805324743524025806a1a02003c3fd007201fc0038019018600240d8800508ea02f402583ad009200fc387806d0052011411984d30a36149c056869504aa0054041813d004900fe1d68009057600fc02380cd11fe0ec41ee404b83be012c1ae870e8097001423a80710492292c22c810909a6247428f85830a9a0e8c20b82688093002403140078072001c1fe403d83420012003c45f0b76171c28b87a10a4a14640028007001221740f3806d0052011410f85c903fe0d1c17d82ff05760aa400a868c80730ff4003807f000a02640858661000e1cb400c803902620eb400482bb007e011c01e839b00c900fe12c826f065100f6003804712e900e6003872d026200ae15d805c803b1954381807f000a00ac35b860707c211d401c82ad003a0e9c18e831f0d92103c1b789df0732) (q (ReplayFast.packedGroup 3 0x1411a86c303ce0f84594400d80061adc11a8009000a0034091845d0b7616f43f6839707aa0e945a6400d80061b0c00284750006001e11c88d28007001c001800b801602c4002400b88be16ec28c885d0079000e0018005001e002c39680a71202005406a89910e220bc40ac400b80060014004800b033200dc03f80c315ae1a541a58241063a061c01d85cd0115002e007800b0e5a029c03c81988017000c002800901ea002c061800c80170914005400f80061c14007801d07c2009c0928a1f0a360d9a006c34b0017002402f40078012019a001c009000e00cc005806f00061c14069829f066d000e00380090016) (ReplayFast.packedGroup 1 0x6001400080090d36026423a80068013000c05280090156002a001c00900061adc00680870086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287683 : (runProg 6 (evenMask 217) (s2287683,get4 s2287683 0) p2287683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h10 h12 h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h64 h66 h73 h113 h128
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u12 (R u10 Z443 10) 12) 26)
  have u14 := (R u26 (R u12 (R u10 Z452 10) 12) 26)
  have u2 := (R u26 (R u12 (R u10 Z454 10) 12) 26)
  have u42 := (R u26 (R u12 (R u10 Z456 10) 12) 26)
  have u76 := (R u12 Z546 12)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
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
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2287683 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R Z1549 u90 90),(R Z2800 u114 114),Z3918⟩,⟨Z628,(R u37 Z1910 37),(R u57 Z3118 57),Z4050⟩,⟨Z921,(R Z2271 u76 76),Z3512,(R Z4136 u42 42)⟩,⟨Z1184,Z2466,Z3764,Z1184⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1631 u28 28) u31 31) u64 64),Z2833,Z3936⟩,⟨(R Z728 u31 31),(R u101 (R u71 Z1997 71) 101),Z3225,Z4069⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2351 u14 14) u42 42),Z3578,Z4159⟩,⟨Z1205,Z2594,Z3825,Z1205⟩⟩,⟨⟨(R u71 Z321 71),Z1749,(R (R Z2884 u52 52) u64 64),(R Z3977 u14 14)⟩,⟨(R u12 Z777 12),Z2057,Z3324,Z4097⟩,⟨Z1050,Z2374,Z3635,Z1050⟩,⟨Z1233,Z2693,Z3861,Z1233⟩⟩,⟨⟨(R u71 Z367 71),Z1847,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3997⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z2195 u44 44) u59 59),Z3432,Z4117⟩,⟨Z1128,Z2418,Z3718,Z1128⟩,⟨(R (R Z1495 u89 89) u125 125),(R u50 Z2764 50),Z3883,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1583,(R Z2805 u114 114),(R Z3922 u42 42)⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),Z4055⟩,⟨(R u27 Z932 27),(R u37 Z2278 37),Z3524,Z4140⟩,⟨Z1191,(R Z2485 u128 128),Z3780,Z1191⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),Z1638,Z2841,(R Z3961 u14 14)⟩,⟨(R u71 Z742 71),Z2022,(R (R (R Z3236 u31 31) u59 59) u64 64),Z4074⟩,⟨Z1011,Z2359,Z3593,Z4163⟩,⟨Z1213,(R (R Z2619 u52 52) u59 59),Z3829,Z1213⟩⟩,⟨⟨(R u71 Z331 71),Z1773,Z2904,Z3983⟩,⟨Z794,(R u57 Z2076 57),Z3331,Z4104⟩,⟨Z1058,Z2383,Z3653,Z1058⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R u37 Z2714 37),Z3866,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨Z386,Z1868,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4003⟩,⟨(R u26 Z866 26),(R (R Z2220 u105 105) u123 123),Z3437,Z4123⟩,⟨(R u7 Z1139 7),Z2432,Z3746,(R u7 Z1139 7)⟩,⟨Z1528,Z2768,(R Z3897 u14 14),Z1528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1595,Z2811,Z3926⟩,⟨(R Z701 u74 74),(R u101 Z1938 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4060⟩,⟨Z950,(R u37 Z2294 37),Z3566,Z4145⟩,⟨Z1196,(R u121 (R u113 Z2529 113) 121),Z3786,Z1196⟩⟩,⟨⟨Z293,(R Z1657 u128 128),Z2850,(R Z3968 u14 14)⟩,⟨(R u71 Z749 71),Z2031,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4078⟩,⟨Z1019,Z2366,Z3615,Z4167⟩,⟨Z1221,Z2679,Z3835,Z1221⟩⟩,⟨⟨(R u7 Z340 7),(R Z1813 u97 97),(R Z2909 u128 128),Z3988⟩,⟨Z804,(R (R (R Z2166 u74 74) u105 105) u122 122),Z3352,Z4109⟩,⟨(R Z1075 u69 69),Z2392,Z3660,(R Z1075 u69 69)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R u101 Z2736 101),Z3875,(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),(R u101 Z1891 101),(R (R Z3103 u123 123) u128 128),(R Z4008 u42 42)⟩,⟨(R u26 Z875 26),Z2252,Z3449,Z4127⟩,⟨(R u71 Z1165 71),Z2439,Z3754,(R u71 Z1165 71)⟩,⟨Z1535,Z2773,Z3901,Z1535⟩⟩⟩,⟨⟨⟨Z141,Z1606,Z2821,Z3932⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1971 7) 37),(R (R Z3208 u125 125) u128 128),Z4064⟩,⟨Z971,(R (R Z2325 u105 105) u125 125),Z3572,Z4150⟩,⟨Z1200,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3792,Z1200⟩⟩,⟨⟨(R u7 Z312 7),(R u37 (R u1 Z1677 1) 37),Z2859,(R Z3972 u14 14)⟩,⟨(R u12 Z765 12),Z2053,Z3318,Z4087⟩,⟨Z1023,Z2370,Z3619,Z1023⟩,⟨Z1225,Z2683,Z3854,Z1225⟩⟩,⟨⟨Z360,Z1822,(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),Z3992⟩,⟨(R u1 Z817 1),Z2185,Z3386,Z4113⟩,⟨Z1124,Z2408,Z3666,Z1124⟩,⟨(R (R (R Z1469 u25 25) u30 30) u31 31),Z2755,Z3879,(R (R (R Z1469 u25 25) u30 30) u31 31)⟩⟩,⟨⟨(R u12 (R u10 Z548 10) 12),(R u101 Z1901 101),(R u57 Z3111 57),Z4013⟩,⟨Z891,Z2260,Z3506,Z4131⟩,⟨(R u71 Z1174 71),(R (R Z2460 u44 44) u64 64),Z3760,(R u71 Z1174 71)⟩,⟨Z1542,Z2793,Z3910,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1551 u90 90),(R Z2801 u114 114),Z3919⟩,⟨Z629,(R u37 Z1911 37),(R u57 Z3124 57),Z4051⟩,⟨(R u27 Z922 27),(R Z2273 u76 76),Z3514,(R Z4137 u42 42)⟩,⟨Z1186,Z2468,Z3775,Z1186⟩⟩,⟨⟨(R Z164 u2 2),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2834,Z3937⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1999 71) 101),(R (R Z3232 u59 59) u64 64),(R Z4070 u42 42)⟩,⟨Z998,(R (R Z2354 u14 14) u42 42),Z3579,Z4160⟩,⟨Z1209,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3826,Z1209⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z2885 u52 52) u64 64),(R Z3978 u14 14)⟩,⟨Z778,Z2059,Z3325,Z4099⟩,⟨Z1051,Z2375,Z3645,Z1051⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z2697 u114 114),Z3862,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z368 71),Z1865,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3998⟩,⟨(R u113 (R u65 Z856 65) 113),Z2201,Z3433,Z4118⟩,⟨Z1129,Z2420,Z3719,Z1129⟩,⟨(R (R Z1496 u89 89) u125 125),(R u50 Z2765 50),Z3884,(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1588,Z2806,Z3923⟩,⟨Z680,(R u101 Z1934 101),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4056 u42 42)⟩,⟨(R u27 Z935 27),(R u37 Z2281 37),Z3545,Z4142⟩,⟨Z1193,(R Z2486 u128 128),Z3782,Z1193⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1654 u128 128),Z2843,(R Z3964 u14 14)⟩,⟨(R u71 Z745 71),Z2025,(R (R Z3237 u31 31) u59 59),Z4075⟩,⟨Z1014,Z2361,Z3596,Z4164⟩,⟨Z1215,(R u113 Z2632 113),Z3830,Z1215⟩⟩,⟨⟨(R u71 Z332 71),Z1787,(R Z2906 u128 128),Z3984⟩,⟨Z798,(R (R Z2086 u9 9) u42 42),Z3333,(R Z4105 u42 42)⟩,⟨Z1060,Z2385,Z3654,Z1060⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R u37 Z2716 37),Z3868,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z493,Z1869,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4005⟩,⟨(R u50 Z868 50),(R (R Z2222 u105 105) u123 123),Z3439,Z4124⟩,⟨(R u7 Z1145 7),Z2433,Z3749,(R u7 Z1145 7)⟩,⟨Z1529,(R u50 Z2770 50),(R Z3898 u14 14),Z1529⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1600 u91 91),Z2813,Z3929⟩,⟨Z702,(R u101 Z1939 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4061⟩,⟨(R Z964 u91 91),(R u101 Z2304 101),Z3568,Z4146⟩,⟨Z1197,(R u121 (R u113 Z2532 113) 121),Z3787,Z1197⟩⟩,⟨⟨(R u7 Z303 7),(R Z1658 u128 128),Z2855,(R Z3969 u14 14)⟩,⟨(R u71 Z751 71),Z2049,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4079⟩,⟨Z1020,Z2367,Z3616,Z1020⟩,⟨Z1222,Z2680,Z3837,Z1222⟩⟩,⟨⟨(R u7 Z341 7),(R Z1814 u97 97),(R Z2910 u128 128),Z3989⟩,⟨(R Z806 u76 76),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3382,Z4110⟩,⟨Z1076,Z2394,Z3661,Z1076⟩,⟨(R (R (R Z1444 u76 76) u90 90) u91 91),(R u113 (R u101 Z2738 101) 113),Z3876,(R (R (R Z1444 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R u27 Z512 27),(R u101 Z1892 101),(R (R Z3104 u122 122) u128 128),Z4009⟩,⟨(R u50 Z877 50),Z2254,Z3467,Z4128⟩,⟨(R u71 Z1169 71),(R (R Z2456 u44 44) u64 64),Z3756,(R u71 Z1169 71)⟩,⟨Z1536,Z2781,Z3902,Z1536⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R (R Z1627 u28 28) u30 30) u31 31),Z2824,Z3933⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z4065⟩,⟨(R (R Z992 u28 28) u52 52),Z2329,Z3574,Z4151⟩,⟨Z1201,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3820,Z1201⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1712,Z2863,(R Z3973 u14 14)⟩,⟨Z768,Z2054,Z3319,Z4089⟩,⟨Z1028,Z2371,Z3620,Z1028⟩,⟨Z1226,Z2690,Z3858,Z1226⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1839 u44 44) u52 52),Z3052,Z3994⟩,⟨(R u1 Z823 1),(R (R Z2191 u44 44) u59 59),Z3388,(R Z4114 u42 42)⟩,⟨Z1125,Z2409,Z3670,Z1125⟩,⟨(R (R (R Z1470 u25 25) u30 30) u31 31),(R u50 Z2758 50),Z3880,(R (R (R Z1470 u25 25) u30 30) u31 31)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3112 57),Z4014⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),Z2261,Z3508,(R Z4132 u42 42)⟩,⟨(R u71 Z1175 71),(R (R Z2461 u44 44) u64 64),Z3761,(R u71 Z1175 71)⟩,⟨Z1546,Z2794,Z3913,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1581,(R Z2802 u114 114),Z3920⟩,⟨Z635,(R u37 Z1913 37),Z3158,Z4053⟩,⟨(R u27 Z926 27),(R Z2274 u76 76),Z3515,(R Z4138 u42 42)⟩,⟨Z1187,(R Z2482 u128 128),Z3776,Z1187⟩⟩,⟨⟨Z186,Z1633,Z2837,Z3938⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4071⟩,⟨Z1001,Z2356,Z3589,Z4161⟩,⟨Z1210,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3827,Z1210⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2886,(R Z3979 u14 14)⟩,⟨Z787,Z2060,Z3327,Z4101⟩,⟨Z1053,Z2377,Z3651,Z1053⟩,⟨(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),(R u37 Z2703 37),Z3863,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u71 Z369 71),Z1866,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4001⟩,⟨Z864,(R (R Z2217 u105 105) u123 123),Z3434,Z4119⟩,⟨(R u7 Z1132 7),Z2427,Z3722,(R u7 Z1132 7)⟩,⟨(R Z1497 u125 125),(R u50 Z2766 50),Z3885,(R Z1497 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1589,Z2807,Z3924⟩,⟨Z682,(R u101 Z1936 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4057⟩,⟨Z940,(R u37 Z2285 37),Z3563,Z4143⟩,⟨Z1194,(R Z2487 u128 128),Z3783,Z1194⟩⟩,⟨⟨Z247,(R Z1655 u128 128),Z2845,(R Z3965 u14 14)⟩,⟨(R u71 Z746 71),Z2028,Z3257,Z4076⟩,⟨Z1017,Z2362,Z3613,Z4165⟩,⟨Z1217,(R Z2645 u123 123),Z3832,Z1217⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1791,(R Z2907 u128 128),Z3985⟩,⟨Z799,(R (R Z2164 u105 105) u122 122),Z3335,Z4106⟩,⟨Z1064,Z2388,Z3656,Z1064⟩,⟨Z1438,(R u101 Z2729 101),Z3873,Z1438⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),(R u37 (R Z1888 u5 5) 37),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4006⟩,⟨(R u26 Z869 26),Z2250,Z3445,Z4125⟩,⟨(R u7 Z1148 7),Z2434,Z3752,(R u7 Z1148 7)⟩,⟨Z1530,(R u50 Z2771 50),Z3899,Z1530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1604 u91 91),Z2815,Z3930⟩,⟨(R Z703 u74 74),Z1958,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4062⟩,⟨(R Z969 u91 91),(R u101 Z2311 101),Z3569,Z4148⟩,⟨Z1198,(R u50 Z2560 50),Z3789,Z1198⟩⟩,⟨⟨(R u7 Z304 7),(R u37 (R u1 Z1666 1) 37),Z2856,(R Z3970 u14 14)⟩,⟨Z758,Z2051,(R (R Z3262 u123 123) u128 128),Z4082⟩,⟨Z1021,Z2368,Z3617,Z1021⟩,⟨Z1223,Z2681,Z3840,Z1223⟩⟩,⟨⟨(R u7 Z342 7),(R Z1817 u97 97),(R Z2911 u128 128),(R Z3990 u42 42)⟩,⟨Z811,(R (R (R Z2168 u74 74) u105 105) u122 122),Z3384,Z4111⟩,⟨Z1080,Z2401,Z3663,Z1080⟩,⟨Z1447,Z2753,Z3877,Z1447⟩⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R u101 Z1895 101),(R u57 Z3106 57),Z4010⟩,⟨(R u50 (R u26 Z879 26) 50),Z2255,Z3500,Z4129⟩,⟨(R u71 Z1171 71),(R (R Z2458 u44 44) u64 64),Z3758,(R u71 Z1171 71)⟩,⟨Z1540,Z2783,Z3908,Z1540⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z2829,Z3934⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u122 122) u128 128),Z4067⟩,⟨(R (R Z994 u28 28) u52 52),Z2332,Z3575,Z4152⟩,⟨Z1202,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3823,Z1202⟩⟩,⟨⟨(R u71 Z319 71),(R u50 Z1724 50),(R (R Z2880 u52 52) u64 64),(R Z3975 u14 14)⟩,⟨(R u12 Z775 12),Z2055,Z3321,Z4093⟩,⟨Z1032,Z2372,Z3632,Z1032⟩,⟨Z1227,Z2691,Z3859,Z1227⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3995⟩,⟨(R u65 Z840 65),(R (R Z2193 u44 44) u59 59),Z3390,(R Z4115 u42 42)⟩,⟨Z1126,Z2411,Z3701,Z1126⟩,⟨(R (R Z1472 u25 25) u30 30),(R u50 Z2760 50),Z3881,(R (R Z1472 u25 25) u30 30)⟩⟩,⟨⟨Z599,Z1905,(R u57 Z3116 57),Z4015⟩,⟨Z917,Z2263,Z3509,(R Z4133 u42 42)⟩,⟨Z1177,Z2462,Z3762,Z1177⟩,⟨(R Z1547 u90 90),Z2795,Z3915,(R Z1547 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z1582,(R Z2804 u114 114),(R Z3921 u42 42)⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1932 101),Z3166,Z4054⟩,⟨(R u27 Z928 27),Z2276,Z3519,(R Z4139 u42 42)⟩,⟨Z1189,(R Z2484 u128 128),Z3778,Z1189⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1634,Z2839,(R Z3960 u14 14)⟩,⟨(R u71 Z740 71),Z2011,(R (R (R Z3234 u31 31) u59 59) u64 64),Z4072⟩,⟨Z1010,Z2358,Z3591,Z4162⟩,⟨Z1212,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3828,Z1212⟩⟩,⟨⟨(R u71 Z330 71),Z1765,Z2888,Z3980⟩,⟨Z788,Z2061,Z3328,Z4103⟩,⟨Z1054,Z2382,Z3652,Z1054⟩,⟨(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),(R u37 Z2710 37),Z3864,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u71 Z370 71),Z1867,Z3098,Z4002⟩,⟨Z865,(R (R Z2219 u105 105) u123 123),Z3436,Z4122⟩,⟨(R u7 Z1135 7),Z2430,Z3724,(R u7 Z1135 7)⟩,⟨(R (R Z1498 u89 89) u125 125),Z2767,Z3886,(R (R Z1498 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1594,Z2808,Z3925⟩,⟨(R Z699 u74 74),(R u101 Z1937 101),(R (R Z3183 u30 30) u58 58),Z4058⟩,⟨Z947,(R u37 Z2291 37),Z3564,Z4144⟩,⟨Z1195,(R u121 (R u113 Z2525 113) 121),Z3784,Z1195⟩⟩,⟨⟨Z287,(R Z1656 u128 128),Z2847,(R Z3966 u14 14)⟩,⟨(R u71 Z748 71),Z2029,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4077⟩,⟨Z1018,Z2365,Z3614,Z4166⟩,⟨Z1219,Z2678,Z3833,Z1219⟩⟩,⟨⟨Z334,Z1799,Z2908,Z3987⟩,⟨Z800,(R (R Z2165 u74 74) u105 105),Z3339,Z4107⟩,⟨Z1067,Z2389,Z3658,Z1067⟩,⟨(R (R (R Z1441 u76 76) u90 90) u91 91),(R u113 (R u101 Z2732 101) 113),Z3874,(R (R (R Z1441 u76 76) u90 90) u91 91)⟩⟩,⟨⟨(R u12 Z500 12),(R u101 Z1889 101),(R (R Z3102 u122 122) u123 123),Z4007⟩,⟨(R u50 (R u26 Z873 26) 50),Z2251,Z3446,Z4126⟩,⟨(R u71 Z1163 71),Z2435,Z3753,(R u71 Z1163 71)⟩,⟨Z1534,(R u50 Z2772 50),Z3900,Z1534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1605 u91 91),Z2817,Z3931⟩,⟨(R Z704 u74 74),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4063⟩,⟨Z970,(R u101 Z2317 101),Z3570,Z4149⟩,⟨Z1199,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3791,Z1199⟩⟩,⟨⟨(R u7 Z311 7),(R u37 (R u1 Z1672 1) 37),Z2858,(R (R Z3971 u14 14) u42 42)⟩,⟨(R u12 Z764 12),Z2052,Z3317,(R Z4085 u42 42)⟩,⟨Z1022,Z2369,Z3618,Z1022⟩,⟨Z1224,Z2682,Z3841,Z1224⟩⟩,⟨⟨(R u7 Z344 7),Z1818,(R u57 Z2924 57),Z3991⟩,⟨(R u1 Z814 1),(R (R Z2169 u74 74) u122 122),Z3385,Z4112⟩,⟨Z1123,Z2406,Z3665,Z1123⟩,⟨(R (R (R Z1468 u25 25) u30 30) u31 31),(R u50 Z2754 50),Z3878,(R (R (R Z1468 u25 25) u30 30) u31 31)⟩⟩,⟨⟨(R u12 (R u10 Z547 10) 12),(R u101 Z1896 101),(R u57 Z3110 57),Z4012⟩,⟨(R u50 (R u26 Z882 26) 50),Z2257,Z3503,Z4130⟩,⟨(R u71 Z1172 71),(R Z2459 u64 64),Z3759,(R u71 Z1172 71)⟩,⟨Z1541,Z2788,Z3909,Z1541⟩⟩⟩,⟨⟨⟨Z160,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z2832,Z3935⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1988 71) 101),Z3211,Z4068⟩,⟨(R (R Z995 u28 28) u52 52),Z2343,Z3577,Z4158⟩,⟨Z1203,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3824,Z1203⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1734 u2 2) u42 42),(R (R Z2881 u52 52) u64 64),(R Z3976 u14 14)⟩,⟨(R u12 Z776 12),Z2056,Z3322,Z4095⟩,⟨(R Z1046 u5 5),Z2373,Z3633,(R Z1046 u5 5)⟩,⟨Z1228,Z2692,Z3860,Z1228⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3996⟩,⟨(R u65 Z843 65),(R (R Z2194 u44 44) u59 59),Z3397,Z4116⟩,⟨Z1127,Z2414,Z3716,Z1127⟩,⟨Z1487,Z2762,Z3882,Z1487⟩⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u14 14),(R u37 Z1907 37),(R u57 Z3117 57),Z4016⟩,⟨(R u27 Z919 27),Z2266,Z3510,(R Z4135 u42 42)⟩,⟨Z1182,Z2463,Z3763,Z1182⟩,⟨(R Z1548 u90 90),Z2799,Z3916,(R Z1548 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287683 ok2287683)
