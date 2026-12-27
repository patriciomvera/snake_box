import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2462697 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 131956831289446) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1126004373065261210) (lf 140202833862815) (lf 3408153)) (node (lf 10537345173) (lf 15369674949) (lf 1044962122311188646) (lf 3539287)) (node (lf 12819095703) (lf 62127843418185) (lf 140203773485287) (lf 3506559)) (node (lf 1351139265060569100) (lf 136904298930391) (lf 25502253148) (lf 117660629778496))) (node (node (lf 4899151881) (lf 12953575611) (lf 141302345490653) (lf 3408169)) (node (lf 14429659287) (lf 1477220814650114056) (lf 7449976939) (lf 3424613)) (node (lf 123705863954589) (lf 8855378520966094717072) (lf 132507192074449) (lf 17046683655)) (node (lf 16040452263) (lf 8265118743802991411352) (lf 1153061709118554302) (lf 13422420040))) (node (node (lf 1302673) (lf 35737953509409) (lf 7181492323) (lf 3440961)) (node (lf 972861642219094152) (lf 1794253) (lf 7584194661) (lf 3342703)) (node (lf 2617548835) (lf 1531274456545771588) (lf 1666396739890462770) (lf 12483526714)) (node (lf 132504104607889) (lf 53332555817045) (lf 1157564758318907584) (lf 15301640271))) (node (node (lf 10805715085) (lf 565315) (lf 1892455) (lf 3244363)) (node (lf 8117414157133615890572) (lf 15906513101) (lf 69826572574827) (lf 3506553)) (node (lf 1333096279248781348) (lf 12618104422856248672278) (lf 25233924152) (lf 109963645616186)) (node (lf 1556630) (lf 1826911) (lf 3195149) (lf 139652204838996)))) (node (node (node (node (lf 1351821) (lf 139654083887216) (lf 1351821) (lf 1351821)) (lf 12953559197) (lf 9371954918371161129118) (lf 3522841)) (node (lf 14295441557) (lf 98530627489893313900199942) (lf 136904835916005) (lf 3211615)) (node (lf 1318945) (lf 62127843385361) (lf 9372022478413690945710) (lf 12482723847)) (node (lf 7449485359) (lf 136903762043033) (lf 69826438225983) (lf 131954281152576))) (node (node (lf 110511187435657) (lf 17114341567) (lf 141302345441441) (lf 3522857)) (node (lf 18143619768341) (lf 8560262142083443769540) (lf 16040960235) (lf 3359079)) (node (lf 88521223381137) (lf 6107603027) (lf 9445818464107210014928) (lf 10201096216)) (node (lf 4362477615) (lf 9150593986187708924056) (lf 141304358969585) (lf 123158724870216))) (node (node (lf 1695903) (lf 1441187619047604256) (lf 15772475619) (lf 3547567)) (node (lf 1270064574955216914) (lf 1925339) (lf 925805) (lf 3457393)) (node (lf 6778298403) (lf 1531274456545656852) (lf 16779067602) (lf 1278031)) (node (lf 131954281685136) (lf 6510321741) (lf 3195139) (lf 16107044943))) (node (node (lf 14026940553) (lf 1613893) (lf 13208400242012121219110) (lf 3244369)) (node (lf 6375612447) (lf 8707854109071898083468) (lf 69826572574767) (lf 3375485)) (node (lf 1333096279248764936) (lf 119311441649815) (lf 17181909208) (lf 117660227125306)) (node (lf 8120705081) (lf 69825498701911) (lf 3211535) (lf 131955757547606)))) (node (node (node (lf 73735) (lf 35738356244511) (lf 53332690051105) (lf 3326235)) (node (lf 1745045) (lf 117661570236615) (lf 136904835915977) (lf 3408225)) (node (lf 35736342700049) (lf 101553901350691461298487312) (lf 1657386792662171728) (lf 1695751)) (node (lf 7449468967) (lf 136903762026697) (lf 1720444884026638398) (lf 14227767363))) (node (node (lf 112710479126669) (lf 17114325179) (lf 9445746397716005191840) (lf 3440941)) (node (lf 10330428900450345598996) (lf 8560262142083443769480) (lf 16040943787) (lf 3506535)) (node (lf 123705863938193) (lf 14430150867) (lf 9445818464106941382832) (lf 116558433779736)) (node (lf 401425) (lf 6241869851) (lf 141304358904001) (lf 136352864600136))) (node (node (lf 1140957193) (lf 141300197744829) (lf 1603336999258325028) (lf 3342663)) (node (lf 103914654638229) (lf 6241787981) (lf 893005) (lf 3359091)) (node (lf 6912532515) (lf 990910679573217428) (lf 8523800679) (lf 15033663584)) (node (lf 12617810068) (lf 123709890977949) (lf 3326211) (lf 17046683727))) (node (node (lf 7674638256168252833928) (lf 11953868503918762827842) (lf 131407277777063) (lf 3473749)) (node (lf 4228112407) (lf 778319) (lf 110621361578709332567638062) (lf 3473789)) (node (lf 7181131819) (lf 972895731106496662) (lf 17114816731) (lf 131953878499386)) (node (lf 1414164371814629418) (lf 52232909938719) (lf 3326223) (lf 126458870415456)))) (node (node (node (lf 1122313) (lf 69823216705583) (lf 1585320401457250336) (lf 3227943)) (node (lf 10256524826167014998022) (lf 44535120453701) (lf 136905372803273) (lf 3514795)) (node (lf 10625612834976808763408) (lf 123709085556881) (lf 1657386792661942320) (lf 15301640199)) (node (lf 16040468655) (lf 123709622395033) (lf 140204578824415) (lf 15435874371))) (node (node (lf 253959) (lf 1581121) (lf 1859683) (lf 3277119)) (node (lf 88520954929289) (lf 876623) (lf 7584194667) (lf 3211631)) (node (lf 123708011454617) (lf 1744981) (lf 974899) (lf 126454038577176)) (node (lf 7583834161) (lf 14967070931) (lf 141303956119745) (lf 14362001487))) (node (node (lf 5435957257) (lf 1153027620231151792) (lf 1062977070778040484) (lf 3457353)) (node (lf 121508719730837) (lf 7315628109) (lf 130307833233612) (lf 3408249)) (node (lf 15436464295) (lf 1761367) (lf 25233924214) (lf 16644276344)) (node (lf 12617810068) (lf 123709890863261) (lf 3482023) (lf 125358553464916))) (node (node (lf 1220629) (lf 125908377215173) (lf 127008828350631) (lf 3408215)) (node (lf 12819112095) (lf 1827023) (lf 140203907735787) (lf 3383707)) (node (lf 7315218469) (lf 119311441764553) (lf 25502253148) (lf 109964048269376)) (node (lf 11584834533905444192282) (lf 123710025195735) (lf 3227927) (lf 126459138850916))))) (node (node (node (node (node (lf 1220745) (lf 136354877866086) (lf 1220745) (lf 1220745)) (lf 1126004372998013082) (lf 140202699612375) (lf 3424537)) (node (lf 117108525703317) (lf 1026937276964864197) (lf 1071984270166769830) (lf 3490139)) (node (lf 14966579351) (lf 62128917192781) (lf 140203773452463) (lf 3539327)) (node (lf 1433647) (lf 123709622509721) (lf 2089087) (lf 123158187999296))) (node (node (lf 10268844169) (lf 140200686117051) (lf 123710025113761) (lf 3424553)) (node (lf 14429708439) (lf 1477224663142154248) (lf 7315742763) (lf 3457381)) (node (lf 106113677910169) (lf 8855446076609906966672) (lf 132507192074417) (lf 10470227992)) (node (lf 1450033) (lf 9150593986187843240088) (lf 1153061709118423230) (lf 13893173320))) (node (node (lf 1433745) (lf 11806208975238511067168) (lf 6913024035) (lf 3473729)) (node (lf 972865490711134344) (lf 1925325) (lf 62129722662989) (lf 3375473)) (node (lf 6644129827) (lf 1531274456545771540) (lf 2056419) (lf 12886179904)) (node (lf 105564995960976) (lf 6510321755) (lf 1157561459784024256) (lf 15302516836))) (node (node (lf 11879456909) (lf 581699) (lf 61029808365639) (lf 3260747)) (node (lf 2214846491) (lf 14832738501) (lf 62129856929839) (lf 3539321)) (node (lf 1333091880531165192) (lf 12618104419007622332438) (lf 141303956185305) (lf 12482895930)) (node (lf 1360022) (lf 53332690034775) (lf 3244301) (lf 123159664394326)))) (node (node (node (node (lf 1351829) (lf 139654620758136) (lf 1351829) (lf 1351829)) (lf 105565801365660) (lf 9371950412022486253726) (lf 3195163)) (node (lf 1286293) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3318163)) (node (lf 35736342749209) (lf 62128917192721) (lf 1974385) (lf 12885426183)) (node (lf 4228243499) (lf 123709622493385) (lf 1720444884563640414) (lf 136352327729216))) (node (node (lf 1155085) (lf 140200686117039) (lf 141302345375905) (lf 3195179)) (node (lf 18143619768329) (lf 7969930299079227113608) (lf 15906726115) (lf 3408231)) (node (lf 106113677893785) (lf 5704933395) (lf 9445818464107210014896) (lf 109961363914776)) (node (lf 7583703087) (lf 1794139) (lf 141304358969569) (lf 125357748158536))) (node (node (lf 1695919) (lf 11806208975238511067168) (lf 1876069) (lf 3178821)) (node (lf 102815008792731) (lf 128657491869900) (lf 7315693645) (lf 3482023)) (node (lf 827429) (lf 121510599237843) (lf 8523817079) (lf 1695900)) (node (lf 3959840803) (lf 6241820749) (lf 3227907) (lf 16107823216))) (node (node (lf 11879587985) (lf 46734412161093) (lf 13208400238163494748198) (lf 3375445)) (node (lf 2080595991) (lf 1695823) (lf 69826438324327) (lf 3391869)) (node (lf 1400875) (lf 118211661586583) (lf 16712007896) (lf 123157785346106)) (node (lf 66524816023577) (lf 53332690001951) (lf 3244303) (lf 136353804124246)))) (node (node (node (lf 188423) (lf 69823350956091) (lf 53332555735073) (lf 3178785)) (node (lf 1237015) (lf 126457663258823) (lf 136905372803301) (lf 3440993)) (node (lf 53328528744465) (lf 132505178579145) (lf 1657386792662171696) (lf 14227767303)) (node (lf 7449600047) (lf 119311307448473) (lf 141304358985967) (lf 14362001475))) (node (node (lf 139271) (lf 17114325167) (lf 9445746397716005126304) (lf 3457325)) (node (lf 10330428896601853558792) (lf 8560262142083443753096) (lf 9224444023324234498218) (lf 3359083)) (node (lf 123708011454621) (lf 14698586323) (lf 9445818463007429755056) (lf 117657945423896)) (node (lf 925745) (lf 12765570287955625000986) (lf 141304358772929) (lf 139651399532616))) (node (node (lf 2214731789) (lf 106115557105825) (lf 13134568224772871192612) (lf 3375433)) (node (lf 121506840682645) (lf 5436448781) (lf 132507057873125) (lf 3391859)) (node (lf 6912598055) (lf 972894631594852500) (lf 8523800663) (lf 15302099044)) (node (lf 1540260) (lf 121510733455517) (lf 3350935) (lf 17047347326))) (node (node (lf 1543675923) (lf 11953940561512800755778) (lf 128108608413863) (lf 3490133)) (node (lf 6375596055) (lf 909391) (lf 110621361578709332299202606) (lf 3506557)) (node (lf 10994736881380318601250) (lf 999917878962077846) (lf 17114816699) (lf 136351925076026)) (node (lf 1414164371814629402) (lf 69825364418591) (lf 3391763) (lf 131956428636256)))) (node (node (node (lf 1677860873) (lf 69823216705567) (lf 1585320401323032608) (lf 3309863)) (node (lf 10256777031044682629126) (lf 40136939708425) (lf 1117024664621465828) (lf 3539297)) (node (lf 10625756950164884619280) (lf 132506252353737) (lf 1657386792527724592) (lf 15435874311)) (node (lf 11745452199) (lf 136904298930329) (lf 140204578693311) (lf 16107044931))) (node (node (lf 647199) (lf 35738356228145) (lf 6913040483) (lf 3350935)) (node (lf 119307817394327) (lf 876635) (lf 7315742821) (lf 3244399)) (node (lf 123708011454609) (lf 51132995624981) (lf 811091) (lf 131951596797976)) (node (lf 7583703057) (lf 14967070875) (lf 141303419248833) (lf 14362992726))) (node (node (lf 3288604689) (lf 1153027620231151776) (lf 1044961022799544484) (lf 3490121)) (node (lf 6936696433977169445004) (lf 7315496973) (lf 131957302001868) (lf 3424633)) (node (lf 3288653861) (lf 52232641470487) (lf 206716307161144) (lf 17046929534)) (node (lf 12819161239) (lf 121510330736797) (lf 3514795) (lf 126458065109076))) (node (node (lf 46730922074131) (lf 14295834821) (lf 131407143297191) (lf 3424599)) (node (lf 14966595743) (lf 1958095) (lf 140203907735783) (lf 3408255)) (node (lf 1351106279309082636) (lf 136903762043093) (lf 3113068) (lf 12885549120)) (node (lf 138001528627387) (lf 140202833862875) (lf 3277079) (lf 131956697071716))))) (node (node (node (node (node (lf 1351817) (lf 139653412798566) (lf 1351817) (lf 1351817)) (lf 12953559227) (lf 140202699579551) (lf 3473689)) (node (lf 1253525) (lf 1630279) (lf 1071983720075411622) (lf 3277149)) (node (lf 14966841503) (lf 62128917192777) (lf 8855513644349823500462) (lf 10200743943)) (node (lf 3288719399) (lf 136903762043081) (lf 69826975227967) (lf 125357211287616))) (node (node (lf 13490069641) (lf 12953575599) (lf 141302345474265) (lf 3457321)) (node (lf 117658348617879) (lf 1477224663142137864) (lf 7449960491) (lf 3506533)) (node (lf 123705863954585) (lf 1728595) (lf 141303419314385) (lf 102264782405656)) (node (lf 401455) (lf 9150562459341049888920) (lf 1153061708313116862) (lf 116561655005256))) (node (node (lf 1695889) (lf 1441187619047669808) (lf 15504023779) (lf 3506497)) (node (lf 972865490711117960) (lf 1794255) (lf 7584194661) (lf 3408241)) (node (lf 1351717) (lf 1531270608053633044) (lf 2056403) (lf 1278019)) (node (lf 131954281685166) (lf 6241869909) (lf 3162371) (lf 15435874383))) (node (node (lf 10805715081) (lf 680003) (lf 61029808136231) (lf 3342667)) (node (lf 2214846487) (lf 15906480325) (lf 69826572574823) (lf 3187075)) (node (lf 1333096278577676296) (lf 12618104422856248573974) (lf 140754200363224) (lf 13893058618)) (node (lf 12752044182) (lf 69825498701915) (lf 3326221) (lf 125358687682646)))) (node (node (node (lf 1613973) (lf 1564735) (lf 1843297) (lf 3244315)) (node (lf 14295474325) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3342687)) (node (lf 53328528793625) (lf 101553310987325458780586000) (lf 62129856946257) (lf 548871)) (node (lf 7449468971) (lf 136904298930389) (lf 1720444884563640382) (lf 139650862661696))) (node (node (lf 147339658526733) (lf 140200686117023) (lf 9445746397716005191888) (lf 3375405)) (node (lf 18143619751945) (lf 8560226109437932765320) (lf 16846266603) (lf 3424615)) (node (lf 123705863938201) (lf 6107619411) (lf 8892402629997261095088) (lf 10201194520)) (node (lf 62126769446959) (lf 6376104027) (lf 141304358969537) (lf 126457259802696))) (node (node (lf 113261375897744) (lf 1441187618644951072) (lf 1603340847750594628) (lf 3227973)) (node (lf 119859250970779) (lf 1679437) (lf 893029) (lf 3506545)) (node (lf 1876133) (lf 119311307530437) (lf 8121147495) (lf 14228357204)) (node (lf 3959840787) (lf 12839366271999406669900) (lf 3252619) (lf 16643981391))) (node (node (lf 14027071633) (lf 55531042054213) (lf 13208400242012120989734) (lf 3391829)) (node (lf 4228112411) (lf 663631) (lf 69826438291503) (lf 3416479)) (node (lf 3959808043) (lf 999917878962176198) (lf 140754200363224) (lf 125356808634426)) (node (lf 8120639513) (lf 69825498701855) (lf 3260687) (lf 139652339056726)))) (node (node (node (lf 319495) (lf 69823350956079) (lf 1585320401457348688) (lf 3211553)) (node (lf 47830433718291) (lf 126458200178887) (lf 132506789388489) (lf 3473761)) (node (lf 53330676293657) (lf 114912724066449) (lf 13577312605488510795824) (lf 14362001415)) (node (lf 11879702695) (lf 136903762026649) (lf 141304358985951) (lf 15033172035))) (node (node (lf 253969) (lf 17114325151) (lf 9445746397715736690848) (lf 3522861)) (node (lf 10330428900450345598984) (lf 647245) (lf 1941613) (lf 3457387)) (node (lf 106113677861009) (lf 14698602707) (lf 974947) (lf 123155503644696)) (node (lf 7583834161) (lf 14967087323) (lf 141303956250849) (lf 14227767375))) (node (node (lf 5435957261) (lf 141300197728433) (lf 1603340847750348836) (lf 3408201)) (node (lf 103914654638221) (lf 6241755205) (lf 132507057823949) (lf 3252619)) (node (lf 10847144907794593103878) (lf 990909030104334484) (lf 7986798679) (lf 15436316774)) (node (lf 1540244) (lf 123709890928845) (lf 3416479) (lf 117661971955796))) (node (node (lf 1812127763) (lf 125907840344261) (lf 131407143526599) (lf 3539285)) (node (lf 6375858207) (lf 1712335) (lf 110621361574202983892762670) (lf 3539325)) (node (lf 12483674283) (lf 999917328870719638) (lf 16846250171) (lf 139650460008506)) (node (lf 1414164371814563866) (lf 105784551419033653416149022) (lf 3326229) (lf 136354475212896)))) (node (node (node (lf 40133852274697) (lf 11732417495893935505438) (lf 123710025212121) (lf 3326247)) (node (lf 10671562903) (lf 44535120437257) (lf 1080992019110461640) (lf 3375461)) (node (lf 10625756967207516225552) (lf 123709085524113) (lf 141303419363565) (lf 16107044871)) (node (lf 16040452267) (lf 136903761928345) (lf 140203773386943) (lf 16643981379))) (node (node (lf 647215) (lf 35738356228129) (lf 7181475939) (lf 3375425)) (node (lf 720660063086346376) (lf 12175328519692063703106) (lf 7315742821) (lf 3285391)) (node (lf 8265006124671624773776) (lf 46734814781461) (lf 811059) (lf 136349643374616)) (node (lf 62126769446929) (lf 14698569883) (lf 1157564758855909568) (lf 15033172047))) (node (node (lf 5436088337) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3162443)) (node (lf 8117288054694580748428) (lf 14027432133) (lf 1957999) (lf 3449251)) (node (lf 2617548809) (lf 12618104422856248672326) (lf 206716307161144) (lf 105565599039546)) (node (lf 12752044182) (lf 1008927827197329612) (lf 3547567) (lf 131955623329876))) (node (node (lf 151738241949714) (lf 15369576645) (lf 1071984270166999238) (lf 3473751)) (node (lf 10671579287) (lf 1712209) (lf 132507192058031) (lf 3441023)) (node (lf 1351139265060618276) (lf 119311441764505) (lf 3113052) (lf 13893107776)) (node (lf 855787295844155546) (lf 140202833862871) (lf 3326231) (lf 136354743648356))))) (node (node (node (node (node (lf 1613961) (lf 136355548954736) (lf 1613961) (lf 1613961)) (lf 12685107357) (lf 8265145767599913156766) (lf 3490073)) (node (lf 14295441557) (lf 56630687899719) (lf 132506789404901) (lf 3342685)) (node (lf 8191210140627843104918) (lf 53331750363153) (lf 9372026984762365821102) (lf 1277959)) (node (lf 4228259887) (lf 119311441666201) (lf 69826975096895) (lf 126456722931776))) (node (node (lf 13490135177) (lf 12953575583) (lf 141302345474209) (lf 3506473)) (node (lf 1253401) (lf 128106595147913) (lf 13355938164705535475754) (lf 3539301)) (node (lf 123708011454623) (lf 5839167571) (lf 141303419314353) (lf 105563317338136)) (node (lf 4362477615) (lf 9150593986187843141784) (lf 1148555359906676926) (lf 117661166649416))) (node (node (lf 1433759) (lf 1441187619047669792) (lf 15772459235) (lf 3522881)) (node (lf 50031738707987) (lf 1925327) (lf 7584194637) (lf 3441009)) (node (lf 303139) (lf 12544200348022960848916) (lf 1859795) (lf 13423050824)) (node (lf 131953275027600) (lf 6510321749) (lf 3187075) (lf 15436734566))) (node (node (lf 11879456905) (lf 811075) (lf 13208400242012121219142) (lf 3178833)) (node (lf 4228128799) (lf 15906611405) (lf 62129856897071) (lf 3219847)) (node (lf 1333096279248781320) (lf 122610110881943) (lf 17181909224) (lf 116560715481146)) (node (lf 4362543129) (lf 53332690034719) (lf 3162383) (lf 126458199326806)))) (node (node (node (lf 1613989) (lf 35738356244527) (lf 53332690051153) (lf 3277083)) (node (lf 14295474325) (lf 127008023060679) (lf 132506789404873) (lf 3375457)) (node (lf 53330676293663) (lf 101553901283135817486237712) (lf 62129856946225) (lf 13422362631)) (node (lf 4228243495) (lf 123709622493337) (lf 1720444884563509310) (lf 1695811))) (node (node (lf 10537279629) (lf 12819325103) (lf 8302034753247350751392) (lf 3391789)) (node (lf 31338296188949) (lf 8560262138234951729288) (lf 16040943843) (lf 3457383)) (node (lf 106113677893777) (lf 5839151123) (lf 9445818464107209818288) (lf 13892780056)) (node (lf 532529) (lf 6241869907) (lf 141304358904033) (lf 131954818023496))) (node (node (lf 1187857) (lf 106115691421857) (lf 1603340847750594596) (lf 3227975)) (node (lf 121508719730843) (lf 5436448837) (lf 7315693645) (lf 3539313)) (node (lf 1368103) (lf 990910679573217476) (lf 8121147479) (lf 14362574934)) (node (lf 12684927125) (lf 123709890978005) (lf 3285391) (lf 16644694136))) (node (node (lf 14027202705) (lf 55531042086981) (lf 128108608643239) (lf 3424597)) (node (lf 6375596059) (lf 647239) (lf 110620845065368920025317422) (lf 3441021)) (node (lf 3959775267) (lf 999917878962176150) (lf 17114816747) (lf 126456320278586)) (node (lf 1531963) (lf 69825364451415) (lf 3293455) (lf 125359358771296)))) (node (node (node (lf 581639) (lf 69823350956063) (lf 1585320401457348640) (lf 3326241)) (node (lf 47830836387863) (lf 1646665) (lf 136904835899593) (lf 3490145)) (node (lf 53330676293649) (lf 132506252353741) (lf 13577312605488510795824) (lf 15033171975)) (node (lf 12819243183) (lf 136904298930377) (lf 141304358756543) (lf 15301640259))) (node (node (lf 647185) (lf 9371810785588751483038) (lf 9445746396616225063072) (lf 3359035)) (node (lf 10330428900450345582600) (lf 745551) (lf 62129722712165) (lf 3162479)) (node (lf 123705863905425) (lf 119861130461395) (lf 974931) (lf 125354526933016)) (node (lf 4362477585) (lf 16846135515) (lf 141303956250817) (lf 14228774996))) (node (node (lf 2214731785) (lf 869299194305052832) (lf 1062977070778040516) (lf 3424585)) (node (lf 121508719763613) (lf 5167947789) (lf 131957302051044) (lf 3375481)) (node (lf 15503581351) (lf 990910679573102740) (lf 2039929) (lf 16107405424)) (node (lf 1343636) (lf 123709890928797) (lf 3449251) (lf 123159530176596))) (node (node (lf 82814444134824463330082835) (lf 13758963909) (lf 131407143526567) (lf 3359063)) (node (lf 10805829783) (lf 1695943) (lf 132507192090855) (lf 3359103)) (node (lf 15704899755) (lf 123709622509781) (lf 16846119099) (lf 12885450816)) (node (lf 1414162721943142426) (lf 105785658228184424664121374) (lf 3211543) (lf 139653010145376)))) (node (node (node (lf 4899086345) (lf 11732696719070832476190) (lf 123710025212113) (lf 3375401)) (node (lf 118208171548823) (lf 1477224663142154308) (lf 1925227) (lf 3391845)) (node (lf 106113677910173) (lf 132506252353681) (lf 132507192107185) (lf 16643981319)) (node (lf 12819226791) (lf 9150593986187843240136) (lf 1153061709118554334) (lf 17046683715))) (node (node (lf 9961593105864873607174) (lf 35738356162593) (lf 6778806307) (lf 3408193)) (node (lf 972865490711134356) (lf 1695949) (lf 893035) (lf 3309935)) (node (lf 8265006124671624741008) (lf 51132995510293) (lf 679987) (lf 139648178307096)) (node (lf 132504104607919) (lf 1810525) (lf 1157564758855778496) (lf 15034081376))) (node (node (lf 5436219409) (lf 1153027620096835744) (lf 1062977070777794724) (lf 3195211)) (node (lf 8117414157133615939724) (lf 14832771277) (lf 62129856929895) (lf 3473785)) (node (lf 10920724719606016802824) (lf 12617996332616565440534) (lf 206716307161144) (lf 12482797626)) (node (lf 1556646) (lf 995415378645057692) (lf 3178765) (lf 136353669906516))) (node (node (lf 10537345173) (lf 14295867589) (lf 1071984270166999206) (lf 3490135)) (node (lf 14966579355) (lf 53331750395977) (lf 140203907735727) (lf 3473791)) (node (lf 1351139265060618252) (lf 123709622509769) (lf 25502253148) (lf 116561118134336)) (node (lf 1126004373065261226) (lf 123710025162911) (lf 3375385) (lf 139653278580836))))))
set_option maxRecDepth 524288 in
private def p2462697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa1448649cb939600fa4e6c41505320d7208cc03f0232272e2f386e50c25272628085a0813f027c1ff8372938f0be417a84348d7b0a3c1b943df857e0b141ef46398c7200fa2f6c6bd0bd923a627d88e9131d27163b5877507d21da2424c8490e81270e24784fb0a610dbe1fe837f06de168a19ec53b067a11424e0c3270685120e17d82f7090517562ea86ea937f14c429982e709520b2a48cc54b123126f61138225009926ee2a2859e904308cc41049b98142030a4dbc6770dad26d617d82f50a6126ce22789b18a6a156236dc6db0dba1bbc2be49af850a26b619383629357133426487fa935315342ac49a7800a02f21eec2c907b92696182851a9347111423e49a1892a115a4cfc54b103320642be499d888a263a4cdc4b102ed266619683e306b9171637285c50001193636a864c932f153c2ac49958db61b74363499381260d8a4c8c2310b41263e27d847c8cf70a7c1ae86770ca5175e2eb867a931b0dc41b983350811199633282bc931715ac2b484990b81262607b81e0930f053c0f24985816a243c12649038dda240a4c1c3d707160d5a4c0c3070545229e0f181e1033e229a4bfc00312fb00140eb497b8af6153440c49798dd61bb44bbc6d90ac125d647b856092e7259446d857c92e3052c471496f835e20b24b6c20903a125ae351844e92d3081c0e9496789be2072221c441088620724b2c3c70685258e24c83970ad925860a781e2925f09b4497495f84d212d422e495d91b60d0a4adc5b912b30e042b449578af62556437851a92a70a1c23548af8af21a8e45786a28c1313042bd46038dba180a2eec5dd0c1125460da81eb1059253e1c685688bd317a401f494d811e075245ac4910ac9189645a86249297022c0ea4949872e15a22ecc5d90c49251e0b0820d128b053c0ef4943807e199c37285e69283208c124493f905605a2311c6dd0c4524f62438458927707a4416c82d0ac120ae4158622927300840b44937828a075a330c661057924d60dc81e7004205a405b86250d961812499c69f0c4124c61938340925f10ec226492d873a15aa495c26d08a924a621d84c5089d249e0dc824c924b09b441f492384da0d22490c20d03bd247e1c48568923b008405b491b873615a248cc54d10091a1605081e08cc71a142e7c2bd0b9e198a48bc0fd0199244e0108561122602ca48ac5610162244e37086078d32181a488c27d08b5243e415860290870494421490d860a0a8a485c0a103c52426222828f09161202483c83904892416462857c92071bac2bd4901892623fe2db856691fb045443d857a8cef1be433b48fb840a074a2e3c05d02c205a40c7803f0bce171c309866702360084186421f807e087c31cc5ed0d7a18e247cc55911ef205c2bd40fb81f601ac02648f5888a09e4245845a91e70a0422d48f18552001c15848ef8a9a1572476c09d009923ae269844708ad23a62a185a091cf07040df804c91cb152c2ad465d8b8e197415e48e38876113a470c1bd0616146a46fc32706c1237629c858e91b71bbc337c6dd0cdd04f607b813c91b309e422b48d786520f141a348d589ca1442469c28f06e9234644d851a919f197c15e48cd87fa168a1b7c54506dd232e1f4858e919308c40f048c78a9e1572462c8610dd1222e1e3841a8d53222c35448c384420782460c3950106030245fc39d0ad922f62228456917708d40f048b989fe013245bc6a30ab622d62ec86de8bab1754459c6d90ab122c62b98202905b20b412646478c8e093209ec42b027918ce0c086330af522be36586f0915b10ec22848ab84521682454c6a30d9619c20cbc197114f03e402641dd844a0772452c2f505ee0ac2319c6f10d9618ca451c51b08aa226e362869f8dda1a7a439c4cd0302226c22a45d78bae1a4a41fc3270689191e323883f0ab5182e373860a8c5f1bb4317466d90e619b2450c4970ad518ae373862a913f0e741c987de913b151c1a7489b8c621a8636e86a091331f5c3f085ab0fbd225e1ce83870fd522562448564912702940f048918b162184347488f81120752446c37b0ad1222e37c86c289cf139c26f8889807e0af42f488878dce197a442c1df03c6220e08080a4869b151c1a6845a91030f5c1a8487f8926159243ec4890acd21ee41c824c8d2f1a6434b4879872a15aa43bc41710eb1bac439c6ed0d2121c604881d690df20dc362486d8a26162c435c8610d85212e2c686f790961bda356c6dd0d5921a60448867829a075a432c14d03a5218e34e88618df21bda42fc6ad0dba1bf242ec1d30017002c0ea485b86c2216610688578126078242ac6dd0db5214e272851290a30d84427c6fd109b1b7433d484b8df218f2424c3d907a20b2a423c33106d9211604281d6908704dc02646d18da2150228fc1a30a46147c0b0814508b1210604781d88ca3081c0ec45f18ca2174e01f85d30be120fe2ee86e2907b01e40ea467387121e9a2edc5db0ce520ee08a82470afa20e631f88378dda1baa41ac3950ad120ce18f8432906313342bd482f8df21aa2416c6db10571b743204829800200fc2e486e70bd1209e2f185cd8002172e2e685ca904b1b2c35148238bba191a410c2350099207e376866c903b000415e85cb0daa198240dc57b1033156c40bc6eb102b1bb436c48138262048402648118ec21db43b3880f84da0d02406c279069d) (q (ReplayFast.packedGroup 6 0x14420a4c43f02912b0e222848b08b12b0636c8abf906e2af6264857a95771024534888895731f043cb871911112ade11485a4956b082452ac25f14aa096a41ec20910792ace114825a9563084437c4a2f8222174216dca2f016905ee0a3816f02fa05ec16d802c955f0ff441988210b492ab652f85cc81e71b8c2ee86d710c2152c0794aab82aa059a517ca2f02cd2aa6016817e94b7153423344c3896e296c2618682954f01d40fb481d80f62072552c6b909e92a8e0a78aa18452077a54fc093153b08a40f049f3828a27ca54dc1cd0b99250e4a1830c953304541234a9794e229f254ac7b705952a4e22785350ab52a460d88168951f0c5c2194a8d843206942c6819102c12a2e3e582ca9513153c46f4a8790ae0d82542c115105905260a4844e950708344c34a818036044405b4a7f8aba1b8c4118a7c828305040aa44e38b9217342f484e30cc129f610986f894f700840b24a798782105a53bc013002202d2538ca710c8129d617682f30a3129ce16882cf069129c642a85608c77199432e80010c96072c31d827294df0bb4178841894db13142894a6b86860b541a2460b80ea026c2fb860b019129a613282610689299e0858211048d29160d4820f048903ce53280b101e62912532c0e701d2163a531c2f305e2162a530c3ed1489297e0a38168867b052421f833d0c19297610c84e90b19296e25b845504de1a0a52cc6ff0be6119a2f8c3ed0be1295e0d78a2094ab089c47345078372079c08a85070499294e03c886694a3052c0b04a4f872e280a526c20910b9292e10681e0949318640aa44b7896e10f42274a4786520f041a14a458436163a4d0c2751341290e13a848b08ad21b6272886c948300240704a3f8aa61faa51ec26f111128ee22781610872053c23f4a3990d6144a51bc08b0eb128d633280970ba528ce0108a1a946306040be802d02e219742ef4a2f829e024c0f24a2d8efa0b2a204c013002202ca1b8c40906e128ae14284dd08f928a610a82170ba1289e1508451144b1a7c32a4a2380421d1a510c6290bba286a50fc213119528760a5844e943705a40b38145029e075c0f18079012602ca366c1150ea1092e0f381b9022a141c125433f860a146436786c70d9a177419f4a1383c2284c0f1489b9136144a204c0a308120db250cc49704fb09f422f4a17888a122422c4a15829e2212509c19f02b126fe24b83850ad5141e32286970c82195c30181e7137d120623e84810342141a508c58b109e0d72451c1b3098a0c144514a0f848a1bdc5004a0d85fa10ca505c46102b128260a68458940f11142f786590a36146425a84dd08ae11f41348285053d232e2a988ca940b0e14501c4910ad528062a884e50b1927fe2e8864f051527f632b86c693f710ec23549f98cae1bf24fbc3e507da22224fac01b022602da4f9c08b03b127c6195834293df131449549ed807e1afc27749eb8606222219fc6570d2e0cfa06fc0cd01bd27a62468566937f045419f48cf851e11f4458c54706d90cfe0108305123a0a9419f841a8df306bc12246ed80422432373c1b30a3517c617785f105191b960a589288dbb06d428d4565891a159236ac041038d1b4e0a581688d9715141a846c9863e16bc21b46b7835a12e4444468d8dae1b8c36c8861104620dc2c78247048a15f407483ad07ea016c2e9868c8967140422484b28d6b111c2a446b3846222c2357c2e705ca0d5234cc2310d1715cc0ff463b887e18322e3c0e70b8d0a5617b829485230bdc148429385ee0a4a146c2ef05190a2e177828a85130bbc144428d84c60a32145c26305150a261318288800318ec000461d8c76187230bc63b0c2d184631d86108bfb18ec2fe45f58c7617d22f2c63b0bc900fe345803e8c331b5430c45f98daa17e2327c6d50c9d1a0e37388ce8b931b9c2e445e18dce17822f3c6e50bcd192637286b68c53192431446358c9218d232bc6dd0cad1506376854080ef1bb403b43b38d320eca33fc6990cfd196e34c865a8bd71b2c2f546598d961b222f9c6cb0d5d17be3658658894f1be425345418da61502253c6b3094d17ae35a84a687671a0c1d940778be601da01fc5ef007d179e2f3803e8ba317ac01f40018ba200022e3c2ed0b8d266e4da89be8cbf0bcc32f444384ce110a489c1ed122521263b28848827b01b409e44f385e613ca0aac01502a90266009809889e30bcc278430f85da0c3a139c26104e513be17984ee89eb0bcc27a43f585e20fd21fbc2f107ed09c61308270851b005c146428b802e0a2a144c01705110c36176830c86230bb4188409b8026026a31cc2310c71258e2da896281f70be407d432185ea0c82191c2f50645141617d850488130be4204450785f6141a205c2f90815101e17c84068a130bec284419d833a266a4f3c2290b6209724f2c43b08d1278e1ba87ba93c30a3c23e48878b761d422f6c5ed007d18e62b985a6843b163428981ab0b16144c07a81bb0c72087215ec3f5057a221c34445c98b9200024efc5110a3613840dd8888902b1b7c41284548c6f1be431b419780d6065a375c6eb102a26a2368c31b06fe10b2306c6f90da1172e06480010b96183232fc2bd09de197c37386b893bb218436b49db814607824ecc3fd0b4d25764ae857c93af13e42d049d591ca274e40b857885bf0b7c173852e93a30fcc1f78888939f) (ReplayFast.packedGroup 6 0x196434b890d0a36144420a81ab037613942f8460d8b5a159a204c3c70af21bbc33786a1081117f61e383050af20a9432b86ee834b079c0d2440983a607540a28079089e14ec4b2415b89ca1544289815b08d10ec601084c104da15ec37786f10cae19bc350865905420a940a486bf089a10fc00b8263060214ec1a08345078a2072139c3c7107507de08a81b9036321ec2be41a5837223f20bdc0070551050e377866f068101f61e3881880ef06bc47e403380661c9403e814300ee05e6104874080ef07b42b086d9106e1d942bd84c900ed050e019872503da1d9c2b086e310461d7456c86d9106e207c31487630ebe1c242be857b078a0f2c0d784bf099a20b4122865d0cca042c3258889031e059c0b08021015a051c139800106560d12076cad913e901de52a8770807f10f450e403380fa00cc01f872f00ee1cec55a872280ef13242bd86ef10aa15642a5873f0c1a2aca01fc7310e4e07a42b086d9106e15f41e583c5078e15ec371862910461b5c33b84c90e7612fc0f48ab10e5a1ca434186890e6a07a452287051112013c0db824d048a015c106821302ce1cfc1fb814f0e5e07940498a890e662abc05188b8806701f4019803f159e01dc072c2090e9901de3ee87b714a900fe01981ed0efe1584371882314ce1c4c3da8ad9148a179c2ef86d9106e15ec2be82d90bd218a431a86d70c6e1e4425f81af111209341d783b101ca073403b81f7015a00fa072c17b0b9101de0e6807703ee02ac01fc17902d100ce0f6807d0ac21b6401f814309922a340728033007320dc2be403380f607b42b086d9096a08e4370865b103e1b8c2ee86290c6a1b5c4178637078e0f141e584bf007200cc3e487c109e2053430d40398e8a08243cd878f14a900ce0f68661007200cc00d81b1155900e6341861503da00e407681a481cb07b42b086d9106e15f4546814304720f1c1e283cb097e039417587c9156a1d22072c1ed0ac21b6440f8a690dc6177420486290dae18dc33085fd01ca016c00d8a5f02d202cc0bc89f30b9915060e6832b0a812a362668142823b06440c48160807300e408e8a7681cb29a434185fd01ca18541a2811d0a7e039c07181f281cb29a4341865d0bfa1854325811d01ca09ca52dc1890cbd1afe21e844c81cb07b448980e5123900fe0f685610db220dc01f857c8c2f13e42b7859e807f050c26484b503da158436c881f0dc6177431486350dae18dc1e383c50796133425f803f0ef61ddc385866501da069400d81b114be05a40bc8001039a01ec0fb8075016503b6330861700f617340e5816f03ee03b40f846178cca17f407380e303ea07cc0b781cd0001069633286170bca19842e9811d034a17f403d817b0b9917f60f680b1123a17f201fc1ed0ac21b8432d86d9103e1b8c2ee862910461b5c4178ad9148a299c0d78a970df22ae4126820d007e1f24278861b028a25140b0461b85de0bb454644f185e60bbc21c844514b61f1201fc1ed157602b452f8167002a00fc444861b0d7e098c133815509e2296a56ac08b153705340ec4a8d88ba11641348495053e1e8219dc7070e8a222203ec07d0e4a07b43b3833b159e1dc42dd85b10ed61dd41e3899e86770cec03e875d0e4a07b42b086e310462a6c546899f0eea16bc3b58ad1835e2a9e08a824c951b1d74392876705b212fc5464a9b89921dc2546cad90ec61d7c38483c7078a1dac2d7877513eb221c444810b042e091a443c1a9042a091219dc07d02861c9210cc02104e501f603e873106760862306c2090e4517d61f0842e8677293439142198e4e07a42b0872703d21cb438287290dae1b8c36c8861104620dc522857b0afa0f1c16c83c50e6a2b0439d85af0e7e152c1098ad1048e09142508a6501e706dc444407d83da2b3c07987130f221ed43ee85610dae1b8c36c863710c218a42ee8837067616ec2d887d70fc2152c530857b0afa0b641e184bf0cca19842fa82190ba6006c4fa8113016a01cc03e421984322a340b68147153607c219dc1ed0ac21b6441b86e310461b5c43087b50f221c4c3bf8a4514ce2b642bd857d0ba60b6419d866507860eb43eb85af0fc2152c109858e8677158436c8837057b12fc2bd40f383da158436c883701e615f41e3885d0412221c3ab414383da25d2079c1ed0ac21b6441b86d70c6e0af43c4877b0eee1c2c2bd857d078e0b641e287830b5e1e342a584bf0cca1844079807b067600040e5860d028607dc0f880ed019103ce33281ed0ac21b8c2ee86290dae18dc079801b016e02cc02d8a5f02d205e400089f3839a2a9a48ac329068103ce34186890cca185c0f6856101e6152c36c881f0dc6177436b88611576047410c891d122a163c1fa8327107e025431d470d93e605a215ec6d9106e207c37185dd10461b5c430867703da29142bd857d078e0b641e284bf14ce2b5456c8abb06762b6c56e85af15be152c10982470b1e02a457080170e1a0d8c15e4ae18dae19dc444868d04c60d8a56fc7210f3e222256ec71d0f36222256dc7170f2a222256cc1b715af04441264ad585e61ef43e48ad10b5e1f42569c7fb0fde16bc3ff4ad18a96084c2c646638cc60f32567c1ed159b2b042b045fd94d2199432e85fd0c9609cc1a2883f0a7e0cac04d80f1159703ac0f94ac981161d42563c3cb098e15e2562c2ed05e2105221fc2ed05e6))) (q (ReplayFast.packedGroup 6 0x286237fc4970eda056e26086fe81070efc3b5874101060d5c13483250ee215543b2830502b60a1c14f85c10ca619dc1b180931182078405f806510412c9e3b485550ad61dac05387090ebe1d8c2d4849909261dd44e287610eda0a1c19e843b0ece2cfc2358b27077e2d0c3a0832501060d741ab826902b92c9e14385550afa1ba433b8b2706c92d0e1df83511683020c3a04b3f8d561ac435688370cfe1bf42bd899906ca0d7446584bb09961984078832f0bf2026259ec76901420ffe59e837307fe07840f1819f046d2cf61498b3b88e6078a4a4ca4f092e1dbc3b684c112912ce619880a1161d2cde423833108422ba259ac11503722cce0f3824c96630efc2be48638876139455688630b152cbe248885a965b23d43b6485b8ed61dd443086770ad60e141c88769138a1d9c19388cb0aa6216a595c53513a7274c2ac4b1d83ae0514457844e909f24042db876d106a2c72302c153029e0a1c2aa840d06b218143ae81df041a08a43ba89c5109e163a594c69f1559181601082870aaa1c243af876303ce045405a85ff0c02181433b882f106e17bc4cc836306ca0a8c29d83eb081e0bfc1838467111212842bc4b2781262582586c3e907d6087a50cc1090185056e20685ad02b61dd42a884e5012602843b489c5050e2ad4427c84f06c9285e32186590c82195c31181b903ce2c324edc6430cb218fc41b863d10c21d740dc87090ebe1d8c2bd857d096a0b6425c84c10eda285c3b7855109ca280428c858b042a085c1d68889061228643b04967942e1db2438c14510e125260dc89490b561dd427288528dff10ec2f9cacf15590d0e2d6856882b7118409587690aaa0d0c24b839d0eda15a421d84c10b7216b43ba89c509ca162c37d86ff0d3e17cc0ad43438eca0d0c09a88a68687118409587690ec20a1c2aa89db07360e543b58767060a0f1c4b382a3003202f403c834313f32a744e249678ece0f1c1938761050e1554384875f0ec6194c32a8677105e207c4d6899912ca0d04039826b12cd276e1438569018616e42d680190ed61dd418284e5054627e455a412b87121d942b4895b0b5a041414982a7018604ac3a0498d95fa0d92428c305083104161b9898d020a276a2c8c1df03c6083404988510b212c96140845696472c0c50b4b218bce177e2ef802c963f0cc4574466d8cda0d0258ec26d0ecd2c6e193835c963306d428c4afb95f60a7a58bc331069d2c5604081d4962714ec2334b1188921522587c08706a6001c06049eb861627aa42cc76b022a15a42b3839109261d8401081af0eda052c42c45098a76114a0ccc5330a52066428448bf893222fa0aec43b02b9281e1828518921b0e4445a4465860a008428c8a0702ce2434232876e961b125c24487610ede0c14010851902ce119448646a9872215a233ec6a908cd057633c867d0d3e17bc2f98451054205742354b0b88ce2c2635686fd15690d0e193834306ba207c33c4b07889a2c16454834090230c9c19c88109607003c22b4b018926159a57fc3310a912bf633f86b090b305a431386230c0e190405a885904852bee2f7869495f3079c0dc893895ef20ac0b3493f927e09324a0c10f048d141e3b3876b0ee21db40dc83c70a0e1304392858101861bd4084894095eb19643214af3836a132412488390af52bc61bd884695df067c0d085a095db066c0bb489b913611324b3c44312cd285650a816285130a24327866092cf11ac233815112cd2bae18d82b295d30d3c573c00d06a123b64de81df03c2055c476403f897a00fa1f8c36306ca0cbc2e6866107e21742414c097012a20a2571c27915c6116a572c5750b5e08c44eb4ae38a8e0d4a570c87b0b012b7e03180de95bb162c4358510946b1c242d685b90eea1dac1e38a350ec200842fe83050eda12243b784e50aa222441f484c90be128d624b84910eda1dbc260843b0af21ba437786f1105e1a840adc65902b6113a367c76715ba1b3c3b548538af621bc28946cf8d9e214c3b6849709121d843b787630ebe1c244ac8a350ed1214e367894907621d82367c1b903ce158c2d5877510a61db424b84890ec21dbc01084e50aa228842fac6cf0e0614642c582fd0be9214e26083b10af61d8437884910cb2214c3b74add8ece141e08a83c70372079c283824d0ec218fc24b88370eda13042c04adb955a1334567c8250de215ea4e7c3050af6299c37784dd0cae273c23e4ab58aa60fa42c54a678af621bc2884a358aaa0a1c26489f50af6299c17e830106121ba429d832d086619dc417846b08ce0f840a984df146a0d92558c4c1034928ae2a9867710c20d74515858a955f02d405b8093148f01e40f181d7029e05140af453f8692291c1358888867b0f1c2be86ef0d4219bc374826d124618440a18341099612ec29f85370656199419e8000955b133450e483d8de61a5c377866f0dd219dc1e38615138220f43ad4a6984120752308c26d0947113429d834080eb07cc03a81f103e6128c06486110cc9050e19483c5028615f2533c4c913ea15ec17e86e9086619dc1f0835c93eb13240d9895693e7125c45cc3970ad5224644884149077022c3aa481d8bde19c235fc30b0226222a273c51b0a260c2c18184e68c37079c1e381f68bfb1304010826d0bf918561e383270aa60fa44b283610152105a2f8c3050af21bbc37886f30cae) (q (ReplayFast.packedGroup 6 0x15ea0d6c41710a21d841c885fe821b17d43b8812b015e020c39287090ec60454123824d082e06b458640b1843a053c09580af01061c943848763021a1dd42d485ad0ee21d740dc8115049a18f43208643105e180c3118659150202dc0588021012e02543b0835b08e61dbc2898161096a13040a2896688e71554221846886b706e412686450d2e190c32c86410c4618fc34f881f0e121d7c3b184e308e60d6c4b28767072217fc570850d083517fe1df8741011a139e13d835688e71c243af87630832105c28683c709ce05840a487670ede0514596411388e6181a086c5ff0eba16dc3b880af07d2154c04187250e121d7c3b1885f02260434264857b0dd221842c5886389d21384444485f815e17fc3ae85b70ee204ac04187250e121d7c3b18abd07d2154c37486f50de621842ee86970b1602c420c84e909c2025c4f5483d864e0f1c4b945ff815e0fa42a98583081a04ac04187250e121d7c3b18239022a17042ff85f5016e0f1c01087670ec2204624c8607872215aa2ffc5ff0c02180c43088370c82162c2fec57b094203b22fac40d015e0d6404187250b6e16a43ae89c50be3045429fc8770af91466430858e88e7125c248876d10c61dba1ffc247121e02d21d5c8750af904ae095875d0b5a02bc2dc876b0b6e1dc40418725099215ec41e876701220bfe0bc81d4843b020c0578359110904ae04181e70e4902be0418725015e1dc42db875d03ce04ac3b080af0ee216a43ba85b70eba020c39285b50ed604543b487090ec608741bd8767078e09cc2be82170dea1bcc41185dd0d2e093420d805f145217e4010891d016a01ec04d421d82561d8405787710b521dd42db875d01061c942da876b022a1da43b287090ebe1d8c2b589df09261dbc149876d0aa20414010833d01261d9c05a8331108e17fc301837107c2218432086930756162c2c78419110e2b64275821705fe2222095c0af0ee21da41c284990ad502be3b4812b0eba16b43ba84730ece0ffc0578761070a08742b540af81061c94095875d0b721dac2d687750e121d7c3b184c9060a0f1c2bc86ef0de21bcc33786590d2e144435f841b09d21384057810d0a7d11ce3b4812b0eba16e43b585ad0eea0dec2b5821d0ec20c1419880830e4a008423984890ede0a4c2728551108e0dc41f083b50b160d3c38082690cb60a92239c7610ed20cc43ba87090eda13042f883bf06a202343a0421d8e121d8c4df84910eda1dbc260843b09ca1544556869d0d422184363821c8813130420443ff8ed204ac3ae85b90ed60f1c041872507fe15f2232c4c112ad0ffe2dc876b0de61a5c35f86ef0cae1bd431486f1078e16b43ba87690e121d7c3b18a350ad60e143b08305004217f420a82a50be21db413584b908ca06ac4fb412b825611cc1ff876a8a0f15ec2be8ac709720f1407644738256020c39284730ad5119632c846488e704541c2837b0ec21d9c18283c711161a4441b84c90b010ffe1c0856a8257020c392812b0eea16ac3b5811513be1dbc0f381b9049a18fc50b869f0eda0a6e21d8aac825708e428585830b8225243b0812b041a050e11c80830e4a079c0dc82450c82276c311814515f104ae11c850b0b0617044a4812b052611cc0ef412b83be020c39285630b0608e428585c1129204ac0498761029e050c59b8766828700840f383b10372059c3b686210c4e18a424488370c0e1dbc2be80b509ca15441df81090be904ae11c83fe8107020c2dc85ab0b6a0e6c3ae87710ad6252459e80830b721d742da8771073615ac4a487610b561dd4384875f0ec6154c095876f050e13940dc88530972050c263829b13a228442c5853b14b10a6e00f830906e627f428c414389ca08540a98a0110be11b2095c0830b561dd42a985b90eba16d43b8839b0ad625243b087090ebe1d8c244876d098206e42bd885312ae1ba437784e909c20c24180867710c21a844e8858f042e2224196835d0532050c22a88710ecd020e3b58083073a0e242b183950ec21da43b383c7064e04ac3ae85ad0b6e1dd44e287710aa60c1420a88910d1e1a44272881f0ede20442228a2a82571dac04183950ece0e243b4839d05221d842b1812b0b521dc43b08305064e0f1c2be86e90dde1bc437986770cae19bc32c8697102225941a0841b00f209a4084850700320a6c05e8b19012613744d6855513461dba283c30506e61dbc2228457096a273a1b9c287054504ae3b483270ed60f1c3ba89c50aa615f437486ef0de619dc3378697139a0d02041c76b0eca15ac04180a102561d744ef83730ee216a424c829302090dce3b5856b010604ac3ae89df0142142c2e08b3906e60a4c24b82a70a16292c283437381420dcc2cb81e093bf123424884890ee21d843b686ff860a13040dc8956825702843b285ad020a2cec09540838ad6020c3b7848d092212243b887610eda130437f48c18af221d420a46ff8ed60c143b487090ebe1d8c2bd8a6712ae1ba437886f3031206e443086590d2e1d742d68775138a232c428841501ce0f241e189de81071da459380828baf175c1ae40838ee215542b5876b0dfe1d841828287010623043b38b430afa1bbc32b829f04d22d041a948c1878e0c9c46040838ed61dc437f8761050e0c142aa832511820f1c0418766918315f437486ef0de619dc32b869706c60a8c20d80930032) (ReplayFast.packedGroup 6 0x27f246ac48f11a912ce2b784b28ecb1d941654b418f9e0b2a3b9c0590ee507e60b781f8967f1f4c1654345850e0c9c21d826d08a21a7435286770cb6176c1b182a1068a024c00c807901812cf63ef83310fd52c4e33b882f16260d8a1f2c22103bd0a261f483e505112cee272899c967327dc37d4b37860e045c20d4b2f8876254a596c1e30202077a095c12b0af52ca60458752932315cc4c84b2784be0964115811e96470cdc2a44b1d8cfe1a92251c57f0dde19bc35084a28cfb19f4288412f850e155418280af0b021ba437786f3105e195c34b8467025e0a8c20d841509be015c0414b19878e22bc4974241860a0902445c5a703b60dd2120c3c7015e160412086f30d2e222a585c85b0d2127962a884e509822c2c289820d0d86077c417814f13c921be4378578961b154410a84ed0b19209e016816f104d2c2e2608604961313044294a59833a169a52bc00d03ad27ae10381d4907b20f40eb4591864e15541f489eb09ca053c2c84a4b836a1dfa51cc4c112532b3c49449eb8aa627aa50bca170f1a16a43c44a358b6a16e43c44a258442096250cc22b09fe168250bc5ad0b6e202241ec079107927f63c185b70fe527e617d82f90b3d27de41b883093d7139458489e482f70bd417b817a93bf04540f3891c81fb03f405249db87f615c42d149cf817e000c061474b8e960b2a336c66d082927162228489090211f42548b229377154c260867509c213a42bd84650dd20c04184886113a2163a4cec2870aa60fa4585853b142125ce17b82f905f626ec1ba496b8b6208a412c44bb897615ea4b3c96b1061256e1f189cc92ab0584312855e929301642b08772830b18642e8412f83120614234411f825e047a46ac4f70892278208fc11f009922e6243899c916f22dc471489b89f222aa448c09d1175220641b857e90ef042405b487586f615aa42fc5ab12b1216e41b8859878e15f237bc6f71531213e34483f6903b0f0c1e48682821b0efc08646cf878e105a35bc08f110119d651c858c8ce3130444d46618166191603d85c88c0b28042728a388bff20dc31045fd8b52159a226c44d144a0a7a2fac999025615f22f8c5ab1235175e2be857b05b20f0c3304523882215f2286c57910de2352283c1171111138e244856a869316d443f42ff84da19ea095c8370cf1044e2eb841481070fac1f1888880b301642b3856902261264580848d0ec21db43b783490eba020c392883507120e6c42787670ed20c9c143855502ba26b41ae809313f1020e1a4875d00b2159c089848d0ede2c043b684990ec215a4010812b0ed6256c1c687690ece0a1c13682ff05422074041412b86921d7402c811316021db42b3848d0ede10ec24c87610ad2138c3b4837b0ece0bfc1e3812b1245138e21d8761050e1554271846b16521aaa1a4c059022615a41a48767106a0e3439281e710b1138e0a786050126078a1a4c05902262c043b6856709321d842b487090ebe1d8c1a4872507360cf43b5434980b2044c580876d0ace12643b0826d091a1dbc21d8569069219d4353808308a20ec603c89368693016408981e70ace12643b0802114ad044e02c85670ad21dc426481130ec20e5c1c8849709220e143b587670eda1dbc3b483c708762c7403c89c1025719c44128aac82271dc4095876d02261dac0bcc30513e9044e089872500b215a41c683b10ecd04ae0a6877103ae074c095814382f21d72095c1130e4a01642b382390416023c06c80d10d9d044e26480590ad20e6c3b5839d0ec220d43b38305078e06cc05740b18452239c29185a5020622ea057c9550b01020e41f83490ed20f1c1c0876a80b301643b585b90b6a1d743b880830ec2252402c876b010622e43b04083815e1d9c02c876b0b721d742da87710b561dd409580830e4a1c243af8763037200840a1820d1442077c37a814f15ee141a057c0b10ec202bc02c876b067216e43ae85b50ee204ac04187250ebe1d8c0dc802114421bd4239857d0af6131c33140b180b21dac1c685b50ee216e43ae89490ad502be02c876b071a01643b585ab0eea16e43ae85b50ee204ac05780830e4a15ac4a4876101621dbc244876d098215ec37a81b900422882058c32d07de154c27282871421016602c875d01620bfc08940b180b21d7427180b105ff01e417f421d8912111459141ad842a085c444410d84d20d5202cc0af035a1dc42d487750aa610341ac89c509c604341e180830e4a045410e814f02561c243af87630a1a10642f880ed0c7a190443086230b1e085410b8889036e01640b345f1897e01da286c68f0d361a444308823106e17f455a41ad821a0874095850d0c82188c0d683c70ece053c4388160835b143432286970c7e20dc08683c70ece0f0c0418725022a138c05787090ebe1d8c0de835b07d606b2286c0830e4a04540958926821b15f42fa877101061c9408a812b0dea1bcc4118697049a06f408644e3881a02bc1ac80830e4a0f242fa8771098e0c0c2c086f30d2e105420d89c5022a16b43ae4113815e020c39283c307c6044c2f8875c8227138c3b083c30bea1dc4057832d07c610342d687750aa617fc2868ab50df6207c4b281130ecd14363ba84e50a1a1dbc2bc849110b61ba22ffc775081a1054448868f09ca2cbc3b744e3878617d43b880af07c60c141d5841488e712e42bd435b8d6e)))) (q (q (ReplayFast.packedGroup 6 0x5ec3e989b50efa079c3978835073a1edc3d184c9048105ee2b485670092070c3d18391092e12440bd87b683870d642b481c3052e103416282c7057e1cbc1d081e70efa2e1c3a541c380922cec3e380ed0f860c141f488350f6e0c9c13683c70cd905ee3e185910f8d03b62448b748093070c3e180ed0f960bec17a804902f61df42db86510a5105ee076825503861f0c02487cb0f1e1c4417582f505f605ec3d18687091a120c2968529029e068c2da87bf067a1edc43c872f00422bdc553417b81da1f2c24c89630c0e05ec49685fd0f7e1edc1c2872f0fa60f1c3dd811507d214fa343c1c309de1f0a12ac7cb01da09540e187c30ca31234277c7c7057710ec56d425581da1f2c17d82f5009214a42d487d30b6a1efc0f3872f16fe15aa0e1c04500921f2c17a82fb01da124c296804b0a5216dc0e140ed8f9e095439781ed05f60bd402487cb01da14a429687cf058a0b1c15f82bb0f7e2e2c3be85b10fa615842a586d90e9620dc03e88310f6e1f0c0478866879b05343e142bb84aa1cbc17d82f500921f2c07685290a5a068c3e7878f0e220bac2dd86510b5e1df43e9855d16e2267c32386d70dc61b64088810b0cee21844118837048a15ec15e821509a222242e983c50d0e1b0420687b7079a16fc1c582bb075e0eb43dd87a30b160d7414384ee96e30bd417c899f0c8e0efc084842e84ab0bec17a80490f9603b4294852d116209545c448b1810a07522dfc2f705f20ddc423425391621212076c7cf0b7e094c3e587bf01da19462a589730b5e1f4a076c1e90f7e1e3c38882eb058a0b1c15f855b10361b8c36c8823106e15f416c8b710fa619443db83c50e9629f415e876501da199c397465183d2156c36c88370afa0efc3df81af03d2156c371862910460b1416382f505f20afc122824d042604243b2842f071e0e2c39787a3004205a43a581450ca12dc602487cb05ea0be417d85af0a5e16940d1820d048916fe3e782530f960be417d85bf0fa607a45c885a7041a2dc45c9c55b0dc62de641186f896e307a43c7871105d615342a78b790f8e1eec3e1848f0f46228c19e86e30f6e208c5b88247022a1cba5c8c7cf172214d45bc8adb0f852e462a281e9058a0b1c15f855b00fa1b643db88370afa0efc3a5808f171a075a328c08f0ca12e3e08b85d2971b003c1aa45bf881a094c11c80490f960bd417d85830b7e14bc5c5c2391713012c02281c29707152c40bc8170ab52e062a689f884a7094c3e74b7185ee0be41be884684a71df45c18b810e5e094c3df8b710f761f2c5c487d30ac21b8434b86d9103e1b5c33b82c5058e0afc3a58b870c2a1eda5c4c2f905f623f25c3c08f14d12dc63be8b8317021cbc12987bf16e21edc1e38b858db615825b8c77d05ee0b1416382f9057e0cc4423837506f2024c3d1891300f229a43a542538f960bd402482fb0b7614bc5c0872f170616ec4b9855f0db220dc3718629136a1f4c0d182f505f22dc426687c3092a1e8c0108169028a267c1df81d304a610ca5c1c1ed0e5e2e0616282c7057e1d2c5bbc08114d127e62ea883092e70bdc17c82fb0a9615342a787d30f8e1eec2d289f912e6150c0ed8484956f052c45b481584da20542af49b585f20bec55b48f982661d2a024c049058e0afc26c404980921f3c25a88f90f9523f62d88ab691f32de447c4049896a1f2c5bb87c30926012c02288ff0efa070c0d789b50b6a16a43df87d3009215ac47e81e70e5e2dfe43c83890f6e0a2c3dd48fd858a0b1c15f88fd0e5e199c3a540498096012411b8b75009605640ef4b7d85ee0bd41c8827b05512dee31c87d296f30bdc2a5854d0fa622e43e34b77858e0afc22584d896eb0bdc17d89a296e71a7c4594b71858a0b1c17a82f9057e15e41df874b026610ca5b7c55111f12db61ca80c491a30c144684b6b90ea181c1484b69872e0e041484b67878e2b825b2c245107320e44184b638156059a313c5db0c4d2d860c8818902c52d6e4858b5a96bf0e6c2174a49949228a247bc8f711c92d763fe84c1100d0ace15982ab09220a525adc29109092d66260845496af0e241ce829096ab1e342d5878296a7202c3fa85af100d260600f898087bb1b4c26688810c410b0e16183dc93e301ec4f84a938d422154549468b84461a2a5a8c26d09ad0b8629882e10a552d3e1498374902f205c4184b4d90aa157a5a5c3c713a52d26106858e968f13340a58632968b21542ac4b438b1e064c2c54b138a86168a251c4cd04da128a4ebc56f13ad27ae2698458939b00bc07049cb8bda17ec04d45199532146431e495b897615ec2be84cb07862222451c1e90ac1199e04089ea8c7716e44a745e79396046a26dc65b053d135e0a588a28513098c144430f8ae615bc2b8876485170f1c2be86e910c22ad433b83270aa60fa41ae86ef0cde0d043798697139a232c0c988df01e20bcc0098417082a01742e8864f05160b3c2f3866709ca0c3a0e4c4d70586136a0e2c1c5008607221adc2610c7506f60de835a81db079c0764527865a256a058c52701610d162aa834490c70bcc431408385e2020a414c013105121b62a8886c93a30bc44e84a118aa6284256cc55516250a26178828886771d2419d41f9839607e2540c1e715b122960f38a8082f705ec4524a198b62286249ec4451279290e2228a42934313544d049fd946a) (q (ReplayFast.packedGroup 6 0x2e6c3a1421d97361d445cd875b043a2eac2ac4bad83d223925d5c21d17361b8c36c8823106e2eac04e81e9174a2504443820d03be055c026804f133e0f241e182bd06752eae0f0820d0dc6208c5d2821c975307a45d3c1af04992e960f486f89747269c0eb4b9b843a02045cd81d70ab2053436c89f70f092e6e5cd814f043a02044aac1e903ae05144aa4ba191961f545cfc1e900f925f6040897c973b199c53e876a973708740ef820d172707a45c943c18dae156212ac41704aa0f043414941842e25025ccc3e9163527fe17789fe96fb004c00b89ad0e2925560d78954873f0f0c1e484c916f9087610e8759043a202c3fa839f112e0a2c44f439f81021e2c3fa880b073e1f7c1be866703ae1fac5cbc773143e1bec41b8b9590622e260a687fc873f0ce405d8081073e02844bec0bd010225f258ac08110cd087658a8b950ea21d6c5ab8395043a1d341ce838905161c543dc879317121e9a10ec48d0ace111423e851d04392e5658a87510eb60e743a383950e9a2d5c4e2838905162dfe38a87b90f262e224d3c0f9134d2c561ca839d07122c54040820701762dfc0eb8059028a219c00280bd01262e443d487d70fde09b426688310d471a8c22a4b9197161c843cf87d10f661f8419e87fe97172e2c1f48a1f0df61c0441b867f11be20c43ec4b8b8e2a1ee43c987a70faa2e2619e87e496ff1e343c0878305161dfa5becb430cbe162a05dc0bb159704a417d4075959601d25bdc56b0ad212342e04587822a0f1c13985870a7d2dd63f085530fa92dc63d985530f4d2d563ad85530e9d28fe51f880a964f140c11985a68097005402541dd94aa055c0ee4af784ba0be420285a49123224417c4a83878a28c2410c571104127262b789c894cf13240574a5b8ae2100c2d34a55826a048c0264a0785fa0a924f1c8090aa61fa24e3c7f70aa61f8a4dec4d509a62d024dac5710806167a4d9c655053d25ce2d485ab0fe501be294806f0a5525b61ea8b40926b0f340ef81e102ae027402649338052013247cc1b9140d203e29b880e8647010c19148f7848a2a0c0af48ed8942296a473c2130ee5236e14088bc914f1cfc2a9873290a31e342a987808d371a6c2a885530fcd210e39f85510e71208620185a28c1703d410f40eb81d6182a409c8130a9a153c3f348138fd6155440146b58ade1ad23e9c2dd0a5d1f3e13488bc8f9712d449e47c789f22d023e1c1970b491efe27d848f0a511eee0dc882c8f6f15cc2a447a3879a168c2d084050f1f13fc026477d95de0562397c72f16a91d9607880b48b7f09a42df469b8d362012397c5b90b5a1fda388c09315051a6e2aa87ec8d0f06d4553466d8aaa1f52328c4fb08fd189e3c085550f0d16fe1df83568b7b1d3c2aa87548b1315543f1456d8fca15543fc42d186620b42022c045164d0416022810481630114058411f808a047a286c04511d9131e0228a54859701141654429808a26f20cbc045032d0f36022882085f7011445342f9808a239a17bc04510850136022804c85eb011440942eb8982299a168c37910190b1e24c856c858b14d42628a1c857f24cc57c4255882e0b4420c42518baa15f2125c305078e14320c2c4c1163105ee0da80d280930a1c1ae404584aa09442a28049008a1f3c28582f705f208e40c281ef079a153c4b9817b0f76170c050836d0b7e10942148032830b01240dc823904a2092c02287cf0a161e3c38882eb058a0b1c17a82f9057e1d9418781850fa616f42ad881b0dc61b6426384b9104620dc122824d110e15f410b8109077e10cc3df83c30a0d094602482510efa06e412580450f9e0be417d83cd0a961f4c2d3820d09df09141efcabf0c7d0f36024824b008a1f3c19fc4c9103509461258049008a1f3c17c82fb10ba132440d88f712e61f4c12885a6849701143e781ed0e5e02140eb83cd008a1f3c02484c90af61bbc42a81d7028a1a844d941c3837209120c2c2f905f6152c5bd417b85ee0be42a789e281db07b42b040d194e20912025c18502a90116024804b0f8e070c3be81b9008a03443df85ab0fa6036627280d38992214a068c0d10f8601240e1877d13ea0c143d18497125a2df4397861b0f6d0346277804b81da1f0c0a58049098a070c3be81b905ee0bec2bd8adb13ea1bd437784390c521a84242847d08aa053c2488163053a1e8a022c2bf058a0b1c3a58569009203443df8045073a05e43d140458ace03443df81c30efa01243978045092e2ac43e1404581a21efc0e1877d0e5e04540258049037201143d183a10042023c1ef404b8092070c3be81b9008a0bdc17c82fb15e21edc2b4838507121e8c397802104960454106833f0b4a1f4c2c4804b10a103460e1877d008a0bd417c80d9025a1cbc06887a3072e10b406980d703a903460248021021206e40bd80d107bf24dc49f417b83a607540a28079126903664ac87bb03861df417a82f9138e10cc1cb838d07361e8c3db872f00920efc0bd80d903ae13240a285790bfe2be20bdc1d303aa051403c8af90c4e2702025ca210d3501160bd87bf0ca21cbc0f3877d0c7619b4024850b009601140e382f505f210cc12f820907bd19b616282c7057e23e2328c17b12361efa2c8c26d09820d0446d8578890702044b6417b8ad205ec3dd83890e5e079c12ac77d03870b1416382bf149a1d2a0bdc5690092) (ReplayFast.packedGroup 6 0x1e454d465f835e1b4a2f7c4a10cbd03ce15e80f287db0fb446e42d585aa17ba431c14d11e9212e4308a00877b0ef43a7483d95ce2c5a36ec6ef0a131a8433785090681106e26283050db9017e02f841a903b13140da88d113dd1d8604c81d68e03218c2c646fb90961be22fdc491125901460288b208bef043c5c745ef85b211522f3c05d0bcd0a9e0a28450843b09b44564099801e0d4a03fc07f01321e3410e808903ae0514153880b10d21ffc5bd88050876148e2668966854f1fdc3ad81e90fa21e7c39086670eea15740d781170dc61b643238823106e043c52282bd0afa20742f4407f92fe01fa060c2a7052501fe03f80990eb501fe04c87e10a4608743fb878d0ad215ac040807f0cce03042e0898b0eea024c2498b9080ff01fc46345238132202c3fb8b9f0f1909562f786de8233148c2ac4099843a026408c856b16f609543f8849305761fba2f6c0530bcd046604c821d0ad615a45bd85c1092612641498105023217b43c382bb0f0917b62f6875305761d522a0c1e103be024c0a785408bdb199c02c85ed07d2287c37d8701106e19fc41887f90f560a1c1ae8365064a024c58745ed8fce0aec3f2411982321dfc3c387850ef21e0441e81450689046608c874f0e9a1d543a98747176205742f641198102199c02c8b8b012604622f6c7610e991506597828713190ef63aa875716761d1a1cfc1b913c909562e08568820b0284082409981322d143c14119959602fa04cc099043a029c12a877b0eee1c2c3c584190f020fa42ac86d70db21b8443088370d2e04642bd82bd073d095610e825508321fac1de808903ae27745cb43bd8fbe0ef43ac4419810a231a1dec0810516231c3f54337877a0cda12ac08503d2239412a81e9043a231c36b88610db220dc03e857d077e1064275c35708c7003c0eb44199742084c3b3411783d206dc08b864684ab07a447286d9106e1b8c41181e91282221c333899f17520af41e183c9022e0cea04cc21d01321e0c3fa8085118e1f8c4cc876b014e1ef438b821303d2156c36b86e310c2208c586858f07e62ed204cc419013202043a1409988321e2c3bb877b043a17b43ae88c70f020fa404c877f03ae05140a687850ab21b5c36c867710c21a7c46588ad041a09a41a98325150d02661f480a70ab21b5c36c86e10cee218434b8a6117322a2455a8463012613ac2a080bf0132042412a85f68bdb10643338742883325542fd841901121dcc10e88c70fd6287c37d8837172a075a20cc955011217ec10e88c703d229fc2f687630e121d7c20c4a7f83d229fc3b445fb92aa02242fd89dd8cce1d624dbc29b0ff925f613c8495055117ee10e88c70cce07a42b086d70cee17ec3a783e917561d2420c4955810a087446389550fbe0a2c3f54955918e2e7c3da87130f221f540f48418918f0284032c0c1017e019417d45ed943e27742b0441987d2231c4cf86d70dc61b841e483c310c2208c34b8b0d0b1625042758889022e093402f8418865f0cbc03983628a471a5c3704507951213b64db855c843b087427687f70a0e0e241ce83950fda1ecc3f08327078e148c03c895c8a4720140eb8145160a05343ff4507843a13b4402878d1016141c3f0875b06fa1fb41c987b3050e02243fb81e90ac21b6441b86e310461f4439080a70df2199c4aa877502a608442f685231751141e276880b0f1a1fdc1e381e9170913b610e80a70a0e1dec38587830f0e13b43c58389073a0e543c087790efe0fa4193828706ba19dc426868f0dfa0f1c08c44ed843a141c3c3878312fa1dfc1be839301121e043bc81d509da1d744cec2070e8513b64ce84ed07d20a1c3b7870b0ef6029c53085590bdb1b5c37086770cb60d741b28981065e17b24bec5070f061c2c3bd80a70ab21b5c37088610d2e0f1c5dc878107d20462283c50712fa075c040875092fb141c5ce821d0fe20e243f1839d0f520a1c1ca87d70ea202ec4be8093135a19e441b883117752ef60428866977705343f74b05887609b45828450973b141c5a2c7f503d215843718823173a1d424ccc6670ea11dbe5a286fc8a0f0874283855707120e741ca8999082e1e943ed899d050e13ac276874d0f221c4c3da85570cce1dba4ccc28b073a0e2438a87b90f261e9c19e87e5162a1d3a3b0cbb11731141e10e8bbb0a0e1d84401889f0fbe1ec4044899d050e075427584ed176e1c7c3ce87cd040e1dbe3b98213143e06bc38186fb0e02208c41b865b0cfe09244c08999021e22241e4857c8ec30fa41ac81e9175a1b5c37186d90dc219dc4308823106e196c2fd8bab110e25045de8393011207543b083e90eaa1d243a3858b133e0a1c27583c9177d1d8650f81e9040e1d8c3b78761133e15ec14382bd09a22efe1e1898111112ef60f487db0f6a162c4cf84eb07920f0c44481b7022e20b2283cbbb177a08740f48bad0dae1b8c36c8861104620dc5dc87150f721e4c3f38b0d133e25041e483c30a0d2ee610e8bb8977b1fac1be87de97770a2c10e8b9f0fd62ee60508a1282bb09b40ae4bb78eb20e543a644178fd60e543ea419b83fe066c0ef41199686105c20a8a6500ba04625dac245048e06dc2f345fb84c609943c983e906b9141e15e8507175117b62f685fb01312ece02b85e697631d545d7c2870e8d2eae009801706c92e6e0f281ff0337066c0ac421d843a))) (q (ReplayFast.packedGroup 6 0x191c08881ac815b249400a8a65015a1e6c4038a110aba1b5c37186d910c2208c41b8a81133e221c2bd83cb078a29cc2f7858c94e71e6c3e4871d097e06b2508ca65002a201c39d8a110f921c7403e840d145f156c514c6d70dc6218441180e90b1d284610987710cce1d5a056ca11124a299419f801514ca01f420683df0f9a1c7c0dc8215042e2af437a88231502093451486190dde19bc37a8629099227d41a380ad14be0552508ca6514220cfc5174a6180222eca517c015177a1cf2508ca65067e0054532807d081a1ff45ae87cd0e3e06e4584857b12ae13a437a8823048a093410b85e6924b00545328b0f100e23bc37188230eae234453e87708cd72d3437e42a7864e09b421d866b0e0201e434e82a703ad19ae19389250e0219aa4c9c4b50a511c06143867713261c02500c10b14c121ae0a28ace8cc306e453945e98f720c9c17782f305e228420aec5b51235005600a815d091a28020aec07d002a258c00a8a2f02b907f60d788230bba18a45408a5f0bd220a4330415d90d600540ae8a6503fa1eac01081af14e71be4524c05d0c8107f65ca82bb0f59057603e85b50426016410680a700fa07844ac809301fa066c103875302ba1d3a0cdc1df033607f42ba8aec82bb0c9c3aa8747176205741b14a2f8926280603e85b50acd21ae00a807d165e0054435807d0b6a246c39c8afd012628040f14a1b87360d22435c07d165e083403e85b51236078439c809315f917260858a2e89df297c555405d8c06188c50d401580ba005403e839f8b0628f452787fb172a1eba00ac1b910d600521a3c6f50dde1bc4314866f0cb2059c056851a802b13bc5cb801500b90cae37a86ef0de218a433786a10cb2059c0a4851b0036250c2f483cb04de19142e4832b068d005603e840d14ca118400a821300b2160c51e839e802b13040dc857b0dea208c1268a810dde1a843378629042e08540a48957015a059c00a8a48815b00440568a7312852e7e04280c4972f2e5c277c1b914ca13ba5cec14f02bd2e5e109820d00ba01f402c81df11a21c8c1cd884510ba073c4fd4a758042059a4a1c01b0042250a435ca6310d629d2074c887048e03a45da401d822200744c2405d94ca017440087551676081c02c8b8f84260f7e1ef86f8967720ec0ea405d80ba299403e8b0f1676016410981af0df22e5c32089f31467180c3118a330f5d2cee4688756956b081c432439f8ea6081c59481d480bb2e3c0eb814d00fa2cec1cb8297171e0e7c46381d70aae01f45cc88010ff201740dc84c1041a15ec55a81de97332c3c5cbc2bb0ff5283e0dc8a0e971f021439d8b0f0e712cee302839b073f1cec39c839f0e6d29960f3823a947b27145b484e293f7055c17b8b8e92c306d45364701905e25844fd46058ad615a42da849c84771c045de823a8bdb0e6c271423b83d21c0403e8b3b04761c043028b9900ba01f40428a3d081a2e5c38f87cd14ca1ec45ce8183106206bc5a386e90dea2184411858f04920fcc2f64b9d87320bdc05f80c5013a24ca5cbc07d149e2e443a34a3d8fd6293c3d3405d80fa200c38d87c50f321fe43f387ad12c620040dc84c10cea13842748b9703ae05142bd89570dd21bd4377886110461a842c7824908aa0fbc1f9805d14792e660f48b8b97162d1403e839b09c6219c5cbc0810ea92e2e5c587fd172b09b4351c831099a052c3514b8b80fa0e6c20c807d123616d4422814517162e443ab8acf0ea52e46422839b025a2e3e00280c4959f09b42608acf16b12e2e03c80810e9e1d4c3ab88a984da24944548b5896770e0c20c46058e02181459d81e9168b2c543ac4b3b8576299258bc6ef0d420a6a532c1e90ff9181638082bb00fa246c2da86050ff62c543ab4605847606e4264860492570c9c02447018e02263246bc3c50af91c063948705047601f458b8739149e1cac597873b03722cec1c084e30e6e130413684650af60c2418086e90dea1bbc43088230cde1a84124892b14ca051438081d700f2235a59dc73b0e561cb439487050b061ccc14889bb138a1cda597c5b513d12c5e11d807d1402078c0498afd0e762c3e0dc80d895fb16d44b1895916021cac3998737050e2b9e0ae89ac9403053c500869d0dd215ec264829b0e761cdc543c5b516012806417886114021cec2da896312b22c043958733165e1cda4e5c287135a2bf4236423b939622c44e58a87039e08ec109820d00fa07a43b982070eb207840ef891b014216d455a857b159713243ab4ab5873615ac48d85b5029e051437a862902c60064062842b05ee055c0a68a9b893a003c1594a898102075a543c8451397084c4b3872480fb160c11c807d00fe1cd40f389cb035e2d943f78a7f9592219a530c1110bd1272e03e82130ed6266642e82070ea126360f381e90e79255632086030c462aba03ec583047201f403f895505161ccc4b4872b0e5a1ca4382833d0e6e1c8c4c5c08b10cd25560f389548027004c4e5497f8992144a4aac583047201f42ab807f12aa084c3b981b112cd25a61c2898a92ab160c11c827300fa01fc4aa821300b2259e468872292ab0f1c2be88370c7e1be203ec07d03ce01fc39e88f5878e0942468c207001625a2462c8c50af101f603f807d036304540d783c703611b7613686dd0af101f603e873c88a702ac0af426784ce09842298796915b) (q (ReplayFast.packedGroup 6 0xafc0db8746835306a415f833106f6014c2c1823906e222342da86b70eae052c184437186f609861b88b7b052506a615f81a904c21a8a0d4c4e910e2014c18484eb036e1c1c3a481a8836f014c0f384e08353154c01081e70d9a1d4449f84a507d206a40db80930a3202d410b8601106e256a275c38d0b0a1d5c04783d709d513a602981e70e9e13864a682070ee6084c06044a583c2078c106814f048e20ac0b2437186f60cc45788371076a20f2232c3e90a310cb61d6832d06b90afe15f846500a60fcc02981e7094a161c3f744a5972a01dc3d4446580a60afc00a83f38fb21f5c03bc1e7099a01da15fc053057e160c1f984178b6a2cbc4ac869a87e7014c15f80150fb2005459782bb0fb50afe15f83f3013e052c3fd43f382961f6215fc3f30a6a154415f87dd073f0e7c40042bf813e1e943ec84c1057e113a1f9c0150f4a1f643ee830995f20c064fb862085ef160c5ba809f13c50a7622389ea845f0f3c4b64087810e139a082c445090e2c0c49e40e9875a2222060c1af16c9014e0748583047214e418080c10a1604143ef805305ee01fa029c08903ae160c1c784190fd628fc0a681af028a200c3e6871f0ffa27ec2668831168e077c37486f5041a218441186350b1a163c124817d031a12941f9805313d904162c1815d00fe154c082822f16f5030618080e90b0608e4060807f0b82154c14e87df05ef28fc1be8418853b15a4117c389082d0306180853901d2160c11c822f018221a43ef40c1818221a43ed422f860214e40748583045e1e7440387df0e3e200c3fe81b901120e3c0eb88c715b620c45a3817b13ea27ec3f58a3f087a1ba4169805509d2077c43089d1169108be1cd829d0112075c463822f0ff61fe43f281b9149e154c04c82910a8e27ec26481df090a083426e8674845f0e6c04488c703ae07542c182390612293c5c880990522151c19989fb0416077c5968485041a08bc026840b09ba0bdc062806916be0efc2be86e90dde2184350858d058a278a184c08903ae05141cd88c7100218140dc84c112ae15ec17e86ef0d421154134802705650a763ee87d90fb606e458484c1149e13744ab857b0f4a211437a86ef028a18a43508b59089e0a7421c8163029e2d6a180c53901d21cc439e873906022cbc246873510ea2dac2b3873306121cdc222847d0a3a2c92184c723129a081c3928b39143d0c062c182390e760c045bd87350b820e4443e872b0dfe1cda180c1b90e521c142c18a4f071a1cac27187371612119430484e109d20c0418486e90dde19dc350809103ae02640a2832506622d6439988a7053227441ae453981d2160c11c85510a7201fc30e815d0fbe02240eb82bb1711187629c808510ce2e6229cc0e90e621c8c04782bb0a7116162da894e815b1c0c2a580ad00fa1034532861d0cce157436b86e30b0a21840408a6303ae051440746678cce1d243aa85610dc61b644078837028a1f2c2bd461d8a961c0c03e840d14ca1f3c5c187c10e3218743b645858dae218453187070b0a1d023e7c54b00fa103453287cf0f821d4c040820703a2051440786e30ab9203e3148823035e1be45d48887041a085c5308b9d03bd1f3e2a58a65102d1c0e39687050a9601f42068a650e46252c10387250c3b084c5174585842628a2120c0e90a962994477854b0dc6208c31486d710c2298c2a58a65110e01f420681af0df22ea4106821714c225140b340e98b0603a4120873d147e10641c183870fea1ec404288670ffa1f343ce871f0679090607485530a6e027c2c18241020a1234597856b0ace16144968b5707122dc43f187930e2a1ee419e83c710b21f9437784450cde11f41a0851d0f9d161629b873515260f1c42c895d0dde01e4337880f0a73219c39b410590861a6c1c485690ad616d424c82930209090639d82410fd10b6e30e86c081d3005439e80e9013e0054403807d08c22e2c3d8848f0732021401381d7001e2baa074c2db002a01f453280e90b1e2de438140e98e7a200c3e6871f081a03a431f8b450d3e26da16dc2db04261dcc00a89dd0e790b6e2a982130ee608344b3868511a21d3a129c109148108de147837f04a5038e01081e705b613bc30c85c8813f027c2c281e707bd027e04f896714e6152c0718b8f0ee5038e071809f94e6152c2a985510b062a6c2858239013e28fc40186850142078c0ab8085020208da04fc239013e08e406085350a7202045558ab78712231a555cadb0fc9030643e85ed0b81027e34d86850142242c1c4819f0ad215ac11b85c101f2027c06080c295372a6c51f84190706225c3fa81790f612a6e333853996aa09061c4841881c71614539854b0a72160c382873d15261c8c4688059157a2bcc374863703e607c4071816d099227d412085e69527210c453873d140a1caa2c2ca730b0a05ea1d9c329076529ce28580ac81e7069c079494385da250a508c1b313c927fe2a68ab6939713045494051802201423ddc1e90f75126e54d849a820304045d145f5878617d24a1c0111285269e2d88af68bcf0bb42f3492b8aaa272a492c101134d22de2a688b68d1b15544954017802e27fa04fc383013d028e051804c8bdf157436b88610b1a1b6441b86e31046299403e840d0bde09140c4868c8bdf15f41e283cb14ca157436b86e310c2208c2c7858d048a0fcc0c480f2835b) (ReplayFast.packedGroup 6 0x85c00a854b03d6157436c8837057a03cc0d6405b802a152c0f5855d0dc6208c13e82470216091402d86d710c2298c36c8837103e17744cf857b0b1a0efc1e283cb0312128455d833b00f2081c12981d884fb00542a581eb0aba1b5c4308a6304fa044410a8217002a152c0f5855d0db220dc40f86e30bba267c15e8831078a0f2c19d8ab91576081c456427d802a152c0f5855d0dc6208c5d4423b8cd6298a03ec72d0e521c1400a854b047601f42f7426189aa134c165407d835e084c3928215042e1c8c39680150a9608ec03e840d040e157437188230c522ea4530870c84830f1448a407d802a152c2c1823900fe01f4398407580ea1f64056c015048202b203ac07517060052117c769040e1d3a03ac1e90029014e04884e6802b098403a827d04f2005411787f50672014c15f81e7055e2a6431e886111962cf4190c09106a50afe130801500a608bc3fa80750b060de43f58a3f07d20abc0f38518855f098413e801504260c843b9427d802a1ff400a8053045e01dc3fa422f802a09f403a826100a60afc0f3822f100e283c4318802845f0ef41c5831b092a25f446c82af09a608ba1dec38b0a8e111c117880c857f084c3b9801504fa0c8413042af85a2218c14a427d802a1ff415f80c1002a20c437a8823057e09841098773035e2d1c126802b02121d6404783d7040e0382130c015055e1f7c15f8261002a01d404f8807092a1be431f88370af612d40a6827c84c3005410982610ee50abe00a87df00a60abc3fa807d03ce161a157c0150fbe1ff4157807506fe00543ef809f100e0c6c3fe83bd0576200a1dec28f091e23c2157c2af0b06005451f8a6501810abe2c18015147e29943f5805300ea0a5c10b8215035e0aec418814b0dd21bd433b88230c522a041268017135a024c05588f680070e4424b8279055e00140018ae2873f2a044444371910a0dc40ac4015802a21721b8c885008e067c4494015802a0e7c03a81f98722228200ac2bf073e01d44df837100a600543ea87d703f21dcc103874c873f0ef41cf86a900e90ef603a858306e208e42e084990c0e0e7e1de839f0ad10ef61b880750b0608e42e084990ad60e7e03a8385057e0dc402983f3002b160c00a8587138d0dc603a89f3073e1dcc109807512c60afc1b880c10ff50dc615f81b5048a18fc41b8370873f01d44b18397040e1d4c3ab81b513ca280c3aa437180ea20c45878a4f0ff10afe0f3805283f3084c37b8a1e833715ec2be82d9075a23b2075c3c3069101d607581f903360afc3b987b100a61f340f38a7d0eb2023c32086030c7e20dc31e88610c6e0cc41ac821300421e7415e857b0afa0b641df835106ee1fd408a89df0bae0f0c1ff80730bf201d20fcc0eb0672066c15f877300a61f343ce85830fd628fc10981e714fa18f431f8861106e287c2c783ef035315ec2be82bd05b2198a075c19b057e1dcc02987b10f9a1c7c3ce87df03520d6410981e704e629f431e863f0c8218dc43088370c0615ec2be82bd05b20f1433286830d1200040858a0107ea05b446e81f0800300840f383ff000203ac0fc41a98336014c3ef80a70b061fac51f8291074a066c02982bf0ee6084c0f382730fea027c40387b1004206a43e6871f0f3a06bc53e863d0c7e190443088370c06188c2c7858d0af615f415e83e107de137416c8349077e297c341800102122804218842f161a14944d188028003247403d80008693134425f8664865304c417d43218eb2081c0a68840857f066c0d48261956a1d6204dc3c50652257203ac07507da026a0d4c19b0f621ff40d4805303ce03020d4c7fd0352014c01081e7047e20c42ff86d2835320e402981e7174d066e15f819b0352014c19083710ee6160c11c826106910dc62c1823904c2160c11c829106e21224222889508fa170428e88da86e30dc42b581b709260ef2190c2bf033606a4029837b06421dcc1a4c29106921224222847d09ba079c109839f022a2a6431e864110c2180c3118a1f0f4e00840d78aae873f084c2c189c70df50d260f382130b061a6c1a481151532146432083e90c061e9c4ef802100f20ffc0eb8093028a12921a4c1e70f5200840d78a4914f90c861bd832106e206dc2c18b550e9e079c2324321836e08340d7885703ce1b34511898480d301a419042bf857e066c1c681a9069206a4271877300a6079c10981af14fa0e7c5198640857f066c0d4838d0692138c15f439f8372283c12287ad0c820c26010805c857f0afc5878b3b040e1d520cdc19b0352014c184877304260e7c3d287d7022a079c12386410c06294c4ef439f83ce09cc53f430986120e7c3d287d7004204540f381af12aa1be21cfc1e704e60dc655a87508613083418487a50fae00840f0811503ce1382184c1e7002a161c4cc42f7878e14fa0cdc1a900a6066c3b9821303ce2a1c17b809f002a15441cf419b8336079c54382f7013e0afa17bc5830fba283c51e87da83370834053858303360d2415f809f0e9a081c51e8b0f16750afe55a875683370e045b48a870b060bdc4e280150e9a078410380fd033506a60d482bf0612160c198837b04720dc435b875286130afc3d580530042079c3f2855306121fbc08a83e90a3208340f084e1812606bc4c243098f56014c0108753011e014c0f384eb03aa198410388e6836f081c4a641a98352))))) (q (q (q (ReplayFast.packedGroup 6 0x83402f820f04220184065c1930dc61b64411883711ae15f41e383cb0f7a1e5438b819c80c307ac03080cb02220abc15380a70fd208fc0c3c3e1030d0abe065811100c207ac05383fd047e0a9e5608192847f0ce43e4871d0f361d5c2e9823f0a9a157436c883704eb235c1a4857a847f169c400823f0a020f441ec8a8a819707ac065882c847f200459382f50065032e03081eb019608fc2ae86d70db219dc41b8b7d0afa0f2c0da821f91ae1f2410f423f8a9e1eec3f440cb80c207ac1fe85a709ba064c37186d90bba20dc2be83cb14ee08fc17680ca847f1b6441b87bb11ae087e3cd80f2832707ac2b0406183d6155c05385af047e23342d185a113b60f8427d84f91026157436b86d90cee20dc5be857d0af60efc25a80f100c1061e42b83b281e30bbc58d87b880c30c7c0278339006604c403087450e9e1d543a582bf0d1a0ba43a982750e8d017e018802f0e121d8c07880358ed604540f5805b0326061c02f803507da21620c9c1eb154e216c31f405f878e04540f5805b043e00e431f869100be2a9a078c20d006200bc07882a70326061c157877103d625241dec6df0cb225fa157c1eb0672029c2d788cd0b421da427c854f1092191c07ac109006503c601881eb005e083407380f101ea0ecc3b488cd0b5e25443b842a7805e1d8c384820d00b600c410f804f022208fc3dd8770847f16bc2d185a108021e3a0cec1eb057a03cc56b8888806300bc1068773041e0844018819c847b0a9c3f6419d80b606740bfc17f0fed067602d880b03be053c0f080930f3e1f44390877304261fb419381e7035e08f42da819d101108f60d781e7064e016c3cf87d10e4215a41cb87b3004200744c281fd0ba601ec37a88d70691084e206805b0fa225642da880903ce06e41574189814e0292018c02f0ee60844107820d0672029c0188213047a08fc2d481e704a6186c0dc87bd0f2a1c5c3f184c9064e062211ec1df029e08f42d482c383ce094c30d81b90f7a0abe264857b0dea208c1a3824c84a705fc3f9423f83be07842d185a10ace15a4577810308e20e8420384990592141211ec1e10b4608be1b385688427029c15785ab0b461004449419d899206262bd807b10f500c63ac803103071fd40bfc3c70afa1bd441180df83ce2b42018c0310ee5026e109809b111102ce2068b53100e168c2d089db080202ca018c7cd0e3e1e7402d8339014e037c3f58327006205ee26481b50af601ec37a8823166500c62068b53100e168c2d089db09f613fc27c840110060bd45a0804d062e0f640188437074a0aec3fe84d504ea0ba206fc40d06b20fd41f784dd02f501ee2bd86ef0cde1bd431a81111402178406f817f00f62aa206fc17102de191412940b389fe13e417a804d16820f6401880de805f083401780b30f9a060c02d87d10b561d2410384a0816700bc10680b303071ef408a8b0b14dd02ce02d87d105de0bc40f580b30f7215cc17982ed119a16bc065c7c9036a132428b89030d8902ce2a784ed163500be05983f3047a08fc088810b03de016c01785430ae615d42bb8721167e087c0c785610dc61b6431488370af6132426688090ffe268453a87b2805f02cc1f9823d047e0454088810b03de083402d818906b2153c2ae86d70db219dc41b8b7d11ae0af40a3821f0306062c01782070eb61d14341868907ee0ecc04988c8805f153c2ae86d9106e051c15e88d70dc618d4088805b005e1e7c1de875a805f07fc2a7855d0db220dc0a382bd11ae1b8c31a8115022200bc36687450cca17940bb8aa915ca2b2a017c20103fe042419c80cb0586080406581ff021200ba0c4c0b307e608f411f81150222042c0f7820d00b6067410381890e8a1c1c2b084c9043e1b8c36c818b0c6a20dc46b82bd028e08ba0cec0b307e608f411f8111041a016c0ff816b033a1e7c3ad85610dc61b6431a883711ae0af40a383bd8cca179455484cd15aa1ffa0cec20d03fe05ac05983f3047a08fc08a81110216042402d819d0d9a1d143a78561119a1b8c36c85af0c6a20dc3ab88d7057a051c264822f8cca1794554419d841a07fc10081ef019608bc38a87e3043e060c017c19d009a18e42d0808b005e1084070422f841a080406581ff03de0ce41178717043e060c161c04d02ee2b2416189cc845f07fc1fe8a5884331e4c38a8888828f0f2c1de40b387e60454106805b014e1294117835910ba081c3ad86cd0eb207842d581df01fa16841ff8202805b0c9c37a86ef0bba18d4337817f02fa052c0a3802d00f70f2c16b8340805b00b42f1864d0b9a01ec04a883f043202ca117c22f094b15cc468875a894315cc2d0819d03fd0fce0f383f288cb06742d043ff89622bb21f9c1af049a18fc41b8abd07e508be106822f10b90fd63fa89d90fd508be0f78207045e1d6c3a882af0eb10fce0d7824d0c7e216c0d7824d0c82188c301896f11a21d5c3a8875912c6288c55743ef96a623343f543ed8dea1bcc2ee869714ee182c36743bd89a216021d9c54f0a0d06260f78207045e1d6c3ab81890ea10afe46b84bb11120f2c2658580855f16ac466427d878a0eca129c09b14d62222109c8a5121e2a020c4c5af1199016e00a854b03d6157437188230312091c084805b0672029c4cf81ad877e00ca0c4c05b002a152c0f5855d0dae218453182130e121d7c4cf83c50796) (q (ReplayFast.packedGroup 6 0xc6000805b1016000402d803103621fda018c00100b600c2085c4cd1631032600e86a70d42208c377818681671304570400183ce000204dc6170595017e24685fc809f07840f1823302b100b624c85fc8003000400e804f005a09cc1ef87f2805b00742d485fd1602123424c82730fde1fc43d480210059013e00e885f0b5615a41cb804f00be21f404d81b9038618fc320883700ba182401087aa81371ebc3fd8021035e26ac136814b14421a9c22a405f814e0dc2027c0a7165e0dc2016c1af0536288435340018166000400e801794e21be2000c01d03261d64103877300020d640d7801d04e61fd438f879d0f9a0ce42d7805f04660f3417a804f02820c7c1f083fb0b3616740bf82cb093e072c3fe84cd029606240858201052e005c2bf83c50796173c444860f02da05f4316863703e207d40e680c8802f13340a5818902160c9c0d786ef106e00b4350816f02da0a6c2e480170c32055404d42018672029c1d287b1086e00841df83dc831306bc00e82430c7e20dc2bf83cb0311072e2238b2282ff007413987f5063e013c2d7850b06b206bc3ac871f0f3a1f3402d8339014e0b341ec86c9074a05fc3fe84cd0296062408582010afe0f14108816d02fa18b431b81f103ea07340e585ca8423042c26681af1402174c44485e10d8210f40b88aa90c5a18c425386a1053613ca100c14b099a1c7c3ce87cd0dea00b431a816d164206020c4c1af003a090c31f862f106e2a0c2bf417f89aa1254294405f803a1d6413987f50b5e276c0bf85a500be1f1a0bfc01d0eb2081c3b982730fea00041ac84010312078204dc6790c42114c1af4001803a09cc3fa871f0f3a1f3402d87eb07fa1be431e863f0c8218dc41b860311ae0af40a3857b0afa199426483bf100e2d4c36887b10002042441987a3079a026a0a0c5af028102ce059801d12961d1438387490ac21b8c36c8823106e091c122810b02fd07f65388246837b06840ef40d1837203420cec3bf170902ce3ac801d00b60ce405381bd033a0d640fe82010b5e02cc11a8233079a0bd40a0831f07f6167437c863f106e15ec2be84b5077e2b7c2974201803a064a059c9db0a1602cc2a1856f1682017c18b83e10b3206bc122863d0c7e19dc41b857b096a14a426687fd1342121c3d8868d100507f62b986990462080407e833703ca2e6c3db844915d906f600e82730fe9067600e805b081a06741ef8b52833b1fac1fe8759033a08cc1e6814103270f7c403414185ea20cc0a083d1168215bc0c9419d8fd623341ef809a830f091c122810b030d064e2cf84f905960f645474187958e235c0de417f828e235c079417b8efa0792088c0ff0776101a071c4c915c1032e17880f0813715bc2b888070fd61d6404d8b4080c312344c7402f8f72086200ec20d00b600bc00e8775041e0844065880b03d60182065c05b02fe077c0a7805b0eea1e7c3e887210062202410987ed064e05ea018c963082e2cbc2da8b010f6620144ac823d0ffd007601882a7003900d608487ba806300c400e8035041e084406540358062007401787090ec600d2018c01d006200bc08887710422038c3ab82cd0e3a07ac19c80a707b200cc0848187043e20b2088c031041a00742b78571005e04441078211059607ac16681930ac21b8c36c8823106e235c3a287070e9206720c9c3170b5e07ac19c80a707b2017c2cc80330212061c2bd84b50a5e068c416418783d625e20c1c4b5103504ae2a78816822316bc0f5830f02221da43a0818700bd04461878741013716bc1fe805f862e0f64088401d805e1dcc108820f041a007402f850b03be053c161405f803a083419c80a700be077c12985a90bfa12642b483a103c2159c2b483670b4a0684238815880bf060c00ec031041a00bc3b98211041e103402f801d0136038e2b785710595026e16681b903ce026c51086f51579026e4a189f480f70d8c264812a803b01ec0f085ab012615a41cb81e701361c743cd87c90fd21ebc01081af03fa007437a85d304e9026e0ef81e1014e2cbc0ac8047014901ee206805b0ade15c40538b41100e2d4c18b875907b20444200807b014a079203dc773029e06bc03d88d701c615ea03dc5710ade2d043f583270eb20f6418b81e70f9a1c7c3ce8339014e1bd4411824d021210dc1d2809b0f7e12d403d409b9026026a088c5a5086613fc17a40e3896a15c42b78b41062e1f3438f879d080216642978195009a0d2402785d281370c5c0f387eb0dd21bd433b88230c520934084843307c22d8c46f405f881a00bc3b98211041e00c4106885f0f3a1c7c3e6811103ce06e4264805f0af6053c19587fd146e219a02fc02f0ee6083c108803110be1e7438f87cd041a04442b8856f16820b340c9875907b206e40f383fd081a13242bd86f50de2208c2ee8659049a042402f809b09ba164c50685168137200c0dc87cd0e3e08dc07187b080bf083c0dc81e70af61bd4411824d0b9218645008211068e017c0a886450135064e3108623106e190446b8473073d04461fe840d00b615bc2b88b41100e2d4c2d284fb09fe0444051875902830bd41ec883282230ff42a2836f169d017e37a86290972214c4ab834709be05042e34031805e016c01881eb00be1dd4107821100c3158402d879f0fa21c8437186d9104620dc46b857d0796067202fc031005e) (ReplayFast.packedGroup 6 0x824075c805002a1e1a057c5570f0e005440287c50f321c6c07587f9015e2004016833d0f5902be000873901d61fe41e387990e3606e42608581015e1ba437a86ef0de20bf4182830b060619dc31486a10cb21eb4289839d108a05140e78a1316b212dc22788c7012609a429a87e70566006446f8b61010503ae0008bbd0e7102de2d685a280ff15f4075857a80e718a4411824502c205a4073818f14c1004e03f8073010202dc009877f078e15e45a586ef0a9e19bc35087810c22231c1c38778816f133403fc785162a01ce009877f078e061a009c07f027e08dc2ae86d90d3e023c0c98013021a04fc047827906aa0efc1ed83d3145a111c03989d5046901ce25a84c911b212543c44013832608dc03f813f0e4e023c20685570ef2158401086d70dc61b6437088610bba20dc32d857d077e0d441aa83a704d20d641528413081e0c1c05b80b502de01cc3bd801300222d0c3c6416f82de08de2a5823482df05bc2c7823580221e32086c78500b6133410d810d08a9064e047886700fe04fc198819280ff103411a87810a9e004403f4235811e087e1be88c684372cac227421982b21e2a109c2290d09084614d84cd115d0806104875683771e2c39387870f0a07b44ff41a1899e060416b8454830b02844644159830a084c2b487890376124c3c28159111a0e04100878282b31de43c481bb09261e1410887870f02189c1438a13012605641c68ae70efd0566108877903761e1c3c08a130c4e1e2424987850f0608642a081df02b20f841f481a10b4a1e3210cc0391105084e3c48499037508464f4878884031dfc1e384a30ef107d603382ac8377159c0c2c185133a21720c2c85d0f12082c2d48a1713fa06ec3bf81ab011e1e140eb84cd1062051437786a111c61e1c24688750f0221440c241bb8f12082c2d489fd146a0f1c0ae81bb0f021bbc4b4866f0ef2262c3c28923076205d20ddc0610afa06ac1e3877e83570244433418587d21ba4377867710c21a84465820d03c2024c1b0853b155905764fe828b142d00e60c285f10f1a00e43bf839501121c2c3bd877702ba231c0eb878910d21e040a28785147208043c3877913f606cc0ef820d1375061601c877f011207d400887428073061401c85f10bda286c3c687870f1213940d980d2807306143c183c704221de401c83890ad6124c3c48305025f06cc53340398f0608443bc83c7030a1c2c3bd87770f020c9c0dd849309121e243c38627060a0a1c2fa811300720fac13584c9060a02bc0978441035506ee3c0828b04221de42b38179142d00e601c89b2835706ec0d58888842305040c2c785030a17ec3c3843b040208440168789098217ca108c78d0aa201fa100c5fb0f0e17c44b1878d14221e220c2c7850ef202140c2891b146a24dc56741858ef209b43c181f50b060f1c0c2878704020e243c08327068219bc377857b0982017c3c4420184da15a426b8a16830b08043c083890ad2061450b4201878e0c9c49b8b0483eb01fc55b885083e71934334419b802a152c36b86e30db2218441188370b1e1634122857b0a1e066a0f8c015047204fa03ec07d0e61072e0738a6081df086c0f980ef0b1d07260468354836326542ac4175899a1b720a0c497125903a600a87e100021cfa06ac62502c1033616082c909b102ee0d98a5080c320c43c2405b82961e12008c08f03ae016c0a08355029a0d5c1998331064a07541038b87000a002405d80610722260c06a813f032605d42ae86d70dc61b6436d8677104618a434f8837057a0042030c08f00b60754103814106ae0d5419981d7000a002405d83310522018406640bb817603a405e40cd86620e9c0668189014a0ca406e40cd824222ec07e80dc80c3023c0eb805b02820d540a681d500120ccc1988357040e00741ca806101ba03f445d80cc8283023c23140e9922e0372008c1b100221cdc06f87ee802306bc5d4814b02d2091402b82d502c2004410680e7029e063c0f2809306c605041b082ef01d106c63f180df0e6505d62a787e30fca01dc399405b82ea016c1a5894d01ae0efc5c3808f03ae00140628187827e2e120bac3db07a6016c165834b0662253406b820707ae2e1c047817503ae00140a680c501a905d60eb85690ad600140a685a9018a072444281870966055c0ba418789360c8c0ac405b87b60f4c047818703960b2c2b781b10a9212bc02d880305761ff202dc1d7001e0d4c1bd839500b622140ac8047046605fa0e5c3db07a61ad4165418787a60f6c0c381b10595061e0478761170e0efc1e983db0396061a0e6c4cd1101072e2ab857d04a21bbc2a6881310aa0df42b081eb0e71061e51681b1030e1e1a0dbc0f70149064e3c0812b0f0904fe0f481ed0e4d03563c5873d0fea01dc3fe406183260ccc2a3808f170e06dc0ea81d7110a035c06a800f00c204fc07b82fa80c3010c036815902ea01840e482e909660b2a0d8c56f1621064e04781d503ae035c5c64189866603320c3c6db135105fe2d385ab080d05de2a7895282df039c3b2414184c609941b140e3875a0d82064c1770d65016e3be88848063024c1f08364803b16ac4a74017836a25fa000c1e7003a005c000805b006220240dc80c90fee04541e380e28193000402d880b006220243cf87d10e42007406481b90386190418487b313e6293c3ff86e51009))) (q (ReplayFast.packedGroup 6 0x105a034c4cb06ee0cc414787a100d20c84134848680d307f43bd84cb06ee01a40f6872c80d304e40448431000a03141ea806889af152c2648adc83fb132c17882f303fa1f44239858b09771bf442a8bac88eb0a3c23a41fd86ee12ec26581e909ae07f2036c43100da10b226bc377066208342d1856f0ae20b2c267c3d515d1132e44687cc8977042421883d70e91121e17782ed090e158225cc3810ad112de1cd8568896719dc1e042c98aaa0bc417782c889630ff401742ff85e20bbc17682fe895f0e342b444a784862ae212ac2ef05da09b414f82550ab11286263812702760be42148258893f15543804237898208da105c5550415088e2d682228093155402440f981f22622115c5b10455021e1c98086893b11cc532440d881a17021d4c40d07510e8e20683a2886b10342e14407881a101a002c435000910be2178004886710cc002443188620012216c42d000910de21b8004826f04dc002413b82760012090c121000904960928004824f049c00243f987f200121e8c3d10009109e2138004879f0f3c0024139827200121bbc37700090e0e1c1800486ff0dfc00243998732001218cc31900090c7e18f80048847108c002442b8856001218ec31d00090c6e18d8004883f107c0024401880200121fdc3fb00090ff61fe8004862f0c5c00243d587aa00121ecc3d90009126e2d7800487af0f5c002412d825a0012098c1310009107620e8004892316ec0024425884a0012247c5b500090e3e1c7800487370e6c002448d8b720012245c5b300090e061c08004871b0e34002413382660012244c5ab00090e2e1c58004890f095414f447b878e2b12237c021054609542af43db8aae0f6c00282f105e6194c32b88610d26162c2378a6e872f0e5c00242ff864e0bfa237c11508cb1f442d6877a88c30bc417782ed07120e6c3dc8005078e0c9c0894417898210ec33e43db8f9a16ac2dc83c98fa200543bd43c3887607ca186c2f105de0bb401082a30ca60b2633b882f06ba14ec0f9420b89da01220f9c2ef05e6119a0bfca4b0fb903ce16083db09520f4a064c55d133e1b8c36c83c30792208c41b894101e500164cc876b01921cd423d878300021f5c00287f503d607cc3a88a7d02fd07ce064873508f61e0c00287f503d629c20e2c1eb17050616167827103e60c320bfc0110fed04462ea8abc819303242668bbd0fdd03260648783000a1fd40f4857b10361bd42a788230fc6005c37c40c996ee1d42021c26304ea11ba020c2bf0b4100162438735000a22c200bc20d0d0900162438735108a121c39a846508e21ea4230814d0fde073c0a28557000a005c00a8783159e0e1c09a8b6d0fad005e23284870e6a1fdc20b814d08c20024002848903660104021850b0fde1e0c0e289f70c7e1b1400b816f09ba0bf4038810902520924105820d030a15cc31c899102fe044416480c888cb05343f78461098205144944461829a1fbc26684870e6a119448f87e30fe6007445f87a9050e162421d8145089e1a7433b8461106a024c4d687d688cb155c4fe89730915088e111868b0ae61192243c4870fae000423d8782891700543fb448984121d421a6c14d0699121e24385570fee00543c18b870ea1121e0088750890b09e4190447d829627ba091c47d02460be2240c55b0dc6208c31489470df111fe15f859e80df168403783cc88fb131c12c822514a911ee3a88ac914d10656044819280d7096c0ca80f700d6013223cc2750612116a23bc39106a511d61bc836c845713fc11585a488e7152c00a401d93d20072230c461142511c62fd801c837711840dd437188c20dc2237c6510039013e230804e82f711840bd405f80be0072231c5650039114e467801c820b041400e4449916a0072223c863003911164e2801c884311842b64417926a0072209c4610c4d0ffe23085bc87ef118434d41dd83ba00721fac9c900390fce3df801c87df1af400e43ed91a600720ccc46103310f7e4f0801c87bb23a400e43db890200721e9c8bd00390f16502801c8767235400e43a7921a00721d2c4e300390e8645c801c873f28ac00e43878a1a00721beca4300390dbe561801c86bf28ec00e4359938600721a5c9090039055e0ab801c869311ec00e428f851e00721a3c4fd00390cde238801c8657140c00e43298a020072191c4f700390c3e23a801c8617118424e430989120072183c49100390bd6245801c85d3123c00e42db88c2141216ac48500390b0e23f801c858311f400e42bf89f60072157c47900390a9e23b801c852b11bc00e42938892007213ac445003909ce230829484cb11841494263890e0072129c48d0039090e43e801c847f1304288423d85b613d211bc6f30afd08d61c389b883270cc41be8350830f125446c416f89921b9a075c391068502be1c285688017081400588fa803b20ec0eb801d100603ac39c81ed015d03ae0758b770ea9043605089ce81d71e1c07587db00021ce400e88030eaa02040eb81e9015d03ae07588050f0e04343ed80ad800202b2086c091003a200c3c3891903ae05343fc81e9102d03ae0088754815f027c0a687f8813f27dc4bb401d90ba155c05787f1013e1f6c31d801d01d5027e05787f1013e246c39c80010eaa08243c3409f8b5616e42da88050f0e027c40040af821a1f6c05782090ea904362ab87550022) (q (ReplayFast.packedGroup 6 0x1a43e680030f6a0bbc176826d053e195434f84510a6a0952065c2750326032c3e48263029a295c22d40cb80d21f3417680cb0ac1064e03487cd03da04665de872c81d701a43e680030f6a046423d40af80d21f3400187b505720adc15a803d007600dc08980af0a96153c3e8802f09161dec000872d07061062057c11300d21f3417680af0f921564065c6df0cb205ba057c0690f9a000c3da849b09221f443bd849d047501a600187b505e6155c05787a1032601a40d883c7158a1a3c34a88610cb2298c3e885ad0b521dec47c87c880d3064c05787a100061ed417782ed00d20f1c562868f0d2619dc32b80cb0546247c010872c80d30ae415b82b5007a00ec01b80eb094e064c05787a105720adc15a803d007600dc2b48069070200ba075c0af0f420ae415b82b5007a00ec01b80eb097200ba0c9c0af0f42155c15c82b7056a00f401d8037022606c42b483810f72155407584a68227000c3da83c707562b12057c113015e000c3da892d0ad61cb41c280010bd21192089c0030f6a155c05781b1078e126424b87c90f821304437843e815f02bc3dc85670932125c18387c90f8215540fe40eb80061ed417782ed05fe09b429a8555089a007426087c880d3000c3da830d0e5a11842b4400385de03ac00187a104f61f34034872d0226159c1ed82ed0909044e034872d00061e840c987b901d609ec3e682f305de0bb4010830d0546094c18486570f921f04363823e80d301a400187a103261ee4075827b0f9a0bc417782ed072a022419083250cf616fc089432181120e543b0419384f61f341bd833100061e8403482ef05da0c84044819306a60efc1348afb15890c8639680eb00061e8401080030f4209ec3e682ef05da0a8c1ed888c81d7000c13d87cd05720adc15a803d007600dc0758ab9064209d4184834f0f720a442a982c10fa215ac2b3834d06b3164c2a4434f84f621d43e6432185720adc15a803d007600dc2a8832081d709ec3e682b9056e0ad401e803b006e0bac3e480eb0aa21f442d48555111a00ba075c2eb0f9209ec3e680eb069d0bae17982ed05d50d3e13d87cd05720adc15a803d007600dc1a78875005d0d3e13d87cd0aa6017c3e840eb85e60bb412982eb0f91000e13d87cd07220ae415b82b5007a00ec01b834f01d62ae41d28273000503ae13d87cd07220b24075827b06ca1f321a7c0eb04f61f341a783590f820d960fe88110f910d66198827b0f9a09e40488476869f09ec1e287cc81d709ec3e6839105720adc15a803d007600dc1ac802f01d61dec00a834f0fa10d662aa82c9860e15aa075c27b0f9a03ac3e88551078909ee15c82b7056a00f401d803704f6152c190427b85de0bb413d87a10ab20b24370826909b509ee13d82c8869f00443a442c980d20bc417782ed0ab21b5c37086770d2e10541df8749011e0d54192833106ba1ee2034c2f105e60bb403481b10592122c24887d109ae1f22164c2b9056e0ad401e803b006e0b24190c7d100220cea164c77b00d206c42a584bb14c506c63e6848d09120f22034c43100d20e9c16487c103620ff43e88b3914c506c603483a703620e3c1c5872d08c61e820d8c7b900d20e9c0d884870f4106c60d887c900d20e9c16487c106360c843bd81e90ab608ec36b86e30db21f4441786290d3e0f0c174835907e60afc0d184b502960d7a190c069074e0b243e082f305de0c8421d84670d621ab433f86fd14c61f4417882ef153e0d92190c1b10f9201a41d382e906421cb41a786d703da157a1a7c2f105de19dc430836514c6024c54e87d086430c6c0448139017e10dc08183cf05f2266a0d8c069074e0b243e082f305da13040d88510859301a41a787c908620ee43d0844706421ee417982ed09920b242884321871609e41988320877305341d382f305de0bb42ac86d70dc21b7c417865b0cb213c414f895f0a210d3e034834f0f4211bc3e6838d07810d3e1c58279092a23ac1a782cb07aa22744d0434f876a0ee41a7446f80d20e9c23188690e59118e17782ed03da11ba1d3c2b9056e0ad401e803b006e152c2a784b10fa101a603484cb09c60e9c23182ca882f07b448e43a789960e9c03483c10c2e1f442a5841688c70ccc1e78ae8878321fc3e643a789960e9c2b487cc874f1f041d381f3887615340f9882f07810e9e03484cb09c6118c1d382e906361f342168005077e0f3c165899b07660c8c0cb87b90a5216942a784b50fa22314531446380d2132c27182b9056e0ad401e803b006e118c3e684e10a96153c3e8802f0c2e0afc4da82ca89c31e8426582b9056e0ad401e803b006e13840178b1f00d2132c27183bf079e0b2c30b87d1120a298a271c31707aa10b2270c4cb00d2118c3e684878ab20bc417782ed090d132e17782ed071a0ddc1c7838b0f9a1ee439687a10996265a20bc76f14c501a617782ed00d21ee425787cd0a9e105c1c7838b0ab21cb43d084cb8dc2196c242c0210545105e0348417095e1f343dc854f05e20bbc1768485088e1e842ac84878dae1b8433b865b06ba0a7c19282690641121603487b9090a0b2616486c2890b1f2417982ed0992144220bc7c1082e10c625787cc882f1f2426080690f720bcc17685110d8e21544cb40698f92132c1bb833105720adc15a803d007600dc423806904ca15340fe8485157107f617982ef05da) (ReplayFast.packedGroup 6 0x1f7c2a680b50fc203bc3bf8199835e07a42ad86470dc61b640848823106e1be410685a50a422cc421941838a8e0cd415b8a0882cb124c2fe40f98b4a2c4c28f40ef816a1f8407780b50fc208a40ef81f3037e282a05ac1f3008a154417082d10fbe060c24a80f9177a1e9439881ed01da008437182510bba18a41df80330212105c05a80790126075c0ea8145049e261c0b240f9840a131c51280f905f1060e022814d05c207cc0c181bf05f2282c5964183808a0b8416887df03e6060c0cc873103da03b436b86d9105e218441b82970aa2206c15e84b509a2116429585330872137418d84670512162a0ccc19905c1060e17081830e620666241874c83071e9417082d10fbe07cc02285510b0607b401080ed0dc2196c0c1819885c301143bf829d802a0a6414e876705c61d3214eca970029066622f829d04d2281c0cc429983d60aa20f9c1f30e62088e5de804483e7011413182e501da1b6441b804504ea0256131857b096a116400783d2808b1f6404a87df008a1dfc072c1e9013d0116022809501ca1f7a0e9c14f08720b52072c2e10fb1011607281d3012a1f7c02287d9070e070409a89e717061f82072c0950fbe01140f6873101ca00da0e9c7d9012a2e043ef41b18dd615ea077c0e512d5038e0d78938812b01143ec82bb003901163ec87dd0e2601143f080950ece032655e86e90dea1bbc31a86a110c218dc0a581b313ea2b6c5a382c5034214f402a8a5d01de07ca04ac0c900161dfa022c0c90efe0bac3ef80450ece0814111404585d61f7c064877f0c1a1f743ec804502b60c1a022c0c90efe1f643ee84c50f4a0254182895703461d341048044812b1f740d980c90efe0bac3ef84b90faa0d0c1cd87310c1a1e942c187dd0fb21c4c3c8814b00420c2c04a8aa302c502560a584c50c3e188431186770c5e1a7c44086c702fa06040d082c508aa2ab401f814902da14ec0d8851509ea1aec35c85cd01d6025407141b180aa0a640d881d281930bac3ef87d90fba0bbc398814b03ce2ac44fb82f101921e92178c3970ad10bbe3ec82eb0fbe1f742b4839b113e1bfc3d242ed957e1b12175c7d913ee2b6c36c89b084f71534088411f8a9615343f08ab3045209ec08f4035806a10ca172c5670fbd04ee093813b00990b8e00a81e908e6205c55a87d885c32a3439842d18b6e007447f849305730aec3ec42b789a6135454a42b5872e0e0414842a9977a1cc2086c0210cbd02862a7810d0fda04dc05082fa821b153c3f68383021907760ee855885472ef43ff41dd81da1cfc2a6854f0fda0284451878d070e0774042802301790a0e1048133098d09ee0ab81de84ab0ccc1e7880c847f09e416888eb07aa0f3c59f40998f661ffc12a8239081a1ecc3ff8809036a0e6c2b5823f0fc202240eb814501320c2c2a3833113ee0a4431086c512c2137416a814f02c6003c00c8357084e031211fc86b047d095624784cd0af61bbc35082550fc221e414d825284ab1334136823f078e0514284423f95121d6a0a9c33108e9032636c8621089606e449c80750e6215843ef8899096d020e0a9808280d3173403440038006032203fc00300fd01ce00180728097000c02541cb8006072a0d4c003035108ee00185c880a3000c02841fd800617da0fac003137507ce0018b2083a7000c1f841b1800620a20cbc0030679064e00188888247000c1ad41198006198a089c003098503ee0018a3081e3000c32e40eb80061a0a065c0030cc902be00185d280d3000c2e8403d8006110a01dc0470da900de09184c6805f1b641e389ab1101001e2a688f48007000c3da82b9056e0ad401e803b006e00bc0038ab900d21dec000811880d3074c15c8037007a00ec15a82b704120cea003c00700d207cc3e6409b83d2156a017c00700d21f342a6814d0f820f0c355869f0535001e06587c1000e0bac3e4400781961f0403487cd00061ed417782ed005e1e84136829f0ca6218400387d10a96298a003c2ed01961f0401787a100061ed413682ef053e194c33b80af000e044c18b82bf013502be03487cd00061ed417887b90a9e03c204dc0af07fa26d404d402f800e044c18d4007800e00bc07d80eb0f4103ee01780cb01f61f02017c193000e032c3e080af00d21f3400187b505de0bb429a854b005e1f443d082bf04da264c226419381961f0405780690f9a000c3da82ef05da0ba43d0826d053e044c32a881f01f614d429b854b074e11341a087d1096a0efc15f84330f8614ba07dc0690f9a000c12a87b4800f032c3e08113000e0ba43d0814b0325001e13480cb0f8202bc03487cd00061ed417882ef01f60a0c00381f5096a06c429881a3032e0e641bf872d0f72153c58d86810cf218a434f814b03da0d7a0cbc0af00d21f3400187b505e20bbc158828f0f72153c1938b1b0cf2213440f86fd0682298c1df87d1085a10dc1fd819707ea0b2a0d8c0030f6a0afc25481b083eb02bc00187b50a520fcc19181b18fa20b2c2f483f9066a0a3c1bf836c81f7032c3e080af00d21f3400187b505c60b942948533057e0d1c3e8854b0bd209543d0837f086e03ec216402f85d202bc03487cd05720adc15a803d007600dc2a5854f0fa200bc15f828f076626d41ee82cb079a0c4c0fa82e081d703ac18d82e900d21f3400187b505e206c425980f083630a3c1bf82a88327)))) (q (q (ReplayFast.packedGroup 6 0x7a40ce80348093122c39388a303720ef2001c0250e56153c399854b0e7e153429a85430a8e09d439b804900de2a84001872700fa169c26e830f03720db416d826d0ce101f62a5873f041a15342a78733009201bc550872704ea1cdc09f81b9120e1822037c5470a860abc153888a8007152c39f8aa10e4e077c106813f00061582024c54d0a9e1ccc2a5873f0526100c16580250e560ff418283e104ea1cdc2a3806f04fe0122037c54d004a1cac13a873716a21cc2024c09106aa0efc20a8697046d00962a787330a961cfc2a6828f0092055c03785430a8e0a4c153829500fa1014201804d0596009413b807e80fb0fb40ed85a680df15342a78733020a054c2a5873f009201bc0c387310a6e01f20c3c157051e0dfc1f781db0146169c012831d066e0ac2082c06f0a9a152c39f854f0e6614dc1fe8aff0e6201f603e87370197053417a891080df153402481570a961cfc2a78733051e14dc2a2856f0ae20b2c13b80cb07be0bd439b810507fa10142ca804d004a0c54155837900fa01ba082c54d0a9e1ccc147853702a60db4398807d06fd032e2b78571059609dc2a28157051e0cdc2cc83ed0146009403fc315055901f61e384c10af21bbc33786a112ca0ec410d40498a9a152c39f854f0e662a841a58737027e158436c869f0589000e39180030e7e0124008873080931c1439486d9106e1b8c4118245057a069c12388d7028e07f4065400383e201243828729002a239403e86d9106e1b8c4118473000601fc0fe824c80fb1b5c4308b0d042a066a024c07d002a07c447286d9106e20c439b857b096a2af439d86d70cee11cc40c83390e5206a41d683af0392151c19881870e660414024872a839307c400a88e50dc6208c37c888717521b6441b87050396085c2f3872300fa20c439b86e10cb611cc40c83bf06461cac152826903910c8e1c5880c86430eb408c408388da020c23341258636049218bc809002a0562189c7ff002a1e12186c0010e6d0c2e1e387a485ff00e43934125824a0012079c27501e50bee1e3857885e70c140b789f70d89040e0818a9c83c716940f185a085e313044d240838882020a177c3270b210b1e2d482c685d70f1c44042e5878e128a171c6150eb50b86257874c85b71cc41bb8732859b18a434f835e81ff0eec07f8406856f0cc41bb835084ab0e2c12a42b381120d5a038c135038201c212dc229056509660f68a7a824f124412d812704b101ae035825881ef03dc0264127824e0be2159c89102ed0a8e2d8859908020be429742898b6215bc44d40c38732030a0dec391059103ae2468566812f0a1c1968363009203ac04b884e816f08a405b85a50ade06f416d424f864e0fa41cf4223872e11220cfc48b033d083e11488ab0b4a078e2b88406835b12440cfc13b04b904f6043880b03ba1b644fb82a281af0e0c46340d183d20342061c1db033e013449980c2810f2ef43ff80870fc2035c3d980990ace15a448f839b0fda21140a2813d01262074404825307ee06b209ec14503c2078c0cf8a0b04a620744044099977a026206bc0d70d0a242c0cf820e81af0e742b4892d093208e40428027108a003c06282b3081a10aa043cbbd011220d41ca8099010e009c0624087977a20d4044821f03ae0e540328099111e08e405c8395001e021c15980d70279083e5058470820302740f080850201082e26e892a83e703ac42740c3826e030a0dfc39b091215a20d6c287135a2c7410e4199912e19cc3d84125826e049402641938716060e18d84368027004c3a14143828608144ce417b84ea11620bbc4910272097208fc5b70039045e266858081df0f5c3ad40b58cb2209422a81850a350176272882f15b2212c388846c808b01143a6805d162a1cc202ec05d002e1f7426480b50efe07ac4ba40b580ba1d3400b87dd0412047c088406f80ba005c3ee80450366155c0378bbd074501be5de82750aae1cc41d481ed05ea0d2c1ef8561029e137437186df0c5219640b08513028a12d41b7405d80ba1dfc526874c80bb1f7c0228567092e1e9400b87dd036615a418482230e62079c010805d0c821cc40f3868700630e041b84017808a005c58087de802f03bc3bf81e9002e12d44bd81f2802f045c0f980170cda1f54077877f016a1f84022806f092612543ef87a505320a1c2ad86d70dc619dc41186f9041a168c018817a80df0114077877f0ace1f7c14c80b50fc2045c03784ff01de1dfc0f988ef14161b8c41189210df1045e05a87e1008a150c2b882b7141205dc00b87d503e601142a180b50fc215bc2b88a9513421e9414382cd01de15cc3b3866d0efe1c4c3c884930fbe0a644bd81af0332191c5c984bf0bea045c087820f032505de00b87d503e601142a180b50fc215bc2b88a9513421e9415b866d01de1dfc1f0859b0b32093c24987df0532077c2ad820b029e1b5c29d882f02ed005e05a87e1008a005c0c186b5035a100c15b8a95037e150c2cc824f88ae0b7429441bf81de1dfc02280170ace1f7c05a87e1035a100c15b829907fa01bc2ce8685035e2a1439841ad802e159c3ef80ef0efe02d43f081f30a9a06bc0f488ef0c8e1b8c36c8109104620dc37c820d0b461a142b981ad0af9005e05a87e1002e0ff40df401781de1dfc02284930fbe07a445186e31046037c37c80170e6106fe0f980450926) (q (ReplayFast.packedGroup 6 0x1a43ad85ad0e86037c00086430e9a19644d281f90e8d01a602c8753002e1d5c26481b310da0f841f4874f137e1d1c132824b15e21d32016c0590ea6005c3ab84c9036600b43ad886d07d21d3c4df88690e8e092c3a6402d80b21d4c00b87570b5a21a40a0802d0e85016600b875702b6005c3ab84c90366155c02c80690e4611c43a3807d0e8600543ad89f709121b144d2407d80d21c8c238874700b2005c3ab8707047216b4246875b16a203243a68143111d01a602c80170eae13240348747037a0b241e2874d072e1d3c00083c705d61d0c11b86790d2216b42ed82e280d3052c00b8757036601a4180893880d3016400b875703ce1d0c179848c80b3052c00b875703661c1c2b383070e8e01a4391802100fa058c57c814f0e86015c550805901921d6a03ec0170eae06cc31086230d3e1b1c23e82f105c101a62b480170eae155c25b8b51176d011e14080f2805b1d1c3a68305078e06d4533401d80d2007408a805e803b1d6c00b880b003a01f407287fe803b1d6c00e8a4d0f19007600b880b008e1f8400e87b3005a07ac3ad80ed0dc618a4140808d06aa151c199826108ba0514071407d8f1a1244141402d805a000407787e080d3005c40580ed0dc6208c5d4805f8f1a29343ad4047800200b63c6849105061d6a00ec38b0636125413c897d04aa08fc4758b3f04e613541be4017803a00b4285801702b2047c48082bb0e6d00b6285801702b216dc01682d1111a011c00e8370805b011c034805f021600b2034c50b002e05644808753165229a202fc50b002e05642db805f095e0b4202fc05f0a16005c0ac85b7092601a4141875280d300b413682530a16005c0ac85b70972133449786a50cb60084150828705061d3a02fc50b002e23fc0ac402d8a16005c0ac802d0a16005c0ac805f12021eaa02fc50b002e056415d811e808f142c00b811f02b100b624c88fe802f00b400b8557002a007439f80df002e123c03f402d802e155c11c802d0626005400e80e910221ecc39f86410c46079c086402d802e00742ab80150e7e2c0424780e910221ecc08a81e70042037c0d789850c82024c3018623148e247200ec0170aae142c00e8493005a056400a856702820262016c901003b007424784b6803b005c285802d023e005c285801d0b6e00b60438158803b005c2ab8569106a0e741c48045003a1ecc1458198803b2dfc00b807d05161ffa00bc5a9002e00b400e804702ca017c05887ab0ad20e243f28287064e1e5c38c8421078e17d442c86e90dde19dc41786570cde0d744c089c106820fac197826b007a020c235819102a201a2058c01700be011c19c802d02160c2c1084047803a16a441a85a9008900762d4801d008a16a4285804702b2007402f8017005a0344580810b016500762d4801d111a0dc200bc0b1002d034639580010f49005e285804702b216a425b80d1160200742b484af01660e0400b84cd000224bc399869d064e127a068c5a9096e142c02381590e560004257804481630e5c16340478bfa02c4023407d82960874352865b0d3a19dc1368287068a0c9c346839b053e103c5824047808e08a42d481e101a22a8408f85a901a613fc5054047845216a403e8177008e13fc48f81e281a708bc47e40d1953a06dc4f380b10acd02de1838566810f155c00a8086816702443ec40a58ac6164c16040a1837202ca029c39100a50246186878480ff155c2578569073603a201dc02f100e1f7401d809110120c5c03f8807002a1fec050856b0ace0b943d7838502ba1fa2050c7fb078e0b944d587af0af22c5c18340918fba00ec0178807012218341a185ad078e2a8454e814f012602843fd8243092e02dc3d7810306ce1fa4105820e8143084425183070f5d0246017880700761f743cd871d0f12000439d87570102075c0a687fb032e0aec23887ae807700bc403809109121f740df85690e760e040008789153a00ec0524091805e201c051831680af08841f288c3040a01aa017c7dd012200bc39d879b01421b8c36c88230c5220dc051878903d206bc37c814717520af446b80e701e2184c3ab811b0102015c49b81688147080442e40a191461e242ac854b0a9e028410987e8805f1cec0518789177a1cec01789970ab21fa42a582131011028e39d8bbd01ca1fea00dc01b152102463ee875700021e241048865151a1fea03fc20110c900ee023822d0076067a03eca5504b901be09d8a190456108c151406d836629b2018c4c50dcd00460188568800715342a5873f00061cec15f854f0e660044398806f0e4e08a447e89a700da0f8408482f680df0044398854d0a9e1ccc001873b0a961cfc15f81e911461b8c36c8823106e2164036820d0df101b624d83fd0b4900d624d83fd08fd009617483de8023152c008873e8007153c399854b0e7e0094395800307c20ff401a8731002300443914035860a0f1c26488c08007152c39f800304521c9c10680d08007153c399854b0e7e000c31c85a70b4a296c2a2856f059600d42458727027e01b439882db099d01b619c8049970a1eec1df80f4806b00940bc872a8007009439581790a961cfc2a6832b0006153c399803506922a840f2813f06d6028c1b48359033a01b201ac54b0e7e1534194832b09ba153c39980490b4615142b883750596028c18c80350e4e067c0d180d2806b) (ReplayFast.packedGroup 6 0x25407a87df00ea00740798043006a00bc07c80d501ee1b8c41189270386039c31481b900422a040b38a5f031e012a07cc731177a03ca07bc0f50ac21f7a01ac3a1006a0a4206ac0f503d21f7a04ac0f50fbe03cc13a88a30db220dc04a80f5047210d402240498c96192427a404381e603d43ef8075003a08e42b78571008a2a542c98049086a010c13184d5029e05ec1e9814505ba14b40d181e901aa228a024c0f50fbe01d400e8573008a126c01780f303d22ef402440f580ea155c07a8899008903d600b87dd157e005c3ee80f30c7e1b1406f80330e6205043d240f3857203cc3ef8075003a011424480170fba1f64262823902fe27dc0d286c50e620bc423887a481e703943ec4023916e008a078c231003901d600a829d00ea07143ec40ef88220c82045c08b000d03b624d801c81d70ff400e40e9878e128c3d840e38f160084180865e81c305343fe878b035e05144fb80c10c42251a069c28f055500a61cc802881a303840034029805204dc06240798cde227c1cc832712ca01e41ce80d110ce1ff2068c6a1155902c62468222815b124425040a5946e075204ccb87000d023e00b850b092201fc5a9408d83be07840ab80f6810f10f425e844e810302043bc4083835e06cc3c4408180661e22009c0130f1501fe00a878a80fb0be40bb4025837e009203dc081000d01c6094800680df0f1c0ba4069825a001a005c00b0ee5017e1048006808f0f5c0034033836613244d2401d803a001c09e8b770f19007601981dd0e7e007456088088083023c003403f8266001a019c80b00661cfc012c025010e00e2019c0a700661ffc02f81ab01d100ce020880b002e20240a580470f1a1cbc0198569095e1fb41cb87e10f6622a403c803e808f202c00b8809029601040d987210002079c4fb863f0c421b1454081c3049a2be40b785c7030a0b4c4394041814e202c00b8809005a1e34074804115621ffa020c017101206cc0fc87b30992037c57a89a4807f29a40034033891a12e2016ca4d000d00965bb800680471584262814b0dc61b64314869f0176047401f8149047a0552003c0250eb6001c3ab80690ea600b43ac80330ac21b8c31480231542053c05d4007800e1d6c012c0690ea600b43ac80331705001e003874f00d21d4c0168759006604aa003c0230452008c0128a9f000d00960348753005a1d6401185b10066158436b882f0082168421d84dd0a9a2a8c2344007804616c44eb88210e96001c3a68331005a1d642a18047057e00942d28747080a0be416f81950e46244c03c83550d5e1f4a023c02d0eb201a45c087528067001c3a6802d0eb207b43918089043e1d3c2a789f9008d008e011802d0eb21d0c037803312f501be03484cd0ea501a600381ab0e9901662a6833e806700b40f4875880471d0c0d7802d0eb207a42b086e310461be410681df029e2b043ab802d0eb2158437186290db2001c3a689f702c21d4c0a2827504c623ca003c023005a1d6402c80070eb6008c0168759006607a43a14033805a1d6410980330e9e1b644cb4007805a1d64003854b022100ce55f8006804700b43ac8acd000f1d5c0168759006607a40f687430e46001c1c381c1026a279c034831f108a008c004807080d300b43ac875b0a9623d2019c75700d201bc3a9807b005a1d642b086d9106e001c016875903be055c0198741029a23ea019c33903de21642be813b035a0efc0e08387006501ee0038263005a1d642b086d9106e1b5c430820d04521d6c2a5858d09ba10a40e0857b10b212d4248852a80d31d5c3a180690ea601be016809f0eb101a60008723005a1d642b086d9106e1b8c411800704ea0af437c8ba9028e02b410680e70eb60e841428069052e1a141484069800e1d6c15f802d0eb2158436c883711ae1b5c33b87450e8e00943a783270a9e0d7440c83c703e501761f18a78800f00b43ac81b1000e1d0c0008723099a011e5de8752801b050c42e4007805a1d640068b6f000d0036266875310ce011c266875309921d5c10284b5005a1d642a681cf00f200b43ac8339010a0034391845f092a156412887470dc60efc0f680210bba21dc0194047899a21943a94007805a1d643ad8007005a1d64023827b0ead011e016875904b6011c02cc1ed0e45011e01687590ac21b6434f86e30c52122c14482291542053c14d8753008e0be420080f8808f122c12e81ad00de08ac26a83fb0e9500b602c8753005a09d418483a50486011c02e874d069a2dac052854880bb01643a9802d0486011c2d68743074a013c00b8757099206cc00083c70e46160423886f10e8e19644d2404780b21d4c01683a50486013c1848275002e1d5c26481b30eb6011c3a682fb0dd21bc412786590e9e26fc4d28746808f0c2400b8b6b008d013e00b8489056a1112016c0170eae01643a984c90366155c016804f0ace15a424b8747134a1b1402e872305d62eda02ec0170eae06cc264804f00b21d4c0168567092e1d1c4d286c70cae1b1441b830500420dcc3a7888d05f61d32027c02d00b21d4c00b875700ba159c2b484af092e0e043a687470e9e0ffc1938287009e024c03d405d805a005c3ab80590ea613240d9875b00fe154427287430a2612e4361874f01d6125c5d7805c805b155c0168489091a1d6c00a8742805b005c3ab80590ea613240d9802d0e46))) (q (q (ReplayFast.packedGroup 6 0x52c3bc89ff01e6010415b87810522153c2af86e30db218a434f825903a6287200dc0ed0a1613340a5809513fe03cc00d877906360ba429881a30042157c2a7878106fe03ac22940218dc60b3436c401b899a27fc0a5802104da205422a85350a9e027435386a5144e0f2c314865b051a006c152864f0cd20c42011c0830f12052c4e586c712fe1334011400180720004285808f00fa012c04a8047008200cc00b800901c61ec2019c1930716048409886cb009a03dc054400180a6000404a8037001213340a5857b0dea1bc441180590066201a01bc037001100060048001006d016e2a7878101d6041408e405380221e2a01cc009013e00e201bc14b035e00dc37a88308073009403d80e103ad00de4118073049900160028436806b040c01a400990ba002402f8784805f0224014c1d7001e01d2004c02f0e6e079c0148009006e25ba004c029047206bc017873703ce02cc04880390f2e1c6402982b70fca153c2ae833f0c8e1b5c37186d90ff6042433b88230c5220dc15e800900861db42be857b14fa291416c80ef02322b4c11d83af032618641b087ab0156025c277400980120762029c1e7022a25ba014c7fd002a08e401780b3005200ce1c6810d0ad100a63fe80170ff600bc39b81e7047202cc06f80290c860efc32c803300a61eaa017c239007224dc02d87fd03d206bc0538081005e158449d86e30db2216c039408180b61ff411c803903d206bc10f87e50a9e1202032c39900790186038804d020a023202dc2390072009400b87fb03ae05e43d58471073a231c032827313ea0bf401e80b9001e0aaa01cc07b008202ca01bc2390002025408a804680531ff400b81f70ff5002600480d0800b00a4002852f076a04a40734029807200dc01484b5077e275201bc06100b6098404080390a9e00da054c105023d016e1da83b700b5027629a8537008a09b4583408185ce136425484ad007203b425a83bf024a047c075820d110218fc02e8ba50f0100e600b809d00ba02a405a87fd05ce2d0425584a9095a023c1df803904220ba4092811f0586046c061807d010100e625a83bf002e027405a87fd00ba1e2c2bf86f50c5202a41738b41095a023c0148211029606bc0b0814f007102a600b80a8813b005c04e80a980ba01fa04ec3b7076a018402d4081808e0112030c4a905ce018203ec0170a16012c000878a80c304ac165405b81da049201bc4b5077e274a014c0610052124402d402980c200a40f482e7077e04ac03d8a2d01ae134c3c087850a9e0734459402980c20b9c1df8017011e00dc03f810100fa2d0405a84ad09521ff4034807b023e0494082841d009a02fc01481db042200e203ecbbd019900de01b806080b704e402f812704be016c17c40378272023c00b84b5077e00dc2148225063e01f406580050f620e3c3ef857f0dde19bc35086110ffa04ac05a407d806e040c11383b5083a10640944037811e00dc09c807d013a020420e89ce8103033c0834061802e018439e805d027d018600b81e703da1e2c02ec05f0159016e03d892503a100460ac805b0022056c3c24011802206ac04a405b802e020c0ac84c905fe017400880950eee1c2c0de83a50ad21de43c2805b10ba00844fb86210d8a058c4d2814f0e5e077c29180c9041a10e43ae81f503f62bfc3c0405d802202541c6839102b2005c1768080803b1294078801c809f05cc3158aa4807b009c5cf40398526042c09282d501d60a42008c03d02b20bfc42e84c905f61bcc34b86bf078e1bbc33789f10de2196437a8635028600e400880170eee1c2c0418081078a1e04193834104d211e40a2863302fa0b5c413403d807200440274039802200f401c80b70ef100e60ac87850e1621740a180c9002e020c02d82ff00722d4423e80210d4e18a406d8a14807b21743c280610de61a5c37786a10cde1bd431a814302b2131417f80170eee1c2c01e83c70d7e27c4041814b02922d1c0d085c50bbd00f60ac870b01921cba008c85d01b200440ac803d070a132417d86ef0d4225c4099403d8f020c9c20982ff01b2004414b81590e1613241e382fb0dd21bbc37886f3028619dc337869712ca27c41a08123007a01741f180a911bd048e3c0832709920bec377866f078e0d0416789f4807b048c01e817109be17aa06cc0d900220e5c0ac8a11026722843c240d980220e5c39785688023004409987810ef20a1c17f8159002e1bb432b86c70101004606c872f00720042099c135097205640998778826b03640ac87790e5e04ce18283c7025d036e39784b881b3005c04180d902b1013e1848243009e15aa003c0db000d037606e80068243048400341318262001a096c3d9000d04ae1e88006819f033c00341298b06102a00ec5a7003904962cf801c823f168400e411d8b4a007208dc40100390446245801c821b122400e410b86520072082c2330039040e114801c81f3165c00e40f789fe007207ac4f9003903ce15f801c81cf167400e40d58ade007204bc555012d032e1cc8124816b005c4de4095805e1dfa03ac38f056501ae3d880170f5d016654085d903722cd457c80b480971cf400b873a806b077c03581e0805f03d43ef81e9005e03cc0d78a85055100be07a87df01e601d400e804509360a6407a87df006a0164017403581e609d406580348087081c00340358f4a) (ReplayFast.packedGroup 5 0x40048019003607a4001881680371cf402586ff0e560aec0de40198022002407280050112075c0a2821f00220754080800100120ce40d784cd00861dcc2bd82bb168e1ba437a86ef0de21bcc030802b0cee18d435086590d2e05f4133817102da007c56d81a108aa14d4134801d00360efc00c401f872600f200ec3550312037200dc06b04e201244294019883600643f580170fd100662938b3701f500160048011000a07a40a581af0036042404a8001078e133408b86f50dde208c31a86a1049205f4133829b041a05ac046807100961c1400c801f0ee5006e0048005002207a40a581af012a00041e384cd022e1bd437786f10c6a1a8432c817d12e2099c00d804b0e0a01b400f8149010e0634027401b801200041e381170de2196426686ef0d4225c400d814b035e1bd431a817d02d6099c3748677003a1dcc010871f01d2007c01d82e9010a009c05e8235018a024c3f58079087214d44d782c0803f052c26681af078e045c37a863502fa05b40b886ef0d4205244b886f10cb2007c37940218012052c000806f099a06bc1e381170dea18d40be816d02e21bbc350814904ce25c437886590de6005c238803b0e1e007e470806d09ea1aec35c86c10b9a044c05780c707ce09f200ec4a501e20074101868501fd006e26e80f300da00ea002c009013e004404a80010012052c0d783c7000a133408b803b00962d9c37a86ef002e043c41186350c5219bc122818102fa08340c5868503be1fac0a7893102be09bc0284011800200440094019894a010c0ff40058372052c26283c713ee030408b80a1025e188437a810f060602ec0b48635031e01440c040018002044402f803480030004002813f00f6006404a804700510066000800503d204fc0348019000200140f4813f00f6035c3c08009099a153c0a5826d16e6115200cc0650ef10016029800103ce00240a58005131a012c08684af0ad21cc41cb8acf0e55001602981af001201a403d80250202035c3f58019011e001400f801b0052025200fc3990305006e193879d001213340a587b104da115443986a70d4a00ac31a865b0bb603441a0824100860f2c3b980fb003e01541524005811e01a4095812d1682035407a811f024a02a420e841f009a031403380048033009403d80d70fd6014c00c8095008e00ba00cc80713ee1b1401882fd0c4201a40d7814b00360efc56787b10732031421b842f003203e44a281628037201c03482ef00ca1ec2000c0090002039401c8727001200042ab814b099a008c076801b008e00cc18d8193024204c402680f700b606ec174855f0a62068c01040338e4e008c00d8047099a)) (q (ReplayFast.packedGroup 3 0x3240054007800200540298003001200140038a110161001e38f8001002a014c002803f0006142c004805f142203243b9800d00ae0f9411088c302ae095c51b81c700c6019c0e8831d01a2001c007842501a603f2006c399007e00f2002c001002a014c04c80030002005400480050e260324006400580020054029805f00121024001c0050022000a002c00500ba000400b807f002700042a589f900110046008802d0f110046000800903d22e0a002c02d000600042a5800910621bbc42a85570136004a001c0030002005405182188007000400a821900be005c0524001805a000c008800100ee0022001c011000a) (ReplayFast.packedGroup 1 0x458867002600240018001002a014c006814b000a12342578045159e000400a805300060024003870f00150036000801500a6000c004871f0017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462697 : (runProg 6 (evenMask 217) (s2462697,get4 s2462697 0) p2462697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h20 h22 h30 h44 h52 h58 h61 h62 h64 h66 h90 h91 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462697 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4158,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1496 u89 89),Z2418,Z3433⟩,⟨(R u90 Z478 90),(R u66 Z1758 66),(R Z2644 u123 123),Z3724⟩,⟨(R u71 Z748 71),Z2023,Z2843,Z3885⟩,⟨(R (R u22 Z1102 22) u30 30),Z2255,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4071⟩⟩,⟨⟨(R u20 Z161 20),(R u91 Z1580 91),Z2464,Z3509⟩,⟨(R u91 Z529 91),(R (R Z1842 u44 44) u52 52),(R u37 Z2703 37),Z3778⟩,⟨Z788,Z2060,Z2891,Z3937⟩,⟨(R u71 Z1174 71),Z2271,(R Z3259 u123 123),Z4103⟩⟩,⟨⟨(R u71 Z320 71),Z1623,(R u57 Z2499 57),Z3616⟩,⟨(R Z596 u92 92),(R u101 Z1891 101),(R u62 Z2764 62),Z3825⟩,⟨(R u1 Z814 1),(R (R Z2138 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3964 u14 14)⟩,⟨Z1228,Z2330,(R Z3314 u126 126),Z4120⟩⟩,⟨⟨(R u71 Z362 71),(R u37 (R u1 Z1666 1) 37),Z2594,Z3665⟩,⟨Z704,(R u101 Z1934 101),Z2808,Z3863⟩,⟨(R (R u20 Z992 20) u52 52),(R Z2193 u44 44),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4053⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2382,Z3373,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4164,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u90 Z1538 90),Z2432,Z3439⟩,⟨(R u90 Z482 90),Z1787,Z2675,Z3752⟩,⟨Z758,Z2030,Z2858,Z3907⟩,⟨(R u7 Z1139 7),Z2259,Z3231,Z4075⟩⟩,⟨⟨Z185,(R u91 Z1586 91),Z2480,Z3515⟩,⟨Z547,Z1865,(R u101 Z2729 101),Z3784⟩,⟨Z795,(R u57 Z2070 57),Z2906,Z3946⟩,⟨(R u20 Z1187 20),Z2275,Z3295,Z4107⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z1630 u30 30) u64 64),(R u121 Z2525 121),Z3620⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1901 101),(R u62 (R u22 Z2768 22) 62),Z3829⟩,⟨(R u20 Z868 20),(R (R Z2143 u44 44) u58 58),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3969 u14 14)⟩,⟨(R (R Z1234 u84 84) u86 86),(R u62 Z2343 62),Z3319,Z4124⟩⟩,⟨⟨(R u71 Z367 71),Z1712,(R Z2616 u52 52),Z3691⟩,⟨(R u7 Z714 7),Z1957,Z2815,Z3873⟩,⟨(R (R u20 Z996 20) u52 52),Z2205,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4057⟩,⟨(R u20 Z1412 20),Z2388,Z3384,Z4143⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1556,Z2439,Z3449⟩,⟨(R u90 (R u66 Z486 66) 90),(R (R Z1813 u67 67) u97 97),Z2681,Z3759⟩,⟨Z775,Z2035,(R (R Z2880 u52 52) u64 64),Z3918⟩,⟨(R u7 Z1148 7),Z2263,(R (R Z3235 u61 61) u64 64),Z4085⟩⟩,⟨⟨Z288,(R u91 Z1592 91),Z2484,Z3530⟩,⟨(R Z569 u44 44),Z1869,(R u101 Z2742 101),Z3791⟩,⟨Z799,(R u121 Z2093 121),Z2910,Z3951⟩,⟨(R u22 (R u20 Z1194 20) 22),(R u37 Z2285 37),Z3299,Z4111⟩⟩,⟨⟨(R u7 Z335 7),Z1636,(R (R Z2565 u52 52) u58 58),Z3651⟩,⟨Z690,(R u37 Z1907 37),(R u62 (R u22 Z2773 22) 62),Z3833⟩,⟨(R u20 Z921 20),(R Z2166 u122 122),(R u57 Z3010 57),(R Z3973 u14 14)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2359,Z3327,Z4130⟩⟩,⟨⟨Z386,(R Z1734 u2 2),Z2627,Z3712⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),Z2830,Z3877⟩,⟨(R u22 Z1032 22),(R Z2220 u123 123),(R u121 Z3143 121),Z4061⟩,⟨(R (R Z1469 u30 30) u61 61),Z2395,Z3390,Z4148⟩⟩⟩,⟨⟨⟨Z141,Z1568,(R (R Z2460 u44 44) u64 64),Z3501⟩,⟨(R Z514 u27 27),Z1819,Z2690,Z3763⟩,⟨(R Z779 u14 14),Z2052,(R (R Z2884 u52 52) u64 64),Z3927⟩,⟨(R u71 Z1165 71),Z2267,Z3251,Z4093⟩⟩,⟨⟨(R u7 Z311 7),Z1606,Z2488,Z3610⟩,⟨Z577,(R u37 Z1880 37),(R u62 Z2755 62),Z3820⟩,⟨Z803,Z2117,(R u57 Z2922 57),Z3955⟩,⟨(R u20 Z1200 20),(R u101 Z2313 101),Z3309,Z4116⟩⟩,⟨⟨(R u7 Z341 7),(R Z1654 u92 92),(R Z2589 u122 122),Z3656⟩,⟨Z697,(R u37 Z1913 37),(R (R Z2804 u86 86) u126 126),Z3859⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2170,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z3977 u14 14)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2370,Z3335,Z4134⟩⟩,⟨⟨Z440,Z1752,Z2636,Z3718⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),Z2834,Z3881⟩,⟨(R u22 Z1083 22),Z2251,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4067⟩,⟨(R Z1473 u61 61),Z2409,Z3425,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4159,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R Z1499 u89 89),Z2420,Z3434⟩,⟨Z479,(R Z1759 u97 97),(R Z2645 u123 123),Z3739⟩,⟨(R u71 Z749 71),Z2025,Z2850,Z3886⟩,⟨Z1129,Z2256,Z3211,Z4072⟩⟩,⟨⟨(R u66 Z178 66),Z1583,Z2470,Z3510⟩,⟨(R u91 Z538 91),(R (R Z1843 u44 44) u52 52),(R u37 Z2710 37),Z3780⟩,⟨Z790,Z2061,Z2892,(R Z3939 u14 14)⟩,⟨Z1182,Z2272,(R Z3260 u123 123),Z4104⟩⟩,⟨⟨(R u71 Z321 71),(R Z1627 u30 30),(R u57 Z2503 57),Z3617⟩,⟨(R Z597 u92 92),(R u101 Z1892 101),Z2765,Z3826⟩,⟨(R u1 Z830 1),(R (R Z2140 u44 44) u58 58),(R u121 Z2939 121),(R Z3965 u14 14)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u62 Z2332 62),(R Z3316 u126 126),Z4121⟩⟩,⟨⟨(R u71 Z363 71),(R u37 (R u1 Z1672 1) 37),Z2606,Z3666⟩,⟨(R u7 Z707 7),(R u101 Z1936 101),Z2810,Z3864⟩,⟨(R (R u20 Z993 20) u52 52),(R Z2194 u44 44),Z3095,Z4054⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2383,Z3375,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4166,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R (R Z1550 u86 86) u126 126),Z2434,Z3443⟩,⟨(R u90 (R u66 Z483 66) 90),Z1788,Z2676,Z3756⟩,⟨Z764,Z2031,Z2859,Z3909⟩,⟨(R u7 Z1143 7),Z2260,(R (R Z3232 u61 61) u64 64),Z4076⟩⟩,⟨⟨Z247,Z1588,Z2481,Z3519⟩,⟨Z551,Z1866,(R u101 Z2732 101),Z3786⟩,⟨Z796,(R u57 Z2074 57),Z2907,Z3948⟩,⟨(R u20 Z1189 20),Z2276,Z3296,Z4108⟩⟩,⟨⟨(R u71 Z332 71),(R Z1631 u64 64),Z2541,Z3632⟩,⟨Z628,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u62 Z2770 62),Z3830⟩,⟨(R u22 (R u20 Z877 20) 22),Z2144,(R u57 Z3000 57),(R Z3970 u14 14)⟩,⟨(R u57 Z1253 57),(R u62 Z2346 62),Z3321,Z4125⟩⟩,⟨⟨(R u71 Z368 71),Z1723,(R Z2618 u52 52),Z3707⟩,⟨(R u7 Z716 7),Z1958,Z2817,Z3874⟩,⟨Z1023,Z2211,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4058⟩,⟨Z1413,Z2389,Z3385,Z4144⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1557,Z2450,Z3469⟩,⟨Z493,(R (R Z1814 u67 67) u97 97),Z2684,Z3760⟩,⟨Z776,Z2049,(R (R Z2881 u52 52) u64 64),Z3921⟩,⟨(R u7 Z1149 7),Z2264,Z3239,Z4087⟩⟩,⟨⟨(R u7 Z303 7),(R u91 Z1597 91),Z2485,Z3531⟩,⟨(R Z570 u44 44),Z1870,Z2748,Z3801⟩,⟨Z800,(R u121 Z2096 121),Z2911,Z3952⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z2299 u61 61),Z3300,Z4113⟩⟩,⟨⟨(R u7 Z336 7),Z1646,(R Z2566 u58 58),Z3652⟩,⟨Z691,(R u37 Z1909 37),Z2780,Z3835⟩,⟨(R u20 Z924 20),(R Z2167 u122 122),(R u57 Z3011 57),(R Z3974 u14 14)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2362,Z3328,Z4131⟩⟩,⟨⟨(R u1 Z389 1),(R Z1735 u2 2),Z2630,Z3713⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1974 7) 37),Z2831,Z3878⟩,⟨(R Z1049 u5 5),(R Z2221 u123 123),(R u121 Z3144 121),Z4062⟩,⟨(R (R Z1470 u30 30) u61 61),Z2401,Z3403,Z4149⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z1569,(R (R Z2461 u44 44) u64 64),Z3505⟩,⟨(R Z519 u27 27),Z1822,(R Z2695 u84 84),Z3764⟩,⟨(R Z780 u14 14),Z2054,(R (R Z2885 u52 52) u64 64),Z3929⟩,⟨(R u71 Z1167 71),Z2268,Z3253,Z4095⟩⟩,⟨⟨(R u7 Z315 7),Z1611,(R u57 Z2490 57),Z3613⟩,⟨Z579,(R u37 Z1885 37),(R u62 Z2758 62),Z3821⟩,⟨Z804,Z2124,(R u57 Z2926 57),Z3956⟩,⟨(R u20 Z1201 20),(R u101 Z2317 101),Z3310,Z4117⟩⟩,⟨⟨(R u7 Z342 7),(R Z1655 u92 92),(R Z2591 u122 122),Z3658⟩,⟨Z699,(R u37 Z1915 37),(R (R Z2805 u86 86) u126 126),Z3860⟩,⟨(R u20 Z971 20),Z2183,(R (R (R Z3074 u52 52) u58 58) u64 64),(R Z3979 u14 14)⟩,⟨(R u91 Z1384 91),Z2373,Z3337,Z4135⟩⟩,⟨⟨Z444,(R u66 Z1753 66),Z2639,Z3719⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),Z2837,Z3882⟩,⟨(R (R u22 Z1097 22) u30 30),Z2252,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4068⟩,⟨Z1477,Z2411,Z3427,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4161,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,(R u90 Z1527 90),Z2427,Z3436⟩,⟨(R u90 (R u66 Z480 66) 90),Z1765,(R Z2646 u123 123),Z3746⟩,⟨(R u71 Z751 71),Z2028,Z2855,Z3895⟩,⟨(R u7 Z1135 7),Z2257,Z3229,Z4073⟩⟩,⟨⟨(R u66 Z180 66),(R u91 Z1584 91),Z2473,Z3512⟩,⟨(R (R Z541 u67 67) u73 73),(R (R Z1844 u44 44) u52 52),(R u37 Z2716 37),Z3782⟩,⟨Z791,Z2064,Z2902,Z3944⟩,⟨(R u22 (R u20 Z1183 20) 22),Z2273,(R Z3262 u123 123),Z4105⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1628 u30 30) u64 64),(R u121 Z2516 121),Z3618⟩,⟨(R Z598 u92 92),(R u101 Z1895 101),(R u22 Z2766 22),Z3827⟩,⟨Z864,(R (R Z2141 u44 44) u58 58),(R u121 Z2940 121),(R Z3966 u14 14)⟩,⟨(R (R Z1230 u84 84) u86 86),(R u62 Z2335 62),Z3317,Z4122⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1677 1) 37),Z2613,Z3670⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),Z2811,Z3866⟩,⟨(R (R u20 Z994 20) u52 52),(R Z2195 u44 44),(R (R Z3099 u122 122) u123 123),Z4055⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2385,Z3380,Z4141⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1553,Z2435,Z3445⟩,⟨(R u66 Z484 66),Z1791,Z2678,Z3757⟩,⟨Z765,Z2033,Z2862,Z3911⟩,⟨(R u7 Z1145 7),Z2261,(R (R Z3233 u61 61) u64 64),Z4078⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u14 14),Z1589,Z2482,Z3527⟩,⟨Z557,Z1867,(R u101 Z2734 101),Z3787⟩,⟨Z797,(R u57 Z2076 57),Z2908,Z3949⟩,⟨Z1191,(R u37 Z2278 37),Z3297,Z4109⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1632 u30 30) u64 64),(R (R Z2562 u52 52) u58 58),Z3635⟩,⟨(R (R Z651 u69 69) u73 73),Z1905,(R u62 (R u22 Z2771 22) 62),Z3831⟩,⟨(R u90 (R u66 Z910 66) 90),Z2145,(R u57 Z3001 57),(R Z3971 u14 14)⟩,⟨(R u57 Z1254 57),(R Z2351 u14 14),Z3322,Z4126⟩⟩,⟨⟨(R u71 Z369 71),Z1726,(R Z2619 u52 52),Z3708⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z2824,Z3875⟩,⟨(R u22 Z1025 22),(R Z2217 u123 123),(R (R Z3104 u92 92) u122 122),Z4059⟩,⟨(R u20 Z1414 20),Z2392,Z3386,Z4146⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1562,(R (R Z2456 u44 44) u64 64),Z3470⟩,⟨Z497,(R (R Z1817 u67 67) u97 97),Z2685,Z3761⟩,⟨Z777,Z2050,(R Z2882 u52 52),Z3923⟩,⟨(R u71 Z1161 71),Z2265,Z3240,Z4089⟩⟩,⟨⟨(R u7 Z304 7),(R u91 Z1598 91),Z2486,Z3534⟩,⟨(R Z571 u44 44),(R u37 Z1873 37),Z2753,Z3806⟩,⟨Z801,(R u121 Z2102 121),(R u57 Z2920 57),Z3953⟩,⟨(R u22 Z1197 22),(R u101 Z2304 101),Z3307,Z4114⟩⟩,⟨⟨(R u7 Z338 7),Z1647,(R (R Z2567 u52 52) u58 58),Z3653⟩,⟨Z692,(R u37 Z1910 37),Z2791,Z3854⟩,⟨(R Z943 u27 27),(R Z2168 u122 122),(R u57 Z3013 57),(R Z3975 u14 14)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2366,Z3331,Z4132⟩⟩,⟨⟨(R u1 Z398 1),Z1750,Z2632,Z3715⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1988 71) 101),Z2832,Z3879⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),(R Z2222 u123 123),(R u121 Z3149 121),Z4064⟩,⟨(R (R Z1471 u30 30) u61 61),Z2404,Z3420,Z4150⟩⟩⟩,⟨⟨⟨Z159,(R Z1574 u27 27),Z2462,Z3506⟩,⟨(R u91 Z525 91),Z1831,(R Z2696 u84 84),Z3775⟩,⟨(R Z782 u14 14),Z2055,Z2887,Z3931⟩,⟨(R u71 Z1171 71),Z2269,Z3257,Z4097⟩⟩,⟨⟨(R u7 Z316 7),Z1612,(R u57 Z2493 57),Z3614⟩,⟨(R Z593 u92 92),(R u37 (R Z1888 u5 5) 37),(R u22 Z2760 22),Z3823⟩,⟨Z808,Z2126,(R u57 Z2927 57),Z3957⟩,⟨Z1202,(R u101 Z2320 101),(R Z3312 u126 126),Z4118⟩⟩,⟨⟨(R u7 Z343 7),(R Z1657 u92 92),(R Z2592 u122 122),Z3661⟩,⟨Z700,(R u101 Z1932 101),Z2806,Z3861⟩,⟨(R u20 Z973 20),(R Z2191 u44 44),(R (R (R Z3075 u44 44) u58 58) u64 64),Z4050⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z2376 u126 126),Z3339,Z4136⟩⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u26 26),(R u66 Z1754 66),(R Z2641 u123 123),Z3721⟩,⟨(R u71 Z742 71),Z2011,Z2839,Z3883⟩,⟨(R (R u22 Z1098 22) u30 30),Z2253,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4069⟩,⟨(R Z1494 u89 89),Z2414,Z3430,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4162,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u90 Z1532 90),Z2430,Z3437⟩,⟨(R u66 Z481 66),Z1773,Z2674,Z3749⟩,⟨Z754,Z2029,Z2856,(R Z3897 u14 14)⟩,⟨(R u7 Z1137 7),Z2258,Z3230,Z4074⟩⟩,⟨⟨(R u66 Z182 66),(R u91 Z1585 91),Z2477,Z3514⟩,⟨Z546,Z1854,(R Z2722 u61 61),Z3783⟩,⟨Z794,(R u57 Z2067 57),Z2903,Z3945⟩,⟨(R u22 Z1184 22),Z2274,(R Z3263 u123 123),Z4106⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1629 u30 30) u64 64),(R u121 Z2519 121),Z3619⟩,⟨Z618,(R u101 Z1896 101),(R u62 Z2767 62),Z3828⟩,⟨(R u22 (R u20 Z865 20) 22),(R Z2142 u58 58),(R u121 Z2942 121),(R Z3968 u14 14)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u62 Z2341 62),Z3318,Z4123⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1678 1) 37),(R Z2615 u52 52),Z3689⟩,⟨(R u7 Z713 7),(R u101 Z1939 101),Z2813,Z3868⟩,⟨(R (R u20 Z995 20) u52 52),Z2203,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4056⟩,⟨(R u20 Z1411 20),Z2386,Z3382,Z4142⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1555,Z2437,Z3446⟩,⟨(R u90 Z485 90),Z1799,Z2679,Z3758⟩,⟨Z768,Z2034,Z2863,Z3915⟩,⟨(R u7 Z1146 7),Z2262,(R (R Z3234 u61 61) u64 64),Z4082⟩⟩,⟨⟨(R u66 Z284 66),(R u91 Z1590 91),Z2483,Z3528⟩,⟨Z558,Z1868,(R u101 Z2738 101),Z3789⟩,⟨Z798,(R u57 Z2080 57),Z2909,Z3950⟩,⟨(R u22 (R u20 Z1193 20) 22),(R u37 Z2281 37),Z3298,Z4110⟩⟩,⟨⟨Z334,Z1635,(R (R Z2563 u52 52) u58 58),Z3645⟩,⟨Z688,(R u37 Z1906 37),(R u22 Z2772 22),Z3832⟩,⟨Z917,(R Z2164 u122 122),(R u57 Z3002 57),(R Z3972 u14 14)⟩,⟨(R u90 Z1331 90),Z2356,Z3324,Z4127⟩⟩,⟨⟨(R u71 Z370 71),Z1729,Z2624,Z3710⟩,⟨(R u7 Z720 7),(R u37 (R u7 Z1971 7) 37),Z2829,Z3876⟩,⟨(R u22 Z1028 22),(R Z2219 u123 123),(R u121 Z3142 121),Z4060⟩,⟨Z1447,Z2394,Z3388,Z4147⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1563,(R (R Z2458 u44 44) u64 64),Z3475⟩,⟨Z500,Z1818,Z2687,Z3762⟩,⟨Z778,Z2051,(R Z2883 u64 64),Z3925⟩,⟨(R u71 Z1163 71),Z2266,Z3247,Z4091⟩⟩,⟨⟨(R u7 Z306 7),Z1603,Z2487,Z3589⟩,⟨(R Z572 u44 44),(R u37 Z1879 37),Z2754,Z3818⟩,⟨Z802,(R (R Z2112 u73 73) u97 97),(R u57 Z2921 57),Z3954⟩,⟨(R u20 Z1199 20),(R u101 Z2310 101),Z3308,Z4115⟩⟩,⟨⟨(R u7 Z339 7),(R Z1653 u92 92),(R Z2588 u122 122),Z3654⟩,⟨Z694,(R u37 Z1912 37),(R (R Z2801 u86 86) u126 126),Z3858⟩,⟨(R u91 Z961 91),(R Z2169 u122 122),Z3052,(R Z3976 u14 14)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2368,Z3333,Z4133⟩⟩,⟨⟨Z410,(R u66 Z1751 66),Z2633,Z3716⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),Z2833,Z3880⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2250,(R u121 Z3150 121),Z4065⟩,⟨(R (R Z1472 u30 30) u61 61),Z2406,Z3424,Z4152⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z1579 u27 27),Z2463,Z3508⟩,⟨Z526,(R (R Z1839 u44 44) u52 52),Z2700,Z3776⟩,⟨Z787,Z2057,Z2889,Z3933⟩,⟨(R u71 Z1172 71),Z2270,(R Z3258 u123 123),Z4101⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1614,(R u57 Z2497 57),Z3615⟩,⟨(R Z595 u92 92),(R u101 Z1889 101),(R u62 (R u22 Z2762 22) 62),Z3824⟩,⟨Z809,Z2135,(R u57 Z2928 57),Z3959⟩,⟨Z1217,Z2329,(R Z3313 u126 126),Z4119⟩⟩,⟨⟨(R u7 Z344 7),(R Z1658 u92 92),(R Z2593 u122 122),Z3663⟩,⟨Z702,(R u101 Z1933 101),Z2807,Z3862⟩,⟨(R u20 Z991 20),(R Z2192 u44 44),(R (R (R Z3076 u44 44) u52 52) u58 58),Z4051⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R Z2380 u126 126),Z3372,Z4137⟩⟩,⟨⟨(R u66 Z477 66),(R u66 Z1756 66),(R Z2642 u123 123),Z3722⟩,⟨(R u71 Z746 71),Z2022,Z2841,Z3884⟩,⟨(R (R u22 Z1100 22) u30 30),Z2254,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4070⟩,⟨(R Z1495 u89 89),Z2415,Z3432,Z4157⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462697 ok2462697)
