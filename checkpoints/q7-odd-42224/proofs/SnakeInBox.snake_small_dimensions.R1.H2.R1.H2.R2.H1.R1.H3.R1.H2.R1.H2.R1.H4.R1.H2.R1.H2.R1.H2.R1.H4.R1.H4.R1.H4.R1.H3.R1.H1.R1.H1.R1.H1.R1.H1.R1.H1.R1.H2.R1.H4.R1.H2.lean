import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2480438 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (lf 1335331) (lf 98531217821735768159698950) (lf 9076870068535266394310)) (node (node (lf 112710479093893) (lf 109961632350236) (lf 112710479093893) (lf 112710479093893)) (lf 127555161342088) (lf 1712335) (lf 16040943847)) (node (node (lf 46732801187861) (lf 13423370312) (lf 46732801187861) (lf 46732801187861)) (lf 1499315) (lf 8255168603) (lf 2089211)) (node (lf 1286173) (lf 69823350956079) (lf 9371950412022486253726) (lf 3293455))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 55528357404707) (lf 468418346611146760) (lf 15638257865)) (node (node (lf 1302663) (lf 13892943916) (lf 1302663) (lf 1302663)) (lf 486415151055273996) (lf 14027399313) (lf 17248936145)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 68725718605853) (lf 69827243532351)) (node (lf 4228128799) (lf 12819292319) (lf 123709890961569) (lf 3277089))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 1695949) (lf 16040943787)) (node (node (lf 10805715081) (lf 117659824472116) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 51132995510293) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 15034081376) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1107989974220062870) (lf 139103053766813) (lf 9408965512754617893054)) (node (lf 14966841503) (lf 17248559281) (lf 15504023779) (lf 3211583))) (node (node (node (lf 110511187370117) (lf 109961363914776) (lf 110511187370117) (lf 110511187370117)) (lf 12282355879) (lf 7315628109) (lf 16980484325)) (node (node (lf 14161191059) (lf 126456051843126) (lf 14161191059) (lf 14161191059)) (lf 12953460909) (lf 9076770979996205891734) (lf 17114783959)) (node (node (lf 119307817394325) (lf 125358687682646) (lf 119307817394325) (lf 119307817394325)) (lf 2072749) (lf 69825364451415) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 55530236715013) (lf 125909316706469) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1106053) (lf 1106053)) (lf 6644097059) (lf 8486466157489704943750) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 117658213859356) (lf 918828892453707908) (lf 918828892453707908)) (lf 11611234467) (lf 1712209) (lf 16040911023)) (node (node (lf 86321931657363) (lf 688195) (lf 86321931657363) (lf 86321931657363)) (lf 1466515) (lf 16846135515) (lf 68727732019293)) (node (lf 414348759850500108) (lf 11732417495893667069982) (lf 53332622934096) (lf 3227925))) (node (node (node (lf 4630683653) (lf 1597575) (lf 4630683653) (lf 4630683653)) (lf 55528357404677) (lf 8560262142083443769540) (lf 1908937)) (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 5839167571) (lf 15906513073)) (node (node (lf 84023517438318590189256710) (lf 13422461000) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 30239925518358) (lf 68725987057741) (lf 69827176415294)) (node (lf 4228112407) (lf 140200551833775) (lf 9445746397716005191888) (lf 3211559))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 125906229436549) (lf 1925327) (lf 59930565189677)) (node (node (lf 14027071633) (lf 138550545711156) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 50583239688212) (lf 2056439)) (node (node (lf 18143619768341) (lf 15436734566) (lf 18143619768341) (lf 18143619768341)) (lf 1564827) (lf 139103053652125) (lf 17249067233)) (node (lf 35736342749213) (lf 581699) (lf 15504007331) (lf 3178821))) (node (node (node (lf 13490069641) (lf 117657945423896) (lf 13490069641) (lf 13490069641)) (lf 8486322024707295297670) (lf 15906513101) (lf 16980484269)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (lf 1450129) (lf 123709622509721) (lf 16577650871)) (node (node (lf 972861642219094152) (lf 125359358771296) (lf 972861642219094152) (lf 972861642219094152)) (lf 16980123829) (lf 105785658223678075989245982) (lf 3326211)) (node (lf 123705863954585) (lf 97926090784102505085681668) (lf 1044961022799544484) (lf 3244381)))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 57729259986953) (lf 57731273498697)) (node (node (lf 385031) (lf 138548935098396) (lf 385031) (lf 385031)) (lf 1417261) (lf 12396576851988690042896) (lf 9372022478413690945710)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 3557179412) (lf 14967070875) (lf 68727664902236)) (node (lf 14832378013) (lf 12953575583) (lf 53332622835744) (lf 3277079))) (node (node (node (lf 13221568645) (lf 1695751) (lf 13221568645) (lf 13221568645)) (lf 11611185315) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 2214731785) (lf 100067638165556) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 5839151123) (lf 1153052362330144944)) (node (node (lf 118207768879251) (lf 126457259802696) (lf 118207768879251) (lf 118207768879251)) (lf 100617327796375) (lf 51132995575837) (lf 140204310388959)) (node (lf 10805829783) (lf 4362584112) (lf 9445746397715736690848) (lf 3326247))) (node (node (node (lf 1630343) (lf 17046757502) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 1543675923) (lf 13087719478) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 51682885648406) (lf 2056419)) (node (node (lf 17593863929864) (lf 17047347326) (lf 17593863929864) (lf 17593863929864)) (lf 1581237) (lf 1135030266232406172) (lf 17249050817)) (node (lf 35736342732825) (lf 1630403) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 42334217805837) (lf 138548666662936) (lf 42334217805837) (lf 42334217805837)) (lf 11879637129) (lf 15906611405) (lf 130307497500845)) (node (node (lf 46731190509587) (lf 12885590080) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 123159866687640) (lf 8389615707)) (node (node (lf 1270064574955216914) (lf 126459138850916) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12148121757) (lf 140202833862871) (lf 3227913)) (node (lf 123705863938201) (lf 125907571875973) (lf 61029808136231) (lf 3244383)))) (node (node (node (node (lf 1597603) (lf 12080701492) (lf 1597603) (lf 1597603)) (lf 15235113123) (lf 57729796874249) (lf 128108608659657)) (node (node (lf 9961593105864873607174) (lf 105564659515436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 59926672416781) (lf 15101206733) (lf 16040960177)) (node (node (lf 810733704834072708) (lf 15435874371) (lf 810733704834072708) (lf 810733704834072708)) (lf 12148056213) (lf 68725987057755) (lf 1153060609606910172)) (node (lf 14832345229) (lf 140200686117047) (lf 123710025212065) (lf 3277083))) (node (node (node (lf 11074183301) (lf 1106004) (lf 11074183301) (lf 11074183301)) (lf 125906229436579) (lf 876623) (lf 4501501009324950700074)) (node (node (lf 5436088337) (lf 109963242962996) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 14430134419) (lf 1153051262549885104)) (node (node (lf 100615985488019) (lf 1695828) (lf 100615985488019) (lf 100615985488019)) (lf 855784546461073558) (lf 105181121531399715726917660) (lf 9445881521099734106302)) (node (lf 12819095707) (lf 4362469408) (lf 7181475939) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 100065759117336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10847144912193109417990) (lf 7315529805) (lf 16980484331)) (node (node (lf 3422740499) (lf 12214501430) (lf 3422740499) (lf 3422740499)) (lf 12953460911) (lf 122609976533143) (lf 1859763)) (node (node (lf 88520954929289) (lf 15435874388) (lf 88520954929289) (lf 88520954929289)) (lf 1482925) (lf 53332690034719) (lf 3187075)) (node (lf 53330676293661) (lf 46734412161093) (lf 486445941139456068) (lf 3244363))) (node (node (node (lf 95117487743109) (lf 100066027552796) (lf 95117487743109) (lf 95117487743109)) (lf 96768164659336) (lf 663631) (lf 69826438324271)) (node (node (lf 29138736029701) (lf 126456722931776) (lf 29138736029701) (lf 29138736029701)) (lf 12282405043) (lf 6376104027) (lf 16980599003)) (node (node (lf 10671579283) (lf 139653412798566) (lf 10671579283) (lf 10671579283)) (lf 1564735) (lf 140202699612319) (lf 3162383)) (node (lf 123705863905425) (lf 1630279) (lf 495453140528185382) (lf 3309933))))) (node (node (node (node (node (lf 286727) (lf 3342703) (lf 286727) (lf 286727)) (lf 2617548835) (lf 127008023060679) (lf 9076870068535266394278)) (node (node (lf 112711552835717) (lf 10469629980) (lf 112711552835717) (lf 112711552835717)) (lf 127555161325704) (lf 1695943) (lf 17114718443)) (node (node (lf 46732801122309) (lf 647235) (lf 46732801122309) (lf 46732801122309)) (lf 12282388643) (lf 6107586587) (lf 2056427)) (node (lf 51129505521685) (lf 69823350956063) (lf 1843297) (lf 3326223))) (node (node (node (lf 4630585349) (lf 548871) (lf 4630585349) (lf 4630585349)) (lf 55528894275619) (lf 114912455614661) (lf 15638241481)) (node (node (lf 1433735) (lf 11543412780) (lf 1433735) (lf 1433735)) (lf 11611185293) (lf 15101206673) (lf 17248936113)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 53332555767885) (lf 69826438225983)) (node (lf 6375612447) (lf 17114325175) (lf 123709890896033) (lf 3178789))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 15369412773) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 11879456905) (lf 123157382692916) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 50583239802948) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 15301640271) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653868811560468630) (lf 139103322218701) (lf 17249067261)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 15772459235) (lf 3244351))) (node (node (node (lf 13490004101) (lf 10201194520) (lf 13490004101) (lf 13490004101)) (lf 15503581351) (lf 3984911095072614285324) (lf 15906676941)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 11879686289) (lf 9076798002144061472918) (lf 17114783927)) (node (node (lf 720660063086346376) (lf 126458199326806) (lf 720660063086346376) (lf 720660063086346376)) (lf 2072733) (lf 69825364418591) (lf 3260675)) (node (lf 88521357631641) (lf 55531042086981) (lf 130307497435301) (lf 3342673)))) (node (node (node (node (lf 1204357) (lf 10200743943) (lf 1204357) (lf 1204357)) (lf 3422904355) (lf 1646665) (lf 9076870067985174806694)) (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (lf 15772000427) (lf 53331750395977) (lf 17114718383)) (node (node (lf 99516071190675) (lf 1597524) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 14832853147) (lf 68727664902236)) (node (lf 414348759850450956) (lf 11732696719070564040734) (lf 436900847076114464) (lf 3277077))) (node (node (node (lf 4630814725) (lf 13422362631) (lf 4630814725) (lf 4630814725)) (lf 55528894275589) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 2214731789) (lf 126455380754476) (lf 2214731789) (lf 2214731789)) (lf 3288719399) (lf 6107603027) (lf 17248886993)) (node (node (lf 84023517546408279781031942) (lf 117661166649416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34088551759894) (lf 53332555702301) (lf 69826371108926)) (node (lf 6375596055) (lf 140200551833759) (lf 8302034753247350751392) (lf 3227943))) (node (node (node (lf 1122439) (lf 16912449543) (lf 1122439) (lf 1122439)) (lf 8412526040113556504708) (lf 1794243) (lf 68726792478765)) (node (node (lf 14027202705) (lf 139650057355316) (lf 14027202705) (lf 14027202705)) (lf 35737416622125) (lf 1761367) (lf 2023651)) (node (node (lf 17593863946260) (lf 16912449615) (lf 17593863946260) (lf 17593863946260)) (lf 1466523) (lf 1008927827197264028) (lf 17249067201)) (node (lf 35736342749209) (lf 680003) (lf 8634112179769926238370) (lf 3227973))) (node (node (node (lf 13490135177) (lf 123155503644696) (lf 13490135177) (lf 13490135177)) (lf 11879637157) (lf 14832738501) (lf 15906480301)) (node (node (lf 29138736029715) (lf 109964048269376) (lf 29138736029715) (lf 29138736029715)) (lf 12953460881) (lf 119311441666201) (lf 2056315)) (node (node (lf 972865490711134344) (lf 126458870415456) (lf 972865490711134344) (lf 972865490711134344)) (lf 12953428125) (lf 123710025195735) (lf 3350935)) (node (lf 123708011454623) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 11543085063) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 57729796874309) (lf 7047274569)) (node (node (lf 385055) (lf 139648446742556) (lf 385055) (lf 385055)) (lf 59926672416811) (lf 12396644407632502292496) (lf 16040960233)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (lf 29140413874196) (lf 9224371956933029675162) (lf 8389492828)) (node (lf 10537312397) (lf 17114341567) (lf 53332488618016) (lf 3326231))) (node (node (node (lf 10000375941) (lf 1105999) (lf 10000375941) (lf 10000375941)) (lf 12148056227) (lf 8560262142083443753096) (lf 7449960547)) (node (node (lf 3288473609) (lf 105565196386356) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 6107586579) (lf 1071986469257216176)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 68725718556701) (lf 140204310388927)) (node (lf 12819112095) (lf 4362584096) (lf 9445746396616225063072) (lf 3195179))) (node (node (node (lf 1122313) (lf 85772107743256) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 1679437) (lf 68726792233005)) (node (node (lf 3422724115) (lf 109963377180726) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 47834259308566) (lf 2056403)) (node (node (lf 88520954929301) (lf 14362001492) (lf 88520954929301) (lf 88520954929301)) (lf 1581229) (lf 1826911) (lf 17248821441)) (node (lf 53328528777241) (lf 1728707) (lf 59930430971973) (lf 3342663))) (node (node (node (lf 9887797112474236461060) (lf 139648178307096) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 15637733513) (lf 14832738445) (lf 9298226494919463764140)) (node (node (lf 46732801122323) (lf 117660629778496) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 119311374549144) (lf 8523833451)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 16980025517) (lf 123710025162911) (lf 3326217)) (node (lf 123705863938193) (lf 125907840311429) (lf 495453140528414790) (lf 3277151)))) (node (node (node (node (lf 873787397950718084) (lf 12214255623) (lf 873787397950718084) (lf 873787397950718084)) (lf 8338730055520019054755) (lf 468418346611163204) (lf 15638257893)) (node (node (lf 1187975) (lf 11543273516) (lf 1187975) (lf 1187975)) (lf 216197523944275980) (lf 14027432081) (lf 17248936169)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 99517749035156) (lf 53332555816989) (lf 2089087)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 141302345490649) (lf 3178785))) (node (node (node (lf 13221666949) (lf 14362001415) (lf 13221666949) (lf 13221666949)) (lf 12148121765) (lf 876611) (lf 16040960235)) (node (node (lf 5436219409) (lf 12080242740) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 14698569875) (lf 1007715)) (node (node (lf 118208171532435) (lf 14362001487) (lf 118208171532435) (lf 118208171532435)) (lf 1107989974220161190) (lf 105181121517887267174711324) (lf 9445881521099733975230)) (node (lf 14966579355) (lf 12953575601) (lf 6778806307) (lf 3244337))) (node (node (node (lf 9740205138888510980100) (lf 105563317338136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745419427) (lf 5436448781) (lf 15906726061)) (node (node (lf 5570224147) (lf 117659958689846) (lf 5570224147) (lf 5570224147)) (lf 12953460909) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 119307817394327) (lf 16912449620) (lf 119307817394327) (lf 119307817394327)) (lf 1482909) (lf 69825498701911) (lf 3195139)) (node (lf 35736342700049) (lf 55530505183301) (lf 486445941139456036) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 127555161342116) (lf 647239) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 138551351017536) (lf 46732801155093) (lf 46732801155093)) (lf 1482931) (lf 6241869907) (lf 2072827)) (node (node (lf 14698143899) (lf 139654889193596) (lf 14698143899) (lf 14698143899)) (lf 35738356211759) (lf 140202699579551) (lf 3211535)) (node (lf 123708011454617) (lf 56630687899719) (lf 495452590436827174) (lf 3211631))))) (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 2886000675) (lf 7896134315035445444742) (lf 8781695141208057757862)) (node (node (lf 112711552966797) (lf 13892812828) (lf 112711552966797) (lf 112711552966797)) (lf 1342130966160039970) (lf 1827023) (lf 16040943791)) (node (node (lf 83417800140907063963435012) (lf 1695811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388627) (lf 14967087323) (lf 2056411)) (node (lf 144131132739452940) (lf 69823216672815) (lf 53332690051153) (lf 3178773))) (node (node (node (lf 2483134469) (lf 1597447) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 119311039013061) (lf 1908965)) (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 8265082710607389065360) (lf 17248919785)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 34088551858214) (lf 68725987057749) (lf 69827176546398)) (node (lf 2080595991) (lf 17114325167) (lf 141302345441489) (lf 3227941))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 15369281669) (lf 1925325) (lf 1941613)) (node (node (lf 14026940553) (lf 125356405981236) (lf 14026940553) (lf 14026940553)) (lf 16040583343) (lf 50583239802900) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564851) (lf 123709890863261) (lf 141304359002337)) (node (lf 1318945) (lf 1597507) (lf 15369789603) (lf 3277119))) (node (node (node (lf 10268844169) (lf 13892780056) (lf 10268844169) (lf 10268844169)) (lf 15503646887) (lf 14027432133) (lf 15906676909)) (node (node (lf 14161207443) (lf 139650191573046) (lf 14161207443) (lf 14161207443)) (lf 12953460881) (lf 9076798001593970114710) (lf 16577781975)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953493677) (lf 105784551419033653416149022) (lf 3285391)) (node (lf 123705863954589) (lf 55530505150469) (lf 1062977070778040516) (lf 3293523)))) (node (node (node (node (lf 1335429) (lf 10201653272) (lf 1335429) (lf 1335429)) (lf 3615787041520735256611) (lf 44535120453701) (lf 1908841)) (node (node (lf 647185) (lf 125354795368476) (lf 647185) (lf 647185)) (lf 11745452195) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 99516339626131) (lf 14362001475) (lf 99516339626131) (lf 99516339626131)) (lf 29140480991253) (lf 14967070931) (lf 8389607532)) (node (lf 10805813403) (lf 12953575607) (lf 53332622934048) (lf 3211543))) (node (node (node (lf 10000343173) (lf 13422878792) (lf 10000343173) (lf 10000343173)) (lf 10773132750418740527108) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 3288473613) (lf 138550008840236) (lf 3288473613) (lf 3288473613)) (lf 4228259887) (lf 5704933395) (lf 17248886961)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 68725987057693) (lf 141304358887615)) (node (lf 6375858207) (lf 1581121) (lf 9445746397716005191840) (lf 3260711))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 1925315) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 105565330604086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 52232641372183) (lf 2023635)) (node (node (lf 13745371906056) (lf 16913129596) (lf 13745371906056) (lf 13745371906056)) (lf 1400987) (lf 1135030266232520860) (lf 141304358772929)) (node (lf 53330676293663) (lf 811075) (lf 1876069) (lf 3342661))) (node (node (node (lf 7379382255801213173892) (lf 125354526933016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11208532105) (lf 15906480325) (lf 139104127590605)) (node (node (lf 46730922074131) (lf 12885549120) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 123709622395033) (lf 8523849851)) (node (node (lf 972865490711117960) (lf 138553498501216) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980123821) (lf 140202833862875) (lf 3178761)) (node (lf 88521223381137) (lf 125907840344261) (lf 1062977070777794724) (lf 3162463)))) (node (node (node (node (lf 1335443) (lf 11543830572) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 44535120437257) (lf 7047258185)) (node (node (lf 647199) (lf 98967589650476) (lf 647199) (lf 647199)) (lf 26941055082509) (lf 123709085556937) (lf 17248936173)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 29140413874196) (lf 1810525) (lf 17249050861)) (node (lf 121506572181645) (lf 106115691372719) (lf 123710025212121) (lf 3195163))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 15369281699) (lf 647245) (lf 8255299691)) (node (node (lf 5435957257) (lf 12080144436) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 102157552558725185994768402) (lf 1153052362329948336)) (node (node (lf 118208171548823) (lf 139651399532616) (lf 118208171548823) (lf 118208171548823)) (lf 135802505322647) (lf 68725718491165) (lf 140203773386943)) (node (lf 14966595743) (lf 35738289045536) (lf 1859683) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 94568200896536) (lf 40133852209157) (lf 40133852209157)) (lf 10846928735012479320070) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 5570207763) (lf 12214460470) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 51682885550102) (lf 2056371)) (node (node (lf 84122774184073) (lf 15033172052) (lf 84122774184073) (lf 84122774184073)) (lf 1581213) (lf 53332690034775) (lf 1157564759124213952)) (node (lf 35736342732817) (lf 1859779) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 9887797121270329483268) (lf 94568469331996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879620745) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 123159866572952) (lf 8523833435)) (node (node (lf 10671595675) (lf 139653278580836) (lf 10671595675) (lf 10671595675)) (lf 16980025501) (lf 140202833862815) (lf 3178765)) (node (lf 123708011454621) (lf 918844288368394372) (lf 495453140528414758) (lf 3318163)))) (node (node (node (node (lf 1089541) (lf 12214919222) (lf 1089541) (lf 1089541)) (lf 1351717) (lf 468414498119122952) (lf 15638257865)) (node (node (lf 1302673) (lf 13087637548) (lf 1302673) (lf 1302673)) (lf 486415151055323172) (lf 15101206729) (lf 16040927441)) (node (node (lf 30238247673875) (lf 16912449603) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 68725718605909) (lf 69827243663455)) (node (lf 1302559) (lf 140200686117023) (lf 141302345490641) (lf 3211553))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 876635) (lf 15906726115)) (node (node (lf 2951695242168969035784) (lf 13893009460) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11745452199) (lf 51132995624981) (lf 1007699)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220161174) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 12819095703) (lf 17248559295) (lf 7181492323) (lf 3260721))) (node (node (node (lf 9731907717) (lf 10201096216) (lf 9731907717) (lf 9731907717)) (lf 12282290339) (lf 6241755205) (lf 139104127639781)) (node (node (lf 5570256915) (lf 123157516910646) (lf 5570256915) (lf 5570256915)) (lf 11879686289) (lf 8191327264458147414166) (lf 1126035161941164210)) (node (node (lf 119307280507017) (lf 17046683732) (lf 119307280507017) (lf 119307280507017)) (lf 2072757) (lf 53332690001951) (lf 3219847)) (node (lf 53330676293657) (lf 55531042054213) (lf 468429893160960036) (lf 3293515))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881714614408) (lf 778319) (lf 13503516619794991923246)) (node (node (lf 29139004465157) (lf 139650862661696) (lf 29139004465157) (lf 29139004465157)) (lf 12148170915) (lf 8255152219) (lf 17114816747)) (node (lf 14698111123) (lf 35738356211743) (lf 8265145767599913156766) (lf 3244303)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3244399))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3422871587) (lf 8486430125394151096454) (lf 9076843046387410583718)) (node (node (lf 918820095555379332) (lf 10469670940) (lf 918820095555379332) (lf 918820095555379332)) (lf 96218878664867) (lf 1958095) (lf 17114718439)) (node (node (lf 83418980732527781374738436) (lf 1597519) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466531) (lf 14832853203) (lf 2072701)) (node (lf 414348759850500116) (lf 69823216672799) (lf 53332690051105) (lf 3195157))) (node (node (node (lf 2483200005) (lf 1105987) (lf 2483200005) (lf 2483200005)) (lf 55528894341157) (lf 128107668971721) (lf 15638241481)) (node (node (lf 927837191354318982) (lf 123156845821996) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707655931444491223180) (lf 1728595) (lf 17248919729)) (node (node (lf 84022336846697872777953286) (lf 13893173320) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34088551858198) (lf 53332555767837) (lf 69827176546366)) (node (lf 4228112411) (lf 17114325151) (lf 123709622460577) (lf 3309861))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 125905692565637) (lf 1794255) (lf 68726792478821)) (node (node (lf 11879587985) (lf 126455917625396) (lf 11879587985) (lf 11879587985)) (lf 8781505959783715651750) (lf 46734747664404) (lf 67076786634802)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 1564843) (lf 139103322218653) (lf 141304359002305)) (node (lf 18144022470681) (lf 565315) (lf 15772475619) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 10201235480) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 14832771277) (lf 16980484301)) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581233) (lf 123709622509769) (lf 16577781943)) (node (node (lf 972865490711134356) (lf 139652339056726) (lf 972865490711134356) (lf 972865490711134356)) (lf 12953493661) (lf 105785658228184424664121374) (lf 3293443)) (node (lf 106113677910169) (lf 55531042021381) (lf 1062977070778040484) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 10469212167) (lf 1597573) (lf 1597573)) (lf 11208532131) (lf 40136939708425) (lf 7047274597)) (node (node (lf 253959) (lf 126454307012636) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 3557179428) (lf 16846151899) (lf 8389607516)) (node (lf 10805813397) (lf 12953575599) (lf 436900847076114464) (lf 3227927))) (node (node (node (lf 11074084997) (lf 647175) (lf 11074084997) (lf 11074084997)) (lf 10773348923200854310916) (lf 8560262138234951729288) (lf 7315742819)) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (lf 7449485359) (lf 6107619411) (lf 1153052362330144976)) (node (node (lf 100615582834835) (lf 125357748158536) (lf 100615582834835) (lf 100615582834835)) (lf 105015642841239) (lf 68725718556749) (lf 140204578693311)) (node (lf 10805829787) (lf 35738356162593) (lf 9445746397716005126304) (lf 3309863))) (node (node (node (lf 1368199) (lf 17046683655) (lf 1368199) (lf 1368199)) (lf 30239724199971) (lf 1925339) (lf 68726792429613)) (node (node (lf 1204243) (lf 12214362166) (lf 1204243) (lf 1204243)) (lf 1369121227842879504) (lf 51682885648454) (lf 2023603)) (node (node (lf 17593863946248) (lf 17046683727) (lf 17593863946248) (lf 17593863946248)) (lf 1126004372394033306) (lf 1135028616763637916) (lf 17249050849)) (node (lf 18143888220177) (lf 1614019) (lf 59930162520133) (lf 3211591))) (node (node (node (lf 24740957921293) (lf 126454038577176) (lf 24740957921293) (lf 24740957921293)) (lf 15637733541) (lf 13758931085) (lf 139104127590573)) (node (node (lf 29139004465171) (lf 13893107776) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 123159866687688) (lf 8389615723)) (node (node (lf 1269787) (lf 139653010145376) (lf 1269787) (lf 1269787)) (lf 16980123805) (lf 123710025195679) (lf 3211529)) (node (lf 106113677893785) (lf 112713432342661) (lf 1892455) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 12080021511) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 57729259970569) (lf 15638257893)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (lf 59926672416805) (lf 14027432137) (lf 16040960209)) (node (node (lf 702645114753925252) (lf 15302418532) (lf 702645114753925252) (lf 702645114753925252)) (lf 3557064724) (lf 53332555817045) (lf 16980484317)) (node (lf 14832345237) (lf 106115691372703) (lf 123710025212113) (lf 3244315))) (node (node (node (lf 13221601413) (lf 688135) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 745551) (lf 7449960491)) (node (node (lf 3288604689) (lf 13087703092) (lf 3288604689) (lf 3288604689)) (lf 11879702695) (lf 14698602707) (lf 1153052362061512880)) (node (node (lf 118209782161559) (lf 688207) (lf 118209782161559) (lf 118209782161559)) (lf 135801968320663) (lf 105180088500219139439820828) (lf 9445881521099734106334)) (node (lf 10671579287) (lf 35738289045536) (lf 6913040483) (lf 3326251))) (node (node (node (lf 40133852274697) (lf 98966247473176) (lf 40133852274697) (lf 40133852274697)) (lf 10847144907794593103878) (lf 6241787981) (lf 15906726117)) (node (node (lf 1812127763) (lf 13893025846) (lf 1812127763) (lf 1812127763)) (lf 1450159) (lf 122610110881943) (lf 1859795)) (node (node (lf 119307280507029) (lf 15301640276) (lf 119307280507029) (lf 119307280507029)) (lf 2072769) (lf 69825498701915) (lf 3162371)) (node (lf 53328528777233) (lf 1613893) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 86321394720901) (lf 98966515908636) (lf 86321394720901) (lf 86321394720901)) (lf 15637815461) (lf 1695823) (lf 69826438324327)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 1794139) (lf 17114833147)) (node (node (lf 14698127515) (lf 138553901154406) (lf 14698127515) (lf 14698127515)) (lf 16979959965) (lf 140202699612375) (lf 3195149)) (node (lf 106113677861009) (lf 1026932878448541828) (lf 468430992672604198) (lf 3342687)))) (node (node (node (node (lf 1409359877) (lf 12885426183) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 468418346611163144) (lf 1908967)) (node (node (lf 1433745) (lf 109962706092076) (lf 1433745) (lf 1433745)) (lf 486415151055323148) (lf 123709085524113) (lf 16040927409)) (node (node (lf 30238650343447) (lf 16913031292) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680279) (lf 51133398294557) (lf 69827243663423)) (node (lf 2214846487) (lf 12819292335) (lf 123709890961617) (lf 3244321))) (node (node (node (lf 7231862348606289805445) (lf 15033171975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15369347237) (lf 12175328519692063703106) (lf 16846266603)) (node (node (lf 10805715085) (lf 12080283700) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 46734814781461) (lf 1007667)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 1107986125593821334) (lf 123709890977949) (lf 9445881518900173848766)) (node (lf 14966579351) (lf 141300197744817) (lf 6913024035) (lf 3309873))) (node (node (node (lf 10268778629) (lf 13087473688) (lf 10268778629) (lf 10268778629)) (lf 15503515811) (lf 7315497029) (lf 130307900350637)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 1450157) (lf 9076798002144061571222) (lf 17114783975)) (node (node (lf 88520954912905) (lf 123159664394326) (lf 88520954912905) (lf 88520954912905)) (lf 1417373) (lf 69825498701855) (lf 3227907)) (node (lf 53330676293649) (lf 46734143692805) (lf 486445941139210276) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 13087506460) (lf 95118293049477) (lf 95118293049477)) (lf 127554490237064) (lf 909391) (lf 13503584176538449985582)) (node (node (lf 46731190509573) (lf 13422362691) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 6376087635) (lf 17114816731)) (node (lf 981871590655615122) (lf 69823350956087) (lf 9371954918371161129118) (lf 3260687)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 131407143297191) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2480438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c13f49eb85ce1ada3d6c7ff0f59278e0dd817e9393026421f877b10121f5a4dbc33b067e06f40a1499786fe0ec24c1c52703b216323aec5c10c36180a399c2ff05fa006a1a6c1d107710d26182801a82f70d341a486871262183c497898312661a2c4cb88eb0c1a05ec39d87331172090c3ae82ed0d7e0c6c088892911021d86299870e8ebb0de4416892707460e9c46980a7064a0ba4126827a8e670de449288ff10561d743b0417b8d0e1a0c34589010dc61ccc46989b711720bbc0bd49b78d9e1b2c121831b0bd2179c089846d07e905ee36786cb105a249c480830f043a26dc2f485e7050609ec236806513b61144053817b069d269e0fc80a68ebb0bbc3ae8327064a0c3c18883b1076603440cf825304a2009c16689c0932f1834416892705ce265c4d089e30785265e1cc89a6869b0d344c1893306921a1c4e588d3132e1cec370893112561b3c1ad83591102227c4e4831b01d224a44f4c4a913cf14cc26249a185ce079c1e1499d8132016c3bc88070ed9265e4d0868b0d0e24c41bc8997133a0c94126892510560ec43ae82c904f6272610e8243125e16dc4e449d98c8a26f628a8712933b20b4493899c932f19d434389310d1620b44938625125e16dc2f985f504a6265c4cec6bf074e029c38789bd1251265e1bc892511fe20ac193899d132e0ecc1d883fd033e02dc3c1c7d30ed702643b58782933b0de4492882b0ebb0c9c1d9819f13390d361a486871262272c3458675117227641a688d305de0c3c1bc88d305de20b449383a7014e02a41888027124a23fc4158327064a03441298251000e1d6c312875d125e1dec3e785b7013217cc09283fc869b0d244ec869f13961a1c3458675069a1cea4f2c625125d278e0fb80a693c314b42c6434d91a622e4177834d13bf0874187434d9262234c45c82ef0c4a24bc2db85f5069a093413c49dd844e0c3a1a6c625125e09cc1878311044e227c36786cb105a249c48080e913be029c4ee805f069a0d3c10d817900350d3636786cd069a0a2400d812d01cd277e03289dd90c203d41af888093b322e44e588d306921a2c4ee89d90e752776177882d124e0de41d38393014e23ac1928327061e0c441d9824d05d208740a4827d00ca21824ecc9cb130624cc1a4868713b224c24edc21704d1276646988b905de0c3c10e86cb0cea276435d85f5049a09ec4dbc21d0d960b7c34c889f0bce26da4ecc8d311720bbc187821d0cea1c3432285e7125e16dc11385f5113e09344ebc2df04f527560f581fd014d274e12689d185ce09ea4d3c39d05ce029c03289a6939f0f5c26349cd85d2019414049cb8dc60e8c39d49c98c9e176a4e3c1dd076526f628a882d124e1494299892d110226444d449b984860c6a4d4c4a30b5d260e1a4868313061b8c469835d137222e24c1c9a906921a1c33a873b137a260c38c86450d261a64330892f138e24c225dc4bb0db9271e2db85f50bb6093410e827a93072404493868307ca24b44c1888106f20da447589c583b20eca4e1c2430c4a0ba414180c50d71270600380990eb620243bd49bd8e7626f445c49bf85de1d861d188d28ebf001c3b0875e937b0d2434183a311a626e617789bd0e3226e418749bd924e24044c18881125226ee0808310937319a4330889f136f089c49749b585de0c3a4d9c2ef062126a630683490d0e24c4345882d124e183c49786610e3226a423584670bca1ae436582e90e7626be1d380a69353240449383490d06198438c83e513062204345892913521b2c39d89af0bda087412188b902020e8c46989b185de0c4a4d7c9010bc20fd401889af05d20a0a4d7c379105a249c25280a70d720e7416483b111d526a62f385e5048a0fd21f2c53d0a8611421a4c3e512661cf44d48349125a23ac1bc83b303b226561b1888086931cdc1f289330e7a1b344938901132a196433384510a7a0d2428949ad800e10fc3af88050fb126561f289330e7a249c48087190a7a150c2288347132926ae074831a93530e4c39e43e58e7a0f944d049a785020a0c1078268934b0b241d849a389460ba435b43e5905623fc49287370e7a0de4370892b0dc6234c36f893107ca227c4cb892f0d9a20b4493890107620b2431286b10d6e19143318657074a1c4c22885150a2606e40bb80a71102128c296892c932f193c2db860f0bb6176438687130452088435f86ef0de21174193843f02461f7c3b4c0070ed61da21f2c73d0e6e0f9433489330dc6234c36f89310dc224ac4d0864505220de44cb49a1872623aa4cbc92510561c3435f899687cb1cf41d283e4932f2674092832687cb1cdc36f89310dc6234c148873d06f21b844168927132e0f94053819d073a23ac492882b1339267e16f86b0933b0c941d883b304a6266e05b899981320b3c3bc88070f710f96469892b06f2249447f882b01520b8c35a86b10946183449683611266266435d86ef0de20e4c4758325064e2604129825102460264312877b125e1d743ad87d7000e10fc32683e50bb12666312892f0b6e1b1c2548928932f0bbc1ac88b8932b1a0c32186cb0e6d264e37e86ff08a126460f981e5014d263e30782651261263611982410035262e30f8265050126261ee84c2930f0844147844d889a006a4c2c12109a5260e2a0854908a12606092855d06fa25fe26886c5064d25f628d85550b19) (ReplayFast.packedGroup 6 0x4bc5154b7f87520eac0534b7d82da05ac074813716f72bf44794b75893e16c25b6c13702d52ab625483fb09a5168e5ae8b530e922dd417385a303f62db239fc0650199168e2d182e70e0e21641778b7b072621641778865101a217c173874905221cfc04f81fd0e7a16c43438683155a1ae4238899308a219cc39d850b0d9e1b84279834f00d20a3c4ed823504f92dee432885f0e92141455686b90d6e11c43418450955b1894187822710d91cfe17387490e7e16641e1473f8e922ab439ec73f0d921cf2556c68b014e1d241738aac8b470b9c3a485a316d92de60808afc96eb23341778b7516ef26ec43d4b7596ba23bc47485450a7e114417789b513ba087447b8b738c4a2dc632b8b698b86179a5aec51516d218945ae8b65043a0f5c59685ec96df0134025816296d7121c24086b696d314545a98b6b16de2da44364b6f8e961c1c2a681ef05ce2db61c983c296d723dc5b4c22716b92d9e1eb8b658e1e2d8e35e84c296c312a42694b5f84c61a3c3014b5d95020c3a2a8c6230bc915362a884430a992ac60318ab096b7119c35c4b598dda1c3a5abc5c1165d2d5617383c296a714545a8c0fb16152d3e5408310939723f4466870113952d362e085c30d212d2e320828e969309142f34b478512086a5a2c2e900d20a025a1c33305012d062578555099d2cfe3768728967b201c3ab80068f9720143e54b3985560c9259ac06b05012cc608d84d28ee320143b84b2f8dbe1a1c3004b1d8d92199c38c473389c2138c25b857e82bf2cbc49a81b3036206740e2884f1242253c598896f166a23f458e815f03c6224c02f87330a5a0ee41d9870f0b260ab437886ef0916123c4e4473392f61ccc10e826d16722cee1ae88ca96730c3c17682ef06722392399c89310a2248c3998b390a4e257259cc8931196257459bc10116172c2c1884b3583ce2c72599c52d0e1d2cc60f48b1c965f01ac58e47df8fbe10fa596c6450e252cae1778b2981f60c42593c2ef06512c9607a8310942b0cfc19e82c114292c8e17d831a96430ce4136831a963b014c58e8872963f0be418d4b1d838a054458e88cb1632257258ec95d01ee2c6e1ad8892963303ec0a84b178d920cea58ac3dd098d2c4e035842e962316f42df89ac961f14942624b0d8d7a131208ec11f023a2702578c3dd15e10c4e1898b0b8d8a1312584c121064d2c1e1fd85f6936f09744db4b0583a6164a3bdc77b01312c0e2db85f2960309341924aff83b20ee257ec4a909892bee30b85e695f3046c57bc37906791f663ec843e95eb07441d94af38952130a578c5b70bb12bbe09b84e095db161c0a54aeb81f62ba60ee814a95cf04045714a0394061772572c3dd14112b8e2938ae187ba132256fc37906752b7611f85e695b7052c56cc11b06792b5e31385e695ab04f419f4ad381f6131a568c13706792b3e0e283b8959b056413c4a6589da2992565c25d06751f6e3f58765887e1d943ed43e58da2170c1f2871895930fc42f44ac5848a2b12563c2f9067d2b1613f85e70bd211b401883f4934f07a44d34ac3826e0cfa560c5c10dca100c30c8606957f01140238328957b1bb45354abb8bb61aec3864ab981f60c5a55bc1f705ca0f0a55ac09907162ace3bf87ff0f892ac6122827e836b06d406380a68f0b001c0838757100e1e12557c13509bd2ab60f5839d07852aae34186590d5d2aa62b584b709b52a9e0e283b2954b0b5c0534aa38d0e09943014aa18da21ce251dc6f714752a7e31486b8941f0bac50747d58942029a3acc7590faa10fa54ec5b70bb52a6e404875a953310243108404952f1bb43864a958c5a18cc2ec4a93837614442bf4a9189521342547c41d016a106a546c0fb15170c4436284c695131afc3944a878d160b5c35b4a8585860aec1404a6d89da29b2541c6770e492a0635f870e94ff0b041404a7d8dd20cf253dc5c50bcd29e63eb843e94ef1b8c19e4a7582ea070a4d7c3a5135d29ce3a28a718ae21b8439d434986060d22537c6d309bd29b60f8816487231bec380897a871f0e3c1c84a6b8ab61ca2534c2d1014d299e1d1833c8c6309841cf833885430a6c15086310509299624a85b294c7151c0f88a61893a13b42d94a5f8c52296a52ec39b073a029a52dc281041e0a0a52cc38d0679295e13080a694ab007c18b4a5385ae0a02528c2df047e0a0a527c23504fd29362e085e4949719842f34a4985be19a435c4a4781660ee2522c23b14870b7c1414a418dc60eac19e4a3f88da11ac38c4a3d84ca09fa51dc6870e7128e627684eb12aa28244af4a378dee1c6251ac10b063528ce380834e9463100c37284e0945f1bb4516c64f0e1928ae12e801a94531af43874a278d96179a512c25b04f9288e12e8303067d28864ff8282943f16dc30785dc943b006c50dc3cf07a210ba1c8c391014d284e1308a13072a0d063678340943309741818338942f0ae450ac1b3014d284e1ca833894230b541308280941f0b540534a0d85060a04107824a941710c4217846507ed282625484c6940f12743a986b8940b14cc389479590121e52501c6c1098d280608581688e671ccc18d49ff85be0b9c44c49fd847e189c13e49fb8a4e13223d9c8090f6527e616d827893ef08ec454490b9216006a4fac49d086127ce41c8939014d2636480882d131927c617386b093df188c46249ed8c4e)) (q (ReplayFast.packedGroup 6 0x171c321492386020a24118825d04361b2c19f833b02660e7c053806505ba09e248fc7050a25246e26e84df0dca101a48bc301074628ca489c309060e112a487c06709420332485c2f105e61d7a483c05d01992406177832691d30bbc19246058c0a1b2c304417d82fa112a468c0171021021e01b8086916f2cf43af87a30fb21934117401b9082006a44ec84d116d217e406885e90ff207444e4839904221fa412c8191049204641c890a901320f440448079092201a402c81110091ffe42287fe8feb21443fa47ed902a1fb23f3c82d0fcd20d62418a9888a320d422847e590661f923e3c0410f8d0f4602883d0878b209c1e24829809e276a204c483081110162418404880f120c203440188f610021ffc47b07fd0ff623d83fc88030f2420043ff87920ffa1fec3c907f91146414845080330064228400f801e114200bc01708a1006e489801a916f247c00d485f90be006a44ec8d1003521fe474801a904b22dc00d4809921e006a403c91b0035201643f801a8fff245c00d47f59246006a3f6c89d00351f9e480801a8fcb241c00d47c7904a006a225c44b00350f461e8801a878b0f1400d43d387a6006a1e7c3cf00350f561ea801a8f6f1f1c3db47b18f8e1ec23c9c7c70f251dce3e38772896b1fd425a443f8fea10fa04cc7f50131001e3fa80068ec71ffc3b147ab900a1eaa3d2c8050f491e3e402878e8f1320143c447d1900a1f423eec80914f11d6e404875a8f0f20243f3478190121e1a3bbc8090eed1de640387788efb201c3f644b58fca12d221fc7dd087d02663c080988ef31de404c47678efa0262003c767000d1d8e3b180068b472dac2d1411d808a0472562c00f15892c463a98b948f7b11fc3de4a1b879a2c42505ca1b14152676021899c87cb0f541f24b458c522d125afc6df16bd2aae3a18aaa953b183c54e4a9987a22a62318c3010c6129463128a5093db01ac4f6498f8c2a263a12ac04704a9049e022812684af011c12b4259808e096225ac3cb096919fe23f867e892311e424843eb878e0faa33ec47f0cf915a623e85688acb11f42b2456788fa159a1f4c3c707d1016e021805a80b3010c02c4401809210021ffc04907fd0ff602483fc892711e4249412b808a04aa094c04502512d362438b4c95670e8c55941b5890a06d21fac3cf07e901b6025806c894b12042524143809a050a0a2c04d02890506026814093b70af44ed4269809e09a22bfc4850afd172e1ea85ca8b0312142c0457d890a15f2204c3d1081110161e884048d23121c348440787a2101a5a5c2bf16952a4e2428a9297df0e643a583c297db2c343874a6986a629a25f5c6e5080618025f4c4a902421342589c40316251dfe3bf80989537001c54d878c95671b8c380874087132acc1c44be78d9617aa3adc75b000d2f9602e827897c719d42fa4be18aa61d025e8c5250e15285e0638a1694d30b7c5344b918da2180a5c7c6c30bb529a6534885b171e2e425dcc13d06792e3e07d8533169d1d5e003822f0eae201c3d14a6994d22ee41af887b0a6604045e888ef10420d7c43d8533060223a45c78a57067a0cec05f80c1025e054c12e801b047a2d9c01f4bd38a662f4a5dcca690602208447788e906be21ec299810117a22ee447a8be106760cf452b825d025e128c00d80790e7d2f8643d8533171d2ee65e88301171e0cf409b88f3172712a45874b8f87462e3a534cb9311991f5e2b8849d09ce16a2171c2e314d11ef621f867d0fae20243fd47a18f7a1ffc3d04ba580be05aa1a4c34917722e9444c4bdf80ca1cfc0b68473006602225d2c35510ea04045d24bdd8dd204fc19e4bdb8a12141439d4bd9809a013c42886e306852f5e008804d0012012c08c816297ab1a2c35a4bd382022d3a5e8c6e916f52f3e00e875e979b04dc26e4bcb814e2f161808bc497931a0c39c4bc78dda1c425e2c04d009e0ce25e1c6650bd92f060328162977f189435c4bbd8c4a25125dcc35317712eee2b1856113912ee628a8b3717212ede25f84c2976b1d2c34386b097632ec404c4bb3907a154c26e4bb18ef2201c3cd4baf8cca08fc2f644e38d1a1ce226ec4dd0d9a138a5d6c11b02cd2eae07d8b4e95672acc04c477f8ffe1dfa5d4c32309a52e9e10e831297031a1c5508b2e8b47168c5c04ba58a2a2d3a5d1c23d05052e8607d885287ef0f3c1fb4b9f8c3a1a1c35b4b9d8302153a5cdc06901992e66341865b0d692e5e08089b2972b16640fe89d514ba1a2c39e4a6f8dc215c42738a6f0e752e4e4d9810117230d7c43d4b898d7a1c2a25fc6c1097e17721a4c349171214545c7cb5911f92e265c4851516b12e2628a870f0d7a13140808b8894af0cf419d813314ad2e3610e8b8b8c4a17b25c4c35511252e1e09b8166970b04bc0b14b8384c20cea5c0c6b70d7211c431d845096fb00e408c45078a0e141426d4b5d88d6119c2144b5380d605b2515c397072a029a4c9c35510f1168e1e783d108510d265ae8b530b461b8c3a4834910b62034432839913261c0439d49938b3215d450783c286930d240fd839916a90d2641088ef05220d242cc81f914550d2647488ef10420d24371851516fa167c2ca8a2b05d21cfc23989930e761cdc34184510a7e0224019803502c60ccc13c4a2b8dc62dfc39e873b0d161b54053813306790d26371806500be0d245bf833d0676) (ReplayFast.packedGroup 6 0x31de37f86e118ed3656228801700320f4c1e888090ae21b8427284db09d205026c9cb0d0e15364637786470e19363e3278d8d844e34426c5c4c70d8217626c4c2ef13b9361e28d85570b1932462dc8c909b0b2d3c111822b01de22da6c1c52d01ea2d3a6bcc3dd0a662d92690c6df1af114862908d209a1b0c5c18780ef01fa1afc1788a810ebe1c3429085351a193606113864f1aff0c3c6bec6bf0e1928ee37b8d470dbe28ec507839b0fa935ee59e87c907d135e6347839b0e7135de2938b369aeb02cc55a4d73826605aa6b8c16d036205a26b7c265050205b40b481b1154935b615685930b1a02ec0d687669ad703bc3af4d69855e0aac2fa4d6784ca1b9c19d4d6587ba2a2a6b1c61f165d358603582829abf1d0c36f8a3a94931d3c5244d5d844608ac485875b1ab703bc1884d59861e1b0c2ee4d5784461d7a6aac227059d354e30b8a4c9aa304045724d4f8d02171c5f54d4d8d02171c3014add8b82199456e47d5973e351c3ea4b578c2e2d5a6a5cd170e1935262b887490e6d349669c8d490e1e1c4c37786531a49352628c85291a39351e34386df0e6e070439c4d45816a02c42c84b2585de2c926a1c6290d6d3506034842c97132e242614d3f843e344a69ec203061d34de1bd837d0ed61de43dc8d370a3214a43ef8d3b859e34e6377864b0e1934de3bc87b90e1e1c4c37786f11392194c1674d3583ba0ee2699c525175528a62928a29161d34c6111830e9a5f0fec26a4d2d8fde159a695c5250b1934a636284d29a4f11544e44d259a423472691c5191a431bc43874d1f8e1e1c3423085190fb134761d883b919920dec0ef89c89a37077c1dc41bf87ba106a0a2c1bf028934662ae8555139132b62a98cac9a2f1aec2ec4d15862e0c3c07c890a9a271dec3b3875b121603ac1884d11971e0c3a687ccf90bb1343632387d89a1709342fd4d0987020e0c4e44d07805a00e413f4d05806200f413f49e183a62782681c2430bcd340612685f899ff03440934cfd82362d8267dc78f024d33e635d871099ef18d43634cf58ab6157455a4cf3823607140b54aa18dbe1a1c3a48aa10c1533c623583f68e67137427087330db607045ee4cef8ef21dd40394ce78de6339a676c4a9099d33ae544832499d30f844854ce78dea2722672c6c10be5338e2e386dc99c3048458486c509a1337e35c86af05761a4266ec0f50295336e0ec858e99b30fec2f94cd787d61da43e64cd5844e0c5a4dbc2fd136d334e0e9814a99a311ac2f64cad995a1cda667c5c10c0d333637d8c6e999718945254cc986fa0af60e683b2842f0af410b828e954b0ba45524cc785de0dfc1934cc587ae10aa661c2f9067529661808a5899831f443ec4cbf8362050265ec49d086532ee35f8726997312bc25889ac996f0c0c18283ce996b0bd417b875a99671c0c3a483a30dc62f22658c6ed195f0dfc3944cad8cea17ca655c5d90d82130a654c51d0e1d329e43b836b112928c609e84b9146118ce31986c6994b14cc5ac4ca388461aba650c5250e1d322e49f8c8a993f25bc49a8967093a139c2d94c9d895a131a64dc19f0356163208ac52d110d043608a810d1021326615787bc992f16e42ec4c958d8217da649c6830dfa1cda648c7d90b761d7a63cc80f10fa27223fcc57118f1195632a843f0ff1323e25584c28cf319e43934c8d909e24844e44c8b907e24444e447db8fb614da53bc39914ed32261b3836510e9321e23c847d0b11321617f887e99070f2c1e384c299032afc40d4c7f8b8218642f34c7d9842310c4e449cf81d2273a63dc943122a210c4e44c7989ce16b263bc4b70db9015e02b815098eb076c3b344758b8a0f52042c08508e931ce4a68019001e005c44e4c718aa61ca2468c93911a131be3308718980719846014c6d8cce2ff2635c4990b5d300e4a286670032003c6014c698cc22312633c24d0be9319624e85ae98c719844464c6195b213421c3c387070a1dea62fc90b0fb131760d4814a98b730e42628c499896312262cc10d022a217a021c0450086053a62bc36906ea21ea62ac7430e9e25ba629c45708aa1322628c3d307aa1b72627c47908fa1642626c45f0991312e262845d098d31263b287eb0a71311e015875b0f51311661c856498870f2c1e384c698831d3c49f4c3f8ea21d0c47e4c3d8fde159261dc1cb0356052a61cc4ab09f2131261bc55b025530d654d812a986706840d18728986311fc23e8724985f171444e4c2d89121642615c11b029530a62558517098915461f68550984f0fb430c85e4984b014c0a848d1801e23425fec8ef17f92fde0078bf69847126435c4c21808a010c0a64c1f8abe04aa60ec38107061d9a60dc4910eb21f825ffc8bd17fd306619d833f037a037c0a14c1783ba07444454c1591ae0064007801710fd304e07b8c118a4e1312607c3dd0bb9303628b85230fbd302e3b387d107fd30262db85f6980f155c2af89c8980b22843338bf9801e2fe2601c0170ffd300625684c497ff006400b800f10492ff600c8017001e20e25fdc099100219f25fcc01700321fb25fbc019002e2012468c01911a11e0e2a9858c880311ec3c1840097eb17a42f3846d07e92fce36f868d0c012fc6488893f107e27025cac4a30e9216ca54cc4a30e921ae253cc6ed167e0ecc1d8870f034613e42b280b714671dac3fb49db8d1a))) (q (q (ReplayFast.packedGroup 6 0x2ec2f9859107f615a2736ccc91b2216dc482883108ee1c4c3878def0c9a1bc44e48d691a39399e2928e5d87ba2d9272dc485090e2aca6b5c5831cb21c1c1d686a50902121c38d87550d6a189416f8d6b128939663528481090e23bc17386b50e961d4c3a88951128225343768ca1127135ae51788a08e2b0f742ef46a58e2a19944a284470cd2247c3228e591cb6252435288d70c1e16dc482883108ee111c224844106b222f454e870d044608ac37886ef13661764389835f08ba0d046b587d88d4b19944a286451cce1a9472d894905be397413d4e6b890a121c3768ab312a1397610e8a9c9cb31c542238669123e191472c8359117a3974733c70d0dd61bb473589509cbb121c126848511ae39bc4744e598e2a39641ac88bc9cb3093438a8665128a111c334891f0c8a3964482883108ee1214243874912821c343898d910d7e1bc4294830f06221f7c111822b15661da446b8da781a20ca25b5c2cd1a6d1c5672e8b6b1b4e093473387151299399e47788a10c8a24144188477090a121c54b870d1a721c4c4a886bf0de21d244a08ab30a52235c1928cc91a3a0dec72fc2cd1391369e3a589510ea236fc4a64b6b914211242408441090e2dac47782e71cbe1adc4a28e6d0ce52dae72e8645088e11245b58945180638843128e7096d722843228449088217343398da706ba2dac45e4da792a2369c36f8e6696d7089c54e89490c3e09945b588d70592265a736c61f1ccf399c4a44e6185de0dfc1924e5d914211242208e6d129a19cc72e8243117a08743228d7e9cbb11242208673129a397447786250c8a3984738ce7116d539863128e609cbb191472e8e5e93a3189412189d09ce71f7416582cd0ef539c61648485090e0ec4737ca9706f21cf44a84e6d9cb6252422384491cce300a6d3c6f70e86369a735c6e31b4d39a61138a9c9ccf191454e82271ccb0d7445e4e6386f20ec2730c6a704f5397e31282e716d539763a58e588907187c13284829cb7187c2414e59952e254272bc0e91365395628a8e429ca7378c6fd80a68f3f1e7c0f04e51869223c2727c5710809393664180f30eb5392e59e876c9537040c0798a9b19fd2d1e12f8b469c930bbc5844e4781ea0c5a722c0fd1215390e07d84c49c8303b46004e3f894e131271ec6d51b5938ee35b84690d6138e620384e49c6f08944854e358c2a38ce1ee8d8a9c6314942644c8585fa3212717c729056a1c92716c099100138ae368873a97931bf45e44e298efe1e440954e2792ea0dfc46f4e258c9a388e29487129c43198c32b8c7297632ec40f04b47860e17241188b469c3f1a2c358491f8cd6196c639417782ee247a6f8c6450cd2176c11388ae98b7310c62d49e781ee279a4dbc013136d248e00989228907120c24386049bcf14945ac4c5b88fa316a6b6cc4f1ad935be30f8d6e9af70f1c6f34cf588fa33d268cc47d1a312eee23e8bba980f11f46034add8c2e2b7265cc3c71af528ee3a18a3a936f00544db4c8d879632e263cc94f19192b164418c78942b375c50a4ab195622b120afc0c102bd2fde30d8bf697031b7c5c04ca98de232a25f2c2dd17c92bc63088af09b9b189c6e64dc78c4e371a6d6c74b1b59374e3718dd29a931b846a44aef8dd22bba57dc5c115f5309e2e08c268aa3198c2a8440180921002602c66918092b563748ad49aa71ba46f84d4f8c3a353a653c6611aa532266448ca698b3044462c49db8dfa276a5f9c5c717e52fe64508bf88bfb013c2fe408788de021a41ac051106910260288408880f01442034e1d89da32f270dc6c70bea18d433f4e1981d205a270bc6cb17e9385614182b704d1384e0898e1184820c6a707c6cf0635057e0af81fe9c1b04846694e0b85be1aca704c3e104561772083c027020d381e2db86110bb5339667284d29c0b099437382d49c070b946d24e0181f62c52667c38d06020cea5f2c23d17c92ac63138ab085ab186c667406d9422098416a806d005e09ea202c051080901b604f806d142137fe5158bdd014d37f66cd806d04fd37ee1808261073e0cea633cc67067537e636d84da9bef172412f8602981318446044df584ca1814351827a98e331c42724df38dda1c9a6f8c4b9027a1392607c6110b6e303a6f7c48f03be164a6f6c48f0b2137ae3088b078b6e2c1a6f4cd911a3d379e1ed83e1135937962ad8a6b0d7a133a6f1c33f037a0cea6f0c1c109c9377e32286b09bbb1bb43924ddb8e020e8c39c4dd9846609041e94dd7809a013c19f4dd58a5a1c4a6e9c26107520cea6e8c27b005e0a026e7c2dd00ba2e8a565c3031595325664a84d29b9b018c1f8842c9b97099419f41b7843e1d7a071c0e3036d18e62db86ed13921d9c32386770c721eac2fd820504a937261c0867b0e4d371e0318dc5848a0a0a6e1c46d0d713706293858c9b7f191454b4dbd846609043fa4dbb86ea21e2525c243149536e62168db788da0fda6dac3e7133936ce201842e9b6312242c44daf8a66193c3884dad873636ae3458738870f0e1c3bd8da98abe1ca26d3c487090a1cda6d2c069050506de0db81429b4715b46d0c6ff0e75367e1818267067d17f62fe84069b3b0c0c1e84d9b84f6030c13f4d99820203d44334d978dda2cca56ac30515a92fde2e08245046a0f4430348858d7e1c421a0c88517ed0ce61a083388c131b9431084030c11) (ReplayFast.packedGroup 6 0x107454780589cdb1b641328e851cd93b1e456836b11213b1601d85e89d4b003c00c8ea49d2b1d0c74a4ec387ae1acc244841a947f198451f4ec184ca3a1c16a8d9d067d3afe2508b9e9d7b03a42624ebb8266290273fc6ff1cfd3ae62bd873a89c71bf42714eb78dfe15dc3a04eb581d2058a759c26506713ac6032816a9d5f07dc0f380a6933f187c4cf4ead8dfe15dc39b4a3f8b82185c6538beb0d5e1ac451f80cb09493aae0ec87411d530de41d94ea787da17a2752c01710bd3a8e0b3816d026a01940534ea1905623fc492892f1aae1d9a74fc1ed014d3a76007801700321ffa74dc28b13b52dfe0078b7e8e5f1b54369833d0e5e137a74ccaa513151a3e34788349d2f1abc06586b09d2b2d5c3308ca7080a108c70d426784ce181a749c0a714ba2f72748cdd714ba283a527c25d149d3a3e1bc86750aa61cf2745c0671d153a3603380a69d1707b40b64e898afa1d02743c05f04ca0ce419f8e771a0e285c0b14e858c362ac2741c05f174a05a450b803904f132663168c989d03042441c4e7f8aee1cea5c8c6870c3e2e4241ac60b106a180a73ec61f0d0e18125c8cb911a9139ee1d18a709cf318546c74e778db209943038dd11b3939d61d18301068539b61328d9d05a939ae13080a69ccb12e436e4d9d860a3672731c4e70b61394e2a18e529cb7003c00b8019101111a6560804f080618642e084b709720f4c46883f1184e11a42f4802f0859396600b8019001e201a729c66d146d39163438d4894cf0c045334e1b8d0e18743574e0b8c3a2cba6ffc0190fcd31b632c8c6c9bfb1d0c6374db394ba1cec39c857b1b2b1a2c0534d7992aa151c4434d6f92de151c4494d6b855a344a698c24d06f20ce2692c6870c052f2e37e8c72971f1fdc2b44985930a15a2191c3231ca52dfe1918d9496230c8c6ff47d586461f52399c3230e652b461918d6e94770c8c51d4aa586462a92007c323001d005e191801692470c8c491401986460062515c3231455285e1918a1694bb0c8c5bf49af864626ba52bc32314b928561918b10941f0c8c52b49d586462f2a171c32305c527061918a14934f0c8c50743e586460f924c8c323134d254619189d4871f0c8c1c740a78646029a4a6c3231321018e03183ef1b65252630d85c117ee2ac46fe4941818a032c140450f8a1e1b7249ec53f096e05da49cc11b14b1249e1fc841c88af163422b8590920b046c477c301067d235e1eb842c917b1ba41808ad0914304042624865849a046c19c4831881e17ca352c3fb099d121e10189c0890b14d438944838ab62a42240ce45062d11de2ad8982888f046c26a44418486332a191c44710ca121c24086a506461acc22089411a4a0b2469a4441888e2194220894d090e120435283230d5e1acc1648905106211dc3a9874911de254445e88a116b20ee40ed81cb07622a5c69c83810ca634c44e444478882253424384810d4a0c8c35786b3088e1d4c3a488ef12a2121427484ed127a249c49c848709021a9435982c905be22843768905106211dc5ac83b90a5e147461983b1132e34e41c088d7139202c405c848312920fec309841e890b25344a888ef059212042428b59077214540e285aa888f11044a6848709021a9419186af0d66111c46b88bd171e349617388ee971f22844a082c9120a20c423b8d24917b0c8c3528481090e382a224c12f067d111e242848705ce2acc3aa44418646121c24086a50d5e1d443a786b3128223bc1648447089211041b18aff068113363748ad086473964191894d099a111c224844112720d8c1a08b8f0a2a0d7459b88bc971f120435284870e9e398c35a44cd864625341b084cc928b02ec4e444cd9cb20c8c4a688a11cca25043068905106211dc2428487099a235c3128945044e0c3c18b86bf0d862e3c2ee86510c922acc014895112161f642ab87291a3730745dec2cd1a3513364da822717790c8e6b588bd064622846c08bbc864739646b588bd05220c8c6bc84cd1c360c5c08189389c3708ac5de4d318a3a24e2266ce1b12a22a5c2308583120a20c42238449088234c4188890b1cb614842664e5b8fe21bb448284771cb534c670d8951152e118428a8291120a20c423b84470892120424284411272040407980fb0a3a0d0443281f10b5613a449e8e6d0fb219544858d310ebd396e3ec862d1cda1c9c39283830ac935e672c8d6b117a0a441918447089211044a0852d099b0d7c1a043238c1a35e44a08485090e2d3c389870f16b22a0437586bd0de21bbc7358951061e235c6648e5b06f20dec3a086df0dc2252449e84cd0646134c1fd8629124d396e0138905106211dc47489010406034445b4d799c362d644a84d6b9cb235ac4a08d791cb6235a738c7590f720b3a72dc905106211dc70d89510dda0dfc4cb87290e4e2a5c5ac83b30c5a0abc23084f9186602dc4e44d79888e112422086250c5225144938e5b12a228bc4508371068235e449c4e6d8c1a18bc3168647128a188c30b892719b22522731c481090a0b2435683b9038a16ba70dc6a50902121424387490d6a1cf41648e629ad739646b58e6c899b20c423b870f15021aec35e83290bee386c26688030b1a39be0ef876a9cdb254430686250c3e18a44a28949124e396c46b85b7120a20c423b8d91199239b428c85291a3a1f7c3ee8d690fde1fec3b5867f03be)) (q (ReplayFast.packedGroup 6 0x22863aa88a11d02156c4a9835b1112149c1ae8b5912c93a061ad835d1dae3c5a6f6c8ab12e228bc69748a185f23b4c37484eb1446375c19e84070f7e22842a984e51aa637641e98de182260c6a450c379114225644948887121220dc49b8f0f0a5a34ee1ae895a9143228439486ed1a5f0d744bb48a186ba1cac23f8b3f123a212c49988910a4e3c3a3dfc2f9022237823aaced30eaa22cc41087bf0aa6156c47986e9026e13ac51188f1080e13946a986db094e0f4c79488a08f7f1d543df811b026e23c454888f28f7f1d544598d2f10f61efc69d88f09a63133c35e86c10e5234c42fb4d3b9dea23ca3dfc7bf11e134be3aa88f10eaa22cc3df84ef00d6346c1bc8a19067209844108bcf107204247984d1b967e30b61b188fa8f7f3cd43df4bcf80be043c798490f83c6029a3dfced309d6101c3748c710f7e228643d852711411efe37483011bae18c445e83a1014e288c7968f291d011d5668d8ed3028e243c3aa8bcf1e3a046c09b81070ab625944b1883b121a1bb43868b591b2e11842c38889077237243df82cd180f0d7c45247bf8abe11f404c8c070f7e34ea083c1d70302041c46388b91a5e2302083cf13020e25dc3768b591bba2a5c7178eec820f3c4c61684d109aa1b1435e84b108f60fec39289330cee347c18783110f12041a616c93b12ca20ec49586ed16b237746e482bd0a52146433b89c903be37b25e7c4eb12a6256449b88371212256c2ad86ed16b214a428c8ddd1b920af454b86750cee19144e4862903be30b4357490f9a363cf408d804d026e04bc099815b02ba13bc4a9855b09a21af4394830106f218a455282830502296c19b8811141e00d44874945921a20ec240821d04f2093412e85f5101216fc5e741d7928a231c4238919128e24c44b1888f03b2356c1dc84d1057a0ecc0eb86c50702307404c8311061e1efc07e81b7059d25167898f3f1e0e134426a86bd095e11ec78587290e4a37240ec83830cee0ee42c8845712893cfe495888903b2075c15e83b307023cfa79ecd1b1da63c74275895312b224dc41b89090ab60d8c44381d91b0e0ee41d9859108ae0af4541c3810176339c54189c89e3b346c78e8f3d09dd3d0654483109e7f115c627883b1112339c3b58d870e4a19dc3ef4f3d910e076479dc3b31e6b0de445e4f1d9da6101c68d8f1d09dd3cb603281ed02c53c763748a231d963c7278fcde712ed346e68d8f1f09d63cd479b855b1e5a3ce608d8a909e6f379c4b24f359dbe35dc799cde711913cb6796806b0c623cbc7958f3182c63a7e0f18e9e9e5f18c4792c25d14320e847924f2d9bce2132795cde71d9d3ca60878de095270c145494d1b9a36046c78f84eb06c6120c7814f058906258a68dcf1f00d613ac769831d028e0d8c7818f230ab612a468d83831dfe07140ef81d902c621dc407888301d23074188878f05e6049c2684eff9e06156c77f8dc110ed3bfe254855b1aee203c44184d106c23c1268dc4a90ab6346c0e681df03b221f4407888309a21ca4395867b1dfd346e254855b0b1a16442938d1b01760eda792cb45014d39c6314827e9cd72f1473583389a37156c43b887d101e220c26887290e560edc22b8d1b0de61bd433d8e709e3f0c047698f1f1e4a03a427781370dd20cf41bc840718e21314293887706220ecc2c38a8898e3129c35e8c709e4b0c047924f278d761c742fa4f2589de04dc374833d067e09741bc8ed3080e2a4c78f8efb00be2a9e55381629e47231c6bb888e9e3f13bc09b84071e3e3c86084810f06021ba46eb833d067e09741e9844b09ca0e842bf4f1f89de101c78ec3011bc13b26004805f02c607140f681e3014e098475483389bc304dc3748dd7067a0cfc7648a9304ba0b040b1805f00ca0f4c6f080a69e37092411c801a9e33161c1d94f17910e3c566cb895a9e270f241e5890d0ab6133a788c7dd0f1a3baa787cdef0b1a1624394872b039a122c33d8ce69e1b1e440934f0b911e3c261fd88809e0f011402484d49e0b35dc4478d1b10e93c0e46088891aee254a77fcce70efe312c3c88cfe9a370af477587910f1e346c77f4f01859a0ee277fc2bd0e560ecc33d81df0efd3a360258e8c9dfb199c5ff4ad78cc22b5a77dc805104a35dc4084835858a20d277cc10b022620e277bc9650906256a77ac52716f12416479855b04ca1b9c77886bd120a134276ac4051da93bce08788249de3156c13286e714d61c941bc867506761b6441a4ed38dce099418088ef1bae3b4a56fc2650dce01ac3108a3d05020874164830f07620bb456f41d783ae37b2777c1c903aa1d9a6adc2f31ab53bb628c85290c5a1ef215ec38305793bae67f812701b20c42774c55b19d9302e23d8c0a9dcf0f246f2890c9dcb01140248b61107533062ad8a6b1bca2bcc2c486f30dea0ffc22a8cc09dc70bcc0934ee19aee3b7e6f38890890312041874d9f88d63b6a5dbc6e71b3d2b861ee8bb715c13b760e6858c9db7329c33083f5007a2bea76cc55b1daf379c4c188909dab0994373861f0c0e1b6419f8ed39bc6057474c447792c211dc4464ed19c5e1ef43924ec982b63b22767c109021e2272766c109021e2022765c109021e2042764c1ed13812a4e25c813d01ce2a4c6a942678b92099a5c8c02f007a10b2557c4e90ae21a1c30f87491c8a2e444d1873d0da60b0455780a69d0b) (q (ReplayFast.packedGroup 6 0x75c3738f5504ca1b9c18083231bc6019474c497d84ca1b9c09b873315aa3acc5118e8307a1251670881091ead11de314828083af11dc1b189450dd23c0c790855b0c1e111c7898f0708f625f44a286e906c6075c0358f030ab602b418e81471dfe33cc5484d3191023c2c309844688ef0d8c4a286e9081202b418e81471e063c8423b81d700d6189c2178a4f07e23bec097816b038a3bfc41b8909126e25f64be888683af3c0c2ad8f2103ae01146988f1303b2313c4be4f69809605a27b3cb4907ea17927b2ca9109aa37961fd8928928b02b46f2894500d60d8c7b28f669e8f18a47a34f679e06156c790860f088e3c1c789847b12fa221c5488301023605ac19e81c51d513d961b18137015a23bc1268de50e660fe47908f638b6e3d8630785f6928b3d5405684070e660d8c4a24f5f8c1e3d761fd855b088d3d661ee8227140537967aa80ad06c637947ac84091eb625c44a18843122a22344be89609eb701ac3138a4f086210bc1f88a1d196e04bc0b580c913813d660568e111e7e22344628d7712ad3cfe7aa862700d604dc0b583010df622f44e08a170192371c14184330232178407086dc9bcb3d5405684070e6625164a283010ab6075c08d833d06f237944e28f0a928b23044958963127620ec48688890c262bfc0ec8d5b05920ecc79f830106f21c8c507833d01520194097894518393d5e09b8e110e66288c08783d09e7701ac7a98627149e28740878d711e753d56026804f11dd3d4e097810902d13d464b089711e9f24bc7a6c55b1e97184c1fd84469a63221c7858ee8888f111c6984f4986c222527a3c4a108611cce09b87329e8b0be437381371b1e1ccc5db8f4382163cbe08983d09e4706a42684f1f9e3e2562790cf2312b13b4e1ac88ac9ce303a4088887b11e2149c57e4e118dd204dc3998d8f02d2101c0308d9c9b1f1ba409b816902ce03044e04a8388be32e24bec1d90ab60ee415e83b30b22115c4be8a8298231bb42ad8b590a5214646e48ddd057a19dc4e481df07722d9e05d85908f7f379c47d43378db63674577416f8a4e224a056c0ad1da623f43df896712de0cdc465895d095205bc07481111822224a0b7c0ad066e232c17c816f025e2a4e6de831a82df02b419b88cb1da625e447e87bf12de0be4277895d00d6102c4b3894f1242058c0e2835b1126149c54986cd0636087411d82431b7a22bc4ba80e702de06bc0ff80a903122a742c9897d08b6192460d4a93815a25bc76988fd0f7e0cdc46582f909de2574035835b1126149c20489c101920d744bd862916ce10b252fc7fb0cfd0cde056833712b91d5625880d109a50cde05688fd12de3b4c3df840910a235dc2778893066e055c08781091e5e1fd219bc06b11fa1d540998a5f066e2a4a5f8c23105c609e2549c8510c522a941404a5f91fa01ac3aa812f15261fd4565837907620b2452f4a9390a218a4099806b154a0a04141833306622e442508a0e8eab3cb40b181c503c61d523dfc96f0dd204dc2758a2312ba101c54982f90f7e224c4c185531aa61fd46de8de0952725bc09b88cb1aee224c79086e9026e288c4288a931e5a1fd402f8bcf02c602940e287559d5239aa23bc47712ad05761308278815b1d5405682f902ba04bc0ab8a3992460c6a0aec0ad0eaa3b4c0ae806b1472042c0898923003609747384a398eaa02b458f823b0486229c4b48a2f1141248e119824100350576203815d09dd22861ae896c82bb1ba4511815d02161f36089801a82bb0be45498e11003502b63aa88f5107e244449f8ed312d6230c3e6811b026e04bc099815d12be22844aa84a9152215842b18923111604046ad8311062e28e435f82f1005637243af8bf10f2e3bbc0b883b9015a0612491c721108218343078969149e3cec00d472191ea210418e81470e42006c12e8923114e363c79ecaa504f1363e11a89691b1e0d8c4b64f3587660ec405b82cb17611c860c08841107e244400e8f3507021c8c3908f3b12d216dc36385f505e20bcc6384f3b954a371a79ac83f127e0ecc1d882c9016e371c5d889690b6e35a2450c95f11862104496861307f6134c36286c10bee093455289df04f11f3641f8911127e25ac18e88a112be3cd407484ef081628e44aa84a9098a312c7928dc11116356c28f8311062e1afc36182f1005637243af87690eb61f643e687a90cee0fac12a860f0be937060878dc09e4b18c44208f249e6b257c420883f122224fc277806b12aa058c25481c50c62243c4458101166e0ecc1dc8a3906220c5c625851f06f20b2401586c31216087419c82830fb2093430686770be9243e796890e9e530de43918d01067131c63ad87a904a92286420883f127e25ac37484eb14462554203892d0c26228407483010c6222f41d080a706f202a463884c5098e312c1ef8f291116356c28f83b307620c4450d81c91ad20bc45f84f299e523706084801a91431ba45118a930036017c0b181c51e751d563aa82f911423704097815706363cc611982411071370645087551e6223cc27788f1095237040748111182221ea6e0c8f100d6156c0b181c506b6370443d4f319da60be437484eb067a23c420388eb06f21efc43d852718e2131426180e907ba26e447b48a18eaa228408d8137025e055c78ec2f91dda120c18d8f0f846609044084eed86363a0611982411011) (ReplayFast.packedGroup 6 0x1f3c29187dc83af32bc544872b0de6320423f8bfa831f22a41ee889e831b089c6ac410785e20bcc3c240ad820e02b44ae415f981e25d2056c10711fa25bc42880ad031a232c17c82d511260764293818f00ca01ac0af89350e4216342a981d712ce12a41fd84c516c203a45d6418f820e02b40c688cb135636f40c7861f1479063e083818d119602b44d5896f05aa224c293858512ce12a475e8107031a232c056818e8b0b1ba43e642d591960be4428831d028e060408883751b1e25ec4b3852505aa019403589350b0a1c8639089788b0b12a41fd84d3099e131426181ab01a200a467f81050f021e3216ac111031f0be44d58a92831b041c4b78851129e248442780ad031a1b9c132897d12ce063c0358935080a0b544ba861507ba2b9457980f30206145429185250a2e32444bd8df10bba1bec30f8719043a37d20c7c107015a21440c6897d12ce23f44b78d7711263d4c6798975031e03a45728adf1269063e056810710a22b420c6c10712de35dc4498851129e213c056831d028e25e40c7896709520634029806b126a184c1fd84cf16c2107c2ae811b0b0a123c26280e919fe059c3c8890f05521dfa0c6c107015a25bc6bb8893031e259c0c6852506c625ea0c6c4a915e6131407483d702d205b408d81c509a6164c1fc840d0319075e37481371b1e137c0748e3e831b12242158934820f063447a8107015a075c7a2890483af063447a80ad11f2075c03588eb080e3d3447986e90e65075e0c688f5020e0be405689ab03ae1ba470988f3107208cc738831a83af02b408389ab031a23e447a88210f9a1024479855b1e962104475418d820e0be40eb804b00ca0634390c6e704ca0c8a0c6c1d700ca041c17c80ad0e421b343cf810b025e039c0b381af031a07fa3cfc6e900d6017c0298b070f3e3d4417c8ae3176e25644038233063637b408883731db12ede2ad8f4b176d2b8e4a9892b1d022b8c18d4b078d9601ac17c88348e43075c032810705f202b4390810b025e27040b34721815a075c03584070e66014c0838b070e421e7e4b58955125a257c4b4860f07f60f7420e472180d6019402f804b1822156c39089591e9624a2390c2f90e42201c12e83228e43156c7a587e70e421e7c5114c1180be0be44048a2302aa3bb2583c06b00be012c17c8243063605545838ac707aa09cc5fa41d7820e0be40eb86e704ca3d546f18e9895c703a40888ae31111075e056810705f2075c60886e90812384c3148d1b935610bc50589ed149e0fc402783ce9823075c056810713563d543e6840910833d6c17c8629128a282c12082828f9b04dc708873314463cba0ebc0ad020e26ac17c87cd0dd2075c4aa895f12460c6c0748111111627a445047218222260c44041d78dd21b2c17c87210ab620d40eb897112b2210449841d783ae183c7ae8bb78ab624a44c1835b1a6120d612186250636044c5fa47218dd226ac17c8e810e420c6c4b081130c4a385a3e6c407015a041c4d58733106a25ac4aa892d12be0fec5b0811b02d2288c3e64835815a101c3998f55106a041a390c9630c1e16dc3904b0784ba2b2c2e28347043520d64d582f9106a25141418a5b0482090c74088070ffe3d7c3f349ab821604bc0b44945954a0ba409989c11ae520d6312883512e2258c4ac89310ab621061ee8a911412046c70c48358c4a18340eb85b70e42156c41a88411102260c4944841928a042c4d581331bd62a9442049ab958e093458349459ae205a4552812f1bd621061268279043a303c787483582223d4c0b4879f82363c72390c2f912a624ac1ee85dd043a1c8444489ab15c51c8617c81111ea63bb20ebcf4f12c1041e05681071186075c420897d0e42257c13286e711ea1e7c4458adf125a101416a89691aa225523cfc841128a04cc74c472184ca1b9c420805f00ca1c8409781330036029c41a8aca8e431b9c5db833f060a006a0ebc1071186075c445896b11ea20fc488893f063a25546ad8101166e0c4418b85310a3e1afc36186c505e23724263802b167a1da4003890b0f461f7c3d78eef0cee09541dc83b30bea307430782cd045d075e056818f020e257c4b588c31082255425481d70ac61e7c3908f3b12d11c86307806b128a04cc7a987208f3f02b408388f5118625540eb85630952060418e8147125a184c1fd84d302363ca44a28053083e0ecc77580b90f1e1e7a4a2c84102d205ac6e081ed03c628641cf80a683af3d2c548892d023601ac0b48f251b81041e0eb810711f6379c478418f8dd22512083c1d7015a041c3738f5512fa3bfc0c7811b1de1063e13286e71d662edc19f8e83060a20446f3889c820f075c68d81d71dc202b40a3818f009601940358107023618c405381e30742059c50c8eca831f075c7708eff031e046c2ad8f1f1e262a4477b8f07126e3042083ceff0ab6041c7828f4b1e05063e0568169031e05aa781c9331bce24a2765cf2b1d953bfe79b89529dc302b437489451a3723bc43b8d97119123be7708f1683af02b40eb882111de25f448248ef916602b447c88ef11e6346c43d8ef511e1346e2ad88f11e72156c7a588eb00d605ac0f681e31cd60de468d48ef91f202b43748e110e66251420386e9026e02b4477824d0e660fe479f8efb9ec623da778c55b09a21af47784cf384ca1b9c30d8bf7147920d62e4883483af))))) (q (q (q (ReplayFast.packedGroup 6 0x3af6309821d0466303c48a87ff019e3af40934ed3895203a45728c4b12e631ec1b981d5108222a2765c35d12c93af63c687910fba1dfc1ec8a8e9d6b24bc4408a2f06e2227a4fac62913e918e6446887d11120f7457883fb0ac2158c3268a8f0c713a2e1e483cd0be539ce25486a49ce319841f28cca9cdf235c2ec4e619e96184c1fd872319c917e67a5861307f61c8c2fc4e4d86322f141ae82330482393444e4e5f85f20d7418d8bc50226042c44e825d143204cc0aa8f3c9c9b04bc19c863104da26440b14e4b84822012714c02d007632f2281c503095a05c270cc35d1da5317e11d823304821fb2574cae90e360eb403a8c5f118538461658cae98bf0d741ad8c5e9c03076c3bd4c5f98be25b253dc23914f537e601b83f49abb01147144ae98e360eb45744ba18cca1ae209ec4b9027a137a574c0ad00ea35747998df906f20dfc5d08de711c62ba44b2855b06b63b5a574c2f90dd20cf408d8ae901ee2eda6fcc9c7174135761ae8d5c9beb1af42634c4998922c326cfcde31e792b6e3748ada9b0f0abc4cc4c25984a09f26aecd5d00ea230c0ee836310ee03dc675c52713f605440118cea9adb0afc3484d5d80ea02b46a8c35d10ad2d4615885f480eb01d4487c8f511e2243c0568b5110b533ae264859302a202d462984150922016c3b987e2921f149c487887a995f34e472f4c379a7230da62fcca5111530de5a783110a3a317a60bcc6f1b3e329a5decb291c6e2ae2575c3e3099101d6056807515d6219c4aa8837121224dc4ad81dd07723c5c15e89c7152e2ef414b835f11452bae03a80ad15d621ac49f8911107e25b407d831117561b1417882f30a3a14bc18b8ad3152e00ac2eb890b167a1f643d18d39045d2bae5d08d3301f624744258aeb0a462c2a5d0cde710e12cee25486c680eb02b403a886b127e244441f895501f60c4418b86c515a600ac4858363182e0ecc1dc81510166307203ac0ad16760f2c15e80751742219c49b81dd138e0ee41c08bbd06c6221c07a831102a20bc460fc0b30042344a5dec37f03ba0c3c18b8d1505e20bcc07c8c1d0eb602cc2c2878d186e053a5d0c0ad1aee148c5758b6b86c6214a575c1dd1632271c5948aeb06fe2dac5de4075815a0af41e58b3b190e0d8c5d08867110e07744e38d5b0772361c1c08074974335dc5d08b0a977b1b1417882f315a6008c3ad8b3d0f1a1f241f58415081e16447748c1e96d71b1417882f31c022b4c1f3875b0ede1e3402d808b186e35121e5c3cb078e2424569885c9677011441b8aeb1015121e6648e731a390b566648d391cbe34720ebc0271202034424340ad83ae23f405688e512de2cec4bd895d05aa232c292894f1242213c1ad835919422d943898893115e1bbc378845f138a2dac68e42d591fa25ec292894f1242213c17782d5161626d46508b6519921c4c08186ef0de2117c24387dd1a3a0dec1d78df10ef52cee0eb8bbd167530b608581130fe92ef60eb895d03ae25bc6bb8bad86c6224a48dc21f1779121e1d883b311d202dc155848683af075c48d88f5015a23744aa896d0dda0dfc41f893f028e32943938997076602dc1578c331761246e0eb891b06ba230a5a4c01b146b0bfc51a4a4b96920fd232ec5c30cba2d2248dc1d711ea255405688dd06fe20fc49f814705de240473083b107660c4415580b7033e04045d848ef8c2a2a523dfc24111391dd6008891a88b7187c52541898ef61d9c6ae848080eb164c6b680bb09021dfc3bc87990eea05c40c3818901fa116c14a807483af02b40eb87bf11b223c45d6895a8f7f075c05687bf11de379c6164c9b82223a2c6b880a6985b238c464837f076607645dbc35b112123be6f388e311de0d7c5db4c0582d208cc120813111392ede1bf8de7123a212c4a58c051159075e61681d711e20dfc4e28b0386c6221a0ebc1d7160637b2525c5c114952c0e0eb8d50876f183c58141d786ba30b41bf81d707660764127c36310ed075e61680ad028e075c28b85230a4e0dfc1d981cd03be161c6578e610e561bcc15983631589075e12781d7078e2bca127c2ef0622040c12741d786fe156c0eb8cea870f157c76e42d581e60c420ebc37f1b821e042ad8bb705aa2604774872b03be0fec15981d6849f0dfc6e08e61198e1e046418b07193604a41c38791049e1dfc0ef83b71be302ec2c94ded86ba22ca64eceb509890b561bf855b05aa3ba43958a890be20c92606c0f319390e1e3b487630eb61e4409480930116326c1c386f31819370623f847d0e5535466bb836310f5249e13f860700a6249a698c23f144d30b605688d9185a330248dc10b097204c40b4806b123530b60568c2c99830d744584c2d9aee30461b18878977b1d6c5de877a980b0af41d883b305960b343b3877b180a148c2c38ce70e51301658581031c9a3006485821f061d2fee3c78128976f156c1bf8caf0d7e1af437986f5064a2604267872b0b220acc2f8848d8cfa1ef4401848d0ed52eb6376837f16b23c646574b7786c62dda5b3c3f10bd92c1e0798c0095c7392c02c44bb861212ea549c65911a125f632c8c04921f1494616490585560abc65d832490830b341db4807941600f421747cd8d9e37e23cfc1cd1cdd1e06022804706551cce3b1878b02091c8610e85dc8b0b02dc5b342d589963b9c7748a6b08f60ffc37986f51982) (ReplayFast.packedGroup 6 0x14747af8f3b187a132c2548ee514f2311c47f87dd0f9e1e341ff812709a5311e25483dd15ca040c64886c7061a177253cc4cb1dca12a479d8c310b6e38a436388ff05e21f7c53c87690206311a61ec6ed18620c042c18f871e6630c43ee8c3d1da13e1e7c085b71aba3e1c45e892a9f0f16dc6078e09044622dc45e890c9f0b3de47bb887110aa215c5e98f8386be214a7bbc37f06f23ddc7bf861511a63e061808f7a9eff28bc49988c907ba06327bdc60f0c2a359c4984f799ef23dec7bec35911453dee70c8ca51e553de61bf8f771ef228bc4714f7986fe0de417c8639145e359c4bb4f77945e256a7bac35b11113dce17c84cc9ee30c94193825304a204727b7c52f0ca93db61d983b1039638427b5ca81064d33862ad8ce09ec73cac7afc87706be22527aec383070226627abc6630bd9326654b8b5908c213e464c4d3f9a7e34527aac5191ea13c8607d8f209ea72a5c5ac8d3908c21f6a7a8c6530c961f7a7a7c51d09561312249c7790fc2124a694c1211a513c36111822b044e0c4454b8d910a420bcc45b4d299a522c22257c4f9095e133a042c4990cd60212521c06b0c52290a783c629154a296a773c1e91ae53b863a78c6e96870e841cf8aa51322029c0328b4302d53b6601e83ce947b13b403589f5147a3bdc2044ed3860239c6276806b117a359c7384ebd8c4601841f88e1c9d6b087c4d64a75826629d2685c37907f62d84739811b0e46342c19c4e4d8ec63c32714c3fb1ce61c7639185f2888f0fec223871c995f32bc3738f5515a31b9c760826515a2346e0328322995f1b9c088810b0226201430f82650466366c1914c2f85f2223c08889b91dcd0926089824906352ef62748d8e8c730be45748bbd1a3630bc31c88911d7a04440f88caf12ca24cc1fd86131e0e058c029841d07ba26e44b94c5b8c26183c4974639977a2ba468d8c2f05f218e41ad8a970c8a18941218e1314f60c6c08588048c732ba42f78dc918623af42048ee518b63ad4309835b111218e47394d1b8bde1bb475e840912ca316c499861307f6111a62dc16909da18a47148d1a985f17bc17c8ae918b6329475e82431c26102418d8ee1021630bc41a4c5b95d2329462d83791c99397e1208ed898b72ba475e8c5b1da539367268e5e9abb012402385f6977b21c41ad8ca510a51e5e4b2813710e10d0e3738265068506960d280d71ab9062e35f8c3080df0e0c79d80f703a22ef43cb8c1d00de06140c581718a3e05c26e5c6e71b9532ee65d8b089e93003c00c8c509e8f3a342154dbb9b7622c27a2c19f18661afc1934b8781d213a45c34f1f86c60d8443a4f1787660ec405b8f1e9237089448d4d1b80d6346a38ac6150e293a1e3738e868c371b9c30d432386020c8a748c6e31d212c4e3108b1298931bb46244ee9878e3c5a246c47f09192dde1ab8b769dab1b2c7744d9f9bae367a760c4ed1da932461e68c909d0700247414db38dc636ca557c6e1155d3a1e0048e868c37186c76043239bae0c8a5e7c009179d2fc60098bf09cef1b3c73b472f8dc61cba589c4eb1625018e310806282730c1409c4b7583f22dd2605c04918153d0e0348f469cdb1b3c7364bc183ee2f02775c1111dd504f6374813c9ca71d147294eb78dc23ada756c6e11d5939d63718e7494cf1b8c53344e38dbe138a133c6e704cd247e334891e9c4319847104c8585f2321279fc06504f13cf61ae8f489e7703cc79cc2f306213cde080831106fe206c46788d5183a1204485822506c2225a09fc04d027e029a78bc4811e320c42788ccb5064d3bfe0e880f70295331e66383b313663c5c4da4caf89da3bfa432ce6110ca17e253cc7230c5a3c44548499b8dda1c9c574858313360ec41578a7893372d6428e852f0dda2cfc39383b10766158c1578caf13353cce6b389189e5f215445e88a4988f12a418883170d860bc417985f504aa311c2634f2b86b60d6443a4eff80d63bfa624c6f30dea1af46244f298a5e19343854ac38dd22b0a31ec53f02ed172e31e85ca9e4b19145784f21986e0f7c5464e01839638026ffc017001e37fa78fc1a3176131d60e58c749e3b0f1c1e685d89e3300ac4854f17833e075a783c11b026e2ab44b241738c522a946d2826104f504e609c817301cd36963148aa51b4a029a782c25d04f53c0e1218e149dab13a476a416989da01ac4fa8169026e102277fc1f1022205b2738c40913e938563a78e709a0b38546824ef78c5201ac276827f05060adc779caa513223bc609a816a9dc701940b647ad82d609844c8471d8b6e0fec254831d0d8e3b8c6048dc905e21e443d68254888f1aec38e84469ddb1d3c312866107ca1792771c4a9063a111c3638b610ac63b8a775c1091de52dd62768b749dd31b442e48e1318a13b9e37689710ec2223c517837111553b86276806b0c4e346a76ec64515393b66119889c9d7b0be427486e9026e363c75e8a231e853b4e2f78ae908123b5c1ba83731da623fc415892f1256220444f84a90e4e3724394867710822eec29883e3098521060ea88409daf17bc20489331da713b403589f49d9702ec059841e9d7b0be427486e9026e363c5778f551446044c08583d298b7184c17c831d1dca3b2c7a583fb18b61aec38ec71d0be5316e2b1856107f612a42698dc115d2160c3938dc90cee0fec2548e131d7a0c6c0748ed318b5)) (q (ReplayFast.packedGroup 6 0x20dc49b81890f26160c608439f80f6256c376877503121e4c2c18e6100f60e7a3bac07b10ce06243c9877512ae242441b89370f42228c1b988bf10821efc66388d89083183430a8a49093a24a23dfc937106e22fc0c083b1076607140ea81c917ae266415582af0e4e1cac35f8f27062225640748ad08f43255c4848837126e1e8445f822707620ecc24082cb1ddd1e861ae877592ae242441b893712b60e7c7be88bf076634345ac81831e191dc63148a78873f256c049ca2f12ad01ee0c487930b0601ec04988df0ee222341cf897306ee15944544771812601ec46f8771172e23123b8c093194a10061ae89728127100404981890f26160c3b887811b820ec41d980b70f423d1435f8b3917611dc6200809303121e4c2c185658f0237041d98f451e69100604981890eea1594049818900f61dc43c9858308022104314849d09da1d3c3df484186ba2e5c45c440187621e046e084008f7f0ec41d982c9038a298429e85a288030ecc4be84008acb024c0c4807b0ee21e4c2b28583073e0ecc448884b123a252c66388c91e8a3cd41b888ac873f160c1cf47a1816e1c9c61982af0f410e7e37687811b822cfc393839f076115962b2860d0c1e18541d98ca512ee24cc276806b13ea387420183d712ca2bcc0c18a088acb15943bacdc10f020ec41d981d5039224144cc4565994a24746e087811082331c1d883b311920b2c0e4877f01321dec3f988010eea159439347758d76339c1f186510bb1159648e85830e52154c3ba867d087a16e454a856507ce12a465a86c68eeb0b24426844712663b5c276862900d63bdc3ba8a5b0f7d024e0c4807b0ee21e4c56f887915ca298c46980931b752b9647188cf103623544cd4adf994a238c6578cc0932b1474647477190b226543b8885306ee21541ba8d8910ad1dc64ca87711686215a3b8c35d132905a628a817680f706243c9858300f630f40b48843122a250c3b8888d03e20ddc4548f350766068c0cf8c33152231245c389608ee305a40c48943122a210c3b888c5020228f418883b107661afc0ea81c90e4e0abc7778e3713311dc61ae807a82d330f403d81890f261dc45f1809302d21ee45724169876237042c1822705960c5c18780e915123c5c4158adf02d1024e30a83dd181a160c623837710fa203c0494c479ab2089c409889b01252f8e0808a3d06220ec41d98f3b1aca08ac11386bf03aa07243dc8727055e3a82572c88106ee227a51ec101062d1dc62c1877106ba21dc53183771172225440c88171b820ec479a8447033a231c37382651a363a623b8c35d10321dc445c84ed093a18a40358a3d14923b9c70e8f07007a092a3b8c3b107660f7440b8dc10b0607140ea81c912fa230420084e9026e26640b382af01d237d43934401839207541ee8615088e0b2c77784010ee2106c742849301fe314a4bec3dd15ca060c57947b9893a13b43a783b107660b240e28a610b6214f42a9872b0cea25f435a479b97c61ac2049c3b10766356405b82230456089c59e879b0f72078404982ce987b311c03d4c11844e3cd41d9830f0d7e30ca5a1cc3d0f25111e5788297181d01ee03d897312862454421818913350e7e1578f1680f72d0c60881890f26160c7148ec111220ec4164807b0c1e18544bb8adf126501ee0f8884d0616111c1cf83a1014e128c032873f00f601dc4568a0d0c523dfa223c301117a39c46b38965088e24ca760c6ed145e398639383b107660abc05b8c330f430b3c3d081e09c53062471488c91176205c45a899a9c532d0c608831d0f2618e4617884d112225dc0888ad0968730443c98b43194a25ca5a1c3011c5204046b28ca5126621342768e710c522d0a714ce27194a2322713c301063a18e4652884d12ee187c7608b431acd30460c4899590162174431899b10e11c76008800910bd062638e8995160626541bc871d06fe2364433835d117e0c044ab838107061e4c7388301121220dc49b88671f0224a445e81891ace254c0ea895907720fec76549958e3a0dfc3c9871b132a389c1ae88b1182232be0808d6511a6127418b82270c52292444b49958f260de438e8caf06ba0c044ca88c506c622347148e71125d38a6180837902020c4436188bd1ace25846858970932b0c043c983790e3a32bc1ae8e711329298e3a78a62932b0de4714824f1f0226541138f1e932b35641ee89949c5338a40808d65062e089c1b0889e9c530de47c088b906020de445e8d671182231c2db8e288e431c8418d4caf8e3a311e3c9886d06ba215c1b18853187b36646b28861093a0c5c113862914922152617ccaf185d1c7638e87938e360eb40568ae910cd1c761bf83790e3a1e4c4368ed311bd1e4e38e879306fe0de461e8ed311b130f61bf8c3d11c628bc3e7c897194a1f3a61ec3791da529e60358a448f27219c4388a2f10aa32947c1471d87060dfc38e892f12e6255c652888d14f223141af88a91e762d6428e8a9711be0c044a1891510da0de47a88793024e22f46b389611cc225c253cc8df10da18e465789708e3b3de41bf8f770e3a236445888e3112e2f4c3e7c35f10f11c761bc87cf10ce24a47c08301117a359c4a989590b6e0fec38e8f4a8f9f3de47bb8f8506f23e0418087cf1266232445e8d6712ca111e22389768f9f0de47c0838107060dfc3768d91152e2d643b08c311e52) (ReplayFast.packedGroup 6 0x1ce42ba8d948f73077429285931a6a32a43878b6501761bbc69347ad84822c7a3d0c4f304b32a945cd418b84b20de40c5879d927e19060ee8c4e831701bc4a7847b08fa33b40c5893a879b14444f1425984b20744795825903a201bc3e2825903ba072c0e8806f0c8232a469c8073079a0d6c449887d10f21f743f785670f2b2a4408d8a668c8309640ee81d106f201bc3d6429d921a20ec4e440738a5e0a4a012c29f053a0094039463996961ce220bc641042d09663178258879b01bc1be8be90242159c5b087ef07921f72149c6530e2509663ca83b90f3a01bc16687a1195234e43dc870f0e261aec329864f052e0a4c31c8b65011e06a41e3814f0296390421f87d9003e0f343d788010f960fac12c867f082e20c23dcc7c51a7232a41bc852f0c7206a40d68a910f711f163808b1a8f7314943d6c35b1eea224c0b8888a8c730e2c55a86390f811e861bc837d008632a469c87a116ca320c389845f1c211e86166876b0fee01bc292852f1916159c63c8e1117d21c040b8890c8f3b18bc7954795855a0ee2317c7610d7a279a2fcc38b059e1f122b2cca91b220abc4e444478aa62fa21e6cca9150208344d642cf99521c3c3898b6519061bbc22f8764855f14bc1f18b6483171c040b8c74914e101be037829915d2160c0b883b1076602dc0e881cb03160abc42588c9123a159407d82cb18920f32157c18b02e20ecc0e581d1076202dc03782990dda2d6454b87270a3a14bc157862d18fa03ec1678817116a38420c5c06f02e20ecc0e88bb702e20ecc0e581d1076202dc3768b59152e1c9c28e852f055e18b4223417187060e040b88565194a0e0c1c081710316159603782991096232448e80fb15722ca454582f1005611d46898c75077202cc58c418b82e20e041c1806f05322d6428e852f031634e42b281db18fa03ec40b88b51a1115965ac852f0a3a2a5c03782990772010c14b8e11157222d20c5ca9716b214bc28e86ed02e20e041c1806f05322ba42c1818b03b60b3c6218c2118fa31d43bf862f0c5a1fcc3928c45095228243638f6308eb3c6455c42cf81f63d7a0c5c06f0532062c07d8f6282e301bc17d8171176e0b3c17d817107020e0c5ac8d390a3a14bc23a81db088d11d669c83b9059a111e1ad8ac4859f0c2c17d81711ec50a6661886ed1295069664885dc83170ee40a880b300863d720b8c06f03a203dc6528eff07660ee402181511296046c1bc837f07060e0405988e3183a1dfc3e5879902e226646b38a7d067225dc4b2824d141217e4011818b07d505c62988c4b0a06061a037c06f06ba2ba478f824f157208741138e1506c6223206bcc1d18ea3c02037c35d0df62ba40e880f71dfe0b3c1d983b90086054408d837906fe0e0c1c080b308ea0c041a1829901ae01bc45d877b034a1e540b88afc831702cc2238db480df03dc62181d100860ecc594818b00dd0a6607b8185030e0a6414a851515723b844628a9d118d11d61bf8f3711610b3e0e880f707660ee4021815107060e0405982cf13321eec3d088ba879b1c9c1e6872884b7096c10d43cd9876361a15dc46f1bf108266118f6683c308242b281e0841306243c9807b03c20824330874f093a188c1f286af0d72179c2f282bb07ae08743a784ed0df60d7438c851515e628f4460881900d63bca104c1e100f61e4c23a820903c2062403d8793079a1ee2104c1e10412159603d879308eb1d3c33083e50df631bc2a18eed0c4a292a104c1e1031201ec3c98583079a159410443cd86fe08261e68a6310f1078603d81e1041222b423a8359119111d6312823f17860f5c545810106be2242104c1e104121e4c2c186ed194a39820f0c1e1109a212c48e894b0412062403d879d11c61eb466388c904860bec18d88351c26042c23a47ad83c21e74471818900f6189403581e1109624744a58209198e0ec446482c904860a0a3cec1e11096252c10481890f260c041d883b3059a0b2c3ce8eef0f42389c46447a182023ba4545479d8766212c48e894b0b062ec478b819f18662a44624896501d22ef20f0c2090dda30c43c985830dda32945ac851d0a5e0ec41d98d39059a0b2c61981e117621e7431cc8230fb90f3631284ed1d7a01ac4fa8ee7149e01445528a1d050204bc3d642098f2606241bf83cd04121bb403d8c310f9e0de4769830106f2359c2e68b590a3a14bc54b86450f4218e479747a1978a189411f8a51144e019450746399136227c45586550c5e342a1e6c37911c60c0445e8ed31ace2594499886512ed0826376837f03121e4c61883cd041222c41ad8ca510f108261bc86ed18620c0445e8ed31ace0e041bf8ca516b2147454b82090c7230ba104c8b5118222e44638f511a1617e43d8820904a90f363c9818906fe0f341bc804710360c0445e8ed31ace20ec41585f9108d0f360c4879307020e0c1bf83790f420f344678301117a39c4799890d1a1623fa37cc6f90a7a3b820c4c18900f61e4c7818e1510ae087451e8b6a8313218c42e880b10e2266c0c4885310e2218c42e880b07060e041af885506b61e8442b48418eea1efe08187b7844a0c5a3d0cb590a3a14bc7088f3b152e34e41dc8f5113921f643db80ab0eea000411282a08eeb30043af439f87da3d5a0c4cca510e101ee03d8775110e0e7c0c483771145062603d8775110e0e7c1ba88bf12ae))) (q (q (ReplayFast.packedGroup 6 0x2cac46d493d8e9215c44f381c50a7210462b884cb0e921c0449e8a711a920e9c20849e7800e0eca482c1ab0acd21967928960906b0e8c19d47d3800e0ecc1d881cb03b605c44cc47c38cc6188c357479d976e0c2c003835b10fa203c44184018766072c2008f628f2b0be46eb46f989963b940908d2917d20cac23d8567055628ca2fcc6e114e2368c41a8bca8bab271c4b64585800e271a29cc54518d511d64a689a90a7e2194208c68316fd10061d8817180e632a4708412b81ee2bf2003c12b00de10044658171063a253c427800703a21752003c06f0256001c5d6897a880304ac037800703170d744bd417180de04ac472800712f60d740c5412b880203ec0038147025612a44be841103a207740b8831116160f2c5458c4b08ea1fa429c84f90f2905c620881dd080203ec095817106220bbc46e87450b0910460958411080116160b8840101f60de446e8d5f11c216144fa8a490a7a1be451b88df0c8a19a43078d8d112d16160b883790df61ce46d185f888232cac4be85d5069b11ec23e8cec825705c437d8379069a07440958a7306c62222095c37902e201bc1a681dd03b6072c20080fb122220fc49f83110d861b1417782f105e62b4c55a8ab900560ad415887630ed21e443e9812b029a10446af896a869b0d3449d883b08022cac2ea434d869a16142008043189e17521a6c34d063a0de40b886fb14e624fc41f84010bab03ec0378a60869b0de40b886fb14e6161446e41718e02001c200879d063a17544488171095224140e880071296212c037834d055a279a2eac79d030205c420080fb000e12a4482831d123a212c1bc806f06222c2c36182f105e62ae45458c4b005611d459e87c30fd21f241c582b505620ab41dc81dd0a7213e4548811b1d6625dc2fa8e730baa0faa0b8c31d000e252c425840101f601bc0b8896d03ba29861dc82ad0f42279e6ba8b1882e3001c4b2837902e120c64d988e28f3b001c471858596561006037840113ce0d74530879d118607741dc8743055a20c445886e3102e22ec37d83790e76154c2c28ab48f3b279c1ae8a6111621b8c37d83790e8a368c39c87450d061e745ff4a618802279c1ae812114c12676059899c94c30d8c77f887694972a442a987430e75292660a8659146e145457e49f58a862c722fcc6830f3a3052228c4510bf1279e200800711921c0400389e709520de44fa88911492304c4b64a4985f21b8c3a4873b0aa631824fac00713ce1b8c2658379028e01f44b684f103ba27d45488b61029e154c1fc80530e761d0434d86a10d0e10c44bb83fb126527d617c8af880fb1b8c42684cb0f8a1d2404e81f309461ce46d1868318e6151403e49e7800e238c0908eff176d1e763338543146d17e600b8f48883322442a2896c88030de400389f5083210020c3c527030d106600389e7000e106407b8a4914c110661bc806f06022f640038701063a106446488bb102e230c3a181dd1b6602a41dc82ad0bf1106600388a103ba0de41808ada88030de400389e713ea10643ce840101ee292c530c24f1191292e0038a4986ba2eda20cc83f03ba010a200c379000e27d438080070832310c20044199982238a200c37d06f61b8400383790802232446187430832077439d873918d223141dc85770d06189466682c916b62ffa200c37d06f6001c4508401083310642918aea8833077403783b902a230a4059877f0ef227244cc87f30fc219242b48591092210647194401800e22840ee8a4908020bec121835d0c4a2dc4003837918e60ee475b8c7705921a2c34385c504d23092524c6e10802110c0a382430c4a388457d85e70bda1b5c1f684f5080e30ac27049f58e021d2453889e792ca0d74460418b9656232a003c06f000e062c4f1c8cb00de03ec490894f109e2d3c297853311262ae4545802b186e1e9e1af88ae82d306ec288857c800f001c22981688bf31e8455a44539a6620fc488893f01f62d3c297853311162ae4545802b186e0d7c45341698316001c46188bb02d20c742fc400788a603ec0b4831d00de051c1888b4f0d7e0bc4179852f15721e8461083cb15161c3401585d70eb6001c59e87c10f4e1f241c583eb012e3c84117482388fa208a4bec4cb1dc924160d68f228f43068462e407d80fa1e845ca44538e02114a418c1a9035a2a42229c18b103205a437183790e921f146d18a710e761ce404e84a31182154c343868319da2a444638bff03520fec22988b9120a0ee41a681c5106221da482cca9015222d440b88bb05920ab4708897d112a19943118a988f7332a44d64169831605a44cd837b06fa2cac45d8817116a1ee4461416983160de40b488b111aa233c40d80fb06222d3c35f82f105e6145428e852f0a6621e455c8a8b0e1a087401583d70bae191461b89ad11be225c3158be70e9202146d18c1482d3160c0c5837900de0df45958ca9103222ec380874914e223040908a910c5e154c2b388770e761cf43f989050d9a1a0c167816917fd10462fd85f508220ff24cdc8b11a66237214ec93b053925f645d8817116a159446248358e9215c439e89050d0e013441a49058932151439e85af0d162532432c94d0a8a26a241ac5710d921b4c5378e38906301f412c482388f62006676893a8bf3077469a82ad0bf206b469545f98a4a01bc2fc47cf95b22a423e2c7490e76) (ReplayFast.packedGroup 6 0xc6a550c2f913712a7e371833b168a297253cc0f71c1929c630f8a6f8dbe349232fc6710cbe005a531c443089e19ca125c00b002a04b4125810b02c5134626884cf024a302a4d4c56d0a7a26a2519c25d17e127563128ba0930b1b8c30f8aa288b307742968b591a6a0ab402185210e261c3c4f08593189e116435e86ef035a02ec4e4877f156a0f243f9898480fb0f7430a8a0301e6040c03e8ae0936f00c4682493d8c9e2aea480c04d1ed11a3e131868e8fa7364469c88a88f2b193c389463d8dfa338a31cc6ff0a2517862f086dc8bf3090c2c2c625050513c60d58900893707e475780ac88eb0fec30985f688af11742ec43cd88fe38b433f41db83b63c0210cc01504320f341a7419d8bf2089468a417f86f60b2c1d8405d8e36001c0a38937106e2424451895b02fe11d446c86e30e9225540ee8457117e0be402e8dd312a613c41dc82cd0596271c1bc8d67067a2564204811b06f22ad467a819d1eca3d0c4ea445783ba0ee416682cb138e34e455a81dd035a1e8422b858d0fa603e407585191d6901760ee86e3000e1e5417c8dd31d260ba404e86e30746299c6b389e715960cec08d89591e1e2044126817300ba24a414186130c4a255c49e814f0b6e302420785d888eb001c4518909106e24dc519874912a905fe003895b1146242441b893708ea05fc45f849b0c7a255224dc007114636044ab86250dc61c041d1873b0e72368c2ba858482ff001c0bf84750dc6051c17c89b7093629c44aa449b8dc6051c4e38379067a038c37187010c72245a0bfc475000e256c451817f117e29bc4aa81dd07720b244e38d8106f2255c31286e30e361c04180873b0e722f642bb86831b66234424d899d8cc61ae20bfc4750dc60be43ca8dd31d2602740bf4475800e256c4518909106e24dc46c8a63146622fc4aa82ef08ea254c18880f90bf2392469c837b18ea26720bfc2f90dc61c041d1873b0e72279c19d8577082e05fa538c2f91ba61b8c0a38a6f136e299c0718cb3051e245a537c7011cf5298e003895b1146242441b893711b228cc003895511b2256c45184751a7226740e88a4986b6221a4cec00712a604844848837126e1c6c1dc83b30296053c16682cb06f20df400f877b0ed6267465a880308160ca433f8405049a2a844ac83fb0c263392519c1dd07720b3469b89c688eb132c38080070ae229c46a48379074a0e9c4f9809b08ea2bd4443497d92fa22224fac65f16d1279e1828bb893c7099473e499b81ea38324becf0b09a91f5e11a827a8c7b18f43eb8d3492c7048466e494d95961fb249ec95b0c9e255a3fcc7d90de2347a2fcc90b0bf11f5e329864b052e1f4e1878d150d7e1f6428c870e8c7b35f418880f90c7a1c323cec6f71bf918f63788d390e1a1c4c35f85290fb217e618880eb0ee917561138e068b0b1a2c34189f311a20ba43318a988af308ac6ab407d8a46145c26081a480df15b431e403f80ba08f401f400780de01f4042897b000e2bd45d6408580fa01bc4f1807d00de021458d417f922e0d6c0bf4539814e26bc6d5407d810a01f2229c4a1153d11463718a5d0f8910063148aaa810b07444f3407d80fa1d0c200808501f601f45858515157228dc78f822718c510061b1807c849f14545854085810a093c03e420d8d161a5c4a685ae810b0d7403ec0070f3a0214448807d0ba9052650d85f50c6e083203ec149028e1d2438083a300fa17e44b24149919203ec41840858f3a02140a441718af21cea0a4c58508a6230a042c0850f3a05c40a480fb000e2ca41d886bf15722a2c386821d0bae191414b8afb111a0d7c45441498e92001c43b8149093a26945cf4149800e0ecc45c8749028e071420084f3080a23045ab88c507ba2bcc28a8a090b5a05242a98a9088031a1c3a485711c8a3ab429c86fd17fd05c60b8845108011be63a487d688a303ec00383b3038a104422883c714122432228c0070766071420880fb081611444be8bab0a5e2ca435f82f105e62ae4545870d0056175c66b4451800e03ec41d893b11122d3c28e852f1eda301a200c0071176205c45a840088231d2424e85711cc505c60b881470822132c27987490dc6001c5d583b30a2a07142d685b30ada126459482ed0e0232cc2284411800e10444b1883b127624344958b290762184c36182f107662a340e581db1ad20f7c6894411800e1be41d981cb08211be61e38a8c882315c43a4800707662eac0e2851513521f4c20888330df11f4e3a480410df31c046d94411800e0ecc0ed81c5076215c43a484070dc62eac28a851d0a5e26a42d78f6d09322664154813f09ca1b6c36984b71a921a0c2284171800e22ec40b88b51172231c30983b30762072c0b884111ad21f4a208cca90d7616dc2de870f1ede1c32042c79d0822021449e44118b0a266a042ca49000e12743a483b3076207140e582c9082222c4467881b11aa03ec5d58a8b02e214541eb889718ca02145cc856d1829104600383b303b6072c0e28ca907621d242c1806f16561be446084110a8a1fe24cdc8c31656266a49ec583000e01bc3a4893d080a27d45198b5707660ec465481cb03b61be445888d311be298607d8d64927b24f4524c877165621e2519c007028e13cc4fa89e7038a28cc52488b91c92234a524c4a907f633b42a98d290b5a39544584a33918e392447049f59182)) (q (ReplayFast.packedGroup 6 0xb3e0d480130012004400d8377109a2044292807d028e11dc26083270aaa0b3c01484f48aab004c004801100360ddc4268523902214945b244f597da2132167c84d0a4a2fb442681471066034408282cf0f1513060d4882700821b1417a82f7098a130c014873288ef06a40098011001220e4413883300820bbc1888b95061d0dde00480110026201403e83771dd6395c0d44377835211dc00980090022006c41c88051022209c4198041098207141bb881507660dec1be835d10320bbc79d8bb889832dbc03e447780120044009880500fa06a41f281ef0096013472b816287cb07bc0258013009a3bac0b1404f809e012c4fc407d80260024008871d102201f427a800707c9115637084e488a300a420e43e59042013c02582e708ed083639d86a10e8101f6106801300fa1c7400480110036014402683e5107a13742a9858d03ba074c41083551009104e1a8882087cb028c050809b13e6004c03e871d035208340048011003629e40038afd01f62014410836710310836009807d0e3a004c00480110036204400385270a4a2084402836f109906965f4812115d901f6025804d00fa175c0b2407d8352004c008800910220f9440c82ef0036014402588271066010402681c500fa2c1c228858d0b26040c08085530912201426e81ef107a20e405684a915e615541eb8455085620b41ee8413081a21143128b57175e01bc40a8a1b0be633dc243407d87ca206400980110012204400d85150a4e148c2928517100a21340f780ad041a13043ce801300220024408810301e601440258833008221143e281a500fa1834505882c8f8b004c0048011044e0ddc3f6420d83520f9410645d783520f9472b881887cb004c00880091022006c025804d07ca05ac48081c503de03a4402852708a301440268afd176616321f2c30b00260044004881100360144025804d10720f940b280e91dd620144c185270aa62bf426e883c87cb004c18580a1013607fc7758900841b26cc40c41a9903a01340278e7503520e3442880130022002441c81e18026002400881c3974220420d4cbc5103901be03788f90bae200c4638959151601bc4a38919108e05d453488aa82eb3cec5f7412d8622040c0798bee80df0f940a388e1035225ac1f2845103e2212438081e112e21894591829100de24c4052809d074e15d40ba87c503861b3c513812d069e09144c3406f835225ac3a487011092195c3318e5900de14fc2b686cd041a1cda498c749154a2a646ca86b083c307844bb8803118e11446c08b2291c32eac4bc488f9b2214844d989b501fa03bc5b382230a6a26b2228c88f03c225dc40188c717a625620f0c1e106c222aa0f0c95907ca051c0f0897906c6223c228895111c1114640188c7035225ac3a28363111e040437d83e51092114418083a3196607e44d48e590a86394c532897112623dec7ac495190062e5c46342d385a6387a437c2c50d210f964ac886f043a308a104c66107ca281c104486f92a221bc00388f91006231c0d4896b1c2a25dc5e98c0692a321bc00388f91006231c4b88c0b14c224c460989770692307c4558c23043a0b6c0d4896b1092127431486b7140e09ec701863b0cd60b0c0538e5912a215bc6324c2390de200c55c88c6983f200c463886f182225c2609c803118e21bc4b8800711f20db44558c11844e2ae2605c86f000e23e40d4875312d5301e1aa888e980301ac09b8b6d14263aba5f8c6e30dee0e643a3873a816302c420f415b9d5e056c5094a8b82062a2c015831697df1dd45a14be78af21f625b6c4eb16d92f8e1c683c2944328841874bd985ce1d2c5f786e3156e3abc71e8e9097af017c6e247d784ba1f5a3dbc0f90f6d175e1ab89768353200c46389471232211c0d4895906c625dc650852519521afc3778b0d16ca1c4c187802708be175c3dc821f0ca906a64478803118e35dc4ac40b386220bc418b81dd029605441d983b9035202cc0108d6a9773246c1874b2386be22aa401cb231a5d1dce3b9880296472c8c1ad888e964725642998bed0e2603a459182431771285629287128f931d0c51b477d8b86110237cc6f10a321c2a08fc11f038e052a33cc6cb1c550e162088a150df1008e29380f702a2052c4fd8c29161a16345828415016a047c011845507d61f243be87790eb215a41c28678960b149c5824bcb87ce1d7a5dec12f021601ac5098eaf02c52ee611d89710c9e22aa5dbc53317d92eb63278d4a970b042c5c24bab83c225625d0c00703c1116622c89c497370c0c12e8f3f1d212e6609783051e5a3a425caccc903ad021604281e0970f195c331800e96ff1c3c7aa870c96d7074407a8af506220ee41c1838105e20c5c60f8150948f291c0a84b698af23452572c61307f62b92075c0eb1e711ee679d87b88c4301ac310827e96cf1c4c327870f0dde14846c24b439a7201cc65487d8967312dc26d8aa90aee02b2237c62716cd0fde01b846f07ed138630f8e771acd0ca625c813109c104a61948325035204a20a9c15301be32fa595c31105de225a58cc13714cd2be61b8889895d71a1c6ed4a21843a089c5104ae5824234a46728e8f09a92b861ad887a95bf1bbc323870a95b7128435b47038e061b7256cc6ed167e1c9c64c83b08313062443348358dc620d2569c5c508812b4669c8ab58e2614a43ec4aa385fa) (q (ReplayFast.packedGroup 6 0x14cc4aa4169947202b40ba88c30dc60be40b4833f0676278c09780651246367a0b4c16902ea230c45088a704ba2d245168968969309241218b4882d328e40ba88c305f21bac05686e30746299c41a8f73025e04cc5e0891702d21cec3a0869b0d461a2c0538923178b01941414bc1842e105c2278e88947305d44618bc1025e0be451c88a117d6222c5e08137178a257a5f5c17506ce230a5e0c38d02ea230c450836711163dcc4af8bc502ea230c590c2f914262f0451f89f91642058a5ecc111111628144aa4bc581d227a44aa4bbf92a220f4035840482eb229c450893f122220fc4aa8a8b02e92ef618088349773093441a44e184ca0b9c5a289f909c12ed615a867e976717141ea4bab85ce1d2c6d68732973f010404d896a972b13d405187389703026c36e4b6f85fa0bfc00d4b6783ce269a5afc4030651213637b874310992d5e330869084930be4124496d81461cda450c96d1142230a5a3c12106fe34a465d832b07f219d412685f1165f11dc1bb4b23800e25520b8c9db02e2029a589ca3f02d52bee3718dda95d726d446e4ae98e861bdc560c4f5162525b64b68ac115f623d437d8aeb0c8a2554574896f0cd219844538969044e344438a860f125a1a3434389af142e211a575c8f512aa2ba44b78a3706c6145457589549627028c23b8b118e723a5c4d7484d814621344134b078c1a183c3054afb86ae25b2576c9f907852a7e1cc8a9e958325b4560875111e92bae59b888a877f0efc4d38add82660ce2560c95512da2ba462a4aaf979e075e09980a6809b01340eb428d981a040c648425b860e0a3412d4aa585ca1cfa004c0091801056e004815a953f00245ec438580120e1254cc0091779126e004849a94f3002474f4a7180122a7a537c0091db114e6004853894db00247a4425980120962532c0091e0d29760048da482e700240b94931801224c252bc009193525160048944949b00247ad4a3f80123aba51dc0091d4520f6004883c90430024410461b8012186a518c0091bb128ae0048b108e670024399468180121a0250ec009196d285e0048aa4941f0024628417d801205f2489c00912250f3e00483ce87ab00241ea444b8012112a505c00914391136004844c87a700241e949f9801228aa4f9c009142d278e0048a5c935f00244d749db8012295a4dbc009141d0b8e00482e2836b00240da4991801226421c7c009071d029e00480a6934f00244d349a9808a30d22afc55f186616324cfc0f519a521fe004887f190a1b8c628498b90be001c40849878c5212846a0498588ee115413281e090df1a2c1cd873c862b14cc0808885062917be2f7886e92fb17bc6b6406f95d601ba4bccd6300dd1a3e347806e8c43188403744e189c201ba4bbc98500dd25c6538806e8c7b18f4037496b94de01ba4acc5ef136d25464f1806e929317bc4be4343868601ba4a3cdf700dd172e2f785ca92633b5403749279b9601ba48ccd6700dd2406702806e91f3305c03748e1924e01ba22dc45b00dd231e679806e91573b6c037475d8eba01ba428ce6d00dd213651f806e90933a6c03748479d7e01ba422c99f00dd20f674c806e90673acc037446988d201ba271c4e300dd20b670d806e9053382c03748279d2a01ba410caaf00dd099e133806e903b2c4c03748199d0e01ba30dc61b00dd018e031806e902b2524037480d968e01ba304c60900dd200e5fb806e8fab348403747c58bde337a3c5cadd00dd1cce3ea806e8e3b2fac03746e7970201ba372ca4d00dd1b7e6a7806e8d433534037469195f601ba346cd5f00dd1a26653806e8d0f351c0374681947601ba30fcb5700dd1876518806e8c33309c037461798fe01ba305cbb500dd181e4ed806e8c0b2fcc037460396be01ba300cb9f00dd17fe597806e8baf2b04037426384c601ba2e4c5ff00dd097e12f806e8807100c03745c78d1201ba2e0c68d00dd1556340806e8a471724037426584ca01ba27ac6df00dd1306372806e88ef187c03744558dce01ba209c61900dd102630e806e880f17bc41442698bde09a21f2c60b00dd0dde302806e859f180c03741e18c0e01ba0d4c60100dd028e343806e8143171c037409b8b8201ba03ec5ef081101462f78690809f17bc203404b931601ba020c61700dd004e32b86ae80230b9c5df40098352012c40c82ef00120c44187802706be0d8c40a80a30142026c4138833008221340ba89f2801306a402588190146028404d8013001200444028b9713e501360cf83b28097026c05180a113e6013c028804d009620f42098007101a13a426e857103c22142025c413009e012c0098009009a0044003880d059e013c1ae884d00fa20b44f4853305f603a457983dd13722112167c80518b207c40b1407d800e2034028804b0026002400884ed00fa20142998b65093a331203ec80d0096004c0268c5914d9013e00980110012204402781a900fa2e5c40c407d86a2004c00880091022006c0278527030201f4050809b0096013441c80ad03fe260c2a98c9d00a2013425384a908aa20f2027c01300220024408807d100a0b3c1f28377109a06a4177882710660104545830f02ea087402787ec859f004c0048011003620441bb884d0a4a06a44138833008220e4167837b06fa11dc6508ca90e261bbc22f8d1d13920ebc6f844778026002400885230035) (ReplayFast.packedGroup 6 0x253c21c8437086a025c04a808d0dae18f417f82fd0fca01841a6829d0806136c302842f0aee0fbc30e463d929e24dc36b863d0d0120a6218842f08ca003a340c937129e1bdc21c8437086a025c04a808d08fa11e41ba8ac50e86028c58886670e6e1874340856c8daf10e421b8435012e025404686d7069a0a742018828921f099c1b488ba920714f430e48f58ae21cda0a4c4ed03f616ca002c0050291008e0e9802290df0eb4534484d808e31c212cc09d04b1211e31488f4904313ac5af41f783ee2a923e1c4970f8516c63a5886e8937027c24d45838c4a2eba03ac75100e913be2c184ee83ff160c0ff454b8b06152a252c583094915fe2c1857e8afb160c2be454d8b06153200dc5b1003516ae2d5801a8b5f16bc00d45ad8b5a006a2d4c5a9003516ce2d9801a83f307e400d41fd83fa006a0f2c1e5003507a60f4801a83d707ac00d456b8ad6006a29fc53f003514f629e801a8b43168400d41fb83f6006a274c4e90035139e273801a89db13b400d459f8b3e006a2d3c5a70035128e251801a8b4b169400d449f893e006a24ec49d003516662cc801a8b2f165c00d45738ae6006a2cec59d003515d62ba801a8adf15bc00d456d8ada006a2b8c5710035126624c801a8a8b151400d45438a86006a24ac49500351d263a4801a83e307c400d41f383e6006a2a3c547003516562ca801a8b37166c00d47538ea6006a3a7c74f00351d363a6801a83eb07d400d474588e2334203ac7430e9e01d2340c5270b11190633686188c3b006400b800f0fc9099e104892504ce187405680750c821a343a18847135d190634683a7142d18761048925015a1a04426894e84cf02b41048925081211f423d864106ae23b44618c3111aa1bac35e845504ca133c49d83010806139c0f0861d1552099c05087e500c629b20f0c4c108060782320c93708fa11ec32088010412249449b88ed000e218c4a787450dee15c45398b75135d19061048925129e02b434045ff847e1a42104c6410036102c05684770412253c05187491346240c4ed88ed104210142ff83770da2098c34380a69043208445049038e92028c3738e4f0e790826320847d08f60a64620820911da230c46a8c311b821af41bc84cf127622f4450c8a110c50826056864100360a6423b847b08f208244a1861508360f7449b420985ce0822320c5830c821c6c03a884d86ae0a62320c6410c2a21344a146418c820f5c23d8479083521364a780ad0b0621341c2c3851295190649b847b08f219044a1882f8c2a06fa320c0ad0bf61a244a545fb8a4a321a208c47b08f218440df418383060c421c2c47d08f216242928936815b02b400d847d08f224dc1c2894b0a4a1622056c937015a16dc4a185fb0d862ca420888628bf702b42df86c312060234417847b08f224943098937061e0c445948f3b083e009c5714385815a16dc4a186c30b6a277c66540ad815a250c30787a0815b189423f847b0f4217ec309824d124a0e1438d82990c82104447a80ac8c83218c1ab88a111d90e164a786410822218c49b800710460e144764641929e006c48788630c8223b4431801b08fa11e42c881d306aa220a487c62500d623d44768b3505922bfc441827f043a08d412289b5062e1f9446a80e9173123d61738b3488231894276806b093a32f4218807d0822253c46e88ed05ce281c2f18d6091bb2e8449b4411893a1d2454389910821230e1bf8dc09143001c49b47a188f611fc2f947938b26163405d8d188713364455a40d781d6267c07a81d30622054418b89b30d7e0bc401080d71352156c5358d451c5e0e2206bc7a11b5102ce0ee83b9138e0ab415e8c4f008602cc06b40f9800e256a059c1dd07720b346278043016603e469f4075815a243c03a879310e5223e5ac85190a520af47084075921e001c03a895c91172f9c32a486b892e20b241fca3f04c22b34509417188a63b7442341698dfe05c200dc01b11ea0d4c0b4401b82d2006c1ac88c28037222c0b4883f0cca189411f8bc3075a2c8c43580ad05be006c00a878b1782101c13482a7013e0d7c043401b82d220fc11f862517861994591886b05be29440b4805f00ca006c1af8289010e0a9a445c169107e08fc31289d6907f20fc4b4404d85de26d4188804d064d1ee64da8223004e364444787850e2614bc3dc483f875a2c8c43580ad02d20b7c5758449125a20fc46e8301074620d42668919049a37ac4af483f914205a449f8911107e223c1af888a95d70eb4591886b015a05a410e8231047a006c5758bc1825e299a224c6291ac105d6182844882d305a44358175164623d25b7c37f15b12d26322833e92e31154667417582ea0d4446149558a46097c4b848a781ee0cfe2998d9282d305d446181690226042c00d833f12d2171478d88a7124718945fa48a782ea230c0b481130216006c19f89690b8a3c6c45089550222222c5b780e91246188c2a88b71003231dc4f4895e867f2284453864f02ea230c5ec8169914e22840b489690c9e0cfa0b4c1751186248c0b4824306361b6436a82fd16de017c31285e90bce0a0c4ac8a170d4e1a1a564c627159128e60fb8ee293432684053433f82ea230c51c88a106b60cfc4454a398e262282516cead08091cce4d3873292df14d4149492382ea230c056892306ce222a491c8a112de1bb438788a1067f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28bc02e895c9333048c4a9895706b2228c69d864f145e1c34389895d0dd60e8c49f852d1491048e091899905f2255c4ae8bb91bd5266609183fb12ae183c2db83591146281c4f688f10be628bc4ad89991e9a3d2c6bc872315e927b64ab835913da228a503c95706b2228c03d88f113db28bc4a7412392ae23641ac88a3106e27b412881231a7527de11483e10bb9048e1fd860f0b6e193c2ec870d1b221af437886550246134a4f6cdeb12ad21ae051840910d62c4437f86fd11a1277e06f8af693af0eac2ba873a9393028c42249c79d22219a4d6c4e70b5126a617186b4934707ac0fe80a69333256c581895b199a01ec4cc89a186ba22fa4ccc837121222da4c8c667152525b65ac8b3f0766161c400494f86d2256a342c09b048601044f68ab117e9125e2508497052217344ad86290d6219cc1aa894f110e0b64342852d165a25a631486b092bf193c54e494f86aa221c1a888bf1b06219c1c789a088631274218494b8946006a2d3c4a30b4e2bb24a1c66b0cb62342133c62904cd24fe37085710e7524ee3718b9b0506017c032881113c60c144db472d8d721cb435949378aea1cd4496ca170d6d249632b866311a117462bc85d105e61b1c06a831084131154104467d8ffa19f248dc4610c5a12520dfc53d0a8606fa488c1f91381243e288857e8aab0bec6f040138aaa004a476c4f512d923761f488d58f96107a461c5e507ae13221c4cba1117d00b601683888ff300b43fc40d7805a035a447c02d111d222e016888a809b00b402647b9805a1ee2096c02d02590a36016828c917700b45bf48b7805a2daa011c02d0045220e0168ad090c700b45a1482f805a306a002c02d000920b60168f50904700b44d64565805a1592400c02d1ea5124e01684928fcb00b47b847df805a34223eec02d1c011f6e0168c748fb300b478b47a1805a246a3cfc02d1c211dfe0168998890f00b424342d5805a0b523bdc02d1e691de60168ce68ed700b46484767805a1e7a3b2c02d1ddd1d760168bb08eb300b46f44655805a35ea31ec02d1a1918760168d1e8c0300b467745fb805a34722a7c02d1a6d143e0168c8c8a1b00b460e44df805a272224ac02d0ca911fe01687da887f00b421f447d805a1d6223dc02d0ec911e601687dc88a300b43ef4439805a1daa21bc02d0efd10d6016877a813300b404c4423805a1de220fc02d0fb11046016876687db00b445b4385805a286a08ec02d02390d3624c85b2853324041328ad508090826132875c838736644438b2910a506fe5fe80170032003c0e1401f803e114209dc6c3064211d2056c49f0855025e34c8208812b1434287408d90aa001c44c406382220dc457c800710a9018612189f6805b0e1423d847d126e2004030802d0ae218f2016c02d124a04ec4768439011a025c21a8437012a24dc031841118f6184c05688bb08fe11ec68089d08277018c05688bb126e00b44928613009e2354030894b08f611e4003886309d22f3426e87cd0f42107c0df86bb00a6054c3b085ad02da065c441402d887210dc21a8097012a023409d802d18f504ee4118062805b04ec47688dd129e018c05688bb126e001c431806b053200b427388d500c2090c31389ed05060adc1348a5705fa171463b85e907da108c2a785a88277139c46a8061053a04ec4ed863c82772354273829d092a230c4a786e10e761cf41a686d309be04ec34580a6892b139c03581fb02d60f0c09a89a6869b0a6427388d51186253c39d86d30dfa1bfc26f861d028212540f5801a8533139c03180ad1176235449b82f90dd204f414c8863000e23b414e8a2b13f20984661429d893e07f400d429980c602b445d86e905f204dc6c78a230fc900b6273802d037f018c05688bb00c20a644a786e109b612e4518402d805a139c3e684dd00c602b445d88d502a6127400d402d89ce018c05688bb126e04f45e68863000e23b41b38b1f022e00ec016849d0855054e0a9831a80c7018c4a1893708f611e40df882f124906fe0df893700c2252c2fd849c837f01840df89250c7a2354030894b0c0220b450b86450d0e1bac38641bf80c606fa104c5750e79018e0318925041222ec04d88d50082090c5fa85e71186253c051861f145a2e1a031c413087210dc21a8097012a02341a6829d0982100c2eb825f070a139c461894f0c0a15c426d84b709720f4c031861c869b0d3449b4903848628d246ac38511a91f9608987e4870b01841c248d591861d244a748c380c20a62450c24316e1208e30785b70f411a0625189da8c7b0a644a743ef8b5a03242d44061921e23b431e83ef1882018434088dd129e1b5e37085711925018631e890f11da0fbc030857111ba253a030c63d18821b5c2d4849d124a018421c8437086a025c04a808d126e10446668c7a8daf243c476863d07de13a445046818c7a150c481463d80c202b445d863d06d223b231ec061015a22ec62781d906ea220a1f7c823126d099e24e86b8837f250c30a893708f611e40df406180c22494104835d117501860308267117501861f7840900c1148e2b88bcc87df243c47684f508aa253c46188d480c3018449b890f11da10e421b8435012e0254046800700f60d34431809b15ae1a2414e8239104229ba030c90f11da24dc003886300c213ac41141e18a46097c0f04061921e23b449b800710c6) (ReplayFast.packedGroup 6 0x5b424d80a68c4304c44ba860f0c1a01ac31082811b7a285c0858d7084c7098c529495989da13ac29289c68a630be41328de310790dc658d8373126a0dc4098897512ba248442785d90a62362a1b8c37112b2224a1b8c13112ea0dc4457864f06ea25ea4acc13112ea2574490884f12b2130c26484ab095a12fc07f89d314031dc445749d38ca219244e949598c8a257428a85330a4e25ec37d8c550e310dce4ae813112ea248442783dd0c2a25644bd86fb06e60dd445788930ed21914328864913da1454293874f0e311da630a83dd0bb238cc298c5df192e1b042dd802701e2130c3b4851f0a6211424f6c4c3099212ac25680ff097e274e110882292b32c6c4ae813112ea18541ee8359115e36bc3278d168aab11e452f413192ba25644bd86250aaa240c12189c30fea0bf42e2831b0bd22fd408883d7112614cc09889c795e6259a4e1c243001a017c5eb824904fe0b5c13449598c4a15544818ad312b209243fa49598486198456985ed12b21fd22aac2430082026c4818685138615545fa49c38136097c56487f49333042c0978b2092db08742244139825e04247968139014d04d60158029062d04c64ae84eb0c4601ac09885f90fea285c53d81350c8a05ac50a81e8826301ac275813112da2804465496d92ba2496490884f10d614943ea484190c63cec42047d59242213c3ea897b1e762a2c435853311261e9c3ba8862918f043c08487f490d73cec654870f16ca1c4c54086ef08be0c3c096888a8fab01d46668515166e35ba3e2c37b07611d1630d812f118d1cce50b86b4892f184c66c43678266058a091c1f3014d045609187450cc2256c49286450e66125c4ae836711b21b8c1d187130e760d6c08a856c8e8b048c3128123092e25743e2895b0f3a1ccc1b388d90dc62c44341824313861d144f18bdb11a11f16091835111e20d9c46c849712ba0be41ac870700ba270c4e34733892e257409186d10dfe24943998d0288cb179423286ae8e67189409145198a52146416a4573905a388a1b3c31d06ce048c2b988670e66256c33082430c4a2b4c51a85ed12b22042399c57310ce048c1218a350c4a125c4ae82fb1c260d6c408888714f61714322892504b62fd46ea856d14ba13b424e81e9003515ce1a888f1092e25741ac8d3b0e0e017224bc123092e0da44ad871b048618944e882e71b7e179c35882c31699125e24b81230ae6188c53d88f10e360d9c1ae895b048611bc5b888110f8a12741ad888708b228d4433457391e20d9c09184970e360d644518909048618942f68b710bce1f1436c846507ea234401d8e1309ee2a8443388d906fe0d741d9895b03a225b224bc73302450d9e091836710ce125c04d82431592188451a825f1021125e24b857312b91cce3228661152e256a24bc1230c3e13d40518497080a3ab4492445b8ada23b21b3c12304861a44492845b06b215cc4ae861f0146017475688f106ce10122b9c12308b6256c283c2431b7e1a4224bc0a30246026c020886b0dca1abc2328f6686cf048c04d85510496195c46886ff0d0e1f54399424b8146187c0208ca30dc9048e1ac88a31a761c1c1a888f101262574091805d10cd048e09189571a76092c1ac88a30126257432784770e1a2aec375821d172a1a1c1d28a17178a029a125c12306b2228c69d835111e2024c4ae80a309ea255c32787070c1a185402e892910ce21ac531824b06ce1c3437588ed0d0e15f21b3c81d0dbe11b4339424b80d6127427686b70866285c6db81131ae105c629e854311a1054e0f585730035048e0a988f10496048c494862912ae183c2db81710d721adc3228675153a17d410e89d282e3054c47881231252255c1ac88a3093a253c32783671baa221a0a9c17102a6219c1ac835d00b9092e0b8815310ce048c49483590592285c17388f100ba0ee40e281dd03a212742ba8d790b5d05c64ae895706b2228c5178d3a82a7048c49481710942054c17c85071d2225720a9c1231252054c4ab83590c5201ac283895d092e23c44cc82c9142e0b5c1258aff04fe221c13481111545266603586290892296c140821d04d22a743458dde892f141c4ae8123125201ac314817102a6255c1ac88a305ce211c4a78a5b0e0e09a434584968a0f051c5034171828e048c494817112ba01ec478862900d60b9c4238d6114b61adc7878a85153209a20b8c171014a048c49489570c1e16dc1ac862900d6141c125827f049a1f34134800d0bea17dc33a83f91b721aba3e6c2f91d75092e17388f1059201ac7878acf0495141e0358629014a112452d82811e1e09a417f812f148105c6091892912ae18a40358a170a9a0a0c053821d02e1054e0a38123125212740a988f100f6257428381e903f2029c2a6c629150d141e0918929093a13b44ab8359114616cc28a8795028e054c478807b12ba048c494849d09da006c2d9850512b6150c20088d082a7048c49484ed093a07ec2d9801b0a0a18a417385a28247048c1a888f08247255c1ac812310ce27b469d41238246254c0a3807b12ba1b844ab899911b2102c02783591146141c2a684e90ae20ca43e684dd0b5a3c3c0a9454d8c1e16dc41b890906ba256c327817f0df217641ed82d48a0f051c03d895d0a0e0d6c1ae854c8a0f1b8427485710652141c64987cd09ba3c3c468815308ce006a4f6c8a30e0e)) (q (ReplayFast.packedGroup 6 0x3a41078a5f043a09de2938312841f09dc5088a3f041e16944088305025e0b940848887071a0ce40c5826b14ee0f0c52f895d0ea23c522d2c277142228fc0c58971007a00e401a82e502ce04cc09b89a7014e01f4140890706662adc2d28a39930e13ba516c89f125e24d4239ca2f1591083e0c5820f14b6269c1cbc39715b909de314818b04de09dc4b88929145a11cc01c803505ca2a7c09b895d12a63d340fd8a5f02da27e41b9873e88e7062c137827712e220441098231046a2b0c451895712a62a7c4ae8f4d145e07ec52f875312b627e41b784a308e607da516c971060a04bc56a8a13067229dc4a98a3f12ba05ac7a682a293d32a7c3fa499997be16ca41fc0390fcd1e5e5098b1285cb284c51f8162854727e4172818b142628fc138816300721d4c1b9873f0546064c2394271831609b403289f90671062e138818b05ce2f8a239c089088711cc22147478c4a231224fc6bb0be90f063658ab4850f01ac276816a84e70dbc767427196ce20fa0c5c3010782062c1308a3f050e09c4139874b12cd0a1e09b8eb10b4d09ce13883c1031609840b380e904e60a1c49a874d0e8e24a45148932850f0f040c58261060228fc1388273050e04cc4d38448850f29dc516816a84e709c44b883c10316098451f824d0602102c3098a99008a046c53b816b174a019413989f9136e257470b816f12e909c64b883c1031609840b3824d050e09c408d813302aa269c141860d093e1aae1fd8c94893f0f040c5826102ce09c40aa8133134e0a0c3068a3f014e25c4143825d049a127c2248928893f04bc08d80e9028e3254548848315fa154c3a885150b56127c3f38aa3021e27a2138c2870782062c1308167147e09740b58ba500d6019413889f90d561f9c4cc8109117224a44408ef514bd1aae5628286877f01ac03285a712550a1e1e0818b04c2059c51f825d06020a1c0b580650b4e3b344448953194a1d444b242878782062c1308167147e09740978133026e05544d380a710120a0c01986ab120d059e51f8a3903ae059a0c5c30112e2051c1df827b158609e4035805f00ca3a444fc89b706721b2c0978133014e062c3cb8acd1012086c14388a5145e18944b04acd92e20c041df827b04f201ac02f80651d2227e44db86cb067204bc09980a7028e062c3cb8ac50fce086c143889f145e2792562cac512e11e5e12d87f483170eb40c58ac90ea21e5a564cac50ea224ca562cf4d0ea527a64f48f08956b3b1470b43c18782112418083bd099a0f042778a5e955320243f38f4d0fe92a96282857c9547046c3cb893315330fec23a86c109a504fe48087450412186c4288919080a0194162813e8ff317dc40e45d18e1e1854294870d0c8e1fe42e8861c952b07e40f480a6949318f4115822314912a4e292886a951313a449f83ef135d2a1e24f801a94e70b3416584109493292432a47b985de0c3c1158223136636440038ca91e761ee2536c75f0ec91ef62d785ad093a13ca3c0c49d0b65110e22184990b5e07042c045f985ce17e2395c4ed16a5095e24e86ae800317c412b800106fe1cac47d895b1dea0d54448472b80020dfc6cb8de711e20d5444345f18e5617c23bcc40d0b111cae395825700020dfc1a88d9711f51cae000837f0cfb0d4457045f184ae23246f388be89a314543228bc6899f0d5c42d448d848a2b221bbca6d0b190c7e29d858c84af095c000837f0ab62a4418f8b7706ba016212bc00106fe0d5c478405986ae22ca000cce10ab6132c3c08f1312fe29ac3958a89024a1af437a86f30cea0c94267824d05660fe42f88377091a18342c4867d0846026426887790eda1ebc22e842100b2000412b467d8ab629ac37a878109963c4c39586f312fe0494544832505661af426785f1091a1624126867507f20ddc306867d1a8a108422e87bc815f02ac057859094db02e42c4467d8ab629ac39586bd0de6133c1ff87d10cf9297e3a981fb0785295e1bf804c8ff335fc323830f1ab233a43fc49f18ea627c24b8c26512e1294e24c83f49463199442242ff85fe3992502c5c30c4a3d9a500c49d03e213b42d942db8e0e0b6c50088fc85b7213c6c088af146235fc10e822304560b6c32a860d0c2a183c49a84e11ac2239459288728cab1c3435f86bb0dde1bc418885d90e262814077845d0caa32e2518cd811242213c323864d14622484427863c940325ec490884f1b0222bc500863d149319343238a318a42356c4454a0192f6213c6bf82231462280449a4a318c2a1c3435f86bb0dde1bc418885d901de1952500c97b0522280445782df0c522484427806b0506294410e863d12e91ee61f687b8945b01ac49a4a2b8262232a50dc34912b9007e09888cb12420c7422a86e90c26259c1fd830f0d860bc418b84970bee0acc00f884c940f019441e4a0190e62566003895c8b4f1ba44fc8b8314550dce3a985a6826325740988873000e0d4447e418b987e25ea0b7c3fb0b6e0f747398b611bd617cc54781ab05662a541e6413186e624d4035816f07ae062c09886218c521274219413186e604c449a437196da04dc1b8418b86e624d427681318262062a1b8c49b138104c64ae835b1126149c09889750e26193c500416f86e624d44ae83710c4213b4275895912ce25ec254837502de130a310c06b0c1a04c44ba860f04c6188412f8c2d1ae2) (ReplayFast.packedGroup 6 0x34f213bc49b1cd607a46bb895c84e304dc374895d144604046bb87f5062213a417689111749084e449821312ce04dc3748a230fea231c764421391260c741fd81990426248407488c706220c5c10086c305e60894136c49708ea0856159884c8427213c138821504da017c3fa8213143218c4139c3a1014d09c618e81c514f207c41dc83b3055218c4166811b19ea1352136c21302c50856796821382362d844ae41998f4e224a0bcc15b060a04bc1098e91042a06640bc426b88ea37ac2df875682f30c140bc41999242213c0678198842b0c141098e91042a0c14109812f02f318c40bc80a701ce0e84366833c842704bc0ad806504262f04457849b02c60856074810919aa257444989751aee1f52109c065025e033c1488bc1109e248424d8163033303a4084895d112628f41888a8b1aca0bc43ab418b825e0c1437181990679056e04a818b02b6227a0ccc379154d05e60bc8631014d056e00488eb028e2f0449a807b0b9a27940ad8a5083170254182800911d6051c0c580651d2224d40cc88b9120601ea0ccc00911d602540c5812f02be066449789e502b5062e04a8305001223ac0af818b028e01ec49a8e91125224bc097804f033222e44d5810b02c62e640e281f9110213bc29387831aa5062e494800911d6240c45c812f060a2e8449a86e3067a26fc18880e902022e64440415d85a205720aac3031d21025600488eb028e0254312818b02aa1f9c109821186062e6c1748e9082ab062c00488eb02aa22e404a89e50c4a051c109805f0422227c16f827902be2c64495824d0b6e17d433a89290dc6299c08d83331522154c3a0873d0dd61bec3a48ca112650846371801d1056057c4ee82ed05e20bcc4df84cd067a1c04495811b0422089c688865119720632108c2271a22193c49980751522154c0bd418b82aa22e404a8625043a09bc108893503160bb41874211801223ac0a3807a83171b8c19d89bf061d05564c680950c4a055417c800911d6051c58f811300f61f9c098825d0dc6367a0aac2f9001223ac0a380650429025600488eb028e025445c82f902aa01940ad821482ab05543f3816782261eb20aac25d046609fa04ac00911d6057c0c5816701d205541088a170266025449a8a4105da0c42108c28314b620fa0aac15f001223ac0c5816700be056c0aa87e7125e09740cc889f05be08420c5c06505d20a0c52d8281043a1f9c1268245047a24bc44f85b7153a3604322893300ea1e6a0b3c00911d6051c0b3826b026607a40b1805f031509ae00488eb028e285c0538261050237440c5c15b04d5059e00488eb028e059c0c58a17014e09846e8826b8fce0c0c10ace91042701ec49a418b801223ac0af8167125e04cc0c58199113e083c3f3825d042308c413d420f80be2e8a0ccc82b044e33540c6830f153a04d417880d308be299c65c8ba11269062e16482df15fe227c4408d8106c624ca0b3c00911d600bc3f38bd70592285c16b8aff02662f3c440415f80121834309860f11d624bc017815b02be1f9c1228bd713860b241748a1705ae22e40998bcf1102059c567816282cf0f0401d8929012a17b46bb8935170e1a9c2b789e31b41057e309800911d602545e0893482b7019402f802f0fce0c14748893500120254475415984c2029a04acba1125100be12e87d7142e04cc1d08338801325c40c5800900d600bc11a8c5b12e200240358271023604dc0c5827502b201944fc83c3005e084c118823504da0e5c0538dd3012a08441638675043a056c1df8c0f12c1056e67283fb145902564a9895712ba11cc451402f831600241388137025e046c017806b12e220243f383fb16c22042004c18b12e2059c1cb8095001204dc3748ac315aa013c17287970672288c36d84e5007213a41cc844b0afd0256107818b012a1e5c08d812f02b606640af80391012120c4f4415f8332083c0ad80950f2e04bc0c5816d03de057c1218245104a202477a880482bf02540b681ef0332083c0ad8797025e046c0b38971031608744238a9f155209040af419982ce0e5c4d382810c52062c11a8971153e08cc107815b012a1e5c097811b043a06640b681ef02bf057c4608889020209da0afc2151e9a057a10ac483126906661198235043a03a45be8a2906de25cc607893282b702540ad818b03f605b43cb812f04660d545be415b831602540fd816d00721e5c097897102ce0e5c4d38281041e0874404815b0ffe303c139415b841e062c01c812f0236059c1cb89a7050225c43138aad0fcd02560b38095062604bc135409582b6059c1cb89a7031600341098231042a211c54f84ef14be0dcc151875313f20cd439f8443011206642d780950b010c4e0ad8167072e269c140818b0626109c4fc8a5f0c5213ba213c5a5084e13bc25143139012059c1cb89a70502083c4b8826b02362d841fd82738c521f9a135c38d0671059e135818b04c209cc4b8813700fa09740978a6f023609bc126842f02ce00e44048a990fcd09ae0c5826b04c209cc1998971026e01f409980a704ba04bc53783128b4b00d448343139472297a139c38d060229dc0c582e504c228fc13583190786083c139831314be232c6f38751119109ce2668261147e062c13583c304ba16941398751142109ce074827317263b32508cedf112516960c5826b14bd0c4e0c582e504d6))) (q (q (ReplayFast.packedGroup 6 0xfc00f80cb118a04cc097881709960cbc5388bbf012a0556308816e81cf00fc45f80cb0266039c05340cb826604bc08d801f0996055403586270e8a293c03e8825048a032c0ac827e82ab132c20288b9155a240209bc8bf0dc6120c46540e7828e01ec46586e31bf500fe53382c6803f00fc09b86e9037213ac00f804f04ca288c56a83d108ee206200fc03f0372007c0ae830515aa039c08580e904ca04dc374821309ca154c275837902aa0adc1638f4102f10b1e45f8ba111950ade58c803e803f057401f81370dd2084c27281c102c2288c00f844b14ce15fa00fc03f026e05840aa801f179e0adc0ec88871742299c449401f807e04dc374805f037213ac0ae8155028e09841d482b9058a2b0c563828104f21b64306824507ca01ec0ad801f11950ade0aa8ea902b9084e01f81b90db612e4374813714461b4c5078e13158609845e7826509d605840ae837902aa056c0af83b303b2221c43b8ba114ce007a0dcc15d0372071475481548373057401f813702d62e940358065066e2b0c13082650372029a0b0c15d007e1ba409b84e902c20cdc561826104ca06cc4e080a7050e06e60e0804f179906ce03281f902d5058601f84e902ba1ba409b8ba51d0607e419689c082bb22f401f4155807e1ba409b8a2300120554459815d042620e4087887b11e20adc47581b309d206e40b088bc837300240dc416186f2002401f815d0dd204dc51182131072043c43d88f1036613a42938161056e00cc02f80e9009e0b1c2728553161a1ca42c488fd0912278c17480cc858f0024274815d01d20b4443d41b3801200fc37481371446084c41c82b702ba23c4087887b00be03a40b582c71d0606cc1308265014e013c0fc8aef05a3149c71f42c7826e133441986db009e2bba15bc15d007600e402f800909d60adc47b8dc70c4e11bc3548432856f017c5b6815d007620742758039026e16dc15b84cd06721b6c1268aef07f23d8215bc05f1d0627cc0d9824d04c20a0c053860d019210ac1fc85f6842700fc00486e9026e0c1456a84b913ce0934132821300d62db42758371138227cc194872f01920fe477d8627050617842194213801200fc0ae88f1021221ec56a8265049a1ba425c830501d204dc475804f15de139427485530a4e057c51488fb0df61b742da85f70ef227ea0aec6e9026e288c004815d10720c1456a89e71b1e0994275804f01cd06e630d8ae711ed0576180813700be058c37489c114ce126a0aac6e9026e288c00482f9124e29f477c8d8f09d6013c0738e131071039e6c784e9026e12e40738d530372299c487410790ee3bac796403f858e00fc181825d106900fe01f82c70dc6041c0ba815514de09fc13c86e305d2367c34f86ad13c61b5439c410782ba0b444b08313007e084c1e7801d04ca057415b81071c262302083c2d1020e258216ec4a301990ade1638e91013a00fc1098a6f02e5084e5e082c682bb0b1c5e0803f14de0f3c45282c702aa00fc01d82c7001223cc16f804b08920d7c4448213163e230201fc2c70dc60adc23b862905ca2294198803f04de08f40ba8808807f0b1c198803f11820be474883bf02260b7201fc2c70e360024479817904260554404888902ba3b3403f803f155d0cc6118821085cb0adc314892b08ee0b444b0833106e6254c607821d05c90dce1638335860620d2083c227020d0cc6495825d04de254c172c2c7063a2bc4607864f044e259446086f7146a2c7c1b9887e85bb01e401f42b7858e1c6c15b83311d2202740328335072e28cc16e8dcf0506202411d82e4872f0cd41638e91114a0e841e0800b072d0f0616383bf978220221d0c2c71d2201941748a5a872f019404e801d142e0a0c10e8e811182041e168896112560b1c00488f3121a20ec0a3821319aa0c3c607810686e703a40898cd511810cd61638e91013a2efa198c3050606202419888a505be083a198c2d112c20c4e17c88c105da277215bc2c7056e3a44538898700fa099215bc06b058e1b6417682f9060a0c0c4bb88c1101201f4217898712a613b41878d77043a2224141827f056e2aba168c2c705a201ac3138745149e01f418989871d221b64182848d10110c4e16386e300d61d1403e8a4d0c4e293c1f88a1d084a20247488dd3025e0274174833d14ba178c39642d1858e1b8c16880150606097411a81551b3d0b462028901058e1c6c168880912060b960bc88c085a30b441638e9102ce23042028901001223cc10988890c4a1b645eb8ab1056e0cc45e742d1848a017c17485848197371c0658dcc858f0024479827112cd0a8e3128bd684ef019405342719742254a109cb19042509b6274852284271c6c0bc815f04260c4408089528427055437182ed0d7e1b0c74883a3106a2b2c12688090bea1c041d186e30cea1d0457d821303b21d22109c3b90592084c0fc859b0b3a05b4019890684272ccc03a896482ab017c03281551011007e18e8921042609c44b383fb1ab609b43fa801f0236134c15186c501fa0c4200fc25d0402356c1fd8921109e051c18e8a1914460de400f83b3076208740e482c904f2014c20e81351c9a0a8a136cd5b07f6248418e801d00be09dc151811b02c603a418886c305e209b2151cc9519ca134c15982a284ef356c1fd8921063a07141dc83b306f20ab413b811b192a134c151c84d0d8a) (ReplayFast.packedGroup 6 0x1ea17acadf0e16193422840618b9a0bec030831a85a301d4666426b81461d020fac749014611dc39e86e70ae21012079c4bd0d8d023646a83ea8043023444a889b102621ac010808d112a040443a80fb10aa03cc0818063112e0bbc18785250a2a226c409835511320b443dc8a5714021d5c457889f04061c044748379127e2e5413588a4831f1bbc378841e82d30bdc6d3408d80c6225c44d881306a222640468f2b0a661d84290871316ca1bbc22f83d7092a17340c7806b02d213b4310416988f61fcc5d089c513062bfc66481d906f61e4c2b440218042018c44b8d930a6626cc7b1402182d2191c454802110aa1914031889703ea0cc43128a7b1386240c3f641f582d2191c19741a5893a13b400d4169834a008403188971e9e226c19184950b9a01ec44c8813083e05a43c788550c8a27fc0fa8313108e0004587824d095a04a20fac1a500423d3c44d8323092a173403d88991026227c0c78615162a280c26484ad0a66222c64441a5834a1494457802110aa226c4098f4f064638c45878afd083e12541eb83dd07ce174c2e784ad114a1f4444f875f07fa1fe40318897049a09440518608834b06943848b0c834b204c44d8063112e22bc7a78323083e12540b4847b0fe61d2401088550e020ccc44a835111321d8443a81a5023607d44d781111e5907d63a4893f172a22942db8b3a834b22bc0318897064e0de41be893f0ace2a4445241698d8a0bd417b8bcb098d00860b48f4f004105a631586ef0c5a0cb41eb81a5115e38c40a3808d0e96282426488a50a2a05a20d2c147011a1c9426384c91c62154c25385150a661d4c43a81f502ee16bc24c8bf880430c8c0a3808d000e191444d849513fe17340108313034900866f38021115d0cce0318b2a865f018c44b88a90c8a0cbc198c9b311290cbe030869080430c8c44d841f028e023432282e7092a008423b860a8043051c04682e7160e17343a580210c52069644f818f14c213242998c88804316dc0318897028e023417387a50fa21ac435c8675091217d42f98251034a0f745308c0f0842008411641a580c6225c44f83fd093a069457e432d8c8e22a4322832d112a01845c541698dc215c416e85b1094612640b48bf8865b191c454864500c6225c5c689b0864714bc62640958df62e02033c4a909da027c0338095139e05b2031c323112a018c451835706aa22b45e9887486470d4403143138ea6099a172c45504ca214419d42dd8e9616c44d185ae85a3228c44c8075115a14945d08749115d09fe380827e84e717cc2fb82b304a9018e031808d1145018e1808063115209cc12e82d105ba22bc5e08e910fda0ba45eb42dd91322e8445142d180c61894454427380c622a4312806311520b443658ab1139a09cc099812f014e1fb411a825a84e718c4139833885a305d419180651b36293c12287ec83c31154020826502ea0c8c4018d9a80c7078444f8063056f11541328409042b273419140638b9a051c44c806300f622ba09ac30f1ab2344417882f3026a2a0a031c01f099601f40f0889f00d61734180806306163a446e9809d01cd0786031801f0c2a0c0418e889b03c21b0c17882f31c12085422a82650646378c50342159bd6085424b41e180c6007c18e889b06220c3c013821d044607842db8deb07f6125c3aa821483c30c0444c845504ca2464191837900ca269413c406380c6228a0b3c40903c102b63a4893e80c7225444c808d00c62e8445787cd056e0ea44f18e8d05a20ccc12e81670fda042c51a89ab1542058c10e84eb11520324132826f00fa02b421642d191322e8445786e3011a05d43e68c5f02e50ade44c8ba1115e1b8c04682f9067a04bc709894c80c7018c44a427f8e922e52031c89f11322e8403181558e0e3862031c08d115e1f34456801f1026018c0aa801f09962efa031c061163e018c0748bb710e9096605087028427070455241d78e2e138c1a386068373189c14141b38ea6268c1e14195894209620bcc6470c9a222a0aec6b70d7218ec2f7415794e21012073c629142e297405380e7141904de314813681cf12845c840cd8ada14f42d740ad87ae287a04ac0a71d1a07e4056816b07f233f203cc26508aa007c2658e9113c61b6419c868f03ad00fe01f80e7019a025403c81b2812b039c066803f03f2019404a801f117e12a446284ed117201e40b180e9162901e6032809d14660b8c0fc812f104a01e416e40cd807e039c0fc8065013a057404a814700f6232c371801f117e12a446284cb177e285c251807d019a0fdc4c388b907f605e40ab8b3102c5055e00f8157006637ac5118825049a05d20bcc1f900ca03340b68999032a16ca0aec095028e01ec465803f0e91056651788c8820f1b6c36689b68197312c61c809788f234b204ac107048a017c00585cd007e1d1c04a80cb026607a40b1803b058e17b43a483ab012d041e1c48106826f01ac2768430820f00fc46586e3026e09744128305025e2904748833d00ca07e408381810946285c5288159011203320acc5cd0e8e285c331872c826f232c3718175066a2092065ca17012b00bc5eb8824807f22fc01f8147019601ec09b8333012904de01f801f023604dc0978acb104a039c04f8147007e22fc00f80cb00f6232c4628133102e132c5df807d0c1e05bc45c803d930e00f452e40959196)) (q (ReplayFast.packedGroup 6 0x232c4598817116a0c7c149849d0e9216cc2a6812286c332a445f43338a2a22cc0bf8d39102e22d40fa831f08f211ec3f582970fba215c1b084df0f3e07544cb88770666232a1b0c1a3033e07245488536852f0ecc1dc837d0f3d0a4e276829683eb22cc45a8817118205fc0fa82930a320a4c28a836086db15c416ac49d05a90d86273849d058e15c416ac7490b510a4e0bf8707116a205c5ac8713057a232c322864f0ca61bac37886e113de0b543a4849d09ce15c439d801b13e61ae20fac8b302fe22d440b81f51a460a4a0fac817116622d40fa832b11961c0446086e1009e15c445f800710ae13a43a484dd0e762a2408d83790a2a3daa195c37f0dda2a5c59f899716b20ecc619865309f21e7a0fac8b90656231445982910e0e22d45b788cb03ea017442b432b8c9e185438686bb0bb20bde1ee88be83eb051c45a88b316de232c17b8379116622d440b81f5067222fa17bc09b0b9a205c1d883b30e8e25ac126832b064a067c17b8bfb14e50d4e54a801a86732854329864b1a46121a18fcd2302fe0a4e16a852905250b8628a8d0e857b1c3c46442b98e0226bc3a042b59c5e0ddc21a42a18df623e214cc29904ca205214dc3fb195a39ca076c0ed0a5e1daa14bc8bf052b001c42b427385c20082138c6591df909561a98020841714b466d420786c20082102c2b90e71069e0d38ba1067209c20d3c9c712b906161b6802081bb03d466a405980b22322016c5b7005a16dc30a85dd07f618545478deb07f618542db85f30566088401283fb0b6e18546ae85f30bb2106c47786510a1e0fac24940d58b6e35745d0816e81a7036445840bd89d21b842b884db0da602b204cc6490ca211e2016c61513ed009601289c5040e0b2c01281d90c2a0a5c1f083db078e16dc0168099057a33240d681a70b22103460485f3017a2a7432484790ff62ed205ec221052a095442681850f52034c06a832f08f100b630a85b701b602f401640998b6e18546ae8297078e0f8410382cb059a10443d58435004a0764105820508721fdc1ed84df0c922a74110829504aa1d7c04c837f0ad2164420685f3065e035406e8184841716dc30a8d5d040e0b3416584390fee00940ec8297181237ac2fa840d04e616443918568840f2bfc01240d9807e215a016c40d0be5009630a8025059616dc15a4025852e0f6c1ee83c70b6e18546ae80250be617d4206802d0f5202bc2c980db01b214ec3f5847b0c922a741108255015e0ee466482cd086903663278abb05aa088412a402d8c2a0a5c2db80250be610342fa802d07c20f6c1ee83c71aba036415087af0f561ec410586c7040e1d6c179829b08a2036c0e681df0821036e06d85928417082c25a847901aa335414d42a18c2a16dc6ae8297078e0f741ed802d004a17cc20680d90bea0f8410286c7041611e432485d5053734e421240d98f0e036423c86ef0de614ec2c98589039a1d9c5c7420b89fe13ec2c44205840e32d412a40d98a0213f42c440258c2a0a5c1e383db01b20f841ee85b71aba009421e8273039a077c05783cd0c021ecc2ab86f50e520ebc1028227084908162db82a10536082c10286c7181213ec3bc4273852e0ecc05ec615063e10f42db8d5d070e1eac05e83cd0e461c7c1bf858d0b2213ec20686c71812081c13940bd8c2a16dc2ac80bd0b1a164427e84fb081a1b1c1038c08870f1ff4286867e863f37bc24780db89f2164205ec1ad06fa16442068272815f07340ef8434804b185414b83c707b603641ee85b71aba0c7c32486150b6e357414b83c707ba0f6c06c831f0c6e19dc01683e1153a088405787770f0e14ec6f78025017a07341c3858c817b37bc6ae83c70eb619dc21c84110fee1eac2b4858d0b120ebc2068273196a3c4406d832e815f35743d487ef076a15a421a80af059a077c2478d4501790ed60e68cc904e610342c88387835a0eca18fc47908f60ed43fd87eb059a19fc29d838709bd036614885cd0c9e28bc37c87d30aa900b614b83db078e16dc30a8d5d07f637ac2f98b410566036432782d5153a00b411087ab04e5036630a8deb0b6e0fec2f982b316820a5c1f083db07ba0f1c6ae80d9059a02641018a9d0c9211ec2288d190fd61d9c18f409987f617cc1598b411aba02644c08487086a1d6c65a84b1065d02661fd85f305663574139884d0f5e12c404c83eb89a606ac35240d98c2a37ac2db83fb0be60acc5a0829707c20f6c1ee83c71aba0ed43248637153a0a7c11083eb109a12c419780d909a50fae4c083b903be18021dac47908f611443fd87eb0ece19fc29d83b51bde1f7a14bc5b70c2a35742ee85d9044e08a411082970c9e192432883eb07ee07641fe84790eb612cc212851709851096443895b06ea22fa1fec1df039a357421a82b587620ad45a843f78b6e18542ec85dd052e0ee2158c2b104a90fae32786150b6e0f1c48e85dd044e0d7445a43e58ca2192430a83dd190627b21e0c6e30dc2236a1dfc4f501462c421d0c4ab0a3e130a1cbc8830e1a1dd435f8225061d048e0f281228713127452943738f1a04a21b8c9530673000446c4337916217c446041bb8a2206ec2be433593fe25a2199c74914010cc605d882e80c71d2436b402180c60084456432f8c6a18ca196c37d064d018e03188971e7a0bbc45189bb1e3d008601088a2837301ac0dc4323800e) (q (ReplayFast.packedGroup 6 0x1c42984e901a2137408d8f2b0e1a32a40398d390d7e1bac19340d18aa615c46588892811b074443d8061000e214c2748ba10e26224c28a836c80c321f440780f300c221ac43b406181e6074443d800710a602345f680e900c2223472e852911010236079864f0ca6192c446830b03a221ec003885310fa1c3c5b286bf0dd61bc40c78bed011a0f7c3c480e90816041406780d1064e21e41248239163d0c9e0e8887b1742224c003887d101e0ce40bf83270e92124c1bc893f129103ce0e8887b0c8a001c429887d101e03cc327888d108221dc4818625138629ec40240f381e621e4292851503a221ec1808ba111260e8c003885314ce133408d888915222d84784855309da0b52079c7090a3a14bc40780f31e5621da079ca8b05de3cec4d9838501e505263a98148847308e4402448f875a19f21c6c06b0bf107460e8835110ed07461ab889110fa203c4208357091e22420aec15d03a225ec09888cb1a6625720aec15d12b223f20aec1d112f604c4465815d12ea126c0e283ad0ea60e3447284e1081612744ae83490b5e111c64f44e1926a39e412a438d85ce1d4c24d81c517c505764ae800711fa1d4c2c2849b038a0e3449a8c9f093a188c2d7855317d22394173815d09c10e3600388fd028e102c09888cb01f626cc1c688e48b0b256447e8a2b03a225ec1d68a1a83a3126c1b1889303a20d5c47e449b8b0a28aa1cbc3971a721dd424d861c8b0b25742c2800711fa03ec303458592ba001c47e82e701f61612305c49913391826489834e871b0e34036c2e70c4a01b40d94585862e08740a880530b09181e4ba8cd504a918060758b69065917fe1778992865b1d64712818e824b049419643618ece0d8207cc0f910e10bce43080071251092e1258280807b02742298987007a36da0aec15d078502de111822b0b6e183c6ae82f312161d6c3dd87fd0f5217fc1d883b31ad202dc6aa45ff976a0ac615885f4879b00641e645f1807633c22f1c66d0a8628da2f0c53d17f9177625680f10989175646688d9000e2162148c29112ad0f3600b800f13150dde2db829a85230ddc47b4021879a0082107c20f0041039e14880e68ba7290c01045cf946200822d8c9a9004116964a180208b3b2724010405d852201722cdc5ff00411626406802085a70b4c0104583909200822c0c845004115fe1488a628ae728cc01045598cbe00822aac9d5004115364fa80208a6f160c01044178522105a294c7710041148e3c580208a33247c010451797ca008210bc291042d144653480208a1f0a445a542e385c60082280ca51004113fe522802089fb27f4010408985220222145c28b004113c6148867280ff01fc010428985120082147c291051d0a9e15380208107020c01044cf8ce2008225ec65b004112d63358020896719a401044b18cde0082152c2a5004108f611e8020846308c40104247848e008216fc2df004108ee11d802086d70dac010435f86be0082257ce8d085912ae37088f4894b0e8c48c44a187da195224dc6530eea063a064c0c911ae177224ac6d91261124e3ec81ad012d123e4378020890b0be46e9435986b20082241c1ad09e105ae00f88cc81bf05ac06f816c86cb0d94010447f893a188c35c447b869221ec50088ea88cb14f42b682d48857045445f442788721f8a1dfc18910b5075e03188730312133a031c74f10161c6c37b81d70856150c21388670cb2018c55583bf10d212742cb886119261b2c7b3861302de21b2215c47b0cce1964752856d08fe1d3c2d480cd0dee23b4637886d03ae119442c86e308561cec43089e30756139c060807d085a36dc5c8817288ff199c32c8ea50ada1bdc3a786970e6e1b8c23f447b8e9e28da0ebc74f03ae11ec32c8a3688f7075c23d86e30f9211fe232885888f71d3c37b81d708f61cdc3498a3688f71d3c0eb856d1d4a199c51b447389321cca0ebc74f0c1a219c213806310d218a4430871b1016075c0b7862510d91196330886d0cd200846c48d508897090c75344438c1e00941138134887b10cc273807c884f14f4213442b87461b8c21586130b6e0c046ed867518cd10c61fd83b6885f198c232442b8dc601ba213c5431d4910963a4857111d9106e204871c83bf14a41d883b903be161c3ef862d1bb910661c086ed111e22ec3b383b887031bb46e4838115b1103617484a30d650ff63a78c6e87ef13e423f43eb8cca0082046cca90e1e1c4c5b28bed0dde117c014808c86a712741a940d9917e001c06c43cd8c4a34c21dac4f517550ebe29f81f4829312740a44237846e00821c3c019001e005c1e84377800e21b21b0cd3911761bc42b985fa866721a40038952847f08fc01042bd8d6e38ec062c4a51282027c062824b94b609a20fac1f50a8610620facc730a8e0d020d1c55d1e4502c61488707116a205c45981f5063e05fc05883b3033e02e402e8b471195067e0d1819f12fd02e61d882cd1a721dec21c8521105a121422840b1902e22d445981f5063e092c45c8d3902fe0de41bf837d11961c043a48b950c260fec149870f0e1a12bc32984df052e02e4058429387f61aec35e8ba908e9092e4598d39102e22d40fa831f09961c1c0bf829316b21c4c15e88cb0c8a193c32986f1118a11e414b87490fba092c42b807d026d0a4e4598817116a0c7c28a8361066614bc29a88771002) (ReplayFast.packedGroup 6 0x6d416e82d511e613b419941b5893a1d3c37b84ab0aea15b472d8667036a1ad427689a706970ccc47943458ada15d43a786f709560d1472d866708e50d1632c831f8f9219643a785750b2e1cca151c74f0dee12ac476873707820a8c2a3806106ba2e5c46042a38dee31bc43287c883df14f42a18e5a836b1d3c33385430d6a0d3458e82050369066e405885d108221c20bbc0fb110a0c420b6c8b311ce207c42088f0806b0c24183803510220d7c17d8309060e00d441287c7078a0bb40968363113900d61b18034810322cc72888fa80ef06041d7403586be00d417d82ed06aa239c40f88b311f604b4478403582da1b543678147054600d403d8080806b0a8c01a853f0a8a01dc007408182620d143a4873a80ef09145b940358db605b40f7810f0db2051c0bb819b010200d401b800f00ee195c2f540778db605dc0cd8081001e01dc367807b02621a0c15c42a386c60eb40b6835f05f60c0436a86cf01620a8c09883450e761d0434d869505da1b6464089dd061e08742f3895712e6245442042a39742256c41b8909083105b60f7810f06120c0402f814582da058c26b814483370d2c0cd41f18db217941f98f6683df0d7c1b181f103de0c0415183e911ee237c4218915063e25ca1f4c30105f602c411383e9136a238a1f4c30105f6360405842a383c6285c15143e591b2256c1efc83712120c7a1b6c4cf11a102c645880b111910dae2908d390c9e1e5449e870d0a6a08a435d88dd0bb10ab6156837d077214844b7879e8683075426f43278fbe194c54b431587ca1da216dc0e902222bf42938060855b05fc1d98af5039202e2154c45b026109b6136813104220aa2042c4eb00d618a436f84c10806021459c882885531734191826e8537193c113831485330024471426f945e23ea136c10119a909260f8806084730dac0304199846a2892098c13103310576275808589820212098c13111960d8c030815d172e25720aec13111962484427815d047225ec549895c847325740ae8131119608be6bb821082c3240420284cb003e0a620aec15d11ca058411781990262232c1b182d100c214545bc895c845f25d411782070331019e276806b1ae6019a117c1311196335409888cb03322574080821186c601820aec15d10e5066609888cb12f608444ba82db1b020662108c97b12ba04c449288ca83a31b8473f41a38c522b6a0c5c0eb0f6e0e5a094c45d07d223743e587e91a7214ea093c7db148d041637086dc81e72a5c3768727167e13e448d40d18eba0674208408d8dee0232045c3eb0d2101860308886810b102403581671042282a030c08b1122018443e880f08ee074443d808510ee2e84549884111261d2416f80d101461adc25189ae810b074443d806108ee022c4488085112613d407987490e0223b43438b950a72128c49b40f383a221ec003885301162244030887d101e03cc43c833906b103ce23b8265139a01e2068c74901462e54271873d0dfe0d042ba84b5093216c2045c061011621e4068808b10f20c040308ba1094a224a068c97110f5022e030835d10ee0bbc045888d061e087463186908117022c1ae88770df601842e68d890646224c046c07509662b02045c35710f5018606881d110f60184448808b011a332443e880f06f60d7443b8f3b136a1e8410340d183a221ec0458061112221f4407804d01a102360308891011a03461ae887681930b7c133408d81160bbc046888d13ba01841038890811b074443d806111222e8444987430df631bc0308891011626d410e853d16e607d2045c1d110f62e84449808b10ee0234030889110f2074443d800710a60be437d8e13090a3a4454a8065170a21fc1198210811b21e40e8887b000e214c045887705f22e8444986e300c2224400f815509963a4403e8065011a08741218233111a392c30785b7004a042c09781751102058c13780c8811b074443d800710a621e4045887705f22e8444980611122384c37d8a35042221fa045c1d110f62e8444988790dc6018444886fb000e214c43e880f1e762a2c068801f01e61d8c3ad8791011a022c054812713c6292a079c06b04020bc4188830f01d2087410f82230316223440284b108dd02360e8887b000e214c43c880f1e760234068801f099601f4254806b0f1a03cc0e281cd015e049c1548a910b0e2c2c57980e907ae058c0998987014d03ce40783b907660ab40d1843481a30184448807510f2074443d800710a6007c4408613011a074443d8ba1112621e4371806111221bec003887d101e12a478486a505362d842ae86c30b7e2a6c18840cb8dc6275a046c1d110f62e8443c800710a6007c265807d026e0232033c067014d02360e8887b000e214c43c801f0952018444888930e861b8c37d887d101e2204784815f0d4a0a6c5b081ab0b7e16f454d80ca80c3074443d800710a601845d08a151126023443c83010dc637ec00f8e91152a034404e8066811b02340e8887b00c21c3435f830f101e21f44208f3b0e2614bc0c785790f4a0c44081822f04061e3c50a800710a604a426580f2811b02340308a14811b074443d800710a6023444480f380fa04dc068c1d110f62e84030887d11023c247398b610e261c3465481ab0a5e1bbc04b408d90ee074443d800710a6023402780d110f209b45d0889281a3074443d8061009e))))) (q (q (q (ReplayFast.packedGroup 6 0xc041bc83830efe008405489b6820f0b2409386ed0e1a1c3c230864512120e0441b864b059a007c3128bbb0fae2f5c59f872510220de41938675025e1484691840d0c62018408381388307049c376870d0e1e11844848381106e0ec41dc8383030622fc1ac835b0c96077c0304183824e0ec41c183b90dda1c34387846112120e040c488370306192c0ee81df8a420d020eec1270dda1c340c481830c960ec41bc83b90e1e1184484883703ba077c69184fb003e078445e86a500fa04dc49441df8dda1c3c0ef880083bb161c1fb4183834e049c1d883b90dda1c3c48483810e1a0c742e688370a42060c3b2891b0d860bc43d582b103c1069e1af8060824f256c02a895b06c60184093807b034e2bfa093c061121220dc45b8126834f0b244ad86fb0e3624241d68127040e0154330862500ea0d8c05982d10d721ac40c4851508ce152c227850b03ba08d4122850f12260d3c2f788ab0d12078404283d7034d077637d8ccb16ae1b644be85ef069d049e4d0895a81d70d6445f40b78e9204c2021c007121202dc0ee80430c0102de0a383cb016e03ac18840b7816e0c5c075c0f50642018205bc6bf0e1a2a041788d911b0203ac115830d18422da41f684f9016e04c41c08b3f024e143205bc6bf0e1a19141778d911b021c6c3a480b70b390c866c0835e85bb15c409842d98daa2c5a10bcbbd042e245a16ac42709210a8e4fc83bb09461ae213ac4e70ad6006a138c9650002238a136c54100c101de03b8060840b015449941f591a60bb42d341ef81f223ea0dfc56b135906be07b80f5117d05c645b806081bf36644d9405580aa04c41ab874f02e233343308547037e01840d781ef058e18940568b730cba11fc10e823504ea113416b8e4703ae13b454a80de83df1d3c666854700c214544788b37116506be0b8874f06ae01540988ccd0efa06fa0bdc22913a505c602a813106ae1d3c0638171064637b402a826d040d05c64788115117e20dc484807b116e0842066ca9509d228ea063c8f70646255a060cd8912ad02b632c84451409018e2dc86490bb50156151805500c619142598369015a15b46018271018e3632056c0ad00aa1d3c16e86810181031e33386f71806185430783b51bfd02b638b806380aa0a8c37b870706d2018c24c84a30f92276c28a853d03ea05c40568bff16f207ba031c05500c607ec151874f019a031c2a1836917fe00240088c15030a362474e40c78e9e0154063806305ba15d44d380a70d6a1cd455b406380aa1d3c03181af018e268c10282dd02f615d44d38312840b018c0d7874f00aa031c4d180cd06d21bdc151854302e22ffc00882e704ce2b0474e8dff181e06d61138254835f1bdc02a82a30e9e1264251849d13b61a3405687c90b2e14f40f78bf11bfe2b9460a417b85ba16cc2b884f2818f0b645ea405582f601542a187c880ab05ec3e4817b15d20a8c0d7805517fa0f3400b8019001e0f3c1e880c70aea165c3a786f702f606d41028f471bfe23442b88e5b0952154c35242058d16081435a41b5818e165c0bd85750e9e1cc439940c7854606bc37b8bfd0e9e23b40da82d50dc61b8460a81ef018e0d146ff40c791a21c1c0fa8b9717fe055400c800f002e0f5422080c685ab06d437b874f11da0a8c0d7817b11a2003c00c801707a20f541e783d317fa0f3402a873709b61a2c0f78353152a37fc00d861306ee1a742f28e9c836b05ec3e441af82f614f43e4417b80aa0a8c3a7866702f60d1c5fe856d035d05ee0da82d50966199c322805505460c84113834d02f6006400780171bfe2bc4408417b8dee1d3c2b6842b000e2bc40bd81d6869b0a8c23283458032003c00b83cd07a204da190c1b50c8a2a7416ac6670cc20154151874f1d3a15b429e81af8b520fbc0d741b58cce0a8c37b874f11da15b400c800f002e0f541e8897880ab0a8c37b874f00aa15c42b6859518de06d433384b318da006400780171cb60f341ea83d109da37fc4c880c712f106d602a85950f9101563a780550946167c0d7c9af0181031e16a8e9c81831cf434b8a3680ab0a8c37b874f00aa02b439d873d0cf21b3437186750d1606d406080a7018e168454a81af163a144c1e640c78dee1d3c47682a30e0e16bc066854303ea07bc4688c15079a13b45cb817b17fe125c22085b71d39030637b8055015a1d3c39d873d036a1b8c1518707018216bc06685470a8607d400788d1182a0f345cb82e90e7e2ffc044815481831bdc02a874f0e761cf434586e311da168406380c1146e1a4c12541b58d1619d436686f70e9e23b403e82a3068a0d1c47b88f30b5e2c7451b85b70c1e2ff432286930c7206bc24b80a711d6030473740558e9e0a8c4d7809f069a0d1c2d781c503f2048c478806100c61bdc3a788ed068a23dc30785b711ce02a41bc80f7074617540a58151024206d4479867509ce17d4475832100aa1f921a6c9af0e9e0a8c383834d000e075c0fc85af019a150c0fa83a3182a2e5c1ae8bfe869b26bc151874f069a07e40b885ae869b0a8c37b874f022a22fc0b883a318de23641488d89040d0d1e29e854317f90d1615186f70e9e0ff42f185e085471bdc3a786830cb20a8c39b873d0d960d1c321431f85e623aa16ac3dd00590a8e32c8683063d06d63a786f7095606d44958345054506d624e8401093a1d3c37b84ab03de) (ReplayFast.packedGroup 6 0x1c3c6918a1516ca1afc3778bed078e117c1d983b108f207343c6802119fe00ac024880b19022d8400f402b800e2a4c0694021957e0c9415580ae801b003401580210616010c4ad835b00c2116443386250271010e0108115012600c63a18130804300841af802106c600c446c895b07be0032010c8371212010c006803111b222fc03082ef00562bfc4e28cc9136626d4164837b038603bc07e821d009a0084309877f12520fac29b80a900d6021c27e805d880e0a9a026c1b714e5008601888d9001a22fc03089b5136603f407789c515fe20dc4848043012604c4380802b0b9a1d5c2df82510bea19d40688379001a076401888d90056024c0988909106e14b42a78713017619142c7802117c100c6180800d012604c401882c905d23a4469a8866806301340158625012604c4006803100f2219c045895b00ba02ca045c6630e862d6c3ce40798c4a2f040178bd710210136049813107460c0438086e3001a00ac22785c30cae1a0c3218bc915660a2c3a1805d10ce26dc45e809d0af900c60158625012604c400688d100621d0c4ad8079009a0174433802f17ae05f202ec09300ba04c2041c8671b0622fa03cc359047e0d7c45f893b00c2360c433404d8126085c098403180561894049813107461c04371800d15f61cec0e88bdb0d16154c0dd879d122e256c018805d051e00bc43340318aaa0d7c244820b00c10036015809302621c0400688d90dc60e8c31287491792032c39d8a170ada182c468400d808600ac0498131063a013411f86250e920fac16f853701920b4c30583f5001a00c4134827c809b01544ad8079121220dc4d989b5009a022c1568027043e0dec041408b812604c402a883700f2010c484874900ba219c38089b3136a0134013821f06f21e1449f895300fa1d5409b8de4810703bc5364079812604c43a4842a80df0d6c0304043805601bc20980430136024c09884f500f20fac045808d0dca08dc25d8a6e80f3024c098802b00de026c2a8804309ea01e446884bb013612344aa881080f3024c098802b00f2209c041408d811a091c11b88110ab218642c188d0811b104c30b854d06d9020e037802b013612342098093026213d42e0894710220824301805d07ca219c54a84ed00d60c2412c80e501c2059203cc02b00de104c021809b012604c427a84030c0a12340b3881108d20c2436e406f812604c4015804300de187c212840480df00ac020809b012604c44848837173e148c4bb824d11b201bc166807912b60174433854f11d204e203cc743054101be484883715fe01841b1895b02fe0d841dc4043812600ce38081308057255c01980930262242441b802b008600cc049813100de01e421583e50e9101fe4108495083501e602188d9018200ca037c0930262010c46c8909106e1d0c346842b06f20132021c03312ae024c09888370dc6010c00f886700ba01543a1842b088601ba021c0930262132c021897704ca254436c81568087255c01980930262242441b802b8c1e010c012802b12b61d0c221842a8057193c5d68abb0f2a348c1b5802b0251010e0198957012604c402a874912b63604215403392ae010c4338079075a183c0498131011a03ac16f85b7006608c42e9892906be1c041448307017a254c370807f013e096c1d2868b010502f618387010b6e37ac24b824d0cea09e410d80650d9626bc041c219057101fe04981310e0208c416f86e100fe19d42fa824d04f209ec032869b014e26bc75c407f8512024c098808300ca01fa041c231001a018404183590231020e04981310dc20b7c066870100fe3aac0a28577017e1694153407f8dc2029c2bd82b880670b7c408805f047a083c13c85d30bfa093420382691252027c05282c3058237ac4a986e1017a3adc2d282a700fe00cc04181ff11a2051437e874081d70b7c2db801f01d6204402f823d04f2174c1268475125103ae3718231060609745cd8de305c50236307810d121220dc1af80611492034203cc04310ce255c075805f01e6024c098807911b2033c08680930262242441b808d12b601344da83790af20cb413f40eb812604c403c88d905be11dc14184ff043a03aa086c8bf047628d2083c2df08ee083a079c589102103ae4da88be80f313d4132807902ea027403285170ae62042021c04301a3081c4ad404392ae010c215809302621d24059c459034d024e09380b312ae01ec02180eb024e024c059c10d1212049c08380f30dda034459980b3034d04364848381024d034641b8909020e03cc08b810d106e242408380f301a2067428640d1906e242408380f301a20eca08bc11700c20d7c0ed8106822f041c41b8909116e03ca086c35f02e1034657a81cb01a103ce09388bf020e051c2e686ed121220dc31282430e1a191453d85e70bda289c36c80f311b22a84086803b00c2045c4ef8af481e71bb4387837f065603ca083c189020e183409c8127121220dc52b88d9003e132c0ee837905ca057c03e806b030604da0eec127106e2424306813914ae236401783b107660b240e28bd7102204bc30d815f00d60a1c0c1c4190a0104e645f842b048604e44e18bd70d4e1a4209cc8bf0486240c21588110b8a29ec5fa86a70371041e0938909106e041c46c837f009a0cac07541078312173409386ed121220dc38683810c8a1c3c0c1810701e6)) (q (ReplayFast.packedGroup 6 0x25c01480b708e213c43148019002e003c1e78387093a1adc214827309da0b0204bc029093a02dc23886570c462e1c1c38019002e1adc1e78429085a165427680c3037206341604049802e0e1c16e80f309b6139427481b9037a0b040a281408053012432b8471005201544ec8c728053096c11580b70c8a145402a84f70a0a14240f382a9056a0cb4389884b123a24cc471896515fa12a457983fb005203c435283d9070a2d8424b81ab02760cbc04b425b80aa27644ad422b8092015418389d90437388419188c8809311c4322851500aa0d040248957043618ec1838e9d118a2f4c0f3421b88e2012415c8957125e015428a86450682245442180b70c8a1454196896115fa12a4579802907b20cac73983fb0aa6134c3aa81b9056a0de446f813b064a09443af818f0e15012605b84710092183462d80a3051e0b4a024c0550a2a19141a0804911fe20ac494821b097a08ac42088b884570154238821b089e2e74037421b80aa012405b847105c2086c196892b12521454322834109e237fc0f3825b06b222e210dc049105623fc02a85150c8a0d04238863b060e028c6ff88b9153a13dc0f3822b04350b8608681051bfd012602a85150c8a0d0405b86450a2a3c7417083dd07b610ac41b8091068e176c11382230b4a13dc282850903ce0aac46c871113661bbc02443478c8a145467c42e18c8a0b821a0c93312e6256c30a83dd19550cb616e80f303990cae05b82d2846f03bc11b43278c760b92163c7530b320b1c4d143238a2a079c59b895a85071894141432185ca0c1e02a830706a227640f74313877e001c185430788e218ec02a835909e21a6431d869300aa0c1c141430b978e23ea141c283089228d402f830a861b0b14028824b00ca0632185cbb317e90c1e12184f1047506360c68183014d0b96314849d0ea627aa171c4ed00d61cac2f8862085a711dc08a81cd0386165c0e0892c851702dc14782a9022a0a2a15ac0b705690b1e09c81b885830f345fe42b9821a041474e42b581de0732158c9f9072a0eec25180510d6d0aae077814503950a8e24e840908650a3e08a86d1021a0414145c38703510a260ab81c2850f20dc06b886684ff171c2e48b45014d01c6328852b00e20f6c2314099886a137c04c8c9684f3102456d426d8ea23332135c15514c222ca134c0a3165d098e275807c84af102412b425b8a662de211bc123038507460e8823684b319d40dc4103862e0c3c08182f11045091e09181ca847b34cc42d423784da2ff2118c1b7014d08be2a982dd1ce623ca087c10f021220e210dcd911b0218f46ad82230941086603080a6842f07cc0f385ae80d318a424e80a7142e085c03480470879085e50b8629008e261a106ca171a85082e09c81c283ff19d421880a283cb04e405341818302152a08cc181023102260c0808880c3079403041f383e601820f6c54500c1079e29f806083c7078c030419183220182087c10f00c1064e0c98060832f065c03041e183da01820efc35500c107761ba806083b70dbc030410982120182088c11100c107462a4806080a31c6c02841318e8204c20e6c7370261072e39d813083871ce409841b98e7a04c20dbc5750261068e3a6813083431704098419f874a04c20cec3a7026106361ce813083070e6c098417d875204c20b8c3ab0261059e2bb813082af0e4c0984145873204c209cc68b026104a634181308147028c09841278e6a04c2091c3a30261045e3a58130822b13d4098410d8dfe04c2082c6fd026103ce370813081df1b8c09840058dee04c2001c003000903ae2af82b4807b0ba401e40d780f2035a03fc4c100fd03961de82a280db002403640e18342067a06cc4ed06a5034e31289c281a30ba40d1402f8c4a00ba066c2430371010617383128027010400940cb8c4a2282060c47704c502fe16f8554817b0ba422940bb8c460e7a059c24508dd02be17c8918813f0614763409d86460032049cba10019024600688f0811f015447d408d8c4e112a045c12300c1021e5f0813080f715b40984079800e0032026c00d000e00ac0eb404981fa03bc41140478932370a022c9a703ce3bc2021c7bf1e7606dc1874035808a011c593881a80570034015822f0043010c006802b1aee0184010800710e2212c48e80490f7e2e8479d8131006a013403c88e2809b332402640798dc60e8c3e7801e809300ac0068d77034d010e0158021009200346bb806106be2474425800d0f7e2e8479d804311c6120c026c9b50f4201343e24043872204c400388710aa635dc03086e307462acc39d820d04d619d4345869b0d4629e453a807912e600bc5e0804280f3183c012818d076e24cc1eb83f9095d0126015822f0019010e5eb889c8057003401088c90df6205c45a80070086018429381d91306164c2a9804900f62314098807915fe271418a82cd05960de40d684230e861f8439d867909221b3c1f1802a80f3008410388c88093003402180610a4e07642c98489004223242e682c707720b2463487470e861ae2021c02106c62322015caf3098623042538104804300342928c8317421c3c6918a1516ca2a04377845f004211e43e0802b0086023c0488abf0715010e2928c83152500ae00685250e1e1bbc6418d23142a2d9422f84510042205c06c88b119920dec2fd87671be210e2010c525000e) (q (ReplayFast.packedGroup 6 0x9c47981690c5212740f38061142e083413381290272028c03484f080c301840db87bc83cb01540068027008e216c04888fb0c9e229c05b800d004e011c42d88cd012208a4475829911e618a424e844703ce1ef403081f303ca08320f3c1e703da01245fe81290d5d0a6616e84e7040607cc5434229903e023c076c3dd0c2a193c4ca87151c6a32ac2ec822901d909fe24e80a304f3029410642579b1222ca10cc49d026e01f4052827f0419080e16e80f300660cb413c81ca83d314cc6d786bd1311011e0478091016e011c00f8027001a05a4276806b03d20a6c45989ab014a3cc40b941e984ae05b20b4c4cb001a207c47584050c2a05bc0ff811184ca2cba023c8cd0122023c01388e7103e003438381110a660c5447584ed00d618a424e80a50c42083450b8047025213c41334111822223ac12b847b11650446006864f103e18541ee8715043a089c11488b31956044471a899515e217642978e0f08ee16d43b588e1049a05a2013c027011d05e613081e88277397447540ff84ca09a2013c0b7043222cc04881790a66003401388eb093a0324294813b097a12d442d8bfd01ee01ec57e85a909ce23ca013c53307ba009c42d80f70991009e30a853307ba2bcc473881f028e05ac01384c309920e842ee86470c9a1b1407f84bf07da11e41018372843302445e98179816e05e210bc0a30b0105e60068f2b13fe024438388b3010205e442d8a6111d618a424e80c90d6e12f425a813917fa01ec10b82190b5d05e6473881f08f618541ee8c0d132a35640bc802787ba2654013852f1711095e12481110e55003e007851900f616a211bc0a3165a095a0d5c1150146102415186a104ae11b4278412381de00cc11b812303560d3a146c1390519096e082812906590296052825a852313b43c041d783ae21c2146c17d037108b61ee8bac803702dc24e801b0b6606dc03d81ed00920d1409485b0804f0f7430a8e350bbe176464b80270b760a3423e87a3045908de0198236850704341544279858a09d60ce80a6841700cc0cf820a8227045c20482791c76044a120c1a3028b050c0d289a7036e00cc1554143828a068c00480ef03d6268c1308a1306760b6418282ab05ba050a115c1b70b5d00364ab800d118a08ac4b98bd30481096e0db80d8848309044ab425981de0c0409182330676046c12686aa82670b9c23b81a30265090600688c5045625cc0d3891510862102115c35711ee0034015805483ab055c0e54127824e16ba0ddc0330372070c07981ba8267028c35b8e3b0946044a063c55304b10036006835111ed00361ae8973001a01bc1ac89151086031c46f8073867214cc38782ad02fe1bc437781d5039201cc26f40c7875a0a4417d80c701de37ec0918233003e246419d811b025e04cc126822b15322974497423381de048c19e422b848208cc3ff41e982fa0cea0d5c417067505ee45888570242135205cc1e91192205c45a817b1172184c1fd8abd1be61ca433a86770cf6158c05c88c50b6e06ac17b8a8e8173051c40b88b50c4a08ac45980b90a6e0b7c1f58ec2845736fc4f841e994d601520d5c5630ac22eec21c864d08ae0bd20c3c1fb0ea6006a0bdc4cb00fa29ac09b4113822a028c0c6828f0355042e08588fb05ce05ea085c093030e042c72f895b0222044c07480b702f6285c16b81b703d20364499822b12e62ecc491422b923a212c18a83dd0a2a131c2d684a909d225920bdc10b1cbe256c08880e9123a212c2248283126625cc18a83dd0c2a147c50184c7095a05ec71a418792b6061c47182db003d061e42580e90222256c0ec852707660ee41be837b059a10dc0c384c50f32140a038c48b00e1086e0db89a683ef0b740e541bd8146070a0dac1a9065a10120d5c0a3022e070a0d2c14503460f0a0c4c00910e224e44cf409f92e6027447d884b013e0624187813515720bbc14c8870831306d447d409f92e6027447d895b07ba35946ac8101044e027a0c1c2ef12e2238a0a0c9c500a903c61198f0480930154007804902763884078809d11f503c6078805508e2012409d832718e504ee268800e8093003c322851500aa024c02487530615012600786450a2a2f1c024800f0126141402a88fb01e207ec0d240f1801e191428a8bc7001e191428a80550682024c47d83510435025e044838f094607da024c1e7001e191428a805500920c4c5e38351166e2322024cbc712b5005e03c8188801f015405b8029001e04e4024850501b2005c4ec80f8802f02dc00781390052012428280d903ce142402a8307093a020400b82ab04ea025c21580c391b22c9443340978a2a025c4b288c910e212a472140978a2a0d24460812b10ad012600783070d3218ec3498029093a02dc238805518e6168c5ff84ed11a20f341a4400f816e11c4007832d0da604340828048801f00a405b86450a2a015400785050a120aa40e6807d0d9e03c404b809102762bcc57e83d701d2030c24e805509da10a4311831b0afe0a9209dc029001e079c28480b7055203c404b80910c8a145402a8b790e262322078c05512ca254c07888f306920c8446040f180fa04dc199409785ca00a2007c029093a02dc00780970d6e03c417589a7031a06dc0dc40f18c7e02dc16980290c8a145403e813700aa030e38981ee812f18a401440179346060c163400f80aa) (ReplayFast.packedGroup 6 0xb2c16686b3138a12242c880db035a137a04cc025022a18540ec8aff05960b3403889c51e3a37541bc884b10e202bc471803306fa04c42a9858d0b22146c243809900c60f8408e40c192661164430408780fe001c007800d01c2021c018800501ce01841bc8140810f0094179407f800e003c006810301ce03840ec835d00fe11dc05180c1010e1914328864f0c92212c48e88e307720b2435984870912036a060c11505f214c448c80ed02e209da043c09101ce003c2938103000e0d7450a834080ff009449980738c9e3752003c00f001a040c07380e1000e03e4006800f01c2039c08180070c52102c0ec806b0122149c03986510c9e19244258123022a14c4471859307720ecc1be807e80e701ac31481d90a4e04f408a80a300e501fe16582cd05a901ce4e28379130600cc04340078c52076403f8091006200140ec80070a4e217440583b30772164c1bc82c90912018435c860f0c8a01ca03fc09100d600c400286290a4e030432286510c921c640918115014601fc03341238a4e16dc3078d5d1906164c4f6848907ae048a060c06b0062001431480c1142e04f408a80a300c207040e6413d8c1e32ac1eb85930912048a060c06b0062112410e8a9d018104761108415023a053a060c0330146018406080d104e9048e2198263085903fe53f824a81cf04f40a280e718ae22ca073c0e7028a038400680911822216a073c13d03ba024400680e1028a22cc1138d89119a05ac26580e711d6101460780fe81cf03bc09e8031028a0014070806b02ae043c0b7807d02ea070c09c812306ce039a0bac0e102e205f4073416f80c205c441e415784ba0c0c6f18a64828b04f40ee81038056003a07cc10301f104f6007813d00de008209ec0e1001e003447d81038c9e040a042c08511d5032645980c9001d00fe01f80b081c3081c070413b82360d0a091c1e103c6029a070c12301c2003c70c802082470384007800d0122008408186470c9a399c79585251906076457f85931a460cc2081ca1501210386007800d11f6040c070411185de2882081c0910c5e02442888f2b1165038642d80e10121021604288f281c323ec29280d50a5204ea06ac8b311f60326473881f152501ce0ec8aff05960b3418a8cab02820f8c4c18593035a0b52033c0a300c2084c0e64061822a06f2023c0a30835003e02a800e807b068c155821b0349003e00781a3028a003c03981a311c6019c01e887100c2259416e804680c3068c09080c9008f06e402380608193154c548895a807b068c01e40ab91c62e5c4ad40a981e607da039c00f0482019c007800d05ce04cc0d1835104aa06cc52f81390372193c54e822710ae22c40d1855305ba23040908a910855019e0ab800e80c3068c5aa40478272268a01ec1fb16a900b609c82e4804f00cc0ea401b9b120032007c055004e0244003800d001e006c0eb80a905e600b416e84e7000e075c32780b7093a26f42d4402d804e006c0068091001e001c0eb819b01520bcc3278857066600b417c80ed016e1274023807d0e2600f428a853300c2029a023c0ef04ca028c6f1820c805b001c0eb80a90c9e202c42e885900e60abc0bf88631b2232a414b843f0fa2124c07087b519da1e7c2b283ff0156257c14f82210509006e007809100360034013806712ca032407780d505f203b40168047126500b620583dd080a00b41328175092a261206ac965007e089c05b80d5126601ac09b80a500fa20f206ac40b181e07fc20281108193032408580d5126613b4035872b1ae22a5405b849d0272083206ac965081618541ee8405005a04540ff8477035216d436c87208193238c6c480b080d302dc13f4067804e003403480a900ce00fc17c80ed152a02dc06482e305210326202815b01fd019e006802700d202a43278e6900ce0994276806b016e06aa034c0b700d2086405488d3105623fc039806e815318541164069816e193c05882271cd21c540518067093a09e2033c82b11fe2102007c0270122001c006800f05ba01a40eb80a9016e019c11d82f902d203b452e80a705e6128c72e85150a66022c2d740a98122001c0eb880b10ba0b740798859016e00cc101832d039602a433a80a306f2183c2db85f504a6069c1d981c90ac901a60068027001e006e05b84e905ba080c0fc894a801f02dc007801a80cf001c405885d10ae21ac28e852f1e762a2c6c881030446208a00dc091000e075c0d385331cba1c4c17986450191003e0488069003e006c0074047952a019c00f401b803614cc72e8b2d0192056c10b401b9e5600fc772801b080a011c307898f04d1011e00f80470c8a085c0b7815a80d301a44b2800f81aa0b7c276849d001e099a06ac9330c2a035200dc24909da006a06ac1ff01aa1604141851880d30d640d385331cba01a4307823717a622e2034c2df1cba01a438988b90c8a099a034c0351e76364465480470c8a19340648217024605bc46988ff00d1048e46d890d00d3222c4da40479e763c7468887130e1a15e4297818e804f02dc03481e5008e009c0068091011e0a6c45982f902460b740b481e911d6139c0b9813d1e61048e14d88b305f2048c071823280d3015405b806882d305c45ee40ed81de05e2034c8fb008e216c013800d00d20b7407688eb0c52127427381e70b5103b6048881f01d901a604881e5008e)))) (q (q (ReplayFast.packedGroup 6 0x1b720a8c1510381070e1eb80bc838306e44ad88c91aee077a0dccd9703bd01d603a81b8837b19140a8c08702a1062e691818a831f19140c7416188aa0582001c38d000506e6150800283672ecc00141ad84da000a056c0ad000502ee05d8002835707c4001413f827e000a008c011000506a65b98002834b26e400141a18c16000a036c06d000506660cc8002833f08fc001418f8b36000a046c08d000505860b08002830b0b44001402f805e000a066c0cd0005025604a800282fb10bc00140d381a6000a0bcc5cf000505d610480028027004c00140cb8196000a0b9c903000505be461800282d71a140014169891a000a0b3cbd700050576320800282b32d5c001409b9202000a011c09b00050036006802282af175c00141558fae000a0a8c6910005053e5c38002816702cc00141459542000a05fc0bf000505063e18002827b14dc00141359ece000a098cad7000504ae5fa800282472744001411f9c42000a08eca270005044e6e680028223371c00141078882000a081c551000503e60068c6881e3140400140eb8cae000a073c5e90005038611a800281bb091400140db87e2000a068c663000503262f280028183179c00140bd8bda000a05ac5c3000502861f58002813f1894001409d8cc2000a043c24300050216313800280c704340828bfe8097141c0014033822a028c08b80328037148c001400d8b9a000e001804b1211000e00680850096006c001828700c6012c45f804b01221c1c4a740638096256c042806300350216025808480e330ac52c400d801a006a025c0710037006c0258085810e024200dc0030142021404e809f1166006c28840a1813e000c04e808e813f012c043c01b04710216025801b1e55012e00d8255009501ce02a88c88097000c04e808f00063294048400d803601c4048800300961bb4007800d117e2ccc795400d8006242441b86ed001a01cc2e8892880e7000c04e800d0c5201ac08840718096379c00140598cea37ca025c04b12b6006c103404b80060274025801b00b201c41b288c880e3006c0c24059803623ec0aa88b28097000c006809d003601640258ae700e208e400d8003001a23ec13583be80e30034573801b00e2002405040719e3e23ea025c0590036000c04e89ff009601c40398099047101c600d800311f60efc04c8f1e8097012c00480708097000c006801b11f623ac466816b096601d403586290ab60cd402582810cea183c126849f0e49016600d8003013a003402c8ae704720034573808680b301641778b2900e7006c103887080b3000c000809d003601640428357020e25940ae893280b3000c000801b013a27fc02c801b04a90166006860f0b6e000c04e801b11f623ac47984b300ea01ac31484eb066a19d41db85f507f20934403827c8063380c2d34025857e014200dc00d013e009400d8003013a0d440474025804a00c4039800c8063006c018894f012200c60128099004a000c6cb8059003600c41b4887080630164012801b00120b9c001800d06d2212c48e88e300620004499896500d61124275831918090166001809d001a0164137409981ee074c675405986ba006a012c0990036123c00d8003013a077447d401b80060034012801b00aa056200dc09900b2006c01281d701ba0032057c96517d2238a02cc099004a000c04e808f0036002402a80aa804b000c0068a2f004a000c04e8058804b006c01280639b2e000a012c003013a006c012806306ae212c48e80d710e1018e473881f01ae0efa012c01b004a35dc031407186ae238a031c35712b50096001809d0036003411388e7103e02bc01280711ab60c3c18b848100c61afc17880fd083e1d6c2ab851b01d502be006860f0169006e006801b013f193c54b80028037006c001809d1166076c464401b803602660018a2f0019006e04f801b013225c4050409f801a183c0578003044e02f41ab809e817b000c1df8ab9012102d6001809d08ee006c466826508aa0852057c099001217fc4ee800c8143076c471409980060274043c21111f5001e079810d02ce072a001c00704aa000a03fc11501420684167406181de0622019c0330511016e05182e70225003e00488d8800f001c1a88002800f016c001800f001a001c0308d8110e203740ef405b80060d44001800f001a001c02d8061919201cc0ef405b8012077c6c4807311c5001e1ab80038122001c00188eb11ce207c07380e1001e0034018c5270629001617e83ce8007003400380e701c2003c001808701460454002803100c1000e003800f001a039c07080870122001c00680e101ce207c205807f10b6003c04c88b30a4e03dc0018b7b05f203b40778031000a18a40038169142e05cc05380f11e6202f42e582fe8007216c07b85270c1e074c473881f119a04ac4fd83e307ce054408f85dd098a30a4362805b0eb611e411082510005016e3b787ef00b615a405a858a8133183c1138ab9026901fe00380e701c2003c006807f010f01cc47d407f86ba001c03f88fb0192024203fc005006201fc08a80a300c3018406881cd0382067c053407f800e003430780e701c222cc113840b103e003c03f816b1dea04d203fc00d01c2001c12b40259aee04d2003c007001e040c07380e103b2003403f80870182009423b80a301321914328864f0c92212c48e8aff0592) (ReplayFast.packedGroup 6 0x15a016c00f005a00cc0114039813e025a019c09f0095008e01181df001e027c019800f00aa00e401ecbd3018500ce3a9800300da000415880eb01c900b6000800f0ea60284139802d003707ec04f819f00121ac400d83c2805b0004011800f000600b4019892a805b000411c800f005a00ce3098753027a02fc1eb84890842014c078402d8ea6000c43080f5017e26cc18884a303e9008e007805511921bb40ef870f0a6622fa00dc1a90619003e011800f0ea21bec0d6801b055614140d6809d03b6004423381808037006c011c0230012008c0078001022e000c04f82e7005a0af409c8a3e805b000408b8003013e0b9c1e182bd02520c32011c00f005a03bc0ef80230312045c2968b330e261bac32282ab0022154c6d8402d84aa003c0ef802d006a00cc01cc871164a238a019cd830a5a348c6ad8b4f10ba03f41cb402d8002000c46488b910ae22c401180f31666230435f82931611008e4648857022e27842a98026802704d423580c8801f003c0e080131aee076a009c0f90ea2076c00988570012006a009cb0509120042007c013063a003c0118867106e04fc0ed4023802600244ad8837121222fc433818b04a9004e009801b8002000c04f8751013a06b417386b908ce0312009c1b912b5001e01c811880070d5c0098001000e006c001400d828600f2001c00d000223240ef80030ea6127443880f50046010417281eb134607f4024811f057e0b0c16281bf00fa044c4d988e31cd60b64071860880270004009807d000613b40ef8149093a02145ae81870a0a2e72009c00309da052424e8753005900360068001000f001c03e800300820124009401b8006006a016c153009200ca00dc0010196048c17282c300a1004e001849d0036068c0ef802d0082044c4d180d1011216bc0ca8230800f000c0d184e705ba03cc14e818d000e02a4369810509b6004c1c34033934e099a006c033000700340018047008a25940ef88c91dea256a023c00d0006003400481df008a011c45888db11b204045c940478002077c006806b010a0114023884705ce045c02d840701fe092c36786c9150a06ec1a74047866e2e5c1b84045801a011c0228009119202ac0ef4047801a011c022c4eb00d601140664047810a01ac02380f300b7000400482e7022e082c12540479bce22fc00789b505ce25b2006c351001a011c43889651192247442581df1336238c06b8060808f077c0068069008e215c4348d991725011e2968d83035e2bf446040318c8a02f2006c04710e2016c48e884b0996077c018800c80b7232402d86e90312077a02dc1df10e2247442584cb001b238c006895a80630be404280870061011e1a8804703be14b4042806900b636646c182e702aa044442f83050b4e2e9c701405b8dd2215c0e980f700e1011e0ef84cb01be22d440b8857117e00344584023893a1d4c020895b0092047c2d7807b0ad6154c0578001010a01043a982e701d60ac41e1401b810a016a009c6d1020500060008013008e04ea009c001008e004c0268083116601d4009804d010622cc0a080910df6000422a840902ba35dc132801b18aa01fc5fe807b048d006e041800100260134459814104ca055c1a58023013604541fc81750cea024400d86bf012a1c9a0a0c211002504fe48480d7117d004e00080470026000409dc2f908aa09940b0814502ae3062009c001008e004a099c90516c1011e15b813e8027011c0098083012205440f7802b047904560b48d9c81bf35dc0344047802e011c041809111f62f4c4594047802e020c02340a39082069a04acb6106f204ea041c971000101a6041895a8097025c0ef401b93760242000c00100aa0004009801b00960d440de404b8096006a009c023014611dc05b8115093a0504009828a803702540ac801b0002037c23b8133022a01a40f740df80022f4c0998090812b056400d809512b6024c47d810103060c4204ac1590126006c04a8091172e233204ac159003600040b5847717a6236404a80df012f1d4c17381a114be059c04b409584e6067c23b802311b2025406f416b800200ca0acc16b000205b4058815882db0004099416b8036232465288be80b71d4c24e827301421ae200dc00108ee016c00d8115822a008c05180b702fa0a3a096c8cd11ce207c0964115822a008c05180b70369056605180b702f1054614a88b28037077c048801b0162024c46688e7103e23ec096c2ef02590256107812a80b7000404a805b00d2054404885d505de069c594819a82a302c40d3405b80b602560ef8093008f23ec0b681a6806736fc0204001806602540004033800200cc23b8087008e11dc011808701ce05ac0b9825f079e019e17d8e12808f0244011815103dd0006019800102b200ac4598075005622cc37d8115004630fc0c2804700cd0566019802b119a22cc177881f11ce024401188fb025a11dc0cf815181ce03041eb86450a4a2d8c5e84033806600060a88001012b008c0834001831e054401588cd000223cc260815901c2037441c84b9061202520c7c35702a305440c781bd812623ea0c7c18f037a02420c7c091004223ec473881f11661bb4420818f17a105460e0815106e209c40dec525037a2f1a0a8c1c102a2073426080230392047a0e6c1510c8a13040e080230dda2f4406880eb11a2072625b870505f6)) (q (ReplayFast.packedGroup 6 0x2e066800c8013019c006400782e60032001ca29003500060068007001604bc182823300020034001801b0016007c003812f0012015401588b3030a00547a688eb00d63bd4001800d03220082005c0030012015401588b3119a0bbc0114009801e00ac00e8003001e00ac003800b0162000400d8093019e027c012804f006200d4009891d11c608144b282ef0c260fec187821d043e089459e875b0eda1fbc00b800907ae13dc08f80bc8017003c01580070016024c05b80108027003427480f30651004609e8389017d003e0008003001a23ec4598007019e002c04f800f004e04bc182801f099601f409b88eb0026004405b80ef01da0cf454a8171142e029c0d0806509461cfc0b18089021100460018001003600441fd831d11f6239c7a5856316c233ec43140278006006c459812d0025008608781628027144400d400f8036000c06a40078006003c0098055013a00ac4598185032e0464003803b013e02f2009c0210056004c00ec093001a000400f802502be09640ad4013800600840158013003a02c2009c00f013e004a010c00300360034013802111f60204007809f005e043c41c8533000e00ec683816716b202f41308a17016e1aa454a822a804f000c45988cd1cae003a009c0010142067c16f813d04f600ec203811903260a9a007c003001e015401588b3030a00a44668003001a027402a809f003e00bc01384cb1072004c277805f02ce06ac36589448053000c00d8185004e02b45cb81d0804f000c04e80b3036620e4070813080472ddc00d400f8046009c00780030002006c006802b012602dc01f801f005e0094254815b0d4a0fec2a9828d16c22a5408d816300be00b444e400f804e003c001800d013e00bc41c805f02ce0b5c50b8a9506cd003e00d8003001a23ec013809f003e00bc2658de7107203bc02f8167142e0ba40b88d71136e003c27740278006008c05880290056007600d80010126027c00e820101c2009401a8031123a238c10282ef0c262e5c4da8033044a25940218f3b09520fec09286a50fe22cf42b3876d09ee005c08f81c2804b003405b80a5004e285c0248266803b000400d809f0126009401a8031040a2474471889d0c262e5c177801d01ba26d410f80431e761fc459e876d006625941fd801700120f5c27b814f017900ce0068249016e13a416e825b00ee16b2018c001006a024c01883c9078e10ec47f88cf0c263a2c0bf80170ee619fa018c841003500b600d87c7078a2102012c00d09da01ac0128a0a8053000c01180b111f6006c001812d0045009e0068001016e127427681370b520b7403e4025801a017c27680db0c41008e011800d013e0b7c09e802f041e0f3a011c01b0006008c02a802b1166061428a8b371e3d008e000800d0006028404f819f05be04f40108023079e0e2405f86b3016e009403584ed026e066403e8a9502ca136404980810b55009600082bb07ea0a9c222802480470034000819f00be00dc02e827c8043006c001802b01a9006e0018090800b0004006817301a6021c04f81b3034a0014073401780221074742822514a900460a3800d80060034008835d03dd00460018091001a021c008853316ca1c4c04f83d700610046037800d800600340488079009a00840a881d717a6000c006804d00f202440a8819b034d003e36c8168801b000c000885b103e239c008801701220034047800f01ee14cc00d831f009e184c57e834b067e03cc16e803309923d3c26286530c96129c360847909ca046c0a6814b081e071c2f985f7056610d200dc00310b6024407b80110036032c04380bb0582043403d8b49010a02dc133811d142e06740e5401b8006127404280910a66004405b885b1166006c35c864502ed006e0018055010222cc24e8011016e216c0488a17036e06742d485af09ce07140d8834b12c626ec46682ed01de0cf2007c00d013e19f40008003002202dc02a809110b622cc04080fb001e0c7c11789b31395003e0018011016e127400786b903421adc07582c1027201ec0df808b0f79003e05b801a801b000c42d80170122003431788fb013a03dc04f800f010e02f41eb89fa801f000c048885b002e00346bb88b2801b027c33e80031166003c00680fb030a027428a81d1016a05ba00dc2d7142e022c11540178006005c42d813d07ae024407b89fb099214cc04740178006216c048813d1e560f5c54688b28023000c00b801b011e02446528011002e19f200dc003003607bc04883bf002202640ee401b8006379c048401180060efc048801702a2239c40f8011011e2f4c051401181f60044006824f03090046288800f8006239c40f818b11650036001807911f5000e1a88002801304cc6764003801e003400481fb0346027c0018b54801b0024007801100360e44006401b83be003c00881d700e603d402a8830802300240078241003600f40ef400385ce068c001818d0946004435b8029024d006e000800f0012068c00188b910ae184c04f82e70342018c00688b1003623041fd81211a5205ec6728379018d006e0d182dd01e6009a004c00f005a008c00d80550082011404f82e7001200e452f88e30bfe0de4187821d160209ea022c753013e0b9c52f8379152e191402c86b08083000402a88c905ce1bb452f83790171006e000827301421d4c00d4033839e) (q (ReplayFast.packedGroup 1 0x1c043809f0352002400281b301d2041c09580c101ce0034005808d0d4e0f3c00182d7142e00642b7800e80230d64000400d82160032007c0d90019) (ReplayFast.packedGroup 0 0x110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480438 : (runProg 6 (evenMask 217) (s2480438,get4 s2480438 0) p2480438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480438 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1791,Z2641⟩,⟨⟨Z291,Z3968,Z291,Z291⟩,(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1988 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z459,Z4080,Z459,Z459⟩,(R u121 (R u93 Z1274 93) 121),(R u37 Z2290 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z652,Z1562,Z2434,Z3388⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z871,(R (R Z1844 u44 44) u164 164),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z327 71),Z4007,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1102 u30 30) u150 150),(R u120 Z2056 120),(R u120 Z2893 120)⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,Z1355,Z2339,Z3227⟩,⟨(R u7 Z713 7),(R u93 Z1591 93),Z2474,Z3472⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R u84 Z904 84),(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),Z4026,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),Z2135,(R u57 Z2926 57)⟩,⟨⟨Z540,Z4119,Z540,Z540⟩,(R Z1392 u92 92),Z2365,Z3263⟩,⟨(R u71 Z751 71),(R u94 Z1647 94),(R u121 Z2516 121),Z3608⟩⟩,⟨⟨⟨Z182,Z3948,Z182,Z182⟩,(R u84 Z948 84),(R u37 Z1913 37),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z422 65),Z4045,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u120 Z1223 120),Z2220,(R u121 Z3037 121)⟩,⟨⟨Z585,Z4141,Z585,Z585⟩,(R u94 (R u93 Z1535 93) 94),Z2394,Z3322⟩,⟨Z780,Z1728,Z2577,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z827 1),Z1817,Z2645⟩,⟨⟨(R Z298 u69 69),Z3972,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u93 Z1054 93),Z2011,(R u120 Z2839 120)⟩,⟨⟨Z467,(R Z4085 u106 106),Z467,Z467⟩,(R u121 (R u93 Z1280 93) 121),(R u101 Z2310 101),Z3166⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1574 u29 29),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,Z883,Z1865,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨Z334,Z4011,Z334,Z334⟩,Z1129,(R u57 Z2067 57),(R u120 Z2901 120)⟩,⟨⟨Z515,(R Z4105 u106 106),Z515,Z515⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1597,Z2482,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z910,(R u101 Z1896 101),Z2760⟩,⟨⟨(R u71 Z369 71),Z4032,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨Z547,Z4123,Z547,Z547⟩,(R u94 (R u93 Z1476 93) 94),Z2375,(R u120 Z3298 120)⟩,⟨Z761,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3632⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3952,(R u84 Z186 84),(R u84 Z186 84)⟩,Z969,(R u101 Z1934 101),(R u120 Z2794 120)⟩,⟨⟨Z440,Z4066,Z440,Z440⟩,(R u120 (R u84 Z1227 84) 120),Z2256,(R u121 Z3041 121)⟩,⟨⟨(R Z596 u92 92),Z4147,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1539 94),Z2408,Z3327⟩,⟨Z791,Z1734,(R Z2591 u122 122),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),Z1828,Z2650⟩,⟨⟨(R u7 Z312 7),Z3978,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1076,(R Z2034 u56 56),Z2858⟩,⟨⟨Z478,Z4089,Z478,Z478⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2317 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u94 Z694 94),(R u93 Z1582 93),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z891 84),Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z339 7),Z4017,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u120 Z2907 120)⟩,⟨⟨Z523,Z4109,Z523,Z523⟩,Z1381,Z2347,Z3254⟩,⟨(R u71 Z736 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2486,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3938,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨(R u1 Z389 1),Z4037,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1209 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4131,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u94 (R u93 Z1527 93) 94),(R Z2381 u106 106),(R u120 Z3305 120)⟩,⟨Z770,(R u101 (R u65 Z1698 65) 101),Z2548,Z3645⟩⟩,⟨⟨⟨Z267,Z3958,Z267,Z267⟩,(R u84 Z1002 84),(R u101 Z1939 101),Z2798⟩,⟨⟨Z447,(R Z4070 u106 106),Z447,Z447⟩,(R u57 Z1244 57),(R (R Z2272 u106 106) u124 124),(R u57 Z3111 57)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4153,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R u94 Z1543 94),Z2414,Z3353⟩,⟨Z797,Z1754,Z2613,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3904,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z856 65),Z1837,Z2676⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4002,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1092,(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨(R Z491 u106 106),Z4093,(R Z491 u106 106),(R Z491 u106 106)⟩,(R u94 Z1331 94),Z2332,(R Z3205 u122 122)⟩,⟨(R u94 Z698 94),Z1586,Z2465,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3922 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,Z899,(R u37 Z1880 37),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u120 Z2911 120)⟩,⟨⟨Z531,(R Z4115 u106 106),Z531,Z531⟩,(R Z1388 u92 92),Z2353,Z3259⟩,⟨(R u71 Z745 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3943,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z942 u20 20),(R u37 Z1908 37),(R u120 Z2781 120)⟩,⟨⟨(R u1 Z401 1),(R Z4041 u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1217 120),Z2214,(R u121 Z2943 121)⟩,⟨⟨Z577,(R Z4135 u106 106),Z577,Z577⟩,(R u94 (R u93 Z1531 93) 94),Z2386,Z3318⟩,⟨Z774,Z1723,(R (R Z2562 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨Z285,Z3963,Z285,Z285⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2821⟩,⟨⟨Z454,Z4074,Z454,Z454⟩,(R u121 Z1265 121),(R u37 Z2278 37),(R u121 Z3137 121)⟩,⟨⟨(R u93 Z637 93),Z4161,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1553,Z2424,Z3382⟩,⟨Z802,Z1765,(R (R Z2619 u59 59) u179 179),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3825,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u1 Z814 1),Z1799,Z2642⟩,⟨⟨Z292,Z3969,Z292,Z292⟩,(R (R u84 Z1022 84) u92 92),(R u101 (R u71 Z1997 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z460,Z4081,Z460,Z460⟩,(R u121 Z1276 121),(R u37 Z2294 37),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z665,Z1563,Z2435,Z3390⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,Z873,Z1845,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z328 71),(R Z4008 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1119 94),(R u120 Z2057 120),(R u120 Z2894 120)⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,Z1358,Z2340,Z3231⟩,⟨(R u7 Z714 7),(R u93 Z1592 93),Z2476,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3927,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z905 84),(R u101 Z1891 101),Z2748⟩,⟨⟨(R u71 Z366 71),Z4027,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨Z541,Z4120,Z541,Z541⟩,Z1393,Z2369,(R u120 Z3292 120)⟩,⟨Z754,(R Z1657 u92 92),(R u121 Z2519 121),Z3609⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3949,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z950 84),(R Z1931 u166 166),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z424 65),Z4048,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u120 Z1224 120),Z2221,(R u121 Z3038 121)⟩,⟨⟨(R Z593 u92 92),Z4142,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 (R u93 Z1536 93) 94),Z2401,Z3323⟩,⟨Z785,Z1729,Z2586,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z828 1),Z1818,Z2646⟩,⟨⟨(R u7 Z304 7),Z3973,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u93 Z1058 93),Z2022,(R u120 Z2841 120)⟩,⟨⟨Z469,(R Z4086 u106 106),Z469,Z469⟩,Z1288,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1579 u29 29),(R (R Z2457 u44 44) u176 176),Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,Z884,Z1866,Z2700⟩,⟨⟨(R u7 Z336 7),Z4012,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u7 Z1135 7),(R u57 Z2070 57),(R u120 Z2902 120)⟩,⟨⟨Z519,Z4106,Z519,Z519⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1598,Z2483,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z915,(R u101 Z1898 101),Z2762⟩,⟨⟨(R u71 Z370 71),Z4033,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1184,Z2170,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4128,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u94 (R u93 Z1479 93) 94),(R Z2377 u106 106),(R u120 Z3299 120)⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),Z2537,Z3635⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3953,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z997 84),(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨Z443,Z4067,Z443,Z443⟩,(R u120 Z1228 120),Z2258,Z3105⟩,⟨⟨(R Z597 u92 92),Z4148,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1540 94),Z2409,Z3328⟩,⟨Z794,Z1735,(R Z2592 u122 122),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),Z1830,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z314 7),Z3979,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1080,(R Z2035 u56 56),(R u120 Z2886 120)⟩,⟨⟨Z480,Z4090,Z480,Z480⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u94 Z695 94),(R u93 Z1583 93),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z892 84),Z1870,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z340 7),Z4019,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u57 Z2083 57),(R u120 Z2908 120)⟩,⟨⟨Z525,Z4112,Z525,Z525⟩,Z1384,Z2348,Z3255⟩,⟨(R u71 Z739 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2487,Z3519⟩⟩,⟨⟨⟨Z141,Z3939,Z141,Z141⟩,Z935,Z1905,Z2773⟩,⟨⟨(R u1 Z395 1),Z4038,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1212 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨Z573,(R Z4132 u106 106),Z573,Z573⟩,(R u94 (R u93 Z1528 93) 94),Z2382,(R u120 Z3310 120)⟩,⟨Z771,(R u101 (R u65 Z1703 65) 101),Z2553,Z3651⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3959,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1006 84),(R u101 Z1940 101),Z2804⟩,⟨⟨Z450,Z4071,Z450,Z450⟩,(R u57 Z1245 57),(R (R Z2273 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,(R u94 Z1544 94),Z2415,Z3359⟩,⟨Z799,Z1757,(R (R Z2615 u59 59) u179 179),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3905,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z859,(R (R Z1839 u44 44) u164 164),(R u84 Z2677 84)⟩,⟨⟨(R u71 Z319 71),Z4003,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1097 u30 30) u150 150),(R u120 Z2053 120),(R u120 Z2890 120)⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R (R Z1338 u92 92) u122 122),Z2333,Z3211⟩,⟨Z700,Z1588,Z2467,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z901 84),(R u37 Z1883 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u57 Z2923 57)⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,(R Z1389 u92 92),Z2354,Z3260⟩,⟨(R u71 Z746 71),(R u94 Z1634 94),(R u57 Z2497 57),Z3547⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3945,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z944 84),(R u37 Z1909 37),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z402 1),Z4042,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u84 Z1219 84),Z2217,(R u121 Z2944 121)⟩,⟨⟨Z579,(R Z4138 u106 106),Z579,Z579⟩,(R u94 (R u93 Z1532 93) 94),Z2388,Z3319⟩,⟨Z775,Z1724,(R (R Z2563 u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,(R (R u84 Z1018 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨⟨Z456,Z4077,Z456,Z456⟩,(R u121 (R u93 Z1268 93) 121),(R u37 Z2281 37),(R u121 (R u93 Z3138 93) 121)⟩,⟨⟨(R u93 Z641 93),Z4167,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1558,Z2427,Z3384⟩,⟨Z803,Z1773,(R (R Z2620 u59 59) u179 179),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z823 1),Z1813,Z2643⟩,⟨⟨Z293,Z3970,Z293,Z293⟩,(R (R Z1049 u5 5) u29 29),(R u101 (R u71 Z1999 71) 101),(R u120 Z2836 120)⟩,⟨⟨Z461,Z4082,Z461,Z461⟩,(R u121 Z1277 121),(R u101 Z2304 101),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R (R Z673 u30 30) u142 142),Z1571,Z2437,Z3412⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3912,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,Z1855,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z330 71),Z4009,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 Z1120 94),Z2059,(R u120 Z2896 120)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2341,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z716 7),(R u93 Z1594 93),Z2478,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3928,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z906 84),(R u101 Z1892 101),Z2753⟩,⟨⟨(R u71 Z367 71),Z4028,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,(R u94 (R u93 Z1474 93) 94),Z2370,Z3293⟩,⟨Z758,Z1659,(R u121 Z2523 121),Z3610⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3950,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z952 84),(R u101 Z1932 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z428 65),Z4049,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1225 84),Z2222,(R u121 Z3039 121)⟩,⟨⟨Z594,Z4145,Z594,Z594⟩,(R u94 Z1537 94),Z2404,Z3324⟩,⟨Z788,Z1731,(R Z2588 u122 122),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z833 u145 145),Z1819,Z2647⟩,⟨⟨(R u7 Z306 7),Z3974,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u93 Z1060 93),Z2026,Z2843⟩,⟨⟨Z472,Z4087,Z472,Z472⟩,Z1296,(R u101 Z2313 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u94 Z681 94),(R u93 Z1580 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z885 u20 20),Z1867,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z337 7),Z4015,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1137 7),(R u57 Z2074 57),(R u120 Z2903 120)⟩,⟨⟨Z520,Z4107,Z520,Z520⟩,Z1378,Z2345,Z3246⟩,⟨(R u7 Z725 7),Z1606,Z2484,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u101 Z1899 101),Z2770⟩,⟨⟨Z386,Z4035,Z386,Z386⟩,Z1196,Z2188,(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4129,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u94 (R u93 Z1481 93) 94),(R Z2378 u106 106),Z3300⟩,⟨Z768,(R u37 (R u1 Z1678 1) 37),Z2541,Z3641⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,(R u84 Z999 84),(R u101 Z1937 101),Z2796⟩,⟨⟨Z444,Z4068,Z444,Z444⟩,Z1235,Z2267,(R u57 Z3106 57)⟩,⟨⟨(R Z598 u92 92),Z4151,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u94 Z1541 94),Z2411,Z3351⟩,⟨Z795,Z1750,(R Z2593 u122 122),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),Z1831,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z315 7),Z3999,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1088,Z2048,(R u120 Z2887 120)⟩,⟨⟨Z483,Z4091,Z483,Z483⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2329,(R u94 Z3199 94)⟩,⟨Z696,Z1584,Z2462,Z3443⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z894 84),(R u37 Z1873 37),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z341 7),Z4020,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2086,(R u120 Z2909 120)⟩,⟨⟨Z526,Z4113,Z526,Z526⟩,Z1386,Z2349,Z3257⟩,⟨(R u71 Z740 71),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2488,Z3524⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,(R Z938 u20 20),(R u37 Z1906 37),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z396 1),Z4039,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1213 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨Z574,(R Z4133 u106 106),Z574,Z574⟩,(R u94 (R u93 Z1529 93) 94),Z2383,(R Z3313 u124 124)⟩,⟨Z772,(R u101 (R u65 Z1704 65) 101),Z2557,Z3661⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3961,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1008 84),Z1957,Z2806⟩,⟨⟨Z452,Z4072,Z452,Z452⟩,(R u57 Z1250 57),(R (R Z2275 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨⟨(R u93 Z628 93),Z4157,(R u93 Z628 93),(R u93 Z628 93)⟩,(R u94 Z1545 94),Z2418,Z3372⟩,⟨Z800,(R Z1760 u106 106),(R (R Z2616 u59 59) u179 179),Z3756⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,Z864,(R (R Z1842 u44 44) u164 164),(R u120 Z2679 120)⟩,⟨⟨(R u71 Z320 71),Z4004,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2054 120),(R u120 Z2891 120)⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,Z1341,Z2335,Z3225⟩,⟨Z705,Z1589,Z2469,Z3470⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z902 84),(R u37 Z1885 37),(R u101 Z2732 101)⟩,⟨⟨(R Z360 u136 136),Z4024,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1167 71),Z2124,(R u57 Z2924 57)⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,(R Z1390 u92 92),Z2358,Z3261⟩,⟨(R u71 Z748 71),(R u94 Z1636 94),(R u57 Z2499 57),Z3548⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3946,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z945 84),(R u37 Z1910 37),Z2784⟩,⟨⟨(R u1 Z405 1),Z4043,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u84 Z1220 84),Z2218,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z581,(R Z4139 u106 106),Z581,Z581⟩,(R u94 (R u93 Z1533 93) 94),Z2389,Z3320⟩,⟨Z777,Z1726,(R (R Z2565 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨Z288,Z3966,Z288,Z288⟩,(R u84 Z1019 84),(R u37 (R u7 Z1973 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z457,Z4078,Z457,Z457⟩,(R u121 Z1270 121),(R u37 Z2284 37),(R u121 Z3142 121)⟩,⟨(R u93 Z644 93),Z1559,Z2430,Z3385⟩,⟨Z804,Z1787,Z2630,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z825 1),Z1814,Z2644⟩,⟨⟨(R Z295 u69 69),(R Z3971 u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1050,(R u101 (R u71 Z2000 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R u121 (R u93 Z1279 93) 121),(R u101 Z2307 101),Z3158⟩,⟨(R (R Z675 u30 30) u142 142),Z1572,Z2439,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,Z882,Z1861,(R u84 Z2689 84)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4010,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1125,Z2064,(R u120 Z2900 120)⟩,⟨⟨Z514,Z4104,Z514,Z514⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2342,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z719 7),(R u93 Z1595 93),Z2479,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z909,(R u101 Z1895 101),Z2758⟩,⟨⟨(R u71 Z368 71),Z4029,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1177,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u94 (R u93 Z1475 93) 94),Z2371,Z3294⟩,⟨Z759,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3613⟩⟩,⟨⟨⟨Z185,(R Z3951 u106 106),Z185,Z185⟩,Z958,(R u101 Z1933 101),(R u120 Z2793 120)⟩,⟨⟨Z436,Z4065,Z436,Z436⟩,(R u120 (R u84 Z1226 84) 120),Z2254,(R u121 Z3040 121)⟩,⟨⟨(R Z595 u92 92),Z4146,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1538 94),Z2406,Z3325⟩,⟨Z790,Z1732,(R Z2589 u122 122),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z840 65),Z1822,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z311 7),Z3975,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1072 u69 69),Z2029,Z2850⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2316 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u94 Z690 94),(R u93 Z1581 93),(R (R Z2459 u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z887 u20 20),Z1868,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z338 7),Z4016,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1139 7),(R u57 Z2076 57),(R u120 Z2906 120)⟩,⟨⟨Z522,Z4108,Z522,Z522⟩,Z1379,Z2346,Z3253⟩,⟨(R u71 Z733 71),Z1614,Z2485,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z928,(R u101 Z1901 101),Z2771⟩,⟨⟨Z387,Z4036,Z387,Z387⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4130,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u93 Z1499 93),(R Z2380 u106 106),(R u120 Z3304 120)⟩,⟨Z769,(R u101 (R u65 Z1692 65) 101),Z2547,Z3644⟩⟩,⟨⟨⟨Z261,Z3955,Z261,Z261⟩,(R u84 Z1000 84),(R u101 Z1938 101),Z2797⟩,⟨⟨Z446,Z4069,Z446,Z446⟩,(R u57 Z1239 57),(R (R Z2270 u106 106) u124 124),(R u57 Z3110 57)⟩,⟨⟨Z599,Z4152,Z599,Z599⟩,(R u94 Z1542 94),Z2412,Z3352⟩,⟨Z796,Z1751,Z2594,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),Z1834,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z316 7),Z4000,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1089,(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨(R Z488 u106 106),Z4092,(R Z488 u106 106),(R Z488 u106 106)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2330,(R u94 Z3204 94)⟩,⟨(R u94 Z697 94),Z1585,Z2463,Z3445⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3921 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R u37 Z1879 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z4021,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u120 Z2910 120)⟩,⟨⟨Z529,(R Z4114 u106 106),Z529,Z529⟩,Z1387,Z2351,Z3258⟩,⟨(R u71 Z742 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3525⟩⟩,⟨⟨⟨Z159,Z3942,Z159,Z159⟩,(R Z940 u20 20),(R u37 Z1907 37),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z398 1),Z4040,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 (R u84 Z1215 84) 120),Z2203,(R u121 Z2942 121)⟩,⟨⟨Z576,(R Z4134 u106 106),Z576,Z576⟩,(R u94 (R u93 Z1530 93) 94),Z2385,Z3317⟩,⟨Z773,Z1712,Z2560,Z3663⟩⟩,⟨⟨⟨Z284,Z3962,Z284,Z284⟩,(R u84 Z1009 84),Z1958,Z2817⟩,⟨⟨Z453,Z4073,Z453,Z453⟩,(R u57 Z1251 57),Z2276,(R u121 Z3132 121)⟩,⟨⟨(R u93 Z635 93),Z4160,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u94 Z1546 94),Z2420,Z3373⟩,⟨Z801,(R Z1763 u106 106),(R (R Z2618 u59 59) u179 179),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z321 71),Z4005,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1100 u30 30) u150 150),Z2055,(R u120 Z2892 120)⟩,⟨⟨Z499,Z4100,Z499,Z499⟩,Z1353,Z2336,Z3226⟩,⟨(R u7 Z710 7),(R u93 Z1590 93),Z2472,Z3471⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,(R u84 Z903 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z362 71),(R Z4025 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),Z2126,(R u57 Z2925 57)⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R Z1391 u92 92),Z2359,Z3262⟩,⟨(R u71 Z749 71),Z1641,(R u57 Z2503 57),Z3550⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3947,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u84 Z947 84),(R u37 Z1911 37),Z2786⟩,⟨⟨(R u65 Z415 65),Z4044,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u120 (R u84 Z1221 84) 120),Z2219,(R u121 Z3036 121)⟩,⟨⟨Z583,Z4140,Z583,Z583⟩,(R u94 (R u93 Z1534 93) 94),Z2392,Z3321⟩,⟨Z778,Z1727,(R (R Z2567 u58 58) u178 178),Z3670⟩⟩,⟨⟨⟨Z290,Z3967,Z290,Z290⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1974 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z458,Z4079,Z458,Z458⟩,(R u121 Z1271 121),(R u37 Z2287 37),(R u121 Z3143 121)⟩,⟨(R Z647 u69 69),Z1560,Z2432,Z3386⟩,⟨Z808,Z1788,Z2639,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480438 ok2480438)
