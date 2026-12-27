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
private def s2471839 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 57349) (lf 57349)) (lf 55528894275619) (lf 1613893) (lf 1044961022799544484)) (node (node (lf 139271) (lf 10201096216) (lf 139271) (lf 139271)) (lf 59926672416805) (lf 6241755205) (lf 139104127639781)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 10805829787) (lf 139101174472877) (lf 69825364418591) (lf 17248821441))) (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056197) (lf 98530627489893313900199942) (lf 9076870068535266164902)) (node (node (lf 927837191354318982) (lf 13087506460) (lf 927837191354318982) (lf 927837191354318982)) (lf 6936768500368374268044) (lf 647239) (lf 61030076833839)) (node (node (lf 118209782210711) (lf 1695939) (lf 118209782210711) (lf 118209782210711)) (lf 12685058213) (lf 1794139) (lf 17114816747)) (node (lf 18143888220177) (lf 11732696719620923834398) (lf 9371950412022486253726) (lf 3326217))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 12282355879) (lf 114912455614661) (lf 1908937)) (node (node (lf 14026940553) (lf 11543371820) (lf 14026940553) (lf 14026940553)) (lf 12819226795) (lf 14027432081) (lf 17248919785)) (node (node (lf 14563877001) (lf 123158724870216) (lf 14563877001) (lf 14563877001)) (lf 1107989974220161190) (lf 53332555816989) (lf 139104127525053)) (node (lf 123705863954585) (lf 140200551833775) (lf 123709890961569) (lf 3178789))) (node (node (node (lf 10268844169) (lf 14362402902) (lf 10268844169) (lf 10268844169)) (lf 127555161342088) (lf 876611) (lf 15772442795)) (node (node (lf 12147957907) (lf 123157382692916) (lf 12147957907) (lf 12147957907)) (lf 12953460911) (lf 14832787653) (lf 811091)) (node (node (lf 121506840682651) (lf 17047347326) (lf 121506840682651) (lf 121506840682651)) (lf 1126003272882405530) (lf 139103322218701) (lf 140203773386943)) (node (lf 3422855203) (lf 141300197630113) (lf 15369789603) (lf 3178821)))) (node (node (node (node (lf 286739) (lf 3178845) (lf 286739) (lf 286739)) (lf 55528894275589) (lf 11953940561512599404548) (lf 61029942616103)) (node (node (lf 647199) (lf 13892780056) (lf 647199) (lf 647199)) (lf 486415151055323172) (lf 14027432133) (lf 15906676941)) (node (node (lf 47830836387863) (lf 12885549120) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 9076798001593970114710) (lf 16577650871)) (node (lf 10671579287) (lf 139100905971869) (lf 123710025195735) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 7896134315035445444742) (lf 57731273498697)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (lf 8707709976289488437388) (lf 1695943) (lf 16040943847)) (node (node (lf 18143619768329) (lf 15033983072) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 6376087635) (lf 2056411)) (node (lf 53328528777233) (lf 12953575583) (lf 53332622934096) (lf 3162383))) (node (node (node (lf 1368199) (lf 12885426183) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 125355869110316) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040583343) (lf 15101206673) (lf 17248886993)) (node (node (lf 10537361555) (lf 139651399532616) (lf 10537361555) (lf 10537361555)) (lf 9076653868811560468630) (lf 68725987057693) (lf 1139548160517701820)) (node (lf 123705863938201) (lf 35738356162593) (lf 9445746397716005191840) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 15301927012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1342130966160048171) (lf 1679555) (lf 68726792478821)) (node (node (lf 1482899) (lf 139650057355316) (lf 1482899) (lf 1482899)) (lf 106114751766673) (lf 1810629) (lf 2056439)) (node (node (lf 8117414157133615939724) (lf 138552827412566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953559197) (lf 16980353181) (lf 9445881521099197104318)) (node (lf 3615787041520735256611) (lf 9445602264933595480224) (lf 8634112179769926238370) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 12148056227) (lf 15369576645) (lf 468430992672604198)) (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 103915728511147) (lf 14832738501) (lf 15906480301)) (node (node (lf 84022336846697872777953286) (lf 125357211287616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466531) (lf 123709622509769) (lf 8389615723)) (node (lf 14966579351) (lf 35738356211759) (lf 123710025162911) (lf 3285391))) (node (node (node (lf 1155205) (lf 3187075) (lf 1155205) (lf 1155205)) (lf 1368103) (lf 44535120453701) (lf 128108608659657)) (node (node (lf 5436088337) (lf 138548935098396) (lf 5436088337) (lf 5436088337)) (lf 7449485359) (lf 53331750395977) (lf 16040911023)) (node (node (lf 2147688456) (lf 15436636262) (lf 2147688456) (lf 2147688456)) (lf 30239925518358) (lf 14832853147) (lf 8389607532)) (node (lf 53330676293657) (lf 140200686117047) (lf 123710025212121) (lf 3293455))) (node (node (node (lf 40133852209157) (lf 1105987) (lf 40133852209157) (lf 40133852209157)) (lf 15637733541) (lf 8560262142083443753096) (lf 4501501009324950700074)) (node (node (lf 5570256915) (lf 100067638165556) (lf 5570256915) (lf 5570256915)) (lf 35737416605713) (lf 5839151123) (lf 1153052362330144944)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685041835) (lf 15101305051) (lf 69826438225983)) (node (lf 106113677861009) (lf 35738289045536) (lf 1859683) (lf 3195179))) (node (node (node (lf 86321394720901) (lf 16912539772) (lf 86321394720901) (lf 86321394720901)) (lf 11611234467) (lf 1925327) (lf 68726792429613)) (node (node (lf 12147957893) (lf 109963377180726) (lf 12147957893) (lf 12147957893)) (lf 1581233) (lf 51682885648454) (lf 2056419)) (node (node (lf 6375612447) (lf 138553498501216) (lf 6375612447) (lf 6375612447)) (lf 16980091061) (lf 53332690034775) (lf 141304359002337)) (node (lf 11476983971) (lf 565315) (lf 59930162274341) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 15369543813) (lf 9076870068535266394310)) (node (node (lf 1433735) (lf 98966515908636) (lf 1433735) (lf 1433735)) (lf 130303739125925) (lf 14832738445) (lf 139104127393965)) (node (node (lf 100615985504407) (lf 13422362691) (lf 100615985504407) (lf 100615985504407)) (lf 434226) (lf 15101272217) (lf 17114833147)) (node (lf 35736342749213) (lf 69823350956063) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 13221798021) (lf 10469212167) (lf 13221798021) (lf 13221798021)) (lf 10847144907794593103878) (lf 468418346611163204) (lf 15638257865)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 11879702699) (lf 12396644407632502292496) (lf 17248936173)) (node (node (lf 88520954929289) (lf 17047249022) (lf 88520954929289) (lf 88520954929289)) (lf 105015642742935) (lf 16846119067) (lf 141304224768237)) (node (lf 88521357631641) (lf 12819292319) (lf 123710025179297) (lf 3277079))) (node (node (node (lf 9731907717) (lf 1695751) (lf 9731907717) (lf 9731907717)) (lf 96768164659336) (lf 876621) (lf 15906726059)) (node (node (lf 10403111059) (lf 109963242962996) (lf 10403111059) (lf 10403111059)) (lf 11879702701) (lf 1728659) (lf 1153051262549885104)) (node (node (lf 50579682598924) (lf 15436734566) (lf 50579682598924) (lf 50579682598924)) (lf 855787295240175770) (lf 139103053766813) (lf 69826371108926)) (node (lf 7084274890716363292816) (lf 141300197744829) (lf 7181492323) (lf 3326257))) (node (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 1053937981860438178) (lf 1053962173398220994) (lf 13429788191944845393964)) (node (node (lf 1286277) (lf 123157516910646) (lf 1286277) (lf 1286277)) (lf 3691421747) (lf 122610110881991) (lf 1859763)) (node (node (lf 4228112407) (lf 139653278580836) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 53332690001951) (lf 141304358772929)) (node (lf 8338730055520019054755) (lf 1614019) (lf 486445941139210276) (lf 3178833))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 55530505183301) (lf 1062975421309026468)) (node (node (lf 253969) (lf 13087473688) (lf 253969) (lf 253969)) (lf 59926672416781) (lf 7315497029) (lf 130307900350637)) (node (node (lf 30238247673875) (lf 12885450816) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 9076798002144061571222) (lf 17114783927)) (node (lf 10805829783) (lf 139101174472861) (lf 105784551419033653416149022) (lf 1157564759124213952))) (node (node (node (lf 1089541) (lf 3162479) (lf 1089541) (lf 1089541)) (lf 15369412773) (lf 98531217785703672605851654) (lf 9076870067985174806694)) (node (node (lf 1187857) (lf 109961632350236) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 778319) (lf 69826438291503)) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366241173668) (lf 6376104027) (lf 17114816731)) (node (lf 35736342732825) (lf 11732696719070564040734) (lf 1843297) (lf 3178765))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 15503581351) (lf 110514274869385) (lf 1925227)) (node (node (lf 11879587985) (lf 13892943916) (lf 11879587985) (lf 11879587985)) (lf 16040452267) (lf 15101206729) (lf 17248919761)) (node (node (lf 972865490711134344) (lf 125357748158536) (lf 972865490711134344) (lf 972865490711134344)) (lf 1107989974220161174) (lf 68725718605853) (lf 1153060609606910172)) (node (lf 123708011454623) (lf 140200551833759) (lf 123709890896033) (lf 3227941))) (node (node (node (lf 110511187435657) (lf 15033171975) (lf 110511187435657) (lf 110511187435657)) (lf 127555161325704) (lf 876635) (lf 16846250155)) (node (node (lf 1253523) (lf 125356405981236) (lf 1253523) (lf 1253523)) (lf 12953460909) (lf 1728709) (lf 811059)) (node (node (lf 14832345243) (lf 123159664394326) (lf 14832345243) (lf 14832345243)) (lf 1126004372394033306) (lf 139103322218653) (lf 9445881521099734106334)) (node (lf 2886000675) (lf 869299194305052832) (lf 15772475619) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (lf 10773132750418740527108) (lf 13758963909) (lf 61029808136231)) (node (node (lf 647215) (lf 117657945423896) (lf 647215) (lf 647215)) (lf 486415151055323148) (lf 14832771277) (lf 15906676909)) (node (node (lf 47832447000599) (lf 13893107776) (lf 47832447000599) (lf 47832447000599)) (lf 1499315) (lf 15101272279) (lf 1144050110474928310)) (node (lf 12819095707) (lf 139100905906333) (lf 140202833862875) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3309935) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 8486430125394151096454) (lf 7047274569)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 1433647) (lf 1827023) (lf 17114718443)) (node (node (lf 2147688470) (lf 15301640259) (lf 2147688470) (lf 2147688470)) (lf 34638307581975) (lf 8255168603) (lf 2072701)) (node (lf 53330676293661) (lf 17114341567) (lf 53332622934048) (lf 3211535))) (node (node (node (lf 1630343) (lf 12886007872) (lf 1630343) (lf 1630343)) (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 7449960547)) (node (node (lf 1204243) (lf 126455380754476) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 8265082710607389065360) (lf 17248886961)) (node (node (lf 14698127515) (lf 14362001487) (lf 14698127515) (lf 14698127515)) (lf 12819341483) (lf 68725718491165) (lf 1153060608667254972)) (node (lf 106113677893777) (lf 35738289045536) (lf 9445746397716005126304) (lf 3227943))) (node (node (node (lf 42334217805837) (lf 15435874311) (lf 42334217805837) (lf 42334217805837)) (lf 1342130966160039970) (lf 1794253) (lf 59930565189677)) (node (node (lf 10537345157) (lf 105565330604086) (lf 10537345157) (lf 10537345157)) (lf 12953460909) (lf 120960776290500) (lf 2023651)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 16980123837) (lf 139103053652125) (lf 9445881518900173848766)) (node (lf 11208532131) (lf 1153027620231053472) (lf 1876069) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3211615) (lf 1335429) (lf 1335429)) (lf 15369281699) (lf 13490495621) (lf 495453140528185382)) (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 97318390292621) (lf 15906480325) (lf 139104127590605)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466515) (lf 123709622509721) (lf 8389615707)) (node (lf 14966841503) (lf 35738356211743) (lf 140202833862815) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 56628540137507) (lf 40136939708425) (lf 15638257893)) (node (node (lf 5436219409) (lf 139648446742556) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 53331750395921) (lf 17114718383)) (node (node (lf 10805780631) (lf 16912449603) (lf 10805780631) (lf 10805780631)) (lf 34088551759894) (lf 14967070931) (lf 8389607516)) (node (lf 53330676293649) (lf 140200686117039) (lf 123710025212113) (lf 3326223))) (node (node (node (lf 40133852274697) (lf 1597575) (lf 40133852274697) (lf 40133852274697)) (lf 11879637129) (lf 647245) (lf 16040960235)) (node (node (lf 1237139) (lf 105565196386356) (lf 1237139) (lf 1237139)) (lf 1369129474381430828) (lf 12470404365078690807826) (lf 1071986469257216176)) (node (node (lf 1286173) (lf 15301640271) (lf 1286173) (lf 1286173)) (lf 12819194011) (lf 139103322218715) (lf 69827176546398)) (node (lf 123705863905425) (lf 35738289045536) (lf 6913040483) (lf 3178801))) (node (node (node (lf 95117487743109) (lf 17046683655) (lf 95117487743109) (lf 95117487743109)) (lf 15772000427) (lf 1794243) (lf 59930162339885)) (node (node (lf 1253509) (lf 12214460470) (lf 1253509) (lf 1253509)) (lf 1450129) (lf 51682885648406) (lf 2056403)) (node (node (lf 2080595991) (lf 139653010145376) (lf 2080595991) (lf 2080595991)) (lf 12684992669) (lf 69825498701915) (lf 141304359002305)) (node (lf 15235080355) (lf 581699) (lf 486445941139456068) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (lf 12148121765) (lf 8412634141899923931268) (lf 9076870068535266394278)) (node (node (lf 1433759) (lf 100066027552796) (lf 1433759) (lf 1433759)) (lf 130303739125901) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (node (lf 118209782161559) (lf 13423370312) (lf 118209782161559) (lf 118209782161559)) (lf 3557179428) (lf 14564270233) (lf 16980599019)) (node (lf 35736342749209) (lf 69823216672815) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 1105927) (lf 10470088732) (lf 1105927) (lf 1105927)) (lf 11745419427) (lf 468414498119122952) (lf 15638241481)) (node (node (lf 14026940557) (lf 11543273516) (lf 14026940557) (lf 14026940557)) (lf 12819243183) (lf 14027432137) (lf 16040960209)) (node (node (lf 119307817394327) (lf 13422420040) (lf 119307817394327) (lf 119307817394327)) (lf 135802505322663) (lf 9224371956933029675162) (lf 139105067180253)) (node (lf 106113677910173) (lf 17114325175) (lf 141302345490641) (lf 3326231))) (node (node (node (lf 10268778629) (lf 1105999) (lf 10268778629) (lf 10268778629)) (lf 127555161342116) (lf 745551) (lf 16040943843)) (node (node (lf 12013723795) (lf 12080242740) (lf 12013723795) (lf 12013723795)) (lf 106114751783085) (lf 14698602707) (lf 1007715)) (node (node (lf 10805813403) (lf 16912449615) (lf 10805813403) (lf 10805813403)) (lf 1126004373065187498) (lf 15101305037) (lf 141304358985919)) (node (lf 8264866511433774596240) (lf 141300197744817) (lf 6913024035) (lf 3277119))) (node (node (node (lf 112711552966797) (lf 98966247473176) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 5436448837) (lf 15906726117)) (node (node (lf 1482909) (lf 125356540198966) (lf 1482909) (lf 1482909)) (lf 3557187619) (lf 122610110881943) (lf 1728691)) (node (node (lf 6375596055) (lf 138553901154406) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 69825498701855) (lf 17249050849)) (node (lf 1351717) (lf 1630403) (lf 130307497681093) (lf 3211601))))) (node (node (node (node (node (lf 286725) (lf 3293523) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 55530236715013) (lf 1062977070777794724)) (node (node (lf 647185) (lf 109961363914776) (lf 647185) (lf 647185)) (lf 59926403915789) (lf 7315628109) (lf 139104127639725)) (node (node (lf 47830433718291) (lf 13087801408) (lf 47830433718291) (lf 47830433718291)) (lf 1482931) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 12819112095) (lf 103915996946589) (lf 105785658228184424664121374) (lf 3162371))) (node (node (node (lf 2483101701) (lf 3211631) (lf 2483101701) (lf 2483101701)) (lf 15369281669) (lf 98531217821735768159698950) (lf 1908841)) (node (node (lf 2214731789) (lf 10469629980) (lf 2214731789) (lf 2214731789)) (lf 8707655931444491223180) (lf 909391) (lf 13503516619794991923246)) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 6241869907) (lf 2089211)) (node (lf 53328528777241) (lf 12953575607) (lf 53332690051153) (lf 3195149))) (node (node (node (lf 1122439) (lf 12214255623) (lf 1122439) (lf 1122439)) (lf 15503646887) (lf 114912455614601) (lf 7449976939)) (node (node (lf 14027071633) (lf 117659287601196) (lf 14027071633) (lf 14027071633)) (lf 12819226791) (lf 123709085524113) (lf 17248919729)) (node (node (lf 1270064574955216914) (lf 126457259802696) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1107986125593821334) (lf 68725987057741) (lf 1153060609606910140)) (node (lf 88521223381137) (lf 9371810785588483047582) (lf 9445746397716005191888) (lf 3309861))) (node (node (node (lf 13490069641) (lf 15033491552) (lf 13490069641) (lf 13490069641)) (lf 1400875) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 12147990675) (lf 126455917625396) (lf 12147990675) (lf 12147990675)) (lf 11879686289) (lf 1810649) (lf 679987)) (node (node (lf 12684894365) (lf 125358687682646) (lf 12684894365) (lf 12684894365)) (lf 12953559221) (lf 16980353229) (lf 9445881521099734106302)) (node (lf 3422871587) (lf 1153027620231151792) (lf 15504007331) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10773348923200854310916) (lf 125907840344261) (lf 495453140528414790)) (node (node (lf 9961593105864873607174) (lf 123155503644696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055273996) (lf 15906513101) (lf 16980484301)) (node (node (lf 47832446984211) (lf 117660629778496) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 14564384969) (lf 2056315)) (node (lf 14966579355) (lf 9298023808193998979228) (lf 123710025195679) (lf 3252619))) (node (node (node (lf 1122437) (lf 3342703) (lf 1122437) (lf 1122437)) (lf 125906229436549) (lf 8486466157489704943750) (lf 7047258185)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 3288719399) (lf 1958095) (lf 16040943791)) (node (node (lf 1677901832) (lf 15302418532) (lf 1677901832) (lf 1677901832)) (lf 34088551858214) (lf 14967087323) (lf 68727732019293)) (node (lf 35736342700049) (lf 106115691372719) (lf 53332622835744) (lf 3244303))) (node (node (node (lf 1122313) (lf 548871) (lf 1122313) (lf 1122313)) (lf 11879637157) (lf 8560262138234951729288) (lf 8255299691)) (node (node (lf 3422740499) (lf 138550008840236) (lf 3422740499) (lf 3422740499)) (lf 1450033) (lf 1728595) (lf 15638077617)) (node (node (lf 14698143899) (lf 14362992726) (lf 14698143899) (lf 14698143899)) (lf 12819341467) (lf 12839366271999406604316) (lf 2089087)) (node (lf 123705863938193) (lf 4362584112) (lf 9445746397715736690848) (lf 3309863))) (node (node (node (lf 9887797112474236461060) (lf 15436144742) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 96218878664867) (lf 1925325) (lf 68726792478765)) (node (node (lf 12147990681) (lf 12214362166) (lf 12147990681) (lf 12147990681)) (lf 11879686289) (lf 1761367) (lf 2023635)) (node (node (lf 2214846487) (lf 125359358771296) (lf 2214846487) (lf 2214846487)) (lf 12685058221) (lf 9298167940976811278492) (lf 9408965512754617893054)) (node (lf 11476967587) (lf 1153027620096835744) (lf 59930162520101) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3244383) (lf 1597573) (lf 1597573)) (lf 99517413499043) (lf 125907571875973) (lf 495452590436827174)) (node (node (lf 1695889) (lf 139648178307096) (lf 1695889) (lf 1695889)) (lf 130304007577771) (lf 13758931085) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 119311441666201) (lf 8523833451)) (node (lf 1318945) (lf 69823350956087) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 1351813) (lf 10200743943) (lf 1351813) (lf 1351813)) (lf 56628540203047) (lf 44535120453641) (lf 15638257865)) (node (node (lf 2951695242168969035784) (lf 98967589650476) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449468967) (lf 53331750363153) (lf 9372022478413690945710)) (node (node (lf 10268893321) (lf 16913031292) (lf 10268893321) (lf 10268893321)) (lf 105015642841255) (lf 16846151899) (lf 68727664902236)) (node (lf 87046200935750735069642768) (lf 140200686117023) (lf 141302345490653) (lf 3211543))) (node (node (node (lf 9739988966106397196292) (lf 13422362631) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879620745) (lf 630851) (lf 15906726115)) (node (node (lf 1269907) (lf 12080144436) (lf 1269907) (lf 1269907)) (lf 1369121227842879504) (lf 1761491) (lf 1153052362329948336)) (node (node (lf 17594132414476) (lf 15302516836) (lf 17594132414476) (lf 17594132414476)) (lf 12013887643) (lf 16980353243) (lf 69827176546366)) (node (lf 123708011454617) (lf 4362469408) (lf 7181475939) (lf 3244337))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 11745452195) (lf 1925315) (lf 68726792233005)) (node (node (lf 1482905) (lf 13893025846) (lf 1482905) (lf 1482905)) (lf 12953460881) (lf 47834259308566) (lf 2056371)) (node (node (lf 4228112411) (lf 126459138850916) (lf 4228112411) (lf 4228112411)) (lf 16980091053) (lf 53332690034719) (lf 17249067233)) (node (lf 12013887651) (lf 680003) (lf 486445941139456036) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 11611185285) (lf 1630279) (lf 8781695141208057757862)) (node (node (lf 1695903) (lf 105563585773596) (lf 1695903) (lf 1695903)) (lf 130304812884133) (lf 1695823) (lf 1957999)) (node (node (lf 100615985488019) (lf 1695811) (lf 100615985488019) (lf 100615985488019)) (lf 3557179428) (lf 123709622395033) (lf 16980599003)) (node (lf 53328528793625) (lf 69823216672799) (lf 9371954918371161129118) (lf 3227913))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 12282290339) (lf 468418346611163144) (lf 1908965)) (node (node (lf 10805715081) (lf 13087637548) (lf 10805715081) (lf 10805715081)) (lf 16040468655) (lf 15101206733) (lf 16040960177)) (node (node (lf 119307280507017) (lf 13893173320) (lf 119307280507017) (lf 119307280507017)) (lf 135801968320663) (lf 1810525) (lf 141304224653501)) (node (lf 123705863954589) (lf 17114325167) (lf 123710025113761) (lf 3277083))) (node (node (node (lf 110511187370117) (lf 1695879) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881714614408) (lf 876623) (lf 16846282987)) (node (node (lf 12013756563) (lf 13893009460) (lf 12013756563) (lf 12013756563)) (lf 12953460911) (lf 14430134419) (lf 1007699)) (node (node (lf 88521223397517) (lf 16913129596) (lf 88521223397517) (lf 88521223397517)) (lf 1126004373065187482) (lf 16980386013) (lf 141304358756543)) (node (lf 1335331) (lf 106115557105825) (lf 15504023779) (lf 3326271))) (node (node (node (lf 918820095555379332) (lf 100065759117336) (lf 918820095555379332) (lf 918820095555379332)) (lf 26941055131685) (lf 6241787981) (lf 16980484331)) (node (node (lf 1482885) (lf 126456051843126) (lf 1482885) (lf 1482885)) (lf 3557187603) (lf 122609976533143) (lf 1126035161941164210)) (node (node (lf 6375858207) (lf 139653412798566) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 69825364451415) (lf 17249050817)) (node (lf 29140078338083) (lf 1728707) (lf 1062977070778040516) (lf 3293521))))) (node (node (node (node (node (lf 548869) (lf 3342675) (lf 548869) (lf 548869)) (lf 55528357404677) (lf 11953832472922519257092) (lf 1892455)) (node (node (lf 385055) (lf 10201194520) (lf 385055) (lf 385055)) (lf 216197523944275980) (lf 3984911095072614285324) (lf 16980484325)) (node (node (lf 30238650343447) (lf 109964048269376) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 9076798002144061472918) (lf 16577781943)) (node (lf 14966595743) (lf 139100905971885) (lf 105785658223678075989245982) (lf 3187075))) (node (node (node (lf 4630585349) (lf 3244399) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 127008023060679) (lf 7047274597)) (node (node (lf 5435957261) (lf 13892812828) (lf 5435957261) (lf 5435957261)) (lf 8707709976289488486540) (lf 1712335) (lf 13503584176538449985582)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 8255152219) (lf 2056427)) (node (lf 35736342732817) (lf 12953575599) (lf 53332690051105) (lf 3244301))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 128106595147913) (lf 7315742819)) (node (node (lf 14027202705) (lf 123156845821996) (lf 14027202705) (lf 14027202705)) (lf 16040452263) (lf 14027399313) (lf 15906513073)) (node (node (lf 10671595675) (lf 138551887888456) (lf 10671595675) (lf 10671595675)) (lf 1107989974220062870) (lf 53332555702301) (lf 1153060609606779068)) (node (lf 106113677893785) (lf 1581121) (lf 8302034753247350751392) (lf 3326245))) (node (node (node (lf 13490135177) (lf 15301640199) (lf 13490135177) (lf 13490135177)) (lf 58827026571307) (lf 1695949) (lf 1941613)) (node (node (lf 1286291) (lf 138550545711156) (lf 1286291) (lf 1286291)) (lf 1450157) (lf 1777861) (lf 67076786634802)) (node (node (lf 14832345229) (lf 126458199326806) (lf 14832345229) (lf 14832345229)) (lf 12953559213) (lf 14832738461) (lf 9445881521099733975230)) (node (lf 3422904355) (lf 1153027620231151776) (lf 15772442787) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 11611185315) (lf 112713432342661) (lf 495453140528414758)) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (lf 97318390292645) (lf 14027432077) (lf 16980484269)) (node (node (lf 47832447049751) (lf 123158187999296) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 14564384921) (lf 8523849851)) (node (lf 12819095703) (lf 1564735) (lf 140202833862871) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 8412526040113556504708) (lf 1646665) (lf 15638257893)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 4228259887) (lf 1712209) (lf 17114718439)) (node (node (lf 17593863946248) (lf 15435874371) (lf 17593863946248) (lf 17593863946248)) (lf 34088551858198) (lf 14832853203) (lf 68727664902236)) (node (lf 53328528744465) (lf 106115691372703) (lf 53332488618016) (lf 3260687))) (node (node (node (lf 13745036271621) (lf 1597447) (lf 13745036271621) (lf 13745036271621)) (lf 11208532105) (lf 8560262142083443769480) (lf 7449960491)) (node (node (lf 5570224147) (lf 139649520484396) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 6107619411) (lf 1153052362330144976)) (node (node (lf 14698111123) (lf 15033172047) (lf 14698111123) (lf 14698111123)) (lf 16845889725) (lf 12839492372788972978204) (lf 69827243663423)) (node (lf 123708011454621) (lf 4362584096) (lf 9445746396616225063072) (lf 3326247))) (node (node (node (lf 9887797121271134789636) (lf 16912449543) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745468587) (lf 1794255) (lf 68726792429645)) (node (node (lf 1286297) (lf 13087719478) (lf 1286297) (lf 1286297)) (lf 12953460881) (lf 52232641470487) (lf 2023603)) (node (node (lf 4228128799) (lf 126458870415456) (lf 4228128799) (lf 4228128799)) (lf 12685058205) (lf 1826911) (lf 17249067261)) (node (lf 12013838499) (lf 1597507) (lf 59930430971941) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3277151) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 15369609413) (lf 131407143297191)) (node (node (lf 1302663) (lf 94568469331996) (lf 1302663) (lf 1302663)) (lf 103915460059301) (lf 15906611405) (lf 130307497500845)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 3557179428) (lf 15101272265) (lf 8523833435)) (node (lf 18144022470681) (lf 69823350956079) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 10846928735012479320070) (lf 44535120437257) (lf 1908967)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 12396576851988690042896) (lf 16040960233)) (node (node (lf 14563877015) (lf 17046683715) (lf 14563877015) (lf 14563877015)) (lf 100617327796375) (lf 14967070875) (lf 8389492828)) (node (lf 87046201075363972919820304) (lf 12819292335) (lf 141302345490649) (lf 3227927))) (node (node (node (lf 9740205138888510980100) (lf 13422878792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 15637815461) (lf 745549) (lf 16846266603)) (node (node (lf 1466515) (lf 13087703092) (lf 1466515) (lf 1466515)) (lf 11215908654132681342992) (lf 1794259) (lf 1153052362061512880)) (node (node (lf 50579682598938) (lf 15435874383) (lf 50579682598938) (lf 50579682598938)) (lf 16845725851) (lf 14832853149) (lf 69827176415294)) (node (lf 123708011454609) (lf 106115691421873) (lf 6778806307) (lf 3309873))) (node (node (node (lf 112711552868493) (lf 85772107743256) (lf 112711552868493) (lf 112711552868493)) (lf 15772016811) (lf 1925339) (lf 13429720636300764741676)) (node (node (lf 12147990661) (lf 117659958689846) (lf 12147990661) (lf 12147990661)) (lf 1466419) (lf 51682885550102) (lf 1859795)) (node (node (lf 6375596059) (lf 138553766936676) (lf 6375596059) (lf 6375596059)) (lf 16980091037) (lf 69825498701911) (lf 17249067201)) (node (lf 15235113123) (lf 811075) (lf 468429893160960036) (lf 3342667)))) (node (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (lf 15369347237) (lf 56630687899719) (lf 9076843046387410583718)) (node (node (lf 1695919) (lf 10469531676) (lf 1695919) (lf 1695919)) (lf 130303739076749) (lf 663631) (lf 69826438324327)) (node (node (lf 118209782145171) (lf 1597519) (lf 118209782145171) (lf 118209782145171)) (lf 434212) (lf 1008925627905540248) (lf 2072827)) (node (lf 53330676293663) (lf 11732417495893667069982) (lf 9371954918370892693662) (lf 3293449))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 15503515811) (lf 468418346611146760) (lf 15638241481)) (node (node (lf 11879456905) (lf 109962706092076) (lf 11879456905) (lf 11879456905)) (lf 11745452199) (lf 123709085556881) (lf 16040730801)) (node (node (lf 10805780617) (lf 117661166649416) (lf 10805780617) (lf 10805780617)) (lf 855784546461073558) (lf 68725987057755) (lf 141304224522429)) (node (lf 106113677910169) (lf 17114325151) (lf 123709890961617) (lf 3178785))) (node (node (node (lf 13490004101) (lf 14362001415) (lf 13490004101) (lf 13490004101)) (lf 127554490237064) (lf 745539) (lf 16040943787)) (node (node (lf 10537345171) (lf 117659824472116) (lf 10537345171) (lf 10537345171)) (lf 1450159) (lf 14698569875) (lf 1007667)) (node (node (lf 103914654638235) (lf 17046683727) (lf 103914654638235) (lf 103914654638235)) (lf 1126004373065121946) (lf 15101304989) (lf 140204578824415)) (node (lf 2617548835) (lf 141300197728433) (lf 15772459235) (lf 3350935))) (node (node (node (lf 918828892453707908) (lf 105563317338136) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055082509) (lf 7315529805) (lf 15906726061)) (node (node (lf 810733705035399300) (lf 138550679928886) (lf 810733705035399300) (lf 810733705035399300)) (lf 3691405347) (lf 9076798002144061571270) (lf 17114783975)) (node (node (lf 3468267126628559306774) (lf 139654889193596) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 106115557073053) (lf 52232909938719) (lf 141304224555201)) (node (lf 55528357404707) (lf 1859779) (lf 1062977070778040484) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2471839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x299e1a183410232299a5bcc1fb16ef18f43024b7584820d025b9c6d70db2125c329847896e30e3c34e87548a5f14bc29684fe96df1a744f04b6d875e0eb40504b6b86d2226a5b4c3f907f611225b3c3c1078602825b2c41f09e91dae03080c88ed31dac374876896c718f45b0c67b16bf177c2ff4b5d895a129c36b4b5b8c7617f25acc70f0e652d5e2ee8b3896ab0bc41f54b53952a0c625a8c1010ade140a5a7c5dd0bbe1ad25a6c7090df92d2e32f82789693083c13882a0968f09c40fc4b4585e601941304b43899e15c42784b418e1e1d5a59fc8310f0a00323f2c82f0fc92cf603382609677040427a479d905e1e7259cc6ff0d5e186259bc6ff0bca1bf259ac6e916671a343a14b318a0a141c26d859c965f02f4016813f00d12cb62a487328fef1fdc2324b2b8ca61b5a594c6670e6d2c9e3338748964b0be41984b238dda13aa590c5550a752c7e25a843c94470d141a182c514452c7632f86d296371c9c56d4b198dd20d0258bc5d90bb6268258ac10702061e32589c10b065d2c4620f861093e708f44f94b0f85d20b6c0504b0d834a16ba3d5c7ab01192c2e2e9860c9613100421d4b0784620cb2582c1ab07a92c0e1c389949603088c1914aff8c5e17fa3f8c7f108c92bf60d183ce95f7174c2f94af98236141257bc3830e952bd61c7834095e7087c2ff4af1823e0d12577c11b06852bb631e85fe827304e412c4aeb847a0d02574c4170c051fce407879188ca1e443f94ae780f60aa24d1c6f10bbe268c3a14ae5882a1802571c7350db617d24e8c1c113a12b8608d834495bf18cc12d4add807e01041984a738e1e29e2538c5f50db61cc2248ca710e8a12445394adb86160e941ae4ad981aa14c6298815095af074417783ea95ab0d9450343a3811a0e8c3edc7af10521f6a569c18701860282568c41709d52b3e1be8746959b177420886310c012b2e11284190c012b261d58764958f1aac33e86ce958b1aa42f186189587162426d84fe95831e040ea85ce957f06541e74abd89ae13aa55dc2df01412ae633d8ab78bbe17f202ec05d0826113255ac6af048a186a559c6f10ec9292e38c8a4a9563190436c4a1d85ea2872557c4c701411fb626485cc8f0f1e1c3f68464955b174c2fa4aab90661e22554c42d0c7210a2553c70f0e6129c63a587470cfa1a345384aa583be08da551c6450c9617ca550c18d0a6e167254fc43b015a10e254ec5d30c1d2a6e36f875695331acc16f86d6952f1a7c3a94a958dbe1cca549ca870142051c1dc835c950f09bc5434a91858a0982547c4110bf92a363848342951717842ff4a898fde1192543c3b706b52a163818342934f0ef44d34a838d0e2442540c58f0e021d9a53fc27106c129f638f872512fd29ee1858147077228fa514c3a7145129e62bb875694bb06041ae8361030a297253bc2d9014129d61bb87468c930eec1a1428d84820edc19f426b850e0a34324826a94e71c6c538c71d08f129be2b483830e8d29b61d983b5014129ae13081eb04c529a61d2834294cf09040504a6584e20a8a531c2df04c12986173821f04c5297e1c7835c94bb0b040504a5b8426097a52cc5dd0bf9295e34385fe94ab02ac1ea4a538b8a173c0c381d894a30b9c1314a4f892612443a14a4d848a097a525c6af0ec9292638c8742948f1c941b14a45884e1c142824a438e1e19c43984a418dd617fa51fc343147b1ba41ae4a3b945e244251cc4110c0128de11e830d068928d65078262946708f412c4a3187621c0c3b24a2f8ba6189c2fb4a2d80420fe41fd844c94570c0c1914a2987520282510c24114420eb41a3c6ef068d289e11e830d067d289615d8a23830a0282510c3ad067d287e16e824104c1287616e80a09437098c13081eb045d28661088322942f0eac1ae4a15860e0c8a4ffc5e113fd284e38085029423109c30f4a0f85ce0bc445c4a0d85c6086c12c47d190661f42505c58d0a75282610d88c8940f0c141914a0584461812501c4110bfa280637b84ea93ff038c01047718ee2243a4fec2f10da127ee31d88e293f30bc436b49f7831a05424fac08d08ca1eac41987ee93e70d041a2818f024927c62b4874693df0e541e649ed89aa14124f5c71f0df927a62ee86330c35279e0c480d9024527962bb85aa93c7068c1ea49e18ade1d4a4efc4d50a0527762b4874893b71a2c17682a901761b624ecc4d509fd275e333873093ab08c412d49d3862e07ec13149d183a602824e7c04d025d273604680570f5220c43cc49cb8cce14f439b49c98a7a1cba3d9c07505511e5e04687970f65271e31e8942938b15242d549c383f60c5a4e0c075019126fe1028316937b07c412549bb85ce096a4dcc1c303ae02824dbc2f104b526d634582290bfd26ce179806104c126c60d883ce935f137c37e49ad83560f3a4d5c63d05e6098c06086d88f1b0034046878910661eaa3c5c00d0f1a1e2a4d4c2f90631269e1df80a0934b0be418d49a38aa6158423c49a1801a11943c5882f0fe1267e2ae8742933b132417986d68f2b00343cb879493370b9c3684999811a0b543d488310fa5265e1ba8744932b086c191435386e60d4c1534993839a06f405049918c6e0914130498f83da09e423ac47500412636371832c9317042c27a4989821e15e41c9898789e61b9419749858a8e16ba4c1c5410ae216aa4c0c41109d5) (ReplayFast.packedGroup 6 0x404095440d881a2d6a609c40d0c6217f2608c04d02612fa64858be897cb00545f24c0f807e00f40964c0398061412606c39707321e4a605c4b70f0e1fe25f7c8dd17dd30260698124980f06c40d188aa980b23d400f8015003a22f2601c1210b3a13fa572c22d15c9300653c88f697ff1e4c3f4842297fb174c3084bfb87022fe6347874a97ef15cc2bd89f497eb230c3468be7802a2f9a5f9c01d105d2fc646e874b0e8e19f4346871d17df007c00e8015109d2fa600f801d002a2282490c7470e3a1d2c34c868512162fa400f892097db0c1c10a832297d70c1c46b4be98e8e1d2c38d871d0d3200525f3c01d003e208a5f2c01f003a20c25f1c8170b052f862b7876697bf0dcc03a82a097bb13243ba85ce8f670dcc3d94bdb87de1f7c3c64bd98b9e1d742e342e5861609c4107823d03f21bac1a2834102320edc050806105ca09625ebc2e307c52f563848151024206342814bd384e2270400f4ba986262ea400e4bd18e5214ea5c3c5010a061c142154b858bbe1bf2523c30b0776291a590c313062211ca554c2fb05fa1e2a549c72912520d72544c30b07762976392835a947b01640644a178e4a285a505c4d70e5205342a88a0a85b70d9c16d82e9126926f63778a3c927315cc2bb87f70f221eb43ca85d70dcd24d651480a1028e0d62498c31106c124b617c832e8c430be4196461d8c3a1bac3104929829e11ca492c26f04e2202c05047c1806601f2106cb3f0f161f043f8866f0419248600e88a0923f1ddc5c2491b86e62a4a477c09714b90086432802091af21c44774883906e220a45ec84711ad228642588bc909f210c450483b90c2213a419c86d106520c641d8830905f21a4417482990ea20a2411c83f1045206642b8818920b1c74590480789522aa223cc85d08f11f7e42d8806807700ec3ef43fb80960fea1f7c85107dd214e02489bc885b12a42164429895210a2215c4a90855202e42e880a884b128421244238942108a210c4a1084110961f9842488470fcc211442187e6108223cc85308f1007e00f8478802b005423c401d803a11e2010c929004123be49a80209107220c01048d791de008245ec9050041228646b8020909f2494010483392620082418c8a1004120be4968020905324e40104823917a008240cc91b0041202e4908020900f247c01047df909e0082239c47300410fee1fd802087df0fbc01043fd87fa0082234c46900410fe61fc802087ff0ffc01047dd8fbe1f723ecc7df0fb11f3e3ef87ce8f8f1f7c3e347bb8fbe1eea3d0c7df0f41134e40c84d288cb2064232408d90320232006c81900191ff640c87fc8f3f20643cf478f90521e3a3fac82f0fe91f2e41787ca8f8720bc3e147b7905e1eda3f4c82f0fd120164198a888f1320cc3c448039066202a3f1c8330fc51e9641987a48f5320c43d448019062208a269c80509a51fd640084d28f63201c26947ad9006134a232c7f508c902363d8808c8f531ea404647938f5a0232006c79300191e3e3c7800c970b2e1c5c24b6996ba2da258ac03f16292a4e1858a92972b0bac5ca47ef894a1fba58bc3f7162d12461fc849094bb027452e49ff87fe27fa4e6c03d1399268e1ff89a2947f0c2c51f4b8785d62e1a5a2c64116892c8626b8b2080bb146c02e4aa5807a2a92563c76f158d2f163138aac95530fec5544a8786162a1a146c30b0519298631e8a60846f010411b4111807e044211cc0410471134e1fa84d28d4f129435344b7893e12da352c4a50d49161e25185868b07128c2c1458589461612204c3f10811101e1f8840680af00f402b4055807a0152212c0430849108e02184228843010c21044b9893e12e2089c03f02252d3e2568b4e96970eec5e24ad389562b4a034c04500d1132e25384ca824b011c0924123808e048a4dec2bf1379092e024824a8b3b12ac2ce441b87f2106a2f4c3ff0bd1168625585a08b3712ac2cd459f8956167a216c3fb085910a61fd84288d6b12b435a442b87f610aa597c2c316952b660228b2e82c7058c56c4aa189562a824f3c04713cd2f3e26280a0979b0ec43bb83ea9797163c2e44bc98e0a109c30c4bc7821613ca3d7c7af01192aae0068aab0f692e1e3bb8b86978b1c0c392876c8fb71f6c1cf4bc384860b2a3c4c78900192f0634e860e944b030c5124bbf8de2186a5dec6e30be92eee08f83428f0b0034106878510621f025dcc58f098614442e24a7785da29da5dbc27106b52706393835a80c7018c4e04bb585ca02823f7c4650d4a1fbc41988249767016c0a144998ed61264018807e97631c240908342975f1bd41a0402380461e2a5d6c11b0a012e8e1858ba297570c2c5d4c72704e60d6a5d3c6ab0ec92e9638787349747011c024833e97431a2c3024b8586d22e545c24b9f82a20d725cec63d0db12e6e1d58768973318f44aa4b978b0215f44fa4b958e4a0eac1b482e10eee28740a3835906ba1bbc1888b4b0ec91efe04687a910621efa5c9c68b043e1812283c4ab094e1732280c5010dda141a5c8c3a10fb71f6c04647af90521eba5c7c32b09e92ace3578ab316710d7e137835986be1bd41ac49c1898e27025c6c6910da92dce1c78b4110ea28a25b4cb6916e52e2e10e826297130e3c1f44b8786ce2e161d583e8970718d435786d6970306541f44b7f8d5619fc36a4b7d809a113a5bdc53d16b1)) (q (ReplayFast.packedGroup 6 0x36ee26e811f0a1136e625a81b30b5d36de25a85ac962318a42e98b109b6b359c6804db3880610144d04db18aee29e436e84f0831f0d140c783409b5f1c3c3a94dad8e4a0eec3b24dab87da0f941d98d3099ab07ec66a4da9808e01241a24da78a921cda6d2c24107820d026c9c25b005e09824f9c30d13e52bae1868aea98e331c427a4d7983fa1e2a58dc0d91af124d618583a506d20d0c1a08241047a364c17182ef014224d40c48b1b04f1368e1cb86a30ea9368602f8d9f844a098a6cec667154d366e1118a389b3303a41088221105128661838a189b2f1c7c182837106b931f60728d97060e31f26cbc89b01ca0c8c1088c7c94af088c52b4d958a7a1d1a6c9c3691a620f8a6c8c30d061e22826c7c7d90fed3636213844c9b1713ac07483f885830b0413c4d89895e16a26c3c3a507c936161d98d838d661d926c0cc350f5635fe2bd8756823b0c3c5b6811d014135f625684ab0ec5047608e83429af701941314d79831204926bbc051026135d62c587230ecd35ce1868249068935c613a81f89adf0c341fd40bf84b602fc12f4be58e1e2cb2578c30f15e1229e2ee822504260fec30f4347914e2f9219fc347067d35b620f85770c1a1b6c3a94d6b8e3e1ca462342c585820b140fc4a158432285226fc4df01aa14ea6b4c01d002a03fa6b3c7110cd21cc26b2c6711ac708145de4d6185f226fa6afc5410ae616aa3d6c7f10f5a1c543734d5d83e20962636c5d518d9356e08d87090a1e27b26acc54916a5340e2a18d029aaf08143388d55862e1b7c3984d538d5628c2525c7191a561bfc5258a1d07662aba6a8c4eb1a9f100469e4b3f967e1f842034d4d8232050a6a5c2af0b5e16ac059817d0f2535262c7870109fd351e15882ad0c1d351612287070681350e03382629a831dbc37f8a4a9a7f082467a4d3d862e1b8c2fb4d3b84021e2a69cc20505a934de3178a589a6b15ac34687489a63072c6984bc98d52178c5e44d338d52178c30d4ae785ce2b9a698c1bb014134be28689d895e717743458af2955f2e0c6958aae96af18bc5ab4cf999f21cc2696c58f0eea1d8a683cd1d1a5a1ccc39b87110cea341a696c53f0a8a33fa695c6af0dfe1d8c0c987649a5302b405485ac9a4f31c42784d258c821b5a691c065089534860ef83169a370e441c987970f521f4c68d853f0a8a1fdc68fc2d51a3b1c4433687309a371ea43e987330e6e1c4438989f50cea0b5268cc7f103be1e2a68bc1b107a934562a289f49a27080418b4d11883e13da687c8130b09048e0c881229a1b042c20f84f50dca0cc2685c6e509e93426085812e9a0f340c67f4d058a7e340e38987329a031ccc39884850a7e1fc267fc3cd07aa32bc1c881b313e933f60d983d499f715e42b889f499f31b6c2f94cf78f2633d65548318977b2ef418b4ce399c617ca679c1fb063d33c61cb8cef873227d2676c02d006a097a675c1a5138933a6118861299cf1edc0884ce58ade2762671c6db0e69338628284ff0322337e0698122966314042828b310df6064c5d847a38f521e8c0364cd98e2a336266ec4051551336e26a84ea99b31c5c4fa4cd7809a3356166825899a713c4668c6e10c19333e2f186fc999b1c5c3a94ccb82162c4c37284f2857b1b6436782bd0d69332636c86cf057a2d3a663c41f0c19331638e85550e8d330e0e582ef07d9330638d8744997f081418f4cbd8e3a1d1a65dc30713e532e60d2812a89231a1c3a284910de217f265bc217045611d265ac5dd0c3d32ce38f8c42996318f452b4caf872632b60cf83ce897712ec24d4ca7857e329a655c20906352ede1888bb699530c4c0a4835c994f07c413c4abb85e62aea652c2f9072a0cba651c21b060a0db41914ca186060d02534c30b14d1327e21087e90fe132760958b510b55326e0c18122993313ac64bc03708352f3e2e485cf0b262f3a64ac6df0ea9324e26784d11341324625786d2991f0c3418783f8991b1fc42bf87928f1b0424082878c99170bfc18087888fc7101c3f1879a971b0bb42608b8c9913163c4ec4c878e4e1dd41dd8703174d32163878c83872a1d5a640c2eb06fe0fa263fc5770ea526d62f089b498fb226c07b88bc98f7047c26e8a448c97192c373444188821b3a63cc69d0ea531de18086e698eb0ac43f74c738baa17ca638c6e10c2131be35587210ec531b63f885d70f1531ae41c889f13e931a620e850898cf18d4632c7070bca092430d4c638cee3186232882098bf21cc49b89f498bb06b41ea4c5b92da1dd44bc47f38fe61532542c3b11509316624f84a30b51315e18488bc98ab2b744224c53918220f445d89f498a3254c495886713e9313e0298130982f0fb460b83e6989b06b43c94c4b8bc2180a624c19b079d311e4ae801f002a007446b4c458ade1d5a621c6870e85310638d871d17e71a1c5f94c3f8d1a2fa25f9c9550d1a007c00a8bf2987b1a1c4714c3b8462183a61cc687115930de38d871d17dd248649088b8986b0e741cd87aa986705e40954c31807e00f40974c2f86fa0e2444e4c2d8ee61dfc4b947718ee2245a615c76f0ef625ca614c3870712225a613c3fd07fe1bf2612c49f094616b2611c77b129d30863be876f122d307e34a874895572aac0894c1d82de05c43ab41b78f7e06da60dc4a509461d4a60cc3f507ee1b9a60bc3af14391ff63fe87cc982b) (ReplayFast.packedGroup 6 0x230c23884671b66257434d8299044623740fd86671aa90a6623884670d36257414c890b0c7a199c3628dc59b8a2d72362c63d0d890a66333829916a1385631e8223136d384e40282cf05a21eaa6e2c2cd095612b41e68aa7071e1da44b04db39b8a25640fa846f08e20a545f94d7d8e321dbc6be4b9b83f6081451588dc852b199c5cd8d1511ba0c14191821105292e6e33383711a2a237214ac71f0ba6189c14a88dd060a0d84191822101aa202a14ac2050be907d6237809f08e20a543478bf517e609e465381f503da2e6c7094d15840a2f125cdc667178a081446e86c186e20c8a14ac667013e11c42558467095a257414a88c304f2329c34d81ed0d82242c5cd8db311e92e6e31e891d10b2127425384ad17360b3416782d10dae2a9c39b87311a3a2584389877512a232bc68a4b9b93de25845cd8cc3871e0f325cdc91d10b2127425584ad0ed21dd468389508d8b1b1412d46c18d822d4631e82f116b91b0636286c104b50a565a88b9b05290a663bb8cc2852b0a544ae82990c0e199c25584ad154e25845a5885304b52e6e4ae868b12aa2d4433386c11c2a23d45cd8e191215386e07e880a9c3318942e9827b123a127425584ad0c8224f42f984030e622a9c6b386df0e2625843fb87690fb20e3c19683cf079a0ab405782d49737199c3608cc3095612b45cd4e178602040c1984e15895612b46d9cb4b19852d464ac8b510c6e09146d94b5191ea25744ac86670c6e330c6d98231095612b439286ff0eda0e3c5a887309c2725646e2c6371b65330e553896097bf0e541624bd386d2330c5148dc4976b063c6e580a096a31b7c1964b478e0e09241a04ae996a21d5a53fc23f168d0a7e1388019002629fc1b9829f17a60d6403d8147003229dc5a449318e3e27c215dc2170d2e2ba214fc019053e2f7c51282bb1262062c5da493184e200640098a7f06e605a44988567003d179e3418e12858b0be4589429f84e200640098a7f06e60c4403d8075003e28a44d385e712621c9c0c5891b078a0b14164829f0cc92f7e1388019002629fc1b98311041e2d245ef807b003e179c49882c503160282709c697003d300660088f89c231d1424b874698fb15542b28c0494ff0dcc0a58729164229fa52ec15318f90e9e1d58a5c82c30e9c1ac415d908e23d40b081cb14520572153c6f51b0905760b081cf11ea211c0dd8a1d1a62057445b82a7137a382448083e50efa384447f4e098e4a36125d3c6d7091a1b42153c15b02c1057613783590296057470482a682c32e9c17583e3174e0bac0b0884711ea28a403a816906a6052c704c6910cfe301265ec71f0e8d2e9e70482f5116e211c47a8cbd11fe2e9c1f689010f02384647c870f11e6211447680fb1c162342707c56f1c1b0e3c5a04e0b86320c7c68e8d0104062aa265ec1610efa1d2c6e1868d197a3012704c84711ea28a4703c2f107c5370e33e874a9b571aac3b44ba78eee36ac6e18ba69c0b01e41544c57860e315a701c757056e1d4a660c08d10552e9e1f683e705ea29b213bc721174d05860b08dff19821ddc5bd890082c3211c47a8d3102c2072c7018a2904ee0d62660ccc111fd37fe17883ec92631c9c4984cc18efa15642b58dff19823012701c5670aae30126ffc4971bfd3806394814b06b9270632c89c09bff15646fec67d180937ee33e874482271ebc3dc81129bf319bc2a287369bef1c3c6b38aa70e6619bc29f89f48f7f1a2433d8c46836b1efc0da4b47862217941078b469beb13546704df38d2219fc6234df184e619fc35486649bdf052c5e84ded8dee17f26e4c71f0aaa1d0a49ccc191271327e1f98c9e9977006465d42e580320b920a7c017029d36ce25484ad0c3924e625189389a9730946a54cfb87e236ca646c4a319f51e3601f878c979f128c6464b9789462e5a283c507179d2f6e01d8bda97ef128c5fb4c9f8946327a6ddc6f71b91047600b811c95e718bc5794b3f87e22cfa525c76f149532ee00d8cba99270fd46494c5f92be317a635c8a518d5300e3848c0297a70c445e94a239b52288a453c633114d27ce00c89f29b3718fc6cd4ae78d222b9a559c6ff1565053e394814e9b4318fc6d04d858eee36126d2c7031b4934b63808d2c95f31c2457c4aff8bba2bfa609c5dd18251036344840c97eb1a3c5fa48ef812223ba578c70915e134de3848dba979318d45e44c2d8d0e34da3b8cc2d0ee12fee3be8bfa97cf230c5f34d6b8e4e35aa3e0c4950f81201e0258806885b012c216442b809610aa6eec961002a37726f5c52d0b4137a613983609bcf042c65c4de585ce1b4a6f1c6dd0e6137862a8855b003d377e20282090bed37764b0801f003a20a2549c5d30c5217d214bc073002200e40178297051e0a641ae80c9093605840a842c1874e0d840f68278829f053c189801b002211dc54982c106c1334666884f49bb709143838cb49bb30e9418583409baf1c2458d4c9f8aee15cc64f4dd588222ade31f8ab69ba703e4073884e996b18cc65a4dd18e361a043a242dd943e090416e8dd1005e096a214c04b085137460498069143d373e5b68bb10141373605f806904bd372e1858241076e0d026e4c4eb006e034c1ff4c3b98760d026e3c2ef00b301641314dc587ca0f9c6e1c2dd1a6137062f2823f0c3536fe1b88a1897fb18a45fe49f3803627ca6dec70f0ea9))) (q (q (ReplayFast.packedGroup 6 0x3732485c0c1018e098229ac5350df923d62f187271be1237628689809187040453448898b5611f42d648599162159c2ab8c46902b15a42aa8565068d2046080880b86160d123e2c5e50dee109c2868a4513b2300c023852d1b751b2e1bb8744895b0dd43a444ab8802112a254c70906162bba253c36b0e8d003600687c504151276034825888e3107c278446f8a961cda160c2c106b9119e1a08dd7067d0e160e383e284ab1c7c3a441e98bae07a20fac5230e65039608084f6813f088c658407d81ca222425684a703ea01f4369809f12a211bc1668d16813f0394444809f12ba12b425381f500fa1b3c36982cd10b212743c087751216258438782551186119c5ac83d5034606b40cd83cd13de2a9c1cb88f50cea1e5c408882d0b4615341c2851708c61494291894d127a1d4c278841f0d49039604f84ad094e07d403e86cf0da603943c087750a3225744b0890b059a119e25384ab16b20f5429e81950b8d039604f895d095a129c0fa807d0d9e1b4c07288f504aa119c237c2f11215119e4618951059a247442c849d1a0d095603e81f5094e12b46f24227822a0d12072c4ab095a0bc45a58782813f01f40fa84a7095a1b4c367877d0ef6254448582cd013e345c444409f895a129c0fa86cf0ede25843be890b0ef61b4c072871f12a20b3442c849d013e11c41ea81b3079a0e3c1ca8397181a23d43e5830b06b60b9c13c8ca703da097c033893d11ea027c23884ad04f209540ee8c6515d6290411b89590e1225545ae8bfc81cb254448582cd08de11c42338377160a0d1a04ec70915dd01f6072895d013a01f20f8c6eb03f102760fa877b0e3e267a03ec0e512ba07c41ba8e1901ca25744a881f100fa23d438f81f508de11c423387450e921dbc2b48961068e02561ca89ac80fb257411388dd19e6254440a896106ea0c2c38f81f50952253436583750e3e07d4237809d012a119c154880b00fa00445cc815114bd202e1ba81f5054609c415485770e3e01e44058ca9071e29e43ac86dd0e2a1c5c279892501be2222492c91d10b212740d8810907a616ac2d682b108fa217605989f4895312ac2548d3706ea0c2c38f81f510ba11bc04e809517320e3c1ad835d124a054403c82a90d971b2c3a24b9990ba11bc04e809508e2119c1e683cf059a06ac15182a9068e01e4492422792ba20541138960902b1c0c6be422792ba0e1c4a881f510ba12a404e809509561c7c3a287490d9614f45cc85ab0aee253469b822705460aa4018892483e3254470c80e512ba230c0f888dd102a2e660d8888908ce11bc23881ab01da0d1a40ac09f08e20f3c1c7871f06e20c141ad8a1904f107c631e8cbf12a903de1688cfc81cb039446e80f71186355c5cc40f79c32039446e8b5303e203dc18f82091731160e0988025063d0e1625484ab0a161ce207bccc312c22a9c242870f01ee23d429e8e210b4618940fa891d10ba2164254846f013a025423884ab08ce0c6418f86e305f60bf455481fb001a209c3e6838508c6340c29183471c061d4c1b986a5046e0a8c15486410c2201e449e841f124a34dc4a64385902a1c3c48e849d0fe2191471287550ea60e642c141f181ca2374126862501ca23744a8863d0c6e19044aa8959127a174c70d40e59c3238744a880e511ea03de48e8859093a330c4b0870f072a27bc3ab8755154e2d641e78645056212142918c1d015e27d2072c1f5012a119c31e864112aa387c4b08dc51486230c10d80e501ea03f4074806900fa202c12c81f10549039610d809501da039407b838500d2202c6ae82a29c4b189432386450cd2255431d862f127a331c4ac4e21894e12ac16686cb07aa06542e54cc383ea129c25584ad0eea1b543b482cd1985387670c8e1d1c41388e0d987969c432584312863d0c6e19044aa8959127a387c47a85d3123a216424e8d67195e388429f854519fe1fdc4028d47102620943cb86a7036602cc30685ad083e161a710ccaf1ace174c48e8859093a1cdc3998db90cde1c4c4fa8d4719fd387e25584ad169538762d18e190e560f1c0fa84a7095a1d343c186d51b8b18f41738dc512a9386631281f5094e12b4485863d0c6e1904178895512b224f436a87770f021df44b0895112ba1c3c2e9890b1c32237470dcddf1c35381610e8e049c37247442c849d19ea36d270cce1901d2286470d4e1986f2371652188c29b67143c4ec4227842a089c4054b9b820214225aec41f12991cf60fd8bc48e731c244ec41f583ea1ce465188dc8e7307d4237868f1be60a6633382958e62093636f831883eb0a6412682950462230c0fa866708de11c45ae895d17e61dbc39c873d046236cc1228b9b178a25626d9c9611216027c04e88f5078a0e5419682f706b52d7648588c30cce247442c849d095612b455387311a3a1cdc4b086df0e261dd44a88b4b0a8a23d41968caf19fe0e445a8c2d113e90a563bb89610efa36744ae424d918607d423884a708ce12b4126890b05e22d4436b89551b661a6a126c29903ea199c2378471049a25545f987bf0c7a3712126c8c30cce11c423385eb0d360a541268b5d11b90a564b08d7d0dfe0a525aec205178a256431b824516ba23d416689ee849b09346d9c637052b0a544ac424d96ba09346d986c10952027c25686f906060c1c30c824a9b67093437786c08d8b0be41ca832c8533) (ReplayFast.packedGroup 6 0x5060a08963128218ac20f80f301c61f5c0108ce9063e08f466a83cc99d30e3c3a88ce9067d347e3c487c9046d29ee1088221114104de07a813714f615dc287890c94f704dc745891314f6040408d890d0a3634444834a7b826e3a2c489850f121a146c483862b083e1f5e27886dd0dc21d5c698861080c7019c425875916821a7448a828d06ee19040758a7b157602840318a1b098e1a1c36945db844a32c209bce8b026e146c2ed8101008e046c1858d270aee25a44b3885f12461c3c3988b5917ca12142d388a907aa0f3c6d1838f0fae028c1688a5f1d5623123ebc57b094602345fb87d71a3d349e69388e511b2344446f4d279d52349c4bd870f16b236bc5538e031d29349e7548ec3129625a442f893f0e1e2d646d78da3195a151429f869f13ea06cc6db45db826e3a2c2878ebf01de21742ed897b17ca22ba2edc325024e33bc7548cad1d723a4c3db83190dbe1b9463f8c1b09e21a7c20f8d01128d04de09b8d268047248c42f831f03f60964118823d0c1e20ec2ed802290bb217447289671d8713cc760c6e5063121767548eb91d4213cc27b86dd099e128475287570ea6368c0d583990d3e0f542d6888910b93ae649f88a9035606a465683cf072e3ae2693c51b1a4d2a5e1cb80b319b22a5c4fa4d279d16349c75fc0ef0aee143c4b388df127e22a431581ab079e0e3c3a8833f0462183c75ec6e30631349e7458d2711ca21ac4ab8945061603bc45781ab03520f5465683cf071e0e5c18f8343011a07ec37587d7196234e44ba4d2781de143c67780e301e63aec1c78a27067e206441d8231083e18ac6934ebb95360c6275cc889184a217c4548cd90f2e357c3a9869f0fed33be42088d511b6236444c88df083e18ac0d58d6d0d3e1a8c6d88b43035222246774eb7883e10ea75ac23d144e0ee45a280a09d67190412f4e35974638d419f4eb184621842757c5a7079d265e38f899699cf339c6064ead856e184a755c6e912353aa61f983f5124615dc2784ea78d0e1d222b5c56b1bb93a964578ea3883e228a750c03f008613da74fc2d107a93a763468bee9d370b244034811921a15dc12287071d361b7440884f29d3715dc122870714f21d4c1c7869d06821be44034e8b8e0e0914185880b1b523a2a57ac2450e0e019c31c8a4d04c207ec1668317079a0bdc57a41a9835236da74cc199034e1e4a74bc2fd0631307e1ba8c1e9d2b14fc2a286450fdd32b61cc8cac9d270444066831897ff12845ff4e918d1e1d226b9c7071ae53a3e0cf85aa9d1b1c7c3a24e8b831e04f472c4e899c061fbc3a94e8789ae37ba742c71b199d394e2f28e52805f00bc01c844a9d0703a407e8c269d031e7473fc43b153e015273ec205118d39ee6ad8e4981e60fea71bc6f91c9238da73cc5651cb939de466837f1161397600a801f1cb939d63908723003d39ce20086d31ce312bc21c4e4b848a392c65a8d6f068939be2638b829cdb13f43b64e6b8e4616543b6422b883208ac3014e69848a0cfa733c061028539960e881bf0141266e31b899a9cc71c8c2ca8762818f031c2654e618486028272fc38f079d397600e88829cb7005400e801f105d396655d899080c707140314e578d9e395606386d09ca7092430f4bb181422b7c5d84e519b522b7c52f4a5b847a296a727cb851c4d39361c7869d0ade1da2725c24519d939263198aca9c8f016c5d98a25006a096263ac64518e92efe3578637177d201e31188070c352e562a88b949a5b18dc357861c977f2efc6964935926a01246ec4e458d02180a6b2c62d1ac9390e37c82450c3e364c6b74e418c6617745658e370df938fe3b787469c7b15947144e3b890210e271cc3bb06160d2271bc2451ade32d242cc81510b138d612080a09c671c8c718ce270c0128461bb835c8f8b1f145084e2f8aca38b62aa8ddc9adf0c3c6b74b958ab6142c5ca8015003a0fec4ec4e2b802a007400f883a9c53007400a801f0041389e20c84171c4b11e4710c01d003e0fe270fc7770d5e28c270ec01d003e00544194e1b8aca1a4c5244e198ee629ba6f8c93d105137962f086fc9bc3105c34b86049baf1abc6964649861619226e7c101025d36363928d8c9b8b007c40c4d8d86161bf261fc67d187d35f63b78c4292c3011c02585048a0f25842834d6982f204ba6aec2af19ed34c6118838f067d341e357861a99fb15945f44cc3836204ba60bc4191061300e37b84e10c052f4e40d85868247048c27f4bb59316161a5d4c55f11bb135446e407d80fa2f4a5ccc07d1769179e03e85e6972b01f46f0429f80fa0a7a5b9c07d1ad124d603e8934823b01f408e4b6d80fa373a557c07d155d2cc603e8b3096cf01f46984a4b80fa292a248c07d09212aee03e8aba96bb01f460b401580fa005200ec07d00392cde03e8ba8961f01f458742e580fa0b9216dc07d05b5007e03e801e95df01f45b64a2580fa289256fc07d16cd269e03e89a694db01f45364a7780fa2e5248fc07d123d299e03e8b7294bf01f45334a2980fa29da511c07d1445287603e8a1c934701f44d149d180fa27424dcc07d1371246e03e891a932701f451440a180fa02824b0c07d1325103e02f840f1b1925763928311166d256603d8035054125564538ade92a30874016825c923b18cc48e494d86ee24c249ec03709d524962758a4f192d24762ee88a71596)) (q (ReplayFast.packedGroup 6 0xc7c10181fd0f111ee665688f70aee23cc4228c010eb20f3436e82b1038a13cc3d787b89cfb0e541e74d719ae2234a73dc3711ae139262f08cb094af177452b4e3d8d3e1942585c627161538d64188a078442281a714c57b1d1d388e0d983d31bd302cc2d74d719432038407888a09a4f26b444c4d198bbe32c2677c4a509461d62674c21f148133564688371143203c407088bc81ef1e2407b87aa996b2aa40fe831698c319f47144ae995d224b260cc31311412fe6499870f1831062e1ad818b06c12fd62f2831113d512ce35287ef105a12cc3cb40c7818e1b4259dc5551c4d293623f8a4c96631c3c1ca8b591d5e320a20ac4150c090e2e1c58bf88317062c0a849af862626ba58bc67d17e92bd618981491bd20072532c2ad056232541964215842a299255fc2d107a52a5e15a832c949b318433c4a338aaa38f2408c19f1c45111e18282290645106e01f8041066500ce019841a867b0c144f541c5815e3a2a072c69d04621872011c02301ea23a448b897301de22cc0d580e50e0e09141ea82cd079e0e3c7348aeb0682045441482f700b6349a072c023122e03d447480ef116625cc0d580e500ce0f5416680e301e60c7c41481fb146504de3848e7a81cb25f407a88e9035625242158d5b12d6107c1e7838f01c603cc18c88290dca2cec51340df888e10aa011c0f5004500be11e8aeb0bc20d2c0fc4023826e008c47080df10ca03940e282450e0e243c57a8429196a25b44058115023203cc18f802f00410716122870710ca016c03081c5022a046401080a1067a2baa0e2c7071ae60d14187802081bf008c470896f121e21944318927129e04dc5268963085a037c4a081c501c603cc66a802081bf3a5c315841f0fae0c7c2be80df009a10ec21e847b00562c5c30686110d3e346206fc7d7083e18ac06f810103e73b0427a40df99d2018e55f8142805f050473e4023826e07cc011884b102224540178be5113900be489884b026e037c216890d0aee018c3eb8115023200bc48340df8e12037a526c70902362cc451b80e31c9121765f288e683e704dc011884b03e62046072881083e7212c09b891303e610b448685770fae241c07981c500ce212c0a180e31142289c0c2802e838b045408c802e8373038c07988a080c715dc3eb890700ce050c0e281b91c6a0e3c03141f3922604dc3848b3108561c2408d8137101608c4598841d03e63b5c48847d3848a1c1c31988a714990cf62f28e9a8047008c3838ecd048a1c1c1858b99031e018472c40e5848a1c1c08d8b3115e239a451b8e4707f5037e06f8ece805f019c6b8402390ba03bc0178709085a04dc011857701ca226467781ab00ce16b42578641089d03962bb842d1d523a840728957115e06ac2d68cad07aa0f3c05983970f520c7c3e98d3881cb15dc750862701ca128420f8a971146019c19e8047022a04646b8c6411576017476d433d81c603cc4188a27071e3aea011c85d01de00bc38486ed026e237c4b388a903560f3c1ea838f059a008c0338d51067a19041304d5181e63b72011c8a90356189c1e7838f07aa174c4918eb91d2e1d443078231067e045409a85d30c1e08c4166885f04b2008c0fd8d4b0a7a3542673c06719cd2176077802f0e1210b409b885d00ce3b4c673c4110c7e113242ec70910ba33bc46f485d8e120c940938d7110d6255c4b38945115e15dc0d481ab10ba3a5c6568ce7079d35c63848ea91ae215dc7508ed111463a9431580e49ae31c2437786eb12ca22a407981ab160a0f3c166838f17463b7c0308edd022a046419e883b0142084c6b84edf81e61c2476e8115067a20ec10982589dbb289c76cc0e310753b460d58c25152d00be09b8ed11cf63b340174ec58c823b12017c42d00ce0c2c76c80e30232190455d802f1db729ac5164ed982860d0c0ca8e5e9daf174c31386109dab10042fc4ed19d9a04dc2158b3101de3b42769c97512a6219c49588ad152e259273dc11b146e038c73d41f380ce046c0a18ecd1da628946d080e303e53b4e033811b02860d0c19f86fb066e09042818ad31b413b467698ed099df15dc67788e49da70c2c2bb885d02020d0c1c78db1135a3a92768c8df127e259c4a5885f124622a43158b0503563a5c16683cf1d720c2c1c7875114be0d0c0518061022a008c6064ecf82362cc451b80eb07f53b36023804910153b2e2bb87d78c56107c072c0e50fad3b2626684f09d8f0dd445a4ec5898e113a598c11b166133f62aa8cfc9d2705e427947b98f723a4a761c36d1199260e444898313e907ce38f830b0e12046c26a880b1b52309c0f989ea9d7f104431d84489d6b2f944544eab89062cfa54bc1ab0aee0f5465683cf0b5a22244c18a969d1702cc2d64af9895e16ba19bc6fb1ade2be209bc137066e34c607a88e8867320943534337826e245c4b98e8b0a1e25ac4be851b12920cdc4be851b1292107c3158101023204f427a86e50dc2184411889c310ea3a5219bc41f0c5603bc45981ab079e0e3c19f82311d7a18420a0c20f14520962017c11900ce2aec130826306720cdc01784c714bd04de07a8137121e3a2c4b788e10282040408d8119027a146c6984e95957609626dbc3cf079a02bc16781b49a63258c4708865128218ac20f84f50dca1b8430882311576349e4e18258828325bc287851b0281335614688651d69) (q (ReplayFast.packedGroup 6 0x19d439b4a81924e24dc540892284d319bc39b41e984d207a27c3cf8702612a063ba8a809b1f266416a884d1b1d3e2e60d870f12b53e2663685f69e0f30346268e9e9e0b1dec38f87450e8e38447828f069f07158c7c1423b847607e27b2c7271ec93e1e05589989f0b07ec5174f838ef60e2a7c0c71d0aa63caa7bfc203063d32d665a878a9efb239421388de9e0f19f47834bc197821b427bdc017001e220a7bccba301da0dc46cb80e1143203c44948f03023205427bbc32d065e08d41198b149b2b1c7c6ca85aa9eeb0c8477f4f738e3e0dc43a44f7181560b3c4e64f6f882218fc11186010dd61bc42f08e82999715dc6654e25927a13ac2058e2493071a7c4c14f6d8dee17946c54f6b913e0dcc45d4f699ed222641b988b49ed30dbc1b6889693d72fd44f54f6780a610f27b2c65906c13d8e38d8a3293d727ac7b0c31307f53d7e28489e70a753d76344860498eb2a9c5ac84850a4631d27adc6051eb314847134f578a7e3d427aacaa716b234747a9c4850fe53d4633a866d0fed3d3e26485c6970b1c9c5c24f4d8f521fe425c4f4b84620cca7a4c6890bf93d1e07e80e900413d1639486fc9e871ca47134f418c8a17643064d0b8216342a79ec2010412081479e4f3f8802336a79ec319154e359c68182fd04193cee021803d08793ce607380f900413cde07480fd11ad342e6858b129b1724f46c54f3581fa20c2799c4eb127a039c1fc4f318a463cbe26784f081cb042c64a80e506652946033864114a13a4631f8e91147112b638f84ac983f1c7c60f4f2d8c822aec5354247848e0cfa795c77b18853ca601c83f89e4f135c07983fd0576007a792c6f30e4e1ca471384ea9bfb1a346fe4f2381ce03e44414f2181fa03a44414f1f8c56189c4a14ef784423bda78ec0430082184278dc7cf10593c664b4811b1125309e383824506912a365468709064628645d1811f006a309a78bc66103ee17a2781c71f06e20c141ad8d971e060c8c50c8ba3006a035423a4f039dba329c19f4c95992a2c4a762c015003e309a0bbc16d183a1b7c197417382ee05cc54d832e9d2b0ddc1ba88969ca30f3c1e680af1e0503de10180f6852f11ac14b402f842600ba319c7070c652e661858b989c971c0c7284e198e3238620a2c2af0289260e6128982852f024414b44b3894a12ca017c30d005d36a66d48e94949b127c5264c6d87ee31b2723c00f1c8d39063838e408c6718cc7254b999b522e620a0c0190281390e3778e42977f1c045df440f8c72103a760c3751d812ffe0218bfe9c7f0194762444786da111a10ac36d04292bd61b98af49c6f1c6471f4a118e3e28426c6c6ef1c6d2d1e3818d8c94bb0c345a3437b86f6297215dc5e1057536ee0238dba9dc31c247704a338aba28ca735c7011cd5398e3808e629c731c0c71c46498e061922729c7071ca537ce1be8a188f7f1a3c6f944958d0e1efa019c4950065315e1818c569e2b018412c4ec786e23b1a789c04702420282788cc8b065d0b6616c80a09e1f03b465188969ddb3bb443d4ae18e122b82786c68f132d3b960cd8ee49e171c743468dc5803a00546e24f098e361c741a34f078aa60d1a782c56314e93c0e0b881b4989b066c6264f0187e20fdc2f94af595ea1c9c00e4eff8c822aec6bd824104b535ee3208abb1af6028277ec23d04b533b66768dcc9df715843a149a38ef618f434389a30bf93be63338bc49def084446b4abf834e2afa77ac3f307ee1832255c4ab0be53bce3a88cd0973f11dc3938b9e9de32864777c22110613b0e1b88ec29ddb0db443c4eeb84360844110882296a30b3c5a84ee9980e0f3a773c1fb0d813b960d687aa9517086454546c1860a1b02089c03f02253b8e34586d89dc3137408f85029dbf2be436a4e95831e3a5276ec30316053046608825c9db71a1c31e86d2963b19f458e4ed78d1a1d2a769c2b30c1d3b4634e86d294eb1c7c53a4b519a3a2d42767cd29025d1ece55487f50dcd0bb648d82ed0f653b36118804d04b93b06342827305451a6634c874899af04c466b83d29c2702ac0128cf69a632aa418b4cff8e2e15cc3ab4157995e384c67f402382ae008c6984ebb995e34745a88cfe9d2303cc4ff402382ae008c4d4890081ef07f407b415782ae3a4475cc0f511c13abe107823f04b93a460ab80231c9326a447c4e458bbe39120abc0f502ae39244694e8f937e22e2745c3751d2139260118b30954718b45514b31935223aa3d8c7950f61055e07a802302ae39244738b3111a139260118157135223fc5f28e8a9a4f23441ca80ef1a4d055e0ab802319aa02540ab8c9781de300607a889894af18dc52b47b9992e336a0abc9a90046049c60081571c921ee41cc839706ee0dd444d88b7035603cc42388f311da21141ea82d10f7a0c7c47d81fb13fe32c2724c0ef113606ac26a88f311da21141e78e9707aa0e641cb83751abe22dc0a282d10a7a1ef449e831f11f6038c45e81fb1c91055e01180ef02ae226a3dec7931a7e0c7a0abc1ab11e6211474b83cf07aa0e641cb871f1abe051429e8ea71d2223ec65f88b6828b16bc05987af0f7a05140ab4c018046049c287851b11ee23c42bb871f195a1ee41cb8c011d1e16ac29e87491d4e3a4433388fb116e3a6e3168d629d1f008c0d58e8b81de226a600c8f311da21141bb8375113622dc74b81a90f56) (ReplayFast.packedGroup 6 0x38cc43883cf0cb60e3c47f870306062bac741465b844621c41e7838f01f61dd439288b10c7a25c4182865b0cc3379c4b4465b96c21c0426a86fd0bc21ae47358e611f3907de330830512e206c41e78725071e03ec4bd89770c4e174c26a8701024e196c37e8f5d03ee1db41b1869d13ce31a430646618e0218dc3578dc10cb721c439283051d0517a60fa832b116e23cc422874d1faa3eaa195c1f506561d343ba8c548657135438081f5065620f445d88c10eea231c0d883d513622f2c1c78d1b02020714392856f14261424286886489f712042f9432b83ea1dd41958e9f1fba0e441c98f9b1bc630c46128fcf13522352195c775065603ec774432b8eea3f641c78d1d18922ee474f877509aa1c043a6812718621c9418286fd17c217a42868cc10cb6219419589e709f60d8c3b681f70cc21acc13c48658e0213e47cb842a865730c426a87010a1215bc1958ceb0a0e30947e7450781f6227a195c70118621c9426a83050dfa1744432832b0a0e3f5a195c60f065604aa660c941123224ec7e7465b8c5618b47eb85dd12da24ac4a98fce8bd330543a68e9f1772312468e8c3117c21c0439284d5060a1bf42e889ed0bd210747eb842b0cb618325f0c4a519821a9a32dc30509aa1c044b08f6f18623db43138c2512563f3a2f4c70109aa258439283050a0f257474141f583ea2f8447f897103623ab428383cf09aa1c041c780fb0e4a0c143b287670dfa1aac2ca8f5d1f3a1c0426a86fd0cb61abc2f482230c7a39825f0c1f50e9a2f8442288f3116e3f5447c4be183ea1d345f08c5598aa20f446088c5118e042c0d88bca98ab31245dc8e9f1f623152624c39318913ec60d88c2518623f3c1f983f51316248a62ac92710c6258c0858c549d3f06b474f4be183ea3ec43808be11fba1c947ed4fdd977226c420d83cf11c2249c4a78f8f18993f6e5dc838f07261d943b3869d0d5e15bc7ed81ad1f3706c44708927129e218c7cd4fdb87262ee461883d51fae0b446f18c25111216b468d87a91dea1fe431584b69bc730c44708927129e378a7d8c1f51f613db626a870112c21c9418286fd1ede25b433886270e6e25bc29e8f6c9f631c047d88be1918e230445d883d1362345c1c78d1b038a1c945f04fb19f623f6607d8c069f631c0461883cf071e1c943b286af1fae04ac380872509aa0c1437e85d1071e1d9434e832b1f62183a7ebc96f125e255c7e74fb18e4a0c1438087650d561d9c2ca8f9d0d5e135437e862501f63d742f482231cc13d7600d81f713ee0d8a730ce4f1eb907d60fa88ff1cc23ab64d488e69cc307d447f8b950a0e068c07d88b08a0f2efc4b441f5972a07d42838dd7916e274e4d488b48a0f1d34730884711da211447988d111ee355c39288fb0c7a274c0d1889b0a0e23c46eb88fd0c56107c7c78c4d059e0f341598eac9f1f3dfc67a49d387aa0f3c16682d1059e0e8c0bc817d025e13cc02686e513a539862d1874d1cc2066c0d68fb102163e3c5dc8c5510820be456e4fb190be252c49188df17723e6a730c5a30e9a398408583d505a20b3c1e78c3107263e3c62acc550942128c27b4f8f87e60fd427a4e6190be252c49188df1bc70f5416882cf079e0e4c7cd41f5972a07d441e88c1116e23140858bcb034635d607d8896979704bc1ea83cf01560e441c9899883eb2f2c0d1819b035a07d407d889a83eb168c3a680fb03e931563d78797102e315439987311ea2133c29184f298ab1b74389858509e507d60fa8bb987220b3c1e641f5907234740fa84570cea378c5dc4bcb8e9a397c5e5884511e60f5416882cf1f1e0f3a5e5c0fb1d3e0f3c1c883931a3a168c3a68bcb0cce19c433a81f51a063144111863d16c229043028d751c4d07d64548c6b02161c4c26781f509e52f2e39887370dbe1b743898c551772152c0368bbf821604aa5dcc8a9114a042c3d78fb109e52e56285858f09aa284c3808961191231bc5ca8bcb177217140c1842b099239845df4fd583620f5416882cf13623e3e61983a2948f1c0c3928f8f148d3f4e34486d89fa3192458d8c8704f2291a7e7c1b107aa0b4468d89b09dd703a47754ea59d4a22a25afc68316bd3f3637a876c97770c3c5dd4bcb8a162f2a283c6410986145c2af85069f97190410f841117413f2610f868b0c7a29844d58605083201a216cc0bf05b2096a7e3c1010ade13da7a4ce271e9134b61228d2c9f8b122c5b44ea59d4a13da7e1c21304b51ae659786b906c6181420c89291c4d38ce3788e329baf2d5c6eb84289f831fc43898d009afb1c646be4fbf8ce23ef61028a929913142c6444f9b934a080c67b45079532141a69dc2091a752a36185835d151a3e6a7ddc5e70c053ee6180800c9f6f0ab41e64d838142269c6c14ab1898e2ac277dc68d1df53ed67d781309ebf136c2ca8f5e9f6719f45f94bb98eea2ee27d8c8170b093ebe02980511eed3eb61dd8340932b0c0c4ca4fab8eea23e27d4c101184d3e9e527869314b13e9634683469f4726a447f4fa1840e17d27cec4791f393e7e35b87429f3b00747624f9b96363c0a7ccc18d0a6e166a7cbc6af0ed93e565238b1b0c913e4e0be8e92986705bc619406d929601b262ecd1d16a231744fa4f91836230924fbc53713ed0a2600c8275014101b6491885f13e900a61458289005201b27c7cb2f0ec9197e32f8ca69f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x3c544898ff512f61a1c5274ff581aa35644724ff39e2a244c3be877712f62f944be4f1581aa23941e385a312ae24bc4358f150e9a008c7f94f159e2a25f27f9cd5d11213c5614788fd01aa23944ab892f10d60c7c0fd8d5d112203bc4578b05059a03cc0718f149abb0c7c0d8812b02620f3c1ea8179015600946ae432b9ac225d2147c0d51352239206ac0d51fe625ea06ac0d501f622ba06ac28f12261cac06a88fd01ea22440d183cf071e0e544be872506560db40748bb71fe93fbe24285ae9ecb1dbc5244cd78c762a3a5c0c7130a7e1cba366c3e916ce1acc36886d50ed215bc25786cd170216b21d3c305074d0ea626185171d7d0b06083812b186605c44c34197820e065c095428f86ca0a3a0b1c3050d820ea40b18f65058128ae38783ab12f9281e1828b00931f1c043b2428f81d22864503883283df0a3c15c827881ab0c0c66b83a501aa1ba456a834303de00d4069883281ab335c1b283a5060621b456d835b145609041b28ad5132a088406a898e9457335c1b28adb074a0c0c19f8467022a3fbc5154ff78efe15745674ff581fa20ca67cc67119f1335e074891301fa03ec07a8833115e22440d18211047a22440958101067e0e3c66b4fbb89ae138c7dd4ff381fa03a46df88329fe31ebc4d64f159e2a20ca7f7c0f1042220ca78ac30d047a3c547254f3d8e3e25ec392897d12ae24bc4358fe912ea3cf418f4fed86e605840b44feb96b225f27f4c7251e8218f44be86f11b3a17f2625c7290e4e38722f3c5e718953eee37b84d91f760ff27f3c97d00461c3c2ae897a9eaf1ccc7ab87309c27068c57e83d507320e5c18f8e130261207e4ab892f10d6207c45781a315fa0e641cb8b5907aa152c2a18c5d1f0d2dce2a88b72903f24bc3e2839511fa0e5c2d18b59154e0c7c242866702a617ac4ab886b03f63f9c406881f189a15341ea8463050219da7f3c92f10da21ac7c788cb0c7a2e4c7a082ec9fcb1c3c7f1cfdf1b69295652a81309fc31dec4a64fdf9a760c7a7dcc6270ba62f142f9802b1f723dda726c62b083e3932634c6ff18d118e6033863904bd3f7629286e69eeb136c27f8ac30b2a008a20ac63f0829371e1128dc689bb18dc7218d44822f137408b85049df70fb41f281d11325326e09980d319353886209840b1c41294e4fb8358933f104467986028643157428b871f0ef6267c77d867d0642286e23c801f002a00741fc83fd09d50c8628b871f0aba1dec261899f0d1e1714795858b12f2233c50d89010642358447443218a2e15743bd84c30b8a162c38f88750e8e173c0b2818701ea0df41908a53012635ea50dc5170e3e1dec2ae84c30b8a162c43a85cf030e1d1c7ba85170aba135c38f877b133e1a3c26185c50b163cac43a893d0e8e173c0b285170ef6157426185cf0b8a061c3208abb14363bfc033822f003603fa7edc6af1b593f662b78d109faf014c0d7812e89f313e42144a3583f6081451a4f6d9eda22e2726c10b1a16334472684f69f5303541ae436f86de22727a1ca7b06453d063938f429d1b1c44334872e9b63131c36b4c758e4e1bf23e2c70f16821d5463a83cc83fb3a3443d81fd135221f20fecdb103fa22343a687070c7209143e2861f0c3a222c37c869d0aee31fc3ac86dd071e3ea42794db183fa223420e8427111615dc27b8db102020e3c1ca8e6910f907f630381fd10f63a364468e8d060e3c82746c0fb10ee26b41c783951a8a21f20fece8d10ee07f429e856916b2224a0fec88d110220d44438e8d10ee07f45ac8f411e4721e414f8f229e8314fc2a2870f195a34745a88e890b4e0f520fec88d1d1a21dc44288930e3e0ddc7458ea70e9221e4447866703fa3b9e3168bbc9d1b223441a8887110a06ac74b8be5135a32b41ea8d5f1126051429e8e8b10f207f418f4e8b8e3e3a2a3e2c7070f8933263818fac99631cc439984851e82318a527c36b1d1907f6527887b040a07f44474a4f9dce224a0fec893085e168c0fd874d19621a1c7ea863d0dd61bc437b86f90bc2177c43d8605040607f47eb877d05e233243688a4f0996024c5a74fd7906e221c440883510fe393c73c8419125214ec75388830ade0ddc06588770f1626b40d48c0c9fab3c8404fc5e1013d39e62aa8e789f6334747d5c7370a8a1fc20b0c37316ce09bc0b04f9b81f621da7cbc70306822d1456f4f6d853e039c07c88a094f729ec67988d29a0f18dc37f8d069de73bcc27b4ee98a16336a53dc0e914f52ffe27984f1021e2ffa771c7530eb20abc66c4bb5847a05025d7c63d1dc52ad63818baf0ec9205e381863715691ebe0d8854916b2345c1578c311a061cdc3998ceb0b5e309423f86dd0e2205f405989f50f5e0e8c1f9881717693a7e182870517ea3a0a730c56902a606c439588c111761c7c1bb8749162e148426b814b1bde15bc2d588890a9e203c3c8871519061d5c45b838f06160d72719c4c9188a17320fbceeb145507d62f481f703e9378e3388a709ad308b410c83fc9a37359c68e88c8999f19c439b4cc183060492634c721199d3156391853a9797088c509c63d04c507be0f581ef068121960bd892c8d73074c73280228cc3107c31586108cb705bc6b441f78cb61dd44b881b1079e0e3c0fb88ff0e061ae20fbc971064a03ec0fb866111611ae647f8303182a0d0a32dc77512e206c431e822316c2) (ReplayFast.packedGroup 6 0x2f1401585f281bb037400c832b1ef6003c00b80210096011c14785b510c214042b785ab0b6f069429845b580c6006400780171bce14c607d883086bf15a41bb8e3681bb00641958f7b001e005c01080dd06be218225fc7770ecd037629e804b008e14042b78063012e27b466d87050e02100403788750b3a2a8423b84bf16822a6c3ab875910e20cb436d80dd0c12199c34385f310d112fe37486ef00c6026400c838f072a212c4de836306ce09e21afc0630032003c00b810b1bce0b04096812b106202a42d384f3130e1b942688331056603ec42189a5004a077c5ed432b81ea0a3e06a806281bb018c7b980d59352210a03ec6871409018e4238049008e202c4238047009238e443a8019001e005c383870910c201f41c783a511420354438806314e60082031c87100de0064007801701ba018c41840dd82a6168c387886110a2216c5ac87570eaa2a9c2be869f1ea5035600c8017001e035441883771e0a006400b800f1142008401189b11ef5035600c8017001e2284031802301a9018e00c806301ab2bf47bd4063808a011c28c806280fb2e8c423406f80de25bc06a891301ba1dfc03e81d510da0a3a06ec07d00de25bc06a891303aa1e0419580dd1582132443682f113260faa195c06f12de14f406a89130f0225ec03e81d505e20fac5158732851f0dac77d83e705de264a06ec07d00de14644b740d580fa03bc14783c719ea035406e838d00fa0b942da41ed8e4a1d943b381ed165e0d6c1ac831313ed07b600d831113ee0d7206ec0dd11960354472853111fa0cac06e88cb097e0d7c03e806f12de146467a897b10da3fa42da80e3062217841ad81ed06b914c606e88cb097e0d7c03e806f12de146467a897b10da0c2c2988fe90b6a0d6c1ae80e30bc207b60f6827513ee27442e485c70d921b0c2ff453199ea25ec06a88e51aae25d225fc06f12de14f42ad85511c3a12fc47e8cf512f601bc4b78c871fd512fe06a88e500de25bc2ad85511c3a0be44df89750c7a270c5b0435f81aa2394037896f10da0e3c298897d0776269c47e82f906be156c2a88e1d01aa2394037896f137e25d43ba82f30d5618f433d86d086bf01bc4b7807d03a614645ee40dd915e33d44bd807d00de25bc497886d01ba0d7c1c785190ab622444d381d3097e2f621afc07d01aa239479e8bb706bd16d603e835f81e6038c41940dd80fa01bc4b7886d189603741af85b70a32170c4be85b5072a23f41858a8717560d744e88e1d029a15447a780a08b8701bc3ba896e8b6f0e3c037896f0eea16d64be853199ea25ec49787c486bf037467a897b125e0d7c1c7875d11210d7e06e806f12de16d42db8c4b10da14c429b853306ba24f459040dd80fa01bc4b7851901ba170c3f6853106be15440e985ce8fdb01f4037896f0a320f1c436838f032628a44dc81d30b9e154470e8b7f12fa3f9c71945c381ba01bc4b78cf512f624bc43684c912ae0d7e037896f10da14c4505853706be0282298ce1d166e09cc52940dd989601f4037896f0a3233d44bd83c710da1fb429880dd0b9214f42a887331c3a36ac7f340dd976e01f4037896f0a3221b44e885c304de0d6c1ac86fb01ba24f441945318a3217342e289d1038215441378b370a620d623f6c06f12de01f428c87ed137333d44bd892f10da255e1c789a711231f144be47ed83a61fb2435ca1d07d1207e16486b480fb0354472806f12de33d44bd89b91226224403e8975103e25f43ba8b95085a0ea47e485e906160eec3818da515d63f4203ec0d511ca093467a897b01aa23944ab892f10d6361c33888cb00fa22bc334866f1d2e0c6418f82fb041226842a18b529b0f33d4398897a99eb01bc4b7877b00de25bc2ae80d511ca32f438f83751e56232c65f897493730354472831919ea035447282f911fa0e945aa80d511ca0be447e889100de25bc4368195137230545104cf580de1e044b74ce78e061c641d887730ecd32a6054843c99030e94185835a863b1024015831c8277399409d8a2095ef146c67341619a761fc20adc15b02c10ba61f683e705d2264a508c14714212b5e2aa8b1680df01bc147c28f11f901f614f80f901ce20ca037cf1512260354472806f12ae24bc435807d0efa1ddc4bd897d0e1e3a5c7f14a77874a0faa4a2ca35062d01f678a891300fa251445749678cce3b9a4a2cf1512260bc406a88e51ab21b344bd47a785e21ddc5e6870315ae39941538e4a8d9b0dac6c345a580b6367a169c23d1f8501be7f988af01de01ba03ec86d00f901be78a891312ea3fcc4578af712f603544728957125e21ac53b853f00de199c34588cb1f1e3ec2037cf1512263fcc457897515ee25ec44880d511ca0da453b8fe912ae24bc435806f0eee25f43878aa71c1633d4465838f053e32a407c883280df3c5448989751fe622bc57b897b112229dc29f85450a7a03544728e9712ae24bc436886b0d9a25f43878aa719ea0e3c70588cb18c632043228647032a2d9c6d78c7f055615ec2d2896711ba25146bb87b30f4e1f543c9806f00a60b4c05a4cf58e1e14fc2a2853d12ea03544728957125e21ac5398b410eaa259c2d3864511ba1fc44a28d7719e91b364578f1512260eac78a891310da1b3253bcf15122621b45ac87330e6e25f451586670eee0da4366ca770d992bde2b486870efa2bda7f9c9751fe6)) (q (ReplayFast.packedGroup 6 0x3c414812707fa0ffc19e8b4710d603ec38088bd004220c46f3883a8a6314c41e389e901f620c40d183cf02560e3c1ca81011e0622f2298c00f11ae1f7c01d83ef07f226e441d8531109e2d6429e8ee91aba0082298c8d7137220ec4cd80211fe214c24dcc9b9109e1f7c01d83ef16b22a9c24280fb1062068c4f18d03025604c41e782af021202ac62e89989373003c1ff84690fbe00ec1f783f908e611d41fd8aa717be199c5ac88bd0a7a286c6ae831f004207ec28b8603103220bc4dc89d090d7003c441886b10520ff41ff8725140a20c407f81a31d062d1c38088bd177e20ea505c3711979281600780fb109e27ae1fe83ff13d521ae414886b11420bdc50280fb0632213a502c3fb0dde220c644883b106203fc0d18bbf18ad21ae414800f0ef21bd43778305075603fc3b381cf06d2164c43549f78b4614645198a1a93d3003c42788a107fa0ffc3ef803b07de27a4709882913d72d1c4d488bc93d320c44a689e90ef600824f4c8a10fbe00ec1f78d5c898f19042638d2293a316d429c8245074d26e631685a30fbe0fbc20f8b110ba6377c30686a30d3e26e457e8831197e208c7c188d70e1e2a9c399866f1e621fca4dcc03b07de1d4427886e509a2344c68f4123824614124cdc00f07f60ff42858d491052168c23a8d8b0a7a28cc5ac88d693230df41f6498f8e1e382a40fc6b307661da2303c607103d25f63038f1680df3f6c03741fd83fa01ba4bdcc6900dd18e631c806e89bb13740374817902e01ba4bacd0700dd25be74f806e92c334b4037495d9f4e01ba4abc6071d4925564f5806e925f2b1403740e581ca01ba48ecc2700dd244e6e0806e91fb351403748f59bb601ba472ceaf00dd232e5fa806e915f295c03740df8c0e037a3e9c7d300dd229e6b9806e91233a14037487593d201ba438cd8d00dd21b6721806e90d339bc0374861933601ba42dce5900dd215e734806e90a7390403748519c3e01ba425ce5300dd18ce319806e900f201c037440f881e01ba423ca5d00dd210e4aa806e907f25740374837923a01ba419c8f500dd202e53f806e8fdb229c03742bd8c0e0af23bfcaf300dd1c2e557806e8e0f2acc037470594b201ba37fcbc900dd1b0e699806e8d6b2bfc03746b19a8201ba357cc2d00dd1aa6695806e8cc7292c037463796ae01ba31acc7b00dd18c6609806e8c5f319c037462398ca01ba30fcbc300dd18765c1806e8c372ce40374619959a01ba30bca4500dd090e121806e8c13185c037423f847e01ba124c24900dd109e213806e8bcb1ac403745e38d5201ba2eec5e500dd0916122806e8b871bfc03745b78e0a01ba2dac63700dd14e6383806e8a1318c403744e58c6a01ba23cc60710a5092e303824a885b188c037442b8c3a01ba1e2c61b00dd0e9e30f806e87431864037428f8d5e01ba0a8c5e300dd03762ee806e81ab181c21640998c0e1ad204bc6070855023e4c8806e80c718bc037404b8c0e1c2a024c3ab0e4a263a023c30506ca285a022c2f10da900661788b9c802f0b8c1f4400f851e003c07a8836801f0114031804710c2042c0078019002e03ec41881a30255011606a884b008a21c43bf837d0aba32f2022c84b0096011c43080630032035407a8f7b0216168c02286df0e1e14ac589833102fa0acc2c283a10fba206a022c019008a012400780170e62170c024808e8097011c4308063003203d47bd810b009213cc36e804b06f21cc441f808f8ce23854434404b81f6012c00b80190132025c0248045060a0eac1d3404b811e026404b80d50092011400c801710ea1c3c1828a670ea60d9434e804b02a20d6c07d80dc82a3025c00b853901f60542025c09900320d641ae86630e5211e413c8781097a1a4417586d4808f023c06a804b008e005c07d84d50a16258428086e90e0215bc4fb83c510963fdc4388a6706ca26f21e2c0d50132025c28584d512c21c0443a801701f6012c023850113ee15bc0318325078e320c1e2870f1b2e21c21d3c3a701bb28345cf827881ab018c06a80f500c6139417c88430032003c00b80211ef60374025860910c220a4380804709aa14242b782f7106615bc00c800f002e0dc42da88a1036216ac29e8e368b6b285c70c89f681bb018c272830105fe1b7c304886100323dec06e800f002e00842db8e030eae0e7419385b517b604b4028850d10ad16de03184e505f2210c304886100323dec06e800f002e008402580470ade15ec26a850d0a12215c382806f0b6e018c18082ff0dbe00640078017025604c4193805100a61d543518bda89cb139418c884289cb1fb400c8017001e2284405860910c2037428688570d863dec010885109ca211a428c019001e005c07d837110623fc4438484789aa006400780170042025c025804710da01bc423806310a2216c3808875072a3ed2436c4d50032003c00b8021012e012c0238705108f14242b7859d1c6e20ce4388ceb0a61202e06e84e50c1221843618019001e005c3f688a1079e018c192804b0032003c00b839510521c943808f5e8fdb025c04787ed01f6076a3f6c01900c63dec1b2860910c2037428688570d860124022885110b604c417883e304c20e3c31b8faf00dd1b0e00c8f7b00c603540078017003216dc010460980c600647bd800f002e00846f3883101f603522e1ca0d104516d60d78ece8657) (q (ReplayFast.packedGroup 6 0x22341738a61057a016c0308021053e09c43e082a492830af447c821f0c7a26ea47cc96d078e218c4468023057a0b9c5778927128226a447c830b0776332404e88fd04622c444b14aef878e218c4468023057a07ec107821d00422e7c4a7c1150c91249e3208d42844f0c3c113486390c6231e07c82bd053e039c0104863980e218c4a7812b057a09ec1ea83cf055e05e47c347a195d60e3c57e42bd8f422234577890f124e238418282bd190e031c39588c712e6170c7d685e8918f0af42da8c87124e23843d08c7b12da03741118acb18ca373215ecc87124e2384063872b15de243c3d0888d118e0af44b68a4312e617a41818cc8857b249c4708aef018e1cac111863d16c22bfc4b9878318c2199c30282bd0822105c26580930132395a57fc63d124e23841118c870f422234577890f018e1cac2f4830315fe33b2643c92711c2231c0638c8712e6290c4b6863d1e8e36745454c87818e2bbc487892711c21e84446872b1e8e08f42f44c7b818e290c4634c69872a1f12633c5391bb1312e3bb8e09189607b2632c63b147126de108823f0b6a26da630caa7018d2bbe577892711c2084456a49758bba08fc4ba4bd989fe1da404b828e95df249c5ec47a1924e3ae2204c2f115dd0c762a58f8c800715f43158d1d154e19d43f887e51ea21eec3d08581083e0c740888003081239fa18ec41f19a213d435186e5172e0c7454f4c5d92c2216c03384289897297c48f4927818e231c4938d5712d92d1612282f1168a28a426e49278c7a231c063894f124e218c6254c578c7a19ec2ef8b8516c217f426c821315e5312e74b8319063e1b7c17d81fb04061cc43ca8b610cce3d6c7a84c4185020c7a616c2b70d4d2b060338ac1042608940718a2c948b17841ff470b85e21ddc6c2870a9263170c147876485270b6c5228293028e2ca21c4c38912612dfe5bf81bf837e0d5a613c427022d304e34386b497eb0a3c3b14bdf82160e546858c950666107434e82310c162f762da842a92e3143430b40c792e2031c4708dbf018e2f667a388e0818f031c4b88bd91c912f6e2868cda97b3243c5e4c77d0d9b0bc43664a33946638925d8c4110d5d214e38d81510bc61992421c539048a214c26c884297471a046ea4b378b6a1df4178867d0bc61b42599c3e30e7e0faa563ca6f028527763be8b32834304c409681a1162922ae2ee8539061a1bf21afc3810efa1a3c5fd8f630e8909563818dac818f0f1c4b88255166e231c06388ab06be25cc011888d158e2ec438f89dc958f199c3438d1512d9031e59b88c7078e2b1c011874d018e25b41028627174628cc7b28bc38cce2ef25d1c3c700461d34063896d166e231c102876f0e3e1aac5d183bb173d2e8e3b28703173f269447c4ac7966e231c5cf80c7197e25b2063cc2b12e61a1c31e8d7d1c3628cc56386ab1baa031a5cfc88d10c6249c4a78e12966f0f1c34782e7173e22ac7868375095a1dbc51985650aaa008c760888d043a083c57e8021071e2cda5cfc68f0ad212b212ac971078e09543478ba312e6008c0fe8863124e253c7098b9f11552e8e3b78719179109565d183c717863d944b9802303fa2ec412a4bc397460f1c4318927129e28cc2b4871b11562f0c3b78bc98b862e725d8c863124e253c709837711552e8e1e38863124e253c33386870d1a31844b68ba311562ec45e1c9730046384c0fe4bb1918e081438e876f0d621aa452b89a710d23b9c4a04ba38d1a318426b867d146625341bb814b1d0e1dbc79c88cb0b6e26f40c9859e973f202c79c4b9d851e16d45ce46cb8e3e1b2a5cec765170f395c4d34b8393260d725b6c2f116d92dfe52983e5075a29ba5b6c36b15dd1e9e1d887a687b70f6c1ab8b6782320cfa5aec3e306ba051c1ab4639848a18e258fc053163d08ee188827504752d5e177876a8317006c138829f03150e1626a85b70df904ee1c28466801f003c09d415b801e056a174c00f05d11e9e00787a69673003c7dd4b29801e3fb235cc00f0d712c860078d68961f003c7104aff801e3e5a579c00f1e5125be007896e95df003c77d4adf801e360a16cc00f05b12b4e0078f6e959b003c7624ac5801e3cca560c00f1d212aee0078f269567003c7964aaf801e35ea555c00f1b152a860078efe85db003c1764a7f801e2ec2537c00f1cc9216e007885a94db003c7414a67801e2db2385c00f0e15297e0078b668cc7003c3314a5d801e323a52cc00f196d295e0078aba94a7003c5ae4929801e24a2525c00f164129160078b0e87f3003c1fc43ff801e0ffa239c00f08e528b60078a2c87fb003c1fe42db801e0b6a234c00f08d128ae0078b869453003c5774a25801e289250ec00f15bd269e00789a6942f003c536491f801e247a506c00f14bd28160078a2893ff003c569491b801e246a4c9c00f132527de00789fe8143003c05049eb8a922ca21abc00f14390d562ae8ee886a70e0c2b48a6f18821d2a14bc00f06e6122c24b8079028e2c3c4ac82a906a609bc1ab8355052e02824f4c03f15550576475815d113526e62bd8c1d0b55266e28684fe90d70cf4441886b01ea213a435c4751052003c4f54475801e0f1c19e88830e9a008c234847308ea27da19ec86b067a235a435c5311336213c09380fb10623fc4435499b8a62049c3ef803b07de3574435c86b00410cf629883c713d2) (ReplayFast.packedGroup 6 0x1df419088db06fa2a1e38d8dfa948f15743a34a338b8a173c0c381d7134702841ab81778bca1b5a0b7c16f02ed26760208d1e92e711ac7a449419ef22a3248fc3ab1895230628b8a3290d30eec52342e38c8225020c2c18505c5207e28a8c2683a307445ab461b8a2e186a3c1c777103d1e062ab8e868d73024c35c45cd8c7a2e4a043c77d010d168e2d1878283b7168c0ed456d8b4615b228fc5a30a3d132e2d184ca8b3b168c2ce459b8b46166a2cfc5a30b3d00862e680208b8f171c01045cb8b9600822e4c5c9004117162e280208b9f173c01041d383a600820ebc1d7004106f60de80208383070401041c3838600822c4c5890041154e2a980208aa3154401045c18b8200820eac1d5004116e62dc80208a17142c01045138a260082288c5110041147628e80208b7f16fc01044c9899200822dec5bd0041131626280208987130c01045b38b6600822c8c591004116ee2dd80208b27164c010458d8b1a00822c5c58b0041163e2c78020897b12f4010455b8ab600822b0c56100411dd63ba80208abf157c01041c9839200820e6c1cd0041158e2b180208b6316c4010477b8f02008228cc519004115762ae80208ef31dec01046a98ef200820e7c1cf0041145e28b80208093247c0e7877714be207c3928d850dde0da40e58b830d6601247cc40878ede1dec04346638946129438687190ea6257a31ac01f003a00543ef4321806e24ec19086350046021c33186b10ede21a44d346638d620efc52b463585e20c8401080371276008c3318a8712bd10261b5877d0811103e18588fc8643008c01b893b09ca128c25083210d52242447c8c1b11e61c3436e8539048a13c44a5830b084e14441d386351586212c0a887df081e2b32354c6a9006e24ec0118b448d5326a4479461b8de61c6c38e8a32874f16dc21383a6864300dc190893a86ab087c35a403792e6008421780230b6a00dc4af828f0eea26741aa84290c3610ac37882430d5202821aac775172900de4b980210046128c25083151f16230448488f911e6306c67786dd071e13c44a5830b0952247408f8fe106aa00dc07f48c1804625cc0108f8b0946128424f8b371346254c316843908020d541af894b118213c410286e50635268e4d18f811c4d25ce2d189730e9a021c1788a879f1633bc612877d071e06541b583e8947f128424f843892e7257c18c8023051e128c25086e505f213c4479894b048a25845a584fd1c71253e07788a4921f13c430ac6e11121008e75e80228753146c56040238046254c3138890804718f425284a11122185431582311276253c3a68f8b0752243c4a0802287530c544b983a9010d25ce343896d8efa293a4a7c63d062a253c48783a8929f00844a788871f2224244af88870042258e251849f0b5a06540d2891f1149253e31e806719e6097a4a0c2f11679243e31e851d158123e61ca8cee875323e420883a90a2e156c66d80d491f310441d48ab901aa23745d48b7291231284252860c8f67227c23b846d11763dac14f8af50cfe38141f746858b5e16ac0598c8c8a63359c7d5445f896215142d741459c221d1c3428e2c810f021c0a289150042008c484887f122e212448181fd113a15a418f871f06ee3a2c75388b9040a24420fece971972069418c8131063e26a436f82fb004a07f44f4857714f234a470187da83fb30cc6bf4145804205140d88c31184a07f449b8d5c83fb07f401081450362309465689b107aa3a5c157839508be227c7548cb909da04c4055811288bf0084463814483fb00840a2808703fa0b5e49988c683fb05140fe8937118e00820fec021028a07f44d8838f072a231c75488ed09aa1c2438f83771a6a0c2c4488e011f3907f62b48021028a054c04381fd1d160084730814483fb06c46128c31195a26c41ea82af072a0b4478387ab0f96200c46383f300160fdc22a845f046e153c30a87510b5505160438023112622540fe871f028a21dc2b483771d161d2475388790cce34544474145804600844408835110e2254043889303fa06ac6af8e97135a2c146568145055e14f42a38e8b10f20b444fa879319b21a7c2ec831f18fe080c3d940878046021c16b8531112a3c8c44388351102008447c8b5907aa14fc2a285a703662d0468e8cf091f3221c41a8881004223865ac853f0a8a32b45a8453180420b5c0d883d5059a021c4708937154e199c620815311763dac14f80e71c0a14c2470c02105ae231e0d88c251862357232dc4ef0dcd0b5e043891712120084481870f1092382c7b6416182c2318a043c0230042356444e889f004221dc45288391ab9020e09789e9010e020c32d83cf05ad223600d801301fd0b6e1b382db054104e653782410272288215ecab11df221a2063c27b06f207da010c021121e0af406388e10587086c56a40c78042243c15e8367118e0b0c72483a50616031c17181db014228343748a8685c7060c0c08a3e818f008448782bd06ce0b8c1d283e50172031c3bb8972818f031c15e8021121e0b8c553866719e60aa2161c021121e0af41b382e305860f8a431c5b7084e3382161c021121e0e9472442a5843e1a2c31e82a305861b42010c863111a3ae44a082bd11f21a2c31e821f17420f1c431888d00460b9c010801b0efe253c23c824b05460a9404983730f81008615e88f9043e18f45d0868b10c6)))) (q (q (ReplayFast.packedGroup 6 0x1bf25abc1d705ea0fa25a8c5c317e908862db84d504411f8e20385318fca18d202bc7e300ad06de3c58612815302a40db4023804614c25a5c0231f8107f601181fc91c3008c470416180460582001c0230005068601181a0968b008c7ab4b3d8046384a58ac0231f712bfe0118fe4931f008c4c74af180463572566c0231f612b0e0118cb09583008c7714a8f8046302a546c0231ee128fe0118fce942f008c7a849a180462682504c0231b1d28060118f5493ff008c7a649f580463e224e6c0231eed26d60118cf09333008c772497b804631324b1c0231ca11ef601187bc81ef008c07b495f80462d424adc0231331055e011815692a7008c75d41138046044a4a7c0231b6d252e0118cd89277008c6364811804620423edc0230fb5243e0118e98836b008c0da4909804637da47cc0231b691eb601187ac91b7008c67d48c180463602457c0231a0122460118cf68f47008c3d148878046324a43ac02317211e36011878c836f008c0db4805804630323fbc02318691fce01189f48fe3008c63147df80461fca232c02308c91e1e01187868f23008c3c847ab804620123d4c0230fed1e5e01187968f27008c3d5408d80460232331c0230f5118d601187f08c27008c3c9420d8046083229ac02316290e8e01183a289f3008c4e644a5897a173a251c8f5048a2bc421444a1848a21d224fc56f1a6e234223ac21901d211a222ecbe9003a007c00a84748887054c07f440d96fe294a194c6e306521842205c6e306521982190c5330a69094e31e89b48117088c50440858386028203ec4c503ae0082036c4c3004100de4ff85c48047008c443806d006d008e190895f00463e444b1890880db008c03e895b0a92253a01bcc590047008c190877512bd008e03e806d010a236c01b80231276130c045861d115d022e03e840a810b01b4045895300fa0214312862d0c4e24ec26182530bc61b5c205ca570b2622ba129c2530986145c036840d0dae295c16f858d08162c3c228440d84a6130c28b806d0bca102c2288b0f0a5a14cc2c68ab31555102e28b806d00ca110c0508453030e18d42ad85ce84a7130c28b806d1c7e1124227840b04a617942f180a10b1a18d2129c6d704a610aa044c4c30a2e162421386ff161e1122042c06d010a163c190895e810b01b4045895300fa128c250894b010a146428b84f9110e198c49d40859296022c4a980851276022424f408580da022c4a984c30642257c2c9808514ae1872045c06d081a022c49d440d8a2e104431d8ab908a618d42ad8a010819114e296853309d50c8603e8f8a811718f401b88db044610bc25284a101fa03d40748ced0fbe08c411f862b0c2501b619088f300da022c49d803711b6114c31a84d70aa217242e28aab15b218f45e586c71515114e036807d08a622ba22dc22316c1114e33d86ab0ed218f45c3408b80da0c8447984c3082218ec2e28ab90aa218d2036c06d12a6022631380858ba62242036c07d064223cc03684e50986171401085510c6a2da42f18a250ed222ba036c93b12a60c84479845d08b6114c0458089010a230403685b70f720c84479807d0aa218d463788ae91e712f42ad85c491830c84316849e8c37132450b449f806e236c03e84a30942127c2788f8b0872133430d895e864301f425184a10a16146428b894b110e24ec214832112a6198e33184f71f16042c4af896111e5198e316866286430c8403e8637115f3e2c4af461b8802186a452c2230c31142628480dd151d186e27580fd01d2156c2a887df0c6a0c1c4bd4221884e266a070c5c9018a171203ec0e10aba01f2078c7010b1e31ba03ec0e100fa22942c48c2301e2088426a8cdb0802186c49d862b147d186e460861b0cfa1d0a452c0e1184603c4546807d0442008c46d85c90b8a031426180970a02060c07d874181ea0762078c0e10a1601f2070c0e11586221a070c2210046236c3a089091be6038407887de8e83088401188db184a3e440d5888701da229203ec2210046236c22e845b08a6022c04480850e821894315862712763144208807c8e83252c110866389461284487461589861b62190c62b094618542384221864224ec01b88db044203d44434221864224ec01b88db0cc6049c110895f0b861c643b7828f115e2e743b187410d1a19f431a84d70b2a162c28f89248cc708844af87190cc638443a287470aaa19f431a466384421dbc4af4221864224ec01b88db06e20c8449d8663044200dc19188da8cc700dc18288da84430c8449d88f90c5a07ec01b88db044208443ef83090cc6306c67786db071e17d447e866706e223cc3a283950efa242247cc45d08b6114c0458089010a3144190893b006e22bc46d432191f20c8446d48f991f2139456048f9951a24242e1853912be23e44794ac19582252c5668a8d1212128c25080fd01d203d423a8887060e17747c8861b1d921bf2560ca8d12122b0421384d501ea221c07e80e910c6212c19e43a78bba08fc1d34aef889e11342448014959b03d44af845d08b6114c0458089010a221c3b7838918d62a344848afd071e1ac2561ca8d1f222422560c51b0a2e3e444434a8d89462a3424f832111b60df43be8ac10e8e14f42d44ac18946127c38d871d0c6a16a429e8ed6951b1df419088db06fa2a34560871d0c6a158476b4ac18e8e38442a98634951b) (ReplayFast.packedGroup 6 0xc2c54283d9144e02740ad851901e633760718ccb907620647658828994b0f641ef830b0c7a0b4c13185a500c228343758601192b038c1fc487182023c644a386e1883e198437084f48fa703cc46b463391ea1f4c250863310e223f4214806105923c4a633cb3d1883278c57e89a9186b0b3c1688bff98660e8a5f1c7330c5a15143988669052634fc4574b9d82fa27125a5c50b09aa1c0461a4483890611fc21c4b29863e2bde68e820313412bd60e981c1014124b6033813715ee03543e9416182c20c7a1fec4d907f9131626280a0921f0b44167861282c3058414a46c1855a256a305c0af12b512463c5890e8587145c26185ce836b06d443b810b0586226441c892d073a0e6c1938ca501510b0e24888b1036a21dc085889f05860e546858c950666182c3e242c3860a0dbc36082c3112e12444a5ca4311610b0e161889c8d832c04456449186e21242259c77d148d1246193855d0ef232f20dac9a9113206d46df86c101c63bba0dac8b1135222640938327036a22740ea877b113a0dbc6ff41b58e1e20e444f83950f8a27bc1e787550d4605bc05781b48847130c3674327935200120e3cf2310ed001600281c6814f10c42d4400588460c9c002839501d22f940534423800a0e541b7842301f603a47788ad4884700141ca80fb11390dbe1b2836e838f0c9c4738005072a234c5f2889906d20c9c473800517ca22641ca838f0846071c5df887a838f234c0e38e06884700141ca88d3071e0654703441b8a7a199c5d243278aee00141c78395083612cc1938af51652252c6b885b5084612424a5c37106ea234c45c8317137e07ec4a54b298aee00141c783950966102457ac87f06d61df417883e9032a36524a5c91115061ad23f7c0d71f511e6657a85aa8bb7153c2d544b38aee042c27b841d000a0c9c1988231083613cc36e8c7f0d3a2f7220dc0050aee106c085832709e613dc19886dd0c1631fa193c6e5064e13ca248c0870922244220dc325000a0e5420d82f90e9a13b402584b30bb61e6438f80871886315c67e45db8df20c4418987990bb62282259c4b30f3310241b5877d149e32f433e8e7889672444211c0871e1a3a3a20dc005072a1d3419284ed0096106c43d840911a5106e1b883050e3e286453640a7922a3bdc56a4005999615dc276841b1d52261c53c87591536043c36e87170e2a1a7419684f104620ad420e860b085612cc31285a9014e198c0468bff12961e643e68481087e01540028238814f15dc53c8717083613b475487590e2a261c0878a9b065a0ad436e84f10c1612cc2d482310d3a10742158625084634a421f84810fdd029605280a70b592bd605885a8884715dc53c87590dba1c5427884230fd22e7253ac77b03aa0faa4fec5770389256629e8db90ab91b2e0438f0c8ad70bc42b5877b07c915ae3bd8c40815304ac054812c86f71e445f142db81d23cd214bc8d106f6226a149cd550cd20c5c69e8cdd169509ce3bd89fc82b70914633402d853e00b4236847704e62bd44148079043a0b6a016c367052e0a4c0ad802d1bba1ca40a58b2900ea01e45258b82805b0a7c03d81690292051c414803512b200b4154826f091a03240504297852e0f1c0b38d00852f052c6ee829f02920a5c41441458e3e05143a241238df60c2409145598ab2021c68345598ab219f436541c98986072428e85ce8ab329d42ac856a9a3f1cac4bf893710e6355c68f8d23863e058633786691a063a5c0b04d1f852a25fa30fc5e50c3d344e03389489a0f2dd44744d01922e2ca42ab85671bb904ee1d2813b15b533ee030885a908714e4122884310e2063c52b4cf78e221cc4323c6470c8a31ea67ac7330e221a1262fc69d18f52c2620f804d16112dd662f8b7501ea225407e80e9067a03ec4598cf183462bf41c78c15144d2dd6678891694cf1c245148b7514cd317e62f8cf186ca03a450c80fd1051317e48b80fb194622cc4678cf118be25fa678cd990d81317e48080f5112a068c1ea8c4917720b444398797126e34746818a1708de317a5cdcb9b025533be610897e99b31904261845094c7090c5314cb18ce619ac6584cc78b6a09143614cb7856a2f82658c1ff13410ce63d58338805700ac18f4c93840632d2647c55d0e853226186830f10511f4e31981150fa5321e52b86d498f718ac6634c6d839a0282635c5fd09121b3a631c5450a7e254a03ec51100f931861118ad498b3162c5a84c518446367435a4441851e18dc03184410e0902161b2891e80fb130c2c7807d0f0602140104c4d83f62a8254cc6411531312e32082f116d127361c780a3139923be10384050bed0f9e20f86270ba619c42f987311ace1b7438988db021b043427a41ef860a0f941f3835711de0604393835915aa28640f74c419452075c52949bb87ca0f9c0e183568437086c12285b513750f0e1e185930ecd30d62c784fe984f0a3c4304c25940a1b52611c1c303ae028260dc3910fe530363b78a46981719043684c078ce22f125fac4c3089d2f2e26480208c2b190430a4ba98e02163c3b34ba180ca09725cfca570dad0ba61b382e907ca075c4c944a18a7212825cec8270d492e5624286450fe12e4e26189a38ef6075c0e189a297232d847184b8789ae15444c04b7f8822237455c899b8ab615446ee408989aa16dc213899b09ca02225b9c3030a72)) (q (ReplayFast.packedGroup 6 0x2846e5805b066e238c42580f301c6213c0a18119176a22d41868e4b11d2028452188e70aba08f428c86eb164610047c28259057207e20a1c84b00b6146449381430382093a425c0f301c6213c18681dd066e238c46a8031064a01340338061026a236472588a711d2174c314841f0fae15f45fe860d08761a8c34f8403046e1cf63e787a88d731eac6874337866e00442f5805b02721ae408c81c10a322eca19bc5eb0272027419b433580ce14745fa405b866a045408c805b0c7a1ae652b809d0b4a213a02dc3350232016c05080610d72283442d46b980621ae44748577066a040427986dd0eae0c2c1c7873c80b700c435c88e9066a046408a805b06160edc39ec8fd1d96190446c405b806213b439e806700b610a446c884f1d96212a39ec24114ae098235cc335022a1c0c39e8a1d15d61ae239ec73d00620cd408c84ed18ba283603088e300620cd408a84ed01aa283446c8b1104620bcc1304a0d80c2146c02e844f109e08f4485473d8c8200c4312874d11c60cd408c8101108213b446c8c5d14ae2c4420f823119a213dc34e856f0af2283405180610d920964322873c941b1c0c50e8fcd1c950cd619a8a2701e60cda42fcdd311311ae6079884e866b0edc0798335066f038c4274335806228dc453870311d20ee405080610d72050c28d8ecb11b100c6018850f10e20cd40ca8e5f10bd0cd643880310236050c5d9806700c20cdc5708241048a2834050407190e200c4384811b0a260cd419b8ae1048209144938a23014201c4506c193012e2eb2493c06103a6050a19ac0310a2621c4384811b1766391c0e98335144521c6254803090bf00c4384811b146e003c0dc481981aa09123b5c0871299124607a88de80631dac08c830b01ea00c4077813511be08f44548cc910b6003c248890c8ed7003c4868649051a00c451383b90142018435c81430a3203bc3b588a88f4f2f944b4476b935a0e3c6a8449192d600c4491885f05ca231424883d5079e0b3416882cf07321ef44b2863d05a512460ee8319063e1b7c17e82031b4612420f9c41f03e51b8615a899c87b70ee4050426d85f61e12075c0e301d5093e14680a081d703ac4e380f511b203cc40c826d197e093c4a3426d9aae0b9445f424f8d9622fa0f5c775191d03ae07580f511b104f611e821104bd03ae075813d03d6295c08c81c10a32050a0f5c26314d6093a09ec05b027a20644a1823d197e22fc173826c81d706fc0f580eb14ae02841208261026a0a320f5c06105e6098c535826103f620641188225043a250c45f85d3178a355c3338947010e2f02075c00f120e03ac4a181eb197e22fc12b8819047a09b6107825a84af016c5c541eb859a0b9c58288bf114608146ab8317079a251c17b838f142103ae0078907013a20642d282cd160a03ac45141bf8c4a18ac3138943013a038c3b5413d80b609b404ec23d05a6295c08c83b9067d003e00781350279003e12b81bf001e00d404e41bf801e07ac5358357075e2d9a04ec3db037e14640ad87a7013906fe1ed80e302b604dc50f8a6f037e3534080835714d6098440c883b04621b821edc15b026e03540718a1f14de146c02e8d4d145a0d5c53542578c820f6c0718927141a095c3d3882884af056c007820f042608443d388cf12f223a4438800f04ae0e94513813307d5283649380e302b6025c6ad83db001e283441d820f042623144b28a43081225a2506c74d01c6056c04b8d5b001e095c50681d50a3235340778a7708e616840ea8a750ef62f2c5144a7783aa003c12b820f14ea1dec51484c9147b12642e74a0d9d96056a493c035001d21c63be8fbf12fd1b266388cb719a10f6e00780e30d92206411283da8d93003c10983db801e250c3d38949006a038c40c820f117e290c2048946849f00d440c41bf94422b1a09ec00f049e0184514833e8063038c079883a801f00c400782f114ed04e631e88e280e3019c28e8142806306fc09c400f8616003c09e824114de0f6c01880710eee25aa1edc11b1cce299a038c031001e04f41208a6f047a0c2c03883db022a1b243b5c0f310311b26007813d04820c2c537803100e20f6c08c8357124d0f6e5428d13028501c6018815b001e04f41208a6f047a08c418586e102022a145d980e3105100c60ad813d046200c40388101023204d41ab82630c4a0f6c1efc41f18e10f6e09e824100e204640508115006208f40ad80f309da03541fc84c7103101c6007813d048229bc11e81431766019c038826d81c62062038c0710063003c09e824114de08f4185803102862ecc0308a671db100c609e824114de08f408a8119023604d41ab80a11076098c01886c9147904f6185815b024e0f6c12d8ae104b2019c02d80611c9628a4506833f0dd6045408c80a1027a0f7c3b5883b03f209b44628a430c7a25923b5c15b06160f6c12d825900ce016c0308e4b14522834375833f022a04640508127027a0f7c038881903f209b445f8a43138d01c6038815a87bf08ec414413d878e33bc09e877d1e3104f6038877d128d01c6765877a801f01c400783a51c0d027604b8d5b19b901c61ef892706160f6404e83df02b6003c0938ca51a02045408c813d04b2098c1188241047a29d40508bcd0efa1b243b58ccb00e201cc4388d2b1a5a250c4a48a43117d34b65888ecb12f134ae75a896a9a03) (q (ReplayFast.packedGroup 6 0x15bc160c10b1a2106de02488b7117620f42e187010c562314085841f1a1a08cc11a82c109ea04b454f84d100a206da423c049116e03d44e94817810e32ca3b9c049135222da3b5c28f0ed91c1e2a88be68d9b1c042c7877518de0a3c4798e6317cd19163ba828f0b6a1da4383858f0851187672688c487c31c443898634857f0d5c5c4408b916a022c5bb413b8ef626ea02ccc8106160f8452f82bf0275012602c8049116a120e1b288468093120c02445978b6a1b5a241c3a500b1012602488cd010e1b3402c40498092233c02c8315078e165c0078a0f09ba187445f862b0c8a231420f84831d962ff42f5877b04620042322c0590e121914358cdcb0859191602c8d59126a225a30ec059078e283c26e800f10f2199c32086451ab2225c30e88c50e1224d2322c77b0c291876333870f18fe15dc34e86450d461b4c25785a90b5a121429f81af183a314a241c8bb083e191c24187f10afa3cba2cbc049154e233a266c6890c050c361868de4822b1dcc1b58e108093045402440bf8eee1e0c61185ca809301643588be70c3a2324392870300b20ec43bb87670ade24c4344804919ae2d1c45f84cd09aa11c4462404980b2012444b877714621a743818d85076202fc46685d10b2d187602c861d10a21bc440b46b18eee1c846a9461d8e4a01642e980bf119a1ddc38183b11b0a28c434e8049112e165e6ac877712622ea4611855b0586231463d88be822b1c0c02c83b10eee1c8c3b3853709ae1c0c1d887770ece0c2c0248b471eba21a205fc0590eee0ec43a6871919ce1ac4518869d0d56045446486270ba602fc6e485950b2e199c4628c7b177a313445f40bf962e2f9c2b28742810718ec208851b130203cc55c89f709ae25cc5f34059864a22e445380bf10f20164464861d117e1dac4668083119e1c941dd8703117620f474b8fdf104e359c31689e9147a38e453b8a7f12c20a3c736842894ff174c3078d4705660f3251ec231153a09124f4ca5b0d4d020e45d883d1d2e3f7c413880d0faa359c0b0870f154e2d6457f866f0a9a148c29287531c062d04352897b100a174c23883d51aee02ac37382fb01051dae05f8879114e016446488b9064a1daa3c6c50b19b51876453861d119a02fc19288b910f20164464876b947a1dac45d889703463a5c57e8319063e04ac0988c3307aa0bec10489e901561e3251eca3d055e2bf4043894d112d28f638f83cd07aa0e5c0d181b1119e3a54606461d80b2232405f88791172229c19288bb107a190474b8fdf147a14e41228a770c3a0f3468b838f072e233c425c7251095187645d82cd055e26c43e284c3119e1dd430e4a778faa02fc43c830b117220f44bd83d5079e0b541c780ab1b9e0d2251ece971fbe209c6b3842f0c4e174c015820904021e243e48a3d0c1e1a7452d897b0d4e0f545538aff059a199c26186d294b70adc15883cc947b08dc1598fb684bf183412f861087b71e2430686110f92097e15a823680b322e445380bf10f2016412f88cd0c7a0c2c553866713660f6c3788f410bf926ce31e86ed09ae37b462b8e2687b70c2c05f8059114e20f445d88b910f22cf444b825f119a2a9c333863d01f20f6c6798a4087b71bf42f080e710450a3626a87090a161bf42f08ac484bf22ec41e8087129a2cf444b41899d2e267417d8d2080b3233c31e80590bc2084c5a384d71721016605f830b119e1c0c62b8058822b233c04386871c3637245f340598c7a1c941dd830b199236943248ca706c63e540c480d914fe295c411822500b102fe12f88c9017e24b445f40bf822a02fc11e823104be232422680310cc217440718acb1045045612f863d119102fe12f88c90c7a097c46480bf0dd62b2c4d9828d023204540508823042608ea146c28d07b60cfa05fc2271732018405f8a5b044a208a226c53900c609141138b990fda02fa12fca3d117e097c29c824509ca26cc5cc425f947a22fc033803109da229c31380d50a3629dc320825e80570c5c69e8bbd05f60bf40158eaa84bf097c22681fb1a9d29de071803109da035411e88230c82017251ec8a7006218b41858325117628f437182fb05fa377c3708539048a2e640c78cfa8dc32c443708c7a947b0c644534a2395fa35d24f9c6f309aa1bb418180f513e629b250fc7190ede38dc56b8744942315bc2bb855d0a2e1de4506c4c30b890e9e27283a69323178463248a79172229c43c88b5108e3da407e80e919e20cf2423ca19108d249e3ba8ba8924b130c28b88a501aa3afa453c0f51169212e3ba893082a3054463a484781d203f44114807883e3cc427a84710f56042468747f58aaa1c7426b89248ebb155455e46078aba24922d0c0cf02161fd224cc77d1321119e228850d01a910b63bd8c2307d50cde08f850b13d90cd618583671bb2060e23389bc80371dec31e84c90dae1b64329860680230cfc1f58cc103ae060c008801b045e09645508068849f062429d41d38c820cd20b3c4290859050e2008e708193074c03080c9147a059c2e7405b866e238c02d803109da146407980e301de213c4258143023204cc5da88b5049e132424c8aeb0e0623a452188e70aba1de42e744998992146417980c9093228f403f85c708d61d742d042b983f63b52127c143023203cc071884f047a00c427680a1049e14e42ee88470592201a127c1430232) (ReplayFast.packedGroup 6 0x23da366c3570da118765668731196a1b7c2cdc203062d13360de8c6c89071a1c38f848304921d0a241c6870e7e120c0fd89a50446234a262ce550995120e38f87431a3233f2124c08706e2234a0b3c5dd049214e43178166855b084c4c8405980b20e941858b5c800b234400288de833b0ddc0ce42898e120c320cec19d0e3e1df44f8419d81f6234c2b480871979041e0ce839d020d07262a48b0c801b1dcc45a800d090622e20dbc4c30c96237431d8b68831b0d940f741738a6e06342cd4161984617242e78593098903c65078c0a81af1df42ae8b930585022e23b8b1681071c3c55386690cde0c5c5ac8d3f0bda3f7431a404b89aa16dc57440498eea0722006c1b7009605cc4668049116e22ec41e88971a06346c00688cf072a1c3c4f78b590f8a0f3c6d1854b015e06643f9400d809222dc0b988cd001a20f444b87250e02020c45f808b135a142c366858f012e2762045c38f07260e44493854910462c12041c173119a225c0258d1b1a06003445d842f010615240d585af0e6e0f5423f80b3151d020e28684c30eea163c04588f30e0e1712006c8c5009222dc04186f30e4e1c9439488cf17ce0c9c2ad800d117e2c3c28b84ea8107225c4628083117e20f402488b7009623240b988cd11760f1c06b853d0a92152c2a18517098603c41ca83930722233c3ba82c30b8a061c68d81610fe622d4051874081e305cc46685490986145c29e83cf032a0b0c2e387750ade2d0446740d7918a020c45f8173119a20f402488b70096232445d80d701e20f341e78afd015e066443c895b055a03d431088b481e3012445b8173119a0e3c1ca88cf0eea24c42f480d503a621e206bc1ab1b4e26b41ea866f01ad020e0b988cd009222dc45d883d010615240d58b05135a117c06bc39119e9020e0b988cd0096232441e88bb02c222d406b88cf01e20e3c511808281af035c423887881e3012445b877512623934041c0f510f1012e02488b70106211c43c804b117e06dc44b8afd071e0e5446787250eea2ea430e89308097012445b8289108e21e402488b70096068c46e8bbf1189022e3ba80f080971044041804b0ab62f9c55b804b0106156c33d8be6810705cc4668049116e211c43c89b1072a1332025c173119a012445b847710d2022c33387310e6e1b7429e85490096225c45f8781010623742b78879178e2312045c8690a4211dc2f58173119a22ec04588bf009614f42ab87330e6e225c38881ab08be1fc2045c5eb009222dc31d84110c0a07ec4d2808a90d311dc2a8804b117e192e28b8b868b0b1934325457b87260cba0f4c2f9164a18840bc87930c261f443c48d3b03d105fe34f87f282e716143bc8087116a012445b876f119e0e5407d89ad112d041e08381730af605fa428c407004e04c22c2c71f009222dc2c28b170aaa21443a34585809222dc2c288cf072a253444b871f135a323a411cdb912b5161602488b710a2287a155ca25004107d61e7819505850146316832717ee0e6c2b987550c6a0ad435187e91c2e0cb421282ff0f16236c028843a832f3a34397866f0f5100364238879032e012445b88c5021604b40cb88c5001a233402588c903ea19bc33488a7108e0aac43c44cd8bd2233a155c051009222dc085883d01f603f4074812b112e208c0d181dd1172221c5b289b6832f0034466804b119207d43378669114e012445b884710f210bc45d883d09aa142c3c68aab0f7212240ee80fb112e065c15588b915fa0e440d18d03189e1fca155c77b0b9e0654611812b02620aac249c05100a614d20fac00d119a012445b884710f2012c464862d1176346c55387310dbe1b6c36e87130be61004201878d0f562314409810b162613cc0be858481af012445b83951445003602488b710a232f400680871169003602488b710a232f400688c501ae38dc46740d7809222dc1938778801b012445b884700962324428871f0e9210bc00688690f1a124c5f3400d89aa0c5402488b7108e21e4428871f0e92199c31688bb107a03ec07e80e9112e208c4b781a503ba174c549812b0656040c006404b8096035c46781f50dee136426b8be7114e2c8426641f5908e10bc27589bb118a147c4538049116e211c43c80e901fa208c41f8e4d0ede1aa40fa88b893771c9438085fb114e25861828a6c914f01246eb45fb8bc20c4437e41b7809206dc45b40d781ae012445b8289912e06de07d89d281af211c43c80d7009222dc45388b9072a2bf206bc049116e26a450388b48097012445b884710f210bc20c8e2701ae233c0db86ef0dd217ec02585b700c6231421480e5064e0e3c1ca88b90ef6229c0a7835d06b62d5c411814d0511229e02488b706ca274a025c049119a1bbc0258049108e21e4467842f10d2229c0d281b1112e22e43c083690ade383470048a7809222dc467870f0a42117c45388970f0215bc5a08e030ea616b41ce869f096a314a453cbe5119d21a626b850b0b1228ac4f38bd08bf706dc3748049116e214475341b789ae106402488b7149606dc466871f0dfa17ec3a4885193523b1a0dbc41909ae035c4678a4b0a4217ac45d870f1e821bf42f0892917a215bc3998731172a1d4a06bc4d70832100442388790e46139c0db88510dfa0bdc06b8823060e0c6445a485189ae012445b884710f210bc06e85e1012e208c67084df118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d458882310ba6107c3068023178a301c33383890eea1de44bf828711fd0e261c7869d050a23fc55a8b75050f1d443eb42858e3e323a13ec5d3016a00a4588862d040a269418b8a2f07aa0bec1f882d11045079e05a862d083e174c306869d00522c4401188d504fa0f5416682d1104607fc5e28c070cce079c2ae87790e861b5425e8c3684fb008c1e782850eea02d4316841f0ba6183434e80291622008c13e81e70aba1c6452486671f7a2f142f98f0103fe10041438e4d079e21ec1c7851916461d92143c41f0c1a1a7411888d110462ad40518a1c84fb107c31685d30c1a1a7478e8fbf0ce229c40ff825507ce23420f3c5d31266239c10289a5062e0bf417d86e0816b008c2e9862d085e3c7401483d5079e0b4405a81e7124609f44b58a4312d21de44a6871f050e22a459e88de84fb0e3c011862d04f61dd4392827d0e061c1c6b088df050e17a44b4428786e2291a13ec7750ba61d9c3b2858b0d3a1aac715860f046209f43468c8e84fb09ec4b48fbf0bd2328446f41e7804610bc04b8b4b03cd09ae28589d883cf008c217828504d62dd44748d6503cd09ae011842f1486079e04b850b03ce09f43bc826a83cf1ba40f3427d89aa142c2f5860704d723fc38481e7982a27b205ac09703ce09f41c780b504d623dc6b0849084d7144c380858f09fe1bcc49340b5850a078c4808805148609ac05a42859ac20e54683427d871e21f444581e5072a135444a87010b1e1dd45ec41e7871e0c940f180711116079438489d90b1e079c44a887b100a09ae1028d3083cf2bac79041e58a16222a0f1c8ed00e22202068c66b0ce61eaa014c62d11dd008e0118029135903362e9862d1e3a184c3e5879710361fcc3358bc503fe08dc588860f0d3e161a05ac0cd11fd00a60f182cf004606ac316828508060fc42e9802901a232b40be81750b5a10c430680b5178a19ac3d58825185902d613f8154805318b42e9828b016a00a2068c5d30c5a3c7414283f1080a078c16782d10c261f2c3c98023035607940f387971036100c3f9866b178a07fc13f82370f16211c1ca85870b5a10c4306858501a205520f2c5d30c5a3c740f182d1059e1e5c40d802303560a145fe8b110c1e10c42ba85ad0ea2161a0f1cb050045033666a887c805310c430640238c5a008c16785d31079008e142840307e2174c3168f1d00521834307843100461f2405285af051603342a7880f0f2219ac5e281ff046e02941ea8caf05a21e4a066c67114e2254c0ff8236804718b414285d30052183421984310c1e008c202840307e23c740f182870f9a1f2c3e7826b0dce07943c482fd019a09f43d4828b033e06cc309428b87a216ba13ec5d30cd609f4328426b8ba609ac26987ab019e19ac3288cbf04fb2f1413e8d1d19860e22143c62d0ba63c7414283f10806008c014860d0862078c307840503ce1b9c13587ab0cd619447de8bc504fa347468b838883c7200c0f187ab0e221c542a785af0b52067c4088bd284d714a429285a883cf0794645823683c714ac29385a8814f15cc66640298c5a0a141f884030516008c20285d31e3a00a42318575033e06cc0d880a517c21e8c3e885730e2e1d5c1e480a7040a0e22053c5d304d60a1c0f381e30dce2ff429280a68aeb0a141e780b58c5a176c23185d31e3a193c3e580b517c21d443a783950b5616b429284310dce2ff40f2825e816b18b42e98575016a16ac2d685270a4a10c437381e517f9193e41388050d4d176e6dc84b507a3148c2d640b582fa0e4c2d6843104bd02960cf81b30f2500a6316828507e2100c14585d31e3a0f44335862d0ba63c7414283f108060a2c1e8864f0d3e008c2028bc503fe02943d288030a9e36e401480b5033e176c2d540b59b723c741f887890d3e1e5c309881b0f96161c2d585a9079210c412f8c8b1e22033c2c240a59e3a1f2440988690b0e1e4c05282d1036612d469480b490d3067c657825f086216b42edc17d079d0f463d5879107a2209440782d10d4e153c71487f2851709ec2f5867114862e0468d833880470a1420183f10ba618b478e841f162218345a182b5051619c44a98bc5004607fc3e5825e851718b458885d3083e183415a8b43050a101420183f11e3a0a2c168884703be2f1433587910f52323440788110bb5211e20f860d056a2d0c78e88231312055c3c98789191613442c24823883e183415a8f1d04be26743e684d1011a1dce27a817b08e10a2e3168b110ba6107c30682b516860a14202840307e23c741e8866b0c9e2f1414581ff0ee626742688585019a13d23b9c98907aa06cc3d143d18f561e443d48825101e2044353854f07a236e44da42858ba618b42fb85f3040a0a04338866b0ce60a143b981ab0362211c3d58389083e2d0a1c4c823192e21f44f78388908f06cc0cf8f1d0f2620f63c083cc904700c43cfcf9b10f50e26449889510f621dc3b783888f030adc76947738ba618b42f985f70e830a041ea42b3856608da283c25f1cfe1e7c3e642858ce2199c31685d307e224cc2fb820511aa0a1429e8f72850b18b42e983f10bee081446a85070c5a36e433585d31e3a06ac2d785ab050a0fcc1f88ef517fa17dc15a828107a205f43a88be0850b19cc33585d30c5a1c9c21885f7050a0562393c5d31e3a2ff430682b517ee1a9c5f088250aea1eaa383c7030e02) (ReplayFast.packedGroup 6 0xa86150800c80bb16dc40f842700ce13941d3805d1459229e01888ea857f1dec2b78591057e1d5a44bc3f307ee184243cc9150e3230fc647486990ee042c4544847898618ec36c483f95ea129241ec687191d161e2a9858b0b0d179e2f3800c906f3a8c45448258ab6311a3ffc7970ffd10ae118842a9047000c43f4387870e00323eec7dd179221fa3eec003112a0eec38c876f0eca1aac3ee888f1cf232ca3eec003112a0eec3b2869d0ece01bc3ee86270ba6221430782311c72064452b8adf057b190415e81fb1741144626184e513450aae2c78ba90a220aaa39fc3d5059a1cfa40dc6270046204e102802a8fbb0eec38187dd0c56174c1858dad0d3a30ea408c41f1615200e031868918d51f76381806e8fa32e34006460b8eea163c5a8422984520032001c60b1126000c3a6880310f6021c4a68877135a0e3c1ca887d061620443ee87d1111d204638f8cbd0e8a270473c48038006182c44983710e3e03ec43b89ad071e0e544a0887c8f7719f4346845c8c171c3c001883511022cb40e380cf83ca1c3c4708b4510220f52001c003019e071a0f2c70f1b460e5c3e240cf910220d43fd889300061c3c39980cf10fa150c55381e51a46003443d8eed1329079655384850cce00343878881111e1fc45ca8fcb0e160d543058753012e222c0f28ce48c173f2c1aa8cf71109033e387839518d227bc1e78da30332182a001c7fb11261c3c41a8881000621f41ca8c8317720f3c237819912c5000e18583250ff6224c55386750cce290c4478d1d0e1e1ccc29e8835110226cc31e880310f6203c44288130a16079421488f50006107c5a0847109ee3cc41cc80cf02221eec50b481389d60c6417e82fb063e07ec1018b611eb22682407c5171301200e11180fd1e42264411e863d1b991fee38f855d0ff6223c400c77918851fee2ae8779191e1a3c0068cbf141621ea3fcc70904d51f763ee88948e7f14f439f8ede8fbb06ac41a888107aa32b41e7839706e20dd443d800d05a21ef23e8c1ab0d0e18f47ea887b010e205c1ea853d0f9b0b3457c86d88d171a2c00647a593b600323d1c55d0e911e6e2a88bee8f231de464746a180b62342328c5651ec9099e35082670ca11dce3dc84bd0266171a385c63d19d11c1e07c80e7105d0d9e2e1870a85d70bac1b383e88dc31abc59d8cb2842f085c006460d803e005400e83fa8c0f17741ff421f843e00322edc6d7174e15e6265890b012603042baca6b049514ae0ea86a907d513be2bc8e9280930c9413d872b11aa210446984ef0afe2ee402483cf0a5611bc2f48bdf11d114ae0b8816d130d11be1e682d11a3a253c3cb8d03142e11bc3d440499082235446984ef0afe012446c8d1d17720e3c1ca839311d21c943ba89310c56107c22087330e623cc433a87f30aea02c60588ca88883107c36d86dd171e1982024c8d31a3a210446a84ef0afe13b43958bb900922d6439b852b11d2199c33886750e26238c3d585750eea2664220887b01aa074a024c8d3108223542bf85170a7a176c024854b1132280447488d3108223542bf851709861dd42e78a990999176e29e85270e62199c33888e313f6280a024c53d11a62ee468e884111aa15fc3d58791101e15d44cc887b0bb61fcc4af81a713de226402488e88bb706642a64575879e0f541c9895e89df234c46a884111be2ee4277857518c615d429e85110bb62a9c474858f0b0f130c2c345db8ce2237447145878eea17122bacbb90e5623544208b590e6e14ac47486670ce219d438687130e0227ec4a98775098614442c787670042289436c44ef91a62ee446a884109de34142ba44ef9082234c46a84ef0b0e23a446f80971695161e1ca870f154e2d044f78b59079e307433a852312bd13be46c858711c6234c192827b0e56235463488e909de17a443d458791a6347446f88d5108219c431687310e6e1b6c389853d0be6100420181570f1913be46a88d318d223a446f80dd01e613ba2c2c8e30c5a23622bfcd05177215d64a985451f1914ae39988e6873f1ea43ee839e8a53380c3cc87928947128c122883689df1354392883f070a0c4c42744d38e4a2b22248c2eb001910c633e8e9c881715944ee43e786ce00321c4c99700190d4e50c835287030e04006435381d238d2143c0e7105109f64888977115a1df41a9405580a610f4058812e8053174c01485d30c5a17dc20f862d153e2c4420f862d0ba6183415a81ff0046107c2e9862d1e3a18342f98439154619cc443877313fd00f601185d30c5a0b3c13e820703fe0a042f985d30c5a3c74588841f07e2100c411803d087a27fc14384b902fa05ec78887fa807b18b42e983f11622208c20f860d007a015414383890b0a102c27a43898dca1344277878b065e0e4c3094287883e11c427b84d10f16043c3094055807a100c1f8841f110e01545e7847080ab00f43ce878b00aa041427a427d850e09f4202840307e20b3c20f85d30c5a3c743068bc5087a19ac1c4805507a22e5c4f48be1104a15fc06843d1883e11c427b84cf02121fca1c4c66b08060fc43cd879d01a22f3c2678470850f174c31685f684fb008c20184b90ff220043fd83f1059e107c2e9862d1e3a18345e289ff0cd60344353857f0e2e0e643ab40b58ba602d40148b110c5a0f54168827d03fe0a04780882284fb18b41e7827d03ce)) (q (ReplayFast.packedGroup 6 0x20e44d4889b0b06066c0b6817110ee04dc1d489568b073e3c487434f8aba205a009c34f1132160c0098679040a22b406e8063159620c40fd86b518722e441c6814e8cf30c7c44c4623885227422c1c34f11320c7c2c18623113518c636588b08c470d3c2f3c9a91131160e12281fb0b6a0b9c12d42b78a720ada294c68b0d69004e2ee834f113216d44ba88b31352226c29c89d1198e188c34e801309da10a440585290dbe1c3c4df88b110b2205c4564529913e31fc3a98a110afa280445840138b6a22741a788991352226c311869d0bba274429c89751166004c44f88391152135440589551162033c5008b590e1e148c3a942b7856e226a232c80b078703d407480fd067a3c821a7c89d113e0d4c182837111620d3c44d82b718d222cc392897514d90d3e1a9837111620c141b688cf11fa22cc1a78843148622b21d3c4d512e10d7e2728067074e207c51642b78b8616dc45981b511510a361738614850f1c0c1e1417b82f61ae2119c3c706dd07a633c8465104102364dc828719fe15cc05382b70a521e6404687890fb620ac0f482330d490a1e31a8aa913721eac49c852880b31a3c1c387450dea2652016c3e7116d006e016801b034a22cc0d88917032a2dd447489a912020da402c8a528037006c4bc835f12fe00b45ba88e9051a245c0d188b31aae0a7c07c8286851b2dd447482f1147a006e09386310ee22404146891705e20b74514801b1189085e10b85e6851b2dd44748cf30ee2240431e802d034622cc07c8c890c62160c1af897f16c60a3430085e101ce0ffa146c1a31166100471386c90e520a32364c19b035a2524439896b085223d4315841f19ee10ec09486c88ee32dd44d488e88b07341c4cd831f03f62d8a1afc02d0ab222cc0d281a30ee21c7c48b81950aba0d7c41e82c3159e25e44a487a311d10416082812a805b341c3f38a6112fe35644598e9714fa245c2c18d05126e21cc30e802c94fb1f9c53bc93710e62bc2530c7e7126e21cc5308af1122d29864d48a139792240230ec61d1a3a32d446688ae93ab12f47e947e78fce245c4ea897905e2284a16ec2f10c7a0b742164a13863e07ec098804d14251f9e53087e712920f5416882cf079e35dc619893710e62242530c7e7129221cc530891707aa29c652f83ce94c327544bc868b0ef612444d4831f120207ec1d2827b18460f9c13782a28f4718b41028d65177a25fc53e836b0cce1e8a52fc2af026230cc029895a93ab17ac18f820513aa0b9c48b8a3d8ef628f252cc50b0aa21ee24eac93710e63a5c69d87d5040a0f541e782af05aa206605581308fcf24dc439842f0c6225e4320881909da022431385d31d2e00ac0fd8201041208143c482e70fce10844ea8610903318c44bc8517098626a4480831f026207ec102804d05ce113c40c825c94a314e466346318a2e130c31d84111d7e192c5bf8ab91bba03543448630947b25e465f82e894633a5c7ef83e088571a742154a23878e0be45b5815c943f139c30048f99326075c6ff43e191f237e41f0457b969e1b4a087c10f0af519466e4865113ed15d62ba8260943b245c0078894942f23ac1f3815c940f189c2e98a06940b080410485d30c4e3c7417e8aa90f121f5441387c9140a281e1e683cf1a8e02bc69c4a05985a0acc30749f7803e27da349c6930ac22922501c55317d127fe11486950c0527ee379836d01fa062c1fe49f7803a0054385c33d11050bae07a8f20801b1c2c006427b85d6003212bc2570019032613d80c8866b0cd400649f194a20032008c27b002100b6016800c93df309400646998d320032174c2e9001908ae115800c828b051400646cb8d96003210dc21b0019021613d808493bb309c006491f84f6247a129c2530019062e0c5800c818f031c006435f86be0032152c2a500190d561aa800c93b72ce400649d997da0032472c8e50019202e405800c82c709ec0b1483390660032430c8610019005e00b800c83db09ec0f649d3975e00322f4c27b0bd12706786800c85b30b6400649bb96be00322e6c5cd001926de7e5800c87170e2c006465f84f6197a4d9cabb0019268e60f800c895b12b400642ed85da00324cecedd0019111e223800c8283050400649999bc200323bfc77f00190a7e14f800c92a3254400647bf8f7e00324cbcbb700190aee15d800c829f09ec0a74995960600324c8cae70019262652c800c930f2f5c006496f97f60032172c2e50019254e5a4800c929f09ec5974935940a0032498cbab0019246e530800c91df246c006407580ea0032039c07300190a6e14d800c85230a44006407f84f601fa341c68300191a6e13d869a80f301e4006427184e2003213cc27b04f101ee03d800c80ef01dc00646978d2e0032117c27b045d0a8e151800c85530aa4006467f8cfe0032348c69100191a3e347800c8d2b1a54006429d853a00321bac37500190db61b6800c843b0874006420f841e0032173c2e700190dfe1bf800c86e70dcc006437986f200321c6c27b07192386685841d01c9233e1dd88fc919b19d465a83e091932d6418c8e970a86152c17d8b28901f10445ac8aa70a7a199c6f6880e842b085400648c58a72128a02cc36900b21ba449a48bf8462242a45dc50b0b1e172245ccca3001922de1d583e484df09bc00648b5856a0adc310486582fa21921d4c63f0751) (ReplayFast.packedGroup 6 0x199c056c5230ea6018c34e8272813f027c0b886fb09ae1364056818b182d05c606688b30e1e037415b80290bf61bf41858313113620c40da822b083222a433389c90f19027e37a86f30e52027a066c02900260eac425402980521a2c014801307ce124406682a304de05b624882a90b9a18f43e087a50bfe02ec3bb857a819b00a410f40ad8dee135c26c8217106208ac34b8683068d027e15b80dd00c605444b983468053341444f88390052226402bce971efe1872014c013078e0b6c1b78a148027027c4568057116605b452188b1015a1de422380130eae2a6c3868a4706e226fc44c40138026015c45985270d4602b415d8195113a027c456816d148622c43bc855d0586228c44f856f02e217242858519115221dc0da80290afa06b420180cc8a4f02b415d8195013e22b402b88b302da290c45880130ef2157416188a3088e174c3ac8c7b0ade22a428585c8888f02b404f88ad00ae22cc0b68a431162004c38f8447113234543338790888f227404f88ad00ae22cc0b68a4311621c7c1ca889b071e0dc44a042bb913a027c4568057116605b452188b1015a1574009862710720f3c1ca8779016a282c4098898815b227402b88b302da027c45680130ba6189c01180ad10ee06c415d832b088e0b3c1688cad09f204c2223c89d015a345c43b42bb913a02b443b81b102da027c4568013004619cc15d88510e8228ba15dc09f115a05b43358673107222740098057116602b443b81b11036226452188b1113e1f843c387170ae633fc0958c83071e0404781889a815b027c4568013113a05b441c82ba80af05b404f88ad0026227441c85270a9e333c458871900ae199c31888590ede1aac3a280ad10ee0aee40d8c00815b06c439f4057913a027c456816d0a4e153c66780130046228c2e98627113e34542fa85f31132081c02b88590c86111c15d88a90a1a02b2223c1b1088d0aee2d785ab08f615c43f140ad89aa1c0407a88770362327202bc09f115a004c2e98627113a153c2f9840102da008c4518bdb113a05b404f88ad0026345444c80570d4a226a02bc54f113a05b404f88ad0026008c45185d30c4e17d410385f30a4e0aec28d887710d206c409785af08f602b402b42bb82da027c45680130ba6189c2f984010a4e333c458875d0575153e293816d013e22b40098ccf1162157438c8c0d0c6234541b888988a4f14f429386310d7214f40b6809f115a004c2e98627113e20e42fa85f3065607fc20084810a9e1e343ef854d085e22a44068ea318f61f2c3c5825f0c9a134463b46b982da027c45680130ba6189c44e889f004617d42f982070a9f120420387e30fca203468e854e8d4b1c0c07a864999760f0a293c5270a4214f431882bb0e6222c215dc76f057518c60b6809f115a199c3388f651161160e2fa85f3040e07fc59f42bb949219f47d2416d82da0db415d434f8eea22ec161838d11510c5626b89fa85770aec333816d113a0b9c10a83c2857705b444e8315013e22b4009889f10720d3c43b83c303ba09c415d88b30e4a2a244cb889b071e269c0518b14857705b42c188b1013e22b400985d30c4e17cc20082bb0e1e1cbc29e878d115206d40fb889a8b071a3c15d816d185211d62ae87790e950aee0b682bb088f03d443b434f81ea05b215dc09f115a227400985d30c4e20e40d889b11a2e04ac3c081791032256a0b6c16d1131094e69f802a83db12043ef416d8c62227404f88ad0026174c313889f107226a418c831f1ace226c36f86e505f60bf41048d3b0f1228143ea88af0f6a1f24503825f071e0e6420e81ed10ee044443881d302d907b6009809f115a22744d4889f063e0c646b38a0510720bf469d87d5140e20140f281b792f6295204fc09f0d16027c0db8447113106de352809f113a06dc0f6889904a60f0a155caa70e1e1d545a08523172907b60f6831f03f62bb20f6c8b3013e22742f58013113e1bac2ef85e10786226411484ad11621c3c2e689b709ce389c45180971b76148431589ed106e2b0a0dbc09f113a004c44f88390e9a06dc37b85df0bc20f0c44c81ed106203cc43b8229095a24f4458831916a62bc436f86e50a16145c39888a91146121467b8806845314f45a9885883db034c32441b7845606dc5a384d913b6262426c89b301fd06de381822907860c0c4ed82bb1cea1bf20b6cea309e904f60cd895a813f04f444d889d02da22640db889f107203d41e18877147e027c458413d913a05b444c81b701ea0f0c43b81b10262013431e813c836f22741a788b102da2264009889f036e2d6450081ed0a46321444d41b7916611d43ba85831696142c04b84c3055606da2c1cd1d113e22a449288a31d4618ac23e87330e6e1b7438986750b0605ee0bd84f488fb3cc43ef847d1c7511d6378870d0e461c843988e27068e199c301822d08e907b644e834f116205b444c8013113e2d64500853d0a4614942c1850b1e4a07b22c1c8a9124a0e3623888a2869f1c7c2ae880083db1354384830d078505b644f889d02da231c35c416d862a0d3c1c6889d113e20e42c1816d079a0e3c35c8f8f035a25ec4028bb903d91ae643b863d0d7119e67c786128b070c541a7838d113a227c41c83cf07aa19e42c146b981e6038c418809d0d4b26a444d4679871e0e4c1cc81ed913622cc3ba870303d905b644e8013113e))) (q (q (ReplayFast.packedGroup 6 0x7bc061858b049a1a3461f851913ed093606185b11ec9030e3bc80c3099216fc115c9a703e71da435d8a48818707bc38c87790456249c3b387690dda1acc0f980c3014209342e08af503022cd429d89f6849b1de412640c38ef2030c126c55d0b95030e38c822b0ef21d9c3b486b30e062d442e080c3017a292435b857483e71acc34e86ed0e321de45a880d503de07cc10b8911121a172c59a8a490ba6189c5f486670d6e31540c08c7b0142241c05e84aa84571c643bc872b049a08ac43c424d8a3207bc3bc86510e321de40f7868d13ee08ae523834d1209085e2a9856117d107ce0f787190ef220043498a0283df1c643bc86ab0cfa07bc3b187690e8a1bac1a5866483df19f43558f650cfa1de42c985b3190d073e31e8600836b24d410e82a0830b234402488e681f703ec00941058ce21cd429e854b0586065428881050ba6160a0b8cd031a3a19c46678de30e62152c10386db0fc617ca0b6c16107260f54681831d12bd05ae208864b042d05865dc83cf15fa0664237414598b2006a038c51500ce190437f85b7084e01c47ba8aee822b17442e989d08223173c6f5802081df004c1fe8ac4815b0dfc009409f97861d0a038c5b706bd00be4a6801280372dd447489a9005e25fc03880ad122e240449b887300362254018809f129203bc0098b2d03562c144d685490e22117c157868481df006c0778894813f240400d889516ea23a4017897f125a027a056c111120100be056802f120204544968978822b2dd44748901001e245c038808710e6156400989ad071e0c2c47e881b06ea0512017c901005e04461e3801b143900be017891700e224042ac8013160a26b41668047871e1372017c02f00e22dd44748a13122e021c4bc894900462702017ca13122e0444038890116ea23a4043804702d62254071802f01e620a2088c94902c201c448086eb0e1225ac509891702d622540718115120201c45ba88e910e63a5c0f98b05135a04040bc838f0222289c3db8829121e1a54115416b96ea29dc4744161920214e4066c8f5085213b401884a280e301c461580cd00e21c7c41e40cd92f2006c0668894822b156400940cd819a01c438f83750aba1a64256808b1bba135c48082e50a32038c6f840cd96ea32fc474407180e202b600d889480e32dd4474897f00e2027e04f897880e301c4496890080e32dd4474890100e225fc49b894906322d4c36f86e305f61cc424280ad12f211340df841f19ee097c798873c815b2dd4474809f9a3e0216077801280db157c00940478e3e1d1c6e88e2e805b073c00940298ef6308c13d401380260214248802d116601b40238353113200a404f889b0ad6056c00789311c0e0cd40c2824103b6026405c80c51b3a0aa412886d2813f01b41a985e6805300b4459806d008e004c1d28993052a226c2b781b5115200a43bd850b03ae2f2a014c0131326028c1d2889b005a22cc0368047052a219441c870f071e1d5445a8029115a227c484408580da011c01488ad1aae0d4c44c406d805a22cc01488ad00260dac4a583e6808f004c458877d008e1d143a3867d10b1011e00988b10efa1c6c78488591dad00b601488ad008e0a3c313869d0ba6183c1188013005a226c3818dd8805b021444c8029115a011c14786270d3a00b445485d30c1e08c45858ea30d6601b400987770e9a0f1c41c82f9046a0bc4171887710d22c4c15e80a102d621d40d7812a810b004c3bb83c706de0eac0f7407d9a7e0f82023c06d005a004c3bb8029115a1c941d5825509a61da444d86ef02e6011c1ae88991ac20f9a016c01305e21c043bb807d04ee027c056875f0b2a0d1c08a88b1005a00a445680131aae021444c40ad80261c9425f409f8e02134c009407d8756004a036c0130756004c178809f113614ac036856f0b16163c454886909ee01f4751864480fb1ddc28b84c31532312c0b0406d80261ddc01488ad0f061da4611869d051e2c2c03e88a91d46145c036409f8026027c38183b1085a0a9c6d2409f85e2004a03ecb4b00fa025a014c013078e00a4458809f102a02b46178817113102b601488b1013e205438f85eb18721d2204fc02911621a044b680128053004c01480ad013e1dec248868b043e0a940b6409f813e05c4398824d1131027e44f883902e2226474b809f0e662a542cd88cc813f227c01486750cda05c444c8667015a027c009853d0fbe14842918525052a0aec45980cd114611c445484d50a160c6479287ef05ee288c5ea835c8577004c3bd891f0e4a2ea437588a919ae0e3214ac013071e0eac5a088b282771dec47c813a82e302b40b88b00815b004c1e3836f013e00a444f8899015a22cc14a84111146025c3158b4b11523a8c67b82b788fa2d4a14ac01307ce226414a8029002602b445986a90e4a0eac5d488a91a3a226404f86670cea0adc54a8b79062d0ade00986a9113e14f43ef85230a4a0d3c23883dd108e228a056c09f0052004c44f8b590a7a02b43c688a907ce2804291852508e2228c066c63b101d02b600983e70822228c553866716b21c3c44c809f0052004c44f8a011e82148429185251c4e1d4c23885df0d3a22a433284d506a20c6437e87091445027e0148013113e0334459870f013e2d64553866707ce02b45004171860e0b6a04fc0cd11661c3c0148013113e027c5ac8aa71402) (ReplayFast.packedGroup 6 0x9e60d183d503462bf41578cbf026230cc607827885db15444fb42e38d2e1a0c4fb42db8aca1a6215cc0f901ce235a048c46d12e500fe01f8041164a211203bc07709360ae41544073812224d4039821d05510afe3b7801a857b35e448742bb86e6004a155c6370c1610a2153c7250035095e17385b504ad0a167c7880484f71c3c3988733090a0a9c1cc88050cc609ec7c78809103a0f5414281a30a990a9e3878733079e0aac152c19b0cf10a86196898d1f42322a14ac77500350a1622b84630ced09ee33c895a841b06dc495820d0452246422a83f107e60c6418f89a90dbe07ec10b862b153e3bd444b843b0872296c55287fd097108a632585170822130c31d8ebf157218344b986f7027d08364d881b107aa0abc3d78013109a0fd41f9820d12463aa4277898b003623b41d1872501460b44477420d83620f5416689b10f5e004c0db892b07e20fcc39583c709aa08a448c820d0036168c5fc8aa7072a2d6417b866711da14f43848b850c7a1b6425785ad087215bc3158def1c4e1c12114c4110c76237455c8228841b06c41ea82cd13620e3c0db892b0e560834315877f051e12842f4420d87e20fcc0938439095e18f41068e6b0da619ec34489f6841b1a7477a828e836f1cac1e3820d109a06dc4d881b107aa0b341578d57050a09ec52f8918850b0e3c1fa83f312463aa427a84f11316006c080856f11da1c0c142876b0dea2472142c4610016189c77a8897185a3c6c11b427b87ee0fc4286827b0c4e28bc77a88970be607ec34e82310cce190436986d104ba12bc2d184450b5a1c04672427b8a1a13542728221084e185c2b781010b5a04bc2578b7c841b06dc0d88c31146106de0938d57036e213418c86df05f21cc44768667063e07ec10681a315fa0f540988c33055e09e6055895a841b0b9c0098f6b0f660bb44c8872913ed06de18c831f0dbe1cc454a82fb1ace355c74b8209181e3f7c106852304f2006c0f28b41036e201213cc6df0e62199c17c8d671aae1d343ba8a0513b909de2c7801a80bb146c02e41d78dea2c62099c70f0ef613240eb8b57057e0e3c2e587550a7a1a745d286670265097e26286ce84ab1ffc25b425194520f5c26486d8849b0f9c1ad424788ce112a10cc5e1043228e2117c555102d08ae19084e71dc1085e4eb86b483eb25a419388fe83df23441938f7c83cf17746dd41c186163d120c0c70f18fd05de034894682cb155c009413b86ca04ea0afc23d19d9053647882f714cd04fe2ad8ad0802f09bc61180168267132417a86d4817f13240e685ce80d301a438e87790aa6129c04f40bd8bca1b4204fc779017e006c0f780bd013e04cc4688395027e05dc3fd413f813e02fc00d80bd03de04cc46883950ef201a42a98cb30a3207d43fa413380d21de426b8553196604cc3fd851901c61fd449e8473058604fc0e08ab2826702fc00d809f0ef202f409988ed108a057a099c39502ed027e034871d0ef20a143478553196607bc0c0891111a6081404f862d120e130c28b81330b8a163453d8aae817b02f43bc80690aa632cc0f782850a2e199c347814d1222234c74d8906829b02fc00d80bd0a321fec0348779050a1a3c33385170aa632cc0f7816500d2053405e81e7042e08ac48e41e78a322c6c0f3858d120908ae05e85190ff61de41c7817782ee0f3a10bc14d017a145c21486f913a1079e28c8c0882cb05940bbc1a3005d059661881111a2a24ac0afcb3d005d044646c81e711c502f63bc80690aa632cc0f781810e3a11dc088812709ae0a1452387f50eba24f4333868f09860b0c2008a5d0b8a06540b2858d0a6e22340ec822f012602f413c8363071e0f3c48888d3040a358c5178625048a0972099c6250c4e05da088c06902be14cc2c687fb029a02fc3bc8553042e130c0888af501c624f41db8133048e11ca10bccb30fe9057e3bc80690aa632cc2e284c30fe90536034858909b61c240a687fb0236144c281414d829a142c03485530b121c7426d853b0ef217240af8746829b049c03485530b121c7426d853b0ef2053428585c901c207620f9c4c30dad07be03487790aa6282a0c0c77900d2154c38e81810e861b1c2e5858d14ad06063bc80690aa61c740c08a57030e17143638742830316e40348a5703022412034c0bf00361de403487bb0509067628c883e806f12f401b84a481ff16dc21440d79092240c2e98627147617cc1038cb081871de42b1838a80d301a43bc855d1966030c31586271f6607bc4a140c38ef215741e3819d05e201a43128b3701ae07cc36c874b097a0df400a801d018603fa0f9c68d17e618b46e2406980d20dac3bc8a8683df0bc430a41eb8baa19ac2fa406980d20dac23a40698d1a1a3c5f9801503d607bc0f98dfd00d2358421840698b6a0bc424c85111846075c0348a6283e71a3400a801f003a0fec1ff89d083df1a345f9868f0cce2ab40fd820517de0df419186f5096507ae34680c38aba146450d40bf8ef21c640f780c303d6199c347855d159e02fc2c58bf30862085c6b140bf8aba030c3bc80bf0c3607ca10bc68d0e322fcc316862706ce37120f5c71903d5030e38c81eb018607bc3bc868d049a085c5f4858b045509363468687018607bc1268251003e005400e886a84a31de43fa424d83de161c00f8015003a27dc1fd81d284571714070822a8187)) (q (ReplayFast.packedGroup 6 0x21ec0d889b1071e305448e414f91c6155426b846b072a01a419388df03ce236464c80230a1e16dc4d688cb06ee053c07c870a83cf1c7c471839500d20c9c46f85550a1a1d7420081e70ba6189c4d685f306ee2c9a0f3c50d0aaa07bc0f383a683df135c38f84b911a201a40f7832711be16dc1c2850d19c203cc525417f82fe037438f806918261abc01c84d7149612e41c28004897314e40e0417f8bd623544208139097205fc11285eb083230f4302417f8a4211cc494814f120a0ddc2b78069160a32b40d58889059e0b440bf8ac0893f087c4cc89bb17de127c2aa89a2893f087c294821f133226ec5f784d70e520f1c2e6868b001a0b9c4db84190bfe17ec46c809707f224a42e8849f0d3a1b4c36884390aa216ec5e8449f91ce1c3c63d8dbd0ea6237c1ca849e8973084c2f085eb0bfe199c61e8aa711cd11861388461082906e625c81b9047a29ec25f890700ce3aca25fc1b901e60c9445384ed01c610bc21484c5097e181c4e844c5837208f40798d9114f60c8451b81351b5112fe19288a71d9601a404e89151486244225cc2e50371096611e851b00ce050412c81191a9a289419f44b7921a042c48384291a160ccc20f823109670a3c5ee436189aa142c1958277062a28aa0dac3610a6e172c05d8953036a24a2255c0750025108e2728422894f039c252c0f91141128e1a983d0882b0aec138818b02960d821dcc3b90829126626a886288ef141423ac191084d11b634e83c088cf09c4450446386a623f2230c6f103f1116e52b8d2488af19fc4f7445586de0f42226c69d10220a3a225c4c3058619042e28187050e295c5958b0e888f145c6b2890683b70a5414786ce82a7054c0ed41d982a615b20b4c15303b101fe0a9807e802705a400941bd837a004a0e6c1cd002506ee0dd801280eb01d4009407980f2004a07cc0f90025072e0e58012888b15a4009437786ee004a1b4c36900250e0e1c1801281cf039c00940ed81da004a03dc07b002510ee2b380128297052c0094147828e004a0a4c149002510e63a685a2884f1d342ce44158e9a167a04cc74d0131006e3b6801a87bb1d8c00d43d98ece006a1e8c76500350f063b4801a877f164c00d43bd8d52006a1ddc3bd00350ed61df801a87670ed400d43b18766006a1d5c3c100350e362ca801a8717166400d437f8756006a1b9c3b100350dbe359801a86cf1aac00d428f851e006a1afc76100350d4e1dd801a869f1ddc00d434d8eb6006a1a5c5c300350d1e391801a866b1c8400d432b8e02006a190c70300350c5628689de85e71c6400d42dd9d420f4216bc6290e4d0af639f8068857314643b940a9981e02a20b1c36b02c50aae2e9832a84570c3c11542a5873629920fec06f03f909461ec8250853f003c16e403d85a200f214cc3f10fc5099e2ec8266851303744014285874a0cd2091c6ef024509ee39489ae83170c440c5409d8c7a027213cc63d08b509b617389d2842f0bcc558420d860a0c52006c68b0019073e33e8852835b089420a419b8e122eea09ec30311f904a61c08e76818701a448a40bf899a004a04fc55b13ed01be09480c3013e02fc03782b9063e17840fd81ce825302fc0378401082e35ac037819b0452030c05f809f02520aac00d813d12d2210c5ef88fe8253027c05f806f033608a44a380c30c5604f44b4841f025210ea09ec55f09aa142c56289a9051223fa094c09f017e01bc0cd8229128e014c09e8f7f1d2e18ac499886f035a04a4084831f06320af437183cb0f0222420d6c13d013e02fc037819b0452251c7bf862b126621bc1ef8cd109ea0ad4372818916260e4c448419b817e027c16b413d817e027c14f80c3817e027c499886f00de17ac00981a301863a5c18f83190262009413640c3817e027c437893318ce004a04fc06f078e027c3658817036214f42b483d50026056413f831e817f02fc0d88c31041a2bc205fc20d00de17ac05f8c0f06320c7c4d486df0dc607ec10b862b01860f541e681ad03361e0413d83a2818702fc03783190dbe0c7c0fd82170c561cc43718c0f0502351c06181ad0279030e18c86df0e620c7c1408c0f14e202fe18f81fb00de0c6436f87310cce02fc2738b76817f02fc03780c31e4a0c6436f87310cce0c7c0fd82f710aa083413c893d09d60a1437585e11c9e2b141fc801309be2cf4143c58b00350a162f589c70bfd09e637b84e30c05030e05f806f0a2e260437b8299133d02fe29e8b5280df030c65f886712562bc41e3806f013e25da037c92b10ce030c13c8f8f1a3a01bc00d81e50e1e2d64500897b0a460f541e7875305a2193a037c74d10ce24ac05f80c31f1e209c68e850b12ca145c4a182790eea27a414285c3109601bc1c782c511f50a1678f8c7b083e1b6c0dbc47d0e6502fe13c80130abe030c1e3809f12ee06dc00d8c5b0e4a02fc2f441b7850e030c0db82d11256219c1424287818606dc16782d11256219c15283ce836f0f344958867018609e40098f8f0abe219c1ea81ad12f620145dc801b18b623ec39280bf850e02fc3818ade82431c2409085910a05030e13c8013064206dc061829f853e0ae2061c279064206dc1a380c300250d1e36582d6864309e418ec013053e1c1a13cc279063a219c0d183d515fa0abc18f813114be30cc01280ab09f10c7613c8867188209e449588671679) (q (ReplayFast.packedGroup 6 0x43c0a8c38f072a103c47f410f91ce189c1e3806f112618b44a3807112d2019c43783cf079a0b34057808f11fe0be408782a51ac2256a04ac123078e02540a8858511c606a4347814f0f7506a603488d903ce237c2bb871f035211140f741a980d2210446a81ab1abe06a42d6888904aa12bc0118b05195a0b3456085b51da1079e46c8069108223540fc81ab1abe079c12ac069078e1c7c1e4837505b614f42aa89590b5616bc22e84b10c8620cc5fb89b50ba6351c1e941e791b201a426a83c7004626b41c7839511a21c7c0a7830b14a224741c2845d023e181c2b281e7127907e6222871f03dd073e1c7839510ae23420a8c06902a2250c38f83c700de208c0438193135a0e3c1ca88fb061600c476588fc82a301a4043871f02a2064e22283770e8d05461e380870326081438f806f104606ac1cb825503f21d0c2b2855508ba0af442a893f103613542db81cf06a2054215ec0230bc60af212ac0870cce1eec3fa850f177a18b449f41f98e8a1d2c662871b0aca11720c9c37504a902560348123012a000c03788e300de210446a81b1085e0f1c38f81f903260dd416d83c90a7a155422285af08ea11746af86270ba6190c52685f305560ee623d8298832706c41e383b90a7a15942aa84450b5e11d422e8d5f160a26b40c98643016619cc4da43b98a1a336c200812b02020e9c31385d3145e1d042f941f98e3e01bc42081b1078e237c2bb89e5064e16b4444853d11a20c2c1e481f906ee1d243dd814b120a0ee41ae43c98d1e12b204ac1230792025421988df064e1a82219c4ed0062349c04ac08503560e5c73e8031108a025402e881b0d95025604283970866025447b443380620e5e0d584ed0aee0f547548ea1195a26b44fe83970f790f2604283c912ca0c9c219830b11f510ce656832711f615dc4958867035626b45828889071e0e5c4fe8ac1130623f21e4c12311c613b401889a911f5095638f82db07123314045845c846f26b4034412382460dc450c83c283f32c144d689fd059e0e6412a41d1932e0f0a091c12303f20f52091c1d1128e25dc11b839502460f2405a88ff1d8607da20dc3c3026204ac0ee849283a303ec0e883cf07aa0e5416688ff0c820a841e143ed945e2f1433988508543084477e4237879e07e607d81d18346068607a889282470e3c1ca813d11fd03fe29e80690cce125c00f8551021a125462387bf12ee048c48a806d01fe208c0d1819314a239f447f4193978a0f540b7c27f02b103fe07f810d00d2199c2a887bf092a25dc32085170986125c623806708a210040b7862715f505be03480f514a2239c6b088fe824703fc03484970aa204342668c4681ff01a424b8551021a311c32c86550ca6195c24a89770f7e007c33389470c5a01b407f813b1ac6239a064ca751326132406440ff80d2251c316893310de245407f823102de23fc5288fbd178a0aac47381ff024505be1ca82a1079a0f3c55f82cf02de1e4a091c62d1266174c5888bfd0c1e17cc4b484330d4613541f680f511fe068441140ff80d2251c316864310de03fc04b85d3178a0aac2f981fb03fe100c0c98fbd12d2048c47341938ba600f4443847118f61d441e641238a1613541f680f50786048c0fc40ff8b6a2f7407f86c2821b106c00f407f80fe264c26481d0803f154400f86bd0d6e005426182950a2e2da200fc01f002a130c14a86d709860a5422d83bf0782289428b8020803f190400ac0151396154424a401d84ee0cac1ee40158aa20a5424b86670a7a043433f87bf1cb6183400a801f003a371426c83ef107618b439a870d0db61b7438887130be608dc1478192821b01a4333853d021a1cdc4bb410d80d2125c34d86430cae194c4e5810c846f107c201817b82f611c2086c2950cce01a44378933128e064c04b85d309b225a4588841f18f62f140ef82b50d4e081c41387cb0f1608dc268810c89b309dc195826a89470c8425144cd8ca613121f6c30316990b2616480990aea01841d84233805a08cc1f643b187660ec405044c58c82130c3bd89f8832716d41a583dd07a216cc0c98b9e85c30a54206814506960b8224cc5b5048a096a243c9f717d10f5e1a383351cb50eb651483ad07ae132404c86d688630c841b983d8881b0d2c3788347066a0b8630683a0807700ec1a5877d05e60a3c127c37f07a100ee1b5803a83230644127427d8a1a126205ec2e1017900ee13e80690efa33142188565088a1c7c3a2867d003a005400f83fd0c0e00ec1f784751c560c9c63e840d16e6121c73c4475874e11d4110448783fa0e0a218ccc500d2370c3a58747161e1a3437886f309d618342868e2b064e2744602427d8efa0dac662877d04fa0dac1c1806912da1a3433e801d002a007c505860707fa1cec5b98c7d064e20ec182838487072fc42b28555186e10c43a2406b8ce6151c0358403090d09f63be89c100d21df413e84c5166e13341c184450e963c2c3a344cd923221540fe8b6d110909f63be84d30e560f1c266827c89a701a438f86e10d0e018c4ae85e304bd1336034877d166e1b84433892b03fa2db444744c5840a0dac3be871f12ce1d1205dc0bb099512fe3c987f301a231ca25cc4e51b6111ae17884dc82ff1df4659414f8aaa135c23588d902fe238c0a78c9911a20c2c034802303ce016c28f41ef86ee1d220f3c50b0a1e) (ReplayFast.packedGroup 6 0x24ac43382ef131e12a40b983690ad50bbe254832102e60dcc153830b1b960da426881cb05de0f8a0b9c21111c605cc48843df86420c2c1a982d90682040411883de88c70c2c23144a989be23ea1c4c2f10b6a0dd61de84ac82e701bc042888e81ef0d4c498408b8422238c04384db12220844034808b0e56018417988e300de223c07b88fb06420c2c1a984a307b212a45758173129e0d8a07bc08b09b62444108806911c624ac4338375059e3a5c65780f713490dd603484db12221cac03082f3160a064a045c21111c6021c26d89110e56018417983750712384404544158622105214dc14b0956004c4c9829b06b1022e0458cc51cb5136e26d84df842226a447144dd86fe0f620b1c71f1416058c52744db979223ea119c2f104650d7e1af85ca87570c140a84365854e0f041e8832b02e50d0e0548c1d02550c1e0e583e284230c1c10883aa860f0d0c4888365060d13465c1814701411336285827711e61ee2198c10b066112b614786d7174e132419f446d8ade11b21d5c34315aa2442191c1cb01410c1e18380e9006a20ba183c0e9064603f4183882e8687133407d80f5111e068c25688b91256219c1a189771fe20eac0b6864911f50d0e2568343057e282a266c0f5111e12b41a180fb099a09dc1c68ff112ee0bcc7d982bf0e851336256832b09aa03ec07a888f0346028c1e184cd0a1614347f8897705e61bf42ee80971735133619584d50346305428144ad895a03d444744ad80c222e407d892b10ce278c5ac854b0a862bf41cc895e87af0484550434381ea0d0c2a8855b1cb615744bb88b901f624ac433888f034612b41eb816d18b623ec1b384a2895b0d0c2ae8b7b12ed0eae44781a31256219c190816d11f50d0e07d80f5111e3fc44bb806105e615542b28e5b06860afc6fd434381f63fc41b8897685b30c841a9834285230eac1a041f78cbe0d020f8ceeb060607dc1e1823d05420b6414881f1031d125e1c783950389083610687330e6214f433382151555124e15383b50925054615383bb02a1016615f805889270aec0a3835c881f188436083cc85ef1f141c7840e827f0c6417b82f908c623ea01cc06911ce15bc2c8858909261a745a0838f0b6e1354285870f027e018c06e8bef17220e8433d8ab909fa00e424b88d31906079c48e88d0892f1dec36644938ade01a46d788e6887b1a7403488e70e1e278446f869d0ef610f424b849318460754356887b0f36283423a449380d2124c47344978ef617942f18c230f36172221ec8df0d3a1dec28b851910f611d42f285e318461e6c2e586bf087911d646c806911ce18ac20f8cd1161636f408588e3071e0a7c468443d80d2239c264877b087a1c3c5b883ea887b1dec1d883ea8867234443d810b09ed0f4e2858b2304d50116315877b10f6014c21e84af008902c621988e7108223541e988d90c56107c5398dbd0eae1a7434f86a30ade160423a88e30ba6065c0588519079e234c0ea84938ef62dec2e44475824e210446a863d08ba234c23785cd05ce1a2c739445d9b3a09ca219ca7900d1065e2c0857d172e1e5c33784fb032d0f4e27680d514f2074a1cbcd6d11bd0dde1b9832107a10d46270841914ba393a19fc34b051e0ec42068188857b1be457282bc85b7251c1c7893310de224c03788e705b623fc1ca83930722071419f8977055a0f0a19fc1b107aa0c26168890f0fca0fb40ff82070a6a2a3409742db83a21bac1908d9b00c1074657583c2822f17ac030838f0046045c449806f11ce071615381d0822f189c2e98781085e025c01185eb00c20e3c08b8b11083e08c4585869d038a23fc15381d11d59071619081d7067e3f1c00d411780c225a4195886f006223fc1c9850f1b66045c2b781c503560aec16d82e581f2235a0e2c3d5038a256a0e8c36d03a10b6e47f838f072a0a9c4cb42bd86122faa035c4b100d50a961df835681470c1405142858aa220920f7c367090d028e037830b11a2079c18880a30dea1bbc03481b103de0e3c1ca82bf03260f641e88b050ade0dbc14782cd0b56092c29e8f9f1b2509662108b0a814701bc05181e786260c4442740a381f201bc0f3830b11a20e5412c839118920f1c0c2838f10821bd437781a307aa0a541e883d906de0efc05080a312b5096603788e71fe203e212ac28f07a107be03783110626213c0f3c3cf034603e20d4c90d00de237a0c4c28f069e0f420c1c373077a0faa0a8c26f06b504a60078893118632e2091c30b0482060c6e5410f86ca02be50c8f36812b25dc030886f012a00ac48a893310de0814104820109220c6417c82fd07ce23fc3ca800f050a0e9412087eb11260f8c61181fd040a04a424881fb128e190412d8231015e06ec1f1838f075e188447f40af8462251c5578aa1048623fc2e98611064e108204ac061122a025418c82f902b623fa04acfa312ee174c6ef8061122a24cc192809512d21c240078893074a0c2c5338a691b960bbc080842d1972072c1b483e2812b174c5888c7b0d460622030c123012a25dc473806f1126043c4d488ff006201840a885d3015e1f5c3a88c7a815f21bc015820501c60b943e9406191ce01bc449886f021e26a447f8031079e0f3405780e300c2174c6a381a9128e00ac0fd820504b21f4a0d4c03d0fae16044ad40618a720f34166824517320184047410f8c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c0378011013e189c2c285170235008601b801f0016028c03780fb004100f622682108043234415383530576022c1ae401f806e002c09380110042007c0a081a3052a00744b4810b007a145c32084c3023603544e7844e807b25a408582950146251c214844d054e00f41e5838f07a20f047ec834a807b0a54166803d03e5050601b800b004202e603780fb11cd007e01b800b004202e428b82950986007c14640b9824e01bc47380fb128e0a5400e81bd12d1008601b800b024e0044010867101720a5400e80df085e145c08d86271e0205c208dc4c3052a0a3c211845b01fe0efc2e240df852a068c051842907aa0b3416782d115fa31246188d1d0e620e3c0b68be10e1a1b6c48c8a8118f607ca05cc03700de008407d8048813f19c43988713199e347478081ed19f1008609380df0a2e0084173829502d2027c22a80b881bf00840d18afd18920f541c884970042068c618806f024e23644ad8295003a014c68488de8043028c037806d01f60732005c0370016046c43e8321004221ec1a981d08043004401b800b1126046c43e8d570642051443d830313e607c410b83c3047a2bac51b8cbb031e09dc26c850b1e2605040328ad90182037c010834d1155051641a888105da071a08dc00b1126004401b832502360b0c0c280fb0ce220d4440873703ee1cc40b681610a861c440d381991835046e01b800b023621ec17382951dda071424b82a7060a0eac1da83cf078602840ca8271031615440da411b8016224c41a888100220bb40e3800b802203d40ce86a100160a546ab88ff023600c2005c0f5033a1a84008800b11fe00c414a811b84d20842005c011052a0214148800b09da046c0f1884505d9002e14a82e70852001c22b828f0b6a0644259848d0cfe103412281451809001e31385d31e3a0bb41f9800700160fc42838918833b0c940ce818505873584008419d9d5a0a5404280111352235414888d9033a07dc2e9809709b2237c3308d671a0631ec11a83388523146418e41f3828a0d2c14785b5125e2e9c7ce41db813e19fc14641bd88ca125c20f8d0a83230a3c2cb416989860f8c30a410d8576124c0a880a0806f0a5403481bd082a00740b48415021a06440868915002219c40b48205088e35945de8bc5120e18940f98a510986076c16f869b095200da0c8c8d30606064458d82d8837b0a540348011021a0ccc48a867100da08141638bc50379085e190829082d30a54255841511d621fc008801d061e145c32084c309520b0c2e283bf02d2019417782168953156c2a884a8895723ac08680111ac20cce07d88d2861f243408589070852113418783c1071e342c199841f04622f72187c56f077e0a1c27b8a57083e0c3a0dec28f0586130c0de845a895303fc5f483670d9d10560dc88eb021a00446b0836d81ea234a187c34b0b6a0a3c4978ba717d104360618415061e03d443f8295003a1294475836d120e145c261828d021a02e42e244a581fa0c8465d84a381d222821b6c42f06da0a9c07e80e91142265c1c784b6882b03ec187c0111092240c46982ed061d07ce14a86250c4e18b414781f3120d0a461208290861f01b44698011010a21fc14a830f120e128c4868429089a129420a88ea894b0be4589833102160e3c11883c11fb22f72251c29509991056153841505760d4c185835d0292129224dc2a7082a240c4248ae319c61cbc74682010412100c38989a10196129222bc28f10c10bb60fb831f040208246818d671d2e2682142c347066a27da04fc5170986027c47982ed0b89027e143809f017109a614a806906ce0dbc2268af5128e0a1416141f78a9609a20cec2a706960514419813f17de156c0ce401f803e1efc14385c483230c84153821106a607dc1b140b98586130c0c38169050e02e422b8367090e2c3c070c6910935007613b836109aa142c479801d090e0d1c2a881910b9203840b4401d866a0d9c00e445788ae1f44243445586ce0efc2d9845688971fec44941cd8576054424980a1039a12ac045c0f901150c3e03682950586130c28b81bd039a1714050828706de115c4f7869117d10b1e773890684230a9c2514173854e1052045c2a7082a05244274011811625dc0b980110a9208445a988e2827f0a9c1dd845482330d3c27284b9174e0cfa008c211095204fc08c800f06160e9409b82f10ef6131421682c70126299c0084137801e0e941f389870246308a08cc13f09520844471891100de145c4478067026e074c66c80d5082614e4122885b1ade04641a2413f895204fc04589770422238c0b9892b10ce250c1878911001e223c5ac8e970632152c2a182fb063e2bdc1d283e70f0a261c0ca8d76861f250c254813f011625dc10888e302e624ac433806f111e00c45ac8e970a96150c553830f0683347431a8c93063d0c3e1738b950fe236f4323804681931dec1788519019104fe254813f12220ba61de81d7824a060c1ab83bf054e10c2092c373077a003c19081c318460904510834103ae0c3c2188277024904fe09f84a90422238c037888f0062019c28e84ed01c6074c66c80d508260a3c317882e827f12a4190813f12220dcc17886b0837f1244174413f928612a410888e300de223c018813f037e0f7a1f1c10d0b890c761468067021a0bbe2258cd88237046c1b04173863a0844471808b12ee) (ReplayFast.packedGroup 6 0x5d40aa40d1835605bc5e240c183fe10dc29a812e81732a442ba40758056002c00880b9018201d4449806f11cd02e6179800b002201f401581ab057e02e4068887b108223544f182cf05a208dc1c7818300462ffc1678c49061103460378d6102f2041205cc2bf05e6002c008807d005606ac05c80d11cbe060a068c6a111aa2104005801100fa00ac0d580230ba6189c08883cf07aa019c320839107260b34168890f0f261e5c3f2882d01a207ec103828104ba17cc11884070c1e116435340d183562f1414180d10a82056205cc2bf05e608dc4df838f0dc6060c3138f1d103501f603e808185e60afc0c9407d8056002c008808101b201f405c8892816b0b6c1e7407d81f601d633880ed016a10bc082807d0ba6189c60387310e6e081c38987110a8a01d2082c87d00de234203ec07d1aae21ea05ac0ed020a01bc0d8818511b202d403e410590f6359444240ed9ac2012206cc011001600ac04080ed0183017c6ab886f1036030423188fe8183358402f40818056004448a8d570665017e02d8184805700ac15f89c0807b014c3f9402b801600f4015806f00be239c07d808111fe0c843d083c2810301bc47381b1092e0f3a02fc03d0056002c7f8805e80fb0c847f885b5051e244c0a2405f82e60512015c03d0016004402f886f112601f447f803101ea239c04086270182251c01581fb13e103062e9886f022e31ec1e783cd056206cc0cf895a810300c42768321051e059c1228257044e235a03ec893135203d4473405f807a002c008805f0c4e01f4232887b01b2071c03ec6270c4a02140d58549051e0b9c0ca8da680cb20cc5f7405f80ca017c334866f0102220441a88850c8201f406082ed10fa07c443d407d8f3e20d4440807d00550206032805f0cde19a40428081018203de07a86a0818306ac1ea89ad055e15246578d051bd22822040c1ab07aa26b415785491a0a2a5418b81fb010227c448c40818f520bb43ec808105a901de1f0831f03f617b469f803f10aa3c7431c405f80ee017c43d8da71f3501de6aa87370e6208242a2853f0db61c4403ac2990be5019617380650cd219bc06080f70f3e20d444086690cde030433380e1152a0f841498db91a7607ec10485f1019601dc03a40f780ca19a43378085018315240d58b05135a27146dc8d05055e010e0be8a0880030f84070879d0086000473f85f1063d01d60b982bb055201d403c810d061622f203bcd05195e2b7420783910fe6184c1f98e8080cb017c6d381c680bf369c042403d8016004448a8191007a017c312862706960a3c48982a712c1017e507890301f615240d28ceb03923a3407e80e91142202c10a81310cce017c08280250235017e22f84b5086a0b5a01eca0f032224544698d59007a1894316890700be29ec131403d91a635645078077120e190402f80650a7a00f447582f9128900f615d82a701ee0c2c01e810d17d22c3c03a869109750196483805f0c820aec0b982a7141e019433380c101ee0c2c01e810d17d22c3c03a843b0975030646988eb05f2098c130819d043a092c450831302a10196469890700be190451a8ae280bf05cc032805f1832043203bc8d31ab20aec15389031092052429e80e1018203dc185803d021a2fa434884c100ed0306424890311a60524070853f0a8a14f406040e18e5a2f8a060c12711d60be4655842f1ab20aec1538bbd03f603040da86910cfe121c26b814b0a7615bc1c682c1121903061538833051e16d41a582f91092098c12d8231048618841988e17071e243449d801b0be60e2c1c6840101422fa403a80c101c1052621788d31ab20aec0b982a70936199c0de835301ee0c2c01e835d021a2fa40a4807308d106f615d8173054e049c469890311d60be4655819d036a08744508313029204344e6835c836b0aa4151807500f211e424e419d854e0d2c2da828f0da612bc2d4856f00360e3c1da83bb065a22fc05041958b5e199c648419190fe03d448a88d30322240c42482ec81b303646d34191810a21fa0c7ca6b15e5062e3a28cc5187d060e1a5825482f30c843ee41718d9621ea01ec3530079058667e83670421051607380f90679046e5c085af1d1a0ee4671410597022b8c2fc85f50a8a1754298885081b317bc18f403d82960d72005c069001500861de8431054a060a005c00b077a075c0058021077a23fc0a2803d112604144b4827701b104161de810b020a03661e080d9023504161de83bf06ae0fac0ca812a807b0ef401e402180160ba40a2800b00220bc40108389077a063401b81bf085a29d41b783c10ce22f14102887b11a221041de856f04ee237c085843309e6107c36e810511b105161bf800a82370ef45aa40d986de308a01ec1d516a900de016836907d10086312862706e9007e15384dc801701a401b800b00de028c00f802111ce23fc19080fd13e60a9c1a982d90dfa04f4575897d07fe03641b140218042002c0938011006e007c01e8295003a05140b0842f0a2e046c3138171011623b20b0c2950ce2068c051842907aa0b3416782d115fa30c439883a30e1a1b740be817903e613cc05a893e828b00f4338806f024e21044f182cf05a20a5400e8afd0e62237c1d186dd1f2500f601e81418346027e72f81c481170c84324403d80de049c4688295003a076c46f803d11b1008607d8021006e)) (q (ReplayFast.packedGroup 6 0x11c03780a311aa2dec01e800b00222a9c6818d6703ee199c31a86d30fd21a7412c40478022022431385d30e12190428b84c3004e0b9c481884911a60bb4036830b007b0aec022838f126200f420e861104620d244a8811f07f6083c230404580161c3c0138dbd0eae1a742b785c7017e0904090403d8a2e34bc2248589161d00ce00b80c3004e0b9c01e8033008a039403240458016208c00880270ba6011c037804501fa03a455381590e15011602281a88067009c17380330212039623280e48213009c17380330b6e16d426a850b00161c3c4058109020a2dec64183950ade36f4515869d020236ec7a583c48213212408440338a16002c3878027041a0044313800b1046174c78e809709aa142c3878027021204145bd8c83072a15bc57e83d314560aec01989e71936004a084c00b0022240c469808311d50396013880b00f703f425140658b6a10a4005882303520194082839501c9019659888d2808f241c48688eb083e31ec0858064807b002c00b80c3004e0b9c01e8245008e0914013821b0b6a002c41182e7002201ec037890310920bb4405895101ce228203dc50b048a002c387802711a6202c4a88137109d00f6192800b10461c3c00880270ba6189c78e803d117206a4022806f1206241c1768c7b1bbe107c351869f08fa2e94337807b0afa065c31a80551552196a03dc41f168211c427b84cf02120e7a022c0110c4e002c2e9870f11a6235446c841f18f61a7c02281b6807b0044313800b0ba6208c78e80970e1e142c38489ed0e7204042b785890ea62d04701869f027600f4037890305da0d0a01ec38f0016208c013801111a6235446c8399007a0aec498848700f6254c0a2403d8c4e174c78e81a303ee04bc681803c8277009c45c404788522f7434e80471b7904861db8120826f047c77081cf188901160d18044824309bc16540458016004431385d31e3a0f3c0fb8d0307aa26d40598f6680530f0c45040178186005c3bd802700160b9c0ea83eb071e146438787330a7a31142e440178ef6009c173800b01861c3c00b8517098a2dbc0b44017818604dc09d887b00160044013813b11b2235442082e70e1e005c2b58167015a07dc3988d670cce00a446f841f162211d43eb869d056a01145cb4029812e002c3bd850b09aa1c2427f81210ade1d4c3ab869d071e05ca00bc13b11a2002c46c8029012e005c46f810b083e11d4032c4f70ea2342a00bc00b0ef6009c28583e70266264c00b8df50dde1ba412640298ef6009c173800b0b6a019446f842901ca0e3c1f38029002e187a032c5b5004e142c0b78a5900c904de09b80c282e7321c2de83ea82cf15ac17385b508d6126414e8250826f0f1c01389a9026e009c00888ed108a0bb450b40c3801601840b380c282df1dec2ad84bd1465059e034816711fe009c0578eac82cf009c09b40af86f202ba0b1c00b0022020e17c808282b3199c10a41578336383c69b41558d3a36f209fc52f023711dc27f410f804e1b2a06cc0a104de0d6206bc7f71681009e008811b004d01d63bd8232804f009c03a800b00c204ec061402782aa009c06c8010804f01d4013810f05e20df43be813e804f01d40058061122a009c475830306e23d0a013c00b00c224540aa815700ea0c9c48684d5004e16dc182871f119629b2013c00b034a00446af8327121a212448180e901fa04ac09888a1020601340ee80d7004e1e240ac890711b6014c335871504ce23020acc401085e19042868451167e12bc4c2415780ea055c0d08df305d5055e005806100ea245473d882282ab03ec03a413f82c60f9203ac00b0022290c005813f00c2234c03a88e682a32f94005414990de24cc0fe8892828f240c42481fd104504fe65f8010827b048c068411b8ce20466553800a80370cac1a3838d07b1002e005801b09220d3c1bf83e707c9045e1b786d082230c84094410d8202042c1d3896881db040408583a711bd03460dd832281830a9c127407d851e0d3c1a5818906ee0ecc1ab81190045002e005801b069e0dfc0c6400b8036002c008807d197e239c06c802a816b0da41bf82a70642372c56d830b028e13441ab830680570bc41a7837f054e0da401583e90dde26f40e5835b06ca134413a894e80fb004400d8cbf00eb1df41b5838280d71b446e4836717dd00ae1a782a706fe0da409f83e907b2061c1914023935223c200dc01b002200ac03e8cbf11a6002c06c8915057e0bcc1b8818a803702d4005807500fa00ac0d58011021a034407680230b6a0a3c00d86670ce619c4335886f12662c1416682cf05a21b4c4d684af0b5a0a2c0be87f28037008c1a5862d03562c1416782d100d626b47808da7071e21bc449813d11fe0a9c1c9801b0ade16ac2d6854102ae12fc0f58405018103b64a38ff11109034608680b50016004403e802b03560bcc15f80ed0046034442a888507aa0f3c33382810e860fb429e87e51a9503b615f82f300fa060c1c7823681a3008c06840d98ce2369a05ac00b002201d403e802b03561904076810d022219c405a80d88223190406c81ab1b4e02d621780b4821b03d403a40ed8c8210bc0d582f3057e03d407680d107aa199c1668dc90e861b442b281ee81db190406cc34b051e244c1e140d18356174c3138bc507aa0f3c103827f059e0b4406885471e3a17cc20387e10cc6) (q (ReplayFast.packedGroup 6 0x2bc4734003800205440034001810a002c00480011206000c03780fb11a90006004802700160094000872b1d2a11140308921010e2674469400180e2002403280250022011402780010c4e0142000c011000e01bc005800910462d64000807680a30bdc005404f8022009433380450012019402886270ba6009c00382e7109219bc334800b0e1e10e4033804f1bbe009c15d80091092199c003800b0022023406582fd063607ec15482a300f2119a028c0270012001c005843910c21a742f28009000e019400580270302243415d830b101636f41c7891d1e26047c03988a0808b009419280f70012019400880450c4e174c044800b0e1e000c78e8da30022001c00581b11a2e32b440c8908808b009419280f7004a009c10d80070112002c00181b1002230c400480650cde19a43338439004e2184022869d1b7a029c4da81cf02023f5a012c009004e002c012872b1d2a11140308921010e0cca012c0710012019400880510c4e002c047802480cf004433786690cce002c0038027120e03c434e8b0b193e36ba012c00b001200944118065002219bc33480510e1e001c01380891e1e2344420839519fe368c3d580a5079d0096008800900ca19a402886270ba6002c3878007004e019c78e80891b4603ec4688395004a041c1e68e2312b50226004833280a30144038c00902320192028c00900ca002c00384390cce0144411808900e2023e01f804f16b101c600886670c5a17bc032800b000e10e401388610d3a06044d288f100e223da044c00900ca002c0038439004e2184787869d11a623441ca8dbc80cb002c030891480a3199c00480110cd219bc0338065002218b4005870f000e009c17385b510c21b6434e84af1b7a06043a980a71e7618d43f48425163e01444da88ea80cf01bc01f816311d5019633380458016001c01388610d3a06046d7856f01f60192004c02700ce002449980270112003c022408980161c3c00880090112189c780800b0e1e199c0048089004e1244476801107ee0fc41fa80ad145e07ec37382a305f209c403d408991da0fdc1fa80270dce0be4405807b81f6217a004c009004e019a032c8df04422362027c0070a8a14fc008866901c2094c31a40098012009c0328127008b02b41d2813d130d00260088009008a239c005804f0c4e0252027c009004e202c0194045804e02ba004c07b008a002414b404581f62102004c0650012013c0128044809f359c0084025800e151429f80110ba6002c38786350f561f943f4804f01061b9c17f83010f1635dc00886270016001c193842110a20ca45178025025d0026032807b0016001c008870f008a14fc2a280090c5a04643348e890b4e03ec09580ed11b1020e2d0812a809f001c00581af0b4e035a004c007008a14fc2a2800b00220c9c38781190cd23a2431a85a70fca1fa4212800910a22c7c02840098f521f3c3e3800b0e1e00447448009009e1b8c2fb80250261013e005804f07362a5c6de404f8016001c00881071212013c09840098016001c008870f004e020c105800903c224e2041c00b002217dc4fa86e30bae040c70b823907360cba03dc027015a0f1c01f816302b9019e222896e80cb009c04281c6809703e40738882808f10ec0b28e5c808b2d6400540418266264a01ec06911cd00ce07382e4802f2d644f1847c800f009c00882e700661464003864100ce074c66c841d0802104c00b88e51929005e2e98627145e07ec758825c800f001c01980c3002e03d4005803d0852011c2da804500820e54362842b1b79011e005870f008e26a402040478d42237c1ca80b0807b002c28c870f007a011402083950095010600888ed108a0102022c00b0d422354634403d801600442e986271e3a2dec01e856f16820e5447688d100830bb4042403d89aa146415c8a2a802f005c00388eb0066030c07a88491206002c008808311a5001e0198519004e0b9c003864100ce27c4071818f19b1001e019803109da009c07a8325002e0b9c0618011085204540dc86a1000e16d429c808f048a21b409a8344800f00c419281270016004407587d7000e2c4463d8041056a1d444b140338186002c00b802705ce208c019842f0986145c320803d008a01940238465104606a4082839511c1011e005870f004e011a032c027121a0224405806500f6234a032c00b11d6042c4248903058a01941ce839b0151022648688eb0216145c06a844f009a04b2022c6410a2e130c217800b004e0b9c3878089008a011e106800b0022189c2e9870f020a320c1ca8dbd0d3a1a7c36986670e5e17cc155852309020a62022c0110112189c2e98517004e0b9c02288d301fa03a445082150cce03fc79f85f2808b23ac48180110c4e002c2e98f1d010500f601986410a2e130c00580171046009c17380c3064a00f4022806f03e2237c46a80471016051403788d50016210401381a315fa278c0f281cf0732256c08080ab025d01160618017006600f419286410a2e130c01382e712062124486804704360914469830b10160194036804512a20e3c45080d3123901961768010808f002c38780110ba6189c06a8449080228bc2f986670cd219bc369869d1b7a183c3a981df0afa1cf4159403d8a2e009c26a803d1dd60f5a01ec0110112189c2e9870909da190428b84c3085e002c411802705ce) (ReplayFast.packedGroup 6 0x1c449800b00de24541c480071126002c0378915023e01f41a580dd069e0a3c2da8175081a097c1ee83a101ae0e34214407d885e0574449806f122a035c1a3807c823f0234034808d023e04bc01d8822825f01840fd812f063e2342097c1fb064e269403080dd0e3e237c1c280a30076234a08fc12f0119036e0ac88ea80bb1a3c38f838709d21d22003c00711da047c09880db00b904c6003812791da00e408fc1fb00c2269446a40db800e23b444083f507e603744c589230b6e135406d82a70dfa028c481837f0311036e3958bf905f22354066cbe501f5001e395800b19e6001c046805d824e0d2c06e85b501563734052823f01120ff41fc805d085218241b0840d01b61bf2003c00b019a211400380579a0a015a066c9a9001502360468fa3001502360058cf30071004e1b4814b002500e65538667023d009639481668017002c0128039011900a607e80e90051023607a808d0a720332046c0dd0b6a0234048805b032a04c424380e908e50236041808d014900061a88000836b134c00041b3948a00020d7c2bd000105fe0bf8000835b127c0004091812200020d0c22f0001067e1148000833b2ec400041978c6600020cac2190001006600c800083272d8c000419198c200020c7c843000106364ea800082d705ac0004187853e00020c1c9ff0001060610f800082f32e8c000400d801a00020bac289000105ce4cc8000819b0334000416f902e00020b4c30d0001059e2fd8000813b02740004163855a00020aec50900010566241800082a33a9c000413d8942000209dcc65000104e65c88000826f09e40004003800604e209ac5a5000104ce1d4800082632ae4000412f98260002096c8f50001037606e8000824f1864000412185a6000208fc6b5000104660d68000822b09b4000410f9b8e0002086ce4f000104264dd8000820f17340004103936e000207fcad3000103de76d800081e32a2c00040ed9c8a0002075cc0300010396713800081c3237400040d7892a0002064ca410001031e5ad8000818728e400040c18fda000205fcda1000102f60018a82817732cc00040af800630f2055cacb000102a648d8000814f19ec00040a58c02000204ac2130001023e1128000811b08b40004089882e0002041c419000101e62fe800080ef17fc00040758c0a0002039c5e1000101c62ef800080cf1a2c00040658c7a0002031c68700010186111800080b7104400040538c7e0002028c9ab0001009600588e70072016c2318001000e234c43d80a3108203740678b7b004a08a4311403982b6002a008c4d70381002e00580110342239a008c011001603d400088a5000203740318acb0446373411f82ea8023002c43d8011030a001a008c011000e03245f28084804f0d1c19a8bee8017002c4738127000203740318acb0446180430c8dcd143e08fc27184e91555002e005803900a200044528053004e10a202ec001069603740318091051e24bc170405380020d2c06e8063051e0e82028c00b0072011662880008073049c4698185000203740318acb093e0d54405884f069609ec17140278002037418282a70709009600080dd0a163c941c2400b80020374031809100160094147834f067e0bd472b89eb06e90096000800701ba018c048870f17ca1dec399853d0a96150c5538d1d0cce3a2435a80bd0ade308c2e4850b044610f4139400b852e002c008c34b051e0d3c060400b80020374031809100161dec016801100ea10f422e4011800201b428585c901f600e2005c00101ba018c048832701f6237c26a85b7001300045658c6103ce2e1437e872917dd001e3bf8000800717ac000c0090006009c481800b0022235400080071ab22f24499401186f203a407e89d907dd002e0048003001623b4013813b11aa0be43658bf88013002c030800117ca001a001c003001203d4469810f001600040038be500c9000e001800f0011000e01280110006043c48a4011804a00242048001000e002c0088be511fd0046003800b00220004022862700a101160058007064e00043d3800700160004008805d008a18b4028cbe501290116000800700162f944a3402580120db4004802701ea000c02288e6801300240008007001600940a38bc90002002c003804f97ca0522012c0090002001c00581470012043c003800b000200945f28892804b001c00080271ab223fc2488001000e0694005812b0206004417c8cab1ab221bc18d82010f1e1e246af8de70f621e2c0fd8131004a174c31386e70f5a1c540274025809a21bc2da810d04ba251c11880530fee1882004c009004a234c0138003133a2452027c0510a8e17cc23d85ae804b009c004804f0702031c012404f8012002c0038001004e031c42e40098016013c4118009004e234c1c38eeb00ce004431385d311a6009c775800b11d60e1c50780710d1e2f1415585f30546099423c8073120e100c03b87151c7901de00886270ba6001c00081a50016357c01386350f86020c10581e103be1b9c307874f065901ce0138eeb000e00040d286411821019e005800711d60c9c486827d000e009c507868f0b6a0aa41518067091e02ea033c027163a019a038c72b004e0144321806799fa0f22028c007000206940058d5f004e07a45268fee809f04ec0138009008b0e04012c77d070500260138003122a)))) (q (q (ReplayFast.packedGroup 6 0x16034896880030004004800503aa0ef4032801516a9002e3718c5f04210026002800105d2001c0008005001e0024005809700321364003862b007e26a447688f71d2e107c18c831f0dc60bec10183da802b0bc41de800b002900660058022802b0ec426480190dae00541af400f8002001403383bd00ca0454006818109920ec402283bf07b21bc403b4009800e000400283bd0016236443d862b00ca0bc40c680270042234400488df083e042c685843319a20e3c2364009877a09dc195801e800b00040028033001201a401b803900ca0bc4007802d14ea23fc511838f062e07ec583825a80731dec03282f114ea0e3c553866702aa1b4201bc00700d2239c178870f14ea0e3c0584009800e1244033877b001100ce0028007000201a4005806505e2013401988e7089605dc47f810b0c56107c17c8ef3162500ce3bd800b006e2a9c33386d10d3a26a40194037800e002c46c887b11a2107c68584330ea211d2019c00711e23af463d402d80ca00e2002c03700021dec0348005124625a403282f10081001601b8005005a000403282f1009a00040348fa30002142c019404d8ef6002c0c3804d0ad500ce003870f0ef6002c019862b00821ccc1f983f10a7a39c4038403392322154464402d800200b43bd80650065013600383ad014e0942020c70f0e662a9c68e84850cce1b4434e87530eaa148c0be837a801307540328181001e1b4400483ea806f001c0028001001600dc020893e806f001c0008037008318ac3bd8107022a1004257843f009a02a201bc77b001604544d4831909920532002c00111be001c005809700ca01a4473870f000a00dc01c87330a7a142c26a8aa7127a110c33380d304e62dbc280403785e201a4473877b06d2010401b40338a161354036893d0b9203bc2c480730027025409c4005800e01a4032800b012e019c00682730d3a0012004c19305910016473870f0ea615bc1354001802600143be871f02fe00241bb843106ce14b4000817f00c62fbc245801880130024009402b81ca01d2009c013001e004c0028007069e002c03282f10056176c1b78a6e8057001c1a7800b00ca0bc41f585db06ce0b22009c00500260c840158129069e152459687370e1a199c21880190ade3622009c0050056004c6ac8fa28027001c00588e711b221ec468801306562cb446f86df08822c4a015c033000a00aa019c005069e019c00580650302045402881730995004e473887b069e33ac2b7801e800b004c002805d00031c7c00580650efa018c0bf82f10342102c01986d90002132c062890b06762cca02ec0070016236431580070016236438f8065015e1df40bf82f100661b446e480010d3a1c241cb404f81f203ba01dc073041e01da009c005001e004c0278005001e00ea009c00700ca0bc4090800b012e239c46c8ecb11be055c427810f01561be45334005800a0026003800b00ca1df4031817f05e21b642458578800b00240028be51f4500260028a2306310016473870f165a001c001836905e2001426a807b00e60254188823b01220024052813901a21ba42748013029613441ae80b7017100d602e80e901fa06ca005c00b0efa018c527402580b61c7c26a80e10e1214342aa8565027e009430686fd01da00d46b740338e3e1df4031840b00f237240194021824a008203ece97068101c63bd85c50b9e15bc0e1835718f21b5a005c19f02660644005401b82c601f437586f10df229b2005c01b00e2224c4b488e7126621bc0058de711fe07f4088407180a6002c00d8071000e03546ac8be506e60c840b1805b05e20d3c26380bf07d6213c0a9809b023901c602d854900e221f443d82f9062e1cdc0fd866700e901c6003805b034a35640e488df11a212bc08589cf048d006e00d807100a606bc07f407181c214f428684d50016224c47381a5029201c200dc191003501f6030813a8037006c005850d00b601f422182f1017d01f60cd8ee1075e0dcc22984268037014c28680e100160bc45f2832b069e01f400d838d0766337c18a407d9f8a0762038c32b1939002e005819e808b0d5c08b80a080770e941b4812301a2381a005c0fb001500ce37580258de21be40388f9c8017058c0058033016a058c02d8aa70cce046406380e707fd002e0b18033004a00ac0058b7b01c10096029805b015a06040618173021201d437586f10df23e740b2802480731dec178818d14ea04d403f402582960a6c0e581bb13260362005c0051d5200fc02b81f4800f00e401d800b00d2001c07a800b004a0014003813300f90096005800701ba16dc26a802501e6011203ec0870369011600380dd0a1e16dc4aa811a8017002c01dc2a706960a3c2da80dd0742001c09980ab122600ec214402589ae09ec01280f308e500ee7b08384807300e4003400b800e002c01cc1970266001a005c08d024e24ca003c00b08c6001a005c0070072002c4408007007601bc0ad89028077002c499804511a9002e003800b00731c7c0c7400b800e00ec005800700de035c29c8245027a16d401c812d031e030432e8d9d0a7203740ae807900fa10a206bc15b122901f611580e48077056c4114007800e01f449980d700fa001c499806900fa2204476800712661c7c06e832712460e14051803b120501f608f807d01af067415f81b480bb01740c1407d823e) (ReplayFast.packedGroup 6 0x1cac005800f135200440dc88ea80170034005401380020014099890680232cb458286df062e0a046d3400f8002017c002400d8a9206ac6828b2d135a0f542d7871101660abc6d389c508fe010a005c0050002019403381070076020c07188a080130214002c00700160014008844b106a2204009800f033e025c44284d91116003400a887d0012002c009808a802b001c6818d1d02da2ee40cc81a708de1fcc220854b0e65003e0038011000a002400788850c56001c004800f110a004c04b84d91116107c14a8022800b001c005800d002a028c0088009002603fc04b84d90116068c0028069177e23fa00ac001000e0044006800b034600540cf8c3100260a5400e801915fa0e3c1ea82cd001201840458065026e06341428487050e0f641e080c90d3a199c39880df0db631ec47b401980160024009891902da022c47840158016003400981410011004600c80111126002400981371cf20052008c00b001a004400c8835110206ac2a4801b110a2cb468283d50b5e26b438882cf05a212c45ce87f280370024006806113d600a200cc00900260184032813700320afc0318dc900550066005800d002200247f88065003206ac4998947160a0b3416783c308360a8447f401980360022008c00b001200340d58013013d003607d8009801a007c00c8009110220d443d8d0316a6152c03e40098002001c00f8019001600343958011002601bc4f18185059a0c84032819f052a2bf446c801d031a0e3c31588df050a0f441ec841f0d3a15bc004401f8022002c225806f007900660038011001a002c009801900de22040cf8097110a1364315888b083e347415b4019800e0034008801311aa067c68e809711b2136431588df083e11f439987370dba1c4c33a817a8023004400c801f004e21ec0098065057e018c0b785651cf20d9c0bc825e804f002c009806f13c60b340578065004b0afc00a856500d5007e00880190026020200ac2bf01750046005802500160054440800d106a21ec0098065003e009c016851f009e15fc0398095020a04e41908010805b1354009832b054e059c02540278a7a011c54a89c30325007e0b1804a802b0004006800b002601bc0d889b11082012461a83d4801b0004003801f002a0034009819f052a221400e862b1116107c011401f8002002c00a806f001a004c0cf829511b2007400f88de801b009c00680188053016c014400d80161c7c0b880a30d1e004c15f80bb1b920604083800d01d60432014c05300e9009e00a800b004b3fc46ac887a8047041c0a18114803f001c3158022803300644494015838e019c005806500760512007c00102d600a2005c007000221fc0098015052a067c04b890709b2243400788eb0016234c00080130949002e003800b0631003e0008007083e18ac424800e802b004c00a801f0049005e0008016803f000400f8915002f308400b80bb02c2008200fc00100ca00b42a4801f0e6d009600080150026009c0128914804f3084017402581f600b200ac001000e0b9c083818100ca00540338013020605cc0418109007601dc04b89071142121c2e88027122a009414a84d90da2317c4864027830201940b982e700ce308402c81a100d500960008d5901d2234a00ac00100ce019401d84a6802700040198015033e01a4009806100ca00940138001104623fc1ca8afd01f500ce000801500d22454012c01300ca0092013c15f005100960008aa7003f199c0788028802b00040098823002a007c0008065004a009c6df8028804f00040d88933005203ec0ca894702562c1408082cf135a106c1c78a2711fd009600080350872009a00fc001002a004c48a801780021c7c09b8cfd02a2092405d4015819a004e000882300260064034801700de210446a81b100c60054032801f004a06a42bb85ad111212bc65683d5059a0b44560869d01ed0096000882300de007c05181b10e3e0c9427680250e1213540fc816913c608dc16782d10732053c0868075011e213c06581130255007e03781ac802f00044118013003201a4469816f028e1112009c001000e208c019819f003e18ac3878015006e00e40378b7b1b4623544208d1d0e6219d400981a9083e005c1688b9705b9004e0038065033e025c38484d50ff2142c19b893d0b121c2c0d9801280730004003819f003e00dc03289031092234c5538b590cea14f401c81a9083e3cc403e4039800e00040cf80970e1213543fc850b066e24f42c48a7b036604e201bc001000e01940cf801f0c56025c0338107001a0604173803b0802020c03b83f90ba20cdc0d48eb71d9a1982019c0010e56208c21c8027005a01bc46a8841019d00b600089031092015c4694027800e01940338115020e060417381030112064c36884cb0126026200ac0011046005400c80690002208c00a8019004204141ca8063135a07e2010c0010e3e036c46980870315006600088e700de245200ac0070002208c00a819f003e18ac395801903520084011c007020e2c2405440198002208c00a872b003200860c2806f1661006600384d50a16067c04b800d19c10056000872b104610e400c8014803f000446c806f120d0066000872b030a01bc01f8903131d005600380650206045408382e7091215e2007c10b1a1a342c27b8055046a05f443a400183220002004ccd3000d)) (q (ReplayFast.packedGroup 2 0x5bc043853d035601943e683d48017001c0318009000200440328b05059a26b41ca8024800f0014003800b11ce04cc4a3862b13520032000c001000a001c00588d3002624540b78087026601943158017017a00842b2825f00621a746b640118d420012006c8ff00623b2c1ef400b800a03d40008005010a) (q (ReplayFast.packedGroup 1 0x1c3e9809d1f45001e002806501c603cc0d983190dbe1cc418f866703f601da001c00f0006213c033803a800301a400280f50012000400380630016) (ReplayFast.packedGroup 0 0x80f500090006000800501c603cc001800501c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471839 : (runProg 6 (evenMask 217) (s2471839,get4 s2471839 0) p2471839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h59 h60 h64 h74 h84 h92 h93 h106 h120 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471839 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,(R u1 Z3 1),(R u1 Z3 1)⟩,Z873,Z1712,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z303 7),Z3946,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1089,(R u37 Z1910 37),Z2784⟩,⟨⟨Z493,Z4049,Z493,Z493⟩,(R u57 Z1251 57),Z2218,(R u121 Z3037 121)⟩,⟨(R u71 Z733 71),Z1541,Z2401,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z904 84),Z1787,Z2645⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3967,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1123,(R u37 (R u7 Z1971 7) 37),Z2819⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R u74 Z1331 74),Z2276,(R u121 Z3142 121)⟩,⟨Z769,(R Z1577 u29 29),Z2434,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z948 84),Z1845,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u71 Z367 71),Z4006,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1169 71),(R u120 Z2053 120),(R u120 Z2896 120)⟩,⟨⟨(R u74 Z587 74),Z4107,(R u74 Z587 74),(R u74 Z587 74)⟩,(R Z1389 u92 92),Z2333,Z3204⟩,⟨Z791,Z1597,Z2474,Z3488⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3924,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1883 37),(R u101 Z2745 101)⟩,⟨⟨(R u74 Z469 74),Z4027,(R u74 Z469 74),(R u74 Z469 74)⟩,(R u120 Z1217 120),(R u106 Z2148 106),(R u57 Z2926 57)⟩,⟨⟨Z682,Z4131,Z682,Z682⟩,(R u93 Z1498 93),Z2369,Z3257⟩,⟨(R u1 Z819 1),Z1652,(R u121 Z2523 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3742,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,(R Z1737 u42 42),Z2601⟩,⟨⟨(R u7 Z315 7),Z3950,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1932 101),(R u120 Z2791 120)⟩,⟨⟨Z500,Z4068,Z500,Z500⟩,(R u121 Z1271 121),Z2222,(R u121 Z3041 121)⟩,⟨(R u71 Z742 71),Z1545,Z2409,Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,Z908,Z1813,Z2650⟩,⟨⟨(R u7 Z339 7),Z3972,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),(R u120 Z2833 120)⟩,⟨⟨Z551,Z4090,Z551,Z551⟩,Z1355,(R u37 Z2287 37),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z773,(R u93 Z1582 93),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,Z1865,(R u37 Z2710 37)⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,(R u71 Z1175 71),(R u120 Z2057 120),(R u120 Z2902 120)⟩,⟨⟨(R u93 Z631 93),Z4113,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1393,Z2345,(R Z3209 u122 122)⟩,⟨Z797,Z1614,Z2484,Z3500⟩⟩,⟨⟨⟨Z189,Z3928,Z189,Z189⟩,(R (R Z1047 u5 5) u29 29),(R u101 Z1890 101),Z2758⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4033,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,Z1222,(R u106 (R u74 Z2161 74) 106),(R u121 Z2935 121)⟩,⟨⟨Z702,Z4145,Z702,Z702⟩,(R u93 Z1529 93),(R u106 Z2374 106),Z3261⟩,⟨(R Z833 u145 145),Z1656,Z2537,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z892 84),(R u106 Z1752 106),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z320 71),Z3955,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1104,(R u101 Z1936 101),(R u120 Z2795 120)⟩,⟨⟨Z514,Z4073,Z514,Z514⟩,(R u121 (R u93 Z1279 93) 121),Z2254,(R u57 Z3110 57)⟩,⟨(R u71 Z749 71),Z1558,Z2415,Z3324⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3866,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z917,Z1819,Z2676⟩,⟨⟨(R u7 Z343 7),Z3978,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1139 7),Z2022,(R u120 Z2839 120)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4094,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u101 Z2311 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z777,Z1586,Z2462,Z3388⟩⟩,⟨⟨⟨Z156,Z3913,Z156,Z156⟩,(R u84 Z1000 84),Z1870,(R Z2722 u181 181)⟩,⟨⟨(R u1 Z405 1),Z4017,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1196,(R u57 Z2080 57),(R u120 Z2907 120)⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u93 Z1478 93),(R u106 Z2356 106),Z3231⟩,⟨Z801,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2488,Z3519⟩⟩,⟨⟨⟨Z284,Z3936,Z284,Z284⟩,(R u93 Z1054 93),(R u101 Z1896 101),Z2771⟩,⟨⟨(R u74 Z480 74),Z4038,(R u74 Z480 74),(R u74 Z480 74)⟩,(R u120 (R u84 Z1226 84) 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z714 7),Z4151,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u93 Z1533 93),Z2383,Z3293⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1666 1) 37),Z2560,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,(R u106 Z1758 106),Z2641⟩,⟨⟨(R u71 Z328 71),Z3962,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1109,(R u101 Z1940 101),Z2799⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R u106 Z2262 106),(R u121 Z3132 121)⟩,⟨Z761,Z1563,Z2427,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3897,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z940 u20 20),(R (R Z1839 u44 44) u164 164),(R u84 Z2683 84)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1158 71),(R Z2035 u56 56),(R u120 Z2887 120)⟩,⟨⟨Z577,Z4102,Z577,Z577⟩,Z1384,(R u101 Z2322 101),Z3186⟩,⟨Z785,(R u93 Z1591 93),Z2468,Z3427⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3918,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1876 37),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z424 65),Z4022,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1209 84),(R u121 (R u106 Z2100 106) 121),(R u120 Z2911 120)⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z4123,(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,(R u93 Z1494 93),Z2365,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z805,Z1636,(R u57 Z2499 57),Z3551⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,(R Z1072 u69 69),(R u101 (R Z1904 u69 69) 101),(R Z2777 u56 56)⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4043,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,(R u57 Z1239 57),Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u7 Z722 7),Z4157,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1537,Z2389,Z3300⟩,⟨Z859,(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,Z881,Z1724,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z304 7),Z3947,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1092,(R u37 Z1911 37),Z2786⟩,⟨⟨Z496,Z4065,Z496,Z496⟩,(R u121 Z1265 121),Z2219,(R u121 Z3038 121)⟩,⟨(R u71 Z736 71),Z1542,Z2404,(R Z3313 u124 124)⟩⟩,⟨⟨⟨Z35,Z3818,Z35,Z35⟩,(R u84 Z905 84),Z1788,Z2646⟩,⟨⟨Z334,Z3968,Z334,Z334⟩,Z1124,(R u37 (R u7 Z1973 7) 37),Z2824⟩,⟨⟨Z540,Z4087,Z540,Z540⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),(R u121 Z3143 121)⟩,⟨Z770,(R Z1579 u29 29),Z2435,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z950 84),Z1848,Z2700⟩,⟨⟨(R u71 Z368 71),Z4007,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1171 71),(R u120 Z2054 120),(R u120 Z2899 120)⟩,⟨⟨(R Z597 u92 92),Z4108,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1390 u92 92),Z2339,(R Z3205 u122 122)⟩,⟨Z794,Z1598,Z2476,Z3491⟩⟩,⟨⟨⟨Z185,Z3925,Z185,Z185⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1885 37),(R u101 Z2746 101)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4028,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,(R u84 Z1219 84),(R u106 (R u74 Z2152 74) 106),(R u57 Z2927 57)⟩,⟨⟨(R u74 Z685 74),Z4140,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u93 Z1499 93),Z2371,Z3258⟩,⟨(R u1 Z823 1),(R Z1653 u92 92),(R u121 Z2525 121),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z885 u20 20),(R u106 Z1749 106),Z2613⟩,⟨⟨(R u7 Z316 7),Z3952,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1933 101),(R u120 Z2792 120)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R u121 (R u93 Z1274 93) 121),(R u106 Z2250 106),(R Z3050 u124 124)⟩,⟨(R u71 Z745 71),Z1546,Z2411,Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3824,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,Z1814,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),(R u120 Z2834 120)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4091,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,Z1358,(R u37 Z2290 37),Z3158⟩,⟨Z774,(R u93 Z1583 93),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z969,Z1867,(R u37 Z2712 37)⟩,⟨⟨Z387,Z4012,Z387,Z387⟩,Z1177,Z2059,(R u120 Z2903 120)⟩,⟨⟨(R u93 Z635 93),Z4116,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u93 Z1475 93),Z2349,(R Z3210 u122 122)⟩,⟨Z798,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2485,Z3501⟩⟩,⟨⟨⟨Z267,Z3929,Z267,Z267⟩,(R (R Z1049 u5 5) u29 29),(R u101 Z1891 101),Z2760⟩,⟨⟨(R u74 Z477 74),Z4035,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u120 Z1223 120),(R (R u106 Z2164 106) u122 122),(R u121 Z2936 121)⟩,⟨⟨Z705,Z4146,Z705,Z705⟩,(R u93 Z1530 93),Z2375,Z3262⟩,⟨(R u65 Z840 65),(R Z1657 u92 92),Z2541,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3752,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z894 84),(R u106 Z1753 106),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1105,(R u101 Z1937 101),Z2796⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,(R u121 (R u93 Z1280 93) 121),Z2256,(R u57 Z3111 57)⟩,⟨(R u71 Z751 71),Z1559,Z2418,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z932,Z1822,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z344 7),Z3979,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),Z2026,(R u120 Z2841 120)⟩,⟨⟨(R u74 Z573 74),Z4099,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2313 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z778,Z1588,Z2463,Z3390⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,(R u84 Z1002 84),(R u37 Z1873 37),(R u101 Z2729 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4019,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1204 u20 20) u56 56),(R Z2086 u42 42),(R u120 Z2908 120)⟩,⟨⟨Z652,Z4120,Z652,Z652⟩,(R u93 Z1487 93),Z2358,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z802,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3545⟩⟩,⟨⟨⟨Z285,Z3937,Z285,Z285⟩,(R u93 Z1058 93),(R u101 Z1898 101),Z2772⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4039,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,(R u120 (R u84 Z1227 84) 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z716 7),Z4152,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u93 Z1534 93),Z2385,Z3294⟩,⟨(R u65 Z853 65),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z901 84),Z1761,Z2642⟩,⟨⟨(R u71 Z330 71),Z3963,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1112,Z1957,Z2804⟩,⟨⟨Z529,Z4080,Z529,Z529⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u106 Z2264 106),(R u121 Z3136 121)⟩,⟨Z764,Z1571,Z2430,Z3352⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R u84 Z944 84),(R (R Z1842 u44 44) u164 164),(R u120 Z2685 120)⟩,⟨⟨(R u71 Z364 71),Z4003,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1163 71),(R u120 Z2049 120),(R u120 Z2888 120)⟩,⟨⟨Z579,Z4103,Z579,Z579⟩,Z1385,Z2325,Z3192⟩,⟨Z787,(R u93 Z1592 93),Z2469,Z3430⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3919,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1879 37),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z427 65),Z4023,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1210,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨(R u74 Z679 74),Z4128,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u93 Z1495 93),(R u106 Z2366 106),Z3241⟩,⟨Z806,Z1641,(R u57 Z2503 57),Z3610⟩⟩,⟨⟨⟨Z293,Z3942,Z293,Z293⟩,Z1076,(R u37 Z1906 37),(R u120 Z2780 120)⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z4044,(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,(R u57 Z1244 57),Z2203,(R u121 Z2944 121)⟩,⟨⟨(R u7 Z723 7),Z4160,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1538,Z2392,(R u120 Z3304 120)⟩,⟨Z864,(R u101 (R u65 Z1698 65) 101),Z2573,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3704,(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,Z1728,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z306 7),Z3948,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1095,(R u37 Z1913 37),Z2788⟩,⟨⟨Z497,Z4066,Z497,Z497⟩,(R u121 (R u93 Z1268 93) 121),Z2220,(R u121 Z3039 121)⟩,⟨(R u71 Z739 71),Z1543,Z2406,Z3317⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3820,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z906 84),Z1791,Z2647⟩,⟨⟨(R u7 Z336 7),Z3969,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1125,(R u37 (R u7 Z1974 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,Z1341,(R u37 Z2281 37),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z771,(R u93 Z1580 93),Z2437,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3905,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z952 84),Z1851,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z4009,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1172 71),Z2055,(R u120 Z2900 120)⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z4109,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z1391 u92 92),Z2343,(R Z3206 u122 122)⟩,⟨Z795,Z1604,Z2482,Z3495⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3926,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1023,(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨(R u74 Z472 74),Z4029,(R u74 Z472 74),(R u74 Z472 74)⟩,(R u84 Z1220 84),(R u106 (R u74 Z2156 74) 106),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z690 74),Z4141,(R u74 Z690 74),(R u74 Z690 74)⟩,(R u93 Z1527 93),(R u106 Z2372 106),Z3259⟩,⟨(R u1 Z825 1),(R Z1654 u92 92),(R u121 Z2529 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3745,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z887 u20 20),Z1750,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3953,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1934 101),(R u120 Z2793 120)⟩,⟨⟨Z509,Z4071,Z509,Z509⟩,(R u121 Z1276 121),(R u106 Z2251 106),Z3105⟩,⟨(R u71 Z746 71),Z1552,Z2412,Z3322⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3825,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z910,Z1817,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2836 120)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4092,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2304 101),Z3166⟩,⟨Z775,Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨Z141,Z3911,Z141,Z141⟩,(R u84 Z997 84),Z1868,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z401 1),Z4015,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1182,Z2064,(R u120 Z2904 120)⟩,⟨⟨(R u93 Z641 93),Z4117,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u93 Z1476 93),(R Z2351 u42 42),Z3211⟩,⟨Z799,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2486,Z3505⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3930,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1050,(R u101 Z1892 101),Z2762⟩,⟨⟨(R u74 Z478 74),Z4036,(R u74 Z478 74),(R u74 Z478 74)⟩,(R u120 Z1224 120),Z2170,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z710 7),Z4147,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u93 Z1531 93),Z2379,Z3263⟩,⟨(R u65 Z843 65),(R Z1658 u92 92),Z2548,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3753,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,Z1754,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z322 71),Z3959,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1106,(R u101 Z1938 101),Z2797⟩,⟨⟨Z522,Z4077,Z522,Z522⟩,Z1288,Z2258,(R u57 Z3116 57)⟩,⟨Z758,Z1560,Z2420,Z3327⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3895,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z935,Z1825,(R u120 Z2679 120)⟩,⟨⟨(R Z360 u136 136),Z3999,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1148 7),Z2029,Z2858⟩,⟨⟨(R u74 Z574 74),Z4100,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1378,(R u101 Z2316 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z780,Z1589,Z2464,Z3424⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3915,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u84 Z1008 84),(R u37 Z1874 37),(R u101 Z2732 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4020,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1205 u20 20) u56 56),(R u121 (R u106 Z2093 106) 121),(R u120 Z2909 120)⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4121,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,(R u93 Z1490 93),(R u106 Z2361 106),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z803,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2493 57),Z3547⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,(R u93 Z1060 93),(R u101 Z1899 101),Z2773⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4040,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,(R u120 Z1228 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z719 7),Z4153,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u93 Z1535 93),Z2386,(R u120 Z3298 120)⟩,⟨(R u65 Z854 65),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z902 84),Z1765,Z2643⟩,⟨⟨(R u71 Z331 71),Z3965,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1120,Z1958,Z2806⟩,⟨⟨Z531,Z4082,Z531,Z531⟩,(R (R (R (R Z1313 u10 10) u30 30) u58 58) u154 154),Z2267,(R u121 Z3137 121)⟩,⟨Z765,Z1572,Z2432,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z945 84),(R (R Z1843 u44 44) u164 164),(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨(R u71 Z365 71),Z4004,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1165 71),(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨Z581,Z4104,Z581,Z581⟩,Z1387,Z2329,Z3199⟩,⟨Z788,(R u93 Z1594 93),Z2470,Z3446⟩⟩,⟨⟨⟨Z182,Z3920,Z182,Z182⟩,(R u84 Z1019 84),(R u37 Z1880 37),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z430 65),Z4024,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u84 Z1213 84),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z680,Z4129,Z680,Z680⟩,(R u93 Z1496 93),(R u106 Z2367 106),Z3247⟩,⟨Z811,Z1646,(R u121 Z2516 121),Z3612⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3943,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1077,(R u37 Z1907 37),(R u120 Z2781 120)⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4045,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,(R u57 Z1245 57),Z2214,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z725 7),Z4161,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1539,Z2394,(R u120 Z3305 120)⟩,⟨Z869,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3706,(R u1 Z7 1),(R u1 Z7 1)⟩,Z883,(R Z1734 u42 42),Z2594⟩,⟨⟨(R u7 Z314 7),Z3949,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1097 u30 30) u150 150),(R Z1931 u166 166),(R u120 Z2790 120)⟩,⟨⟨Z499,Z4067,Z499,Z499⟩,(R u121 Z1270 121),Z2221,(R u121 Z3040 121)⟩,⟨(R u71 Z740 71),Z1544,Z2408,Z3318⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R u1 Z39 1),(R u1 Z39 1)⟩,Z907,Z1799,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z338 7),Z3970,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1126,(R u101 (R u71 Z1988 71) 101),(R Z2830 u56 56)⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,Z1353,(R u37 Z2284 37),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z772,(R u93 Z1581 93),Z2439,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3906,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,Z1854,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z370 71),Z4010,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1174 71),(R u120 Z2056 120),(R u120 Z2901 120)⟩,⟨⟨(R u93 Z628 93),Z4112,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1392 u92 92),Z2344,(R Z3207 u122 122)⟩,⟨Z796,Z1606,Z2483,Z3496⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3927,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1027,(R u101 Z1889 101),Z2753⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4032,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,(R u120 (R u84 Z1221 84) 120),(R u106 (R u74 Z2158 74) 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u74 Z696 74),Z4142,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u93 Z1528 93),(R u106 Z2373 106),Z3260⟩,⟨(R u1 Z828 1),(R Z1655 u92 92),(R u121 Z2532 121),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z891 84),Z1751,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z319 71),Z3954,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1103,(R u101 Z1935 101),(R u120 Z2794 120)⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,(R u121 Z1277 121),(R u106 Z2253 106),(R u57 Z3106 57)⟩,⟨(R u71 Z748 71),Z1553,Z2414,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z915,Z1818,(R u120 Z2674 120)⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1137 7),Z2011,(R u120 Z2837 120)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4093,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z776,Z1585,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3386⟩⟩,⟨⟨⟨Z152,Z3912,Z152,Z152⟩,(R u84 Z999 84),Z1869,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z402 1),Z4016,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1184,(R u57 Z2076 57),(R u120 Z2906 120)⟩,⟨⟨(R u93 Z644 93),Z4118,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u93 Z1477 93),(R Z2354 u42 42),Z3226⟩,⟨Z800,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2487,Z3506⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3935,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u93 Z1051 93),(R u101 Z1895 101),Z2770⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4037,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,(R u84 Z1225 84),Z2183,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z713 7),Z4148,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u93 Z1532 93),Z2382,(R u120 Z3292 120)⟩,⟨(R u65 Z845 65),Z1659,Z2554,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3754,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,(R u106 Z1755 106),Z2639⟩,⟨⟨(R u71 Z327 71),Z3961,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1107,(R u101 Z1939 101),Z2798⟩,⟨⟨Z523,Z4078,Z523,Z523⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u106 Z2260 106),(R u57 Z3117 57)⟩,⟨Z759,Z1562,Z2424,Z3328⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3896,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R Z938 u20 20),Z1831,(R u120 (R u84 Z2680 84) 120)⟩,⟨⟨(R u71 Z361 71),Z4000,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R Z2034 u56 56),(R u120 Z2886 120)⟩,⟨⟨(R u74 Z576 74),Z4101,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1381,(R u101 Z2317 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z782,(R u93 Z1590 93),Z2467,Z3425⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3916,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u84 Z1009 84),(R u37 Z1875 37),(R u101 Z2734 101)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4021,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1206 u56 56),(R u121 (R u106 Z2096 106) 121),(R u120 Z2910 120)⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4122,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,(R u93 Z1493 93),(R u106 Z2362 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z804,Z1634,(R u57 Z2497 57),Z3550⟩⟩,⟨⟨⟨Z289,Z3939,Z289,Z289⟩,(R u93 Z1064 93),(R u101 Z1901 101),(R Z2776 u56 56)⟩,⟨⟨(R u74 Z483 74),Z4042,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1235,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z720 7),Z4156,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u93 Z1536 93),Z2388,(R u120 Z3299 120)⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z903 84),Z1773,Z2644⟩,⟨⟨(R u71 Z332 71),Z3966,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1121,(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨⟨Z535,Z4083,Z535,Z535⟩,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z2274 u124 124),(R u121 (R u93 Z3138 93) 121)⟩,⟨Z768,(R Z1574 u29 29),Z2433,Z3357⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z947 84),(R (R Z1844 u44 44) u164 164),(R u84 Z2689 84)⟩,⟨⟨(R u71 Z366 71),Z4005,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1167 71),Z2052,(R u120 Z2895 120)⟩,⟨⟨(R u74 Z583 74),Z4106,(R u74 Z583 74),(R u74 Z583 74)⟩,(R Z1388 u92 92),Z2332,Z3200⟩,⟨Z790,(R u93 Z1595 93),Z2472,Z3469⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3923,(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1882 37),(R u101 Z2742 101)⟩,⟨⟨(R u74 Z467 74),Z4026,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u120 (R u84 Z1215 84) 120),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z681,Z4130,Z681,Z681⟩,(R u93 Z1497 93),(R u106 Z2368 106),Z3251⟩,⟨(R u1 Z814 1),Z1647,(R u121 Z2519 121),Z3613⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3945,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1088,(R u37 Z1908 37),(R u120 Z2783 120)⟩,⟨⟨(R u74 Z487 74),Z4048,(R u74 Z487 74),(R u74 Z487 74)⟩,(R u57 Z1250 57),Z2217,(R u121 Z3036 121)⟩,⟨⟨(R Z728 u143 143),Z4167,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1540,Z2395,Z3306⟩,⟨Z871,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471839 ok2471839)
