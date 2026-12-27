import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2479415 : Store4 := (node (node (node (node (node (lf 286725) (lf 1433647) (lf 6241869907) (lf 141304359002337)) (node (lf 14027202705) (lf 549473243359428634) (lf 123710025212121) (lf 3342703)) (node (lf 972865490711134356) (lf 125907840344261) (lf 15638257893) (lf 972865490711134356)) (node (lf 2617548835) (lf 6510223377) (lf 1007667) (lf 2617548835))) (node (node (lf 10000375941) (lf 12819226791) (lf 6241869909) (lf 3211529)) (node (lf 46730922074131) (lf 69823350956063) (lf 7181492323) (lf 1490998)) (node (lf 50579682574348) (lf 14362935495) (lf 68726792478765) (lf 50579682574348)) (node (lf 15369347237) (lf 14698602707) (lf 17114783975) (lf 15369347237))) (node (node (lf 13490004101) (lf 1466419) (lf 139103322218709) (lf 3227943)) (node (lf 47832446984211) (lf 105015911309471) (lf 130307766132933) (lf 117660227125306)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 130307497500845) (lf 10671579287)) (node (lf 1035927981531652258) (lf 121510330671253) (lf 17114833147) (lf 1035927981531652258))) (node (node (lf 11678236816) (lf 30239925518358) (lf 123710025195735) (lf 3244363)) (node (lf 963870386419859607) (lf 17248559295) (lf 8781695141208057757862) (lf 139652204838996)) (node (lf 6509830161) (lf 3984911095072614285324) (lf 139654017663206) (lf 6509830161)) (node (lf 32438747504683) (lf 9076798002144061472918) (lf 17249050845) (lf 32438747504683)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 4501428942933745877018) (lf 141304291885280)) (node (lf 3025491222364862709779) (lf 16980123821) (lf 141302345474257) (lf 1245208)) (node (lf 1269787) (lf 125908377247941) (lf 1925227) (lf 1269787)) (node (lf 12013838499) (lf 123159329734856) (lf 67076786634802) (lf 12013838499))) (node (node (lf 13221666949) (lf 1450033) (lf 6510321749) (lf 3195149)) (node (lf 46730922074117) (lf 69823216705567) (lf 15369789603) (lf 1736788)) (node (lf 4228128799) (lf 44535120453701) (lf 8389501005) (lf 4228128799)) (node (lf 56628540137507) (lf 1744981) (lf 16577781943) (lf 56628540137507))) (node (node (lf 900803498022609028) (lf 3959840803) (lf 1135030266232520908) (lf 3326257)) (node (lf 10256777044239291965458) (lf 140200551833759) (lf 1062977070778040484) (lf 109964048269376)) (node (lf 14966579351) (lf 1794253) (lf 1957999) (lf 14966579351)) (node (lf 11879637129) (lf 990909030104334484) (lf 17114816747) (lf 11879637129))) (node (node (lf 5435957257) (lf 105015642841239) (lf 140202833862815) (lf 3178833)) (node (lf 18143619751945) (lf 1153027620231053472) (lf 1908841) (lf 126459138850916)) (node (lf 53330676293657) (lf 14832738501) (lf 7449976913) (lf 53330676293657)) (node (lf 96218878664867) (lf 119311441764505) (lf 69827176546398) (lf 96218878664867)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 14698569883) (lf 3195139)) (node (lf 14161191059) (lf 35738356244535) (lf 9445746397716005191840) (lf 100067101294636)) (node (lf 102815008776339) (lf 1026932878649892996) (lf 16846282987) (lf 102815008776339)) (node (lf 8338730055520019054755) (lf 5839167571) (lf 2023603) (lf 8338730055520019054755))) (node (node (lf 40133852209157) (lf 3288702993) (lf 68725718556749) (lf 3244303)) (node (lf 83572884127876) (lf 106115691405495) (lf 55531981545509) (lf 1884262)) (node (lf 6375596059) (lf 468418346611163204) (lf 68726792429613) (lf 6375596059)) (node (lf 11745419427) (lf 50583239688212) (lf 8389615723) (lf 11745419427))) (node (node (lf 112159850864772) (lf 12282388627) (lf 69825498701911) (lf 3195205)) (node (lf 100615985504407) (lf 35738356162593) (lf 1892455) (lf 125357748158536)) (node (lf 4362346527) (lf 1679437) (lf 7449927727) (lf 4362346527)) (node (lf 15637815461) (lf 51682885648454) (lf 2072701) (lf 15637815461))) (node (node (lf 9731940489) (lf 855784546461073558) (lf 1008928926708973726) (lf 3162463)) (node (lf 17593863929864) (lf 55531042054213) (lf 860263) (lf 17593863929864)) (node (lf 123708011454623) (lf 14832738445) (lf 7315529777) (lf 123708011454623)) (node (lf 1053937981860438178) (lf 123709622493385) (lf 141304358887615) (lf 1053937981860438178)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 53332555817045) (lf 3285391)) (node (lf 12013756563) (lf 35738356211759) (lf 1859683) (lf 117659287601196)) (node (lf 6241394715) (lf 179226167279687) (lf 7315742821) (lf 6241394715)) (node (lf 1315075282931302404) (lf 5839151123) (lf 1859795) (lf 1315075282931302404))) (node (node (lf 84122371432581) (lf 12953460911) (lf 123709890978005) (lf 3227927)) (node (lf 47830433718291) (lf 140200686117047) (lf 486445941139210276) (lf 109963377180726)) (node (lf 3468267126628559306774) (lf 128107668971721) (lf 130307900350637) (lf 3468267126628559306774)) (node (lf 15503581351) (lf 121510330785941) (lf 8523833435) (lf 15503581351))) (node (node (lf 148437157003280) (lf 1499191) (lf 69825364418591) (lf 3293511)) (node (lf 118209782145171) (lf 35738289045536) (lf 468430992672604198) (lf 117661971955796)) (node (lf 53330676293663) (lf 5436448781) (lf 69826438291503) (lf 53330676293663)) (node (lf 127555161342116) (lf 9076798002144061571270) (lf 68727664902236) (lf 127555161342116))) (node (node (lf 11879456905) (lf 1107989974220062870) (lf 53332622934096) (lf 3318163)) (node (lf 88520954929289) (lf 55531042021381) (lf 7047258185) (lf 88520954929289)) (node (lf 123708011454609) (lf 6510223437) (lf 60480119504944) (lf 123708011454609)) (node (lf 486413501586505740) (lf 1008925627905638600) (lf 9445881521099733975230) (lf 486413501586505740))))) (node (node (node (node (lf 141839281831940) (lf 3288719403) (lf 6241869851) (lf 141304359002305)) (node (lf 7674638256168252833928) (lf 12953542829) (lf 123710025212113) (lf 3252619)) (node (lf 972861642219094152) (lf 125908377215173) (lf 15638257865) (lf 972861642219094152)) (node (lf 2886000675) (lf 12396644407632368042000) (lf 811091) (lf 2886000675))) (node (node (lf 11074117765) (lf 16040452263) (lf 8389369947) (lf 3227913)) (node (lf 5704425491) (lf 34638576148511) (lf 6913024035) (lf 1523770)) (node (lf 50579682525196) (lf 15436677319) (lf 8389501029) (lf 50579682525196)) (node (lf 15369281669) (lf 14430134419) (lf 17114783959) (lf 15369281669))) (node (node (lf 10268844169) (lf 3959873587) (lf 139103322218701) (lf 3309863)) (node (lf 47832447049751) (lf 140200551866551) (lf 130307766132901) (lf 125356808634426)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 139104127393965) (lf 12819095707)) (node (lf 11879637157) (lf 990910679573217476) (lf 16980599019) (lf 11879637157))) (node (node (lf 1187857) (lf 34088551759894) (lf 140202833862875) (lf 3260747)) (node (lf 963870386419851410) (lf 141300197744817) (lf 9076843046387410583718) (lf 125358687682646)) (node (lf 6510092321) (lf 14027432133) (lf 131407344877742) (lf 6510092321)) (node (lf 32438613270563) (lf 9076798001593970114710) (lf 1153060609606910172) (lf 32438613270563)))) (node (node (node (lf 10872832132) (lf 3154468903) (lf 14967087323) (lf 141304157438144)) (node (lf 10134659219) (lf 12886425772) (lf 141302345441489) (lf 109961363914776)) (node (lf 3959676955) (lf 125907840311429) (lf 4501501009324950700074) (lf 3959676955)) (node (lf 11476983971) (lf 114912656949392) (lf 2056439) (lf 11476983971))) (node (node (lf 13221798021) (lf 3288719405) (lf 68725987057741) (lf 3326221)) (node (lf 5704425477) (lf 69823216672815) (lf 15772475619) (lf 1753174)) (node (lf 6375612447) (lf 40136939708425) (lf 8389500973) (lf 6375612447)) (node (lf 56628540203047) (lf 50583239802948) (lf 16577650871) (lf 56628540203047))) (node (node (lf 5167751181) (lf 3959840787) (lf 1826911) (lf 3277119)) (node (lf 87421443301523) (lf 7084410014100092207262) (lf 1044961022799544484) (lf 126456722931776)) (node (lf 14966841503) (lf 1925325) (lf 7449960551) (lf 14966841503)) (node (lf 15637815463) (lf 990910679573102740) (lf 17114816731) (lf 15637815463))) (node (node (lf 3288604689) (lf 100617327796375) (lf 140202699612375) (lf 3211601)) (node (lf 17593863946260) (lf 1613893) (lf 7047274597) (lf 138553766936676)) (node (lf 53330676293649) (lf 15906480325) (lf 7449976881) (lf 53330676293649)) (node (lf 102815948431523) (lf 123709622509769) (lf 69827176546366) (lf 102815948431523)))) (node (node (node (lf 4630585349) (lf 11879702699) (lf 16846119067) (lf 3227907)) (node (lf 10403111059) (lf 35738356244527) (lf 9445746397716005126304) (lf 102266124582956)) (node (lf 120407194820755) (lf 1026937276964839556) (lf 16040943787) (lf 120407194820755)) (node (lf 1351717) (lf 6107603027) (lf 2056419) (lf 1351717))) (node (node (lf 40133852274697) (lf 4362477585) (lf 6241820749) (lf 3260687)) (node (lf 116558232961156) (lf 140200686117051) (lf 486445941139456068) (lf 2064508)) (node (lf 4228112407) (lf 468414498119122952) (lf 59930162339885) (lf 4228112407)) (node (lf 12282290339) (lf 121510599237843) (lf 8389615707) (lf 12282290339))) (node (node (lf 112161729937549) (lf 12550824099) (lf 53332690001951) (lf 3227973)) (node (lf 118208171548823) (lf 4362584112) (lf 61029808136231) (lf 126457259802696)) (node (lf 6509830175) (lf 5436448837) (lf 8523735087) (lf 6509830175)) (node (lf 15637717129) (lf 51682885648406) (lf 68727664902236) (lf 15637717129))) (node (node (lf 10805715085) (lf 1107989974220161190) (lf 1144037465621479582) (lf 3211615)) (node (lf 88520954929301) (lf 46734143692805) (lf 7047274569) (lf 88520954929301)) (node (lf 106113677861009) (lf 1712209) (lf 60480388137040) (lf 106113677861009)) (node (lf 1053944579064430763) (lf 123709622493337) (lf 141304358756543) (lf 1053944579064430763)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 68725987057755) (lf 3326211)) (node (lf 7748434236364146507923) (lf 35738356211743) (lf 6913040483) (lf 125355869110316)) (node (lf 6241345557) (lf 179227241021511) (lf 8389501035) (lf 6241345557)) (node (lf 11611185315) (lf 14430150867) (lf 1859763) (lf 11611185315))) (node (node (lf 9731907717) (lf 12953460909) (lf 139103322218715) (lf 3277079)) (node (lf 30238650343447) (lf 140200686117039) (lf 130307766132963) (lf 138550679928886)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 139104127639725) (lf 10805829783)) (node (lf 15503646887) (lf 117112149942421) (lf 8523833403) (lf 15503646887))) (node (node (lf 1302673) (lf 34638307581975) (lf 12913153249393756520478) (lf 3342663)) (node (lf 118209782210711) (lf 4362469408) (lf 495453140528185382) (lf 125358553464916)) (node (lf 4362346521) (lf 6241755205) (lf 13503584176538450182190) (lf 4362346521)) (node (lf 127554490237064) (lf 8191327264458147414166) (lf 8389492828) (lf 127554490237064))) (node (node (lf 14026940553) (lf 279255615845777434) (lf 53332622934048) (lf 3342687)) (node (lf 119307817394327) (lf 11953868503918762827780) (lf 7047258185) (lf 119307817394327)) (node (lf 1008894837821472912) (lf 6510223433) (lf 59380607877168) (lf 1008894837821472912)) (node (lf 486415151055273996) (lf 1008925627905540248) (lf 9445881521099197104318) (lf 486415151055273996))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 6376087635) (lf 141304358772929)) (node (lf 1204243) (lf 16980123835) (lf 123710025212065) (lf 3187075)) (node (lf 972865490711134344) (lf 117111478853765) (lf 15638241481) (lf 972865490711134344)) (node (lf 11208532131) (lf 123709085556881) (lf 811059) (lf 11208532131))) (node (node (lf 13221601413) (lf 16040583343) (lf 53332555767885) (lf 3326217)) (node (lf 1677893637) (lf 69823216705591) (lf 15504023779) (lf 1572928)) (node (lf 1302559) (lf 15436792007) (lf 7315693645) (lf 1302559)) (node (lf 1026915284114751620) (lf 14698569875) (lf 17114783927) (lf 1026915284114751620))) (node (node (lf 13490069641) (lf 3691405347) (lf 139103053717709) (lf 3326247)) (node (lf 10256632915856673923090) (lf 140200551866527) (lf 130307497435301) (lf 138550948364346)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 1067481769849749676) (lf 14966579355)) (node (lf 11208532105) (lf 990910679573217428) (lf 16980599003) (lf 11208532105))) (node (node (lf 1140957193) (lf 279253416822489110) (lf 140202833862871) (lf 3293515)) (node (lf 1253401) (lf 12953460897) (lf 9076870068535266164902) (lf 138552827412566)) (node (lf 35736342700049) (lf 14832771277) (lf 139654017663150) (lf 35736342700049)) (node (lf 58827831877675) (lf 123709622509781) (lf 2089087) (lf 58827831877675)))) (node (node (node (lf 1089541) (lf 4228243495) (lf 14967070931) (lf 3162371)) (node (lf 10403094675) (lf 16912957612) (lf 9445746397716005191888) (lf 138548666662936)) (node (lf 3959644179) (lf 125908377182341) (lf 16040960235) (lf 3959644179)) (node (lf 12013854883) (lf 123159329734800) (lf 2023651) (lf 12013854883))) (node (node (lf 7231862348606289805445) (lf 4362477615) (lf 6510321741) (lf 3162383)) (node (lf 117108257235091) (lf 69823216672799) (lf 15504007331) (lf 1835104)) (node (lf 2080595991) (lf 57729796874311) (lf 7315497005) (lf 2080595991)) (node (lf 1324087980348203042) (lf 50583239802900) (lf 2056315) (lf 1324087980348203042))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 53332690034775) (lf 3350935)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 1062975421309026468) (lf 116561655005256)) (node (lf 1318945) (lf 1925339) (lf 8523735147) (lf 1318945)) (node (lf 15637733513) (lf 1761367) (lf 17114816699) (lf 15637733513))) (node (node (lf 5436088337) (lf 105015642742935) (lf 140202699612319) (lf 3244369)) (node (lf 13745371906056) (lf 46734412161093) (lf 7047274597) (lf 139653278580836)) (node (lf 106113677910169) (lf 13758931085) (lf 7449944145) (lf 106113677910169)) (node (lf 102816082649251) (lf 123709622509721) (lf 69827176415294) (lf 102816082649251)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 9224371956933029675162) (lf 3252619)) (node (lf 12013723795) (lf 35738356244511) (lf 9445746397715736690848) (lf 109962706092076)) (node (lf 102265185853586) (lf 1630279) (lf 9224444023324234498218) (lf 102265185853586)) (node (lf 55528357404707) (lf 5704933395) (lf 2056403) (lf 55528357404707))) (node (node (lf 1188963496839159812) (lf 11215908654132681342992) (lf 8389369941) (lf 3293455)) (node (lf 1237015) (lf 106115691372719) (lf 486445941139456036) (lf 2080894)) (node (lf 6375596055) (lf 468418346611163144) (lf 68726792233005) (lf 6375596055)) (node (lf 15503515811) (lf 119311307530437) (lf 8389615675) (lf 15503515811))) (node (node (lf 112161729912964) (lf 12550824083) (lf 69825498701855) (lf 3211591)) (node (lf 118209782161559) (lf 4362584096) (lf 495453140528414790) (lf 138551887888456)) (node (lf 35736342749209) (lf 6241787981) (lf 69826438324327) (lf 35736342749209)) (node (lf 15637815433) (lf 47834259308566) (lf 8389607532) (lf 15637815433))) (node (node (lf 11879456909) (lf 1107989974220161174) (lf 1843297) (lf 3244383)) (node (lf 84122774184073) (lf 55530236715013) (lf 7047274569) (lf 84122774184073)) (node (lf 123705863905425) (lf 53331750395977) (lf 60480388137008) (lf 123705863905425)) (node (lf 1053944579064422562) (lf 119311307448473) (lf 9445881521099734106334) (lf 1053944579064422562)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 6510321755) (lf 3350935)) (node (lf 1220629) (lf 69823350956087) (lf 7181475939) (lf 126455380754476)) (node (lf 2214764557) (lf 179227241136199) (lf 7315742765) (lf 2214764557)) (node (lf 15369281699) (lf 14698586323) (lf 1728691) (lf 15369281699))) (node (node (lf 10268778629) (lf 11879686289) (lf 139103053766869) (lf 3227941)) (node (lf 47830836387863) (lf 140200686117023) (lf 130307497681093) (lf 109963645616186)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 139104127590605) (lf 12819112095)) (node (lf 127005875298467) (lf 121510599237829) (lf 8255266875) (lf 127005875298467))) (node (node (lf 1433745) (lf 34088551858214) (lf 12913288357932669026334) (lf 3162443)) (node (lf 819742003801809042) (lf 12953575601) (lf 9076870068535266394310) (lf 126458065109076)) (node (lf 6509830169) (lf 7315497029) (lf 140203773485287) (lf 6509830169)) (node (lf 127555161342088) (lf 9076798002144061571222) (lf 16980599021) (lf 127555161342088))) (node (node (lf 11879587985) (lf 549473243359494186) (lf 53332622835744) (lf 3285391)) (node (lf 119307280507017) (lf 11953940561512800755716) (lf 860233) (lf 119307280507017)) (node (lf 1008911880453079184) (lf 53331750363153) (lf 1007715) (lf 1008911880453079184)) (node (lf 11611185293) (lf 1794139) (lf 9445881518900173848766) (lf 11611185293))))) (node (node (node (node (lf 1335429) (lf 4228259887) (lf 6376087579) (lf 141304224555201)) (node (lf 1812127763) (lf 16980074669) (lf 123709890961617) (lf 3219847)) (node (lf 972865490711117960) (lf 125907571875973) (lf 128108541542600) (lf 972865490711117960)) (node (lf 11476967587) (lf 123709085524113) (lf 679987) (lf 11476967587))) (node (node (lf 11074183301) (lf 8781505959783715651750) (lf 68725987057749) (lf 3178765)) (node (lf 5704458261) (lf 69823216705583) (lf 15772459235) (lf 1638472)) (node (lf 2214846487) (lf 1646665) (lf 7315693613) (lf 2214846487)) (node (lf 1368103) (lf 981902380739747986) (lf 16577781975) (lf 1368103))) (node (node (lf 13490135177) (lf 3691405331) (lf 1008927827197329612) (lf 3195179)) (node (lf 10256777031044749778962) (lf 140200551833775) (lf 1062977070778040516) (lf 139650460008506)) (node (lf 12819095703) (lf 181426532859980) (lf 1135037413930401964) (lf 12819095703)) (node (lf 15637733541) (lf 972894631594852500) (lf 16980598971) (lf 15637733541))) (node (node (lf 3288473609) (lf 105015642841255) (lf 123710025162911) (lf 3342667)) (node (lf 18143619768329) (lf 17248559281) (lf 9076870067985174806694) (lf 139652339056726)) (node (lf 53328528744465) (lf 15906513101) (lf 139654017630382) (lf 53328528744465)) (node (lf 10994736874783114616866) (lf 119311441764553) (lf 69826438225983) (lf 10994736874783114616866)))) (node (node (node (lf 872488965) (lf 7449468967) (lf 14967070875) (lf 3187075)) (node (lf 12013707411) (lf 1564735) (lf 8302034753247350751392) (lf 1409068)) (node (lf 6107389979) (lf 954875284611965060) (lf 15906726059) (lf 6107389979)) (node (lf 15235080355) (lf 1728595) (lf 2023635) (lf 15235080355))) (node (node (lf 1122313) (lf 4362477613) (lf 8389402717) (lf 3211535)) (node (lf 117108257235077) (lf 96111964126363120197550110) (lf 1876069) (lf 1867876)) (node (lf 4228112411) (lf 44535120437257) (lf 68726792429645) (lf 4228112411)) (node (lf 1324114368627269666) (lf 46734747664404) (lf 8523849851) (lf 1324114368627269666))) (node (node (lf 95117487743109) (lf 12282388643) (lf 69825498701915) (lf 3178821)) (node (lf 118207768879251) (lf 1581121) (lf 1062977070777794724) (lf 117661166649416)) (node (lf 2214846489) (lf 15705260236) (lf 8523735143) (lf 2214846489)) (node (lf 11879620745) (lf 52232641372183) (lf 16846119099) (lf 11879620745))) (node (node (lf 5436219409) (lf 135801968320663) (lf 140202699579551) (lf 3342673)) (node (lf 17593863946248) (lf 55530505183301) (lf 57731273498697) (lf 139654889193596)) (node (lf 123705863954585) (lf 15906611405) (lf 7449747505) (lf 123705863954585)) (node (lf 837765199746654370) (lf 119311441666201) (lf 69826371108926) (lf 837765199746654370)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 1810525) (lf 3260675)) (node (lf 14161207443) (lf 69823350956091) (lf 9445746396616225063072) (lf 116559775957036)) (node (lf 2214813717) (lf 56630687899719) (lf 1941613) (lf 2214813717)) (node (lf 55528357404677) (lf 6107619411) (lf 2056371) (lf 55528357404677))) (node (node (lf 1188989885118226436) (lf 11879702701) (lf 8389369933) (lf 3326223)) (node (lf 30238247673875) (lf 106115691372703) (lf 468429893160960036) (lf 102266795671606)) (node (lf 6375858207) (lf 468418346611146760) (lf 139104127639781) (lf 6375858207)) (node (lf 12282355879) (lf 121510330785989) (lf 8523833451) (lf 12282355879))) (node (node (lf 385055) (lf 837769598262853778) (lf 69825364451415) (lf 3227975)) (node (lf 100615985488019) (lf 35738289045536) (lf 495453140528414758) (lf 139651399532616)) (node (lf 53328528793625) (lf 7315529805) (lf 69826438324271) (lf 53328528793625)) (node (lf 96768164659336) (lf 51682885550102) (lf 8389607516) (lf 96768164659336))) (node (node (lf 10805715081) (lf 1107986125593821334) (lf 53332689952801) (lf 3277151)) (node (lf 119307280507029) (lf 55531042086981) (lf 860261) (lf 119307280507029)) (node (lf 123708011454617) (lf 5436448841) (lf 60480387940400) (lf 123708011454617)) (node (lf 1417261) (lf 123709622395033) (lf 9445881521099734106302) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 16040452267) (lf 68725718605909) (lf 3178761)) (node (lf 1677893651) (lf 69823350956079) (lf 6778806307) (lf 139649520484396)) (node (lf 50579682574356) (lf 127008023060679) (lf 68726792478821) (lf 50579682574356)) (node (lf 11611185285) (lf 14295916691) (lf 1126035161941164210) (lf 11611185285))) (node (node (lf 110511187370117) (lf 12953460881) (lf 123709890928845) (lf 3211559)) (node (lf 47832447000599) (lf 105015911309487) (lf 125909316706469) (lf 116560715481146)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 139104127590573) (lf 14966595743)) (node (lf 127005875364007) (lf 119311307415701) (lf 8255135803) (lf 127005875364007))) (node (node (lf 1433759) (lf 34088551858198) (lf 12913288357382577635358) (lf 3195211)) (node (lf 963857191877664914) (lf 12953575585) (lf 9076870068535266394278) (lf 138552693194836)) (node (lf 4362346513) (lf 7315628109) (lf 140203773452463) (lf 4362346513)) (node (lf 127555161325704) (lf 9076770979996205891734) (lf 17249050861) (lf 127555161325704))) (node (node (lf 14027071633) (lf 549473243359494170) (lf 53332488618016) (lf 3309935)) (node (lf 720660063086346376) (lf 11953940565911115702276) (lf 128108608659657) (lf 720660063086346376)) (node (lf 1335331) (lf 5436416017) (lf 1007699) (lf 1335331)) (node (lf 8707655931444491223180) (lf 6376104027) (lf 9408965512754617893054) (lf 8707655931444491223180))))))
set_option maxRecDepth 524288 in
private def p2479415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf742d383228d0f129c2cf465984aa1962342c36f06d60f22341c03b010519f624e85888cf3127c2c4467184aa0e7c0658111013519962ed85d5084610dc2d886608cbf041c07f83e901c513962ce83c889c313842c684e48cb3094c005464d8b8a1eba1ddc0290775192632686488c8b1934322462b8c9a18aa312c64d0c490d1e33c834680b319e402c46578cf21962001c67d0005190634186408c7b1a0c31e46398d0618e2328c6830cad18d6343865e8c231a1c30846318d0e1942314c6870c51185e34286168c5b1a1433843478cca0d1a02cc63500b1185e316805885e718c402c40038c2e000a176c2ed05e51ebe1ce881e8f570fd43d7479b89da1eaa3c1c24d0f05087e121879a83e3087c0f847a38a9e1e8a43fc8110bad21f62d3831f09b921ee1c88817817e0f4a325c31f102d18ce3198058855f192c1574879817e09823b7c5010edd21de2c684cc90eb129426446118c22000a439c03b03ad21c62a785ea90df112c2ff460988ea182210bc07d042d21b6254819090d7161425a486981b209d2433c2eb07552196213876290c700f408248618b56036c13a485f81aa0f6a42ec5af0bb106360c7818d0b3d216e02180fe88b3116422b873487c30bac3fa43db87b6163c1f0464b8c960162319c67d0c6521660cf81de90af033c1ee485583421dba429c417106d214613a827301a21dda427c1b704e5213601380b2909713c427e86d28e4f15243934849808e041a423c2b7056a01823a5c23f0e9521162d285fb0bf2165c28882730376158a164c2c705920182421c0d5020921061c8831707a917f602180828bf717f42c585fa907f129c264483d8bae15fc1d5483b87220f523e4c0410f9120e629585da906f16bc2eb4513816a0f720f8c51303e120d60d184c883d707ac0c84833808a0772418c397089a0f42306c6850c1a000a329c6830ca520be0a6847e905b02fc076482b837620a602381dc8c471a0c311482787be0f841d0847280a30dc402848258b6a208e21785d68ccf199c1a348218b1e0f0a40fc43d08291d461be8334844309dc13a82210ea1207604e80f09037148c2ed48198b1609ca40bc04706810bce27982f3102a136426a81a90a961c0240ac4a109461c02409c427075920462bf83ac816f02ec05b86148fe70bc43f9480f86f60cda406c0bf04bd202e18b84d89013057423f462f8c5e0162403c22f0ff9201618b880389361352400c15b0fc11ffe121829104b91ff60b182da8fdb13b43f647fb87220eb23fcc37b08fd198633083468fef056c16a47f587220eaa3f9c49b09651fc606a83de8fdf0bc427c84b88fdb126c29384b48fd70a4416a47e985e21d123f3c5c10d691f9606c82768fc7035413a47e1845e0b6a3efc0f903ad198e0d982728c330d1c30c86628317086c0c581f48e0b164c25387050bc51f7618384ca8fb702d407547d98afa12d23dac4a50a021ed23ebc7bf0346076c26484cb06d6007c18747d581aa09da3e9c52b0dfd1f4628081d887770eec18747cf896a15f42ea47c3887a1f0a3e6c173047e0ba2325c6330cfa192a3e5c5230ba91f260d181da8f8f04fc03e80608f8b0c241e147c3873a0f223e0c4a5060613fc26547bf83460c3426547bd81a201823ddc14d05a91ee614e82d28f6f0e741e147b5833a13223d9c4a7098d1ec605783c68f5f00fc18283408cbb01f410c80608c1f183c32e83468f5b153c22885ee8f57126c25a47a9870215ea3d3c3250a060c82207c5af0ba905160a2840f08e51e961c883d28f47126c26b47a18b7609f23cfc5810bd91e76111821903b91e6e152825e8f3315542f44797844207723cac303098d1e4e2a785728f230c7c1f1465f8cbe0d1a3c7c243052209fa3c6c5a504e91e2e30084650b4617e23c4c5c70b9a1bba3c3c4510bd91e1616182748f0706dc15f82708f0316641e2477f851e0b5a3bec5c30b8a0d3a3bdc1dd030a077a3bcc2b104e91dde0db80608eeb06740ed4773894a131a3b8c53f09911dbe25284ca8edb0dac1b485e28ed706ec0ed4769863e169c1ef47678b5e14c42ea4765886a1d8e2da85d68ec315fc2eb475f8b1a13223aec30309951d6e0d9824f04ed1d660d981d68eaf126c27684b68e9f06dc3a782b50eab164413c47538366093c1384217842e1d4609e80608e9f0ad4138474d847206dc0ee474b847201823a4c39d07891d1e2cc84a90e7a0f1a3a2c391075d1d0e18f84e28e830fd405681028e7f10a41d846478d0e191a39ec0ad00151cee1cf809a8e730a942f647378aa2152c39ac059068e18bc343865e8e6709cc13b814701bd1cc62cc83b509951cbe1cd83de8e5b10a40b1847a8e57171c2cf4141894a140426f40938282024c06e472982b60b6a393c44b0bd11c961cd83dc8e470e6c1ec4721815a0e7c1e2471f886a175a38ec3910e3710d41d64719805e03ba38bc059006e18b4342861e8c6f196c30ec0590c3a18da38ac42f08f51c4e17583ae8e2305a416a470f85221c360b182d48e170e942cf46158006016430886870c5d184e00186150c251c2621e8707888a0d3a382c43b08860d3a381c05b00ba0b2a380c003068e184c34186608c37000c30e861a8dff16d42ea46fd8b0a097237dc1ab0aa2135a37cc3d30b0e097a37bc379085a11fa37ac41d089a11ea379c30307851bc627b84f10dd1) (ReplayFast.packedGroup 6 0x19ec22e49bb8d4e26ec355436386c60e2a2bbc4f3062e2482035c06d00d615da490c92107a9270e0dd85a91215262611f898890fb0ac4126827290e7067c43947438a0616a40dd831f0e86138c11f823913851d0e0dd850310fa1d0a480c451089e24023e4c5050f9121f62cd858d0376140c43e49cf85c2178a4e6c505098d272e293822b0ae9272618187b38a0a1eca4e3c9bf0d65242e280890a8e2712642c18713099527162ce826b07c5270e2cd8861908e2184030404980f201240ed49c1849a06dc15f8272937f0a2434749bd84e616741ec403b847e00ec0ef49bb89e6153c4bf401b800e006c4a3802903be132c10a84a5038126e625681b509bd224e277889291b7236c1f149b7874603641f144b789de126c25b437d86fa11f2405c4ef0936202a4dac4510f0e15fc1e849b384ee051c13949b180520c3a4d7c54b03ca142a4d6c3c7078a0da418849ab885e176a4d4c1b7058e09ca4d3c57d09b126960ec801d03b9216611e803b10b1198e1278662934716641e449a1873e022c1e448e791ce0f524cfc041060e0cfa4cec52b081d21f613981dd008a211a2f8c1bb09be09cc13b81470be11c9e18f887d0e4e0f624cdc29f0ab217aa4ccc041132f068c0ef4935885211ea38dc0a70e351b2e22887a30a9e069c49a469d8d9608bc34e4995854a22724c9c5230f35264646b862f08aa17b24c7c56f09ad035e128884701ae01824c6c243054a09924c5c49b09d6135a06bc0d704e9262602281de930f093c0de8276930b093c005407983b201e40ed49838b5e208a3f2c2510fc926060d18755833a002a138c75504e125fe18b845109aa15f42f4408d874a023420a45d39022174a28fc5b10a3e17521d7c3af0b0612ca4bec41d089e11ea4bdc37b08f1239624e88e492f316541e44279847e08e4423806101a209e24bbc0cd0e8125d606a85ab07d21cba4acc42312b125ce20e844f08f123ee2d488fa8c1b183432782fa925b057c4964971815e002a4b7c0d1020925b6083813b02050816104820509ad25ae0dd85a904e525a617883ae92cf011c0ef406780ce01a42bd495192a217524b2c5b10a4217524b1c14d05d1204e291840e8ec3109c3b08812910b08cc29488848b0f19cc22e4261817e0c5c1ea858704c125862c284d892bf161c1ea495d81da02a605080a90c21256e2c783c68837106c4acc5b30bad10ae21589578a52176a4aac2d305b6241414c816b0e69254e229844d0e6925462be84b2929f115c45d494d85421cd24a4c51b1291252e11688850e6a25262d885d48aa7154c2a68734928f006c01381da803f007c01581da928b0dec2f9494386f613cc3c9471582ba1c522f8c5f1044a0b324a0c1a709b524fe27985510af11fc605a883a8be713cc18b833487b703543f883db0b3a17cc13a480389d6153c40147a389d61e8a402c54f100924f619e82eb096524ee21385da927312a426584c90a7a0c3a06ec3df07b2052404580dc926f21c42be84d4904f0f6c1ef88270b3a052c430493584e60a3c2f74933820e022c071493186f611f2497c22f05b124b611982da924716dc491492b87220f42494c29f045a0b62460c5191181249e1cd83c2924b153c43885ef0b6e223a491c5b90e6924862c184d4923f12ac2cf491d887a0f1248dc5b90bd1246618287b0911b0e044464917817e20342c383d2922b149c2ba49138afe23c2488c5270d25243e1868027099d243637d80b6921712942714909816a112c3d7490787ea0f1a482c29b1207056416a45698ad20cc23bcc24d0ef1240618c86510cc123fe09d80dc812b025407148fd8b0217aa47dc84704e609d40df87bc91f30e5c1cc870091ef093c123c251001502e605e80b90c29091612282470c2118c617d86310c4123d618184cb11e716641e348f188a217a2455c3d1115617a2477c4b30b060eaa39bc57b0aea0e041bc873691db10d441b48eb824e04d423d48e9893a12ca473c58309b1239633088e3893e184a463c63511ae231c39a48e1854a17aa2abc5570bd505960b282da91bf055c05d80ee8f1b0ae43c647918b4e1e4246ec54b09a923160ae80ea8a4b22e446285250c69236e22585ec91b305a416d48d7855a0aac31748d5826603aa469c16108fd0ec61aa8353076119e6333860f0c36193c124867905f923461d6835b075d10261c9810f0842232c20448cf9196116a0aac155052a0b52466c6b50c061a92465c39307fe0eb2464c3930832113c204412b825204ac2f648b58b76115445a42a78b760a9c463c5530bd5231645c84b905ee18d2461c54909bd23062928660917f0a5c2f648bd852e227245dc54f0bd122e628c849d096922de1c98419075922d615485ec91670c0427f84c6916304242258414915f0a5c3fb48ad8722228a455c3150a921372454c53d0a6e0d3a453c5bb052e1e1a452c50d0ac5228e05388a188520eb204bc0970b3d227e2dd8786913b16ec438489b8432158a25bc2f1096d2266252857b0af2145c2a484c709ba0bac44bc3150661225617986510635224e24d84d891230dcc2bd488f889e115439a447788ee15ea3f7c5270fdd22361bc87349117112c18a83da8c6f16641ec431d8c6e0c72444c22f0af5221e26584c906d60c3a442c22d0a361cd2441c23d046e0182440c0ad019a19c407f8783103f010c03047af87b6)) (q (ReplayFast.packedGroup 6 0x960128310917f281c18d48278a92069c27046b7853a0a5c35b47c7935a00ac1e3403f807e1ad23ccc4d70afa22ea374c37b144900fe356803f02891b4e3a08970828b260c359403f8d4a051401f42d98a0226043b54145828a1b4c355845102c60b6412688bf0d450b660dd85a904ee26cc13980cd05b200f4021800b00c212b452f42d98b5206ec139828f14ba140c0ee822905b11b4e0dd85a901aa1f94524875b147a002a365c047097f0c0c2828340807f00fc2d586ab0f321ac20c7c09d0ff505f641a830f098d00fe01f817d0d621aac49a824d0d9505f606a8145031e011c082817d034e00fc41383150d62126c27684d882fb28440be8270831f00fc0a28323104e1ac435386ab09da0c5c228894e807f0514369803f064a024437487990dc5024602385050eea0d0c1a08307001623dc066810500fe088201fc145007e1abc02380d5020a12fc0be8217012226643a0818e897f011c06a810504ea09c42ce88f7036e0f743e389988123141402380d5020a09342e387e30442085c03f899903be0d1405984bf0122167a369c1450646209c3558a6514b226d4369859d04a2093c3d8800a94cb093436949b5936a1ac2369c4510da602d413a828f0e19295622889f989ea0c5c4a7c9f9129d2896214847894270a1c347482781aa209a03bc13307a500fe2d580d5104e01dc081803f0645063e12685ab01aa0e6c508800b031e1caa504c8a70d4500fe01f88f680ef16ac06a8103020201dc1104145828a1ad24fdc18109b126de0cd888303ad26d635586a7136e1aa20bec13d02fa0b324cdc1b703ad25f62dd85ea828b1ab40a286a4929f0f442bf85830bda289426c494d88a21b764fd83d28da71b4c36e83d30afe0e5c2f685e91336058c150855505b611f41aa89f28dbb1b3c0b1837d14aa0b5414f89b4828b0514504894d07de0fd436c86dd0f3311440b1897d05b60b5423e835514aa0a7c03789230f321cd24a6c145129a11444a786aa929b28244a686d38da6058c498494d828a253c4a649b586aa248c30e897d0bd21554333494d8d4e1aac18b84f502c625fc2aa8559136a20c41be83551299253e1f4816314260b5435f828f0fc524d635188a70d5522864a786b2828b05141f781630d56114449a47bb8eee09c20a2c3a907f203542d58a09028a0274450824d0f76236e14b86a291430ea45048145013a0fe406a85ab04ea0a3c3ddc32311420e3c2bf88da828b28241d483f901aa16ac19181450b3a094412783e3089610a4532414587520fe406a85ab04ea09dc0d9828f14120c8c0a2800b007a1eec07f48bf8b7622fa532c47b029a03fc531c03d001526de18b89b694c318ec0624a5f844a28ea52cc8a70d85282635286ad0d6a058c52c86a30b760a5c50487870d5528260b183e907de1aa450486a694b306ec2d48a1101aa1aac2288a5d07ea296252ec9310d4d296e439800a94b31aa422887a5114e02d450886a286fb05841be4a5782a2057c17946578cae190a52ac2a1120526de228892a930f16a44c341458746036404d8145136d247e2e1891e837b00240de4a4f8f9a293c2fc47c98b3606ec3e488f694a700a42654a3f837628fc47b82768f630c343d84a51837609e2527c46f00c129360dd827903b9292e01e8047135929260dd8270948f010c0824a4582e605b4030481f819e040a3b8c1a10ee1034e080810701a6207a50ec2991439290e2af8a3a94830b24428477583661dd20bec05d02f900e601c8106947f00f40dd827104ee26944a3821701fd1f2628087c8947b00f44318103042e009c0eb4a3b89ce1e9c26f463787d6140c18f863709c528e601781d6911702d44454a378a6e13324d2c1bb134a23da343c5c90d0d28d628084a50f7e23dc2cf4a3389fa13dc3684a3186120d3a517c3090a82133a3c2c24d0f0928b604580b0837b06f43994a2b860a0f2a514c13301dd289e05a8a25834e288e14782709443026420a43b78b320edc2664a1f88fe0ffc22f4a178736285a50ec22d05a50126280804894370f0c01483c4809312944c087c90091286603d808103b9285e1f386f2942b0c0c1e5435588f60d5423e4a13852e0b52508c24d04ed23862dd88e0941f004c38b4a0d85220b4a3bfc22f0efd282e175833e82cb08cc0b247e38b5609343f1450b8a9a142a469c38111a5282621487f8940f186c32d4a05862e0f42501c5b50f95280629484370bb527fe0b0847c93fb11443d249fb8afe22ea4fcc0b507ad27de066827693eb16ac3f149f380de1cd20b5c16b0c39279e12189e693e30bc425c49ef8b561c8a4f6c5a9037a09ca0f5c1b503d527ae43886b093d3148c25c49e7854a09724f2c4fb13c70bc41d745d98a62176242bc3a310ad0326319863b019127864d982730322087416646258c4a196a0f5c253095a066c0f548c3834e230a4efc7e7087a178a4a7c427106d252e119894a8e4f169c39344098b7e102249cc00712711f5e2dc894e8f931f243eb480589d62012439c23d10e527162c889c48fe713bc3f9499f8a0a267a4ccc505133126a62d289a8919316e446448b3894a22ca3f2c5ab0fc926de2d589b68ce302b433848dd87260e5430d865b0cce0c6446e49dd8b1a221a4edc5bf0b11276618183c6918b02fc46249d7862e0dec279833093ab14ac4d549d380b6010c071810493a3) (ReplayFast.packedGroup 6 0x265e3cd8019096525ee05d815701d51cfe02380d50e7e1d3c52243bd877a0f0408348d586f625cc4bd8451085a11f41be81530aa627ac2bc48438a4626aa408c16311a91d660ce875881f7291407d874e8d970fd4365473f87de210a39cc44b0aad193e0fe8023034918b601e89968aaf16ec39c414f8176053c075445f8aa6272a034c429014e03c4075873f116e204423d8a0b065e01a405d801306a60bf4327862d0c2e183c22f82ab0aad28a60318382941710a44044965886a21fa004c00902291c5638a870c8cd3093c0d9866914811b4e02383e90b5603543ad86d30205253e4b2843104921982285c505129d07962dd81e50a1500ee0d1803a87bf0e8c06783de85372874500894b0536282a4a5c94912b2280439a894b14ed23fe079808b11fd1d5641585050f7e1d52508c1851475209e152882682cf00cc0b380ee8cdb194c3364a0f852e2842161c45107ad0aa62d282c282630aa413f81310bd9212e19f83730af1152e2a5884a9417256416982d502a2252a4d1c9a3099922fe05388c481830e443d283d1018222fa4f9c3d307a2030c44a49bd8f46200c43888bb034e0c54147844b137927ae2f485ef040e248a46cc1b3136d0086002802101c6216a38ac169085e236410389590bb6175c38a847f06ae16c409b89f2935b06e4521495f8a3e259434d403f82ea291401f4957862e13d426c4935825228a2495c37706fe24d241fc539107d245e2cb85fe91ab10bc3fc486984a221a2389c71309b11e2e053871c8ee70d143d3833c8e8b169403082c90abe17da03bc15b00ee0b52394c13d0595117609a845c85870b0c139407780ee1c6e06486b48d8b00bc50542338eda14f43b9408789e2135a03bc087072201dc45186ac80ef021c38d82330d42169406487e7051e18042fc844b0722029c03b815b02ca24ac394820701e21d141958a0e8467021c05f8a72810f1aac064871b0fce1b141488293051e1e2c35680a702d21ff40758233010e235238dc71b0d651b16147871b0d8a1acc355878b0d5a05a453c86a291ab10a408f46c58b821734362471f8252235229ac4170bad10c621885350bb51c6e38f857f0e3514be29785da8b6710c44ab42498b66297a0f1c24903c61e820d8c1b10321046608c811707592426358831f0d5523f612e825f035606a405b48db88a2245a289c44b0a252286121880c8a4314d42908666883f107c1c983ac9097128426a436b817e0daa413c5bb1212087a1b5c95f1019098e1ff839707a104ae05f812b104e098a012c02506220dac0ff482b860614143ae89ad11e91f8e0578a2a8fab0c3405783ca8ee3153c27984d48e0b00ac00540038006298201cc0af00711a7606486a88d1b13d427686d085a31b9406a868c8193046c3fb82d111b5021e096808701910b4608d815b14f229c2143c4170ff504ae47e880c824f049c095858104bd046e08d828705a20b5450e86a302360b4452b8641117a19e612185bb0cf2279a08dc11b0d4118de098812d0f3e097a2b5c56b0d1d17c628087708ad713a427884f70fc5092e0dd85a90b26165c3ea8a3a82371a24538828705a2228416782d3045208bc08d84e909e213f4415869d03421c140ef85f1008e212a08dc8a10d4616ec2f585ed13d615242b5844b0b5206ec0a086af04960bc408d424b8d4e092c31b86aa91bb0e4446e45f18b5217c2526c5a9149928de2d48a36935f14744d74a418b4a29020dec5a90379192e281864a947f168c52749e1849e27822f8c5010be128d62d48a34946f140451f49af8b7a26ba00dc1a300350f6e2d583da946716a452841bd849e06f231bc5a70c6d192e1f7864a92330fd448c48558a0221524f6c24f13d9216e0b9885a8f0b16ac51b436d8b4a1e12012c36d004920ae27486f1105628ca34ec2290d3a20ac34a47e38d5e1ac43b8c4a50ee10a1e53882d1050e0b4a334c04303ad0b4614e86a1052e29c4351828f049a1a243f1896b0d561ac449684f105420a7c45084750cd20b4453c46698c2e19a42a78a590aea15e41ab838294f30a1c16d40db81b6018253bc15f05b529d6122825e94e7056c05380ea94e323b435948758a0221d2508c5af142129be2d587d48e0b14fc382877094db150429c834e8cf309f40c1c183035d116e33d845a849716ec1c885eb0bda046c2a6845705ee0be433c824b021a09fa08dc4b3075e16142c1811b04fd29ae1bb845894d3010c0834915845e2452533c43305ee0eaa532c3911409297e20f85d694b30c5c2a784f30fae15e42ba84d506ae0dfc25087348bcf27e427a83170bce136a450c8a10d59230e4f388c30bd522862f282cf114128de1d180d907b922864508a370d5a05a416a82db052e1a8c143c287045e1a3a51bc03f0d11289610684d68be312943e485f0942317ac169856b081d281e32982fa807f00fc35a49ad815e1d1a49bc83b0caa0c6a01fc03f0d5924762a789368d6f129c51b403f807e1a92348c39d123900fe01f8691135a260c35d4691935a00fc0b182d505b61adc143822f0d2113e627c852706f622224dac14d126106060c081ae936701bc23f49ad853a1c324bdc45112f5242648485ec8e5712b4129872a929f0c1c26747998a9e1e6249ac553124617aa063c391072a031a385c2550e15144e2c882410b3a144c12f411b82360eaa0b5c15902d5))) (q (q (ReplayFast.packedGroup 6 0x83c18a84d309c2223427484791502185c02c89f31246187c321835b066e00d400081ae950311443c385b90bde16dc37c80c30f3e097410789e3911a27fa036c06d08f1186630c867690fb06ec43e495d816e25743174861808e1b5a427c5050eb9186e2d58847109e218210ac215038115a618b849b05e213542b487f289f700fc03044338a4e005627d82f10966278c25c88e90b06127c00a80a30756186c21084330ccd296625980ab01462392513ca030d8d26f647b8a588e8b11042f141bf8b421d140308597037e09ca4d6c54f1242247451384da85b327b406682d884230844169492b8876110c1a748fd80c623f2481c49106ca1252318c4430bc50ca624d806309ee149c3cd84b30af6064c0cb866d06520c9c4498507034e01e230ac2951205087609e821c8bbb16ac4de45c782e205e4030421d843a0182096c5a9025917162d788708b870e7421c86f28827169c1cd89ac8733194c33043518c6200da108c2db025214ac2ba82111295003e0078359009900c618b837b0be60f541eb80310732114c30a41318a92137206cc13101b21a92098c7e708261a7206cc77d0bba164c06c8301139903663f380d903460674005828906a2171c2d6858b0d461a3c35384fd0b861a84152813110e214022e1c6a7061621c444d828f10d21aaa098c2a704860a942ab88e1026221c413f84070aa624ac11888988617270c0dd87e5064104b60dd814081b317142c988a9099214042e285c3069e164c45484cd06021f9c18585c70d4616b42c585970d4e21c414782a50d42198c13a889b001603643554003825a000a209c5c30b8a28c42c984130bba131a209c5c30b8a28c42c984130bba1332209c501034606740e385c30e12170c2e28a310fce171c2c585950b2e0f24351800b0a9e022c13b88e10d41104620884130b3d29fe2a8822b0af119d633a86730ca218d418c854a8f2b0e1c0bc849487b30fac1ec440d881610341e144ff89fe12943ca49ad863e26b2246c49100fe1232538c4ad036a29fa521c3f702ee125a034c15d00d1281e2918a068cf30a9433c41318b7604c2093c129024d1f8e1f78a708d5b05cc521403f80ba00fa23ac3f50fc50fe623a83f882f711d40bd444988ea1122223c475088d0fee23a83fa8c1711d4305438d88ea0e321c4c475071111ce23a847288e311d42384495892a1ab2247c48f0d59124e24986ac89231244356448d891a1ab224bc4970d5905d60ba86ac82f305e4356416f82de1ab20b8c1710d59118623086ac887710ec356443988721ab20bbc1770d590f961f286ac87db0fb435643eb87d61ab21fbc3f70d59122624486ac890f121c3564385870a1ab2245c48b0d590e1e1c386ac890b1214356448389061ab2233c4670d5911a623486ac88c7118c356446588ca1ab221fc43f0d59110e22186ac8903120435643f387e61ab2220c4410d59180630086ac8c0b181435646078c0e1ab21f8c3f10d5922ce29e88b294ff169c18f84e294fb068443a4a7b817e0f5a415c3f5105529de2b8847e91870a94461474786060fd43a347df948a06dc3ef874e81bb169c18f80dc83ff03341b6418b831607fa4fbc25113ed21f62d4887c8ba714c42e9466d86a60bec33683828ba710d42e944e78a92139a503c4f70baa15f425984b50bb628043328019086a281a3eec5050fb929a60b98a688e4f140c39349a78a06011c51548f589e60c5c4d3482b860620ac365819d03460c94005839b015a0f1a398c30311ea1cc41e44a73894a167a538c31f07bd1da61f3876894c308a41744a5f8a6e27223aac19d0d6d0ee62f082e8876716742c783b307721d54083804314b3211c42847558b1e16745228173056a214203dc3f50ea901c60d9866304f20ad4423877b148a01c403d85fc94a329140824a4f895a16a4127859e92eb1b4c1918974949b0a540a882d49493211c17442e385c61d2c4a0c0d104e1226e2a784f1062e250444d4a258aa228923a8c0bf043d00ce01987508363094c0f681b0948708fc2fe4a3b8736169c2cf4a23836a13824d6c3e707b1226e18b84f50a9e15dc05a8a2312391346268889a8d6326b43584a1194221ac243ac8750d61229626888a48e8b1d14358423384661ac2461c8c30d6104ae09586b0937326e4358424b84961ac24b5c96b0d61270e4e186b08be317c4358476f8ede1ac2395c72b0d610b6616c86b0930f261c358491f923e1ac2519ca330d6106f60de86b08283050435847c98f921ac24d2c9a50d6128de52486b0946b28d4358485590aa1ac2325c64b0d6128ae52686b093db28dc35849eb94761ac24e5c9ed0d61012602486b08e871d0c35847918f221ac20f5c1eb0d611c9e39386b09217242c358476b8ed61ac2455c8ab0d6123ee47d86b0916722cc358489991321ac23dac7b50d611f063e086b08fa31f4435847698ed21ac20dfc1bf0d6106e60dc86b0836b06d4358431f863e1ac22afc55f0d6115762ae86b0895b12b435841bb83761ac22d0c5a10d61169e2d386b08a03140435845038a061ac22d4c5a90d6113fe27f86b08ac713442b141c189a20702273c4e70d61138627086b089bf137c35844e389c61ac226ec4dd0d61158626885608de31344378456789a2159a255c4ab0d61129625286b0864b1344192450789a2141a191c4d10645195e18d8657035d) (ReplayFast.packedGroup 6 0x1440d881b705c629140d981a704960c9c1df810510c6010c0e688470c362144005858d015a221c17043bf81e613d41938051036206dc171809d0366069c07280cd01a2035407a874b0016077c05780290db2141c4b2854f05a2135c2ef849909990b8e5228a690f7a04020d8c24b01e60b8c53781d7005e011c01e80431482211c42882710b1a03340688061077e0f1c00581b103221b040f487d30d310f1e12c80f3049629bc17181d909d2075c023803d0086290442388510b1a09c405a80cd01a2018401783bf078e09a400581b103221af40f487d30d290f1e10086e70dae002c18b817f0362064436381e90b6a1a7c47385d707ae06b437f83ff0c8a14821dfc3bf0dce1b5c37789450c0d0efe05a86ab07730ee436a894d0c0d0ee62a28a550c0d0c46373889d0d810b9e52989dc85c30c44373405181e6092c17382e113ea014402383f507ee259c28281d709d2069c1d3860307720ef636d88430dbd0ee621486af10361aca1d3c2cf0c12233413583118f461b8a135c4510f31014612582e113ea01441d483f90c0a03de30380f70dae23b436a40f793ea03cc2a288ed01ed09a644d80f281ef09243738a65062e16cc4a48635107619cc22e405185ce03cc07b805101fa141c0ef405181ee092c17089f501e609a402883f903eb181c135405185c21d4c028818b815e1cf2028c3f305c209c40d3824b04ea163c3c687530e9e0b9c07980fb01fe216c017803d001601441dc83c90de20bac40781138da21e8c36b405180c219c4146805107920c44012834b03e90146030811300a20d2c0c5426985c2092c13480f28227026c089844881ef0b84173824b01e603dc0ef804301fa21443af82698bbe09aa07bc24b05c227d407d80f3074e03dc13a827104d621dc0e6860701fe0efc1fc40f7874e092c17089f505ce03ec07980cd01a203f407b81d70eb2069c0db826f077a1b341fc86d90c0a23d413486e0877b0fcc1e383bd099a12ec1dc8593094e18242b185fe8977102c23843c78ada002a168c0b505a21b541d9c31712ae160c1ea43a784960b844fa82e701e6145c2ef84bb04d6034407e80f703ae069c0db826f114a0e9c1f98609076616542e485cb0d0a0d3a1d9c59f0bfe0e7423843a78dbe1b3436c88f50ba909ae4fa878d04e218240d383f30dc21b7c36686d90b5e09a62f38870849703cc2cd85910b2e0944126824f049609a40eb81df0fbe069c0db826b04ce0ba408280ff078e0e9c28284cd0a2e22942ef83b30a2217542da89710d7d0ece2ef83b307da181404e89650a8b1bbc36a889b0dc90ece2ef809d0c1217fc22587610dd21b521d3c24d076603cc1d386b48a2325c436f43b381e61814301850707ea09e435f88250dbd09e604e87610d6509a6125824f04a2165c2c8859b01e61d2c13c816d056e03440e5896f01fe09a41e384cb07650f1e01488f6876725c404e82390e9608ec11480b300521abc34786a90766174c30186b2876713c451f85f90bee0c94234854910960fe2134c74b02da092c06880ff0b2209e40e5859b04d200a426586b50b2209e40d380f3074f1e8c35742698b2208fc4de424b84a2093c53140f3837628cc07981d7007a010c47b88fa81e728cc079804303a6269447d40f381e601740c981bb0b5209a44b58a6f04ee0a3c15c80cd0496066c2568a110a9215941a6850d0a220e9c1d98a2b09d20b6443e869b078e204c51343c7870a1bba1d9c96b0b52247c1d989ce874f0e9c52743858bd61f642dd8910849706ec1348a6f12d60ae42d48277019a0a3c079817300ba28ac27482d9032628cc43e89a70e0a002c0138023033e1a0c0838373049615242b2834b07120fcc2b983850dda25f43614385870a149c2f585bb0d250e1636b86e10fde1a7a125c173020e0b640dd85a9134e092c4f5849909560e142a283890916121c2f18a2b09d20b6443e869b0d66148c25a43858b320d941c283c907f109a6079817304a2093c13480d50c9d09a6127825101e605cc1e382690c9f195407f43c784a2093c38280f302e60b6451989a7146e1f3432785fd078e195408343c781ee122c1fc838906ca1392079ca3310fa16a44d388fb108e166c2ce8251049e28dc38280d101aa018435883c701e61c1432a81070016067c365828c8d371bac36187d30d351b2e30383b909ca0fe232ac027001503ce06a80b5145613a44d380f2878f28dc06a80b5145613a451989a705d203ce0bb80f301f60f1c35a86550d9a235436c465593fa1aaa096c1d70fbe010c52440db93860b6409689ed0f9225ac1908043044a036a321c5050e6115b60d1830d13450d5e1ae835706610f460ba816f00c10d7e02386d30d960c9416c435b873e002a196c1f70515083e0ba83870929030e1f984410e4101b61fb884880d708e45224059894a14043df8a2300150006035805900020aac156845106b60e044ff406b80b2000415582ad08a2083c478857f0b7216dc1e880c300da13f418d86550c6a0d541af806a81872254491832d0185083e228800100b20aac15684fd0ada2254418820e8adb11442b689fe89c3068c3ee406d80da11ea269c4a509910d6e22888d5112a27cc4188913041f15342a9888d018710b423c40598002114436e84f104b61e62000c8db08a21be43c385ef0f3e030c2bf85b90b6e152412e83d1034e)) (q (ReplayFast.packedGroup 6 0x2d406a80f500a2073c07c8043108e0ba400e8189033606740e2826b00c226a40e980710b1e03f43e3802b030e089c2a4819301220efc25b86e28123248418b82e080571b6436d86e104f21a5a00ec051004601ac066801d0015008e028802b004603542d587e5025a1d6c32a402380a202440d880cd01f6195407d80910362033402880230346002a011c091020e053402881b1019a03ec3828023022603cc192802b04d61d2c0ee8507067a0dcc214847e81f7044c04880f3064a00ac135874b00460ea40288007030e06240ce81a501f60b8c53482b51352089c2b0834b06260e3419e40fb80a2008c04881b1019a03ea0d2c051033a00ac135874b03960772089c051012205dc08381b1019a008c07dc3a910990246015826b0e96077401180f300a2070c0898251019a27dc3a7812d04e21e342c6858b013a0a3c158856701f60fdc28381a1098607bc28a80910a8a1c7418840918c0e024207dc02b0386044c066826b0e9e018400280fb0e96077401183a900a20fe42828339034a07f42fe41c380a20674015826b0e96077401180f30a0e0fdc0e1828f05720ac418887ad0d69070e1388663016a1694355818593fa1ad2089c00b01e601440c98112805701440c980f3036600ac066800b0227068c0cf86af01ef1fb4347402b80560ac415c828f01e61ad444e86a2812324ac2f1402b825a02443c6802a8123014401381b3048d00ae02881b7148a070c17481a7004603cc4fa86ab039a0b4407b402381221d3452281850226008c0058251019a04143c681c7005609c20e3c6e101e60a3c15883a6805701440e181a70f1a03cc4fa82e90db2073416881f480470244089874d148a01440798027004604b417180d101aa1d2c03081dd0d0609b43e6848b00560fe2089c1850e9a291402880f312ea092c0898705038e068c0138023033e04b413480b501a21d2c03081dd0d06069c136826f0f9a0e141c4834906960d94238856312f217fa1c2c6ab07660b8634a86d10dae09e63b383b8830b01440c282790ef509ae15b8940838f092c005411381e625d4192824b0e9a29141fa87ab12de002c3a5877a812303cc02884e902261cfc28283250056071c1fa897704d60cf41b98091077a0b840058051032603cc0cd83c7051e0ac41ed845d0a4e1a7c2a7838488bb1bb444e86c287b71e6c3c986ec878f1f3433186090bc22082170c847071a002c1b288210cc50246079873f064a0fd419e897702ee0e1c42380910912208417043bd85721694170c663001509ae28282eb04d50a262dd88f084d703cc02881930eae1aba0e3c1130a0a1b6c028819301e61e6c4c985270dbe0a2434b402b864a00ac01386a907ea11d41348a69067a0d941c6411380a2071c07982e1077a09ac08943bd81e6094406682710f1a0a3c15886e1074f227435f42e185c2092c089c0f300a2044c00542e181e60144135c1a30a0d09a60bb83f3020d092e06680ad0259072e28380f28393227c1f941b18e9e2942096c74f148a03fa089c19d0a0d01ae02881c50086211c1384051825a069c12580f300d601444fa828f09e2072a028c0510d5501ae0d886b480a30724028806b01e6092c0d8812d04d603fc082826905a20fcc08982dd03be13a414781a705c2072c37042e180d609ac13482d103920144079824b036204b407f810507e6044c16e81df09d2211c03182b1051e02740d381cb0dae0b8436342e7862e239c502895709b604d42be855104fe187408789d085c30c5c1c883b3140a152c26d840911a204d42a887348397153c438857d09ad044e0d382e904ea072c17081130da2226c37641139016044a170c58d05cd0726096806b00a2010c0e48a4885a3011c1fb810484d704b40db805104d504b6028812d04f31d2c16e894084d7034413687cd00c109a60d8805101e609ac134812c84d706c4079874b05ba03441388269834e0736278826b0d6901ae03587de8123024417441b180a2092c52082b90f9902464b7874a80a303cc1258051036206dc5228279064a0b8c0d9826901220734373427981aa291c30d41cd813a1e34302860307b60334372800b0ec202bc36c409184d201440d881b705c6027452281b30496073416880cd0122002c36b80af0c0a180c36687610da9024602881b1036e0b8c1258a4504d2073416880f501a21d2c0ef84e900c209bc06680f3079a0c940d981a701220b84302860304f200e4005427984f20ef2170c3cd064a0e9c00542d18f1a218408241cd84d203cc02881b1036e0b8c52281b3034e092c19384f5076602d43c6810510c6010c0e6800b108e214405686e113ba15a4376426981e601440d881b705c6069c1708269016a034407a874b03be13a4168831711cd0b460d881b704d2014417180cd0366002c0578051036206dc171826901ea03443a581df09d22914030826f019a03cc17083cd064a17940d981a705a21b340058091074f00a41d342d1816a027407287a513fa1fec2258607082e123c1c3871d05a109a62f280f300a206c40db82e3148a06cc0d3824b020a218c0238043039a211c4288269001602b44ee811284d309a4170c5e505c201440d881b705c629140d981a7049603cc1df810512de033406a826f0e96018419286cf0016259c048802909d20e9e19e83a7070d0efe02380430c361b3a170c5e501e6) (ReplayFast.packedGroup 6 0x13a428286a7062e01c4354803f07220324092816f01fe0274532854b007101c61f980af020500fe01185050d4e026c00f803d05b20c5c27480030d520e4406480730d6a29942a581350072027407f817505921eea01cc8d1119618d42c340238136007c01e82d9079a0c940d1800303b6069c0db802300c205d407d807101fe0fcc353809d0d5213cc18b87128047007c01e81a303b606dc16c800300b605bc07f80af00521aa426780c9114a1ad423480c4803f007c04d83cd01ca046c354835f06421a9c44d89c2803f000c04d86b50b4a007c0d381b30376002c12880cd03fe290413a86a300c605d407d828f05a20fcc35384f10d520e4418b896105cd007e00186b50b4a27dc005824f0eb60674254803913522904154886d0a0a010c0ba805103e6143c1a580850d520fcc34380790999000e04d83cd000602d406680d1007e007c1af83210d4e270c1d981a713761ad42d280750016093c0ce84a913522904154866910da010c028807d03e6143c1a586870046133203cc3bb020d01d604d83cd007a02bc18681a3005a075c03a80611482086404084e48073093c0ce80791481007e04d801f0d6a114400180b507a6229c2bf86a311e217b4126828f0a9e25aa00fc03f00060344066809b079a169401c807f00c20b2452081b70cc61674005803d015e007c3ce83c9010312ec062407f807216943578003008601fc0dd876b00a2064c34784f70a4e12d448a84990a92137a03fc6af013600fc00180cd079a0c9403f86a71016069c02884f90d1d01fe02183f50f560d0c00581b3143100e62d286af013600fc00180d1019a0f343d38081008e0fd428180d500fe00e4005866311b2058c07c40d58b4a0b2452086630b3a2464005407f87ea011c03e807f067a0bac18287570016064c33440c58b4a0b2448b8a4081031a9c04d85a50d5e000c06883cd09f2141c34781bb00a20184520859b0d61014606880cd0086020201fc6a90006033401f805104da031406a8a5a80a300fc02e80030d52026c042869d0d6a1abc05a8051019a0074331800b09ee1e9422588450c1617042ff8549122a1a3c43981a7131606ea062c68f0006026c04286af016a0a3c06240d5807e010c00186a90136021435780b500a2034433188d9051e1a3c062c4f70a4e08bc49784770f4900fe00186a90136021434e86b5016a014406880cd00c20b240db8663007e002a042c0d1019a02d404d83cd00e6011c28282d90eea0c9400581a300e21ddc0ed4073879a0c8435388411385014635485a5030900fe04d803d0d52000c05a83cd0d3a1abc35a85a51352166c2cb86b109da1e9422585ff0a92086448a81d7033e1a3a001c09b000628dc1e68271034e1d4c028808500860314039803f020601f42d282750b2e094400586a907f2266435784ed0936135c2a485ff08961cb2042c085018b027402886a90852026c3fd86a8810b000c3dd8051013628dc13881a70ea60f34039813f01aa1694520859b0b2e09442ff800b0a9200f408183f909c2262c357407381360f3408080ff008e0fe2028c09b00061d4c039800b04a202b413a85a50d6a00fc0288a08807f010c01f80fe80e7058c04d8003146e09c40d3803d015e03fc08183f50d4e13d404285a504ea165c06287bb00e600b440586ae805b0c340d1802c818b169427a809b062e04fc2ff854909b5021604d86f5146e1ad401f845112fe1eec1aa837d0ab215540928734800703cc0dd809b00061aa41c88429010a0eac2148163018a0d4c23f40c582c610a41c883ad0dea02ac0518814810b03cc07e80030d5210a40b181bb034e026c35483910592010c1e68325051e255c35382d7075611fc1758373067e13a44c7400381e606cc07e82c900860db435181bb034e0a3c04d80e504b20214005800d015e040c1fa86a70766031408680030946255a062c9570b0a15f413f408581e603f416481630086018c1b686a3013606ec13381a7051e039412c8085015a1cec4bb81090d4e0ecc0888453018a18ec31982d70406044e13d8581050104464bb8a5c81fb03cc13381b7003a035409680f3036606dc0058111007a02bc16084fb01fd03ce04d80f3057e0b1c07e40f381e60074089800b04a227dc2d280d5025b02b439d814300c20b3401f88808227026c3ad89870b4a035435a811105820184021803f020a0fd452a86a68223026c07eca090d6903ce07982c902c621cc07cc77f0d1d03ce51e803d051e026c06a86b5015e03fc09e803f00c20afc0e486a281ab1c6c354409b81aa03cc147870d0135035607986ab0b5603541f680f911ee29bc0db81bb01f6088403082d102960c8c42f40fb808605d408240f98d560fb407985ab01aa218c51e817504ce0882079c6ab0b5603544fa859d01e60fb447b83dd10c6119c0ba87ba81e71aac06a8a3704e2069c4fa809b01e6126c27684d9062a2714225872d0d56035451b89750d5103ce07986ab13ea166c47b84e10d5d03ce04d86ab01aa28dc4ba827113ea0c8c4e2844b0e5a1aa204dc01d0d49024625684f713d6152448a408190e623640054071933202044cf406b8366093c4e081ed0b1a163c0c8819d14950146128878300a2018404d82c10b1e09d2028c1110f060182015c2371335008e1dd83b5020d007607980510046011c00e819d0d1a03cc011804700d6)))) (q (q (q (ReplayFast.packedGroup 6 0x28c1d6418785f2061a0d9c1b30d1d04e609c868e832307dc0c8426194da1a3a12bca7d0d1d092e42a868e83d707ac3474249907e1a3a123c5f10d1d08f6517868e80ab07dc02a423b83ee151a11bc53b0d1d08d611d868e844f150434742218a861a3a10ec1f70519086e29f868e842f0e2c24a421387da1242106c2250ac5082624a849106ca0e2a0b6c05f02da034a0ffc3e907361c8450d800a83fb075c0ec80470a0d07d62d387e3063e140c02987ab001506ce2d5824f0cc606cc30d82b7008a26da08bc44f119222dc08b847a83e7041404581068337166448c87468247287c23e411f87061874337406f8936153c40186fb02860c64037865b0ca2192446085730aea0e0411a407393ce17ac0d384e68047008c03940fb846203ea035c3f10de5019603585c480a30e6c1cf835b06422604028400f82ba03c4091811f08f611fc032800f06b2101c0cd41f18af608242b941ef8d5201dc0ab41a180061a8209cc5050342259a093c455055a23ac31b8127027107b605f80a9126d07a6047825683cf068434741db8ef607020e9c52b0ae907364468572839712844d741c98d1e0a0c35141c785361a920e1c41f0c32233a0dfc243054a1e820d5c20303cd00ae220839b00561cba024c30b03760122019c373092500c618b803304c202fc0d481ab006106c618b854b040a254c05e41a580ee1a220cfc2830d1d066e3158666832307c40f7821b09bd061e24d82f105ee237209ec39b027906161cc82fe817b0c5c50283d7072e02f439a417f8efa1d120bac3e50e45055e00186888297101420084788287113c48d413f841a06b209ec3e5104d04d61c98421075504c611887a8825b0674028411b8a9e0a22037c54f0632196c328811b0f2615d403783790c3a0ab4492411b8a3a14b4480891b0cc104462968572821b1a84084c0010d55040e0dc81d681fb16ec46140fb86fe15ea060c44d018103e6278854f10e2160448e825f111617ba07bc74b105103d60dc88288123055c156809081e7090c15285bb04fe22c42ab40d582ba1fe2068c42f1011033629184f712a103161cd83e5078902ee1f885c281271bec0d582990df9024605d863708aa04e2042c64105e5020625482530b3d01fe04987ae80fb145c26084bd026215ca03cc0d914e501d62dd828f10e2008e0dd8503004501ce2d481bb0f9209ca038c3e5124d01ae150829f1295016e53b87fc80a7140c53840518952213a027c31704c60f545028635017a161a01fc43d0f6d00be22888aa805b0d141f383248057286c51683c4804b09dc4d0873280470adc423874b1065007e20884148007000c00f80250056008c01680fa80470094015800302ea010c00f802301361aa41c886af07ee1a9c01680ff013a25a2016c04300b623644418175019a014400581bb10b2013c029808280571a3c04d83cd0006007c35780230d520094015869d0d6a169427b8527079a12cc48a8499093615240dd89ea804b009400f80230d3a1ad42d286af00062904164859704a2093c2fb85f9001611a401e8061037e06dc10c81d70326067c07b4025803e008c34e86b50d521abc00186010d6613dc2918025005a290412686ff0d4500b6291809b079a010c11e802b13d212cc0c9849b0376075a015c04305d60bc435383f7070e1dca012c01f00461a7435a80030d5e13dc35486010d66148c347895f045e1f4c2ea8249086215ec351857d0c6a0934259866b14820bc45144023803e000c04d83cd004602bc056800b004a00ac06888d9005a00bc01f80530d5e13b424d83250d1e0fcc28385271279014e1c38506807f007c017802d004a008c05780ad001600ac06888d90d1e06cc1d486af000607741148328805f009401180af015a002c01580d111b21a3c0d9801f0d5e026c1e685a9012100b601580d1004602bc056800b0366026c1e68061005a16a425689cb044a27aa016c025004602bc056800b0056034446c8061003a00b44e0828a805b000c00f86af004a008c05780ad001600ac068824f14821ad403088130d6611040d983f30b1a2084175802d03ae084c0c8402d83261d5a015c025004602bc056800b0366093c00183f3003e1abc07d8105044209c44c3816f043a163446c81910d1e064c3f64025804602bc056800b049e05fc00f86af013609640178047008603d43538a41130e1ad424d84ef062e27e422b889309aa0ccc2ac855505de06b432286668047000c1f980230086009403080d102de0402012c023007a011c00183f3003e00ac012800b073e292a012c05f110606dc127819b03d2064401288f280571a3c011803d005a1ad400f86af000600ac3b386b2805b06dc2d289a913ee2612015c03d07e60074061800b00d60a2a011c00307e6007c357809b079a0074081896d020e03340ba8061036e00ac005824f14821ad440986b308820f2c1e2878105d6163c01189c113c208940c9875713d500ae00183f312da041c0ba80610206033400f86af000e00ac382819f12b60f2c34789c1082e110435186b30b6a1762015c00307e625b4083817500c206dc00f86af0056075c34782170cba008c50d8441090a1acc06287670d69008e2ce858f10a1007e001801f007a068c01186a907e602bc3d887d5020e00b41ce83b7087e05d41a7853900a5008e042809b003e00f416c80030046) (ReplayFast.packedGroup 6 0x21ea03bc6af0d4a01dc06687e702d61d1428b814703322004344419988820fcc11784f70fc205344488496828f1f9c0b58745142608dc110811f0d120d3c0ad86a305920b54147829106be0bfc350411f8fce05ac3a28221046e284c08f40cd8d66051c35786a502b61f840ad82db0fee081c4ac851f0a4613dc50080cd129619943e783470032281c49a863d0cfe0cbc19581990ae60a342ad414785961a2208fc34f05920eac3264077844a1abc0a386a50d5201dc34481a102d61f9c27b89150a9208bc1698a1d125a0a3c08f8360826b0bc41c887e9026a299c52c41478d4a1aa403b86890006089435286a900ee1a24168816b05821f9c0ee820b028d077650981dc85a31a8435286a9044a1abc355839114ce28744968a130d46090c1488a4d04c60b5439a81190b7e1e3a0a3c273028d0b2e352800304f10b1602383f712660b420f7c1ef0d49089635786a9058a1aca10bc4f70ad107760b587e7060e0b041f681dd075a0d7c22182250e521c0c10b427385820c1c17383ad04e60d7a0a3c30705820eb41af82250e520b2c0a382d0875711041f980c307550eee21b852e858b10d440d41dd82d61f9c16083ad092207741af42bf86861452139c225058a018202dc16300b626aa0b8c0df077208d43a5821d06a20b9c11e40df85720d2400e82ff02e2171c0db874f04e60afc128823d0582037a1d5c49102de04521c0c31f0b4e140c27184dd037214341bb4375887605dc109435589e2153c0e9430588960e120eac6a114f61a220e7c34902ee010c07182e90e9608e40ea81cf06a20d6445285630ebe093e185835e849b0ae417f835c80970dd4025419b86a21d2a0b4c2c106bd05561d5824f02aa002c12887f707761a820aac24d10020c142cb81690bc6086c35784f70a2e0eac35180770b2200340cd815502b61fdc457892d07fa0a3c149835f06ba0bcc22582c90a92194c4988355039a0bec4744169860a0eac351824d00ee1aa42cb8591082e11040b487f7115e11ec1478380860b093c40083ab0d46093403b86a902b61fdc457892d149a0eec149816b05b618bc35086f70ad618a4128800b001a01341828417088a10f423f8121069e15c42b7810f0a120732182c24f07561a8c3fb83bb0d420944005800d052624b4526861d0cf60934457816b02b601dc354859d01ca286c1de8327060a1c5c40e84e4877b1a9c1fd837b079a048a127c3ab049e1a841dd83bc87572004509824d877e1acc12683aa877f1acc35187f702aa0a4c4a543bd80ee1aa412082530d46203435587110482097c05a83a707ca16ec28985ec87770a44351423b894a0c44269823b06860c2c26e83ad06410ee615c834905d108560038947042a18b21dbc3a309c2002a056c0ad01350ed645f806881eb03d452241578d66055c50982978d460a5c15388bd115e0b5452b86890c82000c33c86a082af08bc16d87b902b6055c35040dd87ce07d406e43b3878226c21d6c2c1060e0db20bac2c1060e05d21b0c31106b9092602180e3857a0aec030403d800a00f40eb8027020e03fc1f680e2847b0bfc15c835e809714cc216804b05de0d82032ca1303ce08f4124834f0b9e1acc032805107570a6c350406580ca1aca1d3c39b07ca0c1c16082e30f5d0e661f78324872f112c05a8790872b145c29581e7099103761cd826b082603740a483938d220de21c3c54908960db21c2c54906b10e06225835e81070e1c041437f872222541ea437d888e178a106c36d041a0d7a027c3170a96013a1bcc5e508e50dde2f2856486db17d435a435f8bf21ad21aec5f70d690d662fd86b486a311a435a43498c0a1ad21a1c55d0d690ce623686b4858b0b1435a42bd857a1ad215dc2bb0d690cce23586b4865311bc35a43158abe1ad2159c2b30d690ae615c86b48627180c35a43118b421ad2186c5cb0d690c2e2e486b4860f168c35a42ff8b4a1ad2173c5cd0d690b8e1f3872485c3126c4cb402b87e200aa010c01d00410ac606c82b085af004c1a841e58a3a0792107c5cf0e15082e1fb820e8307068c28541518416060a04bc5ab10d102560718095012d047e24d8527045e1f843f984b30af6054417b811e833708dc110834e80f7066c03d42cd8a9221bc35a42c988c61ad20f7c1a50d5105ae30086b482b3056435186a900ee1a24001870f0d4105660b1815914f21aca0acc6a9084e175c2d8841b127620f41ae866702b207bc3508905053225540b589b30c39056620d893b05aa0b4c0ac8884835f02140d742c782920412160c4650d690afe2cb8818822f106408b42b5873a0fcc21c83c4805b00b419f42b191521d12039c58f0b3216ec039407f88c201fc20a42a988c2023214fc43f0f890a3625189fa85171acc144ca030d450a0e21c874884271184109413b814e1aa2070c13b11fe0314070428187a20fb4069427b8452258a13cc6a1038e1aca13bc39b07ce2762133c04303e6274a076c71701d902b6183864a80f70c0c03d80ad073e241a04dc5a704cd01264e18321079a026c0244051938614042528a350f7e014213ac3770af101f6175889700f909be303874484db12d42598197032a1832108c4f1042109ae1cd8768842308bc1084139846a04e2133c0530fc6002a060c0c10e01098e2de867c83bb08941e841db83b607720fbc30507e211041e140a3872a)) (q (ReplayFast.packedGroup 6 0x1c35786a702f2149c3ec886b097212d41758499093e0214355880d10f202fc15586571075021628183eb063e014c393834107460104005406f800e1abc0bc85270a9e126c3cd82e10df615d42b984b3032a08c41a98383121a02a433582ad14e9013e35286a7000e011c1fb8177050a041435180b5054a041c01486ab07220472017c6a7009e058400381790d5e149c35986a1050a007435186890b7622d4153813105e619040178195032e06b43d18743112a1aac05c82c2805f001c0bc86af0a4e1e6c25a85030e8616a424c8583005e1aaa02bc0070d5e12740f2404f8d4e001c000825902c2055c0bc86af009e1aa435986ab00de0372027c007000205e4357852701de04c4355806f022e015c0ca819700521a24048845f009d00a632583ef013600a404240578d5e149c0bc8007022e04c407787d91172149446380571321058600381570d49041e00382a5020d051e2598197046219b208ec98d037e078c1ea81e10cad041e44e800682070c7c07ac2a50aae087c039839681e3007435040ef884a14cc0a340cf800e1d9c35740c18c6a235a00ac307061a0ccc1af4007802a001a057c2e9051e038c02181d7030e0412003c0070d65029618884ab0686137a007c40b0419001e00389bf001d027e14788fd01c5021e1f487c7149605b4083874b02062912042c0470a0602bc0834007800e1abc0b480870622003c00386af06261f9c0bc8527010a1a240ae86f7026204d4353850301821aa404f80b5019e1a8415c8a36813f03ac07780a5013e00dc1368621093e1842067c0b5017e09ac35540c182ba10a40538a0b115a23bc078837312121b12042c5270fce0c4c188801d050a1a843518243026203041bd81350ae607c40a985490c3a0d74340828f0ab609742de808481830a14351801d0d42149c35380c10d520fd406740c18d4e011c1218429014623bc17582f905ee192c35583910ff6098c08e8195018102be4b6874b01e9001600280af0cbd033e3f383130622011c0fa818d01c6074c1af8a45058e0182043c0070d5e05a43f3800f06261abc27680870936001c344815d0a4e05841bd804b026a04c42bd830703621aaa043c0070d5e05a435784ed019e003c00383130fce149c28386a706f61e6c0c9857b045207640ef81a70086202c07180870d55061e05a8018819f1abc00380cf02d3063c3594087860e003c357849b06ba0d7c2a48329010e1d2c0d381fc819f003c00e86af000e1a842758527008e126c18987e7050a1a8c12181690d520fd40c38193019e0c9425982eb067a0dcc2b98549031a038c1c6835d088a20820c6c01d02e6099a067c7e7001e011c183839b1232043c0fe818d0016033c3a0410f860e1f9c189823f0e96038c08741878fda1aba0b4c4eb0a4e126c214879b032a065c47781cb030e028c17b89db0e01003e00786a4823b02742148169096a047437a88e482c3126c27b852702ba1e6c0ca84b30dee04c40b0826d05ae027c0784161830e228a08ec14d02c2047407f81fb03f202d4101837e801f003c4038006831f14c44d5410f86520d7a076c34507320cfa05bc79703b5013e05b804e81531c5c4ae404f809e02a4310862f006e237a027c97b01d900660d38264801f1a9402780070d5e063c0d084f702c61f9c0ac83a90d121a8417f86f714260b6c49682d50d4608b4147829505e618bc30e86530c52003c28c88e91172006417d837b12620b342b9400f8cce1074087800f02420294026418f8d4a001c027818182c6284c3f586a282d323ac22987a4828f0bdc477413586f624c403bc3870ae5013e3598015800e210c35740078d5e01dc1a4804f0fce001c4df82850d46149c00a814d0b8e037c16f82e50216074c35086ab04861e6c05f88790326069c0b44015809e1f9c03b8349002a09bc09a82e90e9608e41a8835906be2294188413580ee0d240278015000e039422087e7007a033414286a3051e060200ac077009e1f9c01e8007002a1aba01ec349047a066c1dc401582761f9c1a4801502160ba43a5823906a20d641af8311114a178c35582870d5100564df8527050a0d2414780e303320b043548015028e1a9a003c04f0fce01dc1a48689003a05dc00383f304de110424b836709220d4416082c504ce0e2a003c077009e1a24357834902ee1f9c003810b05d21d2c11c835106b20d7c18888a50bc6105c35486ab042e1a9c0c7806c800f013c03b868902ee00743f38349057a0aec16e813506ea0c1c16083ed10ae0a041d6890301660d3c003803d03820d0a09ac077009e05e415e8689003a05dc4df82c50d561abc3548527026a1a9a010c01d02ee099c24384810041074e18a836083331a8c0c0c6a111421aaa0bcc4f70d5d05a651c80ee804305e4356849300420dc402a404f809e1aca085c30702d1013e03b804f01be0ee40c08234809f042c03b86af009e0a220c0c6af09ee042c03b815186920544174404f8a4613dc1a4819f03320ba40bb85c702f21a2410082731036281c3e583bb0d421aac21185810afe16c431a804f0fb221e431f818083330d2427b815184521d2c1a883590a92074a08ac2b30439042e03b82b305161aba046c30d08720e74141808d022a1052042c27d04fe07840a8810b0109051e1f5879481c30c44185834306b903361f282c1074e038424840398072) (ReplayFast.packedGroup 6 0xfa42d3808501ba040421e803f03fe02244dc81b5011f0ddc10c81d8810b169c00083e90336065c0cc8195010e1c140c5885702da0e4a03ec1bf000501c60dc814080a30e7410780810296002a013c2c908721242000c001003f000c06c8050800300040018027088205ac09580cd064203640b587450622065c0cd80e7031e04040da82c9003e002c04c864c804f0c4401381bf0d4e0dec27e80d90622065c0cd80e700e202a407a835b001608bc03c88cd0cb2023c0c98191010a01f43e18100810b03640cb89df057e0d3a013c18d037a0194080839d0f8601e401381890cb207a2038c19b032e033a000c003000204ac03886890d4204ac0cd8084825706f405d819d00ff03741a740718d12110406c8197147601c403f81550292037413786a4810b0c84355812b0ea20a7435182850d4901fe1ce83e500fd000600180850d42000405481970336039c06c800b0d56169c51d825501fa1a8a042c1830336065c042818d03cf1a84353800109fa0dec35585a700f9033e0cc807d019d02062e78080800f085400341cf839e001a0f2c3b7000d02b6056800680af015c1da41e1853e001a0efc2b1000d036e06d800680fb01f4003405180a2001a03dc07b000d077613b800683b7079c00341d394be001a09cc139000d071610d8006837f091c003406b80d6001a040c081000d04b6096800680f301e400341bd89fe001a0c2c0570309036606c8006817702ec003405980b2001a0ddc643000d06be16c8006835b138400341a78eaa001a0d1c82b000d067645980068337140400341418282001a0ccc875000d065e2528006832b1ed400341938466001a0c7c90b000d01a602b8068831b1f040034187942a001a0c1c76f000d05f60c18006807700ec003417982fa001a0b4c7d5000d058625f800682af1adc003414b8f62001a0a4ca31000d051e50b8006827b272400341318f66001a08ec9cd000d045e3ae800682132664003401b8036001a083c939000d04164878006820322a400340f59132001a077c877000d03a641a800681cf1efc00340dd8a6e001a067c4cb000d02e626180068153067400340a58346001a050c05705f9026e1138006812314f40034089898a001a043c4c7000d0216264800680df133c00340678602001a032c303000d012628280068007019c35980490d4a000c00380650a5617542d6805080cb001c352868902aa16a4252806500de007c130825680df1a9438a868880cb1a9450780648093019c011c00700460122033c6b300de1a2413c8067010e2754003834907e6129428087bf00f602140ce818b06b60a0c134829f069e07140524087933a019e043806702ee0d24003850103ce08d40ef824905d1019e18880070272019a043c6a1000e129428087bf03ce095c11a82610fa2077c0dc81b500862914030818b0016032c08082b507d20422037c06f0d65007e18682c908720e7400f4085800e1294044406f80de09e2032c6a3000e129428087bf00ca095c0f5800b0622083c130406f80de0214043408989960c2411d4087800e0d2418884a50d4214043df83950dfe1a8c17382b30cb2042c1af859f0d56112c1c78816810b001c21780d50d4e0c0c4ea824a80df001c2528501072a103a033c0070d4e095c12584fd06f601f202bc4af000d012e1f4818b103e002a017c7db0ef100a635580290d4d009634e86a4800f001c35780251026055a012c02f0d4a00944e3402f805e1aba012c0cf004900be40980068057279c15381ae804b001c0ab802b0d4a1acc01781790d5e149c02586a908820a1435185bb00ce1a8400e8057054e01bc3558805037616a40428195032e0094259849913d615242ba85730bd208c4535402585d60bbc25888f90b1209040124085800e1abc40281790a4e12e425a82ef093227ac2a485750bd208c422c406f800e1abc1f285dd073603140dd8a1b0fca02c2033c02b0d66001c0ab86a5005e012c35482850d460c9c0338689027a1d443554067805e012c35484410c0e001c0bb83f3050a124439c86a2809710cc357402f800e05e4357852706f6250c09881f10ae6153401786a110fa1a8c45a804b009f25cc39a402f800e05e41bd86af0a4e15cc2a681f10262250c00086ab005e1a24048831d0c5e0bcc198833505de0bd444789230e6a091423e84790296100c07480e70b120224471402f805e1aa41cd86af0a4e001c4a185a706f605e42b98131064e021c0c5897300961cac2a988b50d4500be003817906f61abc29385730a9a04c44f8811701de0bc44f28195032e198438083370c46028401a402b800e055c35286a70d6600bc0bc86af0a4e013c35482850d4600ac350801d00ea019c3a1896b037a167412881f70015019e00386af02f2149c2a7849b0f3615d40a3857280571a9435982850d4616ec22083f10c0e090c15280670d12203443886ab1212169c015406784b2011c0bb8a43020a12441b981490f2600a4162404f800e055c35286a70d6605e43578527009e1a84142801d0d461a24053805700ea10241d782f70cc2194432080670e8606ec18d86ab0fe209c2033c0070d5e149c3cd889d0f46065409f404f800e055c35286a70d6600bc0bc86af0a4e013c344806f010a06540cb809b0d5602fc0f6883b105a0c6c0338625006d026e003831f01ea0a14351408580de))) (q (q (ReplayFast.packedGroup 6 0x12427889bf01b21aa435086a30852072c00c80390bc6009400784470eda0d9407640258b1a0c1c08e83e10d5500661218125054623ac00c8024801f00041a6800e8073000428b810107fa1cdc114822b016e223441782e8805b04e4000854f028613c4193810d0d521a841e683ef085203e4469812705560bcc32883190a9607342968734804700040d180158036005406c802d00560054344802d0002006c4df801f027613c42a786a90066181c06c8327050a00e443888bb00460a3c3fd89ad082e0f3c2f180eb0a2e05345308574807316ec351403387620442016c01b002a1a2400f813b005e1aa401986a1000226fc0a782850d461aac0e5802c8067006c30380d907d60b04085879501c500be14286a10002153c47086a2803f006c303805301b202ec03f826e802b1a2400a801b003e0c4c06c815d005e08f4225847b08521aa2017c0150d52015c35040158d12000400d801f0626036400a82b9049a074c268856305d2017402f817a802b00bc00d80650d4223140e9809d0f861c1c00a402f803600cc355401f8002007c167802f04b21aac22884f1023622ec2be85b70b721b743d68133144a278c157402f821a007e1e6801f005e00042a7814309e216ac00d82850d4601d445a82a70396025c33181cd0016145c0be401f803e006c019828500021aac08d86a28067074c3848146805b0e4401c401b80361aca015c0df0079008e00084f110e222ec38f88cb0cea233a00dc023003600040d1802280370074000801b02ee0fdc003c049008e01b4003802a804f000421a85af10e222ec42e81370a3614a4053878b0385008e00d802700461aa4014c43506921d8c34486a30f160acc173810b0d55009e41b8023086a1aa2011c001004e0c9400d80290046006c21f834907e202ec032804902c20cec022848301c60d641a7850d027900a600d85af0a6a008e1f8806b030e16641cf8022804f006c0138853028d009e1f8839b03c202ec1a482c1060e1e541a780e3049d008e0d680b080371acc00d842f107204e200dc6b30036008c3548689085e04ec3fd86aa80470124217801b004e20e401140278d120004032815d01a21aac3508373017e1c64016401b8d66009c00d86a90b5600a4344402f809208d40ed81b30212262400582510c3500a60ae80a7104a00bc3514027803600041f381dd028e0194024802701620414020803b06de0e340164027812e1e1415b82b9081a0de200dc3cd0036007e34486a900d21a8200dc1dd07ce051c032842f0092260c00d83070162022c171840d089220e400f4025809203da00fc1db0092026c00f4023825a012411a81db0212076408b8989001606dc2c680d6802b04b403281bb079202941ad4001802a000406d8047035d000600081ef0046005600a8059004a00a40b5803f033606fc00086a900a6065c01381790a2e05ac35280510d4e04041e884fd08760b240198888804f1a84013832702d606fc00086a90622036435286ab045e0e4416982db051e0a640af835f089627ca014c01500b20094014405381b202443184029937e05ac18880d90002065c0cd803f0326171c01482bd01c61d2c029806702f203741a7843b059200ec00583a5144201e2029c1ad00aa0114041402982d60c4406c835f01c20b241a7402780a600a2012c001004e0092033c0a9020d009e00a80590c0e000406c81970336064c0138177050a019c0bc86a10d4601cc152860701b204041ba807080e710ec0804071864201cc07940678002065c0d683f7008e01b4015c1f30165009e00a8059037e1a2401386a1000204ec0cd860701b2064c0cb81790a2e053c14286a70d4613f407d82a503c600aa013c6890d420a143518751004d016600086a90d6610d435087650d4620e40cf81c680a3069435240298622065c160831f03ca0f62013c1030d5500560008015004d005e21480d4802b1a8400a801700021aa418980d90622065c0cd803f032610a402b8689148a00a4353817909fa0dec28b807708f100a600086a901b2065c19381ad015a00a402387f50ff60bac04e818301fe02a404a80cb0015007e033806e802f005400b801e807f0c4418a8070802f0144359803f084e253c218883d10fe0c9c3298017014101460cf86a3104a1aca01fc3110d661a9c21388650d460b9c159852b09fa0dec2b982cd08f1009e0ac86a4802b1a840868027002a169c0cb819b01fa169c0a281970202079c35183a10306083c04080a50015009e0a286a1033606540cb80e9001604340cb85a7074603f403c82550d45007e00086a8802b065c1c040038d42209c3514001803e000c0008197002a0c4401f83f302d6077c01382c900a205bc0464015802a000c01f812b00f60c84000844107e605a40618197033601640808199032a1c14043405983360d340058059036a02a4047407b8002000c220807d01b2065c51d81ff04a60cb201fc07d002a201c35240158006000401f8313002a0fcc0bb8061804e077a00ac03f002a000c189831100fa0364000819700f6066c07383210326138c02a84dd0712088c356834301c601841a7833906bd005601f800107d20e6c0a58003062601f406c807b0336064c1c480550d5a038c00a80e1069d00fe0018001010a11041f9812b0c0e05dc0ef8497042600fc1338362810b000c0cd8001021a) (ReplayFast.packedGroup 5 0x13d40bb815080271a8411a81db033e1a8c1218177069202bc3b283f30d51002e00180050026002c015801701b21e2410e400b800a004c344800300161aca006c28f0709002e00086a1050a1a8c121834900a6036400386a70646006c147809f04be203400680b50d560e9c1608307061e0f8c10683a3034e002a00dc0010d42042c3558317017e075418285768027001400183490ba205c4009401785720d2411a80df05d1004e0008007000a000c1a483230d4e1a2435080290d5205d43558317017e0dac0ea8577051e0c12001c0050006004c00b8001003a13c42a78177000e006c3038285003e0c5c3eb85770ee224742a584db09460a3c12d813f05d218fc11482750c69007e00086b9132a1af200dc0010a9e1b5435d83170aee247412d84da802f004c4ce89bf00021acc00b85c48027000c000854f000e1a9c3448577017e226c3504003800a000c00d801d005e004a00dc0010a9e001c35384f50d5600143448013050a1a8c2dd801b0d5204ec43885e9026e072c46788cb0066186200dc0d907ca1104137839b14360f1408082a90161004e00986b28007000435589bf0d6616bc0018871002f007435082a50391000e0008005137e1acc2d7800706461a2445d802708961aa41f2839b13de067c0014013800214ac2d7835510e222ec42e822b046204dc1ff861d08b5003e20e842d0e690016002801d000a003c00b868902ba036418982ff05720d7c225800714b90016000800f002e0c4c00386a700360a1435180e506f61a844df84f1039629fc00f82bd01c60aec031804302e60014355826707f2275c2f983170752004c4188035030a187c37b81530c2d001600086a106260a14351824301b20c1c00286a9085211e4225836d041a22941a5834d06f900163a586a1000a0fa402580a9015d007e00080070d4e0dec189801f0d56275c2f98317002620c401181850852028c176402380020dec27883570dee09ec2bd401f86260364183810f06be0ba422589b48037000435080d909e21a2406a815d082e00c42f186ab0a2e0c1c09a401980020dec27886b3085e10ac4a4841b1046234c23f857d02a61cd4102893e802f1acc4ea842f0ec6072200ac17906d2021a007c145001e000427880070d4e005c34489bf002a03c200bc007002e1a9a007c6a9001e00740a2800f00020a1400383230d4e1a2435185bb06f626ec1cd85ab054e22d445d844b07c602d40ae81670dee26fc0e5804e802b00042a7814306f6250c2bc8a7f0a5a147411880c11249003e0178144800f005400e8001002a003c0bb83f7003e001a007c015003a00540118001003600b41898285008e)) (q (ReplayFast.packedGroup 4 0xc00281810019000e00186b2801b06840034003800610bc02d40038ba2006400180070002068c364400b81ca001e00181ef00220004007800b000a001c35980d902d61d14278822f0a2e0404169857505920032008c001000a0844005400f8016201c002400b800e002c00786b302d6014c0e2817e801f1a2400080050016056c16d87f712b2081c0b289491402252c330860f126a1c7c09b812f0c46189c008809d009a00dc09080bd082e0314355400b80261acc0e28689001e1a9c0ed800a801f000400281630dee13c400387f906f6284c351892d05aa0b6c30a8293001e18cc25086770362048a005c0650015004e002842f0e2a204434580650bb6145c0ed800b809201ba003c689000e2004002400780021a24002815b117a24a43518a130d66252c15085c4800b1a94001c00b003a0014001800b00261acc4e38007002900261f98060800f000406c8349050a073c0bb8007057a038c15d82dd002e02dc01085e30202229405c82c906da075c2c781c10012105200ac0010692014c06c800702ee1f3408582e907161aac3a5823906a20d641af8209092622942c683f3082e005435481d10722219c07740178002014c06c832302ea0b0418383ed01a6123410683df109a0ecc0ab4013800a002c00185d10026045400080070d4e) (q (ReplayFast.packedGroup 3 0x4a4496800d00020bcc3098131002a004c00e86a6803f05ac28b81010aea0b241c2400b800a00240078003003605ac50986a3149a014c06c81c50bc610ec1a78509125a003450680010ffe0a44121862f05e6004c12f82d50c8e18e40d5800b003e044a001c00302b1001e0518006803f046400340018126000200ec9570001006e06480068017002c063800680331fd400340178ff6001a00ac4a30001004e0d48000802302ac003400989e20002003c6a900070014007800d000a004411780070006001416d87b9029a05ac0044011800e000c5098297023d003e007800d0009003e002829b0d65000e00281630fc2) (ReplayFast.packedGroup 1 0x780050006006c0b580d9001608bc00482d3051e042c00f85e312561aac20b801905d6005c008800705b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479415 : (runProg 6 (evenMask 217) (s2479415,get4 s2479415 0) p2479415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h30 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2479415 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1129,(R u37 Z2281 37),Z3293⟩,⟨(R u71 Z370 71),(R (R Z1471 u30 30) u157 157),Z2462,Z3825⟩,⟨(R Z595 u92 92),Z1750,(R u84 Z2677 84),(R Z595 u92 92)⟩,⟨(R u1 Z814 1),(R u56 Z2031 56),(R u57 Z2925 57),(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1172 71),(R u14 Z2336 14),Z3352⟩,⟨Z444,Z1563,(R u57 Z2499 57),(R (R Z4017 u26 26) u90 90)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2762,(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨(R u84 Z903 84),(R u121 Z2102 121),(R u121 Z3036 121),(R u84 Z903 84)⟩⟩,⟨⟨(R u84 Z183 84),Z1235,Z2367,Z3501⟩,⟨Z509,Z1591,Z2579,Z4057⟩,⟨(R u71 Z742 71),Z1868,Z2798,(R u71 Z742 71)⟩,⟨(R Z969 u67 67),Z2161,(R u121 Z3132 121),(R Z969 u67 67)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2409,Z3665⟩,⟨(R Z544 u67 67),(R u94 Z1636 94),Z2643,Z4139⟩,⟨(R u14 Z773 14),(R Z1931 u166 166),(R (R Z2853 u103 103) u120 120),(R u14 Z773 14)⟩,⟨Z1025,Z2221,(R u94 Z3200 94),Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),(R Z2299 u173 173),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z410 u137 137),(R u94 Z1541 94),Z2475,(R (R Z3942 u26 26) u90 90)⟩,⟨Z599,Z1755,Z2700,Z599⟩,⟨(R u65 Z845 65),(R (R Z2058 u103 103) u120 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u65 Z845 65)⟩⟩,⟨⟨(R u65 Z70 65),Z1182,(R u14 Z2342 14),Z3373⟩,⟨Z455,Z1569,(R u121 Z2523 121),(R (R Z4025 u26 26) u90 90)⟩,⟨(R u7 Z713 7),Z1819,(R u56 Z2767 56),(R u7 Z713 7)⟩,⟨Z932,Z2117,(R u121 Z3040 121),Z932⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1253 57),(R Z2379 u78 78),Z3551⟩,⟨(R Z519 u3 3),Z1598,(R Z2589 u122 122),Z4067⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z2806,(R u71 Z749 71)⟩,⟨(R u84 Z1002 84),(R Z2168 u122 122),(R u121 Z3142 121),(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 Z341 7),Z1379,Z2418,Z3689⟩,⟨Z557,(R Z1657 u92 92),Z2647,Z4153⟩,⟨Z777,(R u101 Z1936 101),(R u56 Z2862 56),Z777⟩,⟨Z1050,Z2253,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1149 7),(R u101 Z2320 101),Z3319⟩,⟨(R u65 Z422 65),Z1554,Z2484,Z4000⟩,⟨Z637,(R Z1761 u97 97),(R u101 Z2740 101),Z637⟩,⟨Z859,(R u57 Z2067 57),(R u121 Z2938 121),Z859⟩⟩,⟨⟨Z156,(R u56 Z1198 56),Z2346,Z3385⟩,⟨(R (R Z487 u78 78) u90 90),Z1580,Z2551,(R (R Z4029 u26 26) u90 90)⟩,⟨(R u7 Z720 7),(R (R Z1839 u44 44) u164 164),Z2771,(R u7 Z720 7)⟩,⟨(R u84 Z944 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3110 57),(R u84 Z944 84)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u121 Z1277 121),Z2388,Z3633⟩,⟨Z525,Z1614,Z2594,Z4108⟩,⟨(R u14 Z761 14),Z1905,(R u56 Z2813 56),(R u14 Z761 14)⟩,⟨(R u84 Z1009 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,(R u84 Z1009 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1388 u92 92),(R Z2430 u103 103),Z3750⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1726,(R u60 (R u56 Z2652 56) 60),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨Z794,(R u101 Z1940 101),(R u56 Z2875 56),Z794⟩,⟨(R Z1072 u69 69),Z2260,Z3246,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1165 71),Z2330,Z3324⟩,⟨(R u65 Z430 65),Z1558,Z2488,Z4009⟩,⟨(R u14 Z656 14),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u56 Z2754 56),(R u14 Z656 14)⟩,⟨(R (R Z885 u20 20) u26 26),(R u57 Z2080 57),(R u121 Z2942 121),(R (R Z885 u20 20) u26 26)⟩⟩,⟨⟨Z178,(R u84 Z1213 84),Z2356,Z3425⟩,⟨Z497,Z1586,(R (R Z2567 u58 58) u178 178),Z4038⟩,⟨(R Z728 u143 143),Z1861,Z2786,(R Z728 u143 143)⟩,⟨(R u84 Z950 84),Z2150,(R u57 Z3117 57),(R u84 Z950 84)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1341,Z2401,Z3649⟩,⟨Z535,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z4132⟩,⟨Z768,(R u37 Z1909 37),Z2824,Z768⟩,⟨(R (R u84 Z1018 84) u92 92),Z2217,(R (R (R Z3183 u30 30) u58 58) u190 190),(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1392 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3756⟩,⟨Z577,Z1732,(R u56 Z2659 56),Z577⟩,⟨Z804,(R u56 Z2025 56),(R (R (R u56 Z2884 56) u64 64) u184 184),Z804⟩,⟨(R (R Z1101 u30 30) u150 150),(R Z2270 u124 124),Z3260,(R (R Z1101 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u7 Z1132 7),(R u37 Z2285 37),Z3294⟩,⟨Z386,(R u94 Z1528 94),Z2463,Z3854⟩,⟨(R Z596 u92 92),Z1752,(R u84 Z2683 84),(R Z596 u92 92)⟩,⟨(R u1 Z823 1),(R Z2033 u39 39),(R u57 Z2926 57),(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1174 71),(R u14 Z2339 14),Z3353⟩,⟨(R u14 Z447 14),Z1565,(R u57 Z2503 57),(R (R Z4018 u26 26) u90 90)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2764 56),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,⟨(R u84 Z906 84),(R u121 Z2106 121),(R u121 Z3037 121),(R u84 Z906 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u57 Z1248 57),Z2369,Z3505⟩,⟨Z512,Z1592,Z2580,Z4059⟩,⟨(R u71 Z745 71),Z1869,Z2799,(R u71 Z745 71)⟩,⟨(R u84 Z997 84),(R Z2164 u122 122),(R u121 Z3136 121),(R u84 Z997 84)⟩⟩,⟨⟨Z334,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2411,Z3666⟩,⟨(R Z545 u67 67),Z1641,Z2644,Z4141⟩,⟨(R u14 Z774 14),(R u101 Z1932 101),(R (R Z2855 u103 103) u120 120),(R u14 Z774 14)⟩,⟨Z1028,Z2222,(R Z3205 u122 122),Z1028⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u7 Z1141 7),(R u101 Z2304 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z415 65),(R u94 (R (R Z1547 u78 78) u90 90) 94),Z2478,Z3948⟩,⟨(R u14 Z602 14),Z1757,(R Z2722 u181 181),(R u14 Z602 14)⟩,⟨(R u65 Z849 65),(R (R Z2060 u103 103) u120 120),(R u121 Z2935 121),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1186 56),Z2343,Z3380⟩,⟨(R u14 Z458 14),Z1571,(R u121 Z2525 121),(R (R Z4026 u26 26) u90 90)⟩,⟨(R u7 Z714 7),Z1822,(R u56 Z2768 56),(R u7 Z714 7)⟩,⟨Z935,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3041 121),Z935⟩⟩,⟨⟨(R u14 Z267 14),(R u57 Z1254 57),Z2382,Z3610⟩,⟨Z520,Z1600,(R Z2591 u122 122),Z4074⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),(R u56 Z2807 56),(R u71 Z751 71)⟩,⟨(R u84 Z1003 84),(R Z2169 u122 122),(R u121 Z3143 121),(R u84 Z1003 84)⟩⟩,⟨⟨(R u7 Z342 7),Z1381,Z2420,Z3690⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1712,(R u56 Z2648 56),Z4156⟩,⟨Z778,(R u101 Z1937 101),(R u56 Z2863 56),Z778⟩,⟨Z1054,Z2254,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1054⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1158 71),(R u101 Z2322 101),Z3321⟩,⟨(R u65 Z424 65),Z1555,Z2485,Z4001⟩,⟨Z638,(R Z1763 u97 97),(R u101 Z2742 101),Z638⟩,⟨Z864,(R u57 Z2070 57),(R u121 Z2939 121),Z864⟩⟩,⟨⟨Z159,(R u56 Z1202 56),(R u14 Z2347 14),Z3386⟩,⟨(R (R Z491 u78 78) u90 90),Z1583,(R (R Z2562 u58 58) u178 178),(R (R Z4032 u26 26) u90 90)⟩,⟨(R u7 Z722 7),(R (R Z1842 u44 44) u164 164),Z2772,(R u7 Z722 7)⟩,⟨(R u84 Z945 84),Z2144,(R u57 Z3111 57),(R u84 Z945 84)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R u121 Z1279 121),Z2389,Z3635⟩,⟨Z526,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z4109⟩,⟨(R u14 Z762 14),(R u37 Z1906 37),(R u56 Z2815 56),(R u14 Z762 14)⟩,⟨(R u84 Z1012 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u84 Z1012 84)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1389 u92 92),(R Z2432 u103 103),Z3752⟩,⟨Z573,Z1727,(R u56 Z2653 56),Z573⟩,⟨Z801,Z2011,(R (R (R u56 Z2880 56) u64 64) u184 184),Z801⟩,⟨(R Z1073 u69 69),Z2262,Z3247,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2332,Z3327⟩,⟨Z436,Z1559,(R u57 Z2490 57),Z4011⟩,⟨(R u14 Z659 14),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u56 Z2755 56),(R u14 Z659 14)⟩,⟨(R u84 Z891 84),(R u121 Z2093 121),(R u121 Z2943 121),(R u84 Z891 84)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1219 84),Z2358,Z3427⟩,⟨Z499,Z1588,Z2568,Z4048⟩,⟨(R u71 Z736 71),Z1865,Z2788,(R u71 Z736 71)⟩,⟨(R u84 Z952 84),Z2152,(R u57 Z3118 57),(R u84 Z952 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1358,(R Z2404 u39 39),Z3651⟩,⟨Z538,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z4134⟩,⟨(R u14 Z770 14),(R u37 Z1910 37),(R Z2832 u39 39),(R u14 Z770 14)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2218,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1468 u30 30) u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3757⟩,⟨Z579,(R Z1734 u33 33),(R u60 Z2661 60),Z579⟩,⟨(R Z806 u78 78),(R u56 Z2028 56),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z806 u78 78)⟩,⟨(R (R Z1102 u30 30) u150 150),(R Z2274 u124 124),Z3261,(R (R Z1102 u30 30) u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),(R u37 Z2287 37),Z3300⟩,⟨Z387,(R u94 Z1530 94),Z2465,Z3866⟩,⟨(R Z597 u92 92),Z1753,(R u84 Z2689 84),(R Z597 u92 92)⟩,⟨(R u65 Z840 65),Z2052,(R u57 Z2927 57),(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1175 71),Z2340,Z3359⟩,⟨(R u14 Z451 14),Z1566,(R u121 Z2516 121),(R (R Z4019 u26 26) u90 90)⟩,⟨Z705,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2765 56),Z705⟩,⟨(R Z915 u90 90),(R u121 Z2109 121),(R u121 Z3038 121),(R Z915 u90 90)⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1250 57),Z2372,Z3506⟩,⟨(R Z514 u3 3),Z1595,Z2586,Z4063⟩,⟨(R u71 Z746 71),Z1870,(R Z2802 u120 120),(R u71 Z746 71)⟩,⟨(R u84 Z999 84),(R Z2166 u122 122),(R u121 Z3137 121),(R u84 Z999 84)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1367 u59 59) u155 155),Z2414,Z3668⟩,⟨Z546,(R u94 Z1646 94),Z2645,Z4145⟩,⟨Z775,(R u101 Z1933 101),(R (R Z2856 u103 103) u120 120),Z775⟩,⟨Z1032,Z2250,Z3211,Z1032⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1146 7),(R u101 Z2313 101),Z3317⟩,⟨(R u65 Z418 65),(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2482,Z3958⟩,⟨(R u14 Z605 14),Z1758,(R u101 Z2729 101),(R u14 Z605 14)⟩,⟨(R u65 Z851 65),(R (R Z2061 u103 103) u120 120),(R u121 Z2936 121),(R u65 Z851 65)⟩⟩,⟨⟨Z87,(R u56 Z1191 56),(R u14 Z2344 14),Z3382⟩,⟨Z470,Z1572,(R u121 Z2529 121),(R (R Z4027 u26 26) u90 90)⟩,⟨(R u7 Z716 7),Z1824,(R u56 Z2769 56),(R u7 Z716 7)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3105,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),Z2383,Z3613⟩,⟨Z522,Z1603,(R Z2592 u122 122),Z4105⟩,⟨Z758,(R u101 Z1901 101),(R u56 Z2808 56),Z758⟩,⟨(R u84 Z1006 84),Z2170,(R u121 Z3144 121),(R u84 Z1006 84)⟩⟩,⟨⟨(R u7 Z343 7),Z1384,Z2424,Z3691⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1723,(R u60 Z2649 60),Z4157⟩,⟨Z790,(R u101 Z1938 101),(R u56 Z2865 56),Z790⟩,⟨Z1060,Z2256,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1060⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1161 71),Z2325,Z3322⟩,⟨(R u65 Z427 65),Z1556,Z2486,Z4005⟩,⟨(R (R Z646 u69 69) u78 78),Z1765,Z2748,(R (R Z646 u69 69) u78 78)⟩,⟨Z871,(R u57 Z2074 57),(R u121 Z2940 121),Z871⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R Z1203 u20 20),(R u14 Z2348 14),Z3388⟩,⟨Z493,Z1584,(R (R Z2563 u58 58) u178 178),(R (R Z4033 u26 26) u90 90)⟩,⟨(R u7 Z723 7),(R (R Z1843 u44 44) u164 164),Z2773,(R u7 Z723 7)⟩,⟨(R u84 Z947 84),Z2145,(R u57 Z3112 57),(R u84 Z947 84)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u121 Z1280 121),Z2392,Z3644⟩,⟨Z529,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z4112⟩,⟨Z764,(R u37 Z1907 37),Z2817,Z764⟩,⟨(R u84 Z1015 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u84 Z1015 84)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1390 u92 92),Z2435,Z3753⟩,⟨Z574,Z1728,(R u60 Z2655 60),Z574⟩,⟨Z802,Z2022,(R (R (R u56 Z2881 56) u64 64) u184 184),Z802⟩,⟨(R Z1075 u69 69),Z2264,Z3258,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R u14 Z2333 14),Z3328⟩,⟨Z440,Z1560,(R u57 Z2493 57),Z4012⟩,⟨(R u14 Z663 14),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u56 Z2757 56),(R u14 Z663 14)⟩,⟨(R u84 Z894 84),(R u121 Z2096 121),(R u121 Z2944 121),(R u84 Z894 84)⟩⟩,⟨⟨(R u84 Z181 84),(R u84 Z1220 84),Z2361,Z3491⟩,⟨Z500,Z1589,Z2573,Z4053⟩,⟨(R u71 Z739 71),Z1866,Z2796,(R u71 Z739 71)⟩,⟨Z958,Z2154,(R u57 Z3123 57),Z958⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2406 u39 39),Z3661⟩,⟨(R Z540 u67 67),(R u94 Z1634 94),Z2641,Z4135⟩,⟨(R u14 Z771 14),(R u37 Z1911 37),Z2843,(R u14 Z771 14)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2219,(R u94 Z3193 94),(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1469 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z581,(R Z1735 u33 33),(R u60 (R u56 Z2664 56) 60),Z581⟩,⟨(R Z808 u78 78),Z2029,(R u57 Z2923 57),(R Z808 u78 78)⟩,⟨(R u94 Z1119 94),Z2276,Z3262,(R u94 Z1119 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1137 7),(R u37 Z2291 37),Z3306⟩,⟨(R u1 Z398 1),(R u94 Z1535 94),Z2472,Z3868⟩,⟨(R Z598 u92 92),Z1754,(R (R Z2694 u120 120) u124 124),(R Z598 u92 92)⟩,⟨(R u65 Z843 65),Z2055,(R u57 Z2928 57),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z69 65),Z1177,Z2341,Z3372⟩,⟨(R u14 Z453 14),Z1568,(R u121 Z2519 121),(R (R Z4022 u26 26) u90 90)⟩,⟨(R u7 Z710 7),Z1818,(R u56 Z2766 56),(R u7 Z710 7)⟩,⟨Z917,(R Z2112 u97 97),(R u121 Z3039 121),Z917⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1251 57),(R Z2377 u78 78),Z3519⟩,⟨(R Z515 u3 3),Z1597,(R Z2588 u122 122),Z4064⟩,⟨(R u71 Z748 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2803 u120 120),(R u71 Z748 71)⟩,⟨(R u84 Z1000 84),(R Z2167 u122 122),(R u121 Z3138 121),(R u84 Z1000 84)⟩⟩,⟨⟨(R u7 Z340 7),Z1378,Z2415,Z3670⟩,⟨Z551,(R u94 Z1647 94),Z2646,Z4146⟩,⟨Z776,(R u101 Z1934 101),(R (R Z2857 u103 103) u120 120),Z776⟩,⟨(R Z1046 u5 5),Z2251,Z3231,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1148 7),(R u101 Z2317 101),Z3318⟩,⟨(R u65 Z421 65),Z1553,Z2483,(R (R Z3999 u26 26) u90 90)⟩,⟨(R u14 Z609 14),(R Z1760 u97 97),(R u101 Z2736 101),(R u14 Z609 14)⟩,⟨(R u65 Z853 65),Z2064,(R u121 Z2937 121),(R u65 Z853 65)⟩⟩,⟨⟨Z141,(R u56 Z1197 56),(R u14 Z2345 14),Z3384⟩,⟨Z481,Z1574,Z2541,(R (R Z4028 u26 26) u90 90)⟩,⟨(R u7 Z719 7),Z1831,Z2770,(R u7 Z719 7)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨Z285,(R u121 Z1276 121),Z2385,Z3632⟩,⟨Z523,Z1606,(R Z2593 u122 122),Z4106⟩,⟨(R u14 Z759 14),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2811 56),(R u14 Z759 14)⟩,⟨(R u84 Z1008 84),Z2188,(R u121 Z3150 121),(R u84 Z1008 84)⟩⟩,⟨⟨(R u7 Z344 7),Z1387,Z2427,Z3696⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1724,Z2650,Z4167⟩,⟨Z791,(R u101 Z1939 101),(R u56 Z2869 56),Z791⟩,⟨(R Z1070 u69 69),Z2258,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1163 71),Z2329,Z3323⟩,⟨(R u65 Z428 65),Z1557,Z2487,Z4008⟩,⟨(R u14 Z653 14),Z1773,Z2753,(R u14 Z653 14)⟩,⟨Z883,(R u57 Z2076 57),(R u121 Z2941 121),Z883⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u84 Z1209 84),(R u14 Z2349 14),Z3390⟩,⟨Z496,Z1585,(R (R Z2565 u58 58) u178 178),Z4034⟩,⟨(R u7 Z725 7),(R (R Z1844 u44 44) u164 164),Z2784,(R u7 Z725 7)⟩,⟨(R u84 Z948 84),Z2148,(R u57 Z3116 57),(R u84 Z948 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1282 u90 90),Z2394,Z3645⟩,⟨Z531,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z4113⟩,⟨Z765,(R u37 Z1908 37),Z2821,Z765⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1391 u92 92),Z2444,Z3754⟩,⟨Z576,Z1729,(R u60 (R u56 Z2658 56) 60),Z576⟩,⟨Z803,(R u56 Z2023 56),(R (R (R u56 Z2883 56) u64 64) u184 184),Z803⟩,⟨Z1076,Z2267,Z3259,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1171 71),Z2335,Z3351⟩,⟨(R u14 Z441 14),Z1562,(R u57 Z2497 57),Z4016⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1799,Z2758,(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨(R u84 Z902 84),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122),(R u84 Z902 84)⟩⟩,⟨⟨Z182,(R u84 Z1225 84),Z2366,Z3500⟩,⟨Z503,Z1590,Z2577,Z4056⟩,⟨(R u71 Z740 71),Z1867,Z2797,(R u71 Z740 71)⟩,⟨Z961,Z2158,(R u57 Z3124 57),Z961⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2408 u39 39),Z3663⟩,⟨(R Z541 u67 67),(R u94 Z1635 94),Z2642,Z4138⟩,⟨(R u14 Z772 14),(R u37 Z1913 37),Z2850,(R u14 Z772 14)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2220,(R u94 Z3199 94),(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1470 u30 30) u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R Z593 u92 92),(R Z1737 u33 33),Z2676,(R Z593 u92 92)⟩,⟨Z811,(R u56 Z2030 56),(R u57 Z2924 57),Z811⟩,⟨Z1125,(R u37 Z2278 37),Z3263,Z1125⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479415 ok2479415)
