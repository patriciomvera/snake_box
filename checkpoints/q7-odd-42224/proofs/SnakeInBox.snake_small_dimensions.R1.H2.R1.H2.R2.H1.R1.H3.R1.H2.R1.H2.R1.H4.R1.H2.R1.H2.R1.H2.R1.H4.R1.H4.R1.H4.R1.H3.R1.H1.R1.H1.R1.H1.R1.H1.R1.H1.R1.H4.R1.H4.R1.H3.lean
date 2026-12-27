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
private def s2482507 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109961363914776) (lf 286725) (lf 286725)) (lf 15369281669) (lf 12175328519692063703106) (lf 7449960491)) (node (node (lf 647185) (lf 13422362691) (lf 647185) (lf 647185)) (lf 16040468655) (lf 8043744303020015894674) (lf 1007715)) (node (lf 84023517546408279781031942) (lf 4501284809600976371738) (lf 68725987057755) (lf 69827176415294)) (node (lf 10805829783) (lf 565315) (lf 1859683) (lf 3342663))) (node (node (node (lf 4630585349) (lf 11543371820) (lf 4630585349) (lf 4630585349)) (lf 11208532105) (lf 7315497029) (lf 68726792478821)) (node (node (lf 5435957257) (lf 16913031292) (lf 5435957257) (lf 5435957257)) (lf 11879702701) (lf 990910679573217476) (lf 1728691)) (node (lf 17593863946260) (lf 69823350956091) (lf 139103322218715) (lf 141304224555201)) (node (lf 2214797329) (lf 97926090784102505085681668) (lf 468429893160960036) (lf 3318163))) (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 778319) (lf 139104127590573)) (node (node (lf 10403094675) (lf 15033172047) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 972865490711117960) (lf 106115691405495) (lf 69825364418591) (lf 3227913)) (node (lf 864779649745617040) (lf 98530627489893313900199942) (lf 495453140528414758) (lf 12482723847))) (node (node (node (lf 110511187370117) (lf 125356808634426) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 117108257235091) (lf 123159664394326) (lf 117108257235091) (lf 117108257235091)) (lf 279253416822489110) (lf 1008925627905638552) (lf 8389607516)) (node (lf 6241394709) (lf 35738356162593) (lf 436900847076114464) (lf 3227943)) (node (lf 1351717) (lf 468418346611146760) (lf 860263) (lf 15033171975)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 10846928735012479320070) (lf 1925325) (lf 16846266603)) (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 12819226791) (lf 51132995510293) (lf 811059)) (node (lf 100615985504407) (lf 12953542829) (lf 8389369947) (lf 141304358887647)) (node (lf 12819095707) (lf 1614019) (lf 7181492323) (lf 3260747))) (node (node (node (lf 2508919334607006007301) (lf 123156845821996) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15637733513) (lf 14832771277) (lf 7315693645)) (node (node (lf 2951695242168969035784) (lf 13893173320) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460881) (lf 990910679573102740) (lf 17114783927)) (node (lf 88520954929301) (lf 69823350956079) (lf 139103322218701) (lf 141304157438144)) (node (lf 6509830161) (lf 112713432342661) (lf 130307497681093) (lf 3285391))) (node (node (node (lf 1368199) (lf 126456051843126) (lf 1368199) (lf 1368199)) (lf 837765199746654370) (lf 1827023) (lf 1135037413930401964)) (node (node (lf 14161207443) (lf 15435874383) (lf 14161207443) (lf 14161207443)) (lf 1466533) (lf 9076798001593970114710) (lf 16980599019)) (node (lf 3959644179) (lf 140200686117047) (lf 123710025195735) (lf 3260687)) (node (lf 1008911880453030032) (lf 7896134315035445444742) (lf 131407143526599) (lf 1597447))) (node (node (node (lf 13490069641) (lf 12885450816) (lf 13490069641) (lf 13490069641)) (lf 3288719403) (lf 1728595) (lf 1076488969238724782)) (node (node (lf 14295441557) (lf 139652339056726) (lf 14295441557) (lf 14295441557)) (lf 855784546461073558) (lf 6241869851) (lf 17249050875)) (node (lf 1302559) (lf 35738289045536) (lf 123710025212065) (lf 3309867)) (node (lf 11611185315) (lf 128106595147913) (lf 7047258185) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 1925315) (lf 16040943787)) (node (node (lf 1433735) (lf 14362894422) (lf 1433735) (lf 1433735)) (lf 35737416622125) (lf 414377900465750036) (lf 2023651)) (node (lf 118209782145171) (lf 1581229) (lf 68725987057741) (lf 9445881521099734106302)) (node (lf 14966841503) (lf 1613893) (lf 15369789603) (lf 3244369))) (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (lf 1044931881714614408) (lf 13758931085) (lf 7315497005)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 3691405347) (lf 51682885648406) (lf 1144050110474928310)) (node (lf 119307817394327) (lf 69823216705591) (lf 1826911) (lf 3227907)) (node (lf 53330676293649) (lf 125908377247941) (lf 1062977070778040484) (lf 3187075))) (node (node (node (lf 40133315338245) (lf 12482797626) (lf 40133315338245) (lf 40133315338245)) (lf 1417261) (lf 5436448841) (lf 8523735147)) (node (node (lf 46730922074131) (lf 17046683727) (lf 46730922074131) (lf 46730922074131)) (lf 11946721428) (lf 123709622509769) (lf 17114816731)) (node (lf 120409073868947) (lf 105015911309471) (lf 140202833862815) (lf 3211543)) (node (lf 2886000675) (lf 44535120453701) (lf 8781695141208057757862) (lf 13422878792))) (node (node (node (lf 3020005381) (lf 13893107776) (lf 3020005381) (lf 3020005381)) (lf 7449468971) (lf 6107619411) (lf 7449944145)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220062870) (lf 6107586587) (lf 17249050845)) (node (lf 6375612447) (lf 12953575585) (lf 123709890896033) (lf 3326271)) (node (lf 15369281699) (lf 7969930299079227113608) (lf 15638257893) (lf 17046683655)))) (node (node (node (node (lf 1089541) (lf 105564659515436) (lf 1089541) (lf 1089541)) (lf 15503646887) (lf 5436448837) (lf 1941613)) (node (node (lf 927837191354318982) (lf 15302418532) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362477613) (lf 117112149942421) (lf 2056403)) (node (lf 7896026205551489900678) (lf 1564735) (lf 6241820749) (lf 9408965512754617893054)) (node (lf 6509830175) (lf 46734143692805) (lf 8634112179769926238370) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 13087719478) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1400875) (lf 8707854109071898083468) (lf 68726792233005)) (node (node (lf 7674638256168252833928) (lf 14227767375) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 122610110881943) (lf 8389615707)) (node (lf 720660063086346376) (lf 69823216672799) (lf 69825498701911) (lf 3326211)) (node (lf 106113677861009) (lf 8412634141899923931268) (lf 1892455) (lf 11543085063))) (node (node (node (lf 9740205138888510980100) (lf 13893058618) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 216197523944275980) (lf 53331750363153) (lf 8523735087)) (node (node (lf 46730922074117) (lf 125358553464916) (lf 46730922074117) (lf 46730922074117)) (lf 34088551858214) (lf 123709622493337) (lf 9372081034554964132026)) (node (lf 2214813717) (lf 140200551833759) (lf 9371950412022486253726) (lf 3277083)) (node (lf 12013854883) (lf 44535120437257) (lf 1908841) (lf 14227767303))) (node (node (node (lf 94567664820356) (lf 125357211287616) (lf 94567664820356) (lf 94567664820356)) (lf 4058562945784431853606) (lf 14295916691) (lf 495455339618631728)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 549473243359494186) (lf 14967070875) (lf 69827243532351)) (node (lf 6375596055) (lf 17248559281) (lf 9445746397716005191840) (lf 3227973)) (node (lf 1351813) (lf 8560262142083443753096) (lf 1925227) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 1695949) (lf 4501501009324950700074)) (node (node (lf 647199) (lf 13423370312) (lf 647199) (lf 647199)) (lf 11745452199) (lf 1744981) (lf 1007699)) (node (lf 87421443301523) (lf 12819325099) (lf 6510321755) (lf 69826371108926)) (node (lf 12819112095) (lf 581699) (lf 6913040483) (lf 3162443))) (node (node (node (lf 2483200005) (lf 13892943916) (lf 2483200005) (lf 2483200005)) (lf 15637733541) (lf 7315628109) (lf 59930565189677)) (node (node (lf 3288604689) (lf 17046683715) (lf 3288604689) (lf 3288604689)) (lf 12953460911) (lf 990910679573217428) (lf 1126035161941164210)) (node (lf 13745371906056) (lf 35738356211759) (lf 139103053766869) (lf 141304291885280)) (node (lf 4362346521) (lf 97926681079912863791333380) (lf 486445941139210276) (lf 3342687))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 10994736881380318601250) (lf 909391) (lf 130307497500845)) (node (node (lf 12013707411) (lf 15034081376) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 9076798002144061571222) (lf 8255266875)) (node (lf 1269787) (lf 140200686117051) (lf 105784551419033653416149022) (lf 3162383)) (node (lf 1008894837821472912) (lf 98531217785703672605851654) (lf 468430992672604198) (lf 12483354682))) (node (node (node (lf 13490004101) (lf 126456320278586) (lf 13490004101) (lf 13490004101)) (lf 130304007577741) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 14295408787) (lf 125358687682646) (lf 14295408787) (lf 14295408787)) (lf 105015642841255) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 6241394701) (lf 35738289045536) (lf 53332622934048) (lf 3309863)) (node (lf 55528357404707) (lf 114912455614661) (lf 7047274569) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 123155503644696) (lf 1597573) (lf 1597573)) (lf 10847144907794593103878) (lf 1794255) (lf 15906726059)) (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 16040452263) (lf 50583239802948) (lf 679987)) (node (lf 118208171548823) (lf 1532077) (lf 53332555767885) (lf 141304358756543)) (node (lf 14966579355) (lf 1630403) (lf 6913024035) (lf 3342667))) (node (node (node (lf 10000343173) (lf 125355869110316) (lf 10000343173) (lf 10000343173)) (lf 15637717129) (lf 15906513101) (lf 7315693613)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 864788446912544912) (lf 1761367) (lf 16577781975)) (node (lf 84122774184073) (lf 69823350956063) (lf 139103053717709) (lf 3162371)) (node (lf 6510092321) (lf 125908377215173) (lf 130307766132933) (lf 3309935))) (node (node (node (lf 1630343) (lf 138550679928886) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 1958095) (lf 1135037413527748780)) (node (node (lf 7748434236364146507923) (lf 15436734566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466517) (lf 123709622509781) (lf 16980599003)) (node (lf 6107389979) (lf 140200686117039) (lf 140202833862875) (lf 3293455)) (node (lf 1335331) (lf 8486430125394151096454) (lf 135805189808295) (lf 1105987))) (node (node (node (lf 13490135177) (lf 13087801408) (lf 13490135177) (lf 13490135177)) (lf 3288719399) (lf 5839167571) (lf 1144045712696787118)) (node (node (lf 14295408773) (lf 125359358771296) (lf 14295408773) (lf 14295408773)) (lf 1107989974220161190) (lf 6376087635) (lf 16980599021)) (node (lf 2214846491) (lf 35738289045536) (lf 123710025179297) (lf 3178801)) (node (lf 1351843) (lf 128107668906181) (lf 7047258185) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 15503515811) (lf 1925339) (lf 15772442795)) (node (node (lf 1433759) (lf 15033172035) (lf 1433759) (lf 1433759)) (lf 3288719405) (lf 50583239688212) (lf 2023635)) (node (lf 118209782210711) (lf 2072769) (lf 6510321741) (lf 9445881521099733975230)) (node (lf 1318945) (lf 46734412161093) (lf 15772475619) (lf 3293521))) (node (node (node (lf 11074183301) (lf 102266795671606) (lf 11074183301) (lf 11074183301)) (lf 127554490237064) (lf 15906611405) (lf 68726792429645)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 3691405331) (lf 47834259308566) (lf 2056315)) (node (lf 119307280507017) (lf 69823216705583) (lf 53332690034775) (lf 3252619)) (node (lf 106113677910169) (lf 117111747289221) (lf 1044961022799544484) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 13087752250) (lf 40133852209157) (lf 40133852209157)) (lf 26941055131685) (lf 6510223437) (lf 7449960495)) (node (node (lf 5704425491) (lf 17047347326) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 123709622509721) (lf 17114816699)) (node (lf 102265185853586) (lf 140200551866551) (lf 140202699612375) (lf 3227927)) (node (lf 6644097059) (lf 40136939708425) (lf 9076843046387410583718) (lf 1695751))) (node (node (node (lf 5167751181) (lf 116561118134336) (lf 5167751181) (lf 5167751181)) (lf 4228243495) (lf 5839151123) (lf 7315529777)) (node (node (lf 47830433718291) (lf 126459138850916) (lf 47830433718291) (lf 47830433718291)) (lf 9076653868811560468630) (lf 4501428942933745877018) (lf 16980484317)) (node (lf 2080595991) (lf 17248559295) (lf 141302345474209) (lf 3350935)) (node (lf 1417381) (lf 8560226109437932765320) (lf 15638257865) (lf 17046757502)))) (node (node (node (node (lf 872488965) (lf 11543273516) (lf 872488965) (lf 872488965)) (lf 127005875298467) (lf 6241787981) (lf 7315742821)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 121510599237829) (lf 2056371)) (node (lf 7896026205551422750854) (lf 35738356244535) (lf 8389369941) (lf 141304359002337)) (node (lf 35736342749209) (lf 55530236715013) (lf 1876069) (lf 3244383))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 1695823) (lf 139104127639781)) (node (node (lf 1204243) (lf 14228774996) (lf 1204243) (lf 1204243)) (lf 1466531) (lf 119311441649815) (lf 8389615675)) (node (lf 972865490711134356) (lf 96111964126363120197550110) (lf 53332690001951) (lf 3350935)) (node (lf 123705863905425) (lf 8412670172895966150788) (lf 61029942616103) (lf 11543830572))) (node (node (node (lf 84122371432581) (lf 116560715481146) (lf 84122371432581) (lf 84122371432581)) (lf 486413501586505740) (lf 5436416017) (lf 69826438324327)) (node (node (lf 5704425477) (lf 126458065109076) (lf 5704425477) (lf 5704425477)) (lf 34088551858198) (lf 119311307448473) (lf 2072701)) (node (lf 6241394715) (lf 7084410014100092207262) (lf 1843297) (lf 3178789)) (node (lf 15235080355) (lf 468418346611163204) (lf 7047274597) (lf 14228185172))) (node (node (node (lf 112161729937549) (lf 126456722931776) (lf 112161729937549) (lf 112161729937549)) (lf 11879702699) (lf 14698602707) (lf 60480387940400)) (node (node (lf 47832446984211) (lf 139653412798566) (lf 47832446984211) (lf 47832446984211)) (lf 549473243359494170) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 6375858207) (lf 17248559265) (lf 9445746397716005126304) (lf 3211591)) (node (lf 1876133) (lf 647245) (lf 7449976939) (lf 105563317338136))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 1679555) (lf 16040960235)) (node (node (lf 647215) (lf 1695811) (lf 647215) (lf 647215)) (lf 12819226795) (lf 51132995625029) (lf 1007667)) (node (lf 100615582834835) (lf 9224227823600260169882) (lf 68725718605909) (lf 141304358985967)) (node (lf 14966595743) (lf 680003) (lf 7181475939) (lf 3195211))) (node (node (node (lf 4630683653) (lf 116559775957036) (lf 4630683653) (lf 4630683653)) (lf 11879637129) (lf 3984911095072614285324) (lf 68726792478765)) (node (node (lf 5436088337) (lf 17047249022) (lf 5436088337) (lf 5436088337)) (lf 12953460909) (lf 972894631594852500) (lf 17114783975)) (node (lf 17593863946248) (lf 35738356211743) (lf 123709890928845) (lf 141304291885248)) (node (lf 6509830169) (lf 117111747322053) (lf 130307766132963) (lf 3211631))) (node (node (node (lf 1122439) (lf 123157516910646) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 1712335) (lf 1135037413930598572)) (node (node (lf 14161191059) (lf 15301640271) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 9076770979996205891734) (lf 8255135803)) (node (lf 2080595987) (lf 106115691372719) (lf 105785658228184424664121374) (lf 3211535)) (node (lf 1008911880453079192) (lf 98531217821735768159698950) (lf 495453140528185382) (lf 12885426183))) (node (node (node (lf 10268844169) (lf 138550948364346) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 123709085524113) (lf 140203773485231)) (node (node (lf 10268876933) (lf 126458199326806) (lf 10268876933) (lf 10268876933)) (lf 105015642742935) (lf 6376104027) (lf 8389492828)) (node (lf 17593931038732) (lf 4362584112) (lf 53332622835744) (lf 3326247)) (node (lf 55528357404677) (lf 119310502125765) (lf 7047274569) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 125354526933016) (lf 1204359) (lf 1204359)) (lf 10847144912192639614982) (lf 1925327) (lf 16040943843)) (node (node (lf 1433745) (lf 14228676692) (lf 1433745) (lf 1433745)) (lf 16040583343) (lf 50583239802900) (lf 67076786634802)) (node (lf 118209782161559) (lf 2072763) (lf 68725987057749) (lf 140203773386943)) (node (lf 12819095703) (lf 1728707) (lf 15504023779) (lf 3178833))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 14832738501) (lf 8389501005)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 52232641372183) (lf 16577781943)) (node (lf 119307280507029) (lf 34638576148527) (lf 1135030266232520908) (lf 3187075)) (node (lf 35736342700049) (lf 117111478853765) (lf 130307497435301) (lf 3342703))) (node (node (node (lf 1122313) (lf 139650191573046) (lf 1122313) (lf 1122313)) (lf 1053944579064430763) (lf 1712209) (lf 1957999)) (node (node (lf 1220629) (lf 16912449615) (lf 1220629) (lf 1220629)) (lf 12013838485) (lf 119311441764553) (lf 16980598971)) (node (lf 10404369013426501148690) (lf 140200686117023) (lf 140202833862871) (lf 3326223)) (node (lf 2617548835) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 1597575))) (node (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 6107603027) (lf 7449976913)) (node (node (lf 954846693886673028) (lf 126458870415456) (lf 954846693886673028) (lf 954846693886673028)) (lf 1107989974220161174) (lf 8255168603) (lf 16980599005)) (node (lf 2214846487) (lf 4362469408) (lf 123710025113761) (lf 3326257)) (node (lf 15369281699) (lf 128106595131529) (lf 860233) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (lf 12282355879) (lf 1053962173398220994) (lf 16846250155)) (node (node (lf 1695903) (lf 15033983072) (lf 1695903) (lf 1695903)) (lf 4362477615) (lf 121510599237843) (lf 2023603)) (node (lf 6715326495144419672198) (lf 2072749) (lf 8389402717) (lf 9445881521099197104318)) (node (lf 2214846489) (lf 55530505183301) (lf 15504007331) (lf 3342673))) (node (node (node (lf 13221666949) (lf 105565330604086) (lf 13221666949) (lf 13221666949)) (lf 127555161342088) (lf 14832738445) (lf 68726792429613)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 3959840803) (lf 51682885550102) (lf 8523849851)) (node (lf 88520954912905) (lf 69823216705567) (lf 69825498701915) (lf 3285391)) (node (lf 123705863954585) (lf 125908377182341) (lf 1062975421309026468) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 109963645616186) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416811) (lf 53331750395921) (lf 8523735143)) (node (node (lf 1677893637) (lf 117661971955796) (lf 1677893637) (lf 1677893637)) (lf 34638307680295) (lf 119311441666201) (lf 16846250171)) (node (lf 119857371898002) (lf 140200551866543) (lf 8265145767599913156766) (lf 3277079)) (node (lf 15235063971) (lf 57729796874311) (lf 9076870068535266164902) (lf 1105999))) (node (node (node (lf 95117487743109) (lf 117660629778496) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 14430150867) (lf 60480388137040)) (node (node (lf 30238650343447) (lf 138553766936676) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 14967087323) (lf 1153060609606910172)) (node (lf 6375596059) (lf 141300197744817) (lf 9445746397716005191888) (lf 3178821)) (node (lf 11611185285) (lf 8560262138234951729288) (lf 15638241481) (lf 94568200896536)))) (node (node (node (node (lf 1409359877) (lf 13087637548) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 7315529805) (lf 8389501035)) (node (node (lf 2214731785) (lf 15436636262) (lf 2214731785) (lf 2214731785)) (lf 4362477585) (lf 119311307415701) (lf 1859795)) (node (lf 1253401) (lf 35738356244527) (lf 8389369933) (lf 141304359002305)) (node (lf 53328528793625) (lf 55531042086981) (lf 486445941139456068) (lf 3277151))) (node (node (node (lf 73735) (lf 12214460470) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 663631) (lf 130307900350637)) (node (node (lf 1812127763) (lf 14362001487) (lf 1812127763) (lf 1812127763)) (lf 1466515) (lf 122609976533143) (lf 8523833451)) (node (lf 972861642219094152) (lf 96114251527134608856825886) (lf 69825498701855) (lf 3178761)) (node (lf 123708011454617) (lf 1630279) (lf 61029808136231) (lf 12214255623))) (node (node (node (lf 9731907717) (lf 117660227125306) (lf 9731907717) (lf 9731907717)) (lf 486415151055273996) (lf 6510223377) (lf 69826438324271)) (node (node (lf 10182981044251920580612) (lf 138552693194836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 30239925518358) (lf 123709622395033) (lf 68727664902236)) (node (lf 6241345557) (lf 9371810785588751483038) (lf 53332690051105) (lf 3309861)) (node (lf 15235113123) (lf 468414498119122952) (lf 7047274597) (lf 14362001415))) (node (node (node (lf 112161729912964) (lf 138551351017536) (lf 112161729912964) (lf 112161729912964)) (lf 11879702695) (lf 14430134419) (lf 60480119504944)) (node (node (lf 47832447049751) (lf 139654889193596) (lf 47832447049751) (lf 47832447049751)) (lf 549473243359428634) (lf 1810525) (lf 69827176546398)) (node (lf 3468267126628559306774) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3227975)) (node (lf 15369281669) (lf 745551) (lf 7315742763) (lf 10201096216))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1794253) (lf 15906726115)) (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 46734814781461) (lf 811091)) (node (lf 118207768879251) (lf 1581243) (lf 6241869909) (lf 141304358985919)) (node (lf 10671579287) (lf 811075) (lf 6778806307) (lf 3244363))) (node (node (node (lf 4630814725) (lf 117659287601196) (lf 4630814725) (lf 4630814725)) (lf 15637815463) (lf 14027432133) (lf 8389501029)) (node (node (lf 5436219409) (lf 13422420040) (lf 5436219409) (lf 5436219409)) (lf 11879686289) (lf 990909030104334484) (lf 17114783959)) (node (lf 17593863929864) (lf 69823350956087) (lf 139103322218709) (lf 141304291655872)) (node (lf 4362346513) (lf 125907840344261) (lf 128108474425541) (lf 3244399))) (node (node (node (lf 1237127) (lf 125356540198966) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 1695943) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 15302516836) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 9076798002144061472918) (lf 17114833147)) (node (lf 3959676955) (lf 106115691372703) (lf 105785658223678075989245982) (lf 3244303)) (node (lf 1008911880453079184) (lf 127008023060679) (lf 128108608413863) (lf 12886007872))) (node (node (node (lf 110511187435657) (lf 139650460008506) (lf 110511187435657) (lf 110511187435657)) (lf 8707655931444491223180) (lf 941365585509941392) (lf 140203773452463)) (node (node (lf 117108257235077) (lf 138552827412566) (lf 117108257235077) (lf 117108257235077)) (lf 135801968320663) (lf 8255152219) (lf 141304224768237)) (node (lf 50579682574356) (lf 4362584096) (lf 53332488618016) (lf 3195179)) (node (lf 1315075282931302404) (lf 110514274869385) (lf 860261) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 1794243) (lf 16846282987)) (node (node (lf 1302663) (lf 14362001475) (lf 1302663) (lf 1302663)) (lf 1450033) (lf 46734747664404) (lf 2056439)) (node (lf 100615985488019) (lf 16980074669) (lf 6510321749) (lf 9445881521099734106334)) (node (lf 14966579351) (lf 1859779) (lf 15772459235) (lf 3211601))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 15906480325) (lf 8389500973)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 3959873587) (lf 51682885648454) (lf 16577650871)) (node (lf 88520954929289) (lf 34638576148511) (lf 1135028616763703500) (lf 3195139)) (node (lf 53330676293657) (lf 125907571875973) (lf 1062977070778040516) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 105565599039546) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064422562) (lf 53331750395977) (lf 7449960551)) (node (node (lf 1677893651) (lf 16913129596) (lf 1677893651) (lf 1677893651)) (lf 1351829) (lf 119311441764505) (lf 17114816747)) (node (lf 102815008776339) (lf 105015911309487) (lf 123710025162911) (lf 3326229)) (node (lf 2885984291) (lf 1646665) (lf 9076870068535266394278) (lf 13422362631))) (node (node (node (lf 3020038157) (lf 12885549120) (lf 3020038157) (lf 3020038157)) (lf 7449485359) (lf 5704933395) (lf 7449976881)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 1107986125593821334) (lf 6376087579) (lf 17249050861)) (node (lf 4228128799) (lf 12953575601) (lf 123709890961569) (lf 3277119)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 128108608659657) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 102266124582956) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503581351) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 15301640259) (lf 1695919) (lf 1695919)) (lf 35737416605713) (lf 119311307530437) (lf 2056419)) (node (lf 7895918115861830975622) (lf 138551351525548) (lf 68725718556749) (lf 9445881518900173848766)) (node (lf 4362346527) (lf 55531042054213) (lf 15772442787) (lf 3162463))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 127555161325704) (lf 15906480269) (lf 59930162339885)) (node (node (lf 14027202705) (lf 139651399532616) (lf 14027202705) (lf 14027202705)) (lf 1499315) (lf 135804653084887) (lf 8389615723)) (node (lf 119307817394313) (lf 69823216672815) (lf 53332690034719) (lf 3293443)) (node (lf 123708011454623) (lf 7822338331541218279556) (lf 1062977070777794724) (lf 10201653272))) (node (node (node (lf 9739988966106397196292) (lf 12482895930) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 26941055082509) (lf 6510223433) (lf 7449927727)) (node (node (lf 5704458261) (lf 123159530176596) (lf 5704458261) (lf 5704458261)) (lf 34638307581975) (lf 123709622493385) (lf 16846119099)) (node (lf 119859250970779) (lf 140200551833775) (lf 9371954918371161129118) (lf 3195163)) (node (lf 11476983971) (lf 57729796874309) (lf 9076870067985174806694) (lf 1695879))) (node (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 7449600047) (lf 14698586323) (lf 60480388137008)) (node (node (lf 47830836387863) (lf 139653278580836) (lf 47830836387863) (lf 47830836387863)) (lf 279255615845777434) (lf 14832853203) (lf 2089087)) (node (lf 4228112407) (lf 12953460897) (lf 8302034753247350751392) (lf 3195205)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 128108541542600) (lf 100065759117336)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 6241755205) (lf 7315742765)) (node (node (lf 3288473609) (lf 16912449603) (lf 3288473609) (lf 3288473609)) (lf 11215908654132681342992) (lf 121510330671253) (lf 1859763)) (node (lf 144128933447761928) (lf 35738356244511) (lf 123709890978005) (lf 141304358772929)) (node (lf 53330676293663) (lf 55531042021381) (lf 486445941139456036) (lf 3293535))) (node (node (node (lf 188423) (lf 13893025846) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 647239) (lf 139104127590605)) (node (node (lf 10134659219) (lf 14362992726) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 972865490711134344) (lf 96114251522628260181950494) (lf 69825364451415) (lf 3211529)) (node (lf 123708011454609) (lf 56630687899719) (lf 495453140528414790) (lf 12214919222))) (node (node (node (lf 10268778629) (lf 123157785346106) (lf 10268778629) (lf 10268778629)) (lf 11879686315) (lf 101553310987325458780586000) (lf 69826438291503)) (node (node (lf 10268876947) (lf 139652204838996) (lf 10268876947) (lf 10268876947)) (lf 34088551759894) (lf 1008925627905638600) (lf 8389607532)) (node (lf 2214764557) (lf 1581121) (lf 53332622934096) (lf 3162407)) (node (lf 8338730055520019054755) (lf 468418346611163144) (lf 57731273498697) (lf 14362402902))) (node (node (node (lf 385041) (lf 139650862661696) (lf 385041) (lf 385041)) (lf 12819243183) (lf 14698569875) (lf 59380607877168)) (node (lf 84023517438318590189256710) (lf 549471593488007194) (lf 53332555817045) (lf 69827176546366)) (node (lf 10805829787) (lf 1597507) (lf 9445746396616225063072) (lf 3293511)) (node (lf 15369347237) (lf 876623) (lf 7449960547) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p2482507 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4c43f8485116e1b3443389f111f617cc3c18a53862a20c23c1c6970d1e0a641b28677063619343c1884c94a3177451f4a4b88d61232242c6e909091bb621885b4890b1b1c45288d3139a121447b863f06261bb418a887f10621a6c34b81fb0b6a0b441c88427019a0a644c2899b11e223a41b68193034615fc2698812890b17a4242473188ae159a242c3970d8e229446989cd082e228c3f888d10d661a6c39881e105a20c540668831091e124c0f281e30d0e1a2c236846f14961212527c18902ad1cce0f082d08e63264c2d080db01a61a1c2c285870006122c39885070e661e1e3c38400949b068c1b34a4b8c46246a524c46b0915291e2c1859c948b04342624a43872e17a42d14a41835e048251fc5830c56167a4c9c9930b4128f618d836694770e5c4cd4a398a1e0e5c2494a378722124a51ac121146703bc1764a318d2e17d42d84a2f82220bba516c10d05d928ae14c836c94530a640c9836c944f04bc116478984220baa39ac4010e6a1e22127c28303ae093a512c3af0b65288e077812094431a042cf4a1d93fe07f450e4a1f856e0bba50ec2330b6216cc217802f076d24fe0da893e94370adc50cc10d05dd285e2c686ab078e17bc2e94a158c5e2452509c5f1045d284601f804105b9283e24c83b6941b167c505c6810dbd280e2918a02941306e4154837c867f021c19f876f8e921ea43b74a078c4e1b7a502c1fd0465280e23b84a6940316341d585ef0b6527fe0fe83b50b6527f6084809893f7064c1b349f9864e0d924fbc0e7094927d603083ad07e91e0e10c85ce8e5b1cb43c18400890b1a34242859c93e7195429c870293e3160c2cf49ef88ba19fa4f6c3cd0be60f224f5c6b50dbd07260c48152838b071404581c88bff17ec2ff859c8317062c27c855693d311ac25849e787ba02841ed49e58b0617024f1c6c105f12786342870093bf0cc416d49dd88d2130a4edc3ab0b5d276632a867493af1abc17649d5878e13224e9c5910b611e163c28400813b1aa4176401f8e3600762a686a70e25006e00d801d013a007c0b249d18a721c022fec35305d9096610a834f05d1090e12c825d0bfa090a4e7c31906d1273636486cb0829272e1a5834d0131272610a8098938f07b411946418c8216c24e2c58d0b65270e30c84fd0de92706354835905d926fe217842d0de926f610c823293771b1c37a49b981be0b421b1c31b06c526de3698304936b0f1c35584c493671ad431a86de935711e4252401f803e027c04e836c92f7146c4a0c6bb0dc1014634186e0809f1a442d8401f809a006c00f804f00a2027c4a087fb100226ac2fa880d12f60c443fa49ab93560c4c408862f04b926ae3fa82a5131b07cc11b494181de014404d801d0042013400c89411356263443649b1875616ca4d7c21105820bba4c6c7c710e221ac4c681f3130a21dc26e813f027a06d406f8099002e0a84107822c935b084411649ab862225024d4c6a90e21269e2c185dd0b41269600b89a387120e2c1fa4963842a258c1a2899d8d2a0bc24c8c21105820ba24bbc27f12e7060c04c4963868a0ba24a0c0a1013e014400f801b003225cc44187d110da207c4aa8313116a25042ec862f0cfd250618988b5134622c44b1894105a125ce0778051003a0084026897712e620624c5c2a3013125ce4b98829130a262a4bbc0ef013e007c00e80210036013400c8143133a26444bb49a38c6a09724cec5f503f626741c4838f0b6526764b785f503f601244ce85b10c3209724bbc97112ee261446c49a188ee128a4cfc3f707ea109c1dd499d8d3a1a7c2c8801701be032a4bfc69d0b2225fc252499b88d6123a4ccc51b0dc9265e35384c28eaf1ecc3ab499581c625f24c9c687091d264631585e70b45263e4aa82d09317262c40f498d92e221ca4c5c9711049262615281f30459261e26d80e10279261628784928ecf1ecc3b3498383e620aa446c88d002d26063ed88bb013125fe070801692fb11e4065497b8c560972429c8530f86005a4bcc71b10ed25de475897709ba04fa4bbc879037a23aa4bac4d901d212a24b9c4dd037a04fa4b8c0e909b604f24b7c5f503f608ca4b6c18b02a925ae198870092d3021c20087450f661e124b3c2eb05de063408b49658d3a125c2d9496383f622c24b0c4750989257e287895d8356158a4adc2b705d9256636686a292af16342f885ce92ab0af415d801692a7061c063811492a3068c1b6494f83e2080400b494d88ea130a4a5c2b704320bac2e985d50b260a34335494988ea12fa4a3c6190dbd25160708479094525063e8888301d2039406f80170b2216cc4a085b09287146c3704941885e0eda49fc1bb013124f6235893b8a36123249cc08700b21d0c3d8873c926f13f4372474d8f021cee043873b0e9924d628a85629267080c11649318722123a497c1af06cd24b60fd82d092570c6c494c1ab06cd249e0ea8598924b000c043872f0f661d12491c0030e661cc2490c5230a56105248fc0ef05b52476045808d06b5246e00184010e621ebc3c34919819a0b4248bc4130a5d1ce6001873b0e71245635d86de8ed71d0c3d8876a922707ac0fc80168823104400b49118d120b62487c0f90965243610386570b81242e258868b05b5242622985130acd241e28185330ac524161d584a09207179c2f088f292030c6c47fc29906c9) (q (ReplayFast.packedGroup 6 0x1ecc397475f8f661dda3a1c7b10e851d2e3d8875e8e8f1ec43cb40878e96021a3a1c743010d1cde3a3808680071cdc0014a6d807e29b250ec00b1439268e1c38a7292ff0e3c4bf499f9346267a49cc03d12712a563528a9492ab11dc4aa4a0f8712283a4fac4db13e927c62ee89f093db0e2c4f64259857e09624efc2af13bd25be035896e84130104104420b8082082a106c04104190e8e1c083a28cc3110c33045478882151a2a1c4410a851516220854487430e041d04059807a016202bc03d00ad0f1602183c48787010c1e143c180860f0222fc43d08bd040601f810081ff00fc07f476f86a61dba1dbc389076d01b6022806c88cf11142334117808e045a08dc0470235045602381148233011c08c4669889619a210fc049043d155e224855689030e3424043b987120ee2335c44b0cd5249e1c789268b330e3c2cc4559889215622aac4490aa90f361c583cc87930e2c1e443cb87160f2a545c287151504d60228134831711240c54953808e254a572c449088a2b9257cc65513c92bde53786e095eb15342bc4af38d560f1c2e64af188d603e42584a75878e29d23a4c749010d2bbe32687188edf1aa4369871886771dbc19d4aed81f20b724e2c5f113892bae34885b495d316342d8472f8e5e000a573c05d04592b962bb88c295c70e5c1ee4ae18caa1bfa56fc50d0db92b762ad872292ef02cc4bb4adb8b22077a344c6890b3d2b66077820305b92b5e02f813e95ab250440b4ad38d5e044c1764ad1808e01243f986a905e5183e3078713042a1a6c1754acf821a1302565c7c301320afc56547c390b21f0a566c6b50dc52b2e023804905d12b2627e8940958f25044274ac580ca04e2561c3430e292b062a0853f12d12afe533885c957b198c38844c7889211142be44c189821a4c2634abb81de04ea3d4c33d0edf1dbc04347498f521d2255cc85f10ce14e442e4ab783ea08da1ddc3890775121e34384870b412ad608384c2956707dc4e24ab189fa2a42557c0ef13d1272617682eb02122722556c105027113de27b84f5097d2aae0358140868b0d1c1a2809895531a64387498b8552262a307c6a90e2a1c4c225869b0c1e0bac10c8668954f0d5c1ac8098954b11942be4aa3821a04fa38bc46b077e12ca05cc06501711c5638b868f0e29245e20489169543163c2d84a9f8dc22a76341848a953711ac2594a99805e08b254bc4570cfd2a5610b86670b9d28160318a04952718bc3724a918d6a1b823e1c7c301312a3e077853109852a3635786a2951718441254a8783fa16c2542c069046929f62388533095d298e35a87008e571ec439580028ef31ebc3bc478b80d608d23a0c7af0e81071635285950d45070e26284c708f6155a09ac0ad005604d403641378f1622dc0c1818102d2064c3f888a311a2298c47881c310fe071409b8135150e29f45424a878a2a0db41b386e10ace09b435c86b7089e11644b44a8591fa21fc1b6873106ce143c46f84a30d421a4c176884d0636219c18782991061071653181c5038706cc0e14a818d7629ee28a86e094c706d40e1478b80d6070a200c78b0801263e157831b14cd25ce23a84cd0945255629184fa87db11641ef422b85de0bb4144897283870fb40e1802d05a2070c016802f0456064c34f82b9056e16cc433884d11ee255447e86bb131e28f443f498f86221b7c31a883092ab0c4c43f819312270c5453141c387da02b40c9804d10261fcc452806d12aa049c09280ef015a204c3f988a511a6263c42680f911d229ec54082d1060e244c0e1847d01ae134406588df02ae147c2514a818fe602b446988a501de204c4c7884d01f223a40e08a7b82fe0b44489847d0195263e0568a7b131e024c0e04a7b815a258c4c7c099030615be174822105a10fb60c9804d14f6204a115c193009a204c53d83ed0456018c3f988a5131d0fb63f980ad07da0134409806d005a08a42b78a8095070adc168456f8326204c09381250ade2a0c54384a68adf22dc0c984fd0ade2a12544c3670636219a543c0ef0d421a4c23a82ef11d203e44264a858e6223c2541c0d711bd2a060c98a7f11be035c0934a7f85a21a842524a7d89fa1cc253dc0cd024d29e631386e487db00bc1f6806c94ef1a3c1754a7580d60fd2539c5890b16246a538c50d091929be341848c94db03d40788924948f0e5c5234a6b88ae0f82534c3910c3216d2533c0f905b529961df85c2939b08444b3476b853e1dac043494f834a159a490c6e90f051b9e3c186e70d8e234c36488a5090a237c49089cd0fe61a6434b83b10b6a129c071894e8f071b1c3c18313062a21fc531ca2b10611d163a2808694c30a6452a4a318b0616fa3c1c6c711a61b24452848511be24844e681931462204c3c188f10356297e189887e94631b1c18981a310fd1e0e34c84d90afe109c25044858d8e229446989cd090a22dc518878311ed28c631f81fb14611e0e363878310260c4c43f8a5d862a20c452bc1a314551e0e3c181e10d8e0c4c43f8485116e1b3443387f3114a1a6c035831505a2037c072801714ae08b41018211109a296e157831b05b1295e363887f0d9a219c364869b0d2e295c42682af063629640ef820305b1296613d824c94af1b34363869b0d1e084417782eb021209fc1ae47838bce1e0a52ac1ab06d91e0e363878314a718ac52947838d8e) (ReplayFast.packedGroup 6 0x70c350819115a530b617583190e0530ae0a080bf023530a622b8564984f0a641b54c25853a0db260dc6bd1835308e23584ae98430ca414a836a96c3186c5b04c1f88ea128260ec65515c21c0c35e8b2098371afc4b44c19809a0a3c1164c178d0e16fa60ac5930d45304e29184a298231afc37e49f7875a27da58bc45d162d303e07c8a670d1612c2606c62b0ced302e3418bd89813035c51c4c07851a19a2602c0e301d6214a601c90d14d9273615d89cc9803181437a4bff83f210425fbc2d114fe0af415d8bf697fb16342e94bfb81de14c45394bf98d42128a5fbc3b507112fd641986bb10952fce0aa830497e30c940cf836685070a24145871084970a0c0eb824a97df19b41ed4bed856e0baa5f5c3c10efa1e1a547c121151e158a5f4c18102292f9e2518be5806a0ee24fec6850dfd08761a282eb05da08744fe4be385820b0c1c442b185620acc397475f87421d7c39f4be187562f742d94bdf8a9a25225eec69d09492f6e332871097b314e437e4bd789262d5c1c9896897ab1674343848a97a708043d7432f865e0cb439b4bd188fe0af43514bcf82962dc25e6c51b15212eee4608bba979705b40bc856282d70c7c0b58366914b0ad4452416b82d60bea5e4c5850b392d9615780f516c92f1e34385c2978b110c21f85810b1a16fc4644bc38f0e161c4914bc186621bfa180c33106012efe236848a8cbb197437f4bbd8fe2228c4b44bbb8fc2224c4b44bb9835a0db25dbc28f0ced02761a4809c976b145c31686dc9767029433f4bb1857a20725d7c3850702122a508ca110f792eb621e84430ce92eae2c685ef0b612d265a48b7712d12ea641087b9103625a25d3c0cd12612e9646288970fca25a25d1c47b0d45275635589d49743193c2df4b9f8b2216d20cdc19b06cd2e760d2812096cb0cbc16d4b5996b22d9431487768f4b1e943304b9b919e0054005801310712e662988700912322ec4484b97835e0db25cac17702412e4e0d18120972306a42b34b8f8e5e248c3a286530f0d2dae5b582af106d2e3601f803d02492e2e29b856297131c7439088f092f325e443f4b87887a110c33e4b85883610642494b838ef20e8a5c0c38d071e1a8a5bfc4010e5a1ce43ba82b5114a0e8a5bec43d088215925bdc48d083e123a279c46d0296141c5b984f296f32dcc2a14b77870a0e042474b7583360c7c1b34b558d822dbc5aa812096e711b4272848c96e311b427f853509e52d56360817916a92dbe0b781710e012db622184410df92dae1c283870d192da6360853d16a92d9e36083330cb21bfa5b2cb590b460e743bb4b638c9a173a5b0c6290f0d2d7e1908b3696bb14c45adc6550df91e4e22f87930ec52d6630d85850b3d2d5e23684ff09192d5619a870096a70e9c2f785ae96a3050c29884fa9123002c4484b4f864229325a6c8291696209a58ec87116392d2e2358b3e969300fc01e8122968f1b0419089d0968b18143344b4385d60bbc0c68b41817e045a59fc0d7167b143c2464b3b8d82274259cc20114492cde3608ae0966b17342e9828b0cd52cce140866896630c841b24b2f88b2113c5904b2d8b1a19fc33e86190c9a16bc2e6839116570ef41ed4b298a1e06ac2b34b278e6e1df41e14b258b06170a587c00b161d2c8e226867e964314d429e89689627002c5894b1f88de123258ec0150026002c3f34b198c56290a384c4c1098a1c2458c4b1b857620e258cc69d0b992c5e2298968962b000c3b482409627004c00a87ae9623186433f4b0f802a004c4294891802a2242586c5310ac52c2e3ce8542924b14c4389474d847624921e2c43f0e9a0f12584c2990cfd2c1e2d985b1085e0eda582c6a50cc61732581c69909452c0614a861d12d12bfe33185930c2d2b2e15382a11595091615f824503d208440ef869105de0bac084834f01320194153822c95fb0384082814f02720964032809895f71b5c27d4a738982130c35583ca941f163c35149b7857e0d4c4db49ed858e0b142074955886610bc253494b8b0a1a32452c5870d19053e16384790206053c06548a18dca1b7c284851d0d6e1e1a44ec699094922660a08139099e046a44ac6a1094d17462e886910ba905460a8840e9123004c3ed488d8d420b14441c389094d21ae356894a802f1f8c00b48398fde220a3ffc7b70ffd20763df88388fcf1f1c43547db8fb622323e8c7df10391f263f587c88f671f9c3d947b18fe61ec23d7c7bb0f5d1e863e887a091131b2c4aa4887806a283a3e6c44713d910563eb84148f2f1f543cb477380761dca1c5c04b07150dfe3e5837e879b111c1e643c9888e0f221e5c44707951e7e3eb879e878b10fc1e243c3887e0f0a1e0c43f07810f161c183c487870e0c1e143c187060f0220ac7cd0829005600a84148017002c20a40138026105200bc895002d220e45080168fff1ffc00b48399072005a435c86b002d207644880168f93227400b47b39132005a3d8c8a5002d1ebe40e80168f43220c00b479f9112005a3cbc887002d1dce3e48016881f103c00b438b8716005a1bfc37f002d0e361c68016880b101400b43898712005a1c7c38f002d1dc63b987708edb1dcc3b647658ee61d923a7c7730e9d021e3d0808680071e8400147938f421e4a3c2c7a10f3d1dfe3d0877e8ec31ebc3b047538f5e1d4a3bec7af0ef91dde3d987848e5f))) (q (ReplayFast.packedGroup 6 0x14e44af4d5d81de12d26a2c4490806112c6a24d5b820a0bba6acc6af1459355e34881de9a97111c22484cb1a9535560d8873a9a6f0abc69b4d53899e25226a8c3970b453536224844b1a99131e0de84c69a9f102c20684490806112c35d86b5161e1dbc4694d4d86921c526a5c6af1291352614b89689a8f03a45fb4d4586320c6c629871887df0eac1f74cb98d5232e2561c44908962b0a159c2b301e20b7268cc8f31a3223aa6a1ccf7069e02626a0c46b121d34fe140866a9a7b14fc3804d3b8c7a190c00a4d398c4e168a69bc33105b12c7e0688b1e9a6b11a42464d33876a2252698c5eb1a030e5c6504bb185762ec267dc6970e251b8e31a86e2956b11f455a41018e921d540804ca799ee0bac0ef828506b92d8e1018b6295fb003457e4beb87062faa122c00f0489314e36986cf0da22c3a325c50d1521191632284090c952dfe1c08b7e97af0a74629449189222f5a5c7c443171d31761c08cfa965f11045974c4f8886313a58bc43d162d315e2208c5c9583110456044f38d8a13ca590c44116412fae2208bea8e570e043954c37801230da384c6a50e112f3e35f8c56977b23445de422b99c608aa50eca05143904de056813695cf17c465349cd801e2732446c6c5179d0b1e163888c948f0a9c57345df8bbe291a66ac5f519a9333e2fa8cce99bb1aa466e4a458d5e29125b8c6bf16e12d4e2c68b52878b010c1e24a2f8d5e28ba5c4c6af1a0125e65c4897895ff1b3c57f4b058b262c12589c82316252c3e42c8b0e829f03840a74c7b857231ea3e6c04b0f990f3602583cc8797012c1e54d2f8d1e1a44142828d0c2d2e86236846f0e721e0420083c1174134b63488b069a570394694c1f905a1349e649811a9a4b1a541684d238756129209bc137038d2e7607c8b9c951306ac5444d2188ae178c1ed4d1f88ae0f6a68ec62f19c1346e0458065023604fa68cc8b11746238a68bc5830bbe167a25ec4bd09720fc268ac5e3077e305a689c0a5014619ea60bcc170965344610c86ad17f932c61548cb095cf07d45734beb8a7214d45f54a058bea2812687c5f50b5d343631582930ced2ff62f88bfc9263160434389310b65259e67189668793012c1e44d0b868a2b4c04c4d09815e01b4119434f857e08541a782ea9a0f1a8425f4ba38bc619545d14d0584c21814324402b801200ac6268035046e16cc13e858d043d2c962ef8b24939b00444e64b9997321322681c6b50dfd340623e81110991116622c81b10acd33fe22c856494cb177c2c18a6499fb07e40758a8299f70e541cd891a99f314e44e88683095d33de177818d05d533d601a83b699e71ad437e4cf18da60d4c3884cef8c9e08fc3014ced89021a8a675c47919d21a841684ce983d607e41c64ce798761292672c4a5094610b41dc4ce3808e01241774ce18a2a1b9266fc22f015e0aaa66ec21506ae0baa66dc6810b8500b6117802d0469336630686a280bb0a9c02e8ab68f130b043c44cd78d3a129a5e3cbc70965335603183af07e5334e10c82ee99a318bc4f54187818e061a087c10f1381333e0318ccd83fa08da665c50f0ac533260f581f90f6124ee06b893a998f10bc1dd4cc590ea0a644134cc38a722be432a8203185933064398299104932fe1e383f4997b0cc459b4cbb89461284071838883b3076415e87e69973112c224870e996f0abc19882e0996b160c2ed85c099670a643fa4491870a0e042484cb180d208da0c3c187022d32be2a586d10e2532b6160821b05dd32ae160838a815f08bc057823299531ad453d4a2f858628ba653c58d03fa07b41c585d2933b0d4c18b42e9933a0ba25d1c3bf0a7216fc34086fc95530c9c38045d58d5617cc1e385d48ddb1b443538ba288ff111c224844b0d4e2aa42644437886e1bb2060c47f018213ea652ca6f0db9328e35b86210dbd328624786870b39140e28185350ac5327e22b855e978716145e142f185520a8c1a2809902120bc264ec105130d258608686af099e2582634c50918d1326e28185350abd0876356821c99330e5c4c9472b8e561dd41d04c97834e309264ac109027d324e0a08181027932463b08736991f153435384be991b086435682ea991701ac11b409f813e028433f4c7198b21b7a580c325160214046384c898d6e189436f4b018dc21b9435c8b00990f064c1be4a718c4e27aa028c50d00a229c2642c29d160318b45804c83877e12d2640c7990a8931fe28085110eed31f60c781148d1703e41df84b30d160b7263dc2bb057a214a384c3c70e1131e634584b28e2f03e438b4c77824631d606880d90e5d31ce22d896898e314446294c6f8b1a164410f4c6d8d261292635c50118d31ae43704c678a22319631686e498c71b8436f84230a021e1a630c36506da2fc419181b112d1317e0c7811a98bb14ec299896898b703bc1774c598d02167262bc53f16b531561c884a698a318746284c53852a2c044b48c518d6e1b7a627c6590ca225a2626c02b006608ca625c4570bc62762624c1a51269311e10185c4988b03bc54d4c438bc60efc1ef470b821a291426086a10e160bb2518c5db0caa28c257cc5db15f1310606684a2987f03a453f4c3d87e230ee1c8859c939f064c4e74c398a1a1b9261bc5910b6616c431f83b6986b131425f818f186702fc08a4c3195c21a042df4c2f862a205a0e1c4c1098a) (q (ReplayFast.packedGroup 6 0xe3a656c6ad1959062e23e81110196062c5c44dbb85a236e60fc8ce49b6f086415b859503d6329a6dac6c91829086e2ca821a9b67038c0758b80954b153408684d309861a64260804b0e36362c00e828d154a231a6b3c69f0432363c6b34db1806a16ca6d7c63d0b6900b610c802d17fa32ac17749c182122702178c21905e12af63678abc9b5b086417882349b57017c0358ce49b53017c0a04da7819a04e26d2c21905d1368e032813e9b4306e40d980988ebb00bc672464183ee1902384c5f109aa0f1c0358a170e120fd410981070eb9367e1d385b2915304ec0a0810b00ca02623d5c3231151000e33080030f5536763338d88954b22ec5524d9b8da2350a577caef0cf5086e10d85d29b33338c46388be938f08444e34d97811a071a6caca0f1a85364e18c864d0a621c5202dc05b028136460338098805b017c10c82e905de00b462688cb0271363e2f88a1c8067017c56b813d119600cc1164d8d805e0eda6c5c6c70e361c3a6c4c5d70f9a173a6c3c04d0459361633185930bad360631d85b4805b1a7c10c85d3005a32aa6bdc6cf141d35e62f8858d13fe359c3514d478a56351a179c353057e0bca6b3c21919562ff26a7c6190b39353610a809899570b0c6554cb98a5232e26a5c00b002600543e84d478026002c00a80169a870ed41d88d3b882a342e0098015071132fe009801500161f2265cc63f137531f62c886a298e70ec432185b68bfb0afc2fe4c258da60afc3514be5808e012c2624bc1808e01241744bb3819a048257ec0ef15cb080c565c31905d12b0e30c89ba956314ac58e4aa78f46151a516cc7d097d272e48785469393159c27285468c2b18540ef479f88ea1e7a04ac0951a85262e04a898a92ef025469d42f1812a0bc249fc0951a15070e04a81c2843b025410e400b812a002a009c0950025234e04a8afc919f02545654245812a091200ac09500290d1604a8344919702544bb48c7812a2a9a461c095139522fe04a89c88457025411548bb812a24fa435c09510d5026604a809891530a541b2406380c60ea465f48858da60b140e2487195ce284a402c5f1100921662508035094520fe25084a3137e2f92411c28f046d20162c68ae7143a34223ebc0b1016e08d23cfc4cd12091d761d7838888970eac254440b8ac6106c2b2440386420d9a1f7c0ef06c70afc17740978d822f0204ac3ef119e102c4388095107e1d7442c8901089502561f788cf012a0c3442c409590e20fbc467831510460a6417a809506c6234c3638cb90e3606ac461409590b221c404b80950dee2d7c1ae88cb0d5a100a3b7c31b06c91d761f7830d119d112e18a882286c70fbc467836306d2112c41f4723835e28aa36cc29d1771180e35782bf1459131e14e836a88ff194430141b183623092225c3190642359c469444988ba2e42223c203088b03bc174440d8e721e02205c3ef0626233a201c44708960864175869f0bad0fbe1f788c3080621c428a8a8110b21b94317830910450fbe20588bb07de234c20188710e3e103440284d9098d10361f788d3080621c456188591a9a20fc157844908961c5418c8a6705b622fc077847e8817100c438897b060e21621f7c40d080621c437b86db08161c8c1f781bd0ab6136436c43ef87de10365e688ba87df35e437b86db08161c8c2238095089210341f788a90ede15cc3cf88cb0eba22fc23a8d4b098230cc25143ef888e11142fa83ee8edf1bdc36d840b0e4610342ad86d995622b92206cd790dee1b6c20587230996135c45f88a90eba2212205cbcd11761dbc45f8a71118e11d437b840310e21b6c3eb84470816103422481fb060e1b645d9883f0d5e2e2415b86a305a21644075838e9767100c438830710b21ad41988ae1110b1e7c46547d3899e351a3b7c6b50ede232c6c0879f8d6a111c225858d0be217340fd8d848edf1d7445486550d6a11142248bd91186135c55885748ebb19542f086b5077e34542e28ae101de080c16b831905d220fa21dc0030eba079a201c76f107e100c4638627110a1f4c21d85e70dbe1a1434086b70d7216746a786e5083e0c8c1928bd712d22ecc1b644038f3e1a4436d88850fa610ec20684030ede20fc0fd8d7b1046192431782990b6217642f885f50dbe232c45486810d6e1ae41b2836d0dca19fc486816f083631ca6bdc30b1af621626c2c947009d1e7e6bd88590f3e1dbc41f479f8f3e0a6418588228f3f27e43cf4d7b8ede20fc44287d308761aec157831b0dbe18b4274c2fb06ca05ac37084e917ad353e313876f107e22143e9843b0bce0b6c1b2836718e21b940b6829d052a107c4b44d45857224b23cfc8d31a8a0d923b7c44b0892103420584030f3e2c3c3b788d306163344411479f8f3e1ab43548d7b11951e7e36d82f51a9e231c15b81fb05a236141088d870f3e03ac4bd88ba9b0f0334223844901c62e2445d893d117d36161af8d85056e0bbc0778805056e07ec5c9c2d1019a2e4a6c2c2b703f60b4407280df062e1e7c108859103be0bbc12f812b0459353e6a78a069b0707845414d81940e231a6bfc3bf095d35f635d8a069af72d7c4694d7994e2231a6bbc03104cd35d63168d738a3a1b926b8c027124535be31786de9adb06a42b24d6b8a7227a26b4c1a50ac5359e224844b0d8e1aa438c4d65855e0b626b1c68316b5358623c838c9abf) (ReplayFast.packedGroup 6 0x2ca447588ed1572178432a8cb516be080c42f822d012a0a3c1538c2d8cee18ac4144b29995614e4594853912070adc4818655185a080c661c5c10d022d6a655c3cf1c060adc45e87dd111e239446a88e30b0617743a780cd01ca06ac28787d10926072c246856708320e7c5d04b99821a32ac0e189af1bcd062e06e8e03056e062c3578cc311da235c45788e1157211ac1df82d1019a039400b893d042212cc47780ef061a2e6409f4cc38d5e22ce45987e38a721f8c594c95f11b51f8e5d187e291672354456845716511f8e29c895f1155062e1e580dd1c06070c0c588ed11ae22bc47083bf153603bc09e89af0fc5062e06e83cb0386380c15b818b1a32380429c8cc311b622cc22b8dec9c0323942ee85831c01062e15b81fb05a203940c58ca784221e242c88ca70606077a701c0df020a04f2700c2b711aa22b41cb85a103c2246648c8a388317062c3e449fb93f604fa6ffcca910f9261e4c380e70715370e29c84b10d06370a6fec2190d5a17c457389bc9bf70a3c1b54df9861e33126fbc3ab0bea0fd26fac0cd14952a1e022813c8b5f2a1c1db85ae97332e641744df380d617d44e383f707ea0ebc4d28be3020a04fc05a822a9be30c644944363808e0124047809117820d8c1ae4def91c623cc4588d5d8a722b962f283bf1aba2b926f6c50f0abd37ae23484ae838704340e14ab18a462ac2656c2b70d5a04346cb81c3195a37a606f8de781ca0e2a6f2c23903bd378e185882e9bc3033407488731bbb143c5254cab8d5e04340e18d97027a0f2c0308caa9b2f1abc086813d027602b41154cf9814e15925ffc64b10f92cf63508cab148928fe315883081bb03745ff887f19f223a447d88f1056e28fc26d88df08d62cf46cb4dd599920b426cbc0dd17fe23ec15b82d103c207cc0fd883114a223da69eca7911ed28fe45b84df0bca03a416881e103e607ec4188a3f11ed34a60f4822d05420a9c04c4cf991e21abc08684cf09aa26bc46f83cb056e257c2988b890f6233246ec4ccb95822d6a5ccc1831b2e0d720c5c7d117461e8206ec0dd056e062c082812d15720b420c5c2b701ba2ffc476818b01be039455c8017042226444d783190d22077c1818b258caa217c36086fe831703745ff88770316135447084db11ae11ac1e787e1118223b454181e103e607ec55c882911d602ec4f889a713661084311839f11de0c3442f86c1064234f45bf4ab983d607e400b418b856e23b41e588af0316238426f83bf01d20b440f081eb03e607e40fd8829002e23ac4be8b25134e26cc101839111de0ba41868a03149d062e35789af0316037c3f1c0e5002d062e15b818b1a52005a0a7c2590fc6017c032801701320d444c840dd856e03740a78105025a0b444aec1eb03f21f9a0a7c0dd17fe21ec0a788750a72257426d887308d62ae459ec0cd16792ae626d887300d614e409c81931995257643a82b710da137c1df80e905a207ec43c84af164a1a0c1018acb0e01053e5ff82b70d5e133c26a82ed10e60f2c43683190a1e2e64246848b019a0e5c496887881bb03740778047021a041409682b7029e136c3a78d6b05a207ac0fc87da8e9f0b4422cc1eb03f21f420a7c2b709be0b440f581f90fa214e44ae40dd97fe116406e84db0e9e239429c814e8e9f11643a785391572136c46a850f061a2a444734b4781be03943e8474f89b6053e3a7814f168e257c42d474f861a257c6e8414f92be235206ec459056e2ffc08e84df090603a416881e103d607cc0fc81fb19f2053c22085350a72223c45688270fa2238c05d847912fa06ac0a189a71a2e0e441ca839b0c46129c20084fd0e9e03740b34cf991ca20b44798b471366377232dc30d11f1053e22c84df056e03a416881fb029e375418c832105d2217442a8861040629920a7c4590cbe137c15b80e905a207e40f5830d19f20c64195832917822574469814f0326071c5be840b0136196a67cca63116a33e44734459856e2ffc35784cf09aa26bc67182ed0796116429884c9171233a41c68dd981ca0b4222cc3191bb2236c455888b0fb222e422c85150e0223743608ddf861a216a6eccdd90e021ad43608ddd91f2376e18688629bb31c0438186c10886376c18688550f8221446ec4ddb8e06110c531889f0fda22d46ecc50f08b12b9625786830d0e1c0457285c29ac7358c2584dd78962217232dc65b1b9a375a32dc40b16fa1f7460d873b0a061bf432d84009baf306c5ad495d910613f44ae4dd58e021b0442a885d19f30efc67c4883871a220a0c5c2c30315374e147836495732d7c55c4d4d978235341744b9988d21a0c5cc455d8aba0d9a6e8cca911b9197e1c18385111e14e4257445988b2158c2af87010e06067c227865f1835373e29d84b49b9b00fc02184b49b970a5c1b64d91808a36425ffc6ad056e338c10c8a1f05d60434082812d1b963624146866b1b9a07ac5ff4dcd8d5a086450f812d1505372e2ca8d29071d37263568219143e041408682b719ee0bac67182d1061a07ac0fc835d1b8f0e3c1468d889b8b037c07287e687df21d429c82190d5a370c34186c109620fbc4274dc38a72086435689d10dfa0c6432682eb0d3e362267fc1a919fd37060cb81a70e6d1dfe3bf8762964f10fc5934dbf807e010c54d87dc9b7b17ac2cf44958a4614ac24a8db50d46105400580150026)))) (q (q (ReplayFast.packedGroup 6 0xd8e15b84d30d5e04346cb8363135e37a2522c519073a122a1b1c2b709a61abc0868d97148a0d8c4d780e501be0e32630c46b1afd2ffe28286e0979f0efc32a85e3179e19f433b85bf083a116c2c4896895cb2b942f283bf0df61712278c4f108de05325c8cb63185e21925b1c30d1bc529060f981eb03f21eba325c64b0dee0d7c02e880b14822932598c29117fd2906190885f061a2e424e9cd3716c61bfa080c1f113a500fe01f81008c971bdc1af864a946b11f408884c28c97017451a8c6106320c9c598864b109629046af88e694830adc35782ed01de035c5204cb3905e0c2c4324cad8fea0c2c3fc4c61925e2cc251aca3518c20c34655cb4f10bd28d6630830d01ae06bc4948319064204dc15b8d5f10ba1abc51a4c7f857a1eba630c05d18633064190830d0ff1306618a8cb306c92ffe6448d488cdf1bfc1b2866f13d52fc63bc83a09663192c40840dd824e30641b5405d80ba23c459888fd0a2a017443f8b3111fa037442688f111a2228c3f886e10dca1aec35b86b910ce0c2c418863918c20a445ddcbf1191235246304b3180ba0374426887f11e2298e1868a8881ff037c07287b080bb037407f8877166223bc5ff805d11c21ad4422832714c61bfc2a0853f064e2a444fc836713d6028c13784230bf62eea5ffc0ff16622ffa609c69f05a12ffe46b8b91979a23ba598c0dd01fe26e64228877061a0c54414890110bd223632a8c308eab005c3a7c2bd1371111614c8b30825f163c6c040ff888a37fc07f844501ba20d4186884f06621d54097874e8eab133c3a7cb3b10e917fe23b8c128b8f17ac2ff405d81d2133c23a84a509461d54216852d09ea2e445f3869505720aec4f984c3062e0e2c08589f7038e0f2c52385c700b9111606e8d4719ca32a4425418581d21d3c2228479161104be0748475094a128c2918755030a2e445f38695057627cc2618be5071204bc0fc89f7111a08b41e585c7046d2f9e3a78444972300346564185830a155a584c2d103f636ea3aac0e9028204ec022805f0e9e041c63f455d97ce307a07fc0dd01fe1d5442088730aba23723aac0ff01ba2ffc3258754911b050464980b3038d1d56672884a8ea3330459845e98bd218ac22b8b0888ab17a42ce40ff995633e46558d47061a213c1988b3b061a213c18a8819055e0cc4360888d05f6278c11d823f02922da443a83310d82143c3e2886910de04746b08cb701fe1d443aa87770e9211545c84d618dfe193438087c510d221bc1018d6110da1754570887a9ac3143c5978567035205642484d559b4e12326a3cce51955341e22184410e0533e64398ce5864e24a2655c0dd106a32ac661c315102932b606f847d020e04f40358a7299570c3409b8ca78356309a64fc539193d2fee5fd870098ff0aec1c4455d8d6a0c9c548855d155130b632a8cc2973317a41cb83da9653313c60d86fe964b1c0c38086bf189d2b8e235846f01fd2aee08584c0947309ac13789fd05b127ce34a8d0692b3148c6a3419f833e3552020c03f00820b7a206c40d078524660f085a092070ae44ac48b3814633e2435c64d040617421f7c82b072e207a09bc327064220ca06ec0dd031604da1f4c6b3140d053e64486e118fe1d1209bc14f026e237a0e1c3e9079504de0a7887f11e21fcc06e82b70356143c435805f00ca01ac09b88b70386158c29883ef11d211ac1df848d1536033455d486b829e23c406e850f10fe06ac7018cc910d626f42f98731116d21ae0a780dd1c0623c428788b311d211ac43580cd091921ae0a780dd10d522ce3578b98838723ec3568219012a287c6db81c290d70adc7018dd48fc70a3c1b643ef8d5e04346cb84c3019a34d20e1c1050f61062e15b874f1c0611120a7c14f10ee03740c58cad07dd062e0a7887701ba21ec0c5806b10da0f2c6ae88750d5e070a0c5c14f10ee0adc06e8e0303161abc69588750fce07ac6f082d083170374701814f10f621dc3e38b99079a21d429c8ae510da37cc481414f856e03740c5804500be01943a7814f0d5a32b410c88bf143e33dc04a8105013236dc6e3474f80d6017c02280e905a207ac0fd8d6119c9053e0c58065056e03743a78693029e037c08280cb027605fc0e3414f8d5e01ac026814f13e637bc15b87e311aa22b422c8918829f1abc035805f056e07ec69682d1045204ac1748319116623b40a78b248e9f062c03282b701ba1d3c06f8105045604ea3a7c0dd031601ac1e581c3009a21ac3a789f391da235c45788e111d617741df8ae28e9f01ac3a785391abe236c57288aa8e9f017c15b87d1135e04ac3a7486b80d6017c02282b703f60b440958ca7143e0e3c1148b0683170adc06e8e03088a062c356836313e617cc43589bd03d607e41c549f3856e1ab410c82eb1c0637f4656844513e6235c45788e1157223ac11688cb0282033451d49f3856e1ab410c8cad143e03bc1758e031bfa11146e188d5115a1164471822d119605040668a38888b03a409e82d11a56011c0f58ce9071212920c5c0dd1c060adc0c58b290d221abc1e68d2b1a3217642fa8445002e23ac4768ab90422195411681df051e097c6164445879a0adc6958d190bea32ac2228d5f11b5111629c8e031abe1f6c4f98d6304220c642224d199c060fd44cf896f138e0ebc02483889653062c06e8e03056e0d8c5cc83cd1be6) (q (ReplayFast.packedGroup 6 0x244e1a982ea803f068c00f83631276244c47e4b938bc217025a6c43f0882308a519c71b0aa9184642f831b108912162348b3e807f0c6c425401f803e28cc2558319007e12140d1836d05320c545a6448586c61aa4242871b0e2614c4557895a807f00fc5c942878c220a1c3344b9383460c54515881495a3105470e4a33803e0c6456886a918ea0adc5194ad19276212c01fc0f918e9007e1af8b93003e068c1b683151989007e5c98c2f06360c740d1831915a20d8c242801f108a20f406b81af14aa048414e803f1c3d38760098b6e95a30adc1b18ad1090a1a9c4eb878901de04445c081f917660b425c9cc2f063624ec18c88e710960adc4eb80ef0222111c5c9407580ea099a617c93b1c3a0c64710886510ba007c42f8723185d388649d8a5716c5387e28781669c3b1b1c36988649c33110470c4b9582de2e520e9c1d30d1919ee45e867a9c3713f43704e19887e385e61188bc9c2b28cc4f44bb999122cc45dc896898cb07e45414bff835e2df24b6c4f912d919ee44787dd12d10f5e28b863884971844125407f80fe09dc33d867707ae117a31cc6390dc9074e0e982dc9277250c341893a8c6718cc3724bbf8a2e31925b6c6b917fd16865b686b511990ad61c385a0847b0ad411e89e282b7056c0ac848c943f0d8c50f8bbf11fe0c544124d1784a6095468b4bbf8cde2372282c505177d05861cb8a3b02c229226efc00d000a1ffa50fc363143e0c846ef464b8dee0d7c02e864b100d287e70a8a1f14e2237270aca1f11b1384e3fc885d1c230adc6ac4e0f85b20b6c103820514d938262ed8e089a1f18646874e0d875617d40fd85b317c21a4434b85911b65303e29c8c0e9a77216425083a51a75382e34e85951b59382632a8c0c9c0f03bc4d7473396861cca702c363115538061578a669bff13244a984fa8c4b18e431284009bc311b42464dc98b0630ea6e0c0eb01c6005a36bc6d71a8536de2c485be98f302c4233404381f231e201ec043007a0f7a5fdc6c117f6277a63ccc7914cd36b642c8cba93fb03ac07187c890d7139423884ae85bf03e44fe886b05bd339601b83888b4f12842d386a280b7039c02d4cd381d6038c3ff4b2581ca0804168444783f233920b9c8e7021a204201fc173017a00fa1b1cb2506c6111c0d18b4f062a28ac40b46138d5a334a0eec61303ba166260cc4fd149527f64fe8a66826f0c3409b4b6f801600545c0416d82da2dbc34282da86c730645928363088e0d941b387ab053230bc60c83630082341c6e0876116be330e15786c11bc234da60ccc1906c6111c1b282991985369e0ba817313c20b6a320c5f10c81306660c8b2506c60d9414c8447062a1bdc1af881716be0adc4168d2b1b0a372406f87ae98330d8c60c8446974311ac5d04d4781aa351a6ccc6ad1b5900b6356802c812b0afc04a4cef8c3e33ba6c7c6a91b3129d62f98a749653341c5944d478736369a5e1c6911a8d0e1e1c38bc29b0b1ab46db4033800a00ca6bcc6ad1af100b62f8802c812b338c04a4cef8d8633ba015c1fd00551c2e357870a9acf0c844944d29801e34a2178c6ad05e12a963548aa494eb135453a4d198b1a363a031c5f300c52c9e0218b2693ef136c4fb4cb98d2a359a612c6a918492ace2f88ab2958b06e45624a358d5e28d24acc52712b1308638d8cb885e71aa417945fd8d5217f255ec6a515792f3e3528d8484371ab410d4bb1856e2ec2320c58d0c812c961868446934701941164363864e0c8422383630f1b0c34419436386560ca41908319088e192c2ad86f706be0c343fc885710a21f0418a82b706c6323440b885d10c60a642f0836d034e1d0c3c68655179e19dc33e841d08bd044e02381130131131e0d3836c888f2f3450f89a310961fb444f88cd088e131a158c2b105b5131e263864b0ab6068c06b8c75184203e407a87490f3a2de43808b250a3229ba4d1cbcd143e0adc4d188f904321ab417780ef18e9268e5e68a1f088e2d7c4d1886498eb068c06b812093470d9414c8b62888f23343f6864b0ab60c64190832706520cac432884b0572323447c86550bc231d422386fd0a7e11ac0d180d7133604840938b7b01e612b401089a30b7d31d664688f90caa1fbc466889f0fda239c3578ad3069e0bac04c82030136170461687490e8a162c3ce8c7516f1287e5e68a1f1096346446687ed0c96156c1b283670f560a6414e81971b821d243a987610f3a37fc32a85e115c21c0c44686850d7e0b6c25685429bff2d8c43286c113be34dc1578ae30416074c3464def81ca037c41c4a1f9022346432586f706be0d8c1b28299143e1bfc3608cb2943f0adc3f7864d0caa23e410c86ad143e36240828d469a332044325848306320c8419383290656219442582bf191a23e42f08d18888f195418c86810df217042238d629a330afc64688f90caa180c1e688e7119a227c3f68b63053230345e7867d11ea22d42268cd51a3137b6150809895d317c457444c7835a131a337c6b50cdd37a6185882c94331abc50c4de78c0e166248cc9191505378e31f8b129bc30be46eac1d10415371e1c083870b39370e3d185429b7726fc1dd4da780e2079402980289b0308441174d61989a34226afc0650281303614c8c0c9a93175c1de84b29a8f1a5c2ca8d2b1701346626e806b0bea346267cc1e114a22902672c1eb1071) (ReplayFast.packedGroup 6 0x37446d801f101e23cc45988ed029e1fac2cc48bb81ca36ec1f847eb821a134c2a684c1154a0f2a2ccc87b01ba236c00f880f11e622cc47682b70fd633746c788bb00ca16643e4c0df155916663f588b311da21ec06e88db003e203c15b88f319ba22ec6958d8f11ca053c38d86a91baa1f241688c91135e033409680b7183215fa0a7c87b11f2037446d801f101e23cc15b851b029e0d4c2fe8e11020a239452580cd1baa0b420a7c31710f6037446d801f101e23cc15b8d8f1a5607cc04580650e9e0e0c3e440dd91e621ec15b814f1c920b4406680eb01d2038c3e4880f0422068c06e414f829e23cc35488b311da21ec15b87eb0a4e1c6c36386f5061a0c5441688fb0b32181c3518a57101e03a467545998b3232fa47dc527085e295c4ba880e8b331b1c38d86a90a9632bc23b8598829f23cc35488b311da053c293871b0d8e308437a863b180e32fa0a7c8f30d5222cc47687eb194607ec0a7899d139a27f2479c8fb10f623cc1b188da81bb203c09080ef05d20c6406e48f3916623b4479880f09b2062a479c87b11f623cc47c8b4f1bb523ce43d88fb1192226c3f48e3510c6068c548836d06ce31a44f5842304da0cac5dc8de8916721ec2ad88b30dee017440788f3067e23e2479c87b11660c346b38862916721ec47d8e47116516663518359111216640088152916721ec47c8e4b11f214546fd81fb03e623cc459882c9bf71d3c43d81ab056e37ec6ec87c89bf71aa43c48c91063237ea4cec2b71b1e019404586a91a561d3c3e4878907062672725c80f067f0cfc4944e4983f607cc0f581f90f9211e418b85fd184a031c0ee89b69c8f0c54530882c9bab34ac0f587c899230b0410889a31b1d05ae46487e90d760c6c157876f06ce0b6417c816b04d6028c6488dd49c8b11e45f3497792ee2e7a22ac62708a91e462f283bf0f211b6635286d8930f01ac2f9823288ff01ac26786af021a25844d78987027910c6360823f08fd00c601884310775041e23e81070989304e1da8201182616d23a6c6c105f6278c0a381490e99390e15e80e31611390607c812099b31b3c66c871097d31eac6ba84c7064a362a263cc5118d235d44b48bd7098d04a609480bf17d1342e1d683a51a152f6e3678bda9c7338e416081de9c731a742cb8d3a882b105400a800b00260e241c684a097f70cc45fd4d9381f62a6a3c8c0f90086305c6c984b48daf1b5436b46218d6e188436e47798ef21e4271ac3210cdd379636a86a29b9709340ef4db78d5611d435182bb1b59244e35489129a730abc16c82f9040637920bac33505f605d43804c079a72301c6574d9d8292248a6cdc64f1b6d362e634836506ce065c5eb4d398a96362a693c7ff057a0b4266bccd70b69328e15b892c9893179c69c433381ae2e72181c303050a0922138c33305f209c437f4c15973a21d25d9c4070826191a5cbc0e312b9103623589e9095e03ec2064b7d896212bc07e8b2693971bf4381826d18350e0e1088d28867f06bc28a8a91172e09b45c68a8118d21b943708c490ace2df420e86830d6e05ec05389690e920cfc1c1879d1395283631a8a0c97531a840c24b299a4e04f2543c047150d2c0610b8d9c95eb20ac4d3882c926b080449a4aef894e35ec6cd86a2926b07c41c6492599463224415490f8dc21aec40b8861116718d437246d98d9e3052274c6d109f511c635d84e888b703a426c814088a306ec6d0805c870b0efc2f285c28523114422d8b28836303bc5d9414f83f61a9c2658bdf1c6a0f2a00ec01d14ae205200ec01d14ae209c07c88210f721bdc0d8819b0ab61b643d58c510e921e7457a86df0dc218b42388ba8803b00740cd87ab18a21b64410881b0f72068c634836d1c722ea200ece3f003a0d7c39484cb0a9a1a9c51581930c5e1b7c37286b309fa15dc22688ff06320d84577401d803a053c417872311dd053e00e8385102a21144978b9705220a5c0d7883d0f7a20dc459883317ea053a459c83d0f7a1bdc17a833f02f624d21c2c01d0dee22cc0d8c3850f72206c41081b110510e160cd8997035a0e14492419b864a066a1c2c1af16fa2e345508383070a243c447492591261f8447080f91c6106b60d68dca916700743538a571052208440d87b9125e2e5c18c831b1602205c45986d31249007600e8a57105d38c6718843f088212d200ece3f003a156c37b8a57102a209c07c86d903461eac410881b0f720db41b383250e921e7457a86df18d23212718c7490e761e7457a86e10dbe1894238c47109ca12c257ac6830d721514258499786460a441b2401d932e20545268319063600743698816932f04741af862f0dca13f4265854d08ea265c57a8575030238c271fc01f06be2dd66608950829f2dd40a74e3d942a216a71dc31911fd2a860d7836d052e2c04497463d8c7a2a8271ccc851ae538de28a873083eb07cc54141b1835e06c41b3407583ea01d257ac4cb15e937b60578ded045d38d670685f50d3e26c2719c531096938c605a81c09c5f10cc3244e2d8f121eba715c38307022204690889a98c71e1c35c8c6283632e5c0d88b0097bf132c5ef4e298c5634c2713c685140d38961fc87cd07e1388e16882ef04460fca710c8cb015a08d200fc1a3003e0d9a6ffc47b0aa637fa70ec42b08cd31d60c1835a938717ac1cb8d011386124a617c1790a89))) (q (q (ReplayFast.packedGroup 6 0x1aa4495881c817b00143cb8411003e1f6c1bf8a1712b206bc27e85630f620d9c0bd877306da09b42b380a70e921e743a2875702ce048405e84ef0a8e05345008852942f001400f87db0f6204741c6838f142e220c17a8903184a03341c586a7103a005c5ce87d086ff0dfc0028405081e10445a789d5861a2c3a1bfc83906fe1f4400f87db13aa0cfc00b437f800a007c3ed87970ee60dfc54884fd110603340d1895102420d9c13680f7098d214e002838d071e240c429898f17622e043638b4f0f6129d650087fe871700143ff801f0fb60b3406687b1071a0e3c202840f08222c3c62981a31b663094353881d1c821f42166c7b1059a1f9c1c586950ffe007c3ed8bdf0fa203340d18e4117610b3663d8005071e0e24166831310721aec36f8a070c3216d43d94a2d8ab613644ac8414942f001442986c7080a103c20883130fce28045b78bb114270c6c5264a018d521a9c40e898f0fa127f61df85e50caa34540778acb111927ee51684c493ab00141c5838d0996323c3d8855b082236b427e8959152220e22dcc5b9166507762dc81dc850f16e414340dd960203724e9cae901b9272e6db80dc8db31b6406e4987930e03724e2c5b915e926f62dc8b44936b16e4715499d93a603724cace0b01b90b7e16f80dc9313352406e49818b72379a4bacbc301b9184e30980dc92d7323406e495f9a220372320c64101b9255e4e280dc838716e40e14495892a0372493cdfd01b923ce6da80dc91db361406e42f185e20372384c70901b9236e4ab80dc919332e406e48859b4a0372438cabd01b920165e780dc8fe735e406e47ef9566037210dc21b01b91f7e53a80dc8fab366406e402d805a03723e5cd1901b91f1e6c480dc80c7018c06e47c390e203723dfc88501b91eee40280dc8f6f275406e45d58baa03723b8cbfd01b91ac657380dc8d5b2bcc06e46ab966a0372352c9bd01b9087610e80dc8cd32d4c06e466797560372331caff01b917de58280dc8be72cb406e45f1952a03720e2c1c501b917be50080dc8baf284c06e45d3942e03722e8c9b501b9085e10b80dc8427084c06e43c7878e03722e7c66701b9173633180dc8b93172406e45958b2a037210cc21901b9172e2e580dc8b271a9406e458d8d56037222dc5f101b90f362f980dc87971ab406e433d8bde0372179c5b90cd1087e2dc821e84e7175c06e41ad8ba20372048c5cf01b9023e2e980dc8113173406e404b8b72249a024c59301b9011e2c680dc808b16e41e6403b8b7217da007c5b9079500362dc86b0800b0224048808f0faa260446480050f6e13643df400585e6001402387df0112024404788c90ab61f2c01d80f9131e1f0c18687ef0616066c3dd81a3132e06b41b383271c6100163e388f30f8e012c02387df05e6003c02288c90112024404787d5130201246ef80f90ab6003400286850d6a13b453382dd02f609cc2a2833d0ee21e8a025c0470fbe0bcc007804511920224048808f0faa26040248ddf01f212c43418004809306f422d400d8d7600160248045001e00140068d6f11d9011e0448091011e1f544c088c905e6012c023847509962f9426086a70a621fcc4af87c70e8e236a4afc8c90112024404787d51302132c23a8be50d4e1fcc0258047098214c41798aa90d6a1b043f7830d0f85236e18387c28fab003c002800d0faa1f1c183831310a625ec3f747d5803e1edc46d87d50fdd236e1798049008a003c0028047001a0c34429831b0ede0d9c1478193045a0b3c09c47d585e61f2c3ea803b17d1232646d800f001a00144ba87db002e143c464808f0112011402387e700ba071c4af85311aaa012c023846908d625ac3ef497591b62324074808f0112011402381c7027125ae35384c89193236c007800d000a1f9c4648ddf002e0bcc048808f01120d9c18d87c3061a0cfc3f748c9801e377c002800d119123ee0ff858f1b5d2326464801691f303345ce48f386261fba3bfc3c30efe082a476c9890f5d23964f880270b3923260d788c90f8d236e0078005001a005c464c00f000a0034183831310a62a043f748b38c4e19d243dc0f5033a04823dfc0e9150d0bce3df887b0d5a0374023804905d20c6417986a9166e1fca43dc7bf000a2ec467142f38f7e011c024808f011202443e182f310f60c641a087f3001e003400287e71166017446d48b3801e22cc46488db949a377a464c045008e13644fd48b3801e0014006889b86c61f6a43dcbc10f7d218e24d849f0281203e286880e9093115c64d8c9f0a72144c2b28cff0332313c4e5867c8f4b189c67045018a0231444f586e50a221ddc3d2482d83da26b2098cda10262258a3f5c50f0fd51fa662789cb0ced1b8e26a8aa28cb7017c666416b88ea133c25140dd82d6196c371887b01ba2124464889b0fd22fa2407c62719491dd625186a117cd1b7615e899482d71b8c43d80dd1092218c0b588f912020c5441645018d72140436e47478d8225aa396c0f502422e540b8890a832b03d40ca81208dc70c44416831311f218bc183891510c5197628d86e287b31a4467d43a38a1e035c0938121130a2d5c53785630b320f6405080f5004210641d187750e8e1d0c3968547066e19723f5c1990ac51666287894e81bb03742cc830710c516662cc80dd062623e22ccc6bb01ba0c446b7882c829f146c57b40dd90f6) (ReplayFast.packedGroup 6 0x6e405c455b89ae217a228c08d08a1137e2ad84de89c3156c27041c78ab6071a296c55b0a59138e2ad84e28e4f156c393457d8ab61ca22abc55b0aad15562ad8554802f15f400b45778aee005a2bdc57b002d15e62bc80168aeb15d400b457f8afe005a0ddc1bb002d06fe0df8016836b06d400b41b7836e005a2a4c549002d148629080168ae715cc00b451f8a3e005a0dec1bd002d15ae2b580168997132c00b44d389a6005a268c4d1002d137626e80168ae315c400b446388c6005a2b6c56d002d119623280168ad315a400b454f8a9e005a2a8c551002d152e2a580168a9b153400b45258a4a005a294c529002d1186230801689b3136400b45278a4e005a38dc71b002d1c7e38f80168e431c8400b44d789ae005a334c63f0cd1224e00a801300161e5a43bc5e70ce9217e34c86c90d962562422c58d078e023a414c4fd1be9202e0fb89d28fc311042218cf28c2312bc34386108eab0d8c45c4673864e341a308c43f088616fa1bfc6730acd0d3e2b38563014e315a17ac33113390a861988d3884cf0eac26d837e841b0a9c150809880eb275410a8a2712c5005e00b8877062220a202ec58d078e30d200bc35f11ae202c02e820d04ce0bd441486db1182224c3f0872917d2211415f83530d5217f41228913069e0a0c10c81091b1e33c400b88cf00e90a0e08285fc84cf083436d835f0e52083442f86bb0dbe186447888eb050620a415382a101320a3c59988d71016217c1af876f06ca211418c810905d2089c1334283841a235c405885f0d7623c447586e10dbe108c30c8b331182224c3f0828308b61d5411680651756211430882af08e11d56106835f11ae202c02e885f0d7623c44758b3304062dbc648875497570d7c02e8c910d5220a46c787730d3e1a6c16187110b6a005c1438d7696df217c42286111ac90a0e1af822f046e0194133c04f13a616c434b869f0b2201746c78283043d093e1278266968b0b0c6ad4b3383e620a2478ca070419235e46b88f110520c2c65548d7905207cc00f88d716de2ccc15b86a9168a2e563c48b81863229325b7c30b10511de615d81eb05a10e8620c83a10ef2117a5a9c0d70a3632925a2cdc105a122be28d8a9e914319341394829841a20a431788af1016295c43b8307122a217a013c5e70dbe1a042ce859f0dca35d445080270a362fc2457c8af041a03a446b851b152620a2457c829041a2d144758635115d2d16414820d03f60b4415c8a1510bd2cd62fa8a24965b06e46af48af841a2cd436f820d0a36235c596820d0d76217c15c868109b60b4445781e11b792cd6372820c965b0834500893709452c9628e8638960b0cc4570475584f207ec3aa456f856e258c56289d5068a15bc09c4ab9856e184a3eac3cd00d61f524dcc5e3077e336a4b2c2bf122523be2c8838e91c30eac5f08965094d194e02386a28c9712741684107878e041a13cc2b7164908364778b0510ee0c3418a885f10522cd41068b2d05922ae416788ef062a20a45828877020a01743548d8f05da019418c81390326309a106c8ef165a0c54414830d10be047458288770fc2224c460874f168a0b4469580cd01d2005c46b864b039623c44dc82d304221aa46c78789135e324404d8065015e0c64077810d025a0a3c05b88e10f9a11ac4f48a9b06d213cc4cd8b7b032e0e442a283f10f361e643ce88af0ec21ddc3a483bf041a08fc3298278937323bc58289b8968b23bc18a8829061a217c5828877056e2cd64808844965b23bc596831510512cce3088a4c965b2c1443b8a5710150dae14a832306d52c3e26685d0960b0c4c477495992b234ea3e1c3cb04321fcc23c87c2960307b4097474d847a1d3257fc6f106f92bde1a2838a95eb16541e582c10d4511fe23f800f12c12bce3548cf0863f0c7c0cb836695d30d141be437586ea0b34573c10905d12b2e32a85e1077e311c4fe4ac98432261a55ec10901312ace07c89de955b03a40b543ed80aa0fb203ac287137a01d2554c0b3013102e615480b88c8b0944322413188ea16343514005800a04c2228c00508a124d60028934939700144e54aa5800a342a551c00517f52a560028ce4950f00147104a75800a37b2539c0051c1928b60028b6e932b00144ca4a17800a36b24bac00512e928060028cea93db00146f94883800a220a178c00505e11c26002870893ab00146d048a9800a22a23eac0050fa900b6002802c934b00146d947d3800a1f4a4c5c00519d125fe0028cba927f001449f48cb800a2f8a10ec0050439231e0028bf6918700145c04151800a054245fc00513d90b1e00282c6871300141c4438f800a0e3a207c005081d226e00289a488230014208438d800a0e32202c0050809214e0028a72868b00141a2481d800a232a3b9c005118d1d5e00288c28717001445f437f800a25fa04cc00501310b36002898a82cf053418987e6829b00141af80bd0ffe1bdc02e8405081e1044516889a817b053441c837f017905361bf87b1023a053406681a3067e0d9c0908017063203bc166838b14ea0c6c176881c829b00141bf801f0fb6220c56480bd0f6200141c78411080a103c587838d184a20e4185801c817b1ec40a680cd01790536002801f0fb610142078411110627540028411003e1f6c4ac86c7029a1f443538b8112562ec20a6c0050822007c3ed895910a6)) (q (ReplayFast.packedGroup 6 0x3a46dc81410eba29fa2abc4f90aad23ae23b851f1209235e15b83cb0d451d7e3af805891a326544e548cf86da05bc317867704ee131a466c16b128a2ca2462c3bf08ae310c25984b500a611cc29d88bd9246131245cc64d011101860308c62804f0184013474d80c21d32424c0611091229e0308be88a03018428043a380c20e8a449c06116c1131e03084c690ef01846c5447180c211c2437c0611541189603086249007018448d42b580c20ad23f0c0611c1d1ea60308b308f3701845dd478780c2306a1c3c061070d067e030819e8677018419d477780c22e823b5c0610ed51d5e0308c5c8eab01845eb475180c230723a4c0610f51124603084908e8b0184601432f80c20cba3a1c06112d11cee0308b7e8e6f01845ac473580c22d22375c0610e691b9e03087768803018420046d980c21cea365c0610e9119ce0308744810f0184043461180c21d0a2d0c0610f0d1316030873689830184642444380c229b2220c061127110fe4af8219145e0f2221ec21911b5059e0fd869b05a210f437386cd062a0c4c0b3885b0ea221ca0b3c3130d2e059c31f85b5006a1b9c36686b30d1e0d8c42789d315c20c6419888350f12256c05f840482cf1b9c36586c9002600540058166829b2c7400980150016053221ec6c90d96350c34b81fb0dd616d21ffca4b1336143c1c884dd07fb11941f843fb8fea007c40c4085819a053a041c1fb1305020632b82930cf9018e030879b0f321df43bb83c11b35018621e843f0882184445c8e1700c21f8403184c5114d018e1ff83fd07f6021404180810db22e94339886f0eaa234403186111172007c401806b0b421304268844300c207ec2fa896f046e09f410f82bb0b221bb42d983a707c614bc2ba47558c221d52339c4d1088601843cb88770eae19ca43bc44309a2018446688cf11a21a9c38986b30d9e1b4444984611c3615d242bc4d100d606f409f837d02160b322d0c4d10886184445c82b70d5e28d42d08803003e21bc3cb880b927e0d1410a8bec8f2f11940df80168b431abc15b810d1b2e26bc3cb44c189a2130403085a111a21a9c25f847d131513062688061098212fc35386728983202c26889f30982110c34e84690cf615e427e80630bc2184445c83ff07fa0fec042808301021b645d2848b175a0e44687480b89a20184466861111722b3c401801f10de0c1c4bd885680c7018c43b467b82520b42031c0631016229a031c33d07fe0ff41fd80850106020445e867b0b1a0f1c2e98213087a134446788d10bee153425f847b08fa0e340318892917b18445a688b88e1307ec3a7444380c210f4221871f0ce5110e4378061098a229c39283ff0102021404183fb07fa184445c8b4d0cf6007c40186d9174a110c21f87090bc21714101896e8f2f03943cb44c58c2222e41ff83fd07f602140418081098a2e94405c1fb0bda202a21ec061087a233243bc6d9118920864d282d08c2301844668611087b110421e85150abd1b6603088cd088610f431388768ce71684468461191ae018446686110db22312308c67311ae208445388c111d6184445e48eb80c21f86466854d0fc120860fd880b888610fc21e8bc507b629a433a455d88ea1572339c061119a19cc47588bd11ae110c21e86750c3218bc4108611101523ae4628061119a189c5d688d791ae179c46248d78bc223042f688a6918307ec2f748b3867a011c4ed467380c2233433986a70fc31f844684673899611d41ff83fd07f60214041808112922304339800f11662e943cf83ab0a4a147c252889301d6038c2c78797057607c450786090b6922ce03088cd0db3110c21e88b28ce723042658475078e229c46788d10db20e4433946d9894a128407580e30a4a147c3cb889305761b62467c0610b4123062f085ed078e229a41ec579016a15d2339c43f087a0f6a030c061062621bc221843d0bc20c5441082990cf91846220843f0c21018603088a7062621bc18a8821053217b45c344c5887e10f45cc421b8c5619d2030c21b079a018210dc31310de164c1e588d10ce620f2030c061043622f4262831310de233c45c88c111ae200c2ff88eb094612944fb8527154a359c63d88f291d71a8472248d7888210fc5ff85271bd6128a262c21b117a018446788b9062621bc220843f01d6038c074814d10060aec2ca8bff0ab637ac351421b862621bc03088cf1172230437b83c708ea13144a4818f11d6200c46b80eb01c6017410d80bc91af17fc46b84a291d703a40b585ff11af155c29348cf86260d8c4374061862621bc46788b9003e200c03084d51c310ea62ca821310890186189886f119e22e400f880311a20ffc1fe83fb010a020c04088eb11ae0af415d879700c22d3433d83c7097e17dc1fa85530752224a46bc8d1119e22e447586c70d46011c462831311ae21ba475c31310de0ffc1fe83fb010a020c0408b4d0cf60f1c23d85f7112619a446288d78bce110c60683151041233e468831310de230446b80e90bfe233c47588bc919f0f1c23a85f7119d23ae189886f118203a4220843f087a12bc23484a309fa157c29348d790060c54410831314ae21ba467caa50949230626d84d717fe200a3f4cbad0fd10e8e0d283a2804f189c013485f8662330a03fc26d00fd09c6360827082eb1b040ba416d82de05b2394c4d712b1041e26a81068173) (ReplayFast.packedGroup 6 0x1354474850f1496033451388fd141a213415b8a831992041409c8a5388a208aa513c10311be143c50ec2791a792836189830d151221fa011c02312db09e42f388f6804726a445b896d04f223dc08188df11461fc42ce8023194125b6035827911ee040c46f88a30fe2272c245849308d611b423780cd090e036c47484d5027a04344938831062a25b447e49278c6e188c49349cb8206237c13c88f70a3626b652988fc9353040c46f827911ee228c3f885f18be223f418a8831134718ac39cc5eb072e167468080238b462f2434385870046034c24587390a0e146420049958916124c236846f01b6121c493c1e3100519762ce80db01a60e1a2f8c10311be09e447b85eb072e146c2f888310cba18d462c45f18616250443341038be207cc4188cc904f223dc081888d031621fc26c84db0bd222da081c27911ee17c40f9883103c203a4500884d124e21fc08188b71b7217ac26c8a0d14c623f2081c84d124e21fc2f88cc901d2228c3f8806b12e2136c0818945028211440e38527114e23f2493c27911ee0c4c47e83071afa219a48bc3cf1b7229ec26c45f181d20b4415c8867150621342f8892711f917c607482d10572219c13c8d7d11ed09e60fd870904f2237c07488c705a2136415c82bb10ce1ec460983b5112a1bcc54088fc84f31c240fd84830be2245c47e896904f21ec42c889c700d62c1a48bc5f1122d25a642688a30fe22654433830712d126564b68a15106125b642688a30fe20c444b4c8a710fd17c638481fb0be21ec413c8dd9109a0ae4433892712f623f2493c315062620c4480887e8be317d424181fb00120aec2c882d1010a23f418683150626219c418887f05321dbc426821103be17c420483b71601245e38481fb124e245c13c87b1186e01ac4e349278e1207ec07482d10d3e0aec4ff87b0922f2134467c31310fe0c54418830d1202219a154c88d19920aa408482cd15063324072812b135a1ec2154c88d199215bc07287b1132208441a282a91345223606f81050add208e4118af690df149c37a482385820b0c3d8477187ee109c1fa46ab8caa305c4468afd0b89198e0168105124d13862f283bf0b7d0f9642d87d91116289c48a405d8fb2222c4ca882500ba17841f28873198213844b6460f919e0d92270c60f09c2201a307c3e510e62654660860f061a216c331876f1081198e0fd874f061a0adc65182790fb608444b78adb0be210241db812e8be32964126822d011a024c142812b1a9913864ca84e107cb24fc4ca8825060e38f2181c43d108101764ca88250606201c02e88dd14ae0c4c439405d87ca17c446f805d0c1e198c420895f07922654412862f142a1b7c42d86b306a624e2331c9950ee22092181c3e50c1e265441286ab07920c0c46e87710cc50c0e2f888df0b260f9445585ed00ba183c4ca816706060c4c6608aa11376186431f88910a961c3c32686768cc7257c42043038c76198c438880503ae0c0a3b8c7d91116285442d830714391aae30783e500ba134c02386aa8be3265441285f119a22372355c1fb08b61aac58345f18c1e0f94023899503f6116c4ab8b07006a328c189884110e633044fc43e58c1e26540fd8b3113a6201c1f288df0ee2186457943e58c1e07ec4e98047067a16cc2178b31100e01744ca85930be21dc432489170c0a18242fb870f07ca0f8c2a8857f013238fc0df88728ee30c4c270cb7510e50176270860f008e265441287d9111607ec22d89d30b6610bc02e85ed11562cc4403877111ba1924302843d108221bc4d48873060e216a3b8cb31100e0c4c391887280bb208c45581fb008e2cd44e58b3108b616cc4e982d100ba08cc1f38771035a164c3028d3f0bad017606688070432084c42087db018a01740d28968904707ec4e98619008e116c2d983cf08ae2c1c01788230cfd1aae023845b03f616cc01780350cb625640a08c9304fa2aa2270c60f008e1aac1de84e1078e22ac2f6845703f6116c2d9839107b513861e48b3109c11aae30786ab09c22cc426f46ab8c1e07ec4e9804708b616cc217895f132a16343b88089042e1814355864911221b6c0b3847b0aa6240c2648713031a24fc1ad4b31808e07ec59a89870e9e084c3ed4af393d62372550c5210a5222422a7c1b70a9e005a4e0c2b7138129b604d87e0936f15e421480168f0b14a437a460f8f0a216c30788410fb2222c1868307143a23724b6c365119e2372307c78510b62364186830711ba21cc307831906a619bc46f460f857225ac53888df15e61aa42fe860f050e26dc063896c8f0b2654412878513522102507c31906e20dbc09f814101de0b3c49982e09353240450a893f10e51e1646c8995104a26a450a831911ba0c4c3c249a9856e179c4ca882512d6285446e831310e62d7c60688df0f0619344d4478590e633041b244ef855e1b0442f82fb0ec613bc3c28542829305240a58802932b283c188899510e5199e0ff866694d3063c2bc49958616216c4ca87d91116289e316831f098e0c7443b4a1d914e21ca4cac995141f0c5446e49db8b3e27c42c088d693971a7c15e82bb166a1f6a4cecd7d10b52656185891510b5260e0db81bf013125a609080f911a9256e1e58b4492b3011c0fd845b12de2874583493f8626237249cc6a70a9a1c4a21ec3cb0879246e35a8ae091e31484294814c8ebb))))) (q (q (q (ReplayFast.packedGroup 6 0x844101811d020a0424086812b059a1f4411b80e7006a235401d814f0caa05cc2e086ef0b0216d2411c9d5165a2af409d4375856e0dd41168065068a0ba409582d08d7b36c469645d78a1e28da29cc53911d1001615b800509ba156404e856f825a0b422acc31315b914e657c88e2809f14e46164005856e0dcc6ac80050906137c38f8721009e22dc5e688b4809f356410e8559179a013a099cacb0439013e5b688e9114631841df8bbf18a21b9c54d8799185d00161bc821d000a013c099803b046d013e15b83731ab2087402784df0e421af2027c2b7013a0dcc4c88d59043a13642b780e701c2013a2d2c8b115f222da027c7d10f4235743d8400586e60de415b821d000a08dc03281330716013c37786bc800b0adc1b98d59000a08742d285d705da0ba435e8aeb04521c8409c849d09bd175e2d282b706e635641bc8005043a04140848133025a08b44168203042a0b9c41188ab09be235438f89b90bae237a411c4d90faa218c2da882315fe1a5c2c78add05e61c62411c4f50aa91f560fe888282e703bc0b988b5070b0efc1c286870965169615b83731ab20de410e86190dde169435e8109026604b41168203042a0b9c4de87d509b22b7441186990d661b3c36889550dbe2e6a411c6a30e3211dc2aa47d591ba22ac46a89b90dbd1af66ac809d05d22b7410184d911be237445588d50d6a175e5728ae08ab323f445a840f9596239a202c8dd01ce20e2178c655196a1eca10ec7d50796086417888e1045a175c03a805f00ca08741a2869f0d420b0c16088850f6610443d0840f080a03bc084810d025604cc6a58467013236ac06e87db104615641cb846b091635ac35e48e184320f2c470808d056e25ac44681eb03f228641a48411071e19ac3e348e1856e0872467c22d00ea0194574402d92be198c21e802d119225ac1e48065051a044a426c5f511c107f60fe83b519ad1086210841d07b521260dd81b5836a02623f8c0450cc51afe23c838c8d7b13f42bb467188ca02622ddc1bb08ca005a0c1c6a70a9a15e441e870f0306199404c40918406176432685bb0b1a024232fc4d90a4e2512257c4dd1555102e23980fb09610f5615189d485af136c482400187aa0b5c0008337067214e4424845d1ad90f5616b8001066e0ce429c84ab0cbe37343388bd90d061afc35e84af07aa1fc42f683c30ef61b9c20584231a250f56593878707aa2132338c53900023734255865f05ae0cdc19c85ed0ce22c9c53e88ce8ce314e43388d6c92d307f459a47f18fe2158a485c0470b61212629c8dcd0956197c4248b2716fa29f460588cf8ca2313c58b884d8a26157a424c5391b9a12ac32f88489017116c43c42d7800214e46b185e105ae30b239ec30d0626213a381c06b09b60502308c30710c9000660785390956010432f890b13a21c0c4f080fd0d061afc35e864d05b212bc1018275077a16f40d68b170bb2157c4058611010e2df43c3873d0ec6107c1f080570002082a405c53913a21afc02084ab0cbe1c0c35e890b01fa278416c8275162e35b23f8c0a50abd1f0e07180eb08091bae3758b0a8a870abc5b283310e8e025c53385430ca21b8e375879c8123011c048468f888631dc339466d8d420af44fd42a980d622da140c5f51361040e1e582190fe610f422d87c3119233dc23c8281041a1ac466f40238046204c154810314ba23f22dfc0070022038c50b84a709ae0ee2081c5bf03f623dc0f988310c6a078401188130552040c15b89f10be32e044b545bf82060aa40118813003e237c54183f981d6038c05e80cd0346293418c8a2313210aa643f8a5f11fa0c1c154887e84f71abc405410384f625a408142a990ce1aec1888d6f106109ee43f884d04f6219c011831b149a204a13dc30b10620c3447e884d0046204c0d1836d0336265c14b87f10db2228c6448c690c4a35cc5de427984fa087a081c31311f9008e45187f104f223dc08188df004617c445b4235877e160c1cb85bf17de177a011c0230d1e1a4c34a827911ee040c46f823509ba1354474827b0bba00342878a4b019a0b440f081f3147e276a13dc0230796213411a84dd0206237c336850f0dca283447e423580d6008c34a8d2b04f2040c13d83cd133e172c4c38235059e0a3c6498141059a064c1fc427b8206237c37188e900d6008c34a8d2b0d22011400682a91c0633243d882d10422033411681df04be09ec1ff82aa8dc7008c08188df0d5e213433688cf133223f2336c27911ee189c4d64621889a19b461e43f986da21fa011c9a9116e01ac08188df00460e44513896d07f2146c4e588fd062621fc18a830d1062219c14c89010cfe213422682b70dc638921fcc9a9116e008c1c8896d0206237c13c88f7073e0e7445187f107f2033407f8a1b149612340e5858511d21ddc3ef43f9935222dc513806b07f205040c98451037a21fc50e88fd061a219c18a88311202309c4268319056e0e2a1fcc9a9116e289c08188df04f223dc011839f073a01ac28783f911fa188450d8c9302821b942288635038e0c444184a1b91461fc406680ff1bc212340e5846f10051b8e371810d14a50fe608188df135222dc513896d0a1e008c1c8806b04f223dc189887f062a0c340d5883110ce159c22683f907e20f341de87cd0b06170c480820314362132513c9a9116e01ac08188df09ba) (q (ReplayFast.packedGroup 6 0xe0c5a381f483d306ec25741b5815606d415b8d8f00ca07a4153898c83d307a405982450156363c471882700ca22b40028875044a17a43e881bb0f9109160558d8f00ca05ca112c62b01ca17a40dd814109b2177c46a41e98156363c03286a9043207a435241b5815606d415b8d8e836b02cc47180ab0d52001443a81b50432261c0f4cb4508b106d604d806b079e223c3ee80450b06176c1fa83f309b6137422680b70fae235411b820303c217042e1865707821dec3c087370db2067c29b8564816702cc055806b0cc601142fa85e103f608dc14781e9075e232c0da8d8f054e209a0f4c3f30b6e113458841b581561aa4035800510ea17d44e383af11961f440828e3b05d902ce0da885d01561aa40f48011058208440f6859100f6363c66e8cf715b634a4116824d104e02cc305822511aa35ec2da849709320502112c4090012120c50a83b71602239a0f4c21d0e121f420dac0ab0d520d4c1418789043a1f42073cccf016e3352055c00510ea23a408e82b70156287c47180e903160b4426c81e103e611640d58827020a25f4073861302862174360832105fa0da412a89f08157001443a8ca301d202aa073c00510ea17f412c81b505e226441a8809900ca114409f80e709b106d612c81e909b204f409d8065036907a6002887501cf17f44748a551952239c0028df881570d8c46a407b80be019405587d0807300e403d881f03e61d3a03dc00510da00e4161807b00ca363c45b88810f9e1784702847f045222b203dc039058600144368709023a01ec50f88b71b1e22ac082800f1c06037c09c81930376137c2878b0d171101ee01c870911620414161800501c225f409c813d02fe136416881c703c2114411289a7050622d41c88a0302ad00e612288b701ce00e403d821d0f420b041088c911b1e08cc48982a70076215440f8adb14b210241db8a15025e22d201cc245116e039c03d803881cf017c03287a101570b046c7407b83c207e43d081ed03d222c4528881e807300e410882a88073091445b86a9045a08cc01d80390f420b043c48adb1b1e244c40e82a714b210243058d7b173e221c24b8140807308cc01d822d048a22dc07383b5007202ac6c7869f0b6a10dc131807a848b0014436836311560914154c7a101ce3192114c65504510916002886d06c622ac23f88ad0caa22043e785e116be2154122881f045323fc14c8329065619f41b68677083a029430f87871995089609c85fd03762a0442a421d81ca31920b9c21103d608ca07fc05f156d0016002888d01fd00160f5800481ff087400280ff03f633e43d940ff83f2001204ec4db031501d60de84ae80b72cec26c400581fe080c15b821d045200146ac8319009f17841544005800a013c03a809d02e604e4066813f01fe084445682f109ba2354028831311cd0016114821d009e027403a8173027203fc108820300b6001415b83cf0bca0b9c17882a906320df41768539044e0892178c0e101ce1f42173c21d0bca08a407f8203056e356418c82a88453016c011404f82e6001403a821d056e016c07f809d027204fc027813309b208a41b782370bb20c6410182e70552237a173c075013a013c0998173000a087415b805b01fe04e409f84d904520dbc11b85d9068a026c1a08319019a080c15488b710ce0efc23583851afe366c2e284f316f605e432b8bbc8553195457086810b8108a6101837d05da089c112822911622b2c47b422994ca1692112c6910d7905ce07f8075000a01941128ae8826701ac26e813e813b03fc10a8005013903fe00288cf059a0dbc573409d82120b945048098809f01d402d8005043a0274467837d040608441a282e5009e2b1204ec07500b60874166836f021226441748203044a04e4027c5e1009e03fa03ac3d500e9016e00282b71b1e0d245044005843a0adc0028375042a27540b9804510460844099805b013a23a20b9c10d1b4609ea04ec0cd013a1c7c38e870b020a239c3e8805101ce235202dc133000a0dd410a8823019a275410882b702e608a4082805b0f4222dc073871f0e3a22ac02888b480b700141ba821510460adc4ea813302e608a4095810901320b9c082821d0956011410889ed05521c7c38e82f10906016c20287a50f650bc606680e50f6620e440787da855312ac02285590f6108a604e82a9027d05ce099821d000a0dd410a882313aa084410182b7079e17941c280ef013a04fc56b806504521ec41a2838b01c2237c696823511ed04ce10e800506ea0854411820310c604cc077810902560b3411b85d902e60efc5e3417386ea0854099800510460b9c08288630422080c10e82f101ce05ca178c4ab008a1e844f682f082e700141ba8215104604cc095810913aa0264082821d10c612ac02286f70422080c0b988ab0ab21f6a0b9c0ef019a04744f48d6b149614c439084fd0aee119449e817282671bdc10e800506ea085441189d50422080c15b813f15ae01ac0328229068a0e2c09987a101c234b42d241338266218e37b8863000a0dd410a882313aa084415b821d114604fc64a8105021a026402288ad0fa2156601a83f10ab21192451c06b00ca09ec45648638dee08740028375042a208c4ea821104060adc1e78863027e2b5c0328229068a09ec1c587d10d220384583853890c708742f283cf000a0dd410a8823019a) (ReplayFast.packedGroup 6 0xd041a28831102e0c6436087010a621bfc04d881b0f720c4c1b9882f13d61b8454085fb09fa108c41e84cb104e2d9c560424f84320f3412742c1814e1daa154c3cb0432232417541db858231f20ddc20313ca086205ac5830caa28c42ce83d10ce902be2658c1e812b0f2c22d8219168a025435880ae810b374c11640119032004441781bb0fea021440d87b9149a0cac19484c6810b0044042882510621aa405a882b062e0d4c36982b719461e244d240b59032004441781bb0fea0214412833f016a293418b831910621aa440f86d303b6209c23a84cb0a9a309438c84bf001e17220edc3190b36249415b881b0c4e1b7c37286830a3a03dc4b541bb802220bc05a881f010a209415b80e905a206ec4188317050629020ddc825056e03a416881bb0105075665484d8837720942cd82b701d20b4435a8917021f1a640254011810a209440c80110d8e1b344188817064229343fa818b00b601da008c085104a0044025c47508f21a4c15b898b05a203a44e689a4802320640428825016a0044418804b07962d7c0da404b9032021441280b5002220c440f82b70d46043c3fa80e900960b4403b81d51aba06ea087c085104a206405a8011021e20c20dac30d102d043e1868b4f102d004640f82b70d521a8c2c0810f00222bd41718653134a125441584a70bd60e4402584e30e36353c437404b856e25d410c895a80231aa415b80110fea03a465189c105a229040258b448023043c354811d0346004427189cd0d520adc4d28a170bfe13f42958563162614c41544011856e1aa435185270e3621bc00889a5130216a42534011856e00440ed8966821f207c0da800f12c21fd40d186a9056e043c06689a51c0e0482087c2b715062904651810f009628ba0dac2b70d521a8c2c08af505c6194c4d284951056129c2f58391123102d640c8085104a02740da80b485531b2415b86a90d461834378870e83e307c45e941b58fea0adc0d181b5150628040f080830be2269c4f88391094a129c26b84fd06fe2952122c3cd075106d63fa80e301d602f41868817036a2932111c591050106d618c83210f121aa441840b590320214412809d0fea20bc18b833f07f20adc26b8a73150628040f084a3094a147c1c88aa5138a0f2c154408590320fec04283631062270412283570ee6364417382e5042208743d780df0e9e380c651813903c2135441580b50432088c02281b507e50b9e40c836310621aa41fd8b45138209141ab8d910ee60adc50c882714820b4456480cd008a0ffa122c81906c620c435483fb056e0bb40828d2b1c59021640f83fb09060adc40c807709560f241b18831010a33746c786db1a5601945b182f10e9e1ebc1088173048a00ec56d82e704990bc652082cf1c06041426f8849027102164178085072e20bc3138a0b08a90216041808515050b9e41886a900ee12ac24182b708261b3c17385e5046a20ac2c7870919d90b9e10c880485c70b8c29585231626012446b42e395ea285a154c0491bc90a9e31d8de284c7307c2ae84270afd03de1df886b096635fc37380f7190101c6038806f055e1d3212cc5f5046d04462cb86150d45012e23c82b70d521b1c18686a30096104c30681570dba0b940888cd914661c6212ac4cb11a100de01b8a98849f0d1c1a282cd150909162ca88051b9508ae5308315061a24ac40b42258c7e18ec009420d8a9614842bd41bb89b2197c2938a95095106d61c889a6833f0ef40228a9b0796316a0c4c0991b2206ec1fe813f077a3112086c6a10d260e2a06ecb7b16e6032e3738c808157052c0a3874280f70bdc34282fc80ef00cc0558319125201ea019c0ab00ee1abc08684d300662cf450c8215043202cc1158099026606440078ace816701940dd813e806701dc26980ab0d5e043456b803303760b8c11540ab9c2201da03dc0770d5e04344d78005056e184c4eb8dc51b2e1354007807b1a561f9a03dcd9709a6043423e80cb1712062427c85570bfa055a03bc0b311c601ec06e807704220b042ee8583048a209c1c8819e80f701dc1608211048a209c05586a90166238c00288750b2a179c112407781ba02cc47180ab0d52001443a8077036a2d1403d8a950466176412a80ab036a1aa45a2807b01ba2a5411980b30076037405586a9036a2d141c4803500f62a54119822d07d6050440e8bec836b037405988e30432160c03b83910bb6067e315859c81c303844be407781ba02cc05586a9104e067c1618283168a363c03282a7036a07cc03b41b5800e0ee464e83ba80ef10242178077049d067e41380dd015601ec54a8389033e08b4523820d0ee62b9a0cfc0b311c6209c10c85db0b0603741c8819f061e239c313859c833f02cc471885d1afa0c5447340dd8166238c0da87cd0bb202ac002887501ba209c662862b04b200ec03582b71b1e098c04d8203079e160c44787dd196a170c2ce867f0c9e195c1e0862108321dec3c084db09ba1b9c36c819f11aa13fc5c5426381561aa45a281b50166096401d806b0f9a363c1778459045a02dc2b783f084b3001406e882710ea02cc47181b50bb202ac3548219168a095615b8975044b1f1c3268c0c81bb02ac354822504322d14122869f058203743e88a470ee602640848884848b02ac3548b4500f6363c67b8a4707061f42112c1b5016602ac01d806b1382))) (q (q (ReplayFast.packedGroup 6 0x20c41781d18d760c6c15786df0c5a11c20e6c0e90e05030603582588107004440a822b01820d7c04184fd0a4214a42938b13104a0fec0e68011102a0c6c15783670326247c09941cd904a17e41478011102a0c6c15781cd05b2080c0fd812f1b1a08b20e6c81f00222054157881b0f7220ac1f785eb05b2122c249826b0d0611bc06d848705f2073458a40b3803e287a041c08310620d8c0e88824810703041478011102a0c6c157835f10361ee4363871b03a220941fd80b306ce13740c9881f05b2080c37a86190e7220ac04182a70c7e08b463c820c81670d7c0e8882507f61c6c3638011102a0c6c1b381930afe15e4298854d104e27a407786f5026602cc70e41d18022205418d8a4d0fea03a432f84d90ee90306008876f1029014e3a38d370182025a00ec053105e00740c4ca8101870c1c40b401d80a620bc00e882b0c4e030a0a1ce01102d030e029882f002220540f887f5003a20ac2f5881b124a27ac36f86850d021a0c35c859d07220e5405786e7104e1e6407c8a67096205ec2a24053836a07c402987f4818309d42f585c7165e0f841ed80550b7a0f12029c0110286205200ec011102a07c43fa8053003a205c15780c110620cc40618827015e06245a7835083132a0441740c18022205400e881703e21fd406081438626284c40c40c1803a205c41786bb00a607c43fa8a7b015e209c35d859b002220544a38a81131e062440c871f0f2100760298011102a206c3dc80c11062007434e847908ee24d42da82a7105e229c1838818803b07c41e784a1094e050c41384e3002220540f887f501c603ac3d787bf003a1e420a1c4a70da61a9c0a182b91349050e2c882c50d4503060f887f5002220541838819064e2932029c011102a07c43fa8d43018220c40a1882f0d6a014c23b83b1079e19240e8800d0caa2d6c04b8531102e2bec4a988530996069471b41d18b3606220a1c053018220c40a181b482a311dc1e7800d1896132c2a4888912a6214a0a1c1f10fea004440a82af0662030c41386c108ee0f3c17d8143111212dc5514053818220c423b839103e21fd4008881502a220bc0b3830d102e0abc029415183e21fd41c883b508ee030441881d10d6a0b1c40b86d70d46011c2c8815116ba2bea163c011102a07c43fa86b5079e0abc19889df0e8e030c0778531104e1324007804708b60bd20e8c2ad0d3622fc029881681230aec63f40538022205419880c3104e1b0440d82db1a6e1bfc38080ef012209d429884fb0992050c1de830113ce0f740e880530885030e0088a671029030623b83b5072207c43fa86d1058e033424e82f101821a8c06182bb0f5d030623b8011102a07c43fa83cf008e164400787af186a0304413853101f2320a178c011102a206c3dc85930d4e179441380f9077e1a2c10282070e5a12cc09189e708e6014c45e42c7876a00440f887f513420d04163859305e2007638f88190e36007441742c7802220540f887f51342132c41386d108ee152c27d82c702a2205c1578346858f07c43fa859115de0ab41638817068f004440a8a67131e0c6440c871f0e250d063688391002207c41e784e30d4e37fc1de85ed1a3d03f607e8dce83e30d0441780e903e220ac3138a070dca1a0422a83910952145426c41f1868220bc00888150bda03a45568827068e0e441da81f11a8611dc4d084d90002115c41883db077e011c2c98aef058e2a0440b41f1868e0d0441780e9079e2ab41e48827002220541bf83a903e2128c26c80011062116c2fb41f188f207c44e943a9955a209c1a38391002217b407483bf1a420f7426c804d11990dfe1c88011102a17b4628881b0f7218642d589eb0dca1b7c41886810d061ae42fb890d077e35fc1ed89e7096605e420d8742868f0d0441785ed18a203a4556882710361ee425484a709b21a74234847908ae07c42da86190dca2a5c33a851104de14046bf8c43013e315a1a0c34110560d1c0748a03094e0a9c34e847903e216d21a3caad104e0f3c008881506fe0d1c418437f81d20ea41a0882b0022205423b82a713760dfc38d43a9868220ac1c885ed079e2ab41e488270022205425184d908ae0f6c1df859306ea26ec1bfc71d045620621bac6190b5616a445c867486830d041a8c31310310d061a888310682160c1ba839106fd0dd62f683a9158616721a0c5ed06a220c4363859b079e2ab42c9837f07520d044dd89bf08ae191c20983748753004440a822b0e350dfe008881501d212a411584d886eb1b1c30c86ef0cea19343878711032215521b4c59d1792160c3304351879e2ab44138011102a0d1e000834589b203a45d484a2868313640748b03095220fc0088499137e0ee401788cc85fb149428f8b1285ef1e4441342f18022205426584d9104e1e443fa42e78d6e1ae42d0409b8022205440d87b90136229c40c42c18cee0b0433a42e58bea01ac0998ad904650b8e48a88168313020c4e9406d82ce194a033c46b09ba02340338189174e0502008c06d00220c4c417809b860e25ec40b406d8136209400882b712d60c4c183882f102e1aec03682cd15a6281c413882b0106328c07580e30f5e088c3c48211103e1aa44fe883080db00444128313105e0c1c40b86bb000a026c503882b0106328c07580e30f5e088c3c48991105a1abc5a0808b00d9026e00888250692) (ReplayFast.packedGroup 6 0x1df43b688930cea19dc22e829e862b34dc37f82031141076e1f783eb0fee0fcc3c18813062a004418987fb061a1fe41fd83f912721c4c29881db0fee0adc4048e15100d0fae18983eb0ff50fee14c86a90ede1fda1fcc31907f1076e1f782b7062a0fcc3c1852710de012c351860703b6191c4df8955015e273466941db8096328c0ed8cd287f30c54008831311fe1fea1f9c3dd06261fea1f7c71b0e42204c1f6c3dd0ff50aa612782a8867b07ec6cf420184020cf451243dd986220441ee83290cdd0f763fe87b5186220441f683dd06cd0fb661888110f6a1ff40cb84c687d70c3418a87f9120200421f1c31500210f7e47d801087bb0cac263422388ea11e435f83c90d62088a1eac31514c20042137c67f04de19d20fbc5f503ee322a1ddc667002107be0f78010876b348c22586a108f211dc2198a2c8753007c406437f9012007c46a435192121d0a1a3c1f700210d063178676861f1624677430986ca0a5c64486d918d218946b98400860331ac4cb879b0a2218e217fc2af0662278a17ec3e30ae90bde21f82190f750bd60688517070d0bc61df83ed0d1603e4102820711890b8e184801085af0c3c00842cb871216ca163c583072e0e743bb409f88ea027a052c05507be029409242c589962522150c78d109507160e2856683fb13b4273855e839314d460841c589ca15920bac6d9154d05ae3b7886482a318dc31185eb072e2ebc4ca409f89962a8a01ac46d0a0e122a006c00d02ce120c01a800d0de2027a01ac6f5062a014a006c6f30c7618fc58e8477001a0eac3cf820d05ae280c43a88f90ff50036379863b0c7e2c7423b8035094205d40b5886d0dde18640b3830d01d2038c07582cb0fce16442d986a3001a16343768150801b1fec43682d30b3621d427181c5001a202a0e2c5930a961a2c274820303922b6c1438714806b1bcc31d863f163a11dc0ba816b10da18640b3849d006a16ac2d481c501d20b2c3fd86a302a21a9c43a868b040635820a8c2d302a221fa0e2c4770e7a25fc16581c5018621fa0b5c63b0c7e2c7423b84a7076a05ac1684175972e16b4253409f82ce1bd4558858f013e07ec2da409f83f6059c37a849f0936231a029c05310f21bbc37486f10e7a027c06680e901c603ac5cb82cb0ff61f9c0808591173e12741d5849910da169c0ba883511ae1aa4357887f159621d20bac0c310fe25e43538c1482d70aec15e888281871b04150409f994607ec0fe8835109a274c0078cbd10fe25e450084a3013e138c38482d105761f5204fc4a70d4e05ac6ff8d951a860aec15e841080a71ba437888690f8a004439e809f0c56179c0618835055e280425184a70722168c5e4859d03c607942c086810b060b14198805302ea278c13882fb09ae094c0a5886d052219fa162c4a710d21f1443f89790b261a8c15d82bd11060eb443684570cfe19d414982530cc20bfc6ce87a68187360c2f380110c56012c4ed405390d21f14000887512e611d40b5886d094e1fec1c880c300a5027e186873d0dd2033407480e301d60b2c3f387fb002218ac2f3809f0dee1c9c163883511da160c47282c50b390b1e5b38331055e2d943a38b3714ce13ba04fc5e70c56072c434887f12f206940938121013e03bc163883501f221d423a81c50b0623943a242c78d5226ba162c62b0dee195451887270cee19d414d83d107410a9e14d89ee83db07b411142478c0a06b2053c65507821e043be824713b219dc05384530db20ce43a842478c3e18c45f58c110b4107c63188674833b235400088408313085c11641838d5e076a0a1c6c105e903d6299840c8137085c3c5401180222094162809b105d030e0ce833901e9020e15783310d820bec5a887468023020c40c8011048d01e60d2873080230624008401d8a2a253a008c08310320c4c41782f10106206403c881f003a0c4c41781f10fea0b1c06188310e3e00440a188270996060a008c08310321c7c008881510e224e417b40c380f2207c0418819062620bc0f887f50022205440d8a9113d618b415380c2858f004440a881b0d661b3c36a86e10dbe20c440b862d054f1d1c2728542803b020c40c82fd0039024623c8475023501d6074807480f3004440a80791062024426b84cd0002209a048c08310320244123c313105d0246048807910621ad436f862714e620aa048c6a105b2024203cc0831032030c041881900f21c744178a810e3d050e00888150106206418c8343028501e60418819058a20bc03c8343102e1aec53d82c5105e020c40c80790686205c35d834b09ae386c1534079858a20bc03c86990da21b3c5898aa5048e135c29284a0848f1acc53d4079858a20bc0418819058e0b8c03c824705e313f41838ad485b30eb407584a4848f135c1538bdb0cca1a443498617048e285a03cc4d70106206416c8079080e11dc2a5851f0b7e15e427481b7060e054a03cc4d7010620645898aa50a4a118415384a908720234075807885b30834589852505b10b8e162882f0313020c0c4881885b30eac26b84a10d4229ca163c2c50c3220bc0418819060e0b8a162c08306a10a9e4c185790afe154433842598c4e179c6384083810620bc008881510361ee4453422b88ea132c251420d89ae23aa0dacd9b100505f648682070646244207ac0f51b4e14f40be4083836a004440a881b0f72)) (q (ReplayFast.packedGroup 6 0x173c01143438686008a1a4c3490045180e386802286a70d4c01145fd8e0e008a2fdc71d0045164e2c980228bef1b4401145f38d9e008a2f8c6a7004517a635480228b7f1b4c01145bb899a25322a5c6870eed03765bb80dc833f12ac0cf44ef8b062392158c3371471010602082b080a7120c02944a994022c2224ec5ed14d5004626d8010804300843af44798d2a19b221ec4790b7d10c623c8e4287cb187c2184201808e0802060c1fb01810f6649f828287ab13742dd43bb81d6304a19ec2b713ad0c0e35f897e85af0adc4b540b3816600ba15fc363005d0a0e0178872846317d419e42298f862552073c5830c560a6451585df0b3a19fc0cb839d039102562a5802280671c6c011402f806600bc1ea88dc805f00bc1188840805f00cc0178807035e28ac019828310b62a042f4402f856e08a40178033012a008c3548d8f1be201dc255804505d61e24176820301de04140734283812a008c354802f04520afc1a982d7100e0a0c1c5860300ee01144b285fd0f12080c07780e78fb60e1407388aa85af0d7c01985fb05ae15f402e423191161f644534033806600bc04a802311161f6402e871b11ba14f41854033812a008c02e871b07ca2372017c033061608a401784a91662201a019c05d045200cc46e81fb0dde274a019c85b045200bc35d86df142a18641dd402f915617b40178841045217cc44587d9006611c42f84033812a008c2fb860e805f08a422d85f311560c0c04a802306be10f410c895f006619342e683c90bda00bc24e860f11fe19dc38d84ef063218641ec402f88b6011c1a3849b13a62c1c0178619176e08c22f9c8ab012a008c2c9822908b6115c2f685f305320d1c24d837513a50c0e04a80230da60174382822902ce237442d888b0fb20744181422991b208a430985e70c1f237414c888b0fb2183a309c229012a008c53085f78e3601722f8c8a711b908a611485e987c62372114c8d90616267204ac35f012a1b6c37b872500b9025644587d906be17a442d85f7093a184c1ee8a1f0be201dc04a85e10451184e2fb85fb86be12744a845f78bd2216c16b88dc8be327e442045e991ba0c842a6c8ff07c501862a68022804b143454f8c5118ce01840128b8280a3014446c43b589b60ed227fc69b14ed056627f81588bcb03a426c88c68b93239c000884a8b8f04143d945c58d6a2f6218ac6930d3a1b0418a45958aea118420a889089f313e443e44738d1a167c6a384730b2908ae10981de82530604094822b0231170e0f289268b83156c43745bd9092134c45445af90f202cc46c45198a3210922d6c397073a0e7c39d45ab8b0a188c2cf45a981ae13ca055c2f905f608ec05545a7851e321a294c5210a522c721bfc37f10e9169602f84b9828204e425c8c5e8b2f20d41b188408b2b078c491430986120c941b68c69164a1ea22c8c475099a348a0f7c3ab041a07ba0a8c1510e7116260668ddc8613265c1b3819706111356032813f1a350ebe45a8ba311cd048e220812285ef0ebc3ef410789aa1634083422392be0f24255807705ed040e4af845b0432011c1e587f313fe088a019c0050796011c10c845b02061f2c0198b450d622c1a033c4dd00d6019a019c0330956137403587f113d904ee42481410276019455e45719022239c700886486eb0e4459583748adf132c51a4565857631f21f7c3ab09b603a44d583ee8ab3136c61f4557939a02f22a4c59f0b3a07940f1872a83eb03a40fa417588ae06bc3f08c29038a0c940ba453d8bc214f2065c0cb096502f607480e301d602f4669454388ea2c3a29ec2990c1d07de15281f6820f0f340358245020e226a29cc0e51b5103d607a88028a6b1b0c4a54179864a1d0a033cc9500ce0262065c17901950fce50a831083df07bc1f9451782f2151a079c0f3019e0482288c64b0b65140603b884287b3139c2d7855307b113e6408801f11b9139e00a84e687e313f4255804508d6292c066823510da122c26e806b095e0e442b883f089df18fc29489ba80970f2c15b804b15ea276c4d28d8288df11bc069848c89db0c2c188884e89d320d4420801f0fed0ea61d488d8858f0e7c16340d9873e03644c944e78026002c263c0bd0ffd12de0748cd287530ea443c44338d3a03146d8838c83ff10bc21984a0802307fc00841f783ee004207fc0ff002109461288bb280a7094402944a984a238fa24ec2511981126e3f78010892f0944717449584a2243a1c1c383002107d60fa8010890f29d4008447f8c7a0042125c251049511c6320801088b334a4008445198e60042225c251151510fe1288a5884bf097c008407d84a201f221cc2510c9109861308010884f094432342a5854a0042155c251055509261288248849b094412644238c86004218bc251062d0996132801083e707cc00843118622004220eca010eb9106e0fd88c688230a34179440d81ae292a202c69f12e9100600b83ff8af210a4233430b861600420d9c093036622a21fdc73110750fe6116822f00d600ea1dac58d020e0f1c03583cd048a27d444d4267871212920acc53516e22d5c0ac856283ff07fc07483ab04ce227447d8c6d076a16d209fc13f017e0502133c69d13ee099a1f9c97700210fbe0748a7f126a12921f5c9c90ac90a7e2928b9a8393117c36c8794814f160c32a8a31121a07241e080a70f02) (ReplayFast.packedGroup 6 0x1b2c70f848d0eb213c2048c06b013a07341f7897109b603a40c088f50122129416c83910336269c0f0867a83a307cc185803f0bd22a0c3c480bc83370af458d4073889e01ca08ac0610c4500de08e82bb057a131c01b81a309fa0adc1af801f05060ae435081150a4e14ac291800b0bf20d7c00f828303361cc450987bd106e20ec1b682d9149a159c13684cd08a60d3c421419b8e621f04428883310aa0b642b384cd08ba114c42e836b18ae158a0c8c51f053d045601b81a309fa0adc15c82ad149a0db4508803f0dc21b9435c8bf50d76066c42884c0807f00fc432405585760ae434d86950492112c1428620806f00dc1af801f0506047415d82bd098e02f435088591a660adc15c82ad00aa04541af857d099628440ba8d7d0442212a0bac1d111e9045601b835f003e0a0c08e82bb057a131c05e8d330db6016c019872307c5015608e835f003e0a0c15d82bd098e02f444a83ad0d4221640c884e3095606bc15c82b71a66218442a85eb106621443e080370722006434a82ad0c7a0dac24e8457185201541ed853102ea0ef41e284c902d204520c8c35f003e0a0c08e82bb057a131c350885905720adc05e8d3310c22254419803707220ab4265885d14ce0c9c019825910c900de15b82b9006e068c0c88865147a212a0f3c91d0c4506460c8823106be007c141811d05760af426382b9056e02f46998861112a0eb442a883310a21f040d1839100320dac22a8c490b06161c21d81e705661d6c3a5820a84630d7c00f8283023a0aec15e84c7017a34cc15b8d7d0fca074644b81d1108d064601b82b906be007c141811d05760af426380bd112a0e4469982b70322285412c886083232194480884a806f047415d82bd098e0d7c00f8283017a22541d98d33056e0ae434d86950db61bd402d83e30462109c302862503220d6c13f8289006d08c634d86950c42181421342218ae2219418d887c843f011c2c9890b087217342f98089072a0f22102c3490c260df20ebc5e90d5e0eba0aac8f507de23740e981548013002462682790cb5074e00281f707de17d406081fb12de09f416689d518de087c11885b30b621de41c8843906f20334209852f130a1374534813282ab21f447a81d301820a3c52a8101818209f4147870910fa17d426e88490a7220e447782bb03ae0404118826108720d9418b82ab0826182418c8305011605520e9c96f11e904de45a88f5026e25bc02388b50bea211447388111182237427c846b0552212c07c824115e22a6c1de83c3011e1e042c9876505be0cdc37c820b05aa074a09bc8f5116a080c10c884b0442239c102881101f204dc120c483048e13e2110c219109623d444f87ed0466204411084cd09a202cc46e42218432212c1198047042609041e382030442174427c80ef048f0b741578610848311f44b4838c844317bc1108df6845f1784120822f0432212c10988110bda22d42f388f5008e176446081fb0462080448584f910720c1c15e886506220b4421c84330c12181435186ad0b26172c473833105bd09062f688b50bce23d42f0896f040b084c102423385ee041a117c5e10bce23d42ec85ed116a011c46081fb046216cc48584f9045e08cc15283e7048e10e2102c709040220e209bc8c111b902ce19983a28137026c4ea40a3899607fa02dc0a30a9a016a051c321064e028c02d82a106420c641f182b712d60c3442a8a2b03462b2c70940a380b602cc051813707c6027439183dc826f016c05180b306be04dc1f681cd032628ac1f14137826e24ba0b6c4d701d201ac32f8b28814702cc051830d07c6111443040a38bce156c1f184451c120a6431589f900961e3202dc8f500b60d9419086a50ce1016e02d832106c228ac5c8405b8cfa22d447a87ed01660d9c0c980a30d0203a402d884b056205b426286730ec21d9c1028865057212a40d584d8840b34dc17f809710be08143008d170481016e0748a83031601dc223805b11a62192340c3670346204233ec8f501661a0433e836706421a964328e0906151a760f58d808d0319c41b3867d8326068c0e688108ce30c6419382d71095127e24f8cf48cdf007c017439580c217c431240cb8d061adc35c83bf072a032c6bf42c580c217c416246618bd2198229fc2b71519099e40888f5116a035c69840158b261882009c51f09b203a4005801500260e34133451381d228046dc8c3e86970d341a58098883b03a420e4185830a14ba273c4e7163910961a98316870717a41a4862280e718dc2898073072a1092160c2d30bce2d9c36088690f8a195459b8b5b15f20c640bd820905d61d8c3b086af010e21d429f889305820a6c33b4109821204ac1c1466d9c4e299a2ddc475099617c403085bb10a519ae29880ef0f6d199e30c862f068e16c2332c095082119861a986208caf0a3c49944978c0a125a2aec049156107fe23a81ff0ab9194e4798ab08c97193429886248c93183c312464788d62c9c25944118c4a104431146438c56177a320c3bd078e350443a40f7877e366c07b463d8dee1c9a31cc6f715b90d7637b835c8c631bdc33540238e32008a312c70f0045188e38980228c431c4401146158e2a008a2a8c5510045184e38f80228b9b1734011460f8cca008a1aac35500450d361a6802286970d2c011435786ae008a1acc3590045154e2a980228b9f)))) (q (q (ReplayFast.packedGroup 6 0x2484096886f0c32149c41a810d0ff606dc43487c510da028c43a873d01f20abc533831900de14c430a86230c9a34542c9406f855e03e425884b50d061a1c239859d065e0f4c1e8806f05360684054407f825a043441a87fb036e0094013c87d0c6a21a42f3802704b2281c0c286e507221a1435c86b714420b9c27e80af0dce078c3b088750f1e19b40658aed00fe082a096c283025a00940db810d0ff60a0c43e863516a504b60198025021a1fec06b85e7106a06dc3158ca1073e0e740ca8921027621b4096887501f211ac5788a4b024214c406e84fd032617e437a81750af504b649088350be2018426883950c460a34096830d18ea15e2096c0610be2035c2f381950f8a13f42948b1f1bc204b42fc85cd070e0684486873482771f1409d887d124200cc06b89c282770e5c2f586350a0a290c6988bd50b3a079417a410d82e613640b685e901d204ec046821506ae13fc1c5810d1b562fe40a085690ae6188a0b6c173036e21a401281d5079e062c255816d0066009c43e416d80d61364074816d039a233418b8849002615a41aa860f0c29062e0b984d910ea17c40308ab5031507560b984d90862062e0b9895d031505ce14181b7004a21a43e2821b03d217a403b81d510fa2484315873910da04f40b981f90c4a300420841d583aa0a0a10dc1b7006621f4107c51b152507a614181b7004a21a43e281d510fa2484315873910da137418681e910ea04f40fc85790dea15d4424842b084e181431286150b2609fc14489f103c20fe20fcc5e7124214a41f885930b9a189209ec46b00d613742988c2309620ef40778133027a15b445d41e98be201841ca8623051a31d41ad818d026507560db88690f8a009428d8151004d06de0db81d387c621f20c5c4d901d21d3c0c58d2514020b446d584a30d362ca40a0801300c216f42b98648836f06dc01241cb99fa2a0c2f489cd01c61f9a0dbc627122a13b206fc21501bd063e42887c10e85061628e86328303250428e874280271494009417588c2109a0b9c5e90c4a188c1ea85cf06b2026208fc51b14f1021e2f485bf023e0d4c0438304825b048424680ef13b904ae0ed8810823f16fc33041178692184c00285e9036e260c10a896305d613fc161838300c2045a082c69b0be616e44b5408f878e16341e6808f0112085c3028630805f0d2c3114025804a21e4017831311e90386157806b1916261c1668377040605a409c80ef15360b841968b26805f00940178878816f178432a834080a3093c16b404d86920b5a017c30707e62182012c04d01c200bc05b88f50a36125405b88f501c200bc02688970fca0094423851b0dc20c244cb86b90d6e069c0cb83d70e8500961af80e107520ae405b88f50b5e00bc44b85e906a6055403b896b07161e2417580ef020a1ecc10180e5070a22c40f4802500a102de05b830d10c102de02680b71202211a05bc35f01c216bc1d482b70bd234ac09580e1005e0d7c1d4807708d612ac15b8d2b0b5e17a4490835906ae02640328175006621246dd87c9023e1ecc16889af042205cc09680ef045a1f341fe80b70076005c2028603131105d618c8ca70099058e2c482d082570bb43c485c681c301340b1812b01d205d402688970fca280425384a309b613640708847060223d4186892b10c1038607482b719fa17a454183b9023e101c08280e102aa293c176417580b604ac0ba880d01d228040ea84a282eb016c02688970fca2544548851d0a12293419587a8825704ac29388f509fa2a4c026416394ae20320aac5e906a60bb2095c1ab1456013208fc1f903d61eca06fc35705d5021e12582ea809b07cc06f80870db61f94185886102ea0adc54180cd01d202f4406821103461f8c116804d02560bbc077811e8257100c2f4410183e60adc54180bd04221a74243825f1aae33da06fc087061621844bd802e810f0f8c47a40858d3e2ce40cd407d810a21f4002884b01be111c0728839039603a446e80cd113e1fb4043807d11ce11ac525848f09fa107c2838391018622d451d839911ea0c1c4778865160e116c18783bf1b26200a061c8e7037a08bc00284dd00d604cc077811b1536063c1de85770af20fd42268613079a195410d8154810f08bc0e5889f0fda143c4c28a4b11ce2d5c246846f0892021c45a8245058e0552043c50f0e62115c1c983990332200c5c7861f0ce901f6042887d01be111c07488dd01ca20e4043803189a606f40358133048a042c0e982cd07f2083c04c8465017201f40188435097a15da043c0e911ba22d4269808510fa06f4002884b01be111c07288390336033471488f5060e23bc4328b070186116c30985f100c2003c2bc801709ee10a40c2408581d20afc06f844711ba039441c80cd0fda0604042884b045e0a641b681a70f56021c47a80e70c56084c69889871169021e07482bf01be111c0c0835f01ca066c41c808510960334043810112dd021e47782bf05321dbc43285bf06ca0c6441c81cb11ba227c3f68b0708b6003c04388e70be2134c0958061097e008c23d828717e504ae26985511575021e525899b0a0e1dbc1b68365032e069c0b183230d96021c262879d0ed21514121840b1ae102162f489af04221e2409583190109060607488dd0302212c2c4807683031fb406680e911ba06ac2878367147a0db41928323052e) (q (ReplayFast.packedGroup 6 0x154430a81050705005e0128013018e227c3f6861310960194058803510220c1c43282af002e239c2f880610c46185435985f70be62e6c20b802711ba01a44c185cf0bce160c315873913e21a340f181e50a9501a646e8025136e13443158266802f184c07c80690c2a005c0c9898306ee173c145862b13e207846c38124802f184c07c80690c2a19341be828f0bce18ac33c844d002e15ec27e840d11ba135c292851f116a02a45cd40698c2614c42a882cd06fa064c2b4856b13d212c409088dd08d2310201ac613037a28241be82cd0aa2028c4738035039a137425788dd105215e201ac62b0bce1fb445a840109b200d446e4065804a004c063884b0c260c641a1834b10ca0abc2f38311015a0184032881105b603bc07885bb11ba16a4034881111ba035c44f87ed004a22d413385c319310196425806509a6283a056c34b069a212c1a18865055e06fc18c88e714ce04ac04380ad116a239c46e83110bce1fb43158034819317c408a40c7818e004c3098025060e0c440648193037a034c06585f107d2188a065c6270bce032a069c1bd0326189c2f380610197281c53c8a210d721aec35b851d03c6079442887c10ff221740798802819300942f380c70026184c1be828f059a154430a864d0681031e05880250c6a0324009834b06920d0c18c8613018e032c265899900b9031e0638024819724dc41e40c980260d2c1a483430632009430980610162031e0638a070d0a1aec55f8bf4818f18d44cc805d015a28543fc40ad837e02b2058c311002502b626c84d48153345401b40278996149401340a3837a2824269854f10ae0ffa034c4d10f2d00e60c88578806f164c2f985cd0c41009e03085bb025215e200ac0dd15e1004e0128027002a004c490803310de18641f1803714ae076a01bc52709b20a642f38a2b03262c8c2bf4013802a009c0098037007201a442585e919fa043c0d180a3062e16fc1a981550d460b5c3c481dd071e031c18240a3823a07cc03f8a83036216ea034c013002a009401381a3145601a203fc5e90aae2a0a034c1a3140e0db434186b90d761adc14a829d14f209640c2836709fa0e441c086e7171a02bc339830b02f605dc6eb4039804e004c52b8027002600e40d1806786ce0b4c185803e8073009c0098a57034629345c6831b061621444534013802a009c0128013102200e43fb85e900ce18d415b810f00d2135c18b85bf06a61a8c16b87890b0202f42ee8ce680d3004c01c87f71022009c012801500ce18d42f488010bd601a4162800f084a0b5a034c9cd017a281c6c18a2080cf17a40f982b7021e0404541806f017a08443c489af139a33dc03082c50996044c22c8069026a02c40e180170bfa2bd201cc027002620443da87fd114d004e00a84d901d228046d584a30282004c42485730ad217cc30786150c4a20741448d2f045a19141324015804e019c490803300fe00542f880611c76188a00ac067004a179c03f8027053218ac141801f03b600cc49080150a0236fc33f8c0d089a193401c813d09ba005c4e78614807311ac05185e90c4a14c44f480ef157235fc01c40a3806a20ea00ac033124236fc2f38c0d0c9a0a641b287ab192e0c640738014800f001c0728b28806b0e5c2358a3b006a291432e407f87c6019e013807f00ce0a0c0128027014601f405488b5145212ba054c89f0fda268a051c11f0049021e03584dd185604ca033c067004e01fe1418025003e01fa033c025004e019c255828300ee028c42581f3010e1fb425580771096227c1cb8739006a186c31486e7192e1eac3398197064a0d9a051c11f0505019e141801f00ce01fe08f812a80cf01fc03b846b0bce36fc08f889f056e01bc5228067014622d203fc11f0fda227c473884b03e601fc043c8b500d60c2c04340a3872e1ce411a8a3b006a122c30d8b6305ae034c06d815d1006219418c82b5039e01ea033c84900ce01da043c8650ede195c52d407f8f56325c2358a45072e1ce40b080350c3605e41b34027804a06dc08680270bd201fc019887d0c6a266414180a30bce18d45038a2103c2072a03fc0270bd204340db8087090601fc490852710de0944056806109960e5405481fe815b149c67e810f139a08a421e87e680ff021c01385e9036e01fc051c0610ade33f43f3831706a61e2203fc027021a06dc15b807f062d021e01385e9036e0094141811f10fa24840438061072a188c14683590132028c37a8605137a109c10c842b145e15ec4ae80ad103a08b2051c027004a0434141811f10fa1fec4908087072a035c27e85290c1a34d429f4087804a06dc08680270506047c43e89210ff6035c2f48875056e01bc04386f504a2028c43680c90c4618941ac89bd01320f3410c8465150e15ea064c2b700de17a44e685310aa202640348465019601144c086a30902001c06280c9198e388a065caaf1571028e15b8643163208643994087983221d203fc087030e0552037c5e901bd009e08687fb036e009441a812d00de00cc013406f825a04340db807f1242149c437825100de135c0518061058a0bf405740a389ae24844378527090620d43fd8875061a1cf41578a6715da0c6410180a30c2a02a6302859481471fec41a887501f2135c29385310aa212c408c815708d21b743948a1712ba182c30382bb03bd01be012807f0bce) (ReplayFast.packedGroup 6 0x860128003004e006c00b812b00b621b43e2886910fa18ac02083cd0c82008443a8af101f20b7c014c5410df62a6c19b867705362c9a010c00300b602c200dc2d30006016c43e886d002e1374035801b0506149c07488cc8037000c02d887d0e7a0cc415786c110da01ac00b84dd05a61f144348025090602841e6802110ea001c235899f077a02a429a88a505f609c40388c2301f629140a58149158216b40f280db003600a2010c3cd00d613741e3810707ee34ac29c856d13e5005e001805b004a029c00b887d116a212c02880050041005e18980a70006016c01380250c5621a43e2886d106a005c1f682a70e7a06945b480c716ce140c1a840178c560274141801701bd029e001805b004e009400080cb019e1fb444f88b511ce029c034c3c700d21842068c6591a19033e18980cb8006000402d8027004a21f443487c510da21d405383c7016301a439e406780e6326c3a140578006009c22b80250c5619d432882a71aa2056403383971a62078c0f285a110060f843a080d100ad02b60018025004e18ac32a858313e219dc05686748083000c01280270c5619542c189f109de243433b86750b3a078c14d841908be1d14058878f06720102063c003004a16141f240bb862622d2055c6c105f208fc11d82fb028e052c148867f0536146405540a180060cc405040ad8b3a079414d83a0815332dc17f823d096608ec3bf40a1966e000a04dca010002026c473407b878e01a6198874713be0c5433540678a1618dc033401f800626cc012400380060c4400f405986921e22026c4f50821004e18c8a6d0695000e01280a9004e007c03480130006031c315804d0fda227c408884b034a24241538059116a115c61481c504de0c1c43282af16ca1b2c26287430f3a161436184730a8d016631582a7034a242444f87ed079e01ec46e805901de03e42a188e680f7069428780d7081a11bc03d8b5710f6049c0f181e50141000e00f8069004a02a400980271a3a000a04dc4cf1b7236ac0d98141059a06244ea40038c5601342c980ad07b203a404d88b508ae09bc33a867f0c9a0a3c00182d10e9e1a6c0cd805f0312275444c85a5069a008a001c89f0fda078422385a30b56167c05d839b0005026e1e6870313aa0a8c04d40ad809a212c44f87ed0c56143c0a88bd508de22d41c8839f073a11243ef88e70b12292c18388b500d60f343f6886501a6078407040598242049406a80cf00b2152439f85870e5d01ee31582a70d12290c2d1859f01b2161c03d8d0d04ea09dc488407b888602c405682db02de12240bd85628007161c0014069804a02a4034801f0026031c010c62b0bba1fb4408889f034a00844f884571a8e078c03983071852071415386750cfe09bc432864f04a605243a1817b00f5028639780a080d300942ee80a900d2003c009862b01ce115c4f881e10bbe19fc14783f90406299406388dd0196239a073c013004a02a403480c71169032e00985f1099e2ab46a985530a2610b42964069879e00942c1801f0026001431585db015201a452881e1018e237461d855880d3176c31585830a1e27c406381e303ca1fb444f884b17aa2434237839d08921cbc3bd86730fd601a429b83c1036902a6189801e807700140dc84d4803f004c012801f0196039c436803b01e2248407987fb18120a0c0d285930c5617ac02980a881e7164c22b862b0bd621a43e280c710fa248439c82a70cea09bc141864d01d2280402980a90c4a066429886d90abe1eb427e8c5506d100ee4368457004a18ac2f588690f8a160c01d89f103c2078c039859d0bbe0a9c33a867f04de0a0c327828f04ae03cc3fd81a5038a1d5c3a180cf028a0592079c0e907f208dc168805f03b1015634f80550c2d039e065801f0026009407380f19a3a21f2073c0170b26179c31583cf0f8a248407387fb034a03c414180f510ea012c4848907106a03cc5ce854901aa0e1a07ac475099a234407a855d11ad03d623a84cd078e234423c865281e3039c3fd801701ae143c0d28b4b1ad2048443a853101de12143db40e79242005c2c985e70c5601ac06f828309b60ed407481cd013a0c342ff8c9300a6071c2aa81e681bf01ac1e788690f8a143c5ea846f07220e741cf87df10ea11ac52580cd061a213c06981e103c62b241688835055a14d407a40d3819a143c034859f01a6241c1c34017879e21a43e280210ff6037c00b40218b06179c31581a513e2078c2ce8909054e039c2a48021019e049a073c2c7167d037e2c185e70c5621a43e2873d01be0a0c07484db1402339a06fc5830bce18ac28789f103c2078c0f28bd5061e0b1c237839d091a200c06686c505a20ab434640a18e7e1e6402c854701421582069c1930352057c09c825d04b603bc13486468197007c5308012818f18d467040b188821a3a056c87b0245028e11c807a803f0f8c00f4069979614ec4f44067873a2f5200fc01300d2028c00f8283015a07cc033884b0bd22a0c5ca80bc80cf06bc03340ad80d2004c19f80a28153115c614864b0ce9028e0348013014602a440880ad03ea212a056c92b196502a614180130146204403481f3196624ac42582b702c601da051c0130f4a0092034c013002e0092032c30b006b145456340178f4a21f2009c0130626005a013c5e70049005e0098613002e0d2408b8205059a))) (q (q (ReplayFast.packedGroup 6 0x434109838901ea34ac15c831704c101e60148283008e01e427c408f872201d2039c31300e501e604e807b072218642868a9d15bd01ce07880e1014e00a430c830700e600a446e80211022143c03c4073922a30e442d405b80b601ca020c5930b9e0102000c0d900520a0c02380f100ce029c04e859700020d8c43a858d011e057c43640d986260362073c2bf10f903860148047020a04340338217042602744ea83890a72049c07280f500be137c166810b0271036606c8029033a17242868acd0c32029a06cc58d014e0384047822f116a115c03380d881c3029c30c80290d6a2b7c6e840a780ce0382047c047011d012e044809f0299010610b80e68053012c0208029022e040a020c041014e00a205ac4570bda0362053c593022e011c07880a700ce0384068809f016a11dc5e880ea81b303c4023815c808300a406c831303b604cc0208a571069010601480d90266076c079831314ae0102079c5270232045426b80f3013e105206cc06701e2011c06c80d100f605843fb8801000217b422b814910110586014813306260694515800d801a20d20a4c58d0291057e22b85ed029105760708149013903ae09e8388803f03ac00f4129816a139c04d8074803f038c00f4009879604a2001c009000505664778002810b021400141378466000a010c021026d055e2f2800282ab281400140b3804202ca0a8c21f0005052e0c18002805b00b4001414986ea000a0a3c92d0005040e0818002828b1644001414187de000a09fc1ef000504f62b280028277106c001413583ee000a008c011000504ce238800282633514001412f87be000a096c49b000504a61118002824f08040014125844a000a091c1ed0005047e172800281830304001406d80da000a08cc8b3000500360068002822f059c0014115841a000a089c281000504363848002820f198c001410592b2000a080c969000503ee580800281eb196c00140f38cd2000a078c45b0005039e46d800281c3274c0014047808e000a06fc021074503662f7800281ab174c00140d395b6000a068c9570005033e1dd80028197328c00140c794e6000a061cb07000502f60978002816b350c00140b18fa6000a057c931000502b621b8002805700ac00140a995d6000a053c9ff000502864b78002813f18ec001409d8b66000a04dc4230005022631f800280f716c400140758b6a000a039c5b7000501a62c7800280cf07ec001405b874e000a02bc3ab000501462fa800280730b243514029805200e4025c00301d2011c22d89ff03f61c243bc82ca8073000c4608003008e116c4ff81fb1a12084c25b8d26805300a408e8003008e116c4ff81fb0b66066c2f78d0907620b4428882130932127c50b4031800634cc0cd4029805200940258003118200e41e48031062d012e08e8003068e164c023845b13fe126c228847f09ce17dc23b8bd10aca0e22024c33f034a1454398886c8073000c2c9804708b607ec4e985b301120ec42e684388063000c02382b90b7e04c2014c025004e184c18880031182011c22d81fb0b660ec410f40279a3a0c42012c003008e116c33389ea8043166c001401788ce15ea001c003004a29c40018021002e016c0e94021802e0c4200fc0bd0fcd006e658827a802f007c00b83cf0006009c012862b003600a401087ed113e00c4024873911ba0c1c43286c100a2212c15b82d7157208641e5804b19fa043c18c86970dfe1c04326853104e61f1c2b784bb088e20e4088837306e200e2028c8650662027c2b840498006005c010889f0fda006c183886516d2000c01380250c56115c33a8651054e014403340298036005c1e780250c5600a40de80210fda227c39c88dd09b21072014c01b002e0f3c0018027004a18ac0188dc700421fb402b800507b2212c074809a80430c4c00dc017079e000c02d8027004a18ac43e801b004200a414185270062012416b8ab904320f2c0258319031a1a5c35986e90d9a1bfc1ae864d011a09cc3e381c10976098a024c003004a005c02d801b0c5621f4010812b00520a0c1e788350083010402440518006009c068802480930c3442740419566027c43a40318006009c012862b016900a60018025002e016c31587c510d21ce2010c7c510d20f3c39c82830a4e0d1200dc003004e005c22b80250c5619d4328826f054e016c3e2886910fa1cf40398c9b16d22c843f440178042006c00b8049116a212c02880ad004a160c0018655004e18ac4f881e315f2167433b86751a1a08241ce829b0f25008600d80170006012445a802111ba0c1c43286c1055e0cc403a812b14ce2b8403d88e68043012445a889f0fda006c00b8003004e00943158031025601041e6806911ce03e45788029004101a603480028063120c31581bd09ba01ac29c84af027e03346f784470062239c6508a4b072213f406140498626006a010c043077a0b7a00dc0170006016c43e886d003620d4010828319fa043c26b85270606128402981eb04220e942e0842704a2182c71c4021856e000c02d887d00420b5c55c83cd043206340248875033e0c340d6828d06b901261e688450baa0124146863080430adc001805b10fa009c012862b0caa27c40dd81e305821cf200dc00300b621f44368017004e0094315801b0256008414185270ab6027443a8ab30e7902760578dc904a9) (ReplayFast.packedGroup 6 0x3012004c013000a00ec01380130bd20adc1a482ed0622000c1898811116a032c02c80bf1072115c67e8599001100ee01d8005002500ee01d80270002004c0018313102222d41d781d708ae00f42cc805c807b004c15b827b011a032c183806706260c4423a8cfd01c620e41088111049a034a01dc3130c71008e26c813a804300042098664803b00042708a490b02023a009c0130626212c01380208027004c086830700ce0264001801d037a184c18881570626008401186970d3617cc2fb8d2b173620e406180ad00760df41a58463017100ee21f822703bd008e000801d0042000c00780990c26004c0338313037a055c0438311021a008c1a6834b023601f456240238002019c0ab8613037a000c1be82cd0546154430a8623137a0bcc69280a9081233d2010c0990c26004c033815700d900760098099004e0074189800106220c1c2f08003116a1fb444f886508ae0abc00c88e7077e0c3c07e802107b2137c287803b0abe0d2c299804f089202043a1402180ce043407487791a4a280416888390d3600c40678021045214b200ec0270026019c1838099000617ec45a87ed113e0c44432837b055e0064473801d07b2137c29c819b02c5007604c85fb06e60dec188810d00ce03a43bc8d2505a220e434d8031019e169424b80228033000422b80670bc212ac05883d90a1e0c3c23784490abe159c040817109221b6426280db0f46248c2a3858b08da07f43464013803a027418980010132007401e80890256000c309800f113e019c1838865055e013416280610be2020c04280c90822004c03484090c0a00641db8074810b000404c85f10006003c34d86990be60b4426482f3012630ca041c001013217c403086130006003c1ca86150d361a641a682d118661322026c001060e219400188e7077e03e47008319009a1934042404d8c2638cc30a403d803a00f41898810807b0c4c00080030bc200740448457007a26d41788099060e21945b28311061e06940e289090dc60faa00ec09907e6007402683070ff101360008613009a1784001800f060e21441888a930c5e1b7c6ba851b0d06017407b8082809b0fcc04d401d809a115c540801d1a3a32b204cc09900e60276189884a8137000c1838854813301cc189830700822192044c0030175021e03085f109a615e44db84f70a5d021600088b51a2a239a041c2c510b901e60008acb00021ad432a8d0316b631a46288d7502f61baa035c01b0dc5016e000862f0d6a02dc5708b5b159a0a4c14d817b09ca1b646e1404f8002115c2f084211212169c33f404d9a3a000c54082e310a90116000826b04da013a015c6b50c5e2b7a001c3130005008600084130099006e5c281f08007000400d802b02820084022805b0c2606f426e800500a2019c086806b018212bc001808702b21dc41b7855100f6341430a402b800201e400d830710ca1b040028b051095006e000808300a2019c658834b00f20c1c432808505a20c44408804b11ba035c02d830f005617a400d806f05da239c04c80ef08d605a406e89e88057014440888dd01ae212c0158b6501da031405f808911ce005623580148113134403085f10985020e00080791022012c46e80d700a2019c183808510ca0b4432a86c115c20c64198884b015e2e4c10182e902aa02fc076402180b6184c0de84dd00c217c42bc89b7004214ba03cc04b00e6016c309806d80ba146c036407399a20c4202dc07300b6050446e805100ce04340428dd902b2051c04e80cd0bad01ce02d8515152604d202dc02700b6239c0288067010a0b4402580cd1bba2372036ca930621012e033812300961a4434b869f1041016e02d806d102101c62f8813c80db227c3f684ab00a2006c042884b00da1334063406d81be237202dc05b00370adc02880670035016e02d83070a2a01b44a087f880db2a0442d883310a21f04059405b899a11d416c814501c605640254047828a033426684750a2a011a025c0670225011e65481a50be22a3a01bc0010c5e178401b4041997a000201bc6b51236195405b8bb50cea0cdc19c829b039100be0f980510136016a016c6970d3e01a456840099a3a2372000c009000100a606682cf011e123a004c029056e0f2c10c8009019603545a14029805a01ac08340218c2617dc04a83d5005d000600080210626045c023813300ce029c0688089013e00a42c9803300820c34126803700960e24093800b0a420254311891d18ea005a025c11717a2049201bc067008e0aec1154029804200a4000831305060d8c39e8597014e027c478804b01e2045c02381430d26020a012c11701121e12010c001004a01b4010884b005200dc43e84f9053201f4098816a804301b40008025005203c40538037025a008404d84f9079e0edc13080fe80db00a40008025006e0a0c078804700ce02741c888ae806f029c078804700ce0274217861306220544658803708710096014802501ce212c44f87ed00522374033804701e202741c880a70c320c1c4328311055e0cc4010822f00e202aa01bc34b006d000603c80730002164c01482830a1e019c0688391149201b42748835108606ac09b83fa80db019c06883910052011c141850f022e02d42458469027a01b448182bd0712049c436892b10a901e603980f100ce01e4078804700ce02740538029020a)) (q (ReplayFast.packedGroup 6 0xc011829914aa0004019811706ca0c64064836d034e065c48087ab10ba00ec023804b005200f430c818f007219da003c063028e019434f86950c42188c326807f0cee00dc30c802d00e900160008003061a019c00282b7019601b4066806900760844030804501a60e4400880fb00ba01bc1264005800a0054033806300021cf40208033004a001c017815900121bcc03d807500a200b2004c001000a005439e804100660094157806700c60c3408b86f5013e013401080950d2613ec0a9817f011601ac00b4007800200cc012806700c6045c00181471a4a1a7c15d80210092002c080809f00aa004437a864d0c1e13f40078079004d001600a806300021cf408b80430082001402b81470092033403b802b004e11a40384005802a000439e8041055e018c01880350db6000c34f82bb009200dc0808011000a003400340018006004c004806700fa2a0c09880008027000c0098009803e2a4a001c3e30616000c00d805b03e6000406585e9010602044d740018046006c4328c97063e1fb4031884b007e0abc000876f14b60b6c1b384c5051e080c3a9822d001200dc0cd883900e6028c069401b80b6018c00f894100b235d43e088510d66229c43b88330632006615b805f0bd21e2446140038616000c00d801f1281003e00e800e800b006400240298052003a041cdef0009000e00181d2810304240024007800e001203ec07d000901fe25c800480f316f400240778b12003a039c15b001d01b603b8004800305f4000406b823e0012034c00500063712032c4af0009018e0868004801b003426f4061891e003a02fc21d00090176565800080b70d8c007400980122b8c00740599286003a02bcd2b0009014e1878000809f13cc007404d80062c72025cb7b001d012600187e6808f292c007404581420012021c50f001d00f6283800e807711ac00740398c9e000201bc05f000900d600188688063000c3e2402f81ca0012016c00d076d00ae246800e804f000c43a40238bc2000200fc51b001d006e001884e802b000c41a4013800621f2008c00310d9003e00680030505003600280e90046003c1f18a61000a000c00780e901960032007c001000a000c074800f10fa06ac0488067116a0b4439884fd0061003e28a8a93000a003c0d5801106161454540873110a9003e002800301d204c401a4009823a001600280090cde003c0958a6100060014009800f8006003c002820f0505003e0028003001219bc141897b1959001600080090036005409587b50ffa14f400a801b0002007c002800f058a07cc004812b0f6a1ff403f88a70fed006e00481a3145600041f18015003e009c002800f058a239c0f9800900fe0c2c00d40278002002400a8005003e31a40d18b8d06da003c16281f300fe0c2c01386bb063e25045b5851d0ea9009e42888a71065006e432884b007e380200ac00914c200541f18811150232b200ac00914c200241f1833f035600141b3831903a1002600187fb000a009c00d828301ae053c43e811712f200940048021163a00b404f86f509fa124c246839108d200e405e40098002000c3fd801b0506002406b814f10fa009c002873d061e17a42f8883506fe065400a401b8006002401387fb000a006c43e862f0dbe1b9434186bb0a3a213c15c802b0002000c2f08869001e21b416280f710e900ae26b80c68013000c0e980030ff6002449d8282803f000c0f98057022a135c09f812f003e2f7409440098002000c1f1887d0bc2009c3fd80050056003c43682c510ea0efc6cd802f001220d2017c00300020efc3e2886901f21a2c02180a5096612d410384eb02f606043a4402b800600bc02b8115025e2c7200dc003000a25e401281170036003404f85e90042139a013c003000217843fd8869000a009c14181a501ae2d2c484850f0e622d5c09080630a2e35a2013c0050006009c68e887d022e00ac2f480cb056e33f408780e302b21a8a015c0030019009e00183e300ca21f2004c003000a019c0e5400580060fb40048a570009006e001811700a621ba002c0030002195400485e1004e0a0c1f680d70036001427c8869005600dc41a873d0d8216a45b38b55061e2d6c39a86eb03421aac2568120806f000c004802705060fb400284f900821cf2015c00300020fb4013828301ae1f1443481a50a1e02cc5a5812114de20d41bf80ef15c20c6419e40278002000c0048cd110fa012c4368117004e032c0878acb003e052c43a402780060024668800d10f9002600183ed0012068c013800107c62d7c659402780021ad448d836d06420ca419586df053a18743168c690616063a004c00307da0024141893b00270f8c27c40098002000c1f1887d0caa21a400484ed012e20d4025807910d9002600080030caa1714024804710e9001600180010f8a195435a802b016e016c6818a150dfa011414d854106761c5c01b40038026001400080270012004c15b8003069217a430982ed05d60c4c04480ef040600ec1c288e68007009c004812b007a0004013800900260c440018313060e032c44f88b511ba219406686550bc61b0457086fd066a2b2c1878b790b5201aa01ec001004e004c0018313116a103c01380130d5e00f2013c00900e6184c013806c8077000403080c90c2a17cc14582f2804f01cc00985e9060e0c440658059142a) (ReplayFast.packedGroup 2 0x6001414c83650632000402d811700c6006400080050006008c14c8a5500b600cc186806700c6045c1b28319019200941b681a7032e064c00380cd005e056400487bd106e1e344218053063a00ec025804f0e850026066800500b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482507 : (runProg 6 (evenMask 217) (s2482507,get4 s2482507 0) p2482507).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h90 h92 h94 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2482507 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3948,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z910 90),(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z306 7),Z4079,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1165 71),Z2112,(R u57 Z2923 57)⟩,⟨Z519,(R Z1473 u157 157),Z2332,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2488,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z999 84),(R u37 Z1911 37),Z2758⟩,⟨⟨(R u7 Z341 7),Z4100,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1209 84),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1557,Z2358,Z3306⟩,⟨(R u14 Z769 14),Z1734,(R (R Z2565 u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1046 u5 5),(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u65 Z418 65),Z4118,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1276 121),Z2218,(R u57 Z3118 57)⟩,⟨(R Z598 u92 92),Z1580,Z2401,Z3353⟩,⟨(R Z805 u78 78),Z1787,(R (R Z2616 u59 59) u179 179),Z3907⟩⟩,⟨⟨⟨Z182,Z4059,Z182,Z182⟩,(R u94 Z1117 94),Z2048,Z2832⟩,⟨⟨Z470,Z4140,Z470,Z470⟩,(R (R Z1367 u59 59) u155 155),(R Z2272 u124 124),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z665 14),Z1614,(R (R Z2457 u44 44) u176 176),Z3501⟩,⟨Z864,(R (R Z1844 u44 44) u164 164),(R u60 (R u56 Z2652 56) 60),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z938 u20 20),(R u101 Z1892 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1172 71),Z2135,(R u57 Z2927 57)⟩,⟨Z525,(R u94 Z1528 94),(R u14 Z2339 14),Z3245⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3666⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4010,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u84 Z1006 84),(R u101 Z1933 101),(R u56 Z2765 56)⟩,⟨⟨(R Z360 u136 136),Z4104,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u84 Z1225 84),(R Z2169 u122 122),(R u121 Z3038 121)⟩,⟨Z573,Z1562,Z2369,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u14 Z773 14),Z1751,Z2573,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1070 u69 69),(R u101 (R u71 Z1999 71) 101),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z428 65),Z4122,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 (R u90 Z1319 90) 94),Z2222,(R u121 Z3136 121)⟩,⟨(R u14 Z605 14),Z1586,Z2409,Z3386⟩,⟨(R Z810 u78 78),Z1813,Z2632,Z3912⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4065,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1132 7),Z2064,(R Z2855 u120 120)⟩,⟨⟨(R u90 Z482 90),Z4146,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1388 u92 92),(R u37 Z2285 37),(R u94 Z3188 94)⟩,⟨Z705,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2465,Z3524⟩,⟨(R u84 Z891 84),Z1854,(R u56 Z2659 56),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z328 71),Z4088,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1184,(R (R Z2142 u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z535,(R u94 (R u90 Z1537 90) 94),Z2343,Z3259⟩,⟨(R u71 Z751 71),Z1712,(R u121 Z2523 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1019 84),(R u101 Z1938 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1250 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3050 u124 124)⟩,⟨Z579,Z1566,Z2382,Z3321⟩,⟨Z778,Z1755,(R Z2589 u122 122),Z3866⟩⟩,⟨⟨⟨Z154,Z4051,Z154,Z154⟩,Z1076,(R u56 Z2023 56),(R u56 Z2808 56)⟩,⟨⟨Z444,Z4130,Z444,Z444⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2254,(R u121 Z3143 121)⟩,⟨Z644,Z1591,Z2418,Z3424⟩,⟨(R u1 Z823 1),Z1819,Z2643,Z3916⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4069,(R u14 Z264 14),(R u14 Z264 14)⟩,(R u7 Z1145 7),(R u57 Z2076 57),(R u56 Z2865 56)⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,(R Z1392 u92 92),(R u37 Z2294 37),(R u94 Z3200 94)⟩,⟨(R u7 Z714 7),(R u94 Z1635 94),Z2476,Z3612⟩,⟨(R u90 Z899 90),Z1866,(R u84 Z2677 84),Z3937⟩⟩⟩,⟨⟨⟨⟨Z35,Z4002,Z35,Z35⟩,(R u84 Z952 84),(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4092,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u56 Z1197 56),Z2152,(R u121 Z2940 121)⟩,⟨Z544,Z1553,(R u14 Z2347 14),Z3263⟩,⟨(R u14 Z762 14),Z1727,Z2537,Z3752⟩⟩,⟨⟨⟨Z87,Z4037,Z87,Z87⟩,Z1023,Z1957,Z2773⟩,⟨⟨Z386,Z4114,Z386,Z386⟩,(R u121 (R u90 Z1268 90) 121),Z2203,(R u57 Z3111 57)⟩,⟨(R Z593 u92 92),Z1572,Z2388,Z3327⟩,⟨Z801,Z1761,Z2594,Z3901⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4055,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1097 u30 30) u150 150),Z2029,(R u56 Z2815 56)⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2262,Z3155⟩,⟨(R u14 Z653 14),Z1598,Z2434,Z3446⟩,⟨(R u65 Z851 65),Z1831,Z2647,Z3921⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4073,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R Z1151 u151 151),(R u121 Z2100 121),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨Z503,Z4160,Z503,Z503⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2317 101),Z3227⟩,⟨(R u7 Z723 7),(R u94 Z1647 94),Z2484,Z3635⟩,⟨(R u90 (R u84 Z904 84) 90),Z1870,Z2700,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z917,(R u101 Z1889 101),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z315 7),Z4080,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1167 71),Z2117,(R u57 Z2924 57)⟩,⟨Z520,(R u94 Z1475 94),(R u14 Z2333 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4007,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1000 84),(R u37 Z1913 37),Z2760⟩,⟨⟨(R u7 Z342 7),Z4101,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1213 84),(R Z2166 u122 122),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1558,Z2361,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u14 Z770 14),Z1735,(R (R Z2567 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u65 Z421 65),Z4119,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1277 121),Z2219,(R u57 Z3123 57)⟩,⟨Z599,Z1583,Z2404,Z3382⟩,⟨(R Z806 u78 78),Z1788,(R (R Z2618 u59 59) u179 179),Z3908⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4060,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1118,Z2052,Z2843⟩,⟨⟨(R u90 Z476 90),Z4141,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1378,(R Z2274 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u14 Z667 14),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨Z871,Z1845,(R u56 Z2653 56),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z940 u20 20),(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z320 71),Z4085,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1174 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨Z526,(R u94 (R u90 Z1531 90) 94),Z2340,Z3247⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4011,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1012 84),(R u101 Z1934 101),(R u56 Z2766 56)⟩,⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1232 u120 120),Z2170,(R u121 Z3039 121)⟩,⟨Z574,Z1563,Z2372,Z3317⟩,⟨(R u14 Z774 14),Z1752,Z2579,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4048,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R Z2805 u120 120)⟩,⟨⟨Z436,Z4123,Z436,Z436⟩,(R u94 (R u90 Z1320 90) 94),Z2250,(R u121 Z3137 121)⟩,⟨(R u14 Z609 14),Z1588,Z2411,Z3388⟩,⟨Z811,Z1814,Z2640,Z3913⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4066,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1135 7),(R u57 Z2067 57),(R Z2856 u120 120)⟩,⟨⟨(R u90 Z486 90),Z4147,(R u90 Z486 90),(R u90 Z486 90)⟩,(R Z1389 u92 92),(R u37 Z2287 37),(R u94 Z3193 94)⟩,⟨(R u7 Z707 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2468,Z3545⟩,⟨(R u90 (R u84 Z892 84) 90),Z1858,(R u60 Z2661 60),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z947 84),(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z330 71),Z4089,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u56 Z1186 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨Z538,(R u94 (R u90 Z1539 90) 94),(R u14 Z2344 14),Z3260⟩,⟨Z758,Z1723,(R u121 Z2525 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4034,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1939 101),Z2770⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1251 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3105⟩,⟨Z581,Z1568,Z2383,Z3322⟩,⟨Z790,Z1756,(R Z2591 u122 122),Z3868⟩⟩,⟨⟨⟨Z156,Z4052,Z156,Z156⟩,Z1077,(R u56 Z2025 56),(R u56 Z2810 56)⟩,⟨⟨(R u14 Z447 14),Z4131,(R u14 Z447 14),(R u14 Z447 14)⟩,Z1341,Z2256,(R u121 Z3144 121)⟩,⟨(R (R Z646 u69 69) u78 78),Z1592,Z2420,Z3425⟩,⟨(R u1 Z827 1),Z1822,Z2644,Z3918⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4070,(R u14 Z267 14),(R u14 Z267 14)⟩,(R u7 Z1146 7),(R u57 Z2080 57),(R u56 Z2875 56)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1393,(R Z2299 u173 173),(R u94 Z3204 94)⟩,⟨(R u7 Z716 7),(R u94 Z1636 94),Z2477,Z3613⟩,⟨(R u90 (R u84 Z901 84) 90),Z1867,(R u84 Z2683 84),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4003,(R u1 Z36 1),(R u1 Z36 1)⟩,Z958,(R u37 Z1907 37),(R u56 Z2754 56)⟩,⟨⟨Z334,Z4093,Z334,Z334⟩,(R u56 Z1198 56),Z2154,(R u121 Z2941 121)⟩,⟨Z545,Z1554,(R u14 Z2348 14),Z3293⟩,⟨Z764,Z1728,Z2541,Z3753⟩⟩,⟨⟨⟨Z88,Z4038,Z88,Z88⟩,Z1025,Z1958,Z2784⟩,⟨⟨Z387,Z4115,Z387,Z387⟩,(R u121 (R u90 Z1270 90) 121),Z2205,(R u57 Z3112 57)⟩,⟨(R Z595 u92 92),Z1574,Z2389,Z3328⟩,⟨Z802,Z1763,Z2601,Z3902⟩⟩,⟨⟨⟨Z178,Z4056,Z178,Z178⟩,(R (R Z1101 u30 30) u150 150),(R u56 Z2030 56),Z2817⟩,⟨⟨(R u14 Z458 14),Z4135,(R u14 Z458 14),(R u14 Z458 14)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,Z3158⟩,⟨(R u14 Z656 14),Z1600,Z2435,Z3488⟩,⟨(R u65 Z853 65),(R (R Z1839 u44 44) u164 164),(R u56 Z2648 56),Z3922⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4074,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u71 Z1158 71),(R u121 Z2102 121),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨Z509,Z4161,Z509,Z509⟩,(R (R Z1470 u30 30) u157 157),Z2325,Z3231⟩,⟨(R u7 Z725 7),(R u94 Z1648 94),Z2485,Z3644⟩,⟨(R u90 (R u84 Z905 84) 90),(R u37 Z1873 37),(R u37 Z2703 37),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u101 Z1890 101),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z316 7),Z4082,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1169 71),Z2122,(R u57 Z2925 57)⟩,⟨Z522,Z1499,Z2335,Z3239⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4008,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1002 84),(R Z1931 u166 166),Z2762⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1219 84),(R Z2167 u122 122),(R u121 Z3036 121)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1559,Z2366,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u14 Z771 14),Z1749,Z2568,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1054,(R u101 (R u71 Z1988 71) 101),(R Z2801 u120 120)⟩,⟨⟨(R u65 Z422 65),Z4120,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1279 121),Z2220,(R u57 Z3124 57)⟩,⟨(R u14 Z600 14),Z1584,Z2406,Z3384⟩,⟨(R Z807 u78 78),Z1791,(R (R Z2619 u59 59) u179 179),Z3909⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4063,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u94 Z1120 94),Z2055,Z2847⟩,⟨⟨(R u90 Z480 90),Z4142,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1384,(R u37 Z2278 37),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z883,Z1846,(R u60 Z2655 60),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u20 20),(R u101 Z1896 101),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1175 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z529,(R u94 (R u90 Z1533 90) 94),Z2341,Z3257⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1936 101),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,Z2188,(R u121 Z3040 121)⟩,⟨Z576,Z1564,(R Z2379 u78 78),Z3318⟩,⟨Z775,Z1753,Z2586,Z3825⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R Z1073 u69 69),Z2011,Z2806⟩,⟨⟨Z440,Z4128,Z440,Z440⟩,(R u90 Z1322 90),Z2251,(R u121 Z3138 121)⟩,⟨(R Z625 u5 5),Z1589,Z2414,Z3390⟩,⟨(R u1 Z814 1),Z1817,Z2641,Z3914⟩⟩,⟨⟨⟨Z189,Z4067,Z189,Z189⟩,(R u7 Z1137 7),(R u57 Z2070 57),(R u56 Z2862 56)⟩,⟨⟨(R Z488 u78 78),Z4148,(R Z488 u78 78),(R Z488 u78 78)⟩,(R Z1390 u92 92),(R u37 Z2290 37),(R u94 Z3194 94)⟩,⟨(R u7 Z710 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2470,Z3551⟩,⟨(R u84 Z894 84),Z1860,(R u60 (R u56 Z2664 56) 60),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4000,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z948 84),(R u101 (R Z1904 u69 69) 101),(R u101 Z2746 101)⟩,⟨⟨(R u71 Z331 71),Z4090,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u56 Z1191 56),Z2144,(R u121 Z2938 121)⟩,⟨Z540,(R u94 (R u90 Z1544 90) 94),(R u14 Z2345 14),Z3261⟩,⟨(R u14 Z759 14),Z1724,(R u121 Z2529 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4035,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1940 101),Z2771⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1253 57),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3106 57)⟩,⟨Z583,Z1569,Z2385,Z3324⟩,⟨Z791,Z1758,(R Z2592 u122 122),Z3895⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,Z1080,Z2026,(R u56 Z2811 56)⟩,⟨⟨(R u14 Z451 14),Z4132,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1352,Z2258,(R u121 Z3149 121)⟩,⟨(R (R Z647 u69 69) u78 78),Z1594,Z2430,Z3427⟩,⟨(R u65 Z847 65),Z1824,Z2645,Z3919⟩⟩,⟨⟨⟨Z285,Z4071,Z285,Z285⟩,(R u7 Z1148 7),(R u121 Z2093 121),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z499,Z4156,Z499,Z499⟩,Z1447,(R u101 Z2304 101),(R Z3205 u122 122)⟩,⟨(R u7 Z720 7),Z1641,Z2482,Z3632⟩,⟨(R u84 Z902 84),Z1868,(R u84 Z2689 84),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4004,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,(R u37 Z1908 37),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z339 7),Z4094,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 Z1202 56),Z2158,(R u121 Z2942 121)⟩,⟨Z546,Z1555,(R u14 Z2349 14),Z3294⟩,⟨Z765,Z1729,(R (R Z2562 u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨(R u1 Z398 1),Z4116,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2214,(R u57 Z3116 57)⟩,⟨(R Z596 u92 92),Z1577,Z2392,Z3351⟩,⟨Z803,Z1765,Z2613,Z3905⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4057,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R Z1102 u30 30) u150 150),(R u56 Z2031 56),Z2821⟩,⟨⟨(R Z464 u26 26),Z4138,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z659 14),Z1603,Z2439,Z3495⟩,⟨(R u65 Z856 65),(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60),Z3923⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4077,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u71 Z1161 71),(R u121 Z2106 121),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,(R (R Z1471 u30 30) u157 157),Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z728 u143 143),(R Z1657 u92 92),Z2486,Z3645⟩,⟨(R u84 Z906 84),(R u37 Z1879 37),(R u37 Z2710 37),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u101 Z1891 101),(R u101 Z2732 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2126,(R u57 Z2926 57)⟩,⟨Z523,(R u94 (R u90 Z1527 90) 94),(R u14 Z2336 14),Z3241⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3665⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4009,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1003 84),(R u101 Z1932 101),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1220 84),(R Z2168 u122 122),(R u121 Z3037 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1560,Z2367,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u14 Z772 14),Z1750,Z2570,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1062,(R u101 (R u71 Z1997 71) 101),(R Z2802 u120 120)⟩,⟨⟨(R u65 Z424 65),Z4121,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1280 121),Z2221,(R u121 Z3132 121)⟩,⟨(R u14 Z602 14),Z1585,Z2408,Z3385⟩,⟨(R Z808 u78 78),Z1799,Z2630,Z3910⟩⟩,⟨⟨⟨Z185,Z4064,Z185,Z185⟩,Z1125,(R Z2060 u120 120),Z2850⟩,⟨⟨Z481,Z4145,Z481,Z481⟩,Z1387,(R u37 Z2284 37),Z3186⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519⟩,⟨(R (R Z885 u20 20) u26 26),Z1848,(R u60 (R u56 Z2658 56) 60),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z944 84),(R u101 Z1898 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z327 71),Z4087,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1182,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z531,(R u94 Z1535 94),(R u14 Z2342 14),Z3258⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),(R u121 Z2519 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1937 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z577,Z1565,(R Z2380 u78 78),Z3319⟩,⟨Z777,Z1754,(R Z2588 u122 122),Z3854⟩⟩,⟨⟨⟨Z152,Z4050,Z152,Z152⟩,(R Z1075 u69 69),Z2022,(R u56 Z2807 56)⟩,⟨⟨(R u14 Z441 14),Z4129,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u94 (R u90 Z1331 90) 94),Z2253,(R u121 Z3142 121)⟩,⟨Z637,Z1590,Z2415,Z3420⟩,⟨(R u1 Z817 1),Z1818,Z2642,Z3915⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4068,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u7 Z1139 7),(R u57 Z2074 57),(R u56 Z2863 56)⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,(R Z1391 u92 92),(R u37 Z2291 37),(R u94 Z3199 94)⟩,⟨(R u7 Z713 7),(R u94 Z1634 94),Z2474,Z3610⟩,⟨Z897,Z1865,Z2676,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4001,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z950 84),Z1905,Z2748⟩,⟨⟨(R u71 Z332 71),Z4091,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1196,Z2145,(R u121 Z2939 121)⟩,⟨Z541,(R u94 (R Z1550 u78 78) 94),Z2346,Z3262⟩,⟨(R u14 Z761 14),Z1726,(R u121 Z2532 121),Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1941 101),Z2772⟩,⟨⟨(R u71 Z370 71),Z4113,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 (R u90 Z1265 90) 121),Z2202,(R u57 Z3110 57)⟩,⟨Z590,Z1571,Z2386,Z3325⟩,⟨Z794,Z1760,(R Z2593 u122 122),Z3896⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4054,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1088,(R u56 Z2028 56),(R u56 Z2813 56)⟩,⟨⟨(R u14 Z453 14),Z4133,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1358,Z2260,(R u121 Z3150 121)⟩,⟨(R (R Z649 u69 69) u78 78),Z1597,Z2432,Z3443⟩,⟨(R u65 Z849 65),Z1830,Z2646,Z3920⟩⟩,⟨⟨⟨Z289,Z4072,Z289,Z289⟩,(R u7 Z1149 7),(R u121 Z2096 121),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z500,Z4157,Z500,Z500⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2307 101),Z3211⟩,⟨(R u7 Z722 7),(R u94 Z1646 94),Z2483,Z3633⟩,⟨(R u84 Z903 84),Z1869,(R (R Z2694 u120 120) u124 124),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1910 37),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z340 7),Z4099,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1203 u20 20),Z2161,(R u121 Z2943 121)⟩,⟨(R (R Z567 u28 28) u140 140),Z1556,Z2356,Z3300⟩,⟨Z768,Z1732,(R (R Z2563 u58 58) u178 178),Z3755⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u65 Z415 65),Z4117,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1274 121),Z2217,(R u57 Z3117 57)⟩,⟨(R Z597 u92 92),Z1579,Z2394,Z3352⟩,⟨Z804,Z1773,(R (R Z2615 u59 59) u179 179),Z3906⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4058,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u94 Z1104 94),Z2033,Z2824⟩,⟨⟨(R u90 Z469 90),Z4139,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2270 u124 124),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z663 14),Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3498⟩,⟨Z859,(R (R Z1843 u44 44) u164 164),Z2650,Z3924⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4078,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1163 71),(R u121 Z2109 121),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z515,(R (R Z1472 u30 30) u157 157),Z2330,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z733 71),Z1659,Z2487,Z3649⟩,⟨(R u90 Z908 90),(R u37 Z1880 37),(R u37 Z2712 37),Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482507 ok2482507)
